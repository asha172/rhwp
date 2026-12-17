//! 표 레이아웃 (layout_table + 셀 높이/줄범위 계산)

use super::super::composer::{
    compose_paragraph, table_precedes_saved_line_break, ComposedLine, ComposedParagraph,
};
use super::super::height_measurer::{wrapper_cell_file_vpos_runs, MeasuredTable};
use super::super::page_layout::LayoutRect;
use super::super::render_tree::*;
use super::super::style_resolver::{ResolvedBorderStyle, ResolvedStyleSet};
use crate::model::bin_data::BinDataContent;
use crate::model::control::Control;
use crate::model::paragraph::Paragraph;
use crate::model::style::{Alignment, BorderLine, CenterLine};
use crate::model::table::{TablePageBreak, VerticalAlign};
use crate::renderer::float_placement::{is_para_topbottom_float, signed_hwpunit};

const ROWBREAK_OBJECT_BOTTOM_BLEED_TOLERANCE_PX: f64 = 64.0;

/// [Task #548] paragraph 의 line N 에 적용되는 effective margin_left.
/// paragraph_layout.rs 의 line_indent 산식과 동일 (단일 룰).
/// - positive indent: line 0 에만 +indent 적용 (첫줄 들여쓰기)
/// - negative indent (hanging): line N≥1 에 +|indent| 적용
/// - indent=0: 모든 line 에 margin_left 만 적용
fn effective_margin_left_line(margin_left: f64, indent: f64, line_n: usize) -> f64 {
    let line_indent = if indent > 0.0 {
        if line_n == 0 {
            indent
        } else {
            0.0
        }
    } else if indent < 0.0 {
        if line_n == 0 {
            0.0
        } else {
            indent.abs()
        }
    } else {
        0.0
    };
    margin_left + line_indent
}

fn cell_para_line_anchor_y(
    base_y: f64,
    content_cell_y: f64,
    pad_top: f64,
    vertical_pos_hu: i32,
    dpi: f64,
    use_top_vpos_anchor: bool,
) -> f64 {
    if use_top_vpos_anchor {
        content_cell_y + pad_top + hwpunit_to_px(vertical_pos_hu, dpi)
    } else {
        base_y + hwpunit_to_px(vertical_pos_hu, dpi)
    }
}

/// Adjacent stored lines distinguish a picture's anchor from an empty line
/// that the picture already pushed down.
fn has_saved_cell_picture_flow_anchor(paragraphs: &[Paragraph], index: usize) -> bool {
    let Some(previous_index) = index.checked_sub(1) else {
        return false;
    };
    let Some([previous, paragraph, next]) = paragraphs.get(previous_index..=index + 1) else {
        return false;
    };
    let [Control::Picture(picture)] = paragraph.controls.as_slice() else {
        return false;
    };
    let common = &picture.common;
    if common.treat_as_char
        || common.text_wrap != TextWrap::TopAndBottom
        || common.vert_rel_to != VertRelTo::Para
        || !common.flow_with_text
        || common.allow_overlap
        || !paragraph.text.trim().is_empty()
    {
        return false;
    }
    let [line] = paragraph.line_segs.as_slice() else {
        return false;
    };
    let (Some(previous_line), Some(next_line)) =
        (previous.line_segs.last(), next.line_segs.first())
    else {
        return false;
    };

    let previous_end =
        i64::from(previous_line.vertical_pos) + i64::from(previous_line.line_height.max(0));
    let anchor = i64::from(line.vertical_pos);
    let height = i64::from(common.height);
    let offset = i64::from(signed_hwpunit(common.vertical_offset));
    let line_advance = i64::from(line.line_height) + i64::from(line.line_spacing.max(0));
    let preceding_gap = anchor - previous_end;
    let next_y = i64::from(next_line.vertical_pos);

    anchor > 0
        && line.line_height > 0
        && height > 0
        && offset >= 0
        && (0..=line_advance).contains(&preceding_gap)
        && preceding_gap < height + offset
        && next_y > anchor
        && (next_y - (anchor + offset + height)).abs() <= line_advance
}

fn restricted_cell_picture(control: &Control) -> Option<&crate::model::image::Picture> {
    let Control::Picture(picture) = control else {
        return None;
    };
    let common = &picture.common;
    (common.vert_rel_to == VertRelTo::Para
        && common.vert_align == crate::model::shape::VertAlign::Top
        && common.flow_with_text
        && !common.treat_as_char
        && !common.allow_overlap
        && signed_hwpunit(common.vertical_offset) < 0
        && common.height > 0
        && picture.caption.is_none())
    .then_some(picture)
}

fn saved_centered_picture_stack_offset(
    paragraph: &Paragraph,
    inner_height: f64,
    dpi: f64,
) -> Option<f64> {
    let [line] = paragraph.line_segs.as_slice() else {
        return None;
    };
    if !paragraph.text.trim().is_empty() || paragraph.controls.len() < 2 || line.line_height <= 0 {
        return None;
    }
    let stack_height_hu = paragraph.controls.iter().try_fold(0_i64, |height, control| {
        let picture = restricted_cell_picture(control)?;
        (picture.common.text_wrap == TextWrap::TopAndBottom)
            .then_some(height + i64::from(picture.common.height))
    })?;
    // The only saved line was pushed down by the full stack. The negative
    // offsets are relative to that displaced line, and don't set the stack order.
    if stack_height_hu != i64::from(line.vertical_pos) {
        return None;
    }
    let stack_height = hwpunit_to_px(line.vertical_pos, dpi);
    let line_height = hwpunit_to_px(line.line_height, dpi);
    (stack_height <= inner_height + 0.5)
        .then_some((inner_height - stack_height - line_height).max(0.0) / 2.0)
}

fn saved_centered_picture_pair_offset(
    paragraph: &Paragraph,
    inner_width: f64,
    inner_height: f64,
    dpi: f64,
) -> Option<f64> {
    let [flow_control, side_control] = paragraph.controls.as_slice() else {
        return None;
    };
    let [line] = paragraph.line_segs.as_slice() else {
        return None;
    };
    let flow = &restricted_cell_picture(flow_control)?.common;
    let side = &restricted_cell_picture(side_control)?.common;
    let flow_x = i64::from(signed_hwpunit(flow.horizontal_offset));
    let side_x = i64::from(signed_hwpunit(side.horizontal_offset));
    let line_spacing = i64::from(line.line_spacing.max(0));
    let flow_offset = i64::from(signed_hwpunit(flow.vertical_offset));
    let side_bottom_offset = i64::from(signed_hwpunit(side.vertical_offset)) + i64::from(side.height);
    let side_right = i32::try_from(side_x + i64::from(side.width)).ok()?;
    let flow_height = hwpunit_to_px(line.vertical_pos, dpi);
    // One frame accounts for the entire saved line displacement. The second
    // sits to its right and its offset is relative to its own lower edge.
    if !paragraph.text.trim().is_empty()
        || line.line_height <= 0
        || flow.text_wrap != TextWrap::TopAndBottom
        || side.text_wrap != TextWrap::Square
        || i64::from(line.vertical_pos) != i64::from(flow.height)
        || side.height > flow.height
        || flow.horz_rel_to != HorzRelTo::Column
        || side.horz_rel_to != HorzRelTo::Para
        || flow.horz_align != HorzAlign::Left
        || side.horz_align != HorzAlign::Left
        || flow_x < 0
        || flow_x + i64::from(flow.width) > side_x
        || hwpunit_to_px(side_right, dpi) > inner_width + 0.5
        || flow_height > inner_height + 0.5
        || flow_offset.abs() > line_spacing
        || side_bottom_offset.abs() > line_spacing
    {
        return None;
    }
    Some((inner_height - flow_height - hwpunit_to_px(line.line_height, dpi)).max(0.0) / 2.0)
}

fn has_initial_tac_shape_host(paragraphs: &[Paragraph]) -> bool {
    paragraphs.first().is_some_and(|para| {
        para.text.trim().is_empty()
            && para
                .controls
                .iter()
                .any(|ctrl| matches!(ctrl, Control::Shape(shape) if shape.common().treat_as_char))
    })
}

use super::super::composer::effective_text_for_metrics;
use super::super::{hwpunit_to_px, ShapeStyle};
use super::border_rendering::{
    build_row_col_x, collect_cell_borders, create_border_line_nodes, render_cell_diagonal,
    render_edge_borders, render_transparent_borders,
};
use super::text_measurement::{estimate_text_width, resolved_to_text_style};
use super::utils::find_bin_data;
use super::{CellContext, CellPathEntry, LayoutEngine};

// 표 수평 정렬: model::shape 타입 사용
use crate::model::shape::{
    Caption, CaptionDirection, CommonObjAttr, HorzAlign, HorzRelTo, TextWrap, VertRelTo,
};

fn caption_has_topbottom_picture(caption: &Caption) -> bool {
    caption.paragraphs.iter().any(|para| {
        para.controls.iter().any(|ctrl| {
            matches!(
                ctrl,
                Control::Picture(pic) if matches!(pic.common.text_wrap, TextWrap::TopAndBottom)
            )
        })
    })
}

fn should_render_table_caption(table: &crate::model::table::Table, depth: usize) -> bool {
    depth == 0
        || (depth == 1
            && table
                .caption
                .as_ref()
                .is_some_and(caption_has_topbottom_picture))
}

fn caption_flow_extra(caption: &Option<Caption>, caption_height: f64, caption_spacing: f64) -> f64 {
    let is_lr_caption = caption.as_ref().is_some_and(|cap| {
        matches!(
            cap.direction,
            CaptionDirection::Left | CaptionDirection::Right
        )
    });
    if is_lr_caption || caption_height <= 0.0 {
        0.0
    } else {
        caption_height + caption_spacing
    }
}

fn top_caption_flow_extra(
    caption: &Option<Caption>,
    caption_height: f64,
    caption_spacing: f64,
) -> f64 {
    if caption
        .as_ref()
        .is_some_and(|cap| matches!(cap.direction, CaptionDirection::Top))
    {
        caption_flow_extra(caption, caption_height, caption_spacing)
    } else {
        0.0
    }
}

fn build_col_row_y_from_cell_heights(
    table: &crate::model::table::Table,
    row_heights: &[f64],
    row_y: &[f64],
    col_count: usize,
    row_count: usize,
    cell_spacing: f64,
    dpi: f64,
) -> Vec<Vec<f64>> {
    let mut cell_height_grid = vec![vec![None::<f64>; row_count]; col_count];
    for (cell_idx, cell) in table.cells.iter().enumerate() {
        if cell.row_span == 1
            && cell.col_span == 1
            && cell.height < 0x8000_0000
            && (cell.col as usize) < col_count
            && (cell.row as usize) < row_count
        {
            let render_height = table
                .local_resize_cell_heights
                .iter()
                .find(|(idx, _)| *idx == cell_idx)
                .map(|(_, height)| *height)
                .unwrap_or(cell.height);
            cell_height_grid[cell.col as usize][cell.row as usize] =
                Some(hwpunit_to_px(render_height as i32, dpi));
        }
    }

    let fallback_h = hwpunit_to_px(400, dpi);
    let target_total = if table.common.height > 0 {
        hwpunit_to_px(table.common.height as i32, dpi)
            + cell_spacing * row_count.saturating_sub(1) as f64
    } else {
        row_y.last().copied().unwrap_or(0.0)
    };
    let mut col_row_y = vec![vec![0.0f64; row_count + 1]; col_count];
    for c in 0..col_count {
        let col_idx = c as u16;
        if !table.local_resize_cols.contains(&col_idx) {
            col_row_y[c].clone_from_slice(row_y);
            continue;
        }
        for r in 0..row_count {
            let h = cell_height_grid[c][r]
                .or_else(|| row_heights.get(r).copied())
                .unwrap_or(fallback_h);
            col_row_y[c][r + 1] =
                col_row_y[c][r] + h + if r + 1 < row_count { cell_spacing } else { 0.0 };
        }
        // 저장 파일의 cell.height는 표 전체 높이와 맞지 않는 보조값일 수 있다.
        // 열별 누적 높이가 표 외곽과 맞을 때만 독립 horizontal segment로 해석한다.
        if (col_row_y[c][row_count] - target_total).abs() > 0.5 && row_y.len() == row_count + 1 {
            col_row_y[c].clone_from_slice(row_y);
        }
    }
    col_row_y
}

fn has_independent_col_row_y(col_row_y: &[Vec<f64>], row_y: &[f64]) -> bool {
    col_row_y.iter().any(|cy| {
        cy.iter()
            .zip(row_y.iter())
            .any(|(a, b)| (a - b).abs() > 0.01)
    })
}

fn render_cell_box_borders(
    tree: &mut PageRenderTree,
    bs: &ResolvedBorderStyle,
    x: f64,
    y: f64,
    w: f64,
    h: f64,
) -> Vec<RenderNode> {
    let mut nodes = Vec::new();
    nodes.extend(create_border_line_nodes(
        tree,
        &bs.borders[2],
        x,
        y,
        x + w,
        y,
    ));
    nodes.extend(create_border_line_nodes(
        tree,
        &bs.borders[3],
        x,
        y + h,
        x + w,
        y + h,
    ));
    nodes.extend(create_border_line_nodes(
        tree,
        &bs.borders[0],
        x,
        y,
        x,
        y + h,
    ));
    nodes.extend(create_border_line_nodes(
        tree,
        &bs.borders[1],
        x + w,
        y,
        x + w,
        y + h,
    ));
    nodes
}

pub(crate) fn border_style_has_diagonal(bs: &ResolvedBorderStyle) -> bool {
    let slash_bits = (bs.diagonal_attr >> 2) & 0x07;
    let backslash_bits = (bs.diagonal_attr >> 5) & 0x07;
    (slash_bits != 0 || backslash_bits != 0 || bs.center_line != CenterLine::None)
        && bs.diagonal.diagonal_type != 0
}

fn border_style_has_center_line_only(bs: &ResolvedBorderStyle) -> bool {
    let slash_bits = (bs.diagonal_attr >> 2) & 0x07;
    let backslash_bits = (bs.diagonal_attr >> 5) & 0x07;
    bs.diagonal.diagonal_type != 0
        && bs.center_line != CenterLine::None
        && slash_bits == 0
        && backslash_bits == 0
}

/// cellzone 대각선은 영역 전체에 한 번 그리고, 원본 중복 BF가 붙는 시작 셀만 숨긴다.
fn mark_cellzone_diagonal_origin_coverage(
    covered: &mut [Vec<bool>],
    start_row: usize,
    start_col: usize,
) {
    if let Some(row) = covered.get_mut(start_row) {
        if let Some(cell) = row.get_mut(start_col) {
            *cell = true;
        }
    }
}

fn cell_span_has_cellzone_diagonal(
    covered: &[Vec<bool>],
    row: usize,
    col: usize,
    row_span: usize,
    col_span: usize,
    row_count: usize,
    col_count: usize,
) -> bool {
    let end_row = (row + row_span).min(row_count);
    let end_col = (col + col_span).min(col_count);
    (row..end_row).any(|rr| {
        (col..end_col).any(|cc| {
            covered
                .get(rr)
                .and_then(|cells| cells.get(cc))
                .copied()
                .unwrap_or(false)
        })
    })
}

fn border_style_has_center_line(bs: &ResolvedBorderStyle) -> bool {
    bs.center_line != CenterLine::None && bs.diagonal.diagonal_type != 0
}

fn table_grid_cell_has_own_diagonal(
    table: &crate::model::table::Table,
    styles: &ResolvedStyleSet,
    row: usize,
    col: usize,
    zone_border_fill_id: u16,
) -> bool {
    table.cells.iter().any(|cell| {
        let start_row = cell.row as usize;
        let end_row = start_row + cell.row_span as usize;
        let start_col = cell.col as usize;
        let end_col = start_col + cell.col_span as usize;
        if row < start_row
            || row >= end_row
            || col < start_col
            || col >= end_col
            || cell.border_fill_id == 0
            || cell.border_fill_id == zone_border_fill_id
        {
            return false;
        }
        styles
            .border_styles
            .get((cell.border_fill_id as usize).saturating_sub(1))
            .is_some_and(border_style_has_diagonal)
    })
}

fn cellzone_diagonal_fully_overridden_by_cells(
    table: &crate::model::table::Table,
    styles: &ResolvedStyleSet,
    start_row: usize,
    end_row: usize,
    start_col: usize,
    end_col: usize,
    zone_border_fill_id: u16,
) -> bool {
    start_row < end_row
        && start_col < end_col
        && (start_row..end_row).all(|row| {
            (start_col..end_col).all(|col| {
                table_grid_cell_has_own_diagonal(table, styles, row, col, zone_border_fill_id)
            })
        })
}

/// [Task #993] 분할 표 행 컷 — 행에 속한 셀(col 오름차순)별 "소비한 콘텐츠 유닛 수".
/// 빈 Vec = 처음부터(아무것도 소비 안 함).
pub(crate) type RowCut = Vec<usize>;

/// [Task #993] `advance_row_cut` 결과.
#[derive(Debug, Clone)]
pub(crate) struct RowCutResult {
    /// 셀별 소비 유닛 수 (전진 후).
    pub end_cut: RowCut,
    /// 어느 셀이든 vpos 리셋(hard break)에서 멈췄는가.
    pub hit_hard_break: bool,
    /// 모든 셀이 모든 유닛을 소비했는가.
    pub fully_consumed: bool,
    /// 이 프래그먼트의 콘텐츠 높이 (셀별 표시 높이의 최댓값, 패딩 제외).
    pub consumed_height: f64,
    /// [분만 2026-08-30] 어느 셀이든 컷이 **중첩 표 run 내부**(첫 행 이후)에서
    /// 멈췄는가 — 아래한글은 셀 안 중첩 표를 쪽 경계에서 행 단위로 자르지 않고
    /// 통째로 다음 쪽에 민다(분만 개정사항 표: 중첩 셀 628개 저장 lineseg 리셋 0
    /// 실측). 호출부(scan)가 이 신호로 행/블록 통이월을 결정한다.
    pub split_inside_nested: bool,
}

/// [Task #993] 한 셀의 콘텐츠 유닛 — 합성 줄 1개 또는 중첩 표 atom 1개.
#[derive(Clone)]
pub(super) struct CellUnit {
    /// 유닛 높이 (px).
    height: f64,
    /// `height` 에 포함된 **뒤 줄간격**(px). 텍스트 줄 유닛만 > 0, 나머지(중첩 표 행·원자·빈 spacer)는 0.
    /// 한글은 조각의 마지막 줄을 뒤 줄간격 없이 쪽에 맞춘다(자기 줄간격은 본문 밖으로 나가도 됨 — 최상위 문단
    /// 규칙과 같고, synam-001 2행 첫 조각 저장 y 가 19줄×1100 + 18×880 = 36740HU 로 끝난다). 컷 walk 의
    /// 맞춤 판정·컷 조각 소비 높이·컷 조각 콘텐츠 높이는 마지막 유닛에서 이 값을 뺀다. 행 전체 높이는 불변.
    /// 문단 단위 유닛(중첩 표 혼합 문단 `para_h`)은 0 으로 두어 면제하지 않는다(보수).
    trailing_ls: f64,
    /// 이 유닛 앞에 vpos 리셋(셀 내부 페이지 분할)이 있는가.
    hard_break_before: bool,
    vpos_gap_before: bool,
    /// 이 유닛이 속한 문단 인덱스 (셀 내).
    para_idx: usize,
    /// 이 유닛이 visible 일 때 기여하는 문단 내 줄 범위 `[vis_start, vis_end)`.
    /// 텍스트 줄 유닛 = `(li, li+1)`, 중첩/빈 atom = `(0, line_count.max(1))`.
    vis_start: usize,
    vis_end: usize,
    /// [Task #1073] 이 유닛이 중첩 표의 한 행을 표현하면 그 행 인덱스. 텍스트/일반 유닛은 None.
    /// 분할 행에서 컷 → `NestedTableSplit`(중첩행 범위) 매핑에 사용.
    nested_row: Option<usize>,
    /// [rnd30 2026-08-31] 중첩 표 한 행을 **파일 저장 배치가 증언한 지점**에서 가른
    /// 조각일 때, 그 행 안에서 이 조각이 시작하는 오프셋(px). 첫 조각/비분할 = 0.
    /// `> 0` 이면 이 유닛 앞 경계는 아래한글이 직접 기록한 쪽 경계다.
    nested_row_frag_offset: f64,
    mixed_nested_fragment: bool,
    mixed_nested_trailing: bool,
    mixed_nested_content_height: f64,
    top_and_bottom_flow: bool,
    empty_spacer: bool,
    /// [빈 조각 금지 2026-08-28] 이 유닛이 렌더 시 실제로 무언가를 그리는가.
    /// 텍스트 줄 = 공백 아닌 글자 ≥1, 중첩 표 행/원자 = 참, 빈 문단·비인라인 필러 = 거짓.
    /// 분할 결과 조각이 이 값 참인 유닛을 하나도 안 가지면 그 조각은 "글자 0개짜리 쪽"이
    /// 되므로(FHIR p.10·p.34 실측) 그 분할 자체를 금지한다.
    has_content: bool,
}

/// 중첩 표 부분 렌더링을 위한 행 범위 정보
pub(crate) struct NestedTableSplit {
    pub start_row: usize,
    pub end_row: usize,
    /// 실제 표시할 높이 (마지막 행이 부분적으로 보일 때 전체 행 높이 대신 사용)
    pub visible_height: f64,
    /// 다음 셀 내용의 흐름 위치를 전진시킬 높이. 일반 split 에서는 visible_height 와 같고,
    /// mixed nested tail 에서는 표시 bbox 보다 큰 원래 flow slice 를 유지할 수 있다.
    pub flow_height: f64,
    /// start_row 내부 오프셋: 이미 이전 페이지에 렌더링된 start_row 상단 부분의 높이
    pub offset_within_start: f64,
    /// [dupfix 2026-08-31] `offset_within_start` 를 **격자에도** 반영할지.
    ///
    /// 거짓(종전 경로) = 격자는 start_row 상단부터 그대로 그리고 셀 **내용만** 위로
    /// 끌어올린다. 그래서 start_row 다음 행부터는 격자와 내용이 오프셋만큼 어긋나
    /// 그 행 머리 몇 줄이 잘려 나간다(실측: 연구개발 p.27 의 "개인정보보호법 제17조"
    /// 첫 줄들). 참 = 격자도 같이 끌어올려 모든 행에서 격자와 내용이 일치한다.
    /// 조각 전체 높이는 두 경우 모두 `visible_height` 로 같으므로 넘침량은 불변이다.
    pub offset_in_grid: bool,
    /// The saved start of the following host paragraph already leaves room for the caption.
    pub caption_in_saved_gap: bool,
}

/// 중첩 표에서 pixel offset/space를 행 범위로 변환한다.
/// 공간이 부족한 마지막 행은 제외하여 다음 페이지에서 렌더링되도록 한다.
pub(crate) fn calc_nested_split_rows(
    row_heights: &[f64],
    cell_spacing: f64,
    offset: f64,
    space: f64,
) -> NestedTableSplit {
    let row_count = row_heights.len();
    if row_count == 0 {
        return NestedTableSplit {
            start_row: 0,
            end_row: 0,
            visible_height: 0.0,
            flow_height: 0.0,
            offset_within_start: 0.0,
            offset_in_grid: false,
            caption_in_saved_gap: false,
        };
    }

    // row_y 누적 배열 (layout_table과 동일 방식)
    let mut row_y = vec![0.0f64; row_count + 1];
    for i in 0..row_count {
        row_y[i + 1] =
            row_y[i] + row_heights[i] + if i + 1 < row_count { cell_spacing } else { 0.0 };
    }

    // offset에 해당하는 시작 행 찾기
    let mut start_row = 0;
    if offset > 0.0 {
        start_row = row_count;
        for r in 0..row_count {
            if row_y[r] + row_heights[r] > offset {
                start_row = r;
                break;
            }
        }
    }

    // space에 해당하는 끝 행 찾기
    let visible_end = offset + space;
    let mut end_row = row_count;
    if space > 0.0 && space < f64::MAX {
        for r in 0..row_count {
            if row_y[r] + row_heights[r] >= visible_end {
                end_row = r + 1;
                break;
            }
        }
    }

    // 마지막 행이 거의 들어가지 않으면 제외하여 다음 페이지에서 온전하게 렌더링
    if end_row > start_row {
        let last_r = end_row - 1;
        let last_row_top = row_y[last_r];
        let available_for_last = visible_end - last_row_top;
        let last_h = row_heights[last_r];
        let min_threshold = (last_h * 0.5).min(10.0);
        if available_for_last < last_h && available_for_last < min_threshold {
            end_row -= 1;
        }
    }

    // visible_height: 포함된 행의 실제 높이 (start_row 전체 포함)
    let range_height = if end_row > start_row {
        row_y[end_row] - row_y[start_row]
    } else {
        0.0
    };
    // 연속 페이지(offset>0): start_row를 처음부터 완전히 렌더링하므로
    // offset_within_start=0, visible_height=range_height (포함된 행 전체 높이)
    // 첫 페이지(offset==0): 가용 공간으로 캡
    let visible_height = if offset > 0.0 {
        range_height
    } else {
        space.min(range_height)
    };

    NestedTableSplit {
        start_row,
        end_row,
        visible_height,
        flow_height: visible_height,
        offset_within_start: 0.0,
        offset_in_grid: false,
        caption_in_saved_gap: false,
    }
}

struct NestedCellSavedFlow {
    paragraph_tops: Vec<i32>,
    continuation: Option<(usize, usize, i32)>,
}

/// [#2089] 가로쓰기 셀 본문 배치의 셀-스코프 스칼라 묶음.
#[derive(Clone, Copy)]
struct HorizontalCellVars {
    cell_idx: usize,
    r: usize,
    cell_y: f64,
    cell_h: f64,
    content_cell_y: f64,
    pad_top: f64,
    inner_x: f64,
    inner_width: f64,
    inner_height: f64,
    text_y_start: f64,
    use_top_vpos_anchor: bool,
    /// [Task #2211] 저장 LINE_SEG 흐름이 자체 스택 합보다 압축된 셀 —
    /// 문단 배치를 저장 vpos 스냅으로 강제한다 (valign 무관).
    trust_stored_cell_flow: bool,
    has_nested_table: bool,
    section_index: usize,
    outline_numbering_id: u16,
    depth: usize,
    clamp_header_negative_para_offset: bool,
    inline_table_flow_y_shift: f64,
}

impl LayoutEngine {
    /// 셀 안 비-TAC 자리차지 개체가 표 흐름에 요구하는 세로 범위.
    ///
    /// 한컴의 `쪽 영역 안으로 제한`은 세로 기준이 문단일 때 개체를 쪽 영역 안에
    /// 남기도록 흐름 높이에 반영된다. 반대로 제한이 꺼진 문단 기준 floating
    /// 개체는 표 행 높이를 밀지 않는다.
    pub(crate) fn non_inline_control_flow_height(&self, common: &CommonObjAttr) -> f64 {
        if common.treat_as_char || !matches!(common.text_wrap, TextWrap::TopAndBottom) {
            return 0.0;
        }
        let object_height = hwpunit_to_px(common.height as i32, self.dpi)
            + hwpunit_to_px(common.margin.top as i32, self.dpi)
            + hwpunit_to_px(common.margin.bottom as i32, self.dpi);
        if matches!(common.vert_rel_to, VertRelTo::Para) {
            if common.flow_with_text {
                hwpunit_to_px((common.vertical_offset as i32).max(0), self.dpi) + object_height
            } else {
                0.0
            }
        } else {
            object_height
        }
    }

    pub(crate) fn cell_non_inline_control_flow_height(&self, common: &CommonObjAttr) -> f64 {
        let top_and_bottom_height = self.non_inline_control_flow_height(common);
        if top_and_bottom_height > 0.0 || common.treat_as_char {
            return top_and_bottom_height;
        }

        if !matches!(
            common.text_wrap,
            TextWrap::Square | TextWrap::Tight | TextWrap::Through
        ) {
            return 0.0;
        }

        hwpunit_to_px(common.height as i32, self.dpi)
            + hwpunit_to_px(common.margin.top as i32, self.dpi)
            + hwpunit_to_px(common.margin.bottom as i32, self.dpi)
    }

    pub(crate) fn paragraph_top_and_bottom_non_inline_flow_height(
        &self,
        controls: &[Control],
    ) -> f64 {
        controls
            .iter()
            .map(|ctrl| match ctrl {
                Control::Picture(pic) => self.non_inline_control_flow_height(&pic.common),
                Control::Shape(shape) => self.non_inline_control_flow_height(shape.common()),
                _ => 0.0,
            })
            .fold(0.0, f64::max)
    }

    pub(crate) fn paragraph_cell_non_inline_controls_flow_height(
        &self,
        controls: &[Control],
    ) -> f64 {
        let (top_and_bottom_h, other_h) =
            self.paragraph_cell_non_inline_control_flow_parts(controls);
        top_and_bottom_h + other_h
    }

    fn paragraph_cell_non_inline_control_flow_parts(&self, controls: &[Control]) -> (f64, f64) {
        let mut top_and_bottom_h = 0.0f64;
        let mut other_h = 0.0f64;
        for ctrl in controls {
            let Some(common) = (match ctrl {
                Control::Picture(pic) => Some(&pic.common),
                Control::Shape(shape) => Some(shape.common()),
                _ => None,
            }) else {
                continue;
            };
            if common.treat_as_char {
                continue;
            }
            if matches!(common.text_wrap, TextWrap::TopAndBottom) {
                top_and_bottom_h =
                    top_and_bottom_h.max(self.non_inline_control_flow_height(common));
            } else {
                other_h += self.cell_non_inline_control_flow_height(common);
            }
        }
        (top_and_bottom_h, other_h)
    }

    fn cell_has_top_and_bottom_non_inline_flow(&self, cell: &crate::model::table::Cell) -> bool {
        cell.paragraphs
            .iter()
            .any(|para| self.paragraph_top_and_bottom_non_inline_flow_height(&para.controls) > 0.5)
    }

    pub(crate) fn calc_non_inline_controls_flow_height(&self, paragraphs: &[Paragraph]) -> f64 {
        paragraphs
            .iter()
            .map(|p| self.paragraph_top_and_bottom_non_inline_flow_height(&p.controls))
            .sum()
    }

    fn cell_wrap_object_visual_bottom(&self, common: &CommonObjAttr) -> f64 {
        if common.treat_as_char {
            return 0.0;
        }
        if !matches!(
            common.text_wrap,
            TextWrap::Square | TextWrap::Tight | TextWrap::Through
        ) {
            return 0.0;
        }

        let object_height = hwpunit_to_px(common.height as i32, self.dpi);
        let top_offset = if matches!(common.vert_rel_to, VertRelTo::Para) {
            hwpunit_to_px((common.vertical_offset as i32).max(0), self.dpi)
        } else {
            0.0
        };
        top_offset + object_height
    }

    pub(crate) fn calc_cell_wrap_objects_bottom_height(&self, paragraphs: &[Paragraph]) -> f64 {
        // [Task #2226] TopAndBottom flow 개체 보유 문단의 para_top 은 사다리 기반
        // 문단 시작 — height_measurer::cell_wrap_objects_bottom_height 와 동일 정정.
        let mut prev_extent = 0.0f64;
        paragraphs
            .iter()
            .map(|p| {
                let first_vpos = p
                    .line_segs
                    .first()
                    .map(|s| hwpunit_to_px(s.vertical_pos, self.dpi))
                    .unwrap_or(0.0);
                // 개체가 문단 시작~줄 상단 구간을 채우는 배치(줄이 개체 아래로
                // 밀림)면 first_vpos 는 문단 시작이 아니다 — 기하 판정으로 전환.
                let probe_object_bottom = p
                    .controls
                    .iter()
                    .map(|ctrl| match ctrl {
                        Control::Picture(pic) => self.cell_wrap_object_visual_bottom(&pic.common),
                        Control::Shape(shape) => {
                            self.cell_wrap_object_visual_bottom(shape.common())
                        }
                        _ => 0.0,
                    })
                    .fold(0.0f64, f64::max);
                let objects_above_line = probe_object_bottom > 0.0
                    && prev_extent + probe_object_bottom <= first_vpos + 0.5;
                let para_top = if objects_above_line {
                    prev_extent
                } else {
                    first_vpos
                };
                let para_extent = p
                    .line_segs
                    .iter()
                    .map(|s| hwpunit_to_px(s.vertical_pos + s.line_height.max(0), self.dpi))
                    .fold(prev_extent, f64::max);
                prev_extent = para_extent;
                let object_bottom = p
                    .controls
                    .iter()
                    .map(|ctrl| match ctrl {
                        Control::Picture(pic) => self.cell_wrap_object_visual_bottom(&pic.common),
                        Control::Shape(shape) => {
                            self.cell_wrap_object_visual_bottom(shape.common())
                        }
                        _ => 0.0,
                    })
                    .fold(0.0f64, f64::max);
                if object_bottom > 0.0 {
                    para_top + object_bottom
                } else {
                    0.0
                }
            })
            .fold(0.0f64, f64::max)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn layout_table(
        &self,
        tree: &mut PageRenderTree,
        col_node: &mut RenderNode,
        table: &crate::model::table::Table,
        section_index: usize,
        styles: &ResolvedStyleSet,
        outline_numbering_id: u16,
        col_area: &LayoutRect,
        y_start: f64,
        bin_data_content: &[BinDataContent],
        measured_table: Option<&MeasuredTable>,
        depth: usize,
        table_meta: Option<(usize, usize)>,
        host_alignment: Alignment,
        enclosing_cell_ctx: Option<CellContext>,
        host_margin_left: f64,
        host_margin_right: f64,
        inline_x_override: Option<f64>,
        nested_split: Option<&NestedTableSplit>,
        para_y: Option<f64>,
        allow_para_top_bleed: bool,
        clamp_header_negative_para_offset: bool,
    ) -> f64 {
        if table.cells.is_empty() {
            if depth == 0 {
                return y_start;
            } else {
                return 0.0;
            }
        }
        let header_footer_padding_compat = matches!(
            col_node.node_type,
            RenderNodeType::Header | RenderNodeType::Footer | RenderNodeType::MasterPage
        );
        // 1x1 래퍼 표 감지: 외곽 표를 무시하고 내부 표를 직접 렌더링.
        // (Task #688) 셀 paragraphs 가 2개 이상이면 첫 nested 표만 unwrap 시 나머지
        // paragraph 의 nested 표가 누락되므로 paragraphs.len() == 1 가드를 둔다.
        // controls.len() == 1 가드는 두지 않는다 — exam_social.hwp pi=15 (PR #681)
        // 처럼 정렬 마커 등 다른 control 이 동거하는 케이스에서 unwrap + 외곽선 분기를
        // 모두 보존해야 하므로 find_map 으로 첫 nested table 만 추출한다.
        if table.row_count == 1 && table.col_count == 1 && table.cells.len() == 1 {
            let cell = &table.cells[0];
            if cell.paragraphs.len() == 1 {
                let p = &cell.paragraphs[0];
                let has_visible_text = p
                    .text
                    .chars()
                    .any(|ch| !ch.is_whitespace() && ch != '\r' && ch != '\n');
                if !has_visible_text {
                    if let Some(nested) = p.controls.iter().find_map(|c| {
                        if let Control::Table(t) = c {
                            Some(t.as_ref())
                        } else {
                            None
                        }
                    }) {
                        // [Task #1658 v3] 외곽 1×1 래퍼가 페이지/용지 앵커 자리차지
                        // (절대배치) 표면, unwrap 이 외곽의 절대 y 를 소실시키고 내부 표를
                        // flow 커서(y_start)에 렌더하던 결함 교정 — 외곽 표 속성으로 절대
                        // y 를 계산해 내부 표 시작점으로 사용한다 (하단 고정 결재/서명 틀이
                        // 본문 상단에 그려지던 문제, #1653 RCA 패턴 B).
                        let y_start = if depth == 0
                            && !table.common.treat_as_char
                            && matches!(
                                table.common.text_wrap,
                                crate::model::shape::TextWrap::TopAndBottom
                            )
                            && matches!(
                                table.common.vert_rel_to,
                                crate::model::shape::VertRelTo::Page
                                    | crate::model::shape::VertRelTo::Paper
                            ) {
                            let outer_h = hwpunit_to_px(
                                crate::renderer::float_placement::signed_hwpunit(
                                    table.common.height,
                                )
                                .max(0),
                                self.dpi,
                            );
                            // [Issue #1858] valign=Bottom 하단앵커는 한컴이 **실측
                            // 내용 높이**로 박스 하단을 anchor 하단에 밀착시킨다.
                            // 선언높이(common.height)가 실측보다 크면(stale) 선언
                            // 기준 top 이 위로 떠서 결재/발신명의 코퍼스 전반이
                            // −30.5pt 상향(36389312 계열, 18건 중 13건 동일 상수).
                            // MeasuredTable(캡션 제외 행높이 합) 사용, 부재 시 선언 유지.
                            let effective_h = if matches!(
                                table.common.vert_align,
                                crate::model::shape::VertAlign::Bottom
                                    | crate::model::shape::VertAlign::Outside
                            ) {
                                measured_table
                                    .map(|mt| (mt.total_height - mt.caption_height).max(0.0))
                                    .filter(|h| *h > 0.0)
                                    .unwrap_or(outer_h)
                            } else {
                                outer_h
                            };
                            self.compute_table_y_position(
                                table,
                                effective_h,
                                y_start,
                                col_area,
                                depth,
                                0.0,
                                0.0,
                                para_y,
                                allow_para_top_bleed,
                            )
                        } else {
                            y_start
                        };
                        // [Task: nested-table-border] 자료 박스 외곽 테두리 추가:
                        // 외부 1x1 표가 wrapper 라도 padding + border_fill 에 테두리선이
                        // 정의된 경우 (자료 박스 외곽), 외곽 4개 라인을 별도 추가하여 시각 정합.
                        // 외곽 박스의 size 는 nested layout 의 실제 결과 (y_end - y_start) 와
                        // nested 표의 측정 width 를 사용하여 내부 표 영역과 정확히 정합.
                        // (exam_social.hwp pi=15 4번 자료 박스: 외부 1x1 padding=(850,850,850,850)
                        //  border_fill_id=6, 내부 6x3 대화체 셀.)
                        let outer_y = y_start;
                        let outer_border_meta = if depth == 0 {
                            let has_outer_padding = cell.padding.left != 0
                                || cell.padding.right != 0
                                || cell.padding.top != 0
                                || cell.padding.bottom != 0;
                            if has_outer_padding {
                                // border_fill_id 는 1-based(borderFillIDRef), border_styles 는
                                // 0-based Vec 이므로 -1 변환한다. (일반 셀/표/zone lookup 과 동일)
                                if let Some(bs) = styles
                                    .border_styles
                                    .get((cell.border_fill_id as usize).saturating_sub(1))
                                {
                                    let any_border = bs.borders.iter().any(|b| {
                                        b.line_type != crate::model::style::BorderLineType::None
                                    });
                                    if any_border {
                                        Some(bs.borders)
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        } else {
                            None
                        };

                        // nested 표 위치/size 미리 결정 (nested layout 의 위치 결정 logic 동일)
                        let pw_now = self.current_paper_width.get();
                        let paper_w = if pw_now > 0.0 { Some(pw_now) } else { None };
                        let nested_w = hwpunit_to_px(nested.common.width as i32, self.dpi);
                        let outer_w_for_box = nested_w;
                        let outer_x_for_box = self.compute_table_x_position(
                            nested,
                            nested_w,
                            col_area,
                            depth,
                            host_alignment,
                            host_margin_left,
                            host_margin_right,
                            inline_x_override,
                            paper_w,
                        );

                        let y_end = self.layout_table(
                            tree,
                            col_node,
                            nested,
                            section_index,
                            styles,
                            outline_numbering_id,
                            col_area,
                            y_start,
                            bin_data_content,
                            None,
                            depth,
                            table_meta,
                            host_alignment,
                            enclosing_cell_ctx,
                            host_margin_left,
                            host_margin_right,
                            inline_x_override,
                            nested_split,
                            para_y,
                            allow_para_top_bleed,
                            clamp_header_negative_para_offset,
                        );

                        if let Some(bs_borders) = outer_border_meta {
                            let outer_h_actual = (y_end - outer_y).max(0.0);
                            if outer_h_actual > 0.0 {
                                use super::border_rendering::create_border_line_nodes;
                                // 좌
                                col_node.children.extend(create_border_line_nodes(
                                    tree,
                                    &bs_borders[0],
                                    outer_x_for_box,
                                    outer_y,
                                    outer_x_for_box,
                                    outer_y + outer_h_actual,
                                ));
                                // 우
                                col_node.children.extend(create_border_line_nodes(
                                    tree,
                                    &bs_borders[1],
                                    outer_x_for_box + outer_w_for_box,
                                    outer_y,
                                    outer_x_for_box + outer_w_for_box,
                                    outer_y + outer_h_actual,
                                ));
                                // 상
                                col_node.children.extend(create_border_line_nodes(
                                    tree,
                                    &bs_borders[2],
                                    outer_x_for_box,
                                    outer_y,
                                    outer_x_for_box + outer_w_for_box,
                                    outer_y,
                                ));
                                // 하
                                col_node.children.extend(create_border_line_nodes(
                                    tree,
                                    &bs_borders[3],
                                    outer_x_for_box,
                                    outer_y + outer_h_actual,
                                    outer_x_for_box + outer_w_for_box,
                                    outer_y + outer_h_actual,
                                ));
                            }
                        }
                        return y_end;
                    }
                }
            }
        }

        let col_count = table.col_count as usize;
        let row_count = table.row_count as usize;
        let cell_spacing = hwpunit_to_px(table.cell_spacing as i32, self.dpi);

        // ── 1. 열 폭 + 행 높이 계산 ──
        let col_widths = self.resolve_column_widths(table, col_count);
        let row_heights = self.resolve_row_heights(
            table,
            col_count,
            row_count,
            measured_table,
            styles,
            depth > 0 || table.common.treat_as_char,
        );

        // ── 2. 누적 위치 계산 ──
        let mut col_x = vec![0.0f64; col_count + 1];
        for i in 0..col_count {
            col_x[i + 1] =
                col_x[i] + col_widths[i] + if i + 1 < col_count { cell_spacing } else { 0.0 };
        }
        let mut row_y = vec![0.0f64; row_count + 1];
        for i in 0..row_count {
            row_y[i + 1] =
                row_y[i] + row_heights[i] + if i + 1 < row_count { cell_spacing } else { 0.0 };
        }

        // 중첩 표 부분 렌더링: row_y를 시프트하여 보이는 행만 표시
        let (row_y_shift, split_row_range, split_y_offset, split_offset_in_grid) =
            if let Some(split) = nested_split {
                let sr = split.start_row.min(row_count);
                let er = split.end_row.min(row_count);
                // [dupfix 2026-08-31] `offset_in_grid` 면 격자도 오프셋만큼 함께 올린다 —
                // 그래야 start_row 다음 행부터 격자와 내용이 어긋나지 않는다. start_row 의
                // 격자 상단은 음수가 되어 조각 상단으로 클램프되고(높이도 그만큼 줄어든다),
                // 조각 전체 높이는 종전과 같은 `visible_height` 다.
                let shift = row_y[sr]
                    + if split.offset_in_grid {
                        split.offset_within_start
                    } else {
                        0.0
                    };
                // row_y를 시프트하여 start_row가 0에서 시작하도록 함
                for y in row_y.iter_mut() {
                    *y -= shift;
                }
                // end_row 이후의 모든 row_y를 캡하여 spanning 셀이 보이는 영역을 초과하지 않도록 함
                let cap_y = if split.visible_height > 0.0 {
                    split.visible_height.min(row_y[er])
                } else {
                    row_y[er]
                };
                for i in er..=row_count {
                    row_y[i] = cap_y;
                }
                // start_row 내부 오프셋: 이미 이전 페이지에 표시된 부분만큼 위로 올림
                // (offset_in_grid 면 위 시프트가 이미 반영했으므로 내용 추가 이동 없음)
                let content_off = if split.offset_in_grid {
                    0.0
                } else {
                    split.offset_within_start
                };
                (shift, Some((sr, er)), content_off, split.offset_in_grid)
            } else {
                (0.0, None, 0.0, false)
            };

        let row_col_x = build_row_col_x(
            table,
            &col_widths,
            col_count,
            row_count,
            cell_spacing,
            self.dpi,
        );
        let independent_col_row_y = if split_row_range.is_none() && !table.common.treat_as_char {
            let col_row_y = build_col_row_y_from_cell_heights(
                table,
                &row_heights,
                &row_y,
                col_count,
                row_count,
                cell_spacing,
                self.dpi,
            );
            if has_independent_col_row_y(&col_row_y, &row_y) {
                Some(col_row_y)
            } else {
                None
            }
        } else {
            None
        };

        let table_width = row_col_x
            .iter()
            .map(|rx| rx.last().copied().unwrap_or(0.0))
            .fold(col_x.last().copied().unwrap_or(0.0), f64::max);
        let table_height = if let Some(col_row_y) = independent_col_row_y.as_ref() {
            col_row_y
                .iter()
                .filter_map(|cy| cy.last().copied())
                .fold(row_y.last().copied().unwrap_or(0.0), f64::max)
        } else if let Some((_, er)) = split_row_range {
            row_y[er].max(0.0)
        } else {
            row_y.last().copied().unwrap_or(0.0)
        };

        // ── 3. 위치 결정 ──
        let pw = self.current_paper_width.get();
        let paper_w = if pw > 0.0 { Some(pw) } else { None };
        let mut table_x = self.compute_table_x_position(
            table,
            table_width,
            col_area,
            depth,
            host_alignment,
            host_margin_left,
            host_margin_right,
            inline_x_override,
            paper_w,
        );

        let caption_in_saved_gap = nested_split.is_some_and(|split| split.caption_in_saved_gap);
        let render_caption = caption_in_saved_gap || should_render_table_caption(table, depth);
        let (caption_height, caption_spacing) = if render_caption {
            let ch = self.calculate_caption_height(&table.caption, styles);
            let cs = table
                .caption
                .as_ref()
                .map(|c| hwpunit_to_px(c.spacing as i32, self.dpi))
                .unwrap_or(0.0);
            (ch, cs)
        } else {
            (0.0, 0.0)
        };

        // Left 캡션: 표를 캡션 크기만큼 오른쪽으로 이동
        if render_caption {
            if let Some(ref cap) = table.caption {
                if matches!(cap.direction, crate::model::shape::CaptionDirection::Left) {
                    let cap_w = hwpunit_to_px(cap.width as i32, self.dpi);
                    table_x += cap_w + caption_spacing;
                }
            }
        }

        let table_text_wrap = if depth == 0 {
            table.common.text_wrap
        } else {
            crate::model::shape::TextWrap::Square
        };
        let inline_top_caption_offset = if inline_x_override.is_some() && render_caption {
            top_caption_flow_extra(&table.caption, caption_height, caption_spacing)
        } else {
            0.0
        };

        // inline_x_override가 있으면 외부에서 inline 위치를 계산했으므로 x/y 기준은 유지한다.
        // 단, Top 캡션은 표 본문 위의 별도 영역이므로 표 본문 y 에 캡션 높이만큼 반영한다.
        let reanchored = depth == 0
            && table_meta.is_some_and(|key| self.reanchored_table_offsets.borrow().contains_key(&key));
        let table_y = if inline_x_override.is_some() {
            y_start + inline_top_caption_offset
        } else if reanchored {
            y_start
        } else {
            let computed_y = self.compute_table_y_position(
                table,
                table_height,
                y_start,
                col_area,
                depth,
                caption_height,
                caption_spacing,
                para_y,
                allow_para_top_bleed,
            );
            if depth > 0 && render_caption {
                computed_y + top_caption_flow_extra(&table.caption, caption_height, caption_spacing)
            } else {
                computed_y
            }
        };
        let inline_table_flow_y_shift = if inline_x_override.is_some() {
            para_y
                .map(|anchor_y| (table_y - anchor_y).max(0.0))
                .unwrap_or(0.0)
        } else {
            0.0
        };

        // ── 4. 표 노드 생성 ──
        let table_id = tree.next_id();
        let mut table_node = RenderNode::new(
            table_id,
            RenderNodeType::Table(TableNode {
                row_count: table.row_count,
                col_count: table.col_count,
                border_fill_id: table.border_fill_id,
                section_index: Some(section_index),
                para_index: table_meta.map(|(pi, _)| pi),
                control_index: table_meta.map(|(_, ci)| ci),
            }),
            BoundingBox::new(table_x, table_y, table_width, table_height),
        );

        // ── 4-1. 표 배경 렌더링 (표 > 배경 > 색 > 면색) ──
        if table.border_fill_id > 0 {
            let tbl_idx = (table.border_fill_id as usize).saturating_sub(1);
            if let Some(tbl_bs) = styles.border_styles.get(tbl_idx) {
                self.render_cell_background(
                    tree,
                    &mut table_node,
                    Some(tbl_bs),
                    table_x,
                    table_y,
                    table_width,
                    table_height,
                    bin_data_content,
                );
            }
        }

        // ── 4-2. cellzone 배경 렌더링 (zone 전체 영역에 한 번) ──
        let mut cellzone_diagonal_nodes = Vec::new();
        let mut cellzone_diagonal_origin_covered = vec![vec![false; col_count]; row_count];
        for zone in &table.zones {
            if zone.border_fill_id == 0 {
                continue;
            }
            let zone_idx = (zone.border_fill_id as usize).saturating_sub(1);
            if let Some(zone_bs) = styles.border_styles.get(zone_idx) {
                // zone 영역의 좌표 계산
                let sc = zone.start_col as usize;
                let ec = (zone.end_col as usize + 1).min(col_count);
                let sr = zone.start_row as usize;
                let er = (zone.end_row as usize + 1).min(row_count);
                if sc < col_count && sr < row_count {
                    // The stored endpoint names the last selected cell's anchor.
                    // Its merged columns and rows belong to the picture fill.
                    let (ec, er) = if zone_bs.image_fill.is_some() {
                        table
                            .cells
                            .iter()
                            .filter(|cell| {
                                (sc..ec).contains(&usize::from(cell.col))
                                    && (sr..er).contains(&usize::from(cell.row))
                            })
                            .fold((ec, er), |(right, bottom), cell| {
                                let cell_right = usize::from(cell.col) + usize::from(cell.col_span);
                                let cell_bottom = usize::from(cell.row) + usize::from(cell.row_span);
                                (
                                    right.max(cell_right.min(col_count)),
                                    bottom.max(cell_bottom.min(row_count)),
                                )
                            })
                    } else {
                        (ec, er)
                    };
                    let zone_x = table_x
                        + row_col_x
                            .get(sr)
                            .and_then(|r| r.get(sc))
                            .copied()
                            .unwrap_or(0.0);
                    let zone_y = table_y + row_y.get(sr).copied().unwrap_or(0.0);
                    let zone_x_end = table_x
                        + row_col_x
                            .get(sr)
                            .and_then(|r| {
                                if ec < r.len() {
                                    Some(r[ec])
                                } else {
                                    r.last().map(|&last_x| {
                                        // 마지막 열 끝 = 마지막 열 시작 + 해당 셀 너비
                                        let last_col = r.len() - 1;
                                        table
                                            .cells
                                            .iter()
                                            .find(|c| {
                                                c.row as usize == sr && c.col as usize == last_col
                                            })
                                            .map(|c| {
                                                last_x + hwpunit_to_px(c.width as i32, self.dpi)
                                            })
                                            .unwrap_or(last_x)
                                    })
                                }
                            })
                            .unwrap_or(0.0);
                    let zone_y_end = table_y
                        + row_y.get(er).copied().unwrap_or_else(|| {
                            // 마지막 행 끝 = 마지막 행 시작 + 해당 행 높이
                            row_y.get(er - 1).copied().unwrap_or(0.0)
                                + table
                                    .row_sizes
                                    .get(er - 1)
                                    .map(|&h| hwpunit_to_px(h as i32, self.dpi))
                                    .unwrap_or(0.0)
                        });
                    let zone_w = (zone_x_end - zone_x).max(0.0);
                    let zone_h = (zone_y_end - zone_y).max(0.0);
                    // [Task #429] 단색/패턴/그라데이션 + 이미지 채우기 (zone 의 별도 image fill 처리는
                    // render_cell_background 가 통합 처리하므로 제거)
                    self.render_cell_background(
                        tree,
                        &mut table_node,
                        Some(zone_bs),
                        zone_x,
                        zone_y,
                        zone_w,
                        zone_h,
                        bin_data_content,
                    );
                    if border_style_has_diagonal(zone_bs)
                        && !cellzone_diagonal_fully_overridden_by_cells(
                            table,
                            styles,
                            sr,
                            er,
                            sc,
                            ec,
                            zone.border_fill_id,
                        )
                    {
                        mark_cellzone_diagonal_origin_coverage(
                            &mut cellzone_diagonal_origin_covered,
                            sr,
                            sc,
                        );
                        cellzone_diagonal_nodes.extend(render_cell_diagonal(
                            tree, zone_bs, zone_x, zone_y, zone_w, zone_h,
                        ));
                    }
                }
            }
        }

        // ── 5. 셀 레이아웃 ──
        let mut h_edges: Vec<Vec<Option<BorderLine>>> = vec![vec![None; col_count]; row_count + 1];
        let mut v_edges: Vec<Vec<Option<BorderLine>>> = vec![vec![None; row_count]; col_count + 1];

        self.layout_table_cells(
            tree,
            &mut table_node,
            table,
            section_index,
            styles,
            outline_numbering_id,
            col_area,
            bin_data_content,
            depth,
            table_meta,
            enclosing_cell_ctx.clone(),
            &row_col_x,
            &row_y,
            independent_col_row_y.as_deref(),
            col_count,
            row_count,
            table_x,
            table_y,
            &mut h_edges,
            &mut v_edges,
            split_row_range,
            row_y_shift,
            split_y_offset,
            split_offset_in_grid,
            clamp_header_negative_para_offset,
            inline_table_flow_y_shift,
            header_footer_padding_compat,
            &cellzone_diagonal_origin_covered,
        );

        if !cellzone_diagonal_nodes.is_empty() {
            table_node.children.extend(cellzone_diagonal_nodes);
        }

        // ── 5-1. 표 전체 외곽 테두리 보충 ──
        // 셀 테두리만으로는 표 외곽이 비어있을 수 있음.
        // 셀이 해당 외곽 엣지를 커버하지 않는 곳에만 table.border_fill_id fallback 적용.
        // (셀이 존재하지만 의도적으로 테두리를 없앤 곳에는 적용하지 않음)
        if table.border_fill_id > 0 {
            let tbl_idx = (table.border_fill_id as usize).saturating_sub(1);
            if let Some(tbl_bs) = styles.border_styles.get(tbl_idx) {
                let borders = &tbl_bs.borders; // [left, right, top, bottom]

                // 셀이 커버하는 외곽 엣지 맵 구축
                let mut h_covered = vec![vec![false; col_count]; row_count + 1];
                let mut v_covered = vec![vec![false; row_count]; col_count + 1];
                for cell in &table.cells {
                    let c = cell.col as usize;
                    let r = cell.row as usize;
                    if c >= col_count || r >= row_count {
                        continue;
                    }
                    let ec = (c + cell.col_span as usize).min(col_count);
                    let er = (r + cell.row_span as usize).min(row_count);
                    // 상단
                    if r == 0 {
                        for cc in c..ec {
                            h_covered[0][cc] = true;
                        }
                    }
                    // 하단
                    if er == row_count {
                        for cc in c..ec {
                            h_covered[row_count][cc] = true;
                        }
                    }
                    // 좌측
                    if c == 0 {
                        for rr in r..er {
                            v_covered[0][rr] = true;
                        }
                    }
                    // 우측
                    if ec == col_count {
                        for rr in r..er {
                            v_covered[col_count][rr] = true;
                        }
                    }
                }

                // 셀이 커버하지 않는 외곽 엣지에만 fallback 적용
                for c in 0..col_count {
                    if h_edges[0][c].is_none() && !h_covered[0][c] {
                        let b = &borders[2];
                        if !matches!(b.line_type, crate::model::style::BorderLineType::None) {
                            h_edges[0][c] = Some(*b);
                        }
                    }
                    if h_edges[row_count][c].is_none() && !h_covered[row_count][c] {
                        let b = &borders[3];
                        if !matches!(b.line_type, crate::model::style::BorderLineType::None) {
                            h_edges[row_count][c] = Some(*b);
                        }
                    }
                }
                for r in 0..row_count {
                    if v_edges[0][r].is_none() && !v_covered[0][r] {
                        let b = &borders[0];
                        if !matches!(b.line_type, crate::model::style::BorderLineType::None) {
                            v_edges[0][r] = Some(*b);
                        }
                    }
                    if v_edges[col_count][r].is_none() && !v_covered[col_count][r] {
                        let b = &borders[1];
                        if !matches!(b.line_type, crate::model::style::BorderLineType::None) {
                            v_edges[col_count][r] = Some(*b);
                        }
                    }
                }
            }
        }

        // ── 6. 테두리 렌더링 ──
        if independent_col_row_y.is_none() {
            table_node.children.extend(render_edge_borders(
                tree, &h_edges, &v_edges, &row_col_x, &row_y, table_x, table_y,
            ));
            if self.show_transparent_borders.get() {
                table_node.children.extend(render_transparent_borders(
                    tree, &h_edges, &v_edges, &row_col_x, &row_y, table_x, table_y,
                ));
            }
        }

        col_node.children.push(table_node);

        // ── 7. 캡션 렌더링 ──
        if render_caption {
            if let Some(ref caption) = table.caption {
                use crate::model::shape::{CaptionDirection, CaptionVertAlign};
                let (cap_x, cap_w, cap_y) = match caption.direction {
                    CaptionDirection::Top => (table_x, table_width, y_start),
                    CaptionDirection::Bottom if caption_in_saved_gap => {
                        // The reconstructed continuation grid can be wider than
                        // the table's saved column-relative frame.
                        let width = hwpunit_to_px(caption.max_width as i32, self.dpi);
                        let x = col_area.x
                            + hwpunit_to_px(table.common.horizontal_offset as i32, self.dpi);
                        (x, width, table_y + table_height + caption_spacing)
                    }
                    CaptionDirection::Bottom => (
                        table_x,
                        table_width,
                        table_y + table_height + caption_spacing,
                    ),
                    CaptionDirection::Left | CaptionDirection::Right => {
                        let cw = hwpunit_to_px(caption.width as i32, self.dpi);
                        let cx = if caption.direction == CaptionDirection::Left {
                            table_x - cw - caption_spacing
                        } else {
                            table_x + table_width + caption_spacing
                        };
                        let cy = match caption.vert_align {
                            CaptionVertAlign::Top => table_y,
                            CaptionVertAlign::Center => {
                                table_y + (table_height - caption_height).max(0.0) / 2.0
                            }
                            CaptionVertAlign::Bottom => {
                                table_y + (table_height - caption_height).max(0.0)
                            }
                        };
                        (cx, cw, cy)
                    }
                };
                let cap_cell_ctx = table_meta
                    .map(|(pi, ci)| CellContext {
                        parent_para_index: pi,
                        path: vec![CellPathEntry {
                            control_index: ci,
                            cell_index: 65534, // 캡션 식별 센티널
                            cell_para_index: 0,
                            text_direction: 0,
                        }],
                    })
                    .or_else(|| {
                        enclosing_cell_ctx.as_ref().map(|ctx| {
                            let mut cc = ctx.clone();
                            if let Some(last) = cc.path.last_mut() {
                                last.cell_index = 65534;
                                last.cell_para_index = 0;
                            }
                            cc
                        })
                    });
                self.layout_caption(
                    tree,
                    col_node,
                    caption,
                    styles,
                    col_area,
                    cap_x,
                    cap_w,
                    cap_y,
                    &mut self.auto_counter.borrow_mut(),
                    bin_data_content,
                    cap_cell_ctx,
                );
            }
        }

        // ── 8. 반환값 ──
        if depth == 0 {
            // Left/Right 캡션은 표 높이에 영향 없음
            let is_lr_cap = table.caption.as_ref().map_or(false, |c| {
                use crate::model::shape::CaptionDirection;
                matches!(
                    c.direction,
                    CaptionDirection::Left | CaptionDirection::Right
                )
            });
            let caption_extra = if is_lr_cap {
                0.0
            } else {
                caption_height
                    + if caption_height > 0.0 {
                        caption_spacing
                    } else {
                        0.0
                    }
            };
            if matches!(
                table_text_wrap,
                crate::model::shape::TextWrap::BehindText
                    | crate::model::shape::TextWrap::InFrontOfText
            ) {
                // 글뒤로/글앞으로: y_offset 변경 없음
                y_start
            } else if matches!(table_text_wrap, crate::model::shape::TextWrap::TopAndBottom)
                && !table.common.treat_as_char
            {
                // 자리차지: 표 아래쪽까지 y_offset 진행 (절대 위치 기준)
                let table_bottom = table_y + table_height + caption_extra;
                table_bottom.max(y_start)
            } else {
                let total_height = table_height + caption_extra;
                y_start + total_height
            }
        } else {
            // 중첩 표: outer_margin 포함 높이 반환
            let om_top = hwpunit_to_px(table.outer_margin_top as i32, self.dpi);
            let om_bottom = hwpunit_to_px(table.outer_margin_bottom as i32, self.dpi);
            let caption_extra = if caption_in_saved_gap {
                0.0
            } else {
                caption_flow_extra(&table.caption, caption_height, caption_spacing)
            };
            (table_height + caption_extra + om_top + om_bottom).max(0.0)
        }
    }

    /// 열 폭 계산 (단일 셀 + 병합 셀 해결)
    pub(crate) fn resolve_column_widths(
        &self,
        table: &crate::model::table::Table,
        col_count: usize,
    ) -> Vec<f64> {
        // 1단계: col_span==1인 셀에서 개별 열 폭 추출
        let inferred_local_resize_rows = table.inferred_local_resize_rows();
        let mut col_widths = vec![0.0f64; col_count];
        for cell in &table.cells {
            if table.local_resize_rows.contains(&cell.row)
                || inferred_local_resize_rows.contains(&cell.row)
            {
                continue;
            }
            if cell.col_span == 1 && (cell.col as usize) < col_count {
                let w = hwpunit_to_px(cell.width as i32, self.dpi);
                if w > col_widths[cell.col as usize] {
                    col_widths[cell.col as usize] = w;
                }
            }
        }

        // 2단계: 병합 셀에서 미지 열 폭을 반복적으로 해결
        {
            let mut constraints: Vec<(usize, usize, f64)> = Vec::new();
            for cell in &table.cells {
                if table.local_resize_rows.contains(&cell.row)
                    || inferred_local_resize_rows.contains(&cell.row)
                {
                    continue;
                }
                let c = cell.col as usize;
                let span = cell.col_span as usize;
                if span > 1 && c + span <= col_count {
                    let total_w = hwpunit_to_px(cell.width as i32, self.dpi);
                    if let Some(existing) = constraints.iter_mut().find(|x| x.0 == c && x.1 == span)
                    {
                        if total_w > existing.2 {
                            existing.2 = total_w;
                        }
                    } else {
                        constraints.push((c, span, total_w));
                    }
                }
            }
            constraints.sort_by_key(|&(_, span, _)| span);

            let max_iter = col_count + constraints.len();
            for _ in 0..max_iter {
                let mut progress = false;
                for &(c, span, total_w) in &constraints {
                    let known_sum: f64 = (c..c + span).map(|i| col_widths[i]).sum();
                    let unknown_cols: Vec<usize> =
                        (c..c + span).filter(|&i| col_widths[i] == 0.0).collect();
                    if unknown_cols.len() == 1 {
                        let remaining = (total_w - known_sum).max(0.0);
                        col_widths[unknown_cols[0]] = remaining;
                        progress = true;
                    }
                }
                if !progress {
                    break;
                }
            }

            for &(c, span, total_w) in &constraints {
                let known_sum: f64 = (c..c + span).map(|i| col_widths[i]).sum();
                let unknown_cols: Vec<usize> =
                    (c..c + span).filter(|&i| col_widths[i] == 0.0).collect();
                if !unknown_cols.is_empty() {
                    let remaining = (total_w - known_sum).max(0.0);
                    let per_col = remaining / unknown_cols.len() as f64;
                    for i in unknown_cols {
                        col_widths[i] = per_col;
                    }
                }
            }

            // 병합 셀 제약이 이미 값이 있는 열들로만 구성되어도 총합이 더 클 수 있다.
            // 한컴은 이 경우 뒤쪽 열을 확장해 병합 셀 폭을 만족시킨다.
            for &(c, span, total_w) in &constraints {
                let known_sum: f64 = (c..c + span).map(|i| col_widths[i]).sum();
                let deficit = total_w - known_sum;
                if deficit > 0.5 {
                    let target_col = c + span - 1;
                    if target_col < col_widths.len() {
                        col_widths[target_col] += deficit;
                    }
                }
            }
        }

        // 3단계: 여전히 폭이 0인 열에 기본값 할당
        for c in 0..col_count {
            if col_widths[c] <= 0.0 {
                col_widths[c] = hwpunit_to_px(1800, self.dpi);
            }
        }
        let target_width = if table.common.width > 0 {
            hwpunit_to_px(table.common.width as i32, self.dpi)
        } else {
            0.0
        };
        if target_width > 0.0 {
            let current: f64 = col_widths.iter().sum();
            let residual = target_width - current;
            if residual > 0.5 {
                if let Some(last) = col_widths.last_mut() {
                    *last += residual;
                }
            }
        }
        col_widths
    }

    /// 행 높이 계산 (MeasuredTable 우선, 없으면 셀/병합/컨텐츠 기반)
    pub(crate) fn resolve_row_heights(
        &self,
        table: &crate::model::table::Table,
        col_count: usize,
        row_count: usize,
        measured_table: Option<&MeasuredTable>,
        styles: &ResolvedStyleSet,
        relaxed_pad: bool,
    ) -> Vec<f64> {
        self.resolve_row_heights_with_common_fit(
            table,
            col_count,
            row_count,
            measured_table,
            styles,
            true,
            relaxed_pad,
        )
    }

    fn resolve_row_heights_for_content(
        &self,
        table: &crate::model::table::Table,
        col_count: usize,
        row_count: usize,
        measured_table: Option<&MeasuredTable>,
        styles: &ResolvedStyleSet,
        relaxed_pad: bool,
    ) -> Vec<f64> {
        self.resolve_row_heights_with_common_fit(
            table,
            col_count,
            row_count,
            measured_table,
            styles,
            false,
            relaxed_pad,
        )
    }

    /// [Task #2211] 셀의 전 문단이 저장 LINE_SEG 를 보유하는지 — 보유 셀은
    /// 한컴이 저장 시 셀 h 를 콘텐츠에 맞춰 확정했으므로 행 성장 판정에서
    /// 저장 지오메트리를 그대로 신뢰한다 (#2112 계보). 합성 seg(tag bit31)는
    /// 저장으로 치지 않는다 — height_measurer 와 동일 술어.
    fn cell_has_stored_line_segs(cell: &crate::model::table::Cell) -> bool {
        !cell.paragraphs.is_empty()
            && cell
                .paragraphs
                .iter()
                .all(|p| !crate::renderer::para_has_no_stored_line_segs(p))
    }

    fn resolve_row_heights_with_common_fit(
        &self,
        table: &crate::model::table::Table,
        col_count: usize,
        row_count: usize,
        measured_table: Option<&MeasuredTable>,
        styles: &ResolvedStyleSet,
        fit_common_height: bool,
        relaxed_pad: bool,
    ) -> Vec<f64> {
        if let Some(rows) = crate::renderer::height_measurer::word_auto_table_row_heights(
            table, styles, self.dpi,
        ) {
            return rows;
        }
        if let Some(mt) = measured_table {
            let mut rh = mt.row_heights.clone();
            rh.resize(row_count, hwpunit_to_px(400, self.dpi));
            if fit_common_height {
                self.reclaim_stored_advance_shortfall(table, &mut rh);
                self.fit_row_heights_to_common_height(table, &mut rh);
            }
            return rh;
        }

        // 1단계: row_span==1인 셀에서 개별 행 높이 추출
        let mut row_heights = vec![0.0f64; row_count];
        for cell in &table.cells {
            if table.local_resize_cols.contains(&cell.col) {
                continue;
            }
            if cell.row_span == 1 && (cell.row as usize) < row_count {
                let r = cell.row as usize;
                if cell.height < 0x80000000 {
                    let h = hwpunit_to_px(cell.height as i32, self.dpi);
                    if h > row_heights[r] {
                        row_heights[r] = h;
                    }
                }
            }
        }

        // 1-b단계: 셀 내 실제 컨텐츠 높이 계산
        for cell in &table.cells {
            if table.local_resize_cols.contains(&cell.col) {
                continue;
            }
            if cell.row_span == 1 && (cell.row as usize) < row_count {
                let r = cell.row as usize;
                let (pad_left, pad_right, pad_top, pad_bottom) =
                    self.resolve_cell_padding(cell, table);

                // LINE_SEG의 line_height에 이미 셀 내 중첩 표 높이가 반영되어 있으므로
                // controls_height를 별도로 더하면 이중 계산됨
                // [Task #2211] 저장 LINE_SEG 보유 셀의 줄 흐름은 성장 판정에 pad 를
                // 더하지 않는다 — 한컴 저장 h 는 콘텐츠에 꽉 맞게 저장되며(빈 셀
                // lh=h), pad 가산 시 그런 행마다 +pad 상하합(주보 p1: 행당 +282HU)씩
                // 부풀어 하단이 절단된다. 개체 기반 지오메트리(Square bottom 등,
                // #1486 p19)와 LINE_SEG 부재(합성 줄) 셀은 pad 포함 유지.
                let required_height = if cell.text_direction != 0 {
                    // 세로쓰기: line_seg.segment_width가 열의 세로 길이
                    self.calc_vertical_cell_content_height(&cell.paragraphs) + pad_top + pad_bottom
                } else {
                    let cell_w_px = hwpunit_to_px(cell.width as i32, self.dpi);
                    let inner_width = (cell_w_px - pad_left - pad_right).max(0.0);
                    let (line_based, object_based) = self.calc_cell_paragraphs_content_parts(
                        &cell.paragraphs,
                        styles,
                        inner_width,
                    );
                    let line_req = if relaxed_pad && Self::cell_has_stored_line_segs(cell) {
                        line_based
                    } else {
                        line_based + pad_top + pad_bottom
                    };
                    let object_req = if object_based > 0.0 {
                        object_based + pad_top + pad_bottom
                    } else {
                        0.0
                    };
                    line_req.max(object_req)
                };
                if required_height > row_heights[r] {
                    row_heights[r] = required_height;
                }
            }
        }

        // 2단계: 병합 셀에서 미지 행 높이를 반복적으로 해결
        {
            let mut constraints: Vec<(usize, usize, f64)> = Vec::new();
            for cell in &table.cells {
                if table.local_resize_cols.contains(&cell.col) {
                    continue;
                }
                let r = cell.row as usize;
                let span = cell.row_span as usize;
                if span > 1 && r + span <= row_count && cell.height < 0x80000000 {
                    let total_h = hwpunit_to_px(cell.height as i32, self.dpi);
                    if let Some(existing) = constraints.iter_mut().find(|x| x.0 == r && x.1 == span)
                    {
                        if total_h > existing.2 {
                            existing.2 = total_h;
                        }
                    } else {
                        constraints.push((r, span, total_h));
                    }
                }
            }
            constraints.sort_by_key(|&(_, span, _)| span);
            let max_iter = row_count + constraints.len();
            for _ in 0..max_iter {
                let mut progress = false;
                for &(r, span, total_h) in &constraints {
                    let known_sum: f64 = (r..r + span).map(|i| row_heights[i]).sum();
                    let unknown_rows: Vec<usize> =
                        (r..r + span).filter(|&i| row_heights[i] == 0.0).collect();
                    if unknown_rows.len() == 1 {
                        let remaining = (total_h - known_sum).max(0.0);
                        row_heights[unknown_rows[0]] = remaining;
                        progress = true;
                    }
                }
                if !progress {
                    break;
                }
            }
            for &(r, span, total_h) in &constraints {
                let known_sum: f64 = (r..r + span).map(|i| row_heights[i]).sum();
                let unknown_rows: Vec<usize> =
                    (r..r + span).filter(|&i| row_heights[i] == 0.0).collect();
                if !unknown_rows.is_empty() {
                    let remaining = (total_h - known_sum).max(0.0);
                    let per_row = remaining / unknown_rows.len() as f64;
                    for i in unknown_rows {
                        row_heights[i] = per_row;
                    }
                }
            }
            // [#2291/#2237] 병합 셀 **선언** 높이가 걸친 행합을 초과하면 잔여를
            // 마지막 걸침 행에 가산한다 — 한글 관례 실측(연결맵 244×10 r183:
            // c3 rs=4 선언 217.8px vs 행합 201.3px, 한글 행 괘선 실측 r183 =
            // 39.8+16.5 = 56.3px 정확 일치). 종전에는 모든 행이 rs=1 선언으로
            // 채워진(미지 행 없음) 표에서 이 잔여가 지면에서 소실되어, rowspan
            // 중첩 문서가 한글보다 쪽당 +15% 조밀해졌다(연결맵 −35쪽의 지배
            // 성분). 콘텐츠 기반 확장(2-b)과 별개의 선언 기반 규칙이다.
            for &(r, span, total_h) in &constraints {
                let known_sum: f64 = (r..r + span).map(|i| row_heights[i]).sum();
                if total_h > known_sum + 0.5 {
                    row_heights[r + span - 1] += total_h - known_sum;
                }
            }
        }

        // 2-b단계: 병합 셀 컨텐츠 높이 > 결합 행 높이이면 마지막 행 확장
        for cell in &table.cells {
            if table.local_resize_cols.contains(&cell.col) {
                continue;
            }
            let r = cell.row as usize;
            let span = cell.row_span as usize;
            if span > 1 && r + span <= row_count {
                let (pad_left, pad_right, pad_top, pad_bottom) =
                    self.resolve_cell_padding(cell, table);
                let cell_w_px = hwpunit_to_px(cell.width as i32, self.dpi);
                let inner_width = (cell_w_px - pad_left - pad_right).max(0.0);
                // LINE_SEG의 line_height에 이미 셀 내 중첩 표 높이가 반영되어 있으므로
                // controls_height를 별도로 더하면 이중 계산됨
                // [Task #2211] 1-b 와 동일 — 저장 LINE_SEG 줄 흐름은 pad 미가산,
                // 개체 기반 지오메트리는 pad 가산 유지.
                let (line_based, object_based) =
                    self.calc_cell_paragraphs_content_parts(&cell.paragraphs, styles, inner_width);
                let line_req = if relaxed_pad && Self::cell_has_stored_line_segs(cell) {
                    line_based
                } else {
                    line_based + pad_top + pad_bottom
                };
                let object_req = if object_based > 0.0 {
                    object_based + pad_top + pad_bottom
                } else {
                    0.0
                };
                let required_height = line_req.max(object_req);
                let combined: f64 = (r..r + span).map(|i| row_heights[i]).sum();
                if required_height > combined {
                    let deficit = required_height - combined;
                    row_heights[r + span - 1] += deficit;
                }
            }
        }

        // 3단계: 높이 0인 행에 기본값
        for r in 0..row_count {
            if row_heights[r] <= 0.0 {
                row_heights[r] = hwpunit_to_px(400, self.dpi);
            }
        }
        if fit_common_height {
            self.fit_row_heights_to_common_height(table, &mut row_heights);
        }
        row_heights
    }

    /// [겹침] 저장 LINE_SEG 의 `textheight` 가 `vertsize` 보다 큰 줄은, 파일 자신이 그 줄에서
    /// `textheight + spacing` 만큼 내려가 다음 줄을 놓았다 — `vertpos` 사다리가 증거다
    /// (분만취약지 hwpx 제목줄 실측: vertsize=950 / textheight=1233 / spacing=368 인데 다음
    /// 줄 vertpos 는 +1601 = 1233+368). 렌더도 그 진행을 따르지만
    /// (`corrected_line_metrics_for_source` 가 글자크기x줄간격으로 1233 을 돌려준다), 셀
    /// 높이 측정(`height_measurer` 2-c)은 `vertsize` 만 더하므로 병합 셀이 그 차이만큼 짧게
    /// 잡힌다. 짧게 잡힌 몫은 바로 아래 `fit_row_heights_to_common_height` 에서 **마지막
    /// 행**으로 흘러가, 장식 테두리 표의 바닥 행(선언 283HU)이 부풀며 본문 마지막 줄을
    /// 덮었다 (분만취약지 40·75쪽 hwpx / 41·76쪽 hwp: 제목줄 5개 x (1233-950) = 1415HU
    /// 부족 -> 바닥 행 283HU -> 1698HU. 렌더 PDF 실측 확인).
    ///
    /// 그래서 그 몫을 **마지막 행으로 흘러갈 잔여 안에서만** 병합 셀의 마지막 걸침 행에
    /// 되돌린다. 행 합은 어차피 바로 뒤에서 선언 높이로 맞춰지므로 표 전체 높이와 `y_end`
    /// 는 그대로이고(조판·쪽수·넘침 불변), 바뀌는 것은 렌더 시 행 분배뿐이다.
    ///
    /// 코퍼스 97문서 전수 실측(2026-09-04): `textheight > vertsize` 인 저장 줄은 이
    /// 문서(hwp·hwpx 각 77줄)에만 있고 나머지 95문서는 0줄이라 그 밖에서는 항등이다.
    fn reclaim_stored_advance_shortfall(
        &self,
        table: &crate::model::table::Table,
        row_heights: &mut [f64],
    ) {
        let target = hwpunit_to_px(table.common.height as i32, self.dpi);
        if target <= 0.0 || row_heights.is_empty() {
            return;
        }
        let mut residual = target - row_heights.iter().sum::<f64>();
        if residual <= 0.5 {
            return;
        }
        let row_count = row_heights.len();
        for cell in &table.cells {
            let r = cell.row as usize;
            let span = cell.row_span as usize;
            if span < 2 || r + span > row_count || cell.text_direction != 0 {
                continue;
            }
            let extra: f64 = cell
                .paragraphs
                .iter()
                .filter(|p| !p.text.is_empty())
                .flat_map(|p| p.line_segs.iter())
                .filter(|ls| ls.tag & 0x8000_0000 == 0 && ls.text_height > ls.line_height)
                .map(|ls| hwpunit_to_px(ls.text_height - ls.line_height, self.dpi))
                .sum();
            let give = extra.min(residual);
            if give > 0.0 {
                row_heights[r + span - 1] += give;
                residual -= give;
                if residual <= 0.5 {
                    return;
                }
            }
        }
    }

    fn fit_row_heights_to_common_height(
        &self,
        table: &crate::model::table::Table,
        row_heights: &mut [f64],
    ) {
        if row_heights.is_empty() {
            return;
        }
        let target_height = if table.common.height > 0 {
            hwpunit_to_px(table.common.height as i32, self.dpi)
        } else {
            0.0
        };
        if target_height > 0.0 {
            let current: f64 = row_heights.iter().sum();
            let residual = target_height - current;
            if residual > 0.5 {
                if let Some(last) = row_heights.last_mut() {
                    *last += residual;
                }
            }
        }
    }

    /// 셀 문단들의 콘텐츠 높이 합산 (spacing + line_height + line_spacing)
    pub(crate) fn calc_cell_paragraphs_content_height(
        &self,
        paragraphs: &[Paragraph],
        styles: &ResolvedStyleSet,
        cell_inner_width_px: f64,
    ) -> f64 {
        let (line_based, object_based) =
            self.calc_cell_paragraphs_content_parts(paragraphs, styles, cell_inner_width_px);
        line_based.max(object_based)
    }

    /// [Task #2211] 셀 콘텐츠 높이를 (줄 기반, 개체 기반)으로 분리 반환.
    /// 행 성장 판정에서 저장 LINE_SEG 줄 흐름은 pad 미가산, 개체(중첩 표·
    /// TopAndBottom flow·Square bottom) 지오메트리는 pad 가산이 한컴 정합 —
    /// 두 축의 pad 취급이 다르다 (#1486 p19 Square 그림 캘리브레이션).
    pub(crate) fn calc_cell_paragraphs_content_parts(
        &self,
        paragraphs: &[Paragraph],
        styles: &ResolvedStyleSet,
        cell_inner_width_px: f64,
    ) -> (f64, f64) {
        let cell_para_count = paragraphs.len();
        let line_based_height: f64 = paragraphs
            .iter()
            .enumerate()
            .map(|(pidx, p)| {
                let mut comp = compose_paragraph(p);
                // [Task #671] line_segs 비어 있는 셀 paragraph 의 단일 ComposedLine
                // 압축 결과를 셀 가용 너비에 맞춰 다중 ComposedLine 으로 재분할.
                // 측정/렌더링 일관성 보장 (table_layout.rs:1226 의 렌더링 경로와 동일).
                crate::renderer::composer::recompose_for_cell_width(
                    &mut comp,
                    p,
                    cell_inner_width_px,
                    styles,
                );
                self.calc_para_lines_height(
                    &comp.lines,
                    p,
                    self.is_hwp3_variant.get() && p.line_segs.is_empty() && !p.text.is_empty(),
                    !p.line_segs.is_empty(),
                    pidx,
                    cell_para_count,
                    styles.para_styles.get(p.para_shape_id as usize),
                    styles,
                )
            })
            .sum();
        let object_based = self
            .calc_nested_controls_bottom_height(paragraphs, styles)
            .max(self.calc_non_inline_controls_flow_height(paragraphs))
            .max(self.calc_cell_wrap_objects_bottom_height(paragraphs));
        (line_based_height, object_based)
    }

    /// pre-composed 문단들의 콘텐츠 높이 합산 (compose 생략)
    pub(crate) fn calc_composed_paras_content_height(
        &self,
        composed_paras: &[ComposedParagraph],
        paragraphs: &[Paragraph],
        styles: &ResolvedStyleSet,
    ) -> f64 {
        let cell_para_count = paragraphs.len();
        composed_paras
            .iter()
            .zip(paragraphs.iter())
            .enumerate()
            .map(|(pidx, (comp, para))| {
                self.calc_para_lines_height(
                    &comp.lines,
                    para,
                    self.is_hwp3_variant.get()
                        && para.line_segs.is_empty()
                        && !para.text.is_empty(),
                    !para.line_segs.is_empty(),
                    pidx,
                    cell_para_count,
                    styles.para_styles.get(para.para_shape_id as usize),
                    styles,
                )
            })
            .sum()
    }

    /// 단일 문단의 줄 높이 합산 (공통 로직)
    ///
    /// [Task #674] line_height 측정에 corrected_line_height 보정 적용.
    /// line_segs 부재 paragraph 의 fallback line_height (400 HU = 5.33 px) 가
    /// max_fs 보다 작은 경우 ParaShape 의 line_spacing_type + line_spacing 으로
    /// 보정. height_measurer.rs:570-587 와 동일 로직 — 측정/layout 일관성 보장.
    /// [#2112] `trust_stored_lh`: 실제 저장 LINE_SEG 를 보유한 문단은 저장 줄높이를
    /// 그대로 신뢰한다. 한글은 압축 줄높이(lh < 글자크기)를 저장값대로 렌더하는데,
    /// #674 보정(fs×줄간격% 대체)이 저장 줄에도 적용되어 셀 행높이가 부풀었다
    /// (39607: 행별 +3.8~+76.8px, 표 합계 +335.5px → 다쪽 표 쪽수 밀림).
    /// 보정은 line_segs 부재 폴백(400HU 합성 줄, #671/#674 원 목적)에만 유지.
    pub(super) fn calc_para_lines_height(
        &self,
        lines: &[crate::renderer::composer::ComposedLine],
        para: &Paragraph,
        hwp3_variant_synthetic: bool,
        trust_stored_lh: bool,
        pidx: usize,
        total_para_count: usize,
        para_style: Option<&crate::renderer::style_resolver::ResolvedParaStyle>,
        styles: &ResolvedStyleSet,
    ) -> f64 {
        let is_last_para = pidx + 1 == total_para_count;
        let spacing_before = if pidx > 0 {
            para_style.map(|s| s.spacing_before).unwrap_or(0.0)
        } else {
            0.0
        };
        let spacing_after = if !is_last_para {
            para_style.map(|s| s.spacing_after).unwrap_or(0.0)
        } else {
            0.0
        };
        if lines.is_empty() {
            // [#2169] NO_LS 순수 빈 문단 = em 줄박스 (한글 공식).
            let h = if crate::renderer::para_has_no_stored_line_segs(para)
                && para.controls.is_empty()
            {
                let fs = para
                    .char_shapes
                    .first()
                    .and_then(|cs| styles.char_styles.get(cs.char_shape_id as usize))
                    .map(|cs| cs.font_size)
                    .unwrap_or(0.0);
                if fs <= 0.0 {
                    hwpunit_to_px(400, self.dpi)
                } else if is_last_para {
                    fs
                } else {
                    match para_style {
                        Some(ps) => crate::renderer::corrected_line_height(
                            hwpunit_to_px(400, self.dpi),
                            fs,
                            ps.line_spacing_type,
                            ps.line_spacing,
                        ),
                        None => fs,
                    }
                }
            } else {
                hwpunit_to_px(400, self.dpi)
            };
            spacing_before + h + spacing_after
        } else {
            let cell_ls_val = para_style.map(|s| s.line_spacing).unwrap_or(160.0);
            let cell_ls_type = para_style
                .map(|s| s.line_spacing_type)
                .unwrap_or(crate::model::style::LineSpacingType::Percent);
            let line_count = lines.len();
            let lines_total: f64 = lines
                .iter()
                .enumerate()
                .map(|(i, line)| {
                    let raw_lh = hwpunit_to_px(line.line_height, self.dpi);
                    let max_fs = line
                        .runs
                        .iter()
                        .map(|r| {
                            styles
                                .char_styles
                                .get(r.char_style_id as usize)
                                .map(|cs| cs.font_size)
                                .unwrap_or(0.0)
                        })
                        .fold(0.0f64, f64::max);
                    // [#2169] NO_LS 순수 빈 문단 — 문단 char shape fs 폴백 (em 줄박스).
                    let max_fs = if max_fs <= 0.0
                        && crate::renderer::para_has_no_stored_line_segs(para)
                        && para.controls.is_empty()
                    {
                        para.char_shapes
                            .first()
                            .and_then(|cs| styles.char_styles.get(cs.char_shape_id as usize))
                            .map(|cs| cs.font_size)
                            .unwrap_or(0.0)
                    } else {
                        max_fs
                    };
                    let is_cell_last_line = is_last_para && i + 1 == line_count;
                    let h = if trust_stored_lh {
                        raw_lh
                    } else {
                        // [#2150/#2148] 셀 마지막 줄 em 공식 — #2195 축 정합 세트로
                        // 정식화됨 (종전 "[정식화 보류]" 주석은 stage3 실험기 잔재).
                        // [#2070] NO_LS 단일 문단·단일 줄 셀 = em — 한글은 1줄 셀에서
                        // 줄간격(Percent/Fixed)을 완전 무시 (fixed_ladder 실측).
                        crate::renderer::corrected_line_height_for_variant_synthetic(
                            raw_lh,
                            max_fs,
                            cell_ls_type,
                            cell_ls_val,
                            hwp3_variant_synthetic || is_cell_last_line,
                        )
                    };
                    if !is_cell_last_line {
                        h + hwpunit_to_px(line.line_spacing, self.dpi)
                    } else {
                        h
                    }
                })
                .sum();
            spacing_before + lines_total + spacing_after
        }
    }

    /// 세로쓰기 셀의 콘텐츠 높이 계산
    /// 세로쓰기에서 line_seg.segment_width = 열의 세로 길이 (HWPUNIT)
    /// 셀 높이 = 최대 segment_width
    fn calc_vertical_cell_content_height(&self, paragraphs: &[Paragraph]) -> f64 {
        let mut max_seg_height: f64 = 0.0;
        for para in paragraphs {
            for ls in &para.line_segs {
                let h = hwpunit_to_px(ls.segment_width, self.dpi);
                if h > max_seg_height {
                    max_seg_height = h;
                }
            }
        }
        if max_seg_height <= 0.0 {
            // fallback: 기본 높이
            hwpunit_to_px(400, self.dpi)
        } else {
            max_seg_height
        }
    }

    /// 셀 패딩 계산
    pub(crate) fn resolve_cell_padding(
        &self,
        cell: &crate::model::table::Cell,
        table: &crate::model::table::Table,
    ) -> (f64, f64, f64, f64) {
        self.resolve_cell_padding_for_context(cell, table, false)
    }

    fn resolve_cell_padding_for_context(
        &self,
        cell: &crate::model::table::Cell,
        table: &crate::model::table::Table,
        allow_saved_small_cell_margin: bool,
    ) -> (f64, f64, f64, f64) {
        // HWP 스펙: aim(apply_inner_margin)=true → cell.padding,
        //           aim=false → table.padding 우선.
        // 한컴은 aim=false일 때 cell.padding 원값을 파일에 보존하더라도 렌더에는 쓰지 않는다.
        // aim=true에서는 0mm도 사용자가 지정한 셀 고유 안 여백으로 존중한다.
        // [#2195 stage50] 표 기본 전축 0 = 미지정 → 셀 pad (Cell::table_padding_unspecified).
        let table_pad_unspec = !cell.apply_inner_margin
            && crate::model::table::Cell::table_padding_unspecified(&table.padding);
        let use_cell_left = (table_pad_unspec && cell.padding.left < 2500)
            || Self::should_use_cell_padding_axis_for_context(
                cell,
                cell.padding.left,
                table.padding.left,
                allow_saved_small_cell_margin,
            );
        let use_cell_right = (table_pad_unspec && cell.padding.right < 2500)
            || Self::should_use_cell_padding_axis_for_context(
                cell,
                cell.padding.right,
                table.padding.right,
                allow_saved_small_cell_margin,
            );
        let use_cell_top = (table_pad_unspec && cell.padding.top < 2500)
            || Self::should_use_cell_padding_axis_for_context(
                cell,
                cell.padding.top,
                table.padding.top,
                allow_saved_small_cell_margin,
            );
        let use_cell_bottom = (table_pad_unspec && cell.padding.bottom < 2500)
            || Self::should_use_cell_padding_axis_for_context(
                cell,
                cell.padding.bottom,
                table.padding.bottom,
                allow_saved_small_cell_margin,
            );

        let pad_left = if use_cell_left {
            hwpunit_to_px(cell.padding.left as i32, self.dpi)
        } else {
            hwpunit_to_px(table.padding.left as i32, self.dpi)
        };
        let pad_right = if use_cell_right {
            hwpunit_to_px(cell.padding.right as i32, self.dpi)
        } else {
            hwpunit_to_px(table.padding.right as i32, self.dpi)
        };
        let pad_top = if use_cell_top {
            hwpunit_to_px(cell.padding.top as i32, self.dpi)
        } else {
            hwpunit_to_px(table.padding.top as i32, self.dpi)
        };
        let pad_bottom = if use_cell_bottom {
            hwpunit_to_px(cell.padding.bottom as i32, self.dpi)
        } else {
            hwpunit_to_px(table.padding.bottom as i32, self.dpi)
        };
        // [Task #501] 한컴 방어 로직 모방 — cell.padding.top + bottom 합산이
        // cell.height 자체를 초과하면 (mel-001 p2 셀[21]: pad=1700 HU 두 축, h=1280 HU)
        // 한컴은 자체 가드로 cell 안에 콘텐츠가 들어가도록 처리. cell.height 의 절반까지
        // 비례 축소 (HWP 스펙 외 한컴 동작 모방).
        let (pad_top, pad_bottom) = if cell.height < 0x80000000 {
            let cell_h_px = hwpunit_to_px(cell.height as i32, self.dpi);
            let total_v_pad = pad_top + pad_bottom;
            // [2026-09-05] 선언 셀높이가 첫 줄 상자(저장 lineseg lh)조차 못 담으면 그 선언은 권위가 없다 —
            // 한글은 행을 내용만큼 키우고 안여백을 깎지 않는다(측정기 required_height 의 `content ≤ cell_h`
            // 조건과 같은 뜻). 종전엔 무조건 깎아 분만취약지 sec2 첫 표 0행(선언 282HU=3.76px, 줄 950HU=12.67px,
            // 표 안여백 566×2)이 컷 산식에서 14.5px(측정기 27.8px)이 되어 typeset 제목행 예약·컷 조각 렌더가
            // 13.3px 과소했다(연속 쪽 4행 17줄 vs 한컴 16줄의 세 뿌리 중 하나). 저장 lineseg 없는 셀은 종전대로.
            let first_line_px = cell
                .paragraphs
                .iter()
                .filter_map(|p| p.line_segs.first())
                .find(|s| {
                    s.tag & crate::model::paragraph::LineSeg::TAG_IMPLEMENTATION_PROPERTY == 0
                        && s.line_height > 0
                })
                .map(|s| hwpunit_to_px(s.line_height, self.dpi));
            let declared_holds_text = first_line_px.is_none_or(|lh| lh <= cell_h_px);
            if cell_h_px > 0.0 && total_v_pad >= cell_h_px && declared_holds_text {
                let max_v_pad = cell_h_px * 0.5;
                let scale = max_v_pad / total_v_pad;
                (pad_top * scale, pad_bottom * scale)
            } else {
                (pad_top, pad_bottom)
            }
        } else {
            (pad_top, pad_bottom)
        };
        (pad_left, pad_right, pad_top, pad_bottom)
    }

    fn should_use_cell_padding_axis_for_context(
        cell: &crate::model::table::Cell,
        cell_padding: i16,
        table_padding: i16,
        allow_saved_small_cell_margin: bool,
    ) -> bool {
        // [Task #1785] 규칙 본체는 Cell::use_cell_padding_axis 로 이동 — height_measurer
        // 와 단일 출처 공유 (규칙이 갈리면 예약 높이와 실제 렌더가 어긋난다).
        cell.use_cell_padding_axis(cell_padding, table_padding, allow_saved_small_cell_margin)
    }

    /// 셀 텍스트가 오버플로우할 때 좌우 패딩을 축소하여 공간을 확보한다.
    /// composed 문단의 각 줄 텍스트 폭을 측정하여 최대값이 가용 폭을 초과하면
    /// 패딩을 비례 축소한다 (최소 1px 보장).
    ///
    /// [Task #617] 다중 줄(2 줄 이상) 단락이 있는 셀은 HWP 가 가용 폭에 자간을
    /// 분배·줄바꿈을 확정한 상태이므로 padding 을 보존한다 (자연 폭 추정으로
    /// 다시 깎으면 본문이 테두리에 닿는 시각 오류 발생 — exam_kor.hwp
    /// 16/27/36번 보기 박스). 단일 줄 셀(좁은 수치 셀에서 오버플로우 가능성
    /// 있음) 은 종전 휴리스틱으로 보호한다.
    pub(crate) fn shrink_cell_padding_for_overflow(
        &self,
        pad_left: f64,
        pad_right: f64,
        cell_w: f64,
        composed_paras: &[ComposedParagraph],
        paragraphs: &[Paragraph],
        styles: &ResolvedStyleSet,
        preserve_cell_padding: bool,
    ) -> (f64, f64) {
        // [#2279 axis B] 규칙 본체는 composer::shrunk_cell_horizontal_padding 로 이동 —
        // cut(cell_units)/mt(HeightMeasurer) 측정과 단일 출처 공유 (규칙이 갈리면
        // 측정 줄수와 실제 렌더 줄수가 어긋난다).
        crate::renderer::composer::shrunk_cell_horizontal_padding(
            pad_left,
            pad_right,
            cell_w,
            composed_paras,
            paragraphs,
            styles,
            preserve_cell_padding,
        )
    }

    /// 셀 배경 렌더링 (fill_color + pattern + gradient)
    pub(crate) fn render_cell_background(
        &self,
        tree: &mut PageRenderTree,
        cell_node: &mut RenderNode,
        border_style: Option<&crate::renderer::style_resolver::ResolvedBorderStyle>,
        cell_x: f64,
        cell_y: f64,
        cell_w: f64,
        cell_h: f64,
        bin_data_content: &[BinDataContent],
    ) {
        let fill_color = border_style.and_then(|bs| bs.fill_color);
        let pattern = border_style.and_then(|bs| bs.pattern);
        let gradient = border_style.and_then(|bs| bs.gradient.clone());
        if fill_color.is_some() || gradient.is_some() || pattern.is_some() {
            let rect_id = tree.next_id();
            let rect_node = RenderNode::new(
                rect_id,
                RenderNodeType::Rectangle(RectangleNode::new(
                    0.0,
                    ShapeStyle {
                        fill_color,
                        pattern,
                        stroke_color: None,
                        stroke_width: 0.0,
                        ..Default::default()
                    },
                    gradient,
                )),
                BoundingBox::new(cell_x, cell_y, cell_w, cell_h),
            );
            cell_node.children.push(rect_node);
        }
        // [Task #429] image fill 처리 — zone 처리와 동일 패턴
        if let Some(img_fill) = border_style.and_then(|bs| bs.image_fill.as_ref()) {
            if let Some(img_content) =
                crate::renderer::layout::find_bin_data(bin_data_content, img_fill.bin_data_id)
            {
                // HWPX TOTAL table backgrounds match HWP's fitted image mode.
                let fill_mode = match img_fill.fill_mode {
                    crate::model::style::ImageFillMode::Total => {
                        crate::model::style::ImageFillMode::FitToSize
                    }
                    mode => mode,
                };
                let img_id = tree.next_id();
                let img_node = RenderNode::new(
                    img_id,
                    RenderNodeType::Image(ImageNode {
                        fill_mode: Some(fill_mode),
                        brightness: img_fill.brightness,
                        contrast: img_fill.contrast,
                        effect: img_fill.effect,
                        ..ImageNode::new(img_fill.bin_data_id, Some(img_content.data.load()))
                    }),
                    BoundingBox::new(cell_x, cell_y, cell_w, cell_h),
                );
                cell_node.children.push(img_node);
            }
        }
    }

    /// 표 수평 위치 결정
    pub(crate) fn compute_table_x_position(
        &self,
        table: &crate::model::table::Table,
        table_width: f64,
        col_area: &LayoutRect,
        depth: usize,
        host_alignment: Alignment,
        host_margin_left: f64,
        host_margin_right: f64,
        inline_x_override: Option<f64>,
        paper_width: Option<f64>,
    ) -> f64 {
        if let Some(ix) = inline_x_override {
            // inline_x_override: 外部(テキストフロー)で既に正しい位置が計算済み
            // TAC表のh_offsetはテキストフロー位置には不要 (非TAC表のみ加算)
            if table.common.treat_as_char {
                ix
            } else {
                let h_offset = hwpunit_to_px(table.common.horizontal_offset as i32, self.dpi);
                ix + h_offset
            }
        } else if depth == 0 && table.common.treat_as_char {
            // 글자처럼 취급(treat_as_char)
            // TAC 표의 위치는 텍스트 플로우에 의해 결정되므로 h_offset 미적용
            let ref_x = col_area.x + host_margin_left;
            let ref_w = col_area.width - host_margin_left - host_margin_right;
            match host_alignment {
                Alignment::Center | Alignment::Distribute => {
                    ref_x + (ref_w - table_width).max(0.0) / 2.0
                }
                Alignment::Right => ref_x + (ref_w - table_width).max(0.0),
                _ => ref_x,
            }
        } else if depth == 0 {
            // 표 자체 위치 속성
            let horz_rel_to = table.common.horz_rel_to;
            let horz_align = table.common.horz_align;
            let h_offset = hwpunit_to_px(table.common.horizontal_offset as i32, self.dpi);
            let (ref_x, ref_w) = match horz_rel_to {
                HorzRelTo::Paper => {
                    let paper_w = paper_width.unwrap_or({
                        // fallback: col_area 기반 추정 (paper_width 미전달 시)
                        if table_width > col_area.width {
                            col_area.x * 2.0 + table_width
                        } else {
                            col_area.x * 2.0 + col_area.width
                        }
                    });
                    (0.0, paper_w)
                }
                HorzRelTo::Page => {
                    // Task #347: 본문 영역(body_area) 기준. 미설정 시 col_area 폴백.
                    let body = self.current_body_area.get();
                    if body.2 > 0.0 {
                        (body.0, body.2)
                    } else {
                        (col_area.x, col_area.width)
                    }
                }
                HorzRelTo::Para => (
                    col_area.x + host_margin_left,
                    col_area.width - host_margin_left,
                ),
                _ => (col_area.x, col_area.width),
            };
            match horz_align {
                HorzAlign::Left | HorzAlign::Inside => ref_x + h_offset,
                HorzAlign::Center => ref_x + (ref_w - table_width).max(0.0) / 2.0 + h_offset,
                // Task #347: picture_footnote.rs:185와 동일하게 - h_offset (오른쪽 끝에서 안쪽으로 오프셋).
                HorzAlign::Right | HorzAlign::Outside => {
                    ref_x + (ref_w - table_width).max(0.0) - h_offset
                }
            }
        } else {
            // 중첩 표: outer_margin_left 적용 + host_alignment에 따라 셀 내에서 정렬
            let om_left = hwpunit_to_px(table.outer_margin_left as i32, self.dpi);
            let area_x = col_area.x + om_left;
            let area_w = (col_area.width - om_left).max(0.0);
            match host_alignment {
                Alignment::Center | Alignment::Distribute => {
                    area_x + (area_w - table_width).max(0.0) / 2.0
                }
                Alignment::Right => area_x + (area_w - table_width).max(0.0),
                _ => area_x,
            }
        }
    }

    /// 표 세로 위치 결정 (text_wrap + v_offset + 캡션)
    fn compute_table_y_position(
        &self,
        table: &crate::model::table::Table,
        table_height: f64,
        y_start: f64,
        col_area: &LayoutRect,
        depth: usize,
        caption_height: f64,
        caption_spacing: f64,
        para_y: Option<f64>,
        allow_para_top_bleed: bool,
    ) -> f64 {
        let table_treat_as_char = table.common.treat_as_char;
        let table_text_wrap = if depth == 0 {
            table.common.text_wrap
        } else {
            crate::model::shape::TextWrap::Square
        };

        if depth == 0
            && !table_treat_as_char
            && matches!(
                table_text_wrap,
                crate::model::shape::TextWrap::TopAndBottom
                    | crate::model::shape::TextWrap::BehindText
                    | crate::model::shape::TextWrap::InFrontOfText
            )
        {
            // 자리차지(1) / 글뒤로(2) / 글앞으로(3): v_offset 기반 절대 위치

            let v_offset = hwpunit_to_px(table.common.vertical_offset as i32, self.dpi);
            // 문단 기준일 때 para_y 사용 (같은 문단의 여러 표가 동일 기준점 공유)
            let anchor_y = para_y.unwrap_or(y_start);
            // bit 13: VertRelTo가 'para'일 때 본문 영역으로 제한

            let page_h_approx = col_area.y * 2.0 + col_area.height;
            let vert_rel_to = table.common.vert_rel_to;
            // Task #297: Page는 본문 영역(body area) 기준, Paper는 용지 전체 기준
            // (HWP 스펙: Page=쪽 본문, Paper=용지 전체). 바탕쪽 문맥에서는
            // col_area = paper_area이므로 두 경로 결과가 동일하여 회귀 없음.
            let (ref_y, ref_h) = match vert_rel_to {
                crate::model::shape::VertRelTo::Page => {
                    // Task #347: 본문 영역(body_area) 기준. 미설정 시 col_area 폴백.
                    let body = self.current_body_area.get();
                    if body.3 > 0.0 {
                        (body.1, body.3)
                    } else {
                        (col_area.y, col_area.height)
                    }
                }
                crate::model::shape::VertRelTo::Para => {
                    (anchor_y, col_area.height - (anchor_y - col_area.y).max(0.0))
                }
                crate::model::shape::VertRelTo::Paper => (0.0, page_h_approx),
            };
            // Top 캡션: 표 위치를 캡션 높이만큼 아래로 이동
            let caption_top_offset = if let Some(ref cap) = table.caption {
                use crate::model::shape::CaptionDirection;
                if matches!(cap.direction, CaptionDirection::Top) {
                    caption_height
                        + if caption_height > 0.0 {
                            caption_spacing
                        } else {
                            0.0
                        }
                } else {
                    0.0
                }
            } else {
                0.0
            };
            let vert_align = table.common.vert_align;
            // [Task #898] Paper-relative 표는 v_offset 이 외곽 박스 (outer_margin 포함) 기준이므로
            // 가시 표 상단 = v_offset + outer_margin_top. 한컴 PDF (exam_math.hwp 바탕쪽 쪽번호 박스) 정합.
            let om_top_px = if matches!(vert_rel_to, crate::model::shape::VertRelTo::Paper) {
                hwpunit_to_px(table.outer_margin_top as i32, self.dpi)
            } else {
                0.0
            };
            let om_bottom_px = if matches!(vert_rel_to, crate::model::shape::VertRelTo::Paper) {
                hwpunit_to_px(table.outer_margin_bottom as i32, self.dpi)
            } else {
                0.0
            };
            let raw_y = match vert_align {
                crate::model::shape::VertAlign::Top | crate::model::shape::VertAlign::Inside => {
                    ref_y + v_offset + caption_top_offset + om_top_px
                }
                crate::model::shape::VertAlign::Center => {
                    ref_y + (ref_h - table_height) / 2.0 + v_offset + caption_top_offset
                }
                crate::model::shape::VertAlign::Bottom
                | crate::model::shape::VertAlign::Outside => {
                    ref_y + ref_h - table_height - v_offset + caption_top_offset - om_bottom_px
                }
            };
            // Para 기준 + bit 13: 본문 영역으로 제한
            // 앞선 표/텍스트가 차지한 영역(y_start) 아래로 밀어내고, 본문 영역 내로 클램핑
            // Task #347: TopAndBottom 만 y_start 이하로 밀어냄. 글뒤로(BehindText) /
            // 글앞으로(InFrontOfText) 표는 절대 위치 오버레이이므로 push-down 미적용.
            if matches!(vert_rel_to, crate::model::shape::VertRelTo::Para) {
                let body_top = col_area.y;
                let body_bottom = col_area.y + col_area.height - table_height;
                let declared_height = hwpunit_to_px(table.common.height as i32, self.dpi).max(0.0);
                let allow_rowbreak_object_bottom_bleed =
                    matches!(table.page_break, TablePageBreak::RowBreak)
                        && !table.common.treat_as_char
                        && table.row_count == 1
                        && table.col_count == 1
                        && table.cells.len() == 1
                        && signed_hwpunit(table.common.vertical_offset) <= 0
                        && declared_height > 0.0
                        && table_height
                            > declared_height + ROWBREAK_OBJECT_BOTTOM_BLEED_TOLERANCE_PX;
                let pushed =
                    if matches!(table_text_wrap, crate::model::shape::TextWrap::TopAndBottom) {
                        raw_y.max(y_start)
                    } else {
                        raw_y
                    };
                let min_y = if allow_para_top_bleed && v_offset < 0.0 {
                    body_top + v_offset
                } else {
                    body_top
                };
                if allow_rowbreak_object_bottom_bleed {
                    pushed.max(min_y)
                } else {
                    pushed.clamp(min_y, body_bottom.max(min_y))
                }
            } else {
                raw_y
            }
        } else if depth == 0 {
            let v_offset = if table_treat_as_char {
                hwpunit_to_px(table.common.vertical_offset as i32, self.dpi)
            } else {
                0.0
            };
            if let Some(ref caption) = table.caption {
                use crate::model::shape::CaptionDirection;
                if matches!(caption.direction, CaptionDirection::Top) {
                    y_start + caption_height + caption_spacing + v_offset
                } else {
                    y_start + v_offset
                }
            } else {
                y_start + v_offset
            }
        } else {
            // 중첩 표: outer_margin_top 적용
            let om_top = hwpunit_to_px(table.outer_margin_top as i32, self.dpi);
            y_start + om_top
        }
    }

    /// [Task #2089] 가로쓰기 셀 본문 배치 — 셀 문단/TAC/수식/중첩표 방출.
    /// 원본 무변경 통이동 (탈출은 전부 내부 루프 소속).
    #[allow(clippy::too_many_arguments)]
    fn layout_horizontal_cell_paragraphs(
        &self,
        tree: &mut PageRenderTree,
        table_node: &mut RenderNode,
        cell_node: &mut RenderNode,
        cell: &crate::model::table::Cell,
        composed_paras: &[ComposedParagraph],
        table: &crate::model::table::Table,
        styles: &ResolvedStyleSet,
        bin_data_content: &[BinDataContent],
        table_meta: Option<(usize, usize)>,
        enclosing_cell_ctx: &Option<CellContext>,
        row_filter: Option<(usize, usize)>,
        row_y: &[f64],
        effective_valign: VerticalAlign,
        saved_flow: Option<&NestedCellSavedFlow>,
        v: HorizontalCellVars,
    ) {
        let HorizontalCellVars {
            cell_idx,
            r,
            cell_y,
            cell_h,
            content_cell_y,
            pad_top,
            inner_x,
            inner_width,
            inner_height,
            text_y_start,
            use_top_vpos_anchor,
            trust_stored_cell_flow,
            has_nested_table,
            section_index,
            outline_numbering_id,
            depth,
            clamp_header_negative_para_offset,
            inline_table_flow_y_shift,
        } = v;
        let inner_area = LayoutRect {
            x: inner_x,
            y: text_y_start,
            width: inner_width,
            height: inner_height,
        };

        // 셀 내 문단 + 컨트롤 통합 레이아웃
        let mut para_y = text_y_start;
        let mut has_preceding_text = false;
        for (cp_idx, (composed, para)) in composed_paras
            .iter()
            .zip(cell.paragraphs.iter())
            .enumerate()
        {
            let cell_context = if let Some(ref ctx) = enclosing_cell_ctx {
                let mut new_ctx = ctx.clone();
                if let Some(last) = new_ctx.path.last_mut() {
                    last.cell_index = cell_idx;
                    last.cell_para_index = cp_idx;
                    last.text_direction = cell.text_direction;
                }
                Some(new_ctx)
            } else {
                table_meta.map(|(pi, ci)| CellContext {
                    parent_para_index: pi,
                    path: vec![CellPathEntry {
                        control_index: ci,
                        cell_index: cell_idx,
                        cell_para_index: cp_idx,
                        text_direction: cell.text_direction,
                    }],
                })
            };

            let has_table_ctrl = para.controls.iter().any(|c| matches!(c, Control::Table(_)));
            // [Task #573] inline TAC 표(treat_as_char=true) 와 block 표(treat_as_char=false)
            // 를 분리. 인라인 TAC 표가 있는 셀 paragraph 의 surrounding text (예: "ㄷ. ",
            // "이다.") 가 layout_composed_paragraph 호출 미진입으로 미렌더되던 결함 정정.
            // block 표는 별도 layout_table 호출로 배치되므로 텍스트 흐름 외부 — 기존
            // ELSE 분기 로직 유지. inline TAC 표는 layout_composed_paragraph 의 run_tacs
            // 에서 텍스트와 함께 배치되어야 함.
            let has_block_table_ctrl = para
                .controls
                .iter()
                .any(|c| matches!(c, Control::Table(t) if !t.common.treat_as_char));

            // HWP/HWPX가 셀 내부 문단의 LINE_SEG.vpos를 제공하는 경우에는
            // 누적 y 대신 그 절대 위치를 우선한다. 조직도형 표처럼 셀 하나에
            // 여러 짧은 문단이 있고 paraPr spacing/lineSpacing이 함께 지정된
            // 문서는 한컴이 각 문단 top을 vpos로 고정해 둔다. 누적 y만 쓰면
            // spacing_before가 중복되거나 음수 line_spacing이 누적되어 줄 위치가
            // 점점 어긋난다.
            let use_saved_cell_para_vpos = use_top_vpos_anchor
                || trust_stored_cell_flow
                || has_initial_tac_shape_host(&cell.paragraphs);
            let continuation = saved_flow
                .and_then(|flow| flow.continuation)
                .filter(|&(para_index, line_index, _)| {
                    para_index == cp_idx
                        && !has_nested_table
                        && para.controls.is_empty()
                        && composed.lines.len() == para.line_segs.len()
                        && composed.lines.get(line_index).is_some_and(|line| {
                            let text_start = para.line_segs[line_index].text_start;
                            let (char_start, _) =
                                crate::renderer::composer::utf16_range_to_text_range(
                                    &para.char_offsets,
                                    text_start,
                                    text_start,
                                    para.text.chars().count(),
                                );
                            line.char_start == char_start
                                && line.runs.iter().any(|run| !run.text.trim().is_empty())
                        })
                });
            let start_line = continuation.map_or(0, |(_, line_index, _)| line_index);
            if let Some((_, _, vpos)) = continuation {
                // The saved restart is inside this paragraph. Anchor its first
                // visible line directly and let the renderer keep its original index.
                para_y = content_cell_y + pad_top + hwpunit_to_px(vpos, self.dpi);
            } else if use_saved_cell_para_vpos && !has_nested_table {
                if let Some(first_seg) = para.line_segs.first() {
                    if first_seg.vertical_pos >= 0 {
                        let spacing_before = styles
                            .para_styles
                            .get(para.para_shape_id as usize)
                            .map(|s| s.spacing_before)
                            .unwrap_or(0.0);
                        // [nest2 2026-08-31] 되감긴 저장 vpos 는 **펴서** 앵커한다.
                        // 되감김 증언이 없는 셀(대다수)은 `None` 이라 원시 vpos 그대로다.
                        let anchor_vpos = saved_flow
                            .and_then(|flow| flow.paragraph_tops.get(cp_idx).copied())
                            .filter(|v| *v >= 0)
                            .unwrap_or(first_seg.vertical_pos);
                        let anchored_y = cell_para_line_anchor_y(
                            text_y_start,
                            content_cell_y,
                            pad_top,
                            anchor_vpos,
                            self.dpi,
                            use_top_vpos_anchor,
                        );
                        // layout_composed_paragraph()가 spacing_before를 더하므로
                        // 호출 전에 그 값을 빼서 최종 line top이 vpos와 일치하게 한다.
                        para_y = anchored_y - spacing_before;
                    }
                }
            }

            let para_y_before_compose = para_y;

            // 줄별 TAC 컨트롤 너비 합산: 각 TAC가 속한 줄을 판별하여 줄별 최대 너비 계산
            let tac_line_widths: Vec<f64> = {
                // 줄별 너비 합산 벡터
                let mut line_widths = vec![0.0f64; composed.lines.len().max(1)];
                for ctrl in &para.controls {
                    let (is_tac, w) = match ctrl {
                        Control::Picture(pic) if pic.common.treat_as_char => {
                            (true, hwpunit_to_px(pic.common.width as i32, self.dpi))
                        }
                        Control::Shape(shape) if shape.common().treat_as_char => {
                            (true, hwpunit_to_px(shape.common().width as i32, self.dpi))
                        }
                        Control::Equation(eq) => {
                            (true, hwpunit_to_px(eq.common.width as i32, self.dpi))
                        }
                        Control::Table(t) if t.common.treat_as_char => {
                            (true, hwpunit_to_px(t.common.width as i32, self.dpi))
                        }
                        _ => (false, 0.0),
                    };
                    if !is_tac {
                        continue;
                    }
                    // 줄이 1개이면 무조건 0번 줄
                    if composed.lines.len() <= 1 {
                        line_widths[0] += w;
                    } else {
                        // 아직 줄 분배 전이므로 순서대로 채워넣기:
                        // 현재 줄 너비 + 이 컨트롤 너비 > 셀 너비이면 다음 줄로
                        let mut placed = false;
                        for lw in line_widths.iter_mut() {
                            if *lw == 0.0 || *lw + w <= inner_width + 0.5 {
                                *lw += w;
                                placed = true;
                                break;
                            }
                        }
                        if !placed {
                            if let Some(last) = line_widths.last_mut() {
                                *last += w;
                            }
                        }
                    }
                }
                line_widths
            };
            let total_inline_width: f64 = tac_line_widths.iter().cloned().fold(0.0f64, f64::max);

            if !has_block_table_ctrl {
                let is_last_para = cp_idx + 1 == composed_paras.len();
                // 분할 중첩 표: 셀 하단을 초과하는 줄은 렌더링하지 않음
                let end_line = if row_filter.is_some() {
                    let cell_bottom = cell_y + cell_h;
                    let mut sim_y = para_y;
                    let mut fit = composed.lines.len();
                    for (li, line) in composed.lines.iter().enumerate().skip(start_line) {
                        let lh = hwpunit_to_px(line.line_height, self.dpi);
                        if sim_y + lh > cell_bottom + 0.5 {
                            fit = li;
                            break;
                        }
                        sim_y += lh + hwpunit_to_px(line.line_spacing, self.dpi);
                    }
                    fit
                } else {
                    composed.lines.len()
                };
                let numbered_comp = if start_line == 0 && end_line > 0 {
                    self.apply_paragraph_numbering(
                        Some(composed),
                        para,
                        styles,
                        outline_numbering_id,
                    )
                } else {
                    None
                };
                let composed_for_layout = numbered_comp.as_ref().unwrap_or(composed);
                para_y = self.layout_composed_paragraph(
                    tree,
                    cell_node,
                    composed_for_layout,
                    styles,
                    &inner_area,
                    para_y,
                    start_line,
                    end_line,
                    section_index,
                    cp_idx,
                    cell_context.clone(),
                    !use_top_vpos_anchor,
                    is_last_para,
                    0.0,
                    None,
                    Some(para),
                    Some(bin_data_content),
                    None, // 셀 컨텍스트 — wrap zone 무관
                );

                let has_visible_text = composed
                    .lines
                    .iter()
                    .any(|line| line.runs.iter().any(|run| !run.text.trim().is_empty()));
                if has_visible_text {
                    has_preceding_text = true;
                }
            } else {
                // has_table_ctrl: 표가 포함된 문단
                // LINE_SEG vpos가 문단 위치를 정확히 지정하므로,
                // 추가 spacing 없이 para_y를 그대로 사용.
                // (leading spacing은 LINE_SEG vpos에 이미 반영되어 있음)
            }

            let para_alignment = styles
                .para_styles
                .get(para.para_shape_id as usize)
                .map(|s| s.alignment)
                .unwrap_or(Alignment::Left);
            // [Task #548] paragraph margin_left + first-line indent 를 inline shape
            // 위치에 반영. paragraph_layout 텍스트 경로와 동일한 effective_margin_left
            // 산식을 적용해 텍스트와 shape 위치 일관성 보장.
            let para_margin_left_px = styles
                .para_styles
                .get(para.para_shape_id as usize)
                .map(|s| s.margin_left)
                .unwrap_or(0.0);
            let para_indent_px = styles
                .para_styles
                .get(para.para_shape_id as usize)
                .map(|s| s.indent)
                .unwrap_or(0.0);

            let mut prev_tac_text_pos: usize = 0;
            // LINE_SEG 기반 줄별 TAC 이미지 배치를 위한 상태
            // 빈 문단(runs 없음)에서 TAC 컨트롤을 LINE_SEG에 순서대로 매핑
            let all_runs_empty = composed.lines.iter().all(|l| l.runs.is_empty());
            let mut tac_seq_index: usize = 0; // TAC 컨트롤 순번 (빈 문단용)
            let mut current_tac_line: usize = 0;
            let mut inline_x = {
                let line_w = tac_line_widths
                    .first()
                    .copied()
                    .unwrap_or(total_inline_width);
                let line_margin =
                    effective_margin_left_line(para_margin_left_px, para_indent_px, 0);
                match para_alignment {
                    Alignment::Center | Alignment::Distribute => {
                        inner_area.x + (inner_area.width - line_w).max(0.0) / 2.0
                    }
                    Alignment::Right => inner_area.x + (inner_area.width - line_w).max(0.0),
                    _ => inner_area.x + line_margin,
                }
            };
            let mut tac_img_y = para_y_before_compose;
            let mut rendered_top_and_bottom_non_inline = false;
            let mut stacked_picture_y = None;
            let mut side_by_side_picture_y = None;
            if effective_valign == VerticalAlign::Center && cell.paragraphs.len() == 1 {
                let content_top = content_cell_y + pad_top;
                stacked_picture_y = saved_centered_picture_stack_offset(para, inner_height, self.dpi)
                    .map(|offset| content_top + offset);
                side_by_side_picture_y = saved_centered_picture_pair_offset(
                    para,
                    inner_area.width,
                    inner_height,
                    self.dpi,
                )
                .map(|offset| content_top + offset);
            }

            for (ctrl_idx, ctrl) in para.controls.iter().enumerate() {
                match ctrl {
                    Control::Picture(pic) => {
                        if pic.common.treat_as_char {
                            let pic_w = hwpunit_to_px(pic.common.width as i32, self.dpi);
                            // [Task #928] paragraph_layout 이 inline picture 를 emit 한
                            // 경우 set_inline_shape_position 을 호출하므로 (paragraph_layout.rs
                            // 라인 2019-2022), 본 가드는 inline_shape_position 등록 여부로
                            // 판정한다. 기존 tac_controls + line_chars 기반 가드는 boundary
                            // 케이스 (abs_pos == line_chars) 를 빠뜨려 exam_kor 5p ㉢
                            // 그림 중복 emit 회귀가 있었다.
                            let will_render_inline = tree
                                .get_inline_shape_position(
                                    section_index,
                                    cp_idx,
                                    ctrl_idx,
                                    cell_context.as_ref(),
                                )
                                .is_some();
                            if !will_render_inline {
                                // LINE_SEG 기반 줄 판별
                                let target_line = if all_runs_empty && para.line_segs.len() > 1 {
                                    // 빈 문단: TAC 순번으로 LINE_SEG에 1:1 매핑
                                    let li = tac_seq_index.min(para.line_segs.len() - 1);
                                    tac_seq_index += 1;
                                    li
                                } else {
                                    // 텍스트 있는 문단: char position으로 줄 판별
                                    composed
                                        .tac_controls
                                        .iter()
                                        .find(|&&(_, _, ci)| ci == ctrl_idx)
                                        .map(|&(abs_pos, _, _)| {
                                            composed
                                                .lines
                                                .iter()
                                                .enumerate()
                                                .rev()
                                                .find(|(_, line)| abs_pos >= line.char_start)
                                                .map(|(li, _)| li)
                                                .unwrap_or(0)
                                        })
                                        .unwrap_or(0)
                                };

                                if target_line > current_tac_line {
                                    // 줄이 바뀜: inline_x 리셋, y를 LINE_SEG vpos 기준으로 이동
                                    current_tac_line = target_line;
                                    let line_w =
                                        tac_line_widths.get(target_line).copied().unwrap_or(0.0);
                                    // [Task #548] target_line 의 effective_margin_left 적용
                                    let line_margin = effective_margin_left_line(
                                        para_margin_left_px,
                                        para_indent_px,
                                        target_line,
                                    );
                                    inline_x = match para_alignment {
                                        Alignment::Center | Alignment::Distribute => {
                                            inner_area.x
                                                + (inner_area.width - line_w).max(0.0) / 2.0
                                        }
                                        Alignment::Right => {
                                            inner_area.x + (inner_area.width - line_w).max(0.0)
                                        }
                                        _ => inner_area.x + line_margin,
                                    };
                                    if let Some(seg) = para.line_segs.get(target_line) {
                                        // [Task #520 / #624 복원] LineSeg.vertical_pos 는 셀 origin 기준 절대값.
                                        // para_y_before_compose 에 이미 ls[0].vpos 가 누적되어 있어
                                        // 상대 오프셋(seg.vpos - ls[0].vpos)만 더해야 이중 합산을 피한다.
                                        let first_vpos = para
                                            .line_segs
                                            .first()
                                            .map(|f| f.vertical_pos)
                                            .unwrap_or(0);
                                        tac_img_y = para_y_before_compose
                                            + hwpunit_to_px(
                                                seg.vertical_pos - first_vpos,
                                                self.dpi,
                                            );
                                    }
                                }

                                let pic_h = hwpunit_to_px(pic.common.height as i32, self.dpi);
                                // [Task #477] 셀 폭 초과 시 비율 유지 클램프
                                let clamped_w = pic_w.min(inner_area.width);
                                let clamped_h = if pic_w > 0.0 {
                                    pic_h * (clamped_w / pic_w)
                                } else {
                                    pic_h
                                };
                                let pic_area = LayoutRect {
                                    x: inline_x,
                                    y: tac_img_y,
                                    width: clamped_w,
                                    height: clamped_h,
                                };
                                // [Task #1151 v4] 셀 안 inline picture (tac=true):
                                // outer paragraph idx + inner picture ctrl idx +
                                // cell_ctx 전달 → ImageNode cell_index + cursor_rect
                                // hit-test 정합.
                                self.layout_picture(
                                    tree,
                                    cell_node,
                                    pic,
                                    &pic_area,
                                    bin_data_content,
                                    Alignment::Left,
                                    Some(section_index),
                                    cell_context.as_ref().map(|c| c.parent_para_index),
                                    Some(ctrl_idx),
                                    cell_context.as_ref(),
                                );
                                inline_x += clamped_w;
                                continue;
                            }
                            inline_x += pic_w;
                        } else {
                            // 비-인라인(자리차지/글뒤로/글앞으로) 이미지:
                            // 본문배치 속성(가로/세로 기준, 정렬, 오프셋) 적용
                            let pic_w = hwpunit_to_px(pic.common.width as i32, self.dpi);
                            let pic_h = hwpunit_to_px(pic.common.height as i32, self.dpi);
                            // [Task #577] TopAndBottom + vert_rel_to=Para 인 셀 내부 이미지는
                            // anchor 라인이 이미지에 의해 displaced 되므로, layout_composed_paragraph
                            // 가 advance 시킨 para_y 가 아닌 anchor 시점(para_y_before_compose)을 기준
                            // 으로 해야 cell-clip 영역 내부에 정확히 배치된다. (exam_science 2번 보기 ⑤
                            // 등 5개 이미지에서 line_height(약 15.32px) 만큼 아래로 밀려 잘림.)
                            let top_and_bottom_para = matches!(
                                pic.common.text_wrap,
                                crate::model::shape::TextWrap::TopAndBottom
                            ) && matches!(
                                pic.common.vert_rel_to,
                                crate::model::shape::VertRelTo::Para
                            );
                            // [Task #2207] 글뒤로/글앞으로(절대 오버레이) + Para 도 앵커
                            // 시점 기준. 오버레이 그림은 텍스트 플로우를 밀지 않으므로
                            // compose 후 전진된 para_y 는 한 줄 아래를 가리킨다 (#577 과
                            // 동일 원리 — Shape 경로는 이미 wrap 무관 앵커 시점 기준).
                            let overlay_para = matches!(
                                pic.common.text_wrap,
                                crate::model::shape::TextWrap::BehindText
                                    | crate::model::shape::TextWrap::InFrontOfText
                            ) && matches!(
                                pic.common.vert_rel_to,
                                crate::model::shape::VertRelTo::Para
                            );
                            // [Task #2226] 텍스트 없는 문단에서 seg.vpos > 0 이면 그
                            // 줄은 flow 그림에 밀려난 위치다 — 그림 오프셋의 원점은
                            // 문단 시작이므로 앵커에 vpos 를 더하면 그림이 셀 아래로
                            // 이탈한다 (주보 p2 로고 표 붓글씨 셀: line vpos 51.3px).
                            let displaced_empty_line_para = para.text.trim().is_empty()
                                && para
                                    .line_segs
                                    .first()
                                    .is_some_and(|seg| seg.vertical_pos > 0);
                            let picture_fits_after_line = para_y
                                + hwpunit_to_px(signed_hwpunit(pic.common.vertical_offset), self.dpi)
                                + pic_h
                                <= content_cell_y + pad_top + inner_height + 0.5;
                            let anchor_y = if displaced_empty_line_para
                                && effective_valign == VerticalAlign::Top
                                && picture_fits_after_line
                                && has_saved_cell_picture_flow_anchor(&cell.paragraphs, cp_idx)
                            {
                                // 이 줄은 다음 문단까지 그림 높이를 예약한 실제 앵커다.
                                // 줄 뒤의 흐름 위치를 사용해 앞 문단과 그림이 겹치지 않게 한다.
                                para_y
                            } else if displaced_empty_line_para {
                                // 줄이 그림 아래로 밀렸으면 셀의 시작점을 유지한다.
                                content_cell_y + pad_top
                            } else if top_and_bottom_para || overlay_para {
                                para.line_segs
                                    .first()
                                    .filter(|seg| seg.vertical_pos >= 0)
                                    .map(|seg| {
                                        content_cell_y
                                            + pad_top
                                            + hwpunit_to_px(seg.vertical_pos, self.dpi)
                                    })
                                    .unwrap_or(para_y_before_compose)
                            } else {
                                para_y
                            };
                            let unrestricted_take_place_cell_float = !pic.common.flow_with_text
                                && matches!(pic.common.text_wrap, TextWrap::TopAndBottom)
                                && matches!(pic.common.vert_rel_to, VertRelTo::Para);
                            let detached_from_inline_table_flow = inline_table_flow_y_shift > 0.0
                                && unrestricted_take_place_cell_float;
                            let picture_anchor_y = if detached_from_inline_table_flow {
                                anchor_y - inline_table_flow_y_shift - row_y[r].max(0.0)
                            } else if unrestricted_take_place_cell_float {
                                // 한컴의 셀 내부 자리차지 그림은 제한이 꺼지면
                                // offset 지점에 그림 하단이 걸리도록 위로 빠진다.
                                // compute_object_position 이 아래에서 vOffset 을
                                // 다시 더하므로 여기서는 미리 vOffset+높이를 뺀다.
                                anchor_y
                                    - pic_h
                                    - hwpunit_to_px(pic.common.vertical_offset as i32, self.dpi)
                            } else {
                                anchor_y
                            };
                            let cell_area = LayoutRect {
                                y: picture_anchor_y,
                                height: (inner_area.height - (picture_anchor_y - inner_area.y))
                                    .max(0.0),
                                ..inner_area
                            };
                            let (pic_x, pic_y) = self.compute_object_position(
                                &pic.common,
                                pic_w,
                                pic_h,
                                &cell_area,
                                &inner_area,
                                &inner_area,
                                &inner_area,
                                picture_anchor_y,
                                para_alignment,
                            );
                            // [Issue #2071] 셀 앵커 floating 그림(restrict-ON,
                            // TopAndBottom+Para)은 한컴이 **셀 vertical_align 으로만**
                            // 배치하고 그림 자체 pos vert_align 은 무시한다. 위
                            // compute_object_position 은 그림 pos vert_align 을 따르므로
                            // pic≠Top 이거나 셀 valign≠Top 이면 어긋난다.
                            // 한글 2024 편집기 오라클(ta-pic pos/cell vertAlign 변형 실측):
                            //   셀=Center × pic=Top/Center/Bottom → 모두 362.5(셀 중앙)
                            //   셀=Top × pic=Center → 153.8(셀 상단)  [pic 무시 확인]
                            // 콘텐츠 box·그림 높이 기준으로 셀 valign 위치를 강제:
                            //   TOP    = content_top + vOffset
                            //   CENTER = content_top + (content_h − pic_h + vOffset)/2
                            //   BOTTOM = content_bottom − pic_h − vOffset
                            let pic_y = if let Some(y) = stacked_picture_y.as_mut() {
                                let picture_y = *y;
                                *y += pic_h;
                                picture_y
                            } else if let Some(y) = side_by_side_picture_y {
                                y
                            } else if top_and_bottom_para
                                && pic.common.flow_with_text
                                && !unrestricted_take_place_cell_float
                                && !detached_from_inline_table_flow
                            {
                                let v_off =
                                    hwpunit_to_px(pic.common.vertical_offset as i32, self.dpi);
                                let content_top = content_cell_y + pad_top;
                                // [겹침] Top 은 **앵커 문단 기준**이어야 한다 — table_partial.rs
                                // 와 같은 수정. 위 #2071 오라클은 그림이 셀의 (사실상) 유일한
                                // 내용인 표본에서 측정됐고 그때는 앵커 line_seg vertical_pos 가 0
                                // 이라 anchor_y == content_top 이라 차이가 없었다. 앞에 내용이
                                // 있는 셀에 그대로 적용하면 그림이 셀 맨 위로 올라가 이미 조판된
                                // 내용을 덮는다(실측: 110215 3차 기본계획 22쪽, 사업수행계획서
                                // 11쪽 — 쪽이 안 나뉜 통짜 표라 이 파일 경로로 온다).
                                // anchor_y 는 vertical_pos==0 이면 content_top 과 같으므로
                                // #2071 표본 동작은 보존된다. displaced_empty_line_para 갈래도
                                // anchor_y == content_top 이라 무영향.
                                // Bottom 은 #2071 오라클이 직접 측정한 자리라 안 건드린다.
                                match effective_valign {
                                    VerticalAlign::Top => anchor_y.max(content_top) + v_off,
                                    VerticalAlign::Center => {
                                        // [겹침] 셀 중앙 공식은 "그림이 셀 콘텐츠의 전부"일 때만
                                        // 맞다 — #2071 오라클 표본 3개(samples/ta-pic-*.hwpx)
                                        // 를 열어 보면 그림 6개가 전부 앵커 lineseg
                                        // vertical_pos==0 이라 anchor_y == content_top 이다.
                                        // 앞에 글이 쌓여 앵커 문단이 밀려 있고(anchor_y >
                                        // content_top) 그림이 그 문단 **아래**(vOffset>0)에
                                        // 놓이길 원하면, 높이 측정기는 그림 자리를 본문 아래로
                                        // 잡아 셀을 키워 두는데(height_measurer.rs 의
                                        // non_inline_control_flow_height) 중앙 공식은 그림을
                                        // 이미 조판된 글 위로 끌어올린다 — 재는 기준과 놓는
                                        // 기준이 다르다. (실측 FHIR팀 인력투입산정 31쪽:
                                        // 앵커 vpos=32040HU + vOffset=7702HU → 529.03 이 맞는
                                        // 자리인데 중앙 공식은 397.83 으로 본문 4줄을 덮었다.)
                                        // 아래로만 미는 하한이라 vertical_pos==0 인 #2071
                                        // 표본과 vOffset<=0(앵커 위로 띄우려는 의도)은 무영향.
                                        let centered =
                                            content_top + (inner_height - pic_h + v_off) / 2.0;
                                        if anchor_y > content_top && v_off > 0.0 {
                                            // ★상한: 셀 밖으로는 밀지 않는다. 셀 노드는
                                            // clip:true 라 넘치면 **잘린다** — 근거 밖으로
                                            // 넓혔다가 IN_FRONT_OF_TEXT 사각형이 클립 밖
                                            // 44.5px 잘렸던 것과 같은 부류의 함정이다.
                                            // 하한(centered)보다 위로는 절대 안 올라간다.
                                            let cell_floor =
                                                (content_top + inner_height - pic_h).max(centered);
                                            centered.max(anchor_y + v_off).min(cell_floor)
                                        } else {
                                            centered
                                        }
                                    }
                                    VerticalAlign::Bottom => {
                                        content_top + inner_height - pic_h - v_off
                                    }
                                }
                            } else {
                                pic_y
                            };
                            let pic_area = LayoutRect {
                                x: pic_x,
                                y: pic_y,
                                width: pic_w,
                                height: pic_h,
                            };
                            let mut pic_for_layout = pic.clone();
                            pic_for_layout.common.horizontal_offset = 0;
                            pic_for_layout.common.vertical_offset = 0;
                            pic_for_layout.common.horz_align = crate::model::shape::HorzAlign::Left;
                            pic_for_layout.common.vert_align = crate::model::shape::VertAlign::Top;
                            // [Task #1151 v4] 셀 안 non-inline picture (tac=false 자리차지 등):
                            // outer paragraph idx + inner picture ctrl idx +
                            // cell_ctx 전달.
                            if detached_from_inline_table_flow || unrestricted_take_place_cell_float
                            {
                                self.layout_picture(
                                    tree,
                                    table_node,
                                    &pic_for_layout,
                                    &pic_area,
                                    bin_data_content,
                                    Alignment::Left,
                                    Some(section_index),
                                    cell_context.as_ref().map(|c| c.parent_para_index),
                                    Some(ctrl_idx),
                                    cell_context.as_ref(),
                                );
                            } else {
                                self.layout_picture(
                                    tree,
                                    cell_node,
                                    &pic_for_layout,
                                    &pic_area,
                                    bin_data_content,
                                    Alignment::Left,
                                    Some(section_index),
                                    cell_context.as_ref().map(|c| c.parent_para_index),
                                    Some(ctrl_idx),
                                    cell_context.as_ref(),
                                );
                            }
                            if matches!(pic.common.text_wrap, TextWrap::TopAndBottom) {
                                rendered_top_and_bottom_non_inline = true;
                            } else {
                                para_y += self.non_inline_control_flow_height(&pic.common);
                            }
                        }
                        has_preceding_text = true;
                    }
                    Control::Shape(shape) => {
                        if shape.common().treat_as_char {
                            let shape_w = hwpunit_to_px(shape.common().width as i32, self.dpi);
                            // [Task #928] paragraph_layout 의 run_tacs 처리 (라인 2026-2034)
                            // 가 inline Shape 위치를 set_inline_shape_position 으로 등록
                            // 하므로, 본 가드는 등록 여부로 판정한다. Picture 분기와 동일
                            // 패턴이며 boundary 케이스에 안전.
                            let will_render_inline = tree
                                .get_inline_shape_position(
                                    section_index,
                                    cp_idx,
                                    ctrl_idx,
                                    cell_context.as_ref(),
                                )
                                .is_some();
                            // [Task #500] Picture 분기와 정합: target_line 산출 + 줄 변경 시
                            // inline_x/tac_img_y 리셋. multi-line paragraph 에서 사각형이
                            // ls[1]+ 에 있을 때 paragraph 첫 줄 좌표가 잘못 사용되던 결함 정정.
                            let target_line = if all_runs_empty && para.line_segs.len() > 1 {
                                let li = tac_seq_index.min(para.line_segs.len() - 1);
                                tac_seq_index += 1;
                                li
                            } else {
                                composed
                                    .tac_controls
                                    .iter()
                                    .find(|&&(_, _, ci)| ci == ctrl_idx)
                                    .map(|&(abs_pos, _, _)| {
                                        composed
                                            .lines
                                            .iter()
                                            .enumerate()
                                            .rev()
                                            .find(|(_, line)| abs_pos >= line.char_start)
                                            .map(|(li, _)| li)
                                            .unwrap_or(0)
                                    })
                                    .unwrap_or(0)
                            };
                            if target_line > current_tac_line {
                                current_tac_line = target_line;
                                let line_w =
                                    tac_line_widths.get(target_line).copied().unwrap_or(0.0);
                                // [Task #548] target_line 의 effective_margin_left 적용
                                let line_margin = effective_margin_left_line(
                                    para_margin_left_px,
                                    para_indent_px,
                                    target_line,
                                );
                                inline_x = match para_alignment {
                                    Alignment::Center | Alignment::Distribute => {
                                        inner_area.x + (inner_area.width - line_w).max(0.0) / 2.0
                                    }
                                    Alignment::Right => {
                                        inner_area.x + (inner_area.width - line_w).max(0.0)
                                    }
                                    _ => inner_area.x + line_margin,
                                };
                                if let Some(seg) = para.line_segs.get(target_line) {
                                    // [Task #520] LineSeg.vertical_pos 는 셀 origin 기준 절대값.
                                    // para_y_before_compose 에 이미 ls[0].vpos 가 누적되어 있어
                                    // 상대 오프셋만 더해야 한다 (Picture 분기와 동일).
                                    let first_vpos =
                                        para.line_segs.first().map(|f| f.vertical_pos).unwrap_or(0);
                                    tac_img_y = para_y_before_compose
                                        + hwpunit_to_px(seg.vertical_pos - first_vpos, self.dpi);
                                }
                            }
                            if !will_render_inline {
                                // Shape 앞의 텍스트 너비 계산: tac_controls에서 이 Shape의 text_pos와
                                // 이전 Shape의 text_pos 차이에 해당하는 텍스트 너비를 inline_x에 반영
                                if let Some(&(tac_pos, _, _)) = composed
                                    .tac_controls
                                    .iter()
                                    .find(|&&(_, _, ci)| ci == ctrl_idx)
                                {
                                    // [Task #495] 가드: 사각형이 paragraph 첫 줄(ls[0]) 범위 안에 있을 때만
                                    // text_before 추출/발행. multi-line paragraph 에서 사각형이 ls[1]+ 에
                                    // 있는 경우 composed.lines.first() 만 보던 기존 코드는 첫 줄 전체
                                    // 텍스트를 잘못 추출해 paragraph_layout 결과와 중복 발행했음.
                                    let in_first_line = composed
                                        .lines
                                        .first()
                                        .map(|line| {
                                            let line_chars: usize = line
                                                .runs
                                                .iter()
                                                .map(|r| r.text.chars().count())
                                                .sum();
                                            tac_pos >= line.char_start
                                                && tac_pos < line.char_start + line_chars
                                        })
                                        .unwrap_or(false);
                                    // 이 Shape 앞에 아직 inline_x에 반영되지 않은 텍스트가 있는지 계산
                                    let text_before: String = if in_first_line {
                                        composed
                                            .lines
                                            .first()
                                            .map(|line| {
                                                let mut chars_so_far = 0usize;
                                                let mut result = String::new();
                                                for run in &line.runs {
                                                    for ch in run.text.chars() {
                                                        if chars_so_far >= prev_tac_text_pos
                                                            && chars_so_far < tac_pos
                                                        {
                                                            result.push(ch);
                                                        }
                                                        chars_so_far += 1;
                                                    }
                                                }
                                                result
                                            })
                                            .unwrap_or_default()
                                    } else {
                                        String::new()
                                    };
                                    if !text_before.is_empty() {
                                        let char_style_id = composed
                                            .lines
                                            .first()
                                            .and_then(|l| l.runs.first())
                                            .map(|r| r.char_style_id)
                                            .unwrap_or(0);
                                        let lang_index = composed
                                            .lines
                                            .first()
                                            .and_then(|l| l.runs.first())
                                            .map(|r| r.lang_index)
                                            .unwrap_or(0);
                                        let ts = resolved_to_text_style(
                                            styles,
                                            char_style_id,
                                            lang_index,
                                        );
                                        // [Task #555] PUA 옛한글 char 은 자모 시퀀스로 변환 후 폭 측정.
                                        let text_before_metrics: String = {
                                            use super::super::pua_oldhangul::map_pua_old_hangul;
                                            text_before
                                                .chars()
                                                .flat_map(|ch| {
                                                    if let Some(jamos) = map_pua_old_hangul(ch) {
                                                        jamos.iter().copied().collect::<Vec<_>>()
                                                    } else {
                                                        vec![ch]
                                                    }
                                                })
                                                .collect()
                                        };
                                        let text_w = estimate_text_width(&text_before_metrics, &ts);
                                        let text_font_size = ts.font_size;
                                        // 텍스트 렌더링: Shape 사이에 배치
                                        // 텍스트 y를 Shape 하단 baseline에 맞춤
                                        // (Shape 높이 - 폰트 줄 높이)만큼 아래로 이동
                                        let text_baseline = text_font_size * 0.85;
                                        let font_line_h = text_font_size * 1.2;
                                        // 인접 Shape의 높이를 사용하여 텍스트 y를 baseline 정렬
                                        let adjacent_shape_h = para
                                            .controls
                                            .iter()
                                            .find_map(|c| {
                                                if let Control::Shape(s) = c {
                                                    if s.common().treat_as_char {
                                                        Some(hwpunit_to_px(
                                                            s.common().height as i32,
                                                            self.dpi,
                                                        ))
                                                    } else {
                                                        None
                                                    }
                                                } else {
                                                    None
                                                }
                                            })
                                            .unwrap_or(0.0);
                                        let text_y = para_y_before_compose
                                            + (adjacent_shape_h - font_line_h).max(0.0);
                                        let text_node_id = tree.next_id();
                                        let text_node = RenderNode::new(
                                            text_node_id,
                                            RenderNodeType::TextRun(TextRunNode {
                                                text: text_before,
                                                style: ts,
                                                char_shape_id: Some(char_style_id),
                                                para_shape_id: Some(composed.para_style_id),
                                                section_index: Some(section_index),
                                                para_index: None,
                                                char_start: None,
                                                cell_context: None,
                                                is_para_end: false,
                                                is_line_break_end: false,
                                                rotation: 0.0,
                                                is_vertical: false,
                                                char_overlap: None,
                                                border_fill_id: 0,
                                                baseline: text_baseline,
                                                field_marker: FieldMarkerType::None,
                                            }),
                                            BoundingBox::new(inline_x, text_y, text_w, font_line_h),
                                        );
                                        cell_node.children.push(text_node);
                                        inline_x += text_w;
                                    }
                                    prev_tac_text_pos = tac_pos;
                                }
                            }
                            // [Task #520 / #624 복원] target_line 기반 tac_img_y 사용 (Picture 분기와 동일).
                            // para_y_before_compose 사용 시 multi-line paragraph 의 ls[1]+ inline TAC Shape 가
                            // 항상 line 0 좌표에 떨어져 본문 텍스트와 겹친다 (exam_science p2 7번 글상자 ㉠).
                            // [Task #928] will_render_inline=true 인 경우 paragraph_layout 이
                            // 등록한 inline_shape_position 좌표를 사용해 도형 위치를
                            // run_tacs split 에서 reserve 한 gap 과 정확히 정합시킨다.
                            let (shape_x, shape_y) = if will_render_inline {
                                tree.get_inline_shape_position(
                                    section_index,
                                    cp_idx,
                                    ctrl_idx,
                                    cell_context.as_ref(),
                                )
                                .unwrap_or((inline_x, tac_img_y))
                            } else {
                                (inline_x, tac_img_y)
                            };
                            let shape_area = LayoutRect {
                                x: shape_x,
                                y: shape_y,
                                width: shape_w,
                                height: inner_area.height,
                            };
                            // [Task #1138] 셀 컨텍스트 (section, outer_para, outer_table_ctrl, cell, cell_para, inner_ctrl)
                            let table_cell_ctx = table_meta.map(|(opi, otci)| {
                                (section_index, opi, otci, cell_idx, cp_idx, ctrl_idx)
                            });
                            self.layout_cell_shape(
                                tree,
                                cell_node,
                                shape,
                                &shape_area,
                                shape_y,
                                Alignment::Left,
                                styles,
                                bin_data_content,
                                clamp_header_negative_para_offset,
                                table_cell_ctx,
                            );
                            inline_x += shape_w;
                        } else {
                            let shape_anchor_y = if matches!(
                                shape.common().vert_rel_to,
                                crate::model::shape::VertRelTo::Para
                            ) {
                                para_y_before_compose
                            } else {
                                para_y
                            };
                            // [Task #1138] 셀 컨텍스트
                            let table_cell_ctx = table_meta.map(|(opi, otci)| {
                                (section_index, opi, otci, cell_idx, cp_idx, ctrl_idx)
                            });
                            self.layout_cell_shape(
                                tree,
                                cell_node,
                                shape,
                                &inner_area,
                                shape_anchor_y,
                                para_alignment,
                                styles,
                                bin_data_content,
                                clamp_header_negative_para_offset,
                                table_cell_ctx,
                            );
                            if matches!(shape.common().text_wrap, TextWrap::TopAndBottom) {
                                rendered_top_and_bottom_non_inline = true;
                            }
                        }
                    }
                    Control::Equation(eq) => {
                        // 수식 컨트롤: 글자처럼 인라인 배치
                        let eq_w = hwpunit_to_px(eq.common.width as i32, self.dpi);

                        // 수식이 텍스트 run 사이에 인라인으로 배치되는 경우
                        // layout_composed_paragraph에서 이미 렌더링됨 → 건너뛰기
                        let has_text_in_para =
                            para.text.chars().any(|c| c > '\u{001F}' && c != '\u{FFFC}');
                        // 빈 runs 셀 + TAC 수식: paragraph_layout(Task #287 경로)이 이미
                        // 렌더 후 set_inline_shape_position 호출. 중복 emit 방지(Issue #301).
                        let already_rendered_inline = tree
                            .get_inline_shape_position(
                                section_index,
                                cp_idx,
                                ctrl_idx,
                                cell_context.as_ref(),
                            )
                            .is_some();
                        if has_text_in_para || already_rendered_inline {
                            // paragraph_layout 경로에서 이미 렌더됨
                            inline_x += eq_w;
                        } else {
                            // 수식만 있는 문단: 여기서 직접 렌더링
                            let eq_h = hwpunit_to_px(eq.common.height as i32, self.dpi);
                            let eq_x = {
                                let x = inline_x;
                                inline_x += eq_w;
                                x
                            };
                            let eq_y = para_y_before_compose;

                            let tokens = super::super::equation::tokenizer::tokenize(&eq.script);
                            let ast = super::super::equation::parser::EqParser::new(tokens).parse();
                            let font_size_px = hwpunit_to_px(eq.font_size as i32, self.dpi);
                            let layout_box =
                                super::super::equation::layout::EqLayout::new(font_size_px)
                                    .layout(&ast);
                            let color_str =
                                super::super::equation::svg_render::eq_color_to_svg(eq.color);
                            let svg_content =
                                super::super::equation::svg_render::render_equation_svg(
                                    &layout_box,
                                    &color_str,
                                    font_size_px,
                                );

                            let eq_node = RenderNode::new(
                                tree.next_id(),
                                RenderNodeType::Equation(EquationNode {
                                    svg_content,
                                    layout_box,
                                    color_str,
                                    color: eq.color,
                                    font_size: font_size_px,
                                    section_index: Some(section_index),
                                    para_index: table_meta.map(|(pi, _)| pi),
                                    control_index: Some(ctrl_idx),
                                    cell_index: Some(cell_idx),
                                    cell_para_index: Some(cp_idx),
                                    note_ref: None,
                                }),
                                BoundingBox::new(eq_x, eq_y, eq_w, eq_h),
                            );
                            cell_node.children.push(eq_node);
                        }
                    }
                    Control::Table(nested_table) => {
                        let is_tac_table = nested_table.common.treat_as_char;
                        let nested_y = if has_preceding_text {
                            para_y
                        } else {
                            inner_area.y
                        };
                        let nested_ctx = cell_context.as_ref().map(|ctx| {
                            let mut new_ctx = ctx.clone();
                            new_ctx.path.push(CellPathEntry {
                                control_index: ctrl_idx,
                                cell_index: 0,
                                cell_para_index: 0,
                                text_direction: 0,
                            });
                            new_ctx
                        });
                        if is_tac_table {
                            // TAC 표: inline_x를 사용하여 수평 배치
                            // [Task #573] layout_composed_paragraph 의 run_tacs 가
                            // 인라인 TAC 표를 이미 렌더하고 set_inline_shape_position
                            // 등록했다면 중복 emit 방지 (Equation 의 L1800 가드와 동일 패턴).
                            let already_rendered_inline = tree
                                .get_inline_shape_position(
                                    section_index,
                                    cp_idx,
                                    ctrl_idx,
                                    cell_context.as_ref(),
                                )
                                .is_some();
                            let tac_w = hwpunit_to_px(nested_table.common.width as i32, self.dpi);
                            if already_rendered_inline {
                                inline_x += tac_w;
                            } else {
                                // [Task #1195] 표 앞에 텍스트(공백 등)가 선행하면, 한컴은
                                // 그 textRun 너비 다음에 표를 놓되 잔여 너비가 부족하면
                                // 다음 줄(line feed)에 조판한다. 즉 표는 문단 첫 줄이 아니라
                                // 표가 속한 line_seg(표 앞 빈 줄 다음)에 위치한다.
                                // 이미지 TAC 분기(L2231)와 동일하게 para_y_before_compose 에
                                // (표 line_seg.vpos − 첫 line_seg.vpos) 상대 오프셋을 더한다.
                                // (para_y_before_compose 에 이미 ls[0].vpos 가 누적되어 있음.)
                                let table_anchor_y = if has_preceding_text
                                    && para.line_segs.len() > 1
                                    && !table_precedes_saved_line_break(para)
                                {
                                    let first_vpos =
                                        para.line_segs.first().map(|f| f.vertical_pos).unwrap_or(0);
                                    let tbl_vpos = para
                                        .line_segs
                                        .last()
                                        .map(|s| s.vertical_pos)
                                        .unwrap_or(first_vpos);
                                    para_y_before_compose
                                        + hwpunit_to_px(tbl_vpos - first_vpos, self.dpi)
                                } else {
                                    para_y_before_compose
                                };
                                let ctrl_area = LayoutRect {
                                    x: inline_x,
                                    y: table_anchor_y,
                                    width: tac_w,
                                    height: (inner_area.height - (table_anchor_y - inner_area.y))
                                        .max(0.0),
                                };
                                let table_h = self.layout_table(
                                    tree,
                                    cell_node,
                                    nested_table,
                                    section_index,
                                    styles,
                                    outline_numbering_id,
                                    &ctrl_area,
                                    table_anchor_y,
                                    bin_data_content,
                                    None,
                                    depth + 1,
                                    None,
                                    para_alignment,
                                    nested_ctx,
                                    0.0,
                                    0.0,
                                    Some(inline_x),
                                    None,
                                    None,
                                    false,
                                    clamp_header_negative_para_offset,
                                );
                                inline_x += tac_w;
                                // para_y는 TAC 표 높이만큼 갱신 (같은 문단 내 다음 표도 같은 y)
                                let new_bottom = para_y_before_compose + table_h;
                                if new_bottom > para_y {
                                    para_y = new_bottom;
                                }
                            }
                        } else {
                            // 비-TAC 표: 기존 수직 배치
                            // 앞 텍스트 너비만큼 x 오프셋 적용
                            let tac_text_offset = if nested_table.attr & 0x01 != 0 {
                                let mut text_w = 0.0;
                                for line in &composed.lines {
                                    for run in &line.runs {
                                        if !run.text.is_empty() {
                                            let ts = resolved_to_text_style(
                                                styles,
                                                run.char_style_id,
                                                run.lang_index,
                                            );
                                            // [Task #555] PUA 옛한글 변환 후 자모 시퀀스 폭.
                                            text_w += estimate_text_width(
                                                effective_text_for_metrics(run),
                                                &ts,
                                            );
                                        }
                                    }
                                }
                                text_w
                            } else {
                                0.0
                            };
                            // TAC 표 앞 텍스트 렌더링 (문단부호 등 표시용)
                            if tac_text_offset > 0.0 {
                                let line_h = composed
                                    .lines
                                    .first()
                                    .map(|l| hwpunit_to_px(l.line_height, self.dpi))
                                    .unwrap_or(12.0);
                                let baseline = line_h * 0.85;
                                let line_id = tree.next_id();
                                let mut line_node = RenderNode::new(
                                    line_id,
                                    RenderNodeType::TextLine(TextLineNode::new(line_h, baseline)),
                                    BoundingBox::new(
                                        inner_area.x,
                                        nested_y,
                                        tac_text_offset,
                                        line_h,
                                    ),
                                );
                                let mut run_x = inner_area.x;
                                for line in &composed.lines {
                                    for run in &line.runs {
                                        if run.text.is_empty() {
                                            continue;
                                        }
                                        let ts = resolved_to_text_style(
                                            styles,
                                            run.char_style_id,
                                            run.lang_index,
                                        );
                                        // [Task #555] PUA 옛한글 변환 후 자모 시퀀스 폭.
                                        let run_w = estimate_text_width(
                                            effective_text_for_metrics(run),
                                            &ts,
                                        );
                                        let run_id = tree.next_id();
                                        let run_node = RenderNode::new(
                                            run_id,
                                            RenderNodeType::TextRun(TextRunNode {
                                                text: run.text.clone(),
                                                style: ts,
                                                char_shape_id: Some(run.char_style_id),
                                                para_shape_id: Some(para.para_shape_id),
                                                section_index: Some(section_index),
                                                para_index: None,
                                                char_start: None,
                                                cell_context: cell_context.clone(),
                                                is_para_end: false,
                                                is_line_break_end: false,
                                                rotation: 0.0,
                                                is_vertical: false,
                                                char_overlap: None,
                                                border_fill_id: 0,
                                                baseline,
                                                field_marker: FieldMarkerType::None,
                                            }),
                                            BoundingBox::new(run_x, nested_y, run_w, line_h),
                                        );
                                        line_node.children.push(run_node);
                                        run_x += run_w;
                                    }
                                }
                                cell_node.children.push(line_node);
                            }
                            let ctrl_area = LayoutRect {
                                x: inner_area.x + tac_text_offset,
                                y: nested_y,
                                width: (inner_area.width - tac_text_offset).max(0.0),
                                height: (inner_area.height - (nested_y - inner_area.y)).max(0.0),
                            };
                            let table_h = self.layout_table(
                                tree,
                                cell_node,
                                nested_table,
                                section_index,
                                styles,
                                outline_numbering_id,
                                &ctrl_area,
                                nested_y,
                                bin_data_content,
                                None,
                                depth + 1,
                                None,
                                para_alignment,
                                nested_ctx,
                                0.0,
                                0.0,
                                None,
                                None,
                                None,
                                false,
                                clamp_header_negative_para_offset,
                            );
                            para_y = nested_y + table_h;
                        }
                        has_preceding_text = true;
                    }
                    _ => {}
                }
            }
            if rendered_top_and_bottom_non_inline {
                para_y += self.paragraph_top_and_bottom_non_inline_flow_height(&para.controls);
            }

            // 마지막 인라인 Shape 이후의 남은 텍스트 렌더링 (예: "일")
            if prev_tac_text_pos > 0 {
                let total_text_chars = composed
                    .lines
                    .first()
                    .map(|line| {
                        line.runs
                            .iter()
                            .map(|r| r.text.chars().count())
                            .sum::<usize>()
                    })
                    .unwrap_or(0);
                if prev_tac_text_pos < total_text_chars {
                    let remaining_text: String = composed
                        .lines
                        .first()
                        .map(|line| {
                            let mut chars_so_far = 0usize;
                            let mut result = String::new();
                            for run in &line.runs {
                                for ch in run.text.chars() {
                                    if chars_so_far >= prev_tac_text_pos {
                                        result.push(ch);
                                    }
                                    chars_so_far += 1;
                                }
                            }
                            result
                        })
                        .unwrap_or_default();
                    let remaining_trimmed = remaining_text.trim_end();
                    if !remaining_trimmed.is_empty() {
                        let char_style_id = composed
                            .lines
                            .first()
                            .and_then(|l| l.runs.last())
                            .map(|r| r.char_style_id)
                            .unwrap_or(0);
                        let lang_index = composed
                            .lines
                            .first()
                            .and_then(|l| l.runs.last())
                            .map(|r| r.lang_index)
                            .unwrap_or(0);
                        let ts = resolved_to_text_style(styles, char_style_id, lang_index);
                        // [Task #555] PUA 옛한글 char 은 자모 시퀀스로 변환 후 폭 측정.
                        let remaining_metrics: String = {
                            use super::super::pua_oldhangul::map_pua_old_hangul;
                            remaining_trimmed
                                .chars()
                                .flat_map(|ch| {
                                    if let Some(jamos) = map_pua_old_hangul(ch) {
                                        jamos.iter().copied().collect::<Vec<_>>()
                                    } else {
                                        vec![ch]
                                    }
                                })
                                .collect()
                        };
                        let text_w = estimate_text_width(&remaining_metrics, &ts);
                        let text_baseline = ts.font_size * 0.85;
                        let text_h = ts.font_size * 1.2;
                        // 마지막 Shape 높이 기준으로 텍스트 y 계산
                        let last_shape_h = para
                            .controls
                            .iter()
                            .rev()
                            .find_map(|c| {
                                if let Control::Shape(s) = c {
                                    if s.common().treat_as_char {
                                        Some(hwpunit_to_px(s.common().height as i32, self.dpi))
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                }
                            })
                            .unwrap_or(0.0);
                        let text_y = para_y_before_compose + (last_shape_h - text_h).max(0.0);
                        let text_node_id = tree.next_id();
                        let text_node = RenderNode::new(
                            text_node_id,
                            RenderNodeType::TextRun(TextRunNode {
                                text: remaining_trimmed.to_string(),
                                style: ts,
                                char_shape_id: Some(char_style_id),
                                para_shape_id: Some(composed.para_style_id),
                                section_index: Some(section_index),
                                para_index: None,
                                char_start: None,
                                cell_context: None,
                                is_para_end: false,
                                is_line_break_end: false,
                                rotation: 0.0,
                                is_vertical: false,
                                char_overlap: None,
                                border_fill_id: 0,
                                baseline: text_baseline,
                                field_marker: FieldMarkerType::None,
                            }),
                            BoundingBox::new(inline_x, text_y, text_w, text_h),
                        );
                        cell_node.children.push(text_node);
                    }
                }
            }

            if has_table_ctrl {
                // LINE_SEG vpos 기반으로 para_y 보정.
                // LINE_SEG.line_height에는 중첩 표 높이가 미포함될 수 있으므로
                // layout_table 반환값과 vpos 기반 중 적절한 값을 선택한다.
                let is_last_para = cp_idx + 1 == composed_paras.len();
                // 다음 문단의 vpos가 있으면 그것을 기준으로 para_y 보정
                if !is_last_para {
                    if let Some(next_para) = cell.paragraphs.get(cp_idx + 1) {
                        if let Some(next_seg) = next_para.line_segs.first() {
                            let next_vpos_y =
                                text_y_start + hwpunit_to_px(next_seg.vertical_pos, self.dpi);
                            // layout_table 기반 para_y와 다음 문단 vpos 중
                            // 더 큰 값 사용 (표가 LINE_SEG보다 클 수 있으므로)
                            para_y = para_y.max(next_vpos_y);
                        }
                    }
                }
                // 음수 line_spacing 처리 (중첩 구조에서 para_y 되돌리기)
                if !(is_last_para && enclosing_cell_ctx.is_some()) {
                    if let Some(last_line) = composed.lines.last() {
                        let ls = hwpunit_to_px(last_line.line_spacing, self.dpi);
                        if ls < -0.01 {
                            para_y += ls;
                        }
                    }
                }
            }
        }
    }

    /// 각 셀 레이아웃 (배경, 패딩, 텍스트, 컨트롤, 테두리)
    #[allow(clippy::too_many_arguments)]
    fn layout_table_cells(
        &self,
        tree: &mut PageRenderTree,
        table_node: &mut RenderNode,
        table: &crate::model::table::Table,
        section_index: usize,
        styles: &ResolvedStyleSet,
        outline_numbering_id: u16,
        col_area: &LayoutRect,
        bin_data_content: &[BinDataContent],
        depth: usize,
        table_meta: Option<(usize, usize)>,
        enclosing_cell_ctx: Option<CellContext>,
        row_col_x: &[Vec<f64>],
        row_y: &[f64],
        independent_col_row_y: Option<&[Vec<f64>]>,
        col_count: usize,
        row_count: usize,
        table_x: f64,
        table_y: f64,
        h_edges: &mut Vec<Vec<Option<BorderLine>>>,
        v_edges: &mut Vec<Vec<Option<BorderLine>>>,
        row_filter: Option<(usize, usize)>,
        row_y_shift: f64,
        split_y_offset: f64,
        split_offset_in_grid: bool,
        clamp_header_negative_para_offset: bool,
        inline_table_flow_y_shift: f64,
        header_footer_padding_compat: bool,
        cellzone_diagonal_origin_covered: &[Vec<bool>],
    ) {
        let mut independent_border_nodes: Vec<RenderNode> = Vec::new();
        for (cell_idx, cell) in table.cells.iter().enumerate() {
            let c = cell.col as usize;
            let r = cell.row as usize;
            if c >= col_count || r >= row_count {
                continue;
            }

            // 행 범위 필터: 보이는 행에 겹치지 않는 셀은 스킵
            let cell_end_row = (r + cell.row_span as usize).min(row_count);
            if let Some((sr, er)) = row_filter {
                if cell_end_row <= sr || r >= er {
                    continue;
                }
            }

            let cell_x = table_x + row_col_x[r][c];
            let cell_col_y = independent_col_row_y.and_then(|col_y| col_y.get(c));
            // row_y는 이미 시프트된 상태이므로 음수일 수 있음 (start_row 이전 행).
            // 독립 셀 높이가 있는 표는 해당 열의 누적 y를 사용한다.
            let raw_cell_y = table_y
                + cell_col_y
                    .and_then(|cy| cy.get(r).copied())
                    .unwrap_or(row_y[r]);
            let cell_y = if row_filter.is_some() {
                raw_cell_y.max(table_y)
            } else {
                raw_cell_y
            };
            let end_col = (c + cell.col_span as usize).min(col_count);
            let end_row = (r + cell.row_span as usize).min(row_count);
            let cell_w = row_col_x[r][end_col] - row_col_x[r][c];
            let raw_cell_h = cell_col_y
                .and_then(|cy| {
                    let start = cy.get(r).copied()?;
                    let end = cy.get(end_row).copied()?;
                    Some(end - start)
                })
                .unwrap_or_else(|| row_y[end_row] - row_y[r]);
            let cell_h = if row_filter.is_some() {
                // 클램프된 y에 맞게 높이도 조정
                (raw_cell_h - (cell_y - raw_cell_y)).max(0.0)
            } else {
                raw_cell_h
            };
            // [dupfix 2026-08-31] `split_offset_in_grid` 면 오프셋이 이미 격자(row_y)에
            // 반영돼 있으므로 내용은 **클램프 전** 격자 좌표(raw_cell_y)를 그대로 쓴다 —
            // 조각 상단으로 클램프된 start_row 만 그만큼 위에서 시작해 앞 쪽에 이미
            // 나온 부분이 위로 빠지고, 나머지 행은 격자와 정확히 맞물린다.
            let content_cell_y = if split_offset_in_grid {
                raw_cell_y
            } else if row_filter.is_some() {
                cell_y - split_y_offset
            } else {
                cell_y
            };

            let cell_id = tree.next_id();
            let mut cell_node = RenderNode::new(
                cell_id,
                RenderNodeType::TableCell(TableCellNode {
                    col: cell.col,
                    row: cell.row,
                    col_span: cell.col_span,
                    row_span: cell.row_span,
                    border_fill_id: cell.border_fill_id,
                    text_direction: cell.text_direction,
                    clip: true,
                    model_cell_index: Some(cell_idx as u32),
                }),
                BoundingBox::new(cell_x, cell_y, cell_w, cell_h),
            );

            // 셀 BorderFill 조회
            let border_style = if cell.border_fill_id > 0 {
                let idx = (cell.border_fill_id as usize).saturating_sub(1);
                styles.border_styles.get(idx)
            } else {
                None
            };

            // (a) 셀 배경
            self.render_cell_background(
                tree,
                &mut cell_node,
                border_style,
                cell_x,
                cell_y,
                cell_w,
                cell_h,
                bin_data_content,
            );

            // 셀 패딩 (cell.padding이 0이면 table.padding fallback)
            let (mut pad_left, mut pad_right, pad_top, pad_bottom) =
                self.resolve_cell_padding_for_context(cell, table, header_footer_padding_compat);

            let mut composed_paras: Vec<_> = cell
                .paragraphs
                .iter()
                .map(|p| compose_paragraph(p))
                .collect();

            // [Task #1073] 중첩 표 분할 연속 페이지(row_filter sr>0)에서 분할 시작 행보다
            // 먼저 시작한 rowspan 셀(r < sr)은 라벨이 이전 페이지에 이미 렌더됨 → 연속
            // 페이지에선 공란(영역/배경만, 텍스트 미렌더). 외부 표 advance_row_block_cut 의
            // rs>1 라벨 공란 정합. row_filter 는 중첩 표 분할 전용(외부 표는 별도 경로).
            if let Some((sr, _)) = row_filter {
                if sr > 0 && r < sr {
                    composed_paras.clear();
                }
            }

            // 텍스트 오버플로우 시 좌우 패딩 축소.
            // 1443 셀 안여백 샘플처럼 큰 명시 좌우 여백은 한컴과 같이 보존하되,
            // 기존 문서의 1~4mm급 일반 셀 여백은 종전 오버플로우 방어를 유지한다.
            let preserve_explicit_horizontal_padding =
                cell.apply_inner_margin && cell.padding.left.max(cell.padding.right) >= 1700;
            let (new_pl, new_pr) = self.shrink_cell_padding_for_overflow(
                pad_left,
                pad_right,
                cell_w,
                &composed_paras,
                &cell.paragraphs,
                styles,
                preserve_explicit_horizontal_padding,
            );
            pad_left = new_pl;
            pad_right = new_pr;

            let inner_x = cell_x + pad_left;
            let inner_width = (cell_w - pad_left - pad_right).max(0.0);
            let inner_height = (cell_h - pad_top - pad_bottom).max(0.0);

            // [Task #671] line_segs 비어 있는 셀 paragraph 의 단일 ComposedLine 압축
            // 결과를 셀 가용 너비 (inner_width) 에 맞춰 다중 ComposedLine 으로 재분할.
            // 한컴이 PARA_LINE_SEG 를 인코딩하지 않은 케이스 (samples/계획서.hwp) 의
            // 줄겹침 시각 결함 정정. 정상 line_segs 인코딩된 paragraph 는 무영향.
            for (cpi, para) in cell.paragraphs.iter().enumerate() {
                if let Some(comp) = composed_paras.get_mut(cpi) {
                    crate::renderer::composer::recompose_for_cell_width(
                        comp,
                        para,
                        inner_width,
                        styles,
                    );
                }
            }

            // AutoNumber(Page) 치환: 셀 내 쪽번호 필드를 현재 페이지 번호로 변환
            let current_pn = self.current_page_number.get();
            if current_pn > 0 {
                for (cpi, para) in cell.paragraphs.iter().enumerate() {
                    if para.controls.iter().any(|c| {
                        matches!(c, Control::AutoNumber(an)
                            if an.number_type == crate::model::control::AutoNumberType::Page)
                    }) {
                        if let Some(comp) = composed_paras.get_mut(cpi) {
                            self.substitute_page_auto_numbers_in_composed(para, comp, current_pn);
                        }
                    }
                }
            }

            // 인라인 이미지/도형 최대 높이
            let mut max_inline_height: f64 = 0.0;

            // 수직 정렬용 콘텐츠 높이
            // (A) composed 기반: LINE_SEG line_height 합산 + 비인라인 도형/그림
            let total_content_height: f64 = {
                let mut text_height: f64 = self.calc_composed_paras_content_height(
                    &composed_paras,
                    &cell.paragraphs,
                    styles,
                );
                for para in &cell.paragraphs {
                    text_height +=
                        self.paragraph_top_and_bottom_non_inline_flow_height(&para.controls);
                    for ctrl in &para.controls {
                        match ctrl {
                            Control::Picture(pic) => {
                                let pic_h = hwpunit_to_px(pic.common.height as i32, self.dpi);
                                if pic.common.treat_as_char {
                                    if pic_h > max_inline_height {
                                        max_inline_height = pic_h;
                                    }
                                }
                            }
                            Control::Shape(shape) => {
                                let shape_h = hwpunit_to_px(shape.common().height as i32, self.dpi);
                                if shape.common().treat_as_char {
                                    if shape_h > max_inline_height {
                                        max_inline_height = shape_h;
                                    }
                                }
                            }
                            Control::Equation(eq) => {
                                let eq_h = hwpunit_to_px(eq.common.height as i32, self.dpi);
                                if eq.common.treat_as_char {
                                    if eq_h > max_inline_height {
                                        max_inline_height = eq_h;
                                    }
                                } else {
                                    text_height += eq_h;
                                }
                            }
                            // [Task #1658] 중첩 표 높이를 composed(text_height)에 가산하지 않는다.
                            // 가산하면 stored vpos(last_seg_end, nested 포함) 및 아래 nested_bottom
                            // 과 double-count 되어 total_content_height 가 ~2× 과대 → Center/Bottom
                            // offset≈0 → 상단정렬(valign over-count, kkyu8925 제보). 중첩 표 기여는
                            // final max 의 vpos_height(B)·nested_bottom 이 담당하며, composed 의
                            // line_height 가 중첩을 반영하는 케이스는 composed 가, 미반영(과소)
                            // 케이스는 nested_bottom 이 max 로 보정한다(#44 under-count 가드 보존).
                            Control::Table(_) => {}
                            _ => {}
                        }
                    }
                }
                let composed_height = text_height.max(max_inline_height);

                // (B) vpos 기반: 마지막 문단의 vpos_end + 중첩 표 보정
                // LINE_SEG lh에 중첩 표 높이가 미반영된 경우를 보정
                let vpos_height = if cell.paragraphs.len() > 1 {
                    let last_para = cell.paragraphs.last().unwrap();
                    if let Some(seg) = last_para.line_segs.last() {
                        let mut last_end = seg.vertical_pos + seg.line_height;
                        // 마지막 문단에 중첩 표가 있고 lh가 표 높이보다 작으면 보정
                        for ctrl in &last_para.controls {
                            if let Control::Table(t) = ctrl {
                                let table_h = t.common.height as i32;
                                if table_h > seg.line_height {
                                    last_end += table_h - seg.line_height;
                                }
                            }
                        }
                        hwpunit_to_px(last_end, self.dpi)
                    } else {
                        0.0
                    }
                } else {
                    0.0
                };

                let nested_bottom =
                    self.calc_nested_controls_bottom_height(&cell.paragraphs, styles);
                let wrap_object_bottom =
                    self.calc_cell_wrap_objects_bottom_height(&cell.paragraphs);
                composed_height
                    .max(vpos_height)
                    .max(nested_bottom)
                    .max(wrap_object_bottom)
            };

            // 수직 정렬 (분할 표에서는 Top 강제 — 보이는 영역이 전체 셀보다 작음)
            let effective_valign = if row_filter.is_some() {
                VerticalAlign::Top
            } else {
                cell.vertical_align
            };
            // Task #347: HWP는 LineSeg.vertical_pos에 첫 줄의 절대 위치(셀 내부 컨텐츠 상단부터)
            // 를 기록한다. 다만 이 값을 모든 vertical_align에 곧바로 적용하면 Center/Bottom
            // 지정 셀도 Top처럼 배치된다. vpos 앵커링은 Top 셀의 세부 줄 위치 보정으로만
            // 사용하고, Center/Bottom은 전체 콘텐츠 높이 기반의 기존 정렬 계산을 유지한다.
            // 단, line_segs가 비어있는 Top 케이스는 기존 폴백 유지.
            // [Task #362] 셀 안에 nested table 이 있는 경우 vpos 적용 제외.
            // nested table 케이스에서 LineSeg.vpos 가 셀 콘텐츠 시작 오프셋 의미가 아니라
            // 셀 안의 누적 위치로 사용되어, vpos 를 추가하면 콘텐츠가 표 높이를 초과하여 클립 발생.
            // (kps-ai p56 case: 외부 셀 vpos=2000HU 가 추가되어 19.5px 클립.)
            let has_nested_table = cell
                .paragraphs
                .iter()
                .any(|p| p.controls.iter().any(|c| matches!(c, Control::Table(_))));
            let first_line_vpos = cell
                .paragraphs
                .first()
                .and_then(|p| p.line_segs.first())
                .map(|ls| hwpunit_to_px(ls.vertical_pos, self.dpi));
            // [Task #2211] 저장 LINE_SEG 흐름 extent(각 seg 의 vpos+lh 최댓값)가
            // 자체 스택 합(total_content_height)보다 작으면 — 예: 악보 셀처럼
            // 빈 앵커 줄이 TopAndBottom 그림 높이에 흡수된 문서 — 한컴 저장
            // 지오메트리를 신뢰한다: 정렬 기준 콘텐츠 높이를 저장 extent 로
            // 바꾸고, 문단 배치도 저장 vpos 스냅을 강제한다 (한컴 실측:
            // 가사 top = 셀 top + pad + 센터 오프셋(저장 extent 기준) + vpos).
            let stored_flow_extent = if !has_nested_table
                && !cell.paragraphs.is_empty()
                && cell.paragraphs.iter().all(|p| !p.line_segs.is_empty())
            {
                cell.paragraphs
                    .iter()
                    .flat_map(|p| p.line_segs.iter())
                    .filter(|s| s.vertical_pos >= 0 && s.line_height > 0)
                    .map(|s| hwpunit_to_px(s.vertical_pos + s.line_height, self.dpi))
                    .fold(0.0f64, f64::max)
            } else {
                0.0
            };
            // Square/중첩 표 등 비-flow 개체의 시각 bottom 은 저장 LINE_SEG 흐름에
            // 포함되지 않으므로(#1486 p19 Square 그림), 그런 개체가 저장 extent 를
            // 넘는 셀은 저장 흐름 신뢰 대상이 아니다 — TopAndBottom flow 개체만
            // 저장 vpos 에 흡수된다(악보 셀).
            let non_flow_object_extent = self
                .calc_nested_controls_bottom_height(&cell.paragraphs, styles)
                .max(self.calc_cell_wrap_objects_bottom_height(&cell.paragraphs));
            let trust_stored_cell_flow = (depth > 0 || table.common.treat_as_char)
                && stored_flow_extent > 0.0
                && stored_flow_extent + 0.5 < total_content_height
                && non_flow_object_extent <= stored_flow_extent + 0.5;
            let total_content_height = if trust_stored_cell_flow {
                stored_flow_extent
            } else {
                total_content_height
            };
            let use_top_vpos_anchor = matches!(effective_valign, VerticalAlign::Top);
            let text_y_start = if use_top_vpos_anchor
                && !has_nested_table
                && first_line_vpos.filter(|&v| v > 0.0).is_some()
            {
                // vpos는 셀 컨텐츠 상단(=cell_y+pad_top)으로부터의 첫 줄 top y 오프셋
                content_cell_y + pad_top + first_line_vpos.unwrap()
            } else {
                match effective_valign {
                    VerticalAlign::Top => content_cell_y + pad_top,
                    VerticalAlign::Center => {
                        let mechanical_offset =
                            (inner_height - total_content_height).max(0.0) / 2.0;
                        content_cell_y + pad_top + mechanical_offset
                    }
                    VerticalAlign::Bottom => {
                        content_cell_y + pad_top + (inner_height - total_content_height).max(0.0)
                    }
                }
            };

            // 세로쓰기 셀
            if cell.text_direction != 0 {
                let vert_inner_area = LayoutRect {
                    x: inner_x,
                    y: content_cell_y + pad_top,
                    width: inner_width,
                    height: inner_height,
                };
                self.layout_vertical_cell_text(
                    tree,
                    &mut cell_node,
                    &composed_paras,
                    &cell.paragraphs,
                    styles,
                    &vert_inner_area,
                    cell.vertical_align,
                    cell.text_direction,
                    section_index,
                    table_meta,
                    cell_idx,
                    enclosing_cell_ctx.clone(),
                );
            } else {
                self.layout_horizontal_cell_paragraphs(
                    tree,
                    table_node,
                    &mut cell_node,
                    cell,
                    &composed_paras,
                    table,
                    styles,
                    bin_data_content,
                    table_meta,
                    &enclosing_cell_ctx,
                    row_filter,
                    row_y,
                    effective_valign,
                    // [nest2 2026-08-31] 중첩 표 셀의 되감긴 저장 vpos 펴기.
                    // 최상위 표(depth==0)는 대상 아님 —
                    // `should_absorb_midpage_saved_vpos_reset` 가 따로 다룬다.
                    if depth > 0 {
                        let cut = row_filter
                            .filter(|&(start_row, _)| start_row == r && split_offset_in_grid)
                            .map(|_| cell_y - content_cell_y)
                            .filter(|offset| *offset > 0.5);
                        self.nested_cell_saved_flow(table, cell, r, cut)
                    } else {
                        None
                    }
                    .as_ref(),
                    HorizontalCellVars {
                        cell_idx,
                        r,
                        cell_y,
                        cell_h,
                        content_cell_y,
                        pad_top,
                        inner_x,
                        inner_width,
                        inner_height,
                        text_y_start,
                        use_top_vpos_anchor,
                        trust_stored_cell_flow,
                        has_nested_table,
                        section_index,
                        outline_numbering_id,
                        depth,
                        clamp_header_negative_para_offset,
                        inline_table_flow_y_shift,
                    },
                );
            } // else (가로쓰기)

            // 셀 내 각주 참조 번호 윗첨자
            for para in &cell.paragraphs {
                self.add_footnote_superscripts(tree, &mut cell_node, para, styles);
            }

            // (b) 셀 테두리를 수집한다. 열별 높이가 다른 표는 row_y 격자로
            // 테두리를 그릴 수 없으므로 셀 bbox 기준 라인을 별도로 생성한다.
            if let Some(bs) = border_style {
                if independent_col_row_y.is_some() {
                    independent_border_nodes.extend(render_cell_box_borders(
                        tree, bs, cell_x, cell_y, cell_w, cell_h,
                    ));
                } else {
                    collect_cell_borders(
                        h_edges,
                        v_edges,
                        c,
                        r,
                        cell.col_span as usize,
                        cell.row_span as usize,
                        &bs.borders,
                    );
                }
            }

            table_node.children.push(cell_node);

            // (c) 셀 대각선 렌더링 (셀 콘텐츠 위에 그림)
            let suppress_cell_diagonal = cell_span_has_cellzone_diagonal(
                cellzone_diagonal_origin_covered,
                r,
                c,
                cell.row_span as usize,
                cell.col_span as usize,
                row_count,
                col_count,
            );
            if let Some(bs) = border_style {
                if !suppress_cell_diagonal || border_style_has_center_line_only(bs) {
                    table_node.children.extend(render_cell_diagonal(
                        tree, bs, cell_x, cell_y, cell_w, cell_h,
                    ));
                }
            }
        }
        if !independent_border_nodes.is_empty() {
            table_node.children.extend(independent_border_nodes);
        }
    }

    pub(crate) fn calc_cell_controls_height(
        &self,
        cell: &crate::model::table::Cell,
        styles: &ResolvedStyleSet,
    ) -> f64 {
        let measurer = super::super::height_measurer::HeightMeasurer::new(self.dpi)
            .with_hwp3_variant(self.is_hwp3_variant.get());
        measurer.cell_controls_height(&cell.paragraphs, styles, 0, 0.0)
    }

    /// 중첩 표의 총 높이를 계산한다 (행 높이 합 + cell_spacing).
    /// MeasuredCell.line_heights에서 중첩 표가 추가 줄로 포함될 때의 높이와 일관되게 계산.
    pub(crate) fn calc_nested_table_height(
        &self,
        table: &crate::model::table::Table,
        styles: &ResolvedStyleSet,
    ) -> f64 {
        let col_count = table.col_count as usize;
        let row_count = table.row_count as usize;
        let row_heights = self.resolve_row_heights(table, col_count, row_count, None, styles, true);
        let cell_spacing = hwpunit_to_px(table.cell_spacing as i32, self.dpi);
        let om_top = hwpunit_to_px(table.outer_margin_top as i32, self.dpi);
        let om_bottom = hwpunit_to_px(table.outer_margin_bottom as i32, self.dpi);
        row_heights.iter().sum::<f64>()
            + cell_spacing * (row_count.saturating_sub(1) as f64)
            + om_top
            + om_bottom
    }

    /// 셀 내 중첩 표가 실제로 차지하는 하단 위치를 계산한다.
    ///
    /// 일부 HWP/HWPX는 중첩 표 문단의 LINE_SEG.line_height에 내부 표의 실제
    /// 높이를 반영하지 않는다. 렌더링/측정은 해당 문단의 vertical_pos에 중첩 표
    /// 측정 높이를 더한 값을 셀 콘텐츠 끝점 후보로 사용한다.
    pub(crate) fn calc_nested_controls_bottom_height(
        &self,
        paragraphs: &[Paragraph],
        styles: &ResolvedStyleSet,
    ) -> f64 {
        paragraphs
            .iter()
            .map(|p| {
                let nested_h: f64 = p
                    .controls
                    .iter()
                    .map(|ctrl| {
                        if let Control::Table(t) = ctrl {
                            self.calc_nested_table_height(t, styles)
                        } else {
                            0.0
                        }
                    })
                    .sum();
                if nested_h <= 0.0 {
                    0.0
                } else {
                    let para_top = p
                        .line_segs
                        .first()
                        .map(|s| hwpunit_to_px(s.vertical_pos, self.dpi))
                        .unwrap_or(0.0);
                    para_top + nested_h
                }
            })
            .fold(0.0f64, f64::max)
    }

    /// 셀의 content_offset 이후 실제 남은 콘텐츠 높이를 계산한다.
    /// MeasuredCell과 동일한 높이 로직을 사용한다 (pagination 엔진이 MeasuredCell 기준으로
    /// content_offset을 산출하므로 동일 기준이어야 함).
    pub(crate) fn calc_cell_remaining_content_height(
        &self,
        cell: &crate::model::table::Cell,
        styles: &ResolvedStyleSet,
        content_offset: f64,
    ) -> f64 {
        // MeasuredCell과 동일한 높이 계산:
        // 각 줄 h+ls, 단 셀의 마지막 줄(마지막 문단의 마지막 줄)은 ls 제외
        let mut total = 0.0;
        let cell_para_count = cell.paragraphs.len();
        for (pidx, p) in cell.paragraphs.iter().enumerate() {
            let comp = compose_paragraph(p);
            let para_style = styles.para_styles.get(p.para_shape_id as usize);
            let is_last_para = pidx + 1 == cell_para_count;
            let spacing_before = if pidx > 0 {
                para_style.map(|s| s.spacing_before).unwrap_or(0.0)
            } else {
                0.0
            };
            let spacing_after = if !is_last_para {
                para_style.map(|s| s.spacing_after).unwrap_or(0.0)
            } else {
                0.0
            };
            if comp.lines.is_empty() {
                // 중첩 표 컨트롤 문단: 실제 중첩 표 높이로 계산
                let nested_h: f64 = p
                    .controls
                    .iter()
                    .map(|ctrl| {
                        if let Control::Table(t) = ctrl {
                            self.calc_nested_table_height(t, styles)
                        } else {
                            0.0
                        }
                    })
                    .sum();
                let h = if nested_h > 0.0 {
                    nested_h
                } else {
                    hwpunit_to_px(400, self.dpi)
                };
                total += spacing_before + h + spacing_after;
            } else {
                // 중첩 표가 있는 문단: LINE_SEG 높이와 실제 중첩 표 높이 중 큰 값 사용
                let has_table_in_para = p.controls.iter().any(|c| matches!(c, Control::Table(_)));
                let line_count = comp.lines.len();
                let line_based_h: f64 = comp
                    .lines
                    .iter()
                    .enumerate()
                    .map(|(li, line)| {
                        let h = hwpunit_to_px(line.line_height, self.dpi);
                        let is_cell_last_line = is_last_para && li + 1 == line_count;
                        let ls = if !is_cell_last_line {
                            hwpunit_to_px(line.line_spacing, self.dpi)
                        } else {
                            0.0
                        };
                        spacing_before * (if li == 0 { 1.0 } else { 0.0 })
                            + h
                            + ls
                            + spacing_after * (if li + 1 == line_count { 1.0 } else { 0.0 })
                    })
                    .sum();
                if has_table_in_para {
                    let nested_h: f64 = p
                        .controls
                        .iter()
                        .map(|ctrl| {
                            if let Control::Table(t) = ctrl {
                                self.calc_nested_table_height(t, styles)
                            } else {
                                0.0
                            }
                        })
                        .sum();
                    total += nested_h.max(line_based_h);
                } else {
                    total += line_based_h;
                }
            }
        }
        (total - content_offset).max(0.0)
    }

    /// 셀 내 문단 줄 높이로부터 content_offset/content_limit 기준 줄 범위를 계산한다.
    pub(crate) fn compute_cell_line_ranges(
        &self,
        cell: &crate::model::table::Cell,
        composed_paras: &[ComposedParagraph],
        content_offset: f64,
        content_limit: f64,
        styles: &ResolvedStyleSet,
    ) -> Vec<(usize, usize)> {
        // 셀 콘텐츠의 cumulative position(누적 px) 기반 가시성 결정.
        // - LINE_SEG.vpos 는 컬럼 리셋이 발생하므로 셀 시작부터의 누적 위치로 사용 불가 → line_height + line_spacing 누적 사용.
        // - content_offset > 0: [0, content_offset) 영역의 콘텐츠는 이전 페이지 → 스킵.
        // - content_limit > 0: [0, content_limit] 영역의 콘텐츠만 표시.
        // - 중첩 표(atomic) 문단은 분할 불가 — 경계를 걸치면 한쪽 페이지에만 렌더링.
        let has_offset = content_offset > 0.0;
        let has_limit = content_limit > 0.0;

        // [Task #991] 분할 시작/중간 페이지(has_offset)의 줄 컷을 독립 재계산하지
        // 않고, 끝 페이지 패스(prefix 패스)에서 유도한다.
        //
        // 끝 페이지(`!has_offset`)와 시작 페이지가 분할 경계를 각자 계산하면,
        // `limit_reached` 전파(Task #485)·vpos 리셋 컷(Task #697)·vpos 동기화
        // (Task #700)가 두 경로에서 다르게 작동해 줄이 중복되거나 누락된다.
        // 모든 컷을 동일한 prefix 패스(`cell_line_prefix_counts`)로 통일하면,
        // - 시작 줄 = budget `content_offset` 안에 들어가는 prefix 줄 수
        // - 끝 줄   = budget `content_offset + content_limit` 안의 prefix 줄 수
        //   (limit 없으면 문단 전체)
        // 가 되어, 끝 페이지 포함분과 정확히 상보가 된다(중복·누락 불가).
        if has_offset {
            let skip = self.cell_line_prefix_counts(cell, composed_paras, content_offset, styles);
            let keep: Vec<usize> = if has_limit {
                self.cell_line_prefix_counts(
                    cell,
                    composed_paras,
                    content_offset + content_limit,
                    styles,
                )
            } else {
                composed_paras.iter().map(|c| c.lines.len()).collect()
            };
            return skip
                .iter()
                .zip(keep.iter())
                .map(|(&s, &e)| (s, e.max(s)))
                .collect();
        }

        let mut result = Vec::with_capacity(composed_paras.len());
        let mut cum: f64 = 0.0;
        // [Task #431] content_limit 은 현재 페이지에서 표시할 상대 길이(px) 의미이므로
        // 절대 좌표(cum 기반)와 비교하려면 content_offset 을 더해 절대 끝 좌표로 변환한다.
        // (Task #362 의 도입 시점에 단위 mismatch 가 있었음 — content_offset >= content_limit
        // 케이스에서 셀 내 문단이 즉시 break 되어 빈 페이지로 출력되던 결함 정정.)
        // [Task #656] abs_limit 그대로 사용 (epsilon 제거).
        // - Task #485 의 SPLIT_LIMIT_EPSILON = 2.0px 휴리스틱 마진은 typeset/layout 의
        //   trail_ls 비교 모델 어긋남을 흡수하던 임시방편이었음.
        // - 본질 정정: break 비교 시 마지막 visible 줄의 trail_ls 제외 (line_break_pos = cum + h).
        //   typeset 의 split_end_limit = avail_content 추정과 layout 의 셀 마지막 줄 trail_ls
        //   미렌더 모델 (is_cell_last_line) 과 일관 → epsilon 마진 없이 폰트 무관하게 정합.
        let abs_limit = if has_limit {
            content_offset + content_limit
        } else {
            0.0
        };

        // [Task #485 Bug-1] abs_limit 도달 후 렌더 차단 플래그.
        // 이전엔 inner break 만 빠져나와 다음 단락에서 같은 cum 으로 재평가 → 셀 마지막 단락(line_spacing 제외로 line_h 작아짐)이
        // abs_limit 안에 fit 하여 통과하는 out-of-order 결함 발생. 한 번 도달하면 이후 단락 모두 미렌더로 처리.
        let mut limit_reached = false;

        let total_paras = composed_paras.len();
        // [Task #700] 셀별 가드용 — 셀 첫 paragraph 의 LINE_SEG[0].vpos 가 0 이어야 한컴 정상 인코딩.
        let cell_first_vpos = cell
            .paragraphs
            .first()
            .and_then(|p| p.line_segs.first().map(|s| s.vertical_pos))
            .unwrap_or(-1);

        for (pi, (comp, para)) in composed_paras
            .iter()
            .zip(cell.paragraphs.iter())
            .enumerate()
        {
            // [Task #700] paragraph 진입 시 cum 을 LINE_SEG.vpos 절대값으로 동기화.
            // 한컴은 셀 콘텐츠 위치를 LINE_SEG.vpos 단위로 인코딩 (paragraph 사이 spacing 도 vpos
            // 차분에 흡수). rhwp 의 line_height + line_spacing + spacing_before/after 누적은
            // 한컴 vpos 단위와 ~수십 px 어긋나, split_end content_limit (한컴 vpos 단위) 와 비교 시
            // cut 위치가 어긋나는 회귀 (예: inner-table-01 cell[11] p[17] 까지 cut 해야 하는데
            // p[19] 까지 visible 처리). cum 을 vpos 절대값으로 동기화하여 한컴 정합화.
            //
            // [Task #697] 또한 한컴은 셀 내부 페이지 분할 위치에서 LINE_SEG.vpos 를 0 으로 리셋한
            // 인코딩을 사용 (예: cell[11] p[20] vpos=0). vpos 리셋 검출 시 cum 을 abs_limit 까지
            // 강제 진행시켜 후속 paragraph 들이 limit 초과로 cut.
            //
            // 가드:
            // - cell_first_vpos == 0 — 한컴 정상 인코딩 케이스만 (다른 케이스 회피, 회귀 방지)
            // - target_cum > cum — cum 만 전진 허용 (감소 금지, line metric 가 vpos 보다 큰 paragraph
            //   영향 차단)
            // - 차분 누적 (delta) 대신 절대 동기화 — paragraph 사이 spacing mismatch 누적으로 인한
            //   회귀 (form-002 등) 회피.
            if pi > 0 && cell_first_vpos == 0 {
                let prev_para = &cell.paragraphs[pi - 1];
                let prev_end_vpos = prev_para
                    .line_segs
                    .last()
                    .map(|s| s.vertical_pos + s.line_height)
                    .unwrap_or(-1);
                let cur_first_vpos = para.line_segs.first().map(|s| s.vertical_pos).unwrap_or(-1);
                if cur_first_vpos >= 0 && prev_end_vpos > 0 {
                    if cur_first_vpos < prev_end_vpos {
                        // vpos 리셋 — page-break 신호
                        if has_limit && cum < abs_limit {
                            cum = abs_limit;
                        }
                    } else {
                        // 정상 누적 — cum 을 vpos 절대값으로 동기화 (전진만)
                        let target_cum = hwpunit_to_px(cur_first_vpos, self.dpi);
                        if target_cum > cum {
                            cum = target_cum;
                        }
                    }
                }
            }

            let para_style = styles.para_styles.get(para.para_shape_id as usize);
            let is_last_para = pi + 1 == total_paras;
            // MeasuredCell 규칙: 첫 문단은 spacing_before 없음, 마지막 문단은 spacing_after 없음
            let raw_spacing_before = para_style.map(|s| s.spacing_before).unwrap_or(0.0);
            let spacing_before = if pi > 0 {
                raw_spacing_before
            } else if raw_spacing_before > 0.0 {
                let first_vpos = para
                    .line_segs
                    .first()
                    .map(|ls| hwpunit_to_px(ls.vertical_pos, self.dpi))
                    .unwrap_or(0.0)
                    .max(0.0);
                raw_spacing_before.min(first_vpos)
            } else {
                0.0
            };
            let spacing_after = if !is_last_para {
                para_style.map(|s| s.spacing_after).unwrap_or(0.0)
            } else {
                0.0
            };
            let line_count = comp.lines.len();

            // [Task #485 Bug-1] 한도 초과 후 후속 단락은 강제 미렌더 (시각 순서 보존).
            if limit_reached {
                let visible_count = if line_count == 0 { 0 } else { line_count };
                result.push((visible_count, visible_count));
                continue;
            }

            // 중첩 표 포함 문단(atomic) — line_count==0 또는 has_table_in_para
            let has_table_in_para = para.controls.iter().any(|c| matches!(c, Control::Table(_)));
            if line_count == 0 || has_table_in_para {
                let nested_h: f64 = para
                    .controls
                    .iter()
                    .map(|ctrl| {
                        if let Control::Table(t) = ctrl {
                            self.calc_nested_table_height(t, styles)
                        } else {
                            0.0
                        }
                    })
                    .sum();
                let para_h = if line_count == 0 {
                    let h = if nested_h > 0.0 {
                        nested_h
                    } else {
                        hwpunit_to_px(400, self.dpi)
                    };
                    spacing_before + h + spacing_after
                } else {
                    let line_based_h: f64 = comp
                        .lines
                        .iter()
                        .enumerate()
                        .map(|(li, line)| {
                            let h = hwpunit_to_px(line.line_height, self.dpi);
                            let ls = hwpunit_to_px(line.line_spacing, self.dpi);
                            let is_cell_last_line = is_last_para && li + 1 == line_count;
                            let mut lh = if !is_cell_last_line { h + ls } else { h };
                            if li == 0 {
                                lh += spacing_before;
                            }
                            if li == line_count - 1 {
                                lh += spacing_after;
                            }
                            lh
                        })
                        .sum();
                    nested_h.max(line_based_h)
                };

                let para_start_pos = cum;
                let para_end_pos = cum + para_h;
                cum = para_end_pos;

                // 가시성 결정: atomic — 한쪽 페이지에만 렌더링.
                // - content_offset 영역 안에 끝나면(이전 페이지 전체 포함됨) → 스킵
                // - content_limit 영역을 끝점이 초과하면 → 다음 페이지로 미룸
                // - offset 경계를 걸치면 현재 페이지(continuation)에서 렌더링
                //
                // [Task #362] 한 페이지보다 큰 nested table 예외:
                // para_h 가 content_limit 자체를 초과하는 경우 (한 페이지에 어떻게 해도 못 들어감)
                // atomic 미루기 대신 visible 로 표시 (다음 페이지 PartialTable continuation 으로 분할).
                // v0.7.3 의 처리 시멘틱과 동일.
                let was_on_prev = has_offset && para_end_pos <= content_offset;
                let bigger_than_page = has_limit && para_h > content_limit;
                // [Task #431] abs_limit (= content_offset + content_limit) 와 비교 (단위 정합)
                // [Task #656] epsilon 제거 — atomic 단락은 단일 단위로 visible/skip 결정
                let exceeds_limit = has_limit && para_end_pos > abs_limit && !bigger_than_page;
                let visible_count = if line_count == 0 { 0 } else { line_count };
                if was_on_prev || exceeds_limit {
                    // (n,n): 렌더 스킵 마커. line_count==0 이면 (0,0) 동일.
                    result.push((visible_count, visible_count));
                    // [Task #485 Bug-1] limit 초과 단락 발생 시 후속 단락 차단.
                    if exceeds_limit {
                        limit_reached = true;
                    }
                } else {
                    result.push((0, visible_count));
                }
                let _ = para_start_pos; // 추적 변수 (미사용 경고 회피)
                continue;
            }

            // 일반 문단: line 단위 누적 + 위치 기반 가시성
            let mut para_start = 0;
            let mut para_end = 0;
            let mut started = false;

            for (li, line) in comp.lines.iter().enumerate() {
                let h = hwpunit_to_px(line.line_height, self.dpi);
                let ls = hwpunit_to_px(line.line_spacing, self.dpi);
                let is_cell_last_line = is_last_para && li + 1 == line_count;
                let mut line_h = if !is_cell_last_line { h + ls } else { h };
                if li == 0 {
                    line_h += spacing_before;
                }
                if li == line_count - 1 {
                    line_h += spacing_after;
                }

                let line_end_pos = cum + line_h;

                if has_offset && line_end_pos <= content_offset {
                    // 이전 페이지에서 완전히 렌더링됨 → 스킵
                    cum = line_end_pos;
                    para_start = li + 1;
                    para_end = li + 1;
                    continue;
                }

                // [Task #656] break 비교 시 마지막 visible 줄의 trail_ls 제외.
                // - cum 누적은 line_h (h+ls) 그대로 (이전 줄들의 ls 는 다음 줄 직전 spacing 이므로 렌더)
                // - break 비교는 line_break_pos = cum + h (이 줄의 ls 제외) 로 비교
                //   → 이 줄이 visible 시 마지막 줄이면 trail_ls 미렌더 영역, abs_limit 안에 들어감
                // typeset 의 split_end_limit = avail_content 추정과 정합. 셀
                // is_cell_last_line 분기의 trail_ls 미렌더 모델과 동일 본질.
                // (Task #485 의 epsilon 휴리스틱 본질 정정 — 휴리스틱 마진 없이 일관된 모델, 폰트 무관.)
                let line_break_pos = cum + h;
                if has_limit && line_break_pos > abs_limit {
                    // [Task #485 Bug-1] outer 루프도 차단 — 후속 단락의 작은 line_h slip 방지.
                    limit_reached = true;
                    break;
                }

                cum = line_end_pos;
                if !started {
                    started = true;
                    // para_start 는 첫 가시 줄의 인덱스에 고정됨 (위 루프에서 갱신됨)
                }
                para_end = li + 1;
            }

            if !started {
                // 한 줄도 렌더링 안 됨: 모두 offset 영역에 있거나 limit 초과
                // → 누적은 이미 라인별로 처리됨
            }

            result.push((para_start, para_end));
        }

        result
    }

    /// [Task #991] 셀 콘텐츠를 누적하며 예산 `budget_px` 안에 들어가는 문단별 prefix
    /// 줄 수를 반환한다.
    ///
    /// 끝 페이지 패스(`compute_cell_line_ranges` 를 `offset=0, limit=budget` 로 호출)의
    /// 결과에서 추출한다. `offset=0` 이므로 재귀 호출은 `has_offset=false` 경로(끝 페이지
    /// 로직)를 타며 더 이상 재귀하지 않는다.
    ///
    /// 끝 페이지 결과 `(s, e)`:
    /// - `s == 0`: `e` 가 budget 안에 들어간 prefix 가시 줄 수.
    /// - `s != 0`: 한도 초과 스킵 마커 → prefix 0줄.
    fn cell_line_prefix_counts(
        &self,
        cell: &crate::model::table::Cell,
        composed_paras: &[ComposedParagraph],
        budget_px: f64,
        styles: &ResolvedStyleSet,
    ) -> Vec<usize> {
        let ranges = self.compute_cell_line_ranges(cell, composed_paras, 0.0, budget_px, styles);
        ranges
            .iter()
            .map(|&(s, e)| if s == 0 { e } else { 0 })
            .collect()
    }

    /// [Task #993] 한 셀의 콘텐츠를 "유닛" 시퀀스로 평탄화한다.
    ///
    /// 유닛 1개 = 합성 줄 1개 또는 중첩 표 atom 1개(중첩 표 문단 = 유닛 1개,
    /// 분할 불가). 유닛 높이는 `compute_cell_line_ranges`/`calc_visible_content_*`
    /// 의 줄 높이 계산과 동일 규칙(줄 h+ls, 셀 마지막 줄 ls 제외, 문단 첫·마지막
    /// 줄에 spacing_before/after). `hard_break_before` = 이 유닛 앞에 HWP vpos
    /// 리셋(셀 내부 페이지 분할, `[Task #697]`)이 있는가.
    fn nested_table_mixed_fragment_heights(
        &self,
        table: &crate::model::table::Table,
        styles: &ResolvedStyleSet,
    ) -> Vec<(f64, bool, f64)> {
        if table.row_count != 1 {
            return Vec::new();
        }

        let mut row_units: Vec<(f64, bool, f64)> = Vec::new();
        for cell in table.cells.iter().filter(|cell| cell.row == 0) {
            let (pad_left, pad_right, pad_top, pad_bottom) = self.resolve_cell_padding(cell, table);
            let cell_w = if cell.width < 0x8000_0000 {
                hwpunit_to_px(cell.width as i32, self.dpi)
            } else {
                0.0
            };
            let inner_width = (cell_w - pad_left - pad_right).max(0.0);
            let mut cell_units = Vec::new();
            for (pi, para) in cell.paragraphs.iter().enumerate() {
                let mut comp = compose_paragraph(para);
                crate::renderer::composer::recompose_for_cell_width(
                    &mut comp,
                    para,
                    inner_width,
                    styles,
                );
                // [#2279 axis A] 종전에는 comp.lines 빈 문단을 통째 skip 해 (a) 2단계
                // 중첩 표(빈 문단 소속)와 (b) 빈 문단 줄박스가 유닛에서 누락됐다 —
                // 86712 pi=172 r27 근거설명(25문단 + 3×12 + 5×4 내부표) 프래그먼트 합
                // 933px vs mt·한글 ~1402px 의 -448 주성분. 중첩 표는
                // calc_nested_table_height(행합+cs+outer margin, 측정 단일 출처),
                // 빈 문단은 #2169 em 줄박스 규칙으로 유닛화한다.
                let nested_h: f64 = para
                    .controls
                    .iter()
                    .map(|ctrl| {
                        if let Control::Table(t) = ctrl {
                            self.calc_nested_table_height(t, styles)
                        } else {
                            0.0
                        }
                    })
                    .sum();
                let empty_line_box = if comp.lines.is_empty()
                    && nested_h <= 0.0
                    && para.line_segs.is_empty()
                    && para.controls.is_empty()
                    && para.text.trim().is_empty()
                {
                    let fs = para
                        .char_shapes
                        .first()
                        .and_then(|cs| styles.char_styles.get(cs.char_shape_id as usize))
                        .map(|cs| cs.font_size)
                        .unwrap_or(0.0);
                    if fs > 0.0 {
                        fs
                    } else {
                        hwpunit_to_px(400, self.dpi)
                    }
                } else {
                    0.0
                };
                if comp.lines.is_empty() && nested_h <= 0.5 && empty_line_box <= 0.5 {
                    continue;
                }

                let para_style = styles.para_styles.get(para.para_shape_id as usize);
                if pi == 0 && pad_top > 0.5 {
                    cell_units.push((pad_top, false, 0.0));
                }
                if pi > 0 {
                    let spacing_before = para_style.map(|s| s.spacing_before).unwrap_or(0.0);
                    if spacing_before > 0.5 {
                        cell_units.push((spacing_before, false, 0.0));
                    }
                }
                for (li, line) in comp.lines.iter().enumerate() {
                    let raw_lh = hwpunit_to_px(line.line_height, self.dpi);
                    let corrected_h = match para_style {
                        Some(ps) => {
                            let max_fs = line
                                .runs
                                .iter()
                                .map(|r| {
                                    let ts = super::text_measurement::resolved_to_text_style(
                                        styles,
                                        r.char_style_id,
                                        r.lang_index,
                                    );
                                    if ts.font_size > 0.0 {
                                        ts.font_size
                                    } else {
                                        12.0
                                    }
                                })
                                .fold(0.0f64, f64::max);
                            crate::renderer::corrected_line_height_for_variant_synthetic(
                                raw_lh,
                                max_fs,
                                ps.line_spacing_type,
                                ps.line_spacing,
                                self.is_hwp3_variant.get()
                                    && para.line_segs.is_empty()
                                    && !para.text.is_empty(),
                            )
                        }
                        None => raw_lh,
                    };
                    // [#2279 axis A] 문단 말미 줄간격은 셀의 마지막 문단에서만 탈락 —
                    // mt(calc_para_lines_height / #2211 include_trailing_ls)와 정합.
                    // 종전 per-문단 탈락은 25문단 셀에서 -83px 과소(86712 r27).
                    let is_cell_last_para = pi + 1 == cell.paragraphs.len();
                    let line_spacing = if li + 1 == comp.lines.len() && is_cell_last_para {
                        0.0
                    } else {
                        hwpunit_to_px(line.line_spacing, self.dpi)
                    };
                    cell_units.push((corrected_h + line_spacing, false, corrected_h));
                }
                if nested_h > 0.5 {
                    cell_units.push((nested_h, false, nested_h));
                }
                if empty_line_box > 0.5 {
                    cell_units.push((empty_line_box, false, empty_line_box));
                }
                if pi + 1 < cell.paragraphs.len() {
                    let spacing_after = para_style.map(|s| s.spacing_after).unwrap_or(0.0);
                    if spacing_after > 0.5 {
                        cell_units.push((spacing_after, true, 0.0));
                    }
                }
            }
            if pad_bottom > 0.5 {
                cell_units.push((pad_bottom, true, 0.0));
            }
            // [#2279 진단] 1×1 중첩 셀 프래그먼트 분해 — 동작 불변.
            if let Ok(pat) = std::env::var("RHWP_DIAG_MIXFRAG") {
                if cell.paragraphs.iter().any(|p| p.text.contains(&pat)) {
                    let total: f64 = cell_units.iter().map(|(h, _, _)| *h).sum();
                    eprintln!(
                        "DIAG_MIXFRAG cell paras={} units={} total={:.1} inner_w={:.2}",
                        cell.paragraphs.len(),
                        cell_units.len(),
                        total,
                        inner_width,
                    );
                    for (pi, para) in cell.paragraphs.iter().enumerate() {
                        let mut comp = compose_paragraph(para);
                        crate::renderer::composer::recompose_for_cell_width(
                            &mut comp,
                            para,
                            inner_width,
                            styles,
                        );
                        let nctl = para.controls.len();
                        eprintln!(
                            "  p[{pi}] lines={} text_len={} ctrls={} ls_stored={} text={:?}",
                            comp.lines.len(),
                            para.text.chars().count(),
                            nctl,
                            para.line_segs.len(),
                            para.text.chars().take(16).collect::<String>(),
                        );
                    }
                }
            }
            if cell_units.len() > row_units.len() {
                row_units.resize(cell_units.len(), (0.0, true, 0.0));
            }
            for (idx, (h, trailing, content_h)) in cell_units.into_iter().enumerate() {
                if h > row_units[idx].0 {
                    row_units[idx] = (h, trailing, content_h);
                } else if (h - row_units[idx].0).abs() <= 0.5 {
                    row_units[idx].1 = row_units[idx].1 && trailing;
                    row_units[idx].2 = row_units[idx].2.max(content_h);
                }
            }
        }
        row_units
    }

    /// [Issue #2214] 표 단위 nested-text flag에 대한 문단 로컬 기여 여부.
    /// 편집 경로와 table-wide 계산이 같은 predicate를 사용하도록 단일화한다.
    pub(crate) fn paragraph_contributes_to_table_nested_text_flag(paragraph: &Paragraph) -> bool {
        !paragraph.text.trim().is_empty()
            && paragraph
                .controls
                .iter()
                .any(|control| matches!(control, Control::Table(_)))
    }

    /// [Issue #2063] 표에 "가시 텍스트 + 중첩 표"를 가진 셀이 하나라도 있는지 직접 계산한다.
    /// predicate table scan과 test counter는 이 helper에만 둔다.
    fn compute_table_nested_text_flag(&self, table: &crate::model::table::Table) -> bool {
        #[cfg(test)]
        self.table_nested_text_flag_scan_count
            .set(self.table_nested_text_flag_scan_count.get() + 1);
        table.cells.iter().any(|cell| {
            cell.paragraphs
                .iter()
                .any(Self::paragraph_contributes_to_table_nested_text_flag)
        })
    }

    /// [Issue #2063] 표에 "가시 텍스트 + 중첩 표"를 가진 셀이 하나라도 있는지(표 단위 불변량).
    /// `cell_units_uncached` 안에서 셀마다 계산되면 O(셀²)(52,694² ≈ 28억)로 폭증하므로
    /// 표 포인터를 키로 1회만 계산해 캐시한다(`cell_units_cache` 와 동일 조판 경계에서 clear).
    fn table_has_visible_text_with_nested_table(&self, table: &crate::model::table::Table) -> bool {
        let key = table as *const crate::model::table::Table as usize;
        if let Some(&cached) = self.table_nested_text_flag_cache.borrow().get(&key) {
            return cached;
        }
        let flag = self.compute_table_nested_text_flag(table);
        self.table_nested_text_flag_cache
            .borrow_mut()
            .insert(key, flag);
        flag
    }

    /// [Issue #2214] 텍스트 삽입 뒤 edited cell의 memoized units를 국소 무효화한다.
    /// 삽입은 local contribution을 true→false로 바꾸지 않는 단조 연산이다.
    ///
    /// cached owner flag가 false인데 edited paragraph가 false→true가 된 경우에만
    /// owner의 직접 cell units를 모두 제거하고, local witness로 flag를 true로 갱신한다.
    /// 이 direct-key 제거는 predicate 재스캔이 아니며 nested/unrelated table cache는 보존한다.
    pub(crate) fn invalidate_cell_units_after_text_insert(
        &self,
        edited_cell: &crate::model::table::Cell,
        owner_table: &crate::model::table::Table,
        local_before: bool,
        local_after: bool,
    ) {
        debug_assert!(
            !local_before || local_after,
            "text insert cannot remove a nested-text contribution"
        );

        let edited_cell_key = edited_cell as *const crate::model::table::Cell as usize;
        let owner_table_key = owner_table as *const crate::model::table::Table as usize;
        let cached_owner_flag = self
            .table_nested_text_flag_cache
            .borrow()
            .get(&owner_table_key)
            .copied();
        let local_became_true = !local_before && local_after;

        if local_became_true && cached_owner_flag == Some(false) {
            let mut cell_cache = self.cell_units_cache.borrow_mut();
            for cell in &owner_table.cells {
                let key = cell as *const crate::model::table::Cell as usize;
                cell_cache.remove(&key);
            }
            drop(cell_cache);
            self.table_nested_text_flag_cache
                .borrow_mut()
                .insert(owner_table_key, true);
            return;
        }

        self.cell_units_cache.borrow_mut().remove(&edited_cell_key);
        if local_became_true && cached_owner_flag.is_none() {
            // cell_units entry가 있으면 owner flag도 먼저 warm된다는 현재 cache invariant에
            // 따라 owner-wide eviction은 불필요하다. local witness로 future scan도 피한다.
            self.table_nested_text_flag_cache
                .borrow_mut()
                .insert(owner_table_key, true);
        }
    }

    /// [rnd30 2026-08-31] 중첩 표 **한 행**을 파일 저장 배치가 두 쪽에 나눠 뒀다는
    /// 증언(셀 문단 흐름의 vpos 리셋)을 찾아 그 지점을 행 좌표 px 로 돌려준다.
    ///
    /// 왜 필요한가 — 중첩 표의 행은 유닛 하나(atomic)라 남은 예산에 안 들어가면 **통째로**
    /// 다음 쪽으로 밀린다. 아래한글은 같은 행을 갈라 앞 쪽에 남기므로, 밀린 만큼 뒤 쪽들이
    /// 통째로 내려가 없던 쪽이 생긴다. 실측(연구개발계획서 pi=177 r0): 파일은 88.8px 을
    /// 앞 쪽에 남겼는데 rhwp 는 225.1px 을 통째 이월 → 마지막 쪽 꼬리가 223.7px 이어야
    /// 할 자리에 654.1px 이 남고, 그 차 430.4px 때문에 "작성요령" 상자가 80.8px 모자라
    /// 다음 쪽으로 밀려 유령 1쪽(p.30)이 생겼다.
    ///
    /// 근거는 오직 **파일이 저장한 배치**다 — 새 임계값을 만들지 않는다. 안전 조건:
    /// - 조각 어느 한쪽이라도 실글자가 없으면 분할하지 않는다(빈 조각 금지 2026-08-28).
    /// - 리셋이 있는 셀이 여럿이면 지점이 1px 안에서 일치할 때만.
    /// - 리셋이 없는 셀은 그 지점 전에 내용이 끝날 때만(행 안 셀들이 서로 다른 쪽에
    ///   걸리는 모호한 행은 제외).
    /// - 합성 줄(저장 배치 아님)이 섞인 셀이 있으면 제외.
    fn nested_row_stored_split_offset(
        &self,
        nt: &crate::model::table::Table,
        ri: usize,
    ) -> Option<f64> {
        // (분할지점 px, 콘텐츠 끝 px, 앞조각 글자, 뒤조각 글자)
        let mut cells: Vec<(Option<f64>, f64, bool, bool)> = Vec::new();
        for cell in nt
            .cells
            .iter()
            .filter(|c| c.row as usize == ri && c.row_span <= 1)
        {
            // 한컴 정상 인코딩(첫 문단 vpos=0) 한정 — Task #700 vpos 가드와 같은 전제.
            let first_vpos = cell
                .paragraphs
                .first()
                .and_then(|p| p.line_segs.first().map(|s| s.vertical_pos))
                .unwrap_or(-1);
            if first_vpos != 0 {
                return None;
            }
            let (_, _, pad_top, _) = self.resolve_cell_padding(cell, nt);
            let mut prev_end: i32 = 0;
            let mut split_hu: Option<i32> = None;
            let mut before_text = false;
            let mut after_text = false;
            for p in &cell.paragraphs {
                let has_text = p.text.chars().any(|c| c > '\u{001F}' && c != '\u{FFFC}');
                for seg in &p.line_segs {
                    if seg.tag & crate::model::paragraph::LineSeg::TAG_IMPLEMENTATION_PROPERTY != 0
                    {
                        return None;
                    }
                    if split_hu.is_none()
                        && prev_end > 0
                        && seg.vertical_pos >= 0
                        && seg.vertical_pos < prev_end
                    {
                        split_hu = Some(prev_end);
                    }
                    if has_text {
                        if split_hu.is_some() {
                            after_text = true;
                        } else {
                            before_text = true;
                        }
                    }
                    prev_end = seg.vertical_pos + seg.line_height;
                }
            }
            cells.push((
                split_hu.map(|hu| pad_top + hwpunit_to_px(hu, self.dpi)),
                pad_top + hwpunit_to_px(prev_end.max(0), self.dpi),
                before_text,
                after_text,
            ));
        }
        let mut agreed: Option<f64> = None;
        for (split, _, before_text, after_text) in &cells {
            let Some(off) = *split else { continue };
            if !before_text || !after_text || off <= 0.5 {
                return None;
            }
            match agreed {
                None => agreed = Some(off),
                Some(prev) if (prev - off).abs() <= 1.0 => {}
                Some(_) => return None,
            }
        }
        let off = agreed?;
        for (split, content_end, _, _) in &cells {
            if split.is_none() && *content_end > off + 1.0 {
                return None;
            }
        }
        Some(off)
    }

    /// [nest2 2026-08-31] **되감긴 저장 vpos 를 편(unwrap)** 문단별 첫 seg vpos.
    ///
    /// 왜 필요한가 — 아래한글은 중첩 표 셀 안에서 자기 쪽 경계를 `vertical_pos` 를 0 으로
    /// **되돌려** 저장한다. 그래서 원시 좌표가 **단조가 아니고**, 리셋 앞뒤 줄이 수치상 같은
    /// 띠를 차지한다. 배치가 원시 좌표를 그대로 쓰면
    ///   · 앞 조각(격자 미시프트, cap = 리셋 지점) → 양쪽이 다 들어와 **겹쳐 그려지고**
    ///   · 뒤 조각(격자를 그만큼 위로 시프트) → 양쪽이 다 본문 위로 밀려 **잘려 나간다**
    /// (실측 연구개발계획서 p.26: 5줄 자리에 10줄이 겹쳐 판독 불가, p.27 은 2줄만 남음).
    ///
    /// 술어와 더하는 폭은 `nested_row_stored_split_offset` 이 `split_hu` 를 잡을 때 쓰는
    /// **바로 그것**이다(`seg.vertical_pos < prev_end` / `base += prev_end`) — 새 임계·비율·
    /// 보정계수 0개. 되감기 폭은 고르는 게 아니라 **파일이 스스로 증언한 값**이다.
    ///
    /// 발동은 그 함수가 `Some` 인 중첩행에 한정한다(첫 문단 vpos==0 · 구현속성 세그 없음 ·
    /// 리셋 앞뒤 양쪽에 실글자 · 셀 여럿이면 ±1.0px 합의 · 리셋 없는 셀은 그 전에 내용 종료).
    /// 최상위 표 행은 대상이 아니다 — 그쪽은 `should_absorb_midpage_saved_vpos_reset` 이
    /// 의도적으로 다르게 다룬다.
    ///
    /// Unwrap the stored positions and retain the first within-paragraph
    /// restart when the visible row starts at the matching saved cut.
    fn nested_cell_saved_flow(
        &self,
        nt: &crate::model::table::Table,
        cell: &crate::model::table::Cell,
        ri: usize,
        visible_cut: Option<f64>,
    ) -> Option<NestedCellSavedFlow> {
        // 값싼 선행 판정 — 이 셀 자체에 되감김이 없으면 행 전수 스캔조차 하지 않는다.
        let mut prev_end: i32 = 0;
        let mut has_rewind = false;
        for p in &cell.paragraphs {
            for seg in &p.line_segs {
                if prev_end > 0 && seg.vertical_pos >= 0 && seg.vertical_pos < prev_end {
                    has_rewind = true;
                    break;
                }
                prev_end = seg.vertical_pos + seg.line_height;
            }
            if has_rewind {
                break;
            }
        }
        if !has_rewind {
            return None;
        }
        // 행 단위 증언 게이트(정본 술어 재사용).
        let saved_cut = self.nested_row_stored_split_offset(nt, ri)?;
        let resumes_at_saved_cut = visible_cut.is_some_and(|cut| (cut - saved_cut).abs() <= 1.0);
        let mut base: i32 = 0;
        let mut prev_end: i32 = 0;
        let mut paragraph_tops = Vec::with_capacity(cell.paragraphs.len());
        let mut continuation = None;
        for (para_index, para) in cell.paragraphs.iter().enumerate() {
            let mut first: Option<i32> = None;
            for (line_index, seg) in para.line_segs.iter().enumerate() {
                if prev_end > 0 && seg.vertical_pos >= 0 && seg.vertical_pos < prev_end {
                    if resumes_at_saved_cut
                        && base == 0
                        && seg.vertical_pos == 0
                        && line_index > 0
                        && seg.text_start > para.line_segs[line_index - 1].text_start
                    {
                        continuation = Some((para_index, line_index, prev_end));
                    }
                    base += prev_end;
                }
                if first.is_none() {
                    first = Some(base + seg.vertical_pos);
                }
                prev_end = seg.vertical_pos + seg.line_height;
            }
            paragraph_tops.push(first.unwrap_or(-1));
        }
        Some(NestedCellSavedFlow {
            paragraph_tops,
            continuation,
        })
    }

    /// [nest2 2026-08-31] 이 문단의 중첩행 유닛 중 **아래한글이 그 앞에서 쪽을 갈랐다**고
    /// 저장한 자리(`hard_break_before`)가 있는데 그 자리가 이 조각의 시작이 **아닌** 경우 참.
    ///
    /// 뜻 — 조판의 `relaxed_hard_break` 완화(`RowBreak` 표 + 열 ≤2 또는 행 >5)가 그 증언을
    /// **눌러** 그 행을 앞 쪽으로 끌어왔다는 것이다. 그런 앞 쪽은 그 행을 온전히 그릴 공간이
    /// 있다는 보장이 없다 — 실측: 연구개발계획서 p.8 은 그 행에 **1.4pt** 밖에 못 줬고
    /// (표머리 4칸 + 6줄 소실), P-HIS p.71 도 3줄 중 2줄만 그렸다(2줄 소실). 종전 폴백의
    /// "다음 쪽 통째 재렌더"가 바로 그 자리를 **가려 주고** 있었다.
    ///
    /// 그러므로 증언이 눌린 자리에서는 컷을 정본으로 삼지 않고 종전 폴백(마스크)을 유지한다.
    /// 이것은 임계가 아니라 **파일 증언 하나의 참/거짓**이다(새 상수 0개). 눌리지 않은
    /// 자리 — hb 가 아예 없거나 hb 자리가 곧 조각 시작인 자리 — 는 영향받지 않는다.
    ///
    /// 실측 폭(42문서 전수, 중첩행 유닛에 hb 보유): 연구개발·분만·P-HIS·분당서울대 4문서
    /// (hwp/hwpx 각 2건, 전부 `nr0`). FHIR·BTL시설은 hb 가 없어 새 경로를 그대로 탄다.
    pub(crate) fn para_nested_run_break_pressed(
        &self,
        cell: &crate::model::table::Cell,
        table: &crate::model::table::Table,
        styles: &ResolvedStyleSet,
        para_idx: usize,
        start_unit: usize,
    ) -> bool {
        self.cell_units(cell, table, styles)
            .iter()
            .enumerate()
            .any(|(i, u)| {
                u.para_idx == para_idx
                    && u.nested_row.is_some()
                    && u.hard_break_before
                    && i != start_unit
            })
    }

    /// [dupfix 2026-08-31] 컷 유닛 범위 → **이 문단이 낸** 중첩행 조각 범위.
    ///
    /// 반환 `(시작행, 시작행 안 오프셋 px, 끝행(exclusive), 끝행 조각 상한 px)`.
    /// 끝행 상한이 `Some(x)` 면 마지막 행은 위에서 `x` px 까지만 이 쪽 몫이다 — 아래한글이
    /// 그 행을 두 쪽에 나눠 저장했고(`nested_row_frag_offset`) 이 쪽이 **앞 조각**인 경우다.
    /// `None` 반환 = 이 문단은 per-중첩행 유닛을 내지 않았다(이 경로 대상 아님).
    ///
    /// ★문단 필터가 핵심이다 — 한 셀에 중첩 표가 둘 이상이면(실측: 연구개발 pi=177 ·
    /// P-HIS pi=1921 둘 다 셀 안 중첩 표 2개) 유닛의 `nested_row` 만으로는 어느 표의 행인지
    /// 가릴 수 없다. 유닛을 내는 분기(`cell_units_uncached`)가 **문단당 중첩 표 정확히 1개**를
    /// 요구하므로, 문단으로 좁히면 모호성이 사라진다. 종전 `cell.paragraphs.len() == 1`
    /// 게이트는 이 모호성을 셀 전체로 피하려다 다문단 호스트 셀을 통째로 놓쳤다.
    pub(crate) fn para_nested_cut_rows(
        &self,
        cell: &crate::model::table::Cell,
        table: &crate::model::table::Table,
        styles: &ResolvedStyleSet,
        para_idx: usize,
        start_unit: usize,
        end_unit: usize,
        nrow: usize,
    ) -> Option<(usize, f64, usize, Option<f64>)> {
        let units = self.cell_units(cell, table, styles);
        let mine = |u: &CellUnit| u.para_idx == para_idx && u.nested_row.is_some();
        if !units.iter().any(mine) {
            return None;
        }
        let lo = start_unit.min(units.len());
        let hi = end_unit.min(units.len()).max(lo);
        // 시작 — 컷 첫 유닛이 이 문단의 중첩행이면 그 행/오프셋 그대로, 아니면 이미 지나간
        // 중첩행의 다음 행(앞 문단 유닛에 걸린 경우 0).
        let (start_row, start_off) = units
            .get(lo)
            .filter(|u| u.para_idx == para_idx)
            .and_then(|u| u.nested_row.map(|r| (r.min(nrow), u.nested_row_frag_offset)))
            .unwrap_or_else(|| {
                let last = units[..lo]
                    .iter()
                    .filter(|u| mine(u))
                    .filter_map(|u| u.nested_row)
                    .max();
                (last.map(|r| (r + 1).min(nrow)).unwrap_or(0), 0.0)
            });
        // 끝 — 컷 안 마지막 중첩행 유닛. 바로 뒤에 같은 행의 조각이 더 있으면 이 쪽은
        // 그 행의 앞 조각까지만이므로 조각 경계를 상한으로 돌려준다.
        let mut end_row = start_row;
        let mut end_cap = None;
        if let Some(last_idx) = units[..hi]
            .iter()
            .enumerate()
            .rev()
            .find(|(_, u)| mine(u))
            .map(|(i, _)| i)
        {
            let r = units[last_idx].nested_row.unwrap_or(0);
            end_row = (r + 1).min(nrow);
            if let Some(next) = units.get(last_idx + 1) {
                if next.para_idx == para_idx
                    && next.nested_row == Some(r)
                    && next.nested_row_frag_offset > 0.5
                {
                    end_cap = Some(next.nested_row_frag_offset);
                }
            }
        }
        Some((start_row, start_off, end_row.max(start_row), end_cap))
    }

    /// [Task #1949] `cell_units_uncached` 의 메모이즈 래퍼. 거대 셀이 RowBreak 로
    /// 여러 페이지에 걸칠 때 각 페이지 컷 판정이 같은 셀 units 를 재계산하는 O(pages×cell)
    /// 폭증을 제거한다. 셀 포인터를 키로 표 단위 캐시(문서 재조판 경계에서 clear).
    pub(super) fn cell_units(
        &self,
        cell: &crate::model::table::Cell,
        table: &crate::model::table::Table,
        styles: &ResolvedStyleSet,
    ) -> std::sync::Arc<Vec<CellUnit>> {
        let key = cell as *const crate::model::table::Cell as usize;
        if let Some(cached) = self.cell_units_cache.borrow().get(&key) {
            return std::sync::Arc::clone(cached);
        }
        let units = std::sync::Arc::new(self.cell_units_uncached(cell, table, styles));
        self.cell_units_cache
            .borrow_mut()
            .insert(key, std::sync::Arc::clone(&units));
        units
    }

    fn cell_units_uncached(
        &self,
        cell: &crate::model::table::Cell,
        table: &crate::model::table::Table,
        styles: &ResolvedStyleSet,
    ) -> Vec<CellUnit> {
        let (pad_left, pad_right, pad_top, pad_bottom) = self.resolve_cell_padding(cell, table);
        let cell_w = if cell.width < 0x8000_0000 {
            hwpunit_to_px(cell.width as i32, self.dpi)
        } else {
            0.0
        };
        // [#2279 axis B 보류] 측정에 렌더의 오버플로 패딩 축소 폭을 적용하는 안은
        // 86712 산식 셀(측정 5줄 vs 렌더·한글 4줄)을 정합시키지만, 어드밴스가 사다리
        // 교정된 문서(80168 pi=1056 r7: 한글 PDF 8줄 실측)에서는 한글이 지키는 패딩을
        // 깨 7줄로 과소(157→156 회귀) — shrink 는 폰트 폭 오차의 문서별 보상재로,
        // 일반화 불가(#2279 코멘트). 측정 폭은 원 패딩 유지.
        let inner_width = (cell_w - pad_left - pad_right).max(0.0);
        let line_seg_is_synthetic = |seg: &crate::model::paragraph::LineSeg| {
            seg.tag & crate::model::paragraph::LineSeg::TAG_IMPLEMENTATION_PROPERTY != 0
        };
        let is_block_rowbreak_table = matches!(
            table.page_break,
            crate::model::table::TablePageBreak::RowBreak
        ) && !table.common.treat_as_char;
        let has_visible_text_with_nested_table =
            self.table_has_visible_text_with_nested_table(table);
        // [Task #700] vpos 동기화 가드와 동일 — 한컴 정상 인코딩(첫 문단 vpos=0) 한정.
        let cell_first_vpos = cell
            .paragraphs
            .first()
            .and_then(|p| p.line_segs.first().map(|s| s.vertical_pos))
            .unwrap_or(-1);
        let cell_has_local_vpos_origin = cell_first_vpos == 0
            || (is_block_rowbreak_table && (0..=500).contains(&cell_first_vpos));
        let preserve_linear_single_cell_vpos = is_block_rowbreak_table
            && table.row_count == 1
            && table.col_count == 1
            && (table.common.vertical_offset as i32) == 0
            && cell_first_vpos >= 0;
        let use_vpos_unit_positions = is_block_rowbreak_table
            && ((table.row_count > 1 && has_visible_text_with_nested_table)
                || preserve_linear_single_cell_vpos);
        let vpos_origin = if preserve_linear_single_cell_vpos {
            cell_first_vpos.max(0)
        } else {
            0
        };
        let normalized_vpos_px = |vertical_pos: i32| -> f64 {
            hwpunit_to_px((vertical_pos - vpos_origin).max(0), self.dpi)
        };
        let para_count = cell.paragraphs.len();
        // 파일이 셀 흐름의 끝을 스스로 기록했는가 — 아래 세 곳의 trailing ls 게이트.
        // ★측정(height_measurer 2단계·2-c단계)과 **반드시 같은 술어**여야 한다.
        // 컷만 좁히면 rowspan 이 걸친 행은 cut_row_heights 가 mt 를 그대로 써서 무변화이고,
        // 측정만 좁히면 cut_rows_match_measured(잡음 폭 0.5px)가 행마다 3.2px 로 깨진다.
        let cell_flow_is_file_attested = crate::renderer::cell_flow_end_is_file_attested(cell);
        let cell_has_visible_content = cell
            .paragraphs
            .iter()
            .any(|p| !p.text.trim().is_empty() || !p.controls.is_empty());
        let mut units: Vec<CellUnit> = Vec::new();
        let split_non_inline_extra =
            |extra_h: f64, top_and_bottom_h: f64, other_h: f64| -> (f64, f64) {
                if extra_h <= 0.5 {
                    return (0.0, 0.0);
                }
                if top_and_bottom_h <= 0.5 {
                    return (0.0, extra_h);
                }
                if other_h <= 0.5 {
                    return (extra_h, 0.0);
                }
                let total_h = top_and_bottom_h + other_h;
                let top_extra = extra_h * (top_and_bottom_h / total_h);
                (top_extra, extra_h - top_extra)
            };
        let append_fragment_units =
            |units: &mut Vec<CellUnit>, para_idx: usize, mut non_inline_h: f64| {
                const FILLER_UNIT_PX: f64 = 16.0;
                while non_inline_h > 0.5 {
                    let h = non_inline_h.min(FILLER_UNIT_PX);
                    units.push(CellUnit {
                        height: h,
                        trailing_ls: 0.0,
                        hard_break_before: false,
                        vpos_gap_before: false,
                        para_idx,
                        vis_start: 0,
                        vis_end: 0,
                        nested_row: None,
                        nested_row_frag_offset: 0.0,
                        mixed_nested_fragment: false,
                        mixed_nested_trailing: false,
                        mixed_nested_content_height: 0.0,
                        top_and_bottom_flow: false,
                        empty_spacer: false,
                        has_content: false,
                    });
                    non_inline_h -= h;
                }
            };
        let append_atomic_unit = |units: &mut Vec<CellUnit>, para_idx: usize, non_inline_h: f64| {
            if non_inline_h <= 0.5 {
                return;
            }
            units.push(CellUnit {
                height: non_inline_h,
                trailing_ls: 0.0,
                hard_break_before: false,
                vpos_gap_before: false,
                para_idx,
                vis_start: 0,
                vis_end: 0,
                nested_row: None,
                nested_row_frag_offset: 0.0,
                mixed_nested_fragment: false,
                mixed_nested_trailing: false,
                mixed_nested_content_height: 0.0,
                top_and_bottom_flow: true,
                empty_spacer: false,
                has_content: true,
            });
        };
        let append_non_inline_units = |units: &mut Vec<CellUnit>,
                                       para_idx: usize,
                                       extra_h: f64,
                                       top_and_bottom_h: f64,
                                       other_h: f64| {
            let (top_extra_h, other_extra_h) =
                split_non_inline_extra(extra_h, top_and_bottom_h, other_h);
            // TopAndBottom flow 는 그림/도형이 통째로 다음 조각에 넘어가야 해서 atomic 으로
            // 유지한다. Square/Tight/Through flow 는 텍스트 박스 꼬리가 페이지를 걸쳐
            // 이어질 수 있으므로 기존 fragment 모델을 유지한다.
            append_fragment_units(units, para_idx, other_extra_h);
            append_atomic_unit(units, para_idx, top_extra_h);
        };
        // [B안 2026-08-27] 유닛→파일 LINE_SEG 대응표(units 와 평행). Some((문단, seg)) =
        // 이 유닛이 그 seg 에서 시작. 파일 실배치 런 경계를 유닛 경계로 옮기는 데 쓴다.
        // 합성 줄이 파일 seg 와 1:1 이 아닌 문단(TAC \n 병합, line_segs 없는 문단의
        // 재분할 등)이 하나라도 있으면 대응이 어긋나므로 셀 전체를 보정 불가로 둔다.
        let mut unit_seg_ids: Vec<Option<(usize, usize)>> = Vec::new();
        let mut vpos_mappable = true;
        for (pi, p) in cell.paragraphs.iter().enumerate() {
            let is_block_rowbreak = matches!(
                table.page_break,
                crate::model::table::TablePageBreak::RowBreak
            ) && !table.common.treat_as_char;
            let (para_top_and_bottom_h, para_other_non_inline_h) =
                self.paragraph_cell_non_inline_control_flow_parts(&p.controls);
            let para_non_inline_h = para_top_and_bottom_h + para_other_non_inline_h;
            let mut comp = compose_paragraph(p);
            crate::renderer::composer::recompose_for_cell_width(&mut comp, p, inner_width, styles);
            // [#2291] 부실 저장(ls==1 인데 실폭 초과) 문단 재분할 — 가로쓰기 셀 한정.
            if cell.text_direction == 0
                && !(is_block_rowbreak
                    && crate::renderer::composer::preserve_saved_cell_continuation(
                        cell,
                        pi,
                        &mut comp,
                        inner_width,
                        styles,
                    ))
            {
                crate::renderer::composer::recompose_stored_single_line_if_overflowing(
                    &mut comp,
                    p,
                    inner_width,
                    styles,
                );
            }
            let para_style = styles.para_styles.get(p.para_shape_id as usize);
            let is_empty_spacer_para = p.text.trim().is_empty() && p.controls.is_empty();
            let preserve_vpos_empty_spacer = preserve_linear_single_cell_vpos
                && is_empty_spacer_para
                && p.line_segs.len() == 1
                && p.line_segs
                    .first()
                    .is_some_and(|seg| seg.vertical_pos >= cell_first_vpos);
            let collapse_empty_rowbreak_spacer = is_block_rowbreak
                && table.row_count == 1
                && table.col_count == 1
                && is_empty_spacer_para
                && cell_has_visible_content
                && !preserve_vpos_empty_spacer;
            let is_last_para = pi + 1 == para_count;
            // [Task #1488] 가시 텍스트 문단 여부 — 비가시(빈) 오버레이 스페이서 문단이 만든
            // vpos 리셋을 하드 브레이크(강제 페이지 분할)에서 제외하기 위한 게이트.
            // 가시 텍스트 문단 사이 리셋(Task #993 의도)은 그대로 하드 브레이크로 보존한다.
            let para_has_visible_text = p.text.chars().any(|c| c > '\u{001F}' && c != '\u{FFFC}');
            let para_uses_synthetic_line_segs =
                !p.line_segs.is_empty() && p.line_segs.iter().all(|seg| line_seg_is_synthetic(seg));
            let raw_spacing_before = para_style.map(|s| s.spacing_before).unwrap_or(0.0);
            let spacing_before = if pi > 0 {
                raw_spacing_before
            } else if self.is_hwpx_source.get()
                && is_block_rowbreak
                && para_uses_synthetic_line_segs
            {
                // HWPX 에서 lineSegArray 가 누락된 표 셀 문단은 reflow 로 합성되지만,
                // ParaShape 의 spacing_before 는 여전히 문서 속성이다. 저장 HWP 는
                // 첫 줄 vpos 에 이 값을 반영하므로 row cut 측정도 같은 값을 사용한다.
                raw_spacing_before
            } else if raw_spacing_before > 0.0 {
                let first_vpos = p
                    .line_segs
                    .first()
                    .map(|ls| hwpunit_to_px(ls.vertical_pos, self.dpi))
                    .unwrap_or(0.0)
                    .max(0.0);
                raw_spacing_before.min(first_vpos)
            } else {
                0.0
            };
            let spacing_after = if !is_last_para {
                para_style.map(|s| s.spacing_after).unwrap_or(0.0)
            } else {
                0.0
            };
            // vpos 리셋 검출: 직전 문단 끝보다 현재 문단 시작 vpos 가 작으면 리셋.
            let reset_before = if pi > 0 && cell_has_local_vpos_origin {
                let prev = &cell.paragraphs[pi - 1];
                match (prev.line_segs.last(), p.line_segs.first()) {
                    (Some(prev_seg), Some(cur_seg))
                        if !line_seg_is_synthetic(prev_seg) && !line_seg_is_synthetic(cur_seg) =>
                    {
                        let prev_end = prev_seg.vertical_pos + prev_seg.line_height;
                        cur_seg.vertical_pos >= 0 && prev_end > 0 && cur_seg.vertical_pos < prev_end
                    }
                    _ => false,
                }
            } else {
                false
            };
            let prev_para_has_mixed_nested_table = if pi > 0 {
                let prev = &cell.paragraphs[pi - 1];
                !prev.text.trim().is_empty()
                    && prev.controls.iter().any(|c| matches!(c, Control::Table(_)))
            } else {
                false
            };
            let vpos_gap_threshold_hu = (12.0 / self.dpi * 7200.0).round() as i32;
            let vpos_gap_before_para = if use_vpos_unit_positions && pi > 0 && cell_first_vpos == 0
            {
                let prev = &cell.paragraphs[pi - 1];
                match (prev.line_segs.last(), p.line_segs.first()) {
                    (Some(prev_seg), Some(cur_seg))
                        if !line_seg_is_synthetic(prev_seg) && !line_seg_is_synthetic(cur_seg) =>
                    {
                        let prev_end =
                            prev_seg.vertical_pos + prev_seg.line_height + prev_seg.line_spacing;
                        cur_seg.vertical_pos >= 0
                            && prev_end > 0
                            && cur_seg.vertical_pos > prev_end + vpos_gap_threshold_hu
                    }
                    _ => false,
                }
            } else {
                false
            };
            let line_reset_before = |li: usize| -> bool {
                if li == 0 {
                    return reset_before;
                }
                if !cell_has_local_vpos_origin {
                    return false;
                }
                let Some(prev) = p.line_segs.get(li - 1) else {
                    return false;
                };
                let Some(cur) = p.line_segs.get(li) else {
                    return false;
                };
                if line_seg_is_synthetic(prev) || line_seg_is_synthetic(cur) {
                    return false;
                }
                let prev_end = prev.vertical_pos + prev.line_height;
                cur.vertical_pos >= 0 && prev_end > 0 && cur.vertical_pos < prev_end
            };
            // [Task #993] 줄 높이는 렌더러(layout_composed_paragraph)와 동일하게
            // corrected_line_height 를 적용한다 — raw line_height 가 폰트보다
            // 작은 폴백 케이스에서 렌더러가 키운 높이를 컷 측정이 따라가지
            // 못하면 분할 표가 페이지를 넘는다(측정 공간 불일치).
            // [#2070 실험] 셀 마지막 줄 인덱스 - em 공식 게이트.
            let cell_last_line_idx = if is_last_para && !comp.lines.is_empty() {
                Some(comp.lines.len() - 1)
            } else {
                None
            };
            let corrected_h = |line: &ComposedLine, li: usize| -> f64 {
                let raw_lh = hwpunit_to_px(line.line_height, self.dpi);
                // [Task #1811] HWPX RowBreak 셀의 synthetic lineSeg 는 저장 근거가 아니라
                // reflow 산물이다. row cut 측정에서 다시 corrected_line_height 를 적용하면
                // HWP 기준보다 줄 유닛이 커져 p4→p5 split 이 한 유닛 빨라진다.
                if self.is_hwpx_source.get() && is_block_rowbreak && para_uses_synthetic_line_segs {
                    return raw_lh;
                }
                // [#2112] 실제 저장 LINE_SEG 를 보유한 셀 문단은 저장 줄높이를 신뢰한다.
                // 한글은 압축 줄높이(lh < 글자크기)를 저장값대로 렌더하는데 corrected
                // 보정이 fs×줄간격% 로 대체해 행높이가 부풀었다(39607: 행별 +3.8~
                // +76.8px, 표 합계 +335px → 다쪽 표 쪽수 밀림). 보정은 lineseg 부재
                // 폴백(#674/#993 원 목적)에만 유지.
                if p.line_segs.iter().any(|ls| !line_seg_is_synthetic(ls)) {
                    return raw_lh;
                }
                match para_style {
                    Some(ps) => {
                        let max_fs = line
                            .runs
                            .iter()
                            .map(|r| {
                                let ts = super::text_measurement::resolved_to_text_style(
                                    styles,
                                    r.char_style_id,
                                    r.lang_index,
                                );
                                if ts.font_size > 0.0 {
                                    ts.font_size
                                } else {
                                    12.0
                                }
                            })
                            .fold(0.0f64, f64::max);
                        // [#2169] NO_LS 순수 빈 문단(runs 없음 → max_fs=0)은 한글이
                        // 완전한 em 줄박스로 취급(80168 r4: 한글 = 10줄×em + 9gap 정확).
                        // 문단 char shape fs 로 폴백 — 컨트롤 앵커 문단은 제외(r6 중첩).
                        let max_fs = if max_fs <= 0.0
                            && crate::renderer::para_has_no_stored_line_segs(p)
                            && p.controls.is_empty()
                        {
                            p.char_shapes
                                .first()
                                .and_then(|cs| styles.char_styles.get(cs.char_shape_id as usize))
                                .map(|cs| cs.font_size)
                                .unwrap_or(0.0)
                        } else {
                            max_fs
                        };
                        // [Issue #1842] 부재 LINE_SEG 셀의 placeholder(400)→corrected
                        // max_fs*ls% 팽창을 em 으로 교정 — CellBreak 표.
                        // [#2150/#2169] 일반화: 한글 NO_LS fresh 공식 — 비마지막 줄
                        // fs×ls% 동치 + 셀 마지막 줄만 em (ls 사다리 + 80168 per-row 확정).
                        crate::renderer::corrected_line_height_for_variant_synthetic(
                            raw_lh,
                            max_fs,
                            ps.line_spacing_type,
                            ps.line_spacing,
                            crate::renderer::para_has_no_stored_line_segs(p)
                                && (!p.text.is_empty() || p.controls.is_empty())
                                && (matches!(table.page_break, TablePageBreak::CellBreak)
                                    // [#2070 실험] 셀 마지막 줄 = em (5축 전면).
                                    || cell_last_line_idx == Some(li)),
                        )
                    }
                    None => raw_lh,
                }
            };
            let has_table_in_para = p.controls.iter().any(|c| matches!(c, Control::Table(_)));
            let para_has_top_and_bottom_non_inline_control =
                p.controls.iter().any(|control| match control {
                    Control::Picture(pic) => matches!(pic.common.text_wrap, TextWrap::TopAndBottom),
                    Control::Shape(shape) => {
                        let common = shape.common();
                        matches!(common.text_wrap, TextWrap::TopAndBottom)
                    }
                    _ => false,
                });
            let line_count = comp.lines.len();
            let line_core_height: f64 = comp
                .lines
                .iter()
                .enumerate()
                .map(|(li, line)| corrected_h(line, li))
                .sum();
            let para_non_inline_extra_h = if p.text.trim().is_empty() && line_count > 0 {
                (para_non_inline_h - line_core_height).max(0.0)
            } else {
                para_non_inline_h
            };
            let para_top_and_bottom_flow_unit =
                para_has_top_and_bottom_non_inline_control && !para_has_visible_text;
            let mut unit_cum = units.iter().map(|u| u.height).sum::<f64>();
            // [Task #1073] 텍스트 없는 문단(가시 텍스트 없음 — 합성 줄은 placeholder)에 단일
            // 중첩 표가 있고 그 표가 2행 이상이면 per-중첩행 유닛으로 분해 — advance_row_cut 가
            // 중첩 표 행 경계에서 페이지 분할할 수 있게 한다. whole-row 높이 합은
            // calc_nested_table_height 와 정확히 일치(드리프트 0):
            // Σ row_h + cs*(n-1) + om_top + om_bottom + spacing.
            // 2단계+ 중첩/텍스트 동거 문단은 아래 atom 폴백 유지(범위 외).
            if has_table_in_para && p.text.trim().is_empty() {
                let nested_tables: Vec<&crate::model::table::Table> = p
                    .controls
                    .iter()
                    .filter_map(|c| match c {
                        Control::Table(t) => Some(t.as_ref()),
                        _ => None,
                    })
                    .collect();
                if nested_tables.len() == 1 && nested_tables[0].row_count >= 2 {
                    let nt = nested_tables[0];
                    let ncol = nt.col_count as usize;
                    let nrow = nt.row_count as usize;
                    // 분할 컷은 저장된 표 높이보다 실제 콘텐츠 높이를 기준으로 잡아야
                    // page-larger 중첩 표가 한컴처럼 행 단위로 이어진다.
                    // [#2148/#2169] NO_LS 중첩 표(왕복 synthetic 포함)만 선언-fit
                    // (fit_row_heights_to_common_height, 성장 전용) — 저장 lineseg
                    // 문서는 #1073 콘텐츠 기준 유지 (자기-export HWPX 왕복 정합).
                    let nt_all_no_ls = nt
                        .cells
                        .iter()
                        .all(|c| c.paragraphs.iter().all(|p| p.line_segs.is_empty()));
                    // [2026-09-06] 호스트 문단의 저장 lineseg lh 가 중첩 표 선언 높이(컨트롤 h)를 담으면 한컴이
                    // 그 표를 선언대로(행 선언 + 바깥여백) 배치했다는 파일 증언이다 → 선언-fit(성장 전용). 콘텐츠
                    // 기준은 저장 lh 가 선언보다 작을 때(자기-export 왕복 등)만. 분만취약지 sec2 첫 표 (3,3):
                    // 저장 lh 26282 = 컨트롤 h 26282 인데 콘텍츠 기준 25710 → 연속분 −7.6px → 4행 컷 한 줄 과다.
                    let host_lh_attests_declared = nt.common.height < 0x8000_0000
                        && p.line_segs.first().is_some_and(|s| {
                            s.tag & crate::model::paragraph::LineSeg::TAG_IMPLEMENTATION_PROPERTY == 0
                                && s.line_height > 0
                                && i64::from(s.line_height) + 10 >= i64::from(nt.common.height)
                        });
                    let rhs = if nt_all_no_ls || host_lh_attests_declared {
                        self.resolve_row_heights(nt, ncol, nrow, None, styles, true)
                    } else {
                        self.resolve_row_heights_for_content(nt, ncol, nrow, None, styles, true)
                    };
                    // [2026-09-06] 중첩 표 줄도 한 줄이다 — 저장 seg (y, lh=표 높이, sb) 의 뒤 줄간격을 마지막 중첩 행
                    // 뒤에 둔다(텍스트 줄과 같은 포함 규칙: 셀 마지막 문단은 제외, 파일 증언 예외 동일). 분만 (3,3):
                    // seg (0, 26282, 540) 의 540HU(7.2px)가 종전엔 어디에도 없어 다음 문단이 7.2px 위에 놓였다.
                    let nested_line_ls = p
                        .line_segs
                        .first()
                        .filter(|s| {
                            s.tag & crate::model::paragraph::LineSeg::TAG_IMPLEMENTATION_PROPERTY == 0
                        })
                        .map(|s| hwpunit_to_px(s.line_spacing.max(0), self.dpi))
                        .or_else(|| comp.lines.first().map(|l| hwpunit_to_px(l.line_spacing.max(0), self.dpi)))
                        .unwrap_or(0.0);
                    let nested_is_block_rowbreak = matches!(
                        table.page_break,
                        crate::model::table::TablePageBreak::RowBreak
                    ) && !table.common.treat_as_char;
                    let include_nested_trailing_ls = (!is_last_para
                        || (para_count > 1 && !cell_flow_is_file_attested))
                        && (!is_last_para || !nested_is_block_rowbreak);
                    // [빈 조각 정밀화 2026-08-29] 행별 실글자 유무 — 격자만 그려지는 빈
                    // 기입란 행이 has_content=참으로 잡히면 "빈 종단 조각 기각"(typeset)과
                    // 빈 조각 흡수가 모두 막힌다(실측 P-HIS p.198: 격자 25개·글자 0의
                    // 유령 쪽). 행에 공백 아닌 글자가 있을 때만 참.
                    let mut row_has_glyph = vec![false; nrow];
                    for c in &nt.cells {
                        if c.paragraphs.iter().any(|pp| !pp.text.trim().is_empty()) {
                            let r0 = c.row as usize;
                            let r1 = (r0 + (c.row_span.max(1) as usize)).min(nrow);
                            for r in r0..r1 {
                                row_has_glyph[r] = true;
                            }
                        }
                    }
                    let ncs = hwpunit_to_px(nt.cell_spacing as i32, self.dpi);
                    let om_top = hwpunit_to_px(nt.outer_margin_top as i32, self.dpi);
                    let om_bot = hwpunit_to_px(nt.outer_margin_bottom as i32, self.dpi);
                    for (ri, rh) in rhs.iter().enumerate() {
                        // 행 높이에 붙는 여백을 앞/뒤로 나눠 둔다 — 저장 분할 조각의
                        // 앞 조각에는 앞 여백만, 뒤 조각에는 뒤 여백만 실린다.
                        let mut lead_extra = 0.0f64;
                        let mut trail_extra = 0.0f64;
                        let hard_break_before = reset_before && ri == 0;
                        let mut vpos_gap_before = vpos_gap_before_para && ri == 0;
                        if use_vpos_unit_positions && ri == 0 && !hard_break_before {
                            if let Some(seg) = p.line_segs.first() {
                                let target_top = normalized_vpos_px(seg.vertical_pos);
                                if target_top > unit_cum {
                                    lead_extra += target_top - unit_cum;
                                    vpos_gap_before = true;
                                }
                            }
                        }
                        if ri + 1 < nrow {
                            trail_extra += ncs;
                        }
                        if ri == 0 {
                            lead_extra += om_top + spacing_before;
                        }
                        if ri + 1 == nrow {
                            trail_extra += om_bot + spacing_after;
                            if include_nested_trailing_ls {
                                trail_extra += nested_line_ls;
                            }
                        }
                        let uh = *rh + lead_extra + trail_extra;
                        // [rnd30 2026-08-31] 이 행을 아래한글이 두 쪽에 나눠 뒀다는 저장
                        // 증언이 있으면 그 지점에서 유닛을 둘로 낸다. 높이 합은 그대로라
                        // 예산이 그 사이에 떨어지지 않는 문서는 동작이 완전히 동일하다
                        // (강제 분할 아님 — hard_break_before 를 세우지 않는다).
                        let frag_split = self
                            .nested_row_stored_split_offset(nt, ri)
                            .filter(|off| *off > 0.5 && *off + 0.5 < *rh);
                        let frag_heights: Vec<(f64, f64)> = match frag_split {
                            // (유닛 높이, 행 안 시작 오프셋)
                            Some(off) => vec![
                                (lead_extra + off, 0.0),
                                (*rh - off + trail_extra, off),
                            ],
                            None => vec![(uh, 0.0)],
                        };
                        for (fi, (fh, frag_off)) in frag_heights.into_iter().enumerate() {
                            // 단일 유닛(분할 없음) 또는 분할의 뒤 조각만 trail_extra 를 싣는다.
                            let frag_off_is_trailing = frag_split.is_none() || fi == 1;
                            units.push(CellUnit {
                                height: fh,
                                // [A 확장 2026-09-06] 중첩 표 줄의 뒤 줄간격(③)은 텍스트 줄과 같이 컷 끝에서 제외 — 마지막 행
                                // (분할 행이면 뒤 조각)에만 실린다. synam 실측: 컷 조각 마지막 줄은 줄 상자만.
                                trailing_ls: if ri + 1 == nrow && include_nested_trailing_ls && frag_off_is_trailing { nested_line_ls } else { 0.0 },
                                hard_break_before: hard_break_before && fi == 0,
                                vpos_gap_before: vpos_gap_before && fi == 0,
                                para_idx: pi,
                                vis_start: 0,
                                vis_end: line_count.max(1),
                                nested_row: Some(ri),
                                nested_row_frag_offset: frag_off,
                                mixed_nested_fragment: false,
                                mixed_nested_trailing: false,
                                mixed_nested_content_height: 0.0,
                                top_and_bottom_flow: false,
                                empty_spacer: false,
                                // 중첩 표의 한 행 — 공백 아닌 글자가 있는 행만 내용으로
                                // 인정(격자만 그려지는 빈 기입란 행은 거짓 — 위 주석).
                                // 저장 분할 조각은 양쪽 모두 실글자가 있을 때만 만들어진다.
                                has_content: row_has_glyph.get(ri).copied().unwrap_or(true),
                            });
                            // [B안] 중첩행 유닛: 문단 자체는 seg 로 시작하므로 첫 행만 대응.
                            unit_seg_ids.push(if ri == 0 && fi == 0 && !p.line_segs.is_empty() {
                                Some((pi, 0))
                            } else {
                                None
                            });
                            unit_cum += fh;
                        }
                    }
                    append_non_inline_units(
                        &mut units,
                        pi,
                        para_non_inline_extra_h,
                        para_top_and_bottom_h,
                        para_other_non_inline_h,
                    );
                    // [B안] 클로저가 만든 필러/원자 유닛은 파일 seg 대응 없음 — 장부 길이 동기화.
                    while unit_seg_ids.len() < units.len() {
                        unit_seg_ids.push(None);
                    }
                    continue;
                } else if nested_tables.len() == 1 && nested_tables[0].row_count == 1 {
                    // [#2007] 1×1(단일 행) 중첩 표: per-중첩행 분해(row_count>=2)가 불가하나,
                    // 그 단일 셀 콘텐츠가 페이지보다 크면(42065 pi=7: 135문단 8164px) atomic 으로
                    // 두면 못 쪼개져 under-pagination. 텍스트+중첩표 문단에 쓰이는
                    // nested_table_mixed_fragment_heights(단일 행 셀 문단을 페이지 분할 가능한
                    // fragment 로 분해)를 빈-텍스트 문단에도 적용해 splittable 유닛으로 산출.
                    let nt = nested_tables[0];
                    let frags = self.nested_table_mixed_fragment_heights(nt, styles);
                    // 게이트: 콘텐츠가 **명백히 여러 페이지가 필요**(≥ MULTI_PAGE_PX)할 때만
                    // fragment 분해한다. 임계를 넉넉히(≈2 페이지) 두는 이유:
                    // - 한 페이지에 맞는 1×1 중첩 표(서식): fragment 렌더 미세차로 회귀(form-002).
                    // - 1~2 페이지 경계선 표(76076 규제영향분석서의 여러 ~1000px 중첩셀): fragment
                    //   경계가 기존 배치와 ±1 어긋나 공식 PDF 쪽수(issue_1891) 회귀.
                    // 42065 pi=7(8164px, 8쪽분)·2781515 별표(수쪽분)처럼 ≫ 2페이지인 거대 셀만 대상.
                    let page_avail = self.current_body_area.get().3;
                    let multi_page_px = if page_avail > 0.0 {
                        page_avail * 1.0
                    } else {
                        900.0
                    };
                    let total_frag_h: f64 = frags.iter().map(|(h, _, _)| *h).sum();
                    if frags.len() > 1 && total_frag_h > multi_page_px {
                        let om_top = hwpunit_to_px(nt.outer_margin_top as i32, self.dpi);
                        let om_bot = hwpunit_to_px(nt.outer_margin_bottom as i32, self.dpi);
                        let n = frags.len();
                        for (fi, (h, trailing, content_h)) in frags.into_iter().enumerate() {
                            let mut uh = h;
                            let hard_break_before = reset_before && fi == 0;
                            let mut vpos_gap_before = vpos_gap_before_para && fi == 0;
                            if use_vpos_unit_positions && fi == 0 && !hard_break_before {
                                if let Some(seg) = p.line_segs.first() {
                                    let target_top = normalized_vpos_px(seg.vertical_pos);
                                    if target_top > unit_cum {
                                        uh += target_top - unit_cum;
                                        vpos_gap_before = true;
                                    }
                                }
                            }
                            if fi == 0 {
                                uh += om_top + spacing_before;
                            }
                            if fi + 1 == n {
                                uh += om_bot + spacing_after;
                            }
                            units.push(CellUnit {
                                height: uh,
                                trailing_ls: 0.0,
                                hard_break_before,
                                vpos_gap_before,
                                para_idx: pi,
                                vis_start: line_count,
                                vis_end: line_count,
                                nested_row: None,
                                nested_row_frag_offset: 0.0,
                                mixed_nested_fragment: true,
                                mixed_nested_trailing: trailing,
                                mixed_nested_content_height: content_h,
                                top_and_bottom_flow: false,
                                empty_spacer: false,
                                has_content: true,
                            });
                            unit_cum += uh;
                        }
                        append_non_inline_units(
                            &mut units,
                            pi,
                            para_non_inline_extra_h,
                            para_top_and_bottom_h,
                            para_other_non_inline_h,
                        );
                        // [B안] 클로저가 만든 필러/원자 유닛은 파일 seg 대응 없음 — 장부 길이 동기화.
                        while unit_seg_ids.len() < units.len() {
                            unit_seg_ids.push(None);
                        }
                        continue;
                    }
                }
            }
            if has_table_in_para && !p.text.trim().is_empty() && line_count > 0 {
                let nested_h: f64 = p
                    .controls
                    .iter()
                    .map(|ctrl| {
                        if let Control::Table(t) = ctrl {
                            self.calc_nested_table_height(t, styles)
                        } else {
                            0.0
                        }
                    })
                    .sum();
                if nested_h > 0.0 {
                    for (li, line) in comp.lines.iter().enumerate() {
                        let h = corrected_h(line, li);
                        let ls = hwpunit_to_px(line.line_spacing, self.dpi);
                        let is_cell_last_line = is_last_para && li + 1 == line_count;
                        let is_block_rowbreak = matches!(
                            table.page_break,
                            crate::model::table::TablePageBreak::RowBreak
                        ) && !table.common.treat_as_char;
                        // 파일 증언 게이트 (cell_flow_is_file_attested 정의 주석 참조).
                        let include_trailing_ls = !is_cell_last_line
                            || (para_count > 1 && !cell_flow_is_file_attested);
                        let include_trailing_ls =
                            include_trailing_ls && (!is_cell_last_line || !is_block_rowbreak);
                        let mut lh = if include_trailing_ls { h + ls } else { h };
                        if li == 0 {
                            lh += spacing_before;
                        }
                        if li == line_count - 1 {
                            lh += spacing_after;
                        }
                        let hard_break_before = line_reset_before(li);
                        let mut vpos_gap_before = if li == 0 {
                            vpos_gap_before_para
                        } else if use_vpos_unit_positions && cell_first_vpos == 0 {
                            match (p.line_segs.get(li - 1), p.line_segs.get(li)) {
                                (Some(prev), Some(cur))
                                    if !line_seg_is_synthetic(prev)
                                        && !line_seg_is_synthetic(cur) =>
                                {
                                    cur.vertical_pos
                                        > prev.vertical_pos
                                            + prev.line_height
                                            + prev.line_spacing
                                            + vpos_gap_threshold_hu
                                }
                                _ => false,
                            }
                        } else {
                            false
                        };
                        if use_vpos_unit_positions {
                            if let Some(seg) = p.line_segs.get(li) {
                                if !line_seg_is_synthetic(seg) {
                                    let target_top = normalized_vpos_px(seg.vertical_pos);
                                    if target_top > unit_cum {
                                        lh += target_top - unit_cum;
                                        vpos_gap_before = true;
                                    }
                                }
                            }
                        }
                        units.push(CellUnit {
                            height: lh,
                            trailing_ls: if include_trailing_ls { ls } else { 0.0 },
                            hard_break_before,
                            vpos_gap_before,
                            para_idx: pi,
                            vis_start: li,
                            vis_end: li + 1,
                            nested_row: None,
                            nested_row_frag_offset: 0.0,
                            mixed_nested_fragment: false,
                            mixed_nested_trailing: false,
                            mixed_nested_content_height: 0.0,
                            top_and_bottom_flow: false,
                            empty_spacer: false,
                            has_content: !p.text.trim().is_empty(),
                        });
                        unit_cum += lh;
                    }

                    let has_internal_line_reset = p
                        .line_segs
                        .windows(2)
                        .any(|pair| pair[1].vertical_pos < pair[0].vertical_pos);
                    let target_h = if has_internal_line_reset {
                        (nested_h + 4.0 - line_core_height).max(0.0)
                    } else {
                        nested_h + 4.0
                    };
                    if target_h > 0.5 {
                        let mut fragment_heights: Vec<(f64, bool, f64)> = p
                            .controls
                            .iter()
                            .filter_map(|ctrl| {
                                if let Control::Table(t) = ctrl {
                                    Some(self.nested_table_mixed_fragment_heights(t, styles))
                                } else {
                                    None
                                }
                            })
                            .flatten()
                            .collect();
                        if fragment_heights.is_empty() {
                            const NESTED_FRAGMENT_UNIT_PX: f64 = 16.0;
                            let mut remaining = target_h;
                            while remaining > 0.5 {
                                let h = remaining.min(NESTED_FRAGMENT_UNIT_PX);
                                fragment_heights.push((h, false, h));
                                remaining -= h;
                            }
                        } else {
                            let current_h: f64 = fragment_heights.iter().map(|(h, _, _)| *h).sum();
                            // [Task #1809] top pad 차감(c7dbe8a2, 종전 HWPX 한정)을 소스
                            // 무관화 — 한글 편집기 대조에서 pad 적용 컷 위치가 정답
                            // (admrul_0556 p1 조각 하단: 한글 808.8 = pad 적용 808.7,
                            // 미적용 810.1). HWP5 재파스에도 동일 적용해야 정합.
                            let hwpx_rowbreak_top_pad =
                                if is_block_rowbreak && !has_internal_line_reset {
                                    p.controls
                                        .iter()
                                        .filter_map(|ctrl| {
                                            if let Control::Table(t) = ctrl {
                                                let top_pad = t
                                                    .cells
                                                    .iter()
                                                    .filter(|cell| cell.row == 0)
                                                    .map(|cell| {
                                                        let (_, _, pad_top, _) =
                                                            self.resolve_cell_padding(cell, t);
                                                        pad_top
                                                    })
                                                    .fold(0.0f64, f64::max);
                                                Some(top_pad)
                                            } else {
                                                None
                                            }
                                        })
                                        .sum::<f64>()
                                } else {
                                    0.0
                                };
                            let top_up = (target_h - current_h).max(0.0);
                            let target_h = target_h - hwpx_rowbreak_top_pad.min(top_up);
                            if target_h > current_h + 0.5 {
                                if let Some((first, _, content_h)) = fragment_heights.first_mut() {
                                    *first += target_h - current_h;
                                    *content_h = (*content_h).max(*first);
                                }
                            }
                        }
                        for (h, trailing, content_h) in fragment_heights {
                            units.push(CellUnit {
                                height: h,
                                trailing_ls: 0.0,
                                hard_break_before: false,
                                vpos_gap_before: false,
                                para_idx: pi,
                                vis_start: line_count,
                                vis_end: line_count,
                                nested_row: None,
                                nested_row_frag_offset: 0.0,
                                mixed_nested_fragment: true,
                                mixed_nested_trailing: trailing,
                                mixed_nested_content_height: content_h,
                                top_and_bottom_flow: false,
                                empty_spacer: false,
                                has_content: true,
                            });
                            unit_cum += h;
                        }
                    }
                    append_non_inline_units(
                        &mut units,
                        pi,
                        para_non_inline_extra_h,
                        para_top_and_bottom_h,
                        para_other_non_inline_h,
                    );
                    // [B안] 클로저가 만든 필러/원자 유닛은 파일 seg 대응 없음 — 장부 길이 동기화.
                    while unit_seg_ids.len() < units.len() {
                        unit_seg_ids.push(None);
                    }
                    continue;
                }
            }
            if line_count == 0 || has_table_in_para {
                // 중첩 표/빈 문단 — atomic 유닛 1개.
                let nested_h: f64 = p
                    .controls
                    .iter()
                    .map(|ctrl| {
                        if let Control::Table(t) = ctrl {
                            self.calc_nested_table_height(t, styles)
                        } else {
                            0.0
                        }
                    })
                    .sum();
                let para_h = if collapse_empty_rowbreak_spacer {
                    0.0
                } else if line_count == 0 {
                    let h = if nested_h > 0.0 {
                        nested_h
                    } else if crate::renderer::para_has_no_stored_line_segs(p)
                        && p.controls.is_empty()
                    {
                        // [#2169] NO_LS 순수 빈 문단 = 완전한 em 줄박스 (한글 공식:
                        // 80168 r4 c2 = 10줄×em + 9gap 정확). 비마지막 문단은
                        // fs×ls%(gap 포함 동치), 셀 마지막 문단은 em.
                        let fs = p
                            .char_shapes
                            .first()
                            .and_then(|cs| styles.char_styles.get(cs.char_shape_id as usize))
                            .map(|cs| cs.font_size)
                            .unwrap_or(0.0);
                        if fs <= 0.0 {
                            hwpunit_to_px(400, self.dpi)
                        } else if is_last_para {
                            fs
                        } else {
                            match para_style {
                                Some(ps) => crate::renderer::corrected_line_height(
                                    hwpunit_to_px(400, self.dpi),
                                    fs,
                                    ps.line_spacing_type,
                                    ps.line_spacing,
                                ),
                                None => fs,
                            }
                        }
                    } else {
                        hwpunit_to_px(400, self.dpi)
                    };
                    spacing_before + h + spacing_after
                } else {
                    let line_based_h: f64 = comp
                        .lines
                        .iter()
                        .enumerate()
                        .map(|(li, line)| {
                            let h = corrected_h(line, li);
                            let ls = hwpunit_to_px(line.line_spacing, self.dpi);
                            let is_cell_last_line = is_last_para && li + 1 == line_count;
                            // [Task #1022/#1086] trailing ls 규칙 — HeightMeasurer 와
                            // 정합. CellBreak/TAC 표는 기존 trailing geometry 를 보존하고,
                            // block RowBreak 표는 렌더 가시 높이처럼 셀 마지막 줄
                            // trailing 을 제외해 행 fit 을 맞춘다.
                            let is_block_rowbreak = matches!(
                                table.page_break,
                                crate::model::table::TablePageBreak::RowBreak
                            ) && !table.common.treat_as_char;
                            // 파일 증언 게이트 (cell_flow_is_file_attested 정의 주석 참조).
                            let include_trailing_ls = !is_cell_last_line
                                || (para_count > 1 && !cell_flow_is_file_attested);
                            let include_trailing_ls =
                                include_trailing_ls && (!is_cell_last_line || !is_block_rowbreak);
                            let mut lh = if include_trailing_ls { h + ls } else { h };
                            if li == 0 {
                                lh += spacing_before;
                            }
                            if li == line_count - 1 {
                                lh += spacing_after;
                            }
                            lh
                        })
                        .sum();
                    let has_visible_text_with_nested = use_vpos_unit_positions
                        && comp
                            .lines
                            .iter()
                            .any(|line| line.runs.iter().any(|run| !run.text.trim().is_empty()));
                    if has_visible_text_with_nested && nested_h > 0.0 {
                        line_based_h + nested_h + 4.0
                    } else {
                        nested_h.max(line_based_h)
                    }
                };
                let hard_break_before = reset_before;
                let mut para_h = para_h;
                let mut vpos_gap_before = vpos_gap_before_para;
                if use_vpos_unit_positions {
                    if let Some(seg) = p.line_segs.first() {
                        if !line_seg_is_synthetic(seg) {
                            let target_top = normalized_vpos_px(seg.vertical_pos);
                            if target_top > unit_cum {
                                let delta = target_top - unit_cum;
                                let suppress_hwpx_mixed_nested_gap = self.is_hwpx_source.get()
                                    && prev_para_has_mixed_nested_table
                                    && delta <= 24.0;
                                if !suppress_hwpx_mixed_nested_gap {
                                    para_h += delta;
                                    vpos_gap_before = true;
                                }
                            }
                        }
                    }
                }
                units.push(CellUnit {
                    height: para_h,
                    trailing_ls: 0.0,
                    // [Task #1488] 비가시 빈 문단(중첩표 없음)의 오버레이 리셋은 페이지를
                    // 강제 분할하지 않는다 — 여분 빈 연속 페이지 방지. 중첩표가 있으면
                    // 가시 콘텐츠를 가지므로 리셋 보존.
                    hard_break_before: hard_break_before
                        && (has_table_in_para || para_has_visible_text),
                    vpos_gap_before: vpos_gap_before && !collapse_empty_rowbreak_spacer,
                    para_idx: pi,
                    vis_start: 0,
                    vis_end: if collapse_empty_rowbreak_spacer {
                        0
                    } else {
                        line_count.max(1)
                    },
                    nested_row: None,
                    nested_row_frag_offset: 0.0,
                    mixed_nested_fragment: false,
                    mixed_nested_trailing: false,
                    mixed_nested_content_height: 0.0,
                    top_and_bottom_flow: para_top_and_bottom_flow_unit,
                    empty_spacer: is_empty_spacer_para,
                    // 원자 유닛 — 중첩 표(격자)가 있거나 가시 글자가 있으면 그려진다.
                    // 둘 다 없으면 높이만 있는 빈 문단(400HU 자리표시자)이라 아무것도 안 그린다.
                    has_content: nested_h > 0.0 || !p.text.trim().is_empty(),
                });
                // [B안] 원자 유닛: seg 보유 문단이면 그 첫 seg 로 시작.
                unit_seg_ids.push(if p.line_segs.is_empty() {
                    None
                } else {
                    Some((pi, 0))
                });
                unit_cum += para_h;
            } else {
                // 일반 텍스트 문단 — 합성 줄마다 유닛 1개.
                // [B안] 합성 줄과 파일 seg 가 1:1 일 때만 줄→seg 대응이 성립한다.
                let lines_match_segs = line_count == p.line_segs.len();
                if !lines_match_segs {
                    vpos_mappable = false;
                }
                for (li, line) in comp.lines.iter().enumerate() {
                    let h = corrected_h(line, li);
                    let ls = hwpunit_to_px(line.line_spacing, self.dpi);
                    let is_cell_last_line = is_last_para && li + 1 == line_count;
                    // 파일 증언 게이트 (cell_flow_is_file_attested 정의 주석 참조).
                    let include_trailing_ls =
                        !is_cell_last_line || (para_count > 1 && !cell_flow_is_file_attested);
                    let include_trailing_ls =
                        include_trailing_ls && (!is_cell_last_line || !is_block_rowbreak);
                    let mut lh = if include_trailing_ls { h + ls } else { h };
                    if collapse_empty_rowbreak_spacer {
                        lh = 0.0;
                    } else {
                        if li == 0 {
                            lh += spacing_before;
                        }
                        if li == line_count - 1 {
                            lh += spacing_after;
                        }
                    }
                    let hard_break_before = line_reset_before(li);
                    let mut vpos_gap_before = if li == 0 {
                        vpos_gap_before_para
                    } else if use_vpos_unit_positions && cell_first_vpos == 0 {
                        match (p.line_segs.get(li - 1), p.line_segs.get(li)) {
                            (Some(prev), Some(cur))
                                if !line_seg_is_synthetic(prev) && !line_seg_is_synthetic(cur) =>
                            {
                                cur.vertical_pos
                                    > prev.vertical_pos
                                        + prev.line_height
                                        + prev.line_spacing
                                        + vpos_gap_threshold_hu
                            }
                            _ => false,
                        }
                    } else {
                        false
                    };
                    if use_vpos_unit_positions {
                        if let Some(seg) = p.line_segs.get(li) {
                            if !line_seg_is_synthetic(seg) {
                                let target_top = normalized_vpos_px(seg.vertical_pos);
                                if target_top > unit_cum {
                                    let delta = target_top - unit_cum;
                                    let suppress_hwpx_mixed_nested_gap = self.is_hwpx_source.get()
                                        && li == 0
                                        && prev_para_has_mixed_nested_table
                                        && delta <= 24.0;
                                    if !suppress_hwpx_mixed_nested_gap {
                                        lh += delta;
                                        vpos_gap_before = true;
                                    }
                                }
                            }
                        }
                    }
                    units.push(CellUnit {
                        height: lh,
                        trailing_ls: if include_trailing_ls { ls } else { 0.0 },
                        // [Task #1488] 비가시(빈 텍스트) 오버레이 스페이서 문단이 만든 vpos
                        // 리셋은 페이지를 강제 분할하지 않는다. 셀 안에서 본문 텍스트 위에
                        // 겹쳐 놓인 빈 문단(동일/역방향 vpos)들이 리셋마다 페이지를 1장씩
                        // 양산하던 여분 빈 연속 페이지 회귀를 제거한다. 가시 텍스트 문단 사이
                        // 리셋(Task #993 의도)은 그대로 하드 브레이크로 보존한다.
                        hard_break_before: hard_break_before && para_has_visible_text,
                        vpos_gap_before: vpos_gap_before && !collapse_empty_rowbreak_spacer,
                        para_idx: pi,
                        vis_start: if collapse_empty_rowbreak_spacer {
                            0
                        } else {
                            li
                        },
                        vis_end: if collapse_empty_rowbreak_spacer {
                            0
                        } else {
                            li + 1
                        },
                        nested_row: None,
                        nested_row_frag_offset: 0.0,
                        mixed_nested_fragment: false,
                        mixed_nested_trailing: false,
                        mixed_nested_content_height: 0.0,
                        top_and_bottom_flow: para_top_and_bottom_flow_unit,
                        empty_spacer: is_empty_spacer_para,
                        // 텍스트 줄 — 공백 아닌 글자가 하나라도 있어야 그려진다.
                        has_content: line.runs.iter().any(|r| {
                            !r.display_text
                                .as_deref()
                                .unwrap_or(&r.text)
                                .trim()
                                .is_empty()
                        }),
                    });
                    // [B안] 줄 유닛 = 같은 인덱스의 파일 seg (1:1 일 때만).
                    unit_seg_ids.push(if lines_match_segs { Some((pi, li)) } else { None });
                    unit_cum += lh;
                }
            }
            append_non_inline_units(
                &mut units,
                pi,
                para_non_inline_extra_h,
                para_top_and_bottom_h,
                para_other_non_inline_h,
            );
            // [B안] 클로저가 만든 필러/원자 유닛은 파일 seg 대응 없음 — 장부 길이 동기화.
            while unit_seg_ids.len() < units.len() {
                unit_seg_ids.push(None);
            }
        }

        // [B안] 장부-유닛 평행 불일치는 대응 자체가 무효 — 보정 포기(폴백).
        if unit_seg_ids.len() != units.len() {
            vpos_mappable = false;
        }

        // ── [B안 2026-08-27] 분할 래퍼 셀 보정 — 파일 LINE_SEG 실배치로 재정규화 ──
        // 왜: 이미지·중첩표가 많은 산문 래퍼 셀에서 재측정 유닛 합이 파일 실배치와 최대
        // 3.67배 어긋나(FHIR pi=49: 유닛 3,864.6px vs 실배치 2,642px) 예산 분할이 실제
        // 쪽 나눔과 무관한 자리에서 일어나고, 그림은 필러 유닛으로만 예산에 잡혀 실제
        // 그림이 조각 격자를 넘겨 그려졌다(넘침 최대 +2,040px). 아래한글이 저장한 vpos
        // 리셋(셀 내부 쪽 나눔)이 실배치 그 자체이므로:
        //   1) 리셋 경계 유닛에 hard break 를 부여해 조각 경계를 파일과 일치시키고
        //      (기존 검출은 첫 vpos=0 셀 한정이라 FHIR pi=49 처럼 첫 vpos=500 인 셀은
        //       하드브레이크가 전혀 안 잡혔다),
        //   2) 각 구간의 유닛 높이를 실배치 런 높이로 비례 재배율한다(구조·가시 범위 불변
        //      → 렌더러의 cell_line_ranges_from_cut 대응은 그대로 성립).
        // 게이트·정합 검증(전폭 셀·리셋≥1·seg 1:1 등)은 wrapper_cell_file_vpos_runs 참조.
        if vpos_mappable && !units.is_empty() {
            if let Some(runs) = wrapper_cell_file_vpos_runs(table, cell, self.dpi) {
                // 런 시작 (문단, seg) → 유닛 인덱스. 첫 런은 항상 유닛 0 부터(seg 없는
                // 선행 빈 문단이 있어도 그 높이는 첫 구간 재배율에 흡수된다). 이후 런
                // 경계는 순증가해야 하며, 하나라도 못 찾으면 보정 포기(폴백).
                let mut bounds: Vec<usize> = Vec::with_capacity(runs.len() + 1);
                bounds.push(0);
                let mut ok = true;
                for run in runs.iter().skip(1) {
                    let want = Some((run.start_para, run.start_seg));
                    match unit_seg_ids.iter().position(|id| *id == want) {
                        Some(idx) => {
                            if idx <= *bounds.last().unwrap_or(&0) {
                                ok = false;
                                break;
                            }
                            bounds.push(idx);
                        }
                        None => {
                            ok = false;
                            break;
                        }
                    }
                }
                // [컷 게이트 2026-08-29 — 실험 연쇄 V1~V3·이분 A 의 결론]
                // ① 강제 하드브레이크는 **제거**: FHIR 47쪽 정답은 재배율만으로 성립
                //    (V3 실측)하고, 브레이크는 잘림(V1: FHIR 530px)만 보탰다.
                // ② 재배율은 파일/재측정 총비가 **(0.90, 1.25) 대역일 때만** — 근접
                //    측정의 정규화만 가치가 있다(FHIR 0.94~1.02 ✓). 대역 밖은 해악 실측:
                //    1.568(통합검사 hwpx +1쪽)·0.681/0.826(연구개발 왜곡). 골: 0.826‖0.944,
                //    1.132‖1.568. 구간별 재배율은 유지(경계는 파일 런 그대로, 브레이크만 없음).
                if ok {
                    bounds.push(units.len());
                    let units_total: f64 = units.iter().map(|u| u.height).sum();
                    let runs_total: f64 = runs.iter().map(|r| r.height_px).sum();
                    let ratio = runs_total / units_total.max(1.0);
                    if std::env::var("RHWP_DIAG_RESCALE").is_ok() {
                        let run_sums: Vec<String> = (0..runs.len())
                            .map(|k| format!("{:.1}/{:.1}", runs[k].height_px, units[bounds[k]..bounds[k + 1]].iter().map(|u| u.height).sum::<f64>()))
                            .collect();
                        eprintln!(
                            "DIAG_RESCALE r={} c={} runs_total={:.1} units_total={:.1} ratio={:.3} apply={} run(file/units)={:?}",
                            cell.row, cell.col, runs_total, units_total, ratio, ratio > 0.90 && ratio < 1.25, run_sums
                        );
                    }
                    if ratio > 0.90 && ratio < 1.25 {
                        for k in 0..runs.len() {
                            let (s, e) = (bounds[k], bounds[k + 1]);
                            let seg_sum: f64 =
                                units[s..e].iter().map(|u| u.height).sum();
                            if seg_sum > f64::EPSILON {
                                let f = runs[k].height_px / seg_sum;
                                for u in &mut units[s..e] {
                                    u.height *= f;
                                }
                            } else if e > s {
                                let per = runs[k].height_px / (e - s) as f64;
                                for u in &mut units[s..e] {
                                    u.height = per;
                                }
                            }
                        }
                    }
                }
            }
        }

        let units = if self.saved_picture_wrapper_page_starts(table, cell).is_some() {
            units
        } else {
            Self::delay_empty_anchor_topandbottom_flow_units_before_hard_break(units, cell, table)
        };

        let _ = (pad_top, pad_bottom); // [Task #1022] cell.height 필러 제거 — row_cut_content_height 가 셀별 max(cell.height, content+pad) 로 행 단계에서 정합.
        units
    }

    fn delay_empty_anchor_topandbottom_flow_units_before_hard_break(
        units: Vec<CellUnit>,
        cell: &crate::model::table::Cell,
        table: &crate::model::table::Table,
    ) -> Vec<CellUnit> {
        if !matches!(
            table.page_break,
            crate::model::table::TablePageBreak::RowBreak
        ) || table.common.treat_as_char
        {
            return units;
        }
        let mut has_future_visible_hard_break = vec![false; units.len()];
        let mut seen_visible_hard_break = false;
        for idx in (0..units.len()).rev() {
            has_future_visible_hard_break[idx] = seen_visible_hard_break;
            let unit = &units[idx];
            if unit.hard_break_before && unit.vis_start < unit.vis_end {
                seen_visible_hard_break = true;
            }
        }

        let mut reordered = Vec::with_capacity(units.len());
        let mut pending = Vec::new();
        for (idx, unit) in units.into_iter().enumerate() {
            if has_future_visible_hard_break[idx]
                && Self::is_delayable_empty_anchor_topandbottom_flow_unit(cell, &unit)
            {
                pending.push(unit);
                continue;
            }
            if unit.hard_break_before && unit.vis_start < unit.vis_end && !pending.is_empty() {
                reordered.append(&mut pending);
            }
            reordered.push(unit);
        }
        reordered.append(&mut pending);
        reordered
    }

    fn is_delayable_empty_anchor_topandbottom_flow_unit(
        cell: &crate::model::table::Cell,
        unit: &CellUnit,
    ) -> bool {
        if !Self::is_non_inline_control_flow_unit(unit) {
            return false;
        }
        let Some(para) = cell.paragraphs.get(unit.para_idx) else {
            return false;
        };
        para.text.trim().is_empty()
            && para.controls.iter().any(|control| match control {
                Control::Picture(pic) => {
                    !pic.common.treat_as_char
                        && pic.common.flow_with_text
                        && matches!(pic.common.text_wrap, TextWrap::TopAndBottom)
                        && matches!(pic.common.vert_rel_to, VertRelTo::Para)
                }
                Control::Shape(shape) => {
                    let common = shape.common();
                    !common.treat_as_char
                        && common.flow_with_text
                        && matches!(common.text_wrap, TextWrap::TopAndBottom)
                        && matches!(common.vert_rel_to, VertRelTo::Para)
                }
                _ => false,
            })
    }

    /// [#2097] 셀 문단 cp_idx 의 첫 유닛 앞까지의 누적 콘텐츠 높이(셀-로컬).
    /// 각주 앵커 문단이 컷 조각에 포함되는 경계(인서트-인지 컷 예산 상한) 산정용.
    /// 해당 문단 유닛이 없으면 None.
    pub(crate) fn cell_para_unit_offset(
        &self,
        cell: &crate::model::table::Cell,
        table: &crate::model::table::Table,
        styles: &ResolvedStyleSet,
        cp_idx: usize,
    ) -> Option<f64> {
        let units = self.cell_units(cell, table, styles);
        let mut h = 0.0f64;
        for u in units.iter() {
            if u.para_idx >= cp_idx {
                return Some(h);
            }
            h += u.height;
        }
        None
    }

    pub(crate) fn cell_units_content_height(
        &self,
        cell: &crate::model::table::Cell,
        table: &crate::model::table::Table,
        styles: &ResolvedStyleSet,
    ) -> f64 {
        self.cell_units(cell, table, styles)
            .iter()
            .map(|unit| unit.height)
            .sum()
    }

    /// [Task #1718] RowBreak 셀에서 용량을 살짝 넘긴 "가시 꼬리줄"에 over-fill grace 를
    /// 줄지 판정한다.
    ///
    /// 원래 grace 조건은 `units[j+1..].any(spacer)` — 뒤 어딘가에 빈 문단 spacer 가
    /// 하나라도 있으면 grace 였다. 이 때문에 654문단 거대 셀(spacer 가 문서 전체에
    /// 흩어져 있음)에서는 연속 본문 한복판에서도 항상 grace 가 걸려 페이지당 +1~5줄
    /// over-fill → under-pagination(승강기 별표27: rhwp 40 vs 한글 48).
    ///
    /// 반대로 `all(spacer)` 로 좁히면 caption 줄 + 개체(그림상자) 앞의 spacer 처럼
    /// 뒤에 가시/개체 유닛이 남아 있는 진짜 구조적 꼬리줄까지 무너뜨린다
    /// (rowbreak-problem-pages 13쪽 회귀).
    ///
    /// 정답 판별: 오버플로 꼬리줄 다음 "첫 spacer 전까지"의 유닛과, spacer 뒤에
    /// 본문이 계속되는지를 함께 본다.
    /// - spacer 가 없다 → 순수 본문 꼬리 → grace 거부.
    /// - 그 사이가 전부 가시 텍스트 줄의 끊김 없는 연속(run) → 본문 한복판 → grace 거부.
    /// - spacer 가 바로 뒤여도 spacer run 뒤에 다시 가시 본문이 이어지면 문단 사이
    ///   빈 줄일 뿐이므로 grace 거부.
    /// - spacer 뒤가 문서/셀 끝이거나, 첫 spacer 전후에 비가시 유닛(개체/중첩/오브젝트
    ///   높이 등)이 끼어 있으면 → 구조적 꼬리줄 → grace 유지.
    fn grace_visible_tail_before_spacer(units: &[CellUnit], j: usize) -> bool {
        let Some(first_spacer) = units[j + 1..].iter().position(|u| u.empty_spacer) else {
            return false;
        };
        if first_spacer > 0 {
            // spacer 전에 비가시 유닛이 끼면 구조적 꼬리로 본다.
            return !units[j + 1..j + 1 + first_spacer]
                .iter()
                .all(|u| u.vis_start < u.vis_end);
        }

        // 오버플로 줄 바로 뒤가 spacer 인 경우에도, spacer run 뒤에 다시 일반 가시 본문이
        // 이어지면 문단 사이 빈 줄이므로 페이지 예산을 넘겨 끌어올리지 않는다.
        let after_spacers = units[j + 1..]
            .iter()
            .position(|u| !u.empty_spacer)
            .map(|idx| j + 1 + idx);
        match after_spacers {
            None => true,
            Some(idx) => {
                let next = &units[idx];
                !(next.vis_start < next.vis_end && !next.mixed_nested_fragment)
            }
        }
    }

    /// [#1921] 예산 정지 유닛 `j` 부터 다음 저장 hard-break 유닛까지의 잔여 높이가
    /// 소량(오버플로 한도 48px)이면 `(흡수 후 높이, hard-break 유닛 인덱스)` 를 반환한다.
    ///
    /// 저장 hard-break 는 한글이 실제로 페이지를 넘긴 지점이므로, 그 직전의 극소 잔여
    /// 유닛은 한글 기준으로 현재 페이지에 담겨 있었다. 흡수하지 않으면 다음 fragment 가
    /// 그 잔여만 담은 sliver 페이지(59043 pi=160: 22px/쪽)가 되어 과분할된다.
    fn absorb_tail_before_stored_hard_break(
        units: &[CellUnit],
        j: usize,
        h: f64,
        avail_height: f64,
    ) -> Option<(f64, usize)> {
        const SLIVER_ABSORB_OVERFLOW_TOLERANCE_PX: f64 = 48.0;
        let mut extra = 0.0f64;
        for (k, u) in units.iter().enumerate().skip(j) {
            if k > j && u.hard_break_before {
                return Some((h + extra, k));
            }
            extra += u.height;
            if h + extra > avail_height + SLIVER_ABSORB_OVERFLOW_TOLERANCE_PX {
                return None;
            }
        }
        None
    }

    fn is_non_inline_control_flow_unit(unit: &CellUnit) -> bool {
        unit.vis_start == unit.vis_end
            && !unit.empty_spacer
            && unit.nested_row.is_none()
            && !unit.mixed_nested_fragment
            && !unit.mixed_nested_trailing
            && unit.mixed_nested_content_height <= 0.0
    }

    fn would_orphan_non_inline_flow_before_spacer(
        units: &[CellUnit],
        j: usize,
        consumed_height: f64,
        avail_height: f64,
    ) -> bool {
        let Some(next) = units.get(j + 1) else {
            return false;
        };
        Self::is_non_inline_control_flow_unit(&units[j])
            && next.empty_spacer
            && !next.hard_break_before
            && consumed_height + units[j].height <= avail_height
            && consumed_height + units[j].height + next.height > avail_height
    }

    fn rewind_rowbreak_fragment_tail_before_topandbottom_flow(
        table: &crate::model::table::Table,
        units: &[CellUnit],
        start: usize,
        avail_height: f64,
        j: &mut usize,
        h: &mut f64,
    ) -> bool {
        if !matches!(
            table.page_break,
            crate::model::table::TablePageBreak::RowBreak
        ) || table.common.treat_as_char
            || *j >= units.len()
            || *j <= start + 1
            || !units[*j].top_and_bottom_flow
        {
            return false;
        }

        let Some(prev_idx) = units[start..*j]
            .iter()
            .rposition(|unit| !unit.empty_spacer)
            .map(|idx| start + idx)
        else {
            return false;
        };
        if prev_idx + 1 < *j
            && !units[prev_idx + 1..*j]
                .iter()
                .all(|unit| unit.empty_spacer && !unit.hard_break_before)
        {
            return false;
        }

        let prev = &units[prev_idx];
        if prev.top_and_bottom_flow || !Self::is_non_inline_control_flow_unit(prev) {
            return false;
        }
        let fragment_run = prev.height <= 16.5
            || (prev_idx > start
                && units[prev_idx - 1].para_idx == prev.para_idx
                && Self::is_non_inline_control_flow_unit(&units[prev_idx - 1])
                && !units[prev_idx - 1].top_and_bottom_flow);
        if !fragment_run {
            return false;
        }

        let rewind_h: f64 = units[prev_idx..*j].iter().map(|unit| unit.height).sum();
        let rewound_h = *h - rewind_h;
        const MAX_REWIND_BLANK_PX: f64 = 96.0;
        let max_rewind_blank = MAX_REWIND_BLANK_PX.max(units[*j].height * 0.4);
        if avail_height - rewound_h > max_rewind_blank {
            return false;
        }
        *h = rewound_h;
        *j = prev_idx;
        true
    }

    fn should_absorb_midpage_saved_vpos_reset(
        &self,
        table: &crate::model::table::Table,
        unit: &CellUnit,
        consumed_height: f64,
        avail_height: f64,
        allow_midpage_reset_absorb: bool,
    ) -> bool {
        // RowBreak 셀에는 한컴 저장 LINE_SEG vertical_pos 리셋이 남아 있다.
        // 대부분은 쪽 경계 근처의 저장 페이지 경계로 보존해야 하지만, 현재 조각이
        // 페이지 절반도 채우지 못한 중간 리셋은 같은 쪽 안의 로컬 좌표 재시작으로
        // 보는 편이 기준 PDF와 맞다. 파일명/쪽번호가 아니라 저장 위치와 현재 예산에
        // 근거해 구분한다.
        allow_midpage_reset_absorb
            && matches!(
                table.page_break,
                crate::model::table::TablePageBreak::RowBreak
            )
            && !unit.empty_spacer
            && unit.vis_start < unit.vis_end
            && avail_height.is_finite()
            && avail_height > 0.0
            && (avail_height - consumed_height) > avail_height * 0.5
    }

    fn stored_cell_unit_line<'a>(
        cell: &'a crate::model::table::Cell,
        unit: &CellUnit,
    ) -> Option<&'a crate::model::paragraph::LineSeg> {
        use crate::model::paragraph::LineSeg;
        cell.paragraphs
            .get(unit.para_idx)?
            .line_segs
            .get(unit.vis_start)
            .filter(|seg| seg.tag & LineSeg::TAG_IMPLEMENTATION_PROPERTY == 0)
    }

    /// Complete saved paragraphs between this cut's opening and its next page reset.
    pub(super) fn saved_cell_cut_paragraphs(
        &self,
        cell: &crate::model::table::Cell,
        table: &crate::model::table::Table,
        styles: &ResolvedStyleSet,
        start: usize,
        end: usize,
    ) -> Option<std::ops::Range<usize>> {
        let units = self.cell_units(cell, table, styles);
        let cut = units.get(start..end)?;
        let first = cut.first()?;
        let last = cut.last()?;
        let next = units.get(end)?;
        (first.vis_start == 0
            && next.vis_start == 0
            && next.para_idx == last.para_idx + 1
            && next.hard_break_before
            && cut.iter().skip(1).all(|unit| !unit.hard_break_before))
        .then_some(first.para_idx..next.para_idx)
    }

    fn saved_plain_float_cut_height(
        &self,
        table: &crate::model::table::Table,
        cell: &crate::model::table::Cell,
        units: &[CellUnit],
        start: usize,
        end: usize,
    ) -> Option<f64> {
        use crate::model::paragraph::LineSeg;

        if table.row_count != 1
            || table.col_count != 1
            || table.page_break != TablePageBreak::RowBreak
            || !is_para_topbottom_float(&table.common)
            || start >= end
            || !units.get(end)?.hard_break_before
        {
            return None;
        }
        let saved_line = |unit: &CellUnit, line_index| {
            cell.paragraphs
                .get(unit.para_idx)?
                .line_segs
                .get(line_index)
                .filter(|seg: &&LineSeg| seg.tag & LineSeg::TAG_IMPLEMENTATION_PROPERTY == 0)
        };
        let head = saved_line(&units[start], units[start].vis_start)?;
        let next = saved_line(&units[end], units[end].vis_start)?;
        let tail = |end: usize| {
            let unit = &units[end - 1];
            saved_line(unit, unit.vis_end.checked_sub(1)?)
        };
        if head.vertical_pos != 0
            || next.vertical_pos != 0
            || units[start..=end].iter().any(|unit| unit.nested_row.is_some())
            || units[start + 1..end].iter().any(|unit| unit.hard_break_before)
        {
            return None;
        }

        // The declared first box and its saved internal break must agree before
        // the later saved cuts can also provide a floor for the painted lines.
        let first_end = if start == 0 {
            end
        } else {
            units[1..=start].iter().position(|unit| unit.hard_break_before)? + 1
        };
        let first_next = &units[first_end];
        let first_tail = tail(first_end)?;
        let first_line_bottom = i64::from(first_tail.vertical_pos) + i64::from(first_tail.line_height);
        let declared_height = i64::from(table.common.height);
        let same_paragraph = units[first_end - 1].para_idx == first_next.para_idx;
        let internal_line_cut =
            first_next.vis_start != 0 && same_paragraph && first_line_bottom == declared_height;
        // A paragraph-boundary cut in the first fragment includes both cell pads.
        // When it exactly explains the saved table height, preserve the new page
        // even if its first line would fit in the remaining space here.
        let padded_paragraph_cut = start == 0
            && first_next.vis_start == 0
            && !same_paragraph
            && table.common.flow_with_text
            && !table.common.allow_overlap
            && table.common.vertical_offset == 0
            && {
                let (_, _, top, bottom) = self.resolve_cell_padding(cell, table);
                let pads = crate::renderer::px_to_hwpunit(top + bottom, self.dpi);
                pads > 0 && first_line_bottom + i64::from(pads) == declared_height
            };
        if saved_line(first_next, first_next.vis_start)?.vertical_pos != 0
            || first_tail.vertical_pos <= 0
            || !(internal_line_cut || padded_paragraph_cut)
        {
            return None;
        }
        let last = tail(end)?;
        let line_bottom = last.vertical_pos.saturating_add(last.line_height);
        // Preserve the antialiased edge of the last stored text line.
        Some(hwpunit_to_px(line_bottom, self.dpi) + 1.0)
    }

    fn saved_paragraph_pitch_crosses_cut(
        &self,
        cell: &crate::model::table::Cell,
        units: &[CellUnit],
        start: usize,
        end: usize,
        avail_height: f64,
    ) -> bool {
        let first = &units[start];
        let previous = &units[end - 1];
        let next = &units[end];
        if !first.hard_break_before
            || next.vis_start != 0
            || !next.has_content
            || next.nested_row.is_some()
            || previous.para_idx == next.para_idx
            || previous.vis_end != previous.vis_start + 1
            || units[start + 1..end].iter().any(|unit| unit.hard_break_before)
        {
            return false;
        }

        let (Some(first_line), Some(last_line), Some(next_line)) = (
            Self::stored_cell_unit_line(cell, first),
            Self::stored_cell_unit_line(cell, previous),
            Self::stored_cell_unit_line(cell, next),
        ) else {
            return false;
        };
        if first_line.vertical_pos != 0
            || next_line.vertical_pos != 0
            || last_line.vertical_pos <= 0
            || next_line.line_spacing <= 0
        {
            return false;
        }
        let avail = i64::from(crate::renderer::px_to_hwpunit(avail_height, self.dpi));
        let box_end = i64::from(last_line.vertical_pos)
            + i64::from(last_line.line_height)
            + i64::from(last_line.line_spacing)
            + i64::from(next_line.line_height);
        box_end <= avail && box_end + i64::from(next_line.line_spacing) > avail
    }

    fn saved_initial_cell_origin_cut_height(
        &self,
        table: &crate::model::table::Table,
        cell: &crate::model::table::Cell,
        units: &[CellUnit],
        start: usize,
        end: usize,
    ) -> Option<f64> {
        if start != 0
            || end == 0
            || table.row_count != 1
            || table.col_count != 1
            || table.page_break != TablePageBreak::RowBreak
            || !is_para_topbottom_float(&table.common)
        {
            return None;
        }
        let next = units.get(end)?;
        let tail = &units[end - 1];
        if next.vis_start != 0
            || next.para_idx != tail.para_idx + 1
            || next.empty_spacer
            || !next.has_content
        {
            return None;
        }
        let origin = Self::stored_cell_unit_line(cell, &units[0])?;
        let restart = Self::stored_cell_unit_line(cell, next)?;
        let last = Self::stored_cell_unit_line(cell, tail)?;
        if origin.vertical_pos <= 0
            || restart.vertical_pos != origin.vertical_pos
            || last.vertical_pos <= restart.vertical_pos
            || last.line_height <= 0
        {
            return None;
        }

        // Confirm the positive restart using the stored frame height.
        let extent = hwpunit_to_px(last.vertical_pos.checked_add(last.line_height)?, self.dpi);
        let (_, _, pad_top, pad_bottom) = self.resolve_cell_padding(cell, table);
        let declared = hwpunit_to_px(signed_hwpunit(table.common.height), self.dpi);
        let matches_frame =
            (extent + pad_top + pad_bottom - declared).abs() < hwpunit_to_px(1, self.dpi) * 0.5;
        (matches_frame && !units[..=end].iter().any(|unit| unit.nested_row.is_some()))
            .then_some(extent)
    }

    fn saved_picture_wrapper_page_starts(
        &self,
        table: &crate::model::table::Table,
        cell: &crate::model::table::Cell,
    ) -> Option<Vec<usize>> {
        use crate::model::paragraph::LineSeg;

        if table.row_count != 1
            || table.col_count != 1
            || table.page_break != TablePageBreak::RowBreak
            || !is_para_topbottom_float(&table.common)
            || !table.common.flow_with_text
            || table.common.allow_overlap
            || cell.text_direction != 0
            || cell.vertical_align != VerticalAlign::Top
        {
            return None;
        }
        let [first, label, ..] = cell.paragraphs.as_slice() else {
            return None;
        };
        let [first_line] = first.line_segs.as_slice() else {
            return None;
        };
        let [label_line] = label.line_segs.as_slice() else {
            return None;
        };
        let [Control::Shape(label_shape)] = label.controls.as_slice() else {
            return None;
        };
        let near_top = |vpos| (1..=1200).contains(&vpos);
        let (_, _, top, bottom) = self.resolve_cell_padding(cell, table);
        let pads = crate::renderer::px_to_hwpunit(top + bottom, self.dpi);
        let bottom_of_first = first_line.vertical_pos.checked_add(first_line.line_height)?;
        if !near_top(first_line.vertical_pos)
            || first_line.vertical_pos != label_line.vertical_pos
            || first.text.trim().is_empty()
            || !first.controls.is_empty()
            || !label.text.trim().is_empty()
            || label_shape.common().treat_as_char
            || label_shape.common().text_wrap != TextWrap::InFrontOfText
            || bottom_of_first.checked_add(pads)? != signed_hwpunit(table.common.height)
        {
            return None;
        }

        // The declared first box proves the equal nonzero restart before the
        // overlay. Later pages restart at one consistent saved text position.
        let mut starts = vec![0, 1];
        let mut previous_end = 0;
        let mut repeated_origin = None;
        for (index, para) in cell.paragraphs.iter().enumerate() {
            let first = para.line_segs.first()?;
            if index > 1 && first.vertical_pos < previous_end {
                let origin = *repeated_origin.get_or_insert(first.vertical_pos);
                if !near_top(origin)
                    || first.vertical_pos != origin
                    || para.text.trim().is_empty()
                    || !para.controls.is_empty()
                {
                    return None;
                }
                starts.push(index);
            }
            if index > 1 && !para.controls.is_empty() {
                let [Control::Picture(pic)] = para.controls.as_slice() else {
                    return None;
                };
                if !is_para_topbottom_float(&pic.common)
                    || !pic.common.flow_with_text
                    || pic.common.allow_overlap
                {
                    return None;
                }
            }
            for (line_index, line) in para.line_segs.iter().enumerate() {
                if line.tag & LineSeg::TAG_IMPLEMENTATION_PROPERTY != 0
                    || line.line_height <= 0
                    || line.vertical_pos < 0
                    || (line_index > 0 && line.vertical_pos < previous_end)
                {
                    return None;
                }
                previous_end = line.vertical_pos.checked_add(line.line_height)?;
            }
        }
        (starts.len() >= 4).then_some(starts)
    }

    fn saved_picture_wrapper_cut(
        &self,
        table: &crate::model::table::Table,
        cell: &crate::model::table::Cell,
        units: &[CellUnit],
        start: usize,
    ) -> Option<(usize, f64)> {
        let first = units.get(start)?.para_idx;
        if start > 0 && units[start - 1].para_idx == first {
            return None;
        }
        let starts = self.saved_picture_wrapper_page_starts(table, cell)?;
        let run = starts.iter().position(|&start| start == first)?;
        let end_para = starts.get(run + 1).copied().unwrap_or(cell.paragraphs.len());
        let end = units.partition_point(|unit| unit.para_idx < end_para);
        let tail = &cell.paragraphs[end_para - 1];
        let line = tail.line_segs.last()?;
        let mut bottom = line.vertical_pos.checked_add(line.line_height)?;
        if let [Control::Picture(pic)] = tail.controls.as_slice() {
            let offset = signed_hwpunit(pic.common.vertical_offset).max(0);
            let frame_bottom = tail.line_segs[0].vertical_pos
                .checked_add(offset)?
                .checked_add(signed_hwpunit(pic.common.height))?;
            bottom = bottom.max(frame_bottom);
        }
        (end > start).then_some((end, hwpunit_to_px(bottom, self.dpi)))
    }

    pub(super) fn is_saved_picture_wrapper_continuation(
        &self,
        table: &crate::model::table::Table,
        cell: &crate::model::table::Cell,
        styles: &ResolvedStyleSet,
        start: usize,
        end: usize,
    ) -> bool {
        if start == 0 {
            return false;
        }
        let units = self.cell_units(cell, table, styles);
        self.saved_picture_wrapper_cut(table, cell, &units, start)
            .is_some_and(|(saved_end, _)| saved_end == end.min(units.len()))
    }

    fn saved_height_before_nested_page_start(
        &self,
        cell: &crate::model::table::Cell,
        units: &[CellUnit],
        start: usize,
        end: usize,
    ) -> Option<f64> {
        let next = units.get(end)?;
        if start >= end || !next.hard_break_before || next.nested_row != Some(0) {
            return None;
        }
        let nested_start = Self::stored_cell_unit_line(cell, next)?;
        let first = &units[start];
        let last = &units[end - 1];
        if nested_start.vertical_pos != 0
            || first.nested_row.is_some()
            || last.nested_row.is_some()
            || Self::stored_cell_unit_line(cell, first)?.vertical_pos != 0
            || units[start + 1..end].iter().any(|unit| unit.hard_break_before)
        {
            return None;
        }
        let last = Self::stored_cell_unit_line(cell, last)?;
        Some(hwpunit_to_px(last.vertical_pos.saturating_add(last.line_height), self.dpi))
    }

    fn terminal_end_before_saved_blank_page(
        cell: &crate::model::table::Cell,
        units: &[CellUnit],
        start: usize,
        styles: &ResolvedStyleSet,
    ) -> Option<usize> {
        let first = units.get(start)?;
        if !first.hard_break_before
            || first.nested_row != Some(0)
            || Self::stored_cell_unit_line(cell, first)?.vertical_pos != 0
        {
            return None;
        }
        let first_blank = start + units[start..].iter().rposition(|unit| !unit.empty_spacer)? + 1;
        let blank = units.get(first_blank)?;
        if Self::stored_cell_unit_line(cell, blank)?.vertical_pos != 0
            || units[first_blank..].iter().any(|unit| {
                unit.has_content
                    || Self::stored_cell_unit_line(cell, unit).is_none()
                    || !cell.paragraphs.get(unit.para_idx).is_some_and(|para| {
                        styles.para_styles.get(para.para_shape_id as usize).is_some_and(|style| {
                            style.head_type == crate::model::style::HeadType::None
                        })
                    })
            })
        {
            return None;
        }
        Some(first_blank)
    }

    fn nested_continuation_matches_saved_wrapper_page(
        cell: &crate::model::table::Cell,
        previous: &CellUnit,
        next: &CellUnit,
    ) -> bool {
        use crate::model::paragraph::LineSeg;

        if next.nested_row_frag_offset <= 0.5
            || next.para_idx != previous.para_idx
            || next.nested_row != previous.nested_row
        {
            return false;
        }
        let Some(host) = Self::stored_cell_unit_line(cell, next) else {
            return false;
        };
        cell.paragraphs.get(next.para_idx + 1).is_some_and(|para| {
            para.text.trim().is_empty()
                && para.controls.is_empty()
                && para.line_segs.first().is_some_and(|line| {
                    line.tag & LineSeg::TAG_IMPLEMENTATION_PROPERTY == 0
                        && line.vertical_pos >= 0
                        && line.vertical_pos < host.vertical_pos
                })
        })
    }

    pub(super) fn has_saved_nested_continuation_at_cut(
        &self,
        cell: &crate::model::table::Cell,
        table: &crate::model::table::Table,
        styles: &ResolvedStyleSet,
        end: usize,
        para_idx: usize,
    ) -> bool {
        if table.page_break != TablePageBreak::RowBreak || table.common.treat_as_char {
            return false;
        }
        let units = self.cell_units(cell, table, styles);
        let Some(previous) = end.checked_sub(1).and_then(|index| units.get(index)) else {
            return false;
        };
        units.get(end).is_some_and(|next| {
            next.para_idx == para_idx
                && Self::nested_continuation_matches_saved_wrapper_page(cell, previous, next)
        })
    }

    pub(super) fn nested_terminal_text_flow(
        &self,
        cell: &crate::model::table::Cell,
        table: &crate::model::table::Table,
        styles: &ResolvedStyleSet,
        start: usize,
        end: usize,
    ) -> Option<(f64, f64)> {
        use crate::model::paragraph::LineSeg;

        if start == 0 || table.page_break != TablePageBreak::RowBreak || table.common.treat_as_char {
            return None;
        }
        let units = self.cell_units(cell, table, styles);
        let first = units.get(start)?;
        if end < units.len() || first.para_idx != 0
            || first.nested_row? == 0 || first.nested_row_frag_offset > 0.5
        {
            return None;
        }

        // An inner table continued at a whole row can end with plain
        // paragraphs whose saved positions belong to this final fragment.
        let [host, spacer, tail @ ..] = cell.paragraphs.as_slice() else {
            return None;
        };
        let [Control::Table(nested)] = host.controls.as_slice() else {
            return None;
        };
        if !host.text.trim().is_empty() || !spacer.text.trim().is_empty()
            || !spacer.controls.is_empty() || tail.is_empty()
        {
            return None;
        }
        let mut previous_end = 0_i32;
        for para in std::iter::once(spacer).chain(tail) {
            if para.line_segs.is_empty() || !para.controls.is_empty() {
                return None;
            }
            for line in &para.line_segs {
                if line.tag & LineSeg::TAG_IMPLEMENTATION_PROPERTY != 0
                    || line.vertical_pos < previous_end || line.line_height <= 0
                {
                    return None;
                }
                previous_end = line.vertical_pos.checked_add(line.line_height)?;
            }
        }
        if spacer.line_segs[0].vertical_pos <= 0 || tail.last()?.text.trim().is_empty() {
            return None;
        }

        let margin = hwpunit_to_px(
            i32::from(nested.outer_margin_top) + i32::from(nested.outer_margin_bottom),
            self.dpi,
        );
        Some((margin, margin + hwpunit_to_px(previous_end, self.dpi)))
    }

    /// [Task #993] 분할 표 행 컷을 전진시킨다 — 분할 표 페이지네이션의 단일 권위 함수.
    ///
    /// `start_cut`(이전 페이지까지 셀별 소비 유닛 수)에서 시작해, 각 셀을 공통
    /// 높이 예산 `avail_height` 안에서 동시 전진시킨다. 어느 유닛도 `avail_height`
    /// 안에 안 들어가면 진행 보장을 위해 셀당 유닛 1개는 강제 소비한다. vpos
    /// 리셋(hard break)을 만나면 그 셀은 거기서 정지한다.
    ///
    /// 페이지네이터(분할 판정)와 렌더러(가시 범위)가 모두 이 함수를 호출하므로
    /// 두 경로의 컷이 정의상 일치한다.
    pub(crate) fn advance_row_cut(
        &self,
        table: &crate::model::table::Table,
        row: usize,
        start_cut: &[usize],
        avail_height: f64,
        styles: &ResolvedStyleSet,
    ) -> RowCutResult {
        let mut row_cells: Vec<&crate::model::table::Cell> = table
            .cells
            .iter()
            .filter(|c| c.row as usize == row && c.row_span == 1)
            .collect();
        row_cells.sort_by_key(|c| c.col);
        if let [cell] = row_cells.as_slice() {
            let units = self.cell_units(cell, table, styles);
            let start = start_cut.first().copied().unwrap_or(0);
            if let Some((end, height)) = self.saved_picture_wrapper_cut(table, cell, &units, start)
                .filter(|&(_, height)| height <= avail_height && avail_height < f64::MAX)
            {
                return RowCutResult {
                    end_cut: vec![end],
                    hit_hard_break: end < units.len(),
                    fully_consumed: end == units.len(),
                    consumed_height: height,
                    split_inside_nested: false,
                };
            }
        }


        let mut end_cut: RowCut = Vec::with_capacity(row_cells.len());
        let mut cell_units_all: Vec<Vec<CellUnit>> = Vec::with_capacity(row_cells.len());
        let mut starts: Vec<usize> = Vec::with_capacity(row_cells.len());
        let mut hit_hard_break = false;
        let mut fully_consumed = true;
        let mut consumed_height = 0.0f64;
        let mut split_inside_nested = false;
        const HARD_BREAK_REMAINING_TOLERANCE_PX: f64 = 32.0;
        const ROWBREAK_VISIBLE_TAIL_OVERFLOW_TOLERANCE_PX: f64 = 120.0;
        let row_has_top_and_bottom_flow = row_cells
            .iter()
            .any(|cell| self.cell_has_top_and_bottom_non_inline_flow(cell));
        let relaxed_hard_break = matches!(
            table.page_break,
            crate::model::table::TablePageBreak::RowBreak
        ) && (table.col_count <= 2 || table.row_count > 5)
            && !row_has_top_and_bottom_flow;
        let allow_midpage_reset_absorb = self.is_hwpx_source.get() || row_has_top_and_bottom_flow;
        let rewind_internal_hard_break_orphan = Self::row_has_prior_rowspan_cover(table, row);
        for (i, cell) in row_cells.iter().enumerate() {
            let units = self.cell_units(cell, table, styles);
            if std::env::var("RHWP_CUT_DBG").is_ok() {
                let desc: Vec<String> = units
                    .iter()
                    .map(|u| {
                        format!(
                            "h={:.1}{}{}{}{}v{}..{}",
                            u.height,
                            if u.empty_spacer { " sp" } else { "" },
                            if u.top_and_bottom_flow { " tb" } else { "" },
                            match u.nested_row {
                                Some(r) if u.nested_row_frag_offset > 0.5 =>
                                    format!(" nr{r}@{:.1}", u.nested_row_frag_offset),
                                Some(r) => format!(" nr{r}"),
                                None => String::new(),
                            },
                            if u.hard_break_before { " hb " } else { " " },
                            u.vis_start,
                            u.vis_end,
                        )
                    })
                    .collect();
                eprintln!(
                    "CUT_DBG row={row} cell={i} avail={avail_height:.1} units=[{}]",
                    desc.join(" | ")
                );
            }
            let start = start_cut.get(i).copied().unwrap_or(0).min(units.len());
            let mut j = start;
            let mut h = 0.0f64;
            while j < units.len() {
                let u = &units[j];
                // 시작 유닛(j==start)은 항상 소비 — 진행 보장.
                if start > 0
                    && u.empty_spacer
                    && !u.hard_break_before
                    && units[start..=j].iter().all(|unit| unit.empty_spacer)
                {
                    j += 1;
                    continue;
                }
                if start > 0
                    && u.empty_spacer
                    && !u.hard_break_before
                    && units[j..]
                        .iter()
                        .all(|unit| unit.empty_spacer && !unit.hard_break_before)
                {
                    j = units.len();
                    break;
                }
                // Keep the stored nested-row continuation on the next page
                // when the enclosing cell also resets after that table.
                if j > start
                    && table.page_break == TablePageBreak::RowBreak
                    && !table.common.treat_as_char
                    && Self::nested_continuation_matches_saved_wrapper_page(cell, &units[j - 1], u)
                {
                    hit_hard_break = true;
                    break;
                }
                // [Task #1658] 미세 fragment 낭비 페이지 방지: 거대 셀이 페이지를 가로질러 분할될
                // 때 셀 내용 vpos reset(hard_break_before)이 촘촘하면, 잔여공간이 충분한데도 reset 마다
                // 페이지를 끊어 2줄 이하만 담은 낭비 페이지가 양산된다(법령 별표 거대 셀:
                // 별표1 5→4쪽, 산업통상부 별표4 33→27쪽). 흡수 임계: continuation(start>0, 셀 중간
                // 조각)은 ≤3 유닛, fresh(start==0)는 ≤2 유닛. continuation 의 reset 은 셀 내부
                // page-wrap 인데 rhwp 가 한글 break 보다 1~3줄 일찍 capacity-break 하여 reset 직전
                // 1~3줄 orphan 을 만든다(한글 COM 대조: 한글 break @line 5/40/75 vs rhwp 3·6/74·76).
                // fresh 의 ≤2 는 #1488(가시 문단 사이 reset 3유닛 후 보존)을 깨지 않도록 유지한다.
                let waste_thresh = if start > 0 { 3 } else { 2 };
                let tiny_fragment_waste = j <= start + waste_thresh
                    && !u.empty_spacer
                    && h + u.height <= avail_height
                    && avail_height - h > HARD_BREAK_REMAINING_TOLERANCE_PX;
                if start == 0
                    && j > start
                    && relaxed_hard_break
                    && u.hard_break_before
                    && self
                        .saved_plain_float_cut_height(table, cell, &units, start, j)
                        .is_some_and(|height| height <= avail_height)
                {
                    hit_hard_break = true;
                    break;
                }
                // Between two saved page starts, the new paragraph's first
                // box may fit while its full line pitch crosses the page.
                // Discarding that reset would paint the paragraph one page early.
                if j > start
                    && u.hard_break_before
                    && relaxed_hard_break
                    && table.row_count == 1
                    && table.col_count == 1
                    && is_para_topbottom_float(&table.common)
                    && self.saved_paragraph_pitch_crosses_cut(cell, &units, start, j, avail_height)
                {
                    hit_hard_break = true;
                    break;
                }
                if self
                    .saved_initial_cell_origin_cut_height(table, cell, &units, start, j)
                    .is_some_and(|height| height <= avail_height)
                {
                    hit_hard_break = true;
                    break;
                }
                // A saved restart at the start of a nested table assigns the table
                // to the next page when only a prefix can fit here.
                if let Some(saved_height) = self
                    .saved_height_before_nested_page_start(cell, &units, start, j)
                    .filter(|height| relaxed_hard_break && *height <= avail_height)
                {
                    let nested_height: f64 = units[j..]
                        .iter()
                        .take_while(|unit| unit.para_idx == u.para_idx && unit.nested_row.is_some())
                        .map(|unit| unit.height)
                        .sum();
                    if nested_height <= avail_height && h.max(saved_height) + nested_height > avail_height {
                        hit_hard_break = true;
                        break;
                    }
                }
                if j > start
                    && u.hard_break_before
                    && (rewind_internal_hard_break_orphan
                        || !relaxed_hard_break
                        || (!u.empty_spacer
                            && (h + u.height > avail_height
                                || avail_height - h <= HARD_BREAK_REMAINING_TOLERANCE_PX)))
                    && !units[start..j].iter().all(|unit| unit.empty_spacer)
                    && !tiny_fragment_waste
                {
                    if self.should_absorb_midpage_saved_vpos_reset(
                        table,
                        u,
                        h,
                        avail_height,
                        allow_midpage_reset_absorb,
                    ) {
                        h += u.height;
                        j += 1;
                        continue;
                    }
                    if rewind_internal_hard_break_orphan
                        && !Self::last_line_fits_before_saved_cut(&units[j - 1], u, h, avail_height)
                    {
                        Self::rewind_rowbreak_orphan_before_hard_break(
                            table,
                            &units,
                            start,
                            avail_height,
                            rewind_internal_hard_break_orphan,
                            &mut j,
                            &mut h,
                        );
                    }
                    hit_hard_break = true;
                    break;
                }
                if j > start && h + u.height - u.trailing_ls > avail_height {
                    // [분만 2026-08-30] 꼬리 grace 는 텍스트 줄 전용 — 중첩 표 유닛은 제외.
                    // 중첩 표의 행(특히 머리행)이 이 120px grace 로 예산을 넘겨 소비되면
                    // 쪽 하단에 잘린 행 sliver 가 그려진다(분만취약지 개정사항 표 p.9:
                    // 중첩 C등급 표 머리행 overflow 95.0px 실측 — 아래한글은 중첩 표를
                    // 통째로 다음 쪽에 민다).
                    let visible_tail_before_spacer = relaxed_hard_break
                        && !u.empty_spacer
                        && u.nested_row.is_none()
                        && !u.mixed_nested_fragment
                        && u.vis_start < u.vis_end
                        && h + u.height
                            <= avail_height + ROWBREAK_VISIBLE_TAIL_OVERFLOW_TOLERANCE_PX
                        && Self::grace_visible_tail_before_spacer(&units, j);
                    if visible_tail_before_spacer {
                        h += u.height;
                        j += 1;
                        continue;
                    }
                    // [#1921] sliver 흡수는 with_row_offsets 경로에만 적용한다. 이 walk 는
                    // relaxed_hard_break(hard-break 조건부 무시) 의미론이라 다음 break 로의
                    // 흡수가 비정상 경계를 강제한다(86712 공식PDF 65→66 회귀 실증).
                    break;
                }
                if j > start
                    && Self::would_orphan_non_inline_flow_before_spacer(&units, j, h, avail_height)
                {
                    // TopAndBottom 개체만 쪽 하단에 남기고 뒤 spacer 를 다음 쪽으로 보내면
                    // 기준 렌더러와 달리 그림이 한 쪽 앞당겨진다. 개체+spacer 묶음이 함께
                    // 들어가지 못할 때는 개체 유닛부터 다음 조각에서 시작하게 한다.
                    break;
                }
                h += u.height;
                j += 1;
            }
            if j < units.len()
                && Self::rewind_rowbreak_fragment_tail_before_topandbottom_flow(
                    table,
                    &units,
                    start,
                    avail_height,
                    &mut j,
                    &mut h,
                )
            {
                // 뒤 TopAndBottom 개체 앞의 텍스트박스 꼬리 fragment 를 다음 조각에
                // 남겨 continuation 에서 선행 설명 박스가 사라지지 않게 한다.
            }
            if j < units.len()
                && units[j..].iter().any(|unit| unit.hard_break_before)
                && Self::rewind_rowbreak_tail_before_pending_hard_break(
                    table,
                    &units,
                    start,
                    avail_height,
                    &mut j,
                    &mut h,
                )
            {
                hit_hard_break = true;
            }
            if Self::cut_stops_inside_nested_run(&units, start, j) {
                split_inside_nested = true;
            }
            if j < units.len() {
                fully_consumed = false;
            }
            // 컷 조각(j < len)의 소비는 마지막 유닛의 뒤 줄간격을 빼고 센다 — 맞춤 판정과 같은 양.
            let mut h_extent = if j < units.len() && j > start {
                h - units[j - 1].trailing_ls
            } else {
                h
            };
            if let Some(saved_height) =
                self.saved_height_before_nested_page_start(cell, &units, start, j)
            {
                h_extent = h_extent.max(saved_height);
            }
            if let Some(saved_height) = self.saved_plain_float_cut_height(table, cell, &units, start, j) {
                h_extent = h_extent.max(saved_height);
            }
            if let Some(saved_height) =
                self.saved_initial_cell_origin_cut_height(table, cell, &units, start, j)
            {
                h_extent = h_extent.max(saved_height);
            }
            if h_extent > consumed_height {
                consumed_height = h_extent;
            }
            end_cut.push(j);
            starts.push(start);
            cell_units_all.push(units.to_vec());
        }
        if Self::extend_cut_past_empty_fragment(
            &cell_units_all,
            &starts,
            &mut end_cut,
            avail_height,
            None,
        ) {
            Self::recompute_after_extend(
                &cell_units_all,
                &starts,
                &end_cut,
                &mut hit_hard_break,
                &mut fully_consumed,
                &mut consumed_height,
                None,
            );
        }
        RowCutResult {
            end_cut,
            hit_hard_break,
            fully_consumed,
            consumed_height,
            split_inside_nested,
        }
    }

    /// [분만 2026-08-30] 컷 정지점이 중첩 표 run **내부**(첫 행 이후)인가 —
    /// 소비 prefix 가 run 을 가른 상태. 저장 hard-break 정지는 제외(한글의
    /// 실제 쪽 경계 기록 — 단, 실측상 중첩 셀엔 리셋이 없어 사실상 미발동).
    /// [rnd30 2026-08-31] 정지점이 **파일이 기록한 행 내부 쪽 경계**(저장 vpos 리셋으로
    /// 갈린 조각의 시작)면 제외한다 — hard-break 정지를 제외하는 것과 같은 이유로,
    /// 아래한글이 직접 그 자리에서 쪽을 갈랐다는 증언이기 때문.
    fn cut_stops_inside_nested_run(units: &[CellUnit], start: usize, j: usize) -> bool {
        j > start
            && j < units.len()
            && !units[j].hard_break_before
            && units[j].nested_row_frag_offset <= 0.5
            && units[j].nested_row.map_or(false, |x| x > 0)
            && units[j - 1].nested_row.is_some()
    }

    /// [Task #1025] 행블록 컷 — rowspan(rs>1) 셀로 묶인 연속 행 블록 `[b_start, b_end)`
    /// 의 셀을 `(row, col)` 안정 순서로 순회하며 CellUnit(줄/중첩 atom) 단위로 진행한다.
    /// `advance_row_cut` 의 블록 일반화: 블록을 걸친 rs>1 셀 + 블록 내 각 행의 셀을 모두
    /// 포함한다. rs>1 라벨 셀은 첫 조각(start_cut 비었을 때)에서 전량 소비되고, 연속
    /// 조각에선 시작 인덱스가 이미 끝이라 0 유닛 진행 → 렌더 공란(한컴 정답).
    /// 거대 `row_span==1` 셀은 줄 단위로 페이지 경계까지 채우고 잔여를 다음 조각으로 넘긴다.
    ///
    /// 셀 순서·인덱스는 `row_block_content_height` / 렌더러와 공유하는 단일 정의다.
    /// 단일 비-rowspan 행(`b_end==b_start+1`, 블록 내 rs>1 셀 없음)에서는
    /// `advance_row_cut` 과 동일 결과를 낸다(회귀 0).
    pub(crate) fn advance_row_block_cut(
        &self,
        table: &crate::model::table::Table,
        b_start: usize,
        b_end: usize,
        start_cut: &[usize],
        avail_height: f64,
        styles: &ResolvedStyleSet,
    ) -> RowCutResult {
        let mut cells = Self::row_block_cells(table, b_start, b_end);
        // 안정 순서: (row, col) 오름차순.
        cells.sort_by_key(|c| (c.row, c.col));

        let mut end_cut: RowCut = Vec::with_capacity(cells.len());
        let mut cell_units_all: Vec<Vec<CellUnit>> = Vec::with_capacity(cells.len());
        let mut starts: Vec<usize> = Vec::with_capacity(cells.len());
        let mut hit_hard_break = false;
        let mut fully_consumed = true;
        let mut consumed_height = 0.0f64;
        let mut split_inside_nested = false;
        const HARD_BREAK_REMAINING_TOLERANCE_PX: f64 = 32.0;
        const ROWBREAK_VISIBLE_TAIL_OVERFLOW_TOLERANCE_PX: f64 = 120.0;
        let block_has_top_and_bottom_flow = cells
            .iter()
            .any(|cell| self.cell_has_top_and_bottom_non_inline_flow(cell));
        let relaxed_hard_break = matches!(
            table.page_break,
            crate::model::table::TablePageBreak::RowBreak
        ) && (table.col_count <= 2 || table.row_count > 5)
            && !block_has_top_and_bottom_flow;
        let allow_midpage_reset_absorb = self.is_hwpx_source.get() || block_has_top_and_bottom_flow;
        for (i, cell) in cells.iter().enumerate() {
            let units = self.cell_units(cell, table, styles);
            if std::env::var("RHWP_CUT_DBG").is_ok() {
                let desc: Vec<String> = units
                    .iter()
                    .map(|u| {
                        format!(
                            "h={:.1}{}{}{}{}v{}..{}",
                            u.height,
                            if u.empty_spacer { " sp" } else { "" },
                            if u.top_and_bottom_flow { " tb" } else { "" },
                            match u.nested_row {
                                Some(r) => format!(" nr{r}"),
                                None => String::new(),
                            },
                            if u.hard_break_before { " hb " } else { " " },
                            u.vis_start,
                            u.vis_end,
                        )
                    })
                    .collect();
                eprintln!(
                    "BLKCUT_DBG r{}c{} i={} avail={:.1} start={} units=[{}]",
                    cell.row,
                    cell.col,
                    i,
                    avail_height,
                    start_cut.get(i).copied().unwrap_or(0),
                    desc.join(" | ")
                );
            }
            let start = start_cut.get(i).copied().unwrap_or(0).min(units.len());
            let mut j = start;
            let mut h = 0.0f64;
            while j < units.len() {
                let u = &units[j];
                // 시작 유닛(j==start)은 항상 소비 — 진행 보장.
                if start > 0
                    && u.empty_spacer
                    && !u.hard_break_before
                    && units[start..=j].iter().all(|unit| unit.empty_spacer)
                {
                    j += 1;
                    continue;
                }
                if start > 0
                    && u.empty_spacer
                    && !u.hard_break_before
                    && units[j..]
                        .iter()
                        .all(|unit| unit.empty_spacer && !unit.hard_break_before)
                {
                    j = units.len();
                    break;
                }
                if j > start
                    && u.hard_break_before
                    && (!relaxed_hard_break
                        || (!u.empty_spacer
                            && (h + u.height > avail_height
                                || avail_height - h <= HARD_BREAK_REMAINING_TOLERANCE_PX)))
                    && !units[start..j].iter().all(|unit| unit.empty_spacer)
                {
                    if self.should_absorb_midpage_saved_vpos_reset(
                        table,
                        u,
                        h,
                        avail_height,
                        allow_midpage_reset_absorb,
                    ) {
                        h += u.height;
                        j += 1;
                        continue;
                    }
                    if !Self::last_line_fits_before_saved_cut(&units[j - 1], u, h, avail_height) {
                        Self::rewind_rowbreak_orphan_before_hard_break(
                            table,
                            &units,
                            start,
                            avail_height,
                            false,
                            &mut j,
                            &mut h,
                        );
                    }
                    hit_hard_break = true;
                    break;
                }
                if j > start && h + u.height - u.trailing_ls > avail_height {
                    // [분만 2026-08-30] advance_row_cut 과 동일 — 중첩 표 유닛은 꼬리
                    // grace 제외(잘린 중첩 행 sliver 방지, 분만 p.9 실측 95.0px).
                    let visible_tail_before_spacer = relaxed_hard_break
                        && !u.empty_spacer
                        && u.nested_row.is_none()
                        && !u.mixed_nested_fragment
                        && u.vis_start < u.vis_end
                        && h + u.height
                            <= avail_height + ROWBREAK_VISIBLE_TAIL_OVERFLOW_TOLERANCE_PX
                        && Self::grace_visible_tail_before_spacer(&units, j);
                    if visible_tail_before_spacer {
                        h += u.height;
                        j += 1;
                        continue;
                    }
                    // [#1921] sliver 흡수는 with_row_offsets 경로에만 적용한다. 이 walk 는
                    // relaxed_hard_break(hard-break 조건부 무시) 의미론이라 다음 break 로의
                    // 흡수가 비정상 경계를 강제한다(86712 공식PDF 65→66 회귀 실증).
                    break;
                }
                if j > start
                    && Self::would_orphan_non_inline_flow_before_spacer(&units, j, h, avail_height)
                {
                    // `advance_row_cut` 과 같은 CellUnit 구조 판정이다. 행블록 컷에서도
                    // TopAndBottom 개체 유닛이 뒤 spacer 와 분리되어 고립되지 않게 한다.
                    break;
                }
                h += u.height;
                j += 1;
            }
            if j < units.len()
                && Self::rewind_rowbreak_fragment_tail_before_topandbottom_flow(
                    table,
                    &units,
                    start,
                    avail_height,
                    &mut j,
                    &mut h,
                )
            {
                // `advance_row_cut` 과 같은 후처리다.
            }
            if j < units.len()
                && units[j..].iter().any(|unit| unit.hard_break_before)
                && Self::rewind_rowbreak_tail_before_pending_hard_break(
                    table,
                    &units,
                    start,
                    avail_height,
                    &mut j,
                    &mut h,
                )
            {
                hit_hard_break = true;
            }
            if Self::cut_stops_inside_nested_run(&units, start, j) {
                split_inside_nested = true;
            }
            if j < units.len() {
                fully_consumed = false;
            }
            // 컷 조각(j < len)의 소비는 마지막 유닛의 뒤 줄간격을 빼고 센다 — 맞춤 판정과 같은 양.
            let h_extent = if j < units.len() && j > start {
                h - units[j - 1].trailing_ls
            } else {
                h
            };
            if h_extent > consumed_height {
                consumed_height = h_extent;
            }
            // [#2097 진단] 셀별 walk 결과 — 동작 불변.
            if std::env::var("RHWP_DIAG_BLKCUT").is_ok() {
                let stop = if j >= units.len() {
                    "end"
                } else if units[j].hard_break_before {
                    "hard"
                } else {
                    "budget"
                };
                eprintln!(
                    "DIAG_BLKCUT cell[{}] r={} c={} units={} start={} j={} h={:.1} stop={} next_h={:.1}",
                    i,
                    cell.row,
                    cell.col,
                    units.len(),
                    start,
                    j,
                    h,
                    stop,
                    units.get(j).map(|u| u.height).unwrap_or(0.0)
                );
            }
            end_cut.push(j);
            starts.push(start);
            cell_units_all.push(units.to_vec());
        }
        if Self::extend_cut_past_empty_fragment(
            &cell_units_all,
            &starts,
            &mut end_cut,
            avail_height,
            None,
        ) {
            Self::recompute_after_extend(
                &cell_units_all,
                &starts,
                &end_cut,
                &mut hit_hard_break,
                &mut fully_consumed,
                &mut consumed_height,
                None,
            );
        }
        RowCutResult {
            end_cut,
            hit_hard_break,
            fully_consumed,
            consumed_height,
            split_inside_nested,
        }
    }

    /// RowBreak rowspan 블록에서 셀의 행 시작 y를 반영해 컷을 전진시킨다.
    ///
    /// 일반 `advance_row_block_cut`은 블록 안의 모든 셀에 같은 예산을 주기 때문에,
    /// 위쪽 큰 셀이 페이지 경계에서 잘릴 때 아래 행의 짧은 셀까지 먼저 소비할 수 있다.
    /// 이 함수는 행별 top offset을 빼고 남은 예산으로 셀을 전진시켜 같은 블록 안의
    /// 아래 행 내용이 한컴처럼 다음 조각에 남도록 한다.
    pub(crate) fn advance_row_block_cut_with_row_offsets(
        &self,
        table: &crate::model::table::Table,
        b_start: usize,
        b_end: usize,
        start_cut: &[usize],
        avail_height: f64,
        row_offsets: &[f64],
        styles: &ResolvedStyleSet,
    ) -> RowCutResult {
        let mut cells = Self::row_block_cells(table, b_start, b_end);
        cells.sort_by_key(|c| (c.row, c.col));

        let mut end_cut: RowCut = Vec::with_capacity(cells.len());
        let mut cell_units_all: Vec<Vec<CellUnit>> = Vec::with_capacity(cells.len());
        let mut starts: Vec<usize> = Vec::with_capacity(cells.len());
        let mut cell_row_offsets: Vec<f64> = Vec::with_capacity(cells.len());
        let mut hit_hard_break = false;
        let mut fully_consumed = true;
        let mut consumed_height = 0.0f64;
        let mut split_inside_nested = false;
        // [#2291] plain 블록 walk(advance_row_block_cut)와 동일한 relaxed_hard_break
        // 의미론 — 한글 2022 는 재개방 시 저장 vpos-reset(원저작 쪽나눔 흔적)을
        // 무시하고 fresh 재배치로 쪽을 만충한다(연결맵 p26 = 81줄 실측, #2291).
        // 종전 이 walk 는 hard-break 에서 무조건 정지해 예산 잔여(≤52px)를 버리고
        // 조각 경계가 한글과 어긋났다.
        const HARD_BREAK_REMAINING_TOLERANCE_PX: f64 = 32.0;
        let block_has_top_and_bottom_flow = cells
            .iter()
            .any(|cell| self.cell_has_top_and_bottom_non_inline_flow(cell));
        let relaxed_hard_break = matches!(
            table.page_break,
            crate::model::table::TablePageBreak::RowBreak
        ) && (table.col_count <= 2 || table.row_count > 5)
            && !block_has_top_and_bottom_flow;
        for (i, cell) in cells.iter().enumerate() {
            let units = self.cell_units(cell, table, styles);
            let start = start_cut.get(i).copied().unwrap_or(0).min(units.len());
            let cell_row = cell.row as usize;
            let row_offset = cell_row
                .checked_sub(b_start)
                .and_then(|idx| row_offsets.get(idx))
                .copied()
                .unwrap_or(0.0);
            let cell_budget = (avail_height - row_offset).max(0.0);
            let allow_force_progress = row_offset <= 0.5;
            let mut j = start;
            let mut h = 0.0f64;
            // [#2287/PR #2290 P1] 연속 조각(start>0)이 시작 직후(start+1) 저장
            // hard-break 를 만나면, start 유닛은 직전 조각의 orphan-rewind 가
            // 이월시킨 고아다 — 여기서 hard 를 쪽 경계로 존중하면 고아 혼자
            // 한 쪽(교육부 47×9 p26: 유닛 1개 17.3px sliver)이 되어 rewind 의
            // 의도(고아 방지)와 정반대가 된다. 극소 소비(h ≤ 한 줄급) 한정으로
            // 그 hard 는 이미 소비된 경계로 보고 통과한다.
            const REWIND_ORPHAN_CONT_PX: f64 = 48.0;
            // [#2291] relaxed 통과는 거대 셀(원저작 쪽나눔 흔적이 촘촘한 다문단
            // 셀)에 한정한다 — 소형 셀의 저장 hard-break 는 실제 행/조각 경계라
            // 통과시키면 조각이 비대해져 밴드 컷이 어긋난다 (21217935 8→9쪽
            // 회귀 실측). 연결맵 결함 셀은 유닛 37~123개.
            const GIANT_CELL_RELAXED_MIN_UNITS: usize = 24;
            let cell_relaxed = relaxed_hard_break && units.len() >= GIANT_CELL_RELAXED_MIN_UNITS;
            while j < units.len() {
                let u = &units[j];
                if j > start
                    && u.hard_break_before
                    && (!cell_relaxed
                        || (!u.empty_spacer
                            && (h + u.height > cell_budget
                                || cell_budget - h <= HARD_BREAK_REMAINING_TOLERANCE_PX)))
                {
                    if start > 0 && j == start + 1 && h <= REWIND_ORPHAN_CONT_PX {
                        h += u.height;
                        j += 1;
                        continue;
                    }
                    Self::rewind_rowbreak_orphan_before_hard_break(
                        table,
                        &units,
                        start,
                        cell_budget,
                        true,
                        &mut j,
                        &mut h,
                    );
                    hit_hard_break = true;
                    break;
                }
                if j > start && h + u.height - u.trailing_ls > cell_budget {
                    // [#1921] sliver 흡수 — advance_row_block_cut 의 예산 정지와 동일.
                    // 직후 tolerance 안의 저장 hard-break(한글 실제 페이지 경계)까지
                    // 흡수해, 다음 fragment 가 극소 잔여 sliver 페이지가 되는 것을 막는다.
                    if let Some((absorbed_h, absorbed_j)) =
                        Self::absorb_tail_before_stored_hard_break(&units, j, h, cell_budget)
                    {
                        h = absorbed_h;
                        j = absorbed_j;
                        hit_hard_break = true;
                        break;
                    }
                    break;
                }
                if j == start && !allow_force_progress && h + u.height > cell_budget {
                    break;
                }
                h += u.height;
                j += 1;
            }
            if j < units.len() {
                fully_consumed = false;
            }
            let h_extent = if j < units.len() && j > start {
                h - units[j - 1].trailing_ls
            } else {
                h
            };
            if h_extent > 0.0 {
                consumed_height = consumed_height.max(row_offset + h_extent);
            }
            // [#2097 진단] 오프셋 walk 셀별 결과 — 동작 불변.
            if std::env::var("RHWP_DIAG_BLKCUT").is_ok() {
                let stop = if j >= units.len() {
                    "end"
                } else if units[j].hard_break_before {
                    "hard"
                } else {
                    "budget"
                };
                eprintln!(
                    "DIAG_BLKCUT(ofs) cell[{}] r={} c={} units={} start={} j={} h={:.1} row_off={:.1} cell_budget={:.1} stop={} next_h={:.1}",
                    i,
                    cell.row,
                    cell.col,
                    units.len(),
                    start,
                    j,
                    h,
                    row_offset,
                    cell_budget,
                    stop,
                    units.get(j).map(|u| u.height).unwrap_or(0.0)
                );
            }
            if Self::cut_stops_inside_nested_run(&units, start, j) {
                split_inside_nested = true;
            }
            end_cut.push(j);
            starts.push(start);
            cell_row_offsets.push(row_offset);
            cell_units_all.push(units.to_vec());
        }
        if Self::extend_cut_past_empty_fragment(
            &cell_units_all,
            &starts,
            &mut end_cut,
            avail_height,
            Some(&cell_row_offsets),
        ) {
            Self::recompute_after_extend(
                &cell_units_all,
                &starts,
                &end_cut,
                &mut hit_hard_break,
                &mut fully_consumed,
                &mut consumed_height,
                Some(&cell_row_offsets),
            );
        }
        RowCutResult {
            end_cut,
            hit_hard_break,
            fully_consumed,
            consumed_height,
            split_inside_nested,
        }
    }

    /// [빈 조각 금지 2026-08-28] "글자 0개짜리 조각" 을 만드는 분할을 취소한다.
    ///
    /// 왜: 셀 유닛 중에는 렌더 시 아무것도 그리지 않는 것이 섞여 있다 — 비인라인
    /// 그림/도형의 흐름 높이만 채우는 필러(`vis_start==vis_end`), 빈 문단, 글자 없는 줄.
    /// 컷이 그런 유닛 위에 떨어지면 다음 조각은 셀 clip 그룹과 테두리만 있고 글자가
    /// 0개인 쪽이 되어 쪽 하나를 통째로 낭비한다(실측 FHIR 인력투입산정: pi=49 →
    /// 10쪽, pi=75 → 34쪽이 글자수 0 · 그림 0. 두 쪽 다 쪽 전체가 공백).
    ///
    /// 규칙은 임계 없이 성립한다: **분할 결과 조각에 실제 콘텐츠 유닛이 하나도 없으면
    /// 그 분할을 하지 않는다**(앞 조각이 흡수). 안 그려지는 유닛을 앞으로 당기는 것이라
    /// 렌더 결과는 불변이고, 예산을 넘겨도 그려지는 게 없어 넘침이 생기지 않는다.
    ///
    /// 다음 조각의 범위 = 각 셀에서 `[컷, 그 뒤 첫 하드브레이크)` — `advance_*` 가
    /// 시작 유닛을 무조건 소비하고(진행 보장) 그다음 하드브레이크(vpos 리셋)에서
    /// 멈추기 때문이다. 예산이 더 짧게 끊어도 그 부분집합이라 여전히 콘텐츠 0개다.
    ///
    /// **모든** 셀에서 콘텐츠가 0개일 때만 전진시킨다 — 한 셀이라도 콘텐츠가 있으면
    /// 그 조각은 빈 조각이 아니므로 건드리지 않는다. 전진 후에도 다음 조각이 여전히
    /// 비면 반복한다. 컷은 앞으로만 움직이므로 페이지네이터의 진행 보장은 유지된다.
    fn extend_cut_past_empty_fragment(
        cell_units_all: &[Vec<CellUnit>],
        starts: &[usize],
        end_cut: &mut [usize],
        avail_height: f64,
        row_offsets: Option<&[f64]>,
    ) -> bool {
        let mut changed = false;
        loop {
            let mut cand: Vec<usize> = end_cut.to_vec();
            let mut has_content = false;
            let mut advanced = false;
            for (i, units) in cell_units_all.iter().enumerate() {
                let s = cand[i];
                if s >= units.len() {
                    continue;
                }
                let mut j = s + 1;
                while j < units.len() && !units[j].hard_break_before {
                    j += 1;
                }
                if units[s..j].iter().any(|u| u.has_content) {
                    has_content = true;
                    break;
                }
                // ★흡수는 이 조각의 예산 안에서만 한다. 예산을 넘겨 흡수하면 셀 격자
                // (점선 테두리)가 조각 높이를 따라 쪽 밖으로 그려져 넘침이 된다
                // (실측 FHIR pi=75: 격자 909.0px vs 예산 835.5px → +22.1px 넘침).
                // 예산 밖 빈 꼬리는 흡수 대신 "빈 종단 조각 기각"(typeset.rs)이 처리한다.
                let off = row_offsets.and_then(|o| o.get(i)).copied().unwrap_or(0.0);
                let h: f64 = units[starts[i]..j].iter().map(|u| u.height).sum();
                if off + h > avail_height {
                    has_content = true;
                    break;
                }
                cand[i] = j;
                advanced = true;
            }
            if has_content || !advanced {
                return changed;
            }
            end_cut.copy_from_slice(&cand);
            changed = true;
        }
    }

    /// [빈 조각 금지 2026-08-28] 컷 전진 후 `RowCutResult` 파생값을 다시 계산한다.
    /// `hit_hard_break` 는 단조 증가(원래 참이면 참 유지) — 전진이 하드브레이크
    /// 자리에서 멈췄으면 참으로 올린다.
    #[allow(clippy::too_many_arguments)]
    fn recompute_after_extend(
        cell_units_all: &[Vec<CellUnit>],
        starts: &[usize],
        end_cut: &[usize],
        hit_hard_break: &mut bool,
        fully_consumed: &mut bool,
        consumed_height: &mut f64,
        row_offsets: Option<&[f64]>,
    ) {
        *fully_consumed = true;
        *consumed_height = 0.0;
        for (i, units) in cell_units_all.iter().enumerate() {
            let start = starts[i];
            let end = end_cut[i];
            let mut h: f64 = units[start..end].iter().map(|u| u.height).sum();
            if end < units.len() && end > start {
                h -= units[end - 1].trailing_ls;
            }
            let off = row_offsets.and_then(|o| o.get(i)).copied().unwrap_or(0.0);
            // row_offsets 변형은 원래도 h>0 일 때만 offset 을 더했다 — 그 규칙을 따른다.
            let cand = if row_offsets.is_some() {
                if h > 0.0 {
                    off + h
                } else {
                    0.0
                }
            } else {
                h
            };
            if cand > *consumed_height {
                *consumed_height = cand;
            }
            if end < units.len() {
                *fully_consumed = false;
                if units[end].hard_break_before {
                    *hit_hard_break = true;
                }
            }
        }
    }

    fn last_line_fits_before_saved_cut(
        prior: &CellUnit,
        next: &CellUnit,
        consumed_height: f64,
        avail_height: f64,
    ) -> bool {
        // Keep the stored break between two visible lines of the same paragraph
        // when the first line fits and the fragment is within one line of capacity.
        prior.para_idx == next.para_idx
            && prior.vis_start < prior.vis_end
            && prior.vis_end == next.vis_start
            && next.vis_start < next.vis_end
            && consumed_height - prior.trailing_ls <= avail_height
            && avail_height - consumed_height <= next.height
    }

    fn rewind_rowbreak_orphan_before_hard_break(
        table: &crate::model::table::Table,
        units: &[CellUnit],
        start: usize,
        avail_height: f64,
        force_rewind: bool,
        j: &mut usize,
        h: &mut f64,
    ) {
        if !matches!(
            table.page_break,
            crate::model::table::TablePageBreak::RowBreak
        ) || *j <= start + 1
        {
            return;
        }

        let hard_break_unit = &units[*j];
        let prev = &units[*j - 1];
        if prev.para_idx == hard_break_unit.para_idx {
            *h -= prev.height;
            *j -= 1;
            return;
        }

        if table.common.treat_as_char {
            return;
        }

        if let Some(rewind_to) = units[start..*j]
            .iter()
            .rposition(|unit| unit.vpos_gap_before)
            .map(|idx| start + idx)
        {
            if rewind_to > start {
                let rewind_h: f64 = units[rewind_to..*j].iter().map(|unit| unit.height).sum();
                let rewound_h = *h - rewind_h;
                const MAX_REWIND_BLANK_PX: f64 = 80.0;
                if !force_rewind && avail_height - rewound_h > MAX_REWIND_BLANK_PX {
                    return;
                }
                *h -= rewind_h;
                *j = rewind_to;
            }
        }
    }

    fn rewind_rowbreak_tail_before_pending_hard_break(
        table: &crate::model::table::Table,
        units: &[CellUnit],
        start: usize,
        avail_height: f64,
        j: &mut usize,
        h: &mut f64,
    ) -> bool {
        if !matches!(
            table.page_break,
            crate::model::table::TablePageBreak::RowBreak
        ) || table.common.treat_as_char
            || *j <= start + 1
            || units[start..*j].iter().all(|unit| unit.empty_spacer)
        {
            return false;
        }

        let Some(rewind_to) = units[start..*j]
            .iter()
            .rposition(|unit| unit.vpos_gap_before)
            .map(|idx| start + idx)
        else {
            return false;
        };
        if units.get(*j).is_some_and(|unit| unit.hard_break_before) || rewind_to <= start {
            return false;
        }

        let rewind_h: f64 = units[rewind_to..*j].iter().map(|unit| unit.height).sum();
        let rewound_h = *h - rewind_h;
        const MAX_REWIND_BLANK_PX: f64 = 80.0;
        if avail_height - rewound_h > MAX_REWIND_BLANK_PX {
            return false;
        }
        *h -= rewind_h;
        *j = rewind_to;
        true
    }

    pub(crate) fn saved_two_row_span_prefix(
        &self,
        table: &crate::model::table::Table,
        row: usize,
        styles: &ResolvedStyleSet,
    ) -> Option<(Vec<(u16, usize)>, f64)> {
        if !matches!(
            table.page_break,
            crate::model::table::TablePageBreak::RowBreak
        ) {
            return None;
        }
        let mut prefixes = Vec::new();
        let (mut min_height, mut max_height) = (f64::INFINITY, 0.0_f64);
        for cell in table
            .cells
            .iter()
            .filter(|cell| usize::from(cell.row) == row)
        {
            if cell.row_span != 2
                || cell.text_direction != 0
                || cell
                    .paragraphs
                    .iter()
                    .any(|paragraph| !paragraph.controls.is_empty())
            {
                return None;
            }
            let units = self.cell_units(cell, table, styles);
            let cut = units.iter().position(|unit| unit.hard_break_before)?;
            if cut == 0
                || units[cut + 1..].iter().any(|unit| unit.hard_break_before)
                || !units[..cut]
                    .iter()
                    .any(|unit| Self::cell_unit_has_visible_content(cell, unit))
                || !units[cut..]
                    .iter()
                    .any(|unit| Self::cell_unit_has_visible_content(cell, unit))
            {
                return None;
            }
            let (_, _, padding_top, padding_bottom) = self.resolve_cell_padding(cell, table);
            let height = units[..cut].iter().map(|unit| unit.height).sum::<f64>()
                - units[cut - 1].trailing_ls
                + padding_top
                + padding_bottom;
            prefixes.push((cell.col, cut));
            min_height = min_height.min(height);
            max_height = max_height.max(height);
        }

        // Require a corroborated break in adjacent cells at the same vertical position.
        (prefixes.len() >= 2 && max_height - min_height <= 1.0).then_some((prefixes, max_height))
    }

    fn row_has_prior_rowspan_cover(table: &crate::model::table::Table, row: usize) -> bool {
        table.cells.iter().any(|cell| {
            let start = cell.row as usize;
            let end = start + (cell.row_span as usize).max(1);
            cell.row_span > 1 && start < row && row < end
        })
    }

    /// RowBreak 표의 rowspan 블록 중 셀 내부 HWP page reset 이 처음 나타나는 셀의
    /// 시작 행을 찾는다. 단순 rowspan 라벨 표는 기존 행 경계 분할을 유지한다.
    pub(crate) fn row_block_first_internal_hard_break_row(
        &self,
        table: &crate::model::table::Table,
        b_start: usize,
        b_end: usize,
        styles: &ResolvedStyleSet,
    ) -> Option<usize> {
        Self::row_block_cells(table, b_start, b_end)
            .iter()
            .filter_map(|cell| {
                let has_hard_break = self
                    .cell_units(cell, table, styles)
                    .iter()
                    .enumerate()
                    .any(|(i, unit)| i > 0 && unit.hard_break_before);
                has_hard_break.then_some(cell.row as usize)
            })
            .min()
    }

    /// RowBreak 표의 rowspan 블록 중 셀 내부 HWP page reset 이 있는 블록만
    /// 블록 컷 대상으로 삼기 위한 가드.
    pub(crate) fn row_block_has_internal_hard_break(
        &self,
        table: &crate::model::table::Table,
        b_start: usize,
        b_end: usize,
        styles: &ResolvedStyleSet,
    ) -> bool {
        self.row_block_first_internal_hard_break_row(table, b_start, b_end, styles)
            .is_some()
    }

    /// [Task #1025] 행블록 `[b_start, b_end)` 와 교차하는 셀(rs>1 포함)을 모은다.
    /// `advance_row_block_cut` / `row_block_content_height` / 렌더러 공유 — 순서는
    /// 호출부에서 `(row, col)` 로 정렬한다.
    pub(crate) fn row_block_cells<'a>(
        table: &'a crate::model::table::Table,
        b_start: usize,
        b_end: usize,
    ) -> Vec<&'a crate::model::table::Cell> {
        table
            .cells
            .iter()
            .filter(|c| {
                let cr = c.row as usize;
                let ce = cr + (c.row_span as usize).max(1);
                cr < b_end && ce > b_start
            })
            .collect()
    }

    /// [Task #1025] 행블록 컷 범위 `[start_cut, end_cut)` 의 블록 표시 높이(패딩 포함).
    /// 블록 셀별 `content_in_cut + pad`, 블록 max. `advance_row_block_cut` 과 동일한
    /// `(row, col)` 셀 순서를 사용한다.
    pub(crate) fn row_block_content_height(
        &self,
        table: &crate::model::table::Table,
        b_start: usize,
        b_end: usize,
        start_cut: &[usize],
        end_cut: &[usize],
        styles: &ResolvedStyleSet,
    ) -> f64 {
        let mut cells = Self::row_block_cells(table, b_start, b_end);
        cells.sort_by_key(|c| (c.row, c.col));
        let mut max_h = 0.0f64;
        for (i, cell) in cells.iter().enumerate() {
            let units = self.cell_units(cell, table, styles);
            let su = start_cut.get(i).copied().unwrap_or(0).min(units.len());
            let eu = end_cut
                .get(i)
                .copied()
                .unwrap_or(units.len())
                .clamp(su, units.len());
            let mut content: f64 = units[su..eu].iter().map(|u| u.height).sum();
            if eu < units.len() && eu > su {
                content -= units[eu - 1].trailing_ls;
            }
            let (_, _, pad_top, pad_bottom) = self.resolve_cell_padding(cell, table);
            let h = content + pad_top + pad_bottom;
            // [#2287 진단] start_cut 적용 잔여 평가 분해 — 동작 불변.
            if std::env::var("RHWP_DIAG_BLKH").is_ok() && !start_cut.is_empty() {
                eprintln!(
                    "DIAG_BLKH cell[{}] r={} c={} units={} su={} eu={} content={:.1} h={:.1}",
                    i,
                    cell.row,
                    cell.col,
                    units.len(),
                    su,
                    eu,
                    content,
                    h
                );
            }
            if h > max_h {
                max_h = h;
            }
        }
        max_h
    }

    /// [#2287] start_cut 이후 블록 잔여 콘텐츠 높이 — `advance_row_block_cut` 의
    /// spacer 소비 의미론(컷 재개 지점의 선두/후미 empty-spacer run 은 무높이
    /// 소비)을 미러한 잔여 평가. `row_block_content_height` 는 spacer 꼬리를
    /// 전량 합산해 잔여를 과대평가한다 (59043 규제영향분석서 41→44쪽 회귀 실측).
    /// [#2287/PR #2290 P1] 셀의 컷 범위(su..eu) 유닛 가시 높이 + 상하 패딩.
    /// 블록-합 보정(table_partial)에서 rowspan 셀 bbox 를 컷과 정합시키는 데 쓴다.
    pub(crate) fn cell_cut_visible_height(
        &self,
        cell: &crate::model::table::Cell,
        table: &crate::model::table::Table,
        styles: &ResolvedStyleSet,
        start_unit: usize,
        end_unit: usize,
    ) -> f64 {
        let units = self.cell_units(cell, table, styles);
        let su = start_unit.min(units.len());
        let eu = end_unit.clamp(su, units.len());
        let mut content: f64 = units[su..eu].iter().map(|u| u.height).sum();
        if eu < units.len() && eu > su {
            content -= units[eu - 1].trailing_ls;
        }
        if content <= 0.0 {
            return 0.0;
        }
        let (_, _, pad_top, pad_bottom) = self.resolve_cell_padding(cell, table);
        content + pad_top + pad_bottom
    }

    pub(crate) fn row_block_cut_remaining_height(
        &self,
        table: &crate::model::table::Table,
        b_start: usize,
        b_end: usize,
        start_cut: &[usize],
        styles: &ResolvedStyleSet,
    ) -> f64 {
        let mut cells = Self::row_block_cells(table, b_start, b_end);
        cells.sort_by_key(|c| (c.row, c.col));
        let mut max_h = 0.0f64;
        for (i, cell) in cells.iter().enumerate() {
            let units = self.cell_units(cell, table, styles);
            let su = start_cut.get(i).copied().unwrap_or(0).min(units.len());
            if su >= units.len() {
                continue;
            }
            let (mut lo, mut hi) = (su, units.len());
            if su > 0 {
                while lo < hi && units[lo].empty_spacer && !units[lo].hard_break_before {
                    lo += 1;
                }
                while hi > lo && units[hi - 1].empty_spacer && !units[hi - 1].hard_break_before {
                    hi -= 1;
                }
            }
            let content: f64 = units[lo..hi].iter().map(|u| u.height).sum();
            if content <= 0.0 {
                continue;
            }
            let (_, _, pad_top, pad_bottom) = self.resolve_cell_padding(cell, table);
            let h = content + pad_top + pad_bottom;
            if h > max_h {
                max_h = h;
            }
        }
        max_h
    }

    /// 블록 컷 벡터를 특정 행의 per-row 컷으로 변환해 해당 행 표시 높이를 계산한다.
    pub(crate) fn row_block_cut_row_content_height(
        &self,
        table: &crate::model::table::Table,
        b_start: usize,
        b_end: usize,
        row: usize,
        start_cut: &[usize],
        end_cut: &[usize],
        styles: &ResolvedStyleSet,
    ) -> f64 {
        let mut block_cells = Self::row_block_cells(table, b_start, b_end);
        block_cells.sort_by_key(|c| (c.row, c.col));

        let mut row_cells: Vec<&crate::model::table::Cell> = table
            .cells
            .iter()
            .filter(|c| c.row as usize == row && c.row_span == 1)
            .collect();
        row_cells.sort_by_key(|c| c.col);

        if row_cells.is_empty() {
            return 0.0;
        }

        let mut per_start = Vec::with_capacity(row_cells.len());
        let mut per_end = Vec::with_capacity(row_cells.len());
        let mut has_visible_range = false;
        let mut has_row_cut = false;
        for cell in row_cells {
            let block_idx = block_cells
                .iter()
                .position(|c| c.row == cell.row && c.col == cell.col);
            let units = self.cell_units(cell, table, styles);
            let su = block_idx
                .and_then(|idx| start_cut.get(idx).copied())
                .unwrap_or(0)
                .min(units.len());
            let eu = block_idx
                .and_then(|idx| end_cut.get(idx).copied())
                .unwrap_or(units.len())
                .clamp(su, units.len());
            if eu > su {
                has_visible_range = true;
            }
            if su > 0 || eu < units.len() {
                has_row_cut = true;
            }
            per_start.push(su);
            per_end.push(eu);
        }

        if !has_visible_range {
            return 0.0;
        }

        if has_row_cut {
            self.row_cut_content_height(table, row, &per_start, &per_end, styles)
        } else {
            self.row_cut_content_height(table, row, &[], &[], styles)
        }
    }

    /// [Task #1748] 셀 유닛 누적높이가 `budget`(패딩 제외 콘텐츠 예산) 안에
    /// 들어가는 선두 유닛 수를 반환한다. 컷 행에 걸친(straddling) rowspan 셀의
    /// 높이 기반 가시 유닛 컷 산출용 — 컷 페이지의 eu 와 연속 페이지의 su 가
    /// 같은 예산 식으로 계산되어 경계 줄 인덱스가 산술적으로 일치한다.
    pub(crate) fn cell_units_fitting_height(
        &self,
        cell: &crate::model::table::Cell,
        table: &crate::model::table::Table,
        styles: &ResolvedStyleSet,
        budget: f64,
    ) -> usize {
        const EPS: f64 = 0.1;
        let units = self.cell_units(cell, table, styles);
        let mut n = 0usize;
        let mut h = 0.0f64;
        while n < units.len() && h + units[n].height - units[n].trailing_ls <= budget + EPS {
            h += units[n].height;
            n += 1;
        }
        n
    }

    /// [Task #993] 한 셀의 유닛 범위 `[start_unit, end_unit)`를 문단별 줄 범위로
    /// 변환한다. `layout_partial_table`이 `RowCut`으로 가시 범위를 렌더할 때
    /// 사용 — 결과는 종전 `compute_cell_line_ranges`와 같은
    /// `Vec<(start_line, end_line)>` 형식(문단마다 1개, 미가시 문단은 `(0,0)`).
    pub(crate) fn cell_line_ranges_from_cut(
        &self,
        cell: &crate::model::table::Cell,
        table: &crate::model::table::Table,
        styles: &ResolvedStyleSet,
        start_unit: usize,
        end_unit: usize,
    ) -> Vec<(usize, usize)> {
        let units = self.cell_units(cell, table, styles);
        let mut ranges = vec![(0usize, 0usize); cell.paragraphs.len()];
        let mut seen = vec![false; cell.paragraphs.len()];
        let lo = start_unit.min(units.len());
        let hi = end_unit.min(units.len());
        for u in units.iter().take(hi).skip(lo) {
            if u.para_idx >= ranges.len() {
                continue;
            }
            if !seen[u.para_idx] {
                ranges[u.para_idx] = (u.vis_start, u.vis_end);
                seen[u.para_idx] = true;
            } else {
                let r = &mut ranges[u.para_idx];
                r.0 = r.0.min(u.vis_start);
                r.1 = r.1.max(u.vis_end);
            }
        }
        ranges
    }

    pub(crate) fn cell_cut_contains_non_inline_control_units(
        &self,
        cell: &crate::model::table::Cell,
        table: &crate::model::table::Table,
        styles: &ResolvedStyleSet,
        start_unit: usize,
        end_unit: usize,
        para_idx: usize,
    ) -> bool {
        let units = self.cell_units(cell, table, styles);
        let lo = start_unit.min(units.len());
        let hi = end_unit.min(units.len()).max(lo);
        let has_non_inline_control = cell.paragraphs.get(para_idx).is_some_and(|para| {
            para.controls.iter().any(|control| match control {
                Control::Picture(picture) => !picture.common.treat_as_char,
                Control::Shape(shape) => !shape.common().treat_as_char,
                _ => false,
            })
        });
        if !has_non_inline_control {
            return false;
        }

        // 현재 컷 안에 non-inline 개체가 차지하는 명시 유닛이 실제로 포함될 때만
        // 셀 안 non-inline 개체를 그린다. 같은 문단의 텍스트 줄만 continuation 에
        // 남아 있는 경우까지 허용하면 이전 쪽 그림이 모든 페이지에 반복된다.
        units.iter().take(hi).skip(lo).any(|unit| {
            unit.para_idx == para_idx
                && unit.vis_start == unit.vis_end
                && !unit.empty_spacer
                && unit.nested_row.is_none()
                && !unit.mixed_nested_fragment
        })
    }

    pub(crate) fn mixed_nested_split_from_cut(
        &self,
        cell: &crate::model::table::Cell,
        table: &crate::model::table::Table,
        styles: &ResolvedStyleSet,
        start_unit: usize,
        end_unit: usize,
        para_idx: usize,
    ) -> Option<NestedTableSplit> {
        let units = self.cell_units(cell, table, styles);
        let lo = start_unit.min(units.len());
        let hi = end_unit.min(units.len()).max(lo);
        let mut total = 0.0;
        let mut offset = 0.0;
        let mut visible_units: Vec<(f64, bool)> = Vec::new();
        for (idx, unit) in units.iter().enumerate() {
            if unit.para_idx != para_idx || !unit.mixed_nested_fragment {
                continue;
            }
            total += unit.height;
            if idx < lo {
                offset += unit.height;
            }
            if idx >= lo && idx < hi {
                visible_units.push((unit.height, unit.mixed_nested_trailing));
            }
        }
        if offset > 0.5 {
            while visible_units.last().is_some_and(|(_, trailing)| *trailing) {
                visible_units.pop();
            }
        }
        let flow_visible: f64 = visible_units.iter().map(|(h, _)| *h).sum();
        // Continuation pages still need the whole visible slice clipped in, even
        // when the same host cell has following paragraphs in the current cut.
        // Shrinking the clip to the first non-trailing unit keeps the flow
        // advance but clips the nested table content above the cell on page 8.
        let visible: f64 = flow_visible;
        let first_visible_content_height = visible_units
            .iter()
            .find_map(|(height, trailing)| (!*trailing).then_some(*height))
            .unwrap_or(0.0);
        let offset_within_start = (offset - first_visible_content_height).max(0.0);
        let is_offset_continuation = offset_within_start > 0.5;
        let visible_height = if is_offset_continuation {
            // Mixed text+nested-table units include a small layout allowance
            // (`nested_h + 4.0`) so pagination has enough flow room. That
            // allowance must not expand the visible nested border, otherwise
            // the continuation box encloses the following host paragraph.
            (flow_visible + first_visible_content_height - 4.0).max(visible)
        } else {
            visible
        };
        if total <= 0.5 || visible <= 0.5 {
            return None;
        }
        let remaining = (total - offset).max(0.0);
        let flow_height = if is_offset_continuation {
            flow_visible + first_visible_content_height
        } else {
            flow_visible.min(remaining)
        };
        Some(NestedTableSplit {
            start_row: 0,
            end_row: 1,
            visible_height,
            flow_height,
            // Keep one visible content unit reserved in bbox/flow so the
            // border wraps only that tail line and the following paragraph in
            // the host cell starts below it.
            offset_within_start,
            offset_in_grid: false,
            caption_in_saved_gap: false,
        })
    }

    /// RowBreak 분할의 컷 범위에 실제 보이는 내용이 남아 있는지 확인한다.
    ///
    /// 마지막 continuation 에 빈 문단/패딩만 남은 조각은 한컴 PDF에서 별도 페이지를
    /// 만들지 않는 경우가 있어, 페이지네이터가 terminal sliver 를 걸러낼 때 사용한다.
    pub(crate) fn row_cut_range_has_visible_content(
        &self,
        table: &crate::model::table::Table,
        row: usize,
        start_cut: &[usize],
        end_cut: &[usize],
        styles: &ResolvedStyleSet,
    ) -> bool {
        let mut row_cells: Vec<&crate::model::table::Cell> = table
            .cells
            .iter()
            .filter(|c| c.row as usize == row && c.row_span == 1)
            .collect();
        row_cells.sort_by_key(|c| c.col);

        for (i, cell) in row_cells.iter().enumerate() {
            let units = self.cell_units(cell, table, styles);
            let su = start_cut.get(i).copied().unwrap_or(0).min(units.len());
            let eu = end_cut
                .get(i)
                .copied()
                .unwrap_or(units.len())
                .clamp(su, units.len());
            if units[su..eu]
                .iter()
                .any(|unit| Self::cell_unit_has_visible_content(cell, unit))
            {
                return true;
            }
        }

        false
    }

    /// [빈 조각 금지 2026-08-28] 컷 범위 `[start_cut, end_cut)` 안에 **실제로 그려지는**
    /// 유닛이 하나라도 있는가.
    ///
    /// `row_cut_range_has_visible_content` 와의 차이: 저쪽은 **문단 단위**라 그림이 달린
    /// 문단의 유닛이면 (그림 흐름 높이만 채우는 필러여도) 전부 "가시"로 본다. 그래서
    /// 글자·그림이 하나도 안 그려지는 조각을 못 걸러낸다(실측 FHIR pi=48 꼬리 39.8px ·
    /// pi=75 꼬리 84.5px — 둘 다 쪽 전체가 글자 0개·그림 0개인데 저 술어로는 "가시"였다).
    /// 이쪽은 **유닛 단위** `has_content` 를 본다.
    pub(crate) fn row_cut_range_draws_anything(
        &self,
        table: &crate::model::table::Table,
        row: usize,
        start_cut: &[usize],
        end_cut: &[usize],
        styles: &ResolvedStyleSet,
    ) -> bool {
        let mut row_cells: Vec<&crate::model::table::Cell> = table
            .cells
            .iter()
            .filter(|c| c.row as usize == row && c.row_span == 1)
            .collect();
        row_cells.sort_by_key(|c| c.col);

        for (i, cell) in row_cells.iter().enumerate() {
            let units = self.cell_units(cell, table, styles);
            let su = start_cut.get(i).copied().unwrap_or(0).min(units.len());
            let eu = end_cut
                .get(i)
                .copied()
                .unwrap_or(units.len())
                .clamp(su, units.len());
            if units[su..eu].iter().any(|u| u.has_content) {
                return true;
            }
        }

        false
    }

    fn cell_unit_has_visible_content(cell: &crate::model::table::Cell, unit: &CellUnit) -> bool {
        if unit.nested_row.is_some() {
            return true;
        }

        let Some(para) = cell.paragraphs.get(unit.para_idx) else {
            return false;
        };
        !para.text.trim().is_empty() || !para.controls.is_empty()
    }

    fn mixed_nested_flow_extra_from_cut(
        &self,
        cell: &crate::model::table::Cell,
        table: &crate::model::table::Table,
        styles: &ResolvedStyleSet,
        start_unit: usize,
        end_unit: usize,
    ) -> f64 {
        // [Task #1809] 종전 is_hwpx_source 조기 0 반환 제거 — 컷 이월 조각의 flow
        // extra 는 소스 무관 기하다. 한글 편집기 대조(admrul_0072 서명 셀: 텍스트→
        // 하단 경계 한글 25.5pt = extra 적용 25.9pt, 미적용 13.9pt)로 적용이 정답.
        let units = self.cell_units(cell, table, styles);
        let lo = start_unit.min(units.len());
        let hi = end_unit.min(units.len()).max(lo);
        let mut extra = 0.0;

        for para_idx in 0..cell.paragraphs.len() {
            let mut offset = 0.0;
            let mut total = 0.0;
            let mut visible_units: Vec<(f64, bool)> = Vec::new();
            for (idx, unit) in units.iter().enumerate() {
                if unit.para_idx != para_idx || !unit.mixed_nested_fragment {
                    continue;
                }
                total += unit.height;
                if idx < lo {
                    offset += unit.height;
                }
                if idx >= lo && idx < hi {
                    visible_units.push((unit.height, unit.mixed_nested_trailing));
                }
            }

            if total <= 0.5 || offset <= 0.5 {
                continue;
            }
            while visible_units.last().is_some_and(|(_, trailing)| *trailing) {
                visible_units.pop();
            }
            let flow_visible: f64 = visible_units.iter().map(|(height, _)| *height).sum();
            if flow_visible <= 0.5 {
                continue;
            }
            let first_visible_content_height = visible_units
                .iter()
                .find_map(|(height, trailing)| (!*trailing).then_some(*height))
                .unwrap_or(0.0);
            let offset_within_start = (offset - first_visible_content_height).max(0.0);
            if offset_within_start > 0.5 {
                extra += first_visible_content_height;
            }
        }

        extra
    }

    /// [Task #993/#1022] 분할 컷이 쓰는 **행별 높이 한 벌**.
    ///
    /// `scan_block_table_split_rows` 의 컷 판정과 저장-분할 증거 게이트
    /// (`cut_rows_match_measured`)가 **같은 산식 한 벌**을 쓰도록 여기로 모았다 —
    /// 두 벌로 갈리면 "컷이 렌더와 맞는가"라는 질문 자체가 무의미해진다.
    ///
    /// rowspan 행은 저장 행 높이(MeasuredTable)를 권위로 쓴다(렌더러도 동일). 다만
    /// 같은 행의 `row_span==1` 셀 내용이 저장 행 높이를 RowBreak 허용 오차보다 크게
    /// 초과하면 저장 높이가 실제보다 작게 기록된 경우이므로 컷 높이를 쓴다.
    pub(crate) fn cut_row_heights(
        &self,
        table: &crate::model::table::Table,
        mt_row_heights: &[f64],
        styles: &ResolvedStyleSet,
    ) -> Vec<f64> {
        let row_count = mt_row_heights.len();
        let rowspan_touched: Vec<bool> = (0..row_count)
            .map(|r| {
                table.cells.iter().any(|c| {
                    c.row_span > 1
                        && (c.row as usize) <= r
                        && r < c.row as usize + c.row_span as usize
                })
            })
            .collect();
        (0..row_count)
            .map(|r| {
                let has_single_row_cells = table
                    .cells
                    .iter()
                    .any(|c| c.row as usize == r && c.row_span == 1);
                let row_cut_h = if has_single_row_cells {
                    self.row_cut_content_height(table, r, &[], &[], styles)
                } else {
                    0.0
                };
                let row_content_significantly_exceeds_stored = has_single_row_cells
                    && row_cut_h > mt_row_heights[r] + ROWBREAK_OBJECT_BOTTOM_BLEED_TOLERANCE_PX;
                let allow_rowspan_content_height = row_content_significantly_exceeds_stored;
                if rowspan_touched[r] && (!has_single_row_cells || !allow_rowspan_content_height) {
                    mt_row_heights[r]
                } else if has_single_row_cells {
                    row_cut_h
                } else {
                    mt_row_heights[r]
                }
            })
            .collect()
    }

    /// [이식형 2026-08-31] 분할 컷이 쓰는 행높이가 **렌더가 실제로 그리는** 측정 행높이와
    /// 행마다 일치하는가.
    ///
    /// 왜 필요한가: 압축(fit-down)을 막아 표의 쪽 분할을 열어 주는 것은, 그 **분할 경계를
    /// 일관되게 계산할 수 있을 때만** 안전하다. 컷 산식과 측정 산식이 어긋나면 조판은
    /// "들어간다"고 판정한 자리에 렌더가 더 큰 행을 그려 괘선이 쪽 밖으로 잘린다.
    /// 실측(2026-08-31): 이식형 sec2 pi=295 는 12행 전부 **완전 동일**(cut 803.5 = mt 803.5,
    /// 행 단위 차 0.0px)인데 통합검사 sec0 pi=934 는 41행 중 작은 행들이 12.5 vs 14.4 로
    /// **행마다 1.9px**, 합 896.6 vs 917.1 = **20.5px** 어긋난다. 0.0 과 1.9 사이는 골이
    /// 넓으므로 이 코드베이스 전반의 라운딩 잡음 폭 0.5px 를 그대로 쓴다(새 임계 아님).
    /// 합이 아니라 **행마다** 보는 이유는 과대/과소가 서로 상쇄되어 0 으로 보이는 것을 막기 위함.
    pub(crate) fn cut_rows_match_measured(
        &self,
        table: &crate::model::table::Table,
        mt_row_heights: &[f64],
        styles: &ResolvedStyleSet,
    ) -> bool {
        const ROUNDING_NOISE_PX: f64 = 0.5;
        if mt_row_heights.is_empty() {
            return false;
        }
        self.cut_row_heights(table, mt_row_heights, styles)
            .iter()
            .zip(mt_row_heights)
            .all(|(cut, mt)| (cut - mt).abs() <= ROUNDING_NOISE_PX)
    }

    /// [Task #993 / #1022] 분할 행에서 컷 범위 `[start_cut, end_cut)` 사이의
    /// **행 총 높이**(패딩 포함)를 반환한다. HeightMeasurer 와 정합 — 셀별로
    /// `max(cell.height, content + pad_cell)` 를 산출해 행 max.
    ///
    /// - 분할 아닌 행(start_cut/end_cut 모두 빈 Vec): `max(cell.height,
    ///   content+pad_cell)` per cell, row max.
    /// - 분할 행(컷 범위 일부): `content_in_range + pad_cell` per cell, row max.
    ///   분할 시 cell.height 강제는 적용하지 않는다(콘텐츠가 부분이므로).
    ///
    /// 셀 인덱스는 `advance_row_cut` 과 동일하게 `row_span==1` 셀을 col
    /// 오름차순 정렬한 순서다.
    pub(crate) fn row_cut_content_height(
        &self,
        table: &crate::model::table::Table,
        row: usize,
        start_cut: &[usize],
        end_cut: &[usize],
        styles: &ResolvedStyleSet,
    ) -> f64 {
        let mut row_cells: Vec<&crate::model::table::Cell> = table
            .cells
            .iter()
            .filter(|c| c.row as usize == row && c.row_span == 1)
            .collect();
        row_cells.sort_by_key(|c| c.col);
        let is_whole_row = start_cut.is_empty() && end_cut.is_empty();
        let mut max_h = 0.0f64;
        for (i, cell) in row_cells.iter().enumerate() {
            let units = self.cell_units(cell, table, styles);
            let su = start_cut.get(i).copied().unwrap_or(0).min(units.len());
            let eu = end_cut
                .get(i)
                .copied()
                .unwrap_or(units.len())
                .clamp(su, units.len());
            let mixed_nested_extra = if is_whole_row {
                0.0
            } else {
                self.mixed_nested_flow_extra_from_cut(cell, table, styles, su, eu)
            };
            // Terminal blank lines stored on the next page don't enlarge this
            // nested-table continuation. Keep the logical cut at the cell end.
            let height_end = if su > 0
                && end_cut.is_empty()
                && table.page_break == TablePageBreak::RowBreak
                && !table.common.treat_as_char
            {
                Self::terminal_end_before_saved_blank_page(cell, &units, su, styles).unwrap_or(eu)
            } else {
                eu
            };
            let mut content: f64 = units[su..height_end].iter().map(|u| u.height).sum::<f64>()
                + mixed_nested_extra;
            if eu < units.len() && eu > su {
                content -= units[eu - 1].trailing_ls;
            }
            if !is_whole_row {
                if let Some((end, height)) = self.saved_picture_wrapper_cut(table, cell, &units, su) {
                    if end == eu {
                        content = height;
                    }
                }
            }
            if let Some(saved_height) =
                self.saved_height_before_nested_page_start(cell, &units, su, eu)
            {
                content = content.max(saved_height);
            }
            if let Some(saved_height) =
                self.saved_plain_float_cut_height(table, cell, &units, su, eu)
            {
                content = content.max(saved_height);
            }
            if let Some(saved_height) =
                self.saved_initial_cell_origin_cut_height(table, cell, &units, su, eu)
            {
                content = content.max(saved_height);
            }
            if let Some((_, extent)) = self.nested_terminal_text_flow(cell, table, styles, su, eu) {
                content = content.max(extent);
            }
            let (_, _, pad_top, pad_bottom) = self.resolve_cell_padding(cell, table);
            let has_visible_cut = units[su..eu]
                .iter()
                .any(|unit| Self::cell_unit_has_visible_content(cell, unit));
            let pad_cell = if is_whole_row || has_visible_cut {
                pad_top + pad_bottom
            } else {
                0.0
            };
            let cell_h_px = if cell.height < 0x8000_0000 {
                hwpunit_to_px(cell.height as i32, self.dpi)
            } else {
                0.0
            };
            // [#2146] 저장 LINE_SEG 이 전혀 없고 모든 문단이 1줄(폭 여유 포함)인
            // 라벨 셀(사선 헤더 등)은 재합성 초과가 순수 줄높이 인플레이션 —
            // 선언 셀높이 신뢰. (21761835 r0: 선언 3928HU=52.4px = 한글 실측,
            // 재합성 79.3px) 판정 기준은 composer::no_ls_short_label_cell 주석 참조.
            let no_ls_label_cell = cell_h_px > 0.0 && {
                let (pad_left, pad_right, _, _) = self.resolve_cell_padding(cell, table);
                let cell_w_px = if cell.width < 0x8000_0000 {
                    hwpunit_to_px(cell.width as i32, self.dpi)
                } else {
                    0.0
                };
                crate::renderer::composer::no_ls_short_label_cell(
                    cell,
                    table,
                    (cell_w_px - pad_left - pad_right).max(0.0),
                    cell_h_px - pad_top - pad_bottom,
                    styles,
                )
            };
            let h = if is_whole_row {
                if no_ls_label_cell {
                    cell_h_px
                } else {
                    // HeightMeasurer required_height + row 단계 1 cell.height max 정합.
                    (content + pad_cell).max(cell_h_px)
                }
            } else {
                // 분할 행 — cell.height 강제 없음.
                content + pad_cell
            };
            // [진단 2026-09-05] 컷 산식 셀 높이 분해 — 측정기(27.8)와 컷(14.5)이 갈리는 0행 추적용. 동작 불변.
            if std::env::var("RHWP_DIAG_RCH").is_ok() {
                eprintln!(
                    "DIAG_RCH r={} c={} whole={} su={} eu={}/{} content={:.2} pad_top={:.2} pad_bottom={:.2} pad_cell={:.2} cell_h={:.2} label={} aim={} cellpad_t={} cellpad_b={} tblpad_t={} tblpad_b={} h={:.2}",
                    cell.row, cell.col, is_whole_row, su, eu, units.len(), content, pad_top, pad_bottom, pad_cell, cell_h_px,
                    no_ls_label_cell, cell.apply_inner_margin, cell.padding.top, cell.padding.bottom, table.padding.top, table.padding.bottom, h
                );
            }
            if h > max_h {
                max_h = h;
            }
        }
        max_h
    }

    /// RowBreak 분할 예산에서 실제 남은 가시 내용이 있는 셀의 패딩만 예약한다.
    ///
    /// Q&A 표처럼 왼쪽 gutter 빈 셀에 큰 padding 이 들어간 행은 그 padding 때문에
    /// 오른쪽 답변 셀의 첫 줄까지 다음 쪽으로 밀릴 수 있다. 분할 행에서는 보이는
    /// cut 이 남은 셀의 padding 만 행 예산에 반영해 렌더러의 split 높이와 맞춘다.
    pub(crate) fn row_remaining_visible_padding_height(
        &self,
        table: &crate::model::table::Table,
        row: usize,
        start_cut: &[usize],
        styles: &ResolvedStyleSet,
    ) -> f64 {
        let mut row_cells: Vec<&crate::model::table::Cell> = table
            .cells
            .iter()
            .filter(|c| c.row as usize == row && c.row_span == 1)
            .collect();
        row_cells.sort_by_key(|c| c.col);

        let mut max_padding = 0.0f64;
        for (i, cell) in row_cells.iter().enumerate() {
            let units = self.cell_units(cell, table, styles);
            let su = start_cut.get(i).copied().unwrap_or(0).min(units.len());
            if !units[su..]
                .iter()
                .any(|unit| Self::cell_unit_has_visible_content(cell, unit))
            {
                continue;
            }
            let (_, _, pad_top, pad_bottom) = self.resolve_cell_padding(cell, table);
            max_padding = max_padding.max(pad_top + pad_bottom);
        }
        max_padding
    }

    /// 줄 범위(line_ranges)에 해당하는 셀 콘텐츠의 실제 렌더링 높이를 계산한다.
    /// compute_cell_line_ranges()의 결과를 받아서, 렌더링될 줄들의 높이를 합산한다.
    /// MeasuredCell 규칙: 첫 문단 spacing_before 없음, 마지막 문단 spacing_after 없음,
    /// 셀 마지막 줄 line_spacing 제외.
    pub(crate) fn calc_visible_content_height_from_ranges(
        &self,
        composed_paras: &[ComposedParagraph],
        paragraphs: &[crate::model::paragraph::Paragraph],
        line_ranges: &[(usize, usize)],
        styles: &ResolvedStyleSet,
    ) -> f64 {
        self.calc_visible_content_height_from_ranges_with_offset(
            composed_paras,
            paragraphs,
            line_ranges,
            styles,
            0.0,
        )
    }

    /// calc_visible_content_height_from_ranges 의 확장판 — split_start 의 content_offset 을 받아서
    /// 한 페이지보다 큰 nested table 의 잔여 높이를 정확히 계산한다.
    /// [Task #362] split_start 시 nested table 잔여 높이 누락으로 row 높이가 잘못 계산되는 결함 정정.
    pub(crate) fn calc_visible_content_height_from_ranges_with_offset(
        &self,
        composed_paras: &[ComposedParagraph],
        paragraphs: &[crate::model::paragraph::Paragraph],
        line_ranges: &[(usize, usize)],
        styles: &ResolvedStyleSet,
        content_offset: f64,
    ) -> f64 {
        let para_count = paragraphs.len();
        let mut total = 0.0;
        let mut cum_pos = 0.0f64; // 누적 콘텐츠 위치 (compute_cell_line_ranges 와 동일)
        let first_visible_pi = line_ranges.iter().position(|&(s, e)| s < e);
        let _last_visible_pi = line_ranges.iter().rposition(|&(s, e)| s < e);
        for (pi, ((comp, para), &(start, end))) in composed_paras
            .iter()
            .zip(paragraphs.iter())
            .zip(line_ranges.iter())
            .enumerate()
        {
            let para_style = styles.para_styles.get(para.para_shape_id as usize);
            let is_last_para = pi + 1 == para_count;
            let line_count = comp.lines.len();
            let spacing_before = if pi > 0 {
                para_style.map(|s| s.spacing_before).unwrap_or(0.0)
            } else {
                0.0
            };
            let spacing_after = if !is_last_para {
                para_style.map(|s| s.spacing_after).unwrap_or(0.0)
            } else {
                0.0
            };
            let has_table_in_para = para.controls.iter().any(|c| matches!(c, Control::Table(_)));

            // [Task #362] nested table paragraph 의 실제 콘텐츠 높이
            // (compute_cell_line_ranges 와 동일한 시멘틱)
            let para_h = if line_count == 0 || has_table_in_para {
                let nested_h: f64 = para
                    .controls
                    .iter()
                    .map(|ctrl| {
                        if let Control::Table(t) = ctrl {
                            self.calc_nested_table_height(t, styles)
                        } else {
                            0.0
                        }
                    })
                    .sum();
                if line_count == 0 {
                    let h = if nested_h > 0.0 {
                        nested_h
                    } else {
                        hwpunit_to_px(400, self.dpi)
                    };
                    spacing_before + h + spacing_after
                } else {
                    let line_based_h: f64 = comp
                        .lines
                        .iter()
                        .enumerate()
                        .map(|(li, line)| {
                            let h = hwpunit_to_px(line.line_height, self.dpi);
                            let ls = hwpunit_to_px(line.line_spacing, self.dpi);
                            let is_cell_last_line = is_last_para && li + 1 == line_count;
                            let mut lh = if !is_cell_last_line { h + ls } else { h };
                            if li == 0 {
                                lh += spacing_before;
                            }
                            if li == line_count - 1 {
                                lh += spacing_after;
                            }
                            lh
                        })
                        .sum();
                    nested_h.max(line_based_h)
                }
            } else {
                0.0 // 일반 line 단위 처리는 아래 분기에서
            };

            // nested table paragraph 처리
            if (line_count == 0 || has_table_in_para) && start < end {
                // [Task #362] 한 페이지보다 큰 nested table 분할: 시작 위치가 offset 이전이면
                // 잔여 = para_end_pos - max(content_offset, para_start_pos)
                let para_start_pos = cum_pos;
                let para_end_pos = cum_pos + para_h;
                if content_offset > 0.0
                    && para_start_pos < content_offset
                    && para_end_pos > content_offset
                {
                    // 분할 케이스: offset 이후의 잔여만 누적
                    total += para_end_pos - content_offset;
                } else if content_offset > 0.0 && para_end_pos <= content_offset {
                    // 이전 페이지에서 다 표시됨
                } else {
                    // 전체 표시
                    total += para_h;
                }
                cum_pos = para_end_pos;
                continue;
            }

            if start >= end {
                // 보이지 않는 일반 paragraph: cum_pos 만 진행
                if has_table_in_para || line_count == 0 {
                    cum_pos += para_h;
                } else {
                    let line_based_h: f64 = comp
                        .lines
                        .iter()
                        .enumerate()
                        .map(|(li, line)| {
                            let h = hwpunit_to_px(line.line_height, self.dpi);
                            let ls = hwpunit_to_px(line.line_spacing, self.dpi);
                            let is_cell_last_line = is_last_para && li + 1 == line_count;
                            let mut lh = if !is_cell_last_line { h + ls } else { h };
                            if li == 0 {
                                lh += spacing_before;
                            }
                            if li == line_count - 1 {
                                lh += spacing_after;
                            }
                            lh
                        })
                        .sum();
                    cum_pos += line_based_h;
                }
                continue;
            }

            let is_visible_first = Some(pi) == first_visible_pi;
            // spacing_before: 렌더링되는 첫 문단에서는 적용하지 않음
            if start == 0 && !is_visible_first {
                total += spacing_before;
            }
            for li in start..end {
                if li < line_count {
                    let line = &comp.lines[li];
                    let h = hwpunit_to_px(line.line_height, self.dpi);
                    let is_cell_last_line = is_last_para && li + 1 == line_count;
                    if !is_cell_last_line {
                        total += h + hwpunit_to_px(line.line_spacing, self.dpi);
                    } else {
                        total += h;
                    }
                }
            }
            // spacing_after: 마지막 문단에서는 적용하지 않음
            if end == comp.lines.len() && end > start && !is_last_para {
                total += spacing_after;
            }
            // cum_pos 갱신 (전체 paragraph 가 차지하는 위치)
            let line_based_h: f64 = comp
                .lines
                .iter()
                .enumerate()
                .map(|(li, line)| {
                    let h = hwpunit_to_px(line.line_height, self.dpi);
                    let ls = hwpunit_to_px(line.line_spacing, self.dpi);
                    let is_cell_last_line = is_last_para && li + 1 == line_count;
                    let mut lh = if !is_cell_last_line { h + ls } else { h };
                    if li == 0 {
                        lh += spacing_before;
                    }
                    if li == line_count - 1 {
                        lh += spacing_after;
                    }
                    lh
                })
                .sum();
            cum_pos += line_based_h;
        }
        total
    }
}

#[cfg(test)]
mod row_cut_tests {
    use super::{has_saved_cell_picture_flow_anchor, LayoutEngine};
    use crate::model::control::Control;
    use crate::model::image::Picture;
    use crate::model::paragraph::{LineSeg, Paragraph};
    use crate::model::shape::{CommonObjAttr, TextWrap, VertRelTo};
    use crate::model::table::{Cell, Table};
    use crate::renderer::composer::{ComposedLine, ComposedParagraph, ComposedTextRun};
    use crate::renderer::style_resolver::ResolvedStyleSet;

    /// line_height=1200 HU (=16 px @96dpi), line_spacing=0 인 N줄 텍스트 문단.
    /// vpos 는 vpos_start 부터 1200 HU 간격. `.text` 가 비어 있어 [Task #1488]
    /// 가시성 게이트 기준으로 **비가시(빈)** 문단으로 취급된다.
    fn text_para(n_lines: usize, vpos_start: i32) -> Paragraph {
        // [빈 조각 금지 2026-08-28] 줄마다 **실제 글자**를 넣는다(줄당 4자, text_start 로 분배).
        // 종전 픽스처는 좌표만 있고 글자가 없어, 유닛의 `has_content` 가 전부 거짓이 되어
        // "이 조각은 아무것도 안 그린다" 규칙이 정상 발동했다 — 이름이 text_para 인데 글자가
        // 없던 것이 문제이지 규칙의 회귀가 아니다(실문서에선 빈 문단만 그렇게 판정된다).
        Paragraph {
            text: "x".repeat(n_lines.max(1)),
            char_count: n_lines.max(1) as u32,
            line_segs: (0..n_lines)
                .map(|i| LineSeg {
                    text_start: (i * 4) as u32,
                    vertical_pos: vpos_start + i as i32 * 1200,
                    line_height: 1200,
                    line_spacing: 0,
                    ..Default::default()
                })
                .collect(),
            ..Default::default()
        }
    }

    /// `text_para` 와 동일한 line_seg 구조에 가시 텍스트를 더한 문단. [Task #1488]
    /// 가시성 게이트가 가시 문단으로 인식하므로 vpos 리셋이 하드 브레이크로 보존된다.
    /// line_seg 가 있으면 compose 가 line_seg 수만큼 줄을 만들므로 유닛 수는 보존된다.
    fn visible_text_para(n_lines: usize, vpos_start: i32) -> Paragraph {
        Paragraph {
            text: "가나다".to_string(),
            ..text_para(n_lines, vpos_start)
        }
    }

    /// [Task #1488] 비가시(빈 텍스트) 오버레이 스페이서 문단 — line_seg 만 갖고 가시
    /// 텍스트는 없다. `text_para` 가 (#stabilize-rowbreak 이후) 가시 "x" 를 갖게 되어,
    /// 빈-오버레이 게이트 검증용으로 빈 텍스트 문단을 별도 헬퍼로 분리한다.
    fn empty_overlay_para(n_lines: usize, vpos_start: i32) -> Paragraph {
        Paragraph {
            text: String::new(),
            char_count: 0,
            ..text_para(n_lines, vpos_start)
        }
    }

    fn cell(row: u16, col: u16, paragraphs: Vec<Paragraph>) -> Cell {
        Cell {
            row,
            col,
            row_span: 1,
            col_span: 1,
            width: 10000,
            paragraphs,
            ..Default::default()
        }
    }

    fn table(cells: Vec<Cell>) -> Table {
        let row_count = cells.iter().map(|c| c.row + 1).max().unwrap_or(1);
        let col_count = cells.iter().map(|c| c.col + 1).max().unwrap_or(1);
        Table {
            row_count,
            col_count,
            cells,
            ..Default::default()
        }
    }

    fn rowbreak_table(cells: Vec<Cell>) -> Table {
        Table {
            page_break: crate::model::table::TablePageBreak::RowBreak,
            ..table(cells)
        }
    }

    fn non_inline_picture_para(vpos_start: i32) -> Paragraph {
        let common = CommonObjAttr {
            width: 10_000,
            height: 8_000,
            treat_as_char: false,
            text_wrap: TextWrap::TopAndBottom,
            vert_rel_to: VertRelTo::Para,
            vertical_offset: 1_000,
            flow_with_text: true,
            ..Default::default()
        };
        Paragraph {
            text: "그림".to_string(),
            char_count: 2,
            line_segs: vec![LineSeg {
                vertical_pos: vpos_start,
                line_height: 1200,
                line_spacing: 0,
                ..Default::default()
            }],
            controls: vec![Control::Picture(Box::new(Picture {
                common,
                ..Default::default()
            }))],
            ..Default::default()
        }
    }

    fn empty_anchor_non_inline_picture_para(vpos_start: i32) -> Paragraph {
        let mut para = non_inline_picture_para(vpos_start);
        para.text.clear();
        para.char_count = 0;
        para
    }

    #[test]
    fn stored_cell_picture_anchor_requires_adjacent_flow() {
        let mut picture = empty_anchor_non_inline_picture_para(9_800);
        let Control::Picture(pic) = &mut picture.controls[0] else {
            unreachable!();
        };
        pic.common.height = 15_070;
        pic.common.vertical_offset = 958;
        pic.common.allow_overlap = false;
        let mut paragraphs = vec![
            visible_text_para(1, 7_900),
            picture,
            empty_overlay_para(1, 25_328),
        ];
        assert!(has_saved_cell_picture_flow_anchor(&paragraphs, 1));
        assert!(!has_saved_cell_picture_flow_anchor(&paragraphs[1..], 0));

        paragraphs[2].line_segs[0].vertical_pos = 1_200;
        assert!(!has_saved_cell_picture_flow_anchor(&paragraphs, 1));
    }

    #[test]
    fn test_topandbottom_flow_height_includes_margins() {
        // TopAndBottom + Para + flow_with_text 그림은 실제 렌더 y가
        // vertical_offset + margin.top부터 시작하므로, 예약 높이도
        // vertical_offset + margin.top + height + margin.bottom이어야 한다.
        let eng = LayoutEngine::new(96.0);
        let mut para = non_inline_picture_para(0);
        let Control::Picture(pic) = &mut para.controls[0] else {
            panic!("그림 컨트롤 아님");
        };
        pic.common.vertical_offset = 720;
        pic.common.height = 7200;
        pic.common.margin.top = 720;
        pic.common.margin.bottom = 1440;

        let h = eng.paragraph_cell_non_inline_controls_flow_height(&para.controls);
        assert!(
            (h - 134.4).abs() < 0.01,
            "TopAndBottom flow height에 margin이 포함되어야 함: {h}"
        );
    }

    fn composed_text(text: &str) -> ComposedParagraph {
        ComposedParagraph {
            fit_saved_cell_continuation: false,
            lines: vec![ComposedLine {
                runs: vec![ComposedTextRun {
                    text: text.to_string(),
                    ..Default::default()
                }],
                line_height: 1000,
                baseline_distance: 850,
                segment_width: 1000,
                column_start: 0,
                line_spacing: 0,
                has_line_break: false,
                char_start: 0,
            }],
            para_style_id: 0,
            inline_controls: Vec::new(),
            numbering_text: None,
            tac_controls: Vec::new(),
            footnote_positions: Vec::new(),
            tab_extended: Vec::new(),
        }
    }

    #[test]
    fn test_shrink_cell_padding_preserves_explicit_cell_margin() {
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let composed = vec![composed_text("12345678901234567890")];
        let paragraphs = vec![Paragraph::default()];

        let shrunk = eng.shrink_cell_padding_for_overflow(
            20.0,
            20.0,
            30.0,
            &composed,
            &paragraphs,
            &styles,
            false,
        );
        assert!(
            shrunk.0 < 20.0 || shrunk.1 < 20.0,
            "일반 셀의 기존 오버플로우 방어는 유지되어야 함: {shrunk:?}"
        );

        let preserved = eng.shrink_cell_padding_for_overflow(
            20.0,
            20.0,
            30.0,
            &composed,
            &paragraphs,
            &styles,
            true,
        );
        assert_eq!(
            preserved,
            (20.0, 20.0),
            "안 여백 지정 셀은 한컴처럼 입력한 좌우 여백을 렌더링에서도 보존해야 함"
        );
    }

    #[test]
    fn test_advance_row_cut_basic_split() {
        // 1행 1셀, 6줄(각 16px). avail=50 → 3줄(48px) 소비, 4번째(64px)는 초과.
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let t = table(vec![cell(0, 0, vec![text_para(6, 0)])]);
        let r = eng.advance_row_cut(&t, 0, &[], 50.0, &styles);
        assert_eq!(r.end_cut, vec![3]);
        assert!(!r.fully_consumed);
        assert!(!r.hit_hard_break);
        assert!((r.consumed_height - 48.0).abs() < 0.5);
    }

    #[test]
    fn test_advance_row_cut_fully_consumed() {
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let t = table(vec![cell(0, 0, vec![text_para(6, 0)])]);
        let r = eng.advance_row_cut(&t, 0, &[], 500.0, &styles);
        assert_eq!(r.end_cut, vec![6]);
        assert!(r.fully_consumed);
    }

    #[test]
    fn test_advance_row_cut_force_progress() {
        // avail 이 한 줄(16px)보다 작아도 시작 유닛 1개는 강제 소비 — 무한 루프 방지.
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let t = table(vec![cell(0, 0, vec![text_para(6, 0)])]);
        let r = eng.advance_row_cut(&t, 0, &[], 5.0, &styles);
        assert_eq!(r.end_cut, vec![1]);
        assert!(!r.fully_consumed);
    }

    #[test]
    fn test_advance_row_cut_rowbreak_grace_denied_in_continuous_visible_run() {
        // [Task #1718 v2] over-fill grace 는 오버플로 꼬리줄과 첫 spacer 사이가
        // "끊김 없는 가시 텍스트 줄의 연속(run)" 이면 거부한다 — 거대 RowBreak 셀 본문
        // 한복판(spacer 는 저 멀리)에서 grace 가 걸려 페이지당 +1~5줄 과충전 →
        // under-pagination(승강기 별표27: 40 vs 한글 48) 을 막는다.
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let t = rowbreak_table(vec![cell(
            0,
            0,
            vec![
                visible_text_para(6, 0),     // 가시 6유닛 (vpos 0,1200,..6000)
                empty_overlay_para(1, 7200), // spacer 는 가시 run 뒤에 위치
            ],
        )]);
        // avail=52px: 3줄(48px) 소비, 4번째(64px)는 +12px 초과(<120 tolerance).
        // 첫 spacer 전까지 units[4..6]=[가시,가시] 연속 run → grace 거부 → end_cut=[3].
        let r = eng.advance_row_cut(&t, 0, &[], 52.0, &styles);
        assert_eq!(
            r.end_cut,
            vec![3],
            "연속 가시 run 한복판에서는 over-fill grace 미적용"
        );
        assert!(
            r.consumed_height <= 52.5,
            "본문 초과 채움 금지: {}",
            r.consumed_height
        );
    }

    #[test]
    fn test_advance_row_cut_rowbreak_grace_kept_for_true_tail_before_spacers() {
        // [Task #1718] 오버플로 가시라인 바로 뒤가 spacer 면(진짜 꼬리줄) grace 유지 —
        // caption/꼬리줄 보존(byeolpyo1/4 over-pagination 방지 케이스 무회귀).
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let t = rowbreak_table(vec![cell(
            0,
            0,
            vec![
                visible_text_para(4, 0),
                empty_overlay_para(1, 4800), // 바로 뒤 spacer → 진짜 꼬리줄
                empty_overlay_para(1, 6000),
            ],
        )]);
        let r = eng.advance_row_cut(&t, 0, &[], 52.0, &styles);
        assert!(
            r.end_cut[0] >= 4,
            "진짜 tail-before-spacer 는 grace 로 수용: {:?}",
            r.end_cut
        );
    }

    #[test]
    fn test_advance_row_cut_rowbreak_grace_denied_before_spacer_then_visible_text() {
        // 빈 줄 spacer 뒤에 다시 일반 가시 본문이 이어지면 구조적 꼬리줄이 아니라
        // 문단 사이 여백이므로 페이지 예산을 넘겨 끌어올리지 않는다.
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let t = rowbreak_table(vec![cell(
            0,
            0,
            vec![
                visible_text_para(4, 0),
                empty_overlay_para(1, 4800),
                visible_text_para(2, 6000),
            ],
        )]);
        let r = eng.advance_row_cut(&t, 0, &[], 52.0, &styles);
        assert_eq!(
            r.end_cut,
            vec![3],
            "spacer 뒤 본문이 계속되면 tail-before-spacer grace 미적용"
        );
    }

    #[test]
    fn test_cell_cut_non_inline_controls_do_not_repeat_after_para_cut() {
        // 셀 안 non-inline 그림은 해당 문단의 유닛이 현재 컷에 들어올 때만 렌더
        // 후보다. 문단을 지난 뒤의 continuation 에서 되살리면 이전 쪽 그림이
        // 모든 페이지에 반복된다.
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let t = rowbreak_table(vec![cell(
            0,
            0,
            vec![non_inline_picture_para(0), visible_text_para(1, 1200)],
        )]);
        let cell_ref = &t.cells[0];
        let units = eng.cell_units(cell_ref, &t, &styles);
        let picture_unit = units
            .iter()
            .position(|unit| {
                unit.para_idx == 0
                    && unit.vis_start == unit.vis_end
                    && !unit.empty_spacer
                    && unit.nested_row.is_none()
                    && !unit.mixed_nested_fragment
            })
            .expect("그림 전용 유닛 존재");
        let after_picture_units = units
            .iter()
            .position(|unit| unit.para_idx == 1)
            .expect("두 번째 문단 유닛 존재");

        assert!(
            !eng.cell_cut_contains_non_inline_control_units(cell_ref, &t, &styles, 0, 1, 0),
            "그림 문단의 일반 텍스트 줄만 포함된 컷에서는 렌더하지 않음"
        );
        assert!(
            eng.cell_cut_contains_non_inline_control_units(
                cell_ref,
                &t,
                &styles,
                picture_unit,
                picture_unit + 1,
                0
            ),
            "그림 전용 유닛이 포함된 컷에서만 렌더 후보"
        );
        assert!(
            !eng.cell_cut_contains_non_inline_control_units(
                cell_ref,
                &t,
                &styles,
                after_picture_units,
                after_picture_units + 1,
                0
            ),
            "그림 문단을 지난 컷에서는 후속 페이지에 반복 렌더하지 않음"
        );
    }

    #[test]
    fn test_advance_row_cut_non_inline_flow_unit_is_atomic() {
        // TopAndBottom non-inline 그림의 흐름 높이를 줄 높이 조각으로 쪼개면
        // 한 그림이 여러 continuation 컷에 반복 렌더된다. 객체 흐름 유닛은
        // 현재 쪽에 온전히 들어가지 않으면 다음 쪽에서 통째로 시작해야 한다.
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let t = rowbreak_table(vec![cell(
            0,
            0,
            vec![non_inline_picture_para(0), visible_text_para(1, 1200)],
        )]);

        let r = eng.advance_row_cut(&t, 0, &[], 40.0, &styles);
        assert_eq!(r.end_cut, vec![1], "그림 앞 텍스트 줄까지만 들어감");
        assert!(!r.fully_consumed);

        let r2 = eng.advance_row_cut(&t, 0, &r.end_cut, 1_000.0, &styles);
        assert!(
            r2.end_cut[0] > r.end_cut[0],
            "다음 컷에서 그림 흐름 유닛이 전진함"
        );
    }

    #[test]
    fn test_advance_row_cut_non_inline_flow_unit_not_orphaned_before_spacer() {
        // RowBreak 거대 셀에서 TopAndBottom 그림 flow 유닛만 쪽 하단에 들어가고,
        // 바로 뒤 spacer 가 다음 쪽으로 밀리면 기준 렌더러보다 그림이 한 쪽 앞선다.
        // 그림 유닛+뒤 spacer 묶음이 함께 들어가지 못하면 그림 유닛부터 다음 조각으로 넘긴다.
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let t = rowbreak_table(vec![cell(
            0,
            0,
            vec![
                visible_text_para(1, 0),
                non_inline_picture_para(1200),
                empty_overlay_para(1, 2400),
                visible_text_para(1, 3600),
            ],
        )]);
        let units = eng.cell_units(&t.cells[0], &t, &styles);
        let picture_unit = units
            .iter()
            .position(|unit| {
                unit.vis_start == unit.vis_end
                    && !unit.empty_spacer
                    && unit.nested_row.is_none()
                    && !unit.mixed_nested_fragment
            })
            .expect("그림 flow 유닛 존재");
        let spacer_unit = picture_unit + 1;
        assert!(units[spacer_unit].empty_spacer, "그림 뒤 spacer 존재");

        let before_picture: f64 = units[..picture_unit].iter().map(|unit| unit.height).sum();
        let picture_height = units[picture_unit].height;
        let spacer_height = units[spacer_unit].height;
        let avail = before_picture + picture_height + spacer_height * 0.5;

        let r = eng.advance_row_cut(&t, 0, &[], avail, &styles);
        assert_eq!(
            r.end_cut,
            vec![picture_unit],
            "그림만 들어가고 뒤 spacer 가 빠지는 컷은 만들지 않음"
        );

        let b = eng.advance_row_block_cut(&t, 0, 1, &[], avail, &styles);
        assert_eq!(
            b.end_cut, r.end_cut,
            "행블록 컷도 같은 orphan 방지 조건을 적용"
        );

        let r2 = eng.advance_row_cut(&t, 0, &r.end_cut, 1_000.0, &styles);
        assert!(
            r2.end_cut[0] > spacer_unit,
            "다음 조각에서는 그림과 spacer 를 함께 전진"
        );
    }

    #[test]
    fn test_empty_anchor_topandbottom_flow_delayed_before_hard_break() {
        // 빈 anchor 문단의 TopAndBottom 그림은 저장 vpos hard break 직전까지 지연될 수 있다.
        // 이렇게 해야 그림은 다음 쪽 상단으로 넘기면서도 anchor 뒤 일반 텍스트는 이전 쪽에
        // 계속 채울 수 있다.
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let t = rowbreak_table(vec![cell(
            0,
            0,
            vec![
                visible_text_para(1, 0),
                empty_anchor_non_inline_picture_para(1200),
                empty_overlay_para(1, 2400),
                visible_text_para(2, 3600),
                visible_text_para(1, 1000),
            ],
        )]);
        let units = eng.cell_units(&t.cells[0], &t, &styles);
        let picture_unit = units
            .iter()
            .position(|unit| {
                unit.vis_start == unit.vis_end
                    && !unit.empty_spacer
                    && unit.nested_row.is_none()
                    && !unit.mixed_nested_fragment
            })
            .expect("지연된 그림 flow 유닛 존재");
        let hard_break_unit = units
            .iter()
            .position(|unit| unit.hard_break_before && unit.vis_start < unit.vis_end)
            .expect("저장 vpos hard break 유닛 존재");

        assert_eq!(
            picture_unit + 1,
            hard_break_unit,
            "빈 anchor 그림 flow 유닛은 다음 가시 hard break 직전에 배치"
        );
        assert!(
            units[..picture_unit]
                .iter()
                .any(|unit| unit.para_idx == 3 && unit.vis_start < unit.vis_end),
            "그림 anchor 뒤 일반 텍스트는 그림보다 앞서 흐를 수 있어야 함"
        );
    }

    #[test]
    fn test_advance_row_cut_vpos_reset_hard_break() {
        // 가시 텍스트 문단0(3줄 vpos 0..2400) + 가시 문단1(2줄 vpos 1000..) — 문단1
        // 시작 vpos 가 문단0 끝(3600)보다 작아 vpos 리셋 → 문단1 앞에서 강제 분할.
        // [Task #1488] 가시 문단 사이 리셋은 하드 브레이크로 보존(Task #993 의도).
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let t = table(vec![cell(
            0,
            0,
            vec![visible_text_para(3, 0), visible_text_para(2, 1000)],
        )]);
        // avail 충분해도 리셋에서 정지.
        let r = eng.advance_row_cut(&t, 0, &[], 1000.0, &styles);
        assert_eq!(r.end_cut, vec![3]);
        assert!(r.hit_hard_break);
        assert!(!r.fully_consumed);
        // 다음 프래그먼트: 리셋 지점부터 재개 — 시작 유닛은 리셋이어도 소비.
        let r2 = eng.advance_row_cut(&t, 0, &r.end_cut, 1000.0, &styles);
        assert_eq!(r2.end_cut, vec![5]);
        assert!(r2.fully_consumed);
    }

    #[test]
    fn saved_paragraph_start_waits_for_its_full_pitch_in_a_continued_table() {
        let engine = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let earlier_page = visible_text_para(8, 0);
        let mut continuation = visible_text_para(4, 0);
        continuation.line_segs[3].vertical_pos = 9_000;
        let mut next_heading = visible_text_para(1, 0);
        next_heading.line_segs[0].line_spacing = 600;
        let after_heading = visible_text_para(1, 1_800);
        let mut table = rowbreak_table(vec![cell(
            0,
            0,
            vec![earlier_page, continuation, next_heading, after_heading],
        )]);
        table.common.text_wrap = TextWrap::TopAndBottom;
        table.common.vert_rel_to = VertRelTo::Para;

        // The 152px box fits. The stored pitch extends to 160px.
        let cut = engine.advance_row_cut(&table, 0, &[8], 156.0, &styles);
        assert_eq!(cut.end_cut, vec![12]);
        assert!(cut.hit_hard_break);
        let next_cut = engine.advance_row_cut(&table, 0, &cut.end_cut, 156.0, &styles);
        assert_eq!(next_cut.end_cut, vec![14]);

        let full_pitch = engine.advance_row_cut(&table, 0, &[8], 160.0, &styles);
        assert_eq!(full_pitch.end_cut, vec![14]);
    }

    #[test]
    fn positive_cell_origin_restarts_at_the_saved_first_frame_boundary() {
        let styles = ResolvedStyleSet::default();
        let mut table = rowbreak_table(vec![cell(
            0,
            0,
            vec![
                visible_text_para(1, 1000),
                visible_text_para(1, 2200),
                visible_text_para(1, 1000),
                visible_text_para(1, 2200),
            ],
        )]);
        table.common = CommonObjAttr {
            height: 3400,
            text_wrap: TextWrap::TopAndBottom,
            vert_rel_to: VertRelTo::Para,
            ..Default::default()
        };

        let engine = LayoutEngine::new(96.0);
        let saved = engine.advance_row_cut(&table, 0, &[], 100.0, &styles);
        assert_eq!(saved.end_cut, vec![2]);
        assert!(saved.hit_hard_break);

        table.common.height += 100;
        let engine = LayoutEngine::new(96.0);
        let mismatched = engine.advance_row_cut(&table, 0, &[], 100.0, &styles);
        assert_eq!(mismatched.end_cut, vec![4]);
        assert!(!mismatched.hit_hard_break);
    }

    #[test]
    fn test_block_cut_row_offsets_absorbs_sliver_before_stored_hard_break() {
        // [#1921] 예산 정지 지점 직후 48px 이내에 저장 hard-break(vpos 리셋)가 있으면
        // 그 지점까지 흡수한다. 흡수하지 않으면 다음 fragment 가 극소 잔여(여기서는
        // 16px 유닛 1개)만 담은 sliver 페이지가 된다 (59043 pi=160: 946px→22px 교대).
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        // 문단0: 3줄(vpos 0..2400) = 유닛 3개(각 16px). 문단1: vpos 1000 리셋
        // → 유닛 3 앞 hard break.
        let t = rowbreak_table(vec![cell(
            0,
            0,
            vec![visible_text_para(3, 0), visible_text_para(2, 1000)],
        )]);
        // 예산 40px: 유닛 0..2(32px)까지 들어가고 유닛 2(16px)에서 예산 정지 —
        // 잔여(유닛 2, 16px) 직후가 hard break 이므로 48px 한도 내 흡수.
        let r = eng.advance_row_block_cut_with_row_offsets(&t, 0, 1, &[], 40.0, &[0.0], &styles);
        assert_eq!(
            r.end_cut,
            vec![3],
            "예산 정지 직후 hard-break 까지 흡수 (sliver 방지)"
        );
        assert!(r.hit_hard_break);
        assert!(!r.fully_consumed);
        assert!(
            r.consumed_height <= 40.0 + 48.0,
            "흡수 오버플로는 48px 한도 내: {}",
            r.consumed_height
        );
        // 다음 fragment: hard-break 유닛부터 잔여 전부 — sliver 없음.
        let r2 = eng.advance_row_block_cut_with_row_offsets(
            &t,
            0,
            1,
            &r.end_cut,
            1000.0,
            &[0.0],
            &styles,
        );
        assert!(r2.fully_consumed);
    }

    #[test]
    fn test_block_cut_row_offsets_no_absorb_beyond_tolerance() {
        // [#1921] hard-break 까지 잔여가 48px 를 넘으면 흡수하지 않는다 — 정상 예산
        // 분할 유지 (86712 공식PDF 핀 계열의 비정상 경계 강제 방지).
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        // 문단0: 8줄(128px). 예산 40px → 유닛 2에서 정지. hard break 는 유닛 8 앞
        // → 잔여 6유닛(96px) > 48px 한도 → 흡수 없음.
        let t = rowbreak_table(vec![cell(
            0,
            0,
            vec![visible_text_para(8, 0), visible_text_para(2, 1000)],
        )]);
        let r = eng.advance_row_block_cut_with_row_offsets(&t, 0, 1, &[], 40.0, &[0.0], &styles);
        assert_eq!(r.end_cut, vec![2], "한도 초과 시 예산 경계 유지");
        assert!(!r.hit_hard_break);
    }

    #[test]
    fn test_advance_row_cut_hwpx_midpage_vpos_reset_is_absorbed() {
        // HWPX 저장 LINE_SEG vpos 리셋이어도 페이지 절반 이상이 남은 중간 리셋이면
        // 로컬 좌표 재시작으로 보고 같은 쪽에 이어 담는다.
        let eng = LayoutEngine::new(96.0);
        eng.set_hwpx_source(true);
        let styles = ResolvedStyleSet::default();
        let t = rowbreak_table(vec![cell(
            0,
            0,
            vec![visible_text_para(4, 0), visible_text_para(2, 0)],
        )]);
        let r = eng.advance_row_cut(&t, 0, &[], 200.0, &styles);
        assert_eq!(
            r.end_cut,
            vec![6],
            "중간 vpos 리셋은 페이지 경계로 보존하지 않음"
        );
        assert!(r.fully_consumed);
    }

    #[test]
    fn test_advance_row_cut_hwpx_bottom_vpos_reset_is_preserved() {
        // 같은 HWPX 저장 리셋이라도 이미 페이지 하단 근처까지 채운 경우에는
        // 한컴 저장 쪽 경계로 보존한다.
        let eng = LayoutEngine::new(96.0);
        eng.set_hwpx_source(true);
        let styles = ResolvedStyleSet::default();
        let t = rowbreak_table(vec![cell(
            0,
            0,
            vec![visible_text_para(4, 0), visible_text_para(2, 0)],
        )]);
        let r = eng.advance_row_cut(&t, 0, &[], 80.0, &styles);
        assert_eq!(r.end_cut, vec![4], "하단 vpos 리셋은 저장 쪽 경계로 보존");
        assert!(!r.fully_consumed);
    }

    #[test]
    fn test_advance_row_cut_empty_overlay_reset_no_hard_break() {
        // [Task #1488] 비가시(빈 텍스트) 오버레이 스페이서 문단이 만든 vpos 리셋은
        // 하드 브레이크가 아니다 — 셀 본문 위에 겹친 빈 문단들이 리셋마다 여분 빈
        // 페이지를 양산하던 회귀(rowbreak-problem-pages.hwpx sec1 pi=28)를 방지한다.
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let t = table(vec![cell(
            0,
            0,
            vec![empty_overlay_para(3, 0), empty_overlay_para(2, 1000)],
        )]);
        let r = eng.advance_row_cut(&t, 0, &[], 1000.0, &styles);
        assert!(
            !r.hit_hard_break,
            "빈 오버레이 문단 리셋은 강제 분할하지 않음"
        );
        assert_eq!(r.end_cut, vec![5]);
        assert!(r.fully_consumed);
    }

    #[test]
    fn test_advance_row_cut_rowbreak_rewinds_internal_hard_break_orphan() {
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        // [Task #1488] 가시 텍스트 문단으로 구성 — 가시 문단 사이 리셋은 하드 브레이크
        // 보존(Task #993 의도)이라 rewind-orphan 로직이 그대로 검증된다.
        let internal_reset = Paragraph {
            text: "가나다".to_string(),
            line_segs: vec![
                LineSeg {
                    text_start: 0,
                    vertical_pos: 0,
                    line_height: 1200,
                    line_spacing: 0,
                    ..Default::default()
                },
                LineSeg {
                    text_start: 4,
                    vertical_pos: 0,
                    line_height: 1200,
                    line_spacing: 0,
                    ..Default::default()
                },
            ],
            ..Default::default()
        };
        let t = rowbreak_table(vec![
            rscell(0, 0, 2, vec![visible_text_para(1, 0)]),
            cell(
                1,
                1,
                vec![
                    visible_text_para(1, 0),
                    visible_text_para(1, 1200),
                    internal_reset,
                ],
            ),
        ]);

        let r = eng.advance_row_cut(&t, 1, &[], 1000.0, &styles);

        assert_eq!(r.end_cut, vec![2]);
        assert!(r.hit_hard_break);
        assert!(!r.fully_consumed);
    }

    #[test]
    fn test_block_cut_keeps_a_fitting_line_before_the_saved_page_break() {
        let engine = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let mut divided_paragraph = visible_text_para(2, 3600);
        divided_paragraph.line_segs[1].vertical_pos = 0;
        let table = rowbreak_table(vec![cell(
            0,
            0,
            vec![visible_text_para(3, 0), divided_paragraph],
        )]);

        let first = engine.advance_row_block_cut(&table, 0, 1, &[], 66.0, &styles);
        assert_eq!(first.end_cut, vec![4]);
        assert!(first.hit_hard_break);
        let second = engine.advance_row_block_cut(&table, 0, 1, &first.end_cut, 66.0, &styles);
        assert_eq!(second.end_cut, vec![5]);
        assert!(second.fully_consumed);
    }

    #[test]
    fn test_advance_row_cut_multi_cell() {
        // 1행 2셀: 셀0=3줄, 셀1=6줄. avail 충분 → 각 셀 전부 소비,
        // consumed_height = 두 셀 표시 높이의 최댓값(셀1, 96px).
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let t = table(vec![
            cell(0, 0, vec![text_para(3, 0)]),
            cell(0, 1, vec![text_para(6, 0)]),
        ]);
        let r = eng.advance_row_cut(&t, 0, &[], 500.0, &styles);
        assert_eq!(r.end_cut, vec![3, 6]);
        assert!(r.fully_consumed);
        assert!((r.consumed_height - 96.0).abs() < 0.5);
    }

    fn rscell(row: u16, col: u16, row_span: u16, paragraphs: Vec<Paragraph>) -> Cell {
        Cell {
            row,
            col,
            row_span,
            col_span: 1,
            width: 10000,
            paragraphs,
            ..Default::default()
        }
    }

    /// [Task #1025] 단일 비-rowspan 행에서 advance_row_block_cut == advance_row_cut (회귀 0).
    #[test]
    fn test_block_cut_single_row_parity() {
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let t = table(vec![
            cell(0, 0, vec![text_para(3, 0)]),
            cell(0, 1, vec![text_para(6, 0)]),
        ]);
        for avail in [50.0, 96.0, 500.0, 5.0] {
            let a = eng.advance_row_cut(&t, 0, &[], avail, &styles);
            let b = eng.advance_row_block_cut(&t, 0, 1, &[], avail, &styles);
            assert_eq!(a.end_cut, b.end_cut, "avail={avail}");
            assert_eq!(a.fully_consumed, b.fully_consumed, "avail={avail}");
            assert_eq!(a.hit_hard_break, b.hit_hard_break, "avail={avail}");
            assert!(
                (a.consumed_height - b.consumed_height).abs() < 0.5,
                "avail={avail}"
            );
        }
    }

    /// [Task #1025] rowspan 블록(rows 0-1)에서 거대 row_span==1 셀이 줄 단위로 분할.
    /// cell[label] r=0 rs=2(2줄), cell[a] r=0(2줄), cell[big] r=1(10줄).
    /// avail=80px(=5줄): 첫 조각은 라벨2 + a2 + big5 까지, big 잔여 5줄은 다음 조각.
    #[test]
    fn test_block_cut_rowspan_giant_split() {
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let t = table(vec![
            rscell(0, 0, 2, vec![text_para(2, 0)]), // 라벨 (rows 0-1 걸침)
            cell(0, 1, vec![text_para(2, 0)]),      // row 0 일반 셀
            cell(1, 1, vec![text_para(10, 0)]),     // row 1 거대 셀 (10줄=160px)
        ]);
        // 셀 순서 (row,col): [ (0,0)라벨, (0,1)a, (1,1)big ]
        let first = eng.advance_row_block_cut(&t, 0, 2, &[], 80.0, &styles);
        // 라벨 2줄 전량, a 2줄 전량, big 5줄(80px) 까지.
        assert_eq!(first.end_cut, vec![2, 2, 5], "first: {:?}", first.end_cut);
        assert!(!first.fully_consumed);
        // 연속 조각: 라벨/a 는 이미 전량(공란), big 잔여 5줄.
        let cont = eng.advance_row_block_cut(&t, 0, 2, &first.end_cut, 500.0, &styles);
        assert_eq!(cont.end_cut, vec![2, 2, 10], "cont: {:?}", cont.end_cut);
        assert!(cont.fully_consumed);
    }

    /// [Issue #2214 Stage 3] 실제 deferred insert 호출부가 edited cell만 제거하는지
    /// 고정한다. #2214 fixture의 owner table-wide nested-text flag는 입력 전후 불변이므로
    /// flag와 same-table sibling identity를 함께 보존해야 한다.
    #[test]
    fn issue2214_deferred_insert_uses_scoped_cache_eviction() {
        use crate::document_core::DocumentCore;

        fn owner_table(core: &DocumentCore) -> &Table {
            match &core.document.sections[0].paragraphs[0].controls[2] {
                Control::Table(table) => table.as_ref(),
                other => panic!("#2214 owner control is not a table: {other:?}"),
            }
        }

        fn uncached_table_flag(table: &Table) -> bool {
            table.cells.iter().any(|cell| {
                cell.paragraphs.iter().any(|para| {
                    !para.text.trim().is_empty()
                        && para
                            .controls
                            .iter()
                            .any(|control| matches!(control, Control::Table(_)))
                })
            })
        }

        let mut failures = Vec::new();
        for (format_label, relative) in [
            ("hwp", "samples/issue1949_giant_cell_nested_tables_perf.hwp"),
            (
                "hwpx",
                "samples/issue1949_giant_cell_nested_tables_perf.hwpx",
            ),
        ] {
            for (phase, preinsert_count) in [("stable", 0), ("flow-boundary", 43)] {
                let label = format!("{format_label}-{phase}");
                let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(relative);
                let bytes = std::fs::read(path).expect("read #2214 fixture");
                let mut core = DocumentCore::from_bytes(&bytes).expect("load #2214 fixture");
                assert_eq!(core.page_count(), 115, "{label}: initial page count");
                for inserted in 0..preinsert_count {
                    core.insert_text_in_cell_native_deferred_pagination(
                        0,
                        0,
                        2,
                        2,
                        5,
                        130 + inserted,
                        "1",
                    )
                    .expect("prepare flow boundary");
                }

                let (
                    table_key,
                    target_key,
                    sibling_key,
                    target_before,
                    sibling_before,
                    target_shape_before,
                    owner_flag_before,
                ) = {
                    let table = owner_table(&core);
                    let target = &table.cells[2];
                    let sibling = &table.cells[1];
                    let target_before = core.layout_engine.cell_units(target, table, &core.styles);
                    let sibling_before =
                        core.layout_engine.cell_units(sibling, table, &core.styles);
                    let target_para = &target.paragraphs[5];
                    (
                        table as *const Table as usize,
                        target as *const Cell as usize,
                        sibling as *const Cell as usize,
                        target_before,
                        sibling_before,
                        (
                            !target_para.text.trim().is_empty(),
                            target_para
                                .controls
                                .iter()
                                .any(|control| matches!(control, Control::Table(_))),
                        ),
                        uncached_table_flag(table),
                    )
                };
                assert!(
                    core.layout_engine
                        .table_nested_text_flag_cache
                        .borrow()
                        .contains_key(&table_key),
                    "{label}: owner flag must be warmed by cell units"
                );
                core.layout_engine.table_nested_text_flag_scan_count.set(0);

                core.insert_text_in_cell_native_deferred_pagination(
                    0,
                    0,
                    2,
                    2,
                    5,
                    130 + preinsert_count,
                    "1",
                )
                .expect("deferred one-char insert");
                assert_eq!(core.page_count(), 115, "{label}: deferred page count");

                let table = owner_table(&core);
                let target = &table.cells[2];
                let sibling = &table.cells[1];
                assert_eq!(
                    table as *const Table as usize, table_key,
                    "{label}: owner table pointer stability"
                );
                assert_eq!(
                    target as *const Cell as usize, target_key,
                    "{label}: target cell pointer stability"
                );
                assert_eq!(
                    sibling as *const Cell as usize, sibling_key,
                    "{label}: sibling cell pointer stability"
                );
                let target_para = &target.paragraphs[5];
                let target_shape_after = (
                    !target_para.text.trim().is_empty(),
                    target_para
                        .controls
                        .iter()
                        .any(|control| matches!(control, Control::Table(_))),
                );
                let owner_flag_after_uncached = uncached_table_flag(table);
                assert_eq!(
                    target_shape_after, target_shape_before,
                    "{label}: target visible-text/nested-table shape must be invariant"
                );
                assert_eq!(
                    owner_flag_after_uncached, owner_flag_before,
                    "{label}: owner table-wide flag must be invariant"
                );

                let membership = {
                    let cell_cache = core.layout_engine.cell_units_cache.borrow();
                    let flag_cache = core.layout_engine.table_nested_text_flag_cache.borrow();
                    (
                        cell_cache.contains_key(&target_key),
                        cell_cache.contains_key(&sibling_key),
                        flag_cache.contains_key(&table_key),
                    )
                };
                let target_after = core.layout_engine.cell_units(target, table, &core.styles);
                let sibling_after = core.layout_engine.cell_units(sibling, table, &core.styles);
                let owner_flag_after = core
                    .layout_engine
                    .table_has_visible_text_with_nested_table(table);
                let table_scan_count = core.layout_engine.table_nested_text_flag_scan_count.get();
                let target_recomputed = !std::sync::Arc::ptr_eq(&target_before, &target_after);
                let sibling_reused = std::sync::Arc::ptr_eq(&sibling_before, &sibling_after);
                let desired = membership == (false, true, true)
                    && target_recomputed
                    && sibling_reused
                    && owner_flag_after == owner_flag_before
                    && table_scan_count == 0;
                eprintln!(
                    "#2214 {label}: membership={membership:?} target_recomputed={target_recomputed} sibling_reused={sibling_reused} owner_flag={owner_flag_before}->{owner_flag_after} table_scans={table_scan_count}"
                );
                if !desired {
                    failures.push(format!(
                        "{label}: membership={membership:?} target_recomputed={target_recomputed} sibling_reused={sibling_reused} owner_flag_stable={} table_scans={table_scan_count}",
                        owner_flag_after == owner_flag_before,
                    ));
                }
            }
        }

        assert!(
            failures.is_empty(),
            "deferred insert must use scoped cache eviction:\n{}",
            failures.join("\n")
        );
    }

    /// [Issue #2214 Stage 3] 실제 deferred insert가 빈 nested-table host를 non-empty로
    /// 바꿔 owner flag가 false→true가 되는 경우, owner table의 모든 cell units를 evict하고
    /// flag를 true로 갱신하되 nested table 자체의 cache는 보존해야 한다.
    #[test]
    fn issue2214_deferred_insert_flag_change_evicts_owner_cells() {
        use crate::document_core::DocumentCore;

        fn owner_table(core: &DocumentCore) -> &Table {
            match &core.document.sections[0].paragraphs[0].controls[2] {
                Control::Table(table) => table.as_ref(),
                other => panic!("#2214 owner control is not a table: {other:?}"),
            }
        }

        fn uncached_table_flag(table: &Table) -> bool {
            table.cells.iter().any(|cell| {
                cell.paragraphs.iter().any(|para| {
                    !para.text.trim().is_empty()
                        && para
                            .controls
                            .iter()
                            .any(|control| matches!(control, Control::Table(_)))
                })
            })
        }

        let mut failures = Vec::new();
        for (label, relative) in [
            ("hwp", "samples/issue1949_giant_cell_nested_tables_perf.hwp"),
            (
                "hwpx",
                "samples/issue1949_giant_cell_nested_tables_perf.hwpx",
            ),
        ] {
            let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(relative);
            let bytes = std::fs::read(path).expect("read #2214 fixture");
            let mut core = DocumentCore::from_bytes(&bytes).expect("load #2214 fixture");
            let (host_cell, host_para, nested_control) = owner_table(&core)
                .cells
                .iter()
                .enumerate()
                .find_map(|(cell_index, cell)| {
                    cell.paragraphs
                        .iter()
                        .enumerate()
                        .find_map(|(para_index, para)| {
                            if !para.text.trim().is_empty() {
                                return None;
                            }
                            para.controls
                                .iter()
                                .enumerate()
                                .find_map(|(control_index, control)| match control {
                                    Control::Table(table) if !table.cells.is_empty() => {
                                        Some((cell_index, para_index, control_index))
                                    }
                                    _ => None,
                                })
                        })
                })
                .expect("#2214 fixture must contain an empty nested-table host");

            let (
                owner_table_key,
                owner_cell_keys,
                owner_before,
                nested_table_key,
                nested_cell_key,
                nested_before,
            ) = {
                let table = owner_table(&core);
                assert!(
                    !uncached_table_flag(table),
                    "{label}: owner flag must start false"
                );
                let nested =
                    match &table.cells[host_cell].paragraphs[host_para].controls[nested_control] {
                        Control::Table(table) => table.as_ref(),
                        other => panic!("nested control changed: {other:?}"),
                    };
                let owner_before = table
                    .cells
                    .iter()
                    .map(|cell| core.layout_engine.cell_units(cell, table, &core.styles))
                    .collect::<Vec<_>>();
                let nested_before =
                    core.layout_engine
                        .cell_units(&nested.cells[0], nested, &core.styles);
                (
                    table as *const Table as usize,
                    table
                        .cells
                        .iter()
                        .map(|cell| cell as *const Cell as usize)
                        .collect::<Vec<_>>(),
                    owner_before,
                    nested as *const Table as usize,
                    &nested.cells[0] as *const Cell as usize,
                    nested_before,
                )
            };
            assert_eq!(
                core.layout_engine
                    .table_nested_text_flag_cache
                    .borrow()
                    .get(&owner_table_key)
                    .copied(),
                Some(false),
                "{label}: cached owner flag before edit"
            );
            core.layout_engine.table_nested_text_flag_scan_count.set(0);

            core.insert_text_in_cell_native_deferred_pagination(
                0, 0, 2, host_cell, host_para, 0, "x",
            )
            .expect("deferred nested-host insert");
            assert_eq!(core.page_count(), 115, "{label}: deferred page count");

            let table = owner_table(&core);
            assert_eq!(
                table as *const Table as usize, owner_table_key,
                "{label}: owner table pointer stability"
            );
            assert!(
                uncached_table_flag(table),
                "{label}: nested-host insert must flip the uncached owner flag"
            );
            assert!(
                !table.cells[host_cell].paragraphs[host_para]
                    .text
                    .trim()
                    .is_empty(),
                "{label}: nested host text"
            );
            let nested =
                match &table.cells[host_cell].paragraphs[host_para].controls[nested_control] {
                    Control::Table(table) => table.as_ref(),
                    other => panic!("nested control changed: {other:?}"),
                };
            assert_eq!(
                nested as *const Table as usize, nested_table_key,
                "{label}: nested table pointer stability"
            );
            assert_eq!(
                &nested.cells[0] as *const Cell as usize, nested_cell_key,
                "{label}: nested cell pointer stability"
            );
            assert_eq!(
                table
                    .cells
                    .iter()
                    .map(|cell| cell as *const Cell as usize)
                    .collect::<Vec<_>>(),
                owner_cell_keys,
                "{label}: owner cell pointer stability"
            );

            let membership = {
                let cell_cache = core.layout_engine.cell_units_cache.borrow();
                let flag_cache = core.layout_engine.table_nested_text_flag_cache.borrow();
                (
                    owner_cell_keys
                        .iter()
                        .any(|key| cell_cache.contains_key(key)),
                    cell_cache.contains_key(&nested_cell_key),
                    flag_cache.get(&owner_table_key).copied(),
                    flag_cache.contains_key(&nested_table_key),
                )
            };
            let owner_after = table
                .cells
                .iter()
                .map(|cell| core.layout_engine.cell_units(cell, table, &core.styles))
                .collect::<Vec<_>>();
            let nested_after =
                core.layout_engine
                    .cell_units(&nested.cells[0], nested, &core.styles);
            let table_scan_count = core.layout_engine.table_nested_text_flag_scan_count.get();
            let owner_recomputed = owner_before
                .iter()
                .zip(&owner_after)
                .all(|(before, after)| !std::sync::Arc::ptr_eq(before, after));
            let nested_reused = std::sync::Arc::ptr_eq(&nested_before, &nested_after);
            let desired = membership == (false, true, Some(true), true)
                && owner_recomputed
                && nested_reused
                && table_scan_count == 0;
            eprintln!(
                "#2214 {label}-flag-change: membership={membership:?} owner_recomputed={owner_recomputed} nested_reused={nested_reused} table_scans={table_scan_count}"
            );
            if !desired {
                failures.push(format!(
                    "{label}: membership={membership:?} owner_recomputed={owner_recomputed} nested_reused={nested_reused} table_scans={table_scan_count}"
                ));
            }
        }

        assert!(
            failures.is_empty(),
            "deferred flag change must use owner-wide scoped eviction:\n{}",
            failures.join("\n")
        );
    }

    /// [Issue #2214 Stage 3] owner table-wide flag가 불변이면 edited cell만 evict하고
    /// cached owner flag와 sibling/unrelated cache를 보존한다.
    #[test]
    fn issue2214_scoped_eviction_retains_unrelated_cache() {
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let edited_table = table(vec![
            cell(0, 0, vec![text_para(2, 0)]),
            cell(0, 1, vec![text_para(4, 0)]),
        ]);
        let unrelated_table = table(vec![cell(0, 0, vec![text_para(3, 0)])]);

        let edited_before = eng.cell_units(&edited_table.cells[0], &edited_table, &styles);
        let sibling_before = eng.cell_units(&edited_table.cells[1], &edited_table, &styles);
        let unrelated_before = eng.cell_units(&unrelated_table.cells[0], &unrelated_table, &styles);
        let _ = eng.table_has_visible_text_with_nested_table(&edited_table);
        let _ = eng.table_has_visible_text_with_nested_table(&unrelated_table);

        assert_eq!(
            eng.cell_units_cache.borrow().len(),
            3,
            "three warmed cell entries"
        );
        assert_eq!(
            eng.table_nested_text_flag_cache.borrow().len(),
            2,
            "two warmed table-flag entries"
        );

        let edited_cell_key = &edited_table.cells[0] as *const crate::model::table::Cell as usize;
        let sibling_cell_key = &edited_table.cells[1] as *const crate::model::table::Cell as usize;
        let unrelated_cell_key =
            &unrelated_table.cells[0] as *const crate::model::table::Cell as usize;
        let owner_table_key = &edited_table as *const crate::model::table::Table as usize;
        let unrelated_table_key = &unrelated_table as *const crate::model::table::Table as usize;
        eng.invalidate_cell_units_after_text_insert(
            &edited_table.cells[0],
            &edited_table,
            false,
            false,
        );

        let cell_cache = eng.cell_units_cache.borrow();
        let flag_cache = eng.table_nested_text_flag_cache.borrow();
        let membership = (
            cell_cache.contains_key(&edited_cell_key),
            cell_cache.contains_key(&sibling_cell_key),
            cell_cache.contains_key(&unrelated_cell_key),
            flag_cache.contains_key(&owner_table_key),
            flag_cache.contains_key(&unrelated_table_key),
        );
        drop(cell_cache);
        drop(flag_cache);
        assert_eq!(
            membership,
            (false, true, true, true, true),
            "desired scoped membership: edited cell evicted; owner flag, sibling and unrelated caches retained"
        );

        let edited_after = eng.cell_units(&edited_table.cells[0], &edited_table, &styles);
        let sibling_after = eng.cell_units(&edited_table.cells[1], &edited_table, &styles);
        let unrelated_after = eng.cell_units(&unrelated_table.cells[0], &unrelated_table, &styles);
        assert!(
            !std::sync::Arc::ptr_eq(&edited_before, &edited_after),
            "edited cell units must be recomputed"
        );
        assert!(
            std::sync::Arc::ptr_eq(&sibling_before, &sibling_after),
            "same-table sibling units must be reused"
        );
        assert!(
            std::sync::Arc::ptr_eq(&unrelated_before, &unrelated_after),
            "unrelated-table units must be reused"
        );
    }

    /// [Issue #2214 Stage 3] cold false→true는 기존 owner cell cache가 없으므로
    /// owner-wide key 순회 없이 local witness로 flag=true를 기록한다.
    #[test]
    fn issue2214_cold_local_change_records_true_without_table_scan() {
        let eng = LayoutEngine::new(96.0);
        let nested_table = table(vec![cell(0, 0, vec![visible_text_para(1, 0)])]);
        let mut nested_host = text_para(1, 0);
        nested_host.text.clear();
        nested_host.char_count = 0;
        nested_host
            .controls
            .push(Control::Table(Box::new(nested_table)));
        let mut owner_table = rowbreak_table(vec![
            cell(0, 0, vec![nested_host]),
            cell(0, 1, vec![visible_text_para(2, 0)]),
        ]);
        let owner_table_key = &owner_table as *const Table as usize;

        assert!(eng.cell_units_cache.borrow().is_empty());
        assert!(eng.table_nested_text_flag_cache.borrow().is_empty());
        eng.table_nested_text_flag_scan_count.set(0);

        owner_table.cells[0].paragraphs[0].insert_text_at(0, "x");
        eng.invalidate_cell_units_after_text_insert(
            &owner_table.cells[0],
            &owner_table,
            false,
            true,
        );

        assert!(eng.cell_units_cache.borrow().is_empty());
        assert_eq!(
            eng.table_nested_text_flag_cache
                .borrow()
                .get(&owner_table_key)
                .copied(),
            Some(true)
        );
        assert!(eng.table_has_visible_text_with_nested_table(&owner_table));
        assert_eq!(eng.table_nested_text_flag_scan_count.get(), 0);
    }

    /// [Issue #2214 Stage 3] 다른 host가 이미 owner flag=true를 만든 상태에서 두 번째
    /// empty nested host가 non-empty가 되어도 table-wide 값은 불변이다. 이 branch는 edited
    /// cell만 evict하고 owner flag·다른 owner cells·unrelated cache를 보존해야 한다.
    #[test]
    fn issue2214_cached_true_local_change_evicts_edited_cell_only() {
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();

        let mut visible_host = visible_text_para(1, 0);
        visible_host
            .controls
            .push(Control::Table(Box::new(table(vec![cell(
                0,
                0,
                vec![visible_text_para(1, 0)],
            )]))));
        let mut empty_host = text_para(1, 0);
        empty_host.text.clear();
        empty_host.char_count = 0;
        empty_host
            .controls
            .push(Control::Table(Box::new(table(vec![cell(
                0,
                0,
                vec![visible_text_para(1, 0)],
            )]))));
        let mut edited_table = rowbreak_table(vec![
            cell(0, 0, vec![visible_host]),
            cell(0, 1, vec![empty_host]),
            cell(1, 0, vec![visible_text_para(2, 0)]),
            cell(1, 1, vec![visible_text_para(2, 0)]),
        ]);
        let unrelated_table = table(vec![cell(0, 0, vec![text_para(3, 0)])]);

        let owner_before = edited_table
            .cells
            .iter()
            .map(|cell| eng.cell_units(cell, &edited_table, &styles))
            .collect::<Vec<_>>();
        let unrelated_before = eng.cell_units(&unrelated_table.cells[0], &unrelated_table, &styles);
        assert!(
            eng.table_has_visible_text_with_nested_table(&edited_table),
            "first visible nested host must set owner flag=true"
        );
        let _ = eng.table_has_visible_text_with_nested_table(&unrelated_table);
        let owner_cell_keys = edited_table
            .cells
            .iter()
            .map(|cell| cell as *const crate::model::table::Cell as usize)
            .collect::<Vec<_>>();
        let unrelated_cell_key =
            &unrelated_table.cells[0] as *const crate::model::table::Cell as usize;
        let owner_table_key = &edited_table as *const crate::model::table::Table as usize;
        let unrelated_table_key = &unrelated_table as *const crate::model::table::Table as usize;
        eng.table_nested_text_flag_scan_count.set(0);

        edited_table.cells[1].paragraphs[0].insert_text_at(0, "x");
        eng.invalidate_cell_units_after_text_insert(
            &edited_table.cells[1],
            &edited_table,
            false,
            true,
        );

        let membership = {
            let cell_cache = eng.cell_units_cache.borrow();
            let flag_cache = eng.table_nested_text_flag_cache.borrow();
            (
                cell_cache.contains_key(&owner_cell_keys[1]),
                owner_cell_keys
                    .iter()
                    .enumerate()
                    .filter(|(index, _)| *index != 1)
                    .all(|(_, key)| cell_cache.contains_key(key)),
                cell_cache.contains_key(&unrelated_cell_key),
                flag_cache.get(&owner_table_key).copied(),
                flag_cache.contains_key(&unrelated_table_key),
            )
        };
        let owner_after = edited_table
            .cells
            .iter()
            .map(|cell| eng.cell_units(cell, &edited_table, &styles))
            .collect::<Vec<_>>();
        let unrelated_after = eng.cell_units(&unrelated_table.cells[0], &unrelated_table, &styles);
        let edited_recomputed = !std::sync::Arc::ptr_eq(&owner_before[1], &owner_after[1]);
        let siblings_reused = owner_before
            .iter()
            .zip(&owner_after)
            .enumerate()
            .filter(|(index, _)| *index != 1)
            .all(|(_, (before, after))| std::sync::Arc::ptr_eq(before, after));
        let unrelated_reused = std::sync::Arc::ptr_eq(&unrelated_before, &unrelated_after);
        let table_scan_count = eng.table_nested_text_flag_scan_count.get();
        assert!(
            membership == (false, true, true, Some(true), true)
                && edited_recomputed
                && siblings_reused
                && unrelated_reused
                && table_scan_count == 0,
            "cached-true local change scope: membership={membership:?} edited_recomputed={edited_recomputed} siblings_reused={siblings_reused} unrelated_reused={unrelated_reused} table_scans={table_scan_count}"
        );
    }

    /// [Issue #2214 Stage 3] owner table-wide nested-text flag가 바뀌면 같은 표의 모든
    /// cell units가 stale할 수 있다. 이때 owner-table-wide eviction은 허용하되 unrelated
    /// table cache는 보존해야 한다.
    #[test]
    fn issue2214_table_flag_change_evicts_owner_cells_only() {
        let eng = LayoutEngine::new(96.0);
        let styles = ResolvedStyleSet::default();
        let nested_table = table(vec![cell(0, 0, vec![visible_text_para(1, 0)])]);
        let mut nested_host = text_para(1, 0);
        nested_host.text.clear();
        nested_host.char_count = 0;
        nested_host
            .controls
            .push(Control::Table(Box::new(nested_table)));
        let mut edited_table = rowbreak_table(vec![
            cell(0, 0, vec![nested_host]),
            cell(0, 1, vec![visible_text_para(2, 0)]),
            cell(1, 0, vec![visible_text_para(2, 0)]),
            cell(1, 1, vec![visible_text_para(2, 0)]),
        ]);
        let unrelated_table = table(vec![cell(0, 0, vec![text_para(3, 0)])]);

        let owner_before = edited_table
            .cells
            .iter()
            .map(|cell| eng.cell_units(cell, &edited_table, &styles))
            .collect::<Vec<_>>();
        let unrelated_before = eng.cell_units(&unrelated_table.cells[0], &unrelated_table, &styles);
        assert!(
            !eng.table_has_visible_text_with_nested_table(&edited_table),
            "empty nested host must start with a false owner flag"
        );
        let _ = eng.table_has_visible_text_with_nested_table(&unrelated_table);
        eng.table_nested_text_flag_scan_count.set(0);

        edited_table.cells[0].paragraphs[0].insert_text_at(0, "x");
        assert!(
            edited_table.cells.iter().any(|cell| {
                cell.paragraphs.iter().any(|para| {
                    !para.text.trim().is_empty()
                        && para
                            .controls
                            .iter()
                            .any(|control| matches!(control, Control::Table(_)))
                })
            }),
            "edit must flip the uncached owner flag to true"
        );

        let owner_cell_keys = edited_table
            .cells
            .iter()
            .map(|cell| cell as *const crate::model::table::Cell as usize)
            .collect::<Vec<_>>();
        let unrelated_cell_key =
            &unrelated_table.cells[0] as *const crate::model::table::Cell as usize;
        let owner_table_key = &edited_table as *const crate::model::table::Table as usize;
        let unrelated_table_key = &unrelated_table as *const crate::model::table::Table as usize;
        eng.invalidate_cell_units_after_text_insert(
            &edited_table.cells[0],
            &edited_table,
            false,
            true,
        );

        let membership = {
            let cell_cache = eng.cell_units_cache.borrow();
            let flag_cache = eng.table_nested_text_flag_cache.borrow();
            (
                owner_cell_keys
                    .iter()
                    .any(|key| cell_cache.contains_key(key)),
                cell_cache.contains_key(&unrelated_cell_key),
                flag_cache.get(&owner_table_key).copied(),
                flag_cache.contains_key(&unrelated_table_key),
            )
        };
        assert_eq!(
            membership,
            (false, true, Some(true), true),
            "flag change must evict all owner cells, update owner flag, and retain unrelated caches"
        );

        let owner_after = edited_table
            .cells
            .iter()
            .map(|cell| eng.cell_units(cell, &edited_table, &styles))
            .collect::<Vec<_>>();
        let unrelated_after = eng.cell_units(&unrelated_table.cells[0], &unrelated_table, &styles);
        let table_scan_count = eng.table_nested_text_flag_scan_count.get();
        assert!(
            owner_before
                .iter()
                .zip(&owner_after)
                .all(|(before, after)| !std::sync::Arc::ptr_eq(before, after)),
            "all owner-table cell units must be recomputed after owner flag change"
        );
        assert!(
            std::sync::Arc::ptr_eq(&unrelated_before, &unrelated_after),
            "unrelated-table units must be reused"
        );
        assert!(
            eng.table_has_visible_text_with_nested_table(&edited_table),
            "owner flag must recompute to true"
        );
        assert_eq!(
            table_scan_count, 0,
            "flag update and cache rewarm must not rescan the owner table"
        );
    }
}
