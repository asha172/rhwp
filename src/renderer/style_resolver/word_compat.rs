//! Word-compatible body line metrics (upstream rhwp #8582).

use super::{detect_lang_category, ResolvedCharStyle, ResolvedStyleSet, LANG_COUNT};
use crate::model::document::DocInfo;
use crate::model::paragraph::Paragraph;
use crate::model::style::LineSpacingType;
use std::sync::Arc;

fn font_line_factor(face: &str, lang: usize) -> f64 {
    let face = face.trim();
    // These are distinct original faces even where the general renderer
    // substitutes HCR Batang for the glyphs of Haansoft Batang.
    if matches!(face, "한컴바탕" | "한컴돋움") {
        return 1.3;
    }
    let family = crate::renderer::font_metrics_data::find_metric(face, false, false)
        .map_or(face, |found| found.metric.name);
    let family = if lang == 0 && matches!(family, "Times New Roman" | "Arial") {
        crate::renderer::generic_fallback(family)
            .split(',')
            .next()
            .unwrap_or(family)
            .trim_matches('\'')
    } else {
        family
    };
    match family {
        "HCR Batang" | "HCR Dotum" => 1.691,
        "Malgun Gothic" => 1.3 * 2724.0 / 2048.0,
        "Times New Roman" | "Arial" => 2355.0 / 2048.0,
        "휴먼명조" | "Batang" => 1.3 * 1.148,
        _ => 1.3,
    }
}

pub(super) fn line_factors(info: &DocInfo) -> Option<Arc<Vec<[f64; LANG_COUNT]>>> {
    if !info.uses_word_line_metrics() {
        return None;
    }
    Some(Arc::new(
        info.char_shapes
            .iter()
            .map(|shape| {
                std::array::from_fn(|lang| {
                    info.font_faces
                        .get(lang)
                        .and_then(|faces| faces.get(shape.font_ids[lang] as usize))
                        .map_or(1.3, |font| font_line_factor(&font.name, lang))
                })
            })
            .collect(),
    ))
}

/// The generic style fallback aliases Korean faces for rendering. Word line
/// breaking must restore the measured source face where the metrics differ.
pub(super) fn restore_font_families(info: &DocInfo, styles: &mut [ResolvedCharStyle]) {
    for (shape, style) in info.char_shapes.iter().zip(styles) {
        for (language, family) in style.font_families.iter_mut().enumerate() {
            let source = info
                .font_faces
                .get(language)
                .and_then(|faces| faces.get(shape.font_ids[language] as usize));
            if source.is_some_and(|font| font.name.trim() == "한컴바탕") {
                *family = "Haansoft Batang".into();
            }
        }
        if let Some(primary) = style.font_families.first() {
            style.font_family.clone_from(primary);
        }
    }
}

pub(crate) fn apply_word_body_metrics(para: &mut Paragraph, styles: &ResolvedStyleSet, dpi: f64) {
    let Some(factors) = styles.word_line_factors.as_deref() else {
        return;
    };
    let para_style = styles.para_styles.get(para.para_shape_id as usize);
    let spacing_type = para_style.map_or(LineSpacingType::Percent, |style| style.line_spacing_type);
    let spacing = para_style.map_or(160.0, |style| style.line_spacing);
    let to_hwp = |px: f64| (px * 7200.0 / dpi).round() as i32;
    let line_font_size = |pos, lang: usize| {
        let id = crate::renderer::composer::find_active_char_shape(&para.char_shapes, pos) as usize;
        styles
            .char_styles
            .get(id)
            .map_or(0.0, |style| style.font_size)
            * factors.get(id).map_or(1.0, |slots| slots[lang])
    };
    let mark_size = para
        .char_count
        .checked_sub(1)
        .map_or(0.0, |pos| line_font_size(pos, 1));
    let mut chars = para.text.chars().enumerate().peekable();
    let mut lines = para.line_segs.iter_mut().peekable();
    while let Some(line) = lines.next() {
        let end = lines.peek().map(|next| next.text_start);
        let mut glyph_size = 0.0f64;
        while let Some(&(i, ch)) = chars.peek() {
            let pos = para.char_offsets.get(i).copied().unwrap_or(i as u32);
            if end.is_some_and(|end| pos >= end) {
                break;
            }
            chars.next();
            if ch.is_control() && ch != '\t' || ch == '\u{fffc}' {
                continue;
            }
            let lang = if ch == ' ' {
                1
            } else {
                detect_lang_category(ch)
            };
            glyph_size = glyph_size.max(line_font_size(pos, lang));
        }
        let final_line = end.is_none();
        let font_height = to_hwp(if final_line {
            glyph_size.max(mark_size)
        } else {
            glyph_size
        });
        if spacing_type == LineSpacingType::Fixed && spacing > 0.0 {
            line.line_height = to_hwp(spacing);
            line.line_spacing = 0;
            line.baseline_distance = (line.line_height as f64 * 0.8).round() as i32;
        } else {
            if font_height <= 0 {
                continue;
            }
            let extra = match spacing_type {
                LineSpacingType::Percent => {
                    // Hancom rounds the additional leading to a multiple of four HU.
                    let raw = font_height as f64 * (spacing - 100.0) / 100.0;
                    ((raw / 4.0).round() * 4.0) as i32
                }
                LineSpacingType::SpaceOnly => to_hwp(spacing),
                LineSpacingType::Minimum => (to_hwp(spacing) - font_height).max(0),
                LineSpacingType::Fixed => 0,
            };
            let mark_extra = if final_line && glyph_size > 0.0 && mark_size > glyph_size + 1e-6 {
                to_hwp(glyph_size * 0.25)
            } else {
                0
            };
            // Leading moves the next line. Only the font box is required to
            // fit at the bottom of the current page.
            line.line_height = font_height;
            line.line_spacing = extra.saturating_add(mark_extra);
            line.baseline_distance = (font_height as f64 * 0.75).round() as i32;
        }
        line.text_height = line.line_height;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::paragraph::LineSeg;
    use crate::model::style::{CharShape, Font};
    use crate::renderer::style_resolver::resolve_styles;

    #[test]
    fn word_layout_line_boxes_use_the_original_hangul_font() {
        let mut info = DocInfo {
            hwpx_head_tail: Some(r#"<hh:compatibleDocument targetProgram="MS_WORD"/>"#.into()),
            font_faces: vec![vec![Font {
                name: "한컴바탕".into(),
                ..Default::default()
            }]; LANG_COUNT],
            char_shapes: vec![CharShape {
                base_size: 1000,
                ..Default::default()
            }],
            ..Default::default()
        };
        let sample = Paragraph {
            text: "가".into(),
            char_count: 2,
            line_segs: vec![LineSeg {
                line_height: 1000,
                text_height: 1000,
                ..Default::default()
            }],
            ..Default::default()
        };
        let word_styles = resolve_styles(&info, 96.0);
        let mut para = sample.clone();
        apply_word_body_metrics(&mut para, &word_styles, 96.0);
        assert_eq!(word_styles.char_styles[0].font_families[0], "Haansoft Batang");
        assert_eq!(para.line_segs[0].line_height, 1300);

        for faces in &mut info.font_faces {
            faces[0].name = "함초롬바탕".into();
        }
        let mut para = sample.clone();
        apply_word_body_metrics(&mut para, &resolve_styles(&info, 96.0), 96.0);
        assert_eq!(para.line_segs[0].line_height, 1691);

        info.hwpx_head_tail = None;
        let mut para = sample;
        apply_word_body_metrics(&mut para, &resolve_styles(&info, 96.0), 96.0);
        assert_eq!(para.line_segs[0].line_height, 1000);
    }
}
