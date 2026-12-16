use rhwp::document_core::DocumentCore;
use rhwp::renderer::render_tree::{RenderNode, RenderNodeType};

fn collect_nodes<'a>(node: &'a RenderNode, nodes: &mut Vec<&'a RenderNode>) {
    nodes.push(node);
    for child in &node.children {
        collect_nodes(child, nodes);
    }
}

#[test]
fn word_table_renders_complete_rows_before_the_host_text() {
    let doc = DocumentCore::from_bytes(include_bytes!("fixtures/word_table_rows.hwpx")).unwrap();
    assert_eq!(doc.page_count(), 2);
    // The source has four auto-height rows. Only three fit below the first paragraph.
    let row_height_px = 1301.0 * 96.0 / 7200.0;
    for (page, expected) in [(0, &[0, 1, 2][..]), (1, &[3][..])] {
        let tree = doc.build_page_render_tree(page).unwrap();
        let mut nodes = Vec::new();
        collect_nodes(&tree.root, &mut nodes);
        let rows: Vec<_> = nodes
            .iter()
            .filter_map(|node| match &node.node_type {
                RenderNodeType::TableCell(cell) if cell.col == 0 => Some((cell.row, node.bbox)),
                _ => None,
            })
            .collect();
        assert_eq!(
            rows.iter().map(|&(row, _)| row).collect::<Vec<_>>(),
            expected
        );
        assert!(rows
            .iter()
            .all(|&(_, rect)| (rect.height - row_height_px).abs() < 0.1));
        if page == 1 {
            let heading = nodes.iter().find(|node| {
                matches!(&node.node_type, RenderNodeType::TextRun(run) if run.text == "Text after table")
            }).unwrap();
            let last_row = rows[0].1;
            let heading_gap = heading.bbox.y - last_row.y - last_row.height;
            let spacing_before_px = 2000.0 * 96.0 / 7200.0;
            assert!((heading_gap - spacing_before_px).abs() < 0.1);
        }
    }
    let first_page = doc.extract_page_text_native(0).unwrap();
    let second_page = doc.extract_page_text_native(1).unwrap();
    assert!(!first_page.contains("Text after table"));
    assert_eq!(second_page.matches("Text after table").count(), 1);
    assert_eq!(doc.find_content_pages_for_paragraph(0, 1).unwrap(), vec![1]);
}
