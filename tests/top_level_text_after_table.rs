use rhwp::document_core::DocumentCore;

#[test]
fn paragraph_start_skips_a_page_that_only_draws_its_table() {
    let document =
        DocumentCore::from_bytes(include_bytes!("fixtures/top_level_text_after_table.hwpx"))
            .expect("load a single paragraph containing a table and trailing text");

    assert_eq!(document.page_count(), 2);
    let first_page = document.extract_page_text_native(0).unwrap();
    let second_page = document.extract_page_text_native(1).unwrap();
    assert!(first_page.contains("Cell text only"));
    assert!(!first_page.contains("Body text after table"));
    assert!(second_page.contains("Body text after table"));
    assert_eq!(document.find_pages_for_paragraph(0, 1).unwrap(), vec![0, 1]);
    assert_eq!(
        document.find_content_pages_for_paragraph(0, 1).unwrap(),
        vec![1]
    );
}
