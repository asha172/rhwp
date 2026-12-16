//! RowBreak table fragments must not keep an intra-row slice when that slice
//! makes the whole fragment exceed the page.
//!
//! Regression sample: `samples/kps-ai.hwp`, page 37. Paragraph 329 is a large
//! 32x2 RowBreak table. The first fragment can fit rows 0..16, but keeping a
//! tiny slice of row 16 overflows the page and should be deferred to page 38.

use std::fs;
use std::path::Path;

fn load_doc(rel_path: &str) -> rhwp::wasm_api::HwpDocument {
    let repo_root = env!("CARGO_MANIFEST_DIR");
    let path = Path::new(repo_root).join(rel_path);
    let bytes = fs::read(&path).unwrap_or_else(|e| panic!("read {rel_path}: {e}"));
    rhwp::wasm_api::HwpDocument::from_bytes(&bytes)
        .unwrap_or_else(|e| panic!("parse {rel_path}: {e:?}"))
}

fn page_dump(rel_path: &str, page_idx: u32) -> String {
    let doc = load_doc(rel_path);
    doc.dump_page_items(Some(page_idx))
}

#[test]
fn kps_ai_page37_defers_overflowing_split_row_slice() {
    let sample = "samples/kps-ai.hwp";

    let page37 = page_dump(sample, 36);
    assert!(
        page37.contains("PartialTable   pi=329 ci=0  rows=0..16"),
        "page 37 should end at the last fully fitting row:\n{page37}"
    );
    assert!(
        !page37.contains("end_cut="),
        "page 37 must not keep an overflowing row slice:\n{page37}"
    );

    let page38 = page_dump(sample, 37);
    assert!(
        page38.contains("PartialTable   pi=329 ci=0  rows=16..32  cont=true"),
        "page 38 should continue from row 16:\n{page38}"
    );
}

#[test]
fn synam_001_page14_uses_row_budget_after_repeated_header() {
    let sample = "samples/synam-001.hwp";

    let page13 = page_dump(sample, 12);
    assert!(
        page13.contains("PartialTable   pi=140 ci=0  rows=2..7"),
        "page 13 should include the first visible slice of row 6 after repeated header rows:\n{page13}"
    );
    assert!(
        page13.contains("start_cut=[2, 19] end_cut=[2, 13]"),
        "page 13 should continue row 2 and cut into row 6 instead of deferring row 6:\n{page13}"
    );

    let page14 = page_dump(sample, 13);
    assert!(
        page14.contains("start_cut=[2, 13]"),
        "page 14 should continue from the row 6 cut already started on page 13:\n{page14}"
    );
}

#[test]
fn synam_001_page5_splits_large_rowspan_block_like_hancom() {
    let sample = "samples/synam-001.hwp";
    let doc = load_doc(sample);
    assert_eq!(
        doc.page_count(),
        35,
        "synam-001 should match the Hancom PDF page count"
    );

    let page5 = doc.dump_page_items(Some(4));
    assert!(
        page5.contains("PartialTable   pi=69 ci=0  rows=0..5"),
        "page 5 should start the financial-assets row instead of deferring it:\n{page5}"
    );
    // In pdf/synam-001-2022.pdf the financial-assets paragraph begins at the
    // foot of page 5 and its second line starts page 6.
    let text_on_page = |page| {
        doc.extract_page_text_native(page)
            .unwrap()
            .split_whitespace()
            .collect::<String>()
    };
    let text5 = text_on_page(4);
    let text6 = text_on_page(5);
    let first_line = "주식,수익증권,출자금,출자지분,부동산(연금)신탁:최종시세가액.이경우비상장주";
    let second_line = "식의평가에관하여는「상속세및증여세법시행령」제54조제1항을준용한다.";
    assert_eq!(text5.matches(first_line).count(), 1);
    assert!(!text5.contains(second_line));
    assert!(!text6.contains(first_line));
    assert_eq!(text6.matches(second_line).count(), 1);

    let page6 = doc.dump_page_items(Some(5));
    assert!(
        page6.contains("FullParagraph  pi=72"),
        "page 6 should also contain the illegal-transfer body paragraph:\n{page6}"
    );

    let page7 = doc.dump_page_items(Some(6));
    assert!(
        page7.contains("Table          pi=76"),
        "page 7 should start at section 4 after the rowbreak table and illegal-transfer text:\n{page7}"
    );
}
