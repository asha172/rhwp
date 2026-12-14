use rhwp::DocumentCore;
use std::fs;
use std::path::Path;
fn main() {
    let out=std::env::var("PH_OUT").unwrap();
    for path in std::env::args().skip(1) {
        let core=DocumentCore::from_bytes(&fs::read(&path).unwrap()).unwrap();
        let p=&core.document().sections[1].paragraphs[1889];
        println!("file={} pages={} controls={} first_offset={:?} positions={:?} paragraph_pages={:?}",
            path,core.page_count(),p.controls.len(),p.char_offsets.first(),p.control_text_positions(),
            core.find_content_pages_for_paragraph(1,1889));
        let ext=Path::new(&path).extension().unwrap().to_string_lossy();
        for p in 154..=157u32 {
            let svg=core.render_page_svg_native(p-1).expect("render");
            let contains=svg.contains("과제내용에");
            fs::write(format!("{out}/ph-experiment.{ext}.{p}.svg"),svg).unwrap();
            println!("page={p} note={contains}");
        }
    }
}
