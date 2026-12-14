use rhwp::DocumentCore;
use serde_json::json;
use std::fs;
use std::path::Path;

fn main() {
    for path in std::env::args().skip(1) {
        let original = fs::read(&path).expect("read source");
        let core = DocumentCore::from_bytes(&original).expect("parse source");
        let mut paragraph_pages = Vec::new();
        let mut page = 1;
        for (s, section) in core.document().sections.iter().enumerate() {
            for p in 0..section.paragraphs.len() {
                if let Some(next) = core.find_content_pages_for_paragraph(s,p).ok().and_then(|pages| pages.first().copied()) {
                    page = next + 1;
                }
                paragraph_pages.push(page);
            }
        }
        if Path::new(&path).file_stem().is_some_and(|name| name.to_string_lossy().starts_with("산자부")) {
            if let Some(svg_dir) = std::env::var_os("RHWP_DEBT58_SVG_DIR") {
                let destination = Path::new(&svg_dir).join(format!("{}-3.svg", Path::new(&path).extension().unwrap().to_string_lossy()));
                fs::write(destination, core.render_page_svg_native(2).expect("render SVG")).expect("save SVG");
            }
        }
        println!("{}",json!({"path": path, "pages": core.page_count(), "paragraph_pages": paragraph_pages}));
    }
}
