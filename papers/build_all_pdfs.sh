#!/usr/bin/env bash
# Build all self-contained domain-aligned LaTeX manuscripts in papers/latex/
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT_DIR="${1:-/tmp/field_lean_pdfs}"
mkdir -p "$OUT_DIR"
python3 - "$SCRIPT_DIR/latex" "$OUT_DIR" << 'PY'
import concurrent.futures, pathlib, subprocess, sys

src_dir = pathlib.Path(sys.argv[1])
out_dir = pathlib.Path(sys.argv[2])
tex_files = sorted(src_dir.glob("*.tex"))
assert tex_files, f"No .tex files found in {src_dir}"

def build_one(tex: pathlib.Path):
    wdir = out_dir / tex.stem
    wdir.mkdir(parents=True, exist_ok=True)
    for _ in range(2):
        r = subprocess.run(
            ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", f"-output-directory={wdir}", str(tex)],
            capture_output=True
        )
        if r.returncode != 0:
            return (tex.name, False, r.stdout.decode("latin1", "replace")[-800:])
    pdf = wdir / f"{tex.stem}.pdf"
    out_pdf = out_dir / f"{tex.stem}.pdf"
    out_pdf.write_bytes(pdf.read_bytes())
    return (tex.name, True, out_pdf.stat().st_size)

with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
    results = list(ex.map(build_one, tex_files))

failed = [r for r in results if not r[1]]
if failed:
    for name, _, log in failed:
        print(f"[FAIL] {name}:\n{log}")
    sys.exit(1)
print(f"[PASS] Built all {len(results)}/{len(tex_files)} PDFs cleanly into {out_dir} (0 errors)")
PY
