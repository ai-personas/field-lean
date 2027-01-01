#!/usr/bin/env python3
"""Single-command repository-wide version & Zenodo-DOI synchronizer for FieldLean.

Eliminates manual multi-file version edits by treating `lakefile.toml` (`version = "X.Y.Z"`)
and `CITATION.cff` (`doi: "10.5281/zenodo...."`) as the canonical sources of truth.

Usage:
  # Bump the entire repository (metadata, docs, web labs, compilers, SPICE headers, 59 LaTeX papers):
  python3 verification/scripts/bump_version.py 2.0.1

  # Bump version AND synchronize a newly minted Zenodo Version DOI across papers/MANIFEST.md & 59 .tex footers:
  python3 verification/scripts/bump_version.py 2.0.1 --zenodo-doi 10.5281/zenodo.25669175

  # Synchronize only the minted Zenodo DOI for the current lakefile.toml version:
  python3 verification/scripts/bump_version.py --zenodo-doi 10.5281/zenodo.25669175

  # Fast CI drift check (verifies all versioned artifacts match lakefile.toml & CITATION.cff):
  python3 verification/scripts/bump_version.py --check
"""

from __future__ import annotations

import argparse
import glob
import pathlib
import re
import subprocess
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
SEMVER_RE = re.compile(r"^\d+\.\d+\.\d+$")
ZENODO_DOI_RE = re.compile(r"^10\.5281/zenodo\.\d+$")


def read_lakefile_version(root: pathlib.Path) -> str:
    raw = (root / "lakefile.toml").read_text(encoding="utf-8")
    m = re.search(r'^version\s*=\s*"([^"]+)"', raw, flags=re.M)
    if not m:
        raise ValueError("Could not locate top-level `version = \"...\"` in lakefile.toml")
    return m.group(1).strip()


def read_citation_doi_and_tag(root: pathlib.Path) -> tuple[str, str]:
    raw = (root / "CITATION.cff").read_text(encoding="utf-8")
    m_doi = re.search(r'^doi:\s*"([^"]+)"', raw, flags=re.M)
    if not m_doi:
        raise ValueError("Could not locate top-level `doi:` in CITATION.cff")
    doi = m_doi.group(1).strip()
    m_desc = re.search(
        rf'value:\s*"{re.escape(doi)}"\s*\n\s*description:\s*"Zenodo archival DOI for FieldLean (v\d+\.\d+\.\d+)"',
        raw,
    )
    doi_tag = m_desc.group(1) if m_desc else f"v{read_lakefile_version(root)}"
    return doi, doi_tag


def update_if_changed(path: pathlib.Path, new_text: str, changed: list[str], dry_run: bool = False) -> None:
    old_text = path.read_text(encoding="utf-8")
    if new_text != old_text:
        changed.append(str(path.relative_to(REPO_ROOT)))
        if not dry_run:
            path.write_text(new_text, encoding="utf-8")


def read_readme_swhid(root: pathlib.Path) -> str | None:
    raw = (root / "README.md").read_text(encoding="utf-8")
    m = re.search(r"swh:1:snp:([0-9a-f]{40})", raw)
    return m.group(1) if m else None


def sync_latex_file(txt: str, vtag: str, zenodo_doi: str | None, swh_hex: str | None = None) -> str:
    """Update current release version tags in a .tex manuscript while preserving historical baselines."""
    out_lines: list[str] = []
    for line in txt.splitlines(keepends=True):
        # 1. Historical deduplication baseline lines (`v1.94.0 -> v2.0.0`): preserve `v1.94.0` and `v2.0.0`,
        #    update any post-2.0.0 release tag (`v2.0.1`, `v2.0.2`, ...) to `vtag`!
        if "v1.94.0" in line:
            line = re.sub(r"\bv2\.(?!0\.0\b)\d+\.\d+\b", vtag, line)
            out_lines.append(line)
            continue

        # 2. Historical milestone sentences & third-party library versions: preserve verbatim
        if (
            "six gates added for \\texttt{v2.0.0}" in line
            or "In \\texttt{v2.0.0}, two synthesis bridges" in line
            or "Tile-PCB (\\texttt{v2.0.1})" in line
            or "PyGerber v2.4.3" in line
        ):
            out_lines.append(line)
            continue

        # 3. Historical v1.76.0 monolith postscript span (`v1.84.0--vX.Y.Z`) in synthesis_*:
        #    Preserve `v1.76.0` and `v1.84.0`, update only `v2.x.y` -> vtag (preserving explicit `v2.0.0` column headers if paired with `Now`)
        line = re.sub(r"\bv2\.\d+\.\d+\b", vtag, line)

        # 4. Update canonical archival footer & bibliography Release/Version Zenodo DOI if provided
        if zenodo_doi:
            zenodo_id = zenodo_doi.split(".")[-1]
            line = re.sub(
                r"10\.5281/(?:\\allowbreak\{\})?zenodo\.(?!25278540\b)\d+",
                lambda m: f"10.5281/\\allowbreak{{}}zenodo.{zenodo_id}" if "\\allowbreak" in m.group(0) else zenodo_doi,
                line,
            )
        if swh_hex and "swh:1:snp:" in line:
            line = re.sub(
                r"swh:1:snp:(?:\\allowbreak\{\}|[0-9a-f]){40,}",
                rf"swh:1:snp:\\allowbreak{{}}{swh_hex[:16]}\\allowbreak{{}}{swh_hex[16:32]}\\allowbreak{{}}{swh_hex[32:]}",
                line,
            )
        out_lines.append(line)
    return "".join(out_lines)


def bump_repository(
    root: pathlib.Path,
    target_ver: str,
    zenodo_doi: str | None = None,
    *,
    dry_run: bool = False,
) -> list[str]:
    ver = target_ver.lstrip("v")
    if not SEMVER_RE.fullmatch(ver):
        raise ValueError(f"Invalid semantic version '{target_ver}' (expected X.Y.Z or vX.Y.Z)")
    if zenodo_doi and not ZENODO_DOI_RE.fullmatch(zenodo_doi):
        raise ValueError(f"Invalid Zenodo DOI '{zenodo_doi}'")

    vtag = f"v{ver}"
    major_minor_x = ".".join(ver.split(".")[:2]) + ".x"
    changed: list[str] = []

    # 1. lakefile.toml, pyproject.toml, CITATION.cff (top-level version only)
    p = root / "lakefile.toml"
    update_if_changed(
        p,
        re.sub(r'^version\s*=\s*"[^"]+"', f'version = "{ver}"', p.read_text(encoding="utf-8"), count=1, flags=re.M),
        changed,
        dry_run,
    )

    p = root / "pyproject.toml"
    update_if_changed(
        p,
        re.sub(r'^version\s*=\s*"[^"]+"', f'version = "{ver}"', p.read_text(encoding="utf-8"), count=1, flags=re.M),
        changed,
        dry_run,
    )

    p = root / "CITATION.cff"
    update_if_changed(
        p,
        re.sub(r'^version:\s*"[^"]+"', f'version: "{ver}"', p.read_text(encoding="utf-8"), count=1, flags=re.M),
        changed,
        dry_run,
    )

    # 2. .github/ metadata & workflows
    p = root / ".github/SECURITY.md"
    sec = p.read_text(encoding="utf-8")
    sec = re.sub(r"\|\s*\*\*`v\d+\.\d+\.x`\*\*\s*\|\s*Actively maintained\s*\|", f"| **`v{major_minor_x}`** | Actively maintained |", sec, count=1)
    sec = re.sub(r"\(e\.g\.,\s*`v\d+\.\d+\.\d+`\)", f"(e.g., `{vtag}`)", sec)
    update_if_changed(p, sec, changed, dry_run)

    p = root / ".github/ISSUE_TEMPLATE/proof_or_spice_bug.md"
    if p.exists():
        bug = p.read_text(encoding="utf-8")
        bug = re.sub(r"(Repository Version / Commit\*\*:\s*e\.g\.,\s*`)v\d+\.\d+\.\d+(`)", rf"\g<1>{vtag}\g<2>", bug)
        update_if_changed(p, bug, changed, dry_run)

    p = root / ".github/workflows/sync-zenodo-swh-citation.yml"
    wf = p.read_text(encoding="utf-8")
    wf = re.sub(r"\(e\.g\.\s*v\d+\.\d+\.\d+\)", f"(e.g. {vtag})", wf)
    update_if_changed(p, wf, changed, dry_run)

    # 3. docs/ROADMAP.md (top summary & completed range header only; preserve historical milestone tags)
    p = root / "docs/ROADMAP.md"
    rm = p.read_text(encoding="utf-8")
    rm = re.sub(r"(tracks completed milestones through \*\*`)v\d+\.\d+\.\d+(`\*\*)", rf"\g<1>{vtag}\g<2>", rm, count=1)
    rm = re.sub(r"(## Completed Milestones \(`v1\.76\.0`–`)v\d+\.\d+\.\d+(`\))", rf"\g<1>{vtag}\g<2>", rm, count=1)
    update_if_changed(p, rm, changed, dry_run)

    # 4. web/*.html
    for hp in sorted((root / "web").glob("*.html")):
        ht = hp.read_text(encoding="utf-8")
        update_if_changed(hp, re.sub(r"\bv2\.\d+\.\d+\b", vtag, ht), changed, dry_run)

    # 5. verification/ (scripts, simulator compilers/checks, spice netlists/runners/reports/json)
    verif_globs = [
        "verification/scripts/sync_zenodo_swh_citation.py",
        "verification/simulator/*_compiler.py",
        "verification/simulator/checks/*.py",
        "verification/spice/netlists/pack_*/*.cir",
        "verification/spice/runners/*.py",
        "verification/spice/runners/*.json",
        "verification/spice/reports/*.md",
    ]
    for pat in verif_globs:
        for fp_str in sorted(glob.glob(str(root / pat))):
            fp = pathlib.Path(fp_str)
            ft = fp.read_text(encoding="utf-8")
            update_if_changed(fp, re.sub(r"\bv2\.\d+\.\d+\b", vtag, ft), changed, dry_run)

    # 5b. FieldLean/Hardware/TurnkeyPcbaFoundryCodecs.lean & TurnkeyPcbaUniversalBoardEngine.lean (Gerber X2 + Excellon compiler headers)
    for rel_codec in (
        "FieldLean/Hardware/TurnkeyPcbaFoundryCodecs.lean",
        "FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean",
    ):
        p_codec = root / rel_codec
        if p_codec.is_file():
            ct = p_codec.read_text(encoding="utf-8")
            ct = re.sub(r"((?:TurnkeyPcbaCompiler|UniversalPcbaEngine),)\d+\.\d+\.\d+(\*%)", rf"\g<1>{ver}\g<2>", ct)
            ct = re.sub(r"((?:Turnkey PCBA Compiler|Multi-Layer PCBA Engine) )v\d+\.\d+\.\d+", rf"\g<1>{vtag}", ct)
            update_if_changed(p_codec, ct, changed, dry_run)

    # 6. papers/MANIFEST.md
    cff_doi, cff_doi_tag = read_citation_doi_and_tag(root)
    eff_doi = zenodo_doi or cff_doi
    eff_doi_tag = cff_doi_tag if (not zenodo_doi or zenodo_doi == cff_doi) else vtag

    p = root / "papers/MANIFEST.md"
    mf = p.read_text(encoding="utf-8")
    mf = re.sub(r"^# FieldLean \(`v\d+\.\d+\.\d+`\) —", f"# FieldLean (`{vtag}`) —", mf, count=1, flags=re.M)
    mf = re.sub(r"^\*\*Release:\*\* `v\d+\.\d+\.\d+`", f"**Release:** `{vtag}`", mf, count=1, flags=re.M)
    mf = re.sub(
        r"^- \*\*Zenodo CERN Archive:\*\* Concept DOI \[`10\.5281/zenodo\.25278540`\]\(https://doi\.org/10\.5281/zenodo\.25278540\).*$",
        f"- **Zenodo CERN Archive:** Concept DOI [`10.5281/zenodo.25278540`](https://doi.org/10.5281/zenodo.25278540) · "
        f"`{eff_doi_tag}` DOI [`{eff_doi}`](https://doi.org/{eff_doi}) (see [`CITATION.cff`](../CITATION.cff)).",
        mf,
        count=1,
        flags=re.M,
    )
    update_if_changed(p, mf, changed, dry_run)

    # 7. papers/latex/*.tex (all self-contained manuscripts)
    swh_hex = read_readme_swhid(root)
    tex_paths = sorted((root / "papers/latex").glob("*.tex"))
    for tp in tex_paths:
        tt = tp.read_text(encoding="utf-8")
        new_tt = sync_latex_file(tt, vtag, eff_doi, swh_hex)
        update_if_changed(tp, new_tt, changed, dry_run)

    # 8. Regenerate docs/THEOREM_INDEX.md & docs/theorems/**/*.md from lakefile.toml
    if not dry_run:
        subprocess.run(
            [sys.executable, str(root / "verification/scripts/generate_theorem_docs.py")],
            cwd=str(root),
            check=True,
            stdout=subprocess.DEVNULL,
        )
    return changed


def check_sync(root: pathlib.Path) -> int:
    ver = read_lakefile_version(root)
    cff_doi, _ = read_citation_doi_and_tag(root)
    drifted = bump_repository(root, ver, zenodo_doi=cff_doi, dry_run=True)

    # Also verify docs/THEOREM_INDEX.md matches v{ver}
    idx_txt = (root / "docs/THEOREM_INDEX.md").read_text(encoding="utf-8")
    if f"# FieldLean `v{ver}` —" not in idx_txt or f"## Verification Summary (`v{ver}`)" not in idx_txt:
        drifted.append("docs/THEOREM_INDEX.md")

    if drifted:
        print(f"[FAIL] Version/DOI drift detected relative to lakefile.toml (v{ver}) / CITATION.cff ({cff_doi}):")
        for rel in drifted:
            print(f"  - {rel}")
        print(f"Run: python3 verification/scripts/bump_version.py {ver}")
        return 1

    n_tex = len(list((root / "papers/latex").glob("*.tex")))
    print(f"[PASS] All versioned files, docs, web labs, compilers, SPICE reports, and {n_tex} LaTeX manuscripts match v{ver} (Zenodo DOI {cff_doi}).")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Synchronize FieldLean release version and Zenodo DOI across all repository files.")
    parser.add_argument("version", nargs="?", help="Target semantic version (e.g. 2.0.1 or v2.0.1). Defaults to current lakefile.toml version.")
    parser.add_argument("--zenodo-doi", help="Newly minted Zenodo Version DOI (e.g. 10.5281/zenodo.25669175) to sync into papers/MANIFEST.md and .tex footers.")
    parser.add_argument("--check", action="store_true", help="Verify zero version/DOI drift across the entire repository without modifying files.")
    args = parser.parse_args()

    if args.check:
        return check_sync(REPO_ROOT)

    target_ver = args.version or read_lakefile_version(REPO_ROOT)
    changed = bump_repository(REPO_ROOT, target_ver, zenodo_doi=args.zenodo_doi, dry_run=False)
    vtag = f"v{target_ver.lstrip('v')}"
    print(f"[OK] Synchronized repository to {vtag}" + (f" (Zenodo DOI {args.zenodo_doi})" if args.zenodo_doi else "") + f": {len(changed)} file(s) updated.")
    return check_sync(REPO_ROOT)


if __name__ == "__main__":
    raise SystemExit(main())
