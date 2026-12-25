# FieldLean (`v1.94.0`) — Papers, LaTeX Sources & Archival Assets Manifest

**Last Updated:** 2026-12-25  
**Release:** `v1.94.0` (`102` canonical Lean 4.15.0 files under [`FieldLean/`](../FieldLean/), `192` modules `M01–M192`, `37,518` audited library constants + `21,379` hardware spec constants, `0` axioms)

## 1. Tracked Text-Only Sources in Git (`papers/`)

| Path | Count | Contents |
| :--- | :---: | :--- |
| [`papers/latex/`](latex/) | `55` `.tex` files | Plain-text LaTeX technical report sources covering the flagship synthesis, Waves 8–15, `M109–M176`, and individual module reports |
| [`papers/MANIFEST.md`](MANIFEST.md) | `1` | This manifest and binary release policy |

> **Zero-Binary Git Policy:** Compiled PDFs, ZIP bundles, and high-resolution graphics plates are kept out of Git history to keep clones lightweight and diff-friendly.

## 2. Binary Preprints, Visual Assets & Permanent Archives

Compiled PDFs and visual media bundles are distributed outside Git through GitHub Releases and permanent Zenodo / Software Heritage archives:

- **GitHub Releases (`https://github.com/ai-personas/field-lean/releases`):**
  - Reader-ready compiled flagship preprints, illustrated visual guides, multi-volume encyclopedia PDFs, per-module PDF bundles, and high-resolution figure/3D cutaway plates (superseding the legacy `graphics/` directory removed in `v1.94.0`).
- **Zenodo CERN Archive (Concept DOI [`10.5281/zenodo.25278540`](https://doi.org/10.5281/zenodo.25278540)):**
  - Immutable versioned snapshots minting a permanent DOI on every release (see [`CITATION.cff`](../CITATION.cff)).
- **Software Heritage (`https://archive.softwareheritage.org`):**
  - Independent third-party Git commit snapshot archival synchronized on every release.
