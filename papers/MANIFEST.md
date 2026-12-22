# FieldLean (v1.76.0) — Papers & Publications Manifest

**Last Updated:** 2026-12-15  
**Release:** v1.76.0 (176 Lean 4.15.0 modules `M01–M176`, 262,355 lines, 6,769 zero-axiom theorems = 5,049 public + 1,720 private, 66 SPICE packs / 324/324 PASS)

## 1. Google Drive Directory Inventory (`papers/`)

| Subfolder | Active Count | Contents & Cleanup Notes |
| :--- | :--- | :--- |
| `01_flagship_and_frontier_preprints/` | 15 PDFs | Flagship v176 preprint (`field_lean_v176_arxiv_preprint.pdf`), Wave 14–15 synthesis (`m174_m176_wave14_15_parametric_and_non_ordered_field_synthesis_arxiv_preprint.pdf`), M173–M176, and Waves 8–13 frontier preprints |
| `02_visual_guides/` | 9 PDFs | Master real-world visual guide + Wave/module illustrated visual guides (superseded `axiomatic_circuit_theory_visual_guide.pdf` archived to `old_papers/`) |
| `03_multi_volume_encyclopedia/` | 13 PDFs | Master Index + Volumes I–VII (`arxiv_theorems_for_everyone_vol7_frontier_topology_m97_m108.pdf` standardized) + Illustrated Atlas Volumes I–V |
| `04_per_module_preprints/` | 183 standardized PDFs | Complete 100% per-module technical report coverage (`176` core modules `Module_01`–`Module_176`, including `Module_152_Wave11_Sixteen_Realm_Duality_Synthesis_arXiv_Preprint.pdf` + `7` simulator preprints `Simulator_S27`–`Simulator_S33`) |
| `05_individual_theorem_pdfs/` | 183 folders | Complete 100% per-module individual theorem PDF dossiers (`176` core module folders `M01`–`M176` + `7` simulator folders `S27`–`S33`), standardized to untruncated Title Case (`M<NN/NNN>_<Title_Case_Topic>`) with 0 loose files |
| `06_latex_sources_and_directories/` | 57 items (55 `.tex` + 2 `.zip`) | Active lowercase `snake_case` `.tex` sources (including flagship v176, Wave 14–15 synthesis, M152, M161–M176, Waves 8–13, and per-module `.tex` sources) and 2 source archives (superseded `v173` flagship `.tex` and legacy drafts archived to `old_papers/`) |

## 2. Distribution Plan: Git vs. GitHub Releases vs. Zenodo

### A. Git Repository (`papers/tex/`)

- **What goes in Git:** Plain-text LaTeX sources (`.tex`), BibTeX/style files, and this `MANIFEST.md`.
- **Policy:** Keep Git text-only and diff-friendly. Never commit compiled `.pdf` binaries or `.zip` archives into Git history.
- **Included sources:** Flagship v176 `.tex`, Wave 14–15 synthesis `.tex`, M152 & M161–M176 `.tex`, Waves 8–13 `.tex`, and individual module `.tex` sources from `06_latex_sources_and_directories/`.

### B. GitHub Releases (`v1.76.0`)

- **What goes in GitHub Releases:** Reader-ready compiled PDFs and compact release bundles attached to tag `v1.76.0`:
  1. Flagship & frontier preprints (`01_flagship_and_frontier_preprints/`, 15 PDFs)
  2. Illustrated visual guides (`02_visual_guides/`, 9 PDFs)
  3. Multi-volume encyclopedia (`03_multi_volume_encyclopedia/`, 13 PDFs)
  4. `field-lean-v1.76.0-per-module-preprints-m01-m176.zip` (all 176 core module PDFs + 7 simulator preprints = 183 PDFs)

### C. Zenodo (Permanent Archival DOI)

- **What goes on Zenodo:** The complete, immutable, citable research archive for `v1.76.0`:
  1. All 183 standardized per-module & simulator arXiv preprints (`04_per_module_preprints/`)
  2. Complete 183-folder individual theorem dossier corpus (`05_individual_theorem_pdfs/`)
  3. Full LaTeX source bundle (`06_latex_sources_and_directories/`, 55 `.tex` + 2 `.zip`)
  4. Companion Lean 4.15.0 zero-axiom formalization archive (`field_lean_v176_176modules_6769theorems_zero_axiom.zip`) and 66-pack `ngspice-39` hardware verification results (`spice_results_v176_324netlists.json`)

## 3. Archive Policy

Superseded preprints, visual guides, and legacy directories are moved out of `papers/` into `field-lean-archive/old_papers/` rather than deleted.
