# Contributing to FieldLean

Contributions of constructive Lean 4.15.0 modules, `ngspice` COTS circuit benchmarks, Python simulator checks, and documentation improvements are welcome.

## 1. Zero-Axiom Canonical Single-DAG Rules (`FieldLean/`)

1. **Toolchain**: Stock **Lean 4.15.0** (`Init`-only; zero external dependencies).
2. **Single Canonical DAG**: Every `.lean` module lives once under `FieldLean/`, is registered in `lakefile.toml`, and is transitively imported by `FieldLean.All`. Never add duplicate monoliths, standalone monographs, or extracted copies.
3. **Required Verification**:
   ```bash
   ulimit -s unlimited
   lake build
   bash verification/scripts/verify_zero_axioms.sh --unified
   bash verification/scripts/verify_zero_axioms.sh --specs
   python3 verification/scripts/sync_and_verify_extracts.py
   python3 verification/scripts/verify_bottom_up_zero_postulation.py --strict --strict-semantic
   ```
4. **Zero Axioms & Zero Warnings**: `0` `propext`, `0` `Quot.sound`, `0` `Classical.choice`, `0` `sorryAx`, `0` custom `axiom` declarations, `0` `funext`, and `0` warnings under `-DwarningAsError=true`.

## 2. SPICE, Simulator & Documentation Hygiene

- **Neutral Technical Terminology**: Use accurate physical and mathematical descriptions (e.g., *nonconservative open-system balance*, *ambient-coupled oscillation*, *radiative sky-window cooling*, *transient electrothermal model*). Avoid sensationalist phrasing or labeling unsubmitted drafts as arXiv preprints.
- **Zero-Binary Git Tree**: Never commit `.pdf`, `.zip`, `.jpg`, `.png`, `.olean`, `.dat`, or `.raw` files to Git. Attach compiled documents and media bundles to GitHub Releases / Zenodo.
- **Citation Contract**: Keep `CITATION.cff`, `lakefile.toml`, and `README.md` archival identifiers synchronized (`python3 verification/scripts/sync_zenodo_swh_citation.py --check-contract`).
