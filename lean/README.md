# Axiomatic Circuit Theory — Lean 4 Formalization (`v1.76.0` / `v176`)

Machine-checked, strictly constructive Lean 4 formalization of circuit theory, electromagnetism, thermodynamics, complex AC phasor/scattering algebra, non-ordered field self-sustaining oscillation, ambient-coupled energy generation, and multiphysics across **176 modules (`M01`–`M176`)** and **6,769 zero-axiom theorems** (**5,049 public**, **1,720 private**; **262,355 lines**, `14,496,426` bytes), built on stock Lean `Init` with **zero Mathlib dependencies** and **zero axioms**.

## Zero-Axiom Guarantee

Every theorem in the unified `v176` monolith (`axiomatic_circuits.lean`, **262,355 lines**, `14,496,426` bytes) and standalone monographs compiles under stock **Lean 4.15.0** with `-DwarningAsError=true` and passes **5,050 / 5,050** `#print axioms` kernel audits with:

- `propext`: **0**
- `Quot.sound`: **0**
- `Classical.choice`: **0**
- `sorryAx`: **0**
- Custom `axiom` declarations: **0**
- Compiler warnings: **0**

See `v176_zero_axiom_audit_summary.json` for the complete machine-generated `v1.76.0` audit record.

## Repository Layout (`lean/`)

| Path | Description |
| :--- | :--- |
| `../lean-toolchain` | Root toolchain file auto-detected by `elan` (`leanprover/lean4:v4.15.0`) |
| `../lakefile.toml` | Root Lake package config (`srcDir = "lean"`: targets `AxiomaticCircuits`, `M175Monograph`–`M189Monograph`, `FieldLeanHardwareDag`, `FieldLean` (`FieldLean.All`), `FieldLeanSpecs`, `FieldLeanVerification`, `FieldLeanEmergent`, and `field_lean_discovery` with `-DwarningAsError=true --tstack=131072`) |
| `axiomatic_circuits.lean` | Canonical unpacked `v1.76.0` monolith (`262,355` lines, `14.50` MB, `6,769` theorems, `5,050` `#print axioms` audits) — SHA-256 parity checked against the zip bundle in CI |
| `verify_zero_axioms.sh` | End-to-end zero-axiom `#print axioms` & full-environment `CollectAxioms` audit script (`--m175`..`--m189`, `--hardware-dag`, `--unified`, `--specs`, `--kernel-module`, `--lake`, or custom target) |
| `FieldLean/` | Unified 192-module multi-system categorical proof graph (`FieldLean.All`, `UniversalMath`, `Categorical`, `Waves`, `Frontier/M178–M192`, `Bridges/B01–B10`, `DiscoveredTheorems` 74/74, `Emergent/Lift01–10,Cross01–10` 22 modules, `FieldLeanVerification` [`RationalModel`, `BottomUpDerivations`, `HardwareSerialization`, `FrontierAxiomAudit`, `CanonicalEquivalence`], `Discovery` full-environment kernel CLI) |
| `field_lean_hardware_dag.lean` | Single-spine unified `import` DAG (`modules.Spine → M186..M189`, `205/205` `#print axioms` audits) |
| `specs/` | 3 shared IR bases (`spec_m187/188/189_ir_base`) + **15** formal zero-axiom Lean 4 hardware specifications (`FieldLeanSpecs`, `14,851` constants, `0` axioms) |
| `m177_zero_axiom_categorical_root_foundation_monograph.lean` | Self-contained `M177` categorical root foundation, emergent calculus & Casimir/fluctuation monograph (`25,666` lines, `85/85` `#print axioms` audits) |
| `m178_sbcg_cdi_water_filter_monograph.lean` .. `m182_zero_litho_bloch_sheet_seawater_intercalation_monograph.lean` | Self-contained `M178–M182` solid-state brackish & seawater purification monographs (`46/46` `#print axioms` audits) |
| `m183_gf5_boucherot_cosmic_space_portal_cooling_monograph.lean` · `m184_emergent_impossible_cooling_monograph.lean` | Self-contained `M183–M184` cosmic space-portal & emergent cooling monographs (`26/26` `#print axioms` audits) |
| `m185_categorical_casimir_cohomology_monograph.lean` | Self-contained `M185` categorical Casimir cohomology, Smith-chart levitation & 4D Tesseract anti-stiction monograph (`60/60` `#print axioms` audits) |
| `m186_*.lean` .. `m189_*.lean` | Self-contained `M186–M189` hardware foundry monographs: COTS stock compiler, Lean-to-Gerber, dual PCB + Sky130A GDSII, and sync Verilog/STA/CTS/GDSII (`200/200` `#print axioms` audits) |
| `m176_non_ordered_field_self_sustaining_generation_monograph.lean` | Self-contained stock Lean 4.15.0 (`Init`-only, zero-axiom) monograph (**19,886 lines**, **556 theorems** = **308 public** + **248 private**, **308/308** `#print axioms` audits) formalizing emergent non-ordered field self-sustaining oscillation, isotropic Cayley rotors, and ambient-coupled energy generation across finite `GF5` and continuous `ComplexExt F` |
| `m175_non_ordered_field_complex_ext_monograph.lean` | Self-contained stock Lean 4.15.0 (`Init`-only, zero-axiom) monograph (**8,011 lines**, **538 theorems** = **242 public** + **296 private**, **242/242** `#print axioms` audits) defining `NonOrderedField K` and `ComplexExt F` with total multiplicative inverse, complex phasor Tellegen/Poynting, and Smith-chart unitarity proofs |
| `field_lean_v176_176modules_6769theorems_zero_axiom.zip` | Compressed `v1.76.0` release bundle containing the verified `axiomatic_circuits.lean` monolith (`262,355` lines), `v176_zero_axiom_audit_summary.json`, and standalone monographs |
| `v176_zero_axiom_audit_summary.json` | Machine-readable `v1.76.0` / `v176` line, byte, theorem, and `#print axioms` audit counts |
| `modules/` | **189** per-module `.lean` section files (`Module_01`–`Module_189`) for browsing, diffing, and CI theorem-parity checks |

### Monolith vs. Modular Structure

- **Unified monolith (`axiomatic_circuits.lean`)**: The canonical, self-contained compilation target inside `field_lean_v176_176modules_6769theorems_zero_axiom.zip` (**262,355 lines**, `14,496,426` bytes). It defines the `OrderedField` foundation (`Module 1`), `NonOrderedField K` and `ComplexExt F` (`Module 175`), emergent non-ordered field self-sustaining oscillation & ambient-coupled energy generation across `GF5` and `ComplexExt F` (`Module 176`), and all multiphysics modules inside `namespace AxiomaticCircuits`, ending with **5,050** `#print axioms` checks.
- **Standalone zero-axiom monographs (`m176_non_ordered_field_self_sustaining_generation_monograph.lean` & `m175_non_ordered_field_complex_ext_monograph.lean`)**: Directly executable via `lean -DwarningAsError=true` or `./verify_zero_axioms.sh` (`308/308` and `242/242` `#print axioms` audits respectively) with zero archive unpacking required.
- **Per-module files (`modules/Module_*.lean`)**: Individual `section ... end` extracts corresponding to each module (`M01`–`M176`, including `Module_176.lean` at `11,808` lines) for reading, citation, and targeted splicing.

## Quick Start: Build & Audit

1. **Verify the unified 192-module proof graph (`FieldLean.All`), all 15 hardware specs (`FieldLeanSpecs`) & standalone monographs (`M175–M189`) directly from the repo root**:
   ```bash
   ./lean/verify_zero_axioms.sh --unified
   ./lean/verify_zero_axioms.sh --specs
   ./lean/verify_zero_axioms.sh --hardware-dag
   for m in m175 m176 m177 m178 m179 m180 m181 m182 m183 m184 m185 m186 m187 m188 m189; do
     ./lean/verify_zero_axioms.sh "--$m"
   done
   ```
2. **Build and audit the full `v1.76.0` monolith directly from the repo root** (no manual unzip needed):
   ```bash
   ulimit -s unlimited
   lake build AxiomaticCircuits
   ./lean/verify_zero_axioms.sh
   ```
