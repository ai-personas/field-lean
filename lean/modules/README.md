# `lean/modules/` Architecture Guide

This directory holds two distinct classes of Lean 4 files with different build roles:

## 1. Standalone Compiled Lake DAG Targets (`FieldLeanHardwareDag`)

The following 5 files are **compiled Lake library roots** declared in `lakefile.toml` under `[[lean_lib]] name = "FieldLeanHardwareDag"`:

- `Spine.lean` — Re-exports `FieldLean.Categorical` (which transitively includes `FieldLean.Core`), providing the single zero-axiom kernel spine (`M01–M15`, `M175`, `M176`, `M177`).
- `Module_186.lean` — COTS-stock one-shot circuit synthesis (`M186`), importing `modules.Spine`.
- `Module_187.lean` — Lean-spec-to-Gerber PCB foundry compiler (`M187`), importing `modules.Module_186`.
- `Module_188.lean` — Universal traced monoidal IR & dual PCB-Gerber / Sky130A GDSII compiler (`M188`), importing `modules.Module_187`.
- `Module_189.lean` — Synchronous Verilog-2005/FIRRTL lowering, STA/CTS, and mixed-signal GDSII (`M189`), importing `modules.Module_188`.

Together with `lean/field_lean_hardware_dag.lean`, these interconnect all 200 public theorems of `M186–M189` across a single shared `OrderedField` / `NonOrderedField` / `m177_ECategory` spine, which is consumed by `FieldLean.Bridges.B09_HardwareFoundryRTL` and all 15 unified hardware `.lean` specs (`Specs 01–15` in `lean/specs/`).

## 2. Human-Auditable Section-Extract Slices (`Module_01.lean` .. `Module_185.lean`)

`Module_01.lean` through `Module_185.lean` are **not standalone Lake compilation roots**. They are human-auditable, per-module source slices extracted from the authoritative compiled sources:

| Extract Range | Authoritative Compiled Source(s) |
|---|---|
| `Module_01.lean` .. `Module_174.lean` | `lean/axiomatic_circuits.lean` (`AxiomaticCircuits`), `lean/FieldLean/Core.lean`, and `lean/FieldLean/Waves/W*.lean` |
| `Module_175.lean` .. `Module_176.lean` | `lean/FieldLean/Core.lean` and `lean/m175_*_monograph.lean` / `lean/m176_*_monograph.lean` |
| `Module_177.lean` | `lean/FieldLean/Categorical.lean` and `lean/m177_*_monograph.lean` |
| `Module_178.lean` .. `Module_185.lean` | `lean/FieldLean/Frontier/M178.lean` .. `M185.lean` (+ `M185Part1.lean`) and `lean/m178..m185_*_monograph.lean` |

### Verifying Extract Parity

To check that `Module_01..189.lean` remain present and in sync with the authoritative `FieldLean/*` files and `m175..m189` monographs (with exact theorem counts for `lakefile.toml` auditing), run:

```bash
python3 scripts/sync_and_verify_extracts.py --repo-root .
```
