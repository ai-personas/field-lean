# `FieldLean.Hardware.Sky130GdsiiCompiler`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/Sky130GdsiiCompiler.lean`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean)
- **Verified Metrics:** `4,856` lines · `21` public theorems · `140` private theorems · `108` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/hardware_verified_sky130_gdsii_compiler_and_rv32i_pipeline.tex) · [GDSII/Gerber Round-Trip Oracle](../../../verification/simulator/checks/check_lean_gds_gerber_roundtrip.py)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.VerifiedFoundryGdsCompiler — End-to-End Net-Tagged Left-Edge Channel Router & 2-Layer M1/M2/Via GDSII v6.0 Layout Compiler Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 funext`, `0 sorryAx`, `0 simp`) end-to-end verified silicon layout compiler bridging net-tagged channel netlists to multi-layer LVS-verified `M1`/`M2`/`Via`…

## Public Zero-Axiom Theorems (`21`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L235`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L235) | `assignTaggedLeftEdgeTracks_map_toPair` | Exact functorial projection from `assignTaggedLeftEdgeTracks` to `m188_assignLeftEdgeTracks`. |
| [`L311`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L311) | `countTaggedPredTracks_assignLeftEdge` | Exact multiset count preservation for ANY boolean predicate `p : TaggedInterval → Bool` across `assignTaggedLeftEdgeTracks`. |
| [`L347`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L347) | `assignTaggedLeftEdgeTracks_mem_iff` | Exact tagged membership equivalence: `iv` appears in an assigned track iff `iv ∈ ivs`. |
| [`L410`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L410) | `assignTaggedLeftEdgeTracks_sound_and_optimal` | **Theorem 1A (Net-Tagged Left-Edge Soundness, Exact Multiset Preservation & Clique-Density Optimality)**: For ANY well-formed tagged netlist `ivs`… |
| [`L479`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L479) | `sky130ChannelGrid_valid` | — |
| [`L492`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L492) | `TaggedPinsDisjoint.symm` | — |
| [`L1288`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L1288) | `compileTaggedNetlistToGds_lvsClean_and_gdsii_roundtrip` | **Theorem 1B (End-to-End 2-Layer M1/M2/Via GDSII Synthesizer Multi-Layer LVS & Binary Round-Trip)**: For ANY `ValidChannelGrid grid` and ANY… |
| [`L1524`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L1524) | `demoThreeNetChannel_valid` | — |
| [`L1539`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L1539) | `demoThreeNetChannel_synthesized_clean` | — |
| [`L1573`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L1573) | `assignTaggedLeftEdgeTracks_multiplicity_preserved` | **G8 (`assignTaggedLeftEdgeTracks_multiplicity_preserved`)**: For every `dMin`, input list `ivs`, and interval `iv`, the total number of occurrences of `iv`… |
| [`L1991`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L1991) | `compileTaggedNetlistToGdsDedup_nodup` | **G6 (`compileTaggedNetlistToGdsDedup_nodup`)**: Deduplicated geometry emission guarantees pairwise distinct `PlacedRect`s and `PlacedVia`s even when… |
| [`L2194`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L2194) | `sky130FullDrcChannelGrid_valid` | — |
| [`L2892`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L2892) | `mkViaCutRect_enclosed_in_m1_m2` | **G3 (`mkViaCutRect_enclosed_in_m1_m2`)**: Every emitted finite-area `layerViaCut` rectangle is strictly enclosed on all 4 sides by `≥ viaEncM1` inside its… |
| [`L3350`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L3350) | `boundary_channel_drc_enclosure_and_blind_lvs` | **G2 + G3 + G4 (`boundary_channel_drc_enclosure_and_blind_lvs`)**: For ANY `ValidDrcChannelGrid grid` and ANY… |
| [`L3691`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L3691) | `demoSharedColMultiPinChannel_valid` | — |
| [`L3808`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L3808) | `demoSharedColMultiPinChannel_verified` | **Concrete G2/G3/G4 Verification Witness**: proves positive `140 nm` SKY130 DRC spacing, 4-sided `55 nm` via enclosure, terminal pin coverage, zero phantom… |
| [`L4635`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L4635) | `compileStrictGdsiiBytes_all_lt_256` | **G5 (`compileStrictGdsiiBytes_all_lt_256`)**: Every emitted raw byte is strictly `< 256`. |
| [`L4687`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L4687) | `compileStrictGdsiiBytes_even_length` | **G5 (`compileStrictGdsiiBytes_even_length`)**: Every emitted strict GDSII v6.0 stream has even byte length (all ASCII string records are NUL-padded to even… |
| [`L4766`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L4766) | `strict_gdsii_uint8_stream_roundtrip` | **G5 (`strict_gdsii_uint8_stream_roundtrip`)**: True **`List UInt8`** binary stream round-trip for strict Calma GDSII v6.0 libraries containing `BOUNDARY` +… |
| [`L4826`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L4826) | `demoStrictGdsLibrary_valid` | — |
| [`L4844`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L4844) | `demoStrictGdsLibrary_roundtrip` | — |
