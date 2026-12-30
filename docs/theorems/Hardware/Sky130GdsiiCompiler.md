# `FieldLean.Hardware.Sky130GdsiiCompiler`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/Sky130GdsiiCompiler.lean`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean)
- **Verified Metrics:** `6,831` lines · `38` public theorems · `169` private theorems · `147` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/hardware_verified_sky130_gdsii_compiler_and_rv32i_pipeline.tex) · [Official SKY130 GDSII & Multi-Scale Oracle](../../../verification/simulator/checks/check_lean_sky130_official_gdsii_tapeout.py) · [GDSII/Gerber Round-Trip Oracle](../../../verification/simulator/checks/check_lean_gds_gerber_roundtrip.py)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.VerifiedFoundryGdsCompiler — End-to-End Net-Tagged Left-Edge Channel Router & 2-Layer M1/M2/Via GDSII v6.0 Layout Compiler Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 funext`, `0 sorryAx`, `0 simp`) end-to-end verified silicon layout compiler bridging net-tagged channel netlists to multi-layer LVS-verified `M1`/`M2`/`Via`…

## Public Zero-Axiom Theorems (`38`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L225`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L225) | `assignTaggedLeftEdgeTracks_map_toPair` | Exact functorial projection from `assignTaggedLeftEdgeTracks` to `rtl_assignLeftEdgeTracks`. |
| [`L301`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L301) | `countTaggedPredTracks_assignLeftEdge` | Exact multiset count preservation for ANY boolean predicate `p : TaggedInterval → Bool` across `assignTaggedLeftEdgeTracks`. |
| [`L337`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L337) | `assignTaggedLeftEdgeTracks_mem_iff` | Exact tagged membership equivalence: `iv` appears in an assigned track iff `iv ∈ ivs`. |
| [`L400`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L400) | `assignTaggedLeftEdgeTracks_sound_and_optimal` | **Theorem 1A (Net-Tagged Left-Edge Soundness, Exact Multiset Preservation & Clique-Density Optimality)**: For ANY well-formed tagged netlist `ivs`… |
| [`L469`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L469) | `sky130ChannelGrid_valid` | — |
| [`L482`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L482) | `TaggedPinsDisjoint.symm` | — |
| [`L760`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L760) | `shared_245_validTaggedNetlist_wf` | — |
| [`L1277`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L1277) | `compileTaggedNetlistToGds_lvsClean_and_gdsii_roundtrip` | **Theorem 1B (End-to-End 2-Layer M1/M2/Via GDSII Synthesizer Multi-Layer LVS & Binary Round-Trip)**: For ANY `ValidChannelGrid grid` and ANY… |
| [`L1513`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L1513) | `demoThreeNetChannel_valid` | — |
| [`L1528`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L1528) | `demoThreeNetChannel_synthesized_clean` | — |
| [`L1562`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L1562) | `assignTaggedLeftEdgeTracks_multiplicity_preserved` | **G8 (`assignTaggedLeftEdgeTracks_multiplicity_preserved`)**: For every `dMin`, input list `ivs`, and interval `iv`, the total number of occurrences of `iv`… |
| [`L1577`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L1577) | `shared_64_vfg_nodup_append` | — |
| [`L1961`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L1961) | `compileTaggedNetlistToGdsDedup_nodup` | **G6 (`compileTaggedNetlistToGdsDedup_nodup`)**: Deduplicated geometry emission guarantees pairwise distinct `PlacedRect`s and `PlacedVia`s even when… |
| [`L2164`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L2164) | `sky130FullDrcChannelGrid_valid` | — |
| [`L2841`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L2841) | `mkViaCutRect_enclosed_in_m1_m2` | **G3 (`mkViaCutRect_enclosed_in_m1_m2`)**: Every emitted finite-area `layerViaCut` rectangle is strictly enclosed on all 4 sides by `≥ viaEncM1` inside its… |
| [`L3282`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L3282) | `boundary_channel_drc_enclosure_and_blind_lvs` | **G2 + G3 + G4 (`boundary_channel_drc_enclosure_and_blind_lvs`)**: For ANY `ValidDrcChannelGrid grid` and ANY… |
| [`L3623`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L3623) | `demoSharedColMultiPinChannel_valid` | — |
| [`L3740`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L3740) | `demoSharedColMultiPinChannel_verified` | **Concrete G2/G3/G4 Verification Witness**: proves positive `140 nm` SKY130 DRC spacing, 4-sided `55 nm` via enclosure, terminal pin coverage, zero phantom… |
| [`L4536`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L4536) | `compileStrictGdsiiBytes_all_lt_256` | **G5 (`compileStrictGdsiiBytes_all_lt_256`)**: Every emitted raw byte is strictly `< 256`. |
| [`L4588`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L4588) | `compileStrictGdsiiBytes_even_length` | **G5 (`compileStrictGdsiiBytes_even_length`)**: Every emitted strict GDSII v6.0 stream has even byte length (all ASCII string records are NUL-padded to even… |
| [`L4667`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L4667) | `strict_gdsii_uint8_stream_roundtrip` | **G5 (`strict_gdsii_uint8_stream_roundtrip`)**: True **`List UInt8`** binary stream round-trip for strict Calma GDSII v6.0 libraries containing `BOUNDARY` +… |
| [`L4727`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L4727) | `demoStrictGdsLibrary_valid` | — |
| [`L4745`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L4745) | `demoStrictGdsLibrary_roundtrip` | — |
| [`L4778`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L4778) | `sGdsUnitsRec_from_verified_real8` | Exact kernel-`rfl` certificate proving that `sGdsUnitsRec` is produced directly by the verified 8-byte IBM Excess-64 `encodeGdsReal8Bytes` encoder on… |
| [`L4818`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L4818) | `sky130OfficialPdkMasks_valid` | — |
| [`L4958`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L4958) | `encodeNetPropHex32_validAscii` | — |
| [`L4998`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L4998) | `encodeNetPropHex32_inj` | — |
| [`L5322`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L5322) | `geomOfficialMaskReachableBlind_eraseNetId` | Unconditional net-ID erasure invariance: `geomOfficialMaskReachableBlind` returns the exact same `Bool` after zeroing `.netId := 0` on every polygon (as in… |
| [`L5903`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L5903) | `officialPerMaskDrcClear_of_validBoundary` | True per-mask DRC (`140 nm` `(68, 20)` M1, `140 nm` `(69, 20)` M2, `170 nm` `(68, 44)` Via) on lowered official PDK polygons. |
| [`L6140`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L6140) | `compileVcgChannelToOfficialSky130Gdsii_end_to_end_verified` | **Theorem 9A (`compileVcgChannelToOfficialSky130Gdsii_end_to_end_verified`)**: End-to-end verified compilation from a two-sided shared-column multi-pin VCG… |
| [`L6485`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L6485) | `compileUnroutedMultiPinToOfficialSky130Gdsii_end_to_end_verified` | **Theorem 9B (`compileUnroutedMultiPinToOfficialSky130Gdsii_end_to_end_verified`)**: Single unified end-to-end verified silicon compiler theorem from an… |
| [`L6700`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L6700) | `validUnroutedMultiPinNetlist_of_bool` | — |
| [`L6707`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L6707) | `channelFitsGdsI32_of_bool` | — |
| [`L6769`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L6769) | `demoFourNetSky130_numTracks_rfl` | Kernel-`rfl` evaluation certificate: clique-optimal Left-Edge packs the 4 multi-pin nets into `2` tracks. |
| [`L6773`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L6773) | `demoFourNetSky130_rectCount_rfl` | Kernel-`rfl` evaluation certificate: `22` SKY130 polygons (`4` M2 trunks + `9` M1 stubs + `9` Via cuts). |
| [`L6777`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L6777) | `demoFourNetSky130_gdsHeader_rfl` | Kernel-`rfl` evaluation certificate: emitted `List UInt8` begins with Calma GDSII v6.0 `HEADER` (`00 06 00 02 02 58`). |
| [`L6782`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L6782) | `demoFourNetUnroutedMultiPinSky130_verified` | End-to-end zero-axiom tapeout certificate for `demoFourNetUnroutedMultiPinSky130`. |
| [`L6807`](../../../FieldLean/Hardware/Sky130GdsiiCompiler.lean#L6807) | `demoSharedColOfficialSky130_verified` | End-to-end zero-axiom tapeout certificate for `demoSharedColOfficialSky130` (braided shared-column VCG). |
