# `FieldLean.Hardware.GdsiiGerberVerilogCodecs`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean)
- **Verified Metrics:** `6,337` lines · `82` public theorems · `153` private theorems · `253` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/hardware_verified_sky130_gdsii_compiler_and_rv32i_pipeline.tex) · [GDSII/Gerber Round-Trip Oracle](../../../verification/simulator/checks/check_lean_gds_gerber_roundtrip.py)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean Concrete Hardware Foundry Serialization (`HardwareSerialization.lean`) Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`), purely constructive byte-level, character-level, and token-level hardware foundry emitters, parsers, and round-trip proofs: - **Part A**: Binary GDSII v6.0 Byte Stream (`List UInt8`)

## Public Zero-Axiom Theorems (`82`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L202`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L202) | `euclidDivMod_spec` | Zero-axiom Euclidean identity `d * q + r = n` and `r < d` for `d > 0`. |
| [`L227`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L227) | `GdsU16.toNat_lt` | — |
| [`L247`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L247) | `decodeBE16_encodeBE16` | **Theorem A.1**: Exact big-endian `UInt16` byte-pair round-trip (`decodeBE16 (encodeBE16 u) = u`). |
| [`L256`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L256) | `decodeBE16Nat_encodeBE16` | **Theorem A.1b**: Exact numeric inverse for `decodeBE16Nat (encodeBE16 u) = u.toNat`. |
| [`L286`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L286) | `decodeBE32_encodeBE32_append` | **Theorem A.2**: Exact big-endian 32-bit 4-byte stream round-trip with arbitrary suffix. |
| [`L299`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L299) | `decodeBE32_encodeBE32` | **Theorem A.3**: Exact big-endian 32-bit 4-byte standalone round-trip. |
| [`L306`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L306) | `encodeBE32_length` | Encoded length of `encodeBE32` is always 4 bytes. |
| [`L327`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L327) | `encodePointsBytes_length` | — |
| [`L338`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L338) | `decodePointsBytes_encodePointsBytes` | — |
| [`L394`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L394) | `gdsIsClosed_sound` | — |
| [`L420`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L420) | `natToGdsU16_toNat` | — |
| [`L435`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L435) | `natToGdsU16_isSome` | — |
| [`L531`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L531) | `decodeGdsXyRecord_encodeGdsXyRecord` | **Theorem A.4**: Arbitrary-polygon GDSII v6.0 `XY` record byte-stream round-trip, exact `4 + 8 * pts.length` byte length, and closure preservation. |
| [`L611`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L611) | `encodeGdsReal8Bytes_length` | **Theorem A.5**: Exact 8-byte length of `encodeGdsReal8Bytes`. |
| [`L618`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L618) | `decodeGdsReal8Bytes_encodeGdsReal8Bytes` | **Theorem A.6**: Exact bit-level round-trip for 8-byte Excess-64 base-16 GDSII `Real8`. |
| [`L739`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L739) | `evalGdsReal8_zero` | Any `GdsReal8` with zero mantissa evaluates exactly to `FieldLeanRat.zero`. |
| [`L774`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L774) | `evalGdsReal8_decode_encode_semantic_roundtrip` | Exact semantic round-trip: encoding a `GdsReal8` to 8 bytes and decoding preserves its exact IBM excess-64 rational value `evalGdsReal8`. |
| [`L782`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L782) | `evalGdsReal8_one` | Exact rational valuation of canonical `1.0` in GDSII `Real8` (`sign=0, exp=65, m0=0x10`, so `16 * 2^48 * 16^1 / 2^56 = 2^56 / 2^56 = 1`). |
| [`L798`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L798) | `evalGdsReal8_inv16` | Exact rational valuation of canonical `1/16` (`0.0625`, `sign=0, exp=64, m0=0x10`, so `16 * 2^48 * 16^0 / 2^56 = 2^52 / 2^56 = 1/16`). |
| [`L826`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L826) | `gdsReal8_normalized_zero_unique` | Uniqueness of normalized zero: any normalized `GdsReal8` with zero mantissa equals `GdsReal8.zero`. |
| [`L868`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L868) | `charToDigit` | **Theorem B.0**: Exact ASCII digit round-trip for all `d < 10`. |
| [`L1083`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1083) | `decodeNatDigits_emitNatAscii` | **Theorem B.1**: Constructive base-10 ASCII digit round-trip with arbitrary non-digit suffix. |
| [`L1162`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1162) | `parseGerberCmd_emitGerberCmd` | **Theorem B.1b**: Single-command RS-274X ASCII round-trip with arbitrary suffix. |
| [`L1256`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1256) | `parseGerberAsciiStream_emitGerberAsciiStream` | **Theorem B.2**: Full Gerber RS-274X ASCII character-stream emitter/parser round-trip. |
| [`L1262`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1262) | `gerber_closed_contour_zero_sliver` | **Theorem B.3**: Closed-contour zero-sliver theorem: the emitted start `D02*` and closing `D01*` ASCII tokens for identical `(x0, y0)` decode to the exact… |
| [`L1480`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1480) | `parseVerilogTokenStream_emitVerilogTokenStream` | **Theorem C.1**: Exact serializer-parser round-trip for synthesizable Verilog-2005 token streams. |
| [`L1522`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1522) | `active_guard_solder_mask_dam_width_bounds` | **Theorem D.1**: Active-guard solder-mask dam width refinement theorem. Actively consumes both `0 < e_mask` and `2 * e_mask < d_cu` to prove strictly positive… |
| [`L1564`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1564) | `active_guard_rc_interconnect_strict_delay_growth` | **Theorem D.2**: Active-guard RC interconnect positivity refinement theorem. Actively consumes `0 < R_drv`, `0 < C_int`, and `0 < C_pin` to prove strict… |
| [`L1676`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1676) | `gds_signed_xy_coord_roundtrip` | **Theorem E.1 (`gds_signed_xy_coord_roundtrip`)**: Exact zero-axiom two's-complement 32-bit big-endian GDSII signed coordinate round-trip for every… |
| [`L1771`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1771) | `parseIntAscii_rejects_neg_zero` | **Wave-3 Fix B**: `parseIntAscii` strictly rejects negative zero `"-0"`. |
| [`L1773`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1773) | `parseIntAscii_emitIntAscii` | — |
| [`L1818`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1818) | `gerber_signed_rs274x_cmd_roundtrip` | **Theorem E.2 (`gerber_signed_rs274x_cmd_roundtrip`)**: Exact zero-axiom signed Gerber RS-274X `X<±int>Y<±int>D0<1\|2\|3>*\n` command round-trip with… |
| [`L2049`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L2049) | `ediv_mod_spec` | — |
| [`L2054`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L2054) | `emod_lt` | — |
| [`L2089`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L2089) | `ediv_add_mul` | — |
| [`L2094`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L2094) | `emod_add_mul` | — |
| [`L2099`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L2099) | `emod_eq_of_lt` | — |
| [`L2368`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L2368) | `decodeGdsRect_rejects_unclosed_xy` | Malformed 5-point `BOUNDARY` records whose closing vertex `(x4, y4)` fails to return to `(x0, y0)` are strictly rejected (`none`) by `decodeGdsRect`. |
| [`L2643`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L2643) | `gdsii_bytes_roundtrip` | **Whole-Stream GDSII v6.0 Binary Round-Trip Theorem** (100% zero-axiom). |
| [`L3279`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3279) | `gerber_rs274x_roundtrip` | **Whole-File RS-274X Gerber Round-Trip Theorem** (100% zero-axiom). |
| [`L3324`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3324) | `gdsii_drc_preserved_after_binary_roundtrip` | **DRC Preservation After Full GDSII v6.0 Binary Round-Trip**: if `lib` satisfies `libDrcClear dMin lib`, then decoding the emitted GDSII byte stream recovers… |
| [`L3339`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3339) | `lvs_no_overlap_of_manhattan_spacing` | Same-layer geometric overlap implies `intervalGap1D = 0` in both axes. |
| [`L3434`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3434) | `lvs_no_sameLayer_short_of_drc` | — |
| [`L3440`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3440) | `lvs_tile_separation_sound` | Soundness of tile separation against same-layer shorting (via DRC gap). |
| [`L3553`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3553) | `lvsMultiLayerClean_implies_no_shorts_and_via_connected` | **Multi-Layer Via-Connected LVS Soundness Theorem** (0 axioms): Whenever `lvsMultiLayerClean rects vias = true`, the layout has: 1. Zero same-layer… |
| [`L3584`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3584) | `demo_gdsii_decoded_lvs_exact_recovery` | **End-to-End Demo GDSII Binary Round-Trip → Geometric LVS Exact Recovery** (100% zero-axiom). |
| [`L3840`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3840) | `rv32i_encode_decode_utype` | **RV32I U-Type (`LUI`/`AUIPC`) 32-Bit Binary Round-Trip** (0 axioms). |
| [`L3871`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3871) | `rv32i_encode_decode_itype` | **RV32I I-Type ALU (`ADDI`/`SLTI`/`SLTIU`/`XORI`/`ORI`/`ANDI`) Round-Trip** (0 axioms). |
| [`L3919`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3919) | `rv32i_encode_decode_rtype` | **RV32I R-Type (10 ops) 32-Bit Binary Round-Trip** (0 axioms). |
| [`L3997`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3997) | `rv32i_encode_decode_load` | **RV32I Load (`LB`/`LH`/`LW`/`LBU`/`LHU`) 32-Bit Binary Round-Trip** (0 axioms). |
| [`L4043`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4043) | `rv32i_encode_decode_store` | **RV32I Store (`SB`/`SH`/`SW`) 32-Bit Binary Round-Trip** (0 axioms). |
| [`L4108`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4108) | `rv32i_encode_decode_branch` | **RV32I B-Type (`BEQ`/`BNE`/`BLT`/`BGE`/`BLTU`/`BGEU`) Round-Trip** including immediate scrambling `[12\|10:5]` + `[4:1\|11]` (0 axioms). |
| [`L4238`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4238) | `rv32i_encode_decode_jal` | **RV32I J-Type (`JAL`) Round-Trip** including immediate scrambling `[20\|10:1\|11\|19:12]` (0 axioms). |
| [`L4445`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4445) | `rv32i_signed_vs_unsigned_branch_discrimination` | Signed vs. unsigned RV32I branch discrimination on `0xFFFFFFFF (-1)` vs. `0` (0 axioms). |
| [`L4453`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4453) | `evalBranchCond_blt_eq_not_bge` | Signed `.blt` is the exact boolean negation of `.bge` for all 32-bit operands (0 axioms). |
| [`L4531`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4531) | `rv32i_sub_add_cancel32` | Bottom-up 32-bit add/subtract cancellation: `(a + b) - b ≡ a (mod 2^32)` (0 axioms). |
| [`L4576`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4576) | `rv32i_xor_self_zero32` | Self-XOR cancellation: `a xor a = 0` for all 32-bit operands (0 axioms). |
| [`L4619`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4619) | `rv32i_sra_preserves_sign_bit` | Arithmetic right shift (`sra32`) preserves the two's-complement sign bit for all shift amounts (0 axioms). |
| [`L4662`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4662) | `mem_half_write_read_exact` | **Store-to-Load Halfword Memory Consistency Theorem** (0 axioms, 32-bit wraparound safe). |
| [`L4676`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4676) | `mem_byte_signed_lb_roundtrip` | **Signed Byte Store-to-Load (`sb`/`lb`) Round-Trip Theorem** (0 axioms). |
| [`L4682`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4682) | `stepArchRv32i_x0_zero` | `x0` hardwired-zero invariant preserved by every RV32I instruction (0 axioms). |
| [`L4704`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4704) | `rv32i_store_to_load_word_consistent` | **Store-to-Load Word Memory Consistency Theorem** (0 axioms). |
| [`L4853`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4853) | `pipe_load_use_stall_preserves_drain` | **Load-Use Stall Preserves Architectural Drain Semantics** (0 axioms). |
| [`L4878`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4878) | `pipe_taken_branch_flushes_wrong_path` | **Taken-Branch / Jump Flush Discards Wrong-Path Instruction and Redirects to Latched-PC Target** (0 axioms). |
| [`L5077`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5077) | `rv32i_alu_to_alu_forwarding_matches_sequential` | **Zero-Stall Back-to-Back ALU-to-ALU Forwarding Equivalence Theorem (with live MEM/WB override)** (0 axioms): Forwarding the result of `op1 rd1, rs1, rs2`… |
| [`L5111`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5111) | `rv32i_dual_hazard_exmem_and_memwb_priority_forwarding_matches_sequential` | **Full 3-Instruction Dual-Hazard Forwarding Equivalence Theorem (`EX/MEM` + `MEM/WB` + `x0`)** (0 axioms): For any three back-to-back R-type instructions… |
| [`L5154`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5154) | `wrap32_idem` | Idempotence of 32-bit modular wraparound `wrap32 (wrap32 x) = wrap32 x` (0 axioms). |
| [`L5162`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5162) | `rv32i_auipc_lui_wrap32_overflow_safe` | **`LUI` / `AUIPC` 32-Bit Modular Overflow Safety Theorem** (0 axioms): Executing `.uType .lui` or `.uType .auipc` explicitly wraps `imm20 * 2^12` and… |
| [`L5376`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5376) | `stepForwardPipe_alu_chain_matches_arch` | **Unified 5-Stage Data-Forwarding Pipeline Cycle-Step Equivalence Theorem** (0 axioms): For any 3-instruction R-type hazard chain `I1` (in `MEM/WB`), `I2` (in… |
| [`L5514`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5514) | `stepForwardPipe_load_use_hazard_matches_arch` | **5-Stage Load-Use Stall & WB-to-EX Forwarding Equivalence Theorem** (0 axioms): For any load instruction `I1 = .load lop rd rsBase imm12` (`rd ≠ 0`) in… |
| [`L5678`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5678) | `rv32i_backward_jal_and_branch_signext_redirect` | **Sign-Extended Backward `JAL` (`imm21`) & Taken Branch (`imm13`) Redirect Theorem** (0 axioms): Certifies that negative 21-bit `JAL` (`-4 = 0x1FFFFC`… |
| [`L5785`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5785) | `encodeGdsTimestamp12_length` | — |
| [`L5801`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5801) | `decodeGdsTimestamp12_encode` | — |
| [`L5831`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5831) | `decodeGdsBgnRec_encode` | — |
| [`L5916`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5916) | `gdsii_general_polygon_stream_roundtrip` | Exact byte-level round-trip theorem for arbitrary closed `N`-vertex GDSII v6.0 polygons (`N ≥ 4`). |
| [`L5964`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5964) | `gerberCmd_bridge_roundtrip` | — |
| [`L6013`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L6013) | `decodeRv32iSysWord_encode_ecall` | — |
| [`L6016`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L6016) | `decodeRv32iSysWord_encode_ebreak` | — |
| [`L6040`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L6040) | `decodeRv32iSysWord_encode_fence` | — |
| [`L6209`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L6209) | `resolveMemLoadWithForward_hit` | — |
| [`L6220`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L6220) | `resolveMemLoadWithForward_miss` | — |
| [`L6268`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L6268) | `runForwardPipeDrain_matches_stepArchList` | Inductive `N`-instruction register-file & pipeline-drain simulation theorem: for ANY arbitrary-length program `prog : List Rv32iFullInst` (of any length `N`)… |
