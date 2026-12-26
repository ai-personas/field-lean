# `FieldLean.Hardware.GdsiiGerberVerilogCodecs`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean)
- **Verified Metrics:** `6,148` lines · `90` public theorems · `113` private theorems · `251` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/hardware_verified_sky130_gdsii_compiler_and_rv32i_pipeline.tex) · [GDSII/Gerber Round-Trip Oracle](../../../verification/simulator/checks/check_lean_gds_gerber_roundtrip.py)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean Concrete Hardware Foundry Serialization (`HardwareSerialization.lean`) Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`), purely constructive byte-level, character-level, and token-level hardware foundry emitters, parsers, and round-trip proofs: - **Part A**: Binary GDSII v6.0 Byte Stream (`List UInt8`)

## Public Zero-Axiom Theorems (`90`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L146`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L146) | `euclidDivMod_spec` | Zero-axiom Euclidean identity `d * q + r = n` and `r < d` for `d > 0`. |
| [`L171`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L171) | `GdsU16.toNat_lt` | — |
| [`L191`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L191) | `decodeBE16_encodeBE16` | **Theorem A.1**: Exact big-endian `UInt16` byte-pair round-trip (`decodeBE16 (encodeBE16 u) = u`). |
| [`L200`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L200) | `decodeBE16Nat_encodeBE16` | **Theorem A.1b**: Exact numeric inverse for `decodeBE16Nat (encodeBE16 u) = u.toNat`. |
| [`L230`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L230) | `decodeBE32_encodeBE32_append` | **Theorem A.2**: Exact big-endian 32-bit 4-byte stream round-trip with arbitrary suffix. |
| [`L243`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L243) | `decodeBE32_encodeBE32` | **Theorem A.3**: Exact big-endian 32-bit 4-byte standalone round-trip. |
| [`L250`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L250) | `encodeBE32_length` | Encoded length of `encodeBE32` is always 4 bytes. |
| [`L271`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L271) | `encodePointsBytes_length` | — |
| [`L282`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L282) | `decodePointsBytes_encodePointsBytes` | — |
| [`L338`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L338) | `gdsIsClosed_sound` | — |
| [`L364`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L364) | `natToGdsU16_toNat` | — |
| [`L379`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L379) | `natToGdsU16_isSome` | — |
| [`L475`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L475) | `decodeGdsXyRecord_encodeGdsXyRecord` | **Theorem A.4**: Arbitrary-polygon GDSII v6.0 `XY` record byte-stream round-trip, exact `4 + 8 * pts.length` byte length, and closure preservation. |
| [`L555`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L555) | `encodeGdsReal8Bytes_length` | **Theorem A.5**: Exact 8-byte length of `encodeGdsReal8Bytes`. |
| [`L562`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L562) | `decodeGdsReal8Bytes_encodeGdsReal8Bytes` | **Theorem A.6**: Exact bit-level round-trip for 8-byte Excess-64 base-16 GDSII `Real8`. |
| [`L680`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L680) | `evalGdsReal8_zero` | Any `GdsReal8` with zero mantissa evaluates exactly to `FieldLeanRat.zero`. |
| [`L715`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L715) | `evalGdsReal8_decode_encode_semantic_roundtrip` | Exact semantic round-trip: encoding a `GdsReal8` to 8 bytes and decoding preserves its exact IBM excess-64 rational value `evalGdsReal8`. |
| [`L723`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L723) | `evalGdsReal8_one` | Exact rational valuation of canonical `1.0` in GDSII `Real8` (`sign=0, exp=65, m0=0x10`, so `16 * 2^48 * 16^1 / 2^56 = 2^56 / 2^56 = 1`). |
| [`L739`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L739) | `evalGdsReal8_inv16` | Exact rational valuation of canonical `1/16` (`0.0625`, `sign=0, exp=64, m0=0x10`, so `16 * 2^48 * 16^0 / 2^56 = 2^52 / 2^56 = 1/16`). |
| [`L767`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L767) | `gdsReal8_normalized_zero_unique` | Uniqueness of normalized zero: any normalized `GdsReal8` with zero mantissa equals `GdsReal8.zero`. |
| [`L809`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L809) | `charToDigit` | **Theorem B.0**: Exact ASCII digit round-trip for all `d < 10`. |
| [`L1024`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1024) | `decodeNatDigits_emitNatAscii` | **Theorem B.1**: Constructive base-10 ASCII digit round-trip with arbitrary non-digit suffix. |
| [`L1103`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1103) | `parseGerberCmd_emitGerberCmd` | **Theorem B.1b**: Single-command RS-274X ASCII round-trip with arbitrary suffix. |
| [`L1197`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1197) | `parseGerberAsciiStream_emitGerberAsciiStream` | **Theorem B.2**: Full Gerber RS-274X ASCII character-stream emitter/parser round-trip. |
| [`L1203`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1203) | `gerber_closed_contour_zero_sliver` | **Theorem B.3**: Closed-contour zero-sliver theorem: the emitted start `D02*` and closing `D01*` ASCII tokens for identical `(x0, y0)` decode to the exact… |
| [`L1421`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1421) | `parseVerilogTokenStream_emitVerilogTokenStream` | **Theorem C.1**: Exact serializer-parser round-trip for synthesizable Verilog-2005 token streams. |
| [`L1453`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1453) | `active_guard_solder_mask_dam_width_bounds` | **Theorem D.1**: Active-guard solder-mask dam width refinement theorem. Actively consumes both `0 < e_mask` and `2 * e_mask < d_cu` to prove strictly positive… |
| [`L1495`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1495) | `active_guard_rc_interconnect_strict_delay_growth` | **Theorem D.2**: Active-guard RC interconnect positivity refinement theorem. Actively consumes `0 < R_drv`, `0 < C_int`, and `0 < C_pin` to prove strict… |
| [`L1596`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1596) | `gds_signed_xy_coord_roundtrip` | **Theorem E.1 (`gds_signed_xy_coord_roundtrip`)**: Exact zero-axiom two's-complement 32-bit big-endian GDSII signed coordinate round-trip for every… |
| [`L1691`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1691) | `parseIntAscii_rejects_neg_zero` | **Wave-3 Fix B**: `parseIntAscii` strictly rejects negative zero `"-0"`. |
| [`L1693`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1693) | `parseIntAscii_emitIntAscii` | — |
| [`L1738`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1738) | `gerber_signed_rs274x_cmd_roundtrip` | **Theorem E.2 (`gerber_signed_rs274x_cmd_roundtrip`)**: Exact zero-axiom signed Gerber RS-274X `X<±int>Y<±int>D0<1\|2\|3>*\n` command round-trip with… |
| [`L1835`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1835) | `shared_84_z_list_append_nil` | — |
| [`L1840`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1840) | `shared_229_z_list_length_append` | — |
| [`L1856`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1856) | `shared_642_z_nat_ne_beq_false` | — |
| [`L1915`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1915) | `ediv_mod_spec` | — |
| [`L1920`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1920) | `emod_lt` | — |
| [`L1955`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1955) | `ediv_add_mul` | — |
| [`L1960`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1960) | `emod_add_mul` | — |
| [`L1965`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L1965) | `emod_eq_of_lt` | — |
| [`L2022`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L2022) | `shared_996_decodeU32BE_encodeU32BE` | — |
| [`L2117`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L2117) | `shared_913_map_charOfNat_toNat` | — |
| [`L2125`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L2125) | `shared_457_map_charToNat_len` | — |
| [`L2128`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L2128) | `shared_461_z_four_add_sub_four` | — |
| [`L2231`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L2231) | `decodeGdsRect_rejects_unclosed_xy` | Malformed 5-point `BOUNDARY` records whose closing vertex `(x4, y4)` fails to return to `(x0, y0)` are strictly rejected (`none`) by `decodeGdsRect`. |
| [`L2506`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L2506) | `gdsii_bytes_roundtrip` | **Whole-Stream GDSII v6.0 Binary Round-Trip Theorem** (100% zero-axiom). |
| [`L3105`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3105) | `gerber_rs274x_roundtrip` | **Whole-File RS-274X Gerber Round-Trip Theorem** (100% zero-axiom). |
| [`L3150`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3150) | `gdsii_drc_preserved_after_binary_roundtrip` | **DRC Preservation After Full GDSII v6.0 Binary Round-Trip**: if `lib` satisfies `libDrcClear dMin lib`, then decoding the emitted GDSII byte stream recovers… |
| [`L3165`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3165) | `lvs_no_overlap_of_manhattan_spacing` | Same-layer geometric overlap implies `intervalGap1D = 0` in both axes. |
| [`L3260`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3260) | `lvs_no_sameLayer_short_of_drc` | — |
| [`L3266`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3266) | `lvs_tile_separation_sound` | Soundness of tile separation against same-layer shorting (via DRC gap). |
| [`L3372`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3372) | `lvsMultiLayerClean_implies_no_shorts_and_via_connected` | **Multi-Layer Via-Connected LVS Soundness Theorem** (0 axioms): Whenever `lvsMultiLayerClean rects vias = true`, the layout has: 1. Zero same-layer… |
| [`L3403`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3403) | `demo_gdsii_decoded_lvs_exact_recovery` | **End-to-End Demo GDSII Binary Round-Trip → Geometric LVS Exact Recovery** (100% zero-axiom). |
| [`L3659`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3659) | `rv32i_encode_decode_utype` | **RV32I U-Type (`LUI`/`AUIPC`) 32-Bit Binary Round-Trip** (0 axioms). |
| [`L3690`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3690) | `rv32i_encode_decode_itype` | **RV32I I-Type ALU (`ADDI`/`SLTI`/`SLTIU`/`XORI`/`ORI`/`ANDI`) Round-Trip** (0 axioms). |
| [`L3738`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3738) | `rv32i_encode_decode_rtype` | **RV32I R-Type (10 ops) 32-Bit Binary Round-Trip** (0 axioms). |
| [`L3816`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3816) | `rv32i_encode_decode_load` | **RV32I Load (`LB`/`LH`/`LW`/`LBU`/`LHU`) 32-Bit Binary Round-Trip** (0 axioms). |
| [`L3862`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3862) | `rv32i_encode_decode_store` | **RV32I Store (`SB`/`SH`/`SW`) 32-Bit Binary Round-Trip** (0 axioms). |
| [`L3927`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L3927) | `rv32i_encode_decode_branch` | **RV32I B-Type (`BEQ`/`BNE`/`BLT`/`BGE`/`BLTU`/`BGEU`) Round-Trip** including immediate scrambling `[12\|10:5]` + `[4:1\|11]` (0 axioms). |
| [`L4057`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4057) | `rv32i_encode_decode_jal` | **RV32I J-Type (`JAL`) Round-Trip** including immediate scrambling `[20\|10:1\|11\|19:12]` (0 axioms). |
| [`L4264`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4264) | `rv32i_signed_vs_unsigned_branch_discrimination` | Signed vs. unsigned RV32I branch discrimination on `0xFFFFFFFF (-1)` vs. `0` (0 axioms). |
| [`L4272`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4272) | `evalBranchCond_blt_eq_not_bge` | Signed `.blt` is the exact boolean negation of `.bge` for all 32-bit operands (0 axioms). |
| [`L4350`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4350) | `rv32i_sub_add_cancel32` | Bottom-up 32-bit add/subtract cancellation: `(a + b) - b ≡ a (mod 2^32)` (0 axioms). |
| [`L4395`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4395) | `rv32i_xor_self_zero32` | Self-XOR cancellation: `a xor a = 0` for all 32-bit operands (0 axioms). |
| [`L4438`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4438) | `rv32i_sra_preserves_sign_bit` | Arithmetic right shift (`sra32`) preserves the two's-complement sign bit for all shift amounts (0 axioms). |
| [`L4443`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4443) | `_root_.AxiomaticCircuits.VerifiedFoundry.wrap32_idem` | — |
| [`L4481`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4481) | `mem_half_write_read_exact` | **Store-to-Load Halfword Memory Consistency Theorem** (0 axioms, 32-bit wraparound safe). |
| [`L4495`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4495) | `mem_byte_signed_lb_roundtrip` | **Signed Byte Store-to-Load (`sb`/`lb`) Round-Trip Theorem** (0 axioms). |
| [`L4501`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4501) | `stepArchRv32i_x0_zero` | `x0` hardwired-zero invariant preserved by every RV32I instruction (0 axioms). |
| [`L4523`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4523) | `rv32i_store_to_load_word_consistent` | **Store-to-Load Word Memory Consistency Theorem** (0 axioms). |
| [`L4672`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4672) | `pipe_load_use_stall_preserves_drain` | **Load-Use Stall Preserves Architectural Drain Semantics** (0 axioms). |
| [`L4697`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4697) | `pipe_taken_branch_flushes_wrong_path` | **Taken-Branch / Jump Flush Discards Wrong-Path Instruction and Redirects to Latched-PC Target** (0 axioms). |
| [`L4896`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4896) | `rv32i_alu_to_alu_forwarding_matches_sequential` | **Zero-Stall Back-to-Back ALU-to-ALU Forwarding Equivalence Theorem (with live MEM/WB override)** (0 axioms): Forwarding the result of `op1 rd1, rs1, rs2`… |
| [`L4930`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4930) | `rv32i_dual_hazard_exmem_and_memwb_priority_forwarding_matches_sequential` | **Full 3-Instruction Dual-Hazard Forwarding Equivalence Theorem (`EX/MEM` + `MEM/WB` + `x0`)** (0 axioms): For any three back-to-back R-type instructions… |
| [`L4977`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L4977) | `rv32i_auipc_lui_wrap32_overflow_safe` | **`LUI` / `AUIPC` 32-Bit Modular Overflow Safety Theorem** (0 axioms): Executing `.uType .lui` or `.uType .auipc` explicitly wraps `imm20 * 2^12` and… |
| [`L5191`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5191) | `stepForwardPipe_alu_chain_matches_arch` | **Unified 5-Stage Data-Forwarding Pipeline Cycle-Step Equivalence Theorem** (0 axioms): For any 3-instruction R-type hazard chain `I1` (in `MEM/WB`), `I2` (in… |
| [`L5329`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5329) | `stepForwardPipe_load_use_hazard_matches_arch` | **5-Stage Load-Use Stall & WB-to-EX Forwarding Equivalence Theorem** (0 axioms): For any load instruction `I1 = .load lop rd rsBase imm12` (`rd ≠ 0`) in… |
| [`L5493`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5493) | `rv32i_backward_jal_and_branch_signext_redirect` | **Sign-Extended Backward `JAL` (`imm21`) & Taken Branch (`imm13`) Redirect Theorem** (0 axioms): Certifies that negative 21-bit `JAL` (`-4 = 0x1FFFFC`… |
| [`L5600`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5600) | `encodeGdsTimestamp12_length` | — |
| [`L5610`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5610) | `decodeGdsTimestamp12_encode` | — |
| [`L5637`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5637) | `decodeGdsBgnRec_encode` | — |
| [`L5722`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5722) | `gdsii_general_polygon_stream_roundtrip` | Exact byte-level round-trip theorem for arbitrary closed `N`-vertex GDSII v6.0 polygons (`N ≥ 4`). |
| [`L5770`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5770) | `gerberCmd_bridge_roundtrip` | — |
| [`L5819`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5819) | `decodeRv32iSysWord_encode_ecall` | — |
| [`L5822`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5822) | `decodeRv32iSysWord_encode_ebreak` | — |
| [`L5841`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L5841) | `decodeRv32iSysWord_encode_fence` | — |
| [`L6010`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L6010) | `resolveMemLoadWithForward_hit` | — |
| [`L6021`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L6021) | `resolveMemLoadWithForward_miss` | — |
| [`L6069`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L6069) | `runForwardPipeDrain_matches_stepArchList` | Inductive `N`-instruction register-file & pipeline-drain simulation theorem: for ANY arbitrary-length program `prog : List Rv32iFullInst` (of any length `N`)… |
| [`L6142`](../../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean#L6142) | `shared_736_biomed_wrap32_eq_of_lt` | — |
