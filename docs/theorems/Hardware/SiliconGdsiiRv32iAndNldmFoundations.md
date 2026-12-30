# `FieldLean.Hardware.SiliconGdsiiRv32iAndNldmFoundations`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/SiliconGdsiiRv32iAndNldmFoundations.lean`](../../../FieldLean/Hardware/SiliconGdsiiRv32iAndNldmFoundations.lean)
- **Verified Metrics:** `999` lines · `14` public theorems · `0` private theorems · `34` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Silicon GDSII Real8, Signed Gerber FSLA33, Manhattan Channel Clique, RV32I & NLDM STA Foundations Zero-axiom constructive hardware foundations across RS-274X `FSLAX33Y33` signed fixed-decimal codecs, 2D Manhattan (`L1`) wirelength & monotone-trunk optimality, GDSII v6.0 Excess-64 base-16 `Real8` binary floating-point scaling, horizontal channel-routing…

## Public Zero-Axiom Theorems (`14`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L21`](../../../FieldLean/Hardware/SiliconGdsiiRv32iAndNldmFoundations.lean#L21) | `encodeFixedDecDigits_inj_below_pow10` | `encodeFixedDecDigits width` has exact length `width`, left inverse `decodeFixedDecDigits`, and injectivity `< 10^width`. |
| [`L80`](../../../FieldLean/Hardware/SiliconGdsiiRv32iAndNldmFoundations.lean#L80) | `signed_gerber_fsla33_roundtrip_and_negation_symmetry` | Exact RS-274X `FSLAX33Y33` signed 6-digit round-trip recovery and sign-negation reflection symmetry. |
| [`L135`](../../../FieldLean/Hardware/SiliconGdsiiRv32iAndNldmFoundations.lean#L135) | `manhattan_path_length_ge_endpoint_l1_distance` | `2D` Manhattan (`L1`) symmetry, triangle inequality, and multi-hop chain lower bound (`0` axioms). |
| [`L229`](../../../FieldLean/Hardware/SiliconGdsiiRv32iAndNldmFoundations.lean#L229) | `monotone_x_trunk_achieves_exact_span_wirelength` | Monotone X-trunk optimality (`0` detour overhead) and additive vertical escape decomposition (`0` axioms). |
| [`L338`](../../../FieldLean/Hardware/SiliconGdsiiRv32iAndNldmFoundations.lean#L338) | `gdsReal8_sign_flip_involution_and_magnitude_preservation` | GDSII v6.0 `Real8` sign-flip involution, zero-preservation, normalized byte-0 bit-7 toggle, and magnitude invariance. |
| [`L388`](../../../FieldLean/Hardware/SiliconGdsiiRv32iAndNldmFoundations.lean#L388) | `gdsReal8_exponent_step_base16_exact_scaling` | Incrementing the Excess-64 base-16 exponent by `k` scales integer and rational valuations by `16^k = 2^(4*k)` losslessly. |
| [`L448`](../../../FieldLean/Hardware/SiliconGdsiiRv32iAndNldmFoundations.lean#L448) | `column_stabbing_intervals_pairwise_overlap` | Closed horizontal intervals `[l1, r1]` and `[l2, r2]` (`l1 ≤ r1`, `l2 ≤ r2`) stabbing column `x` strictly overlap (`l1 ≤ r2 ∧ l2 ≤ r1`), forming a clique in… |
| [`L463`](../../../FieldLean/Hardware/SiliconGdsiiRv32iAndNldmFoundations.lean#L463) | `valid_track_coloring_injective_on_column_clique_and_density_bound` | Any valid non-overlapping track assignment `track : Fin N → Fin T` is strictly injective on intervals stabbing column `x`, proving the constructive pigeonhole… |
| [`L548`](../../../FieldLean/Hardware/SiliconGdsiiRv32iAndNldmFoundations.lean#L548) | `rv32i_signExt12_modular_value_characterization` | — |
| [`L592`](../../../FieldLean/Hardware/SiliconGdsiiRv32iAndNldmFoundations.lean#L592) | `rv32i_lui_addi_sign_compensated_constant_synthesis` | — |
| [`L720`](../../../FieldLean/Hardware/SiliconGdsiiRv32iAndNldmFoundations.lean#L720) | `rv32i_bitwise_not32_add_word_eq_all_ones_and_twos_complement` | RV32I 32-bit one's-complement and two's-complement negation theorem (`0` axioms). |
| [`L774`](../../../FieldLean/Hardware/SiliconGdsiiRv32iAndNldmFoundations.lean#L774) | `rv32i_signed_lt32_iff_msb_biased_unsigned_lt` | RV32I 32-bit signed comparison (`SLT` / `BLT`) MSB-bias equivalence theorem (`0` axioms). |
| [`L900`](../../../FieldLean/Hardware/SiliconGdsiiRv32iAndNldmFoundations.lean#L900) | `syncSta_nldm_weights_nonneg_and_partition_of_unity` | VLSI Liberty 2×2 NLDM bilinear basis partition of unity and unit-square weight bounds: weights sum identically to `1` on `F²` and satisfy `0 ≤ w_ij ≤ 1` on… |
| [`L936`](../../../FieldLean/Hardware/SiliconGdsiiRv32iAndNldmFoundations.lean#L936) | `syncSta_nldmBilinear_corner_convex_enclosure_and_monotonicity` | VLSI Liberty 2×2 NLDM bilinear corner convex-hull enclosure and 2D monotonicity: corners in `[dLo, dHi]` enclose `(u, v) ∈ [0, 1]²`, and nonnegative slopes… |
