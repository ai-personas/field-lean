# `FieldLean.Hardware.TurnkeyPcbaProofBasedPhysicsCertification`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean)
- **Verified Metrics:** `3,240` lines · `18` public theorems · `17` private theorems · `34` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Proof-Based Circuit Physics Certification, Lyapunov Transient Envelopes & Categorical Realization Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`) constructive, proof-first verification replacing empirical SPICE trial-and-error with universal (`∀`) mathematical certificates over arbitrary `[OrderedField F]`…

## Public Zero-Axiom Theorems (`18`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L59`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean#L59) | `PosInterval.mem_pos` | Every point inside a `PosInterval F` is strictly positive (`0` axioms). |
| [`L66`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean#L66) | `PosInterval.hi_pos` | Upper endpoint of a `PosInterval F` is strictly positive (`0` axioms). |
| [`L216`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean#L216) | `syncBuck_allCorner_ripple_and_ccm_nonSaturation_enclosure` | **Theorem TKP-P1 (`syncBuck_allCorner_ripple_and_ccm_nonSaturation_enclosure`)**: Universal all-corner power-electronics certification over ANY… |
| [`L301`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean#L301) | `syncBuck_exact_singleCorner_and_concave_ripple_enclosure` | **Theorem TKP-P1B (`syncBuck_exact_singleCorner_and_concave_ripple_enclosure`)**: Refines the decoupled 6D Buck ripple enclosure into two exact zero-calculus… |
| [`L517`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean#L517) | `buck_lyapunov_loadDump_overshoot_bound` | **Theorem TKP-P2A (`buck_lyapunov_loadDump_overshoot_bound`)**: Exact non-linear LC Lyapunov energy-conservation theorem for instantaneous load-dump overshoot… |
| [`L566`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean#L566) | `buck_loadStep_undershoot_monotone_allCorner_bound` | **Theorem TKP-P2B (`buck_loadStep_undershoot_monotone_allCorner_bound`)**: Universal continuous load-step undershoot envelope (`0` axioms): For EVERY… |
| [`L626`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean#L626) | `traceParasitic_rlc_criticalDamping_iff_and_fidelityWindow` | **Theorem TKP-P3 (`traceParasitic_rlc_criticalDamping_iff_and_fidelityWindow`)**: Pure proof-based resolution of post-layout trace parasitic damping (`0`… |
| [`L744`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean#L744) | `fr4_microstrip_shunt_fidelity_and_lowQ_window` | **Corollary TKP-P3B (`fr4_microstrip_shunt_fidelity_and_lowQ_window`)**: Over any `[OrderedField F]` (`0` axioms), choosing parallel trace damping `R_p` (such… |
| [`L796`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean#L796) | `seriesTraceRlc_criticalDamping_iff_and_parallel_conjugacy` | **Theorem TKP-P3C (`seriesTraceRlc_criticalDamping_iff_and_parallel_conjugacy`)**: Exact series-RLC copper trace damping characterization &… |
| [`L911`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean#L911) | `middlebrook_returnRatio_nyquist_nonEncirclement_and_peaking_bounds` | **Theorem TKP-P4 (`middlebrook_returnRatio_nyquist_nonEncirclement_and_peaking_bounds`)**: Exact algebraic Middlebrook minor-loop stability theorem over… |
| [`L1014`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean#L1014) | `middlebrook_sixDb_criterion_guarantees_bounded_interaction` | **Corollary TKP-P4B (`middlebrook_sixDb_criterion_guarantees_bounded_interaction`)**: Under Middlebrook's 6 dB criterion (`normSq T_m ≤ (1/2)²`), the cascaded… |
| [`L1108`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean#L1108) | `sallenKey_lp_hp_twinT_universal_response_and_bufferedCascade` | **Theorem TKP-P5 (`sallenKey_lp_hp_twinT_universal_response_and_bufferedCascade`)**: Universal all-frequency proof-based certification for ALL 3… |
| [`L1262`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean#L1262) | `cmos555_astable_vdd_invariance_and_tolerance_period_enclosure` | **Theorem TKP-P6 (`cmos555_astable_vdd_invariance_and_tolerance_period_enclosure`)**: Universal proof-based CMOS 555 relaxation-oscillator certification (`0`… |
| [`L1410`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean#L1410) | `electrothermal_banach_contraction_and_zero_runaway` | **Theorem TKP-P7 (`electrothermal_banach_contraction_and_zero_runaway`)**: Universal self-consistent positive-TCR electro-thermal stability theorem (`0`… |
| [`L1642`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean#L1642) | `pcbaProofBasedPhysics_core_ufunctor_coherence` | **Theorem TKP-P8 (`pcbaProofBasedPhysics_core_ufunctor_coherence`)**: `pcbaProofBasedPhysicsEFunctor` lifts via `smcToCoreUFunctor` into a… |
| [`L2095`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean#L2095) | `checkBoardProofBasedPhysicsBool_certifies_board_physics` | **Theorem TKP-P9 (`checkBoardProofBasedPhysicsBool_certifies_board_physics`)**: Polymorphic ALL-7 continuous-physics soundness certificate over ANY… |
| [`L2744`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean#L2744) | `checkBoardProofBasedPhysicsBool_certifies_buck_sat_and_extracted_trace_rlc` | **Theorem TKP-P9B (`checkBoardProofBasedPhysicsBool_certifies_buck_sat_and_extracted_trace_rlc`)**: Board-anchored continuous-domain proof-based physics… |
| [`L3207`](../../../FieldLean/Hardware/TurnkeyPcbaProofBasedPhysicsCertification.lean#L3207) | `routedBoard_complete_proofBased_signoff_closure` | **Theorem TKP-P10 (`routedBoard_complete_proofBased_signoff_closure`)**: Master connected proof-based physical & electrical closure over ANY `RoutedPcbaBoard`… |
