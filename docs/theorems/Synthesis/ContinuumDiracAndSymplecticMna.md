# `FieldLean.Synthesis.ContinuumDiracAndSymplecticMna`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Synthesis/ContinuumDiracAndSymplecticMna.lean`](../../../FieldLean/Synthesis/ContinuumDiracAndSymplecticMna.lean)
- **Verified Metrics:** `1,402` lines · `13` public theorems · `3` private theorems · `22` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Weil-Jet Divider Drift, Continuum `CauchyReal` RC Decay, Symplectic MNA & Courant–Dirac Two-Ports Zero-axiom (`0` axioms) cross-domain synthesis uniting second-order Weil-jet homographic thermal drift cancellation, constructive `CauchyReal` RC relaxation, symmetric-matrix implicit-midpoint MNA Dahlquist G-stability, and symplectic two-port Courant–Dirac…

## Public Zero-Axiom Theorems (`13`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L129`](../../../FieldLean/Synthesis/ContinuumDiracAndSymplecticMna.lean#L129) | `weil_jet2_reciprocal_quotient_sensitivity` | Exact second-order Weil-jet local-ring reciprocal law, Wronskian quotient sensitivity expansion, and common-unit factor cancellation in… |
| [`L267`](../../../FieldLean/Synthesis/ContinuumDiracAndSymplecticMna.lean#L267) | `homographic_divider_jet2_differential_sensitivity` | Exact zeroth-, first-, and second-order differential sensitivity of the homographic regulator feedback divider `V_out(R_t, R_b) = V_ref * (1 + R_t / R_b)` on… |
| [`L333`](../../../FieldLean/Synthesis/ContinuumDiracAndSymplecticMna.lean#L333) | `homographic_divider_jet2_common_drift_invariance` | Exact second-order common-mode thermal-drift cancellation (`d1 = 0 ∧ d2 = 0`) for the homographic regulator feedback divider… |
| [`L424`](../../../FieldLean/Synthesis/ContinuumDiracAndSymplecticMna.lean#L424) | `realExp_neg_lnPos_inv` | Reciprocal exponential-logarithm decay identity `exp(-ln q) ≈ᵣ 1 / q` on `(0, ∞)`. |
| [`L431`](../../../FieldLean/Synthesis/ContinuumDiracAndSymplecticMna.lean#L431) | `realExp_neg_lnPos_two_half` | Half-decay (`exp(-ln 2) ≈ᵣ 1/2`) and complementary half-charge (`1 - exp(-ln 2) ≈ᵣ 1/2`) at `ln 2`. |
| [`L456`](../../../FieldLean/Synthesis/ContinuumDiracAndSymplecticMna.lean#L456) | `rc_normalized_decay_at_ln_ratio` | Constructive continuum RC relaxation timing, rational-threshold capacitive droop, and CMOS 555 `(1/3 V_dd, 2/3 V_dd)` comparator window law over `CauchyReal`. |
| [`L609`](../../../FieldLean/Synthesis/ContinuumDiracAndSymplecticMna.lean#L609) | `mnaSymMat_quadForm_midpoint_polarization` | Symmetric-matrix bilinear self-adjointness and quadratic-form midpoint polarization. |
| [`L759`](../../../FieldLean/Synthesis/ContinuumDiracAndSymplecticMna.lean#L759) | `linearMnaMidpoint_symplectic_energy_balance` | Exact algebraic and symplectic discrete energy balance for the implicit midpoint rule on linear-capacitance MNA systems `C dx/dt + (J + G) x = u`. |
| [`L852`](../../../FieldLean/Synthesis/ContinuumDiracAndSymplecticMna.lean#L852) | `linearMnaMidpoint_unconditional_passivity_and_g_stability` | Unconditional discrete passivity, A-stability, and Dahlquist G-stability of the implicit midpoint rule on passive linear-capacitance MNA systems for arbitrary… |
| [`L1197`](../../../FieldLean/Synthesis/ContinuumDiracAndSymplecticMna.lean#L1197) | `uDirac_transformer_and_gyrator_isotropic` | Ideal transformer and symplectic gyrator isotropic power-orthogonality over any `USetoidCommRing R`. |
| [`L1218`](../../../FieldLean/Synthesis/ContinuumDiracAndSymplecticMna.lean#L1218) | `uDirac_cascade_and_parallel_preserve_isotropy` | Cascade and parallel closure of isotropic Courant–Dirac two-ports over any `USetoidCommRing R`. |
| [`L1250`](../../../FieldLean/Synthesis/ContinuumDiracAndSymplecticMna.lean#L1250) | `uDirac_symplectic_twoport_interconnection_conservation` | Symplectic two-port interconnection algebra, Tellegen double-gyrator transformer duality, and functorial `URingHom` power conservation. |
| [`L1379`](../../../FieldLean/Synthesis/ContinuumDiracAndSymplecticMna.lean#L1379) | `uDirac_nonOrderedField_and_continuum_twoport_balance` | Simultaneous specialization of 2-port Courant–Dirac power conservation to discrete `[NonOrderedField F]` (`e1 * f1 + e2 * f2 = 0`) and continuum `CauchyReal`. |
