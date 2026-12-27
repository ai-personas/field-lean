# `FieldLean.Synthesis.ContinuumEquivalence`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Synthesis/ContinuumEquivalence.lean`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean)
- **Verified Metrics:** `2,716` lines · `86` public theorems · `11` private theorems · `50` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

CANONICAL CARRIER EQUIVALENCE & TYPECLASS COHERENCE (`FieldLean.CanonicalEquivalence` — Issue #6 Resolution) Addresses typeclass carrier fragmentation across independent `[OrderedField F₁]`, `[OrderedField F₂]`, `[NonOrderedField K]`, `UniversalMath.TropNat`, and

## Public Zero-Axiom Theorems (`86`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L101`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L101) | `orderedFieldHom_map_neg` | Every `OrderedFieldHom` preserves negation: `f (-x) = -(f x)`. |
| [`L111`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L111) | `orderedFieldHom_map_sub` | Every `OrderedFieldHom` preserves subtraction: `f (x - y) = f x - f y`. |
| [`L117`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L117) | `orderedFieldHom_map_le` | Every `OrderedFieldHom` is weakly order-preserving: `x ≤ y → f x ≤ f y`. |
| [`L127`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L127) | `orderedFieldHom_injective` | Every `OrderedFieldHom` is strictly injective: `f x = f y → x = y`. |
| [`L144`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L144) | `orderedFieldHom_map_ne_zero` | Every `OrderedFieldHom` reflects and preserves non-zeroness: `x ≠ 0 → f x ≠ 0`. |
| [`L152`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L152) | `orderedFieldHom_map_inv` | Every `OrderedFieldHom` preserves multiplicative inverses for nonzero elements. |
| [`L164`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L164) | `orderedFieldHom_map_div` | Every `OrderedFieldHom` preserves division for nonzero denominators. |
| [`L171`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L171) | `orderedField_natCast_pos` | Every positive natural number casts to a strictly positive element in any `OrderedField`. |
| [`L176`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L176) | `orderedField_natCast_ne_zero` | Every positive natural number casts to a nonzero element in any `OrderedField`. |
| [`L182`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L182) | `orderedFieldHom_map_natCast` | Every `OrderedFieldHom` fixes the canonical embedding of every `Nat`. |
| [`L195`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L195) | `orderedFieldHom_map_rat` | Every `OrderedFieldHom` uniquely fixes every rational fraction `(natCast p - natCast q) / natCast d` (`0 < d`), proving canonical isomorphism of the prime… |
| [`L210`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L210) | `orderedFieldHom_unique_on_rat` | Uniqueness of the prime rational subfield embedding: any two `OrderedFieldHom F₁ F₂` agree identically on every rational fraction… |
| [`L251`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L251) | `orderedFieldHom_complex_map_conj` | The induced `ComplexExt` morphism preserves complex conjugation. |
| [`L258`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L258) | `orderedFieldHom_complex_map_normSq` | The induced `ComplexExt` morphism preserves `normSq`. |
| [`L267`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L267) | `orderedFieldHom_complex_map_ofReal` | The induced `ComplexExt` morphism commutes with `ofReal`. |
| [`L274`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L274) | `orderedFieldHom_complex_map_I` | The induced `ComplexExt` morphism fixes the imaginary unit `I`. |
| [`L280`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L280) | `orderedFieldHom_map_finSum` | Every `OrderedFieldHom` commutes with `finSum`. |
| [`L291`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L291) | `orderedFieldHom_map_dot` | Every `OrderedFieldHom` preserves the finite vector inner product `dot`. |
| [`L301`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L301) | `orderedFieldHom_map_coboundary` | Every `OrderedFieldHom` commutes with the graph `coboundary` operator on any `CircuitGraph V E`. |
| [`L317`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L317) | `orderedFieldHom_map_divergence` | Every `OrderedFieldHom` commutes with the graph `divergence` operator on any `CircuitGraph V E`. |
| [`L329`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L329) | `orderedFieldHom_preserves_tellegen_inner` | Every `OrderedFieldHom` preserves the Tellegen adjoint inner product `⟨δφ, i⟩ = ⟨φ, ∂i⟩` across independent `OrderedField` carriers on any `CircuitGraph V E`. |
| [`L358`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L358) | `orderedFieldHom_trop_coherence` | Naturality of `b09_tropNatToCots` under any `OrderedFieldHom F₁ F₂`. |
| [`L413`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L413) | `b09_tropNatToCots_semiring_coherence` | Full tropical semiring homomorphism coherence between `UniversalMath.TropNat` and `Module_186`'s `cotsCost_Tropical F`: preserves both tropical addition… |
| [`L432`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L432) | `b09_tropNatToCots_injective` | `b09_tropNatToCots` is globally injective across all finite and infinite elements of `TropNat` via characteristic-zero strict monotonicity of `univNatCast`. |
| [`L449`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L449) | `orderedFieldHom_preserves_cotsCost_tropAdd` | `orderedFieldHom_tropMap` preserves `cotsCost_tropAdd` (tropical multiplication / sequential cost). |
| [`L461`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L461) | `orderedFieldHom_preserves_cotsCost_tropMin` | `orderedFieldHom_tropMap` preserves `cotsCost_tropMin` (tropical addition / minimum-cost selection). |
| [`L502`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L502) | `fieldLeanRat_cots_compileStockFunctor_ground` | Concrete `FieldLeanRat` ground-model witness of `disc_cots_compileStockFunctor FieldLeanRat` at `R0 = 3`, `gain = 1/2`, `bomBudget = 1`: verifies… |
| [`L543`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L543) | `fieldLeanRat_cauer_three_halves_synthesis` | Concrete `FieldLeanRat` witness of `cots_cauer_continued_fraction_unit_stock_step_and_exact_rational_synthesis` for `[1, 2]` (`3/2`) and `[2, 1, 2]` (`8/3`)… |
| [`L569`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L569) | `fieldLeanRat_stern_brocot_mediant_witness` | Concrete `FieldLeanRat` witness of `cots_stern_brocot_mediant_monotonicity_and_determinant_unimodularity` for `1/2` and `2/3` yielding mediant `3/5` strictly… |
| [`L598`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L598) | `orderedFieldHom_sternBrocotMediant_eq` | Every `OrderedFieldHom F₁ F₂` strictly preserves `cotsCauer_sternBrocotMediant` whenever `b + d ≠ 0`. |
| [`L608`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L608) | `orderedFieldHom_cots_compileStockMap_eq` | Every `OrderedFieldHom F₁ F₂` commutes with `disc_cots_compileStockMap` for any non-degenerate specification (`R0 ≠ 0`, `s.gain ≠ 0`, `s.gain ≠ 1`). |
| [`L645`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L645) | `ratToRealSetoidHom_zero` | — |
| [`L648`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L648) | `ratToRealSetoidHom_one` | — |
| [`L651`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L651) | `ratToRealSetoidHom_add` | — |
| [`L657`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L657) | `ratToRealSetoidHom_mul` | — |
| [`L862`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L862) | `real_tellegen_coboundary_divergence_orthog` | **Exact `CauchyReal` Discrete Green–Gauss Adjoint Identity (Tellegen Orthogonality)**: For **ALL** node potentials `φ : Fin N → CauchyReal` and **ALL** branch… |
| [`L888`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L888) | `real_tellegen_kcl_zero` | **Genuine `CauchyReal` Tellegen KCL Power Orthogonality**: Under true node-wise Kirchhoff's Current Law (`∀ v, div i v ≈ᵣ 0`), allowing arbitrary non-zero… |
| [`L901`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L901) | `real_tellegen_nonzero_loop_current_witness` | **Non-Vacuous Circulating Triangle Loop Current Witness** on the 3-node, 3-edge directed cycle `0 → 1 → 2 → 0` with unit circulating loop current… |
| [`L1001`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1001) | `uCauchyReal_quant_equiv` | Quantitative Modulus Extraction from `x ≈ᵣ y` (`0 Classical.choice`): `x ≈ᵣ y` forces `\|x.seq n - y.seq n\| ≤ invSucc k` at every computable index… |
| [`L1221`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1221) | `quadSqrtD_nonneg` | — |
| [`L1225`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1225) | `quadSqrtD_mul_self` | — |
| [`L1244`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1244) | `quadExtRatToReal_zero` | — |
| [`L1253`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1253) | `quadExtRatToReal_one` | — |
| [`L1262`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1262) | `quadExtRatToReal_add` | — |
| [`L1276`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1276) | `quadExtRatToReal_mul` | — |
| [`L1312`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1312) | `quadExtRatToReal_neg` | — |
| [`L1326`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1326) | `quadExtRatToReal_sub` | — |
| [`L1334`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1334) | `quadExtRatToReal_ofBase` | — |
| [`L1462`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1462) | `quadExtRatToReal_le` | — |
| [`L1486`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1486) | `quadExtSqrt2ToReal_mul` | `quadExtSqrt2ToReal` preserves multiplication in `ℚ(√2)` up to `CauchyReal` setoid equivalence `≈ᵣ`. |
| [`L1491`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1491) | `quadExtSqrt2ToReal_hom` | `quadExtSqrt2ToReal` preserves `0`, `1`, addition, and multiplication up to `≈ᵣ`. |
| [`L1627`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1627) | `ofSmcOrdFieldHom_toSmcOrdFieldHom` | — |
| [`L1632`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1632) | `toSmcOrdFieldHom_ofSmcOrdFieldHom` | — |
| [`L1657`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1657) | `ofSmcFieldHom_toSmcFieldHom` | — |
| [`L1662`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1662) | `toSmcFieldHom_ofSmcFieldHom` | — |
| [`L1701`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1701) | `realCos_sub` | — |
| [`L1715`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1715) | `realSin_sub` | — |
| [`L1729`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1729) | `realCos_halfPi_sub` | — |
| [`L1741`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1741) | `realSin_halfPi_sub` | — |
| [`L1753`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1753) | `realCos_pi_sub` | — |
| [`L1765`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1765) | `realSin_pi_sub` | — |
| [`L1777`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1777) | `realCos_double` | — |
| [`L1805`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1805) | `realSin_double` | — |
| [`L1821`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1821) | `realSin_triple` | — |
| [`L1888`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1888) | `realCos_triple` | — |
| [`L1962`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1962) | `realCos_sin_pi_div_four` | Constructive power-series proof that **`cos(π/4) ≈ᵣ (1/2) · √2`** and **`sin(π/4) ≈ᵣ (1/2) · √2`**. |
| [`L2066`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2066) | `realCos_pi_div_four` | — |
| [`L2072`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2072) | `realSin_pi_div_four` | — |
| [`L2079`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2079) | `realSin_cos_pi_div_six` | Constructive power-series proof that **`sin(π/6) ≈ᵣ 1/2`** and **`cos(π/6) ≈ᵣ (1/2) · √3`**. |
| [`L2245`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2245) | `realSin_pi_div_six` | — |
| [`L2249`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2249) | `realCos_pi_div_six` | — |
| [`L2255`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2255) | `realPiDiv3_eq_halfPi_sub_piDiv6` | — |
| [`L2266`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2266) | `realCos_pi_div_three` | — |
| [`L2271`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2271) | `realSin_pi_div_three` | — |
| [`L2280`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2280) | `realCos_pi_div_five_and_two_pi_div_five` | Constructive power-series proof of **`cos(π/5) ≈ᵣ (1/4) · (1 + √5)`** (`36°`) and **`cos(2π/5) ≈ᵣ (1/4) · (√5 - 1)`** (`72°`). |
| [`L2504`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2504) | `realCos_pi_div_five` | — |
| [`L2513`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2513) | `realCos_two_pi_div_five` | — |
| [`L2527`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2527) | `quadExtRat2_sqrt2_eq_realSqrt_two` | **Exact Algebraic ↔ Continuum Power-Series Radical & Trigonometric Bridges**: `sqrt2`, `sqrt3`, `sqrt5`, `cos45`, `sin45`, `cos30`, `sin30`, `cos72`, and… |
| [`L2538`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2538) | `quadExtRat3_sqrt3_eq_realSqrt_three` | — |
| [`L2549`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2549) | `quadExtRat5_sqrt5_eq_realSqrt_five` | — |
| [`L2564`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2564) | `quadExtRat2_cos45_eq_realCos_pi_div_four` | — |
| [`L2578`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2578) | `quadExtRat2_sin45_eq_realSin_pi_div_four` | — |
| [`L2592`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2592) | `quadExtRat3_cos30_eq_realCos_pi_div_six` | — |
| [`L2606`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2606) | `quadExtRat3_sin30_eq_realSin_pi_div_six` | — |
| [`L2620`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2620) | `quadExtRat5_cos72_eq_realCos_two_pi_div_five` | — |
| [`L2637`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L2637) | `quadExtRat5_half_goldenPhi_eq_realCos_pi_div_five` | — |
