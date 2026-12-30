# `FieldLean.Algebra.SetoidCategoriesPadicAndSpinRotors`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean)
- **Verified Metrics:** `1,386` lines · `30` public theorems · `2` private theorems · `43` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Setoid Categories, Karoubi Splittings, Comaximal CRT, Galois Frobenius, Spin(3), Tropical, p-Adic & Ring Normalizer Foundations Zero-axiom constructive algebraic and categorical theorems spanning Setoid adjoint preservation, Karoubi split-idempotent universal factorizations, Vandermonde binomial convolution, comaximal ideal Chinese Remainder isomorphisms…

## Public Zero-Axiom Theorems (`30`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L38`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L38) | `uRightAdjoint_preserves_isUMono_and_isomorphisms` | Right adjoints in any Setoid-enriched `UAdjunction` preserve monomorphisms (`IsUMono`), and every `UFunctor` preserves constructive isomorphisms (`UIso`). |
| [`L74`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L74) | `uLeftAdjoint_preserves_isUEpi_and_faithful_unit_mono` | Left adjoints in any Setoid-enriched `UAdjunction` preserve epimorphisms (`IsUEpi`), and the left adjoint `F` is faithful if and only if every unit component… |
| [`L140`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L140) | `uSplitMono_and_uSplitEpi_cancellation_and_iso_criterion.` | Cancellation and balanced-splitting isomorphism criterion for `USplitPair C s r`: section `s` is monic, retraction `r` is epic (via Rule 4 `OppositeUCat`… |
| [`L177`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L177) | `uSplitPair_induces_karoubi_idempotent_and_unique_splitting_iso.` | Karoubi idempotent generation and canonical retract uniqueness for `USplitPair`: `(s1, r1)` induces an idempotent `e = r1 ≫ s1 : B ⟶ B` absorbing `s1` and… |
| [`L236`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L236) | `uChoose_pascal_symmetry_and_row_power_two_sum` | Pascal binomial boundary values, reflection symmetry, and `2^n` row-sum identity. |
| [`L288`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L288) | `uChoose_absorption_and_vandermonde_convolution` | Binomial absorption law `(k+1) C(n+1, k+1) = (n+1) C(n, k)` and Chu–Vandermonde convolution. |
| [`L376`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L376) | `uComaximalIdeals_intersection_equals_product_and_crt_surjective` | Comaximal CRT lift congruences `x ≡ a (mod I)`, `x ≡ b (mod J)` and `I ∩ J ⊆ I · J`. |
| [`L441`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L441) | `uQuotientRing_comaximal_chinese_remainder_ring_iso` | Chinese Remainder `SetoidIso` + bidirectional `URingHom` between `R / (I ∩ J)` and `(R / I) × (R / J)`. |
| [`L464`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L464) | `ugf4_frobenius_square_conjugation_and_multiplicative_order_three` | On `UGF4`, Frobenius squaring equals Galois conjugation, is an involutive automorphism, and `ω³ ≈ 1`. |
| [`L534`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L534) | `ugf9_frobenius_cube_conjugation_and_anisotropic_norm_zero_iff` | On `UGF9`, Frobenius cubing is `(a, b) ↦ (a, -b)`, is involutive, and `N(z) ≈ (a² + b², 0)` is anisotropic. |
| [`L638`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L638) | `uQuat_pure_clifford_anticommutator_and_square_neg_norm` | **Pure Quaternion Clifford Anticommutator & Negative-Norm Square (`Cl(0,3)` inside `ℍ(R)`)**: Pure 3-vectors satisfy `u · v + v · u ≈ (-2 · ⟨u, v⟩, 0, 0, 0)`… |
| [`L675`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L675) | `uQuat_conjugation_adjoint_preserves_pure_euclidean_normSq` | **Cayley–Hamilton Rotor Adjoint Action (`Spin(3) → SO(3)`) over any `USetoidCommRing R`**: For any `q` and pure `v` (`v.q0 ≈ 0`), `q · v · conj(q)` has… |
| [`L751`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L751) | `uTrop2x2MatMul_associative_idempotent_and_distributive` | — |
| [`L797`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L797) | `uTropNat_bellman_step_monotone_and_fixed_point_triangle_closure` | — |
| [`L860`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L860) | `uPadicInt_ultrametric_congruence_filtration_laws` | **p-Adic Ultrametric Congruence Filtration Laws**: `uPadicModEq p k` forms a descending chain of ring congruences on `ℤ_p` obeying strong ultrametricity… |
| [`L939`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L939) | `uPadicInt_isosceles_strict_valuation_principle` | **p-Adic Isosceles Strict Valuation Principle**: If `x ≡ 0 (mod p^(k+1))` while `y ≡ 0 (mod p^k)` and `¬ (y ≡ 0 (mod p^(k+1)))`, then `x + y ≡ 0 (mod p^k)`… |
| [`L970`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L970) | `uMatTrace_linear_transpose_and_cyclic_product_invariance` | **Universal Setoid Matrix Trace Linearity, Identity, Transpose & Cyclic Product Invariance**: Congruence, additivity, `Tr(I_n) ≈ n`, `Tr(Aᵀ) ≈ Tr(A)`, and… |
| [`L996`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L996) | `uMat_skewSymmetric_doubled_quadratic_form_vanishes` | **Universal Setoid Skew-Symmetric & Alternating Quadratic Form Vanishing** (characteristic-free): `⟨x, A x⟩ ≈ ⟨x, Aᵀ x⟩`, `Aᵀ ≈ -A → ⟨x, A x⟩ + ⟨x, A x⟩ ≈ 0`… |
| [`L1083`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L1083) | `univDagger_unitary_closure_under_comp_and_adjoint` | **Theorem DUG.1 (`univDagger_unitary_closure_under_comp_and_adjoint`)**: In any `UnivDaggerECat`, identities are unitary, unitaries are closed under… |
| [`L1124`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L1124) | `univDagger_isometry_preserves_inner_pairing_and_trace_conjugation` | **Theorem DUG.2 (`univDagger_isometry_preserves_inner_pairing_and_trace_conjugation`)**: Any isometry `v : X → Y` (`v ≫ v† ≈ id_X`) preserves dagger inner… |
| [`L1194`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L1194) | `uLinearPow_congr` | — |
| [`L1198`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L1198) | `uBinaryBitPow_congr` | — |
| [`L1206`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L1206) | `uLinearPow_add` | — |
| [`L1223`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L1223) | `uBinaryBitPow_equiv_uLinearPow` | `O(\|bits\|) = O(log e)` structural binary squaring equals `O(e)` linear power over `USetoidCommRing`. |
| [`L1251`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L1251) | `uHornerPolyEval_congr` | — |
| [`L1260`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L1260) | `uMonomialPowerSum_shift` | — |
| [`L1271`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L1271) | `uHornerPolyEval_equiv_monomialPowerSum` | `O(d)` Horner polynomial evaluation equals the explicit `O(d^2)` monomial-power sum in `whnf`. |
| [`L1279`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L1279) | `uMonomialPowerSum_zero_congr` | — |
| [`L1296`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L1296) | `uNormRing_zero_factor_shortCircuit_sound` | **Zero-Factor Short-Circuit Annihilation (`uNormRing_zero_factor_shortCircuit_sound`)**: If `e1` normalizes to the empty sparse polynomial `[]`, both… |
| [`L1349`](../../../FieldLean/Algebra/SetoidCategoriesPadicAndSpinRotors.lean#L1349) | `uNormRing_common_subexpr_let_sharing_sound` | **Factored DAG-Sharing Ring Reflection (`uNormRing_common_subexpr_let_sharing_sound`)**: If `uNormRing sub = uNormRing subReduced`, substituting `subReduced`… |
