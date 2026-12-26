# `FieldLean.Synthesis.ContinuumEquivalence`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Synthesis/ContinuumEquivalence.lean`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean)
- **Verified Metrics:** `1,349` lines · `46` public theorems · `26` private theorems · `30` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

CANONICAL CARRIER EQUIVALENCE & TYPECLASS COHERENCE (`FieldLean.CanonicalEquivalence` — Issue #6 Resolution) Addresses typeclass carrier fragmentation across independent `[OrderedField F₁]`, `[OrderedField F₂]`, `[NonOrderedField K]`, `UniversalMath.TropNat`, and

## Public Zero-Axiom Theorems (`46`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L100`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L100) | `orderedFieldHom_map_neg` | Every `OrderedFieldHom` preserves negation: `f (-x) = -(f x)`. |
| [`L110`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L110) | `orderedFieldHom_map_sub` | Every `OrderedFieldHom` preserves subtraction: `f (x - y) = f x - f y`. |
| [`L116`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L116) | `orderedFieldHom_map_le` | Every `OrderedFieldHom` is weakly order-preserving: `x ≤ y → f x ≤ f y`. |
| [`L126`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L126) | `orderedFieldHom_injective` | Every `OrderedFieldHom` is strictly injective: `f x = f y → x = y`. |
| [`L143`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L143) | `orderedFieldHom_map_ne_zero` | Every `OrderedFieldHom` reflects and preserves non-zeroness: `x ≠ 0 → f x ≠ 0`. |
| [`L151`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L151) | `orderedFieldHom_map_inv` | Every `OrderedFieldHom` preserves multiplicative inverses for nonzero elements. |
| [`L163`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L163) | `orderedFieldHom_map_div` | Every `OrderedFieldHom` preserves division for nonzero denominators. |
| [`L169`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L169) | `orderedField_natCast_strictMono` | `univNatCast` into any `OrderedField` is strictly monotone (characteristic 0). |
| [`L190`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L190) | `orderedField_natCast_pos` | Every positive natural number casts to a strictly positive element in any `OrderedField`. |
| [`L195`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L195) | `orderedField_natCast_ne_zero` | Every positive natural number casts to a nonzero element in any `OrderedField`. |
| [`L200`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L200) | `orderedField_natCast_injective` | `univNatCast` into any `OrderedField` is injective. |
| [`L217`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L217) | `orderedFieldHom_map_natCast` | Every `OrderedFieldHom` fixes the canonical embedding of every `Nat`. |
| [`L230`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L230) | `orderedFieldHom_map_rat` | Every `OrderedFieldHom` uniquely fixes every rational fraction `(natCast p - natCast q) / natCast d` (`0 < d`), proving canonical isomorphism of the prime… |
| [`L245`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L245) | `orderedFieldHom_unique_on_rat` | Uniqueness of the prime rational subfield embedding: any two `OrderedFieldHom F₁ F₂` agree identically on every rational fraction… |
| [`L286`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L286) | `orderedFieldHom_complex_map_conj` | The induced `ComplexExt` morphism preserves complex conjugation. |
| [`L293`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L293) | `orderedFieldHom_complex_map_normSq` | The induced `ComplexExt` morphism preserves `normSq`. |
| [`L302`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L302) | `orderedFieldHom_complex_map_ofReal` | The induced `ComplexExt` morphism commutes with `ofReal`. |
| [`L309`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L309) | `orderedFieldHom_complex_map_I` | The induced `ComplexExt` morphism fixes the imaginary unit `I`. |
| [`L315`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L315) | `orderedFieldHom_map_finSum` | Every `OrderedFieldHom` commutes with `finSum`. |
| [`L326`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L326) | `orderedFieldHom_map_dot` | Every `OrderedFieldHom` preserves the finite vector inner product `dot`. |
| [`L336`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L336) | `orderedFieldHom_map_coboundary` | Every `OrderedFieldHom` commutes with the graph `coboundary` operator on any `CircuitGraph V E`. |
| [`L352`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L352) | `orderedFieldHom_map_divergence` | Every `OrderedFieldHom` commutes with the graph `divergence` operator on any `CircuitGraph V E`. |
| [`L364`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L364) | `orderedFieldHom_preserves_tellegen_inner` | Every `OrderedFieldHom` preserves the Tellegen adjoint inner product `⟨δφ, i⟩ = ⟨φ, ∂i⟩` across independent `OrderedField` carriers on any `CircuitGraph V E`. |
| [`L393`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L393) | `orderedFieldHom_trop_coherence` | Naturality of `b09_tropNatToM186` under any `OrderedFieldHom F₁ F₂`. |
| [`L457`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L457) | `b09_tropNatToM186_semiring_coherence` | Full tropical semiring homomorphism coherence between `UniversalMath.TropNat` and `Module_186`'s `m186e_Tropical F`: preserves both tropical addition… |
| [`L476`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L476) | `b09_tropNatToM186_injective` | `b09_tropNatToM186` is globally injective across all finite and infinite elements of `TropNat` via characteristic-zero strict monotonicity of `univNatCast`. |
| [`L493`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L493) | `orderedFieldHom_preserves_m186e_tropAdd` | `orderedFieldHom_tropMap` preserves `m186e_tropAdd` (tropical multiplication / sequential cost). |
| [`L505`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L505) | `orderedFieldHom_preserves_m186e_tropMin` | `orderedFieldHom_tropMap` preserves `m186e_tropMin` (tropical addition / minimum-cost selection). |
| [`L546`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L546) | `fieldLeanRat_m186_compileStockFunctor_ground` | Concrete `FieldLeanRat` ground-model witness of `disc_m186_compileStockFunctor FieldLeanRat` at `R0 = 3`, `gain = 1/2`, `bomBudget = 1`: verifies… |
| [`L587`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L587) | `fieldLeanRat_cauer_three_halves_synthesis` | Concrete `FieldLeanRat` witness of `m186_cauer_continued_fraction_unit_stock_step_and_exact_rational_synthesis` for `[1, 2]` (`3/2`) and `[2, 1, 2]` (`8/3`)… |
| [`L613`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L613) | `fieldLeanRat_stern_brocot_mediant_witness` | Concrete `FieldLeanRat` witness of `m186_stern_brocot_mediant_monotonicity_and_determinant_unimodularity` for `1/2` and `2/3` yielding mediant `3/5` strictly… |
| [`L642`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L642) | `orderedFieldHom_sternBrocotMediant_eq` | Every `OrderedFieldHom F₁ F₂` strictly preserves `m186b_sternBrocotMediant` whenever `b + d ≠ 0`. |
| [`L652`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L652) | `orderedFieldHom_m186_compileStockMap_eq` | Every `OrderedFieldHom F₁ F₂` commutes with `disc_m186_compileStockMap` for any non-degenerate specification (`R0 ≠ 0`, `s.gain ≠ 0`, `s.gain ≠ 1`). |
| [`L689`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L689) | `ratToRealSetoidHom_zero` | — |
| [`L692`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L692) | `ratToRealSetoidHom_one` | — |
| [`L695`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L695) | `ratToRealSetoidHom_add` | — |
| [`L701`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L701) | `ratToRealSetoidHom_mul` | — |
| [`L968`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L968) | `real_tellegen_coboundary_divergence_orthog` | **Exact `CauchyReal` Discrete Green–Gauss Adjoint Identity (Tellegen Orthogonality)**: For **ALL** node potentials `φ : Fin N → CauchyReal` and **ALL** branch… |
| [`L994`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L994) | `real_tellegen_kcl_zero` | **Genuine `CauchyReal` Tellegen KCL Power Orthogonality**: Under true node-wise Kirchhoff's Current Law (`∀ v, div i v ≈ᵣ 0`), allowing arbitrary non-zero… |
| [`L1007`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1007) | `real_tellegen_nonzero_loop_current_witness` | **Non-Vacuous Circulating Triangle Loop Current Witness** on the 3-node, 3-edge directed cycle `0 → 1 → 2 → 0` with unit circulating loop current… |
| [`L1073`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1073) | `quadExtSqrt2ToReal_mul` | `quadExtSqrt2ToReal` preserves multiplication in `ℚ(√2)` up to `CauchyReal` setoid equivalence `≈ᵣ`. |
| [`L1131`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1131) | `quadExtSqrt2ToReal_hom` | `quadExtSqrt2ToReal` preserves `0`, `1`, addition, and multiplication up to `CauchyReal` setoid equivalence `≈ᵣ`. |
| [`L1290`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1290) | `ofM177OrdFieldHom_toM177OrdFieldHom` | — |
| [`L1295`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1295) | `toM177OrdFieldHom_ofM177OrdFieldHom` | — |
| [`L1320`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1320) | `ofM177FieldHom_toM177FieldHom` | — |
| [`L1325`](../../../FieldLean/Synthesis/ContinuumEquivalence.lean#L1325) | `toM177FieldHom_ofM177FieldHom` | — |
