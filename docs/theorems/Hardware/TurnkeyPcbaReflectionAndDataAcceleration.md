# `FieldLean.Hardware.TurnkeyPcbaReflectionAndDataAcceleration`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaReflectionAndDataAcceleration.lean`](../../../FieldLean/Hardware/TurnkeyPcbaReflectionAndDataAcceleration.lean)
- **Verified Metrics:** `880` lines · `16` public theorems · `6` private theorems · `39` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey PCBA Kernel-Reflection Trees, Bitpacked SKU Words, Difference Lists & Witness-Vector Acceleration Zero-axiom constructive `whnf` build-time acceleration theorems for `O(N log N)` sorted `Nat` distinctness, logarithmic-depth balanced Boolean conjunction reflection trees, trailing-zero-stripped `CompactSkuWord` bitmasks, scalar-first short-circuit…

## Public Zero-Axiom Theorems (`16`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L135`](../../../FieldLean/Hardware/TurnkeyPcbaReflectionAndDataAcceleration.lean#L135) | `strictlyAscendingNatBool_implies_allDistinctNat` | Any `List Nat` passing `isStrictlyAscendingNatBool` has pairwise distinct elements (`0` axioms). |
| [`L140`](../../../FieldLean/Hardware/TurnkeyPcbaReflectionAndDataAcceleration.lean#L140) | `sortedNatStrictAdjacent_certifies_allDistinctNat` | Verifying `isStrictlyAscendingNatBool` on duplicate-preserving `sortNatAsc xs` certifies `allDistinctNat xs = true`. |
| [`L172`](../../../FieldLean/Hardware/TurnkeyPcbaReflectionAndDataAcceleration.lean#L172) | `pairConjStep_preserves_list_all_id` | Pairwise conjunction round soundness & strict ceiling-halving (`0` axioms). |
| [`L212`](../../../FieldLean/Hardware/TurnkeyPcbaReflectionAndDataAcceleration.lean#L212) | `evalBalancedBoolTree_eq_list_all_and_reflects.` | Logarithmic-depth balanced Boolean conjunction tree equivalence & reflection (`0` axioms). |
| [`L315`](../../../FieldLean/Hardware/TurnkeyPcbaReflectionAndDataAcceleration.lean#L315) | `compactBitMask_encode_decode_skuMaskEquiv` | Compact binary `CompactSkuWord` preserves bit queries, unions, and `skuMaskEquiv` (`0` axioms). |
| [`L365`](../../../FieldLean/Hardware/TurnkeyPcbaReflectionAndDataAcceleration.lean#L365) | `compactSkuWordFeederFee_eq_skuFeederFee` | `wordFeederFee` short-circuits in `O(1)` at `.zero` and equals `skuFeederFee` (`0` axioms). |
| [`L401`](../../../FieldLean/Hardware/TurnkeyPcbaReflectionAndDataAcceleration.lean#L401) | `scalarFirstSchematicIntegrity_eq_structuralIntegrity` | Scalar-first structural reordering preserves exact `Bool` equality with `checkSchematicStructuralIntegrityBool` (`0` axioms). |
| [`L449`](../../../FieldLean/Hardware/TurnkeyPcbaReflectionAndDataAcceleration.lean#L449) | `scalarFirstComplexValid_eq_complexSchemValid_and_filter_eq` | Scalar-first complex validity equals `checkComplexSchemValidWithCatalogBool` and preserves `List.filter` (`0` axioms). |
| [`L486`](../../../FieldLean/Hardware/TurnkeyPcbaReflectionAndDataAcceleration.lean#L486) | `dlistAppend_toList_homomorphism_and_snoc` | Zero-axiom difference-list `dlistToList` homomorphism for `dlistComp` and `O(1)` `dlistSnoc`. |
| [`L553`](../../../FieldLean/Hardware/TurnkeyPcbaReflectionAndDataAcceleration.lean#L553) | `tailRecConcatChunks_eq_foldr_append` | Zero-axiom equivalence between `O(1)`-stack `concatChunksTR` and `foldr` chunk append. |
| [`L592`](../../../FieldLean/Hardware/TurnkeyPcbaReflectionAndDataAcceleration.lean#L592) | `positionalWitnessLookup_certifies_list_any` | **Positional Witness Lookup Reflection (`0` axioms)**: `checkAtIdxBool xs idx p = true` (evaluating `p` **once**) certifies `xs.any p = true` and an explicit… |
| [`L650`](../../../FieldLean/Hardware/TurnkeyPcbaReflectionAndDataAcceleration.lean#L650) | `witnessIndexVector_certifies_all_catalog_membership` | **Positional Witness Vector `O(N)` All-Catalog-Membership Reflection (`0` axioms)**: Reduces `39 × 39 = 1,521` quadratic catalog checks down to `39` direct… |
| [`L713`](../../../FieldLean/Hardware/TurnkeyPcbaReflectionAndDataAcceleration.lean#L713) | `tailRecMap_and_tailRecFilter_eq_list_std` | Zero-axiom equivalence of `O(1)`-stack tail-recursive `tkpMapTR` and `tkpFilterTR` with standard right-recursive `List.map` and `List.filter`. |
| [`L763`](../../../FieldLean/Hardware/TurnkeyPcbaReflectionAndDataAcceleration.lean#L763) | `tailRecFlatMap_and_filterMap_eq_list_std` | Zero-axiom equivalence of `O(1)`-stack tail-recursive `tkpFlatMapTR` and `tkpFilterMapTR` with standard right-recursive `List.flatMap` and `List.filterMap`. |
| [`L807`](../../../FieldLean/Hardware/TurnkeyPcbaReflectionAndDataAcceleration.lean#L807) | `scalarGuardedPartEqBool_eq_beq` | Scalar-tag short-circuit equality `fastPartEqBool` coincides identically with `==` and `=` (`0` axioms). |
| [`L828`](../../../FieldLean/Hardware/TurnkeyPcbaReflectionAndDataAcceleration.lean#L828) | `uniqueSkuCatalog_skuIndex_beq_eq_part_beq` | `O(1)` `skuIndex` equality coincides with full 17-field `OrderableCotsPart` equality on SKU-distinct catalogs (`0` axioms). |
