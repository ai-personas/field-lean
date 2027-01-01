# `FieldLean.Hardware.TurnkeyPcbaCatalog`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaCatalog.lean`](../../../FieldLean/Hardware/TurnkeyPcbaCatalog.lean)
- **Verified Metrics:** `1,229` lines · `9` public theorems · `3` private theorems · `54` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey PCBA Verified COTS Catalog, IPC-7351B Footprints & Submodular Lax Monoidal Cost Functor Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`) foundation for requirement-to-turnkey-PCBA synthesis in stock Lean 4.15.0: 1.…

## Public Zero-Axiom Theorems (`9`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L85`](../../../FieldLean/Hardware/TurnkeyPcbaCatalog.lean#L85) | `smcToCore_functor_comp_and_opposite_duality` | **Theorem TKP-C1 (`smcToCore_functor_comp_and_opposite_duality`)**: Functor composition commutes strictly with `smcToCoreUFunctor`, and every `smc_EIso` lifts… |
| [`L157`](../../../FieldLean/Hardware/TurnkeyPcbaCatalog.lean#L157) | `skuFeederFee_modular_inclusion_exclusion` | **Theorem TKP-C2 (`skuFeederFee_modular_inclusion_exclusion`)**: For every SMT feeder fee table `fees` and every pair of SKU masks `m1, m2`, feeder setup cost… |
| [`L238`](../../../FieldLean/Hardware/TurnkeyPcbaCatalog.lean#L238) | `turnkeyCost_lax_monoidal_defect_and_strict_feeder_consolidation` | **Theorem TKP-C3 (`turnkeyCost_lax_monoidal_defect_and_strict_feeder_consolidation`)**: 1. **Exact Lax Monoidal Defect Law**: Combining any two circuit blocks… |
| [`L682`](../../../FieldLean/Hardware/TurnkeyPcbaCatalog.lean#L682) | `allCanonicalFootprints_dfm_and_silkscreen_verified` | **Theorem TKP-C4 (`allCanonicalFootprints_dfm_and_silkscreen_verified`)**: Every single IPC-7351B / JEDEC footprint in `allCanonicalFootprints` passes full… |
| [`L974`](../../../FieldLean/Hardware/TurnkeyPcbaCatalog.lean#L974) | `verifiedJlcpcbCatalog_integrity_and_unique_lcsc_skus` | **Theorem TKP-C5 (`verifiedJlcpcbCatalog_integrity_and_unique_lcsc_skus`)**: All 40 real orderable parts in `verifiedJlcpcbCatalog` pass package-to-pin… |
| [`L983`](../../../FieldLean/Hardware/TurnkeyPcbaCatalog.lean#L983) | `verifiedJlcpcbCatalog_extended_sku_consolidation_witness` | Concrete witness of strict Extended-SKU feeder consolidation savings on `verifiedJlcpcbCatalog`: Placing two `ARG03BTC1002` (`10 kΩ 0.1%`, `C107381`, `$0.014`… |
| [`L1014`](../../../FieldLean/Hardware/TurnkeyPcbaCatalog.lean#L1014) | `reflexive_bool_conjunction_certificate_split` | **Reflexive Boolean Conjunction Certificate Split & Gate-Splice Theorem (`reflexive_bool_conjunction_certificate_split`)**: For any leading Boolean gate… |
| [`L1096`](../../../FieldLean/Hardware/TurnkeyPcbaCatalog.lean#L1096) | `bool_all_list_append_decomposition` | **Boolean Universal-Quantifier List Append & Arbitrary-Slice Decomposition Theorem (`bool_all_list_append_decomposition`)**: For every carrier `α`, Boolean… |
| [`L1199`](../../../FieldLean/Hardware/TurnkeyPcbaCatalog.lean#L1199) | `option_bind_some_witness_shortcut` | **Guarded `Option.bind` Witness-Shortcut & Emitter-Bypass Theorem (`option_bind_some_witness_shortcut`)**: For any upstream synthesis computation… |
