# `FieldLean.Algebra.HochschildAndMultiSystem`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Algebra/HochschildAndMultiSystem.lean`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean)
- **Verified Metrics:** `1,928` lines · `93` public theorems · `13` private theorems · `58` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/algebra_setoid_monoidal_categories_and_hochschild_cohomology.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

UNIVERSAL MULTI-MATH-SYSTEM CATEGORICAL ENGINE (`FieldLean.Algebra`) Stock Lean 4.15.0 (`Init`-only) Setoid-enriched categorical foundation that is NOT tied to a single mathematical system (`OrderedField F`), adapting cleanly to ANY mathematical system while connecting six distinct mathematical systems inside

## Public Zero-Axiom Theorems (`93`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L92`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L92) | `univ_braid_double_natural` | **Theorem UM.1 (`univ_braid_double_natural`)**: Double-braid monodromy `σ_{A,B} ≫ σ_{B,A}` is natural in both tensor arguments in ANY… |
| [`L109`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L109) | `univ_sym_double_braid_trivial` | **Theorem UM.2 (`univ_sym_double_braid_trivial`)**: In any symmetric monoidal E-category `m177_SymMonoidalECat`, the double-braid monodromy collapses to the… |
| [`L128`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L128) | `univ_dagger_preserves_eiso` | **Theorem UM.3 (`univ_dagger_preserves_eiso`)**: In any `UnivDaggerECat`, the dagger functor preserves constructive isomorphisms. |
| [`L143`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L143) | `univ_dagger_self_adjoint_sandwich` | **Theorem UM.4 (`univ_dagger_self_adjoint_sandwich`)**: If `h : B → B` is self-adjoint (`h† ≈ h`), then for every `f : A → B`, the congruence sandwich… |
| [`L179`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L179) | `univ_trace_conjugation_invariance` | **Theorem UM.5 (`univ_trace_conjugation_invariance`)**: In any `UnivTracedMonoidalECat`, feedback trace is invariant under arbitrary isomorphism `iso : V ≅ U`… |
| [`L206`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L206) | `univ_fn_eq_refl` | — |
| [`L209`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L209) | `univ_fn_eq_symm` | — |
| [`L213`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L213) | `univ_fn_eq_trans` | — |
| [`L230`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L230) | `univ_sum_eta` | **Theorem UM.6 (`univ_sum_eta`)**: Recombining left and right projections on `Sum A B → S` recovers every port identically. |
| [`L396`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L396) | `univ_pushforward_open_rel_comp_inj` | **Theorem UM.7 (`univ_pushforward_open_rel_comp_inj`)**: For ANY injective system embedding `f : S1 → S2` (e.g., `Bool ↪ TropNat`… |
| [`L416`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L416) | `univ_pushforward_open_rel_dagger_and_trace` | **Theorem UM.8 (`univ_pushforward_open_rel_dagger_and_trace`)**: Covariant base-change `univPushforwardOpenRel f` commutes with Dagger (`†`) for ANY `f`, and… |
| [`L465`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L465) | `univ_embed_ext_open_port_comp` | **Theorem UM.9 (`univ_embed_ext_open_port_comp`)**: `univEmbedExtOpenPort` preserves composition of extensional `m177_ExtOpenPortRel` networks, uniting… |
| [`L526`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L526) | `univ_semiring_fin_sum_congr` | — |
| [`L535`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L535) | `univ_semiring_fin_sum_const_zero` | — |
| [`L543`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L543) | `univ_semiring_fin_sum_add` | **Theorem UM.10 (`univ_semiring_fin_sum_add`)**: Additivity of `univSemiringFinSum` over ANY `UnivSemiringCore S`. |
| [`L564`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L564) | `univ_semiring_fin_sum_mul_left` | — |
| [`L574`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L574) | `univ_semiring_fin_sum_mul_right` | — |
| [`L586`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L586) | `univ_semiring_hom_preserves_fin_sum` | **Theorem UM.11 (`univ_semiring_hom_preserves_fin_sum`)**: Every `UnivSemiringHom` commutes strictly with `univSemiringFinSum`. |
| [`L599`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L599) | `univ_semiring_fin_sum_swap` | **Theorem UM.12 (`univ_semiring_fin_sum_swap`)**: Fubini double-sum interchange over ANY `UnivSemiringCore S` (including `Bool` and `TropNat`). |
| [`L615`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L615) | `univ_semiring_fin_sum_delta` | **Theorem UM.13 (`univ_semiring_fin_sum_delta`)**: Kronecker delta selection over ANY `UnivSemiringCore S` (no subtraction needed!). |
| [`L717`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L717) | `_root_.AxiomaticCircuits.lift_finSum_congr` | — |
| [`L722`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L722) | `_root_.AxiomaticCircuits.lift_finSum_add` | — |
| [`L728`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L728) | `_root_.AxiomaticCircuits.lift03_mul_finSum` | — |
| [`L736`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L736) | `_root_.AxiomaticCircuits.lift_finSum_neg` | — |
| [`L759`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L759) | `univ_ring_green_gauss_tellegen` | **Theorem UM.14 (`univ_ring_green_gauss_tellegen`)**: **Universal Discrete Green-Gauss / Tellegen Duality over ANY `m177_CommRingCore R`** (requires zero… |
| [`L833`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L833) | `univ_ring_coboundary_pullback_natural` | **Theorem UM.15 (`univ_ring_coboundary_pullback_natural`)**: Functorial naturality of `univRingCoboundary` along ANY `m177_CircuitGraphHom` over ANY… |
| [`L843`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L843) | `univ_ring_adjoint_defect_dichotomy` | **Theorem UM.16 (`univ_ring_adjoint_defect_dichotomy`)**: Universal Adjoint-Defect Conservation Dichotomy over ANY `m177_CommRingCore R`. |
| [`L896`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L896) | `shared_980_uNatAdd_zero_right` | — |
| [`L907`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L907) | `shared_46_uNatAdd_comm` | — |
| [`L997`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L997) | `univ_bool_trop_adjunction_retract` | **Theorem UM.17 (`univ_bool_trop_adjunction_retract`)**: `univBoolToTropHom` is injective and `univTropToBoolHom ∘ univBoolToTropHom = id_Bool`. |
| [`L1032`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1032) | `univ_zpair_setoid_group_laws` | **Theorem UM.18 (`univ_zpair_setoid_group_laws`)**: `zPairEquiv` is an equivalence relation on `ZPair` and `(ZPair, zPairAdd, zPairNeg, zPairZero)` satisfies… |
| [`L1086`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1086) | `univ_zpair_initial_ring_eval_well_defined_and_additive` | **Theorem UM.19 (`univ_zpair_initial_ring_eval_well_defined_and_additive`)**: For ANY `m177_CommRingCore R`, `univZPairEval C : ZPair → R` respects… |
| [`L1172`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1172) | `univ_six_math_systems_unified_cohomology_and_functors` | **Theorem UM.20 (`univ_six_math_systems_unified_cohomology_and_functors`)**: **Master Six-System Categorical Unification Theorem** connecting `Bool`… |
| [`L1205`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1205) | `univ_cr_ring_core_bundle` | Canonical `mul_zero` / `zero_mul` / `neg_zero` / `neg_neg` / `neg_add` / `neg_mul` bundle over ANY `m177_CommRingCore R`. |
| [`L1240`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1240) | `_root_.AxiomaticCircuits.t08_mul_interchange` | — |
| [`L1247`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1247) | `univ_traced_open_port_stock_coherence` | Traced-monoidal-to-open-port categorical stock coherence under `UnivOpenRelDagger`. |
| [`L1261`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1261) | `univ_open_rel_stock_trace_substitution` | Feedback-loop stock substitution congruence in `UnivOpenRelTraced`. |
| [`L1270`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1270) | `univ_open_rel_stock_yanking` | Feedback-loop yanking elimination for direct cross-wired COTS buses. |
| [`L1280`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1280) | `univ_open_rel_boucherot_self_adjoint_dagger` | **Wave 2 Coherence 1 (`univ_open_rel_boucherot_self_adjoint_dagger`)**: In `UnivOpenRelDagger S`, any symmetric relation `Q : UnivOpenRel S A A`… |
| [`L1294`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1294) | `univ_open_rel_trace_postcomp_natural` | **Wave 2 Coherence 2 (`univ_open_rel_trace_postcomp_natural`)**: Post-composition naturality (tightening) for `(UnivOpenRelTraced S).trace` across a lifted… |
| [`L1474`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1474) | `lift01_ring_sub_eq_zero_iff` | — |
| [`L1488`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1488) | `shared_31_ib_subNatNat_self` | — |
| [`L1493`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1493) | `shared_53_sub_add_sub` | — |
| [`L1498`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1498) | `shared_68_ib_add_zero` | — |
| [`L1500`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1500) | `shared_81_ct_int_mul_one` | — |
| [`L1506`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1506) | `lift01_ring_add_right_cancel` | — |
| [`L1524`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1524) | `shared_149_i_zero_add` | — |
| [`L1529`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1529) | `shared_164_spec15s49_neg_neg` | — |
| [`L1537`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1537) | `nat_add_sub_cancel` | — |
| [`L1545`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1545) | `shared_183_of_mul_div_cancel_left` | — |
| [`L1552`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1552) | `t08_of_add_left_cancel` | — |
| [`L1560`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1560) | `shared_235_ib_add_comm` | — |
| [`L1573`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1573) | `shared_238_cr_add4_rev` | — |
| [`L1582`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1582) | `shared_253_f_mul_div_cancel` | — |
| [`L1591`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1591) | `shared_261_b10_of_mul_z` | — |
| [`L1594`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1594) | `shared_272_cwInt_neg_ofNat_eq_sub` | — |
| [`L1597`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1597) | `shared_276_zi_sub_eq` | — |
| [`L1599`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1599) | `shared_329_i_mul_comm` | — |
| [`L1616`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1616) | `shared_578_i_toSub` | — |
| [`L1621`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1621) | `shared_353_cwInt_mul_add` | — |
| [`L1629`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1629) | `lift01_ring_sub_add_cancel` | — |
| [`L1633`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1633) | `shared_388_zi_mul_zero` | — |
| [`L1635`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1635) | `shared_392_b10s07_of_sub_pos_of_lt` | — |
| [`L1641`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1641) | `shared_472_fl_int_add_assoc` | — |
| [`L1648`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1648) | `shared_512_w1a5_zn_le_sub_of_add_le` | — |
| [`L1662`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1662) | `lift_finSum_zero` | — |
| [`L1672`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1672) | `lift01_ring_eq_zero_of_neg_eq_zero` | — |
| [`L1680`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1680) | `shared_563_of_neg_mul_neg` | — |
| [`L1706`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1706) | `shared_581_b10_of_add_left_cancel` | — |
| [`L1717`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1717) | `shared_590_fl_int_mul_neg` | — |
| [`L1724`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1724) | `shared_614_mul_neg` | — |
| [`L1727`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1727) | `shared_618_pdisc_nof_eq_of_mul_left_cancel` | — |
| [`L1736`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1736) | `shared_631_foc_neg_add` | — |
| [`L1755`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1755) | `shared_660_spec15s42_add_right_comm` | — |
| [`L1760`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1760) | `shared_663_i_one_mul` | — |
| [`L1767`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1767) | `m190_s04_sub_eq_zero_mp` | — |
| [`L1774`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1774) | `shared_699_zero_mul` | — |
| [`L1783`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1783) | `shared_713_zi_neg_neg` | — |
| [`L1785`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1785) | `shared_714_ecg_zero_mul` | — |
| [`L1799`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1799) | `shared_995_f_inv_pos` | — |
| [`L1822`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1822) | `t07_of_div_pos` | — |
| [`L1828`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1828) | `shared_723_i_add_left_neg` | — |
| [`L1836`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1836) | `shared_726_of_neg_zero` | — |
| [`L1844`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1844) | `shared_764_nf_eq_of_sub_eq_zero` | — |
| [`L1857`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1857) | `shared_881_i_add_right_neg` | — |
| [`L1860`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1860) | `shared_781_zi_neg_add` | — |
| [`L1871`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1871) | `shared_791_b10s07_of_lt_of_sub_pos` | — |
| [`L1879`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1879) | `shared_809_list_append_assoc` | — |
| [`L1887`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1887) | `shared_828_neg_mul` | — |
| [`L1895`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1895) | `lift01_ring_neg_sub` | — |
| [`L1899`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1899) | `shared_880_cwInt_mul_assoc` | — |
| [`L1916`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1916) | `shared_974_b10s10_of_sub_self` | — |
| [`L1920`](../../../FieldLean/Algebra/HochschildAndMultiSystem.lean#L1920) | `shared_983_z_add_right_cancel` | — |
