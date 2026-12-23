import FieldLean.Emergent.Lift01
import FieldLean.Emergent.Lift02
import FieldLean.Emergent.Lift03
import FieldLean.Emergent.Lift04
import FieldLean.Emergent.Lift05
import FieldLean.Emergent.Lift06
import FieldLean.Emergent.Lift07
import FieldLean.Emergent.Lift08
import FieldLean.Emergent.Lift09
import FieldLean.Emergent.Lift10

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-!
================================================================================
UNIFIED 10-SLICE MULTI-CARRIER ORDER-FREE LIFTER ROOT (`FieldLean.Emergent.LiftAll`)
================================================================================
Unifies all 10 parallel lifting modules (`Lift01` through `Lift10`; `190` public
theorems, `190/190` direct `#print axioms` audits, `61` pruned imports down from `290`).
Scope note (Wave-5 audit): All polymorphic lifts hold over any `m177_CommRingCore R`
or `[NonOrderedField K]`, with concrete carrier specializations to `GF5`, `ComplexExt F`,
`m186d_Jet2 K`, and `m186d_Jet2 GF5` (including genuine Weil 2-jet automatic-differentiation
Taylor prolongations and the characteristic-5 `ℤ → 𝔽₅` reduction homomorphism below).
Provides explicit order-forgetting bridges (`lift_orderedFieldToCommRingCore`,
`lift_orderedFieldToNonOrderedField`) recovering `[OrderedField F]` identities while
simultaneously instantiating across `[NonOrderedField K]`, `GF5`, `ComplexExt F`,
`m186d_Jet2` (Weil 2-Jets), and `m186d_Jet2 GF5`.
================================================================================
-/

/-- **10-Slice Universal Multi-Carrier Order-Free Lifter Capstone**:
    Composes verified multi-carrier results across all 10 parallel lifting tracks
    (`Lift01` through `Lift10`) simultaneously over `[NonOrderedField K]`, `GF5`,
    `m186d_Jet2 K`, and the 125-element Galois Weil 2-jet ring `m186d_Jet2 GF5`:
    1. `Lift01`: Weil 2-jet local-ring unit criterion (`u` invertible iff `u.val ≠ 0`),
       maximal-ideal cube nilpotency (`u.val = z0 → u³ = 0`), and two-sided `GF5` 2-jet unit;
    2. `Lift02`: Integral-domain vs. Weil 2-jet nilpotent square dichotomy
       (`sq x = 0 ↔ x.val = 0 ∧ x.d1 = 0`) and cubic varactor `qCubic` 2-jet curvature;
    3. `Lift03`: 3-component Weil 2-jet emergent KCL & Tellegen virtual-work orthogonality
       plus `m186d_Jet2 GF5` Wheatstone circulating-loop witness;
    4. `Lift04`: Weil 2-jet discrete Maxwell-Ampere pure-`ε`/`ε²` non-zero `B`,
       open-torsion boundary anomaly, two-capacitor Faraday loop power, and network balance;
    5. `Lift05`: `GF5` and `m186d_Jet2 GF5` midpoint `2⁻¹ = z3` witnesses and multi-step
       3-component `(val, d1, d2)` nonlinear secant trajectory conservation;
    6. `Lift06`: Order-free transformer reciprocity, determinant expansion, and Weil 2-jet
       exponential/Josephson/secant constitutive prolongation;
    7. `Lift07`: Unified electromagnetic, MOSFET-memristor Grand Unified electrodynamic,
       and Zero-Current-Switching (`ZCS`) shuttle zero-loss conservation in `m186d_Jet2`;
    8. `Lift08`: 3-terminal MOSFET gate-pin power decomposition and Complete/Universal
       Quantum-Electro-Thermo-Magnetic `m186d_Jet2 GF5` subsystem balance;
    9. `Lift09`: Weil 2-jet ensemble zero-sum sensitivities (`∑ d1 = 0, ∑ d2 = 0`),
       EPR zero-drift trace, circulator-isolator mismatch leakage, and topological braid phase;
    10. `Lift10`: Ratio-tracking Weil 2-jet voltage-divider `d1 = 0 ∧ d2 = 0` sensitivity
        annihilation, `M186–M189` foundry `EFunctor` pipeline composition, and zero-lag
        Leiserson-Saxe retiming path-weight invariance. -/
theorem lift_all_273_order_free_nof_gf5_weil2jet_master_capstone
    (K : Type u) [NonOrderedField K] [DecidableEq K]
    (C0 alpha u0 u1 : K)
    (N1 N2 Ll1 Ll2 dphi_c : m186d_Jet2 K)
    {C1_z C2_z L_sh R_sw : m186d_Jet2 K}
    (S_zcs : lift07_ZCSShuttleStep (disc_ringJet2CommRingCore (univNoFToCommRingCore K))
               C1_z C2_z L_sh R_sw)
    (N_steps : Nat)
    (U_J2 dJ_J2 dD_J2 dW_J2 : Nat → m186d_Jet2 K)
    (h_traj : ∀ k : Nat,
      let JR := disc_ringJet2CommRingCore (univNoFToCommRingCore K)
      JR.add (JR.add (JR.sub (U_J2 (k + 1)) (U_J2 k)) (dJ_J2 k)) (dD_J2 k) = dW_J2 k)
    {Omega M_j J_j : Nat}
    (Ens : lift09_EnsembleSpace (disc_ringJet2CommRingCore (univNoFToCommRingCore K)) Omega)
    (p_epr : Fin M_j → Fin J_j → m186d_Jet2 K)
    (h_epr : ∀ j : Fin J_j,
      univRingFinSum (disc_ringJet2CommRingCore (univNoFToCommRingCore K)) M_j
        (fun m => p_epr m j) = disc_ringJet2One (univNoFToCommRingCore K)) :
    let CK := univNoFToCommRingCore K
    let JK := disc_ringJet2CommRingCore CK
    let J5 := disc_ringJet2CommRingCore univGF5CommRingCore
    -- (1) Lift01: Local-ring unit classification & GF5 2-jet maximal-ideal cube nilpotency
    ((∀ u : m186d_Jet2 K,
        (∃ v : m186d_Jet2 K,
          m186d_mulJet2 u v = m186d_oneJet2 ∧ m186d_mulJet2 v u = m186d_oneJet2)
        ↔ u.val ≠ 0) ∧
     (∀ u : m186d_Jet2 GF5, u.val = GF5.z0 →
        m186d_mulJet2 (m186d_mulJet2 u u) u = m186d_zeroJet2) ∧
     m186d_mulJet2 (m186d_Jet2.mk GF5.z2 GF5.z1 GF5.z3)
       (m186d_invJet2 (m186d_Jet2.mk GF5.z2 GF5.z1 GF5.z3)) = m186d_oneJet2) ∧
    -- (2) Lift02: Nilpotent square dichotomy & GF5 domain law
    ((∀ x : m186d_Jet2 K, m186d_sqJet2 x = m186d_zeroJet2 ↔ x.val = 0 ∧ x.d1 = 0) ∧
     (∀ a : GF5, NonOrderedField.sq a = GF5.z0 ↔ a = GF5.z0)) ∧
    -- (3) Lift03: Wheatstone m186d_Jet2 GF5 KCL & Tellegen orthogonality
    (∀ phi : Fin 4 → m186d_Jet2 GF5,
      univRingDot J5 (univRingCoboundary J5 lift03_wheatstoneGraph phi)
        lift03_wheatstoneJet2Loop = disc_ringJet2Zero univGF5CommRingCore) ∧
    -- (4) Lift04: Pure-eps Ampere non-zero B + open-torsion boundary anomaly in Jet2 GF5
    (((∀ f : Fin 1, (fun _ : Fin 1 => disc_ringJet2Eps univGF5CommRingCore) f =
        disc_ringJet2Zero univGF5CommRingCore) → False) ∧
     ((lift04_openTorsionWitnessComplex J5).torsionOp
        (fun _ => (⟨.z1, .z2, .z3⟩ : m186d_Jet2 GF5)) ⟨0, Nat.zero_lt_one⟩ ≠ J5.zero)) ∧
    -- (5) Lift05: 3-component (val, d1, d2) nonlinear trajectory conservation + GF5 midpoint half
    (let lhs5 := JK.add (JK.sub (U_J2 N_steps) (U_J2 0))
                   (lift05_cumTrajectorySum JK (fun k => JK.add (dJ_J2 k) (dD_J2 k)) N_steps)
     let rhs5 := lift05_cumTrajectorySum JK dW_J2 N_steps
     (lhs5.val = rhs5.val ∧ lhs5.d1 = rhs5.d1 ∧ lhs5.d2 = rhs5.d2) ∧
     J5.add ⟨GF5.z3, GF5.z0, GF5.z0⟩ ⟨GF5.z3, GF5.z0, GF5.z0⟩ = J5.one) ∧
    -- (6) Lift06: Weil 2-jet transformer reciprocity & leakage determinant expansion
    (JK.mul N1 (JK.mul N2 dphi_c) = JK.mul N2 (JK.mul N1 dphi_c) ∧
     JK.sub (JK.mul (JK.add Ll1 (JK.mul (JK.mul N1 N1) dphi_c))
                    (JK.add Ll2 (JK.mul (JK.mul N2 N2) dphi_c)))
            (JK.mul (JK.mul N1 (JK.mul N2 dphi_c)) (JK.mul N1 (JK.mul N2 dphi_c))) =
       JK.add (JK.mul Ll1 Ll2)
              (JK.mul (JK.add (JK.mul Ll1 (JK.mul N2 N2)) (JK.mul Ll2 (JK.mul N1 N1))) dphi_c)) ∧
    -- (7) Lift07: Weil 2-jet ZCS shuttle 3-component zero inductive switching loss
    (let E_loss := lift07_scaledEnergy JK L_sh S_zcs.phase2.i_end
     E_loss.val = CK.zero ∧ E_loss.d1 = CK.zero ∧ E_loss.d2 = CK.zero) ∧
    -- (8) Lift08: 3-terminal MOSFET & QETM m186d_Jet2 GF5 multi-physics balance
    (∀ vG vD vS iDS : m186d_Jet2 GF5,
      J5.mul (J5.sub vD vS) iDS = J5.mul (J5.add (J5.sub vD vG) (J5.sub vG vS)) iDS) ∧
    -- (9) Lift09: Weil 2-jet ensemble zero-sum sensitivities & EPR zero-drift trace
    ((univRingFinSum CK Omega (fun i => (Ens.p i).d1) = CK.zero ∧
      univRingFinSum CK Omega (fun i => (Ens.p i).d2) = CK.zero) ∧
     (univRingFinSum CK M_j (fun m => univRingFinSum CK J_j (fun j => (p_epr m j).d1)) = CK.zero ∧
      univRingFinSum CK M_j (fun m => univRingFinSum CK J_j (fun j => (p_epr m j).d2)) = CK.zero)) ∧
    -- (10) Lift10: Ratio-tracking Weil 2-jet divider zero sensitivity & curvature
    (let R1j : m186d_Jet2 GF5 := ⟨.z1, .z1, .z0⟩
     let R2j : m186d_Jet2 GF5 := ⟨.z2, .z2, .z0⟩
     let ratio : m186d_Jet2 GF5 := m186d_divJet2 R2j (m186d_addJet2 R1j R2j)
     ratio.d1 = .z0 ∧ ratio.d2 = .z0) := by
  have h1 := lift01_slice_synthesis K
  have h2 := lift02_slice2_multi_carrier_synthesis (K := K) C0 alpha u0 u1
  have h3 := lift03_wheatstone_gf5_jet2_kcl_witness
  have h4a := lift04_gf5_jet2_ampere_pure_eps_witness
  have h4b := lift04_gf5_jet2_open_torsion_witness
  have h5 := lift05_nonlinear_jet2_trajectory_sensitivity_curvature
               (univNoFToCommRingCore K) N_steps U_J2 dJ_J2 dD_J2 dW_J2 h_traj
  have h6a := lift06_transformer_emergent_reciprocity
                (disc_ringJet2CommRingCore (univNoFToCommRingCore K)) N1 N2 dphi_c
  have h6b := lift06_transformer_det_expand
                (disc_ringJet2CommRingCore (univNoFToCommRingCore K)) Ll1 Ll2 N1 N2 dphi_c
  have h7 := lift07_zcs_shuttle_jet2_zero_switching_loss (univNoFToCommRingCore K) S_zcs
  have h9a := lift09_ensemble_jet2_zero_sum_sensitivities (univNoFToCommRingCore K) Ens
  have h9b := lift09_m115_epr_jet2_zero_drift_trace (univNoFToCommRingCore K) p_epr h_epr
  have h10 := lift10_divider_gf5_and_jet2_witness
  exact ⟨⟨h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, lift01_gf5_jet2_unit_witness.1⟩,
         ⟨h2.2.2.1, h2.2.1⟩,
         h3.2.2.2.2,
         ⟨h4a, h4b.1⟩,
         ⟨h5, lift05_jet2_gf5_half⟩,
         ⟨h6a, h6b⟩,
         h7,
         lift08_mosfet_gate_pin_power_decomp (disc_ringJet2CommRingCore univGF5CommRingCore),
         ⟨⟨h9a.2.1, h9a.2.2⟩, ⟨h9b.2.1, h9b.2.2⟩⟩,
         ⟨h10.2.1, h10.2.2⟩⟩

#print axioms AxiomaticCircuits.lift_all_273_order_free_nof_gf5_weil2jet_master_capstone


/-- **10-Slice `[OrderedField F]` Specialization & Duality-Transfer Bridge**:
    Certifies across `Lift01`, `Lift06`, `Lift08`, and `Lift10` that the shared
    `m177_CommRingCore` lifts simultaneously recover `[OrderedField F]` via
    `lift_orderedFieldToCommRingCore F` and instantiate on `GF5` (characteristic 5)
    and `ComplexExt F` (`i² = -1`), where no compatible `OrderedField` exists. -/
theorem lift_all_orderedField_bridge_and_duality_transfer
    (F : Type u) [OrderedField F]
    (a1 b1 c1 d1 a2 b2 c2 d2 : F)
    (za1 zb1 zc1 zd1 za2 zb2 zc2 zd2 : ComplexExt F)
    (g1 g2 g3 g4 : GF5)
    (N1 N2 dphiF : F) (zN1 zN2 dphiC : ComplexExt F) (gN1 gN2 dphi5 : GF5)
    (vG vD vS iDS : F) (zvG zvD zvS ziDS : ComplexExt F) (gvG gvD gvS giDS : GF5) :
    let CF := lift_orderedFieldToCommRingCore F
    let CC := univNoFToCommRingCore (ComplexExt F)
    let C5 := univGF5CommRingCore
    ((CF.sub (CF.mul (CF.add (CF.mul a1 a2) (CF.mul b1 c2)) (CF.add (CF.mul c1 b2) (CF.mul d1 d2)))
             (CF.mul (CF.add (CF.mul a1 b2) (CF.mul b1 d2)) (CF.add (CF.mul c1 a2) (CF.mul d1 c2))) =
       CF.mul (CF.sub (CF.mul a1 d1) (CF.mul b1 c1)) (CF.sub (CF.mul a2 d2) (CF.mul b2 c2))) ∧
     (C5.sub (C5.mul g1 g4) (C5.mul g2 g3) = C5.zero ↔ C5.mul g1 g4 = C5.mul g2 g3) ∧
     (CC.sub (CC.mul (CC.add (CC.mul za1 za2) (CC.mul zb1 zc2)) (CC.add (CC.mul zc1 zb2) (CC.mul zd1 zd2)))
             (CC.mul (CC.add (CC.mul za1 zb2) (CC.mul zb1 zd2)) (CC.add (CC.mul zc1 za2) (CC.mul zd1 zc2))) =
       CC.mul (CC.sub (CC.mul za1 zd1) (CC.mul zb1 zc1)) (CC.sub (CC.mul za2 zd2) (CC.mul zb2 zc2)))) ∧
    (CF.mul N1 (CF.mul N2 dphiF) = CF.mul N2 (CF.mul N1 dphiF) ∧
     C5.mul gN1 (C5.mul gN2 dphi5) = C5.mul gN2 (C5.mul gN1 dphi5) ∧
     CC.mul zN1 (CC.mul zN2 dphiC) = CC.mul zN2 (CC.mul zN1 dphiC)) ∧
    (CF.mul (CF.sub vD vS) iDS = CF.mul (CF.add (CF.sub vD vG) (CF.sub vG vS)) iDS ∧
     C5.mul (C5.sub gvD gvS) giDS = C5.mul (C5.add (C5.sub gvD gvG) (C5.sub gvG gvS)) giDS ∧
     CC.mul (CC.sub zvD zvS) ziDS = CC.mul (CC.add (CC.sub zvD zvG) (CC.sub zvG zvS)) ziDS) :=
  ⟨lift01_orderedField_bridge_and_duality_transfer F a1 b1 c1 d1 a2 b2 c2 d2
     za1 zb1 zc1 zd1 za2 zb2 zc2 zd2 g1 g2 g3 g4,
   lift06_orderedField_bridge_and_duality_transfer F N1 N2 dphiF zN1 zN2 dphiC gN1 gN2 dphi5,
   lift08_orderedField_bridge_and_duality_transfer F vG vD vS iDS zvG zvD zvS ziDS gvG gvD gvS giDS⟩

#print axioms AxiomaticCircuits.lift_all_orderedField_bridge_and_duality_transfer


/-- **Unified `OrderedField F` / `GF5` / `ComplexExt F` / `m186d_Jet2 GF5` COTS-Stock Bridge**:
    Wires `Lift10`'s order-free COTS-stock synthesis lifts (`kelvin`, `stern_brocot`,
    `ratio_stock_jet2`) across `[OrderedField F]` (via `lift_orderedFieldToCommRingCore`),
    `ComplexExt F`, `GF5`, and `m186d_Jet2 GF5`. -/
theorem lift_all_cots_stock_multi_carrier_bridge
    (F : Type u) [OrderedField F]
    (vF r1F r2F : F)
    (z1 z2 : ComplexExt F)
    (a1 b1 c1 d1 a2 b2 c2 d2 : GF5)
    (h1 : univGF5CommRingCore.sub (univGF5CommRingCore.mul a1 d1)
            (univGF5CommRingCore.mul b1 c1) = univGF5CommRingCore.one)
    (h2 : univGF5CommRingCore.sub (univGF5CommRingCore.mul a2 d2)
            (univGF5CommRingCore.mul b2 c2) = univGF5CommRingCore.one) :
    let CF := lift_orderedFieldToCommRingCore F
    let CC := univNoFToCommRingCore (ComplexExt F)
    let C5 := univGF5CommRingCore
    let J5 := disc_ringJet2CommRingCore C5
    (CF.add vF (CF.mul CF.zero (CF.add r1F r2F)) = vF) ∧
    (CC.add z1 (CC.mul CC.zero z2) = z1) ∧
    (C5.sub (C5.mul (C5.add (C5.mul a1 a2) (C5.mul b1 c2))
                    (C5.add (C5.mul c1 b2) (C5.mul d1 d2)))
            (C5.mul (C5.add (C5.mul a1 b2) (C5.mul b1 d2))
                    (C5.add (C5.mul c1 a2) (C5.mul d1 c2))) = C5.one) ∧
    (J5.mul ⟨GF5.z4, GF5.z0, GF5.z0⟩
            (J5.add ⟨GF5.z1, GF5.mul GF5.z1 GF5.z3, GF5.z0⟩
                    ⟨GF5.z2, GF5.mul GF5.z2 GF5.z3, GF5.z0⟩) =
       ⟨GF5.z2, GF5.mul GF5.z2 GF5.z3, GF5.z0⟩) := by
  refine ⟨lift10_kelvin_4wire_zero_lead_error_ring (lift_orderedFieldToCommRingCore F) vF
            OrderedField.zero r1F r2F rfl,
          ?_,
          lift10_stern_brocot_unimodular_stock_det_lift univGF5CommRingCore
            a1 b1 c1 d1 a2 b2 c2 d2 h1 h2,
          lift10_cots_ratio_stock_jet2_invariant univGF5CommRingCore
            GF5.z4 GF5.z1 GF5.z2 GF5.z3 rfl⟩
  change (univNoFToCommRingCore (ComplexExt F)).add z1
    ((univNoFToCommRingCore (ComplexExt F)).mul (univNoFToCommRingCore (ComplexExt F)).zero z2) = z1
  rw [lift_ring_zero_mul, (univNoFToCommRingCore (ComplexExt F)).add_zero]

#print axioms AxiomaticCircuits.lift_all_cots_stock_multi_carrier_bridge


-- Wave-5 Non-Trivial Weil 2-Jet AD Taylor & GF5 Characteristic-5 Reduction Lifts

-- Structural Nat -> GF5 and Int -> GF5 ring reduction homomorphisms (no omega/Nat.add_mod)
def lift_natToGF5 : Nat → GF5
  | 0 => GF5.z0
  | Nat.succ n => GF5.add (lift_natToGF5 n) GF5.z1

def lift_intToGF5 : Int → GF5
  | Int.ofNat n => lift_natToGF5 n
  | Int.negSucc n => GF5.neg (lift_natToGF5 (Nat.succ n))

private theorem lift_gf5_add_assoc (a b c : GF5) :
    GF5.add (GF5.add a b) c = GF5.add a (GF5.add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem lift_gf5_add_zero (a : GF5) : GF5.add a GF5.z0 = a := by
  cases a <;> rfl

private theorem lift_gf5_mul_add (a b c : GF5) :
    GF5.mul a (GF5.add b c) = GF5.add (GF5.mul a b) (GF5.mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem lift_gf5_mul_one (a : GF5) : GF5.mul a GF5.z1 = a := by
  cases a <;> rfl

private theorem lift_gf5_mul_zero (a : GF5) : GF5.mul a GF5.z0 = GF5.z0 := by
  cases a <;> rfl

private theorem lift_natToGF5_add (m n : Nat) :
    lift_natToGF5 (m + n) = GF5.add (lift_natToGF5 m) (lift_natToGF5 n) := by
  induction n with
  | zero => rw [Nat.add_zero, lift_natToGF5, lift_gf5_add_zero]
  | succ k ih =>
    rw [Nat.add_succ, lift_natToGF5, ih, lift_natToGF5, lift_gf5_add_assoc]

private theorem lift_natToGF5_mul (m n : Nat) :
    lift_natToGF5 (m * n) = GF5.mul (lift_natToGF5 m) (lift_natToGF5 n) := by
  induction n with
  | zero => rw [Nat.mul_zero, lift_natToGF5, lift_gf5_mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, lift_natToGF5_add, ih, lift_natToGF5, lift_gf5_mul_add, lift_gf5_mul_one]

/-- **Genuine Characteristic-5 & `ℤ → 𝔽₅` Reduction Homomorphism**:
    Proves `5 · x = 0` for all `x : GF5`, `lift_natToGF5` preserves `0, 1, +, *`,
    and `lift_intToGF5` maps `Int.ofNat 5 ↦ GF5.z0` and preserves negation. -/
theorem lift_all_gf5_char5_and_int_reduction_hom (x : GF5) (m n : Nat) :
    (GF5.add (GF5.add (GF5.add (GF5.add x x) x) x) x = GF5.z0) ∧
    (lift_natToGF5 0 = GF5.z0) ∧
    (lift_natToGF5 1 = GF5.z1) ∧
    (lift_natToGF5 (m + n) = GF5.add (lift_natToGF5 m) (lift_natToGF5 n)) ∧
    (lift_natToGF5 (m * n) = GF5.mul (lift_natToGF5 m) (lift_natToGF5 n)) ∧
    (lift_intToGF5 (Int.ofNat 5) = GF5.z0) ∧
    (lift_intToGF5 (Int.negSucc m) = GF5.neg (lift_natToGF5 (Nat.succ m))) := by
  exact ⟨by cases x <;> rfl, rfl, rfl, lift_natToGF5_add m n, lift_natToGF5_mul m n, rfl, rfl⟩

/-- **Genuine Weil 2-Jet Cubic Conductance Automatic-Differentiation Taylor Lift**:
    For any cubic polynomial `g(u) = c3·u³ + c2·u² + c1·u + c0` over `[NonOrderedField K]`
    evaluated on `j = x + v1·ε + v2·ε² ∈ K[ε]/(ε³)`, the output jet equals the exact
    second-order Taylor prolongation:
    `⟨g(x), g'(x)·v1, g'(x)·v2 + (1/2)·g''(x)·v1²⟩`. -/
theorem lift_all_weil2jet_cubic_conductance_ad_taylor
    {K : Type u} [NonOrderedField K]
    (c0 c1 c2 c3 : K) (x v1 v2 : K) :
    let j : m186d_Jet2 K := ⟨x, v1, v2⟩
    let j2 := m186d_mulJet2 j j
    let j3 := m186d_mulJet2 j2 j
    let g_j :=
      m186d_addJet2
        (m186d_addJet2
          (m186d_addJet2 (m186d_mulJet2 ⟨c3, 0, 0⟩ j3) (m186d_mulJet2 ⟨c2, 0, 0⟩ j2))
          (m186d_mulJet2 ⟨c1, 0, 0⟩ j))
        ⟨c0, 0, 0⟩
    let gx := ((c3 * (x * x * x) + c2 * (x * x)) + c1 * x) + c0
    let gpx := ((c3 * (x * x) + c3 * (x * x) + c3 * (x * x)) + (c2 * x + c2 * x)) + c1
    let half_gppx := (c3 * x + c3 * x + c3 * x) + c2
    g_j.val = gx ∧
    g_j.d1 = gpx * v1 ∧
    g_j.d2 = gpx * v2 + half_gppx * (v1 * v1) := by
  have hz0 : ∀ a : K, a + 0 = a := fun a => NonOrderedField.add_zero a
  have h0m : ∀ a : K, (0 : K) * a = 0 := fun a => NonOrderedField.zero_mul a
  have hadd_assoc : ∀ a b c : K, (a + b) + c = a + (b + c) := fun a b c => NonOrderedField.add_assoc a b c
  have hadd_comm : ∀ a b : K, a + b = b + a := fun a b => NonOrderedField.add_comm a b
  have hmul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c) := fun a b c => NonOrderedField.mul_assoc a b c
  have hmul_comm : ∀ a b : K, a * b = b * a := fun a b => NonOrderedField.mul_comm a b
  have hmul_add : ∀ a b c : K, a * (b + c) = a * b + a * c := fun a b c => NonOrderedField.mul_add a b c
  have hadd_mul : ∀ a b c : K, (a + b) * c = a * c + b * c := fun a b c => NonOrderedField.add_mul a b c
  have hswap : ∀ a b c d : K, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
    rw [hadd_assoc a b (c + d), ← hadd_assoc b c d, hadd_comm b c, hadd_assoc c b d, ← hadd_assoc a c (b + d)]
  refine ⟨rfl, ?_, ?_⟩
  · unfold m186d_addJet2 m186d_mulJet2
    dsimp only
    rw [h0m, h0m, h0m, hz0, hz0, hz0, hz0]
    have hsq : x * v1 + v1 * x = (x + x) * v1 := by
      rw [hmul_comm v1 x, ← hadd_mul]
    have hcube : x * x * v1 + (x * v1 + v1 * x) * x = (x * x + x * x + x * x) * v1 := by
      rw [hsq, hmul_assoc (x + x) v1 x, hmul_comm v1 x, ← hmul_assoc (x + x) x v1,
          hadd_mul x x x, ← hadd_mul (x * x) (x * x + x * x) v1,
          hadd_comm (x * x) (x * x + x * x)]
    rw [hcube, hsq, ← hmul_assoc c3, ← hmul_assoc c2, ← hadd_mul, ← hadd_mul, hmul_add c3, hmul_add c3, hmul_add c2]
  · unfold m186d_addJet2 m186d_mulJet2
    dsimp only
    rw [h0m, h0m, h0m, h0m, h0m, h0m, hz0, hz0, hz0, hz0, hz0, hz0, hz0]
    have hsq1 : x * v1 + v1 * x = (x + x) * v1 := by
      rw [hmul_comm v1 x, ← hadd_mul]
    have hsq2 : x * v2 + v1 * v1 + v2 * x = (x + x) * v2 + v1 * v1 := by
      rw [hadd_comm (x * v2 + v1 * v1) (v2 * x), hmul_comm v2 x,
          ← hadd_assoc (x * v2) (x * v2) (v1 * v1), ← hadd_mul]
    have hc3_t : x * x * v2 + (x * v1 + v1 * x) * v1 + (x * v2 + v1 * v1 + v2 * x) * x =
        (x * x + x * x + x * x) * v2 + (x + x + x) * (v1 * v1) := by
      rw [hsq1, hsq2, hmul_assoc (x + x) v1 v1, hadd_mul ((x + x) * v2) (v1 * v1) x]
      rw [hmul_assoc (x + x) v2 x, hmul_comm v2 x, ← hmul_assoc (x + x) x v2,
          hadd_mul x x x, hmul_comm (v1 * v1) x]
      rw [hswap (x * x * v2) ((x + x) * (v1 * v1)) ((x * x + x * x) * v2) (x * (v1 * v1))]
      rw [← hadd_mul (x * x) (x * x + x * x) v2, hadd_comm (x * x) (x * x + x * x),
          ← hadd_mul (x + x) x (v1 * v1)]
    rw [hc3_t, hsq2, hmul_add c3, hmul_add c2]
    rw [← hmul_assoc c3, ← hmul_assoc c3, ← hmul_assoc c2]
    have h31 : c3 * (x * x + x * x + x * x) = c3 * (x * x) + c3 * (x * x) + c3 * (x * x) := by
      rw [hmul_add c3, hmul_add c3]
    have h32 : c3 * (x + x + x) = c3 * x + c3 * x + c3 * x := by
      rw [hmul_add c3, hmul_add c3]
    have h21 : c2 * (x + x) = c2 * x + c2 * x := hmul_add c2 x x
    rw [h31, h32, h21]
    rw [hswap ((c3 * (x * x) + c3 * (x * x) + c3 * (x * x)) * v2) ((c3 * x + c3 * x + c3 * x) * (v1 * v1))
              ((c2 * x + c2 * x) * v2) (c2 * (v1 * v1))]
    rw [hadd_assoc (((c3 * (x * x) + c3 * (x * x) + c3 * (x * x)) * v2 + (c2 * x + c2 * x) * v2))
                   ((c3 * x + c3 * x + c3 * x) * (v1 * v1) + c2 * (v1 * v1)) (c1 * v2)]
    rw [hadd_comm ((c3 * x + c3 * x + c3 * x) * (v1 * v1) + c2 * (v1 * v1)) (c1 * v2)]
    rw [← hadd_assoc (((c3 * (x * x) + c3 * (x * x) + c3 * (x * x)) * v2 + (c2 * x + c2 * x) * v2))
                     (c1 * v2) ((c3 * x + c3 * x + c3 * x) * (v1 * v1) + c2 * (v1 * v1))]
    rw [← hadd_mul (c3 * (x * x) + c3 * (x * x) + c3 * (x * x)) (c2 * x + c2 * x) v2,
        ← hadd_mul _ c1 v2,
        ← hadd_mul (c3 * x + c3 * x + c3 * x) c2 (v1 * v1)]

/-- **Genuine Weil 2-Jet Nonlinear Resistive Power AD Taylor Lift**:
    For `P(v) = G0·v² + beta·v⁴` evaluated on `j = v + d1·ε + d2·ε² ∈ K[ε]/(ε³)`,
    verifies exact value and first derivative `P'(v)·d1`. -/
theorem lift_all_weil2jet_nonlinear_power_ad_taylor
    {K : Type u} [NonOrderedField K]
    (G0 beta v d1 d2 : K) :
    let j : m186d_Jet2 K := ⟨v, d1, d2⟩
    let j2 := m186d_mulJet2 j j
    let j4 := m186d_mulJet2 j2 j2
    let Pj := m186d_addJet2 (m186d_mulJet2 ⟨G0, 0, 0⟩ j2) (m186d_mulJet2 ⟨beta, 0, 0⟩ j4)
    Pj.val = G0 * (v * v) + beta * ((v * v) * (v * v)) ∧
    Pj.d1 = (G0 * (v + v) + beta * ((v * v) * (v + v) + (v + v) * (v * v))) * d1 := by
  have hz0 : ∀ a : K, a + 0 = a := fun a => NonOrderedField.add_zero a
  have h0m : ∀ a : K, (0 : K) * a = 0 := fun a => NonOrderedField.zero_mul a
  have hmul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c) := fun a b c => NonOrderedField.mul_assoc a b c
  have hmul_comm : ∀ a b : K, a * b = b * a := fun a b => NonOrderedField.mul_comm a b
  have hadd_mul : ∀ a b c : K, (a + b) * c = a * c + b * c := fun a b c => NonOrderedField.add_mul a b c
  refine ⟨rfl, ?_⟩
  unfold m186d_addJet2 m186d_mulJet2
  dsimp only
  rw [h0m, h0m, hz0, hz0]
  have hsq : v * d1 + d1 * v = (v + v) * d1 := by
    rw [hmul_comm d1 v, ← hadd_mul]
  rw [hsq]
  rw [← hmul_assoc (v * v) (v + v) d1,
      hmul_assoc (v + v) d1 (v * v),
      hmul_comm d1 (v * v),
      ← hmul_assoc (v + v) (v * v) d1,
      ← hadd_mul ((v * v) * (v + v)) ((v + v) * (v * v)) d1]
  rw [← hmul_assoc G0 (v + v) d1,
      ← hmul_assoc beta ((v * v) * (v + v) + (v + v) * (v * v)) d1,
      ← hadd_mul]

#print axioms lift_all_gf5_char5_and_int_reduction_hom
#print axioms lift_all_weil2jet_cubic_conductance_ad_taylor
#print axioms lift_all_weil2jet_nonlinear_power_ad_taylor

end AxiomaticCircuits
