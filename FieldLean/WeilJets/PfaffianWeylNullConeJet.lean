import FieldLean.WeilJets.LocalRingUnits
import FieldLean.WeilJets.JetMaxwellTorsion
import FieldLean.WeilJets.TransformerReciprocityJet
import FieldLean.Physics.PhotovoltaicMultisystem
import FieldLean.Topology.HigherDimLinksSheavesFractons

set_option autoImplicit false

namespace AxiomaticCircuits
universe u

/-!
# FieldLean.Emergent.Cross06
Cross-domain synthesis linking:
- `M191.T06` & `M191.T16` (3D Weyl semimetal null cone, chiral anomaly, 4D Spin-1
  flat-band dark mode, and 4D Maxwell skew-symmetric Pfaffian `(E · B)²`),
- `Lift01`, `Lift04`, & `Lift06` (ring Poynting & 2-cap power identities, Weil 2-jet
  Taylor/Boltzmann exponential homomorphism, and `GF5` 125-element local ring split),
- `M190.S07` (Weil 2-jet PV harvested power & MPP load-matching tolerance shielding)
across `[NonOrderedField K]`, `GF5`, `cotsJet_Jet2 K`, and `cotsJet_Jet2 GF5`.
-/

/-! ## Section 1: Ring-Level Helper Lemmas -/


/-! ## Section 2: 4D Maxwell Pfaffian & Spin-1 Dark Mode over Weil 2-Jets -/

/-- Exact 4D Maxwell Pfaffian `(E · B)²`, global chiral charge conservation,
    valley-weighted axial pumping, and Spin-1 flat-band dark mode over the
    Weil 2-jet ring `JR := disc_ringJet2CommRingCore C`. When the nominal
    fields are transverse (`(E · B).val = 0`), both the nominal Pfaffian and
    its first-order perturbation drift vanish identically, leaving a pure
    second-order quadratic anomaly `((E · B).d1)²`. -/
theorem cross06_jet2_pfaffian_and_spin1_dark_mode {R : Type u} (C : smc_CommRingCore R)
    (ex ey ez bx by_ bz chi dx dy dz : cotsJet_Jet2 R)
    (h_transverse :
      let JR := disc_ringJet2CommRingCore C
      (JR.add (JR.add (JR.mul ex bx) (JR.mul ey by_)) (JR.mul ez bz)).val = C.zero) :
    let JR := disc_ringJet2CommRingCore C
    let eb := JR.add (JR.add (JR.mul ex bx) (JR.mul ey by_)) (JR.mul ez bz)
    let detF := t16_det4_skew_F JR ex ey ez bx by_ bz
    let dm := t16_mat3_mul_vec JR (t16_spin1_bloch JR dx dy dz) ⟨dx, dy, dz⟩
    -- 1. Full 2-jet 4D Maxwell Pfaffian identity
    detF = JR.mul eb eb ∧
    -- 2. Transverse nominal fields shield both val and d1 of det4(F)
    (detF.val = C.zero ∧ detF.d1 = C.zero ∧ detF.d2 = C.mul eb.d1 eb.d1) ∧
    -- 3. Global chiral charge conservation & axial pumping across all 3 jet components
    (JR.add (JR.mul chi (JR.mul ez bz)) (JR.mul (JR.neg chi) (JR.mul ez bz)) = JR.zero) ∧
    (JR.add (JR.mul chi (JR.mul chi (JR.mul ez bz)))
            (JR.mul (JR.neg chi) (JR.mul (JR.neg chi) (JR.mul ez bz))) =
      JR.mul (JR.add (JR.mul chi chi) (JR.mul chi chi)) (JR.mul ez bz)) ∧
    -- 4. Spin-1 flat-band dark mode holds across all 3 (val, d1, d2) components
    (dm.x.val = C.zero ∧ dm.x.d1 = C.zero ∧ dm.x.d2 = C.zero ∧
     dm.y.val = C.zero ∧ dm.y.d1 = C.zero ∧ dm.y.d2 = C.zero ∧
     dm.z.val = C.zero ∧ dm.z.d1 = C.zero ∧ dm.z.d2 = C.zero) := by
  let JR := disc_ringJet2CommRingCore C
  let eb := JR.add (JR.add (JR.mul ex bx) (JR.mul ey by_)) (JR.mul ez bz)
  have hDet : t16_det4_skew_F JR ex ey ez bx by_ bz = JR.mul eb eb :=
    t16_pfaffian_4d_det_eq_eb_sq JR ex ey ez bx by_ bz
  have hVal : (t16_det4_skew_F JR ex ey ez bx by_ bz).val = C.zero := by
    rw [hDet]
    change C.mul eb.val eb.val = C.zero
    rw [h_transverse, AlgebraStd.Ring.zero_mul]
  have hD1 : (t16_det4_skew_F JR ex ey ez bx by_ bz).d1 = C.zero := by
    rw [hDet]
    change C.add (C.mul eb.val eb.d1) (C.mul eb.d1 eb.val) = C.zero
    rw [h_transverse, AlgebraStd.Ring.zero_mul, AlgebraStd.Ring.mul_zero, C.add_zero]
  have hD2 : (t16_det4_skew_F JR ex ey ez bx by_ bz).d2 = C.mul eb.d1 eb.d1 := by
    rw [hDet]
    change C.add (C.add (C.mul eb.val eb.d2) (C.mul eb.d1 eb.d1)) (C.mul eb.d2 eb.val) =
      C.mul eb.d1 eb.d1
    rw [h_transverse, AlgebraStd.Ring.zero_mul, AlgebraStd.Ring.mul_zero, C.zero_add, C.add_zero]
  have hCons : JR.add (JR.mul chi (JR.mul ez bz)) (JR.mul (JR.neg chi) (JR.mul ez bz)) = JR.zero :=
    t16_chiral_anomaly_global_conservation JR chi ez bz
  have hPump :
      JR.add (JR.mul chi (JR.mul chi (JR.mul ez bz)))
             (JR.mul (JR.neg chi) (JR.mul (JR.neg chi) (JR.mul ez bz))) =
      JR.mul (JR.add (JR.mul chi chi) (JR.mul chi chi)) (JR.mul ez bz) :=
    t16_chiral_anomaly_axial_pumping JR chi ez bz
  have hDark := t16_spin1_flat_band_zero_mode JR dx dy dz
  have hx : (t16_mat3_mul_vec JR (t16_spin1_bloch JR dx dy dz) ⟨dx, dy, dz⟩).x = JR.zero :=
    congrArg t16_Vec3.x hDark
  have hy : (t16_mat3_mul_vec JR (t16_spin1_bloch JR dx dy dz) ⟨dx, dy, dz⟩).y = JR.zero :=
    congrArg t16_Vec3.y hDark
  have hz : (t16_mat3_mul_vec JR (t16_spin1_bloch JR dx dy dz) ⟨dx, dy, dz⟩).z = JR.zero :=
    congrArg t16_Vec3.z hDark
  exact ⟨hDet,
         ⟨hVal, hD1, hD2⟩,
         hCons,
         hPump,
         ⟨congrArg FieldLean.Core.UJet2.val hx, congrArg FieldLean.Core.UJet2.d1 hx, congrArg FieldLean.Core.UJet2.d2 hx,
          congrArg FieldLean.Core.UJet2.val hy, congrArg FieldLean.Core.UJet2.d1 hy, congrArg FieldLean.Core.UJet2.d2 hy,
          congrArg FieldLean.Core.UJet2.val hz, congrArg FieldLean.Core.UJet2.d1 hz, congrArg FieldLean.Core.UJet2.d2 hz⟩⟩

/-! ## Section 3: Weyl Chiral-Anomaly × `Lift06` Boltzmann 2-Jet × `M190.S07` MPP Shielding -/

/-- Combined 3-way synthesis linking:
    1. `M191.T16` 4D Maxwell Pfaffian (`det4(F) = (E·B)²`) & Spin-1 flat-band dark mode
       over `JR := disc_ringJet2CommRingCore (univNoFToCommRingCore K)`,
    2. `Lift06` Weil 2-jet Boltzmann exponential homomorphism (`lift06_jet2Exp`),
    3. `M190.S07` `pv_s07_pvHarvestedPowerJet2` & `pv_s07_powerMatchJet2`.
    At the PV Maximum Power Point (`m = 0`) under transverse nominal fields (`(E·B).val = 0`),
    first-order load-mismatch power loss, first-order PV harvested power drift, AND
    first-order 4D Maxwell Pfaffian drift all vanish simultaneously. -/
theorem cross06_pv_mpp_pfaffian_shielded_boltzmann_diode {K : Type u} [NonOrderedField K]
    (h2 : (1 : K) + (1 : K) ≠ 0)
    (I_ph G_sh i_D_0 g_D_tan c2 v0 δ1 δ2 : K)
    (h_mpp :
      let CK := univNoFToCommRingCore K
      CK.sub (CK.sub I_ph (CK.add i_D_0 (CK.mul G_sh v0)))
             (CK.mul v0 (CK.add g_D_tan G_sh)) = CK.zero)
    {expK : K → K} (hExpK : lift06_HomomorphicBoltzmannExpLaw (univNoFToCommRingCore K) expK)
    (ex ey ez bx by_ bz dx dy dz : cotsJet_Jet2 K)
    (h_transverse :
      let JR := disc_ringJet2CommRingCore (univNoFToCommRingCore K)
      (JR.add (JR.add (JR.mul ex bx) (JR.mul ey by_)) (JR.mul ez bz)).val = (0 : K)) :
    let CK := univNoFToCommRingCore K
    let halfK := NonOrderedField.inv ((1 : K) + (1 : K))
    let JR := disc_ringJet2CommRingCore CK
    let Jmatch := pv_s07_powerMatchJet2 (⟨(1 : K), δ1, δ2⟩ : pv_s07_Jet2 K)
    let Ppv := pv_s07_pvHarvestedPowerJet2 CK I_ph G_sh i_D_0 g_D_tan c2 v0 ⟨v0, δ1, δ2⟩
    let eb := JR.add (JR.add (JR.mul ex bx) (JR.mul ey by_)) (JR.mul ez bz)
    let detF := t16_det4_skew_F JR ex ey ez bx by_ bz
    let dm := t16_mat3_mul_vec JR (t16_spin1_bloch JR dx dy dz) ⟨dx, dy, dz⟩
    -- 1. First-order load-mismatch power loss vanishes
    (Jmatch.val = (1 : K) ∧ Jmatch.d1 = (0 : K)) ∧
    -- 2. First-order harvested PV power drift vanishes at MPP
    (Ppv.d1 = (0 : K)) ∧
    -- 3. Both val and d1 of 4D Maxwell Pfaffian vanish under transverse nominal fields
    (detF.val = (0 : K) ∧ detF.d1 = (0 : K) ∧ detF.d2 = CK.mul eb.d1 eb.d1) ∧
    -- 4. Lift06 Boltzmann exponential homomorphism lifts to cotsJet_Jet2 K
    lift06_HomomorphicBoltzmannExpLaw JR (lift06_jet2Exp CK halfK expK) ∧
    -- 5. Spin-1 flat-band dark mode holds across all 3 jet components
    (dm.x = JR.zero ∧ dm.y = JR.zero ∧ dm.z = JR.zero) := by
  let CK := univNoFToCommRingCore K
  let halfK := NonOrderedField.inv ((1 : K) + (1 : K))
  let JR := disc_ringJet2CommRingCore CK
  have hMatch := pv_s07_nof_power_match_jet2_zero_d1 h2 δ1 δ2
  have hMatchVal : (pv_s07_powerMatchJet2 (⟨(1 : K), δ1, δ2⟩ : pv_s07_Jet2 K)).val = (1 : K) :=
    congrArg FieldLean.Core.UJet2.val hMatch.1
  have hPpvClosed := pv_s07_pv_harvested_power_jet2_closed_form CK I_ph G_sh i_D_0 g_D_tan c2 v0 δ1 δ2
  have hPpvD1 : (pv_s07_pvHarvestedPowerJet2 CK I_ph G_sh i_D_0 g_D_tan c2 v0 ⟨v0, δ1, δ2⟩).d1 =
      (0 : K) := by
    rw [hPpvClosed]
    dsimp only
    rw [h_mpp]
    exact AlgebraStd.Ring.zero_mul CK δ1
  have hTwoHalfK : CK.add halfK halfK = CK.one := by
    calc CK.add halfK halfK
        = CK.mul (CK.add CK.one CK.one) halfK := by
            rw [_root_.AxiomaticCircuits.smc_CommRingCore.right_distrib CK, CK.one_mul]
      _ = CK.one := NonOrderedField.mul_inv_cancel h2
  have hJetExp := (lift06_jet2_taylor_zero_anchored_and_exp_hom CK halfK hTwoHalfK
    (f := fun x => x) (f' := fun _ => CK.one) (f'' := fun _ => CK.zero) rfl hExpK).2.2.2.2.2
  have hPfaff := cross06_jet2_pfaffian_and_spin1_dark_mode CK ex ey ez bx by_ bz JR.zero dx dy dz h_transverse
  have hDark := t16_spin1_flat_band_zero_mode JR dx dy dz
  exact ⟨⟨hMatchVal, hMatch.2⟩,
         hPpvD1,
         hPfaff.2.1,
         hJetExp,
         ⟨congrArg t16_Vec3.x hDark, congrArg t16_Vec3.y hDark, congrArg t16_Vec3.z hDark⟩⟩

/-! ## Section 4: `Lift04` Poynting & Two-Cap Power Balance × `T06` Weyl × `T16` Chiral Anomaly -/

/-- Term-level synthesis of `Lift04`'s ring Poynting & 2-cap Weil 2-jet power balance
    with `M191.T06` Weyl-pair chirality cancellation and `M191.T16` global chiral anomaly
    charge conservation over `JR := disc_ringJet2CommRingCore C`. -/
theorem cross06_poynting_chiral_jet2_power_balance {R : Type u} (C : smc_CommRingCore R)
    {N0 N1 N2 : Nat} (X : lift04_RingFieldComplex (disc_ringJet2CommRingCore C) N0 N1 N2)
    (E J dD dJ eta Lambda : Fin N1 → cotsJet_Jet2 R) (H dB : Fin N2 → cotsJet_Jet2 R)
    (h_faraday : ∀ f : Fin N2, X.curlOp E f = (disc_ringJet2CommRingCore C).neg (dB f))
    (h_ampere  : ∀ e : Fin N1, X.curlStar H e = (disc_ringJet2CommRingCore C).add (J e) (dD e))
    (h_drude   : ∀ e : Fin N1, E e =
      (disc_ringJet2CommRingCore C).add
        ((disc_ringJet2CommRingCore C).mul (eta e) (J e))
        ((disc_ringJet2CommRingCore C).mul (Lambda e) (dJ e)))
    {invC1 invC2 L R_wire : cotsJet_Jet2 R} {s : lift04_RingLoopState (cotsJet_Jet2 R)}
    (h_loop : lift04_RingTwoCapLaws (disc_ringJet2CommRingCore C) invC1 invC2 L R_wire s)
    (vx vy vz chi ez bz : cotsJet_Jet2 R) :
    let JR := disc_ringJet2CommRingCore C
    let S_poynt := JR.add
      (JR.add
        (JR.add (univRingDot JR E dD) (univRingDot JR H dB))
        (univRingFinSum JR N1 (fun e => JR.mul (J e) (JR.mul (Lambda e) (dJ e)))))
      (univRingFinSum JR N1 (fun e => JR.mul (eta e) (JR.mul (J e) (J e))))
    let P_loop := JR.add
      (JR.add
        (JR.add (JR.mul (JR.mul s.q1 invC1) s.dq1) (JR.mul (JR.mul s.q2 invC2) s.dq2))
        (JR.mul (JR.mul L s.i) s.di))
      (JR.mul R_wire (JR.mul s.i s.i))
    (S_poynt.val = C.zero ∧ S_poynt.d1 = C.zero ∧ S_poynt.d2 = C.zero) ∧
    (P_loop.val = C.zero ∧ P_loop.d1 = C.zero ∧ P_loop.d2 = C.zero) ∧
    (JR.add (JR.mul (JR.mul vx vy) (JR.neg vz)) (JR.mul (JR.mul vx vy) vz) = JR.zero) ∧
    (JR.add (JR.mul chi (JR.mul ez bz)) (JR.mul (JR.neg chi) (JR.mul ez bz)) = JR.zero) := by
  let JR := disc_ringJet2CommRingCore C
  have hPoynt := lift04_ring_poynting_identity JR X E J dD dJ eta Lambda H dB h_faraday h_ampere h_drude
  have hLoop := lift04_two_cap_power_identity_jet2_components C h_loop
  exact ⟨⟨congrArg FieldLean.Core.UJet2.val hPoynt, congrArg FieldLean.Core.UJet2.d1 hPoynt, congrArg FieldLean.Core.UJet2.d2 hPoynt⟩,
         hLoop,
         t06_weyl_pair_cancellation JR vx vy vz,
         t16_chiral_anomaly_global_conservation JR chi ez bz⟩

/-! ## Section 5: `25 = 25` Galois Bijection (`T06` `GF5³` Weyl Null Cone ↔ `Lift01` `cotsJet_Jet2 GF5` Maximal Ideal) -/

/-- Embedding `GF5 × GF5` into the nilpotent maximal ideal `{u ∈ cotsJet_Jet2 GF5 | u.val = 0}`. -/
def cross06_gf5_pair_to_nilp (p : GF5 × GF5) : { u : cotsJet_Jet2 GF5 // u.val = GF5.z0 } :=
  ⟨⟨GF5.z0, p.1, p.2⟩, rfl⟩

/-- Inverse projection from the nilpotent maximal ideal `{u ∈ cotsJet_Jet2 GF5 | u.val = 0}` to `GF5 × GF5`. -/
def cross06_gf5_nilp_to_pair (u : { u : cotsJet_Jet2 GF5 // u.val = GF5.z0 }) : GF5 × GF5 :=
  (u.1.d1, u.1.d2)

def cross06_gf5All : List GF5 :=
  [GF5.z0, GF5.z1, GF5.z2, GF5.z3, GF5.z4]

def cross06_gf5Jet2All : List (cotsJet_Jet2 GF5) :=
  cross06_gf5All.flatMap (fun a =>
    cross06_gf5All.flatMap (fun b =>
      cross06_gf5All.map (fun c => ⟨a, b, c⟩)))

def cross06_gf5IsZeroVal (u : cotsJet_Jet2 GF5) : Bool :=
  match u.val with | GF5.z0 => true | _ => false

def cross06_gf5Vec3All : List (GF5 × GF5 × GF5) :=
  cross06_gf5All.flatMap (fun a =>
    cross06_gf5All.flatMap (fun b =>
      cross06_gf5All.map (fun c => (a, b, c))))

def cross06_gf5IsNullVec (v : GF5 × GF5 × GF5) : Bool :=
  match t06_gf5_norm_sq v.1 v.2.1 v.2.2 with
  | GF5.z0 => true
  | _ => false

def cross06_gf5NullConeList : List (GF5 × GF5 × GF5) :=
  cross06_gf5Vec3All.filter cross06_gf5IsNullVec

def cross06_gf5NilpJetList : List (cotsJet_Jet2 GF5) :=
  cross06_gf5Jet2All.filter cross06_gf5IsZeroVal

/-- Explicit bijection mapping each of the 25 isotropic `GF5³` Weyl null-cone wavevectors
    `(dx, dy, dz)` (`dx² + dy² + dz² = 0 mod 5`) to a distinct nilpotent 2-jet
    `⟨0, d1, d2⟩ ∈ cotsJet_Jet2 GF5`. -/
def cross06_gf5NullToNilp : GF5 × GF5 × GF5 → cotsJet_Jet2 GF5
  | (GF5.z0, GF5.z0, GF5.z0) => ⟨GF5.z0, GF5.z0, GF5.z0⟩
  | (GF5.z0, GF5.z1, GF5.z2) => ⟨GF5.z0, GF5.z0, GF5.z1⟩
  | (GF5.z0, GF5.z1, GF5.z3) => ⟨GF5.z0, GF5.z0, GF5.z2⟩
  | (GF5.z0, GF5.z2, GF5.z1) => ⟨GF5.z0, GF5.z0, GF5.z3⟩
  | (GF5.z0, GF5.z2, GF5.z4) => ⟨GF5.z0, GF5.z0, GF5.z4⟩
  | (GF5.z0, GF5.z3, GF5.z1) => ⟨GF5.z0, GF5.z1, GF5.z0⟩
  | (GF5.z0, GF5.z3, GF5.z4) => ⟨GF5.z0, GF5.z1, GF5.z1⟩
  | (GF5.z0, GF5.z4, GF5.z2) => ⟨GF5.z0, GF5.z1, GF5.z2⟩
  | (GF5.z0, GF5.z4, GF5.z3) => ⟨GF5.z0, GF5.z1, GF5.z3⟩
  | (GF5.z1, GF5.z0, GF5.z2) => ⟨GF5.z0, GF5.z1, GF5.z4⟩
  | (GF5.z1, GF5.z0, GF5.z3) => ⟨GF5.z0, GF5.z2, GF5.z0⟩
  | (GF5.z1, GF5.z2, GF5.z0) => ⟨GF5.z0, GF5.z2, GF5.z1⟩
  | (GF5.z1, GF5.z3, GF5.z0) => ⟨GF5.z0, GF5.z2, GF5.z2⟩
  | (GF5.z2, GF5.z0, GF5.z1) => ⟨GF5.z0, GF5.z2, GF5.z3⟩
  | (GF5.z2, GF5.z0, GF5.z4) => ⟨GF5.z0, GF5.z2, GF5.z4⟩
  | (GF5.z2, GF5.z1, GF5.z0) => ⟨GF5.z0, GF5.z3, GF5.z0⟩
  | (GF5.z2, GF5.z4, GF5.z0) => ⟨GF5.z0, GF5.z3, GF5.z1⟩
  | (GF5.z3, GF5.z0, GF5.z1) => ⟨GF5.z0, GF5.z3, GF5.z2⟩
  | (GF5.z3, GF5.z0, GF5.z4) => ⟨GF5.z0, GF5.z3, GF5.z3⟩
  | (GF5.z3, GF5.z1, GF5.z0) => ⟨GF5.z0, GF5.z3, GF5.z4⟩
  | (GF5.z3, GF5.z4, GF5.z0) => ⟨GF5.z0, GF5.z4, GF5.z0⟩
  | (GF5.z4, GF5.z0, GF5.z2) => ⟨GF5.z0, GF5.z4, GF5.z1⟩
  | (GF5.z4, GF5.z0, GF5.z3) => ⟨GF5.z0, GF5.z4, GF5.z2⟩
  | (GF5.z4, GF5.z2, GF5.z0) => ⟨GF5.z0, GF5.z4, GF5.z3⟩
  | (GF5.z4, GF5.z3, GF5.z0) => ⟨GF5.z0, GF5.z4, GF5.z4⟩
  | _ => ⟨GF5.z0, GF5.z0, GF5.z0⟩

/-- Explicit inverse bijection mapping each of the 25 nilpotent 2-jets `⟨0, d1, d2⟩`
    back to its unique isotropic `GF5³` Weyl null-cone wavevector. -/
def cross06_gf5NilpToNull : cotsJet_Jet2 GF5 → GF5 × GF5 × GF5
  | ⟨GF5.z0, GF5.z0, GF5.z0⟩ => (GF5.z0, GF5.z0, GF5.z0)
  | ⟨GF5.z0, GF5.z0, GF5.z1⟩ => (GF5.z0, GF5.z1, GF5.z2)
  | ⟨GF5.z0, GF5.z0, GF5.z2⟩ => (GF5.z0, GF5.z1, GF5.z3)
  | ⟨GF5.z0, GF5.z0, GF5.z3⟩ => (GF5.z0, GF5.z2, GF5.z1)
  | ⟨GF5.z0, GF5.z0, GF5.z4⟩ => (GF5.z0, GF5.z2, GF5.z4)
  | ⟨GF5.z0, GF5.z1, GF5.z0⟩ => (GF5.z0, GF5.z3, GF5.z1)
  | ⟨GF5.z0, GF5.z1, GF5.z1⟩ => (GF5.z0, GF5.z3, GF5.z4)
  | ⟨GF5.z0, GF5.z1, GF5.z2⟩ => (GF5.z0, GF5.z4, GF5.z2)
  | ⟨GF5.z0, GF5.z1, GF5.z3⟩ => (GF5.z0, GF5.z4, GF5.z3)
  | ⟨GF5.z0, GF5.z1, GF5.z4⟩ => (GF5.z1, GF5.z0, GF5.z2)
  | ⟨GF5.z0, GF5.z2, GF5.z0⟩ => (GF5.z1, GF5.z0, GF5.z3)
  | ⟨GF5.z0, GF5.z2, GF5.z1⟩ => (GF5.z1, GF5.z2, GF5.z0)
  | ⟨GF5.z0, GF5.z2, GF5.z2⟩ => (GF5.z1, GF5.z3, GF5.z0)
  | ⟨GF5.z0, GF5.z2, GF5.z3⟩ => (GF5.z2, GF5.z0, GF5.z1)
  | ⟨GF5.z0, GF5.z2, GF5.z4⟩ => (GF5.z2, GF5.z0, GF5.z4)
  | ⟨GF5.z0, GF5.z3, GF5.z0⟩ => (GF5.z2, GF5.z1, GF5.z0)
  | ⟨GF5.z0, GF5.z3, GF5.z1⟩ => (GF5.z2, GF5.z4, GF5.z0)
  | ⟨GF5.z0, GF5.z3, GF5.z2⟩ => (GF5.z3, GF5.z0, GF5.z1)
  | ⟨GF5.z0, GF5.z3, GF5.z3⟩ => (GF5.z3, GF5.z0, GF5.z4)
  | ⟨GF5.z0, GF5.z3, GF5.z4⟩ => (GF5.z3, GF5.z1, GF5.z0)
  | ⟨GF5.z0, GF5.z4, GF5.z0⟩ => (GF5.z3, GF5.z4, GF5.z0)
  | ⟨GF5.z0, GF5.z4, GF5.z1⟩ => (GF5.z4, GF5.z0, GF5.z2)
  | ⟨GF5.z0, GF5.z4, GF5.z2⟩ => (GF5.z4, GF5.z0, GF5.z3)
  | ⟨GF5.z0, GF5.z4, GF5.z3⟩ => (GF5.z4, GF5.z2, GF5.z0)
  | ⟨GF5.z0, GF5.z4, GF5.z4⟩ => (GF5.z4, GF5.z3, GF5.z0)
  | _ => (GF5.z0, GF5.z0, GF5.z0)

abbrev Cross06Gf5NullCone := { v : GF5 × GF5 × GF5 // t06_gf5_norm_sq v.1 v.2.1 v.2.2 = GF5.z0 }
abbrev Cross06Gf5NilpIdeal := { u : cotsJet_Jet2 GF5 // u.val = GF5.z0 }

def cross06_gf5NullCone_to_nilpSub (v : Cross06Gf5NullCone) : Cross06Gf5NilpIdeal :=
  ⟨cross06_gf5NullToNilp v.1, by
    rcases v with ⟨⟨a, b, c⟩, h⟩
    cases a <;> cases b <;> cases c <;> (first | rfl | cases h)⟩

def cross06_gf5NilpSub_to_nullCone (u : Cross06Gf5NilpIdeal) : Cross06Gf5NullCone :=
  ⟨cross06_gf5NilpToNull u.1, by
    rcases u with ⟨⟨v, d1, d2⟩, h⟩
    cases v <;> (try cases h)
    cases d1 <;> cases d2 <;> rfl⟩

/-- Explicit verified subtype bijection between the 25-element `GF5` 3D Weyl null cone
    and the 25-element nilpotent maximal ideal `{u ∈ cotsJet_Jet2 GF5 | u.val = 0}`. -/
theorem cross06_gf5_null_cone_explicit_bijection :
    cross06_gf5NullConeList.length = 25 ∧
    cross06_gf5NilpJetList.length = 25 ∧
    (∀ v : Cross06Gf5NullCone,
      cross06_gf5NilpSub_to_nullCone (cross06_gf5NullCone_to_nilpSub v) = v) ∧
    (∀ u : Cross06Gf5NilpIdeal,
      cross06_gf5NullCone_to_nilpSub (cross06_gf5NilpSub_to_nullCone u) = u) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro ⟨⟨a, b, c⟩, h⟩
    cases a <;> cases b <;> cases c <;> (first | rfl | cases h)
  · intro ⟨⟨v, d1, d2⟩, h⟩
    cases v <;> (try cases h)
    cases d1 <;> cases d2 <;> rfl

/-- **𝔽₅ˣ-Scaling Equivariance & Projective Null-Ray Decomposition**:
    1. The isotropic cone `dx² + dy² + dz² = 0` in `𝔽₅³` is invariant under every scalar `t ∈ 𝔽₅`.
    2. The `6` canonical projective null-ray representatives
       `(0,1,2), (0,1,3), (1,0,2), (1,0,3), (1,2,0), (1,3,0)` are all isotropic and nonzero.
    3. Every one of the `25` null-cone points is either the origin `(0,0,0)` or a unique nonzero
       scalar multiple `t ∈ 𝔽₅ˣ = {1,2,3,4}` of one of those `6` projective null lines (`1 + 6 × 4 = 25`). -/
theorem cross06_gf5_null_cone_projective_ray_decomposition :
    let reps : List (GF5 × GF5 × GF5) :=
      [(GF5.z0, GF5.z1, GF5.z2), (GF5.z0, GF5.z1, GF5.z3),
       (GF5.z1, GF5.z0, GF5.z2), (GF5.z1, GF5.z0, GF5.z3),
       (GF5.z1, GF5.z2, GF5.z0), (GF5.z1, GF5.z3, GF5.z0)]
    let nzScalars : List GF5 := [GF5.z1, GF5.z2, GF5.z3, GF5.z4]
    -- (1) Equivariance under all t ∈ GF5
    (∀ (t dx dy dz : GF5),
      t06_gf5_norm_sq dx dy dz = GF5.z0 →
      t06_gf5_norm_sq (GF5.mul t dx) (GF5.mul t dy) (GF5.mul t dz) = GF5.z0) ∧
    -- (2) 6 projective null lines × 4 nonzero scalars + 1 origin = 25
    (reps.length = 6 ∧ nzScalars.length = 4 ∧ 1 + reps.length * nzScalars.length = 25) ∧
    -- (3) Every representative lies on the null cone and is nonzero
    (∀ v ∈ reps, t06_gf5_norm_sq v.1 v.2.1 v.2.2 = GF5.z0 ∧ v ≠ (GF5.z0, GF5.z0, GF5.z0)) ∧
    -- (4) Exact ray membership: every null vector is either (0,0,0) or t • r for some r ∈ reps, t ∈ GF5ˣ
    (∀ dx dy dz : GF5,
      t06_gf5_norm_sq dx dy dz = GF5.z0 →
      (dx, dy, dz) = (GF5.z0, GF5.z0, GF5.z0) ∨
      ∃ r ∈ reps, ∃ t ∈ nzScalars,
        (dx, dy, dz) = (GF5.mul t r.1, GF5.mul t r.2.1, GF5.mul t r.2.2)) := by
  refine ⟨?_, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro t dx dy dz h
    cases dx <;> cases dy <;> cases dz <;> (try cases h) <;> cases t <;> rfl
  · intro v hv
    cases hv with
    | head _ => exact ⟨rfl, fun h => by cases h⟩
    | tail _ hv =>
      cases hv with
      | head _ => exact ⟨rfl, fun h => by cases h⟩
      | tail _ hv =>
        cases hv with
        | head _ => exact ⟨rfl, fun h => by cases h⟩
        | tail _ hv =>
          cases hv with
          | head _ => exact ⟨rfl, fun h => by cases h⟩
          | tail _ hv =>
            cases hv with
            | head _ => exact ⟨rfl, fun h => by cases h⟩
            | tail _ hv =>
              cases hv with
              | head _ => exact ⟨rfl, fun h => by cases h⟩
              | tail _ hv => cases hv
  · intro dx dy dz h
    cases dx <;> cases dy <;> cases dz <;> (try cases h)
    · exact Or.inl rfl
    · exact Or.inr ⟨(GF5.z0, GF5.z1, GF5.z2), .head _, GF5.z1, .head _, rfl⟩
    · exact Or.inr ⟨(GF5.z0, GF5.z1, GF5.z3), .tail _ (.head _), GF5.z1, .head _, rfl⟩
    · exact Or.inr ⟨(GF5.z0, GF5.z1, GF5.z3), .tail _ (.head _), GF5.z2, .tail _ (.head _), rfl⟩
    · exact Or.inr ⟨(GF5.z0, GF5.z1, GF5.z2), .head _, GF5.z2, .tail _ (.head _), rfl⟩
    · exact Or.inr ⟨(GF5.z0, GF5.z1, GF5.z2), .head _, GF5.z3, .tail _ (.tail _ (.head _)), rfl⟩
    · exact Or.inr ⟨(GF5.z0, GF5.z1, GF5.z3), .tail _ (.head _), GF5.z3, .tail _ (.tail _ (.head _)), rfl⟩
    · exact Or.inr ⟨(GF5.z0, GF5.z1, GF5.z3), .tail _ (.head _), GF5.z4, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩
    · exact Or.inr ⟨(GF5.z0, GF5.z1, GF5.z2), .head _, GF5.z4, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩
    · exact Or.inr ⟨(GF5.z1, GF5.z0, GF5.z2), .tail _ (.tail _ (.head _)), GF5.z1, .head _, rfl⟩
    · exact Or.inr ⟨(GF5.z1, GF5.z0, GF5.z3), .tail _ (.tail _ (.tail _ (.head _))), GF5.z1, .head _, rfl⟩
    · exact Or.inr ⟨(GF5.z1, GF5.z2, GF5.z0), .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), GF5.z1, .head _, rfl⟩
    · exact Or.inr ⟨(GF5.z1, GF5.z3, GF5.z0), .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), GF5.z1, .head _, rfl⟩
    · exact Or.inr ⟨(GF5.z1, GF5.z0, GF5.z3), .tail _ (.tail _ (.tail _ (.head _))), GF5.z2, .tail _ (.head _), rfl⟩
    · exact Or.inr ⟨(GF5.z1, GF5.z0, GF5.z2), .tail _ (.tail _ (.head _)), GF5.z2, .tail _ (.head _), rfl⟩
    · exact Or.inr ⟨(GF5.z1, GF5.z3, GF5.z0), .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), GF5.z2, .tail _ (.head _), rfl⟩
    · exact Or.inr ⟨(GF5.z1, GF5.z2, GF5.z0), .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), GF5.z2, .tail _ (.head _), rfl⟩
    · exact Or.inr ⟨(GF5.z1, GF5.z0, GF5.z2), .tail _ (.tail _ (.head _)), GF5.z3, .tail _ (.tail _ (.head _)), rfl⟩
    · exact Or.inr ⟨(GF5.z1, GF5.z0, GF5.z3), .tail _ (.tail _ (.tail _ (.head _))), GF5.z3, .tail _ (.tail _ (.head _)), rfl⟩
    · exact Or.inr ⟨(GF5.z1, GF5.z2, GF5.z0), .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), GF5.z3, .tail _ (.tail _ (.head _)), rfl⟩
    · exact Or.inr ⟨(GF5.z1, GF5.z3, GF5.z0), .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), GF5.z3, .tail _ (.tail _ (.head _)), rfl⟩
    · exact Or.inr ⟨(GF5.z1, GF5.z0, GF5.z3), .tail _ (.tail _ (.tail _ (.head _))), GF5.z4, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩
    · exact Or.inr ⟨(GF5.z1, GF5.z0, GF5.z2), .tail _ (.tail _ (.head _)), GF5.z4, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩
    · exact Or.inr ⟨(GF5.z1, GF5.z3, GF5.z0), .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), GF5.z4, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩
    · exact Or.inr ⟨(GF5.z1, GF5.z2, GF5.z0), .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), GF5.z4, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩

/-- Exact `25 = 25` Galois correspondence between:
    - `M191.T06`'s `25` isotropic 3D Weyl null-cone wavevectors `(dx, dy, dz) ∈ GF5³`
      satisfying `dx² + dy² + dz² = 0 (mod 5)` (equivalently `det H_Weyl = 0`), and
    - `Lift01`'s `25` nilpotent maximal-ideal elements `{u ∈ cotsJet_Jet2 GF5 | u.val = 0, u³ = 0}`
      inside the `125`-element finite local ring `cotsJet_Jet2 GF5`,
    verified by both cardinality and an explicit two-sided bijection on subtypes. -/
theorem cross06_gf5_weyl_null_cone_jet2_nilpotent_bijection :
    let J5 := disc_ringJet2CommRingCore univGF5CommRingCore
    (∀ (p : GF5 × GF5) (u : { u : cotsJet_Jet2 GF5 // u.val = GF5.z0 }),
      cross06_gf5_nilp_to_pair (cross06_gf5_pair_to_nilp p) = p ∧
      cross06_gf5_pair_to_nilp (cross06_gf5_nilp_to_pair u) = u) ∧
    (∀ p : GF5 × GF5,
      let u := (cross06_gf5_pair_to_nilp p).1
      J5.mul (J5.mul u u) u = J5.zero) ∧
    (∀ i : Fin 3,
      match i.val with
      | 0 => t06_gf5_count_null_all = 25
      | 1 => t06_gf5_count_null_all = (cross06_gf5Jet2All.filter cross06_gf5IsZeroVal).length
      | _ => cross06_gf5Jet2All.length = 125) ∧
    (t06_mat_det univGF5CommRingCore (t06_weyl_bloch univGF5CommRingCore GF5.z0 GF5.z1 GF5.z2 GF5.z0) =
      t06_czero univGF5CommRingCore) ∧
    (∀ (v : Cross06Gf5NullCone) (u : Cross06Gf5NilpIdeal),
      cross06_gf5NullConeList.length = 25 ∧
      cross06_gf5NilpSub_to_nullCone (cross06_gf5NullCone_to_nilpSub v) = v ∧
      cross06_gf5NullCone_to_nilpSub (cross06_gf5NilpSub_to_nullCone u) = u) := by
  have hLeft : ∀ p : GF5 × GF5, cross06_gf5_nilp_to_pair (cross06_gf5_pair_to_nilp p) = p := by
    intro ⟨a, b⟩; rfl
  have hRight : ∀ u : { u : cotsJet_Jet2 GF5 // u.val = GF5.z0 },
      cross06_gf5_pair_to_nilp (cross06_gf5_nilp_to_pair u) = u := by
    intro ⟨⟨v, d1, d2⟩, hv⟩
    cases hv
    rfl
  have hLiftNilp := fun u : cotsJet_Jet2 GF5 => ((lift01_slice_synthesis GF5).2.1 u).2.2.2.2
  have hNilp : ∀ p : GF5 × GF5,
      let J5 := disc_ringJet2CommRingCore univGF5CommRingCore
      let u := (cross06_gf5_pair_to_nilp p).1
      J5.mul (J5.mul u u) u = J5.zero := by
    intro ⟨a, b⟩
    exact hLiftNilp ⟨GF5.z0, a, b⟩ rfl
  have hLen125 : cross06_gf5Jet2All.length = 125 := rfl
  have hLen25 : (cross06_gf5Jet2All.filter cross06_gf5IsZeroVal).length = 25 := rfl
  have hCountEq : t06_gf5_count_null_all = (cross06_gf5Jet2All.filter cross06_gf5IsZeroVal).length := by
    rw [t06_gf5_null_cone_count_25, hLen25]
  have hWitness : t06_mat_det univGF5CommRingCore (t06_weyl_bloch univGF5CommRingCore GF5.z0 GF5.z1 GF5.z2 GF5.z0) =
      t06_czero univGF5CommRingCore :=
    (t06_gf5_weyl_det_zero_iff_null_cone GF5.z1 GF5.z2 GF5.z0).2 rfl
  rcases cross06_gf5_null_cone_explicit_bijection with ⟨hNullLen, _, hNullLeft, hNullRight⟩
  refine ⟨fun p u => ⟨hLeft p, hRight u⟩,
          hNilp,
          fun ⟨i, hi⟩ => ?_,
          hWitness,
          fun v u => ⟨hNullLen, hNullLeft v, hNullRight u⟩⟩
  match i with
  | 0 => exact t06_gf5_null_cone_count_25
  | 1 => exact hCountEq
  | 2 => exact hLen125
  | n + 3 => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hi))

/-! ## Section 6: Master Synthesis Theorem (`NonOrderedField K`, `GF5`, `Jet2 K`, `Jet2 GF5`) -/

theorem cross06_master_synthesis {K : Type u} [NonOrderedField K]
    (h2 : (1 : K) + (1 : K) ≠ 0)
    (I_ph G_sh i_D_0 g_D_tan c2 v0 δ1 δ2 : K)
    (h_mpp :
      let CK := univNoFToCommRingCore K
      CK.sub (CK.sub I_ph (CK.add i_D_0 (CK.mul G_sh v0)))
             (CK.mul v0 (CK.add g_D_tan G_sh)) = CK.zero)
    {expK : K → K} (hExpK : lift06_HomomorphicBoltzmannExpLaw (univNoFToCommRingCore K) expK)
    (ex ey ez bx by_ bz dx dy dz : cotsJet_Jet2 K)
    (h_transverse :
      let JR := disc_ringJet2CommRingCore (univNoFToCommRingCore K)
      (JR.add (JR.add (JR.mul ex bx) (JR.mul ey by_)) (JR.mul ez bz)).val = (0 : K))
    (ex5 ey5 ez5 bx5 by5 bz5 chi5 dx5 dy5 dz5 : cotsJet_Jet2 GF5)
    (h_transverse5 :
      let J5 := disc_ringJet2CommRingCore univGF5CommRingCore
      (J5.add (J5.add (J5.mul ex5 bx5) (J5.mul ey5 by5)) (J5.mul ez5 bz5)).val = GF5.z0) :
    let CK := univNoFToCommRingCore K
    let JR := disc_ringJet2CommRingCore CK
    let J5 := disc_ringJet2CommRingCore univGF5CommRingCore
    let Jmatch := pv_s07_powerMatchJet2 (⟨(1 : K), δ1, δ2⟩ : pv_s07_Jet2 K)
    let Ppv := pv_s07_pvHarvestedPowerJet2 CK I_ph G_sh i_D_0 g_D_tan c2 v0 ⟨v0, δ1, δ2⟩
    let detFK := t16_det4_skew_F JR ex ey ez bx by_ bz
    let detF5 := t16_det4_skew_F J5 ex5 ey5 ez5 bx5 by5 bz5
    let dm5 := t16_mat3_mul_vec J5 (t16_spin1_bloch J5 dx5 dy5 dz5) ⟨dx5, dy5, dz5⟩
    -- 1. K & Jet2 K: PV MPP shielding + transverse 4D Pfaffian shielding + Boltzmann 2-jet hom
    (Jmatch.d1 = (0 : K) ∧ Ppv.d1 = (0 : K) ∧ detFK.val = (0 : K) ∧ detFK.d1 = (0 : K)) ∧
    lift06_HomomorphicBoltzmannExpLaw JR
      (lift06_jet2Exp CK (NonOrderedField.inv ((1 : K) + (1 : K))) expK) ∧
    -- 2. GF5 & Jet2 GF5: 25 = 25 Weyl null-cone ↔ nilpotent maximal-ideal bijection
    (∀ i : Fin 3,
      match i.val with
      | 0 => t06_gf5_count_null_all = 25
      | 1 => t06_gf5_count_null_all = (cross06_gf5Jet2All.filter cross06_gf5IsZeroVal).length
      | _ => cross06_gf5Jet2All.length = 125) ∧
    -- 3. Jet2 GF5: transverse 4D Pfaffian shielding, chiral conservation, and Spin-1 dark mode
    (detF5.val = GF5.z0 ∧ detF5.d1 = GF5.z0) ∧
    (J5.add (J5.mul chi5 (J5.mul ez5 bz5)) (J5.mul (J5.neg chi5) (J5.mul ez5 bz5)) = J5.zero) ∧
    (dm5.x = J5.zero ∧ dm5.y = J5.zero ∧ dm5.z = J5.zero) := by
  have hK := cross06_pv_mpp_pfaffian_shielded_boltzmann_diode h2 I_ph G_sh i_D_0 g_D_tan c2 v0 δ1 δ2
    h_mpp hExpK ex ey ez bx by_ bz dx dy dz h_transverse
  have hBij := cross06_gf5_weyl_null_cone_jet2_nilpotent_bijection
  have h5 := cross06_jet2_pfaffian_and_spin1_dark_mode univGF5CommRingCore
    ex5 ey5 ez5 bx5 by5 bz5 chi5 dx5 dy5 dz5 h_transverse5
  have hDark5 := t16_spin1_flat_band_zero_mode
    (disc_ringJet2CommRingCore univGF5CommRingCore) dx5 dy5 dz5
  exact ⟨⟨hK.1.2, hK.2.1, hK.2.2.1.1, hK.2.2.1.2.1⟩,
         hK.2.2.2.1,
         hBij.2.2.1,
         ⟨h5.2.1.1, h5.2.1.2.1⟩,
         h5.2.2.1,
         ⟨congrArg t16_Vec3.x hDark5, congrArg t16_Vec3.y hDark5, congrArg t16_Vec3.z hDark5⟩⟩


/-- Unconditional concrete habitation of Boltzmann exponential homomorphism,
    Brillouin tanh zero-anchoring, and nilpotent Josephson trig/secant laws
    on `cotsJet_Jet2 K` (`2 ≠ 0`) and `cotsJet_Jet2 GF5` (`2⁻¹ = 3 mod 5`) with
    zero external `{expK}` hypothesis. -/
theorem cross06_unconditional_jet2_nil_boltzmann_and_trig {K : Type u} [NonOrderedField K]
    (h2 : (1 : K) + (1 : K) ≠ 0) :
    let CK := univNoFToCommRingCore K
    let halfK := NonOrderedField.inv ((1 : K) + (1 : K))
    let JR := disc_ringJet2CommRingCore CK
    let J5 := disc_ringJet2CommRingCore univGF5CommRingCore
    lift06_HomomorphicBoltzmannExpLaw JR (lift06_jet2NilExp CK halfK) ∧
    lift06_BrillouinTanhLaw JR (lift06_jet2NilTanh CK) ∧
    lift06_HomomorphicBoltzmannExpLaw J5 (lift06_jet2NilExp univGF5CommRingCore GF5.z3) ∧
    lift06_BrillouinTanhLaw J5 (lift06_jet2NilTanh univGF5CommRingCore) := by
  let CK := univNoFToCommRingCore K
  let halfK := NonOrderedField.inv ((1 : K) + (1 : K))
  have hTwoHalfK : CK.add halfK halfK = CK.one := by
    calc CK.add halfK halfK
        = CK.mul (CK.add CK.one CK.one) halfK := by
            rw [_root_.AxiomaticCircuits.smc_CommRingCore.right_distrib CK, CK.one_mul]
      _ = CK.one := NonOrderedField.mul_inv_cancel h2
  have hTwoHalf5 : univGF5CommRingCore.add GF5.z3 GF5.z3 = univGF5CommRingCore.one := rfl
  exact ⟨lift06_jet2_nil_exp_hom CK halfK hTwoHalfK,
         (lift06_jet2_nil_trig_and_tanh_laws CK halfK hTwoHalfK).1,
         lift06_jet2_nil_exp_hom univGF5CommRingCore GF5.z3 hTwoHalf5,
         (lift06_jet2_nil_trig_and_tanh_laws univGF5CommRingCore GF5.z3 hTwoHalf5).1⟩


end AxiomaticCircuits
