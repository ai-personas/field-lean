import FieldLean.WeilJets.SecantTrajectoryJet
import FieldLean.WeilJets.TransformerReciprocityJet
import FieldLean.Physics.PhotovoltaicMultisystem
import FieldLean.Topology.HigherDimLinksSheavesFractons

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-! # Cross07: 2D `{7,3}` & 3D `{4,3,5}` Hyperbolic Concentrator Trees
    × `Lift05/Lift06` Dual-Nonlinear Secant Trajectories
    × `M190.S08/S09` Unimodular Stern-Brocot & Bregman MPPT

    Every declaration carries the `cross07_` prefix and is verified with
    zero axioms (verified by `field_lean_discovery`) across `[NonOrderedField K]`, `GF5`,
    `m186d_Jet2 R` / `m186d_Jet2 K`, and `m186d_Jet2 GF5`.
-/

/-! ## Section 1: Minimal Order-Free `m177_CommRingCore` Helpers -/

private theorem cross07_right_distrib {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm (C.add a b) c, C.left_distrib c a b, C.mul_comm c a, C.mul_comm c b]

private theorem cross07_mul_comm_mid {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul (C.mul a b) c = C.mul (C.mul a c) b := by
  rw [C.mul_assoc a b c, C.mul_comm b c, ← C.mul_assoc a c b]

/-! ## Section 2: Weil 2-Jet Chebyshev-Cassini & Stern-Brocot Exact Zero-Sensitivity Unimodularity -/

/-- **Theorem 1: Weil 2-Jet Chebyshev-Cassini & Stern-Brocot Unimodularity (`⟨1, 0, 0⟩`)**.
    For ANY commutative unital ring `C : m177_CommRingCore R`, arbitrary perturbed Bloch
    parameter `κ : m186d_Jet2 R`, hyperbolic depth `n : Nat`, and binary MPPT converter
    walk `path : List Bool`, both:
    - `M191.T07`'s Chebyshev-Cassini determinant `U_{n+1}(κ)² - U_{n+2}(κ) U_n(κ)` and
    - `M190.S08`'s Stern-Brocot walk determinant `sbDet (sbWalk path sbRoot)` (and both child
      mediant determinants)
    equal `⟨C.one, C.zero, C.zero⟩` identically: first-order sensitivity `d1 = 0` and
    second-order curvature `d2 = 0` vanish at every depth `n` and path `path`. -/
theorem cross07_jet2_chebyshev_cassini_and_stern_brocot_unimodular
    {R : Type u} (C : m177_CommRingCore R)
    (κ : m186d_Jet2 R) (n : Nat) (path : List Bool) :
    let JR := disc_ringJet2CommRingCore C
    let detCass := JR.sub (JR.mul (t07_chebU JR κ (n + 1)) (t07_chebU JR κ (n + 1)))
                          (JR.mul (t07_chebU JR κ (n + 2)) (t07_chebU JR κ n))
    let Ip := m190_s08_sbWalk JR path (m190_s08_sbRoot JR)
    let detSB := m190_s08_sbDet JR Ip
    let detSBL := JR.sub (JR.mul Ip.b (JR.add Ip.a Ip.c)) (JR.mul Ip.a (JR.add Ip.b Ip.d))
    let detSBR := JR.sub (JR.mul (JR.add Ip.b Ip.d) Ip.c) (JR.mul (JR.add Ip.a Ip.c) Ip.d)
    detCass = ⟨C.one, C.zero, C.zero⟩ ∧
    detSB = ⟨C.one, C.zero, C.zero⟩ ∧
    detSBL = ⟨C.one, C.zero, C.zero⟩ ∧
    detSBR = ⟨C.one, C.zero, C.zero⟩ ∧
    (detCass.val = C.one ∧ detCass.d1 = C.zero ∧ detCass.d2 = C.zero) ∧
    (detSB.val = C.one ∧ detSB.d1 = C.zero ∧ detSB.d2 = C.zero) := by
  let JR := disc_ringJet2CommRingCore C
  have hCass := t07_cassini_chebyshev_unimodular JR κ n
  have hSB := m190_s08_sb_walk_unimodular JR path
  have h1 : (JR.one : m186d_Jet2 R) = ⟨C.one, C.zero, C.zero⟩ := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hCass, h1]
  · rw [hSB.1, h1]
  · rw [hSB.2.1, h1]
  · rw [hSB.2.2, h1]
  · rw [hCass, h1]; exact ⟨rfl, rfl, rfl⟩
  · rw [hSB.1, h1]; exact ⟨rfl, rfl, rfl⟩

/-- **Theorem 2: `GF5`, `J²(GF5)`, and `NonOrderedField` Unimodularity Paired with
    2D `{7,3}` (`> 1/2`) & 3D `{4,3,5}` (`> 2/3`) Hyperbolic Boundary Dominance**. -/
theorem cross07_gf5_jet2_unimodular_and_hyperbolic_boundary
    {K : Type u} [NonOrderedField K]
    (κK : m186d_Jet2 K) (κG : m186d_Jet2 GF5) (n : Nat) (path : List Bool) :
    let JKG := disc_ringJet2CommRingCore univGF5CommRingCore
    let JKK := disc_ringJet2CommRingCore (univNoFToCommRingCore K)
    (t07_is_hyperbolic 7 3 ∧ t07_hyp_excess 7 3 = 1 ∧
      t07_ball_nodes 3 (n + 1) < 2 * t07_shell 3 (n + 1)) ∧
    ((t17_cell_is_spherical 4 3 ∧ t17_vfig_is_spherical 3 5 ∧
      (4 - 2) * t17_ball_nodes 4 n < t17_shell 4 (n + 1)) ∧
      2 * t17_ball_nodes 4 (n + 1) < 3 * t17_shell 4 (n + 1)) ∧
    (JKG.sub (JKG.mul (t07_chebU JKG κG (n + 1)) (t07_chebU JKG κG (n + 1)))
             (JKG.mul (t07_chebU JKG κG (n + 2)) (t07_chebU JKG κG n)) = ⟨GF5.z1, GF5.z0, GF5.z0⟩ ∧
     m190_s08_sbDet JKG (m190_s08_sbWalk JKG path (m190_s08_sbRoot JKG)) = ⟨GF5.z1, GF5.z0, GF5.z0⟩) ∧
    (JKK.sub (JKK.mul (t07_chebU JKK κK (n + 1)) (t07_chebU JKK κK (n + 1)))
             (JKK.mul (t07_chebU JKK κK (n + 2)) (t07_chebU JKK κK n)) =
       ⟨NonOrderedField.one, NonOrderedField.zero, NonOrderedField.zero⟩ ∧
     m190_s08_sbDet JKK (m190_s08_sbWalk JKK path (m190_s08_sbRoot JKK)) =
       ⟨NonOrderedField.one, NonOrderedField.zero, NonOrderedField.zero⟩) := by
  have hG := cross07_jet2_chebyshev_cassini_and_stern_brocot_unimodular
    univGF5CommRingCore κG n path
  have hK := cross07_jet2_chebyshev_cassini_and_stern_brocot_unimodular
    (univNoFToCommRingCore K) κK n path
  exact ⟨⟨t07_schlafli_7_3_hyperbolic.1, t07_schlafli_7_3_hyperbolic.2,
          t07_perimeter_exceeds_half 3 (Nat.le_refl 3) n⟩,
         ⟨⟨t17_honeycomb_4_3_5_hyperbolic.1,
           t17_honeycomb_4_3_5_hyperbolic.2.1,
           t17_3d_interior_bound 4 (Nat.le_refl 4) n⟩,
          t17_3d_volumetric_boundary_two_thirds 4 (Nat.le_refl 4) n⟩,
         ⟨hG.1, hG.2.1⟩,
         ⟨hK.1, hK.2.1⟩⟩

/-! ## Section 3: Order-Free Ring Lift of `M190.S09` Bregman MPP Deficit & Weil 2-Jet Shielding -/

def cross07_pvLoadCurrent {R : Type u} (C : m177_CommRingCore R)
    (i_D : R → R) (G_sh I_ph v : R) : R :=
  C.sub I_ph (C.add (i_D v) (C.mul G_sh v))

def cross07_pvHarvestedPower {R : Type u} (C : m177_CommRingCore R)
    (i_D : R → R) (G_sh I_ph v : R) : R :=
  C.mul v (cross07_pvLoadCurrent C i_D G_sh I_ph v)

private theorem cross07_pvLoadCurrent_diff {R : Type u} (C : m177_CommRingCore R)
    (i_D : R → R) (G_sh I_ph v1 v2 : R) :
    C.sub (cross07_pvLoadCurrent C i_D G_sh I_ph v1)
          (cross07_pvLoadCurrent C i_D G_sh I_ph v2) =
      C.add (C.sub (i_D v2) (i_D v1)) (C.mul G_sh (C.sub v2 v1)) := by
  unfold cross07_pvLoadCurrent
  rw [C.sub_def I_ph (C.add (i_D v1) (C.mul G_sh v1)),
      C.sub_def I_ph (C.add (i_D v2) (C.mul G_sh v2)),
      C.sub_def (C.add I_ph _) (C.add I_ph _),
      AlgebraStd.Ring.neg_add C I_ph (C.neg (C.add (i_D v2) (C.mul G_sh v2))),
      lift01_ring_add_add_add_comm, C.add_neg_cancel, C.zero_add]
  have hnn : C.neg (C.neg (C.add (i_D v2) (C.mul G_sh v2))) =
      C.add (i_D v2) (C.mul G_sh v2) := by
    have h := C.add_neg_cancel (C.neg (C.add (i_D v2) (C.mul G_sh v2)))
    have h' := congrArg (fun x => C.add (C.add (i_D v2) (C.mul G_sh v2)) x) h
    dsimp only at h'
    rw [← C.add_assoc, C.add_neg_cancel, C.zero_add, C.add_zero] at h'
    exact h'
  rw [hnn, AlgebraStd.Ring.neg_add C (i_D v1) (C.mul G_sh v1), lift01_ring_add_add_add_comm,
      C.add_comm (C.neg (i_D v1)) (i_D v2),
      C.add_comm (C.neg (C.mul G_sh v1)) (C.mul G_sh v2),
      ← C.sub_def, ← C.sub_def, ← AlgebraStd.SharedLemmas.cr_mul_sub]

/-- **Theorem 3: Order-Free Bregman Quadratic MPP Identity & Weil 2-Jet Voltage-Ripple Shielding**.
    Part A lifts `m190_s09_m41_bregman_quadratic_identity` to ANY `C : m177_CommRingCore R`.
    Part B instantiates over `JR := disc_ringJet2CommRingCore C` for a linearized PV cell at
    tracking voltage `V = ⟨v_mpp, δ₁, δ₂⟩`: nominal Bregman loss (`ΔP.val = 0`) and first-order
    voltage sensitivity (`ΔP.d1 = 0`) BOTH vanish identically, leaving pure second-order
    curvature `ΔP.d2 = (g_D_tan + G_sh) * δ₁²`. -/
theorem cross07_bregman_mpp_ring_and_jet2_shielding
    {R : Type u} (C : m177_CommRingCore R)
    (i_D : R → R) (G_sh I_ph v_mpp g_D_tan v : R)
    (h_inc_cond : cross07_pvLoadCurrent C i_D G_sh I_ph v_mpp =
      C.mul v_mpp (C.add g_D_tan G_sh))
    (δ₁ δ₂ : R) :
    let G_tot := C.add g_D_tan G_sh
    let dv := C.sub v v_mpp
    let JR := disc_ringJet2CommRingCore C
    let iD_lin : m186d_Jet2 R → m186d_Jet2 R := fun u =>
      JR.add ⟨i_D v_mpp, C.zero, C.zero⟩
             (JR.mul ⟨g_D_tan, C.zero, C.zero⟩ (JR.sub u ⟨v_mpp, C.zero, C.zero⟩))
    let G_sh_j : m186d_Jet2 R := ⟨G_sh, C.zero, C.zero⟩
    let I_ph_j : m186d_Jet2 R := ⟨I_ph, C.zero, C.zero⟩
    let v_mpp_j : m186d_Jet2 R := ⟨v_mpp, C.zero, C.zero⟩
    let V_j : m186d_Jet2 R := ⟨v_mpp, δ₁, δ₂⟩
    let ΔP_j := JR.sub (cross07_pvHarvestedPower JR iD_lin G_sh_j I_ph_j v_mpp_j)
                       (cross07_pvHarvestedPower JR iD_lin G_sh_j I_ph_j V_j)
    (C.sub (cross07_pvHarvestedPower C i_D G_sh I_ph v_mpp)
           (cross07_pvHarvestedPower C i_D G_sh I_ph v) =
      C.add (C.mul G_tot (C.mul dv dv))
            (C.mul v (C.sub (C.sub (i_D v) (i_D v_mpp)) (C.mul dv g_D_tan)))) ∧
    (ΔP_j.val = C.zero ∧ ΔP_j.d1 = C.zero ∧ ΔP_j.d2 = C.mul G_tot (C.mul δ₁ δ₁)) := by
  have h_breg : ∀ {S : Type u} (CR : m177_CommRingCore S)
      (f : S → S) (gsh iph vm gt w : S),
      cross07_pvLoadCurrent CR f gsh iph vm = CR.mul vm (CR.add gt gsh) →
      CR.sub (cross07_pvHarvestedPower CR f gsh iph vm)
             (cross07_pvHarvestedPower CR f gsh iph w) =
        CR.add (CR.mul (CR.add gt gsh) (CR.mul (CR.sub w vm) (CR.sub w vm)))
               (CR.mul w (CR.sub (CR.sub (f w) (f vm)) (CR.mul (CR.sub w vm) gt))) := by
    intro S CR f gsh iph vm gt w hinc
    have h_diff_split :
        CR.sub (cross07_pvLoadCurrent CR f gsh iph vm)
               (cross07_pvLoadCurrent CR f gsh iph w) =
          CR.add (CR.sub (CR.sub (f w) (f vm)) (CR.mul (CR.sub w vm) gt))
                 (CR.mul (CR.sub w vm) (CR.add gt gsh)) := by
      rw [cross07_pvLoadCurrent_diff, CR.left_distrib (CR.sub w vm) gt gsh,
          ← CR.add_assoc (CR.sub (CR.sub (f w) (f vm)) (CR.mul (CR.sub w vm) gt)),
          lift01_ring_sub_add_cancel, CR.mul_comm (CR.sub w vm) gsh]
    have h_quad : ∀ G : S,
        CR.add (CR.mul (CR.sub vm w) (CR.mul vm G))
               (CR.mul w (CR.mul (CR.sub w vm) G)) =
          CR.mul G (CR.mul (CR.sub w vm) (CR.sub w vm)) := by
      intro G
      calc CR.add (CR.mul (CR.sub vm w) (CR.mul vm G))
                  (CR.mul w (CR.mul (CR.sub w vm) G))
        _ = CR.add (CR.mul (CR.neg (CR.sub w vm)) (CR.mul vm G))
                   (CR.mul w (CR.mul (CR.sub w vm) G)) := by rw [lift01_ring_neg_sub]
        _ = CR.sub (CR.mul w (CR.mul (CR.sub w vm) G))
                   (CR.mul (CR.sub w vm) (CR.mul vm G)) := by
            rw [AlgebraStd.Ring.neg_mul, CR.add_comm, ← CR.sub_def]
        _ = CR.sub (CR.mul (CR.mul G (CR.sub w vm)) w)
                   (CR.mul (CR.mul G (CR.sub w vm)) vm) := by
            rw [CR.mul_comm (CR.sub w vm) G,
                CR.mul_comm w (CR.mul G (CR.sub w vm)),
                ← CR.mul_assoc (CR.sub w vm) vm G,
                CR.mul_comm (CR.mul (CR.sub w vm) vm) G,
                CR.mul_assoc G (CR.sub w vm) vm]
        _ = CR.mul (CR.mul G (CR.sub w vm)) (CR.sub w vm) := (AlgebraStd.SharedLemmas.cr_mul_sub CR _ w vm).symm
        _ = CR.mul G (CR.mul (CR.sub w vm) (CR.sub w vm)) := CR.mul_assoc G _ _
    unfold cross07_pvHarvestedPower
    calc CR.sub (CR.mul vm (cross07_pvLoadCurrent CR f gsh iph vm))
                (CR.mul w (cross07_pvLoadCurrent CR f gsh iph w))
      _ = CR.add (CR.sub (CR.mul vm (cross07_pvLoadCurrent CR f gsh iph vm))
                         (CR.mul w (cross07_pvLoadCurrent CR f gsh iph vm)))
                 (CR.sub (CR.mul w (cross07_pvLoadCurrent CR f gsh iph vm))
                         (CR.mul w (cross07_pvLoadCurrent CR f gsh iph w))) :=
            (lift01_ring_sub_add_sub_cancel CR _ _ _).symm
      _ = CR.add (CR.mul (CR.sub vm w) (cross07_pvLoadCurrent CR f gsh iph vm))
                 (CR.mul w (CR.sub (cross07_pvLoadCurrent CR f gsh iph vm)
                                   (cross07_pvLoadCurrent CR f gsh iph w))) := by
            rw [← AlgebraStd.SharedLemmas.cr_sub_mul, ← AlgebraStd.SharedLemmas.cr_mul_sub]
      _ = CR.add (CR.mul (CR.sub vm w) (CR.mul vm (CR.add gt gsh)))
                 (CR.mul w (CR.add (CR.sub (CR.sub (f w) (f vm)) (CR.mul (CR.sub w vm) gt))
                                   (CR.mul (CR.sub w vm) (CR.add gt gsh)))) := by
            rw [h_diff_split, hinc]
      _ = CR.add (CR.add (CR.mul (CR.sub vm w) (CR.mul vm (CR.add gt gsh)))
                         (CR.mul w (CR.mul (CR.sub w vm) (CR.add gt gsh))))
                 (CR.mul w (CR.sub (CR.sub (f w) (f vm)) (CR.mul (CR.sub w vm) gt))) := by
            rw [CR.left_distrib w _ (CR.mul (CR.sub w vm) (CR.add gt gsh)),
                CR.add_comm (CR.mul w (CR.sub _ _)), ← CR.add_assoc]
      _ = CR.add (CR.mul (CR.add gt gsh) (CR.mul (CR.sub w vm) (CR.sub w vm)))
                 (CR.mul w (CR.sub (CR.sub (f w) (f vm)) (CR.mul (CR.sub w vm) gt))) := by
            rw [h_quad]
  let JR := disc_ringJet2CommRingCore C
  let iD_lin : m186d_Jet2 R → m186d_Jet2 R := fun u =>
    JR.add ⟨i_D v_mpp, C.zero, C.zero⟩
           (JR.mul ⟨g_D_tan, C.zero, C.zero⟩ (JR.sub u ⟨v_mpp, C.zero, C.zero⟩))
  have h_inc_j :
      cross07_pvLoadCurrent JR iD_lin ⟨G_sh, C.zero, C.zero⟩ ⟨I_ph, C.zero, C.zero⟩ ⟨v_mpp, C.zero, C.zero⟩ =
        JR.mul ⟨v_mpp, C.zero, C.zero⟩ (JR.add ⟨g_D_tan, C.zero, C.zero⟩ ⟨G_sh, C.zero, C.zero⟩) := by
    have hsub0 : JR.sub ⟨v_mpp, C.zero, C.zero⟩ ⟨v_mpp, C.zero, C.zero⟩ = ⟨C.zero, C.zero, C.zero⟩ :=
      lift_jet2_ext (AlgebraStd.SharedLemmas.cr_sub_self C v_mpp) (AlgebraStd.SharedLemmas.cr_sub_self C C.zero) (AlgebraStd.SharedLemmas.cr_sub_self C C.zero)
    have hlin0 : iD_lin ⟨v_mpp, C.zero, C.zero⟩ = ⟨i_D v_mpp, C.zero, C.zero⟩ := by
      show JR.add ⟨i_D v_mpp, C.zero, C.zero⟩
                  (JR.mul ⟨g_D_tan, C.zero, C.zero⟩ (JR.sub ⟨v_mpp, C.zero, C.zero⟩ ⟨v_mpp, C.zero, C.zero⟩)) = _
      rw [hsub0]
      show JR.add ⟨i_D v_mpp, C.zero, C.zero⟩ (JR.mul ⟨g_D_tan, C.zero, C.zero⟩ JR.zero) = _
      rw [AlgebraStd.Ring.mul_zero JR, JR.add_zero]
    unfold cross07_pvLoadCurrent
    rw [hlin0]
    exact lift_jet2_ext h_inc_cond (by
      show C.sub C.zero (C.add C.zero (C.add (C.mul G_sh C.zero) (C.mul C.zero v_mpp))) =
           C.add (C.mul v_mpp (C.add C.zero C.zero)) (C.mul C.zero (C.add g_D_tan G_sh))
      rw [AlgebraStd.Ring.mul_zero, AlgebraStd.Ring.zero_mul, C.add_zero, C.add_zero, AlgebraStd.SharedLemmas.cr_sub_self,
          AlgebraStd.Ring.mul_zero, AlgebraStd.Ring.zero_mul, C.add_zero]) (by
      show C.sub C.zero (C.add C.zero (C.add (C.add (C.mul G_sh C.zero) (C.mul C.zero C.zero)) (C.mul C.zero v_mpp))) =
           C.add (C.add (C.mul v_mpp (C.add C.zero C.zero)) (C.mul C.zero (C.add C.zero C.zero)))
                 (C.mul C.zero (C.add g_D_tan G_sh))
      rw [AlgebraStd.Ring.mul_zero C G_sh, AlgebraStd.Ring.zero_mul C C.zero, AlgebraStd.Ring.zero_mul C v_mpp,
          C.add_zero C.zero, AlgebraStd.Ring.mul_zero C v_mpp, AlgebraStd.Ring.zero_mul C (C.add g_D_tan G_sh),
          C.add_zero, C.add_zero, C.add_zero, AlgebraStd.Ring.mul_zero C C.zero, C.add_zero, AlgebraStd.SharedLemmas.cr_sub_self])
  have h_breg_j := h_breg JR iD_lin ⟨G_sh, C.zero, C.zero⟩ ⟨I_ph, C.zero, C.zero⟩
    ⟨v_mpp, C.zero, C.zero⟩ ⟨g_D_tan, C.zero, C.zero⟩ ⟨v_mpp, δ₁, δ₂⟩ h_inc_j
  have h_lin_res :
      JR.sub (JR.sub (iD_lin ⟨v_mpp, δ₁, δ₂⟩) (iD_lin ⟨v_mpp, C.zero, C.zero⟩))
             (JR.mul (JR.sub ⟨v_mpp, δ₁, δ₂⟩ ⟨v_mpp, C.zero, C.zero⟩) ⟨g_D_tan, C.zero, C.zero⟩) =
        JR.zero := by
    have hsub0 : JR.sub ⟨v_mpp, C.zero, C.zero⟩ ⟨v_mpp, C.zero, C.zero⟩ = JR.zero :=
      AlgebraStd.SharedLemmas.cr_sub_self JR _
    show JR.sub (JR.sub (JR.add ⟨i_D v_mpp, C.zero, C.zero⟩ (JR.mul ⟨g_D_tan, C.zero, C.zero⟩ (JR.sub ⟨v_mpp, δ₁, δ₂⟩ ⟨v_mpp, C.zero, C.zero⟩)))
                        (JR.add ⟨i_D v_mpp, C.zero, C.zero⟩ (JR.mul ⟨g_D_tan, C.zero, C.zero⟩ (JR.sub ⟨v_mpp, C.zero, C.zero⟩ ⟨v_mpp, C.zero, C.zero⟩))))
                (JR.mul (JR.sub ⟨v_mpp, δ₁, δ₂⟩ ⟨v_mpp, C.zero, C.zero⟩) ⟨g_D_tan, C.zero, C.zero⟩) = JR.zero
    rw [hsub0, AlgebraStd.Ring.mul_zero JR, JR.add_zero,
        JR.add_comm ⟨i_D v_mpp, C.zero, C.zero⟩ _,
        AlgebraStd.SharedLemmas.cr_add_sub_cancel JR,
        JR.mul_comm ⟨g_D_tan, C.zero, C.zero⟩ _,
        AlgebraStd.SharedLemmas.cr_sub_self JR]
  have h_dv_eq : JR.sub ⟨v_mpp, δ₁, δ₂⟩ ⟨v_mpp, C.zero, C.zero⟩ = ⟨C.zero, δ₁, δ₂⟩ :=
    lift_jet2_ext (AlgebraStd.SharedLemmas.cr_sub_self C v_mpp) (lift01_ring_sub_zero C δ₁) (lift01_ring_sub_zero C δ₂)
  have h_ΔP_eq :
      JR.sub (cross07_pvHarvestedPower JR iD_lin ⟨G_sh, C.zero, C.zero⟩ ⟨I_ph, C.zero, C.zero⟩ ⟨v_mpp, C.zero, C.zero⟩)
             (cross07_pvHarvestedPower JR iD_lin ⟨G_sh, C.zero, C.zero⟩ ⟨I_ph, C.zero, C.zero⟩ ⟨v_mpp, δ₁, δ₂⟩) =
        ⟨C.zero, C.zero, C.mul (C.add g_D_tan G_sh) (C.mul δ₁ δ₁)⟩ := by
    rw [h_breg_j, h_lin_res, AlgebraStd.Ring.mul_zero JR, JR.add_zero, h_dv_eq]
    refine lift_jet2_ext ?_ ?_ ?_
    · show C.mul (C.add g_D_tan G_sh) (C.mul C.zero C.zero) = C.zero
      rw [AlgebraStd.Ring.mul_zero, AlgebraStd.Ring.mul_zero]
    · show C.add (C.mul (C.add g_D_tan G_sh) (C.add (C.mul C.zero δ₁) (C.mul δ₁ C.zero)))
                 (C.mul (C.add C.zero C.zero) (C.mul C.zero C.zero)) = C.zero
      rw [AlgebraStd.Ring.zero_mul, AlgebraStd.Ring.mul_zero, C.add_zero, AlgebraStd.Ring.mul_zero, C.zero_add,
          AlgebraStd.Ring.mul_zero, AlgebraStd.Ring.mul_zero]
    · show C.add
             (C.add
               (C.mul (C.add g_D_tan G_sh)
                 (C.add (C.add (C.mul C.zero δ₂) (C.mul δ₁ δ₁)) (C.mul δ₂ C.zero)))
               (C.mul (C.add C.zero C.zero) (C.add (C.mul C.zero δ₁) (C.mul δ₁ C.zero))))
             (C.mul (C.add C.zero C.zero) (C.mul C.zero C.zero)) =
           C.mul (C.add g_D_tan G_sh) (C.mul δ₁ δ₁)
      rw [AlgebraStd.Ring.zero_mul, AlgebraStd.Ring.mul_zero, C.zero_add, C.add_zero,
          AlgebraStd.Ring.zero_mul, AlgebraStd.Ring.mul_zero, C.add_zero, AlgebraStd.Ring.mul_zero, C.add_zero,
          AlgebraStd.Ring.mul_zero, C.add_zero]
  refine ⟨h_breg C i_D G_sh I_ph v_mpp g_D_tan v h_inc_cond, ?_, ?_, ?_⟩
  · exact congrArg m186d_Jet2.val h_ΔP_eq
  · exact congrArg m186d_Jet2.d1 h_ΔP_eq
  · exact congrArg m186d_Jet2.d2 h_ΔP_eq

/-! ## Section 4: 3D `{4,3,5}` Hyperbolic Tree Impedance Fixed Point & Error Contraction over `m186d_Jet2` -/

/-- **Theorem 4: Order-Free Cleared-Denominator Hyperbolic Tree Impedance Fixed Point,
    Geometric Error Contraction in `m186d_Jet2 R`, Elmore Linearity & Live `OrderedField` Bridge**. -/
theorem cross07_hyperbolic_tree_impedance_fixed_point_jet2
    {R : Type u} (C : m177_CommRingCore R)
    (Z_branch b Z Z_star : m186d_Jet2 R)
    (h_star : (disc_ringJet2CommRingCore C).mul
                ((disc_ringJet2CommRingCore C).sub b (disc_ringJet2CommRingCore C).one) Z_star =
              (disc_ringJet2CommRingCore C).mul b Z_branch)
    (τ_stage L : Nat) :
    let JR := disc_ringJet2CommRingCore C
    let err := JR.sub Z Z_star
    -- Cleared-denominator fixed point: `b * Z_branch + Z_star = b * Z_star`
    (JR.add (JR.mul b Z_branch) Z_star = JR.mul b Z_star) ∧
    -- Cleared-denominator geometric contraction across all 3 Weil 2-jet components
    (let lhs := JR.sub (JR.add (JR.mul b Z_branch) Z) (JR.mul b Z_star)
     lhs = err ∧ lhs.val = err.val ∧ lhs.d1 = err.d1 ∧ lhs.d2 = err.d2) ∧
    -- Linear Elmore delay scaling in depth `L` (from `M191.T17`)
    (t17_tree_elmore_delay τ_stage L = L * τ_stage) := by
  let JR := disc_ringJet2CommRingCore C
  have hfp : JR.add (JR.mul b Z_branch) Z_star = JR.mul b Z_star := by
    have hs : JR.sub (JR.mul b Z_star) Z_star = JR.mul b Z_branch := by
      calc JR.sub (JR.mul b Z_star) Z_star
        _ = JR.sub (JR.mul b Z_star) (JR.mul JR.one Z_star) := by rw [JR.one_mul]
        _ = JR.mul (JR.sub b JR.one) Z_star := (AlgebraStd.SharedLemmas.cr_sub_mul JR b JR.one Z_star).symm
        _ = JR.mul b Z_branch := h_star
    rw [← hs, lift01_ring_sub_add_cancel]
  have hcontr : JR.sub (JR.add (JR.mul b Z_branch) Z) (JR.mul b Z_star) = JR.sub Z Z_star := by
    rw [← hfp, JR.sub_def, AlgebraStd.Ring.neg_add,
        lift01_ring_add_add_add_comm, JR.add_neg_cancel, JR.zero_add, ← JR.sub_def]
  exact ⟨hfp,
         ⟨hcontr, congrArg m186d_Jet2.val hcontr, congrArg m186d_Jet2.d1 hcontr, congrArg m186d_Jet2.d2 hcontr⟩,
         t17_tree_elmore_linear τ_stage L⟩

/-- **True Metric Contraction over `[OrderedField F]`**:
    For branching factor `b > 1` and affine impedance operator `T(Z) = Z_branch + Z / b`
    with fixed point `Z* = b · Z_branch / (b - 1)`:
    1. Exact single-step error contraction: `|T(Z) - Z*| = |Z - Z*| / b`,
    2. Strict metric contraction: `|T(Z) - Z*| < |Z - Z*|` whenever `Z ≠ Z*`,
    3. `n`-step geometric decay: `|T^[n](Z) - Z*| = |Z - Z*| / b^n`. -/
theorem cross07_hyperbolic_tree_true_metric_contraction
    {F : Type u} [OrderedField F] [DecidableRel (fun a b : F => a < b)]
    (b Z_branch Z Z_star : F)
    (hb : (1 : F) < b)
    (h_star : (b - 1) * Z_star = b * Z_branch) :
    let T : F → F := fun x => Z_branch + x / b
    let iter : Nat → F → F := fun n x => Nat.rec x (fun _ acc => T acc) n
    let pow : Nat → F := fun n => Nat.rec 1 (fun _ acc => acc * b) n
    -- (1) Single-step error scaling |T(Z) - Z*| = |Z - Z*| / b
    (absF (T Z - Z_star) = absF (Z - Z_star) / b) ∧
    -- (2) Strict contraction whenever Z ≠ Z*
    (Z ≠ Z_star → absF (T Z - Z_star) < absF (Z - Z_star)) ∧
    -- (3) n-step geometric error decay |T^[n](Z) - Z*| = |Z - Z*| / b^n
    (∀ n : Nat, absF (iter n Z - Z_star) = absF (Z - Z_star) / pow n) := by
  have hb_pos : (0 : F) < b := OrderedField.lt_trans OrderedField.zero_lt_one hb
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  have hinv_b_pos : (0 : F) < inv b := inv_pos hb_pos
  have hmul_neg_l : ∀ x y : F, (-x) * y = -(x * y) := by
    intro x y
    have h : (-x) * y + x * y = 0 := by
      rw [← add_mul, neg_add_cancel, zero_mul]
    have h' : ((-x) * y + x * y) + -(x * y) = 0 + -(x * y) := congrArg (· + -(x * y)) h
    rw [add_assoc, add_neg_cancel, add_zero, zero_add] at h'
    exact h'
  have hneg_add_l : ∀ x y : F, -(x + y) = (-x) + (-y) := by
    intro x y
    have h : (-(x + y)) + (x + y) = ((-x) + (-y)) + (x + y) := by
      rw [neg_add_cancel]
      calc (0 : F)
        _ = (-x) + x := (neg_add_cancel x).symm
        _ = (-x) + (0 + x) := by rw [zero_add]
        _ = (-x) + (((-y) + y) + x) := by rw [neg_add_cancel]
        _ = (-x) + ((-y) + (y + x)) := by rw [add_assoc]
        _ = ((-x) + (-y)) + (x + y) := by rw [← add_assoc, add_comm y x]
    have h' : (-(x + y) + (x + y)) + -(x + y) = (((-x) + (-y)) + (x + y)) + -(x + y) :=
      congrArg (· + -(x + y)) h
    rw [add_assoc (-(x + y)), add_neg_cancel, add_zero,
        add_assoc ((-x) + (-y)), add_neg_cancel, add_zero] at h'
    exact h'
  have hmul_inv_eq : ∀ x y : F, y ≠ 0 → x * y * inv y = x := by
    intro x y hy
    rw [mul_assoc, mul_inv_cancel hy, mul_one]
  have hdiv_add : ∀ x y c : F, (x + y) / c = x / c + y / c := by
    intro x y c
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]
  have hdiv_sub : ∀ x y c : F, (x - y) / c = x / c - y / c := by
    intro x y c
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg, sub_eq_add_neg,
        add_mul, hmul_neg_l]
  have hfp : Z_branch + Z_star / b = Z_star := by
    have h1 : b * Z_branch + Z_star = b * Z_star := by
      have hs : b * Z_star - Z_star = b * Z_branch := by
        calc b * Z_star - Z_star
          _ = b * Z_star - 1 * Z_star := by rw [one_mul]
          _ = (b - 1) * Z_star := by
              rw [sub_eq_add_neg, sub_eq_add_neg, add_mul, hmul_neg_l]
          _ = b * Z_branch := h_star
      rw [← hs, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    calc Z_branch + Z_star / b
      _ = (Z_branch * b) / b + Z_star / b := by
          rw [div_eq_mul_inv (Z_branch * b), hmul_inv_eq Z_branch b hb_ne]
      _ = (b * Z_branch + Z_star) / b := by rw [mul_comm Z_branch b, ← hdiv_add]
      _ = (Z_star * b) / b := by rw [h1, mul_comm b Z_star]
      _ = Z_star := by rw [div_eq_mul_inv, hmul_inv_eq Z_star b hb_ne]
  have hstep_alg : ∀ x : F, (Z_branch + x / b) - Z_star = (x - Z_star) / b := by
    intro x
    calc (Z_branch + x / b) - Z_star
      _ = (Z_branch + x / b) - (Z_branch + Z_star / b) := by rw [hfp]
      _ = x / b - Z_star / b := by
          rw [sub_eq_add_neg, hneg_add_l, add_comm (-Z_branch) (-(Z_star / b)),
              ← add_assoc, add_comm Z_branch (x / b), add_assoc (x / b),
              add_comm Z_branch, ← add_assoc (x / b),
              add_assoc (x / b + -(Z_star / b)), add_neg_cancel, add_zero, ← sub_eq_add_neg]
      _ = (x - Z_star) / b := (hdiv_sub x Z_star b).symm
  have habs_div_b : ∀ x : F, absF (x / b) = absF x / b := by
    intro x
    unfold absF
    by_cases hx : x < 0
    · have hxd : x / b < 0 := by
        rw [div_eq_mul_inv]
        have hpos : (0 : F) < (-x) * inv b := by
          apply OrderedField.mul_pos _ hinv_b_pos
          have := OrderedField.add_lt_add_left hx (-x)
          rw [neg_add_cancel, add_zero] at this
          exact this
        rw [hmul_neg_l] at hpos
        have h := OrderedField.add_lt_add_left hpos (x * inv b)
        rw [add_zero, add_neg_cancel] at h
        exact h
      rw [if_pos hxd, if_pos hx, div_eq_mul_inv, div_eq_mul_inv, hmul_neg_l]
    · have hxd : ¬ (x / b < 0) := by
        intro hlt
        rw [div_eq_mul_inv] at hlt
        cases OrderedField.lt_trichotomy x 0 with
        | inl h => exact hx h
        | inr h =>
          cases h with
          | inl heq =>
            rw [heq, zero_mul] at hlt
            exact OrderedField.lt_irrefl 0 hlt
          | inr hpos =>
            exact OrderedField.lt_irrefl 0
              (OrderedField.lt_trans (OrderedField.mul_pos hpos hinv_b_pos) hlt)
      rw [if_neg hxd, if_neg hx]
  have hstep : ∀ x : F, absF ((Z_branch + x / b) - Z_star) = absF (x - Z_star) / b := by
    intro x
    rw [hstep_alg, habs_div_b]
  have hstrict : Z ≠ Z_star → absF ((Z_branch + Z / b) - Z_star) < absF (Z - Z_star) := by
    intro hne
    rw [hstep Z]
    have herr_ne : Z - Z_star ≠ 0 := by
      intro h0
      apply hne
      have h' : (Z - Z_star) + Z_star = 0 + Z_star := congrArg (· + Z_star) h0
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h'
      exact h'
    have herr_pos : (0 : F) < absF (Z - Z_star) := absF_pos_of_ne_zero herr_ne
    have hinv_lt_one : inv b < 1 := by
      have h : (0 : F) < (b - 1) * inv b := by
        apply OrderedField.mul_pos _ hinv_b_pos
        have := OrderedField.add_lt_add_left hb (-1)
        rw [add_comm (-1) 1, add_neg_cancel, add_comm (-1) b, ← sub_eq_add_neg] at this
        exact this
      rw [sub_eq_add_neg, add_mul, mul_inv_cancel hb_ne, hmul_neg_l, one_mul] at h
      have h' := OrderedField.add_lt_add_left h (inv b)
      rw [add_zero, add_comm 1 (-inv b), ← add_assoc, add_neg_cancel, zero_add] at h'
      exact h'
    have hdiff_pos : (0 : F) < absF (Z - Z_star) * (1 - inv b) := by
      apply OrderedField.mul_pos herr_pos
      have := OrderedField.add_lt_add_left hinv_lt_one (-inv b)
      rw [add_comm (-inv b) (inv b), add_neg_cancel, add_comm (-inv b) 1, ← sub_eq_add_neg] at this
      exact this
    rw [sub_eq_add_neg (1 : F) (inv b), mul_add, mul_one,
        mul_comm (absF (Z - Z_star)) (-inv b), hmul_neg_l, mul_comm (inv b)] at hdiff_pos
    have h' := OrderedField.add_lt_add_left hdiff_pos (absF (Z - Z_star) * inv b)
    rw [add_zero, add_comm (absF (Z - Z_star)) (-(absF (Z - Z_star) * inv b)),
        ← add_assoc, add_neg_cancel, zero_add, ← div_eq_mul_inv] at h'
    exact h'
  have hinv_mul : ∀ x y : F, x ≠ 0 → y ≠ 0 → inv (x * y) = inv y * inv x := by
    intro x y hx hy
    have hxy_ne : x * y ≠ 0 := by
      intro h0
      have h1 : (x * y) * inv y = 0 * inv y := congrArg (· * inv y) h0
      rw [zero_mul, mul_assoc, mul_inv_cancel hy, mul_one] at h1
      have h2 : x * inv x = 0 * inv x := congrArg (· * inv x) h1
      rw [zero_mul, mul_inv_cancel hx] at h2
      exact ne_of_gt OrderedField.zero_lt_one h2
    have hprod : (x * y) * (inv y * inv x) = 1 := by
      rw [mul_assoc, ← mul_assoc y (inv y) (inv x), mul_inv_cancel hy, one_mul, mul_inv_cancel hx]
    have h3 : inv (x * y) * ((x * y) * (inv y * inv x)) = inv (x * y) * 1 :=
      congrArg (inv (x * y) * ·) hprod
    rw [← mul_assoc, inv_mul_cancel hxy_ne, one_mul, mul_one] at h3
    exact h3.symm
  let powFn : Nat → F := fun n => Nat.rec (1 : F) (fun _ acc => acc * b) n
  have hpow_ne : ∀ n : Nat, powFn n ≠ 0 := by
    intro n
    induction n with
    | zero => exact ne_of_gt OrderedField.zero_lt_one
    | succ k ih =>
      intro h0
      have h1 : (powFn k * b) * inv b = 0 * inv b := congrArg (· * inv b) h0
      rw [zero_mul, mul_assoc, mul_inv_cancel hb_ne, mul_one] at h1
      exact ih h1
  have hinv_one : inv (1 : F) = 1 := by
    have h := mul_inv_cancel (a := (1 : F)) (ne_of_gt (OrderedField.zero_lt_one (F := F)))
    rw [one_mul] at h
    exact h
  have hiter : ∀ n : Nat,
      absF (Nat.rec Z (fun _ acc => Z_branch + acc / b) n - Z_star) =
        absF (Z - Z_star) / powFn n := by
    intro n
    induction n with
    | zero =>
      change absF (Z - Z_star) = absF (Z - Z_star) / 1
      rw [div_eq_mul_inv, hinv_one, mul_one]
    | succ k ih =>
      show absF ((Z_branch + Nat.rec Z (fun _ acc => Z_branch + acc / b) k / b) - Z_star) =
           absF (Z - Z_star) / (powFn k * b)
      rw [hstep, ih, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
          mul_comm (inv (powFn k)) (inv b),
          ← hinv_mul (powFn k) b (hpow_ne k) hb_ne]
  exact ⟨hstep Z, hstrict, hiter⟩

/-! ## Section 5: Master Cross-Domain Synthesis (`Lift05` × `Lift06` × `M190.S08/S09` × `M191.T07/T17`) -/

/-- **Theorem 5: Master Synthesis — Hyperbolic Solar Concentrator Tree × Dual-Nonlinear
    Battery-Intercalation `m186d_Jet2` Trajectory × Unimodular Stern-Brocot & Bregman MPPT**.
    Composes:
    1. `M191.T07` & `M191.T17`: `{7,3}` (`> 1/2`) and `{4,3,5}` (`> 2/3`) hyperbolic boundary
       dominance, Elmore linear delay, and cleared-denominator impedance fixed-point contraction
       in `m186d_Jet2`.
    2. `M191.T07` & `M190.S08`: exact zero-sensitivity unimodularity `⟨1, 0, 0⟩` of BOTH
       Chebyshev-Cassini and Stern-Brocot converter walks over `J²(K)` and `J²(GF5)`.
    3. `M190.S09`: exact Bregman quadratic MPP shielding (`ΔP.val = 0`, `ΔP.d1 = 0`,
       `ΔP.d2 = (g_D_tan + G_sh) * δ₁²`) feeding directly into the solar source power work.
    4. `Lift06` (`lift06_IntercalationGibbsLaw` + `lift06_dual_nonlinear_simulator_energy_conservation`)
       & `Lift05` (`lift05_nonlinear_jet2_trajectory_sensitivity_curvature`): exact 3-component
       `(val, d1, d2)` energy conservation over an `N`-step battery-intercalation trajectory
       whose per-step energy balance couples the Gibbs free-energy increment `ΔG_chem` directly
       to the Bregman-shielded solar source power `P_mpp - ΔP_j`! -/
theorem cross07_master_synthesis
    {K : Type u} [NonOrderedField K]
    -- Hyperbolic & Stern-Brocot parameters
    (κK : m186d_Jet2 K) (κG : m186d_Jet2 GF5) (n : Nat) (path : List Bool)
    (τ_stage L : Nat)
    -- 3D `{4,3,5}` tree impedance parameters over `J²(K)`
    (Z_branch b Z Z_star : m186d_Jet2 K)
    (h_star : (disc_ringJet2CommRingCore (univNoFToCommRingCore K)).mul
                ((disc_ringJet2CommRingCore (univNoFToCommRingCore K)).sub b
                  (disc_ringJet2CommRingCore (univNoFToCommRingCore K)).one) Z_star =
              (disc_ringJet2CommRingCore (univNoFToCommRingCore K)).mul b Z_branch)
    -- PV Bregman MPP parameters over `K`
    (i_D : K → K) (G_sh I_ph v_mpp g_D_tan : K)
    (h_inc : cross07_pvLoadCurrent (univNoFToCommRingCore K) i_D G_sh I_ph v_mpp =
      (univNoFToCommRingCore K).mul v_mpp ((univNoFToCommRingCore K).add g_D_tan G_sh))
    (δ₁ δ₂ : K)
    -- `Lift06` Dual-Nonlinear Simulator Step & `lift06_IntercalationGibbsLaw`
    {V E : Nat} {G : CircuitGraph V E}
    (step : lift06_DualNonlinearSimulatorStep (univNoFToCommRingCore K) G)
    (mu_ocv G_chem : m186d_Jet2 K → m186d_Jet2 K)
    (mu_sec : m186d_Jet2 K → m186d_Jet2 K → m186d_Jet2 K)
    (hGibbs : lift06_IntercalationGibbsLaw
      (disc_ringJet2CommRingCore (univNoFToCommRingCore K)) mu_ocv G_chem mu_sec)
    -- `Lift05` N-step battery-intercalation trajectory fed by Bregman-shielded solar work
    (N : Nat) (q_traj : Nat → m186d_Jet2 K)
    (dJ dD : Nat → m186d_Jet2 K)
    (h_traj_step : ∀ k : Nat,
      let JKK := disc_ringJet2CommRingCore (univNoFToCommRingCore K)
      let iD_lin : m186d_Jet2 K → m186d_Jet2 K := fun u =>
        JKK.add ⟨i_D v_mpp, NonOrderedField.zero, NonOrderedField.zero⟩
                (JKK.mul ⟨g_D_tan, NonOrderedField.zero, NonOrderedField.zero⟩
                         (JKK.sub u ⟨v_mpp, NonOrderedField.zero, NonOrderedField.zero⟩))
      let P_mpp := cross07_pvHarvestedPower JKK iD_lin
        ⟨G_sh, NonOrderedField.zero, NonOrderedField.zero⟩
        ⟨I_ph, NonOrderedField.zero, NonOrderedField.zero⟩
        ⟨v_mpp, NonOrderedField.zero, NonOrderedField.zero⟩
      let ΔP_j := JKK.sub P_mpp
        (cross07_pvHarvestedPower JKK iD_lin
          ⟨G_sh, NonOrderedField.zero, NonOrderedField.zero⟩
          ⟨I_ph, NonOrderedField.zero, NonOrderedField.zero⟩
          ⟨v_mpp, δ₁, δ₂⟩)
      JKK.add
        (JKK.add (JKK.mul (JKK.sub (q_traj (k + 1)) (q_traj k)) (mu_sec (q_traj k) (q_traj (k + 1))))
                 (dJ k))
        (dD k) = JKK.sub P_mpp ΔP_j) :
    let CK := univNoFToCommRingCore K
    let JKK := disc_ringJet2CommRingCore CK
    let JKG := disc_ringJet2CommRingCore univGF5CommRingCore
    let iD_lin : m186d_Jet2 K → m186d_Jet2 K := fun u =>
      JKK.add ⟨i_D v_mpp, NonOrderedField.zero, NonOrderedField.zero⟩
              (JKK.mul ⟨g_D_tan, NonOrderedField.zero, NonOrderedField.zero⟩
                       (JKK.sub u ⟨v_mpp, NonOrderedField.zero, NonOrderedField.zero⟩))
    let P_mpp := cross07_pvHarvestedPower JKK iD_lin
      ⟨G_sh, NonOrderedField.zero, NonOrderedField.zero⟩
      ⟨I_ph, NonOrderedField.zero, NonOrderedField.zero⟩
      ⟨v_mpp, NonOrderedField.zero, NonOrderedField.zero⟩
    let ΔP_j := JKK.sub P_mpp
      (cross07_pvHarvestedPower JKK iD_lin
        ⟨G_sh, NonOrderedField.zero, NonOrderedField.zero⟩
        ⟨I_ph, NonOrderedField.zero, NonOrderedField.zero⟩
        ⟨v_mpp, δ₁, δ₂⟩)
    let U_traj : Nat → m186d_Jet2 K := fun k => G_chem (q_traj k)
    let dW_solar : Nat → m186d_Jet2 K := fun _ => JKK.sub P_mpp ΔP_j
    let lhs := JKK.add (JKK.sub (U_traj N) (U_traj 0))
                       (lift05_cumTrajectorySum JKK (fun k => JKK.add (dJ k) (dD k)) N)
    let rhs := lift05_cumTrajectorySum JKK dW_solar N
    -- (1) `{7,3}` & `{4,3,5}` boundary dominance + `GF5` Weil 2-jet unimodularity
    ((t07_ball_nodes 3 (n + 1) < 2 * t07_shell 3 (n + 1) ∧
      2 * t17_ball_nodes 4 (n + 1) < 3 * t17_shell 4 (n + 1)) ∧
     m190_s08_sbDet JKG (m190_s08_sbWalk JKG path (m190_s08_sbRoot JKG)) = ⟨GF5.z1, GF5.z0, GF5.z0⟩ ∧
     JKG.sub (JKG.mul (t07_chebU JKG κG (n + 1)) (t07_chebU JKG κG (n + 1)))
             (JKG.mul (t07_chebU JKG κG (n + 2)) (t07_chebU JKG κG n)) =
       ⟨GF5.z1, GF5.z0, GF5.z0⟩) ∧
    -- (2) `{4,3,5}` impedance fixed-point contraction & Elmore linearity in `m186d_Jet2 K`
    (JKK.sub (JKK.add (JKK.mul b Z_branch) Z) (JKK.mul b Z_star) = JKK.sub Z Z_star ∧
     t17_tree_elmore_delay τ_stage L = L * τ_stage) ∧
    -- (3) Bregman MPP shielding (`ΔP.val = 0`, `ΔP.d1 = 0`, `ΔP.d2 = (g_D_tan + G_sh) * δ₁²`)
    (ΔP_j.val = NonOrderedField.zero ∧
     ΔP_j.d1 = NonOrderedField.zero ∧
     ΔP_j.d2 = CK.mul (CK.add g_D_tan G_sh) (CK.mul δ₁ δ₁)) ∧
    -- (4) `Lift05/Lift06` 3-component `(val, d1, d2)` energy-conserving Gibbs intercalation trajectory
    (lhs.val = rhs.val ∧ lhs.d1 = rhs.d1 ∧ lhs.d2 = rhs.d2) ∧
    -- (5) `Lift06` dual-nonlinear simulator energy conservation over `NonOrderedField K`
    (CK.add
       (CK.add
         (univRingFinSum CK V (fun v => CK.sub (step.U_C v (step.vC_1 v)) (step.U_C v (step.vC_0 v))))
         (univRingFinSum CK E (fun e => CK.sub (step.U_L e (step.iL_1 e)) (step.U_L e (step.iL_0 e)))))
       (CK.mul step.dt
         (CK.add
           (univRingFinSum CK E (fun e =>
             CK.mul (step.G_cond e)
               (CK.mul (univRingCoboundary CK G step.phi_bar e)
                       (univRingCoboundary CK G step.phi_bar e))))
           (univRingFinSum CK E (fun e =>
             CK.mul (univRingCoboundary CK G step.phi_bar e)
               (step.i_D e (univRingCoboundary CK G step.phi_bar e)))))) =
     CK.mul step.dt (univRingDot CK step.phi_bar step.iS_bar)) := by
  let CK := univNoFToCommRingCore K
  let JKK := disc_ringJet2CommRingCore CK
  let iD_lin : m186d_Jet2 K → m186d_Jet2 K := fun u =>
    JKK.add ⟨i_D v_mpp, NonOrderedField.zero, NonOrderedField.zero⟩
            (JKK.mul ⟨g_D_tan, NonOrderedField.zero, NonOrderedField.zero⟩
                     (JKK.sub u ⟨v_mpp, NonOrderedField.zero, NonOrderedField.zero⟩))
  let P_mpp := cross07_pvHarvestedPower JKK iD_lin
    ⟨G_sh, NonOrderedField.zero, NonOrderedField.zero⟩
    ⟨I_ph, NonOrderedField.zero, NonOrderedField.zero⟩
    ⟨v_mpp, NonOrderedField.zero, NonOrderedField.zero⟩
  let ΔP_j := JKK.sub P_mpp
    (cross07_pvHarvestedPower JKK iD_lin
      ⟨G_sh, NonOrderedField.zero, NonOrderedField.zero⟩
      ⟨I_ph, NonOrderedField.zero, NonOrderedField.zero⟩
      ⟨v_mpp, δ₁, δ₂⟩)
  have hBound := cross07_gf5_jet2_unimodular_and_hyperbolic_boundary κK κG n path
  have hImp := cross07_hyperbolic_tree_impedance_fixed_point_jet2
    CK Z_branch b Z Z_star h_star τ_stage L
  have hBreg := cross07_bregman_mpp_ring_and_jet2_shielding
    CK i_D G_sh I_ph v_mpp g_D_tan v_mpp h_inc δ₁ δ₂
  have hTraj := lift05_nonlinear_jet2_trajectory_sensitivity_curvature
    CK N (fun k => G_chem (q_traj k)) dJ dD (fun _ => JKK.sub P_mpp ΔP_j)
    (fun k => by
      have hsec := hGibbs.secant_eq (q_traj k) (q_traj (k + 1))
      have hk := h_traj_step k
      change JKK.add (JKK.add (JKK.mul (JKK.sub (q_traj (k + 1)) (q_traj k))
                                      (mu_sec (q_traj k) (q_traj (k + 1)))) (dJ k)) (dD k) =
             JKK.sub P_mpp ΔP_j at hk
      rw [hsec] at hk
      exact hk)
  have hDual := lift06_dual_nonlinear_simulator_energy_conservation CK step
  refine ⟨⟨⟨hBound.1.2.2, hBound.2.1.2⟩, hBound.2.2.1.2, hBound.2.2.1.1⟩,
          ⟨hImp.2.1.1, hImp.2.2⟩,
          ⟨hBreg.2.1, hBreg.2.2.1, hBreg.2.2.2⟩,
          hTraj,
          hDual⟩

/-! ## Section 6: Zero-Axiom Kernel Verification Summary -/


end AxiomaticCircuits
