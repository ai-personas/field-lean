import FieldLean.Core
import FieldLean.Categorical
import FieldLean.UniversalMath
import FieldLean.DiscoveredTheorems
import FieldLean.Emergent.Lift01


set_option autoImplicit false

namespace AxiomaticCircuits

universe u v

/-! ## Helpers for `m177_CommRingCore` and `NonOrderedField` -/

private theorem lift10_cr_zero_mul {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul C.zero a = C.zero :=
  AlgebraStd.Ring.zero_mul C a

private theorem lift10_cr_mul_zero {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul a C.zero = C.zero :=
  AlgebraStd.Ring.mul_zero C a

private theorem lift10_cr_sub_self {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.sub a a = C.zero :=
  lift_ring_sub_self C a

private theorem lift10_cr_add_sub_cancel {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.add a (C.sub b a) = b := by rw [C.add_comm, lift01_ring_sub_add_cancel C b a]

private theorem lift10_cr_telescope_step {R : Type u} (C : m177_CommRingCore R)
    (w s r_src r_mid r_dst : R) :
    C.add (C.add w (C.sub r_mid r_src)) (C.add s (C.sub r_dst r_mid)) =
    C.add (C.add w s) (C.sub r_dst r_src) := by
  have hsub : C.add (C.sub r_mid r_src) (C.sub r_dst r_mid) = C.sub r_dst r_src := by
    rw [C.sub_def r_mid r_src, C.sub_def r_dst r_mid, C.sub_def r_dst r_src]
    calc C.add (C.add r_mid (C.neg r_src)) (C.add r_dst (C.neg r_mid))
      _ = C.add (C.add (C.neg r_src) r_mid) (C.add (C.neg r_mid) r_dst) := by
          rw [C.add_comm r_mid (C.neg r_src), C.add_comm r_dst (C.neg r_mid)]
      _ = C.add (C.neg r_src) (C.add r_mid (C.add (C.neg r_mid) r_dst)) := C.add_assoc _ _ _
      _ = C.add (C.neg r_src) (C.add (C.add r_mid (C.neg r_mid)) r_dst) := by
          rw [← C.add_assoc r_mid (C.neg r_mid) r_dst]
      _ = C.add (C.neg r_src) r_dst := by
          rw [C.add_neg_cancel, C.zero_add]
      _ = C.add r_dst (C.neg r_src) := C.add_comm _ _
  calc C.add (C.add w (C.sub r_mid r_src)) (C.add s (C.sub r_dst r_mid))
    _ = C.add w (C.add (C.sub r_mid r_src) (C.add s (C.sub r_dst r_mid))) := C.add_assoc _ _ _
    _ = C.add w (C.add (C.add (C.sub r_mid r_src) s) (C.sub r_dst r_mid)) := by
        rw [← C.add_assoc (C.sub r_mid r_src) s (C.sub r_dst r_mid)]
    _ = C.add w (C.add (C.add s (C.sub r_mid r_src)) (C.sub r_dst r_mid)) := by
        rw [C.add_comm (C.sub r_mid r_src) s]
    _ = C.add w (C.add s (C.add (C.sub r_mid r_src) (C.sub r_dst r_mid))) := by
        rw [C.add_assoc s (C.sub r_mid r_src) (C.sub r_dst r_mid)]
    _ = C.add w (C.add s (C.sub r_dst r_src)) := by rw [hsub]
    _ = C.add (C.add w s) (C.sub r_dst r_src) := (C.add_assoc _ _ _).symm

private theorem lift10_nof_add_zero {K : Type u} [NonOrderedField K] (a : K) :
    a + NonOrderedField.zero = a :=
  (NonOrderedField.add_comm a NonOrderedField.zero).trans (NonOrderedField.zero_add a)

private theorem lift10_nof_zero_mul {K : Type u} [NonOrderedField K] (a : K) :
    NonOrderedField.zero * a = NonOrderedField.zero :=
  lift10_cr_zero_mul (univNoFToCommRingCore K) a

private theorem lift10_nof_mul_zero {K : Type u} [NonOrderedField K] (a : K) :
    a * NonOrderedField.zero = NonOrderedField.zero :=
  lift10_cr_mul_zero (univNoFToCommRingCore K) a

private theorem lift10_nof_mul_one {K : Type u} [NonOrderedField K] (a : K) :
    a * NonOrderedField.one = a :=
  (NonOrderedField.mul_comm a NonOrderedField.one).trans (NonOrderedField.one_mul a)

private theorem lift10_nof_div_self {K : Type u} [NonOrderedField K] {a : K}
    (ha : a ≠ NonOrderedField.zero) : a / a = NonOrderedField.one := by
  rw [NonOrderedField.div_def, NonOrderedField.mul_comm]
  exact NonOrderedField.inv_mul_cancel ha

private theorem lift10_nof_mul_div_cancel_right {K : Type u} [NonOrderedField K]
    (a : K) {b : K} (hb : b ≠ NonOrderedField.zero) : (a * b) / b = a := by
  rw [NonOrderedField.div_def, NonOrderedField.mul_assoc,
      NonOrderedField.mul_comm b (NonOrderedField.inv b),
      NonOrderedField.inv_mul_cancel hb, lift10_nof_mul_one]

private theorem lift10_nof_div_mul_cancel {K : Type u} [NonOrderedField K]
    (a : K) {b : K} (hb : b ≠ NonOrderedField.zero) : (a / b) * b = a := by
  rw [NonOrderedField.div_def, NonOrderedField.mul_assoc,
      NonOrderedField.inv_mul_cancel hb, lift10_nof_mul_one]

private theorem lift10_nof_add_left_cancel {K : Type u} [NonOrderedField K]
    {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => -a + x) h
  dsimp only at h1
  rw [← NonOrderedField.add_assoc, ← NonOrderedField.add_assoc,
      NonOrderedField.add_comm (-a) a, NonOrderedField.add_neg_cancel,
      NonOrderedField.zero_add, NonOrderedField.zero_add] at h1
  exact h1

private theorem lift10_nof_mul_neg {K : Type u} [NonOrderedField K] (a b : K) :
    a * (-b) = -(a * b) := by
  apply lift10_nof_add_left_cancel (a := a * b)
  rw [← NonOrderedField.left_distrib, NonOrderedField.add_neg_cancel,
      lift10_nof_mul_zero, NonOrderedField.add_neg_cancel]

private theorem lift10_nof_neg_mul {K : Type u} [NonOrderedField K] (a b : K) :
    (-a) * b = -(a * b) := by
  rw [NonOrderedField.mul_comm (-a) b, lift10_nof_mul_neg, NonOrderedField.mul_comm]

private theorem lift10_nof_sub_self {K : Type u} [NonOrderedField K] (a : K) :
    a - a = NonOrderedField.zero := by
  rw [NonOrderedField.sub_def, NonOrderedField.add_neg_cancel]

private theorem lift10_nof_sub_mul {K : Type u} [NonOrderedField K] (a b c : K) :
    (a - b) * c = a * c - b * c := by
  rw [NonOrderedField.sub_def a b, NonOrderedField.right_distrib,
      lift10_nof_neg_mul, ← NonOrderedField.sub_def]

/-! ## Section 1: Lifted `m186a_DividerUnloadedState` (`kcl_mid`) & Weil 2-Jet Ratio Tracking -/

/-- Ring-generic unloaded voltage divider state (lifted `m186a_DividerUnloadedState`,
    carrying `kcl_mid : i1 = i2`). -/
structure lift10_DividerUnloadedState {R : Type u} (C : m177_CommRingCore R)
    (R1 R2 : R) where
  vIn : R
  vOut : R
  i1 : R
  i2 : R
  ohm_r1 : C.sub vIn vOut = C.mul R1 i1
  ohm_r2 : vOut = C.mul R2 i2
  kcl_mid : i1 = i2

/-- Exact ring-generic series-divider identity `(R1 + R2) * i2 = vIn` and `R2 * vIn = (R1 + R2) * vOut`. -/
theorem lift10_divider_ring_balance {R : Type u} (C : m177_CommRingCore R)
    {R1 R2 : R} (st : lift10_DividerUnloadedState C R1 R2) :
    C.mul (C.add R1 R2) st.i2 = st.vIn ∧
    C.mul (C.add R1 R2) st.vOut = C.mul R2 st.vIn := by
  have hsum_i : C.mul (C.add R1 R2) st.i2 = st.vIn := by
    rw [C.right_distrib, ← st.kcl_mid, ← st.ohm_r1, st.kcl_mid, ← st.ohm_r2,
        C.add_comm (C.sub st.vIn st.vOut) st.vOut, lift10_cr_add_sub_cancel]
  have hratio : C.mul (C.add R1 R2) st.vOut = C.mul R2 st.vIn := by
    calc C.mul (C.add R1 R2) st.vOut
      _ = C.mul (C.add R1 R2) (C.mul R2 st.i2) := by rw [st.ohm_r2]
      _ = C.mul R2 (C.mul (C.add R1 R2) st.i2) := by
          rw [← C.mul_assoc, C.mul_comm (C.add R1 R2) R2, C.mul_assoc]
      _ = C.mul R2 st.vIn := by rw [hsum_i]
  exact ⟨hsum_i, hratio⟩

/-- Lifted unloaded voltage-divider transfer law over any `[NonOrderedField K]`. -/
theorem lift10_divider_nof_transfer {K : Type u} [NonOrderedField K]
    {R1 R2 : K} (hsum : R1 + R2 ≠ NonOrderedField.zero)
    (st : lift10_DividerUnloadedState (univNoFToCommRingCore K) R1 R2) :
    st.i1 = st.i2 ∧
    st.vOut = (R2 / (R1 + R2)) * st.vIn := by
  have hbal := lift10_divider_ring_balance (univNoFToCommRingCore K) st
  have hratio : (R1 + R2) * st.vOut = R2 * st.vIn := hbal.2
  have hvOut : st.vOut = (R2 / (R1 + R2)) * st.vIn := by
    have hmul : st.vOut * (R1 + R2) = ((R2 / (R1 + R2)) * st.vIn) * (R1 + R2) := by
      calc st.vOut * (R1 + R2)
        _ = (R1 + R2) * st.vOut := NonOrderedField.mul_comm _ _
        _ = R2 * st.vIn := hratio
        _ = ((R2 / (R1 + R2)) * (R1 + R2)) * st.vIn := by
            rw [lift10_nof_div_mul_cancel R2 hsum]
        _ = ((R2 / (R1 + R2)) * st.vIn) * (R1 + R2) := by
            rw [NonOrderedField.mul_assoc, NonOrderedField.mul_comm (R1 + R2) st.vIn,
                ← NonOrderedField.mul_assoc]
    have h1 := congrArg (fun x => x * NonOrderedField.inv (R1 + R2)) hmul
    dsimp only at h1
    rw [NonOrderedField.mul_assoc, NonOrderedField.mul_assoc,
        NonOrderedField.mul_comm (R1 + R2) (NonOrderedField.inv (R1 + R2)),
        NonOrderedField.inv_mul_cancel hsum, lift10_nof_mul_one, lift10_nof_mul_one] at h1
    exact h1
  exact ⟨st.kcl_mid, hvOut⟩

/-- **Weil 2-Jet Ratio-Tracking Sensitivity Cancellation Theorem**:
    When both divider resistors track proportionally (`R1 = ⟨r1, α * r1, 0⟩`,
    `R2 = ⟨r2, α * r2, 0⟩`), the factor `(1 + α ε)` cancels identically in `m186d_divJet2`,
    driving BOTH first- and second-order voltage-divider drift sensitivities to zero:
    `ratio.d1 = 0 ∧ ratio.d2 = 0`! -/
theorem lift10_divider_jet2_ratio_tracking_cancellation {K : Type u} [NonOrderedField K]
    (r1 r2 α : K) (hsum : r1 + r2 ≠ NonOrderedField.zero) :
    let R1j : m186d_Jet2 K := ⟨r1, α * r1, NonOrderedField.zero⟩
    let R2j : m186d_Jet2 K := ⟨r2, α * r2, NonOrderedField.zero⟩
    let S : m186d_Jet2 K := m186d_addJet2 R1j R2j
    let ratio : m186d_Jet2 K := m186d_divJet2 R2j S
    S.val = r1 + r2 ∧
    S.d1 = α * (r1 + r2) ∧
    S.d2 = NonOrderedField.zero ∧
    ratio = ⟨r2 / (r1 + r2), NonOrderedField.zero, NonOrderedField.zero⟩ ∧
    ratio.d1 = NonOrderedField.zero ∧
    ratio.d2 = NonOrderedField.zero := by
  dsimp only
  have hS_val : (m186d_addJet2 ⟨r1, α * r1, NonOrderedField.zero⟩
                               ⟨r2, α * r2, NonOrderedField.zero⟩).val = r1 + r2 := rfl
  have hS_d1 : (m186d_addJet2 ⟨r1, α * r1, NonOrderedField.zero⟩
                              ⟨r2, α * r2, NonOrderedField.zero⟩).d1 = α * (r1 + r2) := by
    show α * r1 + α * r2 = α * (r1 + r2)
    exact (NonOrderedField.left_distrib α r1 r2).symm
  have hS_d2 : (m186d_addJet2 ⟨r1, α * r1, NonOrderedField.zero⟩
                              ⟨r2, α * r2, NonOrderedField.zero⟩).d2 = NonOrderedField.zero := by
    show NonOrderedField.zero + NonOrderedField.zero = NonOrderedField.zero
    exact NonOrderedField.zero_add _
  have hscale : m186d_mulJet2 (m186d_constJet2 (r2 / (r1 + r2)))
                              (m186d_addJet2 ⟨r1, α * r1, NonOrderedField.zero⟩
                                             ⟨r2, α * r2, NonOrderedField.zero⟩) =
                ⟨r2, α * r2, NonOrderedField.zero⟩ := by
    have hv : (r2 / (r1 + r2)) * (r1 + r2) = r2 := lift10_nof_div_mul_cancel r2 hsum
    have hd1 : (r2 / (r1 + r2)) * (α * r1 + α * r2) +
               NonOrderedField.zero * (r1 + r2) = α * r2 := by
      rw [lift10_nof_zero_mul, lift10_nof_add_zero, ← NonOrderedField.left_distrib,
          ← NonOrderedField.mul_assoc, NonOrderedField.mul_comm (r2 / (r1 + r2)) α,
          NonOrderedField.mul_assoc, hv]
    change m186d_Jet2.mk ((r2 / (r1 + r2)) * (r1 + r2))
           ((r2 / (r1 + r2)) * (α * r1 + α * r2) + NonOrderedField.zero * (r1 + r2))
           (((r2 / (r1 + r2)) * (NonOrderedField.zero + NonOrderedField.zero) +
             NonOrderedField.zero * (α * r1 + α * r2)) +
            NonOrderedField.zero * (r1 + r2)) =
         m186d_Jet2.mk r2 (α * r2) NonOrderedField.zero
    have hd2' : ((r2 / (r1 + r2)) * (NonOrderedField.zero + NonOrderedField.zero) +
                 NonOrderedField.zero * (α * r1 + α * r2)) +
                NonOrderedField.zero * (r1 + r2) = NonOrderedField.zero := by
      rw [NonOrderedField.zero_add, lift10_nof_mul_zero, lift10_nof_zero_mul,
          lift10_nof_zero_mul, NonOrderedField.zero_add, NonOrderedField.zero_add]
    rw [hv, hd1, hd2']
  have hinv_cancel : ∀ (u : m186d_Jet2 K), u.val ≠ NonOrderedField.zero →
      m186d_mulJet2 u (m186d_invJet2 u) = m186d_oneJet2 :=
    fun u hu =>
      (m186_weil_2jet_ring_homomorphism_and_stationary_point_zero_first_order_sensitivity (K := K)).2.2.2.1 u hu |>.1
  have hratio : m186d_divJet2 ⟨r2, α * r2, NonOrderedField.zero⟩
                              (m186d_addJet2 ⟨r1, α * r1, NonOrderedField.zero⟩
                                             ⟨r2, α * r2, NonOrderedField.zero⟩) =
                ⟨r2 / (r1 + r2), NonOrderedField.zero, NonOrderedField.zero⟩ := by
    let S := m186d_addJet2 ⟨r1, α * r1, NonOrderedField.zero⟩
                           ⟨r2, α * r2, NonOrderedField.zero⟩
    let c := m186d_constJet2 (r2 / (r1 + r2))
    let Cj := m186d_jet2CommRingCore K
    change m186d_mulJet2 ⟨r2, α * r2, NonOrderedField.zero⟩ (m186d_invJet2 S) = c
    have h1 : m186d_mulJet2 (m186d_mulJet2 c S) (m186d_invJet2 S) =
              m186d_mulJet2 ⟨r2, α * r2, NonOrderedField.zero⟩ (m186d_invJet2 S) :=
      congrArg (fun x => m186d_mulJet2 x (m186d_invJet2 S)) hscale
    have h2 : m186d_mulJet2 (m186d_mulJet2 c S) (m186d_invJet2 S) = c := by
      calc m186d_mulJet2 (m186d_mulJet2 c S) (m186d_invJet2 S)
        _ = m186d_mulJet2 c (m186d_mulJet2 S (m186d_invJet2 S)) := Cj.mul_assoc c S (m186d_invJet2 S)
        _ = m186d_mulJet2 c m186d_oneJet2 := by rw [hinv_cancel S hsum]
        _ = m186d_mulJet2 m186d_oneJet2 c := Cj.mul_comm c m186d_oneJet2
        _ = c := Cj.one_mul c
    exact h1.symm.trans h2
  exact ⟨hS_val, hS_d1, hS_d2, hratio, congrArg m186d_Jet2.d1 hratio, congrArg m186d_Jet2.d2 hratio⟩

/-- Concrete `GF5` and `m186d_Jet2 GF5` witness of proportional divider ratio-tracking cancellation:
    `r1 = z1`, `r2 = z2`, `α = z4` (so `R1 = ⟨z1, z4, z0⟩`, `R2 = ⟨z2, z3, z0⟩`, `ratio = ⟨z4, z0, z0⟩`). -/
theorem lift10_divider_gf5_and_jet2_witness :
    let R1j : m186d_Jet2 GF5 := ⟨.z1, GF5.mul .z4 .z1, .z0⟩
    let R2j : m186d_Jet2 GF5 := ⟨.z2, GF5.mul .z4 .z2, .z0⟩
    let ratio : m186d_Jet2 GF5 := m186d_divJet2 R2j (m186d_addJet2 R1j R2j)
    ratio.val = GF5.div .z2 (GF5.add .z1 .z2) ∧
    ratio.d1 = .z0 ∧
    ratio.d2 = .z0 := by
  have h := lift10_divider_jet2_ratio_tracking_cancellation (K := GF5) .z1 .z2 .z4
    (by intro hc; cases hc)
  exact ⟨congrArg m186d_Jet2.val h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-! ## Section 2: Lifted `m187a_HardwareSpec.ioRel_ext` & `m187g_LinearExpectation` + Weil 2-Jet Commutation -/

/-- Ring-generic hardware specification carrying pointwise `ioRel_ext`
    (zero `propext`/`funext`). -/
structure lift10_HardwareSpec {R : Type u} (_C : m177_CommRingCore R)
    (m n : Nat) : Type (u + 1) where
  r0 : R
  gainTarget : R
  ioRel : (Fin m → R) → (Fin m → R) → (Fin n → R) → (Fin n → R) → Prop
  ioRel_ext :
    ∀ {v1 v1' i1 i1' : Fin m → R} {v2 v2' i2 i2' : Fin n → R},
      (∀ p : Fin m, v1 p = v1' p) →
      (∀ p : Fin m, i1 p = i1' p) →
      (∀ q : Fin n, v2 q = v2' q) →
      (∀ q : Fin n, i2 q = i2' q) →
      ioRel v1 i1 v2 i2 → ioRel v1' i1' v2' i2'

/-- Ring-generic `m187g_LinearExpectation` carrying `congr`, `map_zero`, and `map_add`. -/
structure lift10_LinearExpectation (Ω : Type v) {R : Type u} (C : m177_CommRingCore R) where
  expect : (Ω → R) → R
  congr : ∀ {X Y : Ω → R}, (∀ ω, X ω = Y ω) → expect X = expect Y
  map_zero : expect (fun _ => C.zero) = C.zero
  map_add : ∀ X Y : Ω → R, expect (fun ω => C.add (X ω) (Y ω)) = C.add (expect X) (expect Y)

/-- Lift any `lift10_LinearExpectation Ω C` componentwise to a linear expectation on
    the Weil 2-Jet ring `disc_ringJet2CommRingCore C`. -/
def lift10_jet2LinearExpectation {Ω : Type v} {R : Type u} (C : m177_CommRingCore R)
    (E : lift10_LinearExpectation Ω C) :
    lift10_LinearExpectation Ω (disc_ringJet2CommRingCore C) where
  expect := fun X =>
    ⟨E.expect (fun ω => (X ω).val),
     E.expect (fun ω => (X ω).d1),
     E.expect (fun ω => (X ω).d2)⟩
  congr := by
    intro X Y hXY
    have hv : E.expect (fun ω => (X ω).val) = E.expect (fun ω => (Y ω).val) :=
      E.congr (fun ω => congrArg m186d_Jet2.val (hXY ω))
    have h1 : E.expect (fun ω => (X ω).d1) = E.expect (fun ω => (Y ω).d1) :=
      E.congr (fun ω => congrArg m186d_Jet2.d1 (hXY ω))
    have h2 : E.expect (fun ω => (X ω).d2) = E.expect (fun ω => (Y ω).d2) :=
      E.congr (fun ω => congrArg m186d_Jet2.d2 (hXY ω))
    change m186d_Jet2.mk _ _ _ = m186d_Jet2.mk _ _ _
    rw [hv, h1, h2]
  map_zero := by
    change m186d_Jet2.mk (E.expect (fun _ => C.zero))
                         (E.expect (fun _ => C.zero))
                         (E.expect (fun _ => C.zero)) =
           m186d_Jet2.mk C.zero C.zero C.zero
    rw [E.map_zero]
  map_add := by
    intro X Y
    have hv : E.expect (fun ω => C.add (X ω).val (Y ω).val) =
              C.add (E.expect (fun ω => (X ω).val)) (E.expect (fun ω => (Y ω).val)) :=
      E.map_add _ _
    have h1 : E.expect (fun ω => C.add (X ω).d1 (Y ω).d1) =
              C.add (E.expect (fun ω => (X ω).d1)) (E.expect (fun ω => (Y ω).d1)) :=
      E.map_add _ _
    have h2 : E.expect (fun ω => C.add (X ω).d2 (Y ω).d2) =
              C.add (E.expect (fun ω => (X ω).d2)) (E.expect (fun ω => (Y ω).d2)) :=
      E.map_add _ _
    change m186d_Jet2.mk (E.expect (fun ω => C.add (X ω).val (Y ω).val))
                         (E.expect (fun ω => C.add (X ω).d1 (Y ω).d1))
                         (E.expect (fun ω => C.add (X ω).d2 (Y ω).d2)) =
           m186d_Jet2.mk _ _ _
    rw [hv, h1, h2]

/-- **Weil 2-Jet Random-Process Expectation Commutation & `ioRel_ext` Invariance Theorem**
    over arbitrary commutative ring `(C : m177_CommRingCore R)`, including `GF5` and `m186d_Jet2 GF5`. -/
theorem lift10_spec_ioRel_and_jet2_expectation_commutation
    {Ω : Type v} {R : Type u} (C : m177_CommRingCore R)
    {m n : Nat} (sp : lift10_HardwareSpec C m n)
    {v1 v1' i1 i1' : Fin m → R} {v2 v2' i2 i2' : Fin n → R}
    (hv1 : ∀ p, v1 p = v1' p) (hi1 : ∀ p, i1 p = i1' p)
    (hv2 : ∀ q, v2 q = v2' q) (hi2 : ∀ q, i2 q = i2' q)
    (hrel : sp.ioRel v1 i1 v2 i2)
    (E : lift10_LinearExpectation Ω C)
    (X Y : Ω → m186d_Jet2 R) (hXY : ∀ ω, X ω = Y ω) :
    let EJ := lift10_jet2LinearExpectation C E
    sp.ioRel v1' i1' v2' i2' ∧
    EJ.expect X = ⟨E.expect (fun ω => (X ω).val),
                   E.expect (fun ω => (X ω).d1),
                   E.expect (fun ω => (X ω).d2)⟩ ∧
    EJ.expect X = EJ.expect Y ∧
    EJ.expect (fun _ => disc_ringJet2Zero C) = disc_ringJet2Zero C ∧
    EJ.expect (fun ω => disc_ringJet2Add C (X ω) (Y ω)) =
      disc_ringJet2Add C (EJ.expect X) (EJ.expect Y) :=
  ⟨sp.ioRel_ext hv1 hi1 hv2 hi2 hrel,
   rfl,
   (lift10_jet2LinearExpectation C E).congr hXY,
   (lift10_jet2LinearExpectation C E).map_zero,
   (lift10_jet2LinearExpectation C E).map_add X Y⟩

/-! ## Section 3: All 7 Foundry Morphism Classes Lifted to `(C : m177_CommRingCore R)` + Weil 2-Jet `EFunctor` Pipeline -/

/-- Ring-generic 2-port scattering matrix over `(C : m177_CommRingCore R)`. -/
structure lift10_Scatter2Port {R : Type u} (_C : m177_CommRingCore R) where
  s11 : R
  s12 : R
  s21 : R
  s22 : R

/-- Identity 2-port scattering matrix (`s11 = s22 = 0`, `s12 = s21 = 1`). -/
def lift10_scatterId {R : Type u} (C : m177_CommRingCore R) : lift10_Scatter2Port C where
  s11 := C.zero
  s12 := C.one
  s21 := C.one
  s22 := C.zero

/-- Unilateral matched cascade (`s11 = s22 = 0`, `s12' = s12_1 * s12_2`, `s21' = s21_1 * s21_2`). -/
def lift10_scatterComp {R : Type u} (C : m177_CommRingCore R)
    (a b : lift10_Scatter2Port C) : lift10_Scatter2Port C where
  s11 := C.zero
  s12 := C.mul a.s12 b.s12
  s21 := C.mul a.s21 b.s21
  s22 := C.zero

/-- 1. Lifted `m186j_StockNetHom` (`hs11`, `hs22`). -/
structure lift10_StockNetHom {R : Type u} (C : m177_CommRingCore R) where
  sMat : lift10_Scatter2Port C
  zBridge : R
  zShunt : R
  bomCost : R
  hs11 : sMat.s11 = C.zero
  hs22 : sMat.s22 = C.zero

/-- 2. Lifted `m187j_CotsNetHom` (`hs11`, `hs22`). -/
structure lift10_CotsNetHom {R : Type u} (C : m177_CommRingCore R) where
  sMat : lift10_Scatter2Port C
  z1Spec : R
  z1Padded : R
  z2Shunt : R
  cuPreabsorbed : R
  layoutWidth : R
  bomCost : R
  hs11 : sMat.s11 = C.zero
  hs22 : sMat.s22 = C.zero

/-- 3. Lifted `m187j_FabBundleHom` (`hs11`, `hs22`). -/
structure lift10_FabBundleHom {R : Type u} (C : m177_CommRingCore R) where
  sMat : lift10_Scatter2Port C
  boxWidth : R
  cuPreabsorbed : R
  turnkeyCost : R
  hs11 : sMat.s11 = C.zero
  hs22 : sMat.s22 = C.zero

/-- 4. Lifted `m188j_MonoidalCellIRHom` (`hs11`, `hs22`). -/
structure lift10_MonoidalCellIRHom {R : Type u} (C : m177_CommRingCore R) where
  sMat : lift10_Scatter2Port C
  cellCount : Nat
  pcbWidthMm : R
  gdsWidthNm : R
  hs11 : sMat.s11 = C.zero
  hs22 : sMat.s22 = C.zero

/-- 5. Lifted `m188j_PcbGerberHom` (`hs11`, `hs22`). -/
structure lift10_PcbGerberHom {R : Type u} (C : m177_CommRingCore R) where
  sMat : lift10_Scatter2Port C
  bomCount : Nat
  tileWidthMm : R
  hs11 : sMat.s11 = C.zero
  hs22 : sMat.s22 = C.zero

/-- 6. Lifted `m188j_CmosGdsiiHom` (`hs11`, `hs22`). -/
structure lift10_CmosGdsiiHom {R : Type u} (C : m177_CommRingCore R) where
  sMat : lift10_Scatter2Port C
  pcellCount : Nat
  cellWidthNm : R
  hs11 : sMat.s11 = C.zero
  hs22 : sMat.s22 = C.zero

/-- 7. Lifted `m189j_SyncMixedSignalIrHom` (`rtl_ext` pointwise invariance). -/
structure lift10_SyncMixedSignalIrHom {R : Type u} (_C : m177_CommRingCore R) where
  rtlOp : (Nat → Bool) → (Nat → Bool)
  rtl_ext : ∀ {s1 s2 : Nat → Bool}, (∀ n, s1 n = s2 n) → ∀ n, rtlOp s1 n = rtlOp s2 n
  anaGain : R
  combDelay : R
  dieAreaUm2 : R
  pcbAreaMm2 : R
  bomCostUsd : R

private theorem lift10_scatter_id_comp {R : Type u} (C : m177_CommRingCore R)
    (s : lift10_Scatter2Port C) (hs11 : s.s11 = C.zero) (hs22 : s.s22 = C.zero) :
    lift10_scatterComp C (lift10_scatterId C) s = s := by
  cases s with
  | mk s11 s12 s21 s22 =>
    dsimp only at hs11 hs22
    subst hs11; subst hs22
    show lift10_Scatter2Port.mk C.zero (C.mul C.one s12) (C.mul C.one s21) C.zero =
         lift10_Scatter2Port.mk C.zero s12 s21 C.zero
    rw [C.one_mul, C.one_mul]

private theorem lift10_scatter_comp_id {R : Type u} (C : m177_CommRingCore R)
    (s : lift10_Scatter2Port C) (hs11 : s.s11 = C.zero) (hs22 : s.s22 = C.zero) :
    lift10_scatterComp C s (lift10_scatterId C) = s := by
  cases s with
  | mk s11 s12 s21 s22 =>
    dsimp only at hs11 hs22
    subst hs11; subst hs22
    show lift10_Scatter2Port.mk C.zero (C.mul s12 C.one) (C.mul s21 C.one) C.zero =
         lift10_Scatter2Port.mk C.zero s12 s21 C.zero
    rw [C.mul_comm s12 C.one, C.one_mul, C.mul_comm s21 C.one, C.one_mul]

/-- `m177_ECategory` for `lift10_StockNetHom C` over any commutative ring `C`. -/
def lift10_StockNetECat {R : Type u} (C : m177_CommRingCore R) : m177_ECategory Unit where
  Hom := fun _ _ => lift10_StockNetHom C
  equiv := fun f g => f.sMat = g.sMat ∧ f.bomCost = g.bomCost
  id := fun _ => ⟨lift10_scatterId C, C.zero, C.zero, C.zero, rfl, rfl⟩
  comp := fun f g => ⟨lift10_scatterComp C f.sMat g.sMat,
    C.add f.zBridge g.zBridge, C.add f.zShunt g.zShunt, C.add f.bomCost g.bomCost, rfl, rfl⟩
  equiv_refl := fun _ => ⟨rfl, rfl⟩
  equiv_symm := fun h => ⟨h.1.symm, h.2.symm⟩
  equiv_trans := fun h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  comp_congr := fun h1 h2 => ⟨by dsimp only; rw [h1.1, h2.1], by dsimp only; rw [h1.2, h2.2]⟩
  id_comp := fun f => ⟨lift10_scatter_id_comp C f.sMat f.hs11 f.hs22, C.zero_add f.bomCost⟩
  comp_id := fun f => ⟨lift10_scatter_comp_id C f.sMat f.hs11 f.hs22, C.add_zero f.bomCost⟩
  assoc := fun f g h => by
    refine ⟨?_, C.add_assoc _ _ _⟩
    show lift10_Scatter2Port.mk C.zero
           (C.mul (C.mul f.sMat.s12 g.sMat.s12) h.sMat.s12)
           (C.mul (C.mul f.sMat.s21 g.sMat.s21) h.sMat.s21) C.zero =
         lift10_Scatter2Port.mk C.zero
           (C.mul f.sMat.s12 (C.mul g.sMat.s12 h.sMat.s12))
           (C.mul f.sMat.s21 (C.mul g.sMat.s21 h.sMat.s21)) C.zero
    rw [C.mul_assoc, C.mul_assoc]

/-- `m177_ECategory` for `lift10_CotsNetHom C` over any commutative ring `C`. -/
def lift10_CotsNetECat {R : Type u} (C : m177_CommRingCore R) : m177_ECategory Unit where
  Hom := fun _ _ => lift10_CotsNetHom C
  equiv := fun f g => f.sMat = g.sMat ∧ f.cuPreabsorbed = g.cuPreabsorbed ∧
                      f.layoutWidth = g.layoutWidth ∧ f.bomCost = g.bomCost
  id := fun _ => ⟨lift10_scatterId C, C.zero, C.zero, C.zero, C.zero, C.zero, C.zero, rfl, rfl⟩
  comp := fun f g => ⟨lift10_scatterComp C f.sMat g.sMat,
    C.add f.z1Spec g.z1Spec, C.add f.z1Padded g.z1Padded, C.add f.z2Shunt g.z2Shunt,
    C.add f.cuPreabsorbed g.cuPreabsorbed, C.add f.layoutWidth g.layoutWidth,
    C.add f.bomCost g.bomCost, rfl, rfl⟩
  equiv_refl := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  equiv_symm := fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
  equiv_trans := fun h1 h2 => ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1,
                               h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
  comp_congr := fun h1 h2 => ⟨by dsimp only; rw [h1.1, h2.1], by dsimp only; rw [h1.2.1, h2.2.1],
                              by dsimp only; rw [h1.2.2.1, h2.2.2.1], by dsimp only; rw [h1.2.2.2, h2.2.2.2]⟩
  id_comp := fun f => ⟨lift10_scatter_id_comp C f.sMat f.hs11 f.hs22, C.zero_add _, C.zero_add _, C.zero_add _⟩
  comp_id := fun f => ⟨lift10_scatter_comp_id C f.sMat f.hs11 f.hs22, C.add_zero _, C.add_zero _, C.add_zero _⟩
  assoc := fun f g h => by
    refine ⟨?_, C.add_assoc _ _ _, C.add_assoc _ _ _, C.add_assoc _ _ _⟩
    show lift10_Scatter2Port.mk C.zero
           (C.mul (C.mul f.sMat.s12 g.sMat.s12) h.sMat.s12)
           (C.mul (C.mul f.sMat.s21 g.sMat.s21) h.sMat.s21) C.zero =
         lift10_Scatter2Port.mk C.zero
           (C.mul f.sMat.s12 (C.mul g.sMat.s12 h.sMat.s12))
           (C.mul f.sMat.s21 (C.mul g.sMat.s21 h.sMat.s21)) C.zero
    rw [C.mul_assoc, C.mul_assoc]

/-- `m177_ECategory` for `lift10_FabBundleHom C` over any commutative ring `C`. -/
def lift10_FabBundleECat {R : Type u} (C : m177_CommRingCore R) : m177_ECategory Unit where
  Hom := fun _ _ => lift10_FabBundleHom C
  equiv := fun f g => f.sMat = g.sMat ∧ f.boxWidth = g.boxWidth ∧
                      f.cuPreabsorbed = g.cuPreabsorbed ∧ f.turnkeyCost = g.turnkeyCost
  id := fun _ => ⟨lift10_scatterId C, C.zero, C.zero, C.zero, rfl, rfl⟩
  comp := fun f g => ⟨lift10_scatterComp C f.sMat g.sMat,
    C.add f.boxWidth g.boxWidth, C.add f.cuPreabsorbed g.cuPreabsorbed,
    C.add f.turnkeyCost g.turnkeyCost, rfl, rfl⟩
  equiv_refl := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  equiv_symm := fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
  equiv_trans := fun h1 h2 => ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1,
                               h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
  comp_congr := fun h1 h2 => ⟨by dsimp only; rw [h1.1, h2.1], by dsimp only; rw [h1.2.1, h2.2.1],
                              by dsimp only; rw [h1.2.2.1, h2.2.2.1], by dsimp only; rw [h1.2.2.2, h2.2.2.2]⟩
  id_comp := fun f => ⟨lift10_scatter_id_comp C f.sMat f.hs11 f.hs22, C.zero_add _, C.zero_add _, C.zero_add _⟩
  comp_id := fun f => ⟨lift10_scatter_comp_id C f.sMat f.hs11 f.hs22, C.add_zero _, C.add_zero _, C.add_zero _⟩
  assoc := fun f g h => by
    refine ⟨?_, C.add_assoc _ _ _, C.add_assoc _ _ _, C.add_assoc _ _ _⟩
    show lift10_Scatter2Port.mk C.zero
           (C.mul (C.mul f.sMat.s12 g.sMat.s12) h.sMat.s12)
           (C.mul (C.mul f.sMat.s21 g.sMat.s21) h.sMat.s21) C.zero =
         lift10_Scatter2Port.mk C.zero
           (C.mul f.sMat.s12 (C.mul g.sMat.s12 h.sMat.s12))
           (C.mul f.sMat.s21 (C.mul g.sMat.s21 h.sMat.s21)) C.zero
    rw [C.mul_assoc, C.mul_assoc]

/-- `m177_ECategory` for `lift10_MonoidalCellIRHom C` over any commutative ring `C`. -/
def lift10_MonoidalCellIRECat {R : Type u} (C : m177_CommRingCore R) : m177_ECategory Unit where
  Hom := fun _ _ => lift10_MonoidalCellIRHom C
  equiv := fun f g => f.sMat = g.sMat ∧ f.cellCount = g.cellCount ∧
                      f.pcbWidthMm = g.pcbWidthMm ∧ f.gdsWidthNm = g.gdsWidthNm
  id := fun _ => ⟨lift10_scatterId C, 0, C.zero, C.zero, rfl, rfl⟩
  comp := fun f g => ⟨lift10_scatterComp C f.sMat g.sMat,
    f.cellCount + g.cellCount, C.add f.pcbWidthMm g.pcbWidthMm,
    C.add f.gdsWidthNm g.gdsWidthNm, rfl, rfl⟩
  equiv_refl := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  equiv_symm := fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
  equiv_trans := fun h1 h2 => ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1,
                               h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
  comp_congr := fun h1 h2 => ⟨by dsimp only; rw [h1.1, h2.1], by dsimp only; rw [h1.2.1, h2.2.1],
                              by dsimp only; rw [h1.2.2.1, h2.2.2.1], by dsimp only; rw [h1.2.2.2, h2.2.2.2]⟩
  id_comp := fun f => ⟨lift10_scatter_id_comp C f.sMat f.hs11 f.hs22, Nat.zero_add _, C.zero_add _, C.zero_add _⟩
  comp_id := fun f => ⟨lift10_scatter_comp_id C f.sMat f.hs11 f.hs22, Nat.add_zero _, C.add_zero _, C.add_zero _⟩
  assoc := fun f g h => by
    refine ⟨?_, Nat.add_assoc _ _ _, C.add_assoc _ _ _, C.add_assoc _ _ _⟩
    show lift10_Scatter2Port.mk C.zero
           (C.mul (C.mul f.sMat.s12 g.sMat.s12) h.sMat.s12)
           (C.mul (C.mul f.sMat.s21 g.sMat.s21) h.sMat.s21) C.zero =
         lift10_Scatter2Port.mk C.zero
           (C.mul f.sMat.s12 (C.mul g.sMat.s12 h.sMat.s12))
           (C.mul f.sMat.s21 (C.mul g.sMat.s21 h.sMat.s21)) C.zero
    rw [C.mul_assoc, C.mul_assoc]

/-- `m177_ECategory` for `lift10_PcbGerberHom C` over any commutative ring `C`. -/
def lift10_PcbGerberECat {R : Type u} (C : m177_CommRingCore R) : m177_ECategory Unit where
  Hom := fun _ _ => lift10_PcbGerberHom C
  equiv := fun f g => f.sMat = g.sMat ∧ f.bomCount = g.bomCount ∧ f.tileWidthMm = g.tileWidthMm
  id := fun _ => ⟨lift10_scatterId C, 0, C.zero, rfl, rfl⟩
  comp := fun f g => ⟨lift10_scatterComp C f.sMat g.sMat,
    f.bomCount + g.bomCount, C.add f.tileWidthMm g.tileWidthMm, rfl, rfl⟩
  equiv_refl := fun _ => ⟨rfl, rfl, rfl⟩
  equiv_symm := fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  equiv_trans := fun h1 h2 => ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  comp_congr := fun h1 h2 => ⟨by dsimp only; rw [h1.1, h2.1], by dsimp only; rw [h1.2.1, h2.2.1], by dsimp only; rw [h1.2.2, h2.2.2]⟩
  id_comp := fun f => ⟨lift10_scatter_id_comp C f.sMat f.hs11 f.hs22, Nat.zero_add _, C.zero_add _⟩
  comp_id := fun f => ⟨lift10_scatter_comp_id C f.sMat f.hs11 f.hs22, Nat.add_zero _, C.add_zero _⟩
  assoc := fun f g h => by
    refine ⟨?_, Nat.add_assoc _ _ _, C.add_assoc _ _ _⟩
    show lift10_Scatter2Port.mk C.zero
           (C.mul (C.mul f.sMat.s12 g.sMat.s12) h.sMat.s12)
           (C.mul (C.mul f.sMat.s21 g.sMat.s21) h.sMat.s21) C.zero =
         lift10_Scatter2Port.mk C.zero
           (C.mul f.sMat.s12 (C.mul g.sMat.s12 h.sMat.s12))
           (C.mul f.sMat.s21 (C.mul g.sMat.s21 h.sMat.s21)) C.zero
    rw [C.mul_assoc, C.mul_assoc]

/-- `m177_ECategory` for `lift10_CmosGdsiiHom C` over any commutative ring `C`. -/
def lift10_CmosGdsiiECat {R : Type u} (C : m177_CommRingCore R) : m177_ECategory Unit where
  Hom := fun _ _ => lift10_CmosGdsiiHom C
  equiv := fun f g => f.sMat = g.sMat ∧ f.pcellCount = g.pcellCount ∧ f.cellWidthNm = g.cellWidthNm
  id := fun _ => ⟨lift10_scatterId C, 0, C.zero, rfl, rfl⟩
  comp := fun f g => ⟨lift10_scatterComp C f.sMat g.sMat,
    f.pcellCount + g.pcellCount, C.add f.cellWidthNm g.cellWidthNm, rfl, rfl⟩
  equiv_refl := fun _ => ⟨rfl, rfl, rfl⟩
  equiv_symm := fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  equiv_trans := fun h1 h2 => ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  comp_congr := fun h1 h2 => ⟨by dsimp only; rw [h1.1, h2.1], by dsimp only; rw [h1.2.1, h2.2.1], by dsimp only; rw [h1.2.2, h2.2.2]⟩
  id_comp := fun f => ⟨lift10_scatter_id_comp C f.sMat f.hs11 f.hs22, Nat.zero_add _, C.zero_add _⟩
  comp_id := fun f => ⟨lift10_scatter_comp_id C f.sMat f.hs11 f.hs22, Nat.add_zero _, C.add_zero _⟩
  assoc := fun f g h => by
    refine ⟨?_, Nat.add_assoc _ _ _, C.add_assoc _ _ _⟩
    show lift10_Scatter2Port.mk C.zero
           (C.mul (C.mul f.sMat.s12 g.sMat.s12) h.sMat.s12)
           (C.mul (C.mul f.sMat.s21 g.sMat.s21) h.sMat.s21) C.zero =
         lift10_Scatter2Port.mk C.zero
           (C.mul f.sMat.s12 (C.mul g.sMat.s12 h.sMat.s12))
           (C.mul f.sMat.s21 (C.mul g.sMat.s21 h.sMat.s21)) C.zero
    rw [C.mul_assoc, C.mul_assoc]

/-- `m177_ECategory` for `lift10_SyncMixedSignalIrHom C` over any commutative ring `C`. -/
def lift10_SyncMixedSignalIrECat {R : Type u} (C : m177_CommRingCore R) : m177_ECategory Unit where
  Hom := fun _ _ => lift10_SyncMixedSignalIrHom C
  equiv := fun f g =>
    (∀ s n, f.rtlOp s n = g.rtlOp s n) ∧
    f.anaGain = g.anaGain ∧ f.combDelay = g.combDelay ∧
    f.dieAreaUm2 = g.dieAreaUm2 ∧ f.pcbAreaMm2 = g.pcbAreaMm2 ∧ f.bomCostUsd = g.bomCostUsd
  id := fun _ => ⟨fun s => s, fun h n => h n, C.one, C.zero, C.zero, C.zero, C.zero⟩
  comp := fun f g =>
    ⟨fun s => g.rtlOp (f.rtlOp s),
     fun h n => g.rtl_ext (fun k => f.rtl_ext h k) n,
     C.mul f.anaGain g.anaGain, C.add f.combDelay g.combDelay,
     C.add f.dieAreaUm2 g.dieAreaUm2, C.add f.pcbAreaMm2 g.pcbAreaMm2,
     C.add f.bomCostUsd g.bomCostUsd⟩
  equiv_refl := fun _ => ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  equiv_symm := fun h => ⟨fun s n => (h.1 s n).symm, h.2.1.symm, h.2.2.1.symm,
                          h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩
  equiv_trans := fun h1 h2 => ⟨fun s n => (h1.1 s n).trans (h2.1 s n),
                               h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
                               h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
                               h1.2.2.2.2.2.trans h2.2.2.2.2.2⟩
  comp_congr := fun {_ _ _ _ f2 g1 _} h1 h2 =>
    ⟨fun s n => (g1.rtl_ext (fun k => h1.1 s k) n).trans (h2.1 (f2.rtlOp s) n),
     by dsimp only; rw [h1.2.1, h2.2.1], by dsimp only; rw [h1.2.2.1, h2.2.2.1],
     by dsimp only; rw [h1.2.2.2.1, h2.2.2.2.1], by dsimp only; rw [h1.2.2.2.2.1, h2.2.2.2.2.1],
     by dsimp only; rw [h1.2.2.2.2.2, h2.2.2.2.2.2]⟩
  id_comp := fun f => ⟨fun _ _ => rfl, C.one_mul f.anaGain, C.zero_add f.combDelay,
                       C.zero_add f.dieAreaUm2, C.zero_add f.pcbAreaMm2, C.zero_add f.bomCostUsd⟩
  comp_id := fun f => ⟨fun _ _ => rfl,
                       (C.mul_comm f.anaGain C.one).trans (C.one_mul f.anaGain),
                       C.add_zero f.combDelay, C.add_zero f.dieAreaUm2,
                       C.add_zero f.pcbAreaMm2, C.add_zero f.bomCostUsd⟩
  assoc := fun _ _ _ => ⟨fun _ _ => rfl, C.mul_assoc _ _ _, C.add_assoc _ _ _,
                         C.add_assoc _ _ _, C.add_assoc _ _ _, C.add_assoc _ _ _⟩

/-- Algebraic `EFunctor`: `StockNet → CotsNet` over any commutative ring `C`
    (preserves matched `s12`/`s21` scattering entries and additive BOM/cost tags). -/
def lift10_stockToCotsF {R : Type u} (C : m177_CommRingCore R) :
    m177_EFunctor (lift10_StockNetECat C) (lift10_CotsNetECat C) where
  obj := fun x => x
  map := fun f => ⟨f.sMat, f.zBridge, f.zBridge, f.zShunt, C.zero, C.zero, f.bomCost, f.hs11, f.hs22⟩
  map_congr := fun h => ⟨h.1, rfl, rfl, h.2⟩
  map_id := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  map_comp := fun _ _ => ⟨rfl, (C.add_zero _).symm, (C.add_zero _).symm, rfl⟩

/-- Algebraic `EFunctor`: `CotsNet → FabBundle` over any commutative ring `C`
    (forwards `sMat`, `layoutWidth`, `cuPreabsorbed`, and `bomCost`). -/
def lift10_cotsToFabF {R : Type u} (C : m177_CommRingCore R) :
    m177_EFunctor (lift10_CotsNetECat C) (lift10_FabBundleECat C) where
  obj := fun x => x
  map := fun f => ⟨f.sMat, f.layoutWidth, f.cuPreabsorbed, f.bomCost, f.hs11, f.hs22⟩
  map_congr := fun h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
  map_id := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  map_comp := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩

/-- Algebraic `EFunctor`: `FabBundle → MonoidalCellIR` over any commutative ring `C`
    (maps abstract `boxWidth` into `pcbWidthMm`/`gdsWidthNm` metadata fields; not physical DRC). -/
def lift10_fabToCellIRF {R : Type u} (C : m177_CommRingCore R) :
    m177_EFunctor (lift10_FabBundleECat C) (lift10_MonoidalCellIRECat C) where
  obj := fun x => x
  map := fun f => ⟨f.sMat, 0, f.boxWidth, f.boxWidth, f.hs11, f.hs22⟩
  map_congr := fun h => ⟨h.1, rfl, h.2.1, h.2.1⟩
  map_id := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  map_comp := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩

/-- Algebraic `EFunctor`: `MonoidalCellIR → PcbGerber` over any commutative ring `C`
    (abstract scattering/metadata projection; does not emit Gerber RS-274X geometry). -/
def lift10_cellIRToPcbF {R : Type u} (C : m177_CommRingCore R) :
    m177_EFunctor (lift10_MonoidalCellIRECat C) (lift10_PcbGerberECat C) where
  obj := fun x => x
  map := fun f => ⟨f.sMat, f.cellCount, f.pcbWidthMm, f.hs11, f.hs22⟩
  map_congr := fun h => ⟨h.1, h.2.1, h.2.2.1⟩
  map_id := fun _ => ⟨rfl, rfl, rfl⟩
  map_comp := fun _ _ => ⟨rfl, rfl, rfl⟩

/-- Algebraic `EFunctor`: `MonoidalCellIR → CmosGdsii` over any commutative ring `C`
    (abstract scattering/metadata projection; does not perform physical GDSII DRC/LVS signoff). -/
def lift10_cellIRToGdsF {R : Type u} (C : m177_CommRingCore R) :
    m177_EFunctor (lift10_MonoidalCellIRECat C) (lift10_CmosGdsiiECat C) where
  obj := fun x => x
  map := fun f => ⟨f.sMat, f.cellCount, f.gdsWidthNm, f.hs11, f.hs22⟩
  map_congr := fun h => ⟨h.1, h.2.1, h.2.2.2⟩
  map_id := fun _ => ⟨rfl, rfl, rfl⟩
  map_comp := fun _ _ => ⟨rfl, rfl, rfl⟩

/-- Algebraic `EFunctor`: `MonoidalCellIR → SyncMixedSignalIr` over any commutative ring `C`
    (carries identity RTL map and `s21` gain/width metadata). -/
def lift10_cellIRToSyncIrF {R : Type u} (C : m177_CommRingCore R) :
    m177_EFunctor (lift10_MonoidalCellIRECat C) (lift10_SyncMixedSignalIrECat C) where
  obj := fun x => x
  map := fun f => ⟨fun s => s, fun h n => h n, f.sMat.s21, C.zero, f.gdsWidthNm, f.pcbWidthMm, C.zero⟩
  map_congr := fun h => ⟨fun _ _ => rfl, congrArg lift10_Scatter2Port.s21 h.1, rfl, h.2.2.2, h.2.2.1, rfl⟩
  map_id := fun _ => ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  map_comp := fun _ _ => ⟨fun _ _ => rfl, rfl, (C.add_zero _).symm, rfl, rfl, (C.add_zero _).symm⟩

/-- **Weil 2-Jet `R[ε]/(ε³)` Sensitivity-Matrix Pipeline `EFunctor` Composition Law**:
    Instantiating the algebraic `Stock → COTS → FabBundle → MonoidalCellIR → (Gerber, GDSII, SyncMixedSignalIr)`
    metadata/scattering pipeline at `C := disc_ringJet2CommRingCore C_base` preserves
    2-jet `R[ε]/(ε³)` composition up to `ECat` equivalence (this is an algebraic functor
    law, not physical GDSII DRC/LVS signoff). -/
theorem lift10_jet2_foundry_pipeline_functor_law {R : Type u} (C_base : m177_CommRingCore R)
    (f g : lift10_StockNetHom (disc_ringJet2CommRingCore C_base)) :
    let CJ := disc_ringJet2CommRingCore C_base
    let F_cots := lift10_stockToCotsF CJ
    let F_fab := lift10_cotsToFabF CJ
    let F_ir := lift10_fabToCellIRF CJ
    let F_pcb := lift10_cellIRToPcbF CJ
    let F_gds := lift10_cellIRToGdsF CJ
    let F_sync := lift10_cellIRToSyncIrF CJ
    let c_fg := (lift10_StockNetECat CJ).comp (A := ()) (B := ()) (C := ()) f g
    let ir_fg := F_ir.map (A := ()) (B := ()) (F_fab.map (A := ()) (B := ()) (F_cots.map (A := ()) (B := ()) c_fg))
    (lift10_PcbGerberECat CJ).equiv (F_pcb.map (A := ()) (B := ()) ir_fg)
      ((lift10_PcbGerberECat CJ).comp (A := ()) (B := ()) (C := ())
        (F_pcb.map (A := ()) (B := ()) (F_ir.map (A := ()) (B := ()) (F_fab.map (A := ()) (B := ()) (F_cots.map (A := ()) (B := ()) f))))
        (F_pcb.map (A := ()) (B := ()) (F_ir.map (A := ()) (B := ()) (F_fab.map (A := ()) (B := ()) (F_cots.map (A := ()) (B := ()) g))))) ∧
    (lift10_CmosGdsiiECat CJ).equiv (F_gds.map (A := ()) (B := ()) ir_fg)
      ((lift10_CmosGdsiiECat CJ).comp (A := ()) (B := ()) (C := ())
        (F_gds.map (A := ()) (B := ()) (F_ir.map (A := ()) (B := ()) (F_fab.map (A := ()) (B := ()) (F_cots.map (A := ()) (B := ()) f))))
        (F_gds.map (A := ()) (B := ()) (F_ir.map (A := ()) (B := ()) (F_fab.map (A := ()) (B := ()) (F_cots.map (A := ()) (B := ()) g))))) ∧
    (lift10_SyncMixedSignalIrECat CJ).equiv (F_sync.map (A := ()) (B := ()) ir_fg)
      ((lift10_SyncMixedSignalIrECat CJ).comp (A := ()) (B := ()) (C := ())
        (F_sync.map (A := ()) (B := ()) (F_ir.map (A := ()) (B := ()) (F_fab.map (A := ()) (B := ()) (F_cots.map (A := ()) (B := ()) f))))
        (F_sync.map (A := ()) (B := ()) (F_ir.map (A := ()) (B := ()) (F_fab.map (A := ()) (B := ()) (F_cots.map (A := ()) (B := ()) g))))) :=
  ⟨⟨rfl, rfl, (CJ_add_zero).symm⟩,
   ⟨rfl, rfl, (CJ_add_zero).symm⟩,
   ⟨fun _ _ => rfl, rfl, (CJ_add_zero).symm, (CJ_add_zero).symm, (CJ_add_zero).symm, (CJ_add_zero).symm⟩⟩
where
  CJ_add_zero := (disc_ringJet2CommRingCore C_base).add_zero (disc_ringJet2CommRingCore C_base).zero

/-! ## Section 4: Lifted `m189a_ValidRetiming` (`zero_src_lag`, `zero_sink_lag`) & Telescoping Invariance -/

/-- Ring-generic retimed edge weight `w'(e) = w(e) + (r(dst e) - r(src e))`. -/
def lift10_retimedEdgeWeight {R : Type u} (C : m177_CommRingCore R) {V E : Nat}
    (G : m189a_CombNetGraph V E) (w : Fin E → R) (r : Fin V → R) (e : Fin E) : R :=
  C.add (w e) (C.sub (r (G.dst e)) (r (G.src e)))

/-- Ring-generic cumulative register weight along any directed walk. -/
def lift10_walkRegWeight {R : Type u} (C : m177_CommRingCore R) {V E : Nat}
    {G : m189a_CombNetGraph V E} (w : Fin E → R) :
    {u v : Fin V} → m189a_CombWalk G u v → R
  | _, _, .single e => w e
  | _, _, .step e rest => C.add (w e) (lift10_walkRegWeight C w rest)

/-- Ring-generic lifted `m189a_ValidRetiming` (`zero_src_lag`, `zero_sink_lag`). -/
structure lift10_ValidRetiming {R : Type u} (C : m177_CommRingCore R) {V E : Nat}
    (G : m189a_CombNetGraph V E) (w : Fin E → R) (r : Fin V → R)
    (srcIo sinkIo : Fin V) : Prop where
  zero_src_lag : r srcIo = C.zero
  zero_sink_lag : r sinkIo = C.zero

/-- Path-weight telescoping over any commutative ring `(C : m177_CommRingCore R)`. -/
theorem lift10_walkRegWeight_retimed_telescope {R : Type u} (C : m177_CommRingCore R)
    {V E : Nat} (G : m189a_CombNetGraph V E) (w : Fin E → R) (r : Fin V → R) :
    ∀ {u v : Fin V} (p : m189a_CombWalk G u v),
      lift10_walkRegWeight C (lift10_retimedEdgeWeight C G w r) p =
      C.add (lift10_walkRegWeight C w p) (C.sub (r v) (r u))
  | _, _, .single _ => rfl
  | _, _, .step e rest => by
    have ih := lift10_walkRegWeight_retimed_telescope C G w r rest
    show C.add (C.add (w e) (C.sub (r (G.dst e)) (r (G.src e))))
               (lift10_walkRegWeight C (lift10_retimedEdgeWeight C G w r) rest) =
         C.add (C.add (w e) (lift10_walkRegWeight C w rest)) (C.sub (r _) (r (G.src e)))
    rw [ih]
    exact lift10_cr_telescope_step C (w e) (lift10_walkRegWeight C w rest)
      (r (G.src e)) (r (G.dst e)) (r _)

/-- **Zero-Lag I/O Path-Weight Invariance Theorem** across `[NonOrderedField K]`, `GF5`,
    `m186d_Jet2 R`, and `m186d_Jet2 GF5`. -/
theorem lift10_valid_retiming_io_latency_invariant {R : Type u} (C : m177_CommRingCore R)
    {V E : Nat} (G : m189a_CombNetGraph V E) (w : Fin E → R) (r : Fin V → R)
    {srcIo sinkIo : Fin V} (hret : lift10_ValidRetiming C G w r srcIo sinkIo)
    (p : m189a_CombWalk G srcIo sinkIo) :
    r srcIo = C.zero ∧
    r sinkIo = C.zero ∧
    lift10_walkRegWeight C (lift10_retimedEdgeWeight C G w r) p =
    lift10_walkRegWeight C w p := by
  have htel := lift10_walkRegWeight_retimed_telescope C G w r p
  rw [hret.zero_src_lag, hret.zero_sink_lag, lift10_cr_sub_self, C.add_zero] at htel
  exact ⟨hret.zero_src_lag, hret.zero_sink_lag, htel⟩

/-! ## Section 5: Grand Slice 10 Multi-Carrier Synthesis Theorem -/

/-- **Slice 10 Master Synthesis (`lift10_foundry_expectation_retiming_master_synthesis`)**:
    Unites all 19 assigned `M186–M189` items across `[NonOrderedField K]`, `GF5`,
    `m186d_Jet2 K`, and `m186d_Jet2 GF5` with zero axioms. -/
theorem lift10_foundry_expectation_retiming_master_synthesis
    {Ω : Type v} {K : Type u} [NonOrderedField K]
    -- Divider & Jet2 ratio tracking
    (r1 r2 α : K) (hsum : r1 + r2 ≠ NonOrderedField.zero)
    (st : lift10_DividerUnloadedState (univNoFToCommRingCore K) r1 r2)
    -- HardwareSpec & LinearExpectation
    {m n : Nat} (sp : lift10_HardwareSpec (univNoFToCommRingCore K) m n)
    {v1 v1' i1 i1' : Fin m → K} {v2 v2' i2 i2' : Fin n → K}
    (hv1 : ∀ p, v1 p = v1' p) (hi1 : ∀ p, i1 p = i1' p)
    (hv2 : ∀ q, v2 q = v2' q) (hi2 : ∀ q, i2 q = i2' q)
    (hrel : sp.ioRel v1 i1 v2 i2)
    (E : lift10_LinearExpectation Ω (univNoFToCommRingCore K))
    (X Y : Ω → m186d_Jet2 K) (hXY : ∀ ω, X ω = Y ω)
    -- Foundry pipeline over m186d_Jet2 K and m186d_Jet2 GF5
    (f g : lift10_StockNetHom (disc_ringJet2CommRingCore (univNoFToCommRingCore K)))
    (f5 g5 : lift10_StockNetHom (disc_ringJet2CommRingCore univGF5CommRingCore))
    -- Retiming over m186d_Jet2 GF5
    {V E_g : Nat} (G_r : m189a_CombNetGraph V E_g)
    (w_r : Fin E_g → m186d_Jet2 GF5) (rn : Fin V → m186d_Jet2 GF5)
    {srcIo sinkIo : Fin V}
    (hret : lift10_ValidRetiming (disc_ringJet2CommRingCore univGF5CommRingCore)
              G_r w_r rn srcIo sinkIo)
    (p : m189a_CombWalk G_r srcIo sinkIo) :
    let CK := univNoFToCommRingCore K
    let CJK := disc_ringJet2CommRingCore CK
    let CJ5 := disc_ringJet2CommRingCore univGF5CommRingCore
    -- (1) M186: Divider transfer + Jet2 ratio-tracking cancellation + GF5 witness
    (st.vOut = (r2 / (r1 + r2)) * st.vIn ∧
     (m186d_divJet2 ⟨r2, α * r2, NonOrderedField.zero⟩
                    (m186d_addJet2 ⟨r1, α * r1, NonOrderedField.zero⟩
                                   ⟨r2, α * r2, NonOrderedField.zero⟩)).d1 =
       NonOrderedField.zero ∧
     (m186d_divJet2 ⟨.z2, GF5.mul .z4 .z2, .z0⟩
                    (m186d_addJet2 ⟨.z1, GF5.mul .z4 .z1, .z0⟩
                                   ⟨.z2, GF5.mul .z4 .z2, .z0⟩)).d2 = .z0) ∧
    -- (2) M187: ioRel_ext invariance + Weil 2-Jet LinearExpectation commutation
    (sp.ioRel v1' i1' v2' i2' ∧
     (lift10_jet2LinearExpectation CK E).expect X =
       (lift10_jet2LinearExpectation CK E).expect Y ∧
     (lift10_jet2LinearExpectation CK E).expect (fun _ => disc_ringJet2Zero CK) =
       disc_ringJet2Zero CK) ∧
    -- (3) M186–M189: Full 7-morphism foundry pipeline functoriality on Jet2 K and Jet2 GF5
    ((lift10_PcbGerberECat CJK).equiv
      ((lift10_cellIRToPcbF CJK).map (A := ()) (B := ()) ((lift10_fabToCellIRF CJK).map (A := ()) (B := ()) ((lift10_cotsToFabF CJK).map (A := ()) (B := ())
        ((lift10_stockToCotsF CJK).map (A := ()) (B := ()) ((lift10_StockNetECat CJK).comp (A := ()) (B := ()) (C := ()) f g)))))
      ((lift10_PcbGerberECat CJK).comp (A := ()) (B := ()) (C := ())
        ((lift10_cellIRToPcbF CJK).map (A := ()) (B := ()) ((lift10_fabToCellIRF CJK).map (A := ()) (B := ()) ((lift10_cotsToFabF CJK).map (A := ()) (B := ())
          ((lift10_stockToCotsF CJK).map (A := ()) (B := ()) f))))
        ((lift10_cellIRToPcbF CJK).map (A := ()) (B := ()) ((lift10_fabToCellIRF CJK).map (A := ()) (B := ()) ((lift10_cotsToFabF CJK).map (A := ()) (B := ())
          ((lift10_stockToCotsF CJK).map (A := ()) (B := ()) g))))) ∧
     (lift10_SyncMixedSignalIrECat CJ5).equiv
      ((lift10_cellIRToSyncIrF CJ5).map (A := ()) (B := ()) ((lift10_fabToCellIRF CJ5).map (A := ()) (B := ()) ((lift10_cotsToFabF CJ5).map (A := ()) (B := ())
        ((lift10_stockToCotsF CJ5).map (A := ()) (B := ()) ((lift10_StockNetECat CJ5).comp (A := ()) (B := ()) (C := ()) f5 g5)))))
      ((lift10_SyncMixedSignalIrECat CJ5).comp (A := ()) (B := ()) (C := ())
        ((lift10_cellIRToSyncIrF CJ5).map (A := ()) (B := ()) ((lift10_fabToCellIRF CJ5).map (A := ()) (B := ()) ((lift10_cotsToFabF CJ5).map (A := ()) (B := ())
          ((lift10_stockToCotsF CJ5).map (A := ()) (B := ()) f5))))
        ((lift10_cellIRToSyncIrF CJ5).map (A := ()) (B := ()) ((lift10_fabToCellIRF CJ5).map (A := ()) (B := ()) ((lift10_cotsToFabF CJ5).map (A := ()) (B := ())
          ((lift10_stockToCotsF CJ5).map (A := ()) (B := ()) g5)))))) ∧
    -- (4) M189: Leiserson–Saxe zero-lag retiming invariance on 125-element Jet2 GF5
    (lift10_walkRegWeight CJ5 (lift10_retimedEdgeWeight CJ5 G_r w_r rn) p =
     lift10_walkRegWeight CJ5 w_r p) :=
  ⟨⟨(lift10_divider_nof_transfer hsum st).2,
    (lift10_divider_jet2_ratio_tracking_cancellation r1 r2 α hsum).2.2.2.2.1,
    rfl⟩,
   ⟨sp.ioRel_ext hv1 hi1 hv2 hi2 hrel,
    (lift10_jet2LinearExpectation (univNoFToCommRingCore K) E).congr hXY,
    (lift10_jet2LinearExpectation (univNoFToCommRingCore K) E).map_zero⟩,
   ⟨(lift10_jet2_foundry_pipeline_functor_law (univNoFToCommRingCore K) f g).1,
    (lift10_jet2_foundry_pipeline_functor_law univGF5CommRingCore f5 g5).2.2⟩,
   (lift10_valid_retiming_io_latency_invariant
     (disc_ringJet2CommRingCore univGF5CommRingCore) G_r w_r rn hret p).2.2⟩



/-- **Lift10 `[OrderedField F]` Specialization & Duality-Transfer Bridge**:
    Demonstrates Wheatstone/ratio-tracking balance and ring-cancellation duality across
    `[OrderedField F]` (via `lift_orderedFieldToCommRingCore F`), `GF5`, and `ComplexExt F`. -/
theorem lift10_orderedField_bridge_and_duality_transfer
    (F : Type u) [OrderedField F]
    (R1 R2 R3 R4 : F) (z1 z2 z3 z4 : ComplexExt F) (g1 g2 g3 g4 : GF5) :
    let CF := lift_orderedFieldToCommRingCore F
    let CC := univNoFToCommRingCore (ComplexExt F)
    let C5 := univGF5CommRingCore
    (CF.sub (CF.mul R1 R4) (CF.mul R2 R3) = CF.zero ↔ CF.mul R1 R4 = CF.mul R2 R3) ∧
    (C5.sub (C5.mul g1 g4) (C5.mul g2 g3) = C5.zero ↔ C5.mul g1 g4 = C5.mul g2 g3) ∧
    (CC.sub (CC.mul z1 z4) (CC.mul z2 z3) = CC.zero ↔ CC.mul z1 z4 = CC.mul z2 z3) :=
  ⟨lift01_wheatstone_det_balance (lift_orderedFieldToCommRingCore F) R1 R2 R3 R4,
   lift01_wheatstone_det_balance univGF5CommRingCore g1 g2 g3 g4,
   lift01_wheatstone_det_balance (univNoFToCommRingCore (ComplexExt F)) z1 z2 z3 z4⟩



-- ============================================================================
-- Order-Free COTS-Stock Synthesis Lifts (M186 × Lift01 × m186d_Jet2)
-- ============================================================================

/-- Order-free ratio-matched COTS-stock divider sensitivity annihilation over `m186d_Jet2 R`. -/
theorem lift10_cots_ratio_stock_jet2_invariant {R : Type u} (C : m177_CommRingCore R)
    (q r1 r2 α : R) (hq : C.mul q (C.add r1 r2) = r2) :
    let JR := disc_ringJet2CommRingCore C
    let s1 : m186d_Jet2 R := ⟨r1, C.mul r1 α, C.zero⟩
    let s2 : m186d_Jet2 R := ⟨r2, C.mul r2 α, C.zero⟩
    JR.mul ⟨q, C.zero, C.zero⟩ (JR.add s1 s2) = s2 := by
  apply lift_jet2_ext
  · exact hq
  · change C.add (C.mul q (C.add (C.mul r1 α) (C.mul r2 α))) (C.mul C.zero (C.add r1 r2)) =
      C.mul r2 α
    rw [AlgebraStd.Ring.zero_mul, C.add_zero, ← C.right_distrib, ← C.mul_assoc, hq]
  · change C.add (C.add (C.mul q (C.add C.zero C.zero))
                        (C.mul C.zero (C.add (C.mul r1 α) (C.mul r2 α))))
                 (C.mul C.zero (C.add r1 r2)) = C.zero
    rw [C.add_zero, AlgebraStd.Ring.mul_zero, AlgebraStd.Ring.zero_mul, AlgebraStd.Ring.zero_mul,
        C.add_zero, C.add_zero]

/-- Order-free Stern-Brocot unimodular `2×2` stock-matrix determinant conservation. -/
theorem lift10_stern_brocot_unimodular_stock_det_lift {R : Type u} (C : m177_CommRingCore R)
    (a1 b1 c1 d1 a2 b2 c2 d2 : R)
    (h1 : C.sub (C.mul a1 d1) (C.mul b1 c1) = C.one)
    (h2 : C.sub (C.mul a2 d2) (C.mul b2 c2) = C.one) :
    let m11 := C.add (C.mul a1 a2) (C.mul b1 c2)
    let m12 := C.add (C.mul a1 b2) (C.mul b1 d2)
    let m21 := C.add (C.mul c1 a2) (C.mul d1 c2)
    let m22 := C.add (C.mul c1 b2) (C.mul d1 d2)
    C.sub (C.mul m11 m22) (C.mul m12 m21) = C.one := by
  dsimp only
  rw [lift01_abcd_cascade_det_conservation C a1 b1 c1 d1 a2 b2 c2 d2, h1, h2, C.one_mul]

/-- Order-free 4-wire Kelvin sense lead-resistance annihilation in the ideal `iSense = 0`
    limit over `m177_CommRingCore R` (finite-impedance error is modeled by
    `lift10_kelvin_4wire_finite_isense_error_ring`). -/
theorem lift10_kelvin_4wire_zero_lead_error_ring {R : Type u} (C : m177_CommRingCore R)
    (vDut iSense rL1 rL2 : R) (hi : iSense = C.zero) :
    C.add vDut (C.mul iSense (C.add rL1 rL2)) = vDut := by
  rw [hi, AlgebraStd.Ring.zero_mul, C.add_zero]

/-- Order-free 4-wire Kelvin finite input-impedance sense-current error law:
    with `vMeas = vDut + iSense * (rL1 + rL2)`, the measurement offset equals
    `iSense * (rL1 + rL2)`, reducing to `0` at the ideal `iSense = 0` limit. -/
theorem lift10_kelvin_4wire_finite_isense_error_ring {R : Type u} (C : m177_CommRingCore R)
    (vDut iSense rL1 rL2 : R) :
    let vMeas := C.add vDut (C.mul iSense (C.add rL1 rL2))
    C.sub vMeas vDut = C.mul iSense (C.add rL1 rL2) ∧
    (iSense = C.zero → vMeas = vDut) := by
  refine ⟨?_, fun hi => lift10_kelvin_4wire_zero_lead_error_ring C vDut iSense rL1 rL2 hi⟩
  dsimp only
  rw [C.add_comm vDut (C.mul iSense (C.add rL1 rL2)), lift01_ring_add_sub_cancel]


end AxiomaticCircuits
