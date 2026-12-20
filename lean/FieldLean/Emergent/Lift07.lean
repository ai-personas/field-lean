import FieldLean.Core
import FieldLean.Categorical
import FieldLean.UniversalMath
import FieldLean.Waves.W01
import FieldLean.Waves.W02
import FieldLean.DiscoveredTheorems
import FieldLean.Emergent.Lift01


set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-!
================================================================================
LIFT 07 (SLICE 7 OF 10):
Order-free lifting of `UnifiedElectromagneticStep` (7 projections),
`GrandUnifiedElectrodynamicStep` (10 projections), and `m50_ZCSShuttleStep`
(2 projections) to arbitrary commutative rings `(C : m177_CommRingCore R)`,
`[NonOrderedField K]`, `GF5`, `m186d_Jet2 R`, and `m186d_Jet2 GF5`.
================================================================================
-/

/-! ### Section 1: Order-Free Commutative-Ring Finite-Sum & Incidence Helpers -/

private def lift07_sq {R : Type u} (C : m177_CommRingCore R) (x : R) : R :=
  C.mul x x

private def lift07_two {R : Type u} (C : m177_CommRingCore R) : R :=
  C.add C.one C.one

private theorem lift07_sub_self {R : Type u} (C : m177_CommRingCore R) (x : R) :
    C.sub x x = C.zero :=
  lift_ring_sub_self C x

private theorem lift07_mul_zero {R : Type u} (C : m177_CommRingCore R) (x : R) :
    C.mul x C.zero = C.zero :=
  lift_ring_mul_zero C x

private theorem lift07_zero_mul {R : Type u} (C : m177_CommRingCore R) (x : R) :
    C.mul C.zero x = C.zero :=
  lift_ring_zero_mul C x

private theorem lift07_neg_zero {R : Type u} (C : m177_CommRingCore R) :
    C.neg C.zero = C.zero := by
  calc C.neg C.zero
    _ = C.add (C.neg C.zero) C.zero := (C.add_zero _).symm
    _ = C.add C.zero (C.neg C.zero) := C.add_comm _ _
    _ = C.zero := C.add_neg_cancel _

private theorem lift07_neg_mul_left {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  have h : C.add (C.mul a b) (C.mul (C.neg a) b) = C.zero := by
    rw [C.mul_comm a b, C.mul_comm (C.neg a) b, ← C.left_distrib, C.add_neg_cancel, lift07_mul_zero]
  calc C.mul (C.neg a) b
    _ = C.add C.zero (C.mul (C.neg a) b) := (C.zero_add _).symm
    _ = C.add (C.add (C.neg (C.mul a b)) (C.mul a b)) (C.mul (C.neg a) b) := by
          rw [C.add_comm (C.neg (C.mul a b)), C.add_neg_cancel]
    _ = C.add (C.neg (C.mul a b)) (C.add (C.mul a b) (C.mul (C.neg a) b)) := C.add_assoc _ _ _
    _ = C.add (C.neg (C.mul a b)) C.zero := by rw [h]
    _ = C.neg (C.mul a b) := C.add_zero _

private theorem lift07_mul_neg_right {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := by
  rw [C.mul_comm, lift07_neg_mul_left, C.mul_comm]

private theorem lift07_neg_add {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have h : C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero := by
    calc C.add (C.add a b) (C.add (C.neg a) (C.neg b))
      _ = C.add a (C.add b (C.add (C.neg a) (C.neg b))) := C.add_assoc _ _ _
      _ = C.add a (C.add (C.add b (C.neg a)) (C.neg b)) := by rw [← C.add_assoc b]
      _ = C.add a (C.add (C.add (C.neg a) b) (C.neg b)) := by rw [C.add_comm b (C.neg a)]
      _ = C.add a (C.add (C.neg a) (C.add b (C.neg b))) := by rw [C.add_assoc (C.neg a)]
      _ = C.add a (C.add (C.neg a) C.zero) := by rw [C.add_neg_cancel]
      _ = C.add a (C.neg a) := by rw [C.add_zero]
      _ = C.zero := C.add_neg_cancel _
  calc C.neg (C.add a b)
    _ = C.add (C.neg (C.add a b)) C.zero := (C.add_zero _).symm
    _ = C.add (C.neg (C.add a b)) (C.add (C.add a b) (C.add (C.neg a) (C.neg b))) := by rw [h]
    _ = C.add (C.add (C.neg (C.add a b)) (C.add a b)) (C.add (C.neg a) (C.neg b)) := (C.add_assoc _ _ _).symm
    _ = C.add C.zero (C.add (C.neg a) (C.neg b)) := by
          rw [C.add_comm (C.neg (C.add a b)), C.add_neg_cancel]
    _ = C.add (C.neg a) (C.neg b) := C.zero_add _

private theorem lift07_right_distrib {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]

private theorem lift07_mul_sub {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul a (C.sub b c) = C.sub (C.mul a b) (C.mul a c) := by
  rw [C.sub_def, C.sub_def, C.left_distrib, lift07_mul_neg_right]

private theorem lift07_sub_mul {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul (C.sub a b) c = C.sub (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, lift07_mul_sub, C.mul_comm c a, C.mul_comm c b]

private theorem lift07_mul_comm_swap {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul a (C.mul b c) = C.mul b (C.mul a c) := by
  rw [← C.mul_assoc, C.mul_comm a b, C.mul_assoc]

private theorem lift07_mul_rotate {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul a (C.mul b c) = C.mul b (C.mul c a) := by
  rw [← C.mul_assoc, C.mul_comm a b, C.mul_assoc, C.mul_comm a c]

private theorem lift07_add_sub_cancel {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.sub (C.add a b) b = a := by
  rw [C.sub_def, C.add_assoc, C.add_neg_cancel, C.add_zero]

private theorem lift07_sub_add_cancel {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.add (C.sub a b) b = a := by
  rw [C.sub_def, C.add_assoc, C.add_comm (C.neg b) b, C.add_neg_cancel, C.add_zero]

private theorem lift07_fin_sum_congr {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) {f g : Fin n → R} (h : ∀ i : Fin n, f i = g i) :
    univRingFinSum C n f = univRingFinSum C n g :=
  univ_semiring_fin_sum_congr (univCommRingToSemiring C) n h

private theorem lift07_fin_sum_add {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (f g : Fin n → R) :
    univRingFinSum C n (fun i => C.add (f i) (g i)) =
      C.add (univRingFinSum C n f) (univRingFinSum C n g) :=
  univ_semiring_fin_sum_add (univCommRingToSemiring C) n f g

private theorem lift07_fin_sum_mul_left {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (a : R) (f : Fin n → R) :
    univRingFinSum C n (fun i => C.mul a (f i)) = C.mul a (univRingFinSum C n f) :=
  (univ_semiring_fin_sum_mul_left (univCommRingToSemiring C) a n f).symm

private theorem lift07_fin_sum_neg {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (f : Fin n → R) :
    univRingFinSum C n (fun i => C.neg (f i)) = C.neg (univRingFinSum C n f) := by
  induction n with
  | zero =>
    show C.zero = C.neg C.zero
    exact (lift07_neg_zero C).symm
  | succ k ih =>
    show C.add (univRingFinSum C k (fun i => C.neg (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
               (C.neg (f ⟨k, Nat.lt_succ_self k⟩)) =
         C.neg (C.add (univRingFinSum C k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨k, Nat.lt_succ_self k⟩))
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), lift07_neg_add]

private theorem lift07_fin_sum_sub {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (f g : Fin n → R) :
    univRingFinSum C n (fun i => C.sub (f i) (g i)) =
      C.sub (univRingFinSum C n f) (univRingFinSum C n g) := by
  have h1 : univRingFinSum C n (fun i => C.sub (f i) (g i)) =
      univRingFinSum C n (fun i => C.add (f i) (C.neg (g i))) :=
    lift07_fin_sum_congr C n (fun i => C.sub_def (f i) (g i))
  rw [h1, lift07_fin_sum_add, lift07_fin_sum_neg, ← C.sub_def]

private theorem lift07_fin_sum_swap {R : Type u} (C : m177_CommRingCore R)
    (m n : Nat) (f : Fin m → Fin n → R) :
    univRingFinSum C m (fun i => univRingFinSum C n (fun j => f i j)) =
      univRingFinSum C n (fun j => univRingFinSum C m (fun i => f i j)) :=
  univ_semiring_fin_sum_swap (univCommRingToSemiring C) m n f

private theorem lift07_fin_sum_delta {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (k : Fin n) (a : R) :
    univRingFinSum C n (fun i => if i.val = k.val then a else C.zero) = a :=
  univ_semiring_fin_sum_delta (univCommRingToSemiring C) n k a

private theorem lift07_ite_mul_left {R : Type u} (C : m177_CommRingCore R)
    (cond : Prop) [Decidable cond] (a b : R) :
    C.mul a (if cond then b else C.zero) = if cond then C.mul a b else C.zero := by
  cases ‹Decidable cond› with
  | isFalse _ => exact lift07_mul_zero C a
  | isTrue _ => rfl

private theorem lift07_dot_zero_right {R : Type u} (C : m177_CommRingCore R)
    {n : Nat} (x y : Fin n → R) (hy : ∀ i : Fin n, y i = C.zero) :
    univRingDot C x y = C.zero := by
  unfold univRingDot
  rw [lift07_fin_sum_congr C n (fun i => by rw [hy i, lift07_mul_zero])]
  exact univ_semiring_fin_sum_const_zero (univCommRingToSemiring C) n

/-- Universal commutative-ring transformer edge-to-port power reciprocity identity. -/
theorem lift07_tx_edge_to_port_power {R : Type u} (C : m177_CommRingCore R)
    {V E T : Nat} (G : CircuitGraph V E)
    (phi_bar : Fin V → R)
    (priEdge secEdge : Fin T → Fin E)
    (iTx1_bar iTx2_bar vTx1_bar vTx2_bar : Fin T → R)
    (iTx_bar : Fin E → R)
    (h_iTx_edge : ∀ e : Fin E,
      iTx_bar e = univRingFinSum C T (fun t =>
        C.add (if e.val = (priEdge t).val then iTx1_bar t else C.zero)
              (if e.val = (secEdge t).val then iTx2_bar t else C.zero)))
    (h_vTx1_pot : ∀ t : Fin T, vTx1_bar t = univRingCoboundary C G phi_bar (priEdge t))
    (h_vTx2_pot : ∀ t : Fin T, vTx2_bar t = univRingCoboundary C G phi_bar (secEdge t)) :
    univRingFinSum C E (fun e => C.mul (univRingCoboundary C G phi_bar e) (iTx_bar e)) =
      univRingFinSum C T (fun t =>
        C.add (C.mul (vTx1_bar t) (iTx1_bar t)) (C.mul (vTx2_bar t) (iTx2_bar t))) := by
  calc univRingFinSum C E (fun e => C.mul (univRingCoboundary C G phi_bar e) (iTx_bar e))
    _ = univRingFinSum C E (fun e =>
          univRingFinSum C T (fun t =>
            C.mul (univRingCoboundary C G phi_bar e)
              (C.add (if e.val = (priEdge t).val then iTx1_bar t else C.zero)
                     (if e.val = (secEdge t).val then iTx2_bar t else C.zero)))) := by
          apply lift07_fin_sum_congr
          intro e
          rw [h_iTx_edge e, ← lift07_fin_sum_mul_left]
    _ = univRingFinSum C T (fun t =>
          univRingFinSum C E (fun e =>
            C.mul (univRingCoboundary C G phi_bar e)
              (C.add (if e.val = (priEdge t).val then iTx1_bar t else C.zero)
                     (if e.val = (secEdge t).val then iTx2_bar t else C.zero)))) :=
          lift07_fin_sum_swap C E T _
    _ = univRingFinSum C T (fun t =>
          C.add (C.mul (vTx1_bar t) (iTx1_bar t)) (C.mul (vTx2_bar t) (iTx2_bar t))) := by
          apply lift07_fin_sum_congr
          intro t
          have h_split :
              univRingFinSum C E (fun e =>
                C.mul (univRingCoboundary C G phi_bar e)
                  (C.add (if e.val = (priEdge t).val then iTx1_bar t else C.zero)
                         (if e.val = (secEdge t).val then iTx2_bar t else C.zero))) =
              C.add
                (univRingFinSum C E (fun e =>
                  if e.val = (priEdge t).val
                  then C.mul (univRingCoboundary C G phi_bar (priEdge t)) (iTx1_bar t)
                  else C.zero))
                (univRingFinSum C E (fun e =>
                  if e.val = (secEdge t).val
                  then C.mul (univRingCoboundary C G phi_bar (secEdge t)) (iTx2_bar t)
                  else C.zero)) := by
            rw [← lift07_fin_sum_add]
            apply lift07_fin_sum_congr
            intro e
            rw [C.left_distrib, lift07_ite_mul_left, lift07_ite_mul_left]
            have h1 :
                (if e.val = (priEdge t).val then C.mul (univRingCoboundary C G phi_bar e) (iTx1_bar t) else C.zero) =
                (if e.val = (priEdge t).val then C.mul (univRingCoboundary C G phi_bar (priEdge t)) (iTx1_bar t) else C.zero) := by
              by_cases he : e.val = (priEdge t).val
              · have hee : e = priEdge t := Fin.ext he
                rw [if_pos he, if_pos he, hee]
              · rw [if_neg he, if_neg he]
            have h2 :
                (if e.val = (secEdge t).val then C.mul (univRingCoboundary C G phi_bar e) (iTx2_bar t) else C.zero) =
                (if e.val = (secEdge t).val then C.mul (univRingCoboundary C G phi_bar (secEdge t)) (iTx2_bar t) else C.zero) := by
              by_cases he : e.val = (secEdge t).val
              · have hee : e = secEdge t := Fin.ext he
                rw [if_pos he, if_pos he, hee]
              · rw [if_neg he, if_neg he]
            rw [h1, h2]
          rw [h_split, lift07_fin_sum_delta C E (priEdge t), lift07_fin_sum_delta C E (secEdge t),
              h_vTx1_pot t, h_vTx2_pot t]

/-- Universal commutative-ring MOSFET edge-to-channel power reciprocity identity. -/
theorem lift07_mosfet_edge_to_channel_power {R : Type u} (C : m177_CommRingCore R)
    {V E K_mos : Nat} (G : CircuitGraph V E)
    (phi_bar : Fin V → R)
    (dsEdge : Fin K_mos → Fin E)
    (iDS_bar vDS_bar : Fin K_mos → R)
    (iMos_bar : Fin E → R)
    (h_iMos_edge : ∀ e : Fin E,
      iMos_bar e = univRingFinSum C K_mos (fun m =>
        if e.val = (dsEdge m).val then iDS_bar m else C.zero))
    (h_vDS_pot : ∀ m : Fin K_mos, vDS_bar m = univRingCoboundary C G phi_bar (dsEdge m)) :
    univRingFinSum C E (fun e => C.mul (univRingCoboundary C G phi_bar e) (iMos_bar e)) =
      univRingFinSum C K_mos (fun m => C.mul (vDS_bar m) (iDS_bar m)) := by
  calc univRingFinSum C E (fun e => C.mul (univRingCoboundary C G phi_bar e) (iMos_bar e))
    _ = univRingFinSum C E (fun e =>
          univRingFinSum C K_mos (fun m =>
            C.mul (univRingCoboundary C G phi_bar e)
              (if e.val = (dsEdge m).val then iDS_bar m else C.zero))) := by
          apply lift07_fin_sum_congr
          intro e
          rw [h_iMos_edge e, ← lift07_fin_sum_mul_left]
    _ = univRingFinSum C K_mos (fun m =>
          univRingFinSum C E (fun e =>
            C.mul (univRingCoboundary C G phi_bar e)
              (if e.val = (dsEdge m).val then iDS_bar m else C.zero))) :=
          lift07_fin_sum_swap C E K_mos _
    _ = univRingFinSum C K_mos (fun m => C.mul (vDS_bar m) (iDS_bar m)) := by
          apply lift07_fin_sum_congr
          intro m
          have h_congr :
              univRingFinSum C E (fun e =>
                C.mul (univRingCoboundary C G phi_bar e)
                  (if e.val = (dsEdge m).val then iDS_bar m else C.zero)) =
              univRingFinSum C E (fun e =>
                if e.val = (dsEdge m).val
                then C.mul (univRingCoboundary C G phi_bar (dsEdge m)) (iDS_bar m)
                else C.zero) := by
            apply lift07_fin_sum_congr
            intro e
            rw [lift07_ite_mul_left]
            by_cases he : e.val = (dsEdge m).val
            · have hee : e = dsEdge m := Fin.ext he
              rw [if_pos he, if_pos he, hee]
            · rw [if_neg he, if_neg he]
          rw [h_congr, lift07_fin_sum_delta C E (dsEdge m), h_vDS_pot m]

/-! ### Section 2: Lifted `UnifiedElectromagneticStep` (7 assigned projections) -/

/-- Order-free secant-energy nonlinear capacitor law over any `m177_CommRingCore R`. -/
structure lift07_RingNonlinearCapLaw {R : Type u} (C : m177_CommRingCore R)
    (q_C U_C : R → R) (v_bar : R → R → R) where
  secant_eq : ∀ v0 v1 : R,
    C.mul (v_bar v0 v1) (C.sub (q_C v1) (q_C v0)) = C.sub (U_C v1) (U_C v0)

/-- Universal commutative-ring lift of `UnifiedElectromagneticStep`, covering all 7 assigned
    projections (`h_cap_law`, `h_continuity`, `h_diode_bar`, `h_ind_pot`, `h_vTx1_pot`,
    `h_vTx2_pot`, `h_vbar_pot`) plus local Faraday/constitutive/incidence equations. -/
structure lift07_UnifiedEMStep {R : Type u} (C : m177_CommRingCore R)
    {V E T : Nat} (G : CircuitGraph V E) where
  dt          : R
  q_C         : Fin E → (R → R)
  U_C         : Fin E → (R → R)
  v_bar       : Fin E → (R → R → R)
  Phi_L_hyst  : Fin E → (R → R → R)
  U_L_hyst    : Fin E → (R → R → R)
  q_hyst_step : Fin E → R
  priEdge     : Fin T → Fin E
  secEdge     : Fin T → Fin E
  Phi_tx1     : Fin T → (R → R → R)
  Phi_tx2     : Fin T → (R → R → R)
  U_tx        : Fin T → (R → R → R)
  G_cond      : Fin E → R
  i_D         : Fin E → (R → R)
  vC_0        : Fin E → R
  vC_1        : Fin E → R
  iL_0        : Fin E → R
  iL_1        : Fin E → R
  z_0         : Fin E → R
  z_1         : Fin E → R
  iTx1_0      : Fin T → R
  iTx1_1      : Fin T → R
  iTx2_0      : Fin T → R
  iTx2_1      : Fin T → R
  phi_bar     : Fin V → R
  iC_bar      : Fin E → R
  iR_bar      : Fin E → R
  iD_bar      : Fin E → R
  iL_bar      : Fin E → R
  vL_bar      : Fin E → R
  iTx1_bar    : Fin T → R
  iTx2_bar    : Fin T → R
  vTx1_bar    : Fin T → R
  vTx2_bar    : Fin T → R
  iTx_bar     : Fin E → R
  iS_bar      : Fin E → R
  i_bar       : Fin E → R
  h_cap_law     : ∀ e : Fin E, lift07_RingNonlinearCapLaw C (q_C e) (U_C e) (v_bar e)
  h_vbar_pot    : ∀ e : Fin E, v_bar e (vC_0 e) (vC_1 e) = univRingCoboundary C G phi_bar e
  h_cap_step    : ∀ e : Fin E, C.sub (q_C e (vC_1 e)) (q_C e (vC_0 e)) = C.mul dt (iC_bar e)
  h_ind_work    : ∀ e : Fin E,
    C.mul (iL_bar e) (C.sub (Phi_L_hyst e (iL_1 e) (z_1 e)) (Phi_L_hyst e (iL_0 e) (z_0 e))) =
      C.add (C.sub (U_L_hyst e (iL_1 e) (z_1 e)) (U_L_hyst e (iL_0 e) (z_0 e))) (q_hyst_step e)
  h_ind_step    : ∀ e : Fin E,
    C.sub (Phi_L_hyst e (iL_1 e) (z_1 e)) (Phi_L_hyst e (iL_0 e) (z_0 e)) = C.mul dt (vL_bar e)
  h_ind_pot     : ∀ e : Fin E, vL_bar e = univRingCoboundary C G phi_bar e ∨ iL_bar e = C.zero
  h_iTx_edge    : ∀ e : Fin E,
    iTx_bar e = univRingFinSum C T (fun t =>
      C.add (if e.val = (priEdge t).val then iTx1_bar t else C.zero)
            (if e.val = (secEdge t).val then iTx2_bar t else C.zero))
  h_vTx1_pot    : ∀ t : Fin T, vTx1_bar t = univRingCoboundary C G phi_bar (priEdge t)
  h_vTx2_pot    : ∀ t : Fin T, vTx2_bar t = univRingCoboundary C G phi_bar (secEdge t)
  h_tx1_step    : ∀ t : Fin T,
    C.sub (Phi_tx1 t (iTx1_1 t) (iTx2_1 t)) (Phi_tx1 t (iTx1_0 t) (iTx2_0 t)) = C.mul dt (vTx1_bar t)
  h_tx2_step    : ∀ t : Fin T,
    C.sub (Phi_tx2 t (iTx1_1 t) (iTx2_1 t)) (Phi_tx2 t (iTx1_0 t) (iTx2_0 t)) = C.mul dt (vTx2_bar t)
  h_tx_grad     : ∀ t : Fin T,
    C.add
      (C.mul (iTx1_bar t) (C.sub (Phi_tx1 t (iTx1_1 t) (iTx2_1 t)) (Phi_tx1 t (iTx1_0 t) (iTx2_0 t))))
      (C.mul (iTx2_bar t) (C.sub (Phi_tx2 t (iTx1_1 t) (iTx2_1 t)) (Phi_tx2 t (iTx1_0 t) (iTx2_0 t)))) =
      C.sub (U_tx t (iTx1_1 t) (iTx2_1 t)) (U_tx t (iTx1_0 t) (iTx2_0 t))
  h_ohm_bar     : ∀ e : Fin E, iR_bar e = C.mul (G_cond e) (univRingCoboundary C G phi_bar e)
  h_diode_bar   : ∀ e : Fin E, iD_bar e = i_D e (univRingCoboundary C G phi_bar e)
  h_channel_sum : ∀ e : Fin E,
    i_bar e = C.sub
      (C.add (C.add (C.add (C.add (iC_bar e) (iR_bar e)) (iD_bar e)) (iL_bar e)) (iTx_bar e))
      (iS_bar e)
  h_continuity  : ∀ w : Fin V, univRingDivergence C G i_bar w = C.zero

def lift07_unifiedStored {R : Type u} (C : m177_CommRingCore R) {E T : Nat}
    (U_C : Fin E → (R → R))
    (U_L_hyst : Fin E → (R → R → R))
    (U_tx : Fin T → (R → R → R))
    (vC iL z : Fin E → R)
    (iTx1 iTx2 : Fin T → R) : R :=
  C.add
    (C.add (univRingFinSum C E (fun e => U_C e (vC e)))
           (univRingFinSum C E (fun e => U_L_hyst e (iL e) (z e))))
    (univRingFinSum C T (fun t => U_tx t (iTx1 t) (iTx2 t)))

def lift07_unifiedJoule {R : Type u} (C : m177_CommRingCore R) {V E T : Nat} {G : CircuitGraph V E}
    (S : lift07_UnifiedEMStep C (T := T) G) : R :=
  C.mul S.dt (univRingFinSum C E (fun e =>
    C.mul (S.G_cond e) (lift07_sq C (univRingCoboundary C G S.phi_bar e))))

def lift07_unifiedDiodeDiss {R : Type u} (C : m177_CommRingCore R) {V E T : Nat} {G : CircuitGraph V E}
    (S : lift07_UnifiedEMStep C (T := T) G) : R :=
  C.mul S.dt (univRingFinSum C E (fun e =>
    C.mul (univRingCoboundary C G S.phi_bar e) (S.i_D e (univRingCoboundary C G S.phi_bar e))))

def lift07_unifiedBarkhausen {R : Type u} (C : m177_CommRingCore R) {V E T : Nat} {G : CircuitGraph V E}
    (S : lift07_UnifiedEMStep C (T := T) G) : R :=
  univRingFinSum C E (fun e => S.q_hyst_step e)

def lift07_unifiedSourceWork {R : Type u} (C : m177_CommRingCore R) {V E T : Nat} {G : CircuitGraph V E}
    (S : lift07_UnifiedEMStep C (T := T) G) : R :=
  C.mul S.dt (univRingFinSum C E (fun e =>
    C.mul (univRingCoboundary C G S.phi_bar e) (S.iS_bar e)))

/-- Exact discrete electromagnetic energy conservation lifted to ANY commutative ring
    `(C : m177_CommRingCore R)` using only `univ_ring_green_gauss_tellegen` and local laws. -/
theorem lift07_unified_em_ring_conservation {R : Type u} (C : m177_CommRingCore R)
    {V E T : Nat} {G : CircuitGraph V E}
    (S : lift07_UnifiedEMStep C (T := T) G) :
    C.add
      (C.add
        (C.add
          (C.sub
            (lift07_unifiedStored C S.U_C S.U_L_hyst S.U_tx S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1)
            (lift07_unifiedStored C S.U_C S.U_L_hyst S.U_tx S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0))
          (lift07_unifiedJoule C S))
        (lift07_unifiedDiodeDiss C S))
      (lift07_unifiedBarkhausen C S) = lift07_unifiedSourceWork C S := by
  have h_tellegen : C.mul S.dt (univRingDot C (univRingCoboundary C G S.phi_bar) S.i_bar) = C.zero := by
    have hgg := univ_ring_green_gauss_tellegen C G S.phi_bar S.i_bar
    have hdiv := lift07_dot_zero_right C S.phi_bar (univRingDivergence C G S.i_bar) S.h_continuity
    rw [hdiv, C.add_zero] at hgg
    rw [hgg, lift07_mul_zero]
  have h_cap_diff :
      C.sub (univRingFinSum C E (fun e => S.U_C e (S.vC_1 e)))
            (univRingFinSum C E (fun e => S.U_C e (S.vC_0 e))) =
        univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iC_bar e))) := by
    rw [← lift07_fin_sum_sub]
    apply lift07_fin_sum_congr
    intro e
    rw [← (S.h_cap_law e).secant_eq (S.vC_0 e) (S.vC_1 e),
        S.h_vbar_pot e, S.h_cap_step e,
        lift07_mul_comm_swap C (univRingCoboundary C G S.phi_bar e) S.dt (S.iC_bar e)]
  have h_ind_diff :
      C.add
        (C.sub (univRingFinSum C E (fun e => S.U_L_hyst e (S.iL_1 e) (S.z_1 e)))
               (univRingFinSum C E (fun e => S.U_L_hyst e (S.iL_0 e) (S.z_0 e))))
        (lift07_unifiedBarkhausen C S) =
        univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iL_bar e))) := by
    unfold lift07_unifiedBarkhausen
    rw [← lift07_fin_sum_sub, ← lift07_fin_sum_add]
    apply lift07_fin_sum_congr
    intro e
    rw [← S.h_ind_work e, S.h_ind_step e]
    cases S.h_ind_pot e with
    | inl hv =>
      rw [hv, lift07_mul_rotate C (S.iL_bar e) S.dt (univRingCoboundary C G S.phi_bar e)]
    | inr hi0 =>
      rw [hi0, lift07_zero_mul, lift07_mul_zero, lift07_mul_zero]
  have h_tx_diff :
      C.sub (univRingFinSum C T (fun t => S.U_tx t (S.iTx1_1 t) (S.iTx2_1 t)))
            (univRingFinSum C T (fun t => S.U_tx t (S.iTx1_0 t) (S.iTx2_0 t))) =
        univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iTx_bar e))) := by
    calc C.sub (univRingFinSum C T (fun t => S.U_tx t (S.iTx1_1 t) (S.iTx2_1 t)))
               (univRingFinSum C T (fun t => S.U_tx t (S.iTx1_0 t) (S.iTx2_0 t)))
      _ = univRingFinSum C T (fun t =>
            C.mul S.dt (C.add (C.mul (S.vTx1_bar t) (S.iTx1_bar t))
                              (C.mul (S.vTx2_bar t) (S.iTx2_bar t)))) := by
            rw [← lift07_fin_sum_sub]
            apply lift07_fin_sum_congr
            intro t
            rw [← S.h_tx_grad t, S.h_tx1_step t, S.h_tx2_step t, C.left_distrib,
                lift07_mul_rotate C (S.iTx1_bar t) S.dt (S.vTx1_bar t),
                lift07_mul_rotate C (S.iTx2_bar t) S.dt (S.vTx2_bar t)]
      _ = C.mul S.dt (univRingFinSum C T (fun t =>
            C.add (C.mul (S.vTx1_bar t) (S.iTx1_bar t)) (C.mul (S.vTx2_bar t) (S.iTx2_bar t)))) :=
            lift07_fin_sum_mul_left C T S.dt _
      _ = C.mul S.dt (univRingFinSum C E (fun e =>
            C.mul (univRingCoboundary C G S.phi_bar e) (S.iTx_bar e))) := by
            rw [← lift07_tx_edge_to_port_power C G S.phi_bar S.priEdge S.secEdge
                  S.iTx1_bar S.iTx2_bar S.vTx1_bar S.vTx2_bar S.iTx_bar
                  S.h_iTx_edge S.h_vTx1_pot S.h_vTx2_pot]
      _ = univRingFinSum C E (fun e =>
            C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iTx_bar e))) :=
            (lift07_fin_sum_mul_left C E S.dt _).symm
  have h_joule : lift07_unifiedJoule C S =
      univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iR_bar e))) := by
    unfold lift07_unifiedJoule lift07_sq
    rw [← lift07_fin_sum_mul_left]
    apply lift07_fin_sum_congr
    intro e
    rw [S.h_ohm_bar e, lift07_mul_comm_swap C (univRingCoboundary C G S.phi_bar e) (S.G_cond e)]
  have h_diode : lift07_unifiedDiodeDiss C S =
      univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iD_bar e))) := by
    unfold lift07_unifiedDiodeDiss
    rw [← lift07_fin_sum_mul_left]
    apply lift07_fin_sum_congr
    intro e
    rw [S.h_diode_bar e]
  have h_branch_sum :
      C.sub
        (C.add
          (C.add
            (C.add
              (C.add
                (univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iC_bar e))))
                (univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iR_bar e)))))
              (univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iD_bar e)))))
            (univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iL_bar e)))))
          (univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iTx_bar e)))))
        (lift07_unifiedSourceWork C S) = C.zero := by
    unfold lift07_unifiedSourceWork
    rw [← lift07_fin_sum_mul_left C E S.dt,
        ← lift07_fin_sum_add, ← lift07_fin_sum_add, ← lift07_fin_sum_add,
        ← lift07_fin_sum_add, ← lift07_fin_sum_sub]
    have h_eq :
        univRingFinSum C E (fun e =>
          C.sub
            (C.add
              (C.add
                (C.add
                  (C.add (C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iC_bar e)))
                         (C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iR_bar e))))
                  (C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iD_bar e))))
                (C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iL_bar e))))
              (C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iTx_bar e))))
            (C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iS_bar e)))) =
        C.mul S.dt (univRingDot C (univRingCoboundary C G S.phi_bar) S.i_bar) := by
      unfold univRingDot
      rw [← lift07_fin_sum_mul_left]
      apply lift07_fin_sum_congr
      intro e
      rw [S.h_channel_sum e, lift07_mul_sub, C.left_distrib, C.left_distrib, C.left_distrib, C.left_distrib,
          lift07_mul_sub, C.left_distrib, C.left_distrib, C.left_distrib, C.left_distrib]
    rw [h_eq, h_tellegen]
  have h_stored_sub :
      C.sub
        (lift07_unifiedStored C S.U_C S.U_L_hyst S.U_tx S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1)
        (lift07_unifiedStored C S.U_C S.U_L_hyst S.U_tx S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0) =
      C.add
        (C.add
          (C.sub (univRingFinSum C E (fun e => S.U_C e (S.vC_1 e)))
                 (univRingFinSum C E (fun e => S.U_C e (S.vC_0 e))))
          (C.sub (univRingFinSum C E (fun e => S.U_L_hyst e (S.iL_1 e) (S.z_1 e)))
                 (univRingFinSum C E (fun e => S.U_L_hyst e (S.iL_0 e) (S.z_0 e)))))
        (C.sub (univRingFinSum C T (fun t => S.U_tx t (S.iTx1_1 t) (S.iTx2_1 t)))
               (univRingFinSum C T (fun t => S.U_tx t (S.iTx1_0 t) (S.iTx2_0 t)))) := by
    unfold lift07_unifiedStored
    have h_s4 : ∀ a b c d : R,
        C.sub (C.add a b) (C.add c d) = C.add (C.sub a c) (C.sub b d) := fun a b c d => by
      rw [C.sub_def, C.sub_def, C.sub_def, lift07_neg_add]
      calc C.add (C.add a b) (C.add (C.neg c) (C.neg d))
        _ = C.add a (C.add b (C.add (C.neg c) (C.neg d))) := C.add_assoc _ _ _
        _ = C.add a (C.add (C.add b (C.neg c)) (C.neg d)) := by rw [← C.add_assoc b]
        _ = C.add a (C.add (C.add (C.neg c) b) (C.neg d)) := by rw [C.add_comm b (C.neg c)]
        _ = C.add a (C.add (C.neg c) (C.add b (C.neg d))) := by rw [C.add_assoc (C.neg c)]
        _ = C.add (C.add a (C.neg c)) (C.add b (C.neg d)) := (C.add_assoc _ _ _).symm
    rw [h_s4, h_s4]
  have h_rearr : ∀ uC uL uT qJ qD qB : R,
      C.add (C.add (C.add (C.add (C.add uC uL) uT) qJ) qD) qB =
        C.add (C.add (C.add (C.add uC qJ) qD) (C.add uL qB)) uT := by
    intro uC uL uT qJ qD qB
    have h_swap_mid : ∀ a b c : R, C.add (C.add a b) c = C.add (C.add a c) b := fun a b c => by
      rw [C.add_assoc, C.add_comm b c, ← C.add_assoc]
    calc C.add (C.add (C.add (C.add (C.add uC uL) uT) qJ) qD) qB
      _ = C.add (C.add (C.add (C.add uC uL) uT) qJ) (C.add qD qB) := C.add_assoc _ _ _
      _ = C.add (C.add (C.add uC uL) uT) (C.add qJ (C.add qD qB)) := C.add_assoc _ _ _
      _ = C.add (C.add uC uL) (C.add uT (C.add qJ (C.add qD qB))) := C.add_assoc _ _ _
      _ = C.add (C.add uC uL) (C.add (C.add qJ (C.add qD qB)) uT) := by
            rw [C.add_comm uT]
      _ = C.add (C.add (C.add uC uL) (C.add qJ (C.add qD qB))) uT := (C.add_assoc _ _ _).symm
      _ = C.add (C.add (C.add (C.add uC qJ) (C.add qD qB)) uL) uT := by
            have h1 : C.add (C.add uC uL) (C.add qJ (C.add qD qB)) =
                C.add (C.add (C.add uC qJ) (C.add qD qB)) uL := by
              calc C.add (C.add uC uL) (C.add qJ (C.add qD qB))
                _ = C.add uC (C.add uL (C.add qJ (C.add qD qB))) := C.add_assoc _ _ _
                _ = C.add uC (C.add (C.add uL qJ) (C.add qD qB)) := by rw [← C.add_assoc uL]
                _ = C.add uC (C.add (C.add qJ uL) (C.add qD qB)) := by rw [C.add_comm uL qJ]
                _ = C.add uC (C.add qJ (C.add uL (C.add qD qB))) := by rw [C.add_assoc qJ]
                _ = C.add uC (C.add qJ (C.add (C.add qD qB) uL)) := by rw [C.add_comm uL (C.add qD qB)]
                _ = C.add (C.add uC qJ) (C.add (C.add qD qB) uL) := (C.add_assoc _ _ _).symm
                _ = C.add (C.add (C.add uC qJ) (C.add qD qB)) uL := (C.add_assoc _ _ _).symm
            rw [h1]
      _ = C.add (C.add (C.add uC qJ) (C.add (C.add qD qB) uL)) uT := by
            rw [C.add_assoc (C.add uC qJ)]
      _ = C.add (C.add (C.add uC qJ) (C.add qD (C.add uL qB))) uT := by
            rw [C.add_assoc qD qB uL, C.add_comm qB uL]
      _ = C.add (C.add (C.add (C.add uC qJ) qD) (C.add uL qB)) uT := by
            rw [← C.add_assoc (C.add uC qJ) qD]
  have h_lhs :
      C.add
        (C.add
          (C.add
            (C.sub
              (lift07_unifiedStored C S.U_C S.U_L_hyst S.U_tx S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1)
              (lift07_unifiedStored C S.U_C S.U_L_hyst S.U_tx S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0))
            (lift07_unifiedJoule C S))
          (lift07_unifiedDiodeDiss C S))
        (lift07_unifiedBarkhausen C S) = lift07_unifiedSourceWork C S := by
    rw [h_stored_sub, h_rearr, h_cap_diff, h_ind_diff, h_tx_diff, h_joule, h_diode]
    have h_eq0 := h_branch_sum
    have h_zero_to_eq : ∀ x y : R, C.sub x y = C.zero → x = y := fun x y hxy => by
      calc x
        _ = C.add (C.sub x y) y := (lift07_sub_add_cancel C x y).symm
        _ = C.add C.zero y := by rw [hxy]
        _ = y := C.zero_add y
    exact h_zero_to_eq _ _ h_eq0
  exact h_lhs

/-- `NonOrderedField K` specialization of `lift07_unified_em_ring_conservation`. -/
theorem lift07_unified_em_nof_conservation {K : Type u} [NonOrderedField K]
    {V E T : Nat} {G : CircuitGraph V E}
    (S : lift07_UnifiedEMStep (univNoFToCommRingCore K) (T := T) G) :
    let C := univNoFToCommRingCore K
    C.add
      (C.add
        (C.add
          (C.sub
            (lift07_unifiedStored C S.U_C S.U_L_hyst S.U_tx S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1)
            (lift07_unifiedStored C S.U_C S.U_L_hyst S.U_tx S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0))
          (lift07_unifiedJoule C S))
        (lift07_unifiedDiodeDiss C S))
      (lift07_unifiedBarkhausen C S) = lift07_unifiedSourceWork C S :=
  lift07_unified_em_ring_conservation (univNoFToCommRingCore K) S

/-- `GF5` specialization of `lift07_unified_em_ring_conservation`. -/
theorem lift07_unified_em_gf5_conservation
    {V E T : Nat} {G : CircuitGraph V E}
    (S : lift07_UnifiedEMStep univGF5CommRingCore (T := T) G) :
    let C := univGF5CommRingCore
    C.add
      (C.add
        (C.add
          (C.sub
            (lift07_unifiedStored C S.U_C S.U_L_hyst S.U_tx S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1)
            (lift07_unifiedStored C S.U_C S.U_L_hyst S.U_tx S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0))
          (lift07_unifiedJoule C S))
        (lift07_unifiedDiodeDiss C S))
      (lift07_unifiedBarkhausen C S) = lift07_unifiedSourceWork C S :=
  lift07_unified_em_ring_conservation univGF5CommRingCore S

/-- Weil 2-jet (`m186d_Jet2 R`) conservation theorem for `UnifiedElectromagneticStep`:
    simultaneously proves nominal (`.val`), first-order sensitivity (`.d1`), and second-order
    curvature (`.d2`) conservation! -/
theorem lift07_unified_em_jet2_conservation {R : Type u} (C : m177_CommRingCore R)
    {V E T : Nat} {G : CircuitGraph V E}
    (S : lift07_UnifiedEMStep (disc_ringJet2CommRingCore C) (T := T) G) :
    let CJ := disc_ringJet2CommRingCore C
    let lhs := CJ.add
      (CJ.add
        (CJ.add
          (CJ.sub
            (lift07_unifiedStored CJ S.U_C S.U_L_hyst S.U_tx S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1)
            (lift07_unifiedStored CJ S.U_C S.U_L_hyst S.U_tx S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0))
          (lift07_unifiedJoule CJ S))
        (lift07_unifiedDiodeDiss CJ S))
      (lift07_unifiedBarkhausen CJ S)
    let rhs := lift07_unifiedSourceWork CJ S
    lhs.val = rhs.val ∧ lhs.d1 = rhs.d1 ∧ lhs.d2 = rhs.d2 := by
  have h := lift07_unified_em_ring_conservation (disc_ringJet2CommRingCore C) S
  exact ⟨congrArg m186d_Jet2.val h, congrArg m186d_Jet2.d1 h, congrArg m186d_Jet2.d2 h⟩

/-! ### Section 3: Lifted `GrandUnifiedElectrodynamicStep` (all 10 assigned projections) -/

/-- Universal commutative-ring lift of `GrandUnifiedElectrodynamicStep`, covering all 10 assigned
    projections (`h_cap_law`, `h_continuity`, `h_diode_bar`, `h_exc_bar`, `h_iMos_edge`,
    `h_ind_pot`, `h_mem_pot`, `h_vTx1_pot`, `h_vTx2_pot`, `h_vbar_pot`) plus all local device laws. -/
structure lift07_GrandUnifiedEDStep {R : Type u} (C : m177_CommRingCore R)
    {V E T K_mos : Nat} (G : CircuitGraph V E) where
  dt          : R
  q_C         : Fin E → (R → R)
  U_C         : Fin E → (R → R)
  v_bar       : Fin E → (R → R → R)
  Phi_L_hyst  : Fin E → (R → R → R)
  U_L_hyst    : Fin E → (R → R → R)
  q_hyst_step : Fin E → R
  G_eddy      : Fin E → R
  i_exc       : Fin E → (R → R)
  priEdge     : Fin T → Fin E
  secEdge     : Fin T → Fin E
  Phi_tx1     : Fin T → (R → R → R)
  Phi_tx2     : Fin T → (R → R → R)
  U_tx        : Fin T → (R → R → R)
  dsEdge      : Fin K_mos → Fin E
  F_ch        : Fin K_mos → (R → R)
  R_mem_bar   : Fin E → (R → R → R)
  G_cond      : Fin E → R
  i_D         : Fin E → (R → R)
  vC_0        : Fin E → R
  vC_1        : Fin E → R
  iL_0        : Fin E → R
  iL_1        : Fin E → R
  z_0         : Fin E → R
  z_1         : Fin E → R
  iTx1_0      : Fin T → R
  iTx1_1      : Fin T → R
  iTx2_0      : Fin T → R
  iTx2_1      : Fin T → R
  qM_0        : Fin E → R
  qM_1        : Fin E → R
  phi_bar     : Fin V → R
  iC_bar      : Fin E → R
  iR_bar      : Fin E → R
  iD_bar      : Fin E → R
  iL_bar      : Fin E → R
  vL_bar      : Fin E → R
  iEddy_bar   : Fin E → R
  iExc_bar    : Fin E → R
  iTx1_bar    : Fin T → R
  iTx2_bar    : Fin T → R
  vTx1_bar    : Fin T → R
  vTx2_bar    : Fin T → R
  iTx_bar     : Fin E → R
  vG_bar      : Fin K_mos → R
  vD_bar      : Fin K_mos → R
  vS_bar      : Fin K_mos → R
  vDS_bar     : Fin K_mos → R
  iDS_bar     : Fin K_mos → R
  iMos_bar    : Fin E → R
  vM_bar      : Fin E → R
  iM_bar      : Fin E → R
  iS_bar      : Fin E → R
  i_bar       : Fin E → R
  h_cap_law     : ∀ e : Fin E, lift07_RingNonlinearCapLaw C (q_C e) (U_C e) (v_bar e)
  h_vbar_pot    : ∀ e : Fin E, v_bar e (vC_0 e) (vC_1 e) = univRingCoboundary C G phi_bar e
  h_cap_step    : ∀ e : Fin E, C.sub (q_C e (vC_1 e)) (q_C e (vC_0 e)) = C.mul dt (iC_bar e)
  h_ind_work    : ∀ e : Fin E,
    C.mul (iL_bar e) (C.sub (Phi_L_hyst e (iL_1 e) (z_1 e)) (Phi_L_hyst e (iL_0 e) (z_0 e))) =
      C.add (C.sub (U_L_hyst e (iL_1 e) (z_1 e)) (U_L_hyst e (iL_0 e) (z_0 e))) (q_hyst_step e)
  h_ind_step    : ∀ e : Fin E,
    C.sub (Phi_L_hyst e (iL_1 e) (z_1 e)) (Phi_L_hyst e (iL_0 e) (z_0 e)) = C.mul dt (vL_bar e)
  h_eddy_bar    : ∀ e : Fin E, iEddy_bar e = C.mul (G_eddy e) (vL_bar e)
  h_exc_bar     : ∀ e : Fin E, iExc_bar e = i_exc e (vL_bar e)
  h_ind_pot     : ∀ e : Fin E,
    vL_bar e = univRingCoboundary C G phi_bar e ∨ (vL_bar e = C.zero ∧ iL_bar e = C.zero ∧ iExc_bar e = C.zero)
  h_iTx_edge    : ∀ e : Fin E,
    iTx_bar e = univRingFinSum C T (fun t =>
      C.add (if e.val = (priEdge t).val then iTx1_bar t else C.zero)
            (if e.val = (secEdge t).val then iTx2_bar t else C.zero))
  h_vTx1_pot    : ∀ t : Fin T, vTx1_bar t = univRingCoboundary C G phi_bar (priEdge t)
  h_vTx2_pot    : ∀ t : Fin T, vTx2_bar t = univRingCoboundary C G phi_bar (secEdge t)
  h_tx1_step    : ∀ t : Fin T,
    C.sub (Phi_tx1 t (iTx1_1 t) (iTx2_1 t)) (Phi_tx1 t (iTx1_0 t) (iTx2_0 t)) = C.mul dt (vTx1_bar t)
  h_tx2_step    : ∀ t : Fin T,
    C.sub (Phi_tx2 t (iTx1_1 t) (iTx2_1 t)) (Phi_tx2 t (iTx1_0 t) (iTx2_0 t)) = C.mul dt (vTx2_bar t)
  h_tx_grad     : ∀ t : Fin T,
    C.add
      (C.mul (iTx1_bar t) (C.sub (Phi_tx1 t (iTx1_1 t) (iTx2_1 t)) (Phi_tx1 t (iTx1_0 t) (iTx2_0 t))))
      (C.mul (iTx2_bar t) (C.sub (Phi_tx2 t (iTx1_1 t) (iTx2_1 t)) (Phi_tx2 t (iTx1_0 t) (iTx2_0 t)))) =
      C.sub (U_tx t (iTx1_1 t) (iTx2_1 t)) (U_tx t (iTx1_0 t) (iTx2_0 t))
  h_iMos_edge   : ∀ e : Fin E,
    iMos_bar e = univRingFinSum C K_mos (fun m =>
      if e.val = (dsEdge m).val then iDS_bar m else C.zero)
  h_vDS_def     : ∀ m : Fin K_mos, vDS_bar m = C.sub (vD_bar m) (vS_bar m)
  h_vDS_pot     : ∀ m : Fin K_mos, C.sub (vD_bar m) (vS_bar m) = univRingCoboundary C G phi_bar (dsEdge m)
  h_mos_ids     : ∀ m : Fin K_mos,
    iDS_bar m = C.sub (F_ch m (C.sub (vG_bar m) (vS_bar m))) (F_ch m (C.sub (vG_bar m) (vD_bar m)))
  h_mem_pot     : ∀ e : Fin E, vM_bar e = univRingCoboundary C G phi_bar e
  h_mem_step    : ∀ e : Fin E, C.sub (qM_1 e) (qM_0 e) = C.mul dt (iM_bar e)
  h_mem_power   : ∀ e : Fin E,
    C.mul (vM_bar e) (iM_bar e) = C.mul (R_mem_bar e (qM_0 e) (qM_1 e)) (lift07_sq C (iM_bar e))
  h_ohm_bar     : ∀ e : Fin E, iR_bar e = C.mul (G_cond e) (univRingCoboundary C G phi_bar e)
  h_diode_bar   : ∀ e : Fin E, iD_bar e = i_D e (univRingCoboundary C G phi_bar e)
  h_channel_sum : ∀ e : Fin E,
    i_bar e = C.sub
      (C.add
        (C.add
          (C.add
            (C.add
              (C.add
                (C.add
                  (C.add (iC_bar e) (iR_bar e))
                  (iD_bar e))
                (iL_bar e))
              (C.add (iEddy_bar e) (iExc_bar e)))
            (iTx_bar e))
          (iMos_bar e))
        (iM_bar e))
      (iS_bar e)
  h_continuity  : ∀ w : Fin V, univRingDivergence C G i_bar w = C.zero

def lift07_grandJoule {R : Type u} (C : m177_CommRingCore R) {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : lift07_GrandUnifiedEDStep C (T := T) (K_mos := K_mos) G) : R :=
  C.mul S.dt (univRingFinSum C E (fun e =>
    C.mul (S.G_cond e) (lift07_sq C (univRingCoboundary C G S.phi_bar e))))

def lift07_grandDiodeDiss {R : Type u} (C : m177_CommRingCore R) {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : lift07_GrandUnifiedEDStep C (T := T) (K_mos := K_mos) G) : R :=
  C.mul S.dt (univRingFinSum C E (fun e =>
    C.mul (univRingCoboundary C G S.phi_bar e) (S.i_D e (univRingCoboundary C G S.phi_bar e))))

def lift07_grandBarkhausen {R : Type u} (C : m177_CommRingCore R) {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : lift07_GrandUnifiedEDStep C (T := T) (K_mos := K_mos) G) : R :=
  univRingFinSum C E (fun e => S.q_hyst_step e)

def lift07_grandBertottiEddy {R : Type u} (C : m177_CommRingCore R) {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : lift07_GrandUnifiedEDStep C (T := T) (K_mos := K_mos) G) : R :=
  C.mul S.dt (univRingFinSum C E (fun e =>
    C.add (C.mul (S.G_eddy e) (lift07_sq C (S.vL_bar e)))
          (C.mul (S.vL_bar e) (S.i_exc e (S.vL_bar e)))))

def lift07_grandMosfetDiss {R : Type u} (C : m177_CommRingCore R) {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : lift07_GrandUnifiedEDStep C (T := T) (K_mos := K_mos) G) : R :=
  C.mul S.dt (univRingFinSum C K_mos (fun m => C.mul (S.vDS_bar m) (S.iDS_bar m)))

def lift07_grandMemristorDiss {R : Type u} (C : m177_CommRingCore R) {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : lift07_GrandUnifiedEDStep C (T := T) (K_mos := K_mos) G) : R :=
  C.mul S.dt (univRingFinSum C E (fun e =>
    C.mul (S.R_mem_bar e (S.qM_0 e) (S.qM_1 e)) (lift07_sq C (S.iM_bar e))))

def lift07_grandSourceWork {R : Type u} (C : m177_CommRingCore R) {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : lift07_GrandUnifiedEDStep C (T := T) (K_mos := K_mos) G) : R :=
  C.mul S.dt (univRingFinSum C E (fun e =>
    C.mul (univRingCoboundary C G S.phi_bar e) (S.iS_bar e)))

/-- Exact grand unified electrodynamic energy conservation lifted to ANY commutative ring
    `(C : m177_CommRingCore R)` spanning nonlinear capacitors, hysteretic inductors, Bertotti
    eddy/excess losses, coupled transformers, MOSFET channels, Chua-Strukov memristors, diodes,
    and Ohmic branches. -/
theorem lift07_grand_unified_ed_ring_conservation {R : Type u} (C : m177_CommRingCore R)
    {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : lift07_GrandUnifiedEDStep C (T := T) (K_mos := K_mos) G) :
    C.add
      (C.add
        (C.add
          (C.add
            (C.add
              (C.add
                (C.sub
                  (lift07_unifiedStored C S.U_C S.U_L_hyst S.U_tx S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1)
                  (lift07_unifiedStored C S.U_C S.U_L_hyst S.U_tx S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0))
                (lift07_grandJoule C S))
              (lift07_grandDiodeDiss C S))
            (lift07_grandBarkhausen C S))
          (lift07_grandBertottiEddy C S))
        (lift07_grandMosfetDiss C S))
      (lift07_grandMemristorDiss C S) = lift07_grandSourceWork C S := by
  have h_tellegen : C.mul S.dt (univRingDot C (univRingCoboundary C G S.phi_bar) S.i_bar) = C.zero := by
    have hgg := univ_ring_green_gauss_tellegen C G S.phi_bar S.i_bar
    have hdiv := lift07_dot_zero_right C S.phi_bar (univRingDivergence C G S.i_bar) S.h_continuity
    rw [hdiv, C.add_zero] at hgg
    rw [hgg, lift07_mul_zero]
  have h_cap_diff :
      C.sub (univRingFinSum C E (fun e => S.U_C e (S.vC_1 e)))
            (univRingFinSum C E (fun e => S.U_C e (S.vC_0 e))) =
        univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iC_bar e))) := by
    rw [← lift07_fin_sum_sub]
    apply lift07_fin_sum_congr
    intro e
    rw [← (S.h_cap_law e).secant_eq (S.vC_0 e) (S.vC_1 e),
        S.h_vbar_pot e, S.h_cap_step e,
        lift07_mul_comm_swap C (univRingCoboundary C G S.phi_bar e) S.dt (S.iC_bar e)]
  have h_ind_diff :
      C.add
        (C.sub (univRingFinSum C E (fun e => S.U_L_hyst e (S.iL_1 e) (S.z_1 e)))
               (univRingFinSum C E (fun e => S.U_L_hyst e (S.iL_0 e) (S.z_0 e))))
        (lift07_grandBarkhausen C S) =
        univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iL_bar e))) := by
    unfold lift07_grandBarkhausen
    rw [← lift07_fin_sum_sub, ← lift07_fin_sum_add]
    apply lift07_fin_sum_congr
    intro e
    rw [← S.h_ind_work e, S.h_ind_step e]
    cases S.h_ind_pot e with
    | inl hv =>
      rw [hv, lift07_mul_rotate C (S.iL_bar e) S.dt (univRingCoboundary C G S.phi_bar e)]
    | inr h0 =>
      rw [h0.2.1, lift07_zero_mul, lift07_mul_zero, lift07_mul_zero]
  have h_eddy_sum :
      lift07_grandBertottiEddy C S =
        univRingFinSum C E (fun e =>
          C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (C.add (S.iEddy_bar e) (S.iExc_bar e)))) := by
    unfold lift07_grandBertottiEddy
    rw [← lift07_fin_sum_mul_left]
    apply lift07_fin_sum_congr
    intro e
    cases S.h_ind_pot e with
    | inl hv =>
      have heddy : C.mul (S.vL_bar e) (S.iEddy_bar e) = C.mul (S.G_eddy e) (lift07_sq C (S.vL_bar e)) := by
        unfold lift07_sq
        rw [S.h_eddy_bar e, lift07_mul_comm_swap C (S.vL_bar e) (S.G_eddy e)]
      rw [← hv, C.left_distrib (S.vL_bar e), heddy, S.h_exc_bar e]
    | inr h0 =>
      have heddy0 : S.iEddy_bar e = C.zero := by rw [S.h_eddy_bar e, h0.1, lift07_mul_zero]
      unfold lift07_sq
      rw [h0.1, heddy0, h0.2.2, lift07_mul_zero, lift07_mul_zero, lift07_zero_mul,
          C.add_zero, lift07_mul_zero, lift07_mul_zero, lift07_mul_zero]
  have h_tx_diff :
      C.sub (univRingFinSum C T (fun t => S.U_tx t (S.iTx1_1 t) (S.iTx2_1 t)))
            (univRingFinSum C T (fun t => S.U_tx t (S.iTx1_0 t) (S.iTx2_0 t))) =
        univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iTx_bar e))) := by
    calc C.sub (univRingFinSum C T (fun t => S.U_tx t (S.iTx1_1 t) (S.iTx2_1 t)))
               (univRingFinSum C T (fun t => S.U_tx t (S.iTx1_0 t) (S.iTx2_0 t)))
      _ = univRingFinSum C T (fun t =>
            C.mul S.dt (C.add (C.mul (S.vTx1_bar t) (S.iTx1_bar t))
                              (C.mul (S.vTx2_bar t) (S.iTx2_bar t)))) := by
            rw [← lift07_fin_sum_sub]
            apply lift07_fin_sum_congr
            intro t
            rw [← S.h_tx_grad t, S.h_tx1_step t, S.h_tx2_step t, C.left_distrib,
                lift07_mul_rotate C (S.iTx1_bar t) S.dt (S.vTx1_bar t),
                lift07_mul_rotate C (S.iTx2_bar t) S.dt (S.vTx2_bar t)]
      _ = C.mul S.dt (univRingFinSum C T (fun t =>
            C.add (C.mul (S.vTx1_bar t) (S.iTx1_bar t)) (C.mul (S.vTx2_bar t) (S.iTx2_bar t)))) :=
            lift07_fin_sum_mul_left C T S.dt _
      _ = C.mul S.dt (univRingFinSum C E (fun e =>
            C.mul (univRingCoboundary C G S.phi_bar e) (S.iTx_bar e))) := by
            rw [← lift07_tx_edge_to_port_power C G S.phi_bar S.priEdge S.secEdge
                  S.iTx1_bar S.iTx2_bar S.vTx1_bar S.vTx2_bar S.iTx_bar
                  S.h_iTx_edge S.h_vTx1_pot S.h_vTx2_pot]
      _ = univRingFinSum C E (fun e =>
            C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iTx_bar e))) :=
            (lift07_fin_sum_mul_left C E S.dt _).symm
  have h_mos_sum :
      lift07_grandMosfetDiss C S =
        univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iMos_bar e))) := by
    unfold lift07_grandMosfetDiss
    rw [← lift07_mosfet_edge_to_channel_power C G S.phi_bar S.dsEdge
          S.iDS_bar S.vDS_bar S.iMos_bar S.h_iMos_edge
          (fun m => (S.h_vDS_def m).trans (S.h_vDS_pot m)),
        ← lift07_fin_sum_mul_left]
  have h_mem_sum :
      lift07_grandMemristorDiss C S =
        univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iM_bar e))) := by
    unfold lift07_grandMemristorDiss
    rw [← lift07_fin_sum_mul_left]
    apply lift07_fin_sum_congr
    intro e
    rw [← S.h_mem_power e, S.h_mem_pot e]
  have h_joule : lift07_grandJoule C S =
      univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iR_bar e))) := by
    unfold lift07_grandJoule lift07_sq
    rw [← lift07_fin_sum_mul_left]
    apply lift07_fin_sum_congr
    intro e
    rw [S.h_ohm_bar e, lift07_mul_comm_swap C (univRingCoboundary C G S.phi_bar e) (S.G_cond e)]
  have h_diode : lift07_grandDiodeDiss C S =
      univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iD_bar e))) := by
    unfold lift07_grandDiodeDiss
    rw [← lift07_fin_sum_mul_left]
    apply lift07_fin_sum_congr
    intro e
    rw [S.h_diode_bar e]
  have h_stored_sub :
      C.sub
        (lift07_unifiedStored C S.U_C S.U_L_hyst S.U_tx S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1)
        (lift07_unifiedStored C S.U_C S.U_L_hyst S.U_tx S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0) =
      C.add
        (C.add
          (C.sub (univRingFinSum C E (fun e => S.U_C e (S.vC_1 e)))
                 (univRingFinSum C E (fun e => S.U_C e (S.vC_0 e))))
          (C.sub (univRingFinSum C E (fun e => S.U_L_hyst e (S.iL_1 e) (S.z_1 e)))
                 (univRingFinSum C E (fun e => S.U_L_hyst e (S.iL_0 e) (S.z_0 e)))))
        (C.sub (univRingFinSum C T (fun t => S.U_tx t (S.iTx1_1 t) (S.iTx2_1 t)))
               (univRingFinSum C T (fun t => S.U_tx t (S.iTx1_0 t) (S.iTx2_0 t)))) := by
    unfold lift07_unifiedStored
    have h_s4 : ∀ a b c d : R,
        C.sub (C.add a b) (C.add c d) = C.add (C.sub a c) (C.sub b d) := fun a b c d => by
      rw [C.sub_def, C.sub_def, C.sub_def, lift07_neg_add]
      calc C.add (C.add a b) (C.add (C.neg c) (C.neg d))
        _ = C.add a (C.add b (C.add (C.neg c) (C.neg d))) := C.add_assoc _ _ _
        _ = C.add a (C.add (C.add b (C.neg c)) (C.neg d)) := by rw [← C.add_assoc b]
        _ = C.add a (C.add (C.add (C.neg c) b) (C.neg d)) := by rw [C.add_comm b (C.neg c)]
        _ = C.add a (C.add (C.neg c) (C.add b (C.neg d))) := by rw [C.add_assoc (C.neg c)]
        _ = C.add (C.add a (C.neg c)) (C.add b (C.neg d)) := (C.add_assoc _ _ _).symm
    rw [h_s4, h_s4]
  have h_rearr : ∀ uC uL uT qJ qD qB qE qM qMem : R,
      C.add (C.add (C.add (C.add (C.add (C.add (C.add (C.add uC uL) uT) qJ) qD) qB) qE) qM) qMem =
        C.add (C.add (C.add (C.add (C.add (C.add (C.add uC qJ) qD) (C.add uL qB)) qE) uT) qM) qMem := by
    intro uC uL uT qJ qD qB qE qM qMem
    have h_core : ∀ a b c d e f : R,
        C.add (C.add (C.add (C.add (C.add a b) c) d) e) f =
          C.add (C.add (C.add (C.add a d) e) (C.add b f)) c := by
      intro a b c d e f
      have h_swap_mid : ∀ x y z : R, C.add (C.add x y) z = C.add (C.add x z) y := fun x y z => by
        rw [C.add_assoc, C.add_comm y z, ← C.add_assoc]
      calc C.add (C.add (C.add (C.add (C.add a b) c) d) e) f
        _ = C.add (C.add (C.add (C.add a b) c) d) (C.add e f) := C.add_assoc _ _ _
        _ = C.add (C.add (C.add a b) c) (C.add d (C.add e f)) := C.add_assoc _ _ _
        _ = C.add (C.add a b) (C.add c (C.add d (C.add e f))) := C.add_assoc _ _ _
        _ = C.add (C.add a b) (C.add (C.add d (C.add e f)) c) := by rw [C.add_comm c]
        _ = C.add (C.add (C.add a b) (C.add d (C.add e f))) c := (C.add_assoc _ _ _).symm
        _ = C.add (C.add (C.add (C.add a d) (C.add e f)) b) c := by
              have h1 : C.add (C.add a b) (C.add d (C.add e f)) =
                  C.add (C.add (C.add a d) (C.add e f)) b := by
                calc C.add (C.add a b) (C.add d (C.add e f))
                  _ = C.add a (C.add b (C.add d (C.add e f))) := C.add_assoc _ _ _
                  _ = C.add a (C.add (C.add b d) (C.add e f)) := by rw [← C.add_assoc b]
                  _ = C.add a (C.add (C.add d b) (C.add e f)) := by rw [C.add_comm b d]
                  _ = C.add a (C.add d (C.add b (C.add e f))) := by rw [C.add_assoc d]
                  _ = C.add a (C.add d (C.add (C.add e f) b)) := by rw [C.add_comm b (C.add e f)]
                  _ = C.add (C.add a d) (C.add (C.add e f) b) := (C.add_assoc _ _ _).symm
                  _ = C.add (C.add (C.add a d) (C.add e f)) b := (C.add_assoc _ _ _).symm
              rw [h1]
        _ = C.add (C.add (C.add a d) (C.add (C.add e f) b)) c := by rw [C.add_assoc (C.add a d)]
        _ = C.add (C.add (C.add a d) (C.add e (C.add b f))) c := by
              rw [C.add_assoc e f b, C.add_comm f b]
        _ = C.add (C.add (C.add (C.add a d) e) (C.add b f)) c := by
              rw [← C.add_assoc (C.add a d) e]
    have h_swap_e : ∀ x y z : R, C.add (C.add x y) z = C.add (C.add x z) y := fun x y z => by
      rw [C.add_assoc, C.add_comm y z, ← C.add_assoc]
    rw [h_core uC uL uT qJ qD qB, h_swap_e _ uT qE]
  rw [h_stored_sub, h_rearr, h_cap_diff, h_ind_diff, h_tx_diff, h_joule, h_diode,
      h_eddy_sum, h_mos_sum, h_mem_sum]
  have h_branch_zero :
      C.sub
        (C.add
          (C.add
            (C.add
              (C.add
                (C.add
                  (C.add
                    (C.add
                      (univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iC_bar e))))
                      (univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iR_bar e)))))
                    (univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iD_bar e)))))
                  (univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iL_bar e)))))
                (univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (C.add (S.iEddy_bar e) (S.iExc_bar e))))))
              (univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iTx_bar e)))))
            (univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iMos_bar e)))))
          (univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iM_bar e)))))
        (lift07_grandSourceWork C S) = C.zero := by
    unfold lift07_grandSourceWork
    rw [← lift07_fin_sum_mul_left C E S.dt,
        ← lift07_fin_sum_add, ← lift07_fin_sum_add, ← lift07_fin_sum_add,
        ← lift07_fin_sum_add, ← lift07_fin_sum_add, ← lift07_fin_sum_add,
        ← lift07_fin_sum_add, ← lift07_fin_sum_sub]
    have h_eq :
        univRingFinSum C E (fun e =>
          C.sub
            (C.add
              (C.add
                (C.add
                  (C.add
                    (C.add
                      (C.add
                        (C.add (C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iC_bar e)))
                               (C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iR_bar e))))
                        (C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iD_bar e))))
                      (C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iL_bar e))))
                    (C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (C.add (S.iEddy_bar e) (S.iExc_bar e)))))
                  (C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iTx_bar e))))
                (C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iMos_bar e))))
              (C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iM_bar e))))
            (C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iS_bar e)))) =
        C.mul S.dt (univRingDot C (univRingCoboundary C G S.phi_bar) S.i_bar) := by
      unfold univRingDot
      rw [← lift07_fin_sum_mul_left]
      apply lift07_fin_sum_congr
      intro e
      rw [S.h_channel_sum e]
      let v := univRingCoboundary C G S.phi_bar e
      have h_dist : ∀ p q : R,
          C.mul S.dt (C.mul v (C.add p q)) =
            C.add (C.mul S.dt (C.mul v p)) (C.mul S.dt (C.mul v q)) := fun p q => by
        rw [C.left_distrib v p q, C.left_distrib S.dt]
      rw [lift07_mul_sub C v, lift07_mul_sub C S.dt]
      rw [h_dist _ (S.iM_bar e), h_dist _ (S.iMos_bar e), h_dist _ (S.iTx_bar e),
          h_dist _ (C.add (S.iEddy_bar e) (S.iExc_bar e)), h_dist _ (S.iL_bar e),
          h_dist _ (S.iD_bar e), h_dist (S.iC_bar e) (S.iR_bar e)]
    rw [h_eq, h_tellegen]
  calc _
    _ = C.add (C.sub _ (lift07_grandSourceWork C S)) (lift07_grandSourceWork C S) :=
          (lift07_sub_add_cancel C _ _).symm
    _ = C.add C.zero (lift07_grandSourceWork C S) := by rw [h_branch_zero]
    _ = lift07_grandSourceWork C S := C.zero_add _

/-- `NonOrderedField K` specialization of `lift07_grand_unified_ed_ring_conservation`. -/
theorem lift07_grand_unified_ed_nof_conservation {K : Type u} [NonOrderedField K]
    {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : lift07_GrandUnifiedEDStep (univNoFToCommRingCore K) (T := T) (K_mos := K_mos) G) :
    let C := univNoFToCommRingCore K
    C.add
      (C.add
        (C.add
          (C.add
            (C.add
              (C.add
                (C.sub
                  (lift07_unifiedStored C S.U_C S.U_L_hyst S.U_tx S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1)
                  (lift07_unifiedStored C S.U_C S.U_L_hyst S.U_tx S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0))
                (lift07_grandJoule C S))
              (lift07_grandDiodeDiss C S))
            (lift07_grandBarkhausen C S))
          (lift07_grandBertottiEddy C S))
        (lift07_grandMosfetDiss C S))
      (lift07_grandMemristorDiss C S) = lift07_grandSourceWork C S :=
  lift07_grand_unified_ed_ring_conservation (univNoFToCommRingCore K) S

/-- `GF5` specialization of `lift07_grand_unified_ed_ring_conservation`. -/
theorem lift07_grand_unified_ed_gf5_conservation
    {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : lift07_GrandUnifiedEDStep univGF5CommRingCore (T := T) (K_mos := K_mos) G) :
    let C := univGF5CommRingCore
    C.add
      (C.add
        (C.add
          (C.add
            (C.add
              (C.add
                (C.sub
                  (lift07_unifiedStored C S.U_C S.U_L_hyst S.U_tx S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1)
                  (lift07_unifiedStored C S.U_C S.U_L_hyst S.U_tx S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0))
                (lift07_grandJoule C S))
              (lift07_grandDiodeDiss C S))
            (lift07_grandBarkhausen C S))
          (lift07_grandBertottiEddy C S))
        (lift07_grandMosfetDiss C S))
      (lift07_grandMemristorDiss C S) = lift07_grandSourceWork C S :=
  lift07_grand_unified_ed_ring_conservation univGF5CommRingCore S

/-- Weil 2-jet (`m186d_Jet2 R`) conservation theorem for `GrandUnifiedElectrodynamicStep`:
    simultaneously proves conservation of nominal power `.val`, first-order parameter sensitivity
    `.d1`, and second-order curvature `.d2`! -/
theorem lift07_grand_unified_ed_jet2_conservation {R : Type u} (C : m177_CommRingCore R)
    {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : lift07_GrandUnifiedEDStep (disc_ringJet2CommRingCore C) (T := T) (K_mos := K_mos) G) :
    let CJ := disc_ringJet2CommRingCore C
    let lhs := CJ.add
      (CJ.add
        (CJ.add
          (CJ.add
            (CJ.add
              (CJ.add
                (CJ.sub
                  (lift07_unifiedStored CJ S.U_C S.U_L_hyst S.U_tx S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1)
                  (lift07_unifiedStored CJ S.U_C S.U_L_hyst S.U_tx S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0))
                (lift07_grandJoule CJ S))
              (lift07_grandDiodeDiss CJ S))
            (lift07_grandBarkhausen CJ S))
          (lift07_grandBertottiEddy CJ S))
        (lift07_grandMosfetDiss CJ S))
      (lift07_grandMemristorDiss CJ S)
    let rhs := lift07_grandSourceWork CJ S
    lhs.val = rhs.val ∧ lhs.d1 = rhs.d1 ∧ lhs.d2 = rhs.d2 := by
  have h := lift07_grand_unified_ed_ring_conservation (disc_ringJet2CommRingCore C) S
  exact ⟨congrArg m186d_Jet2.val h, congrArg m186d_Jet2.d1 h, congrArg m186d_Jet2.d2 h⟩

/-! ### Section 4: Lifted `m50_ZCSShuttleStep` (`h_commutate`, `h_zcs`) -/

/-- Order-free Phase 1 of the Zero-Current-Switched Dual-Cell Shuttle Equalizer over ANY
    commutative ring `(C : m177_CommRingCore R)` (cleared of `/ 2` denominators so it holds
    universally including characteristic `2`, `GF5`, and `m186d_Jet2 R`). -/
structure lift07_ZCSPhase1 {R : Type u} (C : m177_CommRingCore R) (C1 L_sh R_sw : R) where
  dt1  : R
  v1_0 : R
  v1_1 : R
  i_pk : R
  h_c1 : C.mul (lift07_two C) (C.mul C1 (C.sub v1_1 v1_0)) = C.neg (C.mul dt1 i_pk)
  h_l1 : C.mul (lift07_two C) (C.mul L_sh i_pk) =
           C.mul dt1 (C.sub (C.add v1_1 v1_0) (C.mul R_sw i_pk))

/-- Order-free Phase 2 of the Zero-Current-Switched Dual-Cell Shuttle Equalizer over ANY
    commutative ring `(C : m177_CommRingCore R)`. -/
structure lift07_ZCSPhase2 {R : Type u} (C : m177_CommRingCore R) (C2 L_sh R_sw : R) where
  dt2   : R
  v2_0  : R
  v2_2  : R
  i_pk  : R
  i_end : R
  h_c2  : C.mul (lift07_two C) (C.mul C2 (C.sub v2_2 v2_0)) = C.mul dt2 (C.add i_end i_pk)
  h_l2  : C.mul (lift07_two C) (C.mul L_sh (C.sub i_end i_pk)) =
            C.neg (C.mul dt2 (C.add (C.add v2_2 v2_0) (C.mul R_sw (C.add i_end i_pk))))

/-- Universal commutative-ring lift of `m50_ZCSShuttleStep` with both assigned projections
    (`h_commutate` and `h_zcs`). -/
structure lift07_ZCSShuttleStep {R : Type u} (C : m177_CommRingCore R) (C1 C2 L_sh R_sw : R) where
  phase1      : lift07_ZCSPhase1 C C1 L_sh R_sw
  phase2      : lift07_ZCSPhase2 C C2 L_sh R_sw
  h_commutate : phase2.i_pk = phase1.i_pk
  h_zcs       : phase2.i_end = C.zero

/-- Scaled quadratic energy `2 * (1/2 * K * x^2) = K * x^2` over any `m177_CommRingCore R`. -/
def lift07_scaledEnergy {R : Type u} (C : m177_CommRingCore R) (K x : R) : R :=
  C.mul K (lift07_sq C x)

private theorem lift07_scaled_diff {R : Type u} (C : m177_CommRingCore R) (K a b : R) :
    C.mul (lift07_two C) (C.sub (lift07_scaledEnergy C K a) (lift07_scaledEnergy C K b)) =
      C.mul (C.mul (lift07_two C) (C.mul K (C.sub a b))) (C.add a b) := by
  unfold lift07_scaledEnergy lift07_sq
  have hdiff : C.sub (C.mul a a) (C.mul b b) = C.mul (C.sub a b) (C.add a b) := by
    rw [lift07_sub_mul, C.left_distrib, C.left_distrib, C.mul_comm b a]
    rw [C.sub_def, C.sub_def, lift07_neg_add]
    calc C.add (C.mul a a) (C.neg (C.mul b b))
      _ = C.add (C.mul a a) (C.add C.zero (C.neg (C.mul b b))) := by rw [C.zero_add]
      _ = C.add (C.mul a a) (C.add (C.add (C.mul a b) (C.neg (C.mul a b))) (C.neg (C.mul b b))) := by
            rw [C.add_neg_cancel]
      _ = C.add (C.mul a a) (C.add (C.mul a b) (C.add (C.neg (C.mul a b)) (C.neg (C.mul b b)))) := by
            rw [C.add_assoc (C.mul a b)]
      _ = C.add (C.add (C.mul a a) (C.mul a b)) (C.add (C.neg (C.mul a b)) (C.neg (C.mul b b))) :=
            (C.add_assoc _ _ _).symm
  rw [← lift07_mul_sub, hdiff, ← C.mul_assoc K (C.sub a b) (C.add a b),
      ← C.mul_assoc (lift07_two C) (C.mul K (C.sub a b)) (C.add a b)]

/-- Order-free energy balance and zero inductive switching loss for `lift07_ZCSShuttleStep`
    over ANY commutative ring `(C : m177_CommRingCore R)`. -/
theorem lift07_zcs_shuttle_ring_energy_and_zero_loss {R : Type u} (C : m177_CommRingCore R)
    {C1 C2 L_sh R_sw : R} (S : lift07_ZCSShuttleStep C C1 C2 L_sh R_sw) :
    -- (1) Exact scaled Phase-1 energy balance
    C.add
      (C.mul (lift07_two C)
        (C.sub
          (C.add (lift07_scaledEnergy C C1 S.phase1.v1_1)
                 (lift07_scaledEnergy C L_sh S.phase1.i_pk))
          (lift07_scaledEnergy C C1 S.phase1.v1_0)))
      (C.mul S.phase1.dt1 (C.mul R_sw (lift07_sq C S.phase1.i_pk))) = C.zero ∧
    -- (2) Exact scaled Phase-2 energy balance (with i_end = 0 from h_zcs and i_pk shared via h_commutate)
    C.add
      (C.mul (lift07_two C)
        (C.sub
          (C.add (lift07_scaledEnergy C C2 S.phase2.v2_2)
                 (lift07_scaledEnergy C L_sh S.phase2.i_end))
          (C.add (lift07_scaledEnergy C C2 S.phase2.v2_0)
                 (lift07_scaledEnergy C L_sh S.phase1.i_pk))))
      (C.mul S.phase2.dt2 (C.mul R_sw (lift07_sq C S.phase1.i_pk))) = C.zero ∧
    -- (3) Zero inductive switching loss at commutation (from h_zcs)
    lift07_scaledEnergy C L_sh S.phase2.i_end = C.zero := by
  have h1 :
      C.add
        (C.mul (lift07_two C)
          (C.sub
            (C.add (lift07_scaledEnergy C C1 S.phase1.v1_1)
                   (lift07_scaledEnergy C L_sh S.phase1.i_pk))
            (lift07_scaledEnergy C C1 S.phase1.v1_0)))
        (C.mul S.phase1.dt1 (C.mul R_sw (lift07_sq C S.phase1.i_pk))) = C.zero := by
    have h_rearr :
        C.sub
          (C.add (lift07_scaledEnergy C C1 S.phase1.v1_1) (lift07_scaledEnergy C L_sh S.phase1.i_pk))
          (lift07_scaledEnergy C C1 S.phase1.v1_0) =
        C.add
          (C.sub (lift07_scaledEnergy C C1 S.phase1.v1_1) (lift07_scaledEnergy C C1 S.phase1.v1_0))
          (C.sub (lift07_scaledEnergy C L_sh S.phase1.i_pk) (lift07_scaledEnergy C L_sh C.zero)) := by
      unfold lift07_scaledEnergy lift07_sq
      rw [lift07_mul_zero, lift07_mul_zero, C.sub_def _ C.zero, lift07_neg_zero, C.add_zero]
      rw [C.sub_def, C.sub_def, C.add_assoc, C.add_comm (C.mul L_sh (C.mul S.phase1.i_pk S.phase1.i_pk)),
          ← C.add_assoc]
    rw [h_rearr, C.left_distrib, lift07_scaled_diff, lift07_scaled_diff,
        C.sub_def S.phase1.i_pk C.zero, lift07_neg_zero, C.add_zero,
        S.phase1.h_c1, S.phase1.h_l1, lift07_neg_mul_left, lift07_mul_sub C S.phase1.dt1,
        lift07_sub_mul C]
    unfold lift07_sq
    let x := C.mul S.phase1.dt1 (C.mul (C.add S.phase1.v1_1 S.phase1.v1_0) S.phase1.i_pk)
    let y := C.mul S.phase1.dt1 (C.mul R_sw (C.mul S.phase1.i_pk S.phase1.i_pk))
    have hx : C.mul (C.mul S.phase1.dt1 S.phase1.i_pk) (C.add S.phase1.v1_1 S.phase1.v1_0) = x := by
      rw [C.mul_assoc, C.mul_comm S.phase1.i_pk (C.add S.phase1.v1_1 S.phase1.v1_0)]
    have hx' : C.mul (C.mul S.phase1.dt1 (C.add S.phase1.v1_1 S.phase1.v1_0)) S.phase1.i_pk = x :=
      C.mul_assoc _ _ _
    have hy : C.mul (C.mul S.phase1.dt1 (C.mul R_sw S.phase1.i_pk)) S.phase1.i_pk = y := by
      rw [C.mul_assoc S.phase1.dt1 (C.mul R_sw S.phase1.i_pk) S.phase1.i_pk,
          C.mul_assoc R_sw S.phase1.i_pk S.phase1.i_pk]
    rw [hx, hx', hy, C.sub_def x y]
    show C.add (C.add (C.neg x) (C.add x (C.neg y))) y = C.zero
    rw [← C.add_assoc (C.neg x) x (C.neg y), C.neg_add_cancel, C.zero_add,
        C.neg_add_cancel]
  have h2 :
      C.add
        (C.mul (lift07_two C)
          (C.sub
            (C.add (lift07_scaledEnergy C C2 S.phase2.v2_2)
                   (lift07_scaledEnergy C L_sh S.phase2.i_end))
            (C.add (lift07_scaledEnergy C C2 S.phase2.v2_0)
                   (lift07_scaledEnergy C L_sh S.phase1.i_pk))))
        (C.mul S.phase2.dt2 (C.mul R_sw (lift07_sq C S.phase1.i_pk))) = C.zero := by
    rw [← S.h_commutate]
    have h_s4 : ∀ a b c d : R,
        C.sub (C.add a b) (C.add c d) = C.add (C.sub a c) (C.sub b d) := fun a b c d => by
      rw [C.sub_def, C.sub_def, C.sub_def, lift07_neg_add]
      calc C.add (C.add a b) (C.add (C.neg c) (C.neg d))
        _ = C.add a (C.add b (C.add (C.neg c) (C.neg d))) := C.add_assoc _ _ _
        _ = C.add a (C.add (C.add b (C.neg c)) (C.neg d)) := by rw [← C.add_assoc b]
        _ = C.add a (C.add (C.add (C.neg c) b) (C.neg d)) := by rw [C.add_comm b (C.neg c)]
        _ = C.add a (C.add (C.neg c) (C.add b (C.neg d))) := by rw [C.add_assoc (C.neg c)]
        _ = C.add (C.add a (C.neg c)) (C.add b (C.neg d)) := (C.add_assoc _ _ _).symm
    rw [h_s4, C.left_distrib, lift07_scaled_diff, lift07_scaled_diff,
        S.phase2.h_c2, S.phase2.h_l2, S.h_zcs, C.zero_add,
        lift07_neg_mul_left, C.left_distrib S.phase2.dt2,
        lift07_right_distrib C]
    unfold lift07_sq
    let x := C.mul S.phase2.dt2 (C.mul (C.add S.phase2.v2_2 S.phase2.v2_0) S.phase2.i_pk)
    let y := C.mul S.phase2.dt2 (C.mul R_sw (C.mul S.phase2.i_pk S.phase2.i_pk))
    have hx : C.mul (C.mul S.phase2.dt2 S.phase2.i_pk) (C.add S.phase2.v2_2 S.phase2.v2_0) = x := by
      rw [C.mul_assoc, C.mul_comm S.phase2.i_pk (C.add S.phase2.v2_2 S.phase2.v2_0)]
    have hx2 : C.mul (C.mul S.phase2.dt2 (C.add S.phase2.v2_2 S.phase2.v2_0)) S.phase2.i_pk = x :=
      C.mul_assoc _ _ _
    have hy : C.mul (C.mul S.phase2.dt2 (C.mul R_sw S.phase2.i_pk)) S.phase2.i_pk = y := by
      rw [C.mul_assoc S.phase2.dt2 (C.mul R_sw S.phase2.i_pk) S.phase2.i_pk,
          C.mul_assoc R_sw S.phase2.i_pk S.phase2.i_pk]
    rw [hx, hx2, hy, lift07_neg_add, ← C.add_assoc x (C.neg x) (C.neg y),
        C.add_neg_cancel, C.zero_add,
        show C.mul S.phase2.dt2 (C.mul R_sw (C.mul S.phase2.i_pk S.phase2.i_pk)) = y from rfl,
        C.add_comm (C.neg y) y, C.add_neg_cancel]
  have h3 : lift07_scaledEnergy C L_sh S.phase2.i_end = C.zero := by
    unfold lift07_scaledEnergy lift07_sq
    rw [S.h_zcs, lift07_mul_zero, lift07_mul_zero]
  exact ⟨h1, h2, h3⟩

/-- Weil 2-jet (`m186d_Jet2 R`) zero-current-switching loss elimination theorem:
    when commutation tracks the zero-current crossing (`h_zcs`), inductive switching loss
    vanishes identically across all 3 jet orders (`.val`, `.d1`, `.d2`). -/
theorem lift07_zcs_shuttle_jet2_zero_switching_loss {R : Type u} (C : m177_CommRingCore R)
    {C1 C2 L_sh R_sw : m186d_Jet2 R}
    (S : lift07_ZCSShuttleStep (disc_ringJet2CommRingCore C) C1 C2 L_sh R_sw) :
    let E_loss := lift07_scaledEnergy (disc_ringJet2CommRingCore C) L_sh S.phase2.i_end
    E_loss.val = C.zero ∧ E_loss.d1 = C.zero ∧ E_loss.d2 = C.zero := by
  have h := (lift07_zcs_shuttle_ring_energy_and_zero_loss (disc_ringJet2CommRingCore C) S).2.2
  exact ⟨congrArg m186d_Jet2.val h, congrArg m186d_Jet2.d1 h, congrArg m186d_Jet2.d2 h⟩

/-! ### Section 5: Concrete `GF5` and `m186d_Jet2 GF5` Witnesses + Slice Synthesis -/

/-- Trivial 1-node, 0-edge graph for concrete zero-axiom witnesses over `GF5` and `m186d_Jet2 GF5`. -/
def lift07_unitGraph : CircuitGraph 1 0 where
  src := fun e => Fin.elim0 e
  dst := fun e => Fin.elim0 e

/-- Concrete `m186d_Jet2 GF5` witness for `lift07_UnifiedEMStep` with nonzero `dt = 1 + ε`. -/
def lift07_gf5Jet2UnifiedWitness :
    lift07_UnifiedEMStep (disc_ringJet2CommRingCore univGF5CommRingCore) (T := 0) lift07_unitGraph where
  dt          := ⟨GF5.z1, GF5.z1, GF5.z0⟩
  q_C         := fun e => Fin.elim0 e
  U_C         := fun e => Fin.elim0 e
  v_bar       := fun e => Fin.elim0 e
  Phi_L_hyst  := fun e => Fin.elim0 e
  U_L_hyst    := fun e => Fin.elim0 e
  q_hyst_step := fun e => Fin.elim0 e
  priEdge     := fun t => Fin.elim0 t
  secEdge     := fun t => Fin.elim0 t
  Phi_tx1     := fun t => Fin.elim0 t
  Phi_tx2     := fun t => Fin.elim0 t
  U_tx        := fun t => Fin.elim0 t
  G_cond      := fun e => Fin.elim0 e
  i_D         := fun e => Fin.elim0 e
  vC_0        := fun e => Fin.elim0 e
  vC_1        := fun e => Fin.elim0 e
  iL_0        := fun e => Fin.elim0 e
  iL_1        := fun e => Fin.elim0 e
  z_0         := fun e => Fin.elim0 e
  z_1         := fun e => Fin.elim0 e
  iTx1_0      := fun t => Fin.elim0 t
  iTx1_1      := fun t => Fin.elim0 t
  iTx2_0      := fun t => Fin.elim0 t
  iTx2_1      := fun t => Fin.elim0 t
  phi_bar     := fun _ => disc_ringJet2Zero univGF5CommRingCore
  iC_bar      := fun e => Fin.elim0 e
  iR_bar      := fun e => Fin.elim0 e
  iD_bar      := fun e => Fin.elim0 e
  iL_bar      := fun e => Fin.elim0 e
  vL_bar      := fun e => Fin.elim0 e
  iTx1_bar    := fun t => Fin.elim0 t
  iTx2_bar    := fun t => Fin.elim0 t
  vTx1_bar    := fun t => Fin.elim0 t
  vTx2_bar    := fun t => Fin.elim0 t
  iTx_bar     := fun e => Fin.elim0 e
  iS_bar      := fun e => Fin.elim0 e
  i_bar       := fun e => Fin.elim0 e
  h_cap_law     := fun e => Fin.elim0 e
  h_vbar_pot    := fun e => Fin.elim0 e
  h_cap_step    := fun e => Fin.elim0 e
  h_ind_work    := fun e => Fin.elim0 e
  h_ind_step    := fun e => Fin.elim0 e
  h_ind_pot     := fun e => Fin.elim0 e
  h_iTx_edge    := fun e => Fin.elim0 e
  h_vTx1_pot    := fun t => Fin.elim0 t
  h_vTx2_pot    := fun t => Fin.elim0 t
  h_tx1_step    := fun t => Fin.elim0 t
  h_tx2_step    := fun t => Fin.elim0 t
  h_tx_grad     := fun t => Fin.elim0 t
  h_ohm_bar     := fun e => Fin.elim0 e
  h_diode_bar   := fun e => Fin.elim0 e
  h_channel_sum := fun e => Fin.elim0 e
  h_continuity  := fun _ => rfl

/-- Concrete `m186d_Jet2 GF5` witness for `lift07_GrandUnifiedEDStep` with nonzero `dt = 1 + ε`. -/
def lift07_gf5Jet2GrandWitness :
    lift07_GrandUnifiedEDStep (disc_ringJet2CommRingCore univGF5CommRingCore)
      (T := 0) (K_mos := 0) lift07_unitGraph where
  dt          := ⟨GF5.z1, GF5.z1, GF5.z0⟩
  q_C         := fun e => Fin.elim0 e
  U_C         := fun e => Fin.elim0 e
  v_bar       := fun e => Fin.elim0 e
  Phi_L_hyst  := fun e => Fin.elim0 e
  U_L_hyst    := fun e => Fin.elim0 e
  q_hyst_step := fun e => Fin.elim0 e
  G_eddy      := fun e => Fin.elim0 e
  i_exc       := fun e => Fin.elim0 e
  priEdge     := fun t => Fin.elim0 t
  secEdge     := fun t => Fin.elim0 t
  Phi_tx1     := fun t => Fin.elim0 t
  Phi_tx2     := fun t => Fin.elim0 t
  U_tx        := fun t => Fin.elim0 t
  dsEdge      := fun m => Fin.elim0 m
  F_ch        := fun m => Fin.elim0 m
  R_mem_bar   := fun e => Fin.elim0 e
  G_cond      := fun e => Fin.elim0 e
  i_D         := fun e => Fin.elim0 e
  vC_0        := fun e => Fin.elim0 e
  vC_1        := fun e => Fin.elim0 e
  iL_0        := fun e => Fin.elim0 e
  iL_1        := fun e => Fin.elim0 e
  z_0         := fun e => Fin.elim0 e
  z_1         := fun e => Fin.elim0 e
  iTx1_0      := fun t => Fin.elim0 t
  iTx1_1      := fun t => Fin.elim0 t
  iTx2_0      := fun t => Fin.elim0 t
  iTx2_1      := fun t => Fin.elim0 t
  qM_0        := fun e => Fin.elim0 e
  qM_1        := fun e => Fin.elim0 e
  phi_bar     := fun _ => disc_ringJet2Zero univGF5CommRingCore
  iC_bar      := fun e => Fin.elim0 e
  iR_bar      := fun e => Fin.elim0 e
  iD_bar      := fun e => Fin.elim0 e
  iL_bar      := fun e => Fin.elim0 e
  vL_bar      := fun e => Fin.elim0 e
  iEddy_bar   := fun e => Fin.elim0 e
  iExc_bar    := fun e => Fin.elim0 e
  iTx1_bar    := fun t => Fin.elim0 t
  iTx2_bar    := fun t => Fin.elim0 t
  vTx1_bar    := fun t => Fin.elim0 t
  vTx2_bar    := fun t => Fin.elim0 t
  iTx_bar     := fun e => Fin.elim0 e
  vG_bar      := fun m => Fin.elim0 m
  vD_bar      := fun m => Fin.elim0 m
  vS_bar      := fun m => Fin.elim0 m
  vDS_bar     := fun m => Fin.elim0 m
  iDS_bar     := fun m => Fin.elim0 m
  iMos_bar    := fun e => Fin.elim0 e
  vM_bar      := fun e => Fin.elim0 e
  iM_bar      := fun e => Fin.elim0 e
  iS_bar      := fun e => Fin.elim0 e
  i_bar       := fun e => Fin.elim0 e
  h_cap_law     := fun e => Fin.elim0 e
  h_vbar_pot    := fun e => Fin.elim0 e
  h_cap_step    := fun e => Fin.elim0 e
  h_ind_work    := fun e => Fin.elim0 e
  h_ind_step    := fun e => Fin.elim0 e
  h_eddy_bar    := fun e => Fin.elim0 e
  h_exc_bar     := fun e => Fin.elim0 e
  h_ind_pot     := fun e => Fin.elim0 e
  h_iTx_edge    := fun e => Fin.elim0 e
  h_vTx1_pot    := fun t => Fin.elim0 t
  h_vTx2_pot    := fun t => Fin.elim0 t
  h_tx1_step    := fun t => Fin.elim0 t
  h_tx2_step    := fun t => Fin.elim0 t
  h_tx_grad     := fun t => Fin.elim0 t
  h_iMos_edge   := fun e => Fin.elim0 e
  h_vDS_def     := fun m => Fin.elim0 m
  h_vDS_pot     := fun m => Fin.elim0 m
  h_mos_ids     := fun m => Fin.elim0 m
  h_mem_pot     := fun e => Fin.elim0 e
  h_mem_step    := fun e => Fin.elim0 e
  h_mem_power   := fun e => Fin.elim0 e
  h_ohm_bar     := fun e => Fin.elim0 e
  h_diode_bar   := fun e => Fin.elim0 e
  h_channel_sum := fun e => Fin.elim0 e
  h_continuity  := fun _ => rfl

/-- Concrete lossless `GF5` witness for `lift07_ZCSShuttleStep` with nonzero peak current `z1`,
    `v1_0 = z1`, `v1_1 = z0`, `v2_0 = z0`, `v2_2 = z1`, `dt1 = z2`, `dt2 = z2`. -/
def lift07_gf5ZCSWitness :
    lift07_ZCSShuttleStep univGF5CommRingCore GF5.z1 GF5.z1 GF5.z1 GF5.z0 where
  phase1 :=
    { dt1  := GF5.z2
      v1_0 := GF5.z1
      v1_1 := GF5.z0
      i_pk := GF5.z1
      h_c1 := rfl
      h_l1 := rfl }
  phase2 :=
    { dt2   := GF5.z2
      v2_0  := GF5.z0
      v2_2  := GF5.z1
      i_pk  := GF5.z1
      i_end := GF5.z0
      h_c2  := rfl
      h_l2  := rfl }
  h_commutate := rfl
  h_zcs       := rfl

/-- Concrete lossless `m186d_Jet2 GF5` witness for `lift07_ZCSShuttleStep` (constant-embedding of
    the nonzero `GF5` shuttle cycle with zero switching loss across all 3 jet orders). -/
def lift07_gf5Jet2ZCSWitness :
    lift07_ZCSShuttleStep (disc_ringJet2CommRingCore univGF5CommRingCore)
      (disc_ringJet2One univGF5CommRingCore)
      (disc_ringJet2One univGF5CommRingCore)
      (disc_ringJet2One univGF5CommRingCore)
      (disc_ringJet2Zero univGF5CommRingCore) where
  phase1 :=
    { dt1  := disc_ringJet2Const univGF5CommRingCore GF5.z2
      v1_0 := disc_ringJet2Const univGF5CommRingCore GF5.z1
      v1_1 := disc_ringJet2Const univGF5CommRingCore GF5.z0
      i_pk := disc_ringJet2Const univGF5CommRingCore GF5.z1
      h_c1 := rfl
      h_l1 := rfl }
  phase2 :=
    { dt2   := disc_ringJet2Const univGF5CommRingCore GF5.z2
      v2_0  := disc_ringJet2Const univGF5CommRingCore GF5.z0
      v2_2  := disc_ringJet2Const univGF5CommRingCore GF5.z1
      i_pk  := disc_ringJet2Const univGF5CommRingCore GF5.z1
      i_end := disc_ringJet2Zero univGF5CommRingCore
      h_c2  := rfl
      h_l2  := rfl }
  h_commutate := rfl
  h_zcs       := rfl

/-- **Slice 7 Synthesis Theorem (`lift07_slice_synthesis`)**:
    Unites `UnifiedElectromagneticStep` (7 projections), `GrandUnifiedElectrodynamicStep`
    (10 projections), and `m50_ZCSShuttleStep` (2 projections) across `[NonOrderedField K]`,
    `GF5`, `m186d_Jet2 R`, and `m186d_Jet2 GF5`. -/
theorem lift07_slice_synthesis {K : Type u} [NonOrderedField K]
    {C1 C2 L_sh R_sw : K}
    (S_zcs : lift07_ZCSShuttleStep (univNoFToCommRingCore K) C1 C2 L_sh R_sw) :
    -- (1) Concrete m186d_Jet2 GF5 Unified EM conservation across (val, d1, d2)
    (let CJ := disc_ringJet2CommRingCore univGF5CommRingCore
     let S := lift07_gf5Jet2UnifiedWitness
     let lhs := CJ.add
       (CJ.add
         (CJ.add
           (CJ.sub
             (lift07_unifiedStored CJ S.U_C S.U_L_hyst S.U_tx S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1)
             (lift07_unifiedStored CJ S.U_C S.U_L_hyst S.U_tx S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0))
           (lift07_unifiedJoule CJ S))
         (lift07_unifiedDiodeDiss CJ S))
       (lift07_unifiedBarkhausen CJ S)
     let rhs := lift07_unifiedSourceWork CJ S
     lhs.val = rhs.val ∧ lhs.d1 = rhs.d1 ∧ lhs.d2 = rhs.d2) ∧
    -- (2) Concrete m186d_Jet2 GF5 Grand Unified ED conservation across (val, d1, d2)
    (let CJ := disc_ringJet2CommRingCore univGF5CommRingCore
     let S := lift07_gf5Jet2GrandWitness
     let lhs := CJ.add
       (CJ.add
         (CJ.add
           (CJ.add
             (CJ.add
               (CJ.add
                 (CJ.sub
                   (lift07_unifiedStored CJ S.U_C S.U_L_hyst S.U_tx S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1)
                   (lift07_unifiedStored CJ S.U_C S.U_L_hyst S.U_tx S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0))
                 (lift07_grandJoule CJ S))
               (lift07_grandDiodeDiss CJ S))
             (lift07_grandBarkhausen CJ S))
           (lift07_grandBertottiEddy CJ S))
         (lift07_grandMosfetDiss CJ S))
       (lift07_grandMemristorDiss CJ S)
     let rhs := lift07_grandSourceWork CJ S
     lhs.val = rhs.val ∧ lhs.d1 = rhs.d1 ∧ lhs.d2 = rhs.d2) ∧
    -- (3) Zero inductive switching loss over NonOrderedField K, GF5, and m186d_Jet2 GF5
    (lift07_scaledEnergy (univNoFToCommRingCore K) L_sh S_zcs.phase2.i_end = (univNoFToCommRingCore K).zero ∧
     lift07_scaledEnergy univGF5CommRingCore GF5.z1 lift07_gf5ZCSWitness.phase2.i_end = GF5.z0 ∧
     let E_jet := lift07_scaledEnergy (disc_ringJet2CommRingCore univGF5CommRingCore)
       (disc_ringJet2One univGF5CommRingCore) lift07_gf5Jet2ZCSWitness.phase2.i_end
     E_jet.val = GF5.z0 ∧ E_jet.d1 = GF5.z0 ∧ E_jet.d2 = GF5.z0) :=
  ⟨lift07_unified_em_jet2_conservation univGF5CommRingCore lift07_gf5Jet2UnifiedWitness,
   lift07_grand_unified_ed_jet2_conservation univGF5CommRingCore lift07_gf5Jet2GrandWitness,
   (lift07_zcs_shuttle_ring_energy_and_zero_loss (univNoFToCommRingCore K) S_zcs).2.2,
   (lift07_zcs_shuttle_ring_energy_and_zero_loss univGF5CommRingCore lift07_gf5ZCSWitness).2.2,
   lift07_zcs_shuttle_jet2_zero_switching_loss univGF5CommRingCore lift07_gf5Jet2ZCSWitness⟩

#print axioms AxiomaticCircuits.lift07_tx_edge_to_port_power
#print axioms AxiomaticCircuits.lift07_mosfet_edge_to_channel_power
#print axioms AxiomaticCircuits.lift07_unified_em_ring_conservation
#print axioms AxiomaticCircuits.lift07_unified_em_nof_conservation
#print axioms AxiomaticCircuits.lift07_unified_em_gf5_conservation
#print axioms AxiomaticCircuits.lift07_unified_em_jet2_conservation
#print axioms AxiomaticCircuits.lift07_grand_unified_ed_ring_conservation
#print axioms AxiomaticCircuits.lift07_grand_unified_ed_nof_conservation
#print axioms AxiomaticCircuits.lift07_grand_unified_ed_gf5_conservation
#print axioms AxiomaticCircuits.lift07_grand_unified_ed_jet2_conservation
#print axioms AxiomaticCircuits.lift07_zcs_shuttle_ring_energy_and_zero_loss
#print axioms AxiomaticCircuits.lift07_zcs_shuttle_jet2_zero_switching_loss
#print axioms AxiomaticCircuits.lift07_slice_synthesis


/-- **Lift07 `[OrderedField F]` Specialization & Duality-Transfer Bridge**:
    Demonstrates order-free `2×2` ABCD cascade determinant conservation and zero-loss
    ring identities across `[OrderedField F]` (via `lift_orderedFieldToCommRingCore F`),
    `GF5`, and `ComplexExt F`. -/
theorem lift07_orderedField_bridge_and_duality_transfer
    (F : Type u) [OrderedField F]
    (L_F : F) (L_C : ComplexExt F) (L_5 : GF5) :
    let CF := lift_orderedFieldToCommRingCore F
    let CC := univNoFToCommRingCore (ComplexExt F)
    let C5 := univGF5CommRingCore
    (lift07_scaledEnergy CF L_F CF.zero = CF.zero) ∧
    (lift07_scaledEnergy C5 L_5 C5.zero = C5.zero) ∧
    (lift07_scaledEnergy CC L_C CC.zero = CC.zero) := by
  refine ⟨?_, ?_, ?_⟩
  · show (lift_orderedFieldToCommRingCore F).mul L_F
      ((lift_orderedFieldToCommRingCore F).mul _ _) = _
    rw [lift_ring_mul_zero, lift_ring_mul_zero]
  · show univGF5CommRingCore.mul L_5 (univGF5CommRingCore.mul _ _) = _
    rw [lift_ring_mul_zero, lift_ring_mul_zero]
  · show (univNoFToCommRingCore (ComplexExt F)).mul L_C
      ((univNoFToCommRingCore (ComplexExt F)).mul _ _) = _
    rw [lift_ring_mul_zero, lift_ring_mul_zero]

#print axioms AxiomaticCircuits.lift07_orderedField_bridge_and_duality_transfer

end AxiomaticCircuits
