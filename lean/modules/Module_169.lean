/-!
================================================================================
MODULE M169: EXACT FINITE-NUDGE, FINITE-JUMP TELLEGEN-KRON CROSS-BILINEAR
ADJOINT, TOPOLOGY-FREE SQUARED BREGMAN-TELLEGEN NONLINEAR LEARNING CERTIFICATE
& PASSIVE COTS DIODE PRIMAL-DUAL FENCHEL-TELLEGEN LP INTERIOR-POINT SANDWICH
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks
(finite graph coboundary potential drops, local nodal divergence KCL, and
two-terminal monotone/passive branch envelopes) over an arbitrary `OrderedField F`
(`Init`-only, zero external imports, zero custom axioms, zero `propext`, zero
`Quot.sound`, zero `Classical.choice`, zero `sorryAx`).
================================================================================
-/

section M169FiniteNudgeTellegenKronBregmanLearningModule

/-- Constructive natural-number embedding into `OrderedField F` (`Init`-only). -/
def m169_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m169_natF k + 1

/-- Partitioned mixed linear-trainable + nonlinear-activation circuit topology on `V` non-ground
    nodes with `E_lin` trainable conductance branches and `E_nl` nonlinear activation branches. -/
structure m169_LearningNetwork (V E_lin E_nl : Nat) where
  G_lin    : CircuitGraph V E_lin
  G_nl     : CircuitGraph V E_nl
  isInput  : Fin V → Bool
  isOutput : Fin V → Bool

/-- Combined nodal current divergence out of node `k` across linear and nonlinear branches. -/
def m169_totalDivergence {F : Type u} [OrderedField F] {V E_lin E_nl : Nat}
    (N : m169_LearningNetwork V E_lin E_nl)
    (i_lin : Fin E_lin → F) (i_nl : Fin E_nl → F) (k : Fin V) : F :=
  divergence N.G_lin i_lin k + divergence N.G_nl i_nl k

/-- Linear branch current vector `i_e = g_e * (u_{src(e)} - u_{dst(e)})`. -/
def m169_linCurrent {F : Type u} [OrderedField F] {V E_lin : Nat}
    (G_lin : CircuitGraph V E_lin) (g : Fin E_lin → F) (u : Fin V → F) (e : Fin E_lin) : F :=
  g e * coboundary G_lin u e

/-- Masked output-port inner product `∑_{k : isOutput k = true} x_k * y_k`. -/
def m169_outputDot {F : Type u} [OrderedField F] {V : Nat}
    (isOutput : Fin V → Bool) (x y : Fin V → F) : F :=
  finSum V (fun k => if isOutput k = true then x k * y k else 0)

/-- Quadratic output loss `(1/2) * ∑_{k : isOutput k = true} (u_k - uTarget_k)^2`. -/
def m169_quadOutputLoss {F : Type u} [OrderedField F] {V : Nat}
    (isOutput : Fin V → Bool) (u uTarget : Fin V → F) : F :=
  finSum V (fun k => if isOutput k = true then sq (u k - uTarget k) else 0) / 2

/-- Asymmetric 1-sided Cross-Bilinear Tellegen Adjoint gradient estimator `((v_p^β - v_p^0) * v_p^0) / β`. -/
def m169_crossBilinearEst {F : Type u} [OrderedField F] (vp0 vpb beta : F) : F :=
  ((vpb - vp0) * vp0) / beta

/-- Symmetric 2-sided `±β` Cross-Bilinear Tellegen Adjoint estimator `((v_p^{+β} - v_p^{-β}) * v_p^0) / (2 * β)`. -/
def m169_symCrossBilinearEst {F : Type u} [OrderedField F] (vp0 vpPos vpNeg beta : F) : F :=
  ((vpPos - vpNeg) * vp0) / (2 * beta)

/-- Classical 1-sided Equilibrium Propagation square-difference estimator `(sq v_p^β - sq v_p^0) / (2 * β)`. -/
def m169_classicalOneSidedEPEst {F : Type u} [OrderedField F] (vp0 vpb beta : F) : F :=
  (sq vpb - sq vp0) / (2 * beta)

/-- Shunt-current-normalized passive-switch Cross-Bilinear estimator `(((uTarget - uOut0) * (vpSw - vp0)) * vp0) / iSw`. -/
def m169_passiveSwitchShuntEst {F : Type u} [OrderedField F]
    (uOut0 uTarget iSw vp0 vpSw : F) : F :=
  (((uTarget - uOut0) * (vpSw - vp0)) * vp0) / iSw

/-- Local Taylor-Bregman chord defect `(i_d^β - i_d^0) - gDiff_d^0 * (v_d^β - v_d^0)` of a nonlinear branch. -/
def m169_bregmanChordDefect {F : Type u} [OrderedField F]
    (id0 idb gDiff0 vd0 vdb : F) : F :=
  (idb - id0) - gDiff0 * (vdb - vd0)

/-- Finite-jump nonlinear secant cross-defect `(v_d^{0'} - v_d^0) * (i_d^β - i_d^0) - (v_d^β - v_d^0) * (i_d^{0'} - i_d^0)`. -/
def m169_secantCrossDefect {F : Type u} [OrderedField F]
    (vd0 vdb vd0' id0 idb id0' : F) : F :=
  (vd0' - vd0) * (idb - id0) - (vdb - vd0) * (id0' - id0)

/-- Two-channel decoupled multi-output resistive network witnessing Coupled Learning Thévenin distortion. -/
structure m169_TwoPortDecoupledMesh (F : Type u) where
  g1     : F
  gLoad1 : F
  g2     : F
  gLoad2 : F
  vIn    : F
  uT1    : F
  uT2    : F

/-- Free equilibrium voltage at output port 1 of `m169_TwoPortDecoupledMesh`: `(g1 * vIn) / (g1 + gLoad1)`. -/
def m169_twoPortU1Free {F : Type u} [OrderedField F] (M : m169_TwoPortDecoupledMesh F) : F :=
  (M.g1 * M.vIn) / (M.g1 + M.gLoad1)

/-- Free equilibrium voltage at output port 2 of `m169_TwoPortDecoupledMesh`: `(g2 * vIn) / (g2 + gLoad2)`. -/
def m169_twoPortU2Free {F : Type u} [OrderedField F] (M : m169_TwoPortDecoupledMesh F) : F :=
  (M.g2 * M.vIn) / (M.g2 + M.gLoad2)

/-- Exact partial derivative `∂L/∂g1` of `L = (1/2)[(u1 - uT1)^2 + (u2 - uT2)^2]`. -/
def m169_twoPortExactGrad1 {F : Type u} [OrderedField F] (M : m169_TwoPortDecoupledMesh F) : F :=
  ((m169_twoPortU1Free M - M.uT1) * (M.vIn - m169_twoPortU1Free M)) / (M.g1 + M.gLoad1)

/-- Exact partial derivative `∂L/∂g2` of `L = (1/2)[(u1 - uT1)^2 + (u2 - uT2)^2]`. -/
def m169_twoPortExactGrad2 {F : Type u} [OrderedField F] (M : m169_TwoPortDecoupledMesh F) : F :=
  ((m169_twoPortU2Free M - M.uT2) * (M.vIn - m169_twoPortU2Free M)) / (M.g2 + M.gLoad2)

/-- Exact infinitesimal-limit (`η → 0`) Coupled Learning voltage-clamp update on branch 1:
    `lim_{η→0} [(v1(u1 + η(uT1 - u1)))^2 - (v1(u1))^2] / (2η) = (u1 - uT1) * (vIn - u1)`. -/
def m169_twoPortCLGrad1 {F : Type u} [OrderedField F] (M : m169_TwoPortDecoupledMesh F) : F :=
  (m169_twoPortU1Free M - M.uT1) * (M.vIn - m169_twoPortU1Free M)

/-- Exact infinitesimal-limit (`η → 0`) Coupled Learning voltage-clamp update on branch 2. -/
def m169_twoPortCLGrad2 {F : Type u} [OrderedField F] (M : m169_TwoPortDecoupledMesh F) : F :=
  (m169_twoPortU2Free M - M.uT2) * (M.vIn - m169_twoPortU2Free M)

/-- Diode voltage overdrive `v_D = (u_{src(e)} - u_{dst(e)}) - c_e` on a passive diode-offset LP branch. -/
def m169_diodeDrop {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (u : Fin V → F) (c : Fin E → F) (e : Fin E) : F :=
  coboundary G u e - c e

/-- Constructive positive part `max(0, x)` over `OrderedField F` via `[DecidableRel (<)]`. -/
def m169_posPart {F : Type u} [OrderedField F] [DecidableRel (fun a b : F => a < b)] (x : F) : F :=
  maxF 0 x

/-- Canonical `Fin 3` index 0 matching `finSum` unfolding. -/
def m169_idx3_0 : Fin 3 := castSuccFin (castSuccFin (lastFin 0))
/-- Canonical `Fin 3` index 1 matching `finSum` unfolding. -/
def m169_idx3_1 : Fin 3 := castSuccFin (lastFin 1)
/-- Canonical `Fin 3` index 2 matching `finSum` unfolding. -/
def m169_idx3_2 : Fin 3 := lastFin 2
/-- Canonical `Fin 2` index 0 matching `finSum` unfolding. -/
def m169_idx2_0 : Fin 2 := castSuccFin (lastFin 0)
/-- Canonical `Fin 2` index 1 matching `finSum` unfolding. -/
def m169_idx2_1 : Fin 2 := lastFin 1

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC, SUMMATION & CAUCHY-SCHWARZ HELPERS
-- ============================================================================

private theorem m169_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m169_natF (a + b) : F) = m169_natF a + m169_natF b
  | 0 => by
      have h0 : (m169_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m169_natF (a + Nat.succ b) : F) = m169_natF (a + b) + 1 := rfl
      have hsb : (m169_natF (Nat.succ b) : F) = m169_natF b + 1 := rfl
      rw [hs, hsb, m169_natF_add a b, add_assoc]

private theorem m169_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m169_natF (a * b) : F) = m169_natF a * m169_natF b
  | 0 => by
      have h0 : (m169_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m169_natF (a * Nat.succ b) : F) = m169_natF (a * b + a) := rfl
      have hsb : (m169_natF (Nat.succ b) : F) = m169_natF b + 1 := rfl
      rw [hm, m169_natF_add (a * b) a, m169_natF_mul a b, hsb, mul_add, mul_one]

private theorem m169_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m169_natF (Nat.succ k)
  | 0 => by
      have h1 : (m169_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m169_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m169_two_mul {F : Type u} [OrderedField F] (x : F) :
    (2 : F) * x = x + x := by
  have h2 : (2 : F) = 1 + 1 := rfl
  rw [h2, add_mul, one_mul]

private theorem m169_four_eq_two_mul_two {F : Type u} [OrderedField F] :
    (4 : F) = 2 * 2 := by
  have h4 : (4 : F) = 2 + 2 := rfl
  rw [m169_two_mul 2]
  exact h4

private theorem m169_sixteen_eq_four_mul_four {F : Type u} [OrderedField F] :
    m169_natF 16 = (4 : F) * 4 := by
  have h4 : (m169_natF 4 : F) = 4 := by
    show (((0 : F) + 1) + 1) + 1 + 1 = (1 + 1) + (1 + 1)
    rw [zero_add, add_assoc (1 + 1) 1 1]
  have h16 : (m169_natF (4 * 4) : F) = m169_natF 4 * m169_natF 4 := m169_natF_mul 4 4
  rw [h4] at h16
  exact h16

private theorem m169_sq_mul {F : Type u} [OrderedField F] (a b : F) :
    sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m169_sq_neg {F : Type u} [OrderedField F] (x : F) :
    sq (-x) = sq x := by
  unfold sq
  exact neg_mul_neg x x

private theorem m169_sq_div {F : Type u} [OrderedField F] {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hb)).mpr
  unfold sq
  calc (b * b) * ((a / b) * (a / b))
    _ = (b * (a / b)) * (b * (a / b)) := mul_mul_mul_comm b b (a / b) (a / b)
    _ = a * a := by rw [mul_div_cancel_left a hb]

private theorem m169_sq_add {F : Type u} [OrderedField F] (P Q : F) :
    sq (P + Q) = (sq P + 2 * (P * Q)) + sq Q := by
  unfold sq
  calc (P + Q) * (P + Q)
    _ = (P + Q) * P + (P + Q) * Q := mul_add (P + Q) P Q
    _ = (P * P + Q * P) + (P * Q + Q * Q) := by rw [add_mul, add_mul]
    _ = (P * P + P * Q) + (P * Q + Q * Q) := by rw [mul_comm Q P]
    _ = ((P * P + P * Q) + P * Q) + Q * Q := (add_assoc (P * P + P * Q) (P * Q) (Q * Q)).symm
    _ = (P * P + (P * Q + P * Q)) + Q * Q := by rw [add_assoc (P * P) (P * Q) (P * Q)]
    _ = (P * P + 2 * (P * Q)) + Q * Q := by rw [← m169_two_mul (P * Q)]

private theorem m169_sq_sub {F : Type u} [OrderedField F] (P Q : F) :
    sq (P - Q) = (sq P - 2 * (P * Q)) + sq Q := by
  unfold sq
  calc (P - Q) * (P - Q)
    _ = (P - Q) * P - (P - Q) * Q := mul_sub (P - Q) P Q
    _ = (P * P - Q * P) - (P * Q - Q * Q) := by rw [sub_mul, sub_mul]
    _ = (P * P - P * Q) - (P * Q - Q * Q) := by rw [mul_comm Q P]
    _ = ((P * P - P * Q) - P * Q) + Q * Q := by
        rw [sub_eq_add_neg (P * P - P * Q) (P * Q - Q * Q), sub_eq_add_neg (P * Q) (Q * Q),
            neg_add, neg_neg, ← add_assoc, ← sub_eq_add_neg]
    _ = (P * P - (P * Q + P * Q)) + Q * Q := by
        rw [sub_eq_add_neg (P * P - P * Q) (P * Q), sub_eq_add_neg (P * P) (P * Q),
            add_assoc (P * P) (-(P * Q)) (-(P * Q)), ← neg_add, ← sub_eq_add_neg]
    _ = (P * P - 2 * (P * Q)) + Q * Q := by rw [← m169_two_mul (P * Q)]

private theorem m169_sub_sub_sub_comm {F : Type u} [OrderedField F] (a b c d : F) :
    (a - b) - (c - d) = (a - c) - (b - d) := by
  calc (a - b) - (c - d)
    _ = (a - b) + (d - c) := by rw [sub_eq_add_neg (a - b), neg_sub c d]
    _ = (a + d) - (b + c) := sub_add_sub_comm a b d c
    _ = (a + d) - (c + b) := by rw [add_comm b c]
    _ = (a - c) + (d - b) := (sub_add_sub_comm a c d b).symm
    _ = (a - c) - (b - d) := by rw [← neg_sub b d, ← sub_eq_add_neg]

private theorem m169_div_nonneg {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m169_mul_le_mul_of_nonneg_left {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub c b a]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

private theorem m169_mul_le_mul_of_nonneg_right {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact m169_mul_le_mul_of_nonneg_left hab hc

private theorem m169_finSum_mul {F : Type u} [OrderedField F] :
    ∀ (n : Nat) (f : Fin n → F) (c : F),
      finSum n f * c = finSum n (fun i => f i * c)
  | 0, _, c => zero_mul c
  | n + 1, f, c => by
      show (finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) * c =
           finSum n (fun i => f (castSuccFin i) * c) + f (lastFin n) * c
      rw [add_mul, m169_finSum_mul n]

private theorem m169_finSum_le {F : Type u} [OrderedField F] :
    ∀ (n : Nat) (f g : Fin n → F), (∀ i, f i ≤ g i) → finSum n f ≤ finSum n g
  | 0, _, _, _ => le_refl 0
  | n + 1, f, g, hfg =>
      hyst_add_le_add
        (m169_finSum_le n (fun i => f (castSuccFin i)) (fun i => g (castSuccFin i))
          (fun i => hfg (castSuccFin i)))
        (hfg (lastFin n))

private theorem m169_finSum2_eval {F : Type u} [OrderedField F] (f : Fin 2 → F) :
    finSum 2 f = f m169_idx2_0 + f m169_idx2_1 := by
  show (0 + f m169_idx2_0) + f m169_idx2_1 = f m169_idx2_0 + f m169_idx2_1
  rw [zero_add]

private theorem m169_finSum3_eval {F : Type u} [OrderedField F] (f : Fin 3 → F) :
    finSum 3 f = (f m169_idx3_0 + f m169_idx3_1) + f m169_idx3_2 := by
  show ((0 + f m169_idx3_0) + f m169_idx3_1) + f m169_idx3_2 =
       (f m169_idx3_0 + f m169_idx3_1) + f m169_idx3_2
  rw [zero_add]

private theorem m169_eq_zero_of_add_nonneg_eq_zero {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl ha_pos =>
    have hpos : (0 : F) < a + b := add_pos_of_pos_of_nonneg ha_pos hb
    rw [hab] at hpos
    exact False.elim (OrderedField.lt_irrefl 0 hpos)
  | inr ha0 =>
    have ha_eq : a = 0 := ha0.symm
    have hb_eq : b = 0 := by
      rw [ha_eq, zero_add] at hab
      exact hab
    exact ⟨ha_eq, hb_eq⟩

private theorem m169_finSum_eq_zero_of_nonneg {F : Type u} [OrderedField F] :
    ∀ (n : Nat) (f : Fin n → F),
      (∀ i, (0 : F) ≤ f i) → finSum n f = 0 → ∀ i, f i = 0
  | 0, _, _, _, i => False.elim (not_lt_zero i.isLt)
  | n + 1, f, hf, hsum, i => by
      have hhead_nn : (0 : F) ≤ finSum n (fun j => f (castSuccFin j)) :=
        finSum_nonneg n _ (fun j => hf (castSuccFin j))
      have hsplit := m169_eq_zero_of_add_nonneg_eq_zero hhead_nn (hf (lastFin n)) hsum
      cases lt_or_eq_of_lt_succ i.isLt with
      | inl hlt =>
        let w : Fin n := ⟨i.val, hlt⟩
        have hw : i = castSuccFin w := fin_eq_of_val_eq rfl
        rw [hw]
        exact m169_finSum_eq_zero_of_nonneg n (fun j => f (castSuccFin j))
          (fun j => hf (castSuccFin j)) hsplit.1 w
      | inr heq =>
        have hlast : i = lastFin n := fin_eq_of_val_eq heq
        rw [hlast]
        exact hsplit.2

private theorem m169_eq_zero_of_sq_eq_zero {F : Type u} [OrderedField F]
    {x : F} (h : sq x = 0) : x = 0 := by
  cases OrderedField.lt_trichotomy x 0 with
  | inl hneg =>
    have hne : x ≠ 0 := fun hx => OrderedField.lt_irrefl 0 (hx ▸ hneg)
    have hpos : (0 : F) < sq x := sq_pos_of_ne_zero hne
    rw [h] at hpos
    exact False.elim (OrderedField.lt_irrefl 0 hpos)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hpos =>
      have hpos2 : (0 : F) < sq x := sq_pos_of_ne_zero (ne_of_gt hpos)
      rw [h] at hpos2
      exact False.elim (OrderedField.lt_irrefl 0 hpos2)

/-- Constructive finite weighted Cauchy-Schwarz inequality over `OrderedField F` (zero `sqrt`, zero axioms):
    `(∑_d x_d * r_d)^2 ≤ (∑_d g_d * x_d^2) * (∑_d r_d^2 / g_d)` for `g_d > 0`. -/
private theorem m169_weighted_cauchy_schwarz {F : Type u} [OrderedField F] {m : Nat}
    (g x r : Fin m → F) (hg : ∀ d, (0 : F) < g d) :
    sq (finSum m (fun d => x d * r d)) ≤
      finSum m (fun d => g d * sq (x d)) * finSum m (fun d => sq (r d) / g d) := by
  let A := finSum m (fun d => g d * sq (x d))
  let B := finSum m (fun d => sq (r d) / g d)
  let C := finSum m (fun d => x d * r d)
  have hB_term_nn : ∀ d, (0 : F) ≤ sq (r d) / g d :=
    fun d => m169_div_nonneg (sq_nonneg (r d)) (hg d)
  have hB_nn : (0 : F) ≤ B := finSum_nonneg m _ hB_term_nn
  cases (le_iff_lt_or_eq 0 B).mp hB_nn with
  | inr hB0_symm =>
    have hB0 : B = 0 := hB0_symm.symm
    have hEach0 : ∀ d, sq (r d) / g d = 0 :=
      m169_finSum_eq_zero_of_nonneg m _ hB_term_nn hB0
    have hr0 : ∀ d, r d = 0 := by
      intro d
      have hgd_ne : g d ≠ 0 := ne_of_gt (hg d)
      have hsq0 : sq (r d) = 0 := by
        calc sq (r d)
          _ = (sq (r d) / g d) * g d := (div_mul_cancel (sq (r d)) hgd_ne).symm
          _ = 0 * g d := by rw [hEach0 d]
          _ = 0 := zero_mul (g d)
      exact m169_eq_zero_of_sq_eq_zero hsq0
    have hC0 : C = 0 := by
      calc finSum m (fun d => x d * r d)
        _ = finSum m (fun _ => (0 : F)) := finSum_congr (fun d => by rw [hr0 d, mul_zero])
        _ = 0 := finSum_zero m
    show sq C ≤ A * B
    rw [hC0, hB0]
    unfold sq
    rw [mul_zero, mul_zero]
    exact le_refl 0
  | inl hB_pos =>
    let Q : Fin m → F := fun d => sq (B * (g d * x d) - C * r d) / g d
    have hQ_nn : (0 : F) ≤ finSum m Q :=
      finSum_nonneg m Q (fun d => m169_div_nonneg (sq_nonneg _) (hg d))
    have hQ_expand : ∀ d,
        Q d = (sq B * (g d * sq (x d)) - (2 * (B * C)) * (x d * r d)) + sq C * (sq (r d) / g d) := by
      intro d
      have hgd_ne : g d ≠ 0 := ne_of_gt (hg d)
      apply eq_of_mul_right_cancel hgd_ne
      have hLHS : Q d * g d = sq (B * (g d * x d) - C * r d) :=
        div_mul_cancel (sq (B * (g d * x d) - C * r d)) hgd_ne
      have hT1 : (sq B * (g d * sq (x d))) * g d = sq (B * (g d * x d)) := by
        calc (sq B * (g d * sq (x d))) * g d
          _ = sq B * ((g d * sq (x d)) * g d) := mul_assoc (sq B) _ (g d)
          _ = sq B * (sq (g d) * sq (x d)) := by
              unfold sq
              rw [mul_comm (g d * (x d * x d)) (g d), ← mul_assoc (g d) (g d) (x d * x d)]
          _ = sq B * sq (g d * x d) := by rw [← m169_sq_mul (g d) (x d)]
          _ = sq (B * (g d * x d)) := (m169_sq_mul B (g d * x d)).symm
      have hT2 : ((2 * (B * C)) * (x d * r d)) * g d =
          2 * ((B * (g d * x d)) * (C * r d)) := by
        calc ((2 * (B * C)) * (x d * r d)) * g d
          _ = (2 * (B * C)) * ((x d * r d) * g d) := mul_assoc (2 * (B * C)) _ (g d)
          _ = 2 * ((B * C) * ((g d * x d) * r d)) := by
              rw [mul_comm (x d * r d) (g d), ← mul_assoc (g d) (x d) (r d),
                  mul_assoc 2 (B * C) _]
          _ = 2 * ((B * (g d * x d)) * (C * r d)) := by
              rw [mul_mul_mul_comm B C (g d * x d) (r d)]
      have hT3 : (sq C * (sq (r d) / g d)) * g d = sq (C * r d) := by
        calc (sq C * (sq (r d) / g d)) * g d
          _ = sq C * ((sq (r d) / g d) * g d) := mul_assoc (sq C) _ (g d)
          _ = sq C * sq (r d) := by rw [div_mul_cancel (sq (r d)) hgd_ne]
          _ = sq (C * r d) := (m169_sq_mul C (r d)).symm
      rw [hLHS, add_mul, sub_mul, hT1, hT2, hT3]
      exact m169_sq_sub (B * (g d * x d)) (C * r d)
    have hSumQ : finSum m Q = B * (A * B - sq C) := by
      calc finSum m Q
        _ = finSum m (fun d =>
              (sq B * (g d * sq (x d)) - (2 * (B * C)) * (x d * r d)) +
              sq C * (sq (r d) / g d)) := finSum_congr hQ_expand
        _ = (finSum m (fun d => sq B * (g d * sq (x d))) -
             finSum m (fun d => (2 * (B * C)) * (x d * r d))) +
            finSum m (fun d => sq C * (sq (r d) / g d)) := by
              rw [finSum_add, finSum_sub]
        _ = (sq B * A - (2 * (B * C)) * C) + sq C * B := by
              rw [← mul_finSum m (sq B), ← mul_finSum m (2 * (B * C)), ← mul_finSum m (sq C)]
        _ = ((B * (A * B) - B * sq C) - B * sq C) + B * sq C := by
              have hBA : sq B * A = B * (A * B) := by
                unfold sq
                rw [mul_assoc B B A, mul_comm B A]
              have h2BC : (2 * (B * C)) * C = B * sq C + B * sq C := by
                unfold sq
                rw [mul_assoc 2 (B * C) C, mul_assoc B C C, m169_two_mul]
              rw [hBA, h2BC, mul_comm (sq C) B,
                  sub_eq_add_neg (B * (A * B)) (B * sq C + B * sq C),
                  neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
        _ = B * (A * B) - B * sq C := sub_add_cancel _ (B * sq C)
        _ = B * (A * B - sq C) := (mul_sub B (A * B) (sq C)).symm
    rw [hSumQ] at hQ_nn
    have hInvPos : (0 : F) ≤ inv B := le_of_lt (inv_pos hB_pos)
    have hMul := m169_mul_le_mul_of_nonneg_left hQ_nn hInvPos
    rw [mul_zero, ← mul_assoc (inv B) B (A * B - sq C),
        inv_mul_cancel (ne_of_gt hB_pos), one_mul] at hMul
    exact hyst_sub_nonneg_iff.mp hMul

private theorem m169_coboundary_sub {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (u1 u0 : Fin V → F) (e : Fin E) :
    coboundary G (fun k => u1 k - u0 k) e = coboundary G u1 e - coboundary G u0 e :=
  m169_sub_sub_sub_comm (u1 (G.src e)) (u0 (G.src e)) (u1 (G.dst e)) (u0 (G.dst e))

private theorem m169_divergence_sub {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (i1 i0 : Fin E → F) (k : Fin V) :
    divergence G (fun e => i1 e - i0 e) k = divergence G i1 k - divergence G i0 k := by
  unfold divergence
  rw [← finSum_sub]
  apply finSum_congr
  intro e
  exact m169_sub_sub_sub_comm
    (if G.src e = k then i1 e else 0)
    (if G.src e = k then i0 e else 0)
    (if G.dst e = k then i1 e else 0)
    (if G.dst e = k then i0 e else 0) |> fun h => by
      have hSrc : (if G.src e = k then i1 e - i0 e else 0) =
          (if G.src e = k then i1 e else 0) - (if G.src e = k then i0 e else 0) := by
        cases (inferInstance : Decidable (G.src e = k)) with
        | isTrue hs => rw [if_pos hs, if_pos hs, if_pos hs]
        | isFalse hs => rw [if_neg hs, if_neg hs, if_neg hs, sub_self]
      have hDst : (if G.dst e = k then i1 e - i0 e else 0) =
          (if G.dst e = k then i1 e else 0) - (if G.dst e = k then i0 e else 0) := by
        cases (inferInstance : Decidable (G.dst e = k)) with
        | isTrue hd => rw [if_pos hd, if_pos hd, if_pos hd]
        | isFalse hd => rw [if_neg hd, if_neg hd, if_neg hd, sub_self]
      rw [hSrc, hDst]
      exact h

/-- Master Two-Subnetwork Masked Green-Gauss Lemma: vanishes on fixed inputs (`phi k = 0` when
    `isInput k = true`) and projects combined nodal divergence directly onto output ports. -/
private theorem m169_masked_green_gauss {F : Type u} [OrderedField F] {V E_lin E_nl : Nat}
    (N : m169_LearningNetwork V E_lin E_nl)
    (hDisjoint : ∀ k : Fin V, N.isInput k = true → N.isOutput k = false)
    (phi jOut : Fin V → F)
    (i_lin : Fin E_lin → F) (i_nl : Fin E_nl → F)
    (hPhiIn : ∀ k : Fin V, N.isInput k = true → phi k = 0)
    (hDiv : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N i_lin i_nl k = if N.isOutput k = true then jOut k else 0) :
    dot (coboundary N.G_lin phi) i_lin + dot (coboundary N.G_nl phi) i_nl =
      m169_outputDot N.isOutput phi jOut := by
  rw [discrete_green_gauss N.G_lin phi i_lin, discrete_green_gauss N.G_nl phi i_nl]
  unfold dot m169_outputDot
  rw [← finSum_add]
  apply finSum_congr
  intro k
  rw [← mul_add]
  change phi k * m169_totalDivergence N i_lin i_nl k =
    if N.isOutput k = true then phi k * jOut k else 0
  cases hIn : N.isInput k with
  | true =>
    have hOutFalse : N.isOutput k = false := hDisjoint k hIn
    rw [hPhiIn k hIn, zero_mul, hOutFalse]
    rfl
  | false =>
    rw [hDiv k hIn]
    cases N.isOutput k with
    | true => rfl
    | false => exact mul_zero (phi k)

private theorem m169_outputDot_zero_right {F : Type u} [OrderedField F] {V : Nat}
    (isOutput : Fin V → Bool) (x : Fin V → F) :
    m169_outputDot isOutput x (fun _ => (0 : F)) = 0 := by
  unfold m169_outputDot
  calc finSum V (fun k => if isOutput k = true then x k * 0 else 0)
    _ = finSum V (fun _ => (0 : F)) := finSum_congr (fun k => by
          cases isOutput k with
          | true => exact mul_zero (x k)
          | false => rfl)
    _ = 0 := finSum_zero V

private theorem m169_outputDot_neg_scale {F : Type u} [OrderedField F] {V : Nat}
    (isOutput : Fin V → Bool) (phi err : Fin V → F) (beta : F) :
    m169_outputDot isOutput phi (fun k => -(beta * err k)) =
      -(beta * m169_outputDot isOutput err phi) := by
  unfold m169_outputDot
  rw [mul_finSum, ← finSum_neg]
  apply finSum_congr
  intro k
  cases isOutput k with
  | false =>
    change (0 : F) = -(beta * 0)
    rw [mul_zero, neg_zero]
  | true =>
    change phi k * (-(beta * err k)) = -(beta * (err k * phi k))
    rw [mul_neg, ← mul_assoc (phi k) beta (err k),
        mul_comm (phi k) beta, mul_assoc beta (phi k) (err k),
        mul_comm (phi k) (err k)]

-- ============================================================================
-- THEOREM 1: EXACT FINITE-NUDGE, FINITE-JUMP TELLEGEN-KRON SECANT IDENTITY
-- ============================================================================
/-- **Theorem 1 (`m169_exact_finite_nudge_jump_tellegen_kron_identity`)**:
    From raw coboundary potential drops and nodal divergence KCL alone (zero energy or gradient
    postulates), comparing the free equilibrium `u0` (at conductances `g`), ANY finitely-nudged
    equilibrium `ub` (at `g`, driven by output current injection `-beta * (u0 - uTarget)` with
    `beta ≠ 0`), and ANY finite-jump free equilibrium `u0'` (at discrete updated conductances
    `g' = g + Δg`) yields BOTH:
    1. The exact finite-nudge, finite-jump Tellegen-Kron secant identity for `(u0 - uTarget)ᵀ(u0' - u0)`,
    2. The exact finite-step quadratic output loss change `L(u0') - L(u0)`. -/
theorem m169_exact_finite_nudge_jump_tellegen_kron_identity
    {F : Type u} [OrderedField F] {V E_lin E_nl : Nat}
    (N : m169_LearningNetwork V E_lin E_nl)
    (hDisjoint : ∀ k : Fin V, N.isInput k = true → N.isOutput k = false)
    (g g' : Fin E_lin → F) (u0 ub u0' uTarget : Fin V → F)
    (iNl0 iNlb iNl0' : Fin E_nl → F) (beta : F) (hBeta : beta ≠ 0)
    (hFixedIn_b : ∀ k : Fin V, N.isInput k = true → ub k = u0 k)
    (hFixedIn_g : ∀ k : Fin V, N.isInput k = true → u0' k = u0 k)
    (hKCL_0 : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N (m169_linCurrent N.G_lin g u0) iNl0 k = 0)
    (hKCL_b : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N (m169_linCurrent N.G_lin g ub) iNlb k =
        if N.isOutput k = true then -(beta * (u0 k - uTarget k)) else 0)
    (hKCL_g : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N (m169_linCurrent N.G_lin g' u0') iNl0' k = 0) :
    (m169_outputDot N.isOutput (fun k => u0 k - uTarget k) (fun k => u0' k - u0 k) =
      (finSum E_lin (fun e =>
        (g' e - g e) *
          ((coboundary N.G_lin ub e - coboundary N.G_lin u0 e) * coboundary N.G_lin u0' e)) -
       finSum E_nl (fun d =>
        m169_secantCrossDefect
          (coboundary N.G_nl u0 d) (coboundary N.G_nl ub d) (coboundary N.G_nl u0' d)
          (iNl0 d) (iNlb d) (iNl0' d))) / beta) ∧
    (m169_quadOutputLoss N.isOutput u0' uTarget - m169_quadOutputLoss N.isOutput u0 uTarget =
      m169_outputDot N.isOutput (fun k => u0 k - uTarget k) (fun k => u0' k - u0 k) +
        m169_outputDot N.isOutput (fun k => u0' k - u0 k) (fun k => u0' k - u0 k) / 2) := by
  let du_g : Fin V → F := fun k => u0' k - u0 k
  let du_b : Fin V → F := fun k => ub k - u0 k
  let diLin_b : Fin E_lin → F := fun e =>
    m169_linCurrent N.G_lin g ub e - m169_linCurrent N.G_lin g u0 e
  let diNl_b : Fin E_nl → F := fun d => iNlb d - iNl0 d
  let diLin_g : Fin E_lin → F := fun e =>
    m169_linCurrent N.G_lin g' u0' e - m169_linCurrent N.G_lin g u0 e
  let diNl_g : Fin E_nl → F := fun d => iNl0' d - iNl0 d

  have hPhiIn_g : ∀ k : Fin V, N.isInput k = true → du_g k = 0 := by
    intro k hk
    show u0' k - u0 k = 0
    rw [hFixedIn_g k hk, sub_self]

  have hPhiIn_b : ∀ k : Fin V, N.isInput k = true → du_b k = 0 := by
    intro k hk
    show ub k - u0 k = 0
    rw [hFixedIn_b k hk, sub_self]

  have hDiv_b : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N diLin_b diNl_b k =
        if N.isOutput k = true then -(beta * (u0 k - uTarget k)) else 0 := by
    intro k hk
    unfold m169_totalDivergence
    rw [m169_divergence_sub, m169_divergence_sub, sub_add_sub_comm]
    change m169_totalDivergence N (m169_linCurrent N.G_lin g ub) iNlb k -
           m169_totalDivergence N (m169_linCurrent N.G_lin g u0) iNl0 k = _
    rw [hKCL_b k hk, hKCL_0 k hk, sub_zero]

  have hDiv_g : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N diLin_g diNl_g k =
        if N.isOutput k = true then (0 : F) else 0 := by
    intro k hk
    unfold m169_totalDivergence
    rw [m169_divergence_sub, m169_divergence_sub, sub_add_sub_comm]
    change m169_totalDivergence N (m169_linCurrent N.G_lin g' u0') iNl0' k -
           m169_totalDivergence N (m169_linCurrent N.G_lin g u0) iNl0 k = _
    rw [hKCL_g k hk, hKCL_0 k hk, sub_self]
    cases N.isOutput k with
    | true => rfl
    | false => rfl

  have hT1 := m169_masked_green_gauss N hDisjoint du_g
    (fun k => -(beta * (u0 k - uTarget k))) diLin_b diNl_b hPhiIn_g hDiv_b
  have hT2 := m169_masked_green_gauss N hDisjoint du_b
    (fun _ => (0 : F)) diLin_g diNl_g hPhiIn_b hDiv_g
  rw [m169_outputDot_zero_right] at hT2

  have hOutBeta := m169_outputDot_neg_scale N.isOutput du_g (fun k => u0 k - uTarget k) beta

  have hLinCancel :
      dot (coboundary N.G_lin du_g) diLin_b - dot (coboundary N.G_lin du_b) diLin_g =
      -(finSum E_lin (fun e =>
        (g' e - g e) *
          ((coboundary N.G_lin ub e - coboundary N.G_lin u0 e) * coboundary N.G_lin u0' e))) := by
    unfold dot
    rw [← finSum_sub, ← finSum_neg]
    apply finSum_congr
    intro e
    rw [m169_coboundary_sub N.G_lin u0' u0 e, m169_coboundary_sub N.G_lin ub u0 e]
    show (coboundary N.G_lin u0' e - coboundary N.G_lin u0 e) *
          (g e * coboundary N.G_lin ub e - g e * coboundary N.G_lin u0 e) -
        (coboundary N.G_lin ub e - coboundary N.G_lin u0 e) *
          (g' e * coboundary N.G_lin u0' e - g e * coboundary N.G_lin u0 e) =
      -((g' e - g e) *
          ((coboundary N.G_lin ub e - coboundary N.G_lin u0 e) * coboundary N.G_lin u0' e))
    let v0 := coboundary N.G_lin u0 e
    let vb := coboundary N.G_lin ub e
    let v0' := coboundary N.G_lin u0' e
    calc (v0' - v0) * (g e * vb - g e * v0) - (vb - v0) * (g' e * v0' - g e * v0)
      _ = (v0' - v0) * (g e * (vb - v0)) - (vb - v0) * (g' e * v0' - g e * v0) := by
          rw [← mul_sub (g e) vb v0]
      _ = (vb - v0) * (g e * (v0' - v0)) - (vb - v0) * (g' e * v0' - g e * v0) := by
          rw [← mul_assoc (v0' - v0) (g e) (vb - v0), mul_comm (v0' - v0) (g e),
              mul_assoc (g e) (v0' - v0) (vb - v0), mul_comm (v0' - v0) (vb - v0),
              ← mul_assoc (g e) (vb - v0) (v0' - v0), mul_comm (g e) (vb - v0),
              mul_assoc (vb - v0) (g e) (v0' - v0)]
      _ = (vb - v0) * ((g e * v0' - g e * v0) - (g' e * v0' - g e * v0)) := by
          rw [← mul_sub (vb - v0), mul_sub (g e) v0' v0]
      _ = (vb - v0) * (g e * v0' - g' e * v0') := by
          have hSub : (g e * v0' - g e * v0) - (g' e * v0' - g e * v0) =
              g e * v0' - g' e * v0' := by
            rw [sub_eq_add_neg (g e * v0' - g e * v0), sub_eq_add_neg (g' e * v0'),
                neg_add, neg_neg, add_comm (-(g' e * v0')) (g e * v0),
                ← add_assoc (g e * v0' - g e * v0) (g e * v0) (-(g' e * v0')),
                sub_add_cancel, ← sub_eq_add_neg]
          rw [hSub]
      _ = (vb - v0) * ((-(g' e - g e)) * v0') := by
          rw [← sub_mul (g e) (g' e) v0', ← neg_sub (g' e) (g e)]
      _ = -((g' e - g e) * ((vb - v0) * v0')) := by
          rw [← mul_assoc (vb - v0) (-(g' e - g e)) v0',
              mul_comm (vb - v0) (-(g' e - g e)),
              mul_assoc (-(g' e - g e)) (vb - v0) v0',
              neg_mul]

  have hNlDiff :
      dot (coboundary N.G_nl du_g) diNl_b - dot (coboundary N.G_nl du_b) diNl_g =
      finSum E_nl (fun d =>
        m169_secantCrossDefect
          (coboundary N.G_nl u0 d) (coboundary N.G_nl ub d) (coboundary N.G_nl u0' d)
          (iNl0 d) (iNlb d) (iNl0' d)) := by
    unfold dot m169_secantCrossDefect
    rw [← finSum_sub]
    apply finSum_congr
    intro d
    rw [m169_coboundary_sub N.G_nl u0' u0 d, m169_coboundary_sub N.G_nl ub u0 d]

  have hSubT :
      (dot (coboundary N.G_lin du_g) diLin_b + dot (coboundary N.G_nl du_g) diNl_b) -
      (dot (coboundary N.G_lin du_b) diLin_g + dot (coboundary N.G_nl du_b) diNl_g) =
      -(beta * m169_outputDot N.isOutput (fun k => u0 k - uTarget k) du_g) := by
    rw [hT1, hT2, sub_zero, hOutBeta]

  have hRearr :
      (dot (coboundary N.G_lin du_g) diLin_b + dot (coboundary N.G_nl du_g) diNl_b) -
      (dot (coboundary N.G_lin du_b) diLin_g + dot (coboundary N.G_nl du_b) diNl_g) =
      (dot (coboundary N.G_lin du_g) diLin_b - dot (coboundary N.G_lin du_b) diLin_g) +
      (dot (coboundary N.G_nl du_g) diNl_b - dot (coboundary N.G_nl du_b) diNl_g) :=
    (sub_add_sub_comm _ _ _ _).symm

  rw [hRearr, hLinCancel, hNlDiff] at hSubT
  have hNegBoth := congrArg Neg.neg hSubT
  rw [neg_neg, neg_add, neg_neg, ← sub_eq_add_neg] at hNegBoth
  have hPart1 :
      m169_outputDot N.isOutput (fun k => u0 k - uTarget k) du_g =
      (finSum E_lin (fun e =>
        (g' e - g e) *
          ((coboundary N.G_lin ub e - coboundary N.G_lin u0 e) * coboundary N.G_lin u0' e)) -
       finSum E_nl (fun d =>
        m169_secantCrossDefect
          (coboundary N.G_nl u0 d) (coboundary N.G_nl ub d) (coboundary N.G_nl u0' d)
          (iNl0 d) (iNlb d) (iNl0' d))) / beta :=
    (eq_div_iff_mul_eq hBeta).mpr hNegBoth.symm

  have hPart2 :
      m169_quadOutputLoss N.isOutput u0' uTarget - m169_quadOutputLoss N.isOutput u0 uTarget =
      m169_outputDot N.isOutput (fun k => u0 k - uTarget k) du_g +
        m169_outputDot N.isOutput du_g du_g / 2 := by
    apply eq_of_mul_right_cancel two_ne_zero
    unfold m169_quadOutputLoss m169_outputDot
    rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero,
        add_mul, div_mul_cancel _ two_ne_zero, ← finSum_sub,
        m169_finSum_mul, ← finSum_add]
    apply finSum_congr
    intro k
    cases N.isOutput k with
    | false =>
      change (0 : F) - 0 = 0 * 2 + 0
      rw [sub_self, zero_mul, add_zero]
    | true =>
      change sq (u0' k - uTarget k) - sq (u0 k - uTarget k) =
        ((u0 k - uTarget k) * du_g k) * 2 + du_g k * du_g k
      let a := u0 k - uTarget k
      let d := u0' k - u0 k
      have hSplit : u0' k - uTarget k = a + d := by
        calc u0' k - uTarget k
          _ = (u0' k - u0 k) + (u0 k - uTarget k) := (sub_add_sub_cancel (u0' k) (u0 k) (uTarget k)).symm
          _ = a + d := add_comm d a
      rw [hSplit, m169_sq_add a d]
      calc ((sq a + 2 * (a * d)) + sq d) - sq a
        _ = ((2 * (a * d) + sq d) + sq a) - sq a := by
            rw [add_comm (sq a) (2 * (a * d)), add_assoc (2 * (a * d)) (sq a) (sq d),
                add_comm (sq a) (sq d), ← add_assoc]
        _ = 2 * (a * d) + sq d := add_sub_cancel _ (sq a)
        _ = (a * d) * 2 + d * d := by rw [mul_comm 2 (a * d)]; rfl

  exact ⟨hPart1, hPart2⟩

-- ============================================================================
-- THEOREM 2: EXACT FINITE-BETA NONLINEAR TANGENT GRADIENT DECOMPOSITION
-- ============================================================================
/-- **Theorem 2 (`m169_exact_finite_beta_nonlinear_tangent_decomposition`)**:
    For ANY finite output current nudge `beta ≠ 0` and ANY trainable branch `p`, comparing the
    tangent sensitivity state `du` (satisfying linearized KCL around `u0` with nonlinear
    differential conductances `gDiffNl`) against the finitely-nudged physical state `ub` yields
    the exact non-asymptotic decomposition of `∂L/∂g_p` into the local Cross-Bilinear Adjoint
    estimator `((v_p^β - v_p^0) * v_p^0) / β` minus `(1 / β) * ∑_d dv_d * R_d(v_d^0, v_d^β)`. -/
theorem m169_exact_finite_beta_nonlinear_tangent_decomposition
    {F : Type u} [OrderedField F] {V E_lin E_nl : Nat}
    (N : m169_LearningNetwork V E_lin E_nl)
    (hDisjoint : ∀ k : Fin V, N.isInput k = true → N.isOutput k = false)
    (g : Fin E_lin → F) (gDiffNl : Fin E_nl → F)
    (u0 ub du uTarget : Fin V → F) (iNl0 iNlb : Fin E_nl → F)
    (p : Fin E_lin) (beta : F) (hBeta : beta ≠ 0)
    (hFixedIn_b  : ∀ k : Fin V, N.isInput k = true → ub k = u0 k)
    (hFixedIn_du : ∀ k : Fin V, N.isInput k = true → du k = 0)
    (hKCL_0 : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N (m169_linCurrent N.G_lin g u0) iNl0 k = 0)
    (hKCL_b : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N (m169_linCurrent N.G_lin g ub) iNlb k =
        if N.isOutput k = true then -(beta * (u0 k - uTarget k)) else 0)
    (hTangentKCL : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N
        (fun e => g e * coboundary N.G_lin du e + (if p = e then coboundary N.G_lin u0 p else 0))
        (fun d => gDiffNl d * coboundary N.G_nl du d) k = 0) :
    m169_outputDot N.isOutput (fun k => u0 k - uTarget k) du =
      m169_crossBilinearEst (coboundary N.G_lin u0 p) (coboundary N.G_lin ub p) beta -
        finSum E_nl (fun d =>
          coboundary N.G_nl du d *
            m169_bregmanChordDefect (iNl0 d) (iNlb d) (gDiffNl d)
              (coboundary N.G_nl u0 d) (coboundary N.G_nl ub d)) / beta := by
  let du_b : Fin V → F := fun k => ub k - u0 k
  let diLin_b : Fin E_lin → F := fun e =>
    m169_linCurrent N.G_lin g ub e - m169_linCurrent N.G_lin g u0 e
  let diNl_b : Fin E_nl → F := fun d => iNlb d - iNl0 d
  let iLin_tan : Fin E_lin → F := fun e =>
    g e * coboundary N.G_lin du e + (if p = e then coboundary N.G_lin u0 p else 0)
  let iNl_tan : Fin E_nl → F := fun d => gDiffNl d * coboundary N.G_nl du d

  have hPhiIn_b : ∀ k : Fin V, N.isInput k = true → du_b k = 0 := by
    intro k hk
    show ub k - u0 k = 0
    rw [hFixedIn_b k hk, sub_self]

  have hDiv_b : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N diLin_b diNl_b k =
        if N.isOutput k = true then -(beta * (u0 k - uTarget k)) else 0 := by
    intro k hk
    unfold m169_totalDivergence
    rw [m169_divergence_sub, m169_divergence_sub, sub_add_sub_comm]
    change m169_totalDivergence N (m169_linCurrent N.G_lin g ub) iNlb k -
           m169_totalDivergence N (m169_linCurrent N.G_lin g u0) iNl0 k = _
    rw [hKCL_b k hk, hKCL_0 k hk, sub_zero]

  have hDiv_tan : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N iLin_tan iNl_tan k =
        if N.isOutput k = true then (0 : F) else 0 := by
    intro k hk
    rw [hTangentKCL k hk]
    cases N.isOutput k with
    | true => rfl
    | false => rfl

  have hT1 := m169_masked_green_gauss N hDisjoint du
    (fun k => -(beta * (u0 k - uTarget k))) diLin_b diNl_b hFixedIn_du hDiv_b
  have hT2 := m169_masked_green_gauss N hDisjoint du_b
    (fun _ => (0 : F)) iLin_tan iNl_tan hPhiIn_b hDiv_tan
  rw [m169_outputDot_zero_right] at hT2
  have hOutBeta := m169_outputDot_neg_scale N.isOutput du (fun k => u0 k - uTarget k) beta

  have hLinTan :
      dot (coboundary N.G_lin du) diLin_b - dot (coboundary N.G_lin du_b) iLin_tan =
      -((coboundary N.G_lin ub p - coboundary N.G_lin u0 p) * coboundary N.G_lin u0 p) := by
    unfold dot
    rw [← finSum_sub]
    have hTerm : ∀ e : Fin E_lin,
        coboundary N.G_lin du e * diLin_b e - coboundary N.G_lin du_b e * iLin_tan e =
        -(if p = e then (coboundary N.G_lin ub e - coboundary N.G_lin u0 e) *
            coboundary N.G_lin u0 p else 0) := by
      intro e
      rw [m169_coboundary_sub N.G_lin ub u0 e]
      let dv := coboundary N.G_lin du e
      let dvb := coboundary N.G_lin ub e - coboundary N.G_lin u0 e
      show dv * (g e * coboundary N.G_lin ub e - g e * coboundary N.G_lin u0 e) -
           dvb * (g e * dv + (if p = e then coboundary N.G_lin u0 p else 0)) =
           -(if p = e then dvb * coboundary N.G_lin u0 p else 0)
      have hSame : dv * (g e * coboundary N.G_lin ub e - g e * coboundary N.G_lin u0 e) =
          dvb * (g e * dv) := by
        rw [← mul_sub (g e), ← mul_assoc dv (g e) dvb, mul_comm dv (g e),
            mul_assoc (g e) dv dvb, mul_comm dv dvb, ← mul_assoc (g e) dvb dv,
            mul_comm (g e) dvb, mul_assoc dvb (g e) dv]
      rw [hSame, mul_add dvb (g e * dv) _, sub_eq_add_neg (dvb * (g e * dv)),
          neg_add, ← add_assoc, add_neg_cancel, zero_add, mul_ite_zero]
    rw [finSum_congr hTerm, finSum_neg, finSum_ite_eq E_lin p]

  have hNlTan :
      dot (coboundary N.G_nl du) diNl_b - dot (coboundary N.G_nl du_b) iNl_tan =
      finSum E_nl (fun d =>
        coboundary N.G_nl du d *
          m169_bregmanChordDefect (iNl0 d) (iNlb d) (gDiffNl d)
            (coboundary N.G_nl u0 d) (coboundary N.G_nl ub d)) := by
    unfold dot m169_bregmanChordDefect
    rw [← finSum_sub]
    apply finSum_congr
    intro d
    rw [m169_coboundary_sub N.G_nl ub u0 d]
    let dvd := coboundary N.G_nl du d
    let dvdb := coboundary N.G_nl ub d - coboundary N.G_nl u0 d
    show dvd * (iNlb d - iNl0 d) - dvdb * (gDiffNl d * dvd) =
         dvd * ((iNlb d - iNl0 d) - gDiffNl d * dvdb)
    have hSwap : dvdb * (gDiffNl d * dvd) = dvd * (gDiffNl d * dvdb) := by
      rw [← mul_assoc dvdb (gDiffNl d) dvd, mul_comm (dvdb * gDiffNl d) dvd,
          mul_comm dvdb (gDiffNl d)]
    rw [hSwap, ← mul_sub dvd]

  have hSubT :
      (dot (coboundary N.G_lin du) diLin_b + dot (coboundary N.G_nl du) diNl_b) -
      (dot (coboundary N.G_lin du_b) iLin_tan + dot (coboundary N.G_nl du_b) iNl_tan) =
      -(beta * m169_outputDot N.isOutput (fun k => u0 k - uTarget k) du) := by
    rw [hT1, hT2, sub_zero, hOutBeta]

  have hRearr :
      (dot (coboundary N.G_lin du) diLin_b + dot (coboundary N.G_nl du) diNl_b) -
      (dot (coboundary N.G_lin du_b) iLin_tan + dot (coboundary N.G_nl du_b) iNl_tan) =
      (dot (coboundary N.G_lin du) diLin_b - dot (coboundary N.G_lin du_b) iLin_tan) +
      (dot (coboundary N.G_nl du) diNl_b - dot (coboundary N.G_nl du_b) iNl_tan) :=
    (sub_add_sub_comm _ _ _ _).symm

  rw [hRearr, hLinTan, hNlTan] at hSubT
  have hNegBoth := congrArg Neg.neg hSubT
  rw [neg_neg, neg_add, neg_neg, ← sub_eq_add_neg] at hNegBoth
  have hDivBoth :
      m169_outputDot N.isOutput (fun k => u0 k - uTarget k) du =
      (((coboundary N.G_lin ub p - coboundary N.G_lin u0 p) * coboundary N.G_lin u0 p) -
       finSum E_nl (fun d =>
        coboundary N.G_nl du d *
          m169_bregmanChordDefect (iNl0 d) (iNlb d) (gDiffNl d)
            (coboundary N.G_nl u0 d) (coboundary N.G_nl ub d))) / beta :=
    (eq_div_iff_mul_eq hBeta).mpr hNegBoth.symm
  rw [hDivBoth, div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
  rfl

-- ============================================================================
-- THEOREM 3: EXACT ZERO-BIAS FINITE-BETA ADJOINT ON LINEAR & ACTIVE-CONE MESHES
-- ============================================================================
/-- **Theorem 3 (`m169_exact_zero_bias_finite_beta_linear_and_active_cone_relu`)**:
    Whenever every nonlinear branch stays inside its active affine cone under the finite nudge
    `beta ≠ 0` (`iNlb d - iNl0 d = gDiffNl d * (v_d^β - v_d^0)`, which holds vacuously for
    arbitrary multi-output linear resistive networks `E_nl = 0` and identically across active
    orthants of piecewise-affine ReLU diode networks), the 2-phase Cross-Bilinear Adjoint rule
    recovers the EXACT loss gradient `∂L/∂g_p` with ZERO `O(β)` truncation error at ANY `beta ≠ 0`. -/
theorem m169_exact_zero_bias_finite_beta_linear_and_active_cone_relu
    {F : Type u} [OrderedField F] {V E_lin E_nl : Nat}
    (N : m169_LearningNetwork V E_lin E_nl)
    (hDisjoint : ∀ k : Fin V, N.isInput k = true → N.isOutput k = false)
    (g : Fin E_lin → F) (gDiffNl : Fin E_nl → F)
    (u0 ub du uTarget : Fin V → F) (iNl0 iNlb : Fin E_nl → F)
    (p : Fin E_lin) (beta : F) (hBeta : beta ≠ 0)
    (hFixedIn_b  : ∀ k : Fin V, N.isInput k = true → ub k = u0 k)
    (hFixedIn_du : ∀ k : Fin V, N.isInput k = true → du k = 0)
    (hKCL_0 : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N (m169_linCurrent N.G_lin g u0) iNl0 k = 0)
    (hKCL_b : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N (m169_linCurrent N.G_lin g ub) iNlb k =
        if N.isOutput k = true then -(beta * (u0 k - uTarget k)) else 0)
    (hTangentKCL : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N
        (fun e => g e * coboundary N.G_lin du e + (if p = e then coboundary N.G_lin u0 p else 0))
        (fun d => gDiffNl d * coboundary N.G_nl du d) k = 0)
    (hActiveCone : ∀ d : Fin E_nl,
      iNlb d - iNl0 d = gDiffNl d * (coboundary N.G_nl ub d - coboundary N.G_nl u0 d)) :
    m169_outputDot N.isOutput (fun k => u0 k - uTarget k) du =
      m169_crossBilinearEst (coboundary N.G_lin u0 p) (coboundary N.G_lin ub p) beta := by
  rw [m169_exact_finite_beta_nonlinear_tangent_decomposition N hDisjoint g gDiffNl
        u0 ub du uTarget iNl0 iNlb p beta hBeta hFixedIn_b hFixedIn_du hKCL_0 hKCL_b hTangentKCL]
  have hZeroSum :
      finSum E_nl (fun d =>
        coboundary N.G_nl du d *
          m169_bregmanChordDefect (iNl0 d) (iNlb d) (gDiffNl d)
            (coboundary N.G_nl u0 d) (coboundary N.G_nl ub d)) = 0 := by
    calc finSum E_nl (fun d =>
          coboundary N.G_nl du d *
            m169_bregmanChordDefect (iNl0 d) (iNlb d) (gDiffNl d)
              (coboundary N.G_nl u0 d) (coboundary N.G_nl ub d))
      _ = finSum E_nl (fun _ => (0 : F)) := finSum_congr (fun d => by
            unfold m169_bregmanChordDefect
            rw [hActiveCone d, sub_self, mul_zero])
      _ = 0 := finSum_zero E_nl
  rw [hZeroSum, div_eq_mul_inv, zero_mul, sub_zero]

-- ============================================================================
-- THEOREM 4: EXACT PASSIVE SWITCH-RESISTOR SHUNT GRADIENT RECOVERY
-- ============================================================================
/-- **Theorem 4 (`m169_passive_switch_resistor_nudge_exact_shunt_gradient`)**:
    In a single-output COTS learning circuit (`kOut`) where nudging is performed WITHOUT an active
    current-source DAC simply by closing a passive switch resistor to `uTargetPort` (injecting
    measured switch shunt current `iSw ≠ 0` into `kOut` despite Thévenin voltage-divider loading),
    the shunt-normalized Cross-Bilinear rule `(((uTargetPort - u0_out) * (v_p^{sw} - v_p^0)) * v_p^0) / iSw`
    recovers the EXACT gradient `(u0_out - uTargetPort) * du_out` at arbitrary switch conductance! -/
theorem m169_passive_switch_resistor_nudge_exact_shunt_gradient
    {F : Type u} [OrderedField F] {V E_lin E_nl : Nat}
    (N : m169_LearningNetwork V E_lin E_nl)
    (hDisjoint : ∀ k : Fin V, N.isInput k = true → N.isOutput k = false)
    (kOut : Fin V)
    (hSingleOut : ∀ k : Fin V, (N.isOutput k = true) ↔ (kOut = k))
    (g : Fin E_lin → F) (gDiffNl : Fin E_nl → F)
    (u0 uSw du : Fin V → F) (iNl0 iNlSw : Fin E_nl → F)
    (uTargetPort iSw : F) (hiSw : iSw ≠ 0) (p : Fin E_lin)
    (hFixedIn_sw : ∀ k : Fin V, N.isInput k = true → uSw k = u0 k)
    (hFixedIn_du : ∀ k : Fin V, N.isInput k = true → du k = 0)
    (hKCL_0 : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N (m169_linCurrent N.G_lin g u0) iNl0 k = 0)
    (hKCL_sw : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N (m169_linCurrent N.G_lin g uSw) iNlSw k =
        if N.isOutput k = true then iSw else 0)
    (hTangentKCL : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N
        (fun e => g e * coboundary N.G_lin du e + (if p = e then coboundary N.G_lin u0 p else 0))
        (fun d => gDiffNl d * coboundary N.G_nl du d) k = 0)
    (hActiveCone : ∀ d : Fin E_nl,
      iNlSw d - iNl0 d = gDiffNl d * (coboundary N.G_nl uSw d - coboundary N.G_nl u0 d)) :
    (u0 kOut - uTargetPort) * du kOut =
      m169_passiveSwitchShuntEst (u0 kOut) uTargetPort iSw
        (coboundary N.G_lin u0 p) (coboundary N.G_lin uSw p) := by
  let du_sw : Fin V → F := fun k => uSw k - u0 k
  let diLin_sw : Fin E_lin → F := fun e =>
    m169_linCurrent N.G_lin g uSw e - m169_linCurrent N.G_lin g u0 e
  let diNl_sw : Fin E_nl → F := fun d => iNlSw d - iNl0 d
  let iLin_tan : Fin E_lin → F := fun e =>
    g e * coboundary N.G_lin du e + (if p = e then coboundary N.G_lin u0 p else 0)
  let iNl_tan : Fin E_nl → F := fun d => gDiffNl d * coboundary N.G_nl du d

  have hPhiIn_sw : ∀ k : Fin V, N.isInput k = true → du_sw k = 0 := by
    intro k hk
    show uSw k - u0 k = 0
    rw [hFixedIn_sw k hk, sub_self]

  have hDiv_sw : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N diLin_sw diNl_sw k =
        if N.isOutput k = true then iSw else 0 := by
    intro k hk
    unfold m169_totalDivergence
    rw [m169_divergence_sub, m169_divergence_sub, sub_add_sub_comm]
    change m169_totalDivergence N (m169_linCurrent N.G_lin g uSw) iNlSw k -
           m169_totalDivergence N (m169_linCurrent N.G_lin g u0) iNl0 k = _
    rw [hKCL_sw k hk, hKCL_0 k hk, sub_zero]

  have hDiv_tan : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N iLin_tan iNl_tan k =
        if N.isOutput k = true then (0 : F) else 0 := by
    intro k hk
    rw [hTangentKCL k hk]
    cases N.isOutput k with
    | true => rfl
    | false => rfl

  have hT1 := m169_masked_green_gauss N hDisjoint du
    (fun _ => iSw) diLin_sw diNl_sw hFixedIn_du hDiv_sw
  have hT2 := m169_masked_green_gauss N hDisjoint du_sw
    (fun _ => (0 : F)) iLin_tan iNl_tan hPhiIn_sw hDiv_tan
  rw [m169_outputDot_zero_right] at hT2

  have hSingleCollapse : m169_outputDot N.isOutput du (fun _ => iSw) = du kOut * iSw := by
    unfold m169_outputDot
    calc finSum V (fun k => if N.isOutput k = true then du k * iSw else 0)
      _ = finSum V (fun k => if kOut = k then du k * iSw else 0) := finSum_congr (fun k => by
            cases hOut : N.isOutput k with
            | true =>
              have hkEq : kOut = k := (hSingleOut k).mp hOut
              rw [if_pos hkEq]
              rfl
            | false =>
              cases (inferInstance : Decidable (kOut = k)) with
              | isTrue hkEq =>
                have hTrue : N.isOutput k = true := (hSingleOut k).mpr hkEq
                rw [hOut] at hTrue
                cases hTrue
              | isFalse hkNe =>
                rw [if_neg hkNe]
                rfl)
      _ = du kOut * iSw := finSum_ite_eq V kOut (fun k => du k * iSw)

  have hLinTan :
      dot (coboundary N.G_lin du) diLin_sw - dot (coboundary N.G_lin du_sw) iLin_tan =
      -((coboundary N.G_lin uSw p - coboundary N.G_lin u0 p) * coboundary N.G_lin u0 p) := by
    unfold dot
    rw [← finSum_sub]
    have hTerm : ∀ e : Fin E_lin,
        coboundary N.G_lin du e * diLin_sw e - coboundary N.G_lin du_sw e * iLin_tan e =
        -(if p = e then (coboundary N.G_lin uSw e - coboundary N.G_lin u0 e) *
            coboundary N.G_lin u0 p else 0) := by
      intro e
      rw [m169_coboundary_sub N.G_lin uSw u0 e]
      let dv := coboundary N.G_lin du e
      let dvb := coboundary N.G_lin uSw e - coboundary N.G_lin u0 e
      show dv * (g e * coboundary N.G_lin uSw e - g e * coboundary N.G_lin u0 e) -
           dvb * (g e * dv + (if p = e then coboundary N.G_lin u0 p else 0)) =
           -(if p = e then dvb * coboundary N.G_lin u0 p else 0)
      have hSame : dv * (g e * coboundary N.G_lin uSw e - g e * coboundary N.G_lin u0 e) =
          dvb * (g e * dv) := by
        rw [← mul_sub (g e), ← mul_assoc dv (g e) dvb, mul_comm dv (g e),
            mul_assoc (g e) dv dvb, mul_comm dv dvb, ← mul_assoc (g e) dvb dv,
            mul_comm (g e) dvb, mul_assoc dvb (g e) dv]
      rw [hSame, mul_add dvb (g e * dv) _, sub_eq_add_neg (dvb * (g e * dv)),
          neg_add, ← add_assoc, add_neg_cancel, zero_add, mul_ite_zero]
    rw [finSum_congr hTerm, finSum_neg, finSum_ite_eq E_lin p]

  have hNlZero :
      dot (coboundary N.G_nl du) diNl_sw - dot (coboundary N.G_nl du_sw) iNl_tan = 0 := by
    unfold dot
    rw [← finSum_sub]
    calc finSum E_nl (fun d =>
          coboundary N.G_nl du d * diNl_sw d - coboundary N.G_nl du_sw d * iNl_tan d)
      _ = finSum E_nl (fun _ => (0 : F)) := finSum_congr (fun d => by
            rw [m169_coboundary_sub N.G_nl uSw u0 d]
            show coboundary N.G_nl du d * (iNlSw d - iNl0 d) -
                 (coboundary N.G_nl uSw d - coboundary N.G_nl u0 d) *
                   (gDiffNl d * coboundary N.G_nl du d) = 0
            rw [hActiveCone d,
                ← mul_assoc (coboundary N.G_nl uSw d - coboundary N.G_nl u0 d) (gDiffNl d),
                mul_comm ((coboundary N.G_nl uSw d - coboundary N.G_nl u0 d) * gDiffNl d),
                mul_comm (coboundary N.G_nl uSw d - coboundary N.G_nl u0 d) (gDiffNl d),
                sub_self])
      _ = 0 := finSum_zero E_nl

  have hSubT :
      (dot (coboundary N.G_lin du) diLin_sw + dot (coboundary N.G_nl du) diNl_sw) -
      (dot (coboundary N.G_lin du_sw) iLin_tan + dot (coboundary N.G_nl du_sw) iNl_tan) =
      du kOut * iSw := by
    rw [hT1, hT2, sub_zero, hSingleCollapse]

  have hRearr :
      (dot (coboundary N.G_lin du) diLin_sw + dot (coboundary N.G_nl du) diNl_sw) -
      (dot (coboundary N.G_lin du_sw) iLin_tan + dot (coboundary N.G_nl du_sw) iNl_tan) =
      (dot (coboundary N.G_lin du) diLin_sw - dot (coboundary N.G_lin du_sw) iLin_tan) +
      (dot (coboundary N.G_nl du) diNl_sw - dot (coboundary N.G_nl du_sw) iNl_tan) :=
    (sub_add_sub_comm _ _ _ _).symm

  rw [hRearr, hLinTan, hNlZero, add_zero] at hSubT
  unfold m169_passiveSwitchShuntEst
  apply (eq_div_iff_mul_eq hiSw).mpr
  calc iSw * ((u0 kOut - uTargetPort) * du kOut)
    _ = (u0 kOut - uTargetPort) * (du kOut * iSw) := by
        rw [mul_comm iSw _, mul_assoc (u0 kOut - uTargetPort) (du kOut) iSw]
    _ = (u0 kOut - uTargetPort) *
          (-((coboundary N.G_lin uSw p - coboundary N.G_lin u0 p) * coboundary N.G_lin u0 p)) := by
        rw [← hSubT]
    _ = ((uTargetPort - u0 kOut) * (coboundary N.G_lin uSw p - coboundary N.G_lin u0 p)) *
          coboundary N.G_lin u0 p := by
        rw [mul_neg, ← neg_mul (u0 kOut - uTargetPort), neg_sub (u0 kOut) uTargetPort,
            mul_assoc (uTargetPort - u0 kOut)]

-- ============================================================================
-- THEOREM 5: EXPLICIT O(BETA) SELF-QUADRATIC BIAS OF CLASSICAL 1-SIDED EP
-- ============================================================================
/-- **Theorem 5 (`m169_standard_one_sided_ep_explicit_self_quadratic_bias`)**:
    Classical 1-sided Equilibrium Propagation `(sq v_p^β - sq v_p^0) / (2 * β)` differs from the
    exact Cross-Bilinear Adjoint estimator `((v_p^β - v_p^0) * v_p^0) / β` by the parasitic
    self-quadratic bias `sq (v_p^β - v_p^0) / (2 * β)`, which is STRICTLY NON-ZERO whenever
    `beta ≠ 0` and `v_p^β ≠ v_p^0` (even on purely linear resistor networks!). -/
theorem m169_standard_one_sided_ep_explicit_self_quadratic_bias
    {F : Type u} [OrderedField F] (vp0 vpb beta : F) (hBeta : beta ≠ 0) :
    (m169_classicalOneSidedEPEst vp0 vpb beta - m169_crossBilinearEst vp0 vpb beta =
      sq (vpb - vp0) / (2 * beta)) ∧
    (vpb ≠ vp0 → m169_classicalOneSidedEPEst vp0 vpb beta ≠ m169_crossBilinearEst vp0 vpb beta) := by
  have h2BetaNe : 2 * beta ≠ 0 := mul_ne_zero two_ne_zero hBeta
  have hDiff :
      m169_classicalOneSidedEPEst vp0 vpb beta - m169_crossBilinearEst vp0 vpb beta =
      sq (vpb - vp0) / (2 * beta) := by
    unfold m169_classicalOneSidedEPEst m169_crossBilinearEst
    apply eq_of_mul_right_cancel h2BetaNe
    rw [sub_mul, div_mul_cancel _ h2BetaNe, div_mul_cancel _ h2BetaNe]
    have hScale : (((vpb - vp0) * vp0) / beta) * (2 * beta) = 2 * ((vpb - vp0) * vp0) := by
      calc (((vpb - vp0) * vp0) / beta) * (2 * beta)
        _ = ((((vpb - vp0) * vp0) / beta) * beta) * 2 := by
            rw [mul_comm 2 beta, ← mul_assoc]
        _ = ((vpb - vp0) * vp0) * 2 := by rw [div_mul_cancel _ hBeta]
        _ = 2 * ((vpb - vp0) * vp0) := mul_comm _ 2
    rw [hScale]
    have hSplit : sq vpb - sq vp0 = 2 * ((vpb - vp0) * vp0) + sq (vpb - vp0) := by
      have hv : vpb = vp0 + (vpb - vp0) := by
        rw [add_comm vp0 (vpb - vp0), sub_add_cancel]
      calc sq vpb - sq vp0
        _ = sq (vp0 + (vpb - vp0)) - sq vp0 := by rw [← hv]
        _ = ((sq vp0 + 2 * (vp0 * (vpb - vp0))) + sq (vpb - vp0)) - sq vp0 := by
            rw [m169_sq_add vp0 (vpb - vp0)]
        _ = ((2 * ((vpb - vp0) * vp0) + sq (vpb - vp0)) + sq vp0) - sq vp0 := by
            rw [mul_comm vp0 (vpb - vp0), add_comm (sq vp0) (2 * ((vpb - vp0) * vp0)),
                add_assoc (2 * ((vpb - vp0) * vp0)) (sq vp0) (sq (vpb - vp0)),
                add_comm (sq vp0) (sq (vpb - vp0)), ← add_assoc]
        _ = 2 * ((vpb - vp0) * vp0) + sq (vpb - vp0) := add_sub_cancel _ (sq vp0)
    rw [hSplit, add_comm (2 * ((vpb - vp0) * vp0)) (sq (vpb - vp0)), add_sub_cancel]
  have hNe : vpb ≠ vp0 →
      m169_classicalOneSidedEPEst vp0 vpb beta ≠ m169_crossBilinearEst vp0 vpb beta := by
    intro hvNe hEq
    have hSub0 : m169_classicalOneSidedEPEst vp0 vpb beta -
        m169_crossBilinearEst vp0 vpb beta = 0 := sub_eq_zero_iff.mpr hEq
    rw [hDiff] at hSub0
    have hSq0 : sq (vpb - vp0) = 0 := by
      calc sq (vpb - vp0)
        _ = (sq (vpb - vp0) / (2 * beta)) * (2 * beta) := (div_mul_cancel _ h2BetaNe).symm
        _ = 0 * (2 * beta) := by rw [hSub0]
        _ = 0 := zero_mul (2 * beta)
    exact hvNe (sub_eq_zero_iff.mp (m169_eq_zero_of_sq_eq_zero hSq0))
  exact ⟨hDiff, hNe⟩

-- ============================================================================
-- THEOREM 6: IRREDUCIBLE MULTI-OUTPUT THEVENIN ANGLE DISTORTION OF COUPLED LEARNING
-- ============================================================================
/-- **Theorem 6 (`m169_coupled_learning_multi_output_thevenin_angle_distortion`)**:
    On a two-output resistive mesh `M` with port driving-point conductances `G_Th1 = g1 + gLoad1 > 0`
    and `G_Th2 = g2 + gLoad2 > 0`, EVEN in the exact infinitesimal clamping limit `η → 0`,
    voltage-clamped Coupled Learning multiplies each port's gradient channel by its local Thévenin
    conductance `G_Th,k`, producing an exact 2x2 collinearity cross-defect
    `(G_Th1 - G_Th2) * (∂L/∂g1 * ∂L/∂g2)` that is STRICTLY NON-ZERO whenever `G_Th1 ≠ G_Th2`
    and both branch gradients are non-zero! -/
theorem m169_coupled_learning_multi_output_thevenin_angle_distortion
    {F : Type u} [OrderedField F] (M : m169_TwoPortDecoupledMesh F)
    (hTh1 : (0 : F) < M.g1 + M.gLoad1)
    (hTh2 : (0 : F) < M.g2 + M.gLoad2) :
    (m169_twoPortCLGrad1 M = (M.g1 + M.gLoad1) * m169_twoPortExactGrad1 M) ∧
    (m169_twoPortCLGrad2 M = (M.g2 + M.gLoad2) * m169_twoPortExactGrad2 M) ∧
    (m169_twoPortCLGrad1 M * m169_twoPortExactGrad2 M -
       m169_twoPortCLGrad2 M * m169_twoPortExactGrad1 M =
      ((M.g1 + M.gLoad1) - (M.g2 + M.gLoad2)) *
        (m169_twoPortExactGrad1 M * m169_twoPortExactGrad2 M)) ∧
    ((M.g1 + M.gLoad1 ≠ M.g2 + M.gLoad2) →
     m169_twoPortExactGrad1 M ≠ 0 →
     m169_twoPortExactGrad2 M ≠ 0 →
     m169_twoPortCLGrad1 M * m169_twoPortExactGrad2 M -
       m169_twoPortCLGrad2 M * m169_twoPortExactGrad1 M ≠ 0) := by
  have h1Ne : M.g1 + M.gLoad1 ≠ 0 := ne_of_gt hTh1
  have h2Ne : M.g2 + M.gLoad2 ≠ 0 := ne_of_gt hTh2
  have hScale1 : m169_twoPortCLGrad1 M = (M.g1 + M.gLoad1) * m169_twoPortExactGrad1 M := by
    unfold m169_twoPortExactGrad1 m169_twoPortCLGrad1
    exact (mul_div_cancel_left _ h1Ne).symm
  have hScale2 : m169_twoPortCLGrad2 M = (M.g2 + M.gLoad2) * m169_twoPortExactGrad2 M := by
    unfold m169_twoPortExactGrad2 m169_twoPortCLGrad2
    exact (mul_div_cancel_left _ h2Ne).symm
  have hDet :
      m169_twoPortCLGrad1 M * m169_twoPortExactGrad2 M -
        m169_twoPortCLGrad2 M * m169_twoPortExactGrad1 M =
      ((M.g1 + M.gLoad1) - (M.g2 + M.gLoad2)) *
        (m169_twoPortExactGrad1 M * m169_twoPortExactGrad2 M) := by
    rw [hScale1, hScale2,
        mul_assoc (M.g1 + M.gLoad1) (m169_twoPortExactGrad1 M) (m169_twoPortExactGrad2 M),
        mul_assoc (M.g2 + M.gLoad2) (m169_twoPortExactGrad2 M) (m169_twoPortExactGrad1 M),
        mul_comm (m169_twoPortExactGrad2 M) (m169_twoPortExactGrad1 M),
        ← sub_mul (M.g1 + M.gLoad1) (M.g2 + M.gLoad2)]
  have hNonCollinear :
      (M.g1 + M.gLoad1 ≠ M.g2 + M.gLoad2) →
      m169_twoPortExactGrad1 M ≠ 0 →
      m169_twoPortExactGrad2 M ≠ 0 →
      m169_twoPortCLGrad1 M * m169_twoPortExactGrad2 M -
        m169_twoPortCLGrad2 M * m169_twoPortExactGrad1 M ≠ 0 := by
    intro hAsym hG1 hG2
    rw [hDet]
    have hDiffNe : (M.g1 + M.gLoad1) - (M.g2 + M.gLoad2) ≠ 0 :=
      fun h0 => hAsym (sub_eq_zero_iff.mp h0)
    exact mul_ne_zero hDiffNe (mul_ne_zero hG1 hG2)
  exact ⟨hScale1, hScale2, hDet, hNonCollinear⟩

-- ============================================================================
-- THEOREM 7: UNIVERSAL TOPOLOGY-FREE LOCAL RAYLEIGH-TELLEGEN SENSITIVITY CAP
-- ============================================================================
/-- **Theorem 7 (`m169_universal_local_rayleigh_tellegen_sensitivity_cap`)**:
    In ANY passive monotone nonlinear circuit of arbitrary size, connectivity, or depth (`g e ≥ 0`,
    `g p > 0`, `gDiffNl d ≥ 0`), testing the tangent KCL for `∂u/∂g_p` against `du` and completing
    the square on branch `p` yields an exact fraction-free conservation law and proves universally
    that total nonlinear sensitivity energy `∑_d gDiffNl_d * (dv_d)^2` never exceeds `(vp0)^2 / (4 * g_p)`. -/
theorem m169_universal_local_rayleigh_tellegen_sensitivity_cap
    {F : Type u} [OrderedField F] {V E_lin E_nl : Nat}
    (N : m169_LearningNetwork V E_lin E_nl)
    (hDisjoint : ∀ k : Fin V, N.isInput k = true → N.isOutput k = false)
    (g : Fin E_lin → F) (hgNonneg : ∀ e : Fin E_lin, (0 : F) ≤ g e)
    (gDiffNl : Fin E_nl → F)
    (u0 du : Fin V → F) (p : Fin E_lin) (hgpPos : (0 : F) < g p)
    (hFixedIn_du : ∀ k : Fin V, N.isInput k = true → du k = 0)
    (hTangentKCL : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N
        (fun e => g e * coboundary N.G_lin du e + (if p = e then coboundary N.G_lin u0 p else 0))
        (fun d => gDiffNl d * coboundary N.G_nl du d) k = 0) :
    let vp0 := coboundary N.G_lin u0 p
    let dvp := coboundary N.G_lin du p
    let otherLinEnergy := finSum E_lin (fun e =>
      if p = e then 0 else g e * sq (coboundary N.G_lin du e))
    let nlSensEnergy := finSum E_nl (fun d => gDiffNl d * sq (coboundary N.G_nl du d))
    (sq (2 * (g p * dvp) + vp0) + 4 * g p * otherLinEnergy + 4 * g p * nlSensEnergy = sq vp0) ∧
    (4 * g p * nlSensEnergy ≤ sq vp0) ∧
    (nlSensEnergy ≤ sq vp0 / (4 * g p)) := by
  let vp0 := coboundary N.G_lin u0 p
  let dvp := coboundary N.G_lin du p
  let otherLinEnergy := finSum E_lin (fun e =>
    if p = e then 0 else g e * sq (coboundary N.G_lin du e))
  let nlSensEnergy := finSum E_nl (fun d => gDiffNl d * sq (coboundary N.G_nl du d))
  let iLin_tan : Fin E_lin → F := fun e =>
    g e * coboundary N.G_lin du e + (if p = e then vp0 else 0)
  let iNl_tan : Fin E_nl → F := fun d => gDiffNl d * coboundary N.G_nl du d

  have hDiv_tan : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N iLin_tan iNl_tan k =
        if N.isOutput k = true then (0 : F) else 0 := by
    intro k hk
    rw [hTangentKCL k hk]
    cases N.isOutput k with
    | true => rfl
    | false => rfl

  have hSelf := m169_masked_green_gauss N hDisjoint du
    (fun _ => (0 : F)) iLin_tan iNl_tan hFixedIn_du hDiv_tan
  rw [m169_outputDot_zero_right] at hSelf

  have hLinSplit :
      dot (coboundary N.G_lin du) iLin_tan =
      (g p * sq dvp + otherLinEnergy) + dvp * vp0 := by
    unfold dot
    have hTerm : ∀ e : Fin E_lin,
        coboundary N.G_lin du e * iLin_tan e =
        ((if p = e then g e * sq (coboundary N.G_lin du e) else 0) +
         (if p = e then 0 else g e * sq (coboundary N.G_lin du e))) +
        (if p = e then coboundary N.G_lin du e * vp0 else 0) := by
      intro e
      show coboundary N.G_lin du e *
            (g e * coboundary N.G_lin du e + (if p = e then vp0 else 0)) = _
      rw [mul_add, mul_ite_zero]
      have hSq : coboundary N.G_lin du e * (g e * coboundary N.G_lin du e) =
          g e * sq (coboundary N.G_lin du e) := by
        unfold sq
        rw [← mul_assoc (coboundary N.G_lin du e) (g e),
            mul_comm (coboundary N.G_lin du e) (g e), mul_assoc (g e)]
      rw [hSq]
      cases (inferInstance : Decidable (p = e)) with
      | isTrue hpe => rw [if_pos hpe, if_pos hpe, if_pos hpe, add_zero]
      | isFalse hpe => rw [if_neg hpe, if_neg hpe, if_neg hpe, zero_add]
    rw [finSum_congr hTerm, finSum_add, finSum_add,
        finSum_ite_eq E_lin p (fun e => g e * sq (coboundary N.G_lin du e)),
        finSum_ite_eq E_lin p (fun e => coboundary N.G_lin du e * vp0)]

  have hNlEnergy : dot (coboundary N.G_nl du) iNl_tan = nlSensEnergy := by
    unfold dot
    apply finSum_congr
    intro d
    show coboundary N.G_nl du d * (gDiffNl d * coboundary N.G_nl du d) =
         gDiffNl d * sq (coboundary N.G_nl du d)
    unfold sq
    rw [← mul_assoc (coboundary N.G_nl du d) (gDiffNl d),
        mul_comm (coboundary N.G_nl du d) (gDiffNl d), mul_assoc (gDiffNl d)]

  rw [hLinSplit, hNlEnergy] at hSelf

  have hSquareComplete :
      sq (2 * (g p * dvp) + vp0) + 4 * g p * otherLinEnergy + 4 * g p * nlSensEnergy = sq vp0 := by
    have hMult0 : (4 * g p) * (((g p * sq dvp + otherLinEnergy) + dvp * vp0) + nlSensEnergy) = 0 := by
      rw [hSelf, mul_zero]
    have hExpandSq :
        sq (2 * (g p * dvp) + vp0) =
        ((4 * g p) * (g p * sq dvp) + (4 * g p) * (dvp * vp0)) + sq vp0 := by
      rw [m169_sq_add (2 * (g p * dvp)) vp0]
      have hTermA : sq (2 * (g p * dvp)) = (4 * g p) * (g p * sq dvp) := by
        rw [m169_sq_mul 2 (g p * dvp), m169_sq_mul (g p) dvp]
        have hSq2 : sq (2 : F) = 4 := by
          unfold sq
          exact m169_four_eq_two_mul_two.symm
        have hSqGp : sq (g p) = g p * g p := rfl
        rw [hSq2, hSqGp, mul_assoc (g p) (g p) (sq dvp),
            ← mul_assoc (4 : F) (g p) (g p * sq dvp)]
      have hTermB : 2 * ((2 * (g p * dvp)) * vp0) = (4 * g p) * (dvp * vp0) := by
        rw [← mul_assoc 2 (2 * (g p * dvp)) vp0, ← mul_assoc 2 2 (g p * dvp),
            ← m169_four_eq_two_mul_two, ← mul_assoc 4 (g p) dvp, mul_assoc (4 * g p) dvp vp0]
      rw [hTermA, hTermB]
    rw [mul_add (4 * g p), mul_add (4 * g p), mul_add (4 * g p)] at hMult0
    rw [hExpandSq]
    have hRearr5 : ∀ (A B S O N : F), ((A + B) + S) + O + N = (((A + O) + B) + N) + S := by
      intro A B S O N
      calc ((A + B) + S) + O + N
        _ = ((A + B) + (S + O)) + N := by rw [add_assoc (A + B) S O]
        _ = ((A + B) + (O + S)) + N := by rw [add_comm S O]
        _ = (((A + B) + O) + S) + N := by rw [← add_assoc (A + B) O S]
        _ = ((A + B) + O) + (S + N) := add_assoc ((A + B) + O) S N
        _ = ((A + B) + O) + (N + S) := by rw [add_comm S N]
        _ = (((A + B) + O) + N) + S := (add_assoc ((A + B) + O) N S).symm
        _ = ((A + (B + O)) + N) + S := by rw [add_assoc A B O]
        _ = ((A + (O + B)) + N) + S := by rw [add_comm B O]
        _ = (((A + O) + B) + N) + S := by rw [← add_assoc A O B]
    rw [hRearr5, hMult0, zero_add]

  have h4gpPos : (0 : F) < 4 * g p := OrderedField.mul_pos four_pos hgpPos
  have hOtherNN : (0 : F) ≤ otherLinEnergy := by
    apply finSum_nonneg
    intro e
    cases (inferInstance : Decidable (p = e)) with
    | isTrue hpe =>
      rw [if_pos hpe]
      exact le_refl 0
    | isFalse hpe =>
      rw [if_neg hpe]
      exact mul_nonneg (hgNonneg e) (sq_nonneg _)
  have hSlackNN : (0 : F) ≤ sq (2 * (g p * dvp) + vp0) + (4 * g p) * otherLinEnergy :=
    add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt h4gpPos) hOtherNN)

  have hFracFreeCap : (4 * g p) * nlSensEnergy ≤ sq vp0 := by
    apply hyst_sub_nonneg_iff.mp
    have hDiff : sq vp0 - (4 * g p) * nlSensEnergy =
        sq (2 * (g p * dvp) + vp0) + (4 * g p) * otherLinEnergy := by
      rw [← hSquareComplete, add_sub_cancel]
    rw [hDiff]
    exact hSlackNN

  have hQuotCap : nlSensEnergy ≤ sq vp0 / (4 * g p) := by
    have hInvNN : (0 : F) ≤ inv (4 * g p) := le_of_lt (inv_pos h4gpPos)
    have hMul := m169_mul_le_mul_of_nonneg_right hFracFreeCap hInvNN
    rw [mul_comm ((4 * g p) * nlSensEnergy), ← mul_assoc (inv (4 * g p)) (4 * g p),
        inv_mul_cancel (ne_of_gt h4gpPos), one_mul, ← div_eq_mul_inv] at hMul
    exact hMul

  exact ⟨hSquareComplete, hFracFreeCap, hQuotCap⟩

-- ============================================================================
-- THEOREM 8: 1-SIDED SQUARED BREGMAN-TELLEGEN NONLINEAR GRADIENT BOUND
-- ============================================================================
/-- **Theorem 8 (`m169_squared_bregman_tellegen_one_sided_nonlinear_bound`)**:
    Constructive `sqrt`-free, topology-independent hardware certificate for 1-sided finite-`β`
    Cross-Bilinear learning on arbitrary nonlinear monotone circuits (`g e ≥ 0`, `g p > 0`,
    `gDiffNl d > 0`):
    `(4 * g_p * β^2) * (∂L/∂g_p - ((v_p^β - v_p^0) * v_p^0) / β)^2 ≤ (v_p^0)^2 * ∑_d (R_d^2 / gDiffNl_d)`. -/
theorem m169_squared_bregman_tellegen_one_sided_nonlinear_bound
    {F : Type u} [OrderedField F] {V E_lin E_nl : Nat}
    (N : m169_LearningNetwork V E_lin E_nl)
    (hDisjoint : ∀ k : Fin V, N.isInput k = true → N.isOutput k = false)
    (g : Fin E_lin → F) (hgNonneg : ∀ e : Fin E_lin, (0 : F) ≤ g e)
    (gDiffNl : Fin E_nl → F) (hgNlPos : ∀ d : Fin E_nl, (0 : F) < gDiffNl d)
    (u0 ub du uTarget : Fin V → F) (iNl0 iNlb : Fin E_nl → F)
    (p : Fin E_lin) (hgpPos : (0 : F) < g p) (beta : F) (hBeta : beta ≠ 0)
    (hFixedIn_b  : ∀ k : Fin V, N.isInput k = true → ub k = u0 k)
    (hFixedIn_du : ∀ k : Fin V, N.isInput k = true → du k = 0)
    (hKCL_0 : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N (m169_linCurrent N.G_lin g u0) iNl0 k = 0)
    (hKCL_b : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N (m169_linCurrent N.G_lin g ub) iNlb k =
        if N.isOutput k = true then -(beta * (u0 k - uTarget k)) else 0)
    (hTangentKCL : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N
        (fun e => g e * coboundary N.G_lin du e + (if p = e then coboundary N.G_lin u0 p else 0))
        (fun d => gDiffNl d * coboundary N.G_nl du d) k = 0) :
    let vp0 := coboundary N.G_lin u0 p
    let vpb := coboundary N.G_lin ub p
    let dLp := m169_outputDot N.isOutput (fun k => u0 k - uTarget k) du
    ((4 * g p) * sq beta) * sq (dLp - m169_crossBilinearEst vp0 vpb beta) ≤
      sq vp0 * finSum E_nl (fun d =>
        sq (m169_bregmanChordDefect (iNl0 d) (iNlb d) (gDiffNl d)
              (coboundary N.G_nl u0 d) (coboundary N.G_nl ub d)) / gDiffNl d) := by
  let vp0 := coboundary N.G_lin u0 p
  let vpb := coboundary N.G_lin ub p
  let dLp := m169_outputDot N.isOutput (fun k => u0 k - uTarget k) du
  let rVec : Fin E_nl → F := fun d =>
    m169_bregmanChordDefect (iNl0 d) (iNlb d) (gDiffNl d)
      (coboundary N.G_nl u0 d) (coboundary N.G_nl ub d)
  let xVec : Fin E_nl → F := coboundary N.G_nl du

  have hDecomp := m169_exact_finite_beta_nonlinear_tangent_decomposition N hDisjoint
    g gDiffNl u0 ub du uTarget iNl0 iNlb p beta hBeta
    hFixedIn_b hFixedIn_du hKCL_0 hKCL_b hTangentKCL

  have hErrEq : dLp - m169_crossBilinearEst vp0 vpb beta =
      -(finSum E_nl (fun d => xVec d * rVec d) / beta) := by
    let est := m169_crossBilinearEst vp0 vpb beta
    let rem := finSum E_nl (fun d => xVec d * rVec d) / beta
    have hEq : dLp = est - rem := hDecomp
    show dLp - est = -rem
    rw [hEq, sub_eq_add_neg est rem, add_comm est (-rem),
        sub_eq_add_neg (-rem + est) est, add_assoc (-rem) est (-est),
        add_neg_cancel est, add_zero]

  have hSqBetaNe : sq beta ≠ 0 := mul_ne_zero hBeta hBeta
  have hBetaSqErr : sq beta * sq (dLp - m169_crossBilinearEst vp0 vpb beta) =
      sq (finSum E_nl (fun d => xVec d * rVec d)) := by
    rw [hErrEq, m169_sq_neg, m169_sq_div _ hBeta, mul_div_cancel_left _ hSqBetaNe]

  have hCS := m169_weighted_cauchy_schwarz gDiffNl xVec rVec hgNlPos
  have hCap := (m169_universal_local_rayleigh_tellegen_sensitivity_cap N hDisjoint
    g hgNonneg gDiffNl u0 du p hgpPos
    hFixedIn_du hTangentKCL).2.1

  have h4gpNN : (0 : F) ≤ 4 * g p :=
    le_of_lt (OrderedField.mul_pos four_pos hgpPos)
  have hB_nn : (0 : F) ≤ finSum E_nl (fun d => sq (rVec d) / gDiffNl d) :=
    finSum_nonneg E_nl _ (fun d => m169_div_nonneg (sq_nonneg _) (hgNlPos d))

  have hStep1 :
      ((4 * g p) * sq beta) * sq (dLp - m169_crossBilinearEst vp0 vpb beta) ≤
      ((4 * g p) * finSum E_nl (fun d => gDiffNl d * sq (xVec d))) *
        finSum E_nl (fun d => sq (rVec d) / gDiffNl d) := by
    rw [mul_assoc (4 * g p) (sq beta), hBetaSqErr, mul_assoc (4 * g p)]
    exact m169_mul_le_mul_of_nonneg_left hCS h4gpNN
  have hStep2 :
      ((4 * g p) * finSum E_nl (fun d => gDiffNl d * sq (xVec d))) *
        finSum E_nl (fun d => sq (rVec d) / gDiffNl d) ≤
      sq vp0 * finSum E_nl (fun d => sq (rVec d) / gDiffNl d) :=
    m169_mul_le_mul_of_nonneg_right hCap hB_nn
  exact hyst_le_trans hStep1 hStep2

-- ============================================================================
-- THEOREM 9: 2-SIDED SYMMETRIC CROSS-BILINEAR BOUND & QUADRATIC CANCELLATION
-- ============================================================================
/-- **Theorem 9 (`m169_squared_bregman_tellegen_two_sided_symmetric_bound`)**:
    Under symmetric `±β` output current nudges `(uPos, iNlPos)` and `(uNeg, iNlNeg)`:
    1. The symmetric Cross-Bilinear estimator `((v_p^{+β} - v_p^{-β}) * v_p^0) / (2 * β)` satisfies
       `∂L/∂g_p = Est^{±β} - (1 / (2 * β)) * ∑_d dv_d * (R_d^+ - R_d^-)`,
    2. Satisfies the topology-free `sqrt`-free certificate
       `(16 * g_p * β^2) * (∂L/∂g_p - Est^{±β})^2 ≤ (v_p^0)^2 * ∑_d ((R_d^+ - R_d^-)^2 / gDiffNl_d)`,
    3. Cancels any pure quadratic branch curvature `κ * (Δv)^2` identically on symmetric voltage swings! -/
theorem m169_squared_bregman_tellegen_two_sided_symmetric_bound
    {F : Type u} [OrderedField F] {V E_lin E_nl : Nat}
    (N : m169_LearningNetwork V E_lin E_nl)
    (hDisjoint : ∀ k : Fin V, N.isInput k = true → N.isOutput k = false)
    (g : Fin E_lin → F) (hgNonneg : ∀ e : Fin E_lin, (0 : F) ≤ g e)
    (gDiffNl : Fin E_nl → F) (hgNlPos : ∀ d : Fin E_nl, (0 : F) < gDiffNl d)
    (u0 uPos uNeg du uTarget : Fin V → F) (iNl0 iNlPos iNlNeg : Fin E_nl → F)
    (p : Fin E_lin) (hgpPos : (0 : F) < g p) (beta : F) (hBeta : beta ≠ 0)
    (hFixedIn_pos : ∀ k : Fin V, N.isInput k = true → uPos k = u0 k)
    (hFixedIn_neg : ∀ k : Fin V, N.isInput k = true → uNeg k = u0 k)
    (hFixedIn_du  : ∀ k : Fin V, N.isInput k = true → du k = 0)
    (hKCL_0 : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N (m169_linCurrent N.G_lin g u0) iNl0 k = 0)
    (hKCL_pos : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N (m169_linCurrent N.G_lin g uPos) iNlPos k =
        if N.isOutput k = true then -(beta * (u0 k - uTarget k)) else 0)
    (hKCL_neg : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N (m169_linCurrent N.G_lin g uNeg) iNlNeg k =
        if N.isOutput k = true then -((-beta) * (u0 k - uTarget k)) else 0)
    (hTangentKCL : ∀ k : Fin V, N.isInput k = false →
      m169_totalDivergence N
        (fun e => g e * coboundary N.G_lin du e + (if p = e then coboundary N.G_lin u0 p else 0))
        (fun d => gDiffNl d * coboundary N.G_nl du d) k = 0) :
    let vp0 := coboundary N.G_lin u0 p
    let vpPos := coboundary N.G_lin uPos p
    let vpNeg := coboundary N.G_lin uNeg p
    let dLp := m169_outputDot N.isOutput (fun k => u0 k - uTarget k) du
    let rDiff : Fin E_nl → F := fun d =>
      m169_bregmanChordDefect (iNl0 d) (iNlPos d) (gDiffNl d)
        (coboundary N.G_nl u0 d) (coboundary N.G_nl uPos d) -
      m169_bregmanChordDefect (iNl0 d) (iNlNeg d) (gDiffNl d)
        (coboundary N.G_nl u0 d) (coboundary N.G_nl uNeg d)
    (dLp = m169_symCrossBilinearEst vp0 vpPos vpNeg beta -
      finSum E_nl (fun d => coboundary N.G_nl du d * rDiff d) / (2 * beta)) ∧
    (((m169_natF 16 * g p) * sq beta) * sq (dLp - m169_symCrossBilinearEst vp0 vpPos vpNeg beta) ≤
      sq vp0 * finSum E_nl (fun d => sq (rDiff d) / gDiffNl d)) ∧
    (∀ kappa dv : F, kappa * sq dv - kappa * sq (-dv) = 0) := by
  let vp0 := coboundary N.G_lin u0 p
  let vpPos := coboundary N.G_lin uPos p
  let vpNeg := coboundary N.G_lin uNeg p
  let dLp := m169_outputDot N.isOutput (fun k => u0 k - uTarget k) du
  let rPos : Fin E_nl → F := fun d =>
    m169_bregmanChordDefect (iNl0 d) (iNlPos d) (gDiffNl d)
      (coboundary N.G_nl u0 d) (coboundary N.G_nl uPos d)
  let rNeg : Fin E_nl → F := fun d =>
    m169_bregmanChordDefect (iNl0 d) (iNlNeg d) (gDiffNl d)
      (coboundary N.G_nl u0 d) (coboundary N.G_nl uNeg d)
  let rDiff : Fin E_nl → F := fun d => rPos d - rNeg d
  let xVec : Fin E_nl → F := coboundary N.G_nl du

  have hNegBetaNe : -beta ≠ 0 := fun h0 => hBeta (eq_zero_of_neg_eq_zero h0)
  have h2BetaNe : 2 * beta ≠ 0 := mul_ne_zero two_ne_zero hBeta

  have hPos := m169_exact_finite_beta_nonlinear_tangent_decomposition N hDisjoint
    g gDiffNl u0 uPos du uTarget iNl0 iNlPos p beta hBeta
    hFixedIn_pos hFixedIn_du hKCL_0 hKCL_pos hTangentKCL
  have hNeg := m169_exact_finite_beta_nonlinear_tangent_decomposition N hDisjoint
    g gDiffNl u0 uNeg du uTarget iNl0 iNlNeg p (-beta) hNegBetaNe
    hFixedIn_neg hFixedIn_du hKCL_0 hKCL_neg hTangentKCL

  have hPosMul : beta * dLp =
      (vpPos - vp0) * vp0 - finSum E_nl (fun d => xVec d * rPos d) := by
    have hEq : dLp = m169_crossBilinearEst vp0 vpPos beta -
        finSum E_nl (fun d => xVec d * rPos d) / beta := hPos
    rw [hEq]
    unfold m169_crossBilinearEst
    rw [mul_sub, mul_div_cancel_left _ hBeta, mul_div_cancel_left _ hBeta]

  have hNegMul : (-beta) * dLp =
      (vpNeg - vp0) * vp0 - finSum E_nl (fun d => xVec d * rNeg d) := by
    have hEq : dLp = m169_crossBilinearEst vp0 vpNeg (-beta) -
        finSum E_nl (fun d => xVec d * rNeg d) / (-beta) := hNeg
    rw [hEq]
    unfold m169_crossBilinearEst
    rw [mul_sub, mul_div_cancel_left _ hNegBetaNe, mul_div_cancel_left _ hNegBetaNe]

  have hSubBoth : (2 * beta) * dLp =
      (vpPos - vpNeg) * vp0 - finSum E_nl (fun d => xVec d * rDiff d) := by
    have hLHS : beta * dLp - (-beta) * dLp = (2 * beta) * dLp := by
      rw [neg_mul, sub_eq_add_neg (beta * dLp), neg_neg, ← m169_two_mul (beta * dLp),
          ← mul_assoc 2 beta dLp]
    rw [← hLHS, hPosMul, hNegMul, m169_sub_sub_sub_comm]
    have hV : (vpPos - vp0) * vp0 - (vpNeg - vp0) * vp0 = (vpPos - vpNeg) * vp0 := by
      rw [← sub_mul, sub_eq_add_neg (vpPos - vp0), neg_sub vpNeg vp0,
          sub_add_sub_cancel vpPos vp0 vpNeg]
    have hR : finSum E_nl (fun d => xVec d * rPos d) - finSum E_nl (fun d => xVec d * rNeg d) =
        finSum E_nl (fun d => xVec d * rDiff d) := by
      rw [← finSum_sub]
      exact finSum_congr (fun d => (mul_sub (xVec d) (rPos d) (rNeg d)).symm)
    rw [hV, hR]

  have hSymDecomp :
      dLp = m169_symCrossBilinearEst vp0 vpPos vpNeg beta -
        finSum E_nl (fun d => xVec d * rDiff d) / (2 * beta) := by
    have hDiv := (eq_div_iff_mul_eq h2BetaNe).mpr hSubBoth
    rw [hDiv, div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
    rfl

  have hErrEq : dLp - m169_symCrossBilinearEst vp0 vpPos vpNeg beta =
      -(finSum E_nl (fun d => xVec d * rDiff d) / (2 * beta)) := by
    let est := m169_symCrossBilinearEst vp0 vpPos vpNeg beta
    let rem := finSum E_nl (fun d => xVec d * rDiff d) / (2 * beta)
    have hEq : dLp = est - rem := hSymDecomp
    show dLp - est = -rem
    rw [hEq, sub_eq_add_neg est rem, add_comm est (-rem),
        sub_eq_add_neg (-rem + est) est, add_assoc (-rem) est (-est),
        add_neg_cancel est, add_zero]

  have hSq2BetaNe : sq (2 * beta) ≠ 0 := mul_ne_zero h2BetaNe h2BetaNe
  have h2BetaSqErr : sq (2 * beta) * sq (dLp - m169_symCrossBilinearEst vp0 vpPos vpNeg beta) =
      sq (finSum E_nl (fun d => xVec d * rDiff d)) := by
    rw [hErrEq, m169_sq_neg, m169_sq_div _ h2BetaNe, mul_div_cancel_left _ hSq2BetaNe]

  have h16Scale : (m169_natF 16 * g p) * sq beta = (4 * g p) * sq (2 * beta) := by
    rw [m169_sixteen_eq_four_mul_four, m169_sq_mul 2 beta]
    have hSq2 : sq (2 : F) = 4 := by
      unfold sq
      exact m169_four_eq_two_mul_two.symm
    rw [hSq2]
    calc (((4 : F) * 4) * g p) * sq beta
        _ = (4 : F) * (4 * (g p * sq beta)) := by
            rw [mul_assoc ((4 : F) * 4) (g p) (sq beta), mul_assoc (4 : F) 4 (g p * sq beta)]
        _ = (4 : F) * ((g p * 4) * sq beta) := by
            rw [← mul_assoc (4 : F) (g p) (sq beta), mul_comm (4 : F) (g p)]
        _ = (4 * g p) * (4 * sq beta) := by
            rw [mul_assoc (g p) 4 (sq beta), ← mul_assoc (4 : F) (g p) (4 * sq beta)]

  have hCS := m169_weighted_cauchy_schwarz gDiffNl xVec rDiff hgNlPos
  have hCap := (m169_universal_local_rayleigh_tellegen_sensitivity_cap N hDisjoint
    g hgNonneg gDiffNl u0 du p hgpPos
    hFixedIn_du hTangentKCL).2.1
  have h4gpNN : (0 : F) ≤ 4 * g p :=
    le_of_lt (OrderedField.mul_pos four_pos hgpPos)
  have hB_nn : (0 : F) ≤ finSum E_nl (fun d => sq (rDiff d) / gDiffNl d) :=
    finSum_nonneg E_nl _ (fun d => m169_div_nonneg (sq_nonneg _) (hgNlPos d))

  have hSymBound :
      ((m169_natF 16 * g p) * sq beta) *
        sq (dLp - m169_symCrossBilinearEst vp0 vpPos vpNeg beta) ≤
      sq vp0 * finSum E_nl (fun d => sq (rDiff d) / gDiffNl d) := by
    have hStep1 :
        ((m169_natF 16 * g p) * sq beta) *
          sq (dLp - m169_symCrossBilinearEst vp0 vpPos vpNeg beta) ≤
        ((4 * g p) * finSum E_nl (fun d => gDiffNl d * sq (xVec d))) *
          finSum E_nl (fun d => sq (rDiff d) / gDiffNl d) := by
      rw [h16Scale, mul_assoc (4 * g p) (sq (2 * beta)), h2BetaSqErr, mul_assoc (4 * g p)]
      exact m169_mul_le_mul_of_nonneg_left hCS h4gpNN
    have hStep2 :
        ((4 * g p) * finSum E_nl (fun d => gDiffNl d * sq (xVec d))) *
          finSum E_nl (fun d => sq (rDiff d) / gDiffNl d) ≤
        sq vp0 * finSum E_nl (fun d => sq (rDiff d) / gDiffNl d) :=
      m169_mul_le_mul_of_nonneg_right hCap hB_nn
    exact hyst_le_trans hStep1 hStep2

  have hEvenCancel : ∀ kappa dv : F, kappa * sq dv - kappa * sq (-dv) = 0 := by
    intro kappa dv
    rw [m169_sq_neg dv, sub_self]

  exact ⟨hSymDecomp, hSymBound, hEvenCancel⟩

-- ============================================================================
-- THEOREM 10: PASSIVE DIODE-OFFSET LP EXACT PRIMAL-DUAL GAP = DIODE DISSIPATION
-- ============================================================================
/-- **Theorem 10 (`m169_passive_diode_primal_dual_gap_equals_dissipation`)**:
    In ANY passive diode-offset network `G` where branch `e` drops `v_D e = (u_{src(e)} - u_{dst(e)}) - c_e`
    and nodal divergence satisfies `divergence G iPhys = J`, raw KCL + KVL alone force the physical
    primal-dual objective gap `Jᵀ uPhys - cᵀ iPhys` to equal total physical diode power dissipation
    `∑_e v_{D,e} * iPhys_e ≥ 0`. -/
theorem m169_passive_diode_primal_dual_gap_equals_dissipation
    {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (c : Fin E → F) (J : Fin V → F)
    (uPhys : Fin V → F) (iPhys : Fin E → F)
    (hKCLPhys : ∀ k : Fin V, divergence G iPhys k = J k)
    (hPassive : ∀ e : Fin E, (0 : F) ≤ m169_diodeDrop G uPhys c e * iPhys e) :
    (dot J uPhys - dot c iPhys = finSum E (fun e => m169_diodeDrop G uPhys c e * iPhys e)) ∧
    ((0 : F) ≤ dot J uPhys - dot c iPhys) := by
  have hDotJU : dot J uPhys = dot (coboundary G uPhys) iPhys := by
    have hComm : dot J uPhys = dot uPhys (divergence G iPhys) := by
      unfold dot
      exact finSum_congr (fun k => by rw [← hKCLPhys k, mul_comm])
    rw [hComm, ← discrete_green_gauss G uPhys iPhys]
  have hGap : dot J uPhys - dot c iPhys =
      finSum E (fun e => m169_diodeDrop G uPhys c e * iPhys e) := by
    rw [hDotJU, ← dot_sub_left]
    rfl
  have hNonneg : (0 : F) ≤ dot J uPhys - dot c iPhys := by
    rw [hGap]
    exact finSum_nonneg E _ hPassive
  exact ⟨hGap, hNonneg⟩

-- ============================================================================
-- THEOREM 11: PASSIVE DIODE PRIMAL-DUAL FENCHEL-TELLEGEN LP OPTIMALITY SANDWICH
-- ============================================================================
/-- **Theorem 11 (`m169_passive_diode_primal_dual_fenchel_tellegen_sandwich`)**:
    Constructive two-sided hardware certificate bracketing ANY primal-feasible LP potential `uStar`
    (`B uStar ≤ c`) and ANY dual-feasible LP flow `iStar` (`Bᵀ iStar = J`, `iStar ≥ 0`) around the
    physical DC equilibrium `(uPhys, iPhys)` of a passive COTS diode mesh (`-iSat ≤ iPhys`,
    `0 ≤ v_D * iPhys`):
    `Jᵀ uStar - ∑_e iSat_e * (c_e - (B uStar)_e) ≤ cᵀ iPhys ≤ Jᵀ uPhys ≤ cᵀ iStar + ∑_e max(0, v_{D,e}) * iStar_e`. -/
theorem m169_passive_diode_primal_dual_fenchel_tellegen_sandwich
    {F : Type u} [OrderedField F] [DecidableRel (fun a b : F => a < b)] {V E : Nat}
    (G : CircuitGraph V E) (c iSat : Fin E → F) (J : Fin V → F)
    (uPhys uStar : Fin V → F) (iPhys iStar : Fin E → F)
    (hPassive    : ∀ e : Fin E, (0 : F) ≤ m169_diodeDrop G uPhys c e * iPhys e)
    (hLeak       : ∀ e : Fin E, -(iSat e) ≤ iPhys e)
    (hKCLPhys    : ∀ k : Fin V, divergence G iPhys k = J k)
    (hPrimalFeas : ∀ e : Fin E, coboundary G uStar e ≤ c e)
    (hDualKCL    : ∀ k : Fin V, divergence G iStar k = J k)
    (hDualNonneg : ∀ e : Fin E, (0 : F) ≤ iStar e) :
    let primalStar := dot J uStar
    let dualStar   := dot c iStar
    let primalPhys := dot J uPhys
    let dualPhys   := dot c iPhys
    let pDissDiode := finSum E (fun e => m169_diodeDrop G uPhys c e * iPhys e)
    let leakCert   := finSum E (fun e => iSat e * (c e - coboundary G uStar e))
    let kneeCert   := finSum E (fun e => m169_posPart (m169_diodeDrop G uPhys c e) * iStar e)
    (primalPhys - dualPhys = pDissDiode) ∧
    (primalStar - leakCert ≤ dualPhys) ∧
    (dualPhys ≤ primalPhys) ∧
    (primalPhys ≤ dualStar + kneeCert) := by
  have hBase := m169_passive_diode_primal_dual_gap_equals_dissipation G c J uPhys iPhys hKCLPhys hPassive

  have hDualGePrimal :
      dot J uStar - finSum E (fun e => iSat e * (c e - coboundary G uStar e)) ≤ dot c iPhys := by
    have hJUStar : dot J uStar = dot (coboundary G uStar) iPhys := by
      have hComm : dot J uStar = dot uStar (divergence G iPhys) := by
        unfold dot
        exact finSum_congr (fun k => by rw [← hKCLPhys k, mul_comm])
      rw [hComm, ← discrete_green_gauss G uStar iPhys]
    apply hyst_sub_nonneg_iff.mp
    have hRewrite :
        dot c iPhys - (dot J uStar - finSum E (fun e => iSat e * (c e - coboundary G uStar e))) =
        finSum E (fun e => (iPhys e + iSat e) * (c e - coboundary G uStar e)) := by
      rw [hJUStar, sub_eq_add_neg (dot c iPhys),
          sub_eq_add_neg (dot (coboundary G uStar) iPhys),
          neg_add, neg_neg, ← add_assoc, ← sub_eq_add_neg (dot c iPhys),
          ← dot_sub_left]
      unfold dot
      rw [← finSum_add]
      apply finSum_congr
      intro e
      rw [mul_comm (c e - coboundary G uStar e) (iPhys e), add_mul]
    rw [hRewrite]
    apply finSum_nonneg
    intro e
    have hLeakNN : (0 : F) ≤ iPhys e + iSat e := by
      have h1 := hyst_sub_nonneg_iff.mpr (hLeak e)
      rw [sub_eq_add_neg (iPhys e) (-(iSat e)), neg_neg] at h1
      exact h1
    have hSlackNN : (0 : F) ≤ c e - coboundary G uStar e :=
      hyst_sub_nonneg_iff.mpr (hPrimalFeas e)
    exact mul_nonneg hLeakNN hSlackNN

  have hMidLe : dot c iPhys ≤ dot J uPhys :=
    hyst_sub_nonneg_iff.mp hBase.2

  have hPrimalLeDual :
      dot J uPhys ≤ dot c iStar +
        finSum E (fun e => m169_posPart (m169_diodeDrop G uPhys c e) * iStar e) := by
    have hJUPhys : dot J uPhys = dot (coboundary G uPhys) iStar := by
      have hComm : dot J uPhys = dot uPhys (divergence G iStar) := by
        unfold dot
        exact finSum_congr (fun k => by rw [← hDualKCL k, mul_comm])
      rw [hComm, ← discrete_green_gauss G uPhys iStar]
    have hDiffId : dot J uPhys - dot c iStar =
        finSum E (fun e => m169_diodeDrop G uPhys c e * iStar e) := by
      rw [hJUPhys, ← dot_sub_left]
      rfl
    have hSumLe :
        finSum E (fun e => m169_diodeDrop G uPhys c e * iStar e) ≤
        finSum E (fun e => m169_posPart (m169_diodeDrop G uPhys c e) * iStar e) := by
      apply m169_finSum_le
      intro e
      exact m169_mul_le_mul_of_nonneg_right
        (hyst_le_maxF_right 0 (m169_diodeDrop G uPhys c e))
        (hDualNonneg e)
    apply hyst_sub_nonneg_iff.mp
    have hRearr :
        (dot c iStar + finSum E (fun e => m169_posPart (m169_diodeDrop G uPhys c e) * iStar e)) -
          dot J uPhys =
        finSum E (fun e => m169_posPart (m169_diodeDrop G uPhys c e) * iStar e) -
          (dot J uPhys - dot c iStar) := by
      rw [add_comm (dot c iStar), sub_eq_add_neg _ (dot J uPhys),
          add_assoc, ← sub_eq_add_neg (dot c iStar) (dot J uPhys),
          ← neg_sub (dot J uPhys) (dot c iStar), ← sub_eq_add_neg]
    rw [hRearr, hDiffId]
    exact hyst_sub_nonneg_iff.mpr hSumLe

  exact ⟨hBase.1, hDualGePrimal, hMidLe, hPrimalLeDual⟩

-- ============================================================================
-- THEOREM 12: KVL PATH TELESCOPING & DETERMINISTIC SUBOPTIMAL-CHORD EXTINCTION
-- ============================================================================
/-- **Theorem 12 (`m169_passive_diode_suboptimal_chord_extinction`)**:
    Along ANY `K`-hop directed path `pathNode 0 → ... → pathNode K` whose edges satisfy forward
    knee ceiling `v_D (pathEdge s) ≤ vKnee (pathEdge s)`, KVL telescopes constructively to cap
    `uPhys (pathNode 0) - uPhys (pathNode K) ≤ ∑_{s < K} (c (pathEdge s) + vKnee (pathEdge s))`.
    Consequently, ANY parallel suboptimal chord `eChord` from `pathNode 0` to `pathNode K` whose
    cost `c eChord` strictly exceeds that knee-inflated path cost is strictly reverse-biased
    (`v_D eChord < 0`) and extinguished into reverse leakage `-iSat eChord ≤ iPhys eChord ≤ 0`! -/
theorem m169_passive_diode_suboptimal_chord_extinction
    {F : Type u} [OrderedField F] {V E K : Nat}
    (G : CircuitGraph V E) (c vKnee iSat : Fin E → F)
    (uPhys : Fin V → F) (iPhys : Fin E → F)
    (pathNode : Nat → Fin V) (pathEdge : Fin K → Fin E)
    (hPathSrc : ∀ s : Fin K, G.src (pathEdge s) = pathNode s.val)
    (hPathDst : ∀ s : Fin K, G.dst (pathEdge s) = pathNode (s.val + 1))
    (hPathKnee : ∀ s : Fin K, m169_diodeDrop G uPhys c (pathEdge s) ≤ vKnee (pathEdge s))
    (eChord : Fin E)
    (hChordSrc : G.src eChord = pathNode 0)
    (hChordDst : G.dst eChord = pathNode K)
    (hReversePol : m169_diodeDrop G uPhys c eChord < 0 → iPhys eChord ≤ 0)
    (hLeakFloor  : -(iSat eChord) ≤ iPhys eChord)
    (hSuboptimal : finSum K (fun s => c (pathEdge s) + vKnee (pathEdge s)) < c eChord) :
    (uPhys (pathNode 0) - uPhys (pathNode K) ≤
      finSum K (fun s => c (pathEdge s) + vKnee (pathEdge s))) ∧
    (m169_diodeDrop G uPhys c eChord < 0) ∧
    ((0 : F) < c eChord - coboundary G uPhys eChord ∧
     (0 : F) ≤ iSat eChord ∧ iPhys eChord ≤ 0) := by
  have hTelescope :
      uPhys (pathNode 0) - uPhys (pathNode K) =
      finSum K (fun s => coboundary G uPhys (pathEdge s)) := by
    rw [← yee2d_finSum_telescope K (fun m => uPhys (pathNode m))]
    apply finSum_congr
    intro s
    unfold coboundary
    rw [hPathSrc s, hPathDst s]

  have hStepBound : ∀ s : Fin K,
      coboundary G uPhys (pathEdge s) ≤ c (pathEdge s) + vKnee (pathEdge s) := by
    intro s
    have hk := hyst_add_le_add (hPathKnee s) (le_refl (c (pathEdge s)))
    unfold m169_diodeDrop at hk
    rw [sub_add_cancel, add_comm (vKnee (pathEdge s)) (c (pathEdge s))] at hk
    exact hk

  have hPathCap :
      uPhys (pathNode 0) - uPhys (pathNode K) ≤
      finSum K (fun s => c (pathEdge s) + vKnee (pathEdge s)) := by
    rw [hTelescope]
    exact m169_finSum_le K _ _ hStepBound

  have hChordDropEq : coboundary G uPhys eChord = uPhys (pathNode 0) - uPhys (pathNode K) := by
    unfold coboundary
    rw [hChordSrc, hChordDst]

  have hChordLtCost : coboundary G uPhys eChord < c eChord := by
    rw [hChordDropEq]
    cases (le_iff_lt_or_eq _ _).mp hPathCap with
    | inl hlt => exact OrderedField.lt_trans hlt hSuboptimal
    | inr heq =>
      rw [heq]
      exact hSuboptimal

  have hRevBias : m169_diodeDrop G uPhys c eChord < 0 := by
    unfold m169_diodeDrop
    have hPos : (0 : F) < c eChord - coboundary G uPhys eChord := sub_pos_of_lt hChordLtCost
    have hNeg := OrderedField.add_lt_add_left hPos (coboundary G uPhys eChord - c eChord)
    rw [add_zero, ← neg_sub (coboundary G uPhys eChord) (c eChord), add_neg_cancel] at hNeg
    exact hNeg

  have hIRev : iPhys eChord ≤ 0 := hReversePol hRevBias
  have hSatNN : (0 : F) ≤ iSat eChord := by
    have hNegLe : -(iSat eChord) ≤ 0 := hyst_le_trans hLeakFloor hIRev
    have h1 := hyst_add_le_add hNegLe (le_refl (iSat eChord))
    rw [neg_add_cancel, zero_add] at h1
    exact h1
  exact ⟨hPathCap, hRevBias, ⟨sub_pos_of_lt hChordLtCost, hSatNN, hIRev⟩⟩

-- ============================================================================
-- THEOREM 13: ALL-IN-ONE RATIONAL HARDWARE MASTER WITNESS OVER OrderedField F
-- ============================================================================
/-- **Theorem 13 (`m169_finite_nudge_and_diode_lp_rational_master_witness`)**:
    Over ANY `OrderedField F` `[DecidableRel (<)]`, concrete rational circuit witnesses verify:
    1. At finite nudge `β = 5` (`vp0 = 2`, `vpb = 7`), Cross-Bilinear Adjoint recovers the exact
       sensitivity `2`, whereas classical 1-sided EP outputs `9 / 2` with strictly positive
       parasitic self-quadratic bias `5 / 2 > 0`;
    2. On a two-output resistive mesh (`G_Th1 = 2 ≠ 4 = G_Th2`, `vIn = 4`, `uT1 = uT2 = 1`),
       exact gradients are `(1, 1/2)` whereas Coupled Learning (`η → 0`) outputs `(2, 2)` with
       strictly non-zero collinearity determinant `-1 ≠ 0`;
    3. On a 3-node passive COTS diode Shortest-Path LP triangle (`0 → 1 → 2` cost `3 + 4 = 7` vs
       direct chord `0 → 2` cost `10`) with physical reverse leakage `iLeak = 1 / 100` on the
       suboptimal chord, the Primal-Dual Fenchel-Tellegen sandwich holds AND the suboptimal chord
       is strictly reverse-biased (`v_D = -1 < 0`) and extinguished into `[-1/100, 0]`. -/
theorem m169_finite_nudge_and_diode_lp_rational_master_witness
    {F : Type u} [OrderedField F] [DecidableRel (fun a b : F => a < b)] :
    let beta : F := m169_natF 5
    let vp0  : F := 2
    let vpb  : F := m169_natF 7
    let M : m169_TwoPortDecoupledMesh F :=
      { g1 := 1, gLoad1 := 1, g2 := 2, gLoad2 := 2, vIn := 4, uT1 := 1, uT2 := 1 }
    let G_tri : CircuitGraph 3 3 :=
      { src := fun e =>
          if e.val = 0 then m169_idx3_0
          else if e.val = 1 then m169_idx3_1
          else m169_idx3_0
        dst := fun e =>
          if e.val = 0 then m169_idx3_1
          else m169_idx3_2 }
    let c : Fin 3 → F := fun e =>
      if e.val = 0 then m169_natF 3
      else if e.val = 1 then m169_natF 4
      else m169_natF 10
    let iLeak : F := 1 / m169_natF 100
    let iSat  : Fin 3 → F := fun _ => iLeak
    let J     : Fin 3 → F := fun k =>
      if k.val = 0 then 1 else if k.val = 1 then 0 else -(1 : F)
    let uStar : Fin 3 → F := fun k =>
      if k.val = 0 then m169_natF 7 else if k.val = 1 then m169_natF 4 else 0
    let iStar : Fin 3 → F := fun e =>
      if e.val = 0 then 1 else if e.val = 1 then 1 else 0
    let uPhys : Fin 3 → F := fun k =>
      if k.val = 0 then m169_natF 9 else if k.val = 1 then m169_natF 5 else 0
    let iPhys : Fin 3 → F := fun e =>
      if e.val = 0 then 1 + iLeak else if e.val = 1 then 1 + iLeak else -iLeak
    (m169_crossBilinearEst vp0 vpb beta = 2) ∧
    (m169_classicalOneSidedEPEst vp0 vpb beta - m169_crossBilinearEst vp0 vpb beta =
      m169_natF 5 / 2) ∧
    ((0 : F) < m169_classicalOneSidedEPEst vp0 vpb beta - m169_crossBilinearEst vp0 vpb beta) ∧
    (m169_twoPortExactGrad1 M = 1 ∧ m169_twoPortExactGrad2 M = 1 / 2) ∧
    (m169_twoPortCLGrad1 M * m169_twoPortExactGrad2 M -
       m169_twoPortCLGrad2 M * m169_twoPortExactGrad1 M = -(1 : F)) ∧
    (m169_twoPortCLGrad1 M * m169_twoPortExactGrad2 M -
       m169_twoPortCLGrad2 M * m169_twoPortExactGrad1 M ≠ 0) ∧
    (dot J uStar - finSum 3 (fun e => iSat e * (c e - coboundary G_tri uStar e)) ≤ dot c iPhys ∧
     dot c iPhys ≤ dot J uPhys ∧
     dot J uPhys ≤ dot c iStar +
       finSum 3 (fun e => m169_posPart (m169_diodeDrop G_tri uPhys c e) * iStar e)) ∧
    (m169_diodeDrop G_tri uPhys c m169_idx3_2 = -(1 : F) ∧
     m169_diodeDrop G_tri uPhys c m169_idx3_2 < 0 ∧
     -(iSat m169_idx3_2) ≤ iPhys m169_idx3_2 ∧ iPhys m169_idx3_2 ≤ 0) := by
  let beta : F := m169_natF 5
  let vp0  : F := 2
  let vpb  : F := m169_natF 7
  have h5Pos : (0 : F) < beta := m169_natF_succ_pos 4
  have h5Ne  : beta ≠ 0 := ne_of_gt h5Pos
  have h100Pos : (0 : F) < m169_natF 100 := m169_natF_succ_pos 99

  have hNat1 : (m169_natF 1 : F) = 1 := zero_add 1
  have hNat2 : (m169_natF 2 : F) = 2 := by
    show ((0 : F) + 1) + 1 = 1 + 1
    rw [zero_add]
  have hNat4 : (m169_natF 4 : F) = 4 := by
    have h := m169_natF_add (F := F) 2 2
    rw [hNat2] at h
    exact h

  -- 1. Finite-beta Cross-Bilinear vs Classical 1-Sided EP
  have h7sub2 : vpb - vp0 = beta := by
    show m169_natF 7 - (2 : F) = m169_natF 5
    rw [← hNat2]
    have h7 : (m169_natF 7 : F) = m169_natF 5 + m169_natF 2 := m169_natF_add 5 2
    rw [h7, add_sub_cancel]

  have hCBVal : m169_crossBilinearEst vp0 vpb beta = 2 := by
    unfold m169_crossBilinearEst
    rw [h7sub2, mul_comm beta vp0]
    exact mul_div_cancel_right vp0 h5Ne

  have hEPBiasLem := (m169_standard_one_sided_ep_explicit_self_quadratic_bias vp0 vpb beta h5Ne).1
  have hEPBiasVal :
      m169_classicalOneSidedEPEst vp0 vpb beta - m169_crossBilinearEst vp0 vpb beta =
      beta / 2 := by
    rw [hEPBiasLem, h7sub2]
    unfold sq
    apply Eq.symm
    apply (eq_div_iff_mul_eq (mul_ne_zero two_ne_zero h5Ne)).mpr
    calc (2 * beta) * (beta / 2)
      _ = (2 * (beta / 2)) * beta := by
          rw [mul_comm 2 beta, mul_assoc beta 2 (beta / 2), mul_comm beta (2 * (beta / 2))]
      _ = beta * beta := by rw [mul_div_cancel_left beta two_ne_zero]

  have hEPBiasPos :
      (0 : F) < m169_classicalOneSidedEPEst vp0 vpb beta - m169_crossBilinearEst vp0 vpb beta := by
    rw [hEPBiasVal]
    exact div_pos h5Pos two_pos

  -- 2. Two-Output Coupled Learning Thevenin Angle Distortion
  let M : m169_TwoPortDecoupledMesh F :=
    { g1 := 1, gLoad1 := 1, g2 := 2, gLoad2 := 2, vIn := 4, uT1 := 1, uT2 := 1 }
  have hMTh1Eq : M.g1 + M.gLoad1 = 2 := rfl
  have hMTh2Eq : M.g2 + M.gLoad2 = 4 := rfl
  have hMTh1Pos : (0 : F) < M.g1 + M.gLoad1 := two_pos
  have hMTh2Pos : (0 : F) < M.g2 + M.gLoad2 := four_pos
  have h4Ne : (4 : F) ≠ 0 := ne_of_gt four_pos

  have hU1 : m169_twoPortU1Free M = 2 := by
    unfold m169_twoPortU1Free
    show (1 * (4 : F)) / 2 = 2
    rw [one_mul, m169_four_eq_two_mul_two]
    exact mul_div_cancel_right 2 two_ne_zero

  have hU2 : m169_twoPortU2Free M = 2 := by
    unfold m169_twoPortU2Free
    show ((2 : F) * 4) / 4 = 2
    exact mul_div_cancel_right 2 h4Ne

  have h2sub1 : (2 : F) - 1 = 1 := add_sub_cancel 1 1
  have h4sub2 : (4 : F) - 2 = 2 := add_sub_cancel 2 2

  have hG1 : m169_twoPortExactGrad1 M = 1 := by
    unfold m169_twoPortExactGrad1
    rw [hU1, hMTh1Eq]
    show (((2 : F) - 1) * ((4 : F) - 2)) / 2 = 1
    rw [h2sub1, h4sub2, one_mul, div_eq_mul_inv, mul_inv_cancel two_ne_zero]

  have hG2 : m169_twoPortExactGrad2 M = (1 : F) / 2 := by
    unfold m169_twoPortExactGrad2
    rw [hU2, hMTh2Eq]
    show (((2 : F) - 1) * ((4 : F) - 2)) / 4 = 1 / 2
    rw [h2sub1, h4sub2, one_mul]
    apply Eq.symm
    apply (eq_div_iff_mul_eq h4Ne).mpr
    calc (4 : F) * (1 / 2)
      _ = 2 * (2 * (1 / 2)) := by rw [m169_four_eq_two_mul_two, mul_assoc 2 2 (1 / 2)]
      _ = 2 * 1 := by rw [mul_div_cancel_left 1 two_ne_zero]
      _ = 2 := mul_one 2

  have hCLSuite := m169_coupled_learning_multi_output_thevenin_angle_distortion M hMTh1Pos hMTh2Pos
  have hCLDetVal :
      m169_twoPortCLGrad1 M * m169_twoPortExactGrad2 M -
        m169_twoPortCLGrad2 M * m169_twoPortExactGrad1 M = -(1 : F) := by
    rw [hCLSuite.2.2.1, hMTh1Eq, hMTh2Eq, hG1, hG2, one_mul]
    have h2sub4 : (2 : F) - 4 = -2 := by
      calc (2 : F) - (2 + 2)
        _ = (2 + (-2)) + (-2) := by rw [sub_eq_add_neg, neg_add, ← add_assoc]
        _ = 0 + (-2) := by rw [add_neg_cancel]
        _ = -2 := zero_add (-2)
    change ((2 : F) - 4) * (1 / 2) = -1
    rw [h2sub4, neg_mul, mul_div_cancel_left 1 two_ne_zero]

  have hCLDetNe :
      m169_twoPortCLGrad1 M * m169_twoPortExactGrad2 M -
        m169_twoPortCLGrad2 M * m169_twoPortExactGrad1 M ≠ 0 := by
    rw [hCLDetVal]
    intro hNeg1Eq0
    have h1Eq0 : (1 : F) = 0 := eq_zero_of_neg_eq_zero hNeg1Eq0
    exact ne_of_gt OrderedField.zero_lt_one h1Eq0

  -- 3. Passive Diode Shortest-Path LP Triangle with Non-Zero Reverse Leakage
  let G_tri : CircuitGraph 3 3 :=
    { src := fun e =>
        if e.val = 0 then m169_idx3_0
        else if e.val = 1 then m169_idx3_1
        else m169_idx3_0
      dst := fun e =>
        if e.val = 0 then m169_idx3_1
        else m169_idx3_2 }
  let c : Fin 3 → F := fun e =>
    if e.val = 0 then m169_natF 3
    else if e.val = 1 then m169_natF 4
    else m169_natF 10
  let iLeak : F := 1 / m169_natF 100
  let iSat  : Fin 3 → F := fun _ => iLeak
  let vKnee : Fin 3 → F := fun _ => 1
  let J     : Fin 3 → F := fun k =>
    if k.val = 0 then 1 else if k.val = 1 then 0 else -(1 : F)
  let uStar : Fin 3 → F := fun k =>
    if k.val = 0 then m169_natF 7 else if k.val = 1 then m169_natF 4 else 0
  let iStar : Fin 3 → F := fun e =>
    if e.val = 0 then 1 else if e.val = 1 then 1 else 0
  let uPhys : Fin 3 → F := fun k =>
    if k.val = 0 then m169_natF 9 else if k.val = 1 then m169_natF 5 else 0
  let iPhys : Fin 3 → F := fun e =>
    if e.val = 0 then 1 + iLeak else if e.val = 1 then 1 + iLeak else -iLeak

  have hiLeakPos : (0 : F) < iLeak := div_pos OrderedField.zero_lt_one h100Pos
  have h1PlusLeakPos : (0 : F) < 1 + iLeak := add_pos OrderedField.zero_lt_one hiLeakPos

  have hFin3Cases : ∀ x : Fin 3, x = m169_idx3_0 ∨ x = m169_idx3_1 ∨ x = m169_idx3_2 := by
    intro x
    cases lt_or_eq_of_lt_succ x.isLt with
    | inr h2 => exact Or.inr (Or.inr (fin_eq_of_val_eq h2))
    | inl hlt2 =>
      cases lt_or_eq_of_lt_succ hlt2 with
      | inr h1 => exact Or.inr (Or.inl (fin_eq_of_val_eq h1))
      | inl hlt1 =>
        cases lt_or_eq_of_lt_succ hlt1 with
        | inr h0 => exact Or.inl (fin_eq_of_val_eq h0)
        | inl hlt0 => exact False.elim (not_lt_zero hlt0)

  have hVD0 : m169_diodeDrop G_tri uPhys c m169_idx3_0 = 1 := by
    show (m169_natF 9 - m169_natF 5) - m169_natF 3 = 1
    have h9 : (m169_natF 9 : F) = m169_natF 4 + m169_natF 5 := m169_natF_add 4 5
    have h4_3 : (m169_natF 4 : F) = m169_natF 1 + m169_natF 3 := m169_natF_add 1 3
    rw [h9, add_sub_cancel, h4_3, add_sub_cancel, hNat1]

  have hVD1 : m169_diodeDrop G_tri uPhys c m169_idx3_1 = 1 := by
    show (m169_natF 5 - 0) - m169_natF 4 = 1
    have h5 : (m169_natF 5 : F) = m169_natF 1 + m169_natF 4 := m169_natF_add 1 4
    rw [sub_zero, h5, add_sub_cancel, hNat1]

  have hVD2 : m169_diodeDrop G_tri uPhys c m169_idx3_2 = -(1 : F) := by
    show (m169_natF 9 - 0) - m169_natF 10 = -1
    have h10 : (m169_natF 10 : F) = m169_natF 9 + 1 := rfl
    rw [sub_zero, h10, sub_eq_add_neg (m169_natF 9) (m169_natF 9 + 1),
        neg_add, ← add_assoc, add_neg_cancel, zero_add]

  have hPassive : ∀ e : Fin 3, (0 : F) ≤ m169_diodeDrop G_tri uPhys c e * iPhys e := by
    intro e
    cases hFin3Cases e with
    | inl h0 =>
      rw [h0, hVD0]
      show (0 : F) ≤ 1 * (1 + iLeak)
      rw [one_mul]
      exact le_of_lt h1PlusLeakPos
    | inr hrest =>
      cases hrest with
      | inl h1 =>
        rw [h1, hVD1]
        show (0 : F) ≤ 1 * (1 + iLeak)
        rw [one_mul]
        exact le_of_lt h1PlusLeakPos
      | inr h2 =>
        rw [h2, hVD2]
        show (0 : F) ≤ (-1) * (-iLeak)
        rw [neg_mul_neg, one_mul]
        exact le_of_lt hiLeakPos

  have hLeak : ∀ e : Fin 3, -(iSat e) ≤ iPhys e := by
    intro e
    have hNegLe0 : -iLeak ≤ (0 : F) := by
      have hn := hyst_neg_le_neg (le_of_lt hiLeakPos)
      rw [neg_zero] at hn
      exact hn
    cases hFin3Cases e with
    | inl h0 =>
      rw [h0]
      exact hyst_le_trans hNegLe0 (le_of_lt h1PlusLeakPos)
    | inr hrest =>
      cases hrest with
      | inl h1 =>
        rw [h1]
        exact hyst_le_trans hNegLe0 (le_of_lt h1PlusLeakPos)
      | inr h2 =>
        rw [h2]
        exact le_refl (-iLeak)

  have hKCLPhys : ∀ k : Fin 3, divergence G_tri iPhys k = J k := by
    intro k
    unfold divergence
    rw [m169_finSum3_eval]
    cases hFin3Cases k with
    | inl hk0 =>
      rw [hk0]
      show (((1 + iLeak) - 0) + (0 - 0)) + ((-iLeak) - 0) = 1
      rw [sub_zero, sub_self, add_zero, sub_zero, add_assoc, add_neg_cancel, add_zero]
    | inr hrest =>
      cases hrest with
      | inl hk1 =>
        rw [hk1]
        show ((0 - (1 + iLeak)) + ((1 + iLeak) - 0)) + (0 - 0) = 0
        rw [sub_self, add_zero, sub_zero, sub_eq_add_neg 0 (1 + iLeak), zero_add, neg_add_cancel]
      | inr hk2 =>
        rw [hk2]
        show ((0 - 0) + (0 - (1 + iLeak))) + (0 - (-iLeak)) = -1
        rw [sub_self, zero_add, sub_eq_add_neg 0 (1 + iLeak), zero_add,
            sub_eq_add_neg 0 (-iLeak), zero_add, neg_neg, neg_add, add_assoc, neg_add_cancel, add_zero]

  have hPrimalFeas : ∀ e : Fin 3, coboundary G_tri uStar e ≤ c e := by
    intro e
    cases hFin3Cases e with
    | inl h0 =>
      rw [h0]
      show m169_natF 7 - m169_natF 4 ≤ m169_natF 3
      have h7 : (m169_natF 7 : F) = m169_natF 3 + m169_natF 4 := m169_natF_add 3 4
      rw [h7, add_sub_cancel]
      exact le_refl _
    | inr hrest =>
      cases hrest with
      | inl h1 =>
        rw [h1]
        show m169_natF 4 - 0 ≤ m169_natF 4
        rw [sub_zero]
        exact le_refl _
      | inr h2 =>
        rw [h2]
        show m169_natF 7 - 0 ≤ m169_natF 10
        rw [sub_zero]
        apply le_of_lt
        apply lt_of_sub_pos
        have h10 : (m169_natF 10 : F) = m169_natF 3 + m169_natF 7 := m169_natF_add 3 7
        rw [h10, add_sub_cancel]
        exact m169_natF_succ_pos 2

  have hDualKCL : ∀ k : Fin 3, divergence G_tri iStar k = J k := by
    intro k
    unfold divergence
    rw [m169_finSum3_eval]
    cases hFin3Cases k with
    | inl hk0 =>
      rw [hk0]
      show (((1 : F) - 0) + (0 - 0)) + (0 - 0) = 1
      rw [sub_zero, sub_self, add_zero, add_zero]
    | inr hrest =>
      cases hrest with
      | inl hk1 =>
        rw [hk1]
        show (((0 : F) - 1) + (1 - 0)) + (0 - 0) = 0
        rw [sub_self, add_zero, sub_zero, sub_eq_add_neg 0 1, zero_add, neg_add_cancel]
      | inr hk2 =>
        rw [hk2]
        show (((0 : F) - 0) + (0 - 1)) + (0 - 0) = -1
        rw [sub_self, zero_add, add_zero, sub_eq_add_neg 0 1, zero_add]

  have hDualNonneg : ∀ e : Fin 3, (0 : F) ≤ iStar e := by
    intro e
    cases hFin3Cases e with
    | inl h0 => rw [h0]; exact le_of_lt OrderedField.zero_lt_one
    | inr hrest =>
      cases hrest with
      | inl h1 => rw [h1]; exact le_of_lt OrderedField.zero_lt_one
      | inr h2 => rw [h2]; exact le_refl 0

  have hSandwich := m169_passive_diode_primal_dual_fenchel_tellegen_sandwich
    G_tri c iSat J uPhys uStar iPhys iStar
    hPassive hLeak hKCLPhys hPrimalFeas hDualKCL hDualNonneg

  -- Invoke Theorem 12 on the 2-hop shortest path 0 -> 1 -> 2 vs chord eChord = idx3_2 (0 -> 2):
  let pathNode : Nat → Fin 3 := fun m =>
    if m = 0 then m169_idx3_0 else if m = 1 then m169_idx3_1 else m169_idx3_2
  let pathEdge : Fin 2 → Fin 3 := fun s =>
    if s.val = 0 then m169_idx3_0 else m169_idx3_1

  have hFin2Cases : ∀ s : Fin 2, s = m169_idx2_0 ∨ s = m169_idx2_1 := by
    intro s
    cases lt_or_eq_of_lt_succ s.isLt with
    | inr h1 => exact Or.inr (fin_eq_of_val_eq h1)
    | inl hlt1 =>
      cases lt_or_eq_of_lt_succ hlt1 with
      | inr h0 => exact Or.inl (fin_eq_of_val_eq h0)
      | inl hlt0 => exact False.elim (not_lt_zero hlt0)

  have hPathSrc : ∀ s : Fin 2, G_tri.src (pathEdge s) = pathNode s.val := by
    intro s
    cases hFin2Cases s with
    | inl h0 => rw [h0]; rfl
    | inr h1 => rw [h1]; rfl

  have hPathDst : ∀ s : Fin 2, G_tri.dst (pathEdge s) = pathNode (s.val + 1) := by
    intro s
    cases hFin2Cases s with
    | inl h0 => rw [h0]; rfl
    | inr h1 => rw [h1]; rfl

  have hPathKnee : ∀ s : Fin 2, m169_diodeDrop G_tri uPhys c (pathEdge s) ≤ vKnee (pathEdge s) := by
    intro s
    cases hFin2Cases s with
    | inl h0 =>
      rw [h0]
      change m169_diodeDrop G_tri uPhys c m169_idx3_0 ≤ 1
      rw [hVD0]
      exact le_refl 1
    | inr h1 =>
      rw [h1]
      change m169_diodeDrop G_tri uPhys c m169_idx3_1 ≤ 1
      rw [hVD1]
      exact le_refl 1

  have hRevPolChord : m169_diodeDrop G_tri uPhys c m169_idx3_2 < 0 → iPhys m169_idx3_2 ≤ 0 := by
    intro _
    show -iLeak ≤ 0
    have hn := hyst_neg_le_neg (le_of_lt hiLeakPos)
    rw [neg_zero] at hn
    exact hn

  have hSubopt : finSum 2 (fun s => c (pathEdge s) + vKnee (pathEdge s)) < c m169_idx3_2 := by
    rw [m169_finSum2_eval]
    show (m169_natF 3 + 1) + (m169_natF 4 + 1) < m169_natF 10
    have h4eq : (m169_natF 3 : F) + 1 = m169_natF 4 := rfl
    have h5eq : (m169_natF 4 : F) + 1 = m169_natF 5 := rfl
    rw [h4eq, h5eq, ← m169_natF_add 4 5]
    apply lt_of_sub_pos
    have h10 : (m169_natF 10 : F) = m169_natF 1 + m169_natF 9 := m169_natF_add 1 9
    rw [h10, add_sub_cancel]
    exact m169_natF_succ_pos 0

  have hExtinct := m169_passive_diode_suboptimal_chord_extinction
    G_tri c vKnee iSat uPhys iPhys pathNode pathEdge
    hPathSrc hPathDst hPathKnee m169_idx3_2 rfl rfl
    hRevPolChord (hLeak m169_idx3_2) hSubopt

  exact ⟨hCBVal, hEPBiasVal, hEPBiasPos, ⟨hG1, hG2⟩, hCLDetVal, hCLDetNe,
    ⟨hSandwich.2.1, hSandwich.2.2.1, hSandwich.2.2.2⟩,
    ⟨hVD2, hExtinct.2.1, hLeak m169_idx3_2, hExtinct.2.2.2.2⟩⟩

end M169FiniteNudgeTellegenKronBregmanLearningModule
