/-!
================================================================================
MODULE M164: THE PASSIVE MONOTONE TRANSFER TRICHOTOMY — UNIVERSAL SECANT
GROUNDED-NODE MONOTONICITY, SERIES-PARALLEL INTERNAL BRANCH MONOTONICITY &
K4 WHEATSTONE N-SHAPED DOUBLE-POLARITY-REVERSAL BRIDGE
================================================================================
Constructed strictly bottom-up from raw elementary 2-terminal passive strictly
increasing branch laws (`v1 < v2 → i_e v1 < i_e v2`, `i_e 0 = 0`) and local
nodal KCL over an arbitrary `OrderedField F` (`Init`-only, zero external
imports, zero custom axioms, zero `propext`, zero `Quot.sound`, zero
`Classical.choice`, zero unproved obligations).
================================================================================
-/

section M164PassiveMonotoneTrichotomyNFoldedBridgeModule

/-- Constructive natural-number embedding into `OrderedField F` (zero `OfNat` instances). -/
def m164_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m164_natF k + 1

/-- Strictly passive, strictly increasing 2-terminal resistive/diode branch law (`i_e 0 = 0`,
    `v1 < v2 → i_e v1 < i_e v2`). -/
structure m164_IsPassiveMonotoneBranch {F : Type u} [OrderedField F] (i_e : F → F) : Prop where
  zero_at_zero : i_e 0 = 0
  strict_mono  : ∀ {v1 v2 : F}, v1 < v2 → i_e v1 < i_e v2

/-- Inductive 2-terminal Series-Parallel network (`K4`-minor-free) parameterized by positive
    oriented branch secant conductances `g > 0`. -/
inductive m164_SPNet (F : Type u) where
  | leaf : F → m164_SPNet F
  | par  : m164_SPNet F → m164_SPNet F → m164_SPNet F
  | ser  : m164_SPNet F → m164_SPNet F → m164_SPNet F

/-- Positivity of every leaf secant conductance inside a Series-Parallel network. -/
def m164_spAllPos {F : Type u} [OrderedField F] : m164_SPNet F → Prop
  | m164_SPNet.leaf g     => (0 : F) < g
  | m164_SPNet.par N1 N2  => m164_spAllPos N1 ∧ m164_spAllPos N2
  | m164_SPNet.ser N1 N2  => m164_spAllPos N1 ∧ m164_spAllPos N2

/-- Effective port secant conductance of a 2-terminal Series-Parallel network. -/
def m164_spEffG {F : Type u} [OrderedField F] : m164_SPNet F → F
  | m164_SPNet.leaf g     => g
  | m164_SPNet.par N1 N2  => m164_spEffG N1 + m164_spEffG N2
  | m164_SPNet.ser N1 N2  =>
      (m164_spEffG N1 * m164_spEffG N2) / (m164_spEffG N1 + m164_spEffG N2)

/-- Recursive predicate asserting that under terminal voltage increment `dV`, every internal
    subnetwork and every leaf branch experiences strictly positive voltage drop `0 < dv_e`
    and strictly positive branch current increment `0 < di_e`. -/
def m164_spAllBranchesPosFlow {F : Type u} [OrderedField F] : m164_SPNet F → F → Prop
  | m164_SPNet.leaf g, dV => (0 : F) < dV ∧ (0 : F) < g * dV
  | m164_SPNet.par N1 N2, dV =>
      ((0 : F) < dV ∧ (0 : F) < (m164_spEffG N1 + m164_spEffG N2) * dV) ∧
      m164_spAllBranchesPosFlow N1 dV ∧
      m164_spAllBranchesPosFlow N2 dV
  | m164_SPNet.ser N1 N2, dV =>
      let G1 := m164_spEffG N1
      let G2 := m164_spEffG N2
      let dV1 := (G2 * dV) / (G1 + G2)
      let dV2 := (G1 * dV) / (G1 + G2)
      ((0 : F) < dV1 ∧ (0 : F) < dV2 ∧ dV1 + dV2 = dV) ∧
      m164_spAllBranchesPosFlow N1 dV1 ∧
      m164_spAllBranchesPosFlow N2 dV2

/-- Recursive extractor recording that every leaf voltage/current increment in a Series-Parallel
    network forbids non-positive differential transfer (`¬ (dv_e ≤ 0)`, `¬ (di_e ≤ 0)`) and
    forbids DC polarity reversal from any positive lower-rail drop `0 < v_e1`. -/
def m164_spNoBackwardsOrReversal {F : Type u} [OrderedField F] : m164_SPNet F → F → Prop
  | m164_SPNet.leaf g, dV =>
      ¬ (dV ≤ 0) ∧ ¬ (g * dV ≤ 0) ∧
        (∀ v1 v2 : F, (0 : F) < v1 → v2 - v1 = dV → (0 : F) < v2 ∧ v1 < v2)
  | m164_SPNet.par N1 N2, dV =>
      m164_spNoBackwardsOrReversal N1 dV ∧ m164_spNoBackwardsOrReversal N2 dV
  | m164_SPNet.ser N1 N2, dV =>
      let G1 := m164_spEffG N1
      let G2 := m164_spEffG N2
      m164_spNoBackwardsOrReversal N1 ((G2 * dV) / (G1 + G2)) ∧
      m164_spNoBackwardsOrReversal N2 ((G1 * dV) / (G1 + G2))

/-- Secant Laplacian determinant of a 5-branch `K4` Wheatstone bridge:
    `D = (gSA + gA0) * (gSB + gB0) + gAB * ((gSA + gA0) + (gSB + gB0))`. -/
def m164_k4SecantDet {F : Type u} [OrderedField F] (gSA gA0 gSB gB0 gAB : F) : F :=
  (gSA + gA0) * (gSB + gB0) + gAB * ((gSA + gA0) + (gSB + gB0))

/-- Linear Ohmic branch `i(v) = g * v`. -/
def m164_linBranch {F : Type u} [OrderedField F] (g v : F) : F := g * v

/-- General cubic-quintic passive polynomial branch `i(v) = (c1 * v + c3 * v^3) + c5 * v^5`. -/
def m164_polyBranch135 {F : Type u} [OrderedField F] (c1 c3 c5 v : F) : F :=
  (c1 * v + c3 * (v * sq v)) + c5 * (v * sq (sq v))

/-- 5-edge `K4` cubic branch `i_A0(v) = (1/4) * v + v^3`. -/
def m164_k4CubicBranchA0 {F : Type u} [OrderedField F] (v : F) : F :=
  ((1 : F) / 4) * v + v * sq v

/-- Piecewise-linear passive diode-resistor branch `i(v) = g0 * v + g1 * maxF 0 (v - vth)`. -/
def m164_pwDiodeBranch {F : Type u} [OrderedField F] [DecidableRel (fun a b : F => a < b)]
    (g0 g1 vth v : F) : F :=
  g0 * v + g1 * maxF 0 (v - vth)

/-- Smooth cubic-quintic N-folded `K4` arm-A branch `i_A0(v) = 2 * v + 90 * v^3`. -/
def m164_smoothNArmA0 {F : Type u} [OrderedField F] (v : F) : F :=
  m164_polyBranch135 2 (m164_natF 90) 0 v

/-- Smooth cubic-quintic N-folded `K4` arm-B branch `i_B0(v) = (67/4) * v + 64 * v^5`. -/
def m164_smoothNArmB0 {F : Type u} [OrderedField F] (v : F) : F :=
  m164_polyBranch135 (m164_natF 67 / 4) 0 (m164_natF 64) v

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC & ORDER HELPERS (ZERO AXIOMS)
-- ============================================================================

private theorem m164_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m164_natF (a + b) : F) = m164_natF a + m164_natF b
  | 0 => by
      have h0 : (m164_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m164_natF (a + Nat.succ b) : F) = m164_natF (a + b) + 1 := rfl
      have hsb : (m164_natF (Nat.succ b) : F) = m164_natF b + 1 := rfl
      rw [hs, hsb, m164_natF_add a b, add_assoc]

private theorem m164_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m164_natF (a * b) : F) = m164_natF a * m164_natF b
  | 0 => by
      have h0 : (m164_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m164_natF (a * Nat.succ b) : F) = m164_natF (a * b + a) := rfl
      have hsb : (m164_natF (Nat.succ b) : F) = m164_natF b + 1 := rfl
      rw [hm, m164_natF_add (a * b) a, m164_natF_mul a b, hsb, mul_add, mul_one]

private theorem m164_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m164_natF (Nat.succ k)
  | 0 => by
      have h1 : (m164_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m164_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m164_natF_lt {F : Type u} [OrderedField F] (a k : Nat) :
    (m164_natF a : F) < m164_natF (a + Nat.succ k) := by
  apply lt_of_sub_pos
  rw [m164_natF_add a (Nat.succ k), add_comm (m164_natF a) (m164_natF (Nat.succ k)), add_sub_cancel]
  exact m164_natF_succ_pos k

private theorem m164_natF_sub {F : Type u} [OrderedField F] (b d : Nat) :
    (m164_natF (b + d) : F) - m164_natF b = m164_natF d := by
  rw [m164_natF_add b d, add_comm (m164_natF b) (m164_natF d), add_sub_cancel]

private theorem m164_div_eq_of_mul_eq {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) (h : b * c = a) : a / b = c :=
  ((eq_div_iff_mul_eq hb).mpr h).symm

private theorem m164_div_add_div_same {F : Type u} [OrderedField F]
    (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← add_mul]

private theorem m164_div_sub_div_same {F : Type u} [OrderedField F]
    (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul]

private theorem m164_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m164_div_lt_div_of_pos {F : Type u} [OrderedField F]
    {a b c : F} (hab : a < b) (hc : (0 : F) < c) : a / c < b / c := by
  apply lt_of_sub_pos
  rw [m164_div_sub_div_same]
  exact div_pos (sub_pos_of_lt hab) hc

private theorem m164_pos_of_mul_pos_left {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hab : (0 : F) < a * b) : (0 : F) < b := by
  have hInv : (0 : F) < inv a := inv_pos ha
  have hNe : a ≠ 0 := ne_of_gt ha
  have hProd : (0 : F) < inv a * (a * b) := OrderedField.mul_pos hInv hab
  rw [← mul_assoc (inv a) a b, inv_mul_cancel hNe, one_mul] at hProd
  exact hProd

private theorem m164_nonneg_of_mul_nonneg_left {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hab : (0 : F) ≤ a * b) : (0 : F) ≤ b := by
  rcases (le_iff_lt_or_eq 0 (a * b)).mp hab with hLt | hEq
  · exact le_of_lt (m164_pos_of_mul_pos_left ha hLt)
  · have hNe : a ≠ 0 := ne_of_gt ha
    have hb0 : b = 0 := by
      calc b
        _ = 1 * b := (one_mul b).symm
        _ = (inv a * a) * b := by rw [inv_mul_cancel hNe]
        _ = inv a * (a * b) := mul_assoc (inv a) a b
        _ = inv a * 0 := by rw [← hEq]
        _ = 0 := mul_zero (inv a)
    rw [hb0]
    exact le_refl 0

private theorem m164_mul_neg_of_pos_of_neg {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hb : b < 0) : a * b < 0 := by
  have hnb : (0 : F) < -b := neg_pos_of_neg hb
  have hp : (0 : F) < a * (-b) := OrderedField.mul_pos ha hnb
  rw [mul_neg] at hp
  have hSub : (0 : F) < 0 - (a * b) := by
    rw [sub_eq_add_neg, zero_add]
    exact hp
  exact lt_of_sub_pos hSub

private theorem m164_add_neg_of_neg_of_nonpos {F : Type u} [OrderedField F]
    {a b : F} (ha : a < 0) (hb : b ≤ 0) : a + b < 0 := by
  have hna : (0 : F) < -a := neg_pos_of_neg ha
  have hnb : (0 : F) ≤ -b := by
    have h0 : (0 : F) ≤ 0 - b := hyst_sub_nonneg_iff.mpr hb
    rw [sub_eq_add_neg, zero_add] at h0
    exact h0
  have hp : (0 : F) < (-a) + (-b) := add_pos_of_pos_of_nonneg hna hnb
  rw [← neg_add] at hp
  have hSub : (0 : F) < 0 - (a + b) := by
    rw [sub_eq_add_neg, zero_add]
    exact hp
  exact lt_of_sub_pos hSub

private theorem m164_linBranch_is_passive_monotone {F : Type u} [OrderedField F]
    {g : F} (hg : (0 : F) < g) : m164_IsPassiveMonotoneBranch (m164_linBranch g) := by
  refine ⟨mul_zero g, ?_⟩
  intro v1 v2 hLt
  unfold m164_linBranch
  exact mul_lt_mul_of_pos_left hLt hg

/-- Constructive recursive finite minimum over `Fin (N + 1)` using `OrderedField.lt_trichotomy`
    into `Prop` (zero `Classical.choice`, zero `DecidableRel`). -/
private theorem m164_fin_exists_min {F : Type u} [OrderedField F] :
    ∀ (N : Nat) (f : Fin (N + 1) → F), ∃ m : Fin (N + 1), ∀ j : Fin (N + 1), f m ≤ f j
  | 0, f => by
      refine ⟨⟨0, Nat.zero_lt_succ 0⟩, ?_⟩
      intro j
      rcases lt_or_eq_of_lt_succ j.isLt with hjLt | hjEq
      · exact False.elim (not_lt_zero hjLt)
      · have hEq : j = ⟨0, Nat.zero_lt_succ 0⟩ := fin_eq_of_val_eq hjEq
        rw [hEq]
        exact le_refl _
  | Nat.succ n, f => by
      rcases m164_fin_exists_min n (fun i : Fin (n + 1) => f (castSuccFin i)) with ⟨m0, hm0⟩
      let mCast : Fin (n + 2) := castSuccFin m0
      let mLast : Fin (n + 2) := lastFin (n + 1)
      rcases OrderedField.lt_trichotomy (f mCast) (f mLast) with hLt | hEq | hGt
      · refine ⟨mCast, ?_⟩
        intro j
        rcases lt_or_eq_of_lt_succ j.isLt with hjLt | hjEq
        · have hjCast : j = castSuccFin ⟨j.val, hjLt⟩ := fin_eq_of_val_eq rfl
          rw [hjCast]
          exact hm0 ⟨j.val, hjLt⟩
        · have hjLast : j = mLast := fin_eq_of_val_eq hjEq
          rw [hjLast]
          exact le_of_lt hLt
      · refine ⟨mCast, ?_⟩
        intro j
        rcases lt_or_eq_of_lt_succ j.isLt with hjLt | hjEq
        · have hjCast : j = castSuccFin ⟨j.val, hjLt⟩ := fin_eq_of_val_eq rfl
          rw [hjCast]
          exact hm0 ⟨j.val, hjLt⟩
        · have hjLast : j = mLast := fin_eq_of_val_eq hjEq
          rw [hjLast, ← hEq]
          exact le_refl _
      · refine ⟨mLast, ?_⟩
        intro j
        rcases lt_or_eq_of_lt_succ j.isLt with hjLt | hjEq
        · have hjCast : j = castSuccFin ⟨j.val, hjLt⟩ := fin_eq_of_val_eq rfl
          rw [hjCast]
          exact hyst_le_trans (le_of_lt hGt) (hm0 ⟨j.val, hjLt⟩)
        · have hjLast : j = mLast := fin_eq_of_val_eq hjEq
          rw [hjLast]
          exact le_refl _

/-- Constructive recursive finite maximum over `Fin (N + 1)` via negation of `m164_fin_exists_min`
    (zero `Classical.choice`, zero `DecidableRel`). -/
private theorem m164_fin_exists_max {F : Type u} [OrderedField F]
    (N : Nat) (f : Fin (N + 1) → F) :
    ∃ M : Fin (N + 1), ∀ j : Fin (N + 1), f j ≤ f M := by
  rcases m164_fin_exists_min N (fun j => -(f j)) with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro j
  have hNeg : -(-(f j)) ≤ -(-(f M)) := hyst_neg_le_neg (hM j)
  rw [neg_neg, neg_neg] at hNeg
  exact hNeg

-- ============================================================================
-- PART I: ZERO-CALCULUS SECANT CHORD & UNIVERSAL GROUNDED-NODE MONOTONICITY
-- ============================================================================

/-- **Theorem 1 (`m164_passive_monotone_branch_strict_dissipation_and_secant_chord`)**:
    Every strictly passive, strictly increasing 2-terminal branch (`i_e 0 = 0`,
    `v1 < v2 → i_e v1 < i_e v2`) satisfies:
    1. Universal non-negative Ohmic/diode power dissipation `0 ≤ v * i_e v` (strictly `> 0`
       whenever `v ≠ 0`); and
    2. Constructive zero-calculus secant chord factorization: for any two voltages `v1, v2 : F`,
       there exists a strictly positive secant conductance `g > 0` such that
       `i_e v2 - i_e v1 = g * (v2 - v1)`. -/
theorem m164_passive_monotone_branch_strict_dissipation_and_secant_chord
    {F : Type u} [OrderedField F] {i_e : F → F}
    (hB : m164_IsPassiveMonotoneBranch i_e) :
    (∀ v : F, (0 : F) ≤ v * i_e v) ∧
    (∀ v : F, v ≠ 0 → (0 : F) < v * i_e v) ∧
    (∀ v1 v2 : F, ∃ g : F, (0 : F) < g ∧ i_e v2 - i_e v1 = g * (v2 - v1)) := by
  have hStrictPwr : ∀ v : F, v ≠ 0 → (0 : F) < v * i_e v := by
    intro v hv
    rcases OrderedField.lt_trichotomy v 0 with hNeg | hZero | hPos
    · have hiNeg : i_e v < 0 := by
        have hlt := hB.strict_mono hNeg
        rw [hB.zero_at_zero] at hlt
        exact hlt
      have hp : (0 : F) < (-v) * (-(i_e v)) :=
        OrderedField.mul_pos (neg_pos_of_neg hNeg) (neg_pos_of_neg hiNeg)
      rw [neg_mul_neg] at hp
      exact hp
    · exact False.elim (hv hZero)
    · have hiPos : (0 : F) < i_e v := by
        have hlt := hB.strict_mono hPos
        rw [hB.zero_at_zero] at hlt
        exact hlt
      exact OrderedField.mul_pos hPos hiPos

  have hNonnegPwr : ∀ v : F, (0 : F) ≤ v * i_e v := by
    intro v
    rcases OrderedField.lt_trichotomy v 0 with hNeg | hZero | hPos
    · exact le_of_lt (hStrictPwr v (fun h => OrderedField.lt_irrefl 0 (h ▸ hNeg)))
    · rw [hZero, zero_mul]
      exact le_refl 0
    · exact le_of_lt (hStrictPwr v (ne_of_gt hPos))

  have hSecant : ∀ v1 v2 : F, ∃ g : F, (0 : F) < g ∧ i_e v2 - i_e v1 = g * (v2 - v1) := by
    intro v1 v2
    rcases OrderedField.lt_trichotomy v1 v2 with hLt | hEq | hGt
    · let dv := v2 - v1
      let di := i_e v2 - i_e v1
      have hdv : (0 : F) < dv := sub_pos_of_lt hLt
      have hdi : (0 : F) < di := sub_pos_of_lt (hB.strict_mono hLt)
      refine ⟨di / dv, div_pos hdi hdv, ?_⟩
      exact (div_mul_cancel di (ne_of_gt hdv)).symm
    · refine ⟨1, OrderedField.zero_lt_one, ?_⟩
      rw [hEq, sub_self, sub_self, mul_zero]
    · let dv := v1 - v2
      let di := i_e v1 - i_e v2
      have hdv : (0 : F) < dv := sub_pos_of_lt hGt
      have hdi : (0 : F) < di := sub_pos_of_lt (hB.strict_mono hGt)
      refine ⟨di / dv, div_pos hdi hdv, ?_⟩
      calc
        i_e v2 - i_e v1 = -(i_e v1 - i_e v2) := (neg_sub (i_e v1) (i_e v2)).symm
        _ = -((di / dv) * dv) := by rw [div_mul_cancel di (ne_of_gt hdv)]
        _ = (di / dv) * (-dv) := (mul_neg (di / dv) dv).symm
        _ = (di / dv) * (v2 - v1) := by rw [neg_sub v1 v2]

  exact ⟨hNonnegPwr, hStrictPwr, hSecant⟩

/-- **Theorem 2 (`m164_single_node_nonlinear_divider_grounded_monotonicity`)**:
    In a 2-branch nonlinear voltage divider (`i_SA` from `Vsrc → VA`, `i_A0` from `VA → 0`)
    where both branches are strictly passive and strictly increasing, raw nodal KCL
    `i_A0 VA - i_SA (Vsrc - VA) = 0` at `Vsrc ≤ Vsrc'` forces
    `0 ≤ VA' - VA ≤ Vsrc' - Vsrc` (and strictly `0 < VA' - VA < Vsrc' - Vsrc` when `Vsrc < Vsrc'`). -/
theorem m164_single_node_nonlinear_divider_grounded_monotonicity
    {F : Type u} [OrderedField F] {i_SA i_A0 : F → F}
    (hSA : m164_IsPassiveMonotoneBranch i_SA)
    (hA0 : m164_IsPassiveMonotoneBranch i_A0)
    (Vsrc VA Vsrc' VA' : F)
    (hKCL1 : i_A0 VA - i_SA (Vsrc - VA) = 0)
    (hKCL2 : i_A0 VA' - i_SA (Vsrc' - VA') = 0) :
    (Vsrc ≤ Vsrc' → (0 : F) ≤ VA' - VA ∧ VA' - VA ≤ Vsrc' - Vsrc) ∧
    (Vsrc < Vsrc' → (0 : F) < VA' - VA ∧ VA' - VA < Vsrc' - Vsrc) := by
  rcases (m164_passive_monotone_branch_strict_dissipation_and_secant_chord hSA).2.2
    (Vsrc - VA) (Vsrc' - VA') with ⟨gSA, hgSA, hSecSA⟩
  rcases (m164_passive_monotone_branch_strict_dissipation_and_secant_chord hA0).2.2
    VA VA' with ⟨gA0, hgA0, hSecA0⟩
  let dVs := Vsrc' - Vsrc
  let dVA := VA' - VA
  have hSubArg : (Vsrc' - VA') - (Vsrc - VA) = dVs - dVA := by
    calc
      (Vsrc' - VA') - (Vsrc - VA)
        = (Vsrc' + (-VA')) + (-(Vsrc + (-VA))) := by
            rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
      _ = (Vsrc' + (-VA')) + ((-Vsrc) + VA) := by rw [neg_add, neg_neg]
      _ = (Vsrc' + (-Vsrc)) + ((-VA') + VA) := add_add_add_comm Vsrc' (-VA') (-Vsrc) VA
      _ = (Vsrc' - Vsrc) + (-(VA' - VA)) := by
            rw [← sub_eq_add_neg Vsrc' Vsrc, sub_eq_add_neg VA' VA, neg_add, neg_neg]
      _ = dVs - dVA := (sub_eq_add_neg dVs dVA).symm
  have hEq1 : i_A0 VA = i_SA (Vsrc - VA) := sub_eq_zero_iff.mp hKCL1
  have hEq2 : i_A0 VA' = i_SA (Vsrc' - VA') := sub_eq_zero_iff.mp hKCL2
  have hBal : (gSA + gA0) * dVA = gSA * dVs := by
    have hDiff : i_A0 VA' - i_A0 VA = i_SA (Vsrc' - VA') - i_SA (Vsrc - VA) := by
      rw [hEq1, hEq2]
    rw [hSecA0, hSecSA, hSubArg, mul_sub gSA dVs dVA] at hDiff
    have hFold : gA0 * (VA' - VA) = gA0 * dVA := rfl
    rw [hFold] at hDiff
    calc
      (gSA + gA0) * dVA = gSA * dVA + gA0 * dVA := add_mul gSA gA0 dVA
      _ = gSA * dVA + (gSA * dVs - gSA * dVA) := by rw [hDiff]
      _ = (gSA * dVs - gSA * dVA) + gSA * dVA := add_comm _ _
      _ = gSA * dVs := sub_add_cancel (gSA * dVs) (gSA * dVA)
  have hBalComp : (gSA + gA0) * (dVs - dVA) = gA0 * dVs := by
    calc
      (gSA + gA0) * (dVs - dVA)
        = (gSA + gA0) * dVs - (gSA + gA0) * dVA := mul_sub (gSA + gA0) dVs dVA
      _ = (gSA * dVs + gA0 * dVs) - gSA * dVs := by rw [add_mul, hBal]
      _ = (gA0 * dVs + gSA * dVs) - gSA * dVs := by rw [add_comm (gSA * dVs) (gA0 * dVs)]
      _ = gA0 * dVs := add_sub_cancel (gA0 * dVs) (gSA * dVs)
  have hgSum : (0 : F) < gSA + gA0 := add_pos hgSA hgA0
  constructor
  · intro hLe
    have hdVs : (0 : F) ≤ dVs := hyst_sub_nonneg_iff.mpr hLe
    have hLo : (0 : F) ≤ dVA := by
      apply m164_nonneg_of_mul_nonneg_left hgSum
      rw [hBal]
      exact mul_nonneg (le_of_lt hgSA) hdVs
    have hHi : dVA ≤ dVs := by
      apply hyst_sub_nonneg_iff.mp
      apply m164_nonneg_of_mul_nonneg_left hgSum
      rw [hBalComp]
      exact mul_nonneg (le_of_lt hgA0) hdVs
    exact ⟨hLo, hHi⟩
  · intro hLt
    have hdVs : (0 : F) < dVs := sub_pos_of_lt hLt
    have hLo : (0 : F) < dVA := by
      apply m164_pos_of_mul_pos_left hgSum
      rw [hBal]
      exact OrderedField.mul_pos hgSA hdVs
    have hHi : dVA < dVs := by
      apply lt_of_sub_pos
      apply m164_pos_of_mul_pos_left hgSum
      rw [hBalComp]
      exact OrderedField.mul_pos hgA0 hdVs
    exact ⟨hLo, hHi⟩

/-- Core algebraic 2x2 secant Laplacian elimination for any 5-branch `K4` bridge. -/
private theorem m164_k4_secant_linear_identities
    {F : Type u} [OrderedField F]
    (gSA gA0 gSB gB0 gAB dVs dVA dVB : F)
    (hEqA : ((gSA + gA0) + gAB) * dVA - gAB * dVB = gSA * dVs)
    (hEqB : ((gSB + gB0) + gAB) * dVB - gAB * dVA = gSB * dVs) :
    let D := m164_k4SecantDet gSA gA0 gSB gB0 gAB
    let numA := gSA * (gSB + gB0) + gAB * (gSA + gSB)
    let numB := gSB * (gSA + gA0) + gAB * (gSA + gSB)
    let remA := gA0 * (gSB + gB0) + gAB * (gA0 + gB0)
    let remB := gB0 * (gSA + gA0) + gAB * (gA0 + gB0)
    (D * dVA = numA * dVs) ∧
    (D * (dVs - dVA) = remA * dVs) ∧
    (D * dVB = numB * dVs) ∧
    (D * (dVs - dVB) = remB * dVs) ∧
    (D * (dVA - dVB) = (gSA * gB0 - gSB * gA0) * dVs) := by
  let a := gSA + gA0
  let b := gSB + gB0
  let D := m164_k4SecantDet gSA gA0 gSB gB0 gAB
  have hDetId : (a + gAB) * (b + gAB) - gAB * gAB = D := by
    have hGen : ∀ (u v c : F), (u + c) * (v + c) - c * c = u * v + c * (u + v) := by
      intro u v c
      calc
        (u + c) * (v + c) - c * c
          = ((u * v + u * c) + (c * v + c * c)) - c * c := by
              rw [add_mul u c (v + c), mul_add u v c, mul_add c v c]
        _ = ((u * v + (c * u + c * v)) + c * c) - c * c := by
              rw [mul_comm u c, add_assoc (u * v) (c * u) (c * v + c * c),
                  ← add_assoc (c * u) (c * v) (c * c),
                  ← add_assoc (u * v) (c * u + c * v) (c * c)]
        _ = u * v + (c * u + c * v) := add_sub_cancel _ (c * c)
        _ = u * v + c * (u + v) := by rw [← mul_add c u v]
    exact hGen a b gAB

  have hDetSym : (b + gAB) * (a + gAB) - gAB * gAB = D := by
    rw [mul_comm (b + gAB) (a + gAB)]
    exact hDetId

  have hElim2x2 : ∀ (P Q c rS1 rS2 x y : F),
      P * x - c * y = rS1 →
      Q * y - c * x = rS2 →
      (P * Q - c * c) * x = Q * rS1 + c * rS2 := by
    intro P Q c rS1 rS2 x y h1 h2
    calc
      (P * Q - c * c) * x
        = (P * Q) * x - (c * c) * x := sub_mul (P * Q) (c * c) x
      _ = Q * (P * x) - c * (c * x) := by
            rw [mul_comm P Q, mul_assoc Q P x, mul_assoc c c x]
      _ = Q * ((P * x - c * y) + c * y) - c * (c * x) := by
            rw [sub_add_cancel (P * x) (c * y)]
      _ = (Q * rS1 + Q * (c * y)) - c * (c * x) := by
            rw [h1, mul_add Q rS1 (c * y)]
      _ = Q * rS1 + (c * (Q * y) - c * (c * x)) := by
            have hQc : Q * (c * y) = c * (Q * y) := by
              rw [← mul_assoc Q c y, mul_comm Q c, mul_assoc c Q y]
            rw [hQc, sub_eq_add_neg, add_assoc (Q * rS1) (c * (Q * y)) (-(c * (c * x))),
                ← sub_eq_add_neg (c * (Q * y)) (c * (c * x))]
      _ = Q * rS1 + c * (Q * y - c * x) := by rw [← mul_sub c (Q * y) (c * x)]
      _ = Q * rS1 + c * rS2 := by rw [h2]

  have hD_dVA : D * dVA = (gSA * b + gAB * (gSA + gSB)) * dVs := by
    have hRaw := hElim2x2 (a + gAB) (b + gAB) gAB (gSA * dVs) (gSB * dVs) dVA dVB hEqA hEqB
    rw [hDetId] at hRaw
    calc
      D * dVA = (b + gAB) * (gSA * dVs) + gAB * (gSB * dVs) := hRaw
      _ = (((b + gAB) * gSA) + (gAB * gSB)) * dVs := by
            rw [← mul_assoc (b + gAB) gSA dVs, ← mul_assoc gAB gSB dVs, ← add_mul]
      _ = (gSA * b + gAB * (gSA + gSB)) * dVs := by
            rw [add_mul b gAB gSA, mul_comm b gSA, add_assoc (gSA * b) (gAB * gSA) (gAB * gSB),
                ← mul_add gAB gSA gSB]

  have hD_dVB : D * dVB = (gSB * a + gAB * (gSA + gSB)) * dVs := by
    have hRaw := hElim2x2 (b + gAB) (a + gAB) gAB (gSB * dVs) (gSA * dVs) dVB dVA hEqB hEqA
    rw [hDetSym] at hRaw
    calc
      D * dVB = (a + gAB) * (gSB * dVs) + gAB * (gSA * dVs) := hRaw
      _ = (((a + gAB) * gSB) + (gAB * gSA)) * dVs := by
            rw [← mul_assoc (a + gAB) gSB dVs, ← mul_assoc gAB gSA dVs, ← add_mul]
      _ = (gSB * a + gAB * (gSA + gSB)) * dVs := by
            rw [add_mul a gAB gSB, mul_comm a gSB, add_assoc (gSB * a) (gAB * gSB) (gAB * gSA),
                add_comm (gAB * gSB) (gAB * gSA), ← mul_add gAB gSA gSB]

  have hSplitA : D - (gSA * b + gAB * (gSA + gSB)) = gA0 * b + gAB * (gA0 + gB0) := by
    have hSum : (gSA * b + gAB * (gSA + gSB)) + (gA0 * b + gAB * (gA0 + gB0)) = D := by
      unfold D m164_k4SecantDet b
      calc
        (gSA * (gSB + gB0) + gAB * (gSA + gSB)) + (gA0 * (gSB + gB0) + gAB * (gA0 + gB0))
          = (gSA * (gSB + gB0) + gA0 * (gSB + gB0)) +
            (gAB * (gSA + gSB) + gAB * (gA0 + gB0)) := add_add_add_comm _ _ _ _
        _ = (gSA + gA0) * (gSB + gB0) + gAB * ((gSA + gSB) + (gA0 + gB0)) := by
              rw [← add_mul gSA gA0 (gSB + gB0), ← mul_add gAB (gSA + gSB) (gA0 + gB0)]
        _ = (gSA + gA0) * (gSB + gB0) + gAB * ((gSA + gA0) + (gSB + gB0)) := by
              rw [add_add_add_comm gSA gSB gA0 gB0]
    rw [← hSum, add_comm (gSA * b + gAB * (gSA + gSB)) _, add_sub_cancel]

  have hSplitB : D - (gSB * a + gAB * (gSA + gSB)) = gB0 * a + gAB * (gA0 + gB0) := by
    have hSum : (gSB * a + gAB * (gSA + gSB)) + (gB0 * a + gAB * (gA0 + gB0)) = D := by
      unfold D m164_k4SecantDet a
      calc
        (gSB * (gSA + gA0) + gAB * (gSA + gSB)) + (gB0 * (gSA + gA0) + gAB * (gA0 + gB0))
          = (gSB * (gSA + gA0) + gB0 * (gSA + gA0)) +
            (gAB * (gSA + gSB) + gAB * (gA0 + gB0)) := add_add_add_comm _ _ _ _
        _ = (gSB + gB0) * (gSA + gA0) + gAB * ((gSA + gSB) + (gA0 + gB0)) := by
              rw [← add_mul gSB gB0 (gSA + gA0), ← mul_add gAB (gSA + gSB) (gA0 + gB0)]
        _ = (gSA + gA0) * (gSB + gB0) + gAB * ((gSA + gA0) + (gSB + gB0)) := by
              rw [mul_comm (gSB + gB0) (gSA + gA0), add_add_add_comm gSA gSB gA0 gB0]
    rw [← hSum, add_comm (gSB * a + gAB * (gSA + gSB)) _, add_sub_cancel]

  have hRemA : D * (dVs - dVA) = (gA0 * b + gAB * (gA0 + gB0)) * dVs := by
    calc
      D * (dVs - dVA) = D * dVs - D * dVA := mul_sub D dVs dVA
      _ = D * dVs - (gSA * b + gAB * (gSA + gSB)) * dVs := by rw [hD_dVA]
      _ = (D - (gSA * b + gAB * (gSA + gSB))) * dVs := (sub_mul D _ dVs).symm
      _ = (gA0 * b + gAB * (gA0 + gB0)) * dVs := by rw [hSplitA]

  have hRemB : D * (dVs - dVB) = (gB0 * a + gAB * (gA0 + gB0)) * dVs := by
    calc
      D * (dVs - dVB) = D * dVs - D * dVB := mul_sub D dVs dVB
      _ = D * dVs - (gSB * a + gAB * (gSA + gSB)) * dVs := by rw [hD_dVB]
      _ = (D - (gSB * a + gAB * (gSA + gSB))) * dVs := (sub_mul D _ dVs).symm
      _ = (gB0 * a + gAB * (gA0 + gB0)) * dVs := by rw [hSplitB]

  have hDiffAB : D * (dVA - dVB) = (gSA * gB0 - gSB * gA0) * dVs := by
    have hNumDiff : (gSA * b + gAB * (gSA + gSB)) - (gSB * a + gAB * (gSA + gSB)) =
        gSA * gB0 - gSB * gA0 := by
      have hCancelAB : ∀ (X Y Z : F), (X + Z) - (Y + Z) = X - Y := by
        intro X Y Z
        calc
          (X + Z) - (Y + Z) = (X - Y) + (Z - Z) := (sub_add_sub_comm X Y Z Z).symm
          _ = (X - Y) + 0 := by rw [sub_self Z]
          _ = X - Y := add_zero (X - Y)
      rw [hCancelAB]
      unfold a b
      rw [mul_add gSA gSB gB0, mul_add gSB gSA gA0, mul_comm gSB gSA]
      calc
        (gSA * gSB + gSA * gB0) - (gSA * gSB + gSB * gA0)
          = (gSA * gSB - gSA * gSB) + (gSA * gB0 - gSB * gA0) :=
              (sub_add_sub_comm _ _ _ _).symm
        _ = 0 + (gSA * gB0 - gSB * gA0) := by rw [sub_self]
        _ = gSA * gB0 - gSB * gA0 := zero_add _
    calc
      D * (dVA - dVB) = D * dVA - D * dVB := mul_sub D dVA dVB
      _ = (gSA * b + gAB * (gSA + gSB)) * dVs - (gSB * a + gAB * (gSA + gSB)) * dVs := by
            rw [hD_dVA, hD_dVB]
      _ = ((gSA * b + gAB * (gSA + gSB)) - (gSB * a + gAB * (gSA + gSB))) * dVs :=
            (sub_mul _ _ dVs).symm
      _ = (gSA * gB0 - gSB * gA0) * dVs := by rw [hNumDiff]

  exact ⟨hD_dVA, hRemA, hD_dVB, hRemB, hDiffAB⟩

/-- **Theorem 3 (`m164_k4_nonlinear_bridge_universal_grounded_node_monotonicity`)**:
    On *any* 5-branch passive strictly increasing `K4` Wheatstone bridge (`i_SA, i_A0, i_SB, i_B0, i_AB`)
    satisfying raw nodal KCL at internal nodes `A` and `B` for two supply rails `Vsrc` and `Vsrc'`:
    - `Vsrc ≤ Vsrc' → 0 ≤ VA' - VA ≤ Vsrc' - Vsrc ∧ 0 ≤ VB' - VB ≤ Vsrc' - Vsrc`
    - `Vsrc < Vsrc' → 0 < VA' - VA < Vsrc' - Vsrc ∧ 0 < VB' - VB < Vsrc' - Vsrc`. -/
theorem m164_k4_nonlinear_bridge_universal_grounded_node_monotonicity
    {F : Type u} [OrderedField F] {i_SA i_A0 i_SB i_B0 i_AB : F → F}
    (hSA : m164_IsPassiveMonotoneBranch i_SA)
    (hA0 : m164_IsPassiveMonotoneBranch i_A0)
    (hSB : m164_IsPassiveMonotoneBranch i_SB)
    (hB0 : m164_IsPassiveMonotoneBranch i_B0)
    (hAB : m164_IsPassiveMonotoneBranch i_AB)
    (Vsrc VA VB Vsrc' VA' VB' : F)
    (hKCLA1 : (i_A0 VA + i_AB (VA - VB)) - i_SA (Vsrc - VA) = 0)
    (hKCLB1 : (i_B0 VB - i_AB (VA - VB)) - i_SB (Vsrc - VB) = 0)
    (hKCLA2 : (i_A0 VA' + i_AB (VA' - VB')) - i_SA (Vsrc' - VA') = 0)
    (hKCLB2 : (i_B0 VB' - i_AB (VA' - VB')) - i_SB (Vsrc' - VB') = 0) :
    (Vsrc ≤ Vsrc' →
      ((0 : F) ≤ VA' - VA ∧ VA' - VA ≤ Vsrc' - Vsrc) ∧
      ((0 : F) ≤ VB' - VB ∧ VB' - VB ≤ Vsrc' - Vsrc)) ∧
    (Vsrc < Vsrc' →
      ((0 : F) < VA' - VA ∧ VA' - VA < Vsrc' - Vsrc) ∧
      ((0 : F) < VB' - VB ∧ VB' - VB < Vsrc' - Vsrc)) := by
  rcases (m164_passive_monotone_branch_strict_dissipation_and_secant_chord hSA).2.2
    (Vsrc - VA) (Vsrc' - VA') with ⟨gSA, hgSA, hSecSA⟩
  rcases (m164_passive_monotone_branch_strict_dissipation_and_secant_chord hA0).2.2
    VA VA' with ⟨gA0, hgA0, hSecA0⟩
  rcases (m164_passive_monotone_branch_strict_dissipation_and_secant_chord hSB).2.2
    (Vsrc - VB) (Vsrc' - VB') with ⟨gSB, hgSB, hSecSB⟩
  rcases (m164_passive_monotone_branch_strict_dissipation_and_secant_chord hB0).2.2
    VB VB' with ⟨gB0, hgB0, hSecB0⟩
  rcases (m164_passive_monotone_branch_strict_dissipation_and_secant_chord hAB).2.2
    (VA - VB) (VA' - VB') with ⟨gAB, hgAB, hSecAB⟩

  let dVs := Vsrc' - Vsrc
  let dVA := VA' - VA
  let dVB := VB' - VB

  have hDiffPair : ∀ (x' y' x y : F), (x' - y') - (x - y) = (x' - x) - (y' - y) := by
    intro x' y' x y
    calc
      (x' - y') - (x - y)
        = (x' + (-y')) + (-(x + (-y))) := by rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
      _ = (x' + (-y')) + ((-x) + y) := by rw [neg_add, neg_neg]
      _ = (x' + (-x)) + ((-y') + y) := add_add_add_comm x' (-y') (-x) y
      _ = (x' - x) + (-(y' - y)) := by
            rw [← sub_eq_add_neg x' x, sub_eq_add_neg y' y, neg_add, neg_neg]
      _ = (x' - x) - (y' - y) := (sub_eq_add_neg (x' - x) (y' - y)).symm

  have hEqA : ((gSA + gA0) + gAB) * dVA - gAB * dVB = gSA * dVs := by
    have h1 : i_A0 VA + i_AB (VA - VB) = i_SA (Vsrc - VA) := sub_eq_zero_iff.mp hKCLA1
    have h2 : i_A0 VA' + i_AB (VA' - VB') = i_SA (Vsrc' - VA') := sub_eq_zero_iff.mp hKCLA2
    have hSub : (i_A0 VA' - i_A0 VA) + (i_AB (VA' - VB') - i_AB (VA - VB)) =
        i_SA (Vsrc' - VA') - i_SA (Vsrc - VA) := by
      rw [sub_add_sub_comm, h1, h2]
    rw [hSecA0, hSecAB, hSecSA, hDiffPair VA' VB' VA VB, hDiffPair Vsrc' VA' Vsrc VA] at hSub
    rw [mul_sub gAB dVA dVB, mul_sub gSA dVs dVA] at hSub
    have hFoldA : gA0 * (VA' - VA) = gA0 * dVA := rfl
    rw [hFoldA] at hSub
    calc
      ((gSA + gA0) + gAB) * dVA - gAB * dVB
        = (gSA * dVA + gA0 * dVA) + (gAB * dVA - gAB * dVB) := by
            rw [add_mul (gSA + gA0) gAB dVA, add_mul gSA gA0 dVA,
                sub_eq_add_neg, add_assoc (gSA * dVA + gA0 * dVA) (gAB * dVA) (-(gAB * dVB)),
                ← sub_eq_add_neg (gAB * dVA) (gAB * dVB)]
      _ = gSA * dVA + (gA0 * dVA + (gAB * dVA - gAB * dVB)) := add_assoc _ _ _
      _ = gSA * dVA + (gSA * dVs - gSA * dVA) := by rw [hSub]
      _ = (gSA * dVs - gSA * dVA) + gSA * dVA := add_comm _ _
      _ = gSA * dVs := sub_add_cancel _ _

  have hEqB : ((gSB + gB0) + gAB) * dVB - gAB * dVA = gSB * dVs := by
    have h1 : i_B0 VB - i_AB (VA - VB) = i_SB (Vsrc - VB) := sub_eq_zero_iff.mp hKCLB1
    have h2 : i_B0 VB' - i_AB (VA' - VB') = i_SB (Vsrc' - VB') := sub_eq_zero_iff.mp hKCLB2
    have hSub : (i_B0 VB' - i_B0 VB) - (i_AB (VA' - VB') - i_AB (VA - VB)) =
        i_SB (Vsrc' - VB') - i_SB (Vsrc - VB) := by
      calc
        (i_B0 VB' - i_B0 VB) - (i_AB (VA' - VB') - i_AB (VA - VB))
          = (i_B0 VB' - i_AB (VA' - VB')) - (i_B0 VB - i_AB (VA - VB)) :=
              (hDiffPair _ _ _ _).symm
        _ = i_SB (Vsrc' - VB') - i_SB (Vsrc - VB) := by rw [h1, h2]
    rw [hSecB0, hSecAB, hSecSB, hDiffPair VA' VB' VA VB, hDiffPair Vsrc' VB' Vsrc VB] at hSub
    have hFoldB : gB0 * (VB' - VB) = gB0 * dVB := rfl
    rw [hFoldB] at hSub
    have hFlipAB : gB0 * dVB - gAB * (dVA - dVB) = (gB0 * dVB + gAB * dVB) - gAB * dVA := by
      rw [← neg_sub dVB dVA, mul_neg gAB (dVB - dVA), sub_eq_add_neg (gB0 * dVB) _, neg_neg,
          mul_sub gAB dVB dVA, sub_eq_add_neg (gAB * dVB) (gAB * dVA),
          ← add_assoc (gB0 * dVB) (gAB * dVB) (-(gAB * dVA)), ← sub_eq_add_neg]
    rw [hFlipAB, mul_sub gSB dVs dVB] at hSub
    calc
      ((gSB + gB0) + gAB) * dVB - gAB * dVA
        = gSB * dVB + ((gB0 * dVB + gAB * dVB) - gAB * dVA) := by
            rw [add_mul (gSB + gB0) gAB dVB, add_mul gSB gB0 dVB,
                add_assoc (gSB * dVB) (gB0 * dVB) (gAB * dVB),
                sub_eq_add_neg, add_assoc (gSB * dVB) _ (-(gAB * dVA)), ← sub_eq_add_neg]
      _ = gSB * dVB + (gSB * dVs - gSB * dVB) := by rw [hSub]
      _ = (gSB * dVs - gSB * dVB) + gSB * dVB := add_comm _ _
      _ = gSB * dVs := sub_add_cancel _ _

  have hIds := m164_k4_secant_linear_identities gSA gA0 gSB gB0 gAB dVs dVA dVB hEqA hEqB
  have hDetPos : (0 : F) < m164_k4SecantDet gSA gA0 gSB gB0 gAB :=
    add_pos (OrderedField.mul_pos (add_pos hgSA hgA0) (add_pos hgSB hgB0))
      (OrderedField.mul_pos hgAB (add_pos (add_pos hgSA hgA0) (add_pos hgSB hgB0)))
  have hNumAPos : (0 : F) < gSA * (gSB + gB0) + gAB * (gSA + gSB) :=
    add_pos (OrderedField.mul_pos hgSA (add_pos hgSB hgB0))
      (OrderedField.mul_pos hgAB (add_pos hgSA hgSB))
  have hRemAPos : (0 : F) < gA0 * (gSB + gB0) + gAB * (gA0 + gB0) :=
    add_pos (OrderedField.mul_pos hgA0 (add_pos hgSB hgB0))
      (OrderedField.mul_pos hgAB (add_pos hgA0 hgB0))
  have hNumBPos : (0 : F) < gSB * (gSA + gA0) + gAB * (gSA + gSB) :=
    add_pos (OrderedField.mul_pos hgSB (add_pos hgSA hgA0))
      (OrderedField.mul_pos hgAB (add_pos hgSA hgSB))
  have hRemBPos : (0 : F) < gB0 * (gSA + gA0) + gAB * (gA0 + gB0) :=
    add_pos (OrderedField.mul_pos hgB0 (add_pos hgSA hgA0))
      (OrderedField.mul_pos hgAB (add_pos hgA0 hgB0))

  constructor
  · intro hLe
    have hdVs : (0 : F) ≤ dVs := hyst_sub_nonneg_iff.mpr hLe
    have hVALo : (0 : F) ≤ dVA := by
      apply m164_nonneg_of_mul_nonneg_left hDetPos
      rw [hIds.1]
      exact mul_nonneg (le_of_lt hNumAPos) hdVs
    have hVAHi : dVA ≤ dVs := by
      apply hyst_sub_nonneg_iff.mp
      apply m164_nonneg_of_mul_nonneg_left hDetPos
      rw [hIds.2.1]
      exact mul_nonneg (le_of_lt hRemAPos) hdVs
    have hVBLo : (0 : F) ≤ dVB := by
      apply m164_nonneg_of_mul_nonneg_left hDetPos
      rw [hIds.2.2.1]
      exact mul_nonneg (le_of_lt hNumBPos) hdVs
    have hVBHi : dVB ≤ dVs := by
      apply hyst_sub_nonneg_iff.mp
      apply m164_nonneg_of_mul_nonneg_left hDetPos
      rw [hIds.2.2.2.1]
      exact mul_nonneg (le_of_lt hRemBPos) hdVs
    exact ⟨⟨hVALo, hVAHi⟩, ⟨hVBLo, hVBHi⟩⟩
  · intro hLt
    have hdVs : (0 : F) < dVs := sub_pos_of_lt hLt
    have hVALo : (0 : F) < dVA := by
      apply m164_pos_of_mul_pos_left hDetPos
      rw [hIds.1]
      exact OrderedField.mul_pos hNumAPos hdVs
    have hVAHi : dVA < dVs := by
      apply lt_of_sub_pos
      apply m164_pos_of_mul_pos_left hDetPos
      rw [hIds.2.1]
      exact OrderedField.mul_pos hRemAPos hdVs
    have hVBLo : (0 : F) < dVB := by
      apply m164_pos_of_mul_pos_left hDetPos
      rw [hIds.2.2.1]
      exact OrderedField.mul_pos hNumBPos hdVs
    have hVBHi : dVB < dVs := by
      apply lt_of_sub_pos
      apply m164_pos_of_mul_pos_left hDetPos
      rw [hIds.2.2.2.1]
      exact OrderedField.mul_pos hRemBPos hdVs
    exact ⟨⟨hVALo, hVAHi⟩, ⟨hVBLo, hVBHi⟩⟩

/-- **Theorem 4 (`m164_general_mesh_secant_harmonic_maximum_principle`)**:
    General `(N + 1)`-internal-node Zero-Calculus Secant Harmonic Maximum Principle over
    `OrderedField F` (zero `Classical.choice`, zero `DecidableRel`). -/
theorem m164_general_mesh_secant_harmonic_maximum_principle
    {F : Type u} [OrderedField F] (N : Nat)
    (g_gnd g_src : Fin (N + 1) → F)
    (G_int : Fin (N + 1) → Fin (N + 1) → F)
    (dV : Fin (N + 1) → F) (dVsrc : F)
    (hgGnd : ∀ i, (0 : F) ≤ g_gnd i)
    (hgSrc : ∀ i, (0 : F) ≤ g_src i)
    (hgAnchor : ∀ i, (0 : F) < g_gnd i + g_src i)
    (hGint : ∀ i j, (0 : F) ≤ G_int i j)
    (hdVsrc : (0 : F) ≤ dVsrc)
    (hSecKCL : ∀ i,
      (g_gnd i * dV i + g_src i * (dV i - dVsrc)) +
        finSum (N + 1) (fun j => G_int i j * (dV i - dV j)) = 0) :
    ∀ i : Fin (N + 1), (0 : F) ≤ dV i ∧ dV i ≤ dVsrc := by
  rcases m164_fin_exists_min N dV with ⟨m, hm⟩
  rcases m164_fin_exists_max N dV with ⟨M, hM⟩

  have hMinNonneg : (0 : F) ≤ dV m := by
    rcases OrderedField.lt_trichotomy (dV m) 0 with hNeg | hZero | hPos
    · have hSumNonpos : finSum (N + 1) (fun j => G_int m j * (dV m - dV j)) ≤ 0 := by
        have hNegSumNonneg :
            (0 : F) ≤ finSum (N + 1) (fun j => -(G_int m j * (dV m - dV j))) := by
          apply finSum_nonneg (N + 1)
          intro j
          have hTerm : -(G_int m j * (dV m - dV j)) = G_int m j * (dV j - dV m) := by
            rw [← mul_neg, neg_sub]
          rw [hTerm]
          exact mul_nonneg (hGint m j) (hyst_sub_nonneg_iff.mpr (hm j))
        have hFnNeg := finSum_neg (N + 1) (fun j => G_int m j * (dV m - dV j))
        rw [hFnNeg] at hNegSumNonneg
        exact nonpos_of_neg_nonneg hNegSumNonneg
      have hAnchNeg : g_gnd m * dV m + g_src m * (dV m - dVsrc) < 0 := by
        have hId : g_gnd m * dV m + g_src m * (dV m - dVsrc) =
            (g_gnd m + g_src m) * dV m + (-(g_src m * dVsrc)) := by
          rw [mul_sub, add_mul, sub_eq_add_neg, add_assoc]
        rw [hId]
        have h1 : (g_gnd m + g_src m) * dV m < 0 :=
          m164_mul_neg_of_pos_of_neg (hgAnchor m) hNeg
        have h2 : -(g_src m * dVsrc) ≤ 0 := by
          apply nonpos_of_neg_nonneg
          rw [neg_neg]
          exact mul_nonneg (hgSrc m) hdVsrc
        exact m164_add_neg_of_neg_of_nonpos h1 h2
      have hTotNeg :
          (g_gnd m * dV m + g_src m * (dV m - dVsrc)) +
            finSum (N + 1) (fun j => G_int m j * (dV m - dV j)) < 0 :=
        m164_add_neg_of_neg_of_nonpos hAnchNeg hSumNonpos
      rw [hSecKCL m] at hTotNeg
      exact False.elim (OrderedField.lt_irrefl 0 hTotNeg)
    · rw [hZero]
      exact le_refl 0
    · exact le_of_lt hPos

  have hMaxLe : dV M ≤ dVsrc := by
    rcases OrderedField.lt_trichotomy dVsrc (dV M) with hGt | hEq | hLt
    · have hSumNonneg : (0 : F) ≤ finSum (N + 1) (fun j => G_int M j * (dV M - dV j)) := by
        apply finSum_nonneg (N + 1)
        intro j
        exact mul_nonneg (hGint M j) (hyst_sub_nonneg_iff.mpr (hM j))
      have hAnchPos : (0 : F) < g_gnd M * dV M + g_src M * (dV M - dVsrc) := by
        have hId2 : g_gnd M * dV M + g_src M * (dV M - dVsrc) =
            (g_gnd M + g_src M) * (dV M - dVsrc) + g_gnd M * dVsrc := by
          calc
            g_gnd M * dV M + g_src M * (dV M - dVsrc)
              = (g_gnd M * (dV M - dVsrc) + g_gnd M * dVsrc) + g_src M * (dV M - dVsrc) := by
                  rw [← mul_add (g_gnd M) (dV M - dVsrc) dVsrc, sub_add_cancel]
            _ = (g_gnd M * (dV M - dVsrc) + g_src M * (dV M - dVsrc)) + g_gnd M * dVsrc := by
                  rw [add_assoc, add_comm (g_gnd M * dVsrc) (g_src M * (dV M - dVsrc)),
                      ← add_assoc]
            _ = (g_gnd M + g_src M) * (dV M - dVsrc) + g_gnd M * dVsrc := by
                  rw [← add_mul]
        rw [hId2]
        exact add_pos_of_pos_of_nonneg
          (OrderedField.mul_pos (hgAnchor M) (sub_pos_of_lt hGt))
          (mul_nonneg (hgGnd M) hdVsrc)
      have hTotPos :
          (0 : F) < (g_gnd M * dV M + g_src M * (dV M - dVsrc)) +
            finSum (N + 1) (fun j => G_int M j * (dV M - dV j)) :=
        add_pos_of_pos_of_nonneg hAnchPos hSumNonneg
      rw [hSecKCL M] at hTotPos
      exact False.elim (OrderedField.lt_irrefl 0 hTotPos)
    · rw [← hEq]
      exact le_refl dVsrc
    · exact le_of_lt hLt

  intro i
  exact ⟨hyst_le_trans hMinNonneg (hm i), hyst_le_trans (hM i) hMaxLe⟩

-- ============================================================================
-- PART II: SERIES-PARALLEL UNIVERSAL INTERNAL BRANCH-FLOW MONOTONICITY
-- ============================================================================

/-- **Theorem 5 (`m164_sp_eff_secant_conductance_pos_and_port_laws`)**:
    Every Series-Parallel network `N : m164_SPNet F` with positive leaf secant conductances
    (`m164_spAllPos N`) has strictly positive effective port secant conductance
    `0 < m164_spEffG N`, and its series combination `ser N1 N2` satisfies exact KVL/KCL
    voltage-current division. -/
theorem m164_sp_eff_secant_conductance_pos_and_port_laws
    {F : Type u} [OrderedField F] :
    (∀ (N : m164_SPNet F), m164_spAllPos N → (0 : F) < m164_spEffG N) ∧
    (∀ (N1 N2 : m164_SPNet F) (dV : F),
      m164_spAllPos N1 → m164_spAllPos N2 →
      let G1 := m164_spEffG N1
      let G2 := m164_spEffG N2
      let dV1 := (G2 * dV) / (G1 + G2)
      let dV2 := (G1 * dV) / (G1 + G2)
      (dV1 + dV2 = dV) ∧
      (m164_spEffG (m164_SPNet.ser N1 N2) * dV = G1 * dV1) ∧
      (m164_spEffG (m164_SPNet.ser N1 N2) * dV = G2 * dV2)) := by
  have hEffPos : ∀ (N : m164_SPNet F), m164_spAllPos N → (0 : F) < m164_spEffG N := by
    intro N
    induction N with
    | leaf g =>
        intro hg
        exact hg
    | par N1 N2 ih1 ih2 =>
        intro hPos
        exact add_pos (ih1 hPos.1) (ih2 hPos.2)
    | ser N1 N2 ih1 ih2 =>
        intro hPos
        have h1 : (0 : F) < m164_spEffG N1 := ih1 hPos.1
        have h2 : (0 : F) < m164_spEffG N2 := ih2 hPos.2
        exact div_pos (OrderedField.mul_pos h1 h2) (add_pos h1 h2)

  refine ⟨hEffPos, ?_⟩
  intro N1 N2 dV hP1 hP2
  let G1 := m164_spEffG N1
  let G2 := m164_spEffG N2
  have hSumPos : (0 : F) < G1 + G2 := add_pos (hEffPos N1 hP1) (hEffPos N2 hP2)
  have hSumNe : G1 + G2 ≠ 0 := ne_of_gt hSumPos
  have hKVL : (G2 * dV) / (G1 + G2) + (G1 * dV) / (G1 + G2) = dV := by
    rw [m164_div_add_div_same, ← add_mul G2 G1 dV, add_comm G2 G1,
        mul_comm (G1 + G2) dV, mul_div_cancel_right dV hSumNe]
  have hKCL1 : ((G1 * G2) / (G1 + G2)) * dV = G1 * ((G2 * dV) / (G1 + G2)) := by
    rw [div_eq_mul_inv (G1 * G2) (G1 + G2), div_eq_mul_inv (G2 * dV) (G1 + G2)]
    calc
      ((G1 * G2) * inv (G1 + G2)) * dV
        = (G1 * G2) * (inv (G1 + G2) * dV) := mul_assoc _ _ _
      _ = (G1 * G2) * (dV * inv (G1 + G2)) := by rw [mul_comm (inv (G1 + G2)) dV]
      _ = G1 * (G2 * (dV * inv (G1 + G2))) := mul_assoc G1 G2 _
      _ = G1 * ((G2 * dV) * inv (G1 + G2)) := by rw [mul_assoc G2 dV (inv (G1 + G2))]
  have hKCL2 : ((G1 * G2) / (G1 + G2)) * dV = G2 * ((G1 * dV) / (G1 + G2)) := by
    rw [mul_comm G1 G2]
    rw [div_eq_mul_inv (G2 * G1) (G1 + G2), div_eq_mul_inv (G1 * dV) (G1 + G2)]
    calc
      ((G2 * G1) * inv (G1 + G2)) * dV
        = (G2 * G1) * (inv (G1 + G2) * dV) := mul_assoc _ _ _
      _ = (G2 * G1) * (dV * inv (G1 + G2)) := by rw [mul_comm (inv (G1 + G2)) dV]
      _ = G2 * (G1 * (dV * inv (G1 + G2))) := mul_assoc G2 G1 _
      _ = G2 * ((G1 * dV) * inv (G1 + G2)) := by rw [mul_assoc G1 dV (inv (G1 + G2))]
  exact ⟨hKVL, hKCL1, hKCL2⟩

/-- **Theorem 6 (`m164_sp_universal_internal_branch_monotonicity`)**:
    In *every* `K4`-minor-free Series-Parallel network `N : m164_SPNet F` with positive leaf
    secant conductances (`m164_spAllPos N`), increasing the terminal drive (`0 < dV`) forces
    **every internal subnetwork and every internal leaf branch** to experience strictly positive
    voltage increment `0 < dv_e` and strictly positive current increment `0 < di_e`. -/
theorem m164_sp_universal_internal_branch_monotonicity
    {F : Type u} [OrderedField F] (N : m164_SPNet F)
    (hPos : m164_spAllPos N) :
    ∀ {dV : F}, (0 : F) < dV → m164_spAllBranchesPosFlow N dV := by
  induction N with
  | leaf g =>
      intro dV hdV
      exact ⟨hdV, OrderedField.mul_pos hPos hdV⟩
  | par N1 N2 ih1 ih2 =>
      intro dV hdV
      have hG1 : (0 : F) < m164_spEffG N1 :=
        (m164_sp_eff_secant_conductance_pos_and_port_laws).1 N1 hPos.1
      have hG2 : (0 : F) < m164_spEffG N2 :=
        (m164_sp_eff_secant_conductance_pos_and_port_laws).1 N2 hPos.2
      exact ⟨⟨hdV, OrderedField.mul_pos (add_pos hG1 hG2) hdV⟩,
        ih1 hPos.1 hdV, ih2 hPos.2 hdV⟩
  | ser N1 N2 ih1 ih2 =>
      intro dV hdV
      have hG1 : (0 : F) < m164_spEffG N1 :=
        (m164_sp_eff_secant_conductance_pos_and_port_laws).1 N1 hPos.1
      have hG2 : (0 : F) < m164_spEffG N2 :=
        (m164_sp_eff_secant_conductance_pos_and_port_laws).1 N2 hPos.2
      have hLaws := (m164_sp_eff_secant_conductance_pos_and_port_laws).2 N1 N2 dV hPos.1 hPos.2
      have hdV1 : (0 : F) < (m164_spEffG N2 * dV) / (m164_spEffG N1 + m164_spEffG N2) :=
        div_pos (OrderedField.mul_pos hG2 hdV) (add_pos hG1 hG2)
      have hdV2 : (0 : F) < (m164_spEffG N1 * dV) / (m164_spEffG N1 + m164_spEffG N2) :=
        div_pos (OrderedField.mul_pos hG1 hdV) (add_pos hG1 hG2)
      exact ⟨⟨hdV1, hdV2, hLaws.1⟩, ih1 hPos.1 hdV1, ih2 hPos.2 hdV2⟩

/-- **Theorem 7 (`m164_sp_forbids_backwards_walk_and_polarity_reversal`)**:
    `K4`-Minor-Free Impossibility Theorem: across *every* Series-Parallel network built from
    strictly passive monotone branches (`m164_spAllPos N`), whenever supply drive increases
    (`Vsrc1 < Vsrc2`), no internal branch anywhere in the tree can walk backwards or reverse
    DC polarity. -/
theorem m164_sp_forbids_backwards_walk_and_polarity_reversal
    {F : Type u} [OrderedField F] (N : m164_SPNet F)
    (hPos : m164_spAllPos N) {Vsrc1 Vsrc2 : F} (hSupply : Vsrc1 < Vsrc2) :
    m164_spNoBackwardsOrReversal N (Vsrc2 - Vsrc1) := by
  have hSuff : ∀ (M : m164_SPNet F) {dV : F},
      m164_spAllBranchesPosFlow M dV → m164_spNoBackwardsOrReversal M dV := by
    intro M
    induction M with
    | leaf g =>
        intro dV hFlow
        have hdVPos : (0 : F) < dV := hFlow.1
        have hdiPos : (0 : F) < g * dV := hFlow.2
        refine ⟨?_, ?_, ?_⟩
        · intro hLe
          rcases (le_iff_lt_or_eq dV 0).mp hLe with hLt | hEq
          · exact OrderedField.lt_irrefl 0 (OrderedField.lt_trans hdVPos hLt)
          · rw [hEq] at hdVPos
            exact OrderedField.lt_irrefl 0 hdVPos
        · intro hLeI
          rcases (le_iff_lt_or_eq (g * dV) 0).mp hLeI with hLt | hEq
          · exact OrderedField.lt_irrefl 0 (OrderedField.lt_trans hdiPos hLt)
          · rw [hEq] at hdiPos
            exact OrderedField.lt_irrefl 0 hdiPos
        · intro v1 v2 hv1 hDiff
          have hLt12 : v1 < v2 := by
            apply lt_of_sub_pos
            rw [hDiff]
            exact hdVPos
          exact ⟨OrderedField.lt_trans hv1 hLt12, hLt12⟩
    | par M1 M2 ih1 ih2 =>
        intro dV hFlow
        exact ⟨ih1 hFlow.2.1, ih2 hFlow.2.2⟩
    | ser M1 M2 ih1 ih2 =>
        intro dV hFlow
        exact ⟨ih1 hFlow.2.1, ih2 hFlow.2.2⟩
  exact hSuff N (m164_sp_universal_internal_branch_monotonicity N hPos (sub_pos_of_lt hSupply))

-- ============================================================================
-- PART III: K4 WHEATSTONE BREAKOUT, BACKWARDS WALK & N-SHAPED DOUBLE REVERSAL
-- ============================================================================

/-- **Theorem 8 (`m164_k4_secant_bridge_differential_backwards_walk_iff`)**:
    Exact Secant Bridge Differential Formula & Necessary-and-Sufficient Backwards-Walk Criterion:
    `dVA - dVB = ((gSA * gB0 - gSB * gA0) * dVs) / D` and
    `dVA - dVB < 0 ↔ gSA * gB0 < gSB * gA0`. -/
theorem m164_k4_secant_bridge_differential_backwards_walk_iff
    {F : Type u} [OrderedField F]
    (gSA gA0 gSB gB0 gAB dVs dVA dVB : F)
    (hgSA : (0 : F) < gSA) (hgA0 : (0 : F) < gA0)
    (hgSB : (0 : F) < gSB) (hgB0 : (0 : F) < gB0) (hgAB : (0 : F) < gAB)
    (hdVs : (0 : F) < dVs)
    (hEqA : ((gSA + gA0) + gAB) * dVA - gAB * dVB = gSA * dVs)
    (hEqB : ((gSB + gB0) + gAB) * dVB - gAB * dVA = gSB * dVs) :
    let D := m164_k4SecantDet gSA gA0 gSB gB0 gAB
    (0 < D) ∧
    (dVA - dVB = ((gSA * gB0 - gSB * gA0) * dVs) / D) ∧
    (dVA - dVB < 0 ↔ gSA * gB0 < gSB * gA0) := by
  let D := m164_k4SecantDet gSA gA0 gSB gB0 gAB
  have hDetPos : (0 : F) < D :=
    add_pos (OrderedField.mul_pos (add_pos hgSA hgA0) (add_pos hgSB hgB0))
      (OrderedField.mul_pos hgAB (add_pos (add_pos hgSA hgA0) (add_pos hgSB hgB0)))
  have hIds := m164_k4_secant_linear_identities gSA gA0 gSB gB0 gAB dVs dVA dVB hEqA hEqB
  have hFormula : dVA - dVB = ((gSA * gB0 - gSB * gA0) * dVs) / D :=
    (m164_div_eq_of_mul_eq (ne_of_gt hDetPos) hIds.2.2.2.2).symm
  have hIff : dVA - dVB < 0 ↔ gSA * gB0 < gSB * gA0 := by
    constructor
    · intro hNeg
      have hNegMul : (0 : F) < D * (-(dVA - dVB)) :=
        OrderedField.mul_pos hDetPos (neg_pos_of_neg hNeg)
      have hRewrite : D * (-(dVA - dVB)) = dVs * (gSB * gA0 - gSA * gB0) := by
        calc
          D * (-(dVA - dVB)) = -(D * (dVA - dVB)) := mul_neg D (dVA - dVB)
          _ = -((gSA * gB0 - gSB * gA0) * dVs) := by rw [hIds.2.2.2.2]
          _ = (-(gSA * gB0 - gSB * gA0)) * dVs := (neg_mul _ dVs).symm
          _ = (gSB * gA0 - gSA * gB0) * dVs := by rw [neg_sub]
          _ = dVs * (gSB * gA0 - gSA * gB0) := mul_comm _ dVs
      rw [hRewrite] at hNegMul
      exact lt_of_sub_pos (m164_pos_of_mul_pos_left hdVs hNegMul)
    · intro hCross
      have hPosCross : (0 : F) < (gSB * gA0 - gSA * gB0) * dVs :=
        OrderedField.mul_pos (sub_pos_of_lt hCross) hdVs
      have hPosNegD : (0 : F) < D * (-(dVA - dVB)) := by
        calc
          (0 : F) < (gSB * gA0 - gSA * gB0) * dVs := hPosCross
          _ = (-(gSA * gB0 - gSB * gA0)) * dVs := by rw [neg_sub]
          _ = -((gSA * gB0 - gSB * gA0) * dVs) := neg_mul _ dVs
          _ = -(D * (dVA - dVB)) := by rw [hIds.2.2.2.2]
          _ = D * (-(dVA - dVB)) := (mul_neg D (dVA - dVB)).symm
      have hNegPos : (0 : F) < -(dVA - dVB) := m164_pos_of_mul_pos_left hDetPos hPosNegD
      have hSub : (0 : F) < 0 - (dVA - dVB) := by
        rw [sub_eq_add_neg, zero_add]
        exact hNegPos
      exact lt_of_sub_pos hSub
  exact ⟨hDetPos, hFormula, hIff⟩

/-- **Theorem 9 (`m164_cubic_and_quintic_polynomial_passive_monotone_branches`)**:
    Constructive Sum-of-Squares verification over `OrderedField F` that every cubic-quintic
    polynomial branch `i(v) = (c1 * v + c3 * v^3) + c5 * v^5` (`c1 > 0, c3 ≥ 0, c5 ≥ 0`)
    satisfies `m164_IsPassiveMonotoneBranch`. -/
theorem m164_cubic_and_quintic_polynomial_passive_monotone_branches
    {F : Type u} [OrderedField F] (c1 c3 c5 : F)
    (hc1 : (0 : F) < c1) (hc3 : (0 : F) ≤ c3) (hc5 : (0 : F) ≤ c5) :
    (∀ a b : F,
      4 * ((sq a + a * b) + sq b) = sq (2 * a + b) + (3 : F) * sq b) ∧
    (∀ a b : F,
      4 * ((((sq (sq a) + (a * sq a) * b) + sq a * sq b) + a * (b * sq b)) + sq (sq b)) =
        sq (2 * sq a + a * b) + sq b * (sq (a + 2 * b) + 2 * sq a)) ∧
    m164_IsPassiveMonotoneBranch (m164_polyBranch135 c1 c3 c5) := by
  have hTwo : ∀ x : F, (2 : F) * x = x + x := by
    intro x
    show (1 + 1) * x = x + x
    rw [add_mul, one_mul]
  have hThree : ∀ x : F, (3 : F) * x = (x + x) + x := by
    intro x
    show ((1 + 1) + 1) * x = (x + x) + x
    rw [add_mul, add_mul, one_mul]
  have hFour : ∀ x : F, (4 : F) * x = (x + x) + (x + x) := by
    intro x
    show ((1 + 1) + (1 + 1)) * x = (x + x) + (x + x)
    rw [add_mul, add_mul, one_mul]
  have h2mul2 : (2 : F) * 2 = 4 := by
    show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
    rw [add_mul 1 1 (1 + 1), one_mul]
  have h1plus3 : ∀ x : F, x + (3 : F) * x = 4 * x := by
    intro x
    rw [hThree x, hFour x]
    calc
      x + ((x + x) + x) = (x + (x + x)) + x := (add_assoc x (x + x) x).symm
      _ = ((x + x) + x) + x := by rw [add_comm x (x + x)]
      _ = (x + x) + (x + x) := add_assoc (x + x) x x
  have h2plus1 : ∀ x : F, x + 2 * x = (3 : F) * x := by
    intro x
    rw [hTwo x, hThree x]
    exact (add_assoc x x x).symm

  have hSqLinear : ∀ u v : F, sq (2 * u + v) = (4 * sq u + 4 * (u * v)) + sq v := by
    intro u v
    unfold sq
    rw [add_mul (2 * u) v (2 * u + v), mul_add (2 * u) (2 * u) v, mul_add v (2 * u) v]
    have hUU : (2 * u) * (2 * u) = 4 * (u * u) := by
      rw [mul_mul_mul_comm 2 u 2 u, h2mul2]
    have hUV : (2 * u) * v + v * (2 * u) = 4 * (u * v) := by
      rw [mul_assoc 2 u v, mul_comm v (2 * u), mul_assoc 2 u v, hTwo (u * v), hFour (u * v)]
    rw [hUU]
    calc
      (4 * (u * u) + (2 * u) * v) + (v * (2 * u) + v * v)
        = (4 * (u * u) + ((2 * u) * v + v * (2 * u))) + v * v := by
            rw [add_assoc (4 * (u * u)) ((2 * u) * v) (v * (2 * u) + v * v),
                ← add_assoc ((2 * u) * v) (v * (2 * u)) (v * v),
                ← add_assoc (4 * (u * u)) _ (v * v)]
      _ = (4 * (u * u) + 4 * (u * v)) + v * v := by rw [hUV]

  have hCubicSOS : ∀ a b : F,
      4 * ((sq a + a * b) + sq b) = sq (2 * a + b) + (3 : F) * sq b := by
    intro a b
    rw [hSqLinear a b, mul_add 4 (sq a + a * b) (sq b), mul_add 4 (sq a) (a * b),
        add_assoc (4 * sq a + 4 * (a * b)) (sq b) ((3 : F) * sq b), h1plus3 (sq b)]

  have hTele2 : ∀ (P A B Q : F), ((P + A) + B) - ((A + B) + Q) = P - Q := by
    intro P A B Q
    let M := A + B
    have hL : (P + A) + B = P + M := add_assoc P A B
    rw [hL]
    calc
      (P + M) - (M + Q) = (P + M) - (Q + M) := by rw [add_comm M Q]
      _ = (P - Q) + (M - M) := (sub_add_sub_comm P Q M M).symm
      _ = (P - Q) + 0 := by rw [sub_self M]
      _ = P - Q := add_zero (P - Q)

  have hCubicDiff : ∀ u v : F,
      v * sq v - u * sq u = (v - u) * ((sq v + v * u) + sq u) := by
    intro u v
    rw [sub_mul v u ((sq v + v * u) + sq u),
        mul_add v (sq v + v * u) (sq u), mul_add v (sq v) (v * u),
        mul_add u (sq v + v * u) (sq u), mul_add u (sq v) (v * u)]
    have h1 : v * (v * u) = u * sq v := by
      unfold sq
      rw [← mul_assoc v v u, mul_comm (v * v) u]
    have h2 : v * sq u = u * (v * u) := by
      unfold sq
      calc
        v * (u * u) = (v * u) * u := (mul_assoc v u u).symm
        _ = (u * v) * u := by rw [mul_comm v u]
        _ = u * (v * u) := mul_assoc u v u
    rw [h1, h2]
    exact (hTele2 (v * sq v) (u * sq v) (u * (v * u)) (u * sq u)).symm

  have hQuinticSOS : ∀ a b : F,
      4 * ((((sq (sq a) + (a * sq a) * b) + sq a * sq b) + a * (b * sq b)) + sq (sq b)) =
        sq (2 * sq a + a * b) + sq b * (sq (a + 2 * b) + 2 * sq a) := by
    intro a b
    let A := sq a
    let B := a * b
    let C := sq b
    have hBC : sq B = A * C := by
      unfold A B C sq
      exact mul_mul_mul_comm a b a b
    have hTerm1 : (a * sq a) * b = A * B := by
      unfold A B sq
      calc
        (a * (a * a)) * b = ((a * a) * a) * b := by rw [mul_assoc a a a]
        _ = (a * a) * (a * b) := mul_assoc (a * a) a b
    have hTerm2 : a * (b * sq b) = B * C := by
      unfold B C sq
      exact (mul_assoc a b (b * b)).symm
    have hExpand1 : sq (2 * A + B) = (4 * sq A + 4 * (A * B)) + A * C := by
      rw [hSqLinear A B, hBC]
    have hExpand2 : sq (a + 2 * b) + 2 * A = ((3 : F) * A + 4 * B) + 4 * C := by
      rw [add_comm a (2 * b), hSqLinear b a]
      have hba : b * a = B := mul_comm b a
      show ((4 * C + 4 * (b * a)) + A) + 2 * A = ((3 : F) * A + 4 * B) + 4 * C
      rw [hba, add_assoc (4 * C + 4 * B) A (2 * A), h2plus1 A,
          add_comm (4 * C + 4 * B) ((3 : F) * A), add_comm (4 * C) (4 * B),
          ← add_assoc ((3 : F) * A) (4 * B) (4 * C)]
    have hExpand2C : C * (sq (a + 2 * b) + 2 * A) =
        ((3 : F) * (A * C) + 4 * (B * C)) + 4 * sq C := by
      rw [hExpand2, mul_add C ((3 : F) * A + 4 * B) (4 * C), mul_add C ((3 : F) * A) (4 * B)]
      have hc1_t : C * ((3 : F) * A) = (3 : F) * (A * C) := by
        rw [mul_comm C ((3 : F) * A), mul_assoc 3 A C]
      have hc2_t : C * (4 * B) = 4 * (B * C) := by
        rw [mul_comm C (4 * B), mul_assoc 4 B C]
      have hc3_t : C * (4 * C) = 4 * sq C := by
        unfold sq
        rw [mul_comm C (4 * C), mul_assoc 4 C C]
      rw [hc1_t, hc2_t, hc3_t]
    show 4 * ((((sq A + (a * sq a) * b) + A * C) + a * (b * sq b)) + sq C) =
      sq (2 * A + B) + C * (sq (a + 2 * b) + 2 * A)
    rw [hTerm1, hTerm2, hExpand1, hExpand2C]
    rw [mul_add 4 (((sq A + A * B) + A * C) + B * C) (sq C),
        mul_add 4 ((sq A + A * B) + A * C) (B * C),
        mul_add 4 (sq A + A * B) (A * C),
        mul_add 4 (sq A) (A * B)]
    rw [add_assoc (4 * sq A + 4 * (A * B)) (A * C) (((3 : F) * (A * C) + 4 * (B * C)) + 4 * sq C)]
    rw [← add_assoc (A * C) ((3 : F) * (A * C) + 4 * (B * C)) (4 * sq C),
        ← add_assoc (A * C) ((3 : F) * (A * C)) (4 * (B * C)), h1plus3 (A * C)]
    rw [← add_assoc (4 * sq A + 4 * (A * B)) (4 * (A * C) + 4 * (B * C)) (4 * sq C),
        ← add_assoc (4 * sq A + 4 * (A * B)) (4 * (A * C)) (4 * (B * C))]

  have hQuinticDiff : ∀ u v : F,
      v * sq (sq v) - u * sq (sq u) =
        (v - u) * ((((sq (sq v) + (v * sq v) * u) + sq v * sq u) + v * (u * sq u)) + sq (sq u)) := by
    intro u v
    let S4 := (((sq (sq v) + (v * sq v) * u) + sq v * sq u) + v * (u * sq u)) + sq (sq u)
    show v * sq (sq v) - u * sq (sq u) = (v - u) * S4
    rw [sub_mul v u S4]
    unfold S4
    rw [mul_add v _ (sq (sq u)), mul_add v _ (v * (u * sq u)),
        mul_add v _ (sq v * sq u), mul_add v (sq (sq v)) ((v * sq v) * u)]
    rw [mul_add u _ (sq (sq u)), mul_add u _ (v * (u * sq u)),
        mul_add u _ (sq v * sq u), mul_add u (sq (sq v)) ((v * sq v) * u)]
    have t1 : v * ((v * sq v) * u) = u * sq (sq v) := by
      unfold sq
      calc
        v * ((v * (v * v)) * u) = (v * (v * (v * v))) * u := (mul_assoc v _ u).symm
        _ = ((v * v) * (v * v)) * u := by rw [← mul_assoc v v (v * v)]
        _ = u * ((v * v) * (v * v)) := mul_comm _ u
    have t2 : v * (sq v * sq u) = u * ((v * sq v) * u) := by
      unfold sq
      calc
        v * ((v * v) * (u * u)) = (v * (v * v)) * (u * u) := (mul_assoc v (v * v) (u * u)).symm
        _ = ((v * (v * v)) * u) * u := (mul_assoc (v * (v * v)) u u).symm
        _ = u * ((v * (v * v)) * u) := mul_comm _ u
    have t3 : v * (v * (u * sq u)) = u * (sq v * sq u) := by
      unfold sq
      calc
        v * (v * (u * (u * u))) = (v * v) * (u * (u * u)) := (mul_assoc v v _).symm
        _ = (v * v) * ((u * u) * u) := by rw [mul_assoc u u u]
        _ = ((v * v) * (u * u)) * u := (mul_assoc (v * v) (u * u) u).symm
        _ = u * ((v * v) * (u * u)) := mul_comm _ u
    have t4 : v * sq (sq u) = u * (v * (u * sq u)) := by
      unfold sq
      calc
        v * ((u * u) * (u * u)) = v * (u * (u * (u * u))) := by rw [mul_assoc u u (u * u)]
        _ = (v * u) * (u * (u * u)) := (mul_assoc v u _).symm
        _ = (u * v) * (u * (u * u)) := by rw [mul_comm v u]
        _ = u * (v * (u * (u * u))) := mul_assoc u v _
    rw [t1, t2, t3, t4]
    have hTele4 : ∀ (P A B C D Q : F),
        ((((P + A) + B) + C) + D) - ((((A + B) + C) + D) + Q) = P - Q := by
      intro P A B C D Q
      let M := ((A + B) + C) + D
      have hL : (((P + A) + B) + C) + D = P + M := by
        unfold M
        rw [add_assoc (P + A) B C, add_assoc P A (B + C),
            add_assoc P (A + (B + C)) D, ← add_assoc A B C]
      rw [hL]
      calc
        (P + M) - (M + Q) = (P + M) - (Q + M) := by rw [add_comm M Q]
        _ = (P - Q) + (M - M) := (sub_add_sub_comm P Q M M).symm
        _ = (P - Q) + 0 := by rw [sub_self M]
        _ = P - Q := add_zero (P - Q)
    exact (hTele4 _ _ _ _ _ _).symm

  have hBranch : m164_IsPassiveMonotoneBranch (m164_polyBranch135 c1 c3 c5) := by
    refine ⟨?_, ?_⟩
    · unfold m164_polyBranch135 sq
      rw [mul_zero, mul_zero, mul_zero, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
    · intro v1 v2 hLt
      have hdv : (0 : F) < v2 - v1 := sub_pos_of_lt hLt
      have hLinPos : (0 : F) < c1 * (v2 - v1) := OrderedField.mul_pos hc1 hdv
      have hCubNonneg : (0 : F) ≤ c3 * (v2 * sq v2 - v1 * sq v1) := by
        rw [hCubicDiff v1 v2]
        have hQ3 : (0 : F) ≤ (sq v2 + v2 * v1) + sq v1 := by
          apply m164_nonneg_of_mul_nonneg_left four_pos
          rw [hCubicSOS v2 v1]
          exact add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt three_pos) (sq_nonneg _))
        exact mul_nonneg hc3 (mul_nonneg (le_of_lt hdv) hQ3)
      have hQuinNonneg : (0 : F) ≤ c5 * (v2 * sq (sq v2) - v1 * sq (sq v1)) := by
        rw [hQuinticDiff v1 v2]
        have hQ5 : (0 : F) ≤
            (((sq (sq v2) + (v2 * sq v2) * v1) + sq v2 * sq v1) + v2 * (v1 * sq v1)) + sq (sq v1) := by
          apply m164_nonneg_of_mul_nonneg_left four_pos
          rw [hQuinticSOS v2 v1]
          exact add_nonneg (sq_nonneg _)
            (mul_nonneg (sq_nonneg _)
              (add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt two_pos) (sq_nonneg _))))
        exact mul_nonneg hc5 (mul_nonneg (le_of_lt hdv) hQ5)
      apply lt_of_sub_pos
      have hSubExpand :
          m164_polyBranch135 c1 c3 c5 v2 - m164_polyBranch135 c1 c3 c5 v1 =
            (c1 * (v2 - v1) + c3 * (v2 * sq v2 - v1 * sq v1)) +
              c5 * (v2 * sq (sq v2) - v1 * sq (sq v1)) := by
        unfold m164_polyBranch135
        rw [← sub_add_sub_comm, ← sub_add_sub_comm, ← mul_sub, ← mul_sub, ← mul_sub]
      rw [hSubExpand]
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg hLinPos hCubNonneg) hQuinNonneg

  exact ⟨hCubicSOS, hQuinticSOS, hBranch⟩

/-- Parametric exact KCL locus for the 5-edge `K4` bridge (`4` unit resistors + `1` cubic `A→0` branch). -/
private theorem m164_k4_five_edge_parametric_kcl {F : Type u} [OrderedField F] (va : F) :
    let vb := (m164_natF 13 / m164_natF 16) * va + ((1 : F) / 4) * (va * sq va)
    let vsrc := (m164_natF 23 / m164_natF 16) * va + ((3 : F) / 4) * (va * sq va)
    (va - vb = (m164_natF 3 / m164_natF 16) * va - ((1 : F) / 4) * (va * sq va)) ∧
    ((m164_k4CubicBranchA0 va + (va - vb)) - (vsrc - va) = 0) ∧
    ((vb - (va - vb)) - (vsrc - vb) = 0) := by
  let c := va * sq va
  let n16 := (m164_natF 16 : F)
  have h16Pos : (0 : F) < n16 := m164_natF_succ_pos 15
  have h16Ne : n16 ≠ 0 := ne_of_gt h16Pos
  have h4Ne : (4 : F) ≠ 0 := four_ne_zero
  have hNat1 : (m164_natF 1 : F) = 1 := zero_add 1
  have hNat3 : (m164_natF 3 : F) = 3 := by
    show (((0 : F) + 1) + 1) + 1 = (1 + 1) + 1
    rw [zero_add]
  have hNat4 : (m164_natF 4 : F) = 4 := by
    show ((((0 : F) + 1) + 1) + 1) + 1 = (1 + 1) + (1 + 1)
    rw [zero_add, add_assoc (1 + 1) 1 1]

  have h1_va : va = (m164_natF 16 / n16) * va := by
    unfold n16
    rw [m164_div_eq_of_mul_eq h16Ne (mul_one _), one_mul]

  have hDiffAB : va - ((m164_natF 13 / n16) * va + ((1 : F) / 4) * c) =
      (m164_natF 3 / n16) * va - ((1 : F) / 4) * c := by
    have hSubVa : va - (m164_natF 13 / n16) * va = (m164_natF 3 / n16) * va := by
      calc
        va - (m164_natF 13 / n16) * va
          = (m164_natF 16 / n16) * va - (m164_natF 13 / n16) * va := by
              rw [← h1_va]
        _ = (m164_natF 16 / n16 - m164_natF 13 / n16) * va := (sub_mul _ _ va).symm
        _ = ((m164_natF 16 - m164_natF 13) / n16) * va := by rw [m164_div_sub_div_same]
        _ = (m164_natF 3 / n16) * va := by rw [m164_natF_sub 13 3]
    calc
      va - ((m164_natF 13 / n16) * va + ((1 : F) / 4) * c)
        = (va - (m164_natF 13 / n16) * va) - ((1 : F) / 4) * c := by
            rw [sub_eq_add_neg, neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = (m164_natF 3 / n16) * va - ((1 : F) / 4) * c := by rw [hSubVa]

  have hQuarter16 : (1 : F) / 4 = m164_natF 4 / n16 := by
    apply m164_div_eq_of_mul_eq h4Ne
    calc
      (4 : F) * (m164_natF 4 / n16)
        = (m164_natF 4 * m164_natF 4) / n16 := by
            rw [← hNat4, div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]
      _ = m164_natF 16 / n16 := by rw [← m164_natF_mul 4 4]
      _ = 1 := m164_div_eq_of_mul_eq h16Ne (mul_one _)

  have hKCLA : (m164_k4CubicBranchA0 va +
      (va - ((m164_natF 13 / n16) * va + ((1 : F) / 4) * c))) -
      (((m164_natF 23 / n16) * va + ((3 : F) / 4) * c) - va) = 0 := by
    rw [hDiffAB]
    unfold m164_k4CubicBranchA0
    show ((((1 : F) / 4) * va + c) + ((m164_natF 3 / n16) * va - ((1 : F) / 4) * c)) -
      (((m164_natF 23 / n16) * va + ((3 : F) / 4) * c) - va) = 0
    apply sub_eq_zero_iff.mpr
    have hLHS : (((1 : F) / 4) * va + c) + ((m164_natF 3 / n16) * va - ((1 : F) / 4) * c) =
        (m164_natF 7 / n16) * va + ((3 : F) / 4) * c := by
      have hVa7 : ((1 : F) / 4) * va + (m164_natF 3 / n16) * va = (m164_natF 7 / n16) * va := by
        rw [hQuarter16, ← add_mul, m164_div_add_div_same, ← m164_natF_add 4 3]
      have hC3 : c - ((1 : F) / 4) * c = ((3 : F) / 4) * c := by
        have h1c : c = ((4 : F) / 4) * c := by
          rw [m164_div_eq_of_mul_eq h4Ne (mul_one 4), one_mul]
        calc
          c - ((1 : F) / 4) * c = ((4 : F) / 4) * c - ((1 : F) / 4) * c := by rw [← h1c]
          _ = ((4 : F) / 4 - (1 : F) / 4) * c := (sub_mul _ _ c).symm
          _ = (((4 : F) - 1) / 4) * c := by rw [m164_div_sub_div_same]
          _ = ((3 : F) / 4) * c := by
                rw [← hNat4, ← hNat1, m164_natF_sub 1 3, hNat3]
      calc
        (((1 : F) / 4) * va + c) + ((m164_natF 3 / n16) * va - ((1 : F) / 4) * c)
          = (((1 : F) / 4) * va + (m164_natF 3 / n16) * va) + (c - ((1 : F) / 4) * c) := by
              rw [sub_eq_add_neg ((m164_natF 3 / n16) * va) _,
                  add_add_add_comm (((1 : F) / 4) * va) c _ _, ← sub_eq_add_neg]
        _ = (m164_natF 7 / n16) * va + ((3 : F) / 4) * c := by rw [hVa7, hC3]
    have hRHS : ((m164_natF 23 / n16) * va + ((3 : F) / 4) * c) - va =
        (m164_natF 7 / n16) * va + ((3 : F) / 4) * c := by
      have h23sub16 : (m164_natF 23 / n16) * va - va = (m164_natF 7 / n16) * va := by
        calc
          (m164_natF 23 / n16) * va - va
            = (m164_natF 23 / n16) * va - (m164_natF 16 / n16) * va := by rw [← h1_va]
          _ = (m164_natF 23 / n16 - m164_natF 16 / n16) * va := (sub_mul _ _ va).symm
          _ = ((m164_natF 23 - m164_natF 16) / n16) * va := by rw [m164_div_sub_div_same]
          _ = (m164_natF 7 / n16) * va := by rw [m164_natF_sub 16 7]
      calc
        ((m164_natF 23 / n16) * va + ((3 : F) / 4) * c) - va
          = ((m164_natF 23 / n16) * va - va) + ((3 : F) / 4) * c := by
              rw [add_comm ((m164_natF 23 / n16) * va) _, sub_eq_add_neg,
                  add_assoc, ← sub_eq_add_neg, add_comm (((3 : F) / 4) * c) _]
        _ = (m164_natF 7 / n16) * va + ((3 : F) / 4) * c := by rw [h23sub16]
    rw [hLHS, hRHS]

  have hKCLB : (((m164_natF 13 / n16) * va + ((1 : F) / 4) * c) -
      (va - ((m164_natF 13 / n16) * va + ((1 : F) / 4) * c))) -
      (((m164_natF 23 / n16) * va + ((3 : F) / 4) * c) -
        ((m164_natF 13 / n16) * va + ((1 : F) / 4) * c)) = 0 := by
    let vb := (m164_natF 13 / n16) * va + ((1 : F) / 4) * c
    let vsrc := (m164_natF 23 / n16) * va + ((3 : F) / 4) * c
    show (vb - (va - vb)) - (vsrc - vb) = 0
    have h3vb : (vb - (va - vb)) - (vsrc - vb) = ((vb + vb) + vb) - (va + vsrc) := by
      calc
        (vb - (va - vb)) - (vsrc - vb)
          = (vb + (vb - va)) + (vb - vsrc) := by
              rw [sub_eq_add_neg vb (va - vb), neg_sub va vb,
                  sub_eq_add_neg _ (vsrc - vb), neg_sub vsrc vb]
        _ = ((vb + vb) - va) + (vb - vsrc) := by
              rw [sub_eq_add_neg vb va, ← add_assoc vb vb (-va), ← sub_eq_add_neg]
        _ = ((vb + vb) + vb) - (va + vsrc) := sub_add_sub_comm (vb + vb) va vb vsrc
    rw [h3vb]
    apply sub_eq_zero_iff.mpr
    unfold vb vsrc
    have hVa39 : (((m164_natF 13 / n16) * va + (m164_natF 13 / n16) * va) +
        (m164_natF 13 / n16) * va) = va + (m164_natF 23 / n16) * va := by
      rw [← add_mul, ← add_mul, m164_div_add_div_same, m164_div_add_div_same,
          ← m164_natF_add 13 13, ← m164_natF_add 26 13]
      calc
        (m164_natF 39 / n16) * va
          = ((m164_natF 16 + m164_natF 23) / n16) * va := by rw [← m164_natF_add 16 23]
        _ = (m164_natF 16 / n16 + m164_natF 23 / n16) * va := by rw [m164_div_add_div_same]
        _ = (m164_natF 16 / n16) * va + (m164_natF 23 / n16) * va := add_mul _ _ va
        _ = va + (m164_natF 23 / n16) * va := by rw [← h1_va]
    have hC3_sum : ((((1 : F) / 4) * c + ((1 : F) / 4) * c) + ((1 : F) / 4) * c) =
        ((3 : F) / 4) * c := by
      rw [← add_mul, ← add_mul, m164_div_add_div_same, m164_div_add_div_same]
      rfl
    calc
      ((((m164_natF 13 / n16) * va + ((1 : F) / 4) * c) +
        ((m164_natF 13 / n16) * va + ((1 : F) / 4) * c)) +
        ((m164_natF 13 / n16) * va + ((1 : F) / 4) * c))
        = (((m164_natF 13 / n16) * va + (m164_natF 13 / n16) * va) + (m164_natF 13 / n16) * va) +
          ((((1 : F) / 4) * c + ((1 : F) / 4) * c) + ((1 : F) / 4) * c) := by
            rw [add_add_add_comm ((m164_natF 13 / n16) * va) (((1 : F) / 4) * c) _ _,
                add_add_add_comm _ _ ((m164_natF 13 / n16) * va) (((1 : F) / 4) * c)]
      _ = (va + (m164_natF 23 / n16) * va) + ((3 : F) / 4) * c := by rw [hVa39, hC3_sum]
      _ = va + ((m164_natF 23 / n16) * va + ((3 : F) / 4) * c) := add_assoc _ _ _

  exact ⟨hDiffAB, hKCLA, hKCLB⟩

/-- **Theorem 10 (`m164_k4_five_edge_cubic_backwards_walk_and_polarity_reversal`)**:
    Minimal 5-Edge `K4` Wheatstone Breakout (`4` unit linear conductances `g = 1` + `1` strictly
    monotone passive cubic branch `i_A0(v) = (1/4)*v + v^3`):
    - `m164_k4CubicBranchA0` satisfies `m164_IsPassiveMonotoneBranch`;
    - Exact raw KCL holds across `Vsrc ∈ {0 < 13/16 < 357/256 < 35/16}` where grounded potentials
      `VA ∈ {0 < 1/2 < 3/4 < 1}` and `VB ∈ {0 < 7/16 < 183/256 < 17/16}` both strictly rise;
    - Yet internal bridge drop `V_AB = VA - VB` rises to `+1/16 > 0`, **walks backwards** to
      `+9/256 < 1/16`, and **reverses DC polarity** to `-1/16 < 0`! -/
theorem m164_k4_five_edge_cubic_backwards_walk_and_polarity_reversal
    {F : Type u} [OrderedField F] :
    let n16  := (m164_natF 16 : F)
    let n256 := (m164_natF 16 * m164_natF 16 : F)
    let Vs1  := m164_natF 13 / n16
    let Vs2  := (m164_natF 17 * m164_natF 21) / n256
    let Vs3  := m164_natF 35 / n16
    let VA1  := (1 : F) / 2
    let VA2  := (3 : F) / 4
    let VA3  := (1 : F)
    let VB1  := m164_natF 7 / n16
    let VB2  := (m164_natF 3 * m164_natF 61) / n256
    let VB3  := m164_natF 17 / n16
    m164_IsPassiveMonotoneBranch (m164_k4CubicBranchA0 (F := F)) ∧
    ((0 : F) < Vs1 ∧ Vs1 < Vs2 ∧ Vs2 < Vs3) ∧
    ((0 : F) < VA1 ∧ VA1 < VA2 ∧ VA2 < VA3) ∧
    ((0 : F) < VB1 ∧ VB1 < VB2 ∧ VB2 < VB3) ∧
    (((m164_k4CubicBranchA0 VA1 + (VA1 - VB1)) - (Vs1 - VA1) = 0) ∧
     ((VB1 - (VA1 - VB1)) - (Vs1 - VB1) = 0)) ∧
    (((m164_k4CubicBranchA0 VA2 + (VA2 - VB2)) - (Vs2 - VA2) = 0) ∧
     ((VB2 - (VA2 - VB2)) - (Vs2 - VB2) = 0)) ∧
    (((m164_k4CubicBranchA0 VA3 + (VA3 - VB3)) - (Vs3 - VA3) = 0) ∧
     ((VB3 - (VA3 - VB3)) - (Vs3 - VB3) = 0)) ∧
    (VA1 - VB1 = (1 : F) / n16 ∧
     VA2 - VB2 = m164_natF 9 / n256 ∧
     VA3 - VB3 = -((1 : F) / n16) ∧
     (0 : F) < VA2 - VB2 ∧ VA2 - VB2 < VA1 - VB1 ∧ VA3 - VB3 < 0) := by
  let n16 := (m164_natF 16 : F)
  let n256 := (m164_natF 16 * m164_natF 16 : F)
  have h16Pos : (0 : F) < n16 := m164_natF_succ_pos 15
  have h256Pos : (0 : F) < n256 := OrderedField.mul_pos h16Pos h16Pos
  have h16Ne : n16 ≠ 0 := ne_of_gt h16Pos
  have h2Ne : (2 : F) ≠ 0 := two_ne_zero
  have h4Ne : (4 : F) ≠ 0 := four_ne_zero
  have hNat1 : (m164_natF 1 : F) = 1 := zero_add 1
  have hNat2 : (m164_natF 2 : F) = 2 := by
    show ((0 : F) + 1) + 1 = 1 + 1
    rw [zero_add]
  have hNat3 : (m164_natF 3 : F) = 3 := by
    show (((0 : F) + 1) + 1) + 1 = (1 + 1) + 1
    rw [zero_add]
  have hNat4 : (m164_natF 4 : F) = 4 := by
    show ((((0 : F) + 1) + 1) + 1) + 1 = (1 + 1) + (1 + 1)
    rw [zero_add, add_assoc (1 + 1) 1 1]

  have hCubicMono : m164_IsPassiveMonotoneBranch (m164_k4CubicBranchA0 (F := F)) := by
    have hPoly := (m164_cubic_and_quintic_polynomial_passive_monotone_branches
      ((1 : F) / 4) 1 0 (div_pos OrderedField.zero_lt_one four_pos)
      (le_of_lt OrderedField.zero_lt_one) (le_refl 0)).2.2
    have hEqFn : ∀ v : F, m164_polyBranch135 ((1 : F) / 4) 1 0 v = m164_k4CubicBranchA0 v := by
      intro v
      unfold m164_polyBranch135 m164_k4CubicBranchA0
      rw [one_mul, zero_mul, add_zero]
    refine ⟨?_, ?_⟩
    · rw [← hEqFn 0]
      exact hPoly.zero_at_zero
    · intro v1 v2 hLt
      rw [← hEqFn v1, ← hEqFn v2]
      exact hPoly.strict_mono hLt

  have hScale16 : ∀ x : F, x / n16 = (x * n16) / n256 := by
    intro x
    unfold n256
    calc
      x / n16 = (x / n16) * (n16 / n16) := by
        rw [m164_div_eq_of_mul_eq h16Ne (mul_one n16), mul_one]
      _ = (x * n16) / (n16 * n16) := m164_div_mul_div x n16 h16Ne h16Ne

  have hCube1 : ((1 : F) / 2) * sq ((1 : F) / 2) = (1 : F) / m164_natF 8 := by
    unfold sq
    rw [m164_div_mul_div 1 1 h2Ne h2Ne, mul_one,
        m164_div_mul_div 1 1 h2Ne (mul_ne_zero h2Ne h2Ne), mul_one]
    have h222 : ((2 : F) * (2 * 2)) = m164_natF 8 := by
      rw [← hNat2, ← m164_natF_mul 2 2, ← m164_natF_mul 2 4]
    rw [h222]

  have hVB1_eq : (m164_natF 13 / n16) * ((1 : F) / 2) + ((1 : F) / 4) * (((1 : F) / 2) * sq ((1 : F) / 2)) =
      m164_natF 7 / n16 := by
    rw [hCube1]
    have h8Pos : (0 : F) < m164_natF 8 := m164_natF_succ_pos 7
    rw [m164_div_mul_div (m164_natF 13) 1 h16Ne h2Ne,
        m164_div_mul_div 1 1 h4Ne (ne_of_gt h8Pos), mul_one, mul_one]
    have h16x2 : n16 * 2 = m164_natF 32 := by
      unfold n16
      rw [← hNat2, ← m164_natF_mul 16 2]
    have h4x8 : (4 : F) * m164_natF 8 = m164_natF 32 := by
      rw [← hNat4, ← m164_natF_mul 4 8]
    rw [h16x2, h4x8, m164_div_add_div_same, ← hNat1, ← m164_natF_add 13 1]
    have h32Ne : (m164_natF 32 : F) ≠ 0 := ne_of_gt (m164_natF_succ_pos 31)
    apply m164_div_eq_of_mul_eq h32Ne
    calc
      m164_natF 32 * (m164_natF 7 / n16)
        = (m164_natF 2 * n16) * (m164_natF 7 / n16) := by
            unfold n16
            rw [← m164_natF_mul 2 16]
      _ = m164_natF 2 * (n16 * (m164_natF 7 / n16)) := mul_assoc _ _ _
      _ = m164_natF 2 * m164_natF 7 := by rw [mul_div_cancel_left _ h16Ne]
      _ = m164_natF 14 := (m164_natF_mul 2 7).symm

  have hVs1_eq : (m164_natF 23 / n16) * ((1 : F) / 2) + ((3 : F) / 4) * (((1 : F) / 2) * sq ((1 : F) / 2)) =
      m164_natF 13 / n16 := by
    rw [hCube1]
    have h8Pos : (0 : F) < m164_natF 8 := m164_natF_succ_pos 7
    rw [m164_div_mul_div (m164_natF 23) 1 h16Ne h2Ne,
        m164_div_mul_div 3 1 h4Ne (ne_of_gt h8Pos), mul_one, mul_one]
    have h16x2 : n16 * 2 = m164_natF 32 := by
      unfold n16
      rw [← hNat2, ← m164_natF_mul 16 2]
    have h4x8 : (4 : F) * m164_natF 8 = m164_natF 32 := by
      rw [← hNat4, ← m164_natF_mul 4 8]
    rw [h16x2, h4x8, m164_div_add_div_same, ← hNat3, ← m164_natF_add 23 3]
    have h32Ne : (m164_natF 32 : F) ≠ 0 := ne_of_gt (m164_natF_succ_pos 31)
    apply m164_div_eq_of_mul_eq h32Ne
    calc
      m164_natF 32 * (m164_natF 13 / n16)
        = (m164_natF 2 * n16) * (m164_natF 13 / n16) := by
            unfold n16
            rw [← m164_natF_mul 2 16]
      _ = m164_natF 2 * (n16 * (m164_natF 13 / n16)) := mul_assoc _ _ _
      _ = m164_natF 2 * m164_natF 13 := by rw [mul_div_cancel_left _ h16Ne]
      _ = m164_natF 26 := (m164_natF_mul 2 13).symm

  have hCube2 : ((3 : F) / 4) * sq ((3 : F) / 4) = m164_natF 27 / m164_natF 64 := by
    unfold sq
    rw [m164_div_mul_div 3 3 h4Ne h4Ne,
        m164_div_mul_div 3 (3 * 3) h4Ne (mul_ne_zero h4Ne h4Ne)]
    have h333 : ((3 : F) * (3 * 3)) = m164_natF 27 := by
      rw [← hNat3, ← m164_natF_mul 3 3, ← m164_natF_mul 3 9]
    have h444 : ((4 : F) * (4 * 4)) = m164_natF 64 := by
      rw [← hNat4, ← m164_natF_mul 4 4, ← m164_natF_mul 4 16]
    rw [h333, h444]

  have h64Pos : (0 : F) < m164_natF 64 := m164_natF_succ_pos 63
  have h64Ne : (m164_natF 64 : F) ≠ 0 := ne_of_gt h64Pos
  have h16x4 : n16 * 4 = m164_natF 64 := by
    unfold n16
    rw [← hNat4, ← m164_natF_mul 16 4]
  have h4x64 : (4 : F) * m164_natF 64 = n256 := by
    unfold n256
    rw [← hNat4, ← m164_natF_mul 4 64, ← m164_natF_mul 16 16]

  have hScale64 : ∀ x : F, x / m164_natF 64 = (x * m164_natF 4) / n256 := by
    intro x
    calc
      x / m164_natF 64 = (x / m164_natF 64) * (m164_natF 4 / m164_natF 4) := by
        rw [hNat4, m164_div_eq_of_mul_eq h4Ne (mul_one 4), mul_one]
      _ = (x * m164_natF 4) / (m164_natF 64 * m164_natF 4) := by
        have h4mNe : (m164_natF 4 : F) ≠ 0 := by rw [hNat4]; exact h4Ne
        exact m164_div_mul_div x (m164_natF 4) h64Ne h4mNe
      _ = (x * m164_natF 4) / n256 := by
        rw [mul_comm (m164_natF 64) (m164_natF 4), hNat4, h4x64]

  have hVB2_eq : (m164_natF 13 / n16) * ((3 : F) / 4) + ((1 : F) / 4) * (((3 : F) / 4) * sq ((3 : F) / 4)) =
      (m164_natF 3 * m164_natF 61) / n256 := by
    rw [hCube2, m164_div_mul_div (m164_natF 13) 3 h16Ne h4Ne,
        m164_div_mul_div 1 (m164_natF 27) h4Ne h64Ne, one_mul, h16x4, h4x64,
        hScale64 (m164_natF 13 * 3), m164_div_add_div_same]
    have hNum183 : (m164_natF 13 * (3 : F)) * m164_natF 4 + m164_natF 27 =
        m164_natF 3 * m164_natF 61 := by
      calc
        (m164_natF 13 * (3 : F)) * m164_natF 4 + m164_natF 27
          = m164_natF 3 * (m164_natF 13 * m164_natF 4 + m164_natF 9) := by
              have h27 : (m164_natF 27 : F) = m164_natF 3 * m164_natF 9 := m164_natF_mul 3 9
              rw [← hNat3, mul_comm (m164_natF 13) (m164_natF 3),
                  mul_assoc (m164_natF 3) (m164_natF 13) (m164_natF 4),
                  h27, ← mul_add]
        _ = m164_natF 3 * m164_natF 61 := by
              rw [← m164_natF_mul 13 4, ← m164_natF_add 52 9]
    rw [hNum183]

  have hVs2_eq : (m164_natF 23 / n16) * ((3 : F) / 4) + ((3 : F) / 4) * (((3 : F) / 4) * sq ((3 : F) / 4)) =
      (m164_natF 17 * m164_natF 21) / n256 := by
    rw [hCube2, m164_div_mul_div (m164_natF 23) 3 h16Ne h4Ne,
        m164_div_mul_div 3 (m164_natF 27) h4Ne h64Ne, h16x4, h4x64,
        hScale64 (m164_natF 23 * 3), m164_div_add_div_same]
    have hNum357 : (m164_natF 23 * (3 : F)) * m164_natF 4 + (3 : F) * m164_natF 27 =
        m164_natF 17 * m164_natF 21 := by
      calc
        (m164_natF 23 * (3 : F)) * m164_natF 4 + (3 : F) * m164_natF 27
          = (3 : F) * (m164_natF 23 * m164_natF 4 + m164_natF 27) := by
              rw [mul_comm (m164_natF 23) (3 : F), mul_assoc (3 : F) (m164_natF 23) (m164_natF 4),
                  ← mul_add (3 : F) _ _]
        _ = m164_natF 3 * (m164_natF 7 * m164_natF 17) := by
              rw [← hNat3, ← m164_natF_mul 23 4, ← m164_natF_add 92 27, ← m164_natF_mul 7 17]
        _ = (m164_natF 3 * m164_natF 7) * m164_natF 17 := (mul_assoc _ _ _).symm
        _ = m164_natF 17 * m164_natF 21 := by rw [← m164_natF_mul 3 7, mul_comm]
    rw [hNum357]

  have hCube3 : (1 : F) * sq (1 : F) = 1 := by
    unfold sq
    rw [mul_one, mul_one]

  have hQuarter16 : (1 : F) / 4 = m164_natF 4 / n16 := by
    apply m164_div_eq_of_mul_eq h4Ne
    calc
      (4 : F) * (m164_natF 4 / n16)
        = (m164_natF 4 * m164_natF 4) / n16 := by
            rw [← hNat4, div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]
      _ = n16 / n16 := by unfold n16; rw [← m164_natF_mul 4 4]
      _ = 1 := m164_div_eq_of_mul_eq h16Ne (mul_one _)

  have h3Quarter16 : (3 : F) / 4 = m164_natF 12 / n16 := by
    calc
      (3 : F) / 4 = (3 : F) * ((1 : F) / 4) := by rw [div_eq_mul_inv 3 4, div_eq_mul_inv 1 4, one_mul]
      _ = m164_natF 3 * (m164_natF 4 / n16) := by rw [← hNat3, hQuarter16]
      _ = (m164_natF 3 * m164_natF 4) / n16 := by rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]
      _ = m164_natF 12 / n16 := by rw [← m164_natF_mul 3 4]

  have hVB3_eq : (m164_natF 13 / n16) * (1 : F) + ((1 : F) / 4) * ((1 : F) * sq (1 : F)) =
      m164_natF 17 / n16 := by
    rw [hCube3, mul_one, mul_one, hQuarter16, m164_div_add_div_same, ← m164_natF_add 13 4]

  have hVs3_eq : (m164_natF 23 / n16) * (1 : F) + ((3 : F) / 4) * ((1 : F) * sq (1 : F)) =
      m164_natF 35 / n16 := by
    rw [hCube3, mul_one, mul_one, h3Quarter16, m164_div_add_div_same, ← m164_natF_add 23 12]

  have hP1 := m164_k4_five_edge_parametric_kcl ((1 : F) / 2)
  have hKCL1 : ((m164_k4CubicBranchA0 ((1 : F) / 2) + ((1 : F) / 2 - m164_natF 7 / n16)) -
      (m164_natF 13 / n16 - (1 : F) / 2) = 0) ∧
      ((m164_natF 7 / n16 - ((1 : F) / 2 - m164_natF 7 / n16)) -
      (m164_natF 13 / n16 - m164_natF 7 / n16) = 0) := by
    have h1A := hP1.2.1
    have h1B := hP1.2.2
    rw [hVB1_eq, hVs1_eq] at h1A
    rw [hVB1_eq, hVs1_eq] at h1B
    exact ⟨h1A, h1B⟩

  have hP2 := m164_k4_five_edge_parametric_kcl ((3 : F) / 4)
  have hKCL2 : ((m164_k4CubicBranchA0 ((3 : F) / 4) + ((3 : F) / 4 - (m164_natF 3 * m164_natF 61) / n256)) -
      ((m164_natF 17 * m164_natF 21) / n256 - (3 : F) / 4) = 0) ∧
      (((m164_natF 3 * m164_natF 61) / n256 - ((3 : F) / 4 - (m164_natF 3 * m164_natF 61) / n256)) -
      ((m164_natF 17 * m164_natF 21) / n256 - (m164_natF 3 * m164_natF 61) / n256) = 0) := by
    have h2A := hP2.2.1
    have h2B := hP2.2.2
    rw [hVB2_eq, hVs2_eq] at h2A
    rw [hVB2_eq, hVs2_eq] at h2B
    exact ⟨h2A, h2B⟩

  have hP3 := m164_k4_five_edge_parametric_kcl (1 : F)
  have hKCL3 : ((m164_k4CubicBranchA0 (1 : F) + ((1 : F) - m164_natF 17 / n16)) -
      (m164_natF 35 / n16 - (1 : F)) = 0) ∧
      ((m164_natF 17 / n16 - ((1 : F) - m164_natF 17 / n16)) -
      (m164_natF 35 / n16 - m164_natF 17 / n16) = 0) := by
    have h3A := hP3.2.1
    have h3B := hP3.2.2
    rw [hVB3_eq, hVs3_eq] at h3A
    rw [hVB3_eq, hVs3_eq] at h3B
    exact ⟨h3A, h3B⟩

  have hHalf16 : (1 : F) / 2 = m164_natF 8 / n16 := by
    apply m164_div_eq_of_mul_eq h2Ne
    calc
      (2 : F) * (m164_natF 8 / n16)
        = (m164_natF 2 * m164_natF 8) / n16 := by
            rw [← hNat2, div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]
      _ = n16 / n16 := by unfold n16; rw [← m164_natF_mul 2 8]
      _ = 1 := m164_div_eq_of_mul_eq h16Ne (mul_one _)

  have hVAB1 : (1 : F) / 2 - m164_natF 7 / n16 = (1 : F) / n16 := by
    rw [hHalf16, m164_div_sub_div_same, m164_natF_sub 7 1, hNat1]

  have hVAB2 : (3 : F) / 4 - (m164_natF 3 * m164_natF 61) / n256 = m164_natF 9 / n256 := by
    rw [h3Quarter16, hScale16 (m164_natF 12), m164_div_sub_div_same]
    have h192sub183 : m164_natF 12 * n16 - m164_natF 3 * m164_natF 61 = m164_natF 9 := by
      unfold n16
      have h12x16 : (m164_natF 12 : F) * m164_natF 16 = m164_natF 3 * m164_natF 64 := by
        have h12 : (m164_natF 12 : F) = m164_natF 3 * m164_natF 4 := m164_natF_mul 3 4
        rw [h12, mul_assoc, ← m164_natF_mul 4 16]
      rw [h12x16, ← mul_sub, m164_natF_sub 61 3, ← m164_natF_mul 3 3]
    rw [h192sub183]

  have hVAB3 : (1 : F) - m164_natF 17 / n16 = -((1 : F) / n16) := by
    have hOne16 : (1 : F) = n16 / n16 := (m164_div_eq_of_mul_eq h16Ne (mul_one n16)).symm
    calc
      (1 : F) - m164_natF 17 / n16 = -(m164_natF 17 / n16 - 1) := (neg_sub _ _).symm
      _ = -(m164_natF 17 / n16 - n16 / n16) := by rw [← hOne16]
      _ = -((m164_natF 17 - n16) / n16) := by rw [m164_div_sub_div_same]
      _ = -((1 : F) / n16) := by unfold n16; rw [m164_natF_sub 16 1, hNat1]

  have hVsOrd : (0 : F) < m164_natF 13 / n16 ∧
      m164_natF 13 / n16 < (m164_natF 17 * m164_natF 21) / n256 ∧
      (m164_natF 17 * m164_natF 21) / n256 < m164_natF 35 / n16 := by
    have h01 : (0 : F) < m164_natF 13 / n16 := div_pos (m164_natF_succ_pos 12) h16Pos
    have h12 : m164_natF 13 / n16 < (m164_natF 17 * m164_natF 21) / n256 := by
      rw [hScale16 (m164_natF 13)]
      apply m164_div_lt_div_of_pos _ h256Pos
      apply lt_of_sub_pos
      have hSplit : (m164_natF 17 : F) * m164_natF 21 - m164_natF 13 * n16 =
          m164_natF 17 * m164_natF 5 + m164_natF 4 * n16 := by
        unfold n16
        have h21 : (m164_natF 21 : F) = m164_natF 16 + m164_natF 5 := m164_natF_add 16 5
        have h17 : (m164_natF 17 : F) = m164_natF 13 + m164_natF 4 := m164_natF_add 13 4
        rw [h21, mul_add (m164_natF 17) (m164_natF 16) (m164_natF 5),
            add_comm (m164_natF 17 * m164_natF 16) _,
            sub_eq_add_neg, add_assoc, ← sub_eq_add_neg,
            ← sub_mul (m164_natF 17) (m164_natF 13) (m164_natF 16),
            h17, add_comm (m164_natF 13) (m164_natF 4), add_sub_cancel, add_comm]
      rw [hSplit]
      exact add_pos (OrderedField.mul_pos (m164_natF_succ_pos 16) (m164_natF_succ_pos 4))
        (OrderedField.mul_pos (m164_natF_succ_pos 3) h16Pos)
    have h23 : (m164_natF 17 * m164_natF 21) / n256 < m164_natF 35 / n16 := by
      rw [hScale16 (m164_natF 35)]
      apply m164_div_lt_div_of_pos _ h256Pos
      apply lt_of_sub_pos
      have hSplit : (m164_natF 35 : F) * n16 - m164_natF 17 * m164_natF 21 =
          m164_natF 7 * m164_natF 29 := by
        unfold n16
        have h35 : (m164_natF 35 : F) = m164_natF 7 * m164_natF 5 := m164_natF_mul 7 5
        have h21 : (m164_natF 21 : F) = m164_natF 7 * m164_natF 3 := m164_natF_mul 7 3
        rw [h35, h21, mul_assoc (m164_natF 7) (m164_natF 5) (m164_natF 16),
            ← mul_assoc (m164_natF 17) (m164_natF 7) (m164_natF 3),
            mul_comm (m164_natF 17) (m164_natF 7),
            mul_assoc (m164_natF 7) (m164_natF 17) (m164_natF 3),
            ← mul_sub, ← m164_natF_mul 5 16, ← m164_natF_mul 17 3, m164_natF_sub 51 29]
      rw [hSplit]
      exact OrderedField.mul_pos (m164_natF_succ_pos 6) (m164_natF_succ_pos 28)
    exact ⟨h01, h12, h23⟩

  have hVAOrd : (0 : F) < (1 : F) / 2 ∧ (1 : F) / 2 < (3 : F) / 4 ∧ (3 : F) / 4 < (1 : F) := by
    have hOne16 : (1 : F) = m164_natF 16 / n16 := (m164_div_eq_of_mul_eq h16Ne (mul_one n16)).symm
    refine ⟨div_pos OrderedField.zero_lt_one two_pos, ?_, ?_⟩
    · rw [hHalf16, h3Quarter16]
      exact m164_div_lt_div_of_pos (m164_natF_lt 8 3) h16Pos
    · rw [h3Quarter16, hOne16]
      exact m164_div_lt_div_of_pos (m164_natF_lt 12 3) h16Pos

  have hVBOrd : (0 : F) < m164_natF 7 / n16 ∧
      m164_natF 7 / n16 < (m164_natF 3 * m164_natF 61) / n256 ∧
      (m164_natF 3 * m164_natF 61) / n256 < m164_natF 17 / n16 := by
    refine ⟨div_pos (m164_natF_succ_pos 6) h16Pos, ?_, ?_⟩
    · rw [hScale16 (m164_natF 7)]
      apply m164_div_lt_div_of_pos _ h256Pos
      apply lt_of_sub_pos
      have hDiff71 : (m164_natF 3 : F) * m164_natF 61 - m164_natF 7 * n16 = m164_natF 71 := by
        unfold n16
        have h7x16 : (m164_natF 7 : F) * m164_natF 16 = m164_natF 3 * m164_natF 37 + m164_natF 1 := by
          rw [← m164_natF_mul 3 37, ← m164_natF_add 111 1, ← m164_natF_mul 7 16]
        rw [h7x16, sub_eq_add_neg, neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg,
            ← mul_sub, m164_natF_sub 37 24, ← m164_natF_mul 3 24, m164_natF_sub 1 71]
      rw [hDiff71]
      exact m164_natF_succ_pos 70
    · rw [hScale16 (m164_natF 17)]
      apply m164_div_lt_div_of_pos _ h256Pos
      apply lt_of_sub_pos
      have hDiff89 : (m164_natF 17 : F) * n16 - m164_natF 3 * m164_natF 61 = m164_natF 89 := by
        unfold n16
        have h17 : (m164_natF 17 : F) = m164_natF 12 + m164_natF 5 := m164_natF_add 12 5
        have h12x16 : (m164_natF 12 : F) * m164_natF 16 = m164_natF 3 * m164_natF 64 := by
          have h12 : (m164_natF 12 : F) = m164_natF 3 * m164_natF 4 := m164_natF_mul 3 4
          rw [h12, mul_assoc, ← m164_natF_mul 4 16]
        rw [h17, add_mul, h12x16, ← m164_natF_mul 5 16,
            add_comm (m164_natF 3 * m164_natF 64) (m164_natF 80),
            sub_eq_add_neg, add_assoc, ← sub_eq_add_neg,
            ← mul_sub, m164_natF_sub 61 3, ← m164_natF_mul 3 3, ← m164_natF_add 80 9]
      rw [hDiff89]
      exact m164_natF_succ_pos 88

  have hVAB2Pos : (0 : F) < (3 : F) / 4 - (m164_natF 3 * m164_natF 61) / n256 := by
    rw [hVAB2]
    exact div_pos (m164_natF_succ_pos 8) h256Pos

  have hVABBackwards : (3 : F) / 4 - (m164_natF 3 * m164_natF 61) / n256 <
      (1 : F) / 2 - m164_natF 7 / n16 := by
    rw [hVAB2, hVAB1, hScale16 1, one_mul]
    exact m164_div_lt_div_of_pos (m164_natF_lt 9 6) h256Pos

  have hVAB3Neg : (1 : F) - m164_natF 17 / n16 < 0 := by
    rw [hVAB3]
    have hPos1 : (0 : F) < (1 : F) / n16 := div_pos OrderedField.zero_lt_one h16Pos
    have hSub : (0 : F) < 0 - (-((1 : F) / n16)) := by
      rw [sub_eq_add_neg, zero_add, neg_neg]
      exact hPos1
    exact lt_of_sub_pos hSub

  exact ⟨hCubicMono, hVsOrd, hVAOrd, hVBOrd, hKCL1, hKCL2, hKCL3,
    ⟨hVAB1, hVAB2, hVAB3, hVAB2Pos, hVABBackwards, hVAB3Neg⟩⟩

-- ============================================================================
-- THEOREM 11: PURE-INTEGER 6-POINT DIODE-RESISTOR N-SHAPED DOUBLE REVERSAL
-- ============================================================================

private theorem m164_maxF_zero_of_nonpos {F : Type u} [OrderedField F]
    [DecidableRel (fun a b : F => a < b)] {x : F} (hx : x ≤ 0) :
    maxF 0 x = 0 :=
  hyst_le_antisymm (hyst_maxF_le (le_refl 0) hx) (hyst_le_maxF_left 0 x)

private theorem m164_maxF_eq_of_nonneg {F : Type u} [OrderedField F]
    [DecidableRel (fun a b : F => a < b)] {x : F} (hx : (0 : F) ≤ x) :
    maxF 0 x = x :=
  hyst_le_antisymm (hyst_maxF_le hx (le_refl x)) (hyst_le_maxF_right 0 x)

private theorem m164_pwDiodeBranch_is_passive_monotone {F : Type u} [OrderedField F]
    [DecidableRel (fun a b : F => a < b)] (g0 g1 vth : F)
    (hg0 : (0 : F) < g0) (hg1 : (0 : F) ≤ g1) (hvth : (0 : F) ≤ vth) :
    m164_IsPassiveMonotoneBranch (m164_pwDiodeBranch g0 g1 vth) := by
  refine ⟨?_, ?_⟩
  · unfold m164_pwDiodeBranch
    have hNonpos : (0 : F) - vth ≤ 0 := by
      apply nonpos_of_neg_nonneg
      rw [neg_sub, sub_zero]
      exact hvth
    rw [mul_zero, m164_maxF_zero_of_nonpos hNonpos, mul_zero, add_zero]
  · intro v1 v2 hLt
    unfold m164_pwDiodeBranch
    have hSubLe : v1 - vth ≤ v2 - vth := by
      apply hyst_sub_nonneg_iff.mp
      have hDiff : (v2 - vth) - (v1 - vth) = v2 - v1 := by
        calc
          (v2 - vth) - (v1 - vth) = (v2 - v1) + ((-vth) - (-vth)) := by
            rw [sub_eq_add_neg v2 vth, sub_eq_add_neg v1 vth,
                sub_add_sub_comm v2 v1 (-vth) (-vth)]
          _ = (v2 - v1) + 0 := by rw [sub_self]
          _ = v2 - v1 := add_zero _
      rw [hDiff]
      exact le_of_lt (sub_pos_of_lt hLt)
    have hMaxMono : maxF 0 (v1 - vth) ≤ maxF 0 (v2 - vth) :=
      hyst_maxF_le (hyst_le_maxF_left 0 (v2 - vth))
        (hyst_le_trans hSubLe (hyst_le_maxF_right 0 (v2 - vth)))
    apply lt_of_sub_pos
    have hExpand : (g0 * v2 + g1 * maxF 0 (v2 - vth)) - (g0 * v1 + g1 * maxF 0 (v1 - vth)) =
        g0 * (v2 - v1) + g1 * (maxF 0 (v2 - vth) - maxF 0 (v1 - vth)) := by
      rw [← sub_add_sub_comm, ← mul_sub, ← mul_sub]
    rw [hExpand]
    exact add_pos_of_pos_of_nonneg
      (OrderedField.mul_pos hg0 (sub_pos_of_lt hLt))
      (mul_nonneg hg1 (hyst_sub_nonneg_iff.mpr hMaxMono))

/-- **Theorem 11 (`m164_k4_diode_resistor_n_shaped_double_polarity_reversal`)**:
    Pure-Integer 6-Point Passive `1N4148` Diode-Resistor `K4` N-Shaped Double Polarity Reversal:
    Across 6 strictly increasing integer supply rails `0 < 7 < 24 < 46 < 96 < 121`,
    exact raw KCL holds at both internal nodes `A` and `B`, grounded potentials strictly
    increase (`VA : 0 < 3 < 6 < 9 < 15 < 18`, `VB : 0 < 2 < 6 < 11 < 15 < 17`), and the
    bridge voltage `V_AB = VA - VB` executes a complete **tunnel-diode-style N-curve with
    two interior nulls**:
    `0 → +1 (> 0) → 0 (Null 1) → -2 (< 0) → 0 (Null 2) → +1 (> 0)`! -/
theorem m164_k4_diode_resistor_n_shaped_double_polarity_reversal
    {F : Type u} [OrderedField F] [DecidableRel (fun a b : F => a < b)] :
    let iA0 := m164_pwDiodeBranch (1 : F) (m164_natF 6) (m164_natF 4)
    let iB0 := m164_pwDiodeBranch (m164_natF 3 : F) (m164_natF 9) (m164_natF 11)
    let kclA := fun (vs va vb : F) => (iA0 va + (va - vb)) - (vs - va)
    let kclB := fun (vs va vb : F) => (iB0 vb - (va - vb)) - (vs - vb)
    m164_IsPassiveMonotoneBranch iA0 ∧
    m164_IsPassiveMonotoneBranch iB0 ∧
    ((0 : F) < m164_natF 7 ∧ (m164_natF 7 : F) < m164_natF 24 ∧ (m164_natF 24 : F) < m164_natF 46 ∧
     (m164_natF 46 : F) < m164_natF 96 ∧ (m164_natF 96 : F) < (m164_natF 11 * m164_natF 11)) ∧
    (kclA 0 0 0 = 0 ∧ kclB 0 0 0 = 0) ∧
    (kclA (m164_natF 7) (m164_natF 3) (m164_natF 2) = 0 ∧
     kclB (m164_natF 7) (m164_natF 3) (m164_natF 2) = 0 ∧
     (0 : F) < (m164_natF 3 : F) - m164_natF 2) ∧
    (kclA (m164_natF 24) (m164_natF 6) (m164_natF 6) = 0 ∧
     kclB (m164_natF 24) (m164_natF 6) (m164_natF 6) = 0 ∧
     (m164_natF 6 : F) - m164_natF 6 = 0) ∧
    (kclA (m164_natF 46) (m164_natF 9) (m164_natF 11) = 0 ∧
     kclB (m164_natF 46) (m164_natF 9) (m164_natF 11) = 0 ∧
     (m164_natF 9 : F) - m164_natF 11 < 0) ∧
    (kclA (m164_natF 96) (m164_natF 15) (m164_natF 15) = 0 ∧
     kclB (m164_natF 96) (m164_natF 15) (m164_natF 15) = 0 ∧
     (m164_natF 15 : F) - m164_natF 15 = 0) ∧
    (kclA (m164_natF 11 * m164_natF 11) (m164_natF 18) (m164_natF 17) = 0 ∧
     kclB (m164_natF 11 * m164_natF 11) (m164_natF 18) (m164_natF 17) = 0 ∧
     (0 : F) < (m164_natF 18 : F) - m164_natF 17) := by
  let iA0 := m164_pwDiodeBranch (1 : F) (m164_natF 6) (m164_natF 4)
  let iB0 := m164_pwDiodeBranch (m164_natF 3 : F) (m164_natF 9) (m164_natF 11)
  have hMonoA : m164_IsPassiveMonotoneBranch iA0 :=
    m164_pwDiodeBranch_is_passive_monotone 1 (m164_natF 6) (m164_natF 4)
      OrderedField.zero_lt_one (le_of_lt (m164_natF_succ_pos 5)) (le_of_lt (m164_natF_succ_pos 3))
  have hMonoB : m164_IsPassiveMonotoneBranch iB0 :=
    m164_pwDiodeBranch_is_passive_monotone (m164_natF 3) (m164_natF 9) (m164_natF 11)
      (m164_natF_succ_pos 2) (le_of_lt (m164_natF_succ_pos 8)) (le_of_lt (m164_natF_succ_pos 10))

  have hSubNonposNat : ∀ (a d : Nat), (m164_natF a : F) - m164_natF (a + d) ≤ 0 := by
    intro a d
    apply nonpos_of_neg_nonneg
    rw [neg_sub, m164_natF_sub a d]
    rcases d with _ | k
    · exact le_refl 0
    · exact le_of_lt (m164_natF_succ_pos k)

  have hSubNonnegNat : ∀ (a d : Nat), (0 : F) ≤ m164_natF (a + d) - m164_natF a := by
    intro a d
    rw [m164_natF_sub a d]
    rcases d with _ | k
    · exact le_refl 0
    · exact le_of_lt (m164_natF_succ_pos k)

  have hCheckKCLA : ∀ (ia va vb vs : F),
      (ia + va) + va = vb + vs → (ia + (va - vb)) - (vs - va) = 0 := by
    intro ia va vb vs hSum
    apply sub_eq_zero_iff.mpr
    apply add_right_cancel (c := vb + va)
    calc
      (ia + (va - vb)) + (vb + va)
        = (ia + ((va - vb) + vb)) + va := by
            rw [← add_assoc (ia + (va - vb)) vb va, add_assoc ia (va - vb) vb]
      _ = (ia + va) + va := by rw [sub_add_cancel]
      _ = vb + vs := hSum
      _ = vb + ((vs - va) + va) := by rw [sub_add_cancel]
      _ = ((vs - va) + vb) + va := by rw [← add_assoc vb (vs - va) va, add_comm vb (vs - va)]
      _ = (vs - va) + (vb + va) := add_assoc _ _ _

  have hCheckKCLB : ∀ (ib va vb vs : F),
      (ib + vb) + vb = va + vs → (ib - (va - vb)) - (vs - vb) = 0 := by
    intro ib va vb vs hSum
    apply sub_eq_zero_iff.mpr
    apply add_right_cancel (c := va + vb)
    calc
      (ib - (va - vb)) + (va + vb)
        = ((ib + (vb - va)) + va) + vb := by
            rw [sub_eq_add_neg ib (va - vb), neg_sub va vb, ← add_assoc]
      _ = (ib + ((vb - va) + va)) + vb := by rw [add_assoc ib (vb - va) va]
      _ = (ib + vb) + vb := by rw [sub_add_cancel]
      _ = va + vs := hSum
      _ = va + ((vs - vb) + vb) := by rw [sub_add_cancel]
      _ = ((vs - vb) + va) + vb := by rw [← add_assoc va (vs - vb) vb, add_comm va (vs - vb)]
      _ = (vs - vb) + (va + vb) := add_assoc _ _ _

  have hP0A : (iA0 0 + ((0 : F) - 0)) - (0 - 0) = 0 := by
    rw [hMonoA.zero_at_zero, sub_self, add_zero, sub_self]
  have hP0B : (iB0 (0 : F) - ((0 : F) - 0)) - (0 - 0) = 0 := by
    rw [hMonoB.zero_at_zero, sub_self, sub_self, sub_self]

  have hiA3 : iA0 (m164_natF 3) = m164_natF 3 := by
    unfold iA0 m164_pwDiodeBranch
    rw [one_mul, m164_maxF_zero_of_nonpos (hSubNonposNat 3 1), mul_zero, add_zero]
  have hiB2 : iB0 (m164_natF 2) = m164_natF 6 := by
    unfold iB0 m164_pwDiodeBranch
    rw [m164_maxF_zero_of_nonpos (hSubNonposNat 2 9), mul_zero, add_zero, ← m164_natF_mul 3 2]
  have hP1A : (iA0 (m164_natF 3) + (m164_natF 3 - m164_natF 2)) - (m164_natF 7 - m164_natF 3) = 0 := by
    rw [hiA3]
    apply hCheckKCLA
    rw [← m164_natF_add 3 3, ← m164_natF_add 6 3, ← m164_natF_add 2 7]
  have hP1B : (iB0 (m164_natF 2) - (m164_natF 3 - m164_natF 2)) - (m164_natF 7 - m164_natF 2) = 0 := by
    rw [hiB2]
    apply hCheckKCLB
    rw [← m164_natF_add 6 2, ← m164_natF_add 8 2, ← m164_natF_add 3 7]

  have hiA6 : iA0 (m164_natF 6) = m164_natF 18 := by
    unfold iA0 m164_pwDiodeBranch
    rw [one_mul, m164_maxF_eq_of_nonneg (hSubNonnegNat 4 2), m164_natF_sub 4 2,
        ← m164_natF_mul 6 2, ← m164_natF_add 6 12]
  have hiB6 : iB0 (m164_natF 6) = m164_natF 18 := by
    unfold iB0 m164_pwDiodeBranch
    rw [m164_maxF_zero_of_nonpos (hSubNonposNat 6 5), mul_zero, add_zero, ← m164_natF_mul 3 6]
  have hP2A : (iA0 (m164_natF 6) + (m164_natF 6 - m164_natF 6)) - (m164_natF 24 - m164_natF 6) = 0 := by
    rw [hiA6]
    apply hCheckKCLA
    rw [← m164_natF_add 18 6, ← m164_natF_add 24 6, ← m164_natF_add 6 24]
  have hP2B : (iB0 (m164_natF 6) - (m164_natF 6 - m164_natF 6)) - (m164_natF 24 - m164_natF 6) = 0 := by
    rw [hiB6]
    apply hCheckKCLB
    rw [← m164_natF_add 18 6, ← m164_natF_add 24 6, ← m164_natF_add 6 24]

  have hiA9 : iA0 (m164_natF 9) = m164_natF 39 := by
    unfold iA0 m164_pwDiodeBranch
    rw [one_mul, m164_maxF_eq_of_nonneg (hSubNonnegNat 4 5), m164_natF_sub 4 5,
        ← m164_natF_mul 6 5, ← m164_natF_add 9 30]
  have hiB11 : iB0 (m164_natF 11) = m164_natF 33 := by
    unfold iB0 m164_pwDiodeBranch
    rw [m164_maxF_zero_of_nonpos (hSubNonposNat 11 0), mul_zero, add_zero, ← m164_natF_mul 3 11]
  have hP3A : (iA0 (m164_natF 9) + (m164_natF 9 - m164_natF 11)) - (m164_natF 46 - m164_natF 9) = 0 := by
    rw [hiA9]
    apply hCheckKCLA
    rw [← m164_natF_add 39 9, ← m164_natF_add 48 9, ← m164_natF_add 11 46]
  have hP3B : (iB0 (m164_natF 11) - (m164_natF 9 - m164_natF 11)) - (m164_natF 46 - m164_natF 11) = 0 := by
    rw [hiB11]
    apply hCheckKCLB
    rw [← m164_natF_add 33 11, ← m164_natF_add 44 11, ← m164_natF_add 9 46]

  have hiA15 : iA0 (m164_natF 15) = m164_natF 81 := by
    unfold iA0 m164_pwDiodeBranch
    rw [one_mul, m164_maxF_eq_of_nonneg (hSubNonnegNat 4 11), m164_natF_sub 4 11,
        ← m164_natF_mul 6 11, ← m164_natF_add 15 66]
  have hiB15 : iB0 (m164_natF 15) = m164_natF 81 := by
    unfold iB0 m164_pwDiodeBranch
    rw [m164_maxF_eq_of_nonneg (hSubNonnegNat 11 4), m164_natF_sub 11 4,
        ← m164_natF_mul 3 15, ← m164_natF_mul 9 4, ← m164_natF_add 45 36]
  have hP4A : (iA0 (m164_natF 15) + (m164_natF 15 - m164_natF 15)) - (m164_natF 96 - m164_natF 15) = 0 := by
    rw [hiA15]
    apply hCheckKCLA
    rw [← m164_natF_add 81 15, ← m164_natF_add 96 15, ← m164_natF_add 15 96]
  have hP4B : (iB0 (m164_natF 15) - (m164_natF 15 - m164_natF 15)) - (m164_natF 96 - m164_natF 15) = 0 := by
    rw [hiB15]
    apply hCheckKCLB
    rw [← m164_natF_add 81 15, ← m164_natF_add 96 15, ← m164_natF_add 15 96]

  have hiA18 : iA0 (m164_natF 18) = m164_natF 102 := by
    unfold iA0 m164_pwDiodeBranch
    rw [one_mul, m164_maxF_eq_of_nonneg (hSubNonnegNat 4 14), m164_natF_sub 4 14,
        ← m164_natF_mul 6 14, ← m164_natF_add 18 84]
  have hiB17 : iB0 (m164_natF 17) = m164_natF 105 := by
    unfold iB0 m164_pwDiodeBranch
    rw [m164_maxF_eq_of_nonneg (hSubNonnegNat 11 6), m164_natF_sub 11 6,
        ← m164_natF_mul 3 17, ← m164_natF_mul 9 6, ← m164_natF_add 51 54]
  have h121 : (m164_natF 11 : F) * m164_natF 11 = m164_natF 121 := (m164_natF_mul 11 11).symm
  have hP5A : (iA0 (m164_natF 18) + (m164_natF 18 - m164_natF 17)) -
      ((m164_natF 11 * m164_natF 11) - m164_natF 18) = 0 := by
    rw [hiA18, h121]
    apply hCheckKCLA
    rw [← m164_natF_add 102 18, ← m164_natF_add 120 18, ← m164_natF_add 17 121]
  have hP5B : (iB0 (m164_natF 17) - (m164_natF 18 - m164_natF 17)) -
      ((m164_natF 11 * m164_natF 11) - m164_natF 17) = 0 := by
    rw [hiB17, h121]
    apply hCheckKCLB
    rw [← m164_natF_add 105 17, ← m164_natF_add 122 17, ← m164_natF_add 18 121]

  have hVsChain : (0 : F) < m164_natF 7 ∧ (m164_natF 7 : F) < m164_natF 24 ∧ (m164_natF 24 : F) < m164_natF 46 ∧
      (m164_natF 46 : F) < m164_natF 96 ∧ (m164_natF 96 : F) < (m164_natF 11 * m164_natF 11) := by
    rw [h121]
    exact ⟨m164_natF_succ_pos 6, m164_natF_lt 7 16, m164_natF_lt 24 21,
      m164_natF_lt 46 49, m164_natF_lt 96 24⟩

  have hPos3sub2 : (0 : F) < (m164_natF 3 : F) - m164_natF 2 := by
    rw [m164_natF_sub 2 1]
    exact m164_natF_succ_pos 0

  have hNeg9sub11 : (m164_natF 9 : F) - m164_natF 11 < 0 := by
    have hPos2 : (0 : F) < m164_natF 11 - m164_natF 9 := by
      rw [m164_natF_sub 9 2]
      exact m164_natF_succ_pos 1
    have hSub : (0 : F) < 0 - (m164_natF 9 - m164_natF 11) := by
      rw [sub_eq_add_neg, zero_add, neg_sub]
      exact hPos2
    exact lt_of_sub_pos hSub

  have hPos18sub17 : (0 : F) < (m164_natF 18 : F) - m164_natF 17 := by
    rw [m164_natF_sub 17 1]
    exact m164_natF_succ_pos 0

  exact ⟨hMonoA, hMonoB, hVsChain, ⟨hP0A, hP0B⟩,
    ⟨hP1A, hP1B, hPos3sub2⟩,
    ⟨hP2A, hP2B, sub_self _⟩,
    ⟨hP3A, hP3B, hNeg9sub11⟩,
    ⟨hP4A, hP4B, sub_self _⟩,
    ⟨hP5A, hP5B, hPos18sub17⟩⟩

-- ============================================================================
-- THEOREM 12: MASTER TRICHOTOMY & SMOOTH C^∞ POLYNOMIAL DOUBLE REVERSAL
-- ============================================================================

/-- **Theorem 12 (`m164_passive_monotone_trichotomy_master_synthesis`)**:
    Grand Passive Monotone Transfer Trichotomy & Smooth Polynomial Double-Polarity-Reversal
    Master Synthesis over pure `OrderedField F` (zero `DecidableRel`, zero `Classical.choice`). -/
theorem m164_passive_monotone_trichotomy_master_synthesis
    {F : Type u} [OrderedField F] :
    let n12  := (m164_natF 12 : F)
    let n343 := (m164_natF 7 * m164_natF 49 : F)
    let n2609 := (m164_natF 50 * m164_natF 52 + m164_natF 9 : F)
    let Vs1  := m164_natF 53 / n12
    let Vs2  := n343 / n12
    let Vs3  := n2609 / n12
    let VA1  := (1 : F) / 3
    let VA2  := (2 : F) / 3
    let VA3  := (4 : F) / 3
    let VB1  := (1 : F) / 4
    let VB2  := (3 : F) / 4
    let VB3  := m164_natF 5 / 4
    let kclA := fun (vs va vb : F) => (m164_smoothNArmA0 va + (va - vb)) - (vs - va)
    let kclB := fun (vs va vb : F) => (m164_smoothNArmB0 vb - (va - vb)) - (vs - vb)
    let spTree : m164_SPNet F :=
      m164_SPNet.ser
        (m164_SPNet.par (m164_SPNet.leaf 1) (m164_SPNet.leaf 2))
        (m164_SPNet.par (m164_SPNet.leaf 3)
          (m164_SPNet.ser (m164_SPNet.leaf 4) (m164_SPNet.leaf (m164_natF 5))))
    m164_IsPassiveMonotoneBranch (m164_smoothNArmA0 (F := F)) ∧
    m164_IsPassiveMonotoneBranch (m164_smoothNArmB0 (F := F)) ∧
    ((0 : F) < Vs1 ∧ Vs1 < Vs2 ∧ Vs2 < Vs3) ∧
    (kclA 0 0 0 = 0 ∧ kclB 0 0 0 = 0) ∧
    (kclA Vs1 VA1 VB1 = 0 ∧ kclB Vs1 VA1 VB1 = 0 ∧ VA1 - VB1 = (1 : F) / n12 ∧ (0 : F) < VA1 - VB1) ∧
    (kclA Vs2 VA2 VB2 = 0 ∧ kclB Vs2 VA2 VB2 = 0 ∧ VA2 - VB2 = -((1 : F) / n12) ∧ VA2 - VB2 < 0) ∧
    (kclA Vs3 VA3 VB3 = 0 ∧ kclB Vs3 VA3 VB3 = 0 ∧ VA3 - VB3 = (1 : F) / n12 ∧ (0 : F) < VA3 - VB3) ∧
    (((0 : F) < VA2 - VA1 ∧ VA2 - VA1 < Vs2 - Vs1) ∧
     ((0 : F) < VB2 - VB1 ∧ VB2 - VB1 < Vs2 - Vs1)) ∧
    (∀ {V1 V2 : F}, V1 < V2 → m164_spNoBackwardsOrReversal spTree (V2 - V1)) := by
  let n12 := (m164_natF 12 : F)
  let n343 := (m164_natF 7 * m164_natF 49 : F)
  let n2609 := (m164_natF 50 * m164_natF 52 + m164_natF 9 : F)
  have h12Pos : (0 : F) < n12 := m164_natF_succ_pos 11
  have h12Ne : n12 ≠ 0 := ne_of_gt h12Pos
  have h3Pos : (0 : F) < 3 := three_pos
  have h3Ne : (3 : F) ≠ 0 := ne_of_gt h3Pos
  have h4Ne : (4 : F) ≠ 0 := four_ne_zero
  have hNat1 : (m164_natF 1 : F) = 1 := zero_add 1
  have hNat2 : (m164_natF 2 : F) = 2 := by
    show ((0 : F) + 1) + 1 = 1 + 1; rw [zero_add]
  have hNat3 : (m164_natF 3 : F) = 3 := by
    show (((0 : F) + 1) + 1) + 1 = (1 + 1) + 1; rw [zero_add]
  have hNat4 : (m164_natF 4 : F) = 4 := by
    show ((((0 : F) + 1) + 1) + 1) + 1 = (1 + 1) + (1 + 1)
    rw [zero_add, add_assoc (1 + 1) 1 1]

  have hMonoLin1 : m164_IsPassiveMonotoneBranch (m164_linBranch (1 : F)) :=
    m164_linBranch_is_passive_monotone OrderedField.zero_lt_one

  have hMonoA0 : m164_IsPassiveMonotoneBranch (m164_smoothNArmA0 (F := F)) :=
    (m164_cubic_and_quintic_polynomial_passive_monotone_branches
      2 (m164_natF 90) 0 two_pos (le_of_lt (m164_natF_succ_pos 89)) (le_refl 0)).2.2

  have hMonoB0 : m164_IsPassiveMonotoneBranch (m164_smoothNArmB0 (F := F)) :=
    (m164_cubic_and_quintic_polynomial_passive_monotone_branches
      (m164_natF 67 / 4) 0 (m164_natF 64)
      (div_pos (m164_natF_succ_pos 66) four_pos) (le_refl 0)
      (le_of_lt (m164_natF_succ_pos 63))).2.2

  have h3x4 : (3 : F) * 4 = n12 := by
    unfold n12
    rw [← hNat3, ← hNat4, ← m164_natF_mul 3 4]
  have h4x3 : (4 : F) * 3 = n12 := by rw [mul_comm 4 3, h3x4]

  have hDiv3To12 : ∀ x : F, x / 3 = (x * 4) / n12 := by
    intro x
    calc
      x / 3 = (x / 3) * ((4 : F) / 4) := by
        rw [m164_div_eq_of_mul_eq h4Ne (mul_one 4), mul_one]
      _ = (x * 4) / ((3 : F) * 4) := m164_div_mul_div x 4 h3Ne h4Ne
      _ = (x * 4) / n12 := by rw [h3x4]

  have hDiv4To12 : ∀ y : F, y / 4 = (y * 3) / n12 := by
    intro y
    calc
      y / 4 = (y / 4) * ((3 : F) / 3) := by
        rw [m164_div_eq_of_mul_eq h3Ne (mul_one 3), mul_one]
      _ = (y * 3) / ((4 : F) * 3) := m164_div_mul_div y 3 h4Ne h3Ne
      _ = (y * 3) / n12 := by rw [h4x3]

  have hVAB1 : (1 : F) / 3 - (1 : F) / 4 = (1 : F) / n12 := by
    rw [hDiv3To12 1, hDiv4To12 1, one_mul, one_mul, m164_div_sub_div_same,
        ← hNat4, ← hNat3, m164_natF_sub 3 1, hNat1]

  have hVAB2 : (2 : F) / 3 - (3 : F) / 4 = -((1 : F) / n12) := by
    rw [hDiv3To12 2, hDiv4To12 3]
    have h2x4 : (2 : F) * 4 = m164_natF 8 := by rw [← hNat2, ← hNat4, ← m164_natF_mul 2 4]
    have h3x3 : (3 : F) * 3 = m164_natF 9 := by rw [← hNat3, ← m164_natF_mul 3 3]
    rw [h2x4, h3x3]
    calc
      m164_natF 8 / n12 - m164_natF 9 / n12
        = -(m164_natF 9 / n12 - m164_natF 8 / n12) := (neg_sub _ _).symm
      _ = -((m164_natF 9 - m164_natF 8) / n12) := by rw [m164_div_sub_div_same]
      _ = -((1 : F) / n12) := by rw [m164_natF_sub 8 1, hNat1]

  have hVAB3 : (4 : F) / 3 - m164_natF 5 / 4 = (1 : F) / n12 := by
    rw [hDiv3To12 4, hDiv4To12 (m164_natF 5)]
    have h4x4 : (4 : F) * 4 = m164_natF 16 := by rw [← hNat4, ← m164_natF_mul 4 4]
    have h5x3 : m164_natF 5 * (3 : F) = m164_natF 15 := by rw [← hNat3, ← m164_natF_mul 5 3]
    rw [h4x4, h5x3, m164_div_sub_div_same, m164_natF_sub 15 1, hNat1]

  have hEvalA0 : ∀ k : F,
      m164_smoothNArmA0 (k / 3) = (2 * k + m164_natF 10 * (k * sq k)) / 3 := by
    intro k
    unfold m164_smoothNArmA0 m164_polyBranch135
    rw [zero_mul, add_zero]
    have hCube3 : (k / 3) * sq (k / 3) = (k * sq k) / m164_natF 27 := by
      unfold sq
      rw [m164_div_mul_div k k h3Ne h3Ne,
          m164_div_mul_div k (k * k) h3Ne (mul_ne_zero h3Ne h3Ne)]
      have h333 : (3 : F) * (3 * 3) = m164_natF 27 := by
        rw [← hNat3, ← m164_natF_mul 3 3, ← m164_natF_mul 3 9]
      rw [h333]
    rw [hCube3]
    have h27Ne : (m164_natF 27 : F) ≠ 0 := ne_of_gt (m164_natF_succ_pos 26)
    have h90div27 : m164_natF 90 * ((k * sq k) / m164_natF 27) =
        (m164_natF 10 * (k * sq k)) / 3 := by
      apply (eq_div_iff_mul_eq h3Ne).mpr
      calc
        (3 : F) * (m164_natF 90 * ((k * sq k) / m164_natF 27))
          = (m164_natF 10 * (m164_natF 3 * m164_natF 9)) * ((k * sq k) / m164_natF 27) := by
              have h90 : (m164_natF 90 : F) = m164_natF 10 * m164_natF 9 := m164_natF_mul 10 9
              rw [← hNat3, ← mul_assoc (m164_natF 3) (m164_natF 90) _,
                  h90, ← mul_assoc (m164_natF 3) (m164_natF 10) (m164_natF 9),
                  mul_comm (m164_natF 3) (m164_natF 10),
                  mul_assoc (m164_natF 10) (m164_natF 3) (m164_natF 9)]
        _ = m164_natF 10 * (m164_natF 27 * ((k * sq k) / m164_natF 27)) := by
              rw [← m164_natF_mul 3 9, mul_assoc (m164_natF 10) (m164_natF 27) _]
        _ = m164_natF 10 * (k * sq k) := by rw [mul_div_cancel_left _ h27Ne]
    have h2k : (2 : F) * (k / 3) = (2 * k) / 3 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    rw [h2k, h90div27, m164_div_add_div_same]

  have hEvalB0 : ∀ m : F,
      m164_smoothNArmB0 (m / 4) = (m164_natF 67 * m + m * sq (sq m)) / m164_natF 16 := by
    intro m
    unfold m164_smoothNArmB0 m164_polyBranch135
    rw [zero_mul, add_zero]
    have h16Ne : (m164_natF 16 : F) ≠ 0 := ne_of_gt (m164_natF_succ_pos 15)
    have h64Ne : (m164_natF 64 : F) ≠ 0 := ne_of_gt (m164_natF_succ_pos 63)
    have h4x4 : (4 : F) * 4 = m164_natF 16 := by rw [← hNat4, ← m164_natF_mul 4 4]
    have h16x4 : m164_natF 16 * (4 : F) = m164_natF 64 := by rw [← hNat4, ← m164_natF_mul 16 4]
    have hLin : (m164_natF 67 / 4) * (m / 4) = (m164_natF 67 * m) / m164_natF 16 := by
      rw [m164_div_mul_div (m164_natF 67) m h4Ne h4Ne, h4x4]
    have hSq4 : sq (m / 4) = sq m / m164_natF 16 := by
      unfold sq
      rw [m164_div_mul_div m m h4Ne h4Ne, h4x4]
    have hSqSq4 : sq (sq (m / 4)) = sq (sq m) / (m164_natF 16 * m164_natF 16) := by
      rw [hSq4]
      unfold sq
      exact m164_div_mul_div (m * m) (m * m) h16Ne h16Ne
    have hQuin4 : m164_natF 64 * ((m / 4) * sq (sq (m / 4))) =
        (m * sq (sq m)) / m164_natF 16 := by
      rw [hSqSq4, m164_div_mul_div m (sq (sq m)) h4Ne (mul_ne_zero h16Ne h16Ne)]
      have hDen : (4 : F) * (m164_natF 16 * m164_natF 16) = m164_natF 64 * m164_natF 16 := by
        rw [← mul_assoc 4 (m164_natF 16) (m164_natF 16), mul_comm 4 (m164_natF 16), h16x4]
      rw [hDen]
      apply (eq_div_iff_mul_eq h16Ne).mpr
      calc
        m164_natF 16 * (m164_natF 64 * ((m * sq (sq m)) / (m164_natF 64 * m164_natF 16)))
          = (m164_natF 64 * m164_natF 16) * ((m * sq (sq m)) / (m164_natF 64 * m164_natF 16)) := by
              rw [← mul_assoc (m164_natF 16) (m164_natF 64) _,
                  mul_comm (m164_natF 16) (m164_natF 64)]
        _ = m * sq (sq m) := mul_div_cancel_left _ (mul_ne_zero h64Ne h16Ne)
    rw [hLin, hQuin4, m164_div_add_div_same]

  have hiA_1 : m164_smoothNArmA0 ((1 : F) / 3) = m164_natF 4 := by
    rw [hEvalA0 1]
    unfold sq
    rw [mul_one, mul_one, mul_one, mul_one, ← hNat2, ← m164_natF_add 2 10]
    apply m164_div_eq_of_mul_eq h3Ne
    rw [← hNat3, ← m164_natF_mul 3 4]

  have hiA_2 : m164_smoothNArmA0 ((2 : F) / 3) = m164_natF 28 := by
    rw [hEvalA0 2]
    unfold sq
    rw [← hNat2, ← m164_natF_mul 2 2, ← m164_natF_mul 2 4, ← m164_natF_mul 10 8,
        ← m164_natF_add 4 80]
    apply m164_div_eq_of_mul_eq h3Ne
    rw [← hNat3, ← m164_natF_mul 3 28]

  have hiA_3 : m164_smoothNArmA0 ((4 : F) / 3) = m164_natF 12 * m164_natF 18 := by
    rw [hEvalA0 4]
    unfold sq
    rw [← hNat2, ← hNat4, ← m164_natF_mul 2 4, ← m164_natF_mul 4 4, ← m164_natF_mul 4 16]
    have hNum648 : m164_natF 8 + m164_natF 10 * m164_natF 64 =
        (3 : F) * (m164_natF 12 * m164_natF 18) := by
      have h64 : (m164_natF 64 : F) = m164_natF 8 * m164_natF 8 := m164_natF_mul 8 8
      rw [h64, ← mul_assoc (m164_natF 10) (m164_natF 8) (m164_natF 8),
          mul_comm (m164_natF 10) (m164_natF 8),
          mul_assoc (m164_natF 8) (m164_natF 10) (m164_natF 8), ← m164_natF_mul 10 8]
      calc
        m164_natF 8 + m164_natF 8 * m164_natF 80
          = m164_natF 8 * m164_natF 1 + m164_natF 8 * m164_natF 80 := by
              rw [hNat1, mul_one]
        _ = m164_natF 8 * m164_natF 81 := by rw [← mul_add, ← m164_natF_add 1 80]
        _ = (m164_natF 4 * m164_natF 2) * (m164_natF 3 * (m164_natF 3 * m164_natF 9)) := by
              rw [← m164_natF_mul 4 2, ← m164_natF_mul 3 9, ← m164_natF_mul 3 27]
        _ = m164_natF 3 * ((m164_natF 4 * m164_natF 3) * (m164_natF 2 * m164_natF 9)) := by
              rw [mul_mul_mul_comm (m164_natF 4) (m164_natF 2) (m164_natF 3) (m164_natF 3 * m164_natF 9),
                  mul_comm (m164_natF 4 * m164_natF 3) _,
                  ← mul_assoc (m164_natF 2) (m164_natF 3) (m164_natF 9),
                  mul_comm (m164_natF 2) (m164_natF 3),
                  mul_assoc (m164_natF 3) (m164_natF 2) (m164_natF 9),
                  mul_assoc (m164_natF 3) (m164_natF 2 * m164_natF 9) (m164_natF 4 * m164_natF 3),
                  mul_comm (m164_natF 2 * m164_natF 9) (m164_natF 4 * m164_natF 3)]
        _ = (3 : F) * (m164_natF 12 * m164_natF 18) := by
              rw [← m164_natF_mul 4 3, ← m164_natF_mul 2 9, hNat3]
    rw [hNum648]
    exact m164_div_eq_of_mul_eq h3Ne rfl

  have h16Ne : (m164_natF 16 : F) ≠ 0 := ne_of_gt (m164_natF_succ_pos 15)
  have hCancel4_16 : ∀ x : F, (m164_natF 4 * x) / m164_natF 16 = x / 4 := by
    intro x
    apply m164_div_eq_of_mul_eq h16Ne
    calc
      m164_natF 16 * (x / 4) = (m164_natF 4 * (4 : F)) * (x / 4) := by
        rw [← hNat4, ← m164_natF_mul 4 4]
      _ = m164_natF 4 * ((4 : F) * (x / 4)) := mul_assoc _ _ _
      _ = m164_natF 4 * x := by rw [mul_div_cancel_left x h4Ne]

  have hiB_1 : m164_smoothNArmB0 ((1 : F) / 4) = m164_natF 17 / 4 := by
    rw [hEvalB0 1]
    unfold sq
    have h68 : (m164_natF 68 : F) = m164_natF 4 * m164_natF 17 := m164_natF_mul 4 17
    rw [mul_one, mul_one, mul_one, mul_one, ← hNat1, ← m164_natF_add 67 1,
        h68, hCancel4_16]

  have hiB_2 : m164_smoothNArmB0 ((3 : F) / 4) = m164_natF 111 / 4 := by
    rw [hEvalB0 3]
    unfold sq
    rw [← hNat3, ← m164_natF_mul 3 3, ← m164_natF_mul 9 9]
    have h444 : (m164_natF 67 : F) * m164_natF 3 + m164_natF 3 * m164_natF 81 =
        m164_natF 4 * m164_natF 111 := by
      have h67p81 : (m164_natF 67 : F) + m164_natF 81 = m164_natF 4 * m164_natF 37 := by
        have h67 : (m164_natF 67 : F) = m164_natF 64 + m164_natF 3 := m164_natF_add 64 3
        have h81 : (m164_natF 81 : F) = m164_natF 1 + m164_natF 80 := m164_natF_add 1 80
        have h64 : (m164_natF 64 : F) = m164_natF 4 * m164_natF 16 := m164_natF_mul 4 16
        have h84 : (m164_natF 84 : F) = m164_natF 4 * m164_natF 21 := m164_natF_mul 4 21
        rw [h67, h81, add_assoc (m164_natF 64) (m164_natF 3) (m164_natF 1 + m164_natF 80),
            ← add_assoc (m164_natF 3) (m164_natF 1) (m164_natF 80), ← m164_natF_add 3 1,
            ← m164_natF_add 4 80, h64, h84, ← mul_add, ← m164_natF_add 16 21]
      rw [mul_comm (m164_natF 67) (m164_natF 3), ← mul_add, h67p81,
          ← mul_assoc (m164_natF 3) (m164_natF 4) (m164_natF 37),
          mul_comm (m164_natF 3) (m164_natF 4),
          mul_assoc (m164_natF 4) (m164_natF 3) (m164_natF 37), ← m164_natF_mul 3 37]
    rw [h444, hCancel4_16]

  have hiB_3 : m164_smoothNArmB0 ((m164_natF 5 : F) / 4) =
      ((m164_natF 5 : F) * (m164_natF 100 + m164_natF 73)) / 4 := by
    rw [hEvalB0 (m164_natF 5 : F)]
    unfold sq
    rw [← m164_natF_mul 5 5]
    have hFactor4 : (m164_natF 67 : F) * m164_natF 5 + m164_natF 5 * (m164_natF 25 * m164_natF 25) =
        m164_natF 4 * (m164_natF 5 * (m164_natF 100 + m164_natF 73)) := by
      have hInner : (m164_natF 67 : F) + m164_natF 25 * m164_natF 25 =
          m164_natF 4 * (m164_natF 100 + m164_natF 73) := by
        have h25 : (m164_natF 25 : F) = m164_natF 24 + m164_natF 1 := m164_natF_add 24 1
        have h25x24 : (m164_natF 25 : F) * m164_natF 24 =
            m164_natF 4 * (m164_natF 25 * m164_natF 6) := by
          have h24 : (m164_natF 24 : F) = m164_natF 4 * m164_natF 6 := m164_natF_mul 4 6
          rw [h24, ← mul_assoc (m164_natF 25) (m164_natF 4) (m164_natF 6),
              mul_comm (m164_natF 25) (m164_natF 4), mul_assoc]
        calc
          m164_natF 67 + m164_natF 25 * m164_natF 25
            = m164_natF 67 + (m164_natF 25 * m164_natF 24 + m164_natF 25) := by
                rw [h25, mul_add (m164_natF 24 + m164_natF 1) (m164_natF 24) (m164_natF 1),
                    ← h25, hNat1, mul_one]
          _ = (m164_natF 67 + m164_natF 25) + m164_natF 25 * m164_natF 24 := by
                rw [add_comm (m164_natF 25 * m164_natF 24) (m164_natF 25), ← add_assoc]
          _ = m164_natF 4 * m164_natF 23 + m164_natF 4 * (m164_natF 25 * m164_natF 6) := by
                rw [← m164_natF_add 67 25, ← m164_natF_mul 4 23, h25x24]
          _ = m164_natF 4 * (m164_natF 23 + m164_natF 25 * m164_natF 6) := by rw [← mul_add]
          _ = m164_natF 4 * (m164_natF 100 + m164_natF 73) := by
                have h150 : (m164_natF 25 : F) * m164_natF 6 = m164_natF 100 + m164_natF 50 := by
                  have h6 : (m164_natF 6 : F) = m164_natF 4 + m164_natF 2 := m164_natF_add 4 2
                  rw [h6, mul_add, ← m164_natF_mul 25 4, ← m164_natF_mul 25 2]
                rw [h150, add_comm (m164_natF 23) _, add_assoc, ← m164_natF_add 50 23]
      calc
        m164_natF 67 * m164_natF 5 + m164_natF 5 * (m164_natF 25 * m164_natF 25)
          = m164_natF 5 * (m164_natF 67 + m164_natF 25 * m164_natF 25) := by
              rw [mul_comm (m164_natF 67) (m164_natF 5), ← mul_add]
        _ = m164_natF 5 * (m164_natF 4 * (m164_natF 100 + m164_natF 73)) := by rw [hInner]
        _ = m164_natF 4 * (m164_natF 5 * (m164_natF 100 + m164_natF 73)) := by
              rw [← mul_assoc, mul_comm (m164_natF 5) (m164_natF 4), mul_assoc]
    rw [hFactor4, hCancel4_16]

  have hCheckA : ∀ (ia va vb vs : F),
      (ia + va) + va = vb + vs → (ia + (va - vb)) - (vs - va) = 0 := by
    intro ia va vb vs hSum
    apply sub_eq_zero_iff.mpr
    apply add_right_cancel (c := vb + va)
    calc
      (ia + (va - vb)) + (vb + va)
        = (ia + ((va - vb) + vb)) + va := by
            rw [← add_assoc (ia + (va - vb)) vb va, add_assoc ia (va - vb) vb]
      _ = (ia + va) + va := by rw [sub_add_cancel]
      _ = vb + vs := hSum
      _ = vb + ((vs - va) + va) := by rw [sub_add_cancel]
      _ = ((vs - va) + vb) + va := by rw [← add_assoc vb (vs - va) va, add_comm vb (vs - va)]
      _ = (vs - va) + (vb + va) := add_assoc _ _ _

  have hCheckB : ∀ (ib va vb vs : F),
      (ib + vb) + vb = va + vs → (ib - (va - vb)) - (vs - vb) = 0 := by
    intro ib va vb vs hSum
    apply sub_eq_zero_iff.mpr
    apply add_right_cancel (c := va + vb)
    calc
      (ib - (va - vb)) + (va + vb)
        = ((ib + (vb - va)) + va) + vb := by
            rw [sub_eq_add_neg ib (va - vb), neg_sub va vb, ← add_assoc]
      _ = (ib + ((vb - va) + va)) + vb := by rw [add_assoc ib (vb - va) va]
      _ = (ib + vb) + vb := by rw [sub_add_cancel]
      _ = va + vs := hSum
      _ = va + ((vs - vb) + vb) := by rw [sub_add_cancel]
      _ = ((vs - vb) + va) + vb := by rw [← add_assoc va (vs - vb) vb, add_comm va (vs - vb)]
      _ = (vs - vb) + (va + vb) := add_assoc _ _ _

  have hIntTo12 : ∀ x : F, x = (x * n12) / n12 := by
    intro x
    exact (mul_div_cancel_right x h12Ne).symm

  have hS0A : (m164_smoothNArmA0 (0 : F) + ((0 : F) - 0)) - (0 - 0) = 0 := by
    rw [hMonoA0.zero_at_zero, sub_self, add_zero, sub_self]
  have hS0B : (m164_smoothNArmB0 (0 : F) - ((0 : F) - 0)) - (0 - 0) = 0 := by
    rw [hMonoB0.zero_at_zero, sub_self, sub_self, sub_self]

  have hS1A : (m164_smoothNArmA0 ((1 : F) / 3) + ((1 : F) / 3 - (1 : F) / 4)) -
      (m164_natF 53 / n12 - (1 : F) / 3) = 0 := by
    rw [hiA_1]
    apply hCheckA
    rw [hIntTo12 (m164_natF 4), hDiv3To12 1, hDiv4To12 1, one_mul, one_mul,
        m164_div_add_div_same, m164_div_add_div_same, m164_div_add_div_same]
    unfold n12
    rw [← hNat4, ← hNat3, ← m164_natF_mul 4 12, ← m164_natF_add 48 4,
        ← m164_natF_add 52 4, ← m164_natF_add 3 53]

  have hS1B : (m164_smoothNArmB0 ((1 : F) / 4) - ((1 : F) / 3 - (1 : F) / 4)) -
      (m164_natF 53 / n12 - (1 : F) / 4) = 0 := by
    rw [hiB_1]
    apply hCheckB
    rw [hDiv4To12 (m164_natF 17), hDiv4To12 1, hDiv3To12 1, one_mul, one_mul,
        m164_div_add_div_same, m164_div_add_div_same, m164_div_add_div_same]
    rw [← hNat3, ← hNat4, ← m164_natF_mul 17 3, ← m164_natF_add 51 3,
        ← m164_natF_add 54 3, ← m164_natF_add 4 53]

  have hS2A : (m164_smoothNArmA0 ((2 : F) / 3) + ((2 : F) / 3 - (3 : F) / 4)) -
      (n343 / n12 - (2 : F) / 3) = 0 := by
    rw [hiA_2]
    apply hCheckA
    rw [hIntTo12 (m164_natF 28), hDiv3To12 2, hDiv4To12 3,
        m164_div_add_div_same, m164_div_add_div_same, m164_div_add_div_same]
    have hEq352 : (m164_natF 28 * n12 + (2 : F) * 4) + (2 : F) * 4 = (3 : F) * 3 + n343 := by
      unfold n12 n343
      rw [← hNat2, ← hNat3, ← hNat4, ← m164_natF_mul 2 4, ← m164_natF_mul 3 3,
          add_assoc (m164_natF 28 * m164_natF 12) (m164_natF 8) (m164_natF 8),
          ← m164_natF_add 8 8]
      have h28x12 : (m164_natF 28 : F) * m164_natF 12 = m164_natF 7 * m164_natF 48 := by
        have h28 : (m164_natF 28 : F) = m164_natF 7 * m164_natF 4 := m164_natF_mul 7 4
        rw [h28, mul_assoc, ← m164_natF_mul 4 12]
      have h16 : (m164_natF 16 : F) = m164_natF 7 + m164_natF 9 := m164_natF_add 7 9
      have h49 : (m164_natF 49 : F) = m164_natF 48 + m164_natF 1 := m164_natF_add 48 1
      rw [h28x12, h16, ← add_assoc, h49, mul_add (m164_natF 7) (m164_natF 48) (m164_natF 1),
          hNat1, mul_one, add_comm (m164_natF 7 * m164_natF 48 + m164_natF 7) (m164_natF 9)]
    rw [hEq352]

  have hS2B : (m164_smoothNArmB0 ((3 : F) / 4) - ((2 : F) / 3 - (3 : F) / 4)) -
      (n343 / n12 - (3 : F) / 4) = 0 := by
    rw [hiB_2]
    apply hCheckB
    rw [hDiv4To12 (m164_natF 111), hDiv4To12 3, hDiv3To12 2,
        m164_div_add_div_same, m164_div_add_div_same, m164_div_add_div_same]
    have hEq351 : (m164_natF 111 * (3 : F) + (3 : F) * 3) + (3 : F) * 3 = (2 : F) * 4 + n343 := by
      unfold n343
      rw [← hNat2, ← hNat3, ← hNat4, ← m164_natF_mul 3 3, ← m164_natF_mul 2 4,
          add_assoc (m164_natF 111 * m164_natF 3) (m164_natF 9) (m164_natF 9),
          ← m164_natF_add 9 9]
      have h49 : (m164_natF 49 : F) = m164_natF 48 + m164_natF 1 := m164_natF_add 48 1
      have h7x48 : (m164_natF 7 : F) * m164_natF 48 = m164_natF 111 * m164_natF 3 + m164_natF 3 := by
        have h48 : (m164_natF 48 : F) = m164_natF 16 * m164_natF 3 := m164_natF_mul 16 3
        have h112 : (m164_natF 112 : F) = m164_natF 111 + m164_natF 1 := m164_natF_add 111 1
        rw [h48, ← mul_assoc, ← m164_natF_mul 7 16, h112, add_mul, hNat1, one_mul]
      rw [h49, mul_add (m164_natF 7) (m164_natF 48) (m164_natF 1), hNat1, mul_one, h7x48,
          add_assoc (m164_natF 111 * m164_natF 3) (m164_natF 3) (m164_natF 7),
          ← m164_natF_add 3 7,
          add_comm (m164_natF 8) (m164_natF 111 * m164_natF 3 + m164_natF 10),
          add_assoc, ← m164_natF_add 10 8]
    rw [hEq351]

  have hS3A : (m164_smoothNArmA0 ((4 : F) / 3) + ((4 : F) / 3 - m164_natF 5 / 4)) -
      (n2609 / n12 - (4 : F) / 3) = 0 := by
    rw [hiA_3]
    apply hCheckA
    rw [hIntTo12 (m164_natF 12 * m164_natF 18), hDiv3To12 4, hDiv4To12 (m164_natF 5),
        m164_div_add_div_same, m164_div_add_div_same, m164_div_add_div_same]
    have hEq2624 : ((m164_natF 12 * m164_natF 18) * n12 + (4 : F) * 4) + (4 : F) * 4 =
        m164_natF 5 * (3 : F) + n2609 := by
      unfold n12 n2609
      rw [← hNat3, ← hNat4, ← m164_natF_mul 4 4, ← m164_natF_mul 5 3,
          add_assoc ((m164_natF 12 * m164_natF 18) * m164_natF 12) (m164_natF 16) (m164_natF 16)]
      have hL64x41 : ((m164_natF 12 : F) * m164_natF 18) * m164_natF 12 + (m164_natF 16 + m164_natF 16) =
          m164_natF 64 * m164_natF 41 := by
        have h12a : (m164_natF 12 : F) = m164_natF 4 * m164_natF 3 := m164_natF_mul 4 3
        have hRearr : (((m164_natF 4 : F) * m164_natF 3) * m164_natF 18) * (m164_natF 4 * m164_natF 3) =
            m164_natF 16 * (m164_natF 9 * m164_natF 18) := by
          calc
            ((m164_natF 4 * m164_natF 3) * m164_natF 18) * (m164_natF 4 * m164_natF 3)
              = ((m164_natF 4 * m164_natF 3) * (m164_natF 4 * m164_natF 3)) * m164_natF 18 := by
                  rw [mul_assoc (m164_natF 4 * m164_natF 3) (m164_natF 18) _,
                      mul_comm (m164_natF 18) (m164_natF 4 * m164_natF 3), ← mul_assoc]
            _ = ((m164_natF 4 * m164_natF 4) * (m164_natF 3 * m164_natF 3)) * m164_natF 18 := by
                  rw [mul_mul_mul_comm (m164_natF 4) (m164_natF 3) (m164_natF 4) (m164_natF 3)]
            _ = m164_natF 16 * (m164_natF 9 * m164_natF 18) := by
                  rw [← m164_natF_mul 4 4, ← m164_natF_mul 3 3, mul_assoc]
        have h9x18p2 : (m164_natF 9 : F) * m164_natF 18 + m164_natF 2 = m164_natF 4 * m164_natF 41 := by
          have h18 : (m164_natF 18 : F) = m164_natF 2 * m164_natF 9 := m164_natF_mul 2 9
          rw [h18, ← mul_assoc, mul_comm (m164_natF 9) (m164_natF 2), mul_assoc,
              ← m164_natF_mul 9 9]
          calc
            m164_natF 2 * m164_natF 81 + m164_natF 2
              = m164_natF 2 * m164_natF 81 + m164_natF 2 * m164_natF 1 := by
                  rw [hNat1, mul_one]
            _ = m164_natF 2 * m164_natF 82 := by rw [← mul_add, ← m164_natF_add 81 1]
            _ = m164_natF 4 * m164_natF 41 := by
                  have h82 : (m164_natF 82 : F) = m164_natF 2 * m164_natF 41 := m164_natF_mul 2 41
                  rw [h82, ← mul_assoc, ← m164_natF_mul 2 2]
        have h16p16 : (m164_natF 16 : F) + m164_natF 16 = m164_natF 16 * m164_natF 2 := by
          rw [← m164_natF_add 16 16, ← m164_natF_mul 16 2]
        rw [h12a, hRearr, h16p16, ← mul_add, h9x18p2, ← mul_assoc, ← m164_natF_mul 16 4]
      have hR64x41 : (m164_natF 15 : F) + (m164_natF 50 * m164_natF 52 + m164_natF 9) =
          m164_natF 64 * m164_natF 41 := by
        rw [add_comm (m164_natF 50 * m164_natF 52) (m164_natF 9),
            ← add_assoc (m164_natF 15) (m164_natF 9) _, ← m164_natF_add 15 9]
        have h50x52 : (m164_natF 50 : F) * m164_natF 52 =
            m164_natF 8 * (m164_natF 25 * m164_natF 13) := by
          have h50 : (m164_natF 50 : F) = m164_natF 2 * m164_natF 25 := m164_natF_mul 2 25
          have h52 : (m164_natF 52 : F) = m164_natF 4 * m164_natF 13 := m164_natF_mul 4 13
          rw [h50, h52, mul_mul_mul_comm (m164_natF 2) (m164_natF 25) (m164_natF 4) (m164_natF 13),
              ← m164_natF_mul 2 4]
        have h24 : (m164_natF 24 : F) = m164_natF 8 * m164_natF 3 := m164_natF_mul 8 3
        have h25x13p3 : (m164_natF 3 : F) + m164_natF 25 * m164_natF 13 =
            m164_natF 8 * m164_natF 41 := by
          have h13 : (m164_natF 13 : F) = m164_natF 12 + m164_natF 1 := m164_natF_add 12 1
          have h25x12 : (m164_natF 25 : F) * m164_natF 12 =
              m164_natF 4 * m164_natF 75 := by
            have h12 : (m164_natF 12 : F) = m164_natF 4 * m164_natF 3 := m164_natF_mul 4 3
            rw [h12, ← mul_assoc, mul_comm (m164_natF 25) (m164_natF 4),
                mul_assoc, ← m164_natF_mul 25 3]
          have h28 : (m164_natF 28 : F) = m164_natF 4 * m164_natF 7 := m164_natF_mul 4 7
          have h82 : (m164_natF 82 : F) = m164_natF 2 * m164_natF 41 := m164_natF_mul 2 41
          rw [h13, mul_add, hNat1, mul_one, h25x12,
              add_comm (m164_natF 4 * m164_natF 75) (m164_natF 25),
              ← add_assoc (m164_natF 3) (m164_natF 25) _, ← m164_natF_add 3 25,
              h28, ← mul_add, ← m164_natF_add 7 75,
              h82, ← mul_assoc, ← m164_natF_mul 4 2]
        rw [h24, h50x52, ← mul_add, h25x13p3, ← mul_assoc, ← m164_natF_mul 8 8]
      rw [hL64x41, hR64x41]
    rw [hEq2624]

  have hS3B : (m164_smoothNArmB0 (m164_natF 5 / 4) - ((4 : F) / 3 - m164_natF 5 / 4)) -
      (n2609 / n12 - m164_natF 5 / 4) = 0 := by
    rw [hiB_3]
    apply hCheckB
    rw [hDiv4To12 (m164_natF 5 * (m164_natF 100 + m164_natF 73)),
        hDiv4To12 (m164_natF 5), hDiv3To12 4,
        m164_div_add_div_same, m164_div_add_div_same, m164_div_add_div_same]
    have hEq2625 : (((m164_natF 5 * (m164_natF 100 + m164_natF 73)) * (3 : F) +
        m164_natF 5 * (3 : F)) + m164_natF 5 * (3 : F)) = (4 : F) * 4 + n2609 := by
      unfold n2609
      rw [← hNat3, ← hNat4, ← m164_natF_mul 4 4, ← m164_natF_mul 5 3,
          add_assoc _ (m164_natF 15) (m164_natF 15)]
      have hL2625 : ((m164_natF 5 : F) * (m164_natF 100 + m164_natF 73)) * m164_natF 3 +
          (m164_natF 15 + m164_natF 15) = m164_natF 15 * (m164_natF 100 + m164_natF 75) := by
        have hRearr : ((m164_natF 5 : F) * (m164_natF 100 + m164_natF 73)) * m164_natF 3 =
            m164_natF 15 * (m164_natF 100 + m164_natF 73) := by
          rw [mul_comm _ (m164_natF 3), ← mul_assoc, mul_comm (m164_natF 3) (m164_natF 5),
              ← m164_natF_mul 5 3]
        have h30 : (m164_natF 15 : F) + m164_natF 15 = m164_natF 15 * m164_natF 2 := by
          rw [← m164_natF_add 15 15, ← m164_natF_mul 15 2]
        rw [hRearr, h30, ← mul_add, add_assoc (m164_natF 100) (m164_natF 73) (m164_natF 2),
            ← m164_natF_add 73 2]
      have hR2625 : (m164_natF 16 : F) + (m164_natF 50 * m164_natF 52 + m164_natF 9) =
          m164_natF 15 * (m164_natF 100 + m164_natF 75) := by
        rw [add_comm (m164_natF 50 * m164_natF 52) (m164_natF 9),
            ← add_assoc (m164_natF 16) (m164_natF 9) _, ← m164_natF_add 16 9]
        have h50 : (m164_natF 50 : F) = m164_natF 25 * m164_natF 2 := m164_natF_mul 25 2
        calc
          m164_natF 25 + m164_natF 50 * m164_natF 52
            = m164_natF 25 * m164_natF 1 + m164_natF 25 * m164_natF 104 := by
                rw [hNat1, mul_one,
                    h50, mul_assoc (m164_natF 25) (m164_natF 2) (m164_natF 52),
                    ← m164_natF_mul 2 52]
          _ = m164_natF 25 * m164_natF 105 := by rw [← mul_add, ← m164_natF_add 1 104]
          _ = (m164_natF 5 * m164_natF 5) * (m164_natF 3 * m164_natF 35) := by
                rw [← m164_natF_mul 5 5, ← m164_natF_mul 3 35]
          _ = m164_natF 15 * (m164_natF 5 * m164_natF 35) := by
                rw [mul_mul_mul_comm (m164_natF 5) (m164_natF 5) (m164_natF 3) (m164_natF 35),
                    ← m164_natF_mul 5 3]
          _ = m164_natF 15 * (m164_natF 100 + m164_natF 75) := by
                have h35 : (m164_natF 35 : F) = m164_natF 20 + m164_natF 15 := m164_natF_add 20 15
                rw [h35, mul_add (m164_natF 5) (m164_natF 20) (m164_natF 15),
                    ← m164_natF_mul 5 20, ← m164_natF_mul 5 15]
      rw [hL2625, hR2625]
    rw [hEq2625]

  have hVsOrder : (0 : F) < m164_natF 53 / n12 ∧
      m164_natF 53 / n12 < n343 / n12 ∧ n343 / n12 < n2609 / n12 := by
    refine ⟨div_pos (m164_natF_succ_pos 52) h12Pos, ?_, ?_⟩
    · apply m164_div_lt_div_of_pos _ h12Pos
      apply lt_of_sub_pos
      unfold n343
      have hSub1 : (m164_natF 7 : F) * m164_natF 49 - m164_natF 53 =
          m164_natF 7 * m164_natF 40 + m164_natF 10 := by
        have h49 : (m164_natF 49 : F) = m164_natF 40 + m164_natF 9 := m164_natF_add 40 9
        rw [h49, mul_add, ← m164_natF_mul 7 9, sub_eq_add_neg, add_assoc,
            ← sub_eq_add_neg (m164_natF 63) (m164_natF 53), m164_natF_sub 53 10]
      rw [hSub1]
      exact add_pos (OrderedField.mul_pos (m164_natF_succ_pos 6) (m164_natF_succ_pos 39))
        (m164_natF_succ_pos 9)
    · apply m164_div_lt_div_of_pos _ h12Pos
      apply lt_of_sub_pos
      unfold n2609 n343
      have hSub2 : ((m164_natF 50 : F) * m164_natF 52 + m164_natF 9) - m164_natF 7 * m164_natF 49 =
          (m164_natF 49 * m164_natF 45 + m164_natF 52) + m164_natF 9 := by
        have h50 : (m164_natF 50 : F) = m164_natF 49 + m164_natF 1 := m164_natF_add 49 1
        rw [h50, add_mul, hNat1, one_mul,
            add_comm (m164_natF 49 * m164_natF 52 + m164_natF 52) (m164_natF 9),
            add_comm (m164_natF 49 * m164_natF 52) (m164_natF 52),
            ← add_assoc (m164_natF 9) (m164_natF 52) _,
            sub_eq_add_neg, add_assoc (m164_natF 9 + m164_natF 52) _ _, ← sub_eq_add_neg,
            mul_comm (m164_natF 7) (m164_natF 49), ← mul_sub, m164_natF_sub 7 45,
            add_comm (m164_natF 9) (m164_natF 52),
            add_comm (m164_natF 52 + m164_natF 9) (m164_natF 49 * m164_natF 45),
            ← add_assoc]
      rw [hSub2]
      exact add_pos
        (add_pos (OrderedField.mul_pos (m164_natF_succ_pos 48) (m164_natF_succ_pos 44))
          (m164_natF_succ_pos 51))
        (m164_natF_succ_pos 8)

  have hPos1_12 : (0 : F) < (1 : F) / n12 := div_pos OrderedField.zero_lt_one h12Pos
  have hVAB1Pos : (0 : F) < (1 : F) / 3 - (1 : F) / 4 := by rw [hVAB1]; exact hPos1_12
  have hVAB2Neg : (2 : F) / 3 - (3 : F) / 4 < 0 := by
    rw [hVAB2]
    have hSub : (0 : F) < 0 - (-((1 : F) / n12)) := by
      rw [sub_eq_add_neg, zero_add, neg_neg]; exact hPos1_12
    exact lt_of_sub_pos hSub
  have hVAB3Pos : (0 : F) < (4 : F) / 3 - m164_natF 5 / 4 := by rw [hVAB3]; exact hPos1_12

  have hGrounded12 :
      (((0 : F) < (2 : F) / 3 - (1 : F) / 3 ∧ (2 : F) / 3 - (1 : F) / 3 < n343 / n12 - m164_natF 53 / n12) ∧
       ((0 : F) < (3 : F) / 4 - (1 : F) / 4 ∧ (3 : F) / 4 - (1 : F) / 4 < n343 / n12 - m164_natF 53 / n12)) := by
    have hLinId : ∀ x : F, m164_linBranch (1 : F) x = x := one_mul
    have hK1A : (m164_smoothNArmA0 ((1 : F) / 3) + m164_linBranch 1 ((1 : F) / 3 - (1 : F) / 4)) -
        m164_linBranch 1 (m164_natF 53 / n12 - (1 : F) / 3) = 0 := by
      rw [hLinId, hLinId]; exact hS1A
    have hK1B : (m164_smoothNArmB0 ((1 : F) / 4) - m164_linBranch 1 ((1 : F) / 3 - (1 : F) / 4)) -
        m164_linBranch 1 (m164_natF 53 / n12 - (1 : F) / 4) = 0 := by
      rw [hLinId, hLinId]; exact hS1B
    have hK2A : (m164_smoothNArmA0 ((2 : F) / 3) + m164_linBranch 1 ((2 : F) / 3 - (3 : F) / 4)) -
        m164_linBranch 1 (n343 / n12 - (2 : F) / 3) = 0 := by
      rw [hLinId, hLinId]; exact hS2A
    have hK2B : (m164_smoothNArmB0 ((3 : F) / 4) - m164_linBranch 1 ((2 : F) / 3 - (3 : F) / 4)) -
        m164_linBranch 1 (n343 / n12 - (3 : F) / 4) = 0 := by
      rw [hLinId, hLinId]; exact hS2B
    exact (m164_k4_nonlinear_bridge_universal_grounded_node_monotonicity
      hMonoLin1 hMonoA0 hMonoLin1 hMonoB0 hMonoLin1
      (m164_natF 53 / n12) ((1 : F) / 3) ((1 : F) / 4)
      (n343 / n12) ((2 : F) / 3) ((3 : F) / 4)
      hK1A hK1B hK2A hK2B).2 hVsOrder.2.1

  let spTree : m164_SPNet F :=
    m164_SPNet.ser
      (m164_SPNet.par (m164_SPNet.leaf 1) (m164_SPNet.leaf 2))
      (m164_SPNet.par (m164_SPNet.leaf 3)
        (m164_SPNet.ser (m164_SPNet.leaf 4) (m164_SPNet.leaf (m164_natF 5))))
  have hSpPos : m164_spAllPos spTree :=
    ⟨⟨OrderedField.zero_lt_one, two_pos⟩, ⟨three_pos, ⟨four_pos, m164_natF_succ_pos 4⟩⟩⟩
  have hSpMono : ∀ {V1 V2 : F}, V1 < V2 → m164_spNoBackwardsOrReversal spTree (V2 - V1) :=
    fun hLt => m164_sp_forbids_backwards_walk_and_polarity_reversal spTree hSpPos hLt

  exact ⟨hMonoA0, hMonoB0, hVsOrder, ⟨hS0A, hS0B⟩,
    ⟨hS1A, hS1B, hVAB1, hVAB1Pos⟩,
    ⟨hS2A, hS2B, hVAB2, hVAB2Neg⟩,
    ⟨hS3A, hS3B, hVAB3, hVAB3Pos⟩,
    hGrounded12, hSpMono⟩

end M164PassiveMonotoneTrichotomyNFoldedBridgeModule
