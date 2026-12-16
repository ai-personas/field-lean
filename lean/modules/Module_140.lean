/-!
================================================================================
MODULE M140: EMERGENT INDUCTORLESS PASSIVE RC STEP-RESPONSE DICHOTOMY —
GROUNDED-CAPACITOR MAXIMUM PRINCIPLE VS FLOATING-CAPACITOR COMMON-GROUND
NON-MONOTONIC UNDERSHOOT, TARGET OVERSHOOT & RAIL-BOOTSTRAP DICHOTOMY
================================================================================
Constructed strictly bottom-up from raw elementary branch laws (`q = C * v`,
`i = G * dv`) and discrete nodal KCL / graph cochain incidence over an arbitrary
`OrderedField F` (`Init`-only, zero external imports, zero `simp`, zero `funext`,
zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero `sorryAx`,
zero custom `axiom`, zero `OfNat` instance declarations, and zero postulated
conservation or No-Go laws).
================================================================================
-/

section M140InductorlessRCNonMonotonicDichotomyModule

def m140_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m140_natF k + 1

structure m140_Cauer2Params (F : Type u) where
  G1 : F
  G2 : F
  C1 : F
  C2 : F
  dt : F

structure m140_Node2State (F : Type u) where
  v1 : F
  v2 : F

def m140_cauer2Denom {F : Type u} [OrderedField F] (P : m140_Cauer2Params F) : F :=
  let a1 := P.C1 / P.dt
  let a2 := P.C2 / P.dt
  ((a1 * (a2 + P.G2)) + (P.G1 * (a2 + P.G2))) + (P.G2 * a2)

def m140_cauer2Step {F : Type u} [OrderedField F]
    (P : m140_Cauer2Params F) (Vin : F) (s : m140_Node2State F) : m140_Node2State F :=
  let a1 := P.C1 / P.dt
  let a2 := P.C2 / P.dt
  let w1 := a1 * (a2 + P.G2)
  let win := P.G1 * (a2 + P.G2)
  let w2 := P.G2 * a2
  let v1' := ((w1 * s.v1 + win * Vin) + w2 * s.v2) / ((w1 + win) + w2)
  let v2' := (a2 * s.v2 + P.G2 * v1') / (a2 + P.G2)
  { v1 := v1', v2 := v2' }

def m140_cauer2Traj {F : Type u} [OrderedField F]
    (P : m140_Cauer2Params F) (Vin : F) : Nat → m140_Node2State F
  | 0 => { v1 := 0, v2 := 0 }
  | Nat.succ k => m140_cauer2Step P Vin (m140_cauer2Traj P Vin k)

structure m140_DualPathTargetParams (F : Type u) where
  Gtop : F
  Gsh  : F
  G2   : F
  C1   : F
  C2   : F
  dt   : F

def m140_dualPathDcTarget {F : Type u} [OrderedField F]
    (P : m140_DualPathTargetParams F) (Vin : F) : F :=
  (P.Gtop * Vin) / (P.Gtop + P.Gsh)

def m140_dualPathDenom {F : Type u} [OrderedField F]
    (P : m140_DualPathTargetParams F) : F :=
  let a1 := P.C1 / P.dt
  let a2 := P.C2 / P.dt
  (((a1 + P.Gtop) + P.Gsh) * (a2 + P.G2)) + (P.G2 * a2)

def m140_dualPathStep1 {F : Type u} [OrderedField F]
    (P : m140_DualPathTargetParams F) (Vin : F) : m140_Node2State F :=
  let a1 := P.C1 / P.dt
  let a2 := P.C2 / P.dt
  let D := m140_dualPathDenom P
  { v1 := (((a1 + P.Gtop) * (a2 + P.G2)) * Vin) / D,
    v2 := ((P.G2 * (a1 + P.Gtop)) * Vin) / D }

def m140_dualPathHoldStep {F : Type u} [OrderedField F]
    (P : m140_DualPathTargetParams F) (Vin : F) (s : m140_Node2State F) : m140_Node2State F :=
  let a1 := P.C1 / P.dt
  let a2 := P.C2 / P.dt
  let D := m140_dualPathDenom P
  let rA := a1 * s.v1 + P.Gtop * Vin
  let rO := a2 * s.v2
  { v1 := ((a2 + P.G2) * rA + P.G2 * rO) / D,
    v2 := (P.G2 * rA + (((a1 + P.Gtop) + P.Gsh) + P.G2) * rO) / D }

structure m140_BridgeRCParams (F : Type u) where
  Gp1 : F
  Gp2 : F
  Cp  : F
  Gm1 : F
  Gm2 : F
  Cm  : F
  dt  : F

def m140_bridgeArmDc {F : Type u} [OrderedField F] (G1 G2 Vin : F) : F :=
  (G1 * Vin) / (G1 + G2)

def m140_bridgeArmStep {F : Type u} [OrderedField F]
    (G1 G2 C dt Vin v_prev : F) : F :=
  ((C / dt) * v_prev + G1 * Vin) / (((C / dt) + G1) + G2)

def m140_symFloatingDenom {F : Type u} [OrderedField F] (a G : F) : F :=
  (a + G) * (m140_natF 3 * a + G)

structure m140_TwinTUndershootParams (F : Type u) where
  a1  : F
  G1  : F
  a2  : F
  G2  : F
  Gdc : F

def m140_twinTDenom {F : Type u} [OrderedField F] (P : m140_TwinTUndershootParams F) : F :=
  ((P.a1 + P.G1) + P.a2) * ((P.a2 + P.G2) + P.Gdc) - P.a2 * P.a2

def m140_twinTStep1 {F : Type u} [OrderedField F]
    (P : m140_TwinTUndershootParams F) (Vin : F) : m140_Node2State F :=
  let D := m140_twinTDenom P
  let rA := P.a1 * Vin
  let rO := P.Gdc * Vin
  { v1 := (((P.a2 + P.G2) + P.Gdc) * rA + P.a2 * rO) / D,
    v2 := (P.a2 * rA + ((P.a1 + P.G1) + P.a2) * rO) / D }

def m140_twinTHoldStep {F : Type u} [OrderedField F]
    (P : m140_TwinTUndershootParams F) (Vin : F) (s : m140_Node2State F) : m140_Node2State F :=
  let D := m140_twinTDenom P
  let rA := P.a1 * s.v1 + P.a2 * (s.v1 - s.v2)
  let rO := P.Gdc * Vin + P.a2 * (s.v2 - s.v1)
  { v1 := (((P.a2 + P.G2) + P.Gdc) * rA + P.a2 * rO) / D,
    v2 := (P.a2 * rA + ((P.a1 + P.G1) + P.a2) * rO) / D }

def m140_twinTDcTarget {F : Type u} [OrderedField F]
    (P : m140_TwinTUndershootParams F) (Vin : F) : F :=
  (P.Gdc * Vin) / (P.G2 + P.Gdc)

def m140_rcGraphEnergy {F : Type u} [OrderedField F] {V E : Nat}
    (G_graph : CircuitGraph V E) (C : Fin E → F) (phi : Fin V → F) : F :=
  finSum E (fun e => (C e * sq (coboundary G_graph phi e)) / 2)

def m140_rcGraphMidpointHeat {F : Type u} [OrderedField F] {V E : Nat}
    (G_graph : CircuitGraph V E) (G : Fin E → F) (dt : F) (phi0 phi1 : Fin V → F) : F :=
  dt * finSum E (fun e =>
    G e * sq ((coboundary G_graph phi1 e + coboundary G_graph phi0 e) / 2))

def m140_rcGraphMidpointCurrent {F : Type u} [OrderedField F] {V E : Nat}
    (G_graph : CircuitGraph V E) (C G : Fin E → F) (dt : F)
    (phi0 phi1 : Fin V → F) (e : Fin E) : F :=
  (C e * (coboundary G_graph phi1 e - coboundary G_graph phi0 e)) / dt +
    G e * ((coboundary G_graph phi1 e + coboundary G_graph phi0 e) / 2)

def m140_midpointPotential {F : Type u} [OrderedField F] {V : Nat}
    (phi0 phi1 : Fin V → F) (v : Fin V) : F :=
  (phi1 v + phi0 v) / 2

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC & ORDER HELPERS (0 AXIOMS)
-- ============================================================================

private theorem m140_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m140_natF (a + b) : F) = m140_natF a + m140_natF b
  | 0 => by
      have h0 : (m140_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m140_natF (a + Nat.succ b) : F) = m140_natF (a + b) + 1 := rfl
      have hsb : (m140_natF (Nat.succ b) : F) = m140_natF b + 1 := rfl
      rw [hs, hsb, m140_natF_add a b, add_assoc]

private theorem m140_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m140_natF (a * b) : F) = m140_natF a * m140_natF b
  | 0 => by
      have h0 : (m140_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m140_natF (a * Nat.succ b) : F) = m140_natF (a * b + a) := rfl
      have hsb : (m140_natF (Nat.succ b) : F) = m140_natF b + 1 := rfl
      rw [hm, m140_natF_add (a * b) a, m140_natF_mul a b, hsb, mul_add, mul_one]

private theorem m140_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m140_natF (Nat.succ k)
  | 0 => by
      have h1 : (m140_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m140_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m140_div_natF_one {F : Type u} [OrderedField F] (x : F) :
    x / m140_natF 1 = x := by
  have h1 : (m140_natF 1 : F) = 1 := zero_add 1
  rw [h1]
  calc x / (1 : F)
    _ = (x * 1) / 1 := by rw [mul_one]
    _ = x := mul_div_cancel_right x (ne_of_gt OrderedField.zero_lt_one)

private theorem m140_div_eq_div_iff {F : Type u} [OrderedField F]
    {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  have hL : (a / b) * (b * d) = a * d := by
    calc (a / b) * (b * d)
      _ = ((a / b) * b) * d := (mul_assoc (a / b) b d).symm
      _ = a * d := by rw [div_mul_cancel a hb]
  have hR : (c / d) * (b * d) = c * b := by
    calc (c / d) * (b * d)
      _ = (c / d) * (d * b) := by rw [mul_comm b d]
      _ = ((c / d) * d) * b := (mul_assoc (c / d) d b).symm
      _ = c * b := by rw [div_mul_cancel c hd]
  constructor
  · intro h
    rw [← hL, ← hR, h]
  · intro h
    apply eq_of_mul_right_cancel (mul_ne_zero hb hd)
    rw [hL, hR]
    exact h

private theorem m140_mul_le_mul_of_nonneg_left {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

private theorem m140_mul_le_mul_of_nonneg_right {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact m140_mul_le_mul_of_nonneg_left hab hc

private theorem m140_div_nonneg {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m140_div_le_div_of_le_of_pos {F : Type u} [OrderedField F]
    {a b d : F} (hab : a ≤ b) (hd : (0 : F) < d) : a / d ≤ b / d := by
  have hm := m140_mul_le_mul_of_nonneg_right hab (le_of_lt (inv_pos hd))
  rw [← div_eq_mul_inv a d, ← div_eq_mul_inv b d] at hm
  exact hm

private theorem m140_div_le_of_le_mul {F : Type u} [OrderedField F]
    {a b c : F} (hb : (0 : F) < b) (h : a ≤ c * b) : a / b ≤ c := by
  have h1 := m140_mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hb))
  rw [← div_eq_mul_inv a b, ← div_eq_mul_inv (c * b) b, mul_div_cancel_right c (ne_of_gt hb)] at h1
  exact h1

private theorem m140_le_div_of_mul_le {F : Type u} [OrderedField F]
    {a b c : F} (hb : (0 : F) < b) (h : c * b ≤ a) : c ≤ a / b := by
  have h1 := m140_mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hb))
  rw [← div_eq_mul_inv (c * b) b, mul_div_cancel_right c (ne_of_gt hb), ← div_eq_mul_inv a b] at h1
  exact h1

private theorem m140_div_lt_div_iff {F : Type u} [OrderedField F]
    {a b c d : F} (hb : (0 : F) < b) (hd : (0 : F) < d) :
    a / b < c / d ↔ a * d < c * b := by
  have hbd : (0 : F) < b * d := OrderedField.mul_pos hb hd
  have hL : (a / b) * (b * d) = a * d := by
    calc (a / b) * (b * d)
      _ = ((a / b) * b) * d := (mul_assoc (a / b) b d).symm
      _ = a * d := by rw [div_mul_cancel a (ne_of_gt hb)]
  have hR : (c / d) * (b * d) = c * b := by
    calc (c / d) * (b * d)
      _ = (c / d) * (d * b) := by rw [mul_comm b d]
      _ = ((c / d) * d) * b := (mul_assoc (c / d) d b).symm
      _ = c * b := by rw [div_mul_cancel c (ne_of_gt hd)]
  constructor
  · intro hlt
    have hm := mul_lt_mul_of_pos_right hlt hbd
    rw [hL, hR] at hm
    exact hm
  · intro hlt
    have hm := mul_lt_mul_of_pos_right hlt (inv_pos hbd)
    rw [← hL, ← hR, ← div_eq_mul_inv ((a / b) * (b * d)) (b * d),
        ← div_eq_mul_inv ((c / d) * (b * d)) (b * d),
        mul_div_cancel_right (a / b) (ne_of_gt hbd),
        mul_div_cancel_right (c / d) (ne_of_gt hbd)] at hm
    exact hm

private theorem m140_sub_neg_iff_lt {F : Type u} [OrderedField F] {a b : F} :
    a - b < 0 ↔ a < b := by
  constructor
  · intro h
    have h1 := OrderedField.add_lt_add_left h b
    rw [add_zero, add_comm b (a - b), sub_add_cancel] at h1
    exact h1
  · intro h
    have hPos := sub_pos_of_lt h
    have h1 := OrderedField.add_lt_add_left hPos (a - b)
    rw [add_zero, sub_add_sub_cancel, sub_self] at h1
    exact h1

private theorem m140_div_neg_iff_neg_of_pos {F : Type u} [OrderedField F]
    {a d : F} (hd : (0 : F) < d) : a / d < 0 ↔ a < 0 := by
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hd
    rw [div_mul_cancel a (ne_of_gt hd), zero_mul] at hm
    exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hd)
    rw [← div_eq_mul_inv a d, zero_mul] at hm
    exact hm

private theorem m140_convex2_bounds {F : Type u} [OrderedField F]
    {w1 w2 x1 x2 lo hi : F}
    (hw1 : (0 : F) < w1) (hw2 : (0 : F) < w2)
    (h1lo : lo ≤ x1) (h1hi : x1 ≤ hi)
    (h2lo : lo ≤ x2) (h2hi : x2 ≤ hi) :
    lo ≤ (w1 * x1 + w2 * x2) / (w1 + w2) ∧
    (w1 * x1 + w2 * x2) / (w1 + w2) ≤ hi := by
  have hw : (0 : F) < w1 + w2 := add_pos hw1 hw2
  constructor
  · apply m140_le_div_of_mul_le hw
    rw [mul_add, mul_comm lo w1, mul_comm lo w2]
    exact hyst_add_le_add
      (m140_mul_le_mul_of_nonneg_left h1lo (le_of_lt hw1))
      (m140_mul_le_mul_of_nonneg_left h2lo (le_of_lt hw2))
  · apply m140_div_le_of_le_mul hw
    rw [mul_add, mul_comm hi w1, mul_comm hi w2]
    exact hyst_add_le_add
      (m140_mul_le_mul_of_nonneg_left h1hi (le_of_lt hw1))
      (m140_mul_le_mul_of_nonneg_left h2hi (le_of_lt hw2))

private theorem m140_convex3_bounds {F : Type u} [OrderedField F]
    {w1 w2 w3 x1 x2 x3 lo hi : F}
    (hw1 : (0 : F) < w1) (hw2 : (0 : F) < w2) (hw3 : (0 : F) < w3)
    (h1lo : lo ≤ x1) (h1hi : x1 ≤ hi)
    (h2lo : lo ≤ x2) (h2hi : x2 ≤ hi)
    (h3lo : lo ≤ x3) (h3hi : x3 ≤ hi) :
    lo ≤ ((w1 * x1 + w2 * x2) + w3 * x3) / ((w1 + w2) + w3) ∧
    ((w1 * x1 + w2 * x2) + w3 * x3) / ((w1 + w2) + w3) ≤ hi := by
  have hw12 : (0 : F) < w1 + w2 := add_pos hw1 hw2
  have hw : (0 : F) < (w1 + w2) + w3 := add_pos hw12 hw3
  constructor
  · apply m140_le_div_of_mul_le hw
    rw [mul_add, mul_add, mul_comm lo w1, mul_comm lo w2, mul_comm lo w3]
    exact hyst_add_le_add
      (hyst_add_le_add
        (m140_mul_le_mul_of_nonneg_left h1lo (le_of_lt hw1))
        (m140_mul_le_mul_of_nonneg_left h2lo (le_of_lt hw2)))
      (m140_mul_le_mul_of_nonneg_left h3lo (le_of_lt hw3))
  · apply m140_div_le_of_le_mul hw
    rw [mul_add, mul_add, mul_comm hi w1, mul_comm hi w2, mul_comm hi w3]
    exact hyst_add_le_add
      (hyst_add_le_add
        (m140_mul_le_mul_of_nonneg_left h1hi (le_of_lt hw1))
        (m140_mul_le_mul_of_nonneg_left h2hi (le_of_lt hw2)))
      (m140_mul_le_mul_of_nonneg_left h3hi (le_of_lt hw3))

private theorem m140_fin_exists_max {F : Type u} [OrderedField F] :
    ∀ (N : Nat) (f : Fin (N + 1) → F), ∃ i_max : Fin (N + 1), ∀ j : Fin (N + 1), f j ≤ f i_max
  | 0, _ =>
      ⟨⟨0, Nat.le.refl⟩, fun j => by
        cases lt_or_eq_of_lt_succ j.isLt with
        | inl hlt => exact False.elim (not_lt_zero hlt)
        | inr heq =>
          have hj : j = ⟨0, Nat.le.refl⟩ := fin_eq_of_val_eq heq
          rw [hj]
          exact le_refl _⟩
  | Nat.succ n, f => by
      obtain ⟨i0, hi0⟩ := m140_fin_exists_max n (fun i => f (castSuccFin i))
      cases OrderedField.lt_trichotomy (f (castSuccFin i0)) (f (lastFin (Nat.succ n))) with
      | inl hlt =>
        refine ⟨lastFin (Nat.succ n), fun j => ?_⟩
        cases lt_or_eq_of_lt_succ j.isLt with
        | inl hjlt =>
          let w : Fin (Nat.succ n) := ⟨j.val, hjlt⟩
          have hw : j = castSuccFin w := fin_eq_of_val_eq rfl
          rw [hw]
          exact hyst_le_trans (hi0 w) (le_of_lt hlt)
        | inr hjeq =>
          have hj : j = lastFin (Nat.succ n) := fin_eq_of_val_eq hjeq
          rw [hj]
          exact le_refl _
      | inr hrest =>
        have hge : f (lastFin (Nat.succ n)) ≤ f (castSuccFin i0) := by
          cases hrest with
          | inl heq =>
            rw [heq]
            exact le_refl _
          | inr hgt => exact le_of_lt hgt
        refine ⟨castSuccFin i0, fun j => ?_⟩
        cases lt_or_eq_of_lt_succ j.isLt with
        | inl hjlt =>
          let w : Fin (Nat.succ n) := ⟨j.val, hjlt⟩
          have hw : j = castSuccFin w := fin_eq_of_val_eq rfl
          rw [hw]
          exact hi0 w
        | inr hjeq =>
          have hj : j = lastFin (Nat.succ n) := fin_eq_of_val_eq hjeq
          rw [hj]
          exact hge

private theorem m140_fin_exists_min {F : Type u} [OrderedField F]
    (N : Nat) (f : Fin (N + 1) → F) :
    ∃ i_min : Fin (N + 1), ∀ j : Fin (N + 1), f i_min ≤ f j := by
  obtain ⟨i0, hi0⟩ := m140_fin_exists_max N (fun i => -(f i))
  refine ⟨i0, fun j => ?_⟩
  have hn := hyst_neg_le_neg (hi0 j)
  rw [neg_neg, neg_neg] at hn
  exact hn

private theorem m140_solve_2x2 {F : Type u} [OrderedField F]
    {a11 a12 a21 a22 r1 r2 x y : F}
    (h1 : a11 * x - a12 * y = r1)
    (h2 : a22 * y - a21 * x = r2)
    (hD : a11 * a22 - a12 * a21 ≠ 0) :
    x = (a22 * r1 + a12 * r2) / (a11 * a22 - a12 * a21) ∧
    y = (a21 * r1 + a11 * r2) / (a11 * a22 - a12 * a21) := by
  have hx : (a11 * a22 - a12 * a21) * x = a22 * r1 + a12 * r2 := by
    calc (a11 * a22 - a12 * a21) * x
      _ = (a11 * a22) * x - (a12 * a21) * x := sub_mul _ _ x
      _ = a22 * (a11 * x) - a12 * (a21 * x) := by
          rw [mul_comm a11 a22, mul_assoc a22 a11 x, mul_assoc a12 a21 x]
      _ = (a22 * (a11 * x) - a22 * (a12 * y)) + (a12 * (a22 * y) - a12 * (a21 * x)) := by
          have hmid : a22 * (a12 * y) = a12 * (a22 * y) := by
            rw [← mul_assoc a22 a12 y, mul_comm a22 a12, mul_assoc a12 a22 y]
          rw [hmid, sub_add_sub_cancel]
      _ = a22 * (a11 * x - a12 * y) + a12 * (a22 * y - a21 * x) := by
          rw [← mul_sub, ← mul_sub]
      _ = a22 * r1 + a12 * r2 := by rw [h1, h2]
  have hy : (a11 * a22 - a12 * a21) * y = a21 * r1 + a11 * r2 := by
    calc (a11 * a22 - a12 * a21) * y
      _ = (a11 * a22) * y - (a12 * a21) * y := sub_mul _ _ y
      _ = a11 * (a22 * y) - a21 * (a12 * y) := by
          rw [mul_assoc a11 a22 y, mul_comm a12 a21, mul_assoc a21 a12 y]
      _ = (a21 * (a11 * x) - a21 * (a12 * y)) + (a11 * (a22 * y) - a11 * (a21 * x)) := by
          have hmid : a21 * (a11 * x) = a11 * (a21 * x) := by
            rw [← mul_assoc a21 a11 x, mul_comm a21 a11, mul_assoc a11 a21 x]
          rw [add_comm, ← hmid, sub_add_sub_cancel]
      _ = a21 * (a11 * x - a12 * y) + a11 * (a22 * y - a21 * x) := by
          rw [← mul_sub, ← mul_sub]
      _ = a21 * r1 + a11 * r2 := by rw [h1, h2]
  exact ⟨(eq_div_iff_mul_eq hD).mpr hx, (eq_div_iff_mul_eq hD).mpr hy⟩

private theorem m140_linear_comb_complement {F : Type u} [OrderedField F]
    (c b V x y : F) :
    c * (V - x) - b * (V - y) = (c - b) * V - (c * x - b * y) := by
  calc c * (V - x) - b * (V - y)
    _ = (c * V + (-(c * x))) + ((-(b * V)) + b * y) := by
        rw [mul_sub, mul_sub, sub_eq_add_neg (c * V - c * x) _,
            sub_eq_add_neg (c * V) (c * x), sub_eq_add_neg (b * V) (b * y),
            neg_add, neg_neg]
    _ = (c * V + (-(b * V))) + ((-(c * x)) + b * y) :=
        add_add_add_comm (c * V) (-(c * x)) (-(b * V)) (b * y)
    _ = (c - b) * V - (c * x - b * y) := by
        have hneg : (-(c * x)) + b * y = -(c * x - b * y) := by
          rw [neg_sub (c * x) (b * y), sub_eq_add_neg (b * y) (c * x), add_comm (b * y) (-(c * x))]
        rw [← sub_eq_add_neg (c * V) (b * V), ← sub_mul c b V, hneg, ← sub_eq_add_neg]

private theorem m140_rearrange_two_branch {F : Type u} [OrderedField F]
    {a g x y y0 : F}
    (h : a * (y - y0) - g * (x - y) = 0) :
    (a + g) * y - g * x = a * y0 := by
  have hid : ((a + g) * y - g * x) - a * y0 = a * (y - y0) - g * (x - y) := by
    calc ((a + g) * y - g * x) - a * y0
      _ = ((a * y + g * y) + (-(g * x))) + (-(a * y0)) := by
          rw [add_mul, sub_eq_add_neg, sub_eq_add_neg]
      _ = (a * y + (-(a * y0))) + (g * y + (-(g * x))) := by
          rw [add_assoc (a * y) (g * y) (-(g * x)),
              add_assoc (a * y) (g * y + -(g * x)) (-(a * y0)),
              add_comm (g * y + -(g * x)) (-(a * y0)),
              ← add_assoc (a * y) (-(a * y0)) (g * y + -(g * x))]
      _ = a * (y - y0) - g * (x - y) := by
          rw [add_comm (g * y) (-(g * x)), ← neg_neg (g * y), ← neg_add (g * x) (-(g * y)),
              ← sub_eq_add_neg (g * x) (g * y), ← mul_sub g x y,
              ← sub_eq_add_neg (a * y) (a * y0), ← mul_sub a y y0,
              ← sub_eq_add_neg]
  exact sub_eq_zero_iff.mp (hid.trans h)

private theorem m140_rearrange_three_branch {F : Type u} [OrderedField F]
    {a g1 g2 x y x0 vin : F}
    (h : a * (x - x0) + (g1 * (x - vin) + g2 * (x - y)) = 0) :
    ((a + g1) + g2) * x - g2 * y = a * x0 + g1 * vin := by
  have hid : (((a + g1) + g2) * x - g2 * y) - (a * x0 + g1 * vin) =
      a * (x - x0) + (g1 * (x - vin) + g2 * (x - y)) := by
    rw [add_mul, add_mul, mul_sub, mul_sub, mul_sub,
        sub_eq_add_neg (a * x + g1 * x + g2 * x) (g2 * y),
        sub_eq_add_neg (a * x + g1 * x + g2 * x + -(g2 * y)) (a * x0 + g1 * vin),
        neg_add,
        sub_eq_add_neg (a * x) (a * x0),
        sub_eq_add_neg (g1 * x) (g1 * vin),
        sub_eq_add_neg (g2 * x) (g2 * y)]
    calc ((a * x + g1 * x) + g2 * x + -(g2 * y)) + (-(a * x0) + -(g1 * vin))
      _ = ((a * x + g1 * x) + (g2 * x + -(g2 * y))) + (-(a * x0) + -(g1 * vin)) := by
          rw [add_assoc (a * x + g1 * x) (g2 * x) (-(g2 * y))]
      _ = ((a * x + g1 * x) + (-(a * x0) + -(g1 * vin))) + (g2 * x + -(g2 * y)) := by
          rw [add_assoc (a * x + g1 * x) (g2 * x + -(g2 * y)) _,
              add_comm (g2 * x + -(g2 * y)) (-(a * x0) + -(g1 * vin)),
              ← add_assoc (a * x + g1 * x) (-(a * x0) + -(g1 * vin)) _]
      _ = ((a * x + -(a * x0)) + (g1 * x + -(g1 * vin))) + (g2 * x + -(g2 * y)) := by
          rw [add_add_add_comm (a * x) (g1 * x) (-(a * x0)) (-(g1 * vin))]
      _ = (a * x + -(a * x0)) + ((g1 * x + -(g1 * vin)) + (g2 * x + -(g2 * y))) :=
          add_assoc _ _ _
  exact sub_eq_zero_iff.mp (hid.trans h)

private theorem m140_three_weight_pos_sum {F : Type u} [OrderedField F]
    {g0 gin ac d0 din dprev : F}
    (hg0 : (0 : F) ≤ g0) (hgin : (0 : F) ≤ gin) (hac : (0 : F) ≤ ac)
    (hsum : (0 : F) < (g0 + gin) + ac)
    (hd0 : (0 : F) < d0) (hdin : (0 : F) < din) (hdprev : (0 : F) < dprev) :
    (0 : F) < ac * dprev + (g0 * d0 + gin * din) := by
  cases (le_iff_lt_or_eq 0 ac).mp hac with
  | inl hac_pos =>
    exact add_pos_of_pos_of_nonneg
      (OrderedField.mul_pos hac_pos hdprev)
      (add_nonneg (mul_nonneg hg0 (le_of_lt hd0)) (mul_nonneg hgin (le_of_lt hdin)))
  | inr hac_zero =>
    rw [← hac_zero, add_zero] at hsum
    rw [← hac_zero, zero_mul, zero_add]
    cases (le_iff_lt_or_eq 0 g0).mp hg0 with
    | inl hg0_pos =>
      exact add_pos_of_pos_of_nonneg
        (OrderedField.mul_pos hg0_pos hd0)
        (mul_nonneg hgin (le_of_lt hdin))
    | inr hg0_zero =>
      rw [← hg0_zero, zero_add] at hsum
      rw [← hg0_zero, zero_mul, zero_add]
      exact OrderedField.mul_pos hsum hdin

-- ============================================================================
-- THEOREM 1: EMERGENT GROUNDED 2-STAGE CAUER RC STEP FROM RAW BRANCH LAWS & KCL
-- ============================================================================
theorem m140_grounded_rc_two_stage_cauer_emergent_step {F : Type u} [OrderedField F]
    (P : m140_Cauer2Params F) {Vin q1 q2 q1' q2' v1' v2' i1 i12 : F}
    (s : m140_Node2State F)
    (hG1 : (0 : F) < P.G1) (hG2 : (0 : F) < P.G2)
    (hC1 : (0 : F) < P.C1) (hC2 : (0 : F) < P.C2) (hdt : (0 : F) < P.dt)
    (hq1 : q1 = P.C1 * s.v1) (hq2 : q2 = P.C2 * s.v2)
    (hq1' : q1' = P.C1 * v1') (hq2' : q2' = P.C2 * v2')
    (hi1 : i1 = P.G1 * (v1' - Vin))
    (hi12 : i12 = P.G2 * (v1' - v2'))
    (hKCL1 : (q1' - q1) / P.dt + (i1 + i12) = 0)
    (hKCL2 : (q2' - q2) / P.dt - i12 = 0) :
    v1' = (m140_cauer2Step P Vin s).v1 ∧
    v2' = (m140_cauer2Step P Vin s).v2 := by
  let a1 := P.C1 / P.dt
  let a2 := P.C2 / P.dt
  have ha1 : (0 : F) < a1 := div_pos hC1 hdt
  have ha2 : (0 : F) < a2 := div_pos hC2 hdt
  have ha2G2 : (0 : F) < a2 + P.G2 := add_pos ha2 hG2
  have hD_eq : ((a1 + P.G1) + P.G2) * (a2 + P.G2) - P.G2 * P.G2 =
      ((a1 * (a2 + P.G2)) + (P.G1 * (a2 + P.G2))) + (P.G2 * a2) := by
    calc ((a1 + P.G1) + P.G2) * (a2 + P.G2) - P.G2 * P.G2
      _ = ((a1 * (a2 + P.G2) + P.G1 * (a2 + P.G2)) + (P.G2 * a2 + P.G2 * P.G2)) - P.G2 * P.G2 := by
          rw [add_mul (a1 + P.G1) P.G2 (a2 + P.G2), add_mul a1 P.G1 (a2 + P.G2),
              mul_add P.G2 a2 P.G2]
      _ = (a1 * (a2 + P.G2) + P.G1 * (a2 + P.G2)) + ((P.G2 * a2 + P.G2 * P.G2) - P.G2 * P.G2) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
      _ = ((a1 * (a2 + P.G2)) + (P.G1 * (a2 + P.G2))) + (P.G2 * a2) := by
          rw [add_sub_cancel]
  have hDpos : (0 : F) < ((a1 * (a2 + P.G2)) + (P.G1 * (a2 + P.G2))) + (P.G2 * a2) :=
    add_pos (add_pos (OrderedField.mul_pos ha1 ha2G2) (OrderedField.mul_pos hG1 ha2G2))
      (OrderedField.mul_pos hG2 ha2)
  have hDne : ((a1 + P.G1) + P.G2) * (a2 + P.G2) - P.G2 * P.G2 ≠ 0 := by
    rw [hD_eq]
    exact ne_of_gt hDpos
  have hq1_div : (q1' - q1) / P.dt = a1 * (v1' - s.v1) := by
    rw [hq1', hq1, ← mul_sub, div_eq_mul_inv, mul_comm P.C1 (v1' - s.v1),
        mul_assoc (v1' - s.v1) P.C1 (inv P.dt), ← div_eq_mul_inv P.C1 P.dt, mul_comm]
  have hq2_div : (q2' - q2) / P.dt = a2 * (v2' - s.v2) := by
    rw [hq2', hq2, ← mul_sub, div_eq_mul_inv, mul_comm P.C2 (v2' - s.v2),
        mul_assoc (v2' - s.v2) P.C2 (inv P.dt), ← div_eq_mul_inv P.C2 P.dt, mul_comm]
  have hk1 := hKCL1
  rw [hq1_div, hi1, hi12] at hk1
  have hk2 := hKCL2
  rw [hq2_div, hi12] at hk2
  have hEq1 := m140_rearrange_three_branch hk1
  have hEq2 := m140_rearrange_two_branch hk2
  have hSol := m140_solve_2x2 hEq1 hEq2 hDne
  have hv1 : v1' = (m140_cauer2Step P Vin s).v1 := by
    dsimp only [m140_cauer2Step]
    rw [hSol.1, hD_eq]
    have hNum : (a2 + P.G2) * (a1 * s.v1 + P.G1 * Vin) + P.G2 * (a2 * s.v2) =
        (((a1 * (a2 + P.G2)) * s.v1 + (P.G1 * (a2 + P.G2)) * Vin) + (P.G2 * a2) * s.v2) := by
      rw [mul_add (a2 + P.G2) (a1 * s.v1) (P.G1 * Vin),
          ← mul_assoc (a2 + P.G2) a1 s.v1, mul_comm (a2 + P.G2) a1,
          ← mul_assoc (a2 + P.G2) P.G1 Vin, mul_comm (a2 + P.G2) P.G1,
          ← mul_assoc P.G2 a2 s.v2]
    rw [hNum]
  have hv2_raw : v2' = (a2 * s.v2 + P.G2 * v1') / (a2 + P.G2) := by
    apply (eq_div_iff_mul_eq (ne_of_gt ha2G2)).mpr
    calc (a2 + P.G2) * v2'
      _ = ((a2 + P.G2) * v2' - P.G2 * v1') + P.G2 * v1' := (sub_add_cancel _ _).symm
      _ = a2 * s.v2 + P.G2 * v1' := by rw [hEq2]
  have hv2 : v2' = (m140_cauer2Step P Vin s).v2 := by
    rw [hv2_raw, hv1]
    rfl
  exact ⟨hv1, hv2⟩

-- ============================================================================
-- THEOREM 2: GROUNDED 2-STAGE CAUER STEP POSITIVITY, RAIL CEILING & ORDER MONOTONICITY
-- ============================================================================
theorem m140_grounded_rc_two_stage_cauer_step_positivity {F : Type u} [OrderedField F]
    (P : m140_Cauer2Params F) (Vin : F) (s u : m140_Node2State F)
    (hG1 : (0 : F) < P.G1) (hG2 : (0 : F) < P.G2)
    (hC1 : (0 : F) < P.C1) (hC2 : (0 : F) < P.C2) (hdt : (0 : F) < P.dt)
    (hVin : (0 : F) ≤ Vin)
    (hv1_lo : (0 : F) ≤ s.v1) (hv1_hi : s.v1 ≤ Vin)
    (hv2_lo : (0 : F) ≤ s.v2) (hv2_hi : s.v2 ≤ Vin) :
    (0 : F) ≤ (m140_cauer2Step P Vin s).v1 ∧
    (m140_cauer2Step P Vin s).v1 ≤ Vin ∧
    (0 : F) ≤ (m140_cauer2Step P Vin s).v2 ∧
    (m140_cauer2Step P Vin s).v2 ≤ Vin ∧
    (u.v1 ≤ s.v1 → u.v2 ≤ s.v2 →
      (m140_cauer2Step P Vin u).v1 ≤ (m140_cauer2Step P Vin s).v1 ∧
      (m140_cauer2Step P Vin u).v2 ≤ (m140_cauer2Step P Vin s).v2) := by
  let a1 := P.C1 / P.dt
  let a2 := P.C2 / P.dt
  have ha1 : (0 : F) < a1 := div_pos hC1 hdt
  have ha2 : (0 : F) < a2 := div_pos hC2 hdt
  have ha2G2 : (0 : F) < a2 + P.G2 := add_pos ha2 hG2
  have hw1 : (0 : F) < a1 * (a2 + P.G2) := OrderedField.mul_pos ha1 ha2G2
  have hwin : (0 : F) < P.G1 * (a2 + P.G2) := OrderedField.mul_pos hG1 ha2G2
  have hw2 : (0 : F) < P.G2 * a2 := OrderedField.mul_pos hG2 ha2
  have hb1 := m140_convex3_bounds hw1 hwin hw2
    hv1_lo hv1_hi hVin (le_refl Vin) hv2_lo hv2_hi
  have hb2 := m140_convex2_bounds ha2 hG2
    hv2_lo hv2_hi hb1.1 hb1.2
  refine ⟨hb1.1, hb1.2, hb2.1, hb2.2, ?_⟩
  intro hu1 hu2
  dsimp only [m140_cauer2Step]
  have hD : (0 : F) < (a1 * (a2 + P.G2) + P.G1 * (a2 + P.G2)) + P.G2 * a2 :=
    add_pos (add_pos hw1 hwin) hw2
  have hNum1 : ((a1 * (a2 + P.G2) * u.v1 + P.G1 * (a2 + P.G2) * Vin) + P.G2 * a2 * u.v2) ≤
      ((a1 * (a2 + P.G2) * s.v1 + P.G1 * (a2 + P.G2) * Vin) + P.G2 * a2 * s.v2) :=
    hyst_add_le_add
      (hyst_add_le_add
        (m140_mul_le_mul_of_nonneg_left hu1 (le_of_lt hw1))
        (le_refl _))
      (m140_mul_le_mul_of_nonneg_left hu2 (le_of_lt hw2))
  have hStep1 := m140_div_le_div_of_le_of_pos hNum1 hD
  have hNum2 := hyst_add_le_add
    (m140_mul_le_mul_of_nonneg_left hu2 (le_of_lt ha2))
    (m140_mul_le_mul_of_nonneg_left hStep1 (le_of_lt hG2))
  have hStep2 := m140_div_le_div_of_le_of_pos hNum2 ha2G2
  exact ⟨hStep1, hStep2⟩

-- ============================================================================
-- THEOREM 3: ALL-HORIZON GROUNDED RC MAXIMUM PRINCIPLE & MONOTONE TRAJECTORY
-- ============================================================================
theorem m140_grounded_rc_maximum_principle_no_overshoot {F : Type u} [OrderedField F]
    (P : m140_Cauer2Params F) (Vin : F)
    (hG1 : (0 : F) < P.G1) (hG2 : (0 : F) < P.G2)
    (hC1 : (0 : F) < P.C1) (hC2 : (0 : F) < P.C2) (hdt : (0 : F) < P.dt)
    (hVin : (0 : F) ≤ Vin) :
    ∀ k : Nat,
      (0 : F) ≤ (m140_cauer2Traj P Vin k).v1 ∧
      (m140_cauer2Traj P Vin k).v1 ≤ (m140_cauer2Traj P Vin (k + 1)).v1 ∧
      (m140_cauer2Traj P Vin (k + 1)).v1 ≤ Vin ∧
      (0 : F) ≤ (m140_cauer2Traj P Vin k).v2 ∧
      (m140_cauer2Traj P Vin k).v2 ≤ (m140_cauer2Traj P Vin (k + 1)).v2 ∧
      (m140_cauer2Traj P Vin (k + 1)).v2 ≤ Vin := by
  intro k
  induction k with
  | zero =>
    dsimp only [m140_cauer2Traj]
    have h0 := m140_grounded_rc_two_stage_cauer_step_positivity P Vin
      { v1 := 0, v2 := 0 } { v1 := 0, v2 := 0 }
      hG1 hG2 hC1 hC2 hdt hVin (le_refl 0) hVin (le_refl 0) hVin
    exact ⟨le_refl 0, h0.1, h0.2.1, le_refl 0, h0.2.2.1, h0.2.2.2.1⟩
  | succ n ih =>
    have hPosNext := m140_grounded_rc_two_stage_cauer_step_positivity P Vin
      (m140_cauer2Traj P Vin (n + 1)) (m140_cauer2Traj P Vin n)
      hG1 hG2 hC1 hC2 hdt hVin
      (hyst_le_trans ih.1 ih.2.1) ih.2.2.1
      (hyst_le_trans ih.2.2.2.1 ih.2.2.2.2.1) ih.2.2.2.2.2
    have hMono := hPosNext.2.2.2.2 ih.2.1 ih.2.2.2.2.1
    exact ⟨hyst_le_trans ih.1 ih.2.1, hMono.1, hPosNext.2.1,
           hyst_le_trans ih.2.2.2.1 ih.2.2.2.2.1, hMono.2, hPosNext.2.2.2.1⟩

-- ============================================================================
-- THEOREM 4: UNIVERSAL N-NODE COMMON-GROUND M-MATRIX LAPLACIAN RAIL BOUND
-- ============================================================================
theorem m140_universal_common_ground_rc_laplacian_rail_bound {F : Type u} [OrderedField F]
    (N : Nat) (Vin : F)
    (G0 Gin aC v_prev v' : Fin (N + 1) → F)
    (Ymesh : Fin (N + 1) → Fin (N + 1) → F)
    (hVin : (0 : F) ≤ Vin)
    (hG0 : ∀ i, (0 : F) ≤ G0 i)
    (hGin : ∀ i, (0 : F) ≤ Gin i)
    (haC : ∀ i, (0 : F) ≤ aC i)
    (hDiag : ∀ i, (0 : F) < (G0 i + Gin i) + aC i)
    (hMesh : ∀ i j, (0 : F) ≤ Ymesh i j)
    (hPrevLo : ∀ i, (0 : F) ≤ v_prev i)
    (hPrevHi : ∀ i, v_prev i ≤ Vin)
    (hKCL : ∀ i : Fin (N + 1),
      (aC i * (v' i - v_prev i) + (G0 i * v' i + Gin i * (v' i - Vin))) +
        finSum (N + 1) (fun j => Ymesh i j * (v' i - v' j)) = 0) :
    ∀ i : Fin (N + 1), (0 : F) ≤ v' i ∧ v' i ≤ Vin := by
  obtain ⟨i_max, hmax⟩ := m140_fin_exists_max N v'
  obtain ⟨i_min, hmin⟩ := m140_fin_exists_min N v'
  have hUpper : v' i_max ≤ Vin := by
    cases OrderedField.lt_trichotomy Vin (v' i_max) with
    | inl hlt =>
      have hdin : (0 : F) < v' i_max - Vin := sub_pos_of_lt hlt
      have hvprev_lt : v_prev i_max < v' i_max := by
        cases (le_iff_lt_or_eq (v_prev i_max) Vin).mp (hPrevHi i_max) with
        | inl hp => exact OrderedField.lt_trans hp hlt
        | inr hp =>
          rw [hp]
          exact hlt
      have hd0 : (0 : F) < v' i_max := by
        cases (le_iff_lt_or_eq 0 Vin).mp hVin with
        | inl hv => exact OrderedField.lt_trans hv hlt
        | inr hv =>
          rw [← hv] at hlt
          exact hlt
      have hHeadPos : (0 : F) < aC i_max * (v' i_max - v_prev i_max) +
          (G0 i_max * v' i_max + Gin i_max * (v' i_max - Vin)) :=
        m140_three_weight_pos_sum (hG0 i_max) (hGin i_max) (haC i_max) (hDiag i_max)
          hd0 hdin (sub_pos_of_lt hvprev_lt)
      have hMeshNN : (0 : F) ≤ finSum (N + 1) (fun j => Ymesh i_max j * (v' i_max - v' j)) :=
        finSum_nonneg (N + 1) _ (fun j =>
          mul_nonneg (hMesh i_max j) (hyst_sub_nonneg_iff.mpr (hmax j)))
      have hTotPos : (0 : F) <
          (aC i_max * (v' i_max - v_prev i_max) +
            (G0 i_max * v' i_max + Gin i_max * (v' i_max - Vin))) +
          finSum (N + 1) (fun j => Ymesh i_max j * (v' i_max - v' j)) :=
        add_pos_of_pos_of_nonneg hHeadPos hMeshNN
      rw [hKCL i_max] at hTotPos
      exact False.elim (OrderedField.lt_irrefl 0 hTotPos)
    | inr hrest =>
      cases hrest with
      | inl heq =>
        rw [heq]
        exact le_refl _
      | inr hgt => exact le_of_lt hgt
  have hLower : (0 : F) ≤ v' i_min := by
    cases OrderedField.lt_trichotomy (v' i_min) 0 with
    | inl hlt =>
      have hd0 : (0 : F) < -(v' i_min) := neg_pos_of_neg hlt
      have hvprev_gt : v' i_min < v_prev i_min := by
        cases (le_iff_lt_or_eq 0 (v_prev i_min)).mp (hPrevLo i_min) with
        | inl hp => exact OrderedField.lt_trans hlt hp
        | inr hp =>
          rw [← hp]
          exact hlt
      have hvin_gt : v' i_min < Vin := by
        cases (le_iff_lt_or_eq 0 Vin).mp hVin with
        | inl hv => exact OrderedField.lt_trans hlt hv
        | inr hv =>
          rw [← hv]
          exact hlt
      have hHeadPos : (0 : F) < aC i_min * (v_prev i_min - v' i_min) +
          (G0 i_min * (-(v' i_min)) + Gin i_min * (Vin - v' i_min)) :=
        m140_three_weight_pos_sum (hG0 i_min) (hGin i_min) (haC i_min) (hDiag i_min)
          hd0 (sub_pos_of_lt hvin_gt) (sub_pos_of_lt hvprev_gt)
      have hMeshNN : (0 : F) ≤ finSum (N + 1) (fun j => Ymesh i_min j * (v' j - v' i_min)) :=
        finSum_nonneg (N + 1) _ (fun j =>
          mul_nonneg (hMesh i_min j) (hyst_sub_nonneg_iff.mpr (hmin j)))
      have hTotPos : (0 : F) <
          (aC i_min * (v_prev i_min - v' i_min) +
            (G0 i_min * (-(v' i_min)) + Gin i_min * (Vin - v' i_min))) +
          finSum (N + 1) (fun j => Ymesh i_min j * (v' j - v' i_min)) :=
        add_pos_of_pos_of_nonneg hHeadPos hMeshNN
      have hNegEq :
          (aC i_min * (v_prev i_min - v' i_min) +
            (G0 i_min * (-(v' i_min)) + Gin i_min * (Vin - v' i_min))) +
          finSum (N + 1) (fun j => Ymesh i_min j * (v' j - v' i_min)) =
          -((aC i_min * (v' i_min - v_prev i_min) +
            (G0 i_min * v' i_min + Gin i_min * (v' i_min - Vin))) +
            finSum (N + 1) (fun j => Ymesh i_min j * (v' i_min - v' j))) := by
        have hSumNeg :
            finSum (N + 1) (fun j => Ymesh i_min j * (v' j - v' i_min)) =
            -(finSum (N + 1) (fun j => Ymesh i_min j * (v' i_min - v' j))) := by
          rw [← finSum_neg]
          apply finSum_congr
          intro j
          rw [← mul_neg, neg_sub]
        rw [neg_add, neg_add, neg_add, hSumNeg,
            ← mul_neg (aC i_min), neg_sub (v' i_min) (v_prev i_min),
            ← mul_neg (G0 i_min),
            ← mul_neg (Gin i_min), neg_sub (v' i_min) Vin]
      rw [hNegEq, hKCL i_min, neg_zero] at hTotPos
      exact False.elim (OrderedField.lt_irrefl 0 hTotPos)
    | inr hrest =>
      cases hrest with
      | inl heq =>
        rw [heq]
        exact le_refl 0
      | inr hgt => exact le_of_lt hgt
  intro i
  exact ⟨hyst_le_trans hLower (hmin i), hyst_le_trans (hmax i) hUpper⟩

-- ============================================================================
-- THEOREM 5: FLOATING-CAPACITOR PASSIVE RC DISCRETE FIRST-LAW ENERGY BALANCE
-- (`ΔE_C + Q_R = W_src` WITH `E_C >= 0, Q_R >= 0` ON ANY FINITE CIRCUIT GRAPH)
-- ============================================================================
theorem m140_floating_cap_passive_rc_first_law_energy_balance {F : Type u} [OrderedField F]
    {V E : Nat} (G_graph : CircuitGraph V E)
    (C G : Fin E → F) (dt : F) (phi0 phi1 : Fin V → F)
    (hC : ∀ e, (0 : F) ≤ C e)
    (hG : ∀ e, (0 : F) ≤ G e)
    (hdt : (0 : F) < dt) :
    (m140_rcGraphEnergy G_graph C phi1 - m140_rcGraphEnergy G_graph C phi0) +
      m140_rcGraphMidpointHeat G_graph G dt phi0 phi1 =
      dt * dot (m140_midpointPotential phi0 phi1)
        (divergence G_graph (m140_rcGraphMidpointCurrent G_graph C G dt phi0 phi1)) ∧
    (0 : F) ≤ m140_rcGraphEnergy G_graph C phi1 ∧
    (0 : F) ≤ m140_rcGraphMidpointHeat G_graph G dt phi0 phi1 := by
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have hCobMid : ∀ e : Fin E,
      coboundary G_graph (m140_midpointPotential phi0 phi1) e =
      (coboundary G_graph phi1 e + coboundary G_graph phi0 e) / 2 := by
    intro e
    dsimp only [coboundary, m140_midpointPotential]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]
    rw [sub_add_sub_comm (phi1 (G_graph.src e)) (phi1 (G_graph.dst e))
        (phi0 (G_graph.src e)) (phi0 (G_graph.dst e))]
  have hId :
      (m140_rcGraphEnergy G_graph C phi1 - m140_rcGraphEnergy G_graph C phi0) +
        m140_rcGraphMidpointHeat G_graph G dt phi0 phi1 =
      dt * dot (coboundary G_graph (m140_midpointPotential phi0 phi1))
        (m140_rcGraphMidpointCurrent G_graph C G dt phi0 phi1) := by
    dsimp only [m140_rcGraphEnergy, m140_rcGraphMidpointHeat, dot]
    rw [← finSum_sub, mul_finSum E dt, ← finSum_add, mul_finSum E dt]
    apply finSum_congr
    intro e
    rw [hCobMid e, midpoint_quadratic_diff (C e) (coboundary G_graph phi1 e) (coboundary G_graph phi0 e)]
    dsimp only [m140_rcGraphMidpointCurrent, sq]
    let u_mid := (coboundary G_graph phi1 e + coboundary G_graph phi0 e) / 2
    let du := coboundary G_graph phi1 e - coboundary G_graph phi0 e
    show C e * du * u_mid + dt * (G e * (u_mid * u_mid)) =
      dt * (u_mid * ((C e * du) / dt + G e * u_mid))
    calc C e * du * u_mid + dt * (G e * (u_mid * u_mid))
      _ = dt * (((C e * du) / dt) * u_mid) + dt * (G e * (u_mid * u_mid)) := by
          rw [← mul_assoc dt ((C e * du) / dt) u_mid, mul_div_cancel_left (C e * du) hdt_ne]
      _ = dt * (u_mid * ((C e * du) / dt) + u_mid * (G e * u_mid)) := by
          rw [← mul_add, mul_comm ((C e * du) / dt) u_mid,
              ← mul_assoc (G e) u_mid u_mid, mul_comm (G e * u_mid) u_mid]
      _ = dt * (u_mid * ((C e * du) / dt + G e * u_mid)) := by rw [← mul_add]
  have hGreen := discrete_green_gauss G_graph (m140_midpointPotential phi0 phi1)
    (m140_rcGraphMidpointCurrent G_graph C G dt phi0 phi1)
  rw [hGreen] at hId
  have hEnNN : (0 : F) ≤ m140_rcGraphEnergy G_graph C phi1 :=
    finSum_nonneg E _ (fun e => m140_div_nonneg (mul_nonneg (hC e) (sq_nonneg _)) two_pos)
  have hHeatNN : (0 : F) ≤ m140_rcGraphMidpointHeat G_graph G dt phi0 phi1 :=
    mul_nonneg (le_of_lt hdt)
      (finSum_nonneg E _ (fun e => mul_nonneg (hG e) (sq_nonneg _)))
  exact ⟨hId, hEnNN, hHeatNN⟩

-- ============================================================================
-- THEOREM 6: COMMON-GROUND PASSIVE RC DUAL-PATH & TWIN-T DC STEADY-STATE TARGET
-- ============================================================================
theorem m140_common_ground_passive_rc_lattice_or_twin_t_dc_target {F : Type u} [OrderedField F]
    (P : m140_DualPathTargetParams F) {Vin vA_dc vOut_dc G1_tt G2_tt Gdc_tt vX_dc vT_dc : F}
    (hVin : (0 : F) < Vin)
    (hGtop : (0 : F) < P.Gtop) (hGsh : (0 : F) < P.Gsh) (hG2 : (0 : F) < P.G2)
    (hDcOut : P.G2 * (vOut_dc - vA_dc) = 0)
    (hDcA : P.Gtop * (vA_dc - Vin) + (P.Gsh * vA_dc + P.G2 * (vA_dc - vOut_dc)) = 0)
    (hG1_tt : (0 : F) < G1_tt) (hG2_tt : (0 : F) < G2_tt) (hGdc_tt : (0 : F) < Gdc_tt)
    (hTwinX : G1_tt * vX_dc = 0)
    (hTwinOut : Gdc_tt * (vT_dc - Vin) + G2_tt * vT_dc = 0) :
    vOut_dc = m140_dualPathDcTarget P Vin ∧
    (0 : F) < vOut_dc ∧ vOut_dc < Vin ∧
    vX_dc = 0 ∧
    vT_dc = (Gdc_tt * Vin) / (Gdc_tt + G2_tt) ∧
    (0 : F) < vT_dc ∧ vT_dc < Vin := by
  have hDiff0 : vOut_dc - vA_dc = 0 := by
    calc vOut_dc - vA_dc
      _ = (P.G2 * (vOut_dc - vA_dc)) / P.G2 := by
          rw [mul_comm P.G2 _, mul_div_cancel_right _ (ne_of_gt hG2)]
      _ = 0 := by rw [hDcOut, div_eq_mul_inv, zero_mul]
  have hOutEqA : vOut_dc = vA_dc := sub_eq_zero_iff.mp hDiff0
  have hA0 := hDcA
  rw [hOutEqA, sub_self, mul_zero, add_zero] at hA0
  have hSumPos : (0 : F) < P.Gtop + P.Gsh := add_pos hGtop hGsh
  have hLinA : (P.Gtop + P.Gsh) * vA_dc = P.Gtop * Vin := by
    apply sub_eq_zero_iff.mp
    calc (P.Gtop + P.Gsh) * vA_dc - P.Gtop * Vin
      _ = P.Gtop * (vA_dc - Vin) + P.Gsh * vA_dc := by
          rw [add_mul, mul_sub, sub_eq_add_neg (P.Gtop * vA_dc + P.Gsh * vA_dc) _,
              sub_eq_add_neg (P.Gtop * vA_dc) (P.Gtop * Vin),
              add_assoc (P.Gtop * vA_dc) (P.Gsh * vA_dc) _,
              add_comm (P.Gsh * vA_dc) (-(P.Gtop * Vin)), ← add_assoc]
      _ = 0 := hA0
  have hvA : vA_dc = m140_dualPathDcTarget P Vin :=
    (eq_div_iff_mul_eq (ne_of_gt hSumPos)).mpr hLinA
  have hvOut : vOut_dc = m140_dualPathDcTarget P Vin := hOutEqA.trans hvA
  have hvOutPos : (0 : F) < vOut_dc := by
    rw [hvOut]
    exact div_pos (OrderedField.mul_pos hGtop hVin) hSumPos
  have hvOutLt : vOut_dc < Vin := by
    rw [hvOut]
    dsimp only [m140_dualPathDcTarget]
    have hlt_g : P.Gtop * Vin < (P.Gtop + P.Gsh) * Vin := by
      rw [add_mul]
      apply lt_of_sub_pos
      rw [add_comm (P.Gtop * Vin) (P.Gsh * Vin), add_sub_cancel]
      exact OrderedField.mul_pos hGsh hVin
    have hm := mul_lt_mul_of_pos_right hlt_g (inv_pos hSumPos)
    rw [← div_eq_mul_inv (P.Gtop * Vin) _,
        mul_comm (P.Gtop + P.Gsh) Vin,
        ← div_eq_mul_inv (Vin * (P.Gtop + P.Gsh)) _,
        mul_div_cancel_right Vin (ne_of_gt hSumPos)] at hm
    exact hm
  have hvX : vX_dc = 0 := by
    calc vX_dc
      _ = (G1_tt * vX_dc) / G1_tt := by
          rw [mul_comm G1_tt vX_dc, mul_div_cancel_right vX_dc (ne_of_gt hG1_tt)]
      _ = 0 := by rw [hTwinX, div_eq_mul_inv, zero_mul]
  have hTwinSum : (0 : F) < Gdc_tt + G2_tt := add_pos hGdc_tt hG2_tt
  have hLinT : (Gdc_tt + G2_tt) * vT_dc = Gdc_tt * Vin := by
    apply sub_eq_zero_iff.mp
    calc (Gdc_tt + G2_tt) * vT_dc - Gdc_tt * Vin
      _ = Gdc_tt * (vT_dc - Vin) + G2_tt * vT_dc := by
          rw [add_mul, mul_sub, sub_eq_add_neg (Gdc_tt * vT_dc + G2_tt * vT_dc) _,
              sub_eq_add_neg (Gdc_tt * vT_dc) (Gdc_tt * Vin),
              add_assoc (Gdc_tt * vT_dc) (G2_tt * vT_dc) _,
              add_comm (G2_tt * vT_dc) (-(Gdc_tt * Vin)), ← add_assoc]
      _ = 0 := hTwinOut
  have hvT : vT_dc = (Gdc_tt * Vin) / (Gdc_tt + G2_tt) :=
    (eq_div_iff_mul_eq (ne_of_gt hTwinSum)).mpr hLinT
  have hvTPos : (0 : F) < vT_dc := by
    rw [hvT]
    exact div_pos (OrderedField.mul_pos hGdc_tt hVin) hTwinSum
  have hvTLt : vT_dc < Vin := by
    rw [hvT]
    have hlt_t : Gdc_tt * Vin < (Gdc_tt + G2_tt) * Vin := by
      rw [add_mul]
      apply lt_of_sub_pos
      rw [add_comm (Gdc_tt * Vin) (G2_tt * Vin), add_sub_cancel]
      exact OrderedField.mul_pos hG2_tt hVin
    have hm := mul_lt_mul_of_pos_right hlt_t (inv_pos hTwinSum)
    rw [← div_eq_mul_inv (Gdc_tt * Vin) _,
        mul_comm (Gdc_tt + G2_tt) Vin,
        ← div_eq_mul_inv (Vin * (Gdc_tt + G2_tt)) _,
        mul_div_cancel_right Vin (ne_of_gt hTwinSum)] at hm
    exact hm
  exact ⟨hvOut, hvOutPos, hvOutLt, hvX, hvT, hvTPos, hvTLt⟩

-- ============================================================================
-- THEOREM 7: 3-TERMINAL COMMON-GROUND ZERO-START TARGET-OVERSHOOT IFF THRESHOLD
-- ============================================================================
theorem m140_common_ground_zero_start_target_overshoot_iff {F : Type u} [OrderedField F]
    (P : m140_DualPathTargetParams F) {Vin vA1 vOut1 : F}
    (hVin : (0 : F) < Vin)
    (hGtop : (0 : F) < P.Gtop) (hGsh : (0 : F) < P.Gsh) (hG2 : (0 : F) < P.G2)
    (hC1 : (0 : F) < P.C1) (hC2 : (0 : F) < P.C2) (hdt : (0 : F) < P.dt)
    (hKCL_A : (P.C1 / P.dt) * (vA1 - Vin) +
      (P.Gtop * (vA1 - Vin) + (P.Gsh * vA1 + P.G2 * (vA1 - vOut1))) = 0)
    (hKCL_Out : (P.C2 / P.dt) * (vOut1 - 0) - P.G2 * (vA1 - vOut1) = 0) :
    vA1 = (m140_dualPathStep1 P Vin).v1 ∧
    vOut1 = (m140_dualPathStep1 P Vin).v2 ∧
    (0 : F) < vOut1 ∧ vOut1 < Vin ∧
    (m140_dualPathDcTarget P Vin < vOut1 ↔
      P.Gtop * (P.C2 / P.dt) * ((((P.C1 / P.dt) + P.Gtop) + P.Gsh) + P.G2) <
        P.G2 * P.Gsh * (P.C1 / P.dt)) := by
  let a1 := P.C1 / P.dt
  let a2 := P.C2 / P.dt
  have ha1 : (0 : F) < a1 := div_pos hC1 hdt
  have ha2 : (0 : F) < a2 := div_pos hC2 hdt
  have ha1Gt : (0 : F) < a1 + P.Gtop := add_pos ha1 hGtop
  have ha2G2 : (0 : F) < a2 + P.G2 := add_pos ha2 hG2
  have hDpos : (0 : F) < m140_dualPathDenom P :=
    add_pos (OrderedField.mul_pos (add_pos ha1Gt hGsh) ha2G2) (OrderedField.mul_pos hG2 ha2)
  have hD_eq : (((a1 + P.Gtop) + P.Gsh) + P.G2) * (a2 + P.G2) - P.G2 * P.G2 =
      m140_dualPathDenom P := by
    dsimp only [m140_dualPathDenom]
    calc (((a1 + P.Gtop) + P.Gsh) + P.G2) * (a2 + P.G2) - P.G2 * P.G2
      _ = (((a1 + P.Gtop) + P.Gsh) * (a2 + P.G2) + (P.G2 * a2 + P.G2 * P.G2)) - P.G2 * P.G2 := by
          rw [add_mul ((a1 + P.Gtop) + P.Gsh) P.G2 (a2 + P.G2), mul_add P.G2 a2 P.G2]
      _ = ((a1 + P.Gtop) + P.Gsh) * (a2 + P.G2) + ((P.G2 * a2 + P.G2 * P.G2) - P.G2 * P.G2) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
      _ = (((a1 + P.Gtop) + P.Gsh) * (a2 + P.G2)) + (P.G2 * a2) := by
          rw [add_sub_cancel]
  have hDne : (((a1 + P.Gtop) + P.Gsh) + P.G2) * (a2 + P.G2) - P.G2 * P.G2 ≠ 0 := by
    rw [hD_eq]
    exact ne_of_gt hDpos
  have hEq1 : (((a1 + P.Gtop) + P.Gsh) + P.G2) * vA1 - P.G2 * vOut1 = (a1 + P.Gtop) * Vin := by
    have hkA : (a1 + P.Gtop) * (vA1 - Vin) + (P.Gsh * (vA1 - 0) + P.G2 * (vA1 - vOut1)) = 0 := by
      rw [sub_zero, add_mul a1 P.Gtop (vA1 - Vin), add_assoc]
      exact hKCL_A
    have hr := m140_rearrange_three_branch hkA
    rw [mul_zero, add_zero] at hr
    exact hr
  have hEq2 : (a2 + P.G2) * vOut1 - P.G2 * vA1 = 0 := by
    have hr := m140_rearrange_two_branch hKCL_Out
    rw [mul_zero] at hr
    exact hr
  have hSol := m140_solve_2x2 hEq1 hEq2 hDne
  have hvA1 : vA1 = (m140_dualPathStep1 P Vin).v1 := by
    dsimp only [m140_dualPathStep1]
    rw [hSol.1, hD_eq, mul_zero, add_zero]
    have hNum : (a2 + P.G2) * ((a1 + P.Gtop) * Vin) = ((a1 + P.Gtop) * (a2 + P.G2)) * Vin := by
      rw [← mul_assoc (a2 + P.G2) (a1 + P.Gtop) Vin, mul_comm (a2 + P.G2) (a1 + P.Gtop)]
    rw [hNum]
  have hvOut1 : vOut1 = (m140_dualPathStep1 P Vin).v2 := by
    dsimp only [m140_dualPathStep1]
    rw [hSol.2, hD_eq, mul_zero, add_zero, ← mul_assoc P.G2 (a1 + P.Gtop) Vin]
  have hvOutPos : (0 : F) < vOut1 := by
    rw [hvOut1]
    exact div_pos (OrderedField.mul_pos (OrderedField.mul_pos hG2 ha1Gt) hVin) hDpos
  have hvOutLt : vOut1 < Vin := by
    rw [hvOut1]
    dsimp only [m140_dualPathStep1]
    have hNumLt : P.G2 * (a1 + P.Gtop) < m140_dualPathDenom P := by
      dsimp only [m140_dualPathDenom]
      have hexp : (((a1 + P.Gtop) + P.Gsh) * (a2 + P.G2)) + (P.G2 * a2) =
          P.G2 * (a1 + P.Gtop) + (((a1 + P.Gtop) * a2 + P.Gsh * (a2 + P.G2)) + P.G2 * a2) := by
        rw [add_mul (a1 + P.Gtop) P.Gsh (a2 + P.G2),
            mul_add (a1 + P.Gtop) a2 P.G2,
            mul_comm (a1 + P.Gtop) P.G2,
            add_comm ((a1 + P.Gtop) * a2) (P.G2 * (a1 + P.Gtop)),
            add_assoc (P.G2 * (a1 + P.Gtop)) ((a1 + P.Gtop) * a2) (P.Gsh * (a2 + P.G2)),
            add_assoc (P.G2 * (a1 + P.Gtop)) _ (P.G2 * a2)]
      rw [hexp]
      apply lt_of_sub_pos
      rw [add_comm (P.G2 * (a1 + P.Gtop)) _, add_sub_cancel]
      exact add_pos (add_pos (OrderedField.mul_pos ha1Gt ha2) (OrderedField.mul_pos hGsh ha2G2))
        (OrderedField.mul_pos hG2 ha2)
    have hMul := mul_lt_mul_of_pos_right hNumLt hVin
    have hm := mul_lt_mul_of_pos_right hMul (inv_pos hDpos)
    rw [← div_eq_mul_inv ((P.G2 * (a1 + P.Gtop)) * Vin) _,
        mul_comm (m140_dualPathDenom P) Vin,
        ← div_eq_mul_inv (Vin * m140_dualPathDenom P) _,
        mul_div_cancel_right Vin (ne_of_gt hDpos)] at hm
    exact hm
  have hIff : m140_dualPathDcTarget P Vin < vOut1 ↔
      P.Gtop * a2 * (((a1 + P.Gtop) + P.Gsh) + P.G2) < P.G2 * P.Gsh * a1 := by
    rw [hvOut1]
    dsimp only [m140_dualPathDcTarget, m140_dualPathStep1]
    have hGtsh : (0 : F) < P.Gtop + P.Gsh := add_pos hGtop hGsh
    apply Iff.trans (m140_div_lt_div_iff hGtsh hDpos)
    let C0 := P.Gtop * (P.G2 * (a1 + P.Gtop) + P.G2 * P.Gsh)
    have hL : (P.Gtop * Vin) * m140_dualPathDenom P =
        (C0 + P.Gtop * a2 * (((a1 + P.Gtop) + P.Gsh) + P.G2)) * Vin := by
      dsimp only [m140_dualPathDenom, C0]
      rw [mul_comm P.Gtop Vin, mul_assoc Vin P.Gtop _, mul_comm Vin _]
      have hCore : P.Gtop * ((((a1 + P.Gtop) + P.Gsh) * (a2 + P.G2)) + (P.G2 * a2)) =
          P.Gtop * (P.G2 * (a1 + P.Gtop) + P.G2 * P.Gsh) +
            P.Gtop * a2 * (((a1 + P.Gtop) + P.Gsh) + P.G2) := by
        calc P.Gtop * ((((a1 + P.Gtop) + P.Gsh) * (a2 + P.G2)) + (P.G2 * a2))
          _ = P.Gtop * (((a1 + P.Gtop) + P.Gsh) * P.G2 +
                (((a1 + P.Gtop) + P.Gsh) * a2 + P.G2 * a2)) := by
              rw [mul_add ((a1 + P.Gtop) + P.Gsh) a2 P.G2,
                  add_comm (((a1 + P.Gtop) + P.Gsh) * a2) (((a1 + P.Gtop) + P.Gsh) * P.G2),
                  add_assoc]
          _ = P.Gtop * (((a1 + P.Gtop) + P.Gsh) * P.G2) +
                P.Gtop * ((((a1 + P.Gtop) + P.Gsh) + P.G2) * a2) := by
              rw [← add_mul ((a1 + P.Gtop) + P.Gsh) P.G2 a2, mul_add]
          _ = P.Gtop * (P.G2 * (a1 + P.Gtop) + P.G2 * P.Gsh) +
                P.Gtop * a2 * (((a1 + P.Gtop) + P.Gsh) + P.G2) := by
              rw [add_mul (a1 + P.Gtop) P.Gsh P.G2,
                  mul_comm (a1 + P.Gtop) P.G2, mul_comm P.Gsh P.G2,
                  mul_comm (((a1 + P.Gtop) + P.Gsh) + P.G2) a2,
                  ← mul_assoc P.Gtop a2 _]
      rw [hCore]
    have hR : ((P.G2 * (a1 + P.Gtop)) * Vin) * (P.Gtop + P.Gsh) =
        (C0 + P.G2 * P.Gsh * a1) * Vin := by
      dsimp only [C0]
      rw [mul_comm (P.G2 * (a1 + P.Gtop)) Vin, mul_assoc Vin _ (P.Gtop + P.Gsh), mul_comm Vin _]
      have hCore : (P.G2 * (a1 + P.Gtop)) * (P.Gtop + P.Gsh) =
          P.Gtop * (P.G2 * (a1 + P.Gtop) + P.G2 * P.Gsh) + P.G2 * P.Gsh * a1 := by
        calc (P.G2 * (a1 + P.Gtop)) * (P.Gtop + P.Gsh)
          _ = P.Gtop * (P.G2 * (a1 + P.Gtop)) + ((P.G2 * a1) * P.Gsh + (P.G2 * P.Gtop) * P.Gsh) := by
              rw [mul_add (P.G2 * (a1 + P.Gtop)) P.Gtop P.Gsh,
                  mul_comm (P.G2 * (a1 + P.Gtop)) P.Gtop,
                  mul_add P.G2 a1 P.Gtop, add_mul (P.G2 * a1) (P.G2 * P.Gtop) P.Gsh]
          _ = P.Gtop * (P.G2 * a1 + P.G2 * P.Gtop) + (P.Gtop * (P.G2 * P.Gsh) + P.G2 * P.Gsh * a1) := by
              have h1 : (P.G2 * a1) * P.Gsh = P.G2 * P.Gsh * a1 := by
                rw [mul_assoc P.G2 a1 P.Gsh, mul_comm a1 P.Gsh, ← mul_assoc P.G2 P.Gsh a1]
              have h2 : (P.G2 * P.Gtop) * P.Gsh = P.Gtop * (P.G2 * P.Gsh) := by
                rw [mul_assoc P.G2 P.Gtop P.Gsh, mul_comm P.G2 (P.Gtop * P.Gsh),
                    mul_assoc P.Gtop P.Gsh P.G2, mul_comm P.Gsh P.G2]
              rw [mul_add P.G2 a1 P.Gtop, h1, h2, add_comm (P.G2 * P.Gsh * a1) (P.Gtop * (P.G2 * P.Gsh))]
          _ = P.Gtop * (P.G2 * (a1 + P.Gtop) + P.G2 * P.Gsh) + P.G2 * P.Gsh * a1 := by
              rw [← mul_add P.G2 a1 P.Gtop, ← add_assoc, ← mul_add P.Gtop _ (P.G2 * P.Gsh)]
      rw [hCore]
    rw [hL, hR]
    constructor
    · intro hlt
      have hm := mul_lt_mul_of_pos_right hlt (inv_pos hVin)
      rw [← div_eq_mul_inv _ Vin, ← div_eq_mul_inv _ Vin,
          mul_div_cancel_right _ (ne_of_gt hVin),
          mul_div_cancel_right _ (ne_of_gt hVin)] at hm
      have hs := OrderedField.add_lt_add_left hm (-C0)
      rw [← add_assoc (-C0) C0 _, ← add_assoc (-C0) C0 _, neg_add_cancel C0,
          zero_add, zero_add] at hs
      exact hs
    · intro hlt
      have hs := OrderedField.add_lt_add_left hlt C0
      exact mul_lt_mul_of_pos_right hs hVin
  exact ⟨hvA1, hvOut1, hvOutPos, hvOutLt, hIff⟩

-- ============================================================================
-- THEOREM 8: ZERO-START >2.5x TARGET OVERSHOOT & NON-MONOTONIC SIGN REVERSAL
-- (`vOut(0) = 0 -> vOut(1) = 14/5 > (5/2)*V_dc -> vOut(2) = 49/20 < vOut(1)`, `V_dc = 1`)
-- ============================================================================
theorem m140_common_ground_zero_start_interior_peak_sign_reversal {F : Type u} [OrderedField F] :
    let P : m140_DualPathTargetParams F := {
      Gtop := m140_natF 1,
      Gsh  := m140_natF 6,
      G2   := m140_natF 7,
      C1   := m140_natF 7,
      C2   := m140_natF 2,
      dt   := m140_natF 1
    }
    let Vin : F := m140_natF 7
    let v0 : F := 0
    let s1 := m140_dualPathStep1 P Vin
    let s2 := m140_dualPathHoldStep P Vin s1
    let Vdc := m140_dualPathDcTarget P Vin
    Vdc = m140_natF 1 ∧
    s1.v2 = m140_natF 14 / m140_natF 5 ∧
    s2.v2 = m140_natF 49 / m140_natF 20 ∧
    (m140_natF 5 / m140_natF 2) * Vdc < s1.v2 ∧
    (0 : F) < s1.v2 - v0 ∧
    s2.v2 - s1.v2 < 0 ∧
    Vdc < s2.v2 ∧ s2.v2 < s1.v2 ∧ s1.v2 < Vin := by
  intro P Vin v0 s1 s2 Vdc
  have h1_eq : (m140_natF 1 : F) = 1 := zero_add 1
  have h2 : (0 : F) < m140_natF 2 := m140_natF_succ_pos 1
  have h5 : (0 : F) < m140_natF 5 := m140_natF_succ_pos 4
  have h7 : (0 : F) < m140_natF 7 := m140_natF_succ_pos 6
  have h20 : (0 : F) < m140_natF 20 := m140_natF_succ_pos 19
  have h140 : (0 : F) < m140_natF 140 := m140_natF_succ_pos 139
  have h1p6 : (m140_natF 1 : F) + m140_natF 6 = m140_natF 7 := (m140_natF_add 1 6).symm
  have hVdc : Vdc = m140_natF 1 := by
    dsimp only [Vdc, m140_dualPathDcTarget, P, Vin]
    rw [h1p6, mul_div_cancel_right (m140_natF 1) (ne_of_gt h7)]
  have hDenom : m140_dualPathDenom P = m140_natF 140 := by
    dsimp only [m140_dualPathDenom, P]
    rw [m140_div_natF_one (m140_natF 7), m140_div_natF_one (m140_natF 2),
        ← m140_natF_add 7 1, ← m140_natF_add 8 6, ← m140_natF_add 2 7,
        ← m140_natF_mul 14 9, ← m140_natF_mul 7 2, ← m140_natF_add 126 14]
  have hs1v1 : s1.v1 = m140_natF 18 / m140_natF 5 := by
    dsimp only [s1, m140_dualPathStep1, P, Vin]
    rw [hDenom, m140_div_natF_one (m140_natF 7), m140_div_natF_one (m140_natF 2),
        ← m140_natF_add 7 1, ← m140_natF_add 2 7,
        ← m140_natF_mul 8 9, ← m140_natF_mul 72 7]
    apply (m140_div_eq_div_iff (ne_of_gt h140) (ne_of_gt h5)).mpr
    rw [← m140_natF_mul (72 * 7) 5, ← m140_natF_mul 18 140]
  have hs1v2 : s1.v2 = m140_natF 14 / m140_natF 5 := by
    dsimp only [s1, m140_dualPathStep1, P, Vin]
    rw [hDenom, m140_div_natF_one (m140_natF 7), ← m140_natF_add 7 1, ← m140_natF_mul 7 8, ← m140_natF_mul 56 7]
    apply (m140_div_eq_div_iff (ne_of_gt h140) (ne_of_gt h5)).mpr
    rw [← m140_natF_mul (56 * 7) 5, ← m140_natF_mul 14 140]
  have hs2v2 : s2.v2 = m140_natF 49 / m140_natF 20 := by
    dsimp only [s2, m140_dualPathHoldStep, P, Vin]
    rw [hDenom, hs1v1, hs1v2, m140_div_natF_one (m140_natF 7), m140_div_natF_one (m140_natF 2),
        ← m140_natF_add 7 1, ← m140_natF_add 8 6, ← m140_natF_add 14 7,
        ← m140_natF_mul 1 7]
    have hrA : (m140_natF 7 : F) * (m140_natF 18 / m140_natF 5) + m140_natF 7 =
        m140_natF 161 / m140_natF 5 := by
      apply (eq_div_iff_mul_eq (ne_of_gt h5)).mpr
      calc m140_natF 5 * (m140_natF 7 * (m140_natF 18 / m140_natF 5) + m140_natF 7)
        _ = m140_natF 7 * ((m140_natF 18 / m140_natF 5) * m140_natF 5) + m140_natF 5 * m140_natF 7 := by
            rw [mul_add, ← mul_assoc (m140_natF 5) (m140_natF 7) _,
                mul_comm (m140_natF 5) (m140_natF 7), mul_assoc (m140_natF 7),
                mul_comm (m140_natF 5) (m140_natF 18 / m140_natF 5)]
        _ = m140_natF 7 * m140_natF 18 + m140_natF 5 * m140_natF 7 := by
            rw [div_mul_cancel _ (ne_of_gt h5)]
        _ = m140_natF 161 := by
            rw [← m140_natF_mul 7 18, ← m140_natF_mul 5 7, ← m140_natF_add (7 * 18) (5 * 7)]
    have hrO : (m140_natF 2 : F) * (m140_natF 14 / m140_natF 5) = m140_natF 28 / m140_natF 5 := by
      apply (eq_div_iff_mul_eq (ne_of_gt h5)).mpr
      calc m140_natF 5 * (m140_natF 2 * (m140_natF 14 / m140_natF 5))
        _ = m140_natF 2 * ((m140_natF 14 / m140_natF 5) * m140_natF 5) := by
            rw [← mul_assoc, mul_comm (m140_natF 5) (m140_natF 2), mul_assoc,
                mul_comm (m140_natF 5) _]
        _ = m140_natF 28 := by
            rw [div_mul_cancel _ (ne_of_gt h5), ← m140_natF_mul 2 14]
    rw [hrA, hrO]
    apply (m140_div_eq_div_iff (ne_of_gt h140) (ne_of_gt h20)).mpr
    have h20eq : (m140_natF 20 : F) = m140_natF 5 * m140_natF 4 := m140_natF_mul 5 4
    rw [h20eq, add_mul,
        ← mul_assoc (m140_natF 7 * _) (m140_natF 5) (m140_natF 4),
        ← mul_assoc (m140_natF 21 * _) (m140_natF 5) (m140_natF 4),
        mul_assoc (m140_natF 7) _ (m140_natF 5),
        mul_assoc (m140_natF 21) _ (m140_natF 5),
        div_mul_cancel _ (ne_of_gt h5), div_mul_cancel _ (ne_of_gt h5),
        ← m140_natF_mul 7 161, ← m140_natF_mul (7 * 161) 4,
        ← m140_natF_mul 21 28, ← m140_natF_mul (21 * 28) 4,
        ← m140_natF_add (7 * 161 * 4) (21 * 28 * 4),
        ← m140_natF_mul 49 140]
  have hOver25 : (m140_natF 5 / m140_natF 2) * Vdc < s1.v2 := by
    rw [hVdc, h1_eq, mul_one, hs1v2]
    apply (m140_div_lt_div_iff h2 h5).mpr
    rw [← m140_natF_mul 5 5, ← m140_natF_mul 14 2]
    have hSplit : (m140_natF (14 * 2) : F) = m140_natF (5 * 5) + m140_natF 3 :=
      m140_natF_add 25 3
    rw [hSplit]
    apply lt_of_sub_pos
    rw [add_comm (m140_natF 25) (m140_natF 3), add_sub_cancel]
    exact m140_natF_succ_pos 2
  have hRise : (0 : F) < s1.v2 - v0 := by
    dsimp only [v0]
    rw [sub_zero, hs1v2]
    exact div_pos (m140_natF_succ_pos 13) h5
  have hs2_lt_s1 : s2.v2 < s1.v2 := by
    rw [hs2v2, hs1v2]
    apply (m140_div_lt_div_iff h20 h5).mpr
    rw [← m140_natF_mul 49 5, ← m140_natF_mul 14 20]
    have hSplit : (m140_natF (14 * 20) : F) = m140_natF (49 * 5) + m140_natF 35 :=
      m140_natF_add 245 35
    rw [hSplit]
    apply lt_of_sub_pos
    rw [add_comm (m140_natF 245) (m140_natF 35), add_sub_cancel]
    exact m140_natF_succ_pos 34
  have hFall : s2.v2 - s1.v2 < 0 := m140_sub_neg_iff_lt.mpr hs2_lt_s1
  have hVdc_lt_s2 : Vdc < s2.v2 := by
    rw [hVdc, hs2v2]
    have h1div : (m140_natF 1 : F) = m140_natF 1 / m140_natF 1 := (m140_div_natF_one (m140_natF 1)).symm
    rw [h1div]
    apply (m140_div_lt_div_iff (m140_natF_succ_pos 0) h20).mpr
    rw [← m140_natF_mul 1 20, ← m140_natF_mul 49 1]
    have hSplit : (m140_natF (49 * 1) : F) = m140_natF (1 * 20) + m140_natF 29 :=
      m140_natF_add 20 29
    rw [hSplit]
    apply lt_of_sub_pos
    rw [add_comm (m140_natF 20) (m140_natF 29), add_sub_cancel]
    exact m140_natF_succ_pos 28
  have hs1_lt_Vin : s1.v2 < Vin := by
    rw [hs1v2]
    dsimp only [Vin]
    have h7div : (m140_natF 7 : F) = m140_natF 7 / m140_natF 1 := (m140_div_natF_one (m140_natF 7)).symm
    rw [h7div]
    apply (m140_div_lt_div_iff h5 (m140_natF_succ_pos 0)).mpr
    rw [← m140_natF_mul 14 1, ← m140_natF_mul 7 5]
    have hSplit : (m140_natF (7 * 5) : F) = m140_natF (14 * 1) + m140_natF 21 :=
      m140_natF_add 14 21
    rw [hSplit]
    apply lt_of_sub_pos
    rw [add_comm (m140_natF 14) (m140_natF 21), add_sub_cancel]
    exact m140_natF_succ_pos 20
  exact ⟨hVdc, hs1v2, hs2v2, hOver25, hRise, hFall, hVdc_lt_s2, hs2_lt_s1, hs1_lt_Vin⟩

-- ============================================================================
-- THEOREM 9: PASSIVE RC WHEATSTONE BRIDGE INITIAL NEGATIVE UNDERSHOOT & REVERSAL
-- ============================================================================
theorem m140_passive_rc_bridge_initial_negative_undershoot_iff {F : Type u} [OrderedField F]
    (P : m140_BridgeRCParams F) (Vin : F)
    (hVin : (0 : F) < Vin)
    (hGp1 : (0 : F) < P.Gp1) (hGp2 : (0 : F) < P.Gp2) (hCp : (0 : F) < P.Cp)
    (hGm1 : (0 : F) < P.Gm1) (hGm2 : (0 : F) < P.Gm2) (hCm : (0 : F) < P.Cm)
    (hdt : (0 : F) < P.dt) :
    let vP1 := m140_bridgeArmStep P.Gp1 P.Gp2 P.Cp P.dt Vin 0
    let vM1 := m140_bridgeArmStep P.Gm1 P.Gm2 P.Cm P.dt Vin 0
    let vP_dc := m140_bridgeArmDc P.Gp1 P.Gp2 Vin
    let vM_dc := m140_bridgeArmDc P.Gm1 P.Gm2 Vin
    (0 : F) < vP1 ∧ vP1 < Vin ∧
    (0 : F) < vM1 ∧ vM1 < Vin ∧
    ((0 : F) < vP_dc - vM_dc ↔ P.Gm1 * P.Gp2 < P.Gp1 * P.Gm2) ∧
    (vP1 - vM1 < 0 ↔
      P.Gp1 * (((P.Cm / P.dt) + P.Gm1) + P.Gm2) <
        P.Gm1 * (((P.Cp / P.dt) + P.Gp1) + P.Gp2)) := by
  intro vP1 vM1 vP_dc vM_dc
  let ap := P.Cp / P.dt
  let am := P.Cm / P.dt
  have hap : (0 : F) < ap := div_pos hCp hdt
  have ham : (0 : F) < am := div_pos hCm hdt
  have hDp : (0 : F) < (ap + P.Gp1) + P.Gp2 := add_pos (add_pos hap hGp1) hGp2
  have hDm : (0 : F) < (am + P.Gm1) + P.Gm2 := add_pos (add_pos ham hGm1) hGm2
  have hvP1_eq : vP1 = (P.Gp1 * Vin) / ((ap + P.Gp1) + P.Gp2) := by
    dsimp only [vP1, m140_bridgeArmStep]
    rw [mul_zero, zero_add]
  have hvM1_eq : vM1 = (P.Gm1 * Vin) / ((am + P.Gm1) + P.Gm2) := by
    dsimp only [vM1, m140_bridgeArmStep]
    rw [mul_zero, zero_add]
  have hvP1_pos : (0 : F) < vP1 := by
    rw [hvP1_eq]
    exact div_pos (OrderedField.mul_pos hGp1 hVin) hDp
  have hvM1_pos : (0 : F) < vM1 := by
    rw [hvM1_eq]
    exact div_pos (OrderedField.mul_pos hGm1 hVin) hDm
  have hvP1_lt : vP1 < Vin := by
    rw [hvP1_eq]
    have hlt : P.Gp1 * Vin < ((ap + P.Gp1) + P.Gp2) * Vin := by
      apply mul_lt_mul_of_pos_right _ hVin
      apply lt_of_sub_pos
      have hSub : ((ap + P.Gp1) + P.Gp2) - P.Gp1 = ap + P.Gp2 := by
        rw [add_comm ap P.Gp1, add_assoc P.Gp1 ap P.Gp2, add_comm P.Gp1 (ap + P.Gp2), add_sub_cancel]
      rw [hSub]
      exact add_pos hap hGp2
    have hm := mul_lt_mul_of_pos_right hlt (inv_pos hDp)
    rw [← div_eq_mul_inv (P.Gp1 * Vin) _,
        mul_comm ((ap + P.Gp1) + P.Gp2) Vin,
        ← div_eq_mul_inv (Vin * ((ap + P.Gp1) + P.Gp2)) _,
        mul_div_cancel_right Vin (ne_of_gt hDp)] at hm
    exact hm
  have hvM1_lt : vM1 < Vin := by
    rw [hvM1_eq]
    have hlt : P.Gm1 * Vin < ((am + P.Gm1) + P.Gm2) * Vin := by
      apply mul_lt_mul_of_pos_right _ hVin
      apply lt_of_sub_pos
      have hSub : ((am + P.Gm1) + P.Gm2) - P.Gm1 = am + P.Gm2 := by
        rw [add_comm am P.Gm1, add_assoc P.Gm1 am P.Gm2, add_comm P.Gm1 (am + P.Gm2), add_sub_cancel]
      rw [hSub]
      exact add_pos ham hGm2
    have hm := mul_lt_mul_of_pos_right hlt (inv_pos hDm)
    rw [← div_eq_mul_inv (P.Gm1 * Vin) _,
        mul_comm ((am + P.Gm1) + P.Gm2) Vin,
        ← div_eq_mul_inv (Vin * ((am + P.Gm1) + P.Gm2)) _,
        mul_div_cancel_right Vin (ne_of_gt hDm)] at hm
    exact hm
  have hDcIff : (0 : F) < vP_dc - vM_dc ↔ P.Gm1 * P.Gp2 < P.Gp1 * P.Gm2 := by
    have hSubIff : (0 : F) < vP_dc - vM_dc ↔ vM_dc < vP_dc :=
      ⟨lt_of_sub_pos, sub_pos_of_lt⟩
    apply Iff.trans hSubIff
    dsimp only [vP_dc, vM_dc, m140_bridgeArmDc]
    apply Iff.trans (m140_div_lt_div_iff (add_pos hGm1 hGm2) (add_pos hGp1 hGp2))
    let C0 := P.Gm1 * P.Gp1
    have hL : (P.Gm1 * Vin) * (P.Gp1 + P.Gp2) = (C0 + P.Gm1 * P.Gp2) * Vin := by
      dsimp only [C0]
      rw [mul_comm P.Gm1 Vin, mul_assoc Vin P.Gm1 _, mul_comm Vin _, mul_add]
    have hR : (P.Gp1 * Vin) * (P.Gm1 + P.Gm2) = (C0 + P.Gp1 * P.Gm2) * Vin := by
      dsimp only [C0]
      rw [mul_comm P.Gp1 Vin, mul_assoc Vin P.Gp1 _, mul_comm Vin _, mul_add, mul_comm P.Gp1 P.Gm1]
    rw [hL, hR]
    constructor
    · intro hlt
      have hm := mul_lt_mul_of_pos_right hlt (inv_pos hVin)
      rw [← div_eq_mul_inv _ Vin, ← div_eq_mul_inv _ Vin,
          mul_div_cancel_right _ (ne_of_gt hVin),
          mul_div_cancel_right _ (ne_of_gt hVin)] at hm
      have hs := OrderedField.add_lt_add_left hm (-C0)
      rw [← add_assoc (-C0) C0 _, ← add_assoc (-C0) C0 _, neg_add_cancel C0,
          zero_add, zero_add] at hs
      exact hs
    · intro hlt
      exact mul_lt_mul_of_pos_right (OrderedField.add_lt_add_left hlt C0) hVin
  have hUnderIff : vP1 - vM1 < 0 ↔
      P.Gp1 * ((am + P.Gm1) + P.Gm2) < P.Gm1 * ((ap + P.Gp1) + P.Gp2) := by
    apply Iff.trans m140_sub_neg_iff_lt
    rw [hvP1_eq, hvM1_eq]
    apply Iff.trans (m140_div_lt_div_iff hDp hDm)
    have hL : (P.Gp1 * Vin) * ((am + P.Gm1) + P.Gm2) = (P.Gp1 * ((am + P.Gm1) + P.Gm2)) * Vin := by
      rw [mul_comm P.Gp1 Vin, mul_assoc Vin P.Gp1 _, mul_comm Vin _]
    have hR : (P.Gm1 * Vin) * ((ap + P.Gp1) + P.Gp2) = (P.Gm1 * ((ap + P.Gp1) + P.Gp2)) * Vin := by
      rw [mul_comm P.Gm1 Vin, mul_assoc Vin P.Gm1 _, mul_comm Vin _]
    rw [hL, hR]
    constructor
    · intro hlt
      have hm := mul_lt_mul_of_pos_right hlt (inv_pos hVin)
      rw [← div_eq_mul_inv _ Vin, ← div_eq_mul_inv _ Vin,
          mul_div_cancel_right _ (ne_of_gt hVin),
          mul_div_cancel_right _ (ne_of_gt hVin)] at hm
      exact hm
    · intro hlt
      exact mul_lt_mul_of_pos_right hlt hVin
  exact ⟨hvP1_pos, hvP1_lt, hvM1_pos, hvM1_lt, hDcIff, hUnderIff⟩

-- ============================================================================
-- THEOREM 10: TWO-STEP FLOATING-CAPACITOR COMMON-GROUND RAIL-BOUND DICHOTOMY
-- ============================================================================
theorem m140_common_ground_floating_cap_step2_rail_dichotomy {F : Type u} [OrderedField F]
    {a G Vin v3_1 v2_1 v3_2 v2_2 u2_1 u3_1 u2_2 u3_2 : F}
    (ha : (0 : F) < a) (hG : (0 : F) < G) (hVin : (0 : F) < Vin)
    (hCR1_3 : (m140_natF 2 * a + G) * v3_1 - a * v2_1 = a * Vin)
    (hCR1_2 : (m140_natF 2 * a + G) * v2_1 - a * v3_1 = 0)
    (hCR2_3 : (m140_natF 2 * a + G) * v3_2 - a * v2_2 = a * v3_1 + a * (v3_1 - v2_1))
    (hCR2_2 : (m140_natF 2 * a + G) * v2_2 - a * v3_2 = a * v2_1 + a * (v2_1 - v3_1))
    (hBoot1_2 : (m140_natF 2 * a + G) * u2_1 - a * u3_1 = (a + G) * Vin)
    (hBoot1_3 : (m140_natF 2 * a + G) * u3_1 - a * u2_1 = G * Vin)
    (hBoot2_2 : (m140_natF 2 * a + G) * u2_2 - a * u3_2 =
      (a * u2_1 + G * Vin) + a * (u2_1 - u3_1))
    (hBoot2_3 : (m140_natF 2 * a + G) * u3_2 - a * u2_2 =
      (a * u3_1 + G * Vin) + a * (u3_1 - u2_1)) :
    let D := m140_symFloatingDenom a G
    v2_1 = (sq a * Vin) / D ∧
    (0 : F) < v2_1 ∧ v2_1 < Vin ∧
    u2_1 = Vin - v2_1 ∧
    (0 : F) < u2_1 ∧ u2_1 < Vin ∧
    v2_2 = ((sq a * (m140_natF 3 * sq a - sq G)) * Vin) / sq D ∧
    u2_2 = Vin - v2_2 ∧
    (v2_2 < 0 ↔ m140_natF 3 * sq a < sq G) ∧
    (Vin < u2_2 ↔ m140_natF 3 * sq a < sq G) := by
  intro D
  have h1 : (m140_natF 1 : F) = 1 := zero_add 1
  have h2_eq : (m140_natF 2 : F) = 1 + 1 := by
    calc (m140_natF 2 : F)
      _ = m140_natF 1 + m140_natF 1 := m140_natF_add 1 1
      _ = 1 + 1 := by rw [h1]
  have h3_eq : (m140_natF 3 : F) = m140_natF 2 + 1 := rfl
  have h3pos : (0 : F) < m140_natF 3 := m140_natF_succ_pos 2
  have hDpos : (0 : F) < D :=
    OrderedField.mul_pos (add_pos ha hG) (add_pos (OrderedField.mul_pos h3pos ha) hG)
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hSqDpos : (0 : F) < sq D := OrderedField.mul_pos hDpos hDpos
  have hDiffA : (m140_natF 2 * a + G) - a = a + G := by
    rw [h2_eq, add_mul, one_mul, add_assoc a a G, add_comm a (a + G), add_sub_cancel]
  have hSumA : (m140_natF 2 * a + G) + a = m140_natF 3 * a + G := by
    rw [h3_eq, add_mul, one_mul, add_comm (m140_natF 2 * a) G,
        add_assoc G (m140_natF 2 * a) a, add_comm G _]
  have hDet : (m140_natF 2 * a + G) * (m140_natF 2 * a + G) - a * a = D := by
    dsimp only [D, m140_symFloatingDenom]
    have hSqDiff : ∀ x y : F, x * x - y * y = (x - y) * (x + y) := by
      intro x y
      apply Eq.symm
      calc (x - y) * (x + y)
        _ = (x - y) * x + (x - y) * y := mul_add (x - y) x y
        _ = (x * x - y * x) + (x * y - y * y) := by rw [sub_mul, sub_mul]
        _ = x * x - y * y := by rw [mul_comm y x, sub_add_sub_cancel]
    rw [hSqDiff (m140_natF 2 * a + G) a, hDiffA, hSumA]
  have hDetNe : (m140_natF 2 * a + G) * (m140_natF 2 * a + G) - a * a ≠ 0 := by
    rw [hDet]
    exact hDne
  have hSol1 := m140_solve_2x2 hCR1_3 hCR1_2 hDetNe
  have hv3_1_mul : D * v3_1 = ((m140_natF 2 * a + G) * a) * Vin := by
    have hv3_1 : v3_1 = (((m140_natF 2 * a + G) * a) * Vin) / D := by
      rw [hSol1.1, hDet, mul_zero, add_zero, mul_assoc (m140_natF 2 * a + G) a Vin]
    exact (eq_div_iff_mul_eq hDne).mp hv3_1
  have hv2_1 : v2_1 = (sq a * Vin) / D := by
    dsimp only [sq]
    rw [hSol1.2, hDet, mul_zero, add_zero, mul_assoc a a Vin]
  have hv2_1_mul : D * v2_1 = (a * a) * Vin := (eq_div_iff_mul_eq hDne).mp hv2_1
  have hv2_1_pos : (0 : F) < v2_1 := by
    rw [hv2_1]
    exact div_pos (OrderedField.mul_pos (OrderedField.mul_pos ha ha) hVin) hDpos
  have hv2_1_lt : v2_1 < Vin := by
    rw [hv2_1]
    have ha_lt1 : a < a + G := by
      apply lt_of_sub_pos
      rw [add_comm a G, add_sub_cancel]
      exact hG
    have ha_lt2 : a < m140_natF 3 * a + G := by
      have h3a : m140_natF 3 * a + G = a + (m140_natF 2 * a + G) := by
        rw [h3_eq, add_comm (m140_natF 2) 1, add_mul, one_mul, add_assoc]
      rw [h3a]
      apply lt_of_sub_pos
      rw [add_comm a _, add_sub_cancel]
      exact add_pos (OrderedField.mul_pos (m140_natF_succ_pos 1) ha) hG
    have hSqLt : sq a < D := by
      dsimp only [sq, D, m140_symFloatingDenom]
      exact OrderedField.lt_trans
        (mul_lt_mul_of_pos_right ha_lt1 ha)
        (mul_lt_mul_of_pos_left ha_lt2 (add_pos ha hG))
    have hm := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hSqLt hVin) (inv_pos hDpos)
    rw [← div_eq_mul_inv (sq a * Vin) D, mul_comm D Vin, ← div_eq_mul_inv (Vin * D) D,
        mul_div_cancel_right Vin hDne] at hm
    exact hm
  -- Prove Step-1 bootstrap complementarity: `u2_1 = Vin - v2_1` and `u3_1 = Vin - v3_1`
  have hComp1_2 : (m140_natF 2 * a + G) * (Vin - v2_1) - a * (Vin - v3_1) = (a + G) * Vin := by
    rw [m140_linear_comb_complement, hDiffA, hCR1_2, sub_zero]
  have hComp1_3 : (m140_natF 2 * a + G) * (Vin - v3_1) - a * (Vin - v2_1) = G * Vin := by
    rw [m140_linear_comb_complement, hDiffA, hCR1_3, ← sub_mul, add_comm a G, add_sub_cancel]
  have huSol1 := m140_solve_2x2 hBoot1_2 hBoot1_3 hDetNe
  have hcSol1 := m140_solve_2x2 hComp1_2 hComp1_3 hDetNe
  have hu2_1 : u2_1 = Vin - v2_1 := huSol1.1.trans hcSol1.1.symm
  have hu3_1 : u3_1 = Vin - v3_1 := huSol1.2.trans hcSol1.2.symm
  have hu2_1_pos : (0 : F) < u2_1 := by
    rw [hu2_1]
    exact sub_pos_of_lt hv2_1_lt
  have hu2_1_lt : u2_1 < Vin := by
    rw [hu2_1]
    apply lt_of_sub_pos
    have hSub : Vin - (Vin - v2_1) = v2_1 := by
      rw [sub_eq_add_neg Vin _, neg_sub, add_comm Vin (v2_1 - Vin), sub_add_cancel]
    rw [hSub]
    exact hv2_1_pos
  -- Closed-form Step-2 below-ground formula `v2_2`
  have hSol2 := m140_solve_2x2 hCR2_3 hCR2_2 hDetNe
  have hv2_2 : v2_2 = ((sq a * (m140_natF 3 * sq a - sq G)) * Vin) / sq D := by
    rw [hSol2.2, hDet]
    apply (eq_div_iff_mul_eq (mul_ne_zero hDne hDne)).mpr
    dsimp only [sq]
    have hL : (D * D) * ((a * (a * v3_1 + a * (v3_1 - v2_1)) +
        (m140_natF 2 * a + G) * (a * v2_1 + a * (v2_1 - v3_1))) / D) =
        a * (a * (D * v3_1) + a * (D * v3_1 - D * v2_1)) +
        (m140_natF 2 * a + G) * (a * (D * v2_1) + a * (D * v2_1 - D * v3_1)) := by
      calc (D * D) * ((a * (a * v3_1 + a * (v3_1 - v2_1)) +
              (m140_natF 2 * a + G) * (a * v2_1 + a * (v2_1 - v3_1))) / D)
        _ = D * (D * ((a * (a * v3_1 + a * (v3_1 - v2_1)) +
              (m140_natF 2 * a + G) * (a * v2_1 + a * (v2_1 - v3_1))) / D)) := mul_assoc D D _
        _ = D * (a * (a * v3_1 + a * (v3_1 - v2_1)) +
              (m140_natF 2 * a + G) * (a * v2_1 + a * (v2_1 - v3_1))) := by
            rw [mul_div_cancel_left _ hDne]
        _ = a * (a * (D * v3_1) + a * (D * v3_1 - D * v2_1)) +
              (m140_natF 2 * a + G) * (a * (D * v2_1) + a * (D * v2_1 - D * v3_1)) := by
            have hPush : ∀ (k x y : F), D * (k * (a * x + a * (x - y))) =
                k * (a * (D * x) + a * (D * x - D * y)) := by
              intro k x y
              rw [← mul_assoc D k _, mul_comm D k, mul_assoc k D _,
                  mul_add D (a * x) (a * (x - y)),
                  ← mul_assoc D a x, mul_comm D a, mul_assoc a D x,
                  ← mul_assoc D a (x - y), mul_comm D a, mul_assoc a D (x - y),
                  mul_sub D x y]
            rw [mul_add D, hPush a v3_1 v2_1, hPush (m140_natF 2 * a + G) v2_1 v3_1]
    rw [hL, hv3_1_mul, hv2_1_mul]
    have hDiffS : (m140_natF 2 * a + G) * a - a * a = (a + G) * a := by
      rw [← sub_mul, hDiffA]
    have hTerm1 : a * (((m140_natF 2 * a + G) * a) * Vin) +
        a * (((m140_natF 2 * a + G) * a) * Vin - (a * a) * Vin) =
        ((a * a) * (m140_natF 3 * a + m140_natF 2 * G)) * Vin := by
      rw [← sub_mul, hDiffS, ← mul_add a, ← add_mul,
          ← add_mul (m140_natF 2 * a + G) (a + G) a,
          ← mul_assoc a (_ * a) Vin]
      have hMid : (m140_natF 2 * a + G) + (a + G) = m140_natF 3 * a + m140_natF 2 * G := by
        have h3a_eq : m140_natF 2 * a + a = m140_natF 3 * a := by
          rw [h3_eq, add_mul (m140_natF 2) 1 a, one_mul]
        have h2G_eq : G + G = m140_natF 2 * G := by
          rw [h2_eq, add_mul (1 : F) 1 G, one_mul]
        rw [add_add_add_comm (m140_natF 2 * a) G a G, h3a_eq, h2G_eq]
      rw [hMid, mul_comm (m140_natF 3 * a + m140_natF 2 * G) a, ← mul_assoc a a _]
    have hTerm2 : a * ((a * a) * Vin) +
        a * ((a * a) * Vin - ((m140_natF 2 * a + G) * a) * Vin) =
        -(((a * a) * G) * Vin) := by
      have hNegDiff : (a * a) - ((m140_natF 2 * a + G) * a) = -(G * a) - a * a := by
        calc (a * a) - ((m140_natF 2 * a + G) * a)
          _ = -(((m140_natF 2 * a + G) * a) - (a * a)) := (neg_sub _ _).symm
          _ = -((a + G) * a) := by rw [hDiffS]
          _ = -(G * a) - a * a := by
              rw [add_mul a G a, neg_add, add_comm (-(a * a)) (-(G * a)), ← sub_eq_add_neg]
      rw [← sub_mul, hNegDiff, ← mul_add a, ← add_mul,
          add_comm (a * a) (-(G * a) - a * a), sub_add_cancel,
          neg_mul (G * a) Vin, mul_neg a ((G * a) * Vin),
          ← mul_assoc a (G * a) Vin, ← mul_assoc a G a,
          mul_comm a G, mul_assoc G a a, mul_comm G (a * a)]
    rw [hTerm1, hTerm2, mul_neg, ← sub_eq_add_neg,
        ← mul_assoc a ((a * a) * (m140_natF 3 * a + m140_natF 2 * G)) Vin,
        ← mul_assoc (m140_natF 2 * a + G) ((a * a) * G) Vin,
        ← sub_mul]
    have hCore : a * ((a * a) * (m140_natF 3 * a + m140_natF 2 * G)) -
        (m140_natF 2 * a + G) * ((a * a) * G) =
        (a * a) * (m140_natF 3 * (a * a) - G * G) := by
      have hA : a * ((a * a) * (m140_natF 3 * a + m140_natF 2 * G)) =
          (a * a) * (m140_natF 3 * (a * a) + (m140_natF 2 * a) * G) := by
        rw [← mul_assoc a (a * a) _, mul_comm a (a * a), mul_assoc (a * a) a _,
            mul_add a (m140_natF 3 * a) (m140_natF 2 * G),
            ← mul_assoc a (m140_natF 3) a, mul_comm a (m140_natF 3), mul_assoc (m140_natF 3) a a,
            ← mul_assoc a (m140_natF 2) G, mul_comm a (m140_natF 2)]
      have hB : (m140_natF 2 * a + G) * ((a * a) * G) =
          (a * a) * ((m140_natF 2 * a) * G + G * G) := by
        rw [← mul_assoc (m140_natF 2 * a + G) (a * a) G,
            mul_comm (m140_natF 2 * a + G) (a * a),
            mul_assoc (a * a) (m140_natF 2 * a + G) G,
            add_mul (m140_natF 2 * a) G G]
      rw [hA, hB, ← mul_sub (a * a),
          sub_eq_add_neg (m140_natF 3 * (a * a) + (m140_natF 2 * a) * G) _,
          neg_add, add_assoc (m140_natF 3 * (a * a)) ((m140_natF 2 * a) * G) _,
          ← add_assoc ((m140_natF 2 * a) * G) (-((m140_natF 2 * a) * G)) (-(G * G)),
          add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [hCore]
  -- Step-2 bootstrap complementarity: `u2_2 = Vin - v2_2`
  have hDiff1 : u2_1 - u3_1 = -(v2_1 - v3_1) := by
    rw [hu2_1, hu3_1, sub_eq_add_neg (Vin - v2_1) (Vin - v3_1), neg_sub,
        add_comm (Vin - v2_1) (v3_1 - Vin), sub_add_sub_cancel, ← neg_sub]
  have hDiff1_rev : u3_1 - u2_1 = -(v3_1 - v2_1) := by
    rw [← neg_sub u2_1 u3_1, hDiff1, neg_neg, ← neg_sub v3_1 v2_1]
  have hComp2_2 : (m140_natF 2 * a + G) * (Vin - v2_2) - a * (Vin - v3_2) =
      (a * u2_1 + G * Vin) + a * (u2_1 - u3_1) := by
    rw [m140_linear_comb_complement, hDiffA, hCR2_2, hDiff1, hu2_1, mul_sub a Vin v2_1,
        mul_neg a (v2_1 - v3_1), add_mul a G Vin]
    calc (a * Vin + G * Vin) - (a * v2_1 + a * (v2_1 - v3_1))
      _ = ((a * Vin + (-(a * v2_1))) + G * Vin) + (-(a * (v2_1 - v3_1))) := by
          rw [sub_eq_add_neg, neg_add,
              add_add_add_comm (a * Vin) (G * Vin) (-(a * v2_1)) (-(a * (v2_1 - v3_1))),
              ← add_assoc (a * Vin + -(a * v2_1)) (G * Vin) (-(a * (v2_1 - v3_1)))]
      _ = ((a * Vin - a * v2_1) + G * Vin) + (-(a * (v2_1 - v3_1))) := by
          rw [← sub_eq_add_neg (a * Vin) (a * v2_1)]
  have hComp2_3 : (m140_natF 2 * a + G) * (Vin - v3_2) - a * (Vin - v2_2) =
      (a * u3_1 + G * Vin) + a * (u3_1 - u2_1) := by
    rw [m140_linear_comb_complement, hDiffA, hCR2_3, hDiff1_rev, hu3_1, mul_sub a Vin v3_1,
        mul_neg a (v3_1 - v2_1), add_mul a G Vin]
    calc (a * Vin + G * Vin) - (a * v3_1 + a * (v3_1 - v2_1))
      _ = ((a * Vin + (-(a * v3_1))) + G * Vin) + (-(a * (v3_1 - v2_1))) := by
          rw [sub_eq_add_neg, neg_add,
              add_add_add_comm (a * Vin) (G * Vin) (-(a * v3_1)) (-(a * (v3_1 - v2_1))),
              ← add_assoc (a * Vin + -(a * v3_1)) (G * Vin) (-(a * (v3_1 - v2_1)))]
      _ = ((a * Vin - a * v3_1) + G * Vin) + (-(a * (v3_1 - v2_1))) := by
          rw [← sub_eq_add_neg (a * Vin) (a * v3_1)]
  have huSol2 := m140_solve_2x2 hBoot2_2 hBoot2_3 hDetNe
  have hcSol2 := m140_solve_2x2 hComp2_2 hComp2_3 hDetNe
  have hu2_2 : u2_2 = Vin - v2_2 := huSol2.1.trans hcSol2.1.symm
  have hSqaPos : (0 : F) < sq a := OrderedField.mul_pos ha ha
  have hNegIff : v2_2 < 0 ↔ m140_natF 3 * sq a < sq G := by
    rw [hv2_2]
    apply Iff.trans (m140_div_neg_iff_neg_of_pos hSqDpos)
    constructor
    · intro hlt
      have hm := mul_lt_mul_of_pos_right hlt (inv_pos hVin)
      rw [← div_eq_mul_inv _ Vin, mul_div_cancel_right _ (ne_of_gt hVin), zero_mul] at hm
      have hm2 := mul_lt_mul_of_pos_left hm (inv_pos hSqaPos)
      rw [← mul_assoc (inv (sq a)) (sq a) _, inv_mul_cancel (ne_of_gt hSqaPos),
          one_mul, mul_zero] at hm2
      exact m140_sub_neg_iff_lt.mp hm2
    · intro hlt
      have hSubNeg : m140_natF 3 * sq a - sq G < 0 := m140_sub_neg_iff_lt.mpr hlt
      have hm1 := mul_lt_mul_of_pos_left hSubNeg hSqaPos
      rw [mul_zero] at hm1
      have hm2 := mul_lt_mul_of_pos_right hm1 hVin
      rw [zero_mul] at hm2
      exact hm2
  have hOverIff : Vin < u2_2 ↔ m140_natF 3 * sq a < sq G := by
    have h1 : Vin < u2_2 ↔ v2_2 < 0 := by
      rw [hu2_2]
      constructor
      · intro hlt
        have hpos := sub_pos_of_lt hlt
        have hSub : (Vin - v2_2) - Vin = -v2_2 := by
          rw [sub_eq_add_neg (Vin - v2_2) Vin, sub_eq_add_neg Vin v2_2,
              add_comm Vin (-v2_2), add_assoc (-v2_2) Vin (-Vin),
              add_neg_cancel, add_zero]
        rw [hSub] at hpos
        have hn := OrderedField.add_lt_add_left hpos v2_2
        rw [add_zero, add_neg_cancel] at hn
        exact hn
      · intro hneg
        apply lt_of_sub_pos
        have hSub : (Vin - v2_2) - Vin = -v2_2 := by
          rw [sub_eq_add_neg (Vin - v2_2) Vin, sub_eq_add_neg Vin v2_2,
              add_comm Vin (-v2_2), add_assoc (-v2_2) Vin (-Vin),
              add_neg_cancel, add_zero]
        rw [hSub]
        exact neg_pos_of_neg hneg
    exact h1.trans hNegIff
  exact ⟨hv2_1, hv2_1_pos, hv2_1_lt, hu2_1, hu2_1_pos, hu2_1_lt,
         hv2_2, hu2_2, hNegIff, hOverIff⟩

-- ============================================================================
-- THEOREM 11: 3-TERMINAL COMMON-GROUND TWIN-T BELOW-GROUND UNDERSHOOT WITH V_dc > 0
-- (`vOut(0) = 0 -> vOut(1) = +4/39 > 0 -> vOut(2) = -1/169 < 0 -> V_dc = +1/46 > 0`)
-- ============================================================================
theorem m140_common_ground_twin_t_positive_dc_below_ground_undershoot {F : Type u} [OrderedField F] :
    let P : m140_TwinTUndershootParams F := {
      a1  := m140_natF 30,
      G1  := m140_natF 45,
      a2  := m140_natF 15,
      G2  := m140_natF 45,
      Gdc := m140_natF 1
    }
    let Vin : F := m140_natF 1
    let s1 := m140_twinTStep1 P Vin
    let s2 := m140_twinTHoldStep P Vin s1
    let Vdc := m140_twinTDcTarget P Vin
    s1.v2 = m140_natF 4 / m140_natF 39 ∧
    s2.v2 = -(m140_natF 1 / m140_natF 169) ∧
    Vdc = m140_natF 1 / m140_natF 46 ∧
    (0 : F) < s1.v2 ∧
    s2.v2 < 0 ∧
    (0 : F) < Vdc := by
  intro P Vin s1 s2 Vdc
  have h39 : (0 : F) < m140_natF 39 := m140_natF_succ_pos 38
  have h46 : (0 : F) < m140_natF 46 := m140_natF_succ_pos 45
  have h169 : (0 : F) < m140_natF 169 := m140_natF_succ_pos 168
  have h5265 : (0 : F) < m140_natF 5265 := m140_natF_succ_pos 5264
  have hDenom : m140_twinTDenom P = m140_natF 5265 := by
    dsimp only [m140_twinTDenom, P]
    rw [← m140_natF_add 30 45, ← m140_natF_add 75 15,
        ← m140_natF_add 15 45, ← m140_natF_add 60 1,
        ← m140_natF_mul 90 61, ← m140_natF_mul 15 15]
    have hSplit : (m140_natF (90 * 61) : F) = m140_natF 5265 + m140_natF (15 * 15) :=
      m140_natF_add 5265 225
    rw [hSplit, add_sub_cancel]
  have hs1v1 : s1.v1 = m140_natF 41 / m140_natF 117 := by
    have h117 : (0 : F) < m140_natF 117 := m140_natF_succ_pos 116
    dsimp only [s1, m140_twinTStep1, P, Vin]
    rw [hDenom, ← m140_natF_add 15 45, ← m140_natF_add 60 1,
        ← m140_natF_mul 30 1, ← m140_natF_mul 1 1,
        ← m140_natF_mul 61 30, ← m140_natF_mul 15 1, ← m140_natF_add 1830 15]
    apply (m140_div_eq_div_iff (ne_of_gt h5265) (ne_of_gt h117)).mpr
    rw [← m140_natF_mul 1845 117, ← m140_natF_mul 41 5265]
  have hs1v2 : s1.v2 = m140_natF 4 / m140_natF 39 := by
    dsimp only [s1, m140_twinTStep1, P, Vin]
    rw [hDenom, ← m140_natF_add 30 45, ← m140_natF_add 75 15,
        ← m140_natF_mul 30 1, ← m140_natF_mul 1 1,
        ← m140_natF_mul 15 30, ← m140_natF_mul 90 1, ← m140_natF_add 450 90]
    apply (m140_div_eq_div_iff (ne_of_gt h5265) (ne_of_gt h39)).mpr
    rw [← m140_natF_mul 540 39, ← m140_natF_mul 4 5265]
  have hs2v2 : s2.v2 = -(m140_natF 1 / m140_natF 169) := by
    have h117 : (0 : F) < m140_natF 117 := m140_natF_succ_pos 116
    dsimp only [s2, m140_twinTHoldStep, P, Vin]
    rw [hDenom, hs1v1, hs1v2, ← m140_natF_add 30 45, ← m140_natF_add 75 15, ← m140_natF_mul 1 1]
    have hDiff : (m140_natF 41 : F) / m140_natF 117 - m140_natF 4 / m140_natF 39 =
        m140_natF 29 / m140_natF 117 := by
      have h4_39 : m140_natF 4 / m140_natF 39 = (m140_natF 12 : F) / m140_natF 117 := by
        apply (m140_div_eq_div_iff (ne_of_gt h39) (ne_of_gt h117)).mpr
        rw [← m140_natF_mul 4 117, ← m140_natF_mul 12 39]
      rw [h4_39, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]
      have h41 : (m140_natF 41 : F) = m140_natF 29 + m140_natF 12 := m140_natF_add 29 12
      rw [h41, add_sub_cancel]
    have hDiffNeg : (m140_natF 4 : F) / m140_natF 39 - m140_natF 41 / m140_natF 117 =
        -(m140_natF 29 / m140_natF 117) := by
      rw [← neg_sub (m140_natF 41 / m140_natF 117), hDiff]
    rw [hDiff, hDiffNeg]
    have hrA : (m140_natF 30 : F) * (m140_natF 41 / m140_natF 117) +
        m140_natF 15 * (m140_natF 29 / m140_natF 117) = m140_natF 555 / m140_natF 39 := by
      rw [div_eq_mul_inv (m140_natF 41), div_eq_mul_inv (m140_natF 29),
          ← mul_assoc (m140_natF 30), ← mul_assoc (m140_natF 15),
          ← add_mul, ← div_eq_mul_inv,
          ← m140_natF_mul 30 41, ← m140_natF_mul 15 29, ← m140_natF_add 1230 435]
      apply (m140_div_eq_div_iff (ne_of_gt h117) (ne_of_gt h39)).mpr
      rw [← m140_natF_mul 1665 39, ← m140_natF_mul 555 117]
    have hrO : (m140_natF 1 : F) + m140_natF 15 * (-(m140_natF 29 / m140_natF 117)) =
        -(m140_natF 106 / m140_natF 39) := by
      have h15_29 : (m140_natF 15 : F) * (m140_natF 29 / m140_natF 117) = m140_natF 145 / m140_natF 39 := by
        rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv, ← m140_natF_mul 15 29]
        apply (m140_div_eq_div_iff (ne_of_gt h117) (ne_of_gt h39)).mpr
        rw [← m140_natF_mul 435 39, ← m140_natF_mul 145 117]
      have h1_39 : (m140_natF 1 : F) = m140_natF 39 / m140_natF 39 := by
        apply (eq_div_iff_mul_eq (ne_of_gt h39)).mpr
        rw [← m140_natF_mul 39 1]
      rw [mul_neg, h15_29, h1_39, ← sub_eq_add_neg, div_eq_mul_inv (m140_natF 39),
          div_eq_mul_inv (m140_natF 145), ← sub_mul,
          ← neg_sub (m140_natF 145) (m140_natF 39)]
      have h145 : (m140_natF 145 : F) = m140_natF 106 + m140_natF 39 := m140_natF_add 106 39
      rw [h145, add_sub_cancel, neg_mul, ← div_eq_mul_inv]
    rw [hrA, hrO]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h5265)).mpr
    apply eq_of_mul_right_cancel (ne_of_gt h169)
    have hRHS : ((m140_natF 5265 : F) * (-(m140_natF 1 / m140_natF 169))) * m140_natF 169 =
        -(m140_natF 5265) := by
      rw [mul_neg, neg_mul, mul_assoc, div_mul_cancel _ (ne_of_gt h169),
          ← m140_natF_mul 5265 1]
    have hLHS : ((m140_natF 15 : F) * (m140_natF 555 / m140_natF 39) +
        m140_natF 90 * (-(m140_natF 106 / m140_natF 39))) * m140_natF 169 =
        -(m140_natF 5265) := by
      -- Multiply by 3 on the right to cancel `/ 39` since `169 * 3 = 39 * 13`!
      apply eq_of_mul_right_cancel (ne_of_gt (m140_natF_succ_pos 2))
      have h169x3 : (m140_natF 169 : F) * m140_natF 3 = m140_natF 39 * m140_natF 13 := by
        rw [← m140_natF_mul 169 3, ← m140_natF_mul 39 13]
      rw [mul_assoc _ (m140_natF 169) (m140_natF 3), h169x3,
          mul_neg (m140_natF 90), add_mul,
          ← mul_assoc (m140_natF 15 * _) (m140_natF 39) (m140_natF 13),
          ← mul_assoc (-(m140_natF 90 * _)) (m140_natF 39) (m140_natF 13),
          mul_assoc (m140_natF 15) _ (m140_natF 39),
          neg_mul (m140_natF 90 * _) (m140_natF 39),
          mul_assoc (m140_natF 90) _ (m140_natF 39),
          div_mul_cancel _ (ne_of_gt h39), div_mul_cancel _ (ne_of_gt h39),
          neg_mul (m140_natF 90 * m140_natF 106) (m140_natF 13),
          ← m140_natF_mul 15 555, ← m140_natF_mul (15 * 555) 13,
          ← m140_natF_mul 90 106, ← m140_natF_mul (90 * 106) 13,
          neg_mul (m140_natF 5265) (m140_natF 3), ← m140_natF_mul 5265 3,
          ← sub_eq_add_neg, ← neg_sub (m140_natF (90 * 106 * 13)) (m140_natF (15 * 555 * 13))]
      have hSplit : (m140_natF (90 * 106 * 13) : F) =
          m140_natF (5265 * 3) + m140_natF (15 * 555 * 13) :=
        m140_natF_add 15795 108225
      rw [hSplit, add_sub_cancel]
    exact hRHS.trans hLHS.symm
  have hVdc : Vdc = m140_natF 1 / m140_natF 46 := by
    dsimp only [Vdc, m140_twinTDcTarget, P, Vin]
    rw [← m140_natF_mul 1 1, ← m140_natF_add 45 1]
  have hs1Pos : (0 : F) < s1.v2 := by
    rw [hs1v2]
    exact div_pos (m140_natF_succ_pos 3) h39
  have hs2Neg : s2.v2 < 0 := by
    rw [hs2v2]
    have hPos : (0 : F) < m140_natF 1 / m140_natF 169 := div_pos (m140_natF_succ_pos 0) h169
    have hn := OrderedField.add_lt_add_left hPos (-(m140_natF 1 / m140_natF 169))
    rw [add_zero, neg_add_cancel] at hn
    exact hn
  have hVdcPos : (0 : F) < Vdc := by
    rw [hVdc]
    exact div_pos (m140_natF_succ_pos 0) h46
  exact ⟨hs1v2, hs2v2, hVdc, hs1Pos, hs2Neg, hVdcPos⟩

-- ============================================================================
-- THEOREM 12: UNIFIED RATIONAL HARDWARE MASTER WITNESS ACROSS ALL FOUR FACETS
-- ============================================================================
theorem m140_inductorless_rc_dichotomy_rational_cots_master_witness {F : Type u} [OrderedField F] :
    let Pcauer : m140_Cauer2Params F := {
      G1 := m140_natF 1, G2 := m140_natF 1,
      C1 := m140_natF 1, C2 := m140_natF 1, dt := m140_natF 1
    }
    let Pdual : m140_DualPathTargetParams F := {
      Gtop := m140_natF 1, Gsh := m140_natF 6, G2 := m140_natF 7,
      C1 := m140_natF 7, C2 := m140_natF 2, dt := m140_natF 1
    }
    let Pbr : m140_BridgeRCParams F := {
      Gp1 := m140_natF 5, Gp2 := m140_natF 1, Cp := m140_natF 8,
      Gm1 := m140_natF 3, Gm2 := m140_natF 3, Cm := m140_natF 1, dt := m140_natF 1
    }
    let Ptt : m140_TwinTUndershootParams F := {
      a1 := m140_natF 30, G1 := m140_natF 45,
      a2 := m140_natF 15, G2 := m140_natF 45, Gdc := m140_natF 1
    }
    let vP1 := m140_bridgeArmStep Pbr.Gp1 Pbr.Gp2 Pbr.Cp Pbr.dt (m140_natF 1) 0
    let vM1 := m140_bridgeArmStep Pbr.Gm1 Pbr.Gm2 Pbr.Cm Pbr.dt (m140_natF 1) 0
    let vP2 := m140_bridgeArmStep Pbr.Gp1 Pbr.Gp2 Pbr.Cp Pbr.dt (m140_natF 1) vP1
    let vM2 := m140_bridgeArmStep Pbr.Gm1 Pbr.Gm2 Pbr.Cm Pbr.dt (m140_natF 1) vM1
    -- (1) Grounded Cauer strictly monotone & rail-bounded (`1/5 -> 2/5`, all `k` monotone)
    (m140_cauer2Traj Pcauer (m140_natF 1) 1).v2 = m140_natF 1 / m140_natF 5 ∧
    (m140_cauer2Traj Pcauer (m140_natF 1) 2).v2 = m140_natF 2 / m140_natF 5 ∧
    (∀ k : Nat,
      (0 : F) ≤ (m140_cauer2Traj Pcauer (m140_natF 1) k).v2 ∧
      (m140_cauer2Traj Pcauer (m140_natF 1) k).v2 ≤
        (m140_cauer2Traj Pcauer (m140_natF 1) (k + 1)).v2 ∧
      (m140_cauer2Traj Pcauer (m140_natF 1) (k + 1)).v2 ≤ m140_natF 1) ∧
    -- (2) Common-ground zero-start `2.8x` target overshoot & non-monotonic decay
    (m140_natF 5 / m140_natF 2) * m140_dualPathDcTarget Pdual (m140_natF 7) <
      (m140_dualPathStep1 Pdual (m140_natF 7)).v2 ∧
    (m140_dualPathHoldStep Pdual (m140_natF 7) (m140_dualPathStep1 Pdual (m140_natF 7))).v2 <
      (m140_dualPathStep1 Pdual (m140_natF 7)).v2 ∧
    -- (3) Passive RC bridge initial negative undershoot (`-1/14`) & sign reversal (`+1/14 -> +1/3`)
    vP1 - vM1 = -(m140_natF 1 / m140_natF 14) ∧
    vP2 - vM2 = m140_natF 1 / m140_natF 14 ∧
    m140_bridgeArmDc Pbr.Gp1 Pbr.Gp2 (m140_natF 1) -
      m140_bridgeArmDc Pbr.Gm1 Pbr.Gm2 (m140_natF 1) = m140_natF 1 / m140_natF 3 ∧
    -- (4) Common-ground Twin-T below-ground undershoot (`-1/169 < 0 < 1/46`) & `226/225 > 1` bootstrap witness
    (m140_twinTHoldStep Ptt (m140_natF 1) (m140_twinTStep1 Ptt (m140_natF 1))).v2 < 0 ∧
    (0 : F) < m140_twinTDcTarget Ptt (m140_natF 1) ∧
    (m140_natF 1 : F) < m140_natF 226 / m140_natF 225 := by
  intro Pcauer Pdual Pbr Ptt vP1 vM1 vP2 vM2
  have h1pos : (0 : F) < m140_natF 1 := m140_natF_succ_pos 0
  have h2pos : (0 : F) < m140_natF 2 := m140_natF_succ_pos 1
  have h3pos : (0 : F) < m140_natF 3 := m140_natF_succ_pos 2
  have h5pos : (0 : F) < m140_natF 5 := m140_natF_succ_pos 4
  have h6pos : (0 : F) < m140_natF 6 := m140_natF_succ_pos 5
  have h7pos : (0 : F) < m140_natF 7 := m140_natF_succ_pos 6
  have h14pos : (0 : F) < m140_natF 14 := m140_natF_succ_pos 13
  have h225pos : (0 : F) < m140_natF 225 := m140_natF_succ_pos 224
  have h1div1 : (m140_natF 1 : F) / m140_natF 1 = m140_natF 1 := m140_div_natF_one (m140_natF 1)
  have h1mul : ∀ x : F, m140_natF 1 * x = x := by
    intro x
    have h1eq : (m140_natF 1 : F) = 1 := zero_add 1
    rw [h1eq, one_mul]
  -- Cauer `k = 1` and `k = 2`
  have hc1_v1 : (m140_cauer2Traj Pcauer (m140_natF 1) 1).v1 = m140_natF 2 / m140_natF 5 := by
    dsimp only [m140_cauer2Traj, m140_cauer2Step, Pcauer]
    rw [h1div1, mul_zero ((m140_natF 1 : F) * (m140_natF 1 + m140_natF 1)),
        zero_add, mul_zero ((m140_natF 1 : F) * m140_natF 1), add_zero,
        ← m140_natF_add 1 1, ← m140_natF_mul 1 2, ← m140_natF_mul 2 1,
        ← m140_natF_mul 1 1, ← m140_natF_add 2 2, ← m140_natF_add 4 1]
  have hc1_v2 : (m140_cauer2Traj Pcauer (m140_natF 1) 1).v2 = m140_natF 1 / m140_natF 5 := by
    show (m140_natF 1 / m140_natF 1 * 0 +
      m140_natF 1 * (m140_cauer2Traj Pcauer (m140_natF 1) 1).v1) /
      (m140_natF 1 / m140_natF 1 + m140_natF 1) = m140_natF 1 / m140_natF 5
    rw [hc1_v1, h1div1, mul_zero, zero_add, ← m140_natF_add 1 1, h1mul]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h2pos)).mpr
    rw [div_eq_mul_inv (m140_natF 1) (m140_natF 5),
        ← mul_assoc (m140_natF 2) (m140_natF 1) _, ← m140_natF_mul 2 1, ← div_eq_mul_inv]
  have hc2_v1 : (m140_cauer2Traj Pcauer (m140_natF 1) 2).v1 = m140_natF 3 / m140_natF 5 := by
    show (((m140_natF 1 / m140_natF 1 * (m140_natF 1 / m140_natF 1 + m140_natF 1)) *
        (m140_cauer2Traj Pcauer (m140_natF 1) 1).v1 +
      (m140_natF 1 * (m140_natF 1 / m140_natF 1 + m140_natF 1)) * m140_natF 1) +
      (m140_natF 1 * (m140_natF 1 / m140_natF 1)) *
        (m140_cauer2Traj Pcauer (m140_natF 1) 1).v2) /
      (((m140_natF 1 / m140_natF 1 * (m140_natF 1 / m140_natF 1 + m140_natF 1)) +
        (m140_natF 1 * (m140_natF 1 / m140_natF 1 + m140_natF 1))) +
        (m140_natF 1 * (m140_natF 1 / m140_natF 1))) = m140_natF 3 / m140_natF 5
    rw [hc1_v1, hc1_v2, h1div1, ← m140_natF_add 1 1,
        h1mul (m140_natF 2), h1mul (m140_natF 1), h1mul (m140_natF 1 / m140_natF 5),
        ← m140_natF_mul 2 1, ← m140_natF_add 2 2, ← m140_natF_add 4 1]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h5pos)).mpr
    apply eq_of_mul_right_cancel (ne_of_gt h5pos)
    have hL : ((m140_natF 5 : F) * (m140_natF 3 / m140_natF 5)) * m140_natF 5 =
        m140_natF 3 * m140_natF 5 := by
      rw [mul_comm (m140_natF 5) (m140_natF 3 / m140_natF 5), div_mul_cancel _ (ne_of_gt h5pos)]
    have hR : (((m140_natF 2 : F) * (m140_natF 2 / m140_natF 5) + m140_natF 2) +
        (m140_natF 1 / m140_natF 5)) * m140_natF 5 = m140_natF 3 * m140_natF 5 := by
      rw [add_mul, add_mul,
          mul_assoc (m140_natF 2) (m140_natF 2 / m140_natF 5) (m140_natF 5),
          div_mul_cancel _ (ne_of_gt h5pos), div_mul_cancel _ (ne_of_gt h5pos),
          ← m140_natF_mul 2 2, ← m140_natF_mul 2 5,
          ← m140_natF_add 4 10, ← m140_natF_add 14 1, ← m140_natF_mul 3 5]
    exact hL.trans hR.symm
  have hc2_v2 : (m140_cauer2Traj Pcauer (m140_natF 1) 2).v2 = m140_natF 2 / m140_natF 5 := by
    show (m140_natF 1 / m140_natF 1 * (m140_cauer2Traj Pcauer (m140_natF 1) 1).v2 +
      m140_natF 1 * (m140_cauer2Traj Pcauer (m140_natF 1) 2).v1) /
      (m140_natF 1 / m140_natF 1 + m140_natF 1) = m140_natF 2 / m140_natF 5
    rw [hc1_v2, hc2_v1, h1div1, h1mul (m140_natF 1 / m140_natF 5), h1mul (m140_natF 3 / m140_natF 5), ← m140_natF_add 1 1]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h2pos)).mpr
    rw [div_eq_mul_inv (m140_natF 1), div_eq_mul_inv (m140_natF 3), ← add_mul,
        ← m140_natF_add 1 3, div_eq_mul_inv (m140_natF 2),
        ← mul_assoc (m140_natF 2) (m140_natF 2), ← m140_natF_mul 2 2]
  have hcMono : ∀ k : Nat,
      (0 : F) ≤ (m140_cauer2Traj Pcauer (m140_natF 1) k).v2 ∧
      (m140_cauer2Traj Pcauer (m140_natF 1) k).v2 ≤
        (m140_cauer2Traj Pcauer (m140_natF 1) (k + 1)).v2 ∧
      (m140_cauer2Traj Pcauer (m140_natF 1) (k + 1)).v2 ≤ m140_natF 1 := by
    intro k
    have hAll := m140_grounded_rc_maximum_principle_no_overshoot Pcauer (m140_natF 1)
      h1pos h1pos h1pos h1pos h1pos (le_of_lt h1pos) k
    exact ⟨hAll.2.2.2.1, hAll.2.2.2.2.1, hAll.2.2.2.2.2⟩
  -- Dual-path zero-start overshoot from Theorem 8
  have hDual := m140_common_ground_zero_start_interior_peak_sign_reversal (F := F)
  -- Passive RC bridge `k = 1`, `k = 2`, `DC`
  have hvP1 : vP1 = m140_natF 5 / m140_natF 14 := by
    dsimp only [vP1, m140_bridgeArmStep, Pbr]
    rw [m140_div_natF_one (m140_natF 8), mul_zero, zero_add, ← m140_natF_mul 5 1,
        ← m140_natF_add 8 5, ← m140_natF_add 13 1]
  have hvM1 : vM1 = m140_natF 3 / m140_natF 7 := by
    dsimp only [vM1, m140_bridgeArmStep, Pbr]
    rw [h1div1, mul_zero, zero_add, ← m140_natF_mul 3 1,
        ← m140_natF_add 1 3, ← m140_natF_add 4 3]
  have hBr1 : vP1 - vM1 = -(m140_natF 1 / m140_natF 14) := by
    rw [hvP1, hvM1]
    have h3_7 : (m140_natF 3 : F) / m140_natF 7 = m140_natF 6 / m140_natF 14 := by
      apply (m140_div_eq_div_iff (ne_of_gt h7pos) (ne_of_gt h14pos)).mpr
      rw [← m140_natF_mul 3 14, ← m140_natF_mul 6 7]
    rw [h3_7, div_eq_mul_inv (m140_natF 5), div_eq_mul_inv (m140_natF 6),
        ← sub_mul, ← neg_sub (m140_natF 6) (m140_natF 5)]
    have h6 : (m140_natF 6 : F) = m140_natF 1 + m140_natF 5 := m140_natF_add 1 5
    rw [h6, add_sub_cancel, neg_mul, ← div_eq_mul_inv]
  have hvP2 : vP2 = m140_natF 55 / m140_natF 98 := by
    have h98 : (0 : F) < m140_natF 98 := m140_natF_succ_pos 97
    dsimp only [vP2, m140_bridgeArmStep, Pbr]
    rw [hvP1, m140_div_natF_one (m140_natF 8), ← m140_natF_mul 5 1, ← m140_natF_add 8 5, ← m140_natF_add 13 1]
    have hNum : (m140_natF 8 : F) * (m140_natF 5 / m140_natF 14) + m140_natF 5 =
        m140_natF 55 / m140_natF 7 := by
      apply (eq_div_iff_mul_eq (ne_of_gt h7pos)).mpr
      apply eq_of_mul_right_cancel (ne_of_gt h2pos)
      have h7x2 : (m140_natF 7 : F) * m140_natF 2 = m140_natF 14 := (m140_natF_mul 7 2).symm
      rw [mul_comm (m140_natF 7) _, mul_assoc _ (m140_natF 7) (m140_natF 2), h7x2,
          add_mul, mul_assoc (m140_natF 8) _ (m140_natF 14),
          div_mul_cancel _ (ne_of_gt h14pos),
          ← m140_natF_mul 8 5, ← m140_natF_mul 5 14, ← m140_natF_add 40 70, ← m140_natF_mul 55 2]
    rw [hNum]
    have r14 : m140_natF (13 + 1) = (m140_natF 14 : F) := rfl
    rw [r14]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h14pos)).mpr
    apply eq_of_mul_right_cancel (ne_of_gt h7pos)
    have h98eq : (m140_natF 98 : F) = m140_natF 14 * m140_natF 7 := m140_natF_mul 14 7
    calc (m140_natF 14 * (m140_natF 55 / m140_natF 98)) * m140_natF 7
      _ = (m140_natF 55 / m140_natF 98) * (m140_natF 14 * m140_natF 7) := by
          rw [mul_comm (m140_natF 14), mul_assoc]
      _ = m140_natF 55 := by rw [← h98eq, div_mul_cancel _ (ne_of_gt h98)]
      _ = (m140_natF 55 / m140_natF 7) * m140_natF 7 := (div_mul_cancel _ (ne_of_gt h7pos)).symm
  have hvM2 : vM2 = m140_natF 24 / m140_natF 49 := by
    have h49 : (0 : F) < m140_natF 49 := m140_natF_succ_pos 48
    dsimp only [vM2, m140_bridgeArmStep, Pbr]
    rw [hvM1, h1div1, h1mul (m140_natF 3 / m140_natF 7), ← m140_natF_mul 3 1, ← m140_natF_add 1 3, ← m140_natF_add 4 3]
    have hNum : (m140_natF 3 : F) / m140_natF 7 + m140_natF 3 = m140_natF 24 / m140_natF 7 := by
      apply (eq_div_iff_mul_eq (ne_of_gt h7pos)).mpr
      rw [mul_comm (m140_natF 7), add_mul, div_mul_cancel _ (ne_of_gt h7pos),
          ← m140_natF_mul 3 7, ← m140_natF_add 3 21]
    rw [hNum]
    have r7 : m140_natF (4 + 3) = (m140_natF 7 : F) := rfl
    rw [r7]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h7pos)).mpr
    apply eq_of_mul_right_cancel (ne_of_gt h7pos)
    have h49eq : (m140_natF 49 : F) = m140_natF 7 * m140_natF 7 := m140_natF_mul 7 7
    calc (m140_natF 7 * (m140_natF 24 / m140_natF 49)) * m140_natF 7
      _ = (m140_natF 24 / m140_natF 49) * (m140_natF 7 * m140_natF 7) := by
          rw [mul_comm (m140_natF 7), mul_assoc]
      _ = m140_natF 24 := by rw [← h49eq, div_mul_cancel _ (ne_of_gt h49)]
      _ = (m140_natF 24 / m140_natF 7) * m140_natF 7 := (div_mul_cancel _ (ne_of_gt h7pos)).symm
  have hBr2 : vP2 - vM2 = m140_natF 1 / m140_natF 14 := by
    have h49 : (0 : F) < m140_natF 49 := m140_natF_succ_pos 48
    have h98 : (0 : F) < m140_natF 98 := m140_natF_succ_pos 97
    rw [hvP2, hvM2]
    have h24_49 : (m140_natF 24 : F) / m140_natF 49 = m140_natF 48 / m140_natF 98 := by
      apply (m140_div_eq_div_iff (ne_of_gt h49) (ne_of_gt h98)).mpr
      rw [← m140_natF_mul 24 98, ← m140_natF_mul 48 49]
    rw [h24_49, div_eq_mul_inv (m140_natF 55), div_eq_mul_inv (m140_natF 48),
        ← sub_mul, ← div_eq_mul_inv]
    have h55 : (m140_natF 55 : F) = m140_natF 7 + m140_natF 48 := m140_natF_add 7 48
    rw [h55, add_sub_cancel]
    apply (m140_div_eq_div_iff (ne_of_gt h98) (ne_of_gt h14pos)).mpr
    rw [← m140_natF_mul 7 14, ← m140_natF_mul 1 98]
  have hBrDc : m140_bridgeArmDc Pbr.Gp1 Pbr.Gp2 (m140_natF 1) -
      m140_bridgeArmDc Pbr.Gm1 Pbr.Gm2 (m140_natF 1) = m140_natF 1 / m140_natF 3 := by
    dsimp only [m140_bridgeArmDc, Pbr]
    rw [← m140_natF_mul 5 1, ← m140_natF_mul 3 1,
        ← m140_natF_add 5 1, ← m140_natF_add 3 3,
        div_eq_mul_inv (m140_natF 5), div_eq_mul_inv (m140_natF 3),
        ← sub_mul, ← div_eq_mul_inv]
    have h5 : (m140_natF 5 : F) = m140_natF 2 + m140_natF 3 := m140_natF_add 2 3
    rw [h5, add_sub_cancel]
    apply (m140_div_eq_div_iff (ne_of_gt h6pos) (ne_of_gt h3pos)).mpr
    rw [← m140_natF_mul 2 3, ← m140_natF_mul 1 6]
  have hTT := m140_common_ground_twin_t_positive_dc_below_ground_undershoot (F := F)
  have hBootGt : (m140_natF 1 : F) < m140_natF 226 / m140_natF 225 := by
    rw [← h1div1]
    apply (m140_div_lt_div_iff h1pos h225pos).mpr
    rw [← m140_natF_mul 1 225, ← m140_natF_mul 226 1]
    have hSplit : (m140_natF 226 : F) = m140_natF 225 + m140_natF 1 := m140_natF_add 225 1
    rw [hSplit]
    apply lt_of_sub_pos
    rw [add_comm (m140_natF 225) (m140_natF 1), add_sub_cancel]
    exact h1pos
  exact ⟨hc1_v2, hc2_v2, hcMono, hDual.2.2.2.1, hDual.2.2.2.2.2.2.2.1,
         hBr1, hBr2, hBrDc, hTT.2.2.2.2.1, hTT.2.2.2.2.2, hBootGt⟩

end M140InductorlessRCNonMonotonicDichotomyModule
