/-!
================================================================================
MODULE M144: EMERGENT 4-PHASE PASSIVE POLYPHASE RC SEQUENCE-CHIRALITY SYMMETRY
BREAKING (GINGELL NETWORK), EXACT NEGATIVE-SEQUENCE IMAGE ANNIHILATION &
LOG-SYMMETRIC BROADBAND CASCADE
================================================================================
Constructed strictly bottom-up from raw elementary 4-node RC branch laws and
Kirchhoff current balance over an arbitrary `OrderedField F` (`Init`-only,
zero external imports, zero `simp`, zero `funext`, zero `propext`, zero
`Quot.sound`, zero `Classical.choice`, zero `sorryAx`, zero `instance : OfNat`,
zero complex-number axioms, and zero postulated passivity or reciprocity axioms).
================================================================================
-/

section M144PolyphaseRCChiralityImageRejectionModule

structure m144_Phasor2D (F : Type u) where
  re : F
  im : F

structure m144_Polyphase4 (F : Type u) where
  v0   : m144_Phasor2D F
  v90  : m144_Phasor2D F
  v180 : m144_Phasor2D F
  v270 : m144_Phasor2D F

def m144_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m144_natF k + 1

def m144_pZero {F : Type u} [OrderedField F] : m144_Phasor2D F :=
  { re := 0, im := 0 }

def m144_pOne {F : Type u} [OrderedField F] : m144_Phasor2D F :=
  { re := 1, im := 0 }

def m144_pAdd {F : Type u} [OrderedField F] (a b : m144_Phasor2D F) : m144_Phasor2D F :=
  { re := a.re + b.re, im := a.im + b.im }

def m144_pSub {F : Type u} [OrderedField F] (a b : m144_Phasor2D F) : m144_Phasor2D F :=
  { re := a.re - b.re, im := a.im - b.im }

def m144_pNeg {F : Type u} [OrderedField F] (a : m144_Phasor2D F) : m144_Phasor2D F :=
  { re := -a.re, im := -a.im }

def m144_pScale {F : Type u} [OrderedField F] (c : F) (a : m144_Phasor2D F) : m144_Phasor2D F :=
  { re := c * a.re, im := c * a.im }

def m144_pRot90 {F : Type u} [OrderedField F] (a : m144_Phasor2D F) : m144_Phasor2D F :=
  { re := -a.im, im := a.re }

def m144_pMul {F : Type u} [OrderedField F] (a b : m144_Phasor2D F) : m144_Phasor2D F :=
  { re := a.re * b.re - a.im * b.im, im := a.re * b.im + a.im * b.re }

def m144_normSq {F : Type u} [OrderedField F] (a : m144_Phasor2D F) : F :=
  sq a.re + sq a.im

def m144_pDot {F : Type u} [OrderedField F] (a b : m144_Phasor2D F) : F :=
  a.re * b.re + a.im * b.im

def m144_pInv {F : Type u} [OrderedField F] (d : m144_Phasor2D F) : m144_Phasor2D F :=
  { re := d.re / m144_normSq d, im := (-d.im) / m144_normSq d }

def m144_inv1ju {F : Type u} [OrderedField F] (u : F) : m144_Phasor2D F :=
  { re := 1 / (1 + sq u), im := (-u) / (1 + sq u) }

def m144_Hpos {F : Type u} [OrderedField F] (u : F) : m144_Phasor2D F :=
  { re := (1 + u) / (1 + sq u), im := (-(u * (1 + u))) / (1 + sq u) }

def m144_Hneg {F : Type u} [OrderedField F] (u : F) : m144_Phasor2D F :=
  { re := (1 - u) / (1 + sq u), im := (-(u * (1 - u))) / (1 + sq u) }

def m144_irrInv {F : Type u} [OrderedField F] (u : F) : F :=
  m144_normSq (m144_Hneg u) / m144_normSq (m144_Hpos u)

def m144_polyZero {F : Type u} [OrderedField F] : m144_Polyphase4 F :=
  { v0 := m144_pZero, v90 := m144_pZero, v180 := m144_pZero, v270 := m144_pZero }

def m144_polyAdd {F : Type u} [OrderedField F]
    (A B : m144_Polyphase4 F) : m144_Polyphase4 F :=
  { v0   := m144_pAdd A.v0 B.v0
    v90  := m144_pAdd A.v90 B.v90
    v180 := m144_pAdd A.v180 B.v180
    v270 := m144_pAdd A.v270 B.v270 }

def m144_mkPosSeq {F : Type u} [OrderedField F] (X : m144_Phasor2D F) : m144_Polyphase4 F :=
  { v0   := X
    v90  := m144_pNeg (m144_pRot90 X)
    v180 := m144_pNeg X
    v270 := m144_pRot90 X }

def m144_mkNegSeq {F : Type u} [OrderedField F] (X : m144_Phasor2D F) : m144_Polyphase4 F :=
  { v0   := X
    v90  := m144_pRot90 X
    v180 := m144_pNeg X
    v270 := m144_pNeg (m144_pRot90 X) }

def m144_isPosSeq {F : Type u} [OrderedField F]
    (V : m144_Polyphase4 F) (X : m144_Phasor2D F) : Prop :=
  V = m144_mkPosSeq X

def m144_isNegSeq {F : Type u} [OrderedField F]
    (V : m144_Polyphase4 F) (X : m144_Phasor2D F) : Prop :=
  V = m144_mkNegSeq X

def m144_projPos {F : Type u} [OrderedField F] (V : m144_Polyphase4 F) : m144_Phasor2D F :=
  m144_pScale (1 / 4)
    (m144_pAdd (m144_pAdd V.v0 (m144_pRot90 V.v90))
               (m144_pAdd (m144_pNeg V.v180) (m144_pNeg (m144_pRot90 V.v270))))

def m144_projNeg {F : Type u} [OrderedField F] (V : m144_Polyphase4 F) : m144_Phasor2D F :=
  m144_pScale (1 / 4)
    (m144_pAdd (m144_pAdd V.v0 (m144_pNeg (m144_pRot90 V.v90)))
               (m144_pAdd (m144_pNeg V.v180) (m144_pRot90 V.v270)))

def m144_nodeUnloadedKCL {F : Type u} [OrderedField F]
    (G wC : F) (vInCurr vInNext vOut : m144_Phasor2D F) : Prop :=
  m144_pAdd (m144_pScale G (m144_pSub vInCurr vOut))
            (m144_pScale wC (m144_pRot90 (m144_pSub vInNext vOut))) = m144_pZero

def m144_gingellUnloadedKCL {F : Type u} [OrderedField F]
    (G wC : F) (Vin Vout : m144_Polyphase4 F) : Prop :=
  m144_nodeUnloadedKCL G wC Vin.v0 Vin.v90 Vout.v0 ∧
  m144_nodeUnloadedKCL G wC Vin.v90 Vin.v180 Vout.v90 ∧
  m144_nodeUnloadedKCL G wC Vin.v180 Vin.v270 Vout.v180 ∧
  m144_nodeUnloadedKCL G wC Vin.v270 Vin.v0 Vout.v270

def m144_gingellMismatchedKCL {F : Type u} [OrderedField F]
    (G0 G1 G2 G3 wC0 wC1 wC2 wC3 : F) (Vin Vout : m144_Polyphase4 F) : Prop :=
  m144_nodeUnloadedKCL G0 wC0 Vin.v0 Vin.v90 Vout.v0 ∧
  m144_nodeUnloadedKCL G1 wC1 Vin.v90 Vin.v180 Vout.v90 ∧
  m144_nodeUnloadedKCL G2 wC2 Vin.v180 Vin.v270 Vout.v180 ∧
  m144_nodeUnloadedKCL G3 wC3 Vin.v270 Vin.v0 Vout.v270

def m144_fourBranchResNormSq {F : Type u} [OrderedField F]
    (Vin Vout : m144_Polyphase4 F) : F :=
  (m144_normSq (m144_pSub Vin.v0 Vout.v0) + m144_normSq (m144_pSub Vin.v90 Vout.v90)) +
  (m144_normSq (m144_pSub Vin.v180 Vout.v180) + m144_normSq (m144_pSub Vin.v270 Vout.v270))

def m144_fourResistorAvgPower {F : Type u} [OrderedField F]
    (G : F) (Vin Vout : m144_Polyphase4 F) : F :=
  (G / 2) * m144_fourBranchResNormSq Vin Vout

def m144_sourceCurrents {F : Type u} [OrderedField F]
    (G wC : F) (Vin Vout : m144_Polyphase4 F) : m144_Polyphase4 F :=
  { v0   := m144_pAdd (m144_pScale G (m144_pSub Vin.v0 Vout.v0))
                      (m144_pScale wC (m144_pRot90 (m144_pSub Vin.v0 Vout.v270)))
    v90  := m144_pAdd (m144_pScale G (m144_pSub Vin.v90 Vout.v90))
                      (m144_pScale wC (m144_pRot90 (m144_pSub Vin.v90 Vout.v0)))
    v180 := m144_pAdd (m144_pScale G (m144_pSub Vin.v180 Vout.v180))
                      (m144_pScale wC (m144_pRot90 (m144_pSub Vin.v180 Vout.v90)))
    v270 := m144_pAdd (m144_pScale G (m144_pSub Vin.v270 Vout.v270))
                      (m144_pScale wC (m144_pRot90 (m144_pSub Vin.v270 Vout.v180))) }

def m144_fourSourceAvgPower {F : Type u} [OrderedField F]
    (Vin Isrc : m144_Polyphase4 F) : F :=
  ((m144_pDot Vin.v0 Isrc.v0 + m144_pDot Vin.v90 Isrc.v90) +
   (m144_pDot Vin.v180 Isrc.v180 + m144_pDot Vin.v270 Isrc.v270)) / 2

def m144_finProd {F : Type u} [OrderedField F] : (M : Nat) → (Fin M → F) → F
  | 0, _ => 1
  | M + 1, f => m144_finProd M (fun i => f (castSuccFin i)) * f (lastFin M)

def m144_cascadeHpos {F : Type u} [OrderedField F] :
    (M : Nat) → F → (Fin M → F) → m144_Phasor2D F
  | 0, _, _ => m144_pOne
  | M + 1, w, wp =>
      m144_pMul (m144_cascadeHpos M w (fun i => wp (castSuccFin i)))
                (m144_Hpos (w / wp (lastFin M)))

def m144_cascadeHneg {F : Type u} [OrderedField F] :
    (M : Nat) → F → (Fin M → F) → m144_Phasor2D F
  | 0, _, _ => m144_pOne
  | M + 1, w, wp =>
      m144_pMul (m144_cascadeHneg M w (fun i => wp (castSuccFin i)))
                (m144_Hneg (w / wp (lastFin M)))

def m144_twoStageLeak {F : Type u} [OrderedField F] (w w1 w2 : F) : F :=
  sq ((w - w1) / (w + w1)) * sq ((w - w2) / (w + w2))

def m144_threeStageLeak {F : Type u} [OrderedField F] (w w1 w2 w3 : F) : F :=
  (sq ((w - w1) / (w + w1)) * sq ((w - w2) / (w + w2))) * sq ((w - w3) / (w + w3))

-- ============================================================================
-- PRIVATE PURE-RW ALGEBRAIC & 2D PHASOR HELPERS (ZERO AXIOMS)
-- ============================================================================

private theorem m144_phasor_ext {F : Type u} (a b : m144_Phasor2D F)
    (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a with
  | mk are aim =>
    cases b with
    | mk bre bim =>
      dsimp only at hre him
      rw [hre, him]

private theorem m144_poly_ext {F : Type u} (A B : m144_Polyphase4 F)
    (h0 : A.v0 = B.v0) (h90 : A.v90 = B.v90)
    (h180 : A.v180 = B.v180) (h270 : A.v270 = B.v270) : A = B := by
  cases A with
  | mk a0 a1 a2 a3 =>
    cases B with
    | mk b0 b1 b2 b3 =>
      dsimp only at h0 h90 h180 h270
      rw [h0, h90, h180, h270]

private theorem m144_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m144_natF (a + b) : F) = m144_natF a + m144_natF b
  | 0 => by
      have h0 : (m144_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m144_natF (a + Nat.succ b) : F) = m144_natF (a + b) + 1 := rfl
      have hsb : (m144_natF (Nat.succ b) : F) = m144_natF b + 1 := rfl
      rw [hs, hsb, m144_natF_add a b, add_assoc]

private theorem m144_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m144_natF (a * b) : F) = m144_natF a * m144_natF b
  | 0 => by
      have h0 : (m144_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m144_natF (a * Nat.succ b) : F) = m144_natF (a * b + a) := rfl
      have hsb : (m144_natF (Nat.succ b) : F) = m144_natF b + 1 := rfl
      rw [hm, m144_natF_add (a * b) a, m144_natF_mul a b, hsb, mul_add, mul_one]

private theorem m144_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m144_natF (Nat.succ k)
  | 0 => by
      have h1 : (m144_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m144_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m144_one_plus_sq_pos {F : Type u} [OrderedField F] (u : F) :
    (0 : F) < 1 + sq u :=
  add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg u)

private theorem m144_one_plus_sq_ne_zero {F : Type u} [OrderedField F] (u : F) :
    (1 : F) + sq u ≠ 0 :=
  ne_of_gt (m144_one_plus_sq_pos u)

private theorem m144_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := by rw [mul_mul_mul_comm]
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m144_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  dsimp only [sq]
  exact m144_div_mul_div a a hb hb

private theorem m144_sq_neg {F : Type u} [OrderedField F] (x : F) :
    sq (-x) = sq x := by
  dsimp only [sq]
  exact neg_mul_neg x x

private theorem m144_sq_sub_comm {F : Type u} [OrderedField F] (a b : F) :
    sq (a - b) = sq (b - a) := by
  rw [← neg_sub b a, m144_sq_neg]

private theorem m144_add_div_same {F : Type u} [OrderedField F] (a b d : F) :
    a / d + b / d = (a + b) / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]

private theorem m144_sub_div_same {F : Type u} [OrderedField F] (a b d : F) :
    a / d - b / d = (a - b) / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]

private theorem m144_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m144_div_div_cancel_denom {F : Type u} [OrderedField F]
    {b d : F} (a : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / d) / (b / d) = a / b := by
  have hbd : b / d ≠ 0 := by
    intro h0
    apply hb
    calc
      b = (b / d) * d := (div_mul_cancel b hd).symm
      _ = 0 := by rw [h0, zero_mul]
  apply Eq.symm
  apply (eq_div_iff_mul_eq hbd).mpr
  apply eq_of_mul_right_cancel hd
  calc
    ((b / d) * (a / b)) * d
      = ((b / d) * d) * (a / b) := by
          rw [mul_assoc (b / d) (a / b) d, mul_comm (a / b) d, ← mul_assoc]
    _ = b * (a / b) := by rw [div_mul_cancel b hd]
    _ = a := mul_div_cancel_left a hb
    _ = (a / d) * d := (div_mul_cancel a hd).symm

private theorem m144_eq_zero_of_mul_eq_zero_left {F : Type u} [OrderedField F]
    {a b : F} (ha : a ≠ 0) (hab : a * b = 0) : b = 0 := by
  calc
    b = (inv a * a) * b := by rw [inv_mul_cancel ha, one_mul]
    _ = inv a * (a * b) := mul_assoc (inv a) a b
    _ = 0 := by rw [hab, mul_zero]

private theorem m144_sq_eq_zero_iff {F : Type u} [OrderedField F] {x : F} :
    sq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    cases OrderedField.lt_trichotomy x 0 with
    | inl hlt =>
      have hne : x ≠ 0 := fun hx => OrderedField.lt_irrefl 0 (hx ▸ hlt)
      exact False.elim (ne_of_gt (sq_pos_of_ne_zero hne) h)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        exact False.elim (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hgt)) h)
  · intro h
    dsimp only [sq]
    rw [h, mul_zero]

private theorem m144_brahmagupta_normSq_mul {F : Type u} [OrderedField F]
    (a b : m144_Phasor2D F) :
    m144_normSq (m144_pMul a b) = m144_normSq a * m144_normSq b := by
  dsimp only [m144_normSq, m144_pMul, sq]
  have h1 : (a.re * b.re - a.im * b.im) * (a.re * b.re - a.im * b.im) =
      ((a.re * a.re) * (b.re * b.re) + (a.im * a.im) * (b.im * b.im)) -
      (((a.re * b.re) * (a.im * b.im)) + ((a.re * b.re) * (a.im * b.im))) := by
    let P := a.re * b.re
    let Q := a.im * b.im
    have hPQ : (P - Q) * (P - Q) = (P * P + Q * Q) - (P * Q + P * Q) := by
      rw [sub_mul, mul_sub, mul_sub, mul_comm Q P]
      rw [sub_eq_add_neg (P * P - P * Q) _, sub_eq_add_neg (P * P) (P * Q),
          sub_eq_add_neg (P * Q) (Q * Q), neg_add, neg_neg]
      rw [add_assoc (P * P) (-(P * Q)) (-(P * Q) + Q * Q)]
      rw [← add_assoc (-(P * Q)) (-(P * Q)) (Q * Q)]
      rw [add_comm (-(P * Q) + -(P * Q)) (Q * Q)]
      rw [← add_assoc (P * P) (Q * Q) (-(P * Q) + -(P * Q))]
      rw [← neg_add, ← sub_eq_add_neg]
    dsimp only [P, Q] at hPQ
    rw [hPQ, mul_mul_mul_comm a.re b.re a.re b.re, mul_mul_mul_comm a.im b.im a.im b.im]
  have h2 : (a.re * b.im + a.im * b.re) * (a.re * b.im + a.im * b.re) =
      ((a.re * a.re) * (b.im * b.im) + (a.im * a.im) * (b.re * b.re)) +
      (((a.re * b.re) * (a.im * b.im)) + ((a.re * b.re) * (a.im * b.im))) := by
    let R := a.re * b.im
    let S := a.im * b.re
    have hRS : (R + S) * (R + S) = (R * R + S * S) + (R * S + R * S) := by
      rw [add_mul, mul_add, mul_add, mul_comm S R]
      rw [add_comm (R * S) (S * S), add_add_add_comm]
    dsimp only [R, S] at hRS
    have hCross : (a.re * b.im) * (a.im * b.re) = (a.re * b.re) * (a.im * b.im) := by
      calc
        (a.re * b.im) * (a.im * b.re)
          = (a.re * a.im) * (b.im * b.re) := mul_mul_mul_comm a.re b.im a.im b.re
        _ = (a.re * a.im) * (b.re * b.im) := by rw [mul_comm b.im b.re]
        _ = (a.re * b.re) * (a.im * b.im) := mul_mul_mul_comm a.re a.im b.re b.im
    rw [hRS, mul_mul_mul_comm a.re b.im a.re b.im, mul_mul_mul_comm a.im b.re a.im b.re, hCross]
  rw [h1, h2]
  have hCancel : ∀ (U V W : F), (U - W) + (V + W) = U + V := by
    intro U V W
    calc
      (U - W) + (V + W)
        = (U - W) + (W + V) := by rw [add_comm V W]
      _ = ((U - W) + W) + V := (add_assoc (U - W) W V).symm
      _ = U + V := by rw [sub_add_cancel]
  rw [hCancel]
  rw [add_mul, mul_add, mul_add]
  rw [add_add_add_comm ((a.re * a.re) * (b.re * b.re)) ((a.im * a.im) * (b.im * b.im))
                       ((a.re * a.re) * (b.im * b.im)) ((a.im * a.im) * (b.re * b.re))]
  rw [add_comm ((a.im * a.im) * (b.im * b.im)) ((a.im * a.im) * (b.re * b.re))]

private theorem m144_normSq_scale {F : Type u} [OrderedField F]
    (c : F) (a : m144_Phasor2D F) :
    m144_normSq (m144_pScale c a) = sq c * m144_normSq a := by
  dsimp only [m144_normSq, m144_pScale, sq]
  rw [mul_mul_mul_comm c a.re c a.re, mul_mul_mul_comm c a.im c a.im, ← mul_add]

private theorem m144_normSq_rot90 {F : Type u} [OrderedField F] (a : m144_Phasor2D F) :
    m144_normSq (m144_pRot90 a) = m144_normSq a := by
  dsimp only [m144_normSq, m144_pRot90]
  rw [m144_sq_neg, add_comm]

private theorem m144_normSq_neg {F : Type u} [OrderedField F] (a : m144_Phasor2D F) :
    m144_normSq (m144_pNeg a) = m144_normSq a := by
  dsimp only [m144_normSq, m144_pNeg]
  rw [m144_sq_neg, m144_sq_neg]

private theorem m144_pRot90_rot90 {F : Type u} [OrderedField F] (a : m144_Phasor2D F) :
    m144_pRot90 (m144_pRot90 a) = m144_pNeg a :=
  rfl

private theorem m144_pRot90_neg {F : Type u} [OrderedField F] (a : m144_Phasor2D F) :
    m144_pRot90 (m144_pNeg a) = m144_pNeg (m144_pRot90 a) :=
  rfl

private theorem m144_pNeg_neg {F : Type u} [OrderedField F] (a : m144_Phasor2D F) :
    m144_pNeg (m144_pNeg a) = a := by
  apply m144_phasor_ext
  · dsimp only [m144_pNeg]
    exact neg_neg a.re
  · dsimp only [m144_pNeg]
    exact neg_neg a.im

private theorem m144_pMul_neg_right {F : Type u} [OrderedField F] (h x : m144_Phasor2D F) :
    m144_pMul h (m144_pNeg x) = m144_pNeg (m144_pMul h x) := by
  apply m144_phasor_ext
  · dsimp only [m144_pMul, m144_pNeg]
    rw [mul_neg, mul_neg, sub_eq_add_neg (-(h.re * x.re)) (-(h.im * x.im))]
    rw [sub_eq_add_neg (h.re * x.re) (h.im * x.im), neg_add]
  · dsimp only [m144_pMul, m144_pNeg]
    rw [mul_neg, mul_neg, ← neg_add]

private theorem m144_pMul_rot90_right {F : Type u} [OrderedField F] (h x : m144_Phasor2D F) :
    m144_pMul h (m144_pRot90 x) = m144_pRot90 (m144_pMul h x) := by
  apply m144_phasor_ext
  · dsimp only [m144_pMul, m144_pRot90]
    rw [mul_neg, neg_add, sub_eq_add_neg, add_comm]
  · dsimp only [m144_pMul, m144_pRot90]
    rw [mul_neg, ← sub_eq_add_neg]

private theorem m144_pMul_scale_right {F : Type u} [OrderedField F]
    (c : F) (a b : m144_Phasor2D F) :
    m144_pMul a (m144_pScale c b) = m144_pMul (m144_pScale c a) b := by
  apply m144_phasor_ext
  · dsimp only [m144_pMul, m144_pScale]
    rw [← mul_assoc a.re c b.re, mul_comm a.re c, mul_assoc c a.re b.re]
    rw [← mul_assoc a.im c b.im, mul_comm a.im c, mul_assoc c a.im b.im]
  · dsimp only [m144_pMul, m144_pScale]
    rw [← mul_assoc a.re c b.im, mul_comm a.re c, mul_assoc c a.re b.im]
    rw [← mul_assoc a.im c b.re, mul_comm a.im c, mul_assoc c a.im b.re]

private theorem m144_pMul_scale_left {F : Type u} [OrderedField F]
    (c : F) (a b : m144_Phasor2D F) :
    m144_pMul (m144_pScale c a) b = m144_pScale c (m144_pMul a b) := by
  apply m144_phasor_ext
  · dsimp only [m144_pMul, m144_pScale]
    rw [mul_sub, mul_assoc, mul_assoc]
  · dsimp only [m144_pMul, m144_pScale]
    rw [mul_add, mul_assoc, mul_assoc]

private theorem m144_pDot_rot90_self {F : Type u} [OrderedField F] (x : m144_Phasor2D F) :
    m144_pDot x (m144_pRot90 x) = 0 := by
  dsimp only [m144_pDot, m144_pRot90]
  rw [mul_neg, mul_comm x.im x.re, neg_add_cancel]

private theorem m144_pDot_scale_right {F : Type u} [OrderedField F]
    (c : F) (x y : m144_Phasor2D F) :
    m144_pDot x (m144_pScale c y) = c * m144_pDot x y := by
  dsimp only [m144_pDot, m144_pScale]
  rw [mul_add]
  rw [← mul_assoc x.re c y.re, mul_comm x.re c, mul_assoc c x.re y.re]
  rw [← mul_assoc x.im c y.im, mul_comm x.im c, mul_assoc c x.im y.im]

private theorem m144_pDot_scale_left {F : Type u} [OrderedField F]
    (c : F) (x y : m144_Phasor2D F) :
    m144_pDot (m144_pScale c x) y = c * m144_pDot x y := by
  dsimp only [m144_pDot, m144_pScale]
  rw [mul_add, mul_assoc, mul_assoc]

private theorem m144_pDot_add_right {F : Type u} [OrderedField F]
    (x y z : m144_Phasor2D F) :
    m144_pDot x (m144_pAdd y z) = m144_pDot x y + m144_pDot x z := by
  dsimp only [m144_pDot, m144_pAdd]
  rw [mul_add, mul_add, add_add_add_comm]

private theorem m144_pDot_sub_left {F : Type u} [OrderedField F]
    (x y z : m144_Phasor2D F) :
    m144_pDot (m144_pSub x y) z = m144_pDot x z - m144_pDot y z := by
  dsimp only [m144_pDot, m144_pSub]
  rw [sub_mul, sub_mul, sub_add_sub_comm]

private theorem m144_pDot_self {F : Type u} [OrderedField F] (x : m144_Phasor2D F) :
    m144_pDot x x = m144_normSq x :=
  rfl

private theorem m144_pMul_assoc {F : Type u} [OrderedField F]
    (a b c : m144_Phasor2D F) :
    m144_pMul (m144_pMul a b) c = m144_pMul a (m144_pMul b c) := by
  apply m144_phasor_ext
  · dsimp only [m144_pMul]
    rw [sub_mul, add_mul, mul_sub, mul_add]
    rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    let t1 := a.re * (b.re * c.re)
    let t2 := a.im * (b.im * c.re)
    let t3 := a.re * (b.im * c.im)
    let t4 := a.im * (b.re * c.im)
    show (t1 - t2) - (t3 + t4) = (t1 - t3) - (t4 + t2)
    rw [sub_eq_add_neg (t1 - t2) _, sub_eq_add_neg (t1 - t3) _]
    rw [sub_eq_add_neg t1 t2, sub_eq_add_neg t1 t3, neg_add, neg_add]
    rw [add_add_add_comm t1 (-t2) (-t3) (-t4), add_comm (-t2) (-t4)]
  · dsimp only [m144_pMul]
    rw [sub_mul, add_mul, mul_add, mul_sub]
    rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    rw [sub_eq_add_neg (a.re * (b.re * c.im)) _, sub_eq_add_neg (a.im * (b.re * c.re)) _]
    rw [add_add_add_comm]
    rw [add_comm (-(a.im * (b.im * c.im))) (a.im * (b.re * c.re))]

private theorem m144_pMul_pInv_left {F : Type u} [OrderedField F]
    {d : m144_Phasor2D F} (hd : m144_normSq d ≠ 0) (y : m144_Phasor2D F) :
    m144_pMul (m144_pInv d) (m144_pMul d y) = y := by
  have hInv : m144_pMul (m144_pInv d) d = m144_pOne := by
    apply m144_phasor_ext
    · dsimp only [m144_pMul, m144_pInv, m144_pOne]
      rw [div_eq_mul_inv d.re _, div_eq_mul_inv (-d.im) _]
      rw [mul_comm d.re _, mul_assoc _ d.re d.re]
      rw [mul_comm (-d.im) _, mul_assoc _ (-d.im) d.im, neg_mul]
      rw [sub_eq_add_neg, ← mul_neg, neg_neg, ← mul_add]
      dsimp only [m144_normSq, sq]
      exact inv_mul_cancel hd
    · dsimp only [m144_pMul, m144_pInv, m144_pOne]
      rw [div_eq_mul_inv d.re _, div_eq_mul_inv (-d.im) _]
      rw [mul_comm d.re _, mul_assoc _ d.re d.im]
      rw [mul_comm (-d.im) _, mul_assoc _ (-d.im) d.re, neg_mul, mul_comm d.im d.re]
      rw [← mul_add, add_neg_cancel, mul_zero]
  rw [← m144_pMul_assoc (m144_pInv d) d y, hInv]
  apply m144_phasor_ext
  · dsimp only [m144_pMul, m144_pOne]
    rw [one_mul, zero_mul, sub_zero]
  · dsimp only [m144_pMul, m144_pOne]
    rw [one_mul, zero_mul, add_zero]

private theorem m144_normSq_inv1ju {F : Type u} [OrderedField F] (u : F) :
    m144_normSq (m144_inv1ju u) = 1 / (1 + sq u) := by
  have hDenNe : (1 : F) + sq u ≠ 0 := m144_one_plus_sq_ne_zero u
  dsimp only [m144_normSq, m144_inv1ju]
  rw [m144_sq_div 1 hDenNe, m144_sq_div (-u) hDenNe, m144_sq_neg, m144_add_div_same]
  have hSq1 : sq (1 : F) = 1 := mul_one 1
  rw [hSq1]
  dsimp only [sq]
  apply Eq.symm
  apply (eq_div_iff_mul_eq (mul_ne_zero hDenNe hDenNe)).mpr
  dsimp only [sq] at hDenNe
  calc
    ((1 + u * u) * (1 + u * u)) * (1 / (1 + u * u))
      = (1 + u * u) * ((1 + u * u) * (1 / (1 + u * u))) := mul_assoc _ _ _
    _ = (1 + u * u) * 1 := by rw [mul_div_cancel_left 1 hDenNe]
    _ = 1 + u * u := mul_one _

private theorem m144_Hpos_eq_scale_inv1ju {F : Type u} [OrderedField F] (u : F) :
    m144_Hpos u = m144_pScale (1 + u) (m144_inv1ju u) := by
  apply m144_phasor_ext
  · dsimp only [m144_Hpos, m144_pScale, m144_inv1ju]
    rw [m144_mul_div_assoc, mul_one]
  · dsimp only [m144_Hpos, m144_pScale, m144_inv1ju]
    rw [m144_mul_div_assoc, mul_neg, mul_comm (1 + u) u]

private theorem m144_Hneg_eq_scale_inv1ju {F : Type u} [OrderedField F] (u : F) :
    m144_Hneg u = m144_pScale (1 - u) (m144_inv1ju u) := by
  apply m144_phasor_ext
  · dsimp only [m144_Hneg, m144_pScale, m144_inv1ju]
    rw [m144_mul_div_assoc, mul_one]
  · dsimp only [m144_Hneg, m144_pScale, m144_inv1ju]
    rw [m144_mul_div_assoc, mul_neg, mul_comm (1 - u) u]

private theorem m144_normSq_Hpos {F : Type u} [OrderedField F] (u : F) :
    m144_normSq (m144_Hpos u) = sq (1 + u) / (1 + sq u) := by
  rw [m144_Hpos_eq_scale_inv1ju, m144_normSq_scale, m144_normSq_inv1ju, m144_mul_div_assoc, mul_one]

private theorem m144_normSq_Hneg {F : Type u} [OrderedField F] (u : F) :
    m144_normSq (m144_Hneg u) = sq (1 - u) / (1 + sq u) := by
  rw [m144_Hneg_eq_scale_inv1ju, m144_normSq_scale, m144_normSq_inv1ju, m144_mul_div_assoc, mul_one]

private theorem m144_single_node_kcl_solve {F : Type u} [OrderedField F]
    {G wC u : F} {vInCurr vInNext vOut : m144_Phasor2D F}
    (hG : (0 : F) < G) (hu : wC = u * G)
    (hKCL : m144_nodeUnloadedKCL G wC vInCurr vInNext vOut) :
    vOut = m144_pMul (m144_inv1ju u)
                     (m144_pAdd vInCurr (m144_pScale u (m144_pRot90 vInNext))) := by
  have hGne : G ≠ 0 := ne_of_gt hG
  have hRe0 : G * (vInCurr.re - vOut.re) + (u * G) * (-(vInNext.im - vOut.im)) = 0 := by
    have h := congrArg m144_Phasor2D.re hKCL
    dsimp only [m144_pAdd, m144_pScale, m144_pSub, m144_pRot90, m144_pZero] at h
    rw [hu] at h
    exact h
  have hIm0 : G * (vInCurr.im - vOut.im) + (u * G) * (vInNext.re - vOut.re) = 0 := by
    have h := congrArg m144_Phasor2D.im hKCL
    dsimp only [m144_pAdd, m144_pScale, m144_pSub, m144_pRot90, m144_pZero] at h
    rw [hu] at h
    exact h
  have hRe1 : (vInCurr.re - vOut.re) + u * (-(vInNext.im - vOut.im)) = 0 := by
    apply m144_eq_zero_of_mul_eq_zero_left hGne
    rw [mul_add, ← mul_assoc G u _, mul_comm G u]
    exact hRe0
  have hIm1 : (vInCurr.im - vOut.im) + u * (vInNext.re - vOut.re) = 0 := by
    apply m144_eq_zero_of_mul_eq_zero_left hGne
    rw [mul_add, ← mul_assoc G u _, mul_comm G u]
    exact hIm0
  have hLinear : m144_pMul { re := 1, im := u } vOut =
      m144_pAdd vInCurr (m144_pScale u (m144_pRot90 vInNext)) := by
    apply m144_phasor_ext
    · dsimp only [m144_pMul, m144_pAdd, m144_pScale, m144_pRot90]
      rw [one_mul]
      have hStep : (vInCurr.re + u * (-vInNext.im)) - (vOut.re - u * vOut.im) =
          (vInCurr.re - vOut.re) + u * (-(vInNext.im - vOut.im)) := by
        rw [neg_sub vInNext.im vOut.im, mul_sub, mul_neg]
        rw [sub_eq_add_neg (vInCurr.re + -(u * vInNext.im)) _, sub_eq_add_neg vOut.re (u * vOut.im)]
        rw [neg_add, neg_neg]
        rw [add_add_add_comm vInCurr.re (-(u * vInNext.im)) (-vOut.re) (u * vOut.im)]
        rw [← sub_eq_add_neg vInCurr.re vOut.re, add_comm (-(u * vInNext.im)) (u * vOut.im), ← sub_eq_add_neg]
      apply Eq.symm
      apply sub_eq_zero_iff.mp
      rw [hStep]
      exact hRe1
    · dsimp only [m144_pMul, m144_pAdd, m144_pScale, m144_pRot90]
      rw [one_mul]
      have hStep : (vInCurr.im + u * vInNext.re) - (vOut.im + u * vOut.re) =
          (vInCurr.im - vOut.im) + u * (vInNext.re - vOut.re) := by
        rw [mul_sub, sub_add_sub_comm]
      apply Eq.symm
      apply sub_eq_zero_iff.mp
      rw [hStep]
      exact hIm1
  let d1u : m144_Phasor2D F := { re := 1, im := u }
  have hdNorm : m144_normSq d1u = 1 + sq u := by
    dsimp only [m144_normSq, d1u, sq]
    rw [mul_one]
  have hdNe : m144_normSq d1u ≠ 0 := by
    rw [hdNorm]
    exact m144_one_plus_sq_ne_zero u
  have hInvEq : m144_pInv d1u = m144_inv1ju u := by
    dsimp only [m144_pInv, m144_inv1ju, d1u]
    rw [hdNorm]
  calc
    vOut = m144_pMul (m144_pInv d1u) (m144_pMul d1u vOut) :=
        (m144_pMul_pInv_left hdNe vOut).symm
    _ = m144_pMul (m144_inv1ju u) (m144_pAdd vInCurr (m144_pScale u (m144_pRot90 vInNext))) := by
        rw [hInvEq, hLinear]

-- ============================================================================
-- THEOREM 1: EMERGENT 4-NODE PASSIVE POLYPHASE RC KCL PHASOR SOLUTION
-- ============================================================================
theorem m144_emergent_single_stage_general_kcl_phasor_solution
    {F : Type u} [OrderedField F]
    {G wC u : F} {Vin Vout : m144_Polyphase4 F}
    (hG : (0 : F) < G)
    (hu : wC = u * G)
    (hKCL : m144_gingellUnloadedKCL G wC Vin Vout) :
    (0 : F) < 1 + sq u ∧
    Vout.v0 = m144_pMul (m144_inv1ju u)
                        (m144_pAdd Vin.v0 (m144_pScale u (m144_pRot90 Vin.v90))) ∧
    Vout.v90 = m144_pMul (m144_inv1ju u)
                         (m144_pAdd Vin.v90 (m144_pScale u (m144_pRot90 Vin.v180))) ∧
    Vout.v180 = m144_pMul (m144_inv1ju u)
                          (m144_pAdd Vin.v180 (m144_pScale u (m144_pRot90 Vin.v270))) ∧
    Vout.v270 = m144_pMul (m144_inv1ju u)
                          (m144_pAdd Vin.v270 (m144_pScale u (m144_pRot90 Vin.v0))) :=
  ⟨m144_one_plus_sq_pos u,
   m144_single_node_kcl_solve hG hu hKCL.1,
   m144_single_node_kcl_solve hG hu hKCL.2.1,
   m144_single_node_kcl_solve hG hu hKCL.2.2.1,
   m144_single_node_kcl_solve hG hu hKCL.2.2.2⟩

-- ============================================================================
-- THEOREM 2: SEQUENCE-CHIRALITY SYMMETRY BREAKING & EXACT IMAGE ANNIHILATION
-- ============================================================================
theorem m144_emergent_single_stage_sequence_asymmetric_transfer
    {F : Type u} [OrderedField F]
    {G wC u : F} (hG : (0 : F) < G) (hu : wC = u * G) :
    (∀ (Vin Vout : m144_Polyphase4 F) (X : m144_Phasor2D F),
      m144_isPosSeq Vin X →
      m144_gingellUnloadedKCL G wC Vin Vout →
      m144_isPosSeq Vout (m144_pMul (m144_Hpos u) X) ∧
      m144_normSq Vout.v0 = (sq (1 + u) / (1 + sq u)) * m144_normSq X) ∧
    (∀ (Vin Vout : m144_Polyphase4 F) (X : m144_Phasor2D F),
      m144_isNegSeq Vin X →
      m144_gingellUnloadedKCL G wC Vin Vout →
      m144_isNegSeq Vout (m144_pMul (m144_Hneg u) X) ∧
      m144_normSq Vout.v0 = (sq (1 - u) / (1 + sq u)) * m144_normSq X) ∧
    m144_Hneg (1 : F) = m144_pZero ∧
    (∀ (Vin Vout : m144_Polyphase4 F) (X : m144_Phasor2D F),
      u = 1 →
      m144_isNegSeq Vin X →
      m144_gingellUnloadedKCL G wC Vin Vout →
      Vout = m144_polyZero) := by
  have hAddScale : ∀ (Y : m144_Phasor2D F),
      m144_pAdd Y (m144_pScale u Y) = m144_pScale (1 + u) Y := by
    intro Y
    apply m144_phasor_ext
    · dsimp only [m144_pAdd, m144_pScale]
      rw [add_mul, one_mul]
    · dsimp only [m144_pAdd, m144_pScale]
      rw [add_mul, one_mul]
  have hAddScaleNeg : ∀ (Y : m144_Phasor2D F),
      m144_pAdd Y (m144_pScale u (m144_pNeg Y)) = m144_pScale (1 - u) Y := by
    intro Y
    apply m144_phasor_ext
    · dsimp only [m144_pAdd, m144_pScale, m144_pNeg]
      rw [mul_neg, ← sub_eq_add_neg, sub_mul, one_mul]
    · dsimp only [m144_pAdd, m144_pScale, m144_pNeg]
      rw [mul_neg, ← sub_eq_add_neg, sub_mul, one_mul]
  have hPosRhs : ∀ (Y : m144_Phasor2D F),
      m144_pMul (m144_inv1ju u) (m144_pAdd Y (m144_pScale u (m144_pRot90 (m144_pNeg (m144_pRot90 Y))))) =
      m144_pMul (m144_Hpos u) Y := by
    intro Y
    rw [m144_pRot90_neg, m144_pRot90_rot90, m144_pNeg_neg, hAddScale Y]
    rw [m144_pMul_scale_right, ← m144_Hpos_eq_scale_inv1ju]
  have hNegRhs : ∀ (Y : m144_Phasor2D F),
      m144_pMul (m144_inv1ju u) (m144_pAdd Y (m144_pScale u (m144_pRot90 (m144_pRot90 Y)))) =
      m144_pMul (m144_Hneg u) Y := by
    intro Y
    rw [m144_pRot90_rot90, hAddScaleNeg Y]
    rw [m144_pMul_scale_right, ← m144_Hneg_eq_scale_inv1ju]

  have hPartPos : ∀ (Vin Vout : m144_Polyphase4 F) (X : m144_Phasor2D F),
      m144_isPosSeq Vin X →
      m144_gingellUnloadedKCL G wC Vin Vout →
      m144_isPosSeq Vout (m144_pMul (m144_Hpos u) X) ∧
      m144_normSq Vout.v0 = (sq (1 + u) / (1 + sq u)) * m144_normSq X := by
    intro Vin Vout X hVin hKCL
    have hSol := m144_emergent_single_stage_general_kcl_phasor_solution hG hu hKCL
    rw [hVin] at hSol
    dsimp only [m144_mkPosSeq] at hSol
    have hv0 : Vout.v0 = m144_pMul (m144_Hpos u) X := by
      rw [hSol.2.1]
      exact hPosRhs X
    have hv90 : Vout.v90 = m144_pNeg (m144_pRot90 (m144_pMul (m144_Hpos u) X)) := by
      rw [hSol.2.2.1]
      have hNext1 : m144_pNeg X = m144_pNeg (m144_pRot90 (m144_pNeg (m144_pRot90 X))) := by
        rw [m144_pRot90_neg, m144_pRot90_rot90, m144_pNeg_neg]
      rw [hNext1, hPosRhs (m144_pNeg (m144_pRot90 X)), m144_pMul_neg_right, m144_pMul_rot90_right]
    have hv180 : Vout.v180 = m144_pNeg (m144_pMul (m144_Hpos u) X) := by
      rw [hSol.2.2.2.1]
      have hNext2 : m144_pRot90 X = m144_pNeg (m144_pRot90 (m144_pNeg X)) := by
        rw [m144_pRot90_neg, m144_pNeg_neg]
      rw [hNext2, hPosRhs (m144_pNeg X), m144_pMul_neg_right]
    have hv270 : Vout.v270 = m144_pRot90 (m144_pMul (m144_Hpos u) X) := by
      rw [hSol.2.2.2.2]
      have hNext3 : X = m144_pNeg (m144_pRot90 (m144_pRot90 X)) := by
        rw [m144_pRot90_rot90, m144_pNeg_neg]
      have hRhs3 : m144_pAdd (m144_pRot90 X) (m144_pScale u (m144_pRot90 X)) =
          m144_pAdd (m144_pRot90 X) (m144_pScale u (m144_pRot90 (m144_pNeg (m144_pRot90 (m144_pRot90 X))))) := by
        rw [← hNext3]
      rw [hRhs3, hPosRhs (m144_pRot90 X), m144_pMul_rot90_right]
    have hIsPos : m144_isPosSeq Vout (m144_pMul (m144_Hpos u) X) :=
      m144_poly_ext Vout _ hv0 hv90 hv180 hv270
    have hNorm0 : m144_normSq Vout.v0 = (sq (1 + u) / (1 + sq u)) * m144_normSq X := by
      rw [hv0, m144_brahmagupta_normSq_mul, m144_normSq_Hpos]
    exact ⟨hIsPos, hNorm0⟩

  have hPartNeg : ∀ (Vin Vout : m144_Polyphase4 F) (X : m144_Phasor2D F),
      m144_isNegSeq Vin X →
      m144_gingellUnloadedKCL G wC Vin Vout →
      m144_isNegSeq Vout (m144_pMul (m144_Hneg u) X) ∧
      m144_normSq Vout.v0 = (sq (1 - u) / (1 + sq u)) * m144_normSq X := by
    intro Vin Vout X hVin hKCL
    have hSol := m144_emergent_single_stage_general_kcl_phasor_solution hG hu hKCL
    rw [hVin] at hSol
    dsimp only [m144_mkNegSeq] at hSol
    have hv0 : Vout.v0 = m144_pMul (m144_Hneg u) X := by
      rw [hSol.2.1]
      exact hNegRhs X
    have hv90 : Vout.v90 = m144_pRot90 (m144_pMul (m144_Hneg u) X) := by
      rw [hSol.2.2.1]
      have hNext1 : m144_pNeg X = m144_pRot90 (m144_pRot90 X) := rfl
      have hRhs1 : m144_pAdd (m144_pRot90 X) (m144_pScale u (m144_pRot90 (m144_pNeg X))) =
          m144_pAdd (m144_pRot90 X) (m144_pScale u (m144_pRot90 (m144_pRot90 (m144_pRot90 X)))) := by
        rw [← hNext1]
      rw [hRhs1, hNegRhs (m144_pRot90 X), m144_pMul_rot90_right]
    have hv180 : Vout.v180 = m144_pNeg (m144_pMul (m144_Hneg u) X) := by
      rw [hSol.2.2.2.1]
      have hNext2 : m144_pNeg (m144_pRot90 X) = m144_pRot90 (m144_pNeg X) := rfl
      rw [hNext2, hNegRhs (m144_pNeg X), m144_pMul_neg_right]
    have hv270 : Vout.v270 = m144_pNeg (m144_pRot90 (m144_pMul (m144_Hneg u) X)) := by
      rw [hSol.2.2.2.2]
      have hNext3 : X = m144_pRot90 (m144_pNeg (m144_pRot90 X)) := by
        rw [m144_pRot90_neg, m144_pRot90_rot90, m144_pNeg_neg]
      have hRhs3 : m144_pAdd (m144_pNeg (m144_pRot90 X)) (m144_pScale u (m144_pRot90 X)) =
          m144_pAdd (m144_pNeg (m144_pRot90 X))
                    (m144_pScale u (m144_pRot90 (m144_pRot90 (m144_pNeg (m144_pRot90 X))))) := by
        rw [← hNext3]
      rw [hRhs3, hNegRhs (m144_pNeg (m144_pRot90 X)), m144_pMul_neg_right, m144_pMul_rot90_right]
    have hIsNeg : m144_isNegSeq Vout (m144_pMul (m144_Hneg u) X) :=
      m144_poly_ext Vout _ hv0 hv90 hv180 hv270
    have hNorm0 : m144_normSq Vout.v0 = (sq (1 - u) / (1 + sq u)) * m144_normSq X := by
      rw [hv0, m144_brahmagupta_normSq_mul, m144_normSq_Hneg]
    exact ⟨hIsNeg, hNorm0⟩

  have hHneg1 : m144_Hneg (1 : F) = m144_pZero := by
    apply m144_phasor_ext
    · dsimp only [m144_Hneg, m144_pZero]
      rw [sub_self, div_eq_mul_inv, zero_mul]
    · dsimp only [m144_Hneg, m144_pZero]
      rw [sub_self, mul_zero, neg_zero, div_eq_mul_inv, zero_mul]

  have hNull : ∀ (Vin Vout : m144_Polyphase4 F) (X : m144_Phasor2D F),
      u = 1 →
      m144_isNegSeq Vin X →
      m144_gingellUnloadedKCL G wC Vin Vout →
      Vout = m144_polyZero := by
    intro Vin Vout X hu1 hVin hKCL
    have hN := (hPartNeg Vin Vout X hVin hKCL).1
    rw [hu1, hHneg1] at hN
    have hZeroMul : m144_pMul m144_pZero X = m144_pZero := by
      apply m144_phasor_ext
      · dsimp only [m144_pMul, m144_pZero]
        rw [zero_mul, zero_mul, sub_zero]
      · dsimp only [m144_pMul, m144_pZero]
        rw [zero_mul, zero_mul, add_zero]
    rw [hZeroMul] at hN
    rw [hN]
    apply m144_poly_ext
    · exact rfl
    · apply m144_phasor_ext
      · dsimp only [m144_mkNegSeq, m144_pRot90, m144_pZero]
        exact neg_zero
      · exact rfl
    · apply m144_phasor_ext
      · dsimp only [m144_mkNegSeq, m144_pNeg, m144_pZero]
        exact neg_zero
      · dsimp only [m144_mkNegSeq, m144_pNeg, m144_pZero]
        exact neg_zero
    · apply m144_phasor_ext
      · dsimp only [m144_mkNegSeq, m144_pNeg, m144_pRot90, m144_pZero]
        rw [neg_zero, neg_zero]
        exact rfl
      · dsimp only [m144_mkNegSeq, m144_pNeg, m144_pRot90, m144_pZero]
        exact neg_zero

  exact ⟨hPartPos, hPartNeg, hHneg1, hNull⟩

private theorem m144_node_active_power_balance {F : Type u} [OrderedField F]
    {G wC : F} {vInCurr vInNext vOut : m144_Phasor2D F}
    (hNode : m144_nodeUnloadedKCL G wC vInCurr vInNext vOut) :
    m144_pDot vInCurr (m144_pScale G (m144_pSub vInCurr vOut)) +
    m144_pDot vInNext (m144_pScale wC (m144_pRot90 (m144_pSub vInNext vOut))) =
    G * m144_normSq (m144_pSub vInCurr vOut) := by
  let iR := m144_pScale G (m144_pSub vInCurr vOut)
  let iC := m144_pScale wC (m144_pRot90 (m144_pSub vInNext vOut))
  have hZeroOut : m144_pDot vOut iR + m144_pDot vOut iC = 0 := by
    rw [← m144_pDot_add_right vOut iR iC]
    have hK : m144_pAdd iR iC = m144_pZero := hNode
    rw [hK]
    dsimp only [m144_pDot, m144_pZero]
    rw [mul_zero, mul_zero, add_zero]
  have hCapZero : m144_pDot (m144_pSub vInNext vOut) iC = 0 := by
    dsimp only [iC]
    rw [m144_pDot_scale_right, m144_pDot_rot90_self, mul_zero]
  have hResNorm : m144_pDot (m144_pSub vInCurr vOut) iR =
      G * m144_normSq (m144_pSub vInCurr vOut) := by
    dsimp only [iR]
    rw [m144_pDot_scale_right, m144_pDot_self]
  calc
    m144_pDot vInCurr iR + m144_pDot vInNext iC
      = (m144_pDot vInCurr iR + m144_pDot vInNext iC) - (m144_pDot vOut iR + m144_pDot vOut iC) := by
          rw [hZeroOut, sub_zero]
    _ = m144_pDot (m144_pSub vInCurr vOut) iR + m144_pDot (m144_pSub vInNext vOut) iC := by
          rw [m144_pDot_sub_left, m144_pDot_sub_left, sub_add_sub_comm]
    _ = G * m144_normSq (m144_pSub vInCurr vOut) := by
          rw [hResNorm, hCapZero, add_zero]

-- ============================================================================
-- THEOREM 3: UNLOADED +3 dB CONSTRUCTIVE VOLTAGE GAIN & STRICT PASSIVITY
-- ============================================================================
theorem m144_unloaded_positive_sequence_constructive_voltage_gain_and_strict_passivity
    {F : Type u} [OrderedField F]
    {G wC u : F} {Vin Vout : m144_Polyphase4 F} {X : m144_Phasor2D F}
    (hG : (0 : F) < G)
    (hu_pos : (0 : F) < u)
    (hu : wC = u * G)
    (hX : m144_normSq X ≠ 0)
    (hVin : m144_isPosSeq Vin X)
    (hKCL : m144_gingellUnloadedKCL G wC Vin Vout) :
    m144_normSq X < m144_normSq Vout.v0 ∧
    m144_normSq Vout.v0 ≤ 2 * m144_normSq X ∧
    (u = 1 → m144_normSq Vout.v0 = 2 * m144_normSq X) ∧
    m144_fourSourceAvgPower Vin (m144_sourceCurrents G wC Vin Vout) =
      m144_fourResistorAvgPower G Vin Vout ∧
    m144_fourResistorAvgPower G Vin Vout =
      ((4 * G * sq u) / (1 + sq u)) * m144_normSq X ∧
    (0 : F) < m144_fourResistorAvgPower G Vin Vout ∧
    (u = 1 →
      m144_fourResistorAvgPower G Vin Vout = 2 * G * m144_normSq X ∧
      G * m144_fourBranchResNormSq Vin Vout = 4 * G * m144_normSq X) := by
  have hXpos : (0 : F) < m144_normSq X := by
    cases (le_iff_lt_or_eq 0 (m144_normSq X)).mp
      (add_nonneg (sq_nonneg X.re) (sq_nonneg X.im)) with
    | inl hlt => exact hlt
    | inr heq => exact False.elim (hX heq.symm)
  have hDenPos : (0 : F) < 1 + sq u := m144_one_plus_sq_pos u
  have hDenNe : (1 : F) + sq u ≠ 0 := ne_of_gt hDenPos
  have hSeq := (m144_emergent_single_stage_sequence_asymmetric_transfer hG hu).1
    Vin Vout X hVin hKCL
  have hOutNorm : m144_normSq Vout.v0 = (sq (1 + u) / (1 + sq u)) * m144_normSq X := hSeq.2

  have hSq1pu : sq (1 + u) = (1 + sq u) + 2 * u := by
    dsimp only [sq]
    have hTwo : (2 : F) = 1 + 1 := rfl
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hTwo, add_mul, one_mul]
    rw [add_comm u (u * u), add_add_add_comm 1 u (u * u) u]

  have hGainGt1 : m144_normSq X < m144_normSq Vout.v0 := by
    rw [hOutNorm]
    apply lt_of_sub_pos
    have hDiff : (sq (1 + u) / (1 + sq u)) * m144_normSq X - m144_normSq X =
        ((2 * u) / (1 + sq u)) * m144_normSq X := by
      have hSub1 : sq (1 + u) / (1 + sq u) - 1 = (2 * u) / (1 + sq u) := by
        rw [hSq1pu, ← m144_add_div_same (1 + sq u) (2 * u) (1 + sq u)]
        rw [div_eq_mul_inv (1 + sq u) (1 + sq u), mul_inv_cancel hDenNe]
        rw [add_comm 1 ((2 * u) / (1 + sq u)), add_sub_cancel]
      calc
        (sq (1 + u) / (1 + sq u)) * m144_normSq X - m144_normSq X
          = (sq (1 + u) / (1 + sq u) - 1) * m144_normSq X := by rw [sub_mul, one_mul]
        _ = ((2 * u) / (1 + sq u)) * m144_normSq X := by rw [hSub1]
    rw [hDiff]
    exact OrderedField.mul_pos (div_pos (OrderedField.mul_pos two_pos hu_pos) hDenPos) hXpos

  have hTwoMinus : 2 * (1 + sq u) - sq (1 + u) = sq (1 - u) := by
    have hTwo : (2 : F) = 1 + 1 := rfl
    have hSq1mu : sq (1 - u) = (1 + sq u) - 2 * u := by
      dsimp only [sq]
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hTwo, add_mul, one_mul]
      rw [sub_eq_add_neg (1 - u) (u - u * u), neg_sub, sub_eq_add_neg 1 u, sub_eq_add_neg (u * u) u]
      rw [add_add_add_comm 1 (-u) (u * u) (-u), ← neg_add, ← sub_eq_add_neg]
    rw [hSq1pu, hSq1mu, hTwo, add_mul, one_mul]
    rw [sub_eq_add_neg ((1 + sq u) + (1 + sq u)) ((1 + sq u) + (1 + 1) * u), neg_add]
    rw [add_add_add_comm (1 + sq u) (1 + sq u) (-(1 + sq u)) (-((1 + 1) * u))]
    rw [add_neg_cancel, zero_add, ← sub_eq_add_neg]

  have hGainLe2 : m144_normSq Vout.v0 ≤ 2 * m144_normSq X := by
    rw [hOutNorm]
    apply hyst_sub_nonneg_iff.mp
    have hDiff2 : 2 * m144_normSq X - (sq (1 + u) / (1 + sq u)) * m144_normSq X =
        (sq (1 - u) / (1 + sq u)) * m144_normSq X := by
      have hSub2 : 2 - sq (1 + u) / (1 + sq u) = sq (1 - u) / (1 + sq u) := by
        apply (eq_div_iff_mul_eq hDenNe).mpr
        rw [mul_sub, mul_comm (1 + sq u) 2, mul_div_cancel_left _ hDenNe]
        exact hTwoMinus
      rw [← sub_mul, hSub2]
    rw [hDiff2, div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg (sq_nonneg (1 - u)) (le_of_lt (inv_pos hDenPos))) (le_of_lt hXpos)

  have hGainAt1 : u = 1 → m144_normSq Vout.v0 = 2 * m144_normSq X := by
    intro hu1
    rw [hOutNorm, hu1]
    have hTwo : (1 : F) + 1 = 2 := rfl
    have hSq1 : sq (1 : F) = 1 := mul_one 1
    rw [hSq1, hTwo]
    dsimp only [sq]
    rw [mul_div_cancel_right 2 two_ne_zero]

  have hTellegen : m144_fourSourceAvgPower Vin (m144_sourceCurrents G wC Vin Vout) =
      m144_fourResistorAvgPower G Vin Vout := by
    dsimp only [m144_fourSourceAvgPower, m144_sourceCurrents, m144_fourResistorAvgPower,
                m144_fourBranchResNormSq]
    rw [m144_pDot_add_right, m144_pDot_add_right, m144_pDot_add_right, m144_pDot_add_right]
    let pR0 := m144_pDot Vin.v0 (m144_pScale G (m144_pSub Vin.v0 Vout.v0))
    let pC3 := m144_pDot Vin.v0 (m144_pScale wC (m144_pRot90 (m144_pSub Vin.v0 Vout.v270)))
    let pR1 := m144_pDot Vin.v90 (m144_pScale G (m144_pSub Vin.v90 Vout.v90))
    let pC0 := m144_pDot Vin.v90 (m144_pScale wC (m144_pRot90 (m144_pSub Vin.v90 Vout.v0)))
    let pR2 := m144_pDot Vin.v180 (m144_pScale G (m144_pSub Vin.v180 Vout.v180))
    let pC1 := m144_pDot Vin.v180 (m144_pScale wC (m144_pRot90 (m144_pSub Vin.v180 Vout.v90)))
    let pR3 := m144_pDot Vin.v270 (m144_pScale G (m144_pSub Vin.v270 Vout.v270))
    let pC2 := m144_pDot Vin.v270 (m144_pScale wC (m144_pRot90 (m144_pSub Vin.v270 Vout.v180)))
    have hPerm : ((pR0 + pC3) + (pR1 + pC0)) + ((pR2 + pC1) + (pR3 + pC2)) =
        ((pR0 + pC0) + (pR1 + pC1)) + ((pR2 + pC2) + (pR3 + pC3)) := by
      have hA : (pR0 + pC3) + (pR1 + pC0) = (pR0 + pC0) + (pC3 + pR1) := by
        rw [add_comm pR1 pC0, add_add_add_comm pR0 pC3 pC0 pR1]
      have hB : (pR2 + pC1) + (pR3 + pC2) = (pR2 + pC2) + (pC1 + pR3) := by
        rw [add_comm pR3 pC2, add_add_add_comm pR2 pC1 pC2 pR3]
      have hC : (pC3 + pR1) + (pC1 + pR3) = (pR1 + pC1) + (pR3 + pC3) := by
        rw [add_comm pC1 pR3, add_add_add_comm pC3 pR1 pR3 pC1,
            add_comm (pC3 + pR3) (pR1 + pC1), add_comm pC3 pR3]
      rw [hA, hB, add_add_add_comm (pR0 + pC0) (pC3 + pR1) (pR2 + pC2) (pC1 + pR3)]
      rw [hC, add_add_add_comm (pR0 + pC0) (pR2 + pC2) (pR1 + pC1) (pR3 + pC3)]
    show (((pR0 + pC3) + (pR1 + pC0)) + ((pR2 + pC1) + (pR3 + pC2))) / 2 = _
    rw [hPerm]
    dsimp only [pR0, pC0, pR1, pC1, pR2, pC2, pR3, pC3]
    rw [m144_node_active_power_balance hKCL.1,
        m144_node_active_power_balance hKCL.2.1,
        m144_node_active_power_balance hKCL.2.2.1,
        m144_node_active_power_balance hKCL.2.2.2]
    rw [← mul_add G _ _, ← mul_add G _ _, ← mul_add G _ _]
    rw [div_eq_mul_inv _ 2, div_eq_mul_inv G 2, mul_assoc G _ (inv 2)]
    rw [mul_comm _ (inv 2), ← mul_assoc G (inv 2) _]

  have hDiffOp : ∀ (Y : m144_Phasor2D F),
      m144_normSq (m144_pSub Y (m144_pMul (m144_Hpos u) Y)) =
      ((2 * sq u) / (1 + sq u)) * m144_normSq Y := by
    intro Y
    let dlt : m144_Phasor2D F :=
      { re := (sq u - u) / (1 + sq u), im := (u * (1 + u)) / (1 + sq u) }
    have hSubMul : m144_pSub Y (m144_pMul (m144_Hpos u) Y) = m144_pMul dlt Y := by
      have hOneMinus : (1 : F) - (1 + u) / (1 + sq u) = (sq u - u) / (1 + sq u) := by
        apply (eq_div_iff_mul_eq hDenNe).mpr
        rw [mul_sub, mul_one, mul_div_cancel_left _ hDenNe]
        rw [sub_eq_add_neg (1 + sq u) (1 + u), neg_add, add_add_add_comm 1 (sq u) (-1) (-u)]
        rw [add_neg_cancel, zero_add, ← sub_eq_add_neg]
      have hNegDiv : (-(u * (1 + u))) / (1 + sq u) = -((u * (1 + u)) / (1 + sq u)) := by
        rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]
      apply m144_phasor_ext
      · dsimp only [m144_pSub, m144_pMul, m144_Hpos, dlt]
        rw [← hOneMinus, hNegDiv, sub_mul, one_mul, neg_mul]
        let A := ((1 + u) / (1 + sq u)) * Y.re
        let B := ((u * (1 + u)) / (1 + sq u)) * Y.im
        show Y.re - (A - (-B)) = (Y.re - A) - B
        rw [sub_eq_add_neg A (-B), neg_neg]
        rw [sub_eq_add_neg Y.re (A + B), neg_add, ← add_assoc Y.re (-A) (-B)]
        rw [← sub_eq_add_neg Y.re A, ← sub_eq_add_neg (Y.re - A) B]
      · dsimp only [m144_pSub, m144_pMul, m144_Hpos, dlt]
        rw [← hOneMinus, hNegDiv, sub_mul, one_mul, neg_mul]
        let A := ((1 + u) / (1 + sq u)) * Y.im
        let B := ((u * (1 + u)) / (1 + sq u)) * Y.re
        show Y.im - (A + (-B)) = (Y.im - A) + B
        rw [sub_eq_add_neg Y.im (A + (-B)), neg_add, neg_neg, ← add_assoc Y.im (-A) B]
        rw [← sub_eq_add_neg Y.im A]
    rw [hSubMul, m144_brahmagupta_normSq_mul]
    have hDltNorm : m144_normSq dlt = (2 * sq u) / (1 + sq u) := by
      dsimp only [m144_normSq, dlt]
      rw [m144_sq_div _ hDenNe, m144_sq_div _ hDenNe, m144_add_div_same]
      have hNumFactor : sq (sq u - u) + sq (u * (1 + u)) = (2 * sq u) * (1 + sq u) := by
        have hF1 : sq u - u = u * (u - 1) := by
          dsimp only [sq]
          rw [mul_sub, mul_one]
        have hSqMul : ∀ (a b : F), sq (a * b) = sq a * sq b := by
          intro a b
          dsimp only [sq]
          exact mul_mul_mul_comm a b a b
        have hSumSq : sq (u - 1) + sq (1 + u) = 2 * (1 + sq u) := by
          rw [m144_sq_sub_comm u 1, ← hTwoMinus]
          rw [sub_add_cancel]
        rw [hF1, hSqMul u (u - 1), hSqMul u (1 + u), ← mul_add (sq u) (sq (u - 1)) (sq (1 + u))]
        rw [hSumSq, ← mul_assoc (sq u) 2 (1 + sq u), mul_comm (sq u) 2]
      rw [hNumFactor]
      dsimp only [sq]
      dsimp only [sq] at hDenNe
      apply Eq.symm
      apply (eq_div_iff_mul_eq (mul_ne_zero hDenNe hDenNe)).mpr
      calc
        ((1 + u * u) * (1 + u * u)) * ((2 * (u * u)) / (1 + u * u))
          = (1 + u * u) * ((1 + u * u) * ((2 * (u * u)) / (1 + u * u))) := mul_assoc _ _ _
        _ = (1 + u * u) * (2 * (u * u)) := by rw [mul_div_cancel_left _ hDenNe]
        _ = (2 * (u * u)) * (1 + u * u) := mul_comm _ _
    rw [hDltNorm]

  have hFourBranches : m144_fourBranchResNormSq Vin Vout =
      (4 * ((2 * sq u) / (1 + sq u))) * m144_normSq X := by
    have hVoutPos : Vout = m144_mkPosSeq (m144_pMul (m144_Hpos u) X) := hSeq.1
    rw [hVin, hVoutPos]
    dsimp only [m144_fourBranchResNormSq, m144_mkPosSeq]
    let kfac := (2 * sq u) / (1 + sq u)
    have hb0 : m144_normSq (m144_pSub X (m144_pMul (m144_Hpos u) X)) =
        kfac * m144_normSq X := hDiffOp X
    have hb1 : m144_normSq (m144_pSub (m144_pNeg (m144_pRot90 X))
                (m144_pNeg (m144_pRot90 (m144_pMul (m144_Hpos u) X)))) =
        kfac * m144_normSq X := by
      have hRw : m144_pNeg (m144_pRot90 (m144_pMul (m144_Hpos u) X)) =
          m144_pMul (m144_Hpos u) (m144_pNeg (m144_pRot90 X)) := by
        rw [m144_pMul_neg_right, m144_pMul_rot90_right]
      rw [hRw, hDiffOp (m144_pNeg (m144_pRot90 X)), m144_normSq_neg, m144_normSq_rot90]
    have hb2 : m144_normSq (m144_pSub (m144_pNeg X) (m144_pNeg (m144_pMul (m144_Hpos u) X))) =
        kfac * m144_normSq X := by
      rw [← m144_pMul_neg_right (m144_Hpos u) X, hDiffOp (m144_pNeg X), m144_normSq_neg]
    have hb3 : m144_normSq (m144_pSub (m144_pRot90 X) (m144_pRot90 (m144_pMul (m144_Hpos u) X))) =
        kfac * m144_normSq X := by
      rw [← m144_pMul_rot90_right (m144_Hpos u) X, hDiffOp (m144_pRot90 X), m144_normSq_rot90]
    rw [hb0, hb1, hb2, hb3]
    rw [← add_mul, ← add_mul]
    have hFourK : (kfac + kfac) + (kfac + kfac) = 4 * kfac := by
      have hFour : (4 : F) = (1 + 1) + (1 + 1) := rfl
      rw [hFour, add_mul, add_mul, one_mul]
    rw [hFourK]

  have hAvgPwr : m144_fourResistorAvgPower G Vin Vout =
      ((4 * G * sq u) / (1 + sq u)) * m144_normSq X := by
    dsimp only [m144_fourResistorAvgPower]
    rw [hFourBranches, ← mul_assoc (G / 2) _ (m144_normSq X)]
    have hCoeff : (G / 2) * (4 * ((2 * sq u) / (1 + sq u))) = (4 * G * sq u) / (1 + sq u) := by
      apply (eq_div_iff_mul_eq hDenNe).mpr
      apply eq_of_mul_right_cancel two_ne_zero
      calc
        ((1 + sq u) * ((G / 2) * (4 * ((2 * sq u) / (1 + sq u))))) * 2
          = ((G / 2) * 2) * (4 * ((1 + sq u) * ((2 * sq u) / (1 + sq u)))) := by
              rw [← mul_assoc (1 + sq u) (G / 2) _, mul_comm (1 + sq u) (G / 2), mul_assoc (G / 2) (1 + sq u) _]
              rw [mul_assoc (G / 2) _ 2, mul_comm ((1 + sq u) * _) 2, ← mul_assoc (G / 2) 2 _]
              rw [← mul_assoc (1 + sq u) 4 _, mul_comm (1 + sq u) 4, mul_assoc 4 (1 + sq u) _]
        _ = G * (4 * (2 * sq u)) := by
              rw [div_mul_cancel G two_ne_zero, mul_div_cancel_left (2 * sq u) hDenNe]
        _ = (4 * G * sq u) * 2 := by
              rw [← mul_assoc 4 2 (sq u), mul_comm 4 2, mul_assoc 2 4 (sq u)]
              rw [← mul_assoc G 2 (4 * sq u), mul_comm G 2, mul_assoc 2 G (4 * sq u)]
              rw [← mul_assoc G 4 (sq u), mul_comm G 4, mul_comm 2 (4 * G * sq u)]
    rw [hCoeff]

  have hPwrPos : (0 : F) < m144_fourResistorAvgPower G Vin Vout := by
    rw [hAvgPwr]
    exact OrderedField.mul_pos
      (div_pos (OrderedField.mul_pos (OrderedField.mul_pos four_pos hG)
                 (sq_pos_of_ne_zero (ne_of_gt hu_pos))) hDenPos)
      hXpos

  have hAt1 : u = 1 →
      m144_fourResistorAvgPower G Vin Vout = 2 * G * m144_normSq X ∧
      G * m144_fourBranchResNormSq Vin Vout = 4 * G * m144_normSq X := by
    intro hu1
    have hSq1 : sq (1 : F) = 1 := mul_one 1
    have h1p1 : (1 : F) + 1 = 2 := rfl
    have hFourEq : (4 : F) = 2 * 2 := by
      show (1 + 1) + (1 + 1) = (1 + 1) * (1 + 1)
      rw [mul_add, mul_one]
    have hP1 : m144_fourResistorAvgPower G Vin Vout = 2 * G * m144_normSq X := by
      rw [hAvgPwr, hu1, hSq1, mul_one, h1p1, hFourEq]
      rw [mul_assoc 2 2 G, mul_comm 2 (2 * G), mul_div_cancel_right (2 * G) two_ne_zero]
    have hP2 : G * m144_fourBranchResNormSq Vin Vout = 4 * G * m144_normSq X := by
      rw [hFourBranches, hu1, hSq1, mul_one, h1p1]
      have h2div2 : (2 : F) / 2 = 1 := by
        rw [div_eq_mul_inv, mul_inv_cancel two_ne_zero]
      rw [h2div2, mul_one, ← mul_assoc G 4 _, mul_comm G 4]
    exact ⟨hP1, hP2⟩

  exact ⟨hGainGt1, hGainLe2, hGainAt1, hTellegen, hAvgPwr, hPwrPos, hAt1⟩

-- ============================================================================
-- THEOREM 4: SINGLE-STAGE IMAGE REJECTION RATIO & LOG-SYMMETRY IDENTITY
-- ============================================================================
theorem m144_single_stage_image_rejection_ratio_identity
    {F : Type u} [OrderedField F] (u : F) :
    ((1 : F) + u ≠ 0 →
      m144_irrInv u = sq ((1 - u) / (1 + u)) ∧
      (m144_irrInv u = 0 ↔ u = 1)) ∧
    ((0 : F) < u →
      (1 : F) - m144_irrInv u = (4 * u) / sq (1 + u) ∧
      (0 : F) ≤ m144_irrInv u ∧
      m144_irrInv u < 1 ∧
      m144_irrInv (inv u) = m144_irrInv u) := by
  have hFormulaGen : ∀ (v : F), (1 : F) + v ≠ 0 →
      m144_irrInv v = sq ((1 - v) / (1 + v)) := by
    intro v h1pv
    have hDenNe : (1 : F) + sq v ≠ 0 := m144_one_plus_sq_ne_zero v
    have hSq1pvNe : sq (1 + v) ≠ 0 := mul_ne_zero h1pv h1pv
    dsimp only [m144_irrInv]
    rw [m144_normSq_Hneg, m144_normSq_Hpos]
    rw [m144_div_div_cancel_denom (sq (1 - v)) hSq1pvNe hDenNe]
    exact (m144_sq_div (1 - v) h1pv).symm

  have hPart1 : (1 : F) + u ≠ 0 →
      m144_irrInv u = sq ((1 - u) / (1 + u)) ∧
      (m144_irrInv u = 0 ↔ u = 1) := by
    intro h1pu
    have hFormula := hFormulaGen u h1pu
    have hZeroIff : m144_irrInv u = 0 ↔ u = 1 := by
      constructor
      · intro hIrr0
        rw [hFormula] at hIrr0
        have hDiv0 : (1 - u) / (1 + u) = 0 := m144_sq_eq_zero_iff.mp hIrr0
        have hSub0 : (1 : F) - u = 0 := by
          calc
            (1 : F) - u = ((1 - u) / (1 + u)) * (1 + u) := (div_mul_cancel (1 - u) h1pu).symm
            _ = 0 := by rw [hDiv0, zero_mul]
        exact (sub_eq_zero_iff.mp hSub0).symm
      · intro hu1
        rw [hFormula, hu1, sub_self, div_eq_mul_inv, zero_mul]
        exact m144_sq_eq_zero_iff.mpr rfl
    exact ⟨hFormula, hZeroIff⟩

  have hPart2 : (0 : F) < u →
      (1 : F) - m144_irrInv u = (4 * u) / sq (1 + u) ∧
      (0 : F) ≤ m144_irrInv u ∧
      m144_irrInv u < 1 ∧
      m144_irrInv (inv u) = m144_irrInv u := by
    intro huPos
    have h1puPos : (0 : F) < 1 + u := add_pos OrderedField.zero_lt_one huPos
    have h1puNe : (1 : F) + u ≠ 0 := ne_of_gt h1puPos
    have hSq1puPos : (0 : F) < sq (1 + u) := sq_pos_of_ne_zero h1puNe
    have hSq1puNe : sq (1 + u) ≠ 0 := ne_of_gt hSq1puPos
    have hF := hFormulaGen u h1puNe
    have hGap : (1 : F) - m144_irrInv u = (4 * u) / sq (1 + u) := by
      rw [hF, m144_sq_div (1 - u) h1puNe]
      apply (eq_div_iff_mul_eq hSq1puNe).mpr
      rw [mul_sub, mul_one, mul_div_cancel_left _ hSq1puNe]
      dsimp only [sq]
      have hP : (1 + u) * (1 + u) = (1 + u * u) + (u + u) := by
        rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one]
        rw [add_comm u (u * u), add_add_add_comm 1 u (u * u) u]
      have hM : (1 - u) * (1 - u) = (1 + u * u) - (u + u) := by
        rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one]
        rw [sub_eq_add_neg (1 - u) (u - u * u), neg_sub, sub_eq_add_neg 1 u, sub_eq_add_neg (u * u) u]
        rw [add_add_add_comm 1 (-u) (u * u) (-u), ← neg_add, ← sub_eq_add_neg]
      rw [hP, hM]
      rw [sub_eq_add_neg ((1 + u * u) + (u + u)) ((1 + u * u) - (u + u)), sub_eq_add_neg (1 + u * u) (u + u)]
      rw [neg_add, neg_neg, add_add_add_comm (1 + u * u) (u + u) (-(1 + u * u)) (u + u)]
      rw [add_neg_cancel, zero_add]
      have hFour : (4 : F) = (1 + 1) + (1 + 1) := rfl
      rw [hFour, add_mul, add_mul, one_mul]
    have hNonneg : (0 : F) ≤ m144_irrInv u := by
      rw [hF]
      exact sq_nonneg ((1 - u) / (1 + u))
    have hLt1 : m144_irrInv u < 1 := by
      apply lt_of_sub_pos
      rw [hGap]
      exact div_pos (OrderedField.mul_pos four_pos huPos) hSq1puPos
    have hRecip : m144_irrInv (inv u) = m144_irrInv u := by
      have huNe : u ≠ 0 := ne_of_gt huPos
      have hInvPos : (0 : F) < inv u := inv_pos huPos
      have h1pInvNe : (1 : F) + inv u ≠ 0 := ne_of_gt (add_pos OrderedField.zero_lt_one hInvPos)
      rw [hFormulaGen (inv u) h1pInvNe, hF]
      have hNegRatio : (1 - inv u) / (1 + inv u) = -((1 - u) / (1 + u)) := by
        apply Eq.symm
        apply (eq_div_iff_mul_eq h1pInvNe).mpr
        apply eq_of_mul_right_cancel huNe
        have hL : ((1 + inv u) * (-((1 - u) / (1 + u)))) * u = u - 1 := by
          calc
            ((1 + inv u) * (-((1 - u) / (1 + u)))) * u
              = ((1 + inv u) * u) * (-((1 - u) / (1 + u))) := by
                  rw [mul_assoc (1 + inv u) _ u, mul_comm _ u, ← mul_assoc]
            _ = (u + 1) * (-((1 - u) / (1 + u))) := by
                  rw [add_mul, one_mul, inv_mul_cancel huNe]
            _ = -((1 + u) * ((1 - u) / (1 + u))) := by
                  rw [add_comm u 1, mul_neg]
            _ = -(1 - u) := by rw [mul_div_cancel_left (1 - u) h1puNe]
            _ = u - 1 := neg_sub 1 u
        have hR : (1 - inv u) * u = u - 1 := by
          rw [sub_mul, one_mul, inv_mul_cancel huNe]
        exact hL.trans hR.symm
      rw [hNegRatio, m144_sq_neg]
    exact ⟨hGap, hNonneg, hLt1, hRecip⟩

  exact ⟨hPart1, hPart2⟩

-- ============================================================================
-- THEOREM 5: TYPE-I HILBERT ALL-FREQUENCY EXACT 90-DEG QUADRATURE SPLITTER
-- ============================================================================
theorem m144_hilbert_all_frequency_exact_90deg_quadrature_generation
    {F : Type u} [OrderedField F]
    {G wC u : F} {Vout : m144_Polyphase4 F} (X : m144_Phasor2D F)
    (hG : (0 : F) < G)
    (hu : wC = u * G)
    (hKCL : m144_gingellUnloadedKCL G wC
      { v0 := X, v90 := m144_pZero, v180 := m144_pNeg X, v270 := m144_pZero } Vout) :
    ({ v0 := X, v90 := m144_pZero, v180 := m144_pNeg X, v270 := m144_pZero } : m144_Polyphase4 F) =
      m144_polyAdd (m144_mkPosSeq (m144_pScale (1 / 2) X))
                   (m144_mkNegSeq (m144_pScale (1 / 2) X)) ∧
    Vout.v0 = m144_pMul (m144_inv1ju u) X ∧
    Vout.v90 = m144_pScale (-u) (m144_pRot90 Vout.v0) ∧
    Vout.v180 = m144_pNeg Vout.v0 ∧
    Vout.v270 = m144_pNeg Vout.v90 ∧
    m144_pDot Vout.v0 Vout.v90 = 0 ∧
    m144_pDot (m144_pSub Vout.v0 Vout.v180) (m144_pSub Vout.v90 Vout.v270) = 0 ∧
    m144_normSq Vout.v90 = sq u * m144_normSq Vout.v0 ∧
    (u = 1 →
      m144_normSq Vout.v90 = m144_normSq Vout.v0 ∧
      m144_normSq Vout.v0 = m144_normSq X / 2 ∧
      m144_isPosSeq Vout Vout.v0) := by
  have hHalfAdd : (1 : F) / 2 + 1 / 2 = 1 := by
    rw [m144_add_div_same]
    have hTwo : (1 : F) + 1 = 2 := rfl
    rw [hTwo, div_eq_mul_inv, mul_inv_cancel two_ne_zero]
  have hSuper :
      ({ v0 := X, v90 := m144_pZero, v180 := m144_pNeg X, v270 := m144_pZero } : m144_Polyphase4 F) =
      m144_polyAdd (m144_mkPosSeq (m144_pScale (1 / 2) X))
                   (m144_mkNegSeq (m144_pScale (1 / 2) X)) := by
    apply m144_poly_ext
    · apply m144_phasor_ext
      · dsimp only [m144_polyAdd, m144_mkPosSeq, m144_mkNegSeq, m144_pAdd, m144_pScale]
        rw [← add_mul, hHalfAdd, one_mul]
      · dsimp only [m144_polyAdd, m144_mkPosSeq, m144_mkNegSeq, m144_pAdd, m144_pScale]
        rw [← add_mul, hHalfAdd, one_mul]
    · apply m144_phasor_ext
      · dsimp only [m144_polyAdd, m144_mkPosSeq, m144_mkNegSeq, m144_pAdd, m144_pNeg,
                    m144_pRot90, m144_pZero]
        rw [neg_add_cancel]
      · dsimp only [m144_polyAdd, m144_mkPosSeq, m144_mkNegSeq, m144_pAdd, m144_pNeg,
                    m144_pRot90, m144_pZero]
        rw [neg_add_cancel]
    · apply m144_phasor_ext
      · dsimp only [m144_polyAdd, m144_mkPosSeq, m144_mkNegSeq, m144_pAdd, m144_pNeg, m144_pScale]
        rw [← neg_add, ← add_mul, hHalfAdd, one_mul]
      · dsimp only [m144_polyAdd, m144_mkPosSeq, m144_mkNegSeq, m144_pAdd, m144_pNeg, m144_pScale]
        rw [← neg_add, ← add_mul, hHalfAdd, one_mul]
    · apply m144_phasor_ext
      · dsimp only [m144_polyAdd, m144_mkPosSeq, m144_mkNegSeq, m144_pAdd, m144_pNeg,
                    m144_pRot90, m144_pZero]
        rw [add_neg_cancel]
      · dsimp only [m144_polyAdd, m144_mkPosSeq, m144_mkNegSeq, m144_pAdd, m144_pNeg,
                    m144_pRot90, m144_pZero]
        rw [add_neg_cancel]

  have hSol := m144_emergent_single_stage_general_kcl_phasor_solution hG hu hKCL
  have hAddZeroR : ∀ (Y : m144_Phasor2D F),
      m144_pAdd Y (m144_pScale u (m144_pRot90 m144_pZero)) = Y := by
    intro Y
    apply m144_phasor_ext
    · dsimp only [m144_pAdd, m144_pScale, m144_pRot90, m144_pZero]
      rw [neg_zero, mul_zero, add_zero]
    · dsimp only [m144_pAdd, m144_pScale, m144_pRot90, m144_pZero]
      rw [mul_zero, add_zero]
  have hAddZeroL : ∀ (Y : m144_Phasor2D F), m144_pAdd m144_pZero Y = Y := by
    intro Y
    apply m144_phasor_ext
    · dsimp only [m144_pAdd, m144_pZero]
      exact zero_add Y.re
    · dsimp only [m144_pAdd, m144_pZero]
      exact zero_add Y.im

  have hv0 : Vout.v0 = m144_pMul (m144_inv1ju u) X := by
    rw [hSol.2.1, hAddZeroR]
  have hv90 : Vout.v90 = m144_pScale (-u) (m144_pRot90 Vout.v0) := by
    rw [hSol.2.2.1, hAddZeroL, hv0, m144_pRot90_neg]
    have hScaleNeg : m144_pScale u (m144_pNeg (m144_pRot90 X)) =
        m144_pScale (-u) (m144_pRot90 X) := by
      apply m144_phasor_ext
      · dsimp only [m144_pScale, m144_pNeg]
        rw [mul_neg, neg_mul]
      · dsimp only [m144_pScale, m144_pNeg]
        rw [mul_neg, neg_mul]
    rw [hScaleNeg, m144_pMul_scale_right, m144_pMul_scale_left, m144_pMul_rot90_right]
  have hv180 : Vout.v180 = m144_pNeg Vout.v0 := by
    rw [hSol.2.2.2.1, hAddZeroR, m144_pMul_neg_right, ← hv0]
  have hv270 : Vout.v270 = m144_pNeg Vout.v90 := by
    rw [hSol.2.2.2.2, hAddZeroL, hv90, hv0]
    rw [m144_pMul_scale_right, m144_pMul_scale_left, m144_pMul_rot90_right]
    apply m144_phasor_ext
    · dsimp only [m144_pScale, m144_pNeg]
      rw [neg_mul, neg_neg]
    · dsimp only [m144_pScale, m144_pNeg]
      rw [neg_mul, neg_neg]

  have hDot0 : m144_pDot Vout.v0 Vout.v90 = 0 := by
    rw [hv90, m144_pDot_scale_right, m144_pDot_rot90_self, mul_zero]
  have hSubDouble : ∀ (Y : m144_Phasor2D F),
      m144_pSub Y (m144_pNeg Y) = m144_pScale 2 Y := by
    intro Y
    have hTwo : (2 : F) = 1 + 1 := rfl
    apply m144_phasor_ext
    · dsimp only [m144_pSub, m144_pNeg, m144_pScale]
      rw [sub_eq_add_neg, neg_neg, hTwo, add_mul, one_mul]
    · dsimp only [m144_pSub, m144_pNeg, m144_pScale]
      rw [sub_eq_add_neg, neg_neg, hTwo, add_mul, one_mul]
  have hDotDiff :
      m144_pDot (m144_pSub Vout.v0 Vout.v180) (m144_pSub Vout.v90 Vout.v270) = 0 := by
    rw [hv180, hv270, hSubDouble Vout.v0, hSubDouble Vout.v90]
    rw [m144_pDot_scale_left, m144_pDot_scale_right, hDot0, mul_zero, mul_zero]

  have hAmp : m144_normSq Vout.v90 = sq u * m144_normSq Vout.v0 := by
    rw [hv90, m144_normSq_scale, m144_sq_neg, m144_normSq_rot90]

  have hAt1 : u = 1 →
      m144_normSq Vout.v90 = m144_normSq Vout.v0 ∧
      m144_normSq Vout.v0 = m144_normSq X / 2 ∧
      m144_isPosSeq Vout Vout.v0 := by
    intro hu1
    have hSq1 : sq (1 : F) = 1 := mul_one 1
    have hAmp1 : m144_normSq Vout.v90 = m144_normSq Vout.v0 := by
      rw [hAmp, hu1, hSq1, one_mul]
    have hHalfNorm : m144_normSq Vout.v0 = m144_normSq X / 2 := by
      rw [hv0, m144_brahmagupta_normSq_mul, m144_normSq_inv1ju, hu1, hSq1]
      have hTwo : (1 : F) + 1 = 2 := rfl
      rw [hTwo, div_eq_mul_inv 1 2, one_mul, mul_comm (inv 2) _, ← div_eq_mul_inv]
    have hNegOneScale : ∀ (Y : m144_Phasor2D F), m144_pScale (-1) Y = m144_pNeg Y := by
      intro Y
      apply m144_phasor_ext
      · dsimp only [m144_pScale, m144_pNeg]
        rw [neg_mul, one_mul]
      · dsimp only [m144_pScale, m144_pNeg]
        rw [neg_mul, one_mul]
    have hv90_1 : Vout.v90 = m144_pNeg (m144_pRot90 Vout.v0) := by
      rw [hv90, hu1, hNegOneScale]
    have hv270_1 : Vout.v270 = m144_pRot90 Vout.v0 := by
      rw [hv270, hv90_1, m144_pNeg_neg]
    have hPos1 : m144_isPosSeq Vout Vout.v0 :=
      m144_poly_ext Vout _ rfl hv90_1 hv180 hv270_1
    exact ⟨hAmp1, hHalfNorm, hPos1⟩

  exact ⟨hSuper, hv0, hv90, hv180, hv270, hDot0, hDotDiff, hAmp, hAt1⟩

-- ============================================================================
-- THEOREM 6: TYPE-II HILBERT ALL-FREQUENCY EQUAL-AMPLITUDE DUALITY
-- ============================================================================
theorem m144_type2_hilbert_all_frequency_equal_amplitude_duality
    {F : Type u} [OrderedField F]
    {G wC u : F} {Vout : m144_Polyphase4 F} (X : m144_Phasor2D F)
    (hG : (0 : F) < G)
    (hu : wC = u * G)
    (hKCL : m144_gingellUnloadedKCL G wC
      { v0 := X, v90 := X, v180 := m144_pNeg X, v270 := m144_pNeg X } Vout) :
    Vout.v0 = X ∧
    Vout.v180 = m144_pNeg X ∧
    m144_normSq Vout.v90 = m144_normSq Vout.v0 ∧
    m144_pDot Vout.v0 Vout.v90 = ((1 - sq u) / (1 + sq u)) * m144_normSq X ∧
    (m144_normSq X ≠ 0 → (0 : F) < u → (m144_pDot Vout.v0 Vout.v90 = 0 ↔ u = 1)) := by
  have hDenNe : (1 : F) + sq u ≠ 0 := m144_one_plus_sq_ne_zero u
  have hSol := m144_emergent_single_stage_general_kcl_phasor_solution hG hu hKCL
  dsimp only at hSol
  let d1u : m144_Phasor2D F := { re := 1, im := u }
  let d1mu : m144_Phasor2D F := { re := 1, im := -u }
  have hdNorm : m144_normSq d1u = 1 + sq u := by
    dsimp only [m144_normSq, d1u, sq]
    rw [mul_one]
  have hdNe : m144_normSq d1u ≠ 0 := by
    rw [hdNorm]
    exact hDenNe
  have hInvEq : m144_inv1ju u = m144_pInv d1u := by
    dsimp only [m144_inv1ju, m144_pInv, d1u]
    rw [hdNorm]
  have hMul1pu : ∀ (Y : m144_Phasor2D F),
      m144_pAdd Y (m144_pScale u (m144_pRot90 Y)) = m144_pMul d1u Y := by
    intro Y
    apply m144_phasor_ext
    · dsimp only [m144_pAdd, m144_pScale, m144_pRot90, m144_pMul, d1u]
      rw [one_mul, mul_neg, ← sub_eq_add_neg]
    · dsimp only [m144_pAdd, m144_pScale, m144_pRot90, m144_pMul, d1u]
      rw [one_mul]
  have hMul1mu : ∀ (Y : m144_Phasor2D F),
      m144_pAdd Y (m144_pScale u (m144_pRot90 (m144_pNeg Y))) = m144_pMul d1mu Y := by
    intro Y
    apply m144_phasor_ext
    · dsimp only [m144_pAdd, m144_pScale, m144_pRot90, m144_pNeg, m144_pMul, d1mu]
      rw [one_mul, neg_neg, neg_mul, sub_eq_add_neg, neg_neg]
    · dsimp only [m144_pAdd, m144_pScale, m144_pRot90, m144_pNeg, m144_pMul, d1mu]
      rw [one_mul, mul_neg, neg_mul]

  have hv0 : Vout.v0 = X := by
    rw [hSol.2.1, hMul1pu X, hInvEq, m144_pMul_pInv_left hdNe X]
  have hv180 : Vout.v180 = m144_pNeg X := by
    rw [hSol.2.2.2.1, hMul1pu (m144_pNeg X), hInvEq, m144_pMul_pInv_left hdNe (m144_pNeg X)]

  let hap : m144_Phasor2D F := m144_pMul (m144_inv1ju u) d1mu
  have hv90 : Vout.v90 = m144_pMul hap X := by
    rw [hSol.2.2.1, hMul1mu X, ← m144_pMul_assoc]

  have hHapExact : hap =
      { re := (1 - sq u) / (1 + sq u), im := (-(2 * u)) / (1 + sq u) } := by
    apply m144_phasor_ext
    · dsimp only [hap, m144_pMul, m144_inv1ju, d1mu, sq]
      rw [mul_one, div_eq_mul_inv (-u) _, mul_assoc (-u) _ (-u), mul_comm _ (-u), ← mul_assoc (-u) (-u) _]
      rw [neg_mul_neg, ← div_eq_mul_inv (u * u) _, m144_sub_div_same]
    · dsimp only [hap, m144_pMul, m144_inv1ju, d1mu]
      rw [mul_one, div_eq_mul_inv 1 _, one_mul, mul_comm (inv _) (-u), ← div_eq_mul_inv (-u) _]
      rw [m144_add_div_same, ← neg_add]
      have hTwoU : u + u = 2 * u := by
        have hTwo : (2 : F) = 1 + 1 := rfl
        rw [hTwo, add_mul, one_mul]
      rw [hTwoU]

  have hAllPassNorm : m144_normSq hap = 1 := by
    dsimp only [hap]
    rw [m144_brahmagupta_normSq_mul, m144_normSq_inv1ju]
    have hd1muNorm : m144_normSq d1mu = 1 + sq u := by
      dsimp only [m144_normSq, d1mu]
      rw [m144_sq_neg]
      have hSq1 : sq (1 : F) = 1 := mul_one 1
      rw [hSq1]
    rw [hd1muNorm, div_eq_mul_inv, one_mul, inv_mul_cancel hDenNe]

  have hAmpEq : m144_normSq Vout.v90 = m144_normSq Vout.v0 := by
    rw [hv90, hv0, m144_brahmagupta_normSq_mul, hAllPassNorm, one_mul]

  have hDotFormula : m144_pDot Vout.v0 Vout.v90 = ((1 - sq u) / (1 + sq u)) * m144_normSq X := by
    rw [hv0, hv90, hHapExact]
    dsimp only [m144_pDot, m144_pMul, m144_normSq, sq]
    let a := (1 - u * u) / (1 + u * u)
    let b := (-(2 * u)) / (1 + u * u)
    show X.re * (a * X.re - b * X.im) + X.im * (a * X.im + b * X.re) =
         a * (X.re * X.re + X.im * X.im)
    rw [mul_sub, mul_add]
    rw [← mul_assoc X.re a X.re, mul_comm X.re a, mul_assoc a X.re X.re]
    rw [← mul_assoc X.im a X.im, mul_comm X.im a, mul_assoc a X.im X.im]
    rw [← mul_assoc X.re b X.im, ← mul_assoc X.im b X.re]
    rw [mul_comm X.im b, mul_assoc b X.im X.re, mul_comm X.im X.re, ← mul_assoc b X.re X.im]
    rw [mul_comm X.re b, mul_assoc b X.re X.im]
    let U := a * (X.re * X.re)
    let V := a * (X.im * X.im)
    let W := b * (X.re * X.im)
    show (U - W) + (V + W) = a * (X.re * X.re + X.im * X.im)
    have hCancel : (U - W) + (V + W) = U + V := by
      rw [add_comm V W, ← add_assoc (U - W) W V, sub_add_cancel]
    rw [hCancel]
    dsimp only [U, V]
    rw [← mul_add]

  have hOrthoIff : m144_normSq X ≠ 0 → (0 : F) < u → (m144_pDot Vout.v0 Vout.v90 = 0 ↔ u = 1) := by
    intro hXne huPos
    constructor
    · intro h0
      rw [hDotFormula] at h0
      have hFrac0 : (1 - sq u) / (1 + sq u) = 0 := by
        apply m144_eq_zero_of_mul_eq_zero_left hXne
        rw [mul_comm]
        exact h0
      have hNum0 : (1 : F) - sq u = 0 := by
        calc
          (1 : F) - sq u = ((1 - sq u) / (1 + sq u)) * (1 + sq u) :=
              (div_mul_cancel (1 - sq u) hDenNe).symm
          _ = 0 := by rw [hFrac0, zero_mul]
      have hDiffFactor : (1 : F) - sq u = (1 - u) * (1 + u) := by
        dsimp only [sq]
        apply Eq.symm
        calc (1 - u) * (1 + u)
          _ = (1 - u) * 1 + (1 - u) * u := mul_add (1 - u) 1 u
          _ = (1 - u) + (u - u * u) := by rw [mul_one, sub_mul, one_mul]
          _ = 1 - u * u := sub_add_sub_cancel 1 u (u * u)
      rw [hDiffFactor] at hNum0
      have h1puNe : (1 : F) + u ≠ 0 := ne_of_gt (add_pos OrderedField.zero_lt_one huPos)
      have h1mu0 : (1 : F) - u = 0 := by
        apply m144_eq_zero_of_mul_eq_zero_left h1puNe
        rw [mul_comm]
        exact hNum0
      exact (sub_eq_zero_iff.mp h1mu0).symm
    · intro hu1
      have hSq1 : sq (1 : F) = 1 := mul_one 1
      rw [hDotFormula, hu1, hSq1, sub_self, div_eq_mul_inv, zero_mul, zero_mul]

  exact ⟨hv0, hv180, hAmpEq, hDotFormula, hOrthoIff⟩


-- ============================================================================
-- DEFINITIONS & HELPERS FOR LOADED CASCADES, STAGGER & MISMATCH (THEOREMS 7-12)
-- ============================================================================

def m144_nodeLoadedKCL {F : Type u} [OrderedField F]
    (G wC : F) (YL vInCurr vInNext vOut : m144_Phasor2D F) : Prop :=
  m144_pSub
    (m144_pAdd (m144_pScale G (m144_pSub vInCurr vOut))
               (m144_pScale wC (m144_pRot90 (m144_pSub vInNext vOut))))
    (m144_pMul YL vOut) = m144_pZero

def m144_gingellLoadedKCL {F : Type u} [OrderedField F]
    (G wC : F) (YL : m144_Phasor2D F) (Vin Vout : m144_Polyphase4 F) : Prop :=
  m144_nodeLoadedKCL G wC YL Vin.v0 Vin.v90 Vout.v0 ∧
  m144_nodeLoadedKCL G wC YL Vin.v90 Vin.v180 Vout.v90 ∧
  m144_nodeLoadedKCL G wC YL Vin.v180 Vin.v270 Vout.v180 ∧
  m144_nodeLoadedKCL G wC YL Vin.v270 Vin.v0 Vout.v270

def m144_loadedDrivingAdmittance {F : Type u} [OrderedField F]
    (G wC : F) (YL : m144_Phasor2D F) : m144_Phasor2D F :=
  m144_pSub { re := G, im := wC }
    (m144_pScale (sq G - sq wC) (m144_pInv { re := G + YL.re, im := wC + YL.im }))

def m144_fourPhaseNormSq {F : Type u} [OrderedField F] (V : m144_Polyphase4 F) : F :=
  (m144_normSq V.v0 + m144_normSq V.v90) + (m144_normSq V.v180 + m144_normSq V.v270)

private theorem m144_sq_div_sub_comm {F : Type u} [OrderedField F] (a b d : F) :
    sq ((a - b) / d) = sq ((b - a) / d) := by
  have hNeg : (a - b) / d = -((b - a) / d) := by
    rw [← neg_sub b a, div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]
  rw [hNeg, m144_sq_neg]

private theorem m144_diff_sq_factor {F : Type u} [OrderedField F] (a b : F) :
    (a - b) * (a + b) = sq a - sq b := by
  dsimp only [sq]
  calc
    (a - b) * (a + b)
      = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem m144_sq_mul {F : Type u} [OrderedField F] (a b : F) :
    sq (a * b) = sq a * sq b := by
  dsimp only [sq]
  exact mul_mul_mul_comm a b a b

private theorem m144_sq_le_sq_of_nonneg {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) ≤ a) (hab : a ≤ b) : sq a ≤ sq b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← m144_diff_sq_factor b a]
  have hba : (0 : F) ≤ b - a := hyst_sub_nonneg_iff.mpr hab
  have hb : (0 : F) ≤ b := hyst_le_trans ha hab
  exact mul_nonneg hba (add_nonneg hb ha)

private theorem m144_mul_le_mul_of_nonneg_left {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

private theorem m144_mul_le_mul_of_nonneg_right {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact m144_mul_le_mul_of_nonneg_left hab hc

private theorem m144_loaded_node_solve {F : Type u} [OrderedField F]
    {G wC : F} {YL vInCurr vInNext vOut : m144_Phasor2D F}
    (hD : m144_normSq { re := G + YL.re, im := wC + YL.im } ≠ 0)
    (hNode : m144_nodeLoadedKCL G wC YL vInCurr vInNext vOut) :
    vOut = m144_pMul (m144_pInv { re := G + YL.re, im := wC + YL.im })
                     (m144_pAdd (m144_pScale G vInCurr) (m144_pScale wC (m144_pRot90 vInNext))) := by
  let D : m144_Phasor2D F := { re := G + YL.re, im := wC + YL.im }
  have hLin : m144_pMul D vOut =
      m144_pAdd (m144_pScale G vInCurr) (m144_pScale wC (m144_pRot90 vInNext)) := by
    have hRe0 := congrArg m144_Phasor2D.re hNode
    have hIm0 := congrArg m144_Phasor2D.im hNode
    dsimp only [m144_pSub, m144_pAdd, m144_pScale, m144_pRot90, m144_pMul, m144_pZero] at hRe0 hIm0
    apply m144_phasor_ext
    · dsimp only [m144_pMul, D, m144_pAdd, m144_pScale, m144_pRot90]
      have hId : ((G * (vInCurr.re - vOut.re) + wC * (-(vInNext.im - vOut.im))) -
          (YL.re * vOut.re - YL.im * vOut.im)) =
          (G * vInCurr.re + wC * (-vInNext.im)) -
          ((G + YL.re) * vOut.re - (wC + YL.im) * vOut.im) := by
        rw [mul_sub G vInCurr.re vOut.re, neg_sub vInNext.im vOut.im, mul_sub wC vOut.im vInNext.im]
        rw [add_mul G YL.re vOut.re, add_mul wC YL.im vOut.im, mul_neg]
        let a := G * vInCurr.re
        let b := G * vOut.re
        let c := wC * vOut.im
        let d := wC * vInNext.im
        let e := YL.re * vOut.re
        let f := YL.im * vOut.im
        show ((a - b) + (c - d)) - (e - f) = (a + (-d)) - ((b + e) - (c + f))
        rw [sub_add_sub_comm a b c d, sub_eq_add_neg ((a + c) - (b + d)) (e - f), neg_sub e f]
        rw [sub_eq_add_neg (a + c) (b + d), neg_add, sub_eq_add_neg f e]
        rw [add_add_add_comm (a + c) ((-b) + (-d)) f (-e)]
        rw [add_assoc a c f]
        rw [sub_eq_add_neg (a + (-d)) ((b + e) - (c + f)), neg_sub (b + e) (c + f)]
        rw [sub_eq_add_neg (c + f) (b + e), neg_add]
        rw [add_add_add_comm a (-d) (c + f) ((-b) + (-e))]
        rw [add_comm (-d) ((-b) + (-e)), add_assoc (-b) (-e) (-d)]
        rw [add_comm (-e) (-d), ← add_assoc (-b) (-d) (-e)]
      rw [hId] at hRe0
      exact (sub_eq_zero_iff.mp hRe0).symm
    · dsimp only [m144_pMul, D, m144_pAdd, m144_pScale, m144_pRot90]
      have hId : ((G * (vInCurr.im - vOut.im) + wC * (vInNext.re - vOut.re)) -
          (YL.re * vOut.im + YL.im * vOut.re)) =
          (G * vInCurr.im + wC * vInNext.re) -
          ((G + YL.re) * vOut.im + (wC + YL.im) * vOut.re) := by
        rw [mul_sub G vInCurr.im vOut.im, mul_sub wC vInNext.re vOut.re]
        rw [add_mul G YL.re vOut.im, add_mul wC YL.im vOut.re]
        let a := G * vInCurr.im
        let b := G * vOut.im
        let c := wC * vInNext.re
        let d := wC * vOut.re
        let e := YL.re * vOut.im
        let f := YL.im * vOut.re
        show ((a - b) + (c - d)) - (e + f) = (a + c) - ((b + e) + (d + f))
        rw [sub_add_sub_comm a b c d, sub_eq_add_neg ((a + c) - (b + d)) (e + f)]
        rw [sub_eq_add_neg (a + c) (b + d), add_assoc (a + c) (-(b + d)) (-(e + f))]
        rw [← neg_add (b + d) (e + f), add_add_add_comm b d e f, ← sub_eq_add_neg]
      rw [hId] at hIm0
      exact (sub_eq_zero_iff.mp hIm0).symm
  calc
    vOut = m144_pMul (m144_pInv D) (m144_pMul D vOut) := (m144_pMul_pInv_left hD vOut).symm
    _ = m144_pMul (m144_pInv D)
          (m144_pAdd (m144_pScale G vInCurr) (m144_pScale wC (m144_pRot90 vInNext))) := by
        rw [hLin]

-- ============================================================================
-- THEOREM 7: UNBUFFERED LOADED DRIVING-ADMITTANCE CHIRALITY INVARIANCE
-- ============================================================================
theorem m144_unbuffered_loaded_stage_driving_admittance_chirality_invariance
    {F : Type u} [OrderedField F]
    {G wC : F} {YL : m144_Phasor2D F}
    {Vin_pos Vout_pos Vin_neg Vout_neg : m144_Polyphase4 F}
    (X : m144_Phasor2D F)
    (hD : m144_normSq { re := G + YL.re, im := wC + YL.im } ≠ 0)
    (hGwC : G + wC ≠ 0)
    (hPosIn : m144_isPosSeq Vin_pos X)
    (hPosKCL : m144_gingellLoadedKCL G wC YL Vin_pos Vout_pos)
    (hNegIn : m144_isNegSeq Vin_neg X)
    (hNegKCL : m144_gingellLoadedKCL G wC YL Vin_neg Vout_neg) :
    Vout_pos.v0 =
      m144_pMul (m144_pScale (G + wC) (m144_pInv { re := G + YL.re, im := wC + YL.im })) X ∧
    Vout_neg.v0 =
      m144_pMul (m144_pScale (G - wC) (m144_pInv { re := G + YL.re, im := wC + YL.im })) X ∧
    (m144_sourceCurrents G wC Vin_pos Vout_pos).v0 =
      m144_pMul (m144_loadedDrivingAdmittance G wC YL) X ∧
    (m144_sourceCurrents G wC Vin_neg Vout_neg).v0 =
      m144_pMul (m144_loadedDrivingAdmittance G wC YL) X ∧
    (m144_sourceCurrents G wC Vin_pos Vout_pos).v0 =
      (m144_sourceCurrents G wC Vin_neg Vout_neg).v0 ∧
    (m144_normSq X ≠ 0 →
      m144_normSq Vout_neg.v0 / m144_normSq Vout_pos.v0 = sq ((G - wC) / (G + wC))) := by
  let D : m144_Phasor2D F := { re := G + YL.re, im := wC + YL.im }
  let Dinv := m144_pInv D

  have hPosDrive : ∀ (Y : m144_Phasor2D F),
      m144_pAdd (m144_pScale G Y) (m144_pScale wC (m144_pRot90 (m144_pNeg (m144_pRot90 Y)))) =
      m144_pScale (G + wC) Y := by
    intro Y
    rw [m144_pRot90_neg, m144_pRot90_rot90, m144_pNeg_neg]
    apply m144_phasor_ext
    · dsimp only [m144_pAdd, m144_pScale]
      exact (add_mul G wC Y.re).symm
    · dsimp only [m144_pAdd, m144_pScale]
      exact (add_mul G wC Y.im).symm

  have hNegDrive : ∀ (Y : m144_Phasor2D F),
      m144_pAdd (m144_pScale G Y) (m144_pScale wC (m144_pRot90 (m144_pRot90 Y))) =
      m144_pScale (G - wC) Y := by
    intro Y
    rw [m144_pRot90_rot90]
    apply m144_phasor_ext
    · dsimp only [m144_pAdd, m144_pScale, m144_pNeg]
      rw [mul_neg, ← sub_eq_add_neg, ← sub_mul]
    · dsimp only [m144_pAdd, m144_pScale, m144_pNeg]
      rw [mul_neg, ← sub_eq_add_neg, ← sub_mul]

  have hvPos0 : Vout_pos.v0 = m144_pMul (m144_pScale (G + wC) Dinv) X := by
    have h0 := m144_loaded_node_solve hD hPosKCL.1
    rw [hPosIn] at h0
    dsimp only [m144_mkPosSeq] at h0
    rw [h0, hPosDrive X, m144_pMul_scale_right]

  have hvPos270 : Vout_pos.v270 = m144_pRot90 Vout_pos.v0 := by
    have h3 := m144_loaded_node_solve hD hPosKCL.2.2.2
    rw [hPosIn] at h3
    dsimp only [m144_mkPosSeq] at h3
    have hNext : X = m144_pNeg (m144_pRot90 (m144_pRot90 X)) := by
      rw [m144_pRot90_rot90, m144_pNeg_neg]
    have hRhs : m144_pAdd (m144_pScale G (m144_pRot90 X)) (m144_pScale wC (m144_pRot90 X)) =
        m144_pAdd (m144_pScale G (m144_pRot90 X))
                  (m144_pScale wC (m144_pRot90 (m144_pNeg (m144_pRot90 (m144_pRot90 X))))) := by
      rw [← hNext]
    rw [h3, hRhs, hPosDrive (m144_pRot90 X), m144_pMul_scale_right, m144_pMul_rot90_right, ← hvPos0]

  have hvNeg0 : Vout_neg.v0 = m144_pMul (m144_pScale (G - wC) Dinv) X := by
    have h0 := m144_loaded_node_solve hD hNegKCL.1
    rw [hNegIn] at h0
    dsimp only [m144_mkNegSeq] at h0
    rw [h0, hNegDrive X, m144_pMul_scale_right]

  have hvNeg270 : Vout_neg.v270 = m144_pNeg (m144_pRot90 Vout_neg.v0) := by
    have h3 := m144_loaded_node_solve hD hNegKCL.2.2.2
    rw [hNegIn] at h3
    dsimp only [m144_mkNegSeq] at h3
    have hNext : X = m144_pRot90 (m144_pNeg (m144_pRot90 X)) := by
      rw [m144_pRot90_neg, m144_pRot90_rot90, m144_pNeg_neg]
    have hRhs : m144_pAdd (m144_pScale G (m144_pNeg (m144_pRot90 X))) (m144_pScale wC (m144_pRot90 X)) =
        m144_pAdd (m144_pScale G (m144_pNeg (m144_pRot90 X)))
                  (m144_pScale wC (m144_pRot90 (m144_pRot90 (m144_pNeg (m144_pRot90 X))))) := by
      rw [← hNext]
    rw [h3, hRhs, hNegDrive (m144_pNeg (m144_pRot90 X)), m144_pMul_scale_right]
    rw [m144_pMul_neg_right, m144_pMul_rot90_right, ← hvNeg0]

  have hMulSubLeft : ∀ (a b y : m144_Phasor2D F),
      m144_pMul (m144_pSub a b) y = m144_pSub (m144_pMul a y) (m144_pMul b y) := by
    intro a b y
    apply m144_phasor_ext
    · dsimp only [m144_pMul, m144_pSub]
      rw [sub_mul, sub_mul]
      let p1 := a.re * y.re
      let p2 := b.re * y.re
      let q1 := a.im * y.im
      let q2 := b.im * y.im
      show (p1 - p2) - (q1 - q2) = (p1 - q1) - (p2 - q2)
      rw [sub_eq_add_neg (p1 - p2) (q1 - q2), neg_sub q1 q2]
      rw [sub_eq_add_neg p1 p2, sub_eq_add_neg q2 q1]
      rw [add_add_add_comm p1 (-p2) q2 (-q1)]
      rw [sub_eq_add_neg (p1 - q1) (p2 - q2), neg_sub p2 q2]
      rw [sub_eq_add_neg p1 q1, sub_eq_add_neg q2 p2]
      rw [add_add_add_comm p1 (-q1) q2 (-p2), add_comm (-p2) (-q1)]
    · dsimp only [m144_pMul, m144_pSub]
      rw [sub_mul, sub_mul, sub_add_sub_comm]

  have hGwCMul : ∀ (Y : m144_Phasor2D F),
      m144_pAdd (m144_pScale G Y) (m144_pScale wC (m144_pRot90 Y)) =
      m144_pMul { re := G, im := wC } Y := by
    intro Y
    apply m144_phasor_ext
    · dsimp only [m144_pAdd, m144_pScale, m144_pRot90, m144_pMul]
      rw [mul_neg, ← sub_eq_add_neg]
    · exact rfl

  have hScaleScale : ∀ (c1 c2 : F) (Y : m144_Phasor2D F),
      m144_pScale c1 (m144_pScale c2 Y) = m144_pScale (c1 * c2) Y := by
    intro c1 c2 Y
    apply m144_phasor_ext
    · dsimp only [m144_pScale]
      exact (mul_assoc c1 c2 Y.re).symm
    · dsimp only [m144_pScale]
      exact (mul_assoc c1 c2 Y.im).symm

  have hIsrcPos : (m144_sourceCurrents G wC Vin_pos Vout_pos).v0 =
      m144_pMul (m144_loadedDrivingAdmittance G wC YL) X := by
    dsimp only [m144_sourceCurrents, m144_loadedDrivingAdmittance]
    rw [hPosIn]
    dsimp only [m144_mkPosSeq]
    rw [hvPos270]
    have hSplit : m144_pAdd (m144_pScale G (m144_pSub X Vout_pos.v0))
        (m144_pScale wC (m144_pRot90 (m144_pSub X (m144_pRot90 Vout_pos.v0)))) =
        m144_pSub (m144_pAdd (m144_pScale G X) (m144_pScale wC (m144_pRot90 X)))
                  (m144_pScale (G - wC) Vout_pos.v0) := by
      apply m144_phasor_ext
      · dsimp only [m144_pAdd, m144_pScale, m144_pSub, m144_pRot90]
        rw [mul_sub G X.re Vout_pos.v0.re, neg_sub X.im Vout_pos.v0.re]
        rw [mul_sub wC Vout_pos.v0.re X.im, sub_mul G wC Vout_pos.v0.re, mul_neg]
        let a := G * X.re
        let b := G * Vout_pos.v0.re
        let c := wC * Vout_pos.v0.re
        let d := wC * X.im
        show (a - b) + (c - d) = (a + (-d)) - (b - c)
        rw [sub_add_sub_comm a b c d, sub_eq_add_neg (a + (-d)) (b - c), neg_sub b c]
        rw [sub_eq_add_neg c b, add_add_add_comm a (-d) c (-b)]
        rw [add_comm (-d) (-b), ← neg_add b d, ← sub_eq_add_neg (a + c) (b + d)]
      · dsimp only [m144_pAdd, m144_pScale, m144_pSub, m144_pRot90]
        rw [mul_sub G X.im Vout_pos.v0.im, sub_eq_add_neg X.re (-Vout_pos.v0.im), neg_neg]
        rw [mul_add wC X.re Vout_pos.v0.im, sub_mul G wC Vout_pos.v0.im]
        let a := G * X.im
        let b := G * Vout_pos.v0.im
        let c := wC * X.re
        let d := wC * Vout_pos.v0.im
        show (a - b) + (c + d) = (a + c) - (b - d)
        rw [sub_eq_add_neg a b, add_add_add_comm a (-b) c d]
        rw [sub_eq_add_neg (a + c) (b - d), neg_sub b d, sub_eq_add_neg d b, add_comm (-b) d]
    rw [hSplit, hGwCMul X, hvPos0, ← m144_pMul_scale_left, hScaleScale]
    rw [m144_diff_sq_factor G wC, ← hMulSubLeft]

  have hIsrcNeg : (m144_sourceCurrents G wC Vin_neg Vout_neg).v0 =
      m144_pMul (m144_loadedDrivingAdmittance G wC YL) X := by
    dsimp only [m144_sourceCurrents, m144_loadedDrivingAdmittance]
    rw [hNegIn]
    dsimp only [m144_mkNegSeq]
    rw [hvNeg270]
    have hSplit : m144_pAdd (m144_pScale G (m144_pSub X Vout_neg.v0))
        (m144_pScale wC (m144_pRot90 (m144_pSub X (m144_pNeg (m144_pRot90 Vout_neg.v0))))) =
        m144_pSub (m144_pAdd (m144_pScale G X) (m144_pScale wC (m144_pRot90 X)))
                  (m144_pScale (G + wC) Vout_neg.v0) := by
      apply m144_phasor_ext
      · dsimp only [m144_pAdd, m144_pScale, m144_pSub, m144_pRot90, m144_pNeg]
        rw [mul_sub G X.re Vout_neg.v0.re, sub_eq_add_neg X.im (-Vout_neg.v0.re), neg_neg]
        rw [neg_add, mul_add wC (-X.im) (-Vout_neg.v0.re), mul_neg, mul_neg]
        rw [add_mul G wC Vout_neg.v0.re, sub_eq_add_neg (G * X.re) (G * Vout_neg.v0.re)]
        rw [add_add_add_comm (G * X.re) (-(G * Vout_neg.v0.re)) (-(wC * X.im)) (-(wC * Vout_neg.v0.re))]
        rw [← neg_add (G * Vout_neg.v0.re) (wC * Vout_neg.v0.re), ← sub_eq_add_neg]
      · dsimp only [m144_pAdd, m144_pScale, m144_pSub, m144_pRot90, m144_pNeg]
        rw [mul_sub G X.im Vout_neg.v0.im, neg_neg, mul_sub wC X.re Vout_neg.v0.im]
        rw [add_mul G wC Vout_neg.v0.im, sub_add_sub_comm]
    rw [hSplit, hGwCMul X, hvNeg0, ← m144_pMul_scale_left, hScaleScale]
    rw [mul_comm (G + wC) (G - wC), m144_diff_sq_factor G wC, ← hMulSubLeft]

  have hRatio : m144_normSq X ≠ 0 →
      m144_normSq Vout_neg.v0 / m144_normSq Vout_pos.v0 = sq ((G - wC) / (G + wC)) := by
    intro hXne
    have hDinvNe : m144_normSq Dinv ≠ 0 := by
      intro h0
      have hOneNorm : m144_normSq (m144_pMul Dinv D) = 0 := by
        rw [m144_brahmagupta_normSq_mul, h0, zero_mul]
      have hInv : m144_pMul Dinv D = m144_pOne := by
        have h := m144_pMul_pInv_left hD m144_pOne
        have hMulOne : ∀ (a : m144_Phasor2D F), m144_pMul a m144_pOne = a := by
          intro a
          apply m144_phasor_ext
          · dsimp only [m144_pMul, m144_pOne]
            rw [mul_one, mul_zero, sub_zero]
          · dsimp only [m144_pMul, m144_pOne]
            rw [mul_zero, mul_one, zero_add]
        rw [hMulOne D] at h
        exact h
      rw [hInv] at hOneNorm
      dsimp only [m144_normSq, m144_pOne, sq] at hOneNorm
      rw [mul_one, mul_zero, add_zero] at hOneNorm
      exact ne_of_gt OrderedField.zero_lt_one hOneNorm
    have hCommonNe : m144_normSq Dinv * m144_normSq X ≠ 0 := mul_ne_zero hDinvNe hXne
    have hSqGwCNe : sq (G + wC) ≠ 0 := mul_ne_zero hGwC hGwC
    rw [hvNeg0, hvPos0]
    rw [m144_brahmagupta_normSq_mul, m144_brahmagupta_normSq_mul]
    rw [m144_normSq_scale, m144_normSq_scale]
    rw [mul_assoc (sq (G - wC)) (m144_normSq Dinv) (m144_normSq X)]
    rw [mul_assoc (sq (G + wC)) (m144_normSq Dinv) (m144_normSq X)]
    let K := m144_normSq Dinv * m144_normSq X
    show (sq (G - wC) * K) / (sq (G + wC) * K) = sq ((G - wC) / (G + wC))
    rw [m144_sq_div (G - wC) hGwC]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (mul_ne_zero hSqGwCNe hCommonNe)).mpr
    calc
      (sq (G + wC) * K) * (sq (G - wC) / sq (G + wC))
        = (sq (G + wC) * (sq (G - wC) / sq (G + wC))) * K := by
            rw [mul_assoc (sq (G + wC)) K _, mul_comm K _, ← mul_assoc]
      _ = sq (G - wC) * K := by rw [mul_div_cancel_left _ hSqGwCNe]

  exact ⟨hvPos0, hvNeg0, hIsrcPos, hIsrcNeg, hIsrcPos.trans hIsrcNeg.symm, hRatio⟩

-- ============================================================================
-- THEOREM 8: MULTI-STAGE CASCADE PRODUCT FACTORIZATION
-- ============================================================================
theorem m144_multi_stage_cascade_product_factorization
    {F : Type u} [OrderedField F]
    (M : Nat) {w : F} (wp : Fin M → F)
    (hw : (0 : F) < w)
    (hwp : ∀ m : Fin M, (0 : F) < wp m) :
    (0 : F) < m144_normSq (m144_cascadeHpos M w wp) ∧
    m144_normSq (m144_cascadeHpos M w wp) =
      m144_finProd M (fun m => sq (1 + w / wp m) / (1 + sq (w / wp m))) ∧
    m144_normSq (m144_cascadeHneg M w wp) =
      m144_finProd M (fun m => sq (1 - w / wp m) / (1 + sq (w / wp m))) ∧
    m144_normSq (m144_cascadeHneg M w wp) / m144_normSq (m144_cascadeHpos M w wp) =
      m144_finProd M (fun m => sq ((w - wp m) / (w + wp m))) := by
  induction M with
  | zero =>
    have hOneNorm : m144_normSq (m144_pOne : m144_Phasor2D F) = 1 := by
      dsimp only [m144_normSq, m144_pOne, sq]
      rw [mul_one, mul_zero, add_zero]
    dsimp only [m144_cascadeHpos, m144_cascadeHneg, m144_finProd]
    rw [hOneNorm]
    have h1div1 : (1 : F) / 1 = 1 := by
      apply Eq.symm
      apply (eq_div_iff_mul_eq (ne_of_gt OrderedField.zero_lt_one)).mpr
      exact one_mul 1
    exact ⟨OrderedField.zero_lt_one, rfl, rfl, h1div1⟩
  | succ k ih =>
    let wpHead : Fin k → F := fun i => wp (castSuccFin i)
    have hHead := ih wpHead (fun i => hwp (castSuccFin i))
    let wm := wp (lastFin k)
    have hwm : (0 : F) < wm := hwp (lastFin k)
    have hwmNe : wm ≠ 0 := ne_of_gt hwm
    let um := w / wm
    have humPos : (0 : F) < um := div_pos hw hwm
    have h1pumPos : (0 : F) < 1 + um := add_pos OrderedField.zero_lt_one humPos
    have hStagePosPos : (0 : F) < m144_normSq (m144_Hpos um) := by
      rw [m144_normSq_Hpos]
      exact div_pos (sq_pos_of_ne_zero (ne_of_gt h1pumPos)) (m144_one_plus_sq_pos um)
    dsimp only [m144_cascadeHpos, m144_cascadeHneg, m144_finProd]
    have hPosNorm : m144_normSq (m144_pMul (m144_cascadeHpos k w wpHead) (m144_Hpos um)) =
        m144_finProd k (fun i => sq (1 + w / wpHead i) / (1 + sq (w / wpHead i))) *
        (sq (1 + um) / (1 + sq um)) := by
      rw [m144_brahmagupta_normSq_mul, hHead.2.1, m144_normSq_Hpos]
    have hNegNorm : m144_normSq (m144_pMul (m144_cascadeHneg k w wpHead) (m144_Hneg um)) =
        m144_finProd k (fun i => sq (1 - w / wpHead i) / (1 + sq (w / wpHead i))) *
        (sq (1 - um) / (1 + sq um)) := by
      rw [m144_brahmagupta_normSq_mul, hHead.2.2.1, m144_normSq_Hneg]
    have hPosCascPos : (0 : F) < m144_normSq (m144_pMul (m144_cascadeHpos k w wpHead) (m144_Hpos um)) := by
      rw [m144_brahmagupta_normSq_mul]
      exact OrderedField.mul_pos hHead.1 hStagePosPos
    have hStageRatio : m144_normSq (m144_Hneg um) / m144_normSq (m144_Hpos um) =
        sq ((w - wm) / (w + wm)) := by
      have hIrr := ((m144_single_stage_image_rejection_ratio_identity um).1 (ne_of_gt h1pumPos)).1
      dsimp only [m144_irrInv] at hIrr
      rw [hIrr]
      have hwwmPos : (0 : F) < w + wm := add_pos hw hwm
      have hwwmNe : w + wm ≠ 0 := ne_of_gt hwwmPos
      have hFracConvert : (1 - um) / (1 + um) = -((w - wm) / (w + wm)) := by
        dsimp only [um]
        apply Eq.symm
        apply (eq_div_iff_mul_eq (ne_of_gt h1pumPos)).mpr
        apply eq_of_mul_right_cancel hwmNe
        have hL : ((1 + w / wm) * (-((w - wm) / (w + wm)))) * wm = wm - w := by
          calc
            ((1 + w / wm) * (-((w - wm) / (w + wm)))) * wm
              = ((1 + w / wm) * wm) * (-((w - wm) / (w + wm))) := by
                  rw [mul_assoc (1 + w / wm) _ wm, mul_comm _ wm, ← mul_assoc]
            _ = (wm + w) * (-((w - wm) / (w + wm))) := by
                  rw [add_mul, one_mul, div_mul_cancel w hwmNe]
            _ = -((w + wm) * ((w - wm) / (w + wm))) := by
                  rw [add_comm wm w, mul_neg]
            _ = -(w - wm) := by rw [mul_div_cancel_left (w - wm) hwwmNe]
            _ = wm - w := neg_sub w wm
        have hR : (1 - w / wm) * wm = wm - w := by
          rw [sub_mul, one_mul, div_mul_cancel w hwmNe]
        exact hL.trans hR.symm
      rw [hFracConvert, m144_sq_neg]
    have hCascRatio :
        m144_normSq (m144_pMul (m144_cascadeHneg k w wpHead) (m144_Hneg um)) /
        m144_normSq (m144_pMul (m144_cascadeHpos k w wpHead) (m144_Hpos um)) =
        m144_finProd k (fun i => sq ((w - wpHead i) / (w + wpHead i))) *
        sq ((w - wm) / (w + wm)) := by
      rw [m144_brahmagupta_normSq_mul, m144_brahmagupta_normSq_mul]
      rw [← m144_div_mul_div _ _ (ne_of_gt hHead.1) (ne_of_gt hStagePosPos)]
      rw [hHead.2.2.2, hStageRatio]
    exact ⟨hPosCascPos, hPosNorm, hNegNorm, hCascRatio⟩

-- ============================================================================
-- THEOREM 9: 2-STAGE GEOMETRIC-MEAN STAGGER & MINIMAX SINGLE-STAGE DOMINANCE
-- ============================================================================
theorem m144_two_stage_geometric_mean_broadband_dominance
    {F : Type u} [OrderedField F]
    {w1 : F} (hw1 : (0 : F) < w1) :
    m144_twoStageLeak w1 w1 (4 * w1) = 0 ∧
    m144_twoStageLeak (4 * w1) w1 (4 * w1) = 0 ∧
    m144_twoStageLeak (2 * w1) w1 (4 * w1) = 1 / m144_natF 81 ∧
    (∀ w : F, w1 ≤ w → w ≤ 4 * w1 →
      (1 / m144_natF 9) - ((w - w1) * (4 * w1 - w)) / ((w + w1) * (w + 4 * w1)) =
        (m144_natF 10 * sq (w - 2 * w1)) / (m144_natF 9 * ((w + w1) * (w + 4 * w1))) ∧
      (0 : F) ≤ m144_twoStageLeak w w1 (4 * w1) ∧
      m144_twoStageLeak w w1 (4 * w1) ≤ 1 / m144_natF 81) ∧
    (∀ wp : F, (0 : F) < wp →
      (1 / m144_natF 9 ≤ sq ((w1 - wp) / (w1 + wp)) ∨
       1 / m144_natF 9 ≤ sq ((4 * w1 - wp) / (4 * w1 + wp)))) ∧
    ((1 : F) / m144_natF 81 < (1 : F) / m144_natF 9) := by
  have h3Pos : (0 : F) < m144_natF 3 := m144_natF_succ_pos 2
  have h9Pos : (0 : F) < m144_natF 9 := m144_natF_succ_pos 8
  have h10Pos : (0 : F) < m144_natF 10 := m144_natF_succ_pos 9
  have h72Pos : (0 : F) < m144_natF 72 := m144_natF_succ_pos 71
  have h81Pos : (0 : F) < m144_natF 81 := m144_natF_succ_pos 80
  have h3Ne : (m144_natF 3 : F) ≠ 0 := ne_of_gt h3Pos
  have h9Ne : (m144_natF 9 : F) ≠ 0 := ne_of_gt h9Pos
  have h81Ne : (m144_natF 81 : F) ≠ 0 := ne_of_gt h81Pos

  have hNat1 : (m144_natF 1 : F) = 1 := zero_add 1
  have hNat2 : (m144_natF 2 : F) = 2 := by
    show (0 + 1) + 1 = 1 + 1
    rw [zero_add]
  have hNat3 : (m144_natF 3 : F) = 2 + 1 := by
    show ((0 + 1) + 1) + 1 = (1 + 1) + 1
    rw [zero_add]
  have hNat4 : (m144_natF 4 : F) = 4 := by
    have h4eq : m144_natF (2 + 2) = (m144_natF 2 : F) + m144_natF 2 := m144_natF_add 2 2
    rw [hNat2] at h4eq
    exact h4eq
  have hSq3 : sq (m144_natF 3 : F) = m144_natF 9 := by
    dsimp only [sq]
    exact (m144_natF_mul 3 3).symm
  have hSq9 : sq (m144_natF 9 : F) = m144_natF 81 := by
    dsimp only [sq]
    exact (m144_natF_mul 9 9).symm

  have hZ1 : m144_twoStageLeak w1 w1 (4 * w1) = 0 := by
    dsimp only [m144_twoStageLeak]
    rw [sub_self, div_eq_mul_inv 0 _, zero_mul, m144_sq_eq_zero_iff.mpr rfl, zero_mul]

  have hZ2 : m144_twoStageLeak (4 * w1) w1 (4 * w1) = 0 := by
    dsimp only [m144_twoStageLeak]
    rw [sub_self, div_eq_mul_inv 0 _, zero_mul, m144_sq_eq_zero_iff.mpr rfl, mul_zero]

  have hCenter : m144_twoStageLeak (2 * w1) w1 (4 * w1) = 1 / m144_natF 81 := by
    dsimp only [m144_twoStageLeak]
    have hw1Ne : w1 ≠ 0 := ne_of_gt hw1
    have hF1 : (2 * w1 - w1) / (2 * w1 + w1) = 1 / m144_natF 3 := by
      have hSub : 2 * w1 - w1 = 1 * w1 := by
        have hTwo : (2 : F) = 1 + 1 := rfl
        rw [hTwo, add_mul, one_mul, add_sub_cancel]
      have hAdd : 2 * w1 + w1 = m144_natF 3 * w1 := by
        rw [hNat3, add_mul, one_mul]
      rw [hSub, hAdd]
      apply Eq.symm
      apply (eq_div_iff_mul_eq (mul_ne_zero h3Ne hw1Ne)).mpr
      calc
        (m144_natF 3 * w1) * (1 / m144_natF 3)
          = (m144_natF 3 * (1 / m144_natF 3)) * w1 := by
              rw [mul_assoc (m144_natF 3) w1 _, mul_comm w1 _, ← mul_assoc]
        _ = 1 * w1 := by rw [mul_div_cancel_left 1 h3Ne]
    have hF2 : (4 * w1 - 2 * w1) / (2 * w1 + 4 * w1) = 1 / m144_natF 3 := by
      have hSub : 4 * w1 - 2 * w1 = m144_natF 2 * w1 := by
        rw [← hNat4, ← hNat2]
        have h2p2 : (m144_natF 4 : F) = m144_natF 2 + m144_natF 2 := m144_natF_add 2 2
        rw [h2p2, add_mul, add_sub_cancel]
      have hAdd : 2 * w1 + 4 * w1 = (m144_natF 2 * m144_natF 3) * w1 := by
        rw [← hNat2, ← hNat4, ← add_mul, ← m144_natF_add 2 4, ← m144_natF_mul 2 3]
      rw [hSub, hAdd]
      have h6Ne : (m144_natF 2 * m144_natF 3) * w1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (ne_of_gt (m144_natF_succ_pos 1)) h3Ne) hw1Ne
      apply Eq.symm
      apply (eq_div_iff_mul_eq h6Ne).mpr
      calc
        ((m144_natF 2 * m144_natF 3) * w1) * (1 / m144_natF 3)
          = m144_natF 2 * ((m144_natF 3 * (1 / m144_natF 3)) * w1) := by
              rw [mul_assoc (m144_natF 2) (m144_natF 3) w1, mul_assoc (m144_natF 2) _ (1 / m144_natF 3)]
              rw [mul_assoc (m144_natF 3) w1 _, mul_comm w1 _, ← mul_assoc (m144_natF 3) _ w1]
        _ = m144_natF 2 * w1 := by rw [mul_div_cancel_left 1 h3Ne, one_mul]
    rw [m144_sq_div_sub_comm (2 * w1) (4 * w1) (2 * w1 + 4 * w1), hF1, hF2]
    rw [m144_sq_div 1 h3Ne, hSq3, m144_div_mul_div _ _ h9Ne h9Ne]
    have hSq1 : sq (1 : F) = 1 := mul_one 1
    rw [hSq1, mul_one]
    dsimp only [sq] at hSq9
    rw [hSq9]

  have hBand : ∀ w : F, w1 ≤ w → w ≤ 4 * w1 →
      (1 / m144_natF 9) - ((w - w1) * (4 * w1 - w)) / ((w + w1) * (w + 4 * w1)) =
        (m144_natF 10 * sq (w - 2 * w1)) / (m144_natF 9 * ((w + w1) * (w + 4 * w1))) ∧
      (0 : F) ≤ m144_twoStageLeak w w1 (4 * w1) ∧
      m144_twoStageLeak w w1 (4 * w1) ≤ 1 / m144_natF 81 := by
    intro w hwL hwU
    have hwPos : (0 : F) < w := by
      cases (le_iff_lt_or_eq w1 w).mp hwL with
      | inl hlt => exact OrderedField.lt_trans hw1 hlt
      | inr heq =>
        rw [← heq]
        exact hw1
    have h4w1Pos : (0 : F) < 4 * w1 := OrderedField.mul_pos four_pos hw1
    have hD1Pos : (0 : F) < w + w1 := add_pos hwPos hw1
    have hD2Pos : (0 : F) < w + 4 * w1 := add_pos hwPos h4w1Pos
    have hDenPos : (0 : F) < (w + w1) * (w + 4 * w1) := OrderedField.mul_pos hD1Pos hD2Pos
    have hDenNe : (w + w1) * (w + 4 * w1) ≠ 0 := ne_of_gt hDenPos
    have h9DenNe : m144_natF 9 * ((w + w1) * (w + 4 * w1)) ≠ 0 := mul_ne_zero h9Ne hDenNe

    have hPoly : ((w + w1) * (w + 4 * w1)) - m144_natF 9 * ((w - w1) * (4 * w1 - w)) =
        m144_natF 10 * sq (w - 2 * w1) := by
      have h5 : (1 : F) + 4 = m144_natF 5 := by
        rw [← hNat1, ← hNat4, ← m144_natF_add 1 4]
      have hExpand1 : (w + w1) * (w + 4 * w1) = (sq w + m144_natF 5 * (w * w1)) + 4 * sq w1 := by
        dsimp only [sq]
        rw [add_mul, mul_add, mul_add]
        have hw1w : w1 * w = 1 * (w * w1) := by rw [mul_comm w1 w, one_mul]
        have hw4w1 : w * (4 * w1) = 4 * (w * w1) := by
          rw [← mul_assoc w 4 w1, mul_comm w 4, mul_assoc 4 w w1]
        have hw14w1 : w1 * (4 * w1) = 4 * (w1 * w1) := by
          rw [← mul_assoc w1 4 w1, mul_comm w1 4, mul_assoc 4 w1 w1]
        rw [hw1w, hw4w1, hw14w1]
        rw [add_assoc (w * w) (4 * (w * w1)) (1 * (w * w1) + 4 * (w1 * w1))]
        rw [← add_assoc (4 * (w * w1)) (1 * (w * w1)) (4 * (w1 * w1))]
        rw [add_comm (4 * (w * w1)) (1 * (w * w1)), ← add_mul 1 4 (w * w1), h5]
        rw [← add_assoc (w * w) _ (4 * (w1 * w1))]
      have hExpand2 : (w - w1) * (4 * w1 - w) = m144_natF 5 * (w * w1) - (sq w + 4 * sq w1) := by
        dsimp only [sq]
        rw [sub_mul, mul_sub, mul_sub]
        have hw4w1 : w * (4 * w1) = 4 * (w * w1) := by
          rw [← mul_assoc w 4 w1, mul_comm w 4, mul_assoc 4 w w1]
        have hw14w1 : w1 * (4 * w1) = 4 * (w1 * w1) := by
          rw [← mul_assoc w1 4 w1, mul_comm w1 4, mul_assoc 4 w1 w1]
        have hw1w : w1 * w = 1 * (w * w1) := by rw [mul_comm w1 w, one_mul]
        rw [hw4w1, hw14w1, hw1w]
        rw [sub_eq_add_neg (4 * (w * w1) - w * w) _, neg_sub, sub_eq_add_neg (1 * (w * w1)) _]
        rw [sub_eq_add_neg (4 * (w * w1)) (w * w)]
        rw [add_add_add_comm (4 * (w * w1)) (-(w * w)) (1 * (w * w1)) (-(4 * (w1 * w1)))]
        rw [add_comm (4 * (w * w1)) (1 * (w * w1)), ← add_mul 1 4 (w * w1), h5]
        rw [← neg_add (w * w) (4 * (w1 * w1)), ← sub_eq_add_neg]
      have hExpand3 : m144_natF 10 * sq (w - 2 * w1) =
          (m144_natF 10 * (sq w + 4 * sq w1)) - m144_natF 40 * (w * w1) := by
        have hSqSub2 : sq (w - 2 * w1) = (sq w + 4 * sq w1) - 4 * (w * w1) := by
          dsimp only [sq]
          rw [sub_mul, mul_sub, mul_sub]
          have hw2 : w * (2 * w1) = 2 * (w * w1) := by
            rw [← mul_assoc w 2 w1, mul_comm w 2, mul_assoc 2 w w1]
          have h2w : (2 * w1) * w = 2 * (w * w1) := by
            rw [mul_assoc 2 w1 w, mul_comm w1 w]
          have h22 : (2 * w1) * (2 * w1) = 4 * (w1 * w1) := by
            rw [mul_mul_mul_comm 2 w1 2 w1]
            have h2x2 : (2 : F) * 2 = 4 := by
              show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
              rw [mul_add, mul_one]
            rw [h2x2]
          rw [hw2, h2w, h22]
          rw [sub_eq_add_neg (w * w - 2 * (w * w1)) _, neg_sub, sub_eq_add_neg (w * w) _, sub_eq_add_neg (4 * (w1 * w1)) _]
          rw [add_add_add_comm (w * w) (-(2 * (w * w1))) (4 * (w1 * w1)) (-(2 * (w * w1)))]
          rw [← neg_add (2 * (w * w1)) (2 * (w * w1)), ← add_mul 2 2 (w * w1)]
          have h2p2 : (2 : F) + 2 = 4 := rfl
          rw [h2p2, ← sub_eq_add_neg]
        rw [hSqSub2, mul_sub, ← mul_assoc (m144_natF 10) 4 (w * w1), ← hNat4, ← m144_natF_mul 10 4]
      rw [hExpand1, hExpand2, hExpand3]
      rw [mul_sub (m144_natF 9), ← mul_assoc (m144_natF 9) (m144_natF 5) (w * w1), ← m144_natF_mul 9 5]
      let S := sq w + 4 * sq w1
      let P := w * w1
      have hRearr1 : (sq w + m144_natF 5 * P) + 4 * sq w1 = S + m144_natF 5 * P := by
        dsimp only [S]
        rw [add_assoc (sq w) (m144_natF 5 * P) (4 * sq w1), add_comm (m144_natF 5 * P) (4 * sq w1)]
        rw [← add_assoc (sq w) (4 * sq w1) (m144_natF 5 * P)]
      rw [hRearr1]
      have h1p9 : (1 : F) + m144_natF 9 = m144_natF 10 := by
        rw [← hNat1, ← m144_natF_add 1 9]
      have h45m5 : (m144_natF 45 : F) - m144_natF 5 = m144_natF 40 := by
        have h40p5 : (m144_natF 45 : F) = m144_natF 40 + m144_natF 5 := m144_natF_add 40 5
        rw [h40p5, add_sub_cancel]
      rw [sub_eq_add_neg (S + m144_natF 5 * P) _, neg_sub, sub_eq_add_neg (m144_natF 9 * S) _]
      rw [add_add_add_comm S (m144_natF 5 * P) (m144_natF 9 * S) (-(m144_natF 45 * P))]
      have hS10 : S + m144_natF 9 * S = m144_natF 10 * S := by
        calc
          S + m144_natF 9 * S = 1 * S + m144_natF 9 * S := by rw [one_mul]
          _ = (1 + m144_natF 9) * S := (add_mul 1 (m144_natF 9) S).symm
          _ = m144_natF 10 * S := by rw [h1p9]
      have hP40 : m144_natF 5 * P + (-(m144_natF 45 * P)) = -(m144_natF 40 * P) := by
        calc
          m144_natF 5 * P + -(m144_natF 45 * P)
            = -(m144_natF 45 * P - m144_natF 5 * P) := by
                rw [neg_sub, sub_eq_add_neg]
          _ = -((m144_natF 45 - m144_natF 5) * P) := by rw [sub_mul]
          _ = -(m144_natF 40 * P) := by rw [h45m5]
      rw [hS10, hP40, ← sub_eq_add_neg]

    have hIdent :
        (1 / m144_natF 9) - ((w - w1) * (4 * w1 - w)) / ((w + w1) * (w + 4 * w1)) =
        (m144_natF 10 * sq (w - 2 * w1)) / (m144_natF 9 * ((w + w1) * (w + 4 * w1))) := by
      apply (eq_div_iff_mul_eq h9DenNe).mpr
      rw [mul_sub]
      have hL1 : (m144_natF 9 * ((w + w1) * (w + 4 * w1))) * (1 / m144_natF 9) =
          (w + w1) * (w + 4 * w1) := by
        calc
          (m144_natF 9 * ((w + w1) * (w + 4 * w1))) * (1 / m144_natF 9)
            = (m144_natF 9 * (1 / m144_natF 9)) * ((w + w1) * (w + 4 * w1)) := by
                rw [mul_assoc (m144_natF 9) _ (1 / m144_natF 9), mul_comm _ (1 / m144_natF 9), ← mul_assoc]
          _ = (w + w1) * (w + 4 * w1) := by rw [mul_div_cancel_left 1 h9Ne, one_mul]
      have hL2 : (m144_natF 9 * ((w + w1) * (w + 4 * w1))) *
          (((w - w1) * (4 * w1 - w)) / ((w + w1) * (w + 4 * w1))) =
          m144_natF 9 * ((w - w1) * (4 * w1 - w)) := by
        rw [mul_assoc (m144_natF 9) ((w + w1) * (w + 4 * w1)) _, mul_div_cancel_left _ hDenNe]
      rw [hL1, hL2, hPoly]

    have hLeakNonneg : (0 : F) ≤ m144_twoStageLeak w w1 (4 * w1) :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)

    have hLeakLe : m144_twoStageLeak w w1 (4 * w1) ≤ 1 / m144_natF 81 := by
      let g := ((w - w1) * (4 * w1 - w)) / ((w + w1) * (w + 4 * w1))
      have hgNonneg : (0 : F) ≤ g := by
        dsimp only [g]
        rw [div_eq_mul_inv]
        exact mul_nonneg
          (mul_nonneg (hyst_sub_nonneg_iff.mpr hwL) (hyst_sub_nonneg_iff.mpr hwU))
          (le_of_lt (inv_pos hDenPos))
      have hgLe9 : g ≤ 1 / m144_natF 9 := by
        apply hyst_sub_nonneg_iff.mp
        dsimp only [g]
        rw [hIdent, div_eq_mul_inv]
        exact mul_nonneg
          (mul_nonneg (le_of_lt h10Pos) (sq_nonneg (w - 2 * w1)))
          (le_of_lt (inv_pos (OrderedField.mul_pos h9Pos hDenPos)))
      have hLeakEqSqG : m144_twoStageLeak w w1 (4 * w1) = sq g := by
        dsimp only [m144_twoStageLeak, g]
        rw [m144_sq_div_sub_comm w (4 * w1) (w + 4 * w1)]
        rw [← m144_sq_mul, m144_div_mul_div (w - w1) (4 * w1 - w) (ne_of_gt hD1Pos) (ne_of_gt hD2Pos)]
      have hSq19 : sq (1 / (m144_natF 9 : F)) = 1 / m144_natF 81 := by
        rw [m144_sq_div 1 h9Ne, hSq9]
        have hSq1 : sq (1 : F) = 1 := mul_one 1
        rw [hSq1]
      rw [hLeakEqSqG, ← hSq19]
      exact m144_sq_le_sq_of_nonneg hgNonneg hgLe9

    exact ⟨hIdent, hLeakNonneg, hLeakLe⟩

  have hMinimax : ∀ wp : F, (0 : F) < wp →
      (1 / m144_natF 9 ≤ sq ((w1 - wp) / (w1 + wp)) ∨
       1 / m144_natF 9 ≤ sq ((4 * w1 - wp) / (4 * w1 + wp))) := by
    intro wp hwpPos
    have hSq13 : sq (1 / (m144_natF 3 : F)) = 1 / m144_natF 9 := by
      rw [m144_sq_div 1 h3Ne, hSq3]
      have hSq1 : sq (1 : F) = 1 := mul_one 1
      rw [hSq1]
    have h13Nonneg : (0 : F) ≤ 1 / m144_natF 3 :=
      le_of_lt (div_pos OrderedField.zero_lt_one h3Pos)
    cases OrderedField.lt_trichotomy wp (2 * w1) with
    | inl hlt =>
      apply Or.inr
      rw [← hSq13]
      apply m144_sq_le_sq_of_nonneg h13Nonneg
      apply hyst_sub_nonneg_iff.mp
      have hDenU : (0 : F) < 4 * w1 + wp := add_pos (OrderedField.mul_pos four_pos hw1) hwpPos
      have hGapU : (4 * w1 - wp) / (4 * w1 + wp) - 1 / m144_natF 3 =
          (4 * (2 * w1 - wp)) / (m144_natF 3 * (4 * w1 + wp)) := by
        apply (eq_div_iff_mul_eq (mul_ne_zero h3Ne (ne_of_gt hDenU))).mpr
        rw [mul_sub]
        have hA : (m144_natF 3 * (4 * w1 + wp)) * ((4 * w1 - wp) / (4 * w1 + wp)) =
            m144_natF 3 * (4 * w1 - wp) := by
          rw [mul_assoc (m144_natF 3) (4 * w1 + wp) _, mul_div_cancel_left _ (ne_of_gt hDenU)]
        have hB : (m144_natF 3 * (4 * w1 + wp)) * (1 / m144_natF 3) = 4 * w1 + wp := by
          calc
            (m144_natF 3 * (4 * w1 + wp)) * (1 / m144_natF 3)
              = (m144_natF 3 * (1 / m144_natF 3)) * (4 * w1 + wp) := by
                  rw [mul_assoc (m144_natF 3) _ (1 / m144_natF 3), mul_comm _ (1 / m144_natF 3), ← mul_assoc]
            _ = 4 * w1 + wp := by rw [mul_div_cancel_left 1 h3Ne, one_mul]
        rw [hA, hB]
        rw [mul_sub (m144_natF 3) (4 * w1) wp, ← mul_assoc (m144_natF 3) 4 w1]
        rw [← hNat4, ← m144_natF_mul 3 4]
        have h12m4 : (m144_natF 12 : F) - m144_natF 4 = m144_natF 8 := by
          have h8p4 : (m144_natF 12 : F) = m144_natF 8 + m144_natF 4 := m144_natF_add 8 4
          rw [h8p4, add_sub_cancel]
        have h3p1 : (m144_natF 3 : F) + 1 = m144_natF 4 := rfl
        rw [sub_eq_add_neg (m144_natF 12 * w1 - m144_natF 3 * wp) (m144_natF 4 * w1 + wp), neg_add]
        rw [sub_eq_add_neg (m144_natF 12 * w1) (m144_natF 3 * wp)]
        rw [add_add_add_comm (m144_natF 12 * w1) (-(m144_natF 3 * wp)) (-(m144_natF 4 * w1)) (-wp)]
        rw [← sub_eq_add_neg (m144_natF 12 * w1) (m144_natF 4 * w1), ← sub_mul, h12m4]
        have hNeg4wp : -(m144_natF 3 * wp) + (-wp) = -(m144_natF 4 * wp) := by
          have hWp1 : m144_natF 3 * wp + wp = m144_natF 4 * wp := by
            calc
              m144_natF 3 * wp + wp = m144_natF 3 * wp + 1 * wp := by rw [one_mul]
              _ = (m144_natF 3 + 1) * wp := (add_mul (m144_natF 3) 1 wp).symm
              _ = m144_natF 4 * wp := by rw [h3p1]
          rw [← neg_add, hWp1]
        rw [hNeg4wp, ← sub_eq_add_neg]
        rw [hNat4, mul_sub 4 (2 * w1) wp, ← mul_assoc 4 2 w1]
        rw [← hNat4, ← hNat2, ← m144_natF_mul 4 2]
      rw [hGapU, div_eq_mul_inv]
      exact mul_nonneg
        (mul_nonneg (le_of_lt four_pos) (le_of_lt (sub_pos_of_lt hlt)))
        (le_of_lt (inv_pos (OrderedField.mul_pos h3Pos hDenU)))
    | inr hrest =>
      apply Or.inl
      rw [m144_sq_div_sub_comm w1 wp (w1 + wp), ← hSq13]
      apply m144_sq_le_sq_of_nonneg h13Nonneg
      apply hyst_sub_nonneg_iff.mp
      have h2le : 2 * w1 ≤ wp := by
        cases hrest with
        | inl heq =>
          rw [← heq]
          exact le_refl wp
        | inr hgt => exact le_of_lt hgt
      have hDenL : (0 : F) < w1 + wp := add_pos hw1 hwpPos
      have hGapL : (wp - w1) / (w1 + wp) - 1 / m144_natF 3 =
          (2 * (wp - 2 * w1)) / (m144_natF 3 * (w1 + wp)) := by
        apply (eq_div_iff_mul_eq (mul_ne_zero h3Ne (ne_of_gt hDenL))).mpr
        rw [mul_sub]
        have hA : (m144_natF 3 * (w1 + wp)) * ((wp - w1) / (w1 + wp)) =
            m144_natF 3 * (wp - w1) := by
          rw [mul_assoc (m144_natF 3) (w1 + wp) _, mul_div_cancel_left _ (ne_of_gt hDenL)]
        have hB : (m144_natF 3 * (w1 + wp)) * (1 / m144_natF 3) = w1 + wp := by
          calc
            (m144_natF 3 * (w1 + wp)) * (1 / m144_natF 3)
              = (m144_natF 3 * (1 / m144_natF 3)) * (w1 + wp) := by
                  rw [mul_assoc (m144_natF 3) _ (1 / m144_natF 3), mul_comm _ (1 / m144_natF 3), ← mul_assoc]
            _ = w1 + wp := by rw [mul_div_cancel_left 1 h3Ne, one_mul]
        rw [hA, hB, mul_sub (m144_natF 3) wp w1, hNat3]
        rw [add_mul 2 1 wp, one_mul, add_mul 2 1 w1, one_mul]
        rw [sub_eq_add_neg ((2 * wp + wp) - (2 * w1 + w1)) (w1 + wp), neg_add]
        rw [sub_eq_add_neg (2 * wp + wp) (2 * w1 + w1), neg_add]
        rw [add_add_add_comm (2 * wp) wp (-(2 * w1)) (-w1)]
        rw [add_add_add_comm (2 * wp + -(2 * w1)) (wp + -w1) (-w1) (-wp)]
        rw [add_assoc wp (-w1) (-wp), add_comm (-w1) (-wp), ← add_assoc wp (-wp) (-w1)]
        rw [add_neg_cancel wp, zero_add]
        rw [add_assoc (2 * wp + -(2 * w1)) (-w1) (-w1), add_assoc (2 * wp) (-(2 * w1)) (-w1 + -w1)]
        have hNeg4w1 : -(2 * w1) + (-w1 + -w1) = -(2 * (2 * w1)) := by
          rw [← neg_add w1 w1, ← neg_add (2 * w1) (w1 + w1)]
          have hw12 : w1 + w1 = 2 * w1 := by
            have hTwo : (2 : F) = 1 + 1 := rfl
            rw [hTwo, add_mul, one_mul]
          have h22 : 2 * w1 + 2 * w1 = 2 * (2 * w1) := by
            calc 2 * w1 + 2 * w1 = 1 * (2 * w1) + 1 * (2 * w1) := by rw [one_mul]
              _ = (1 + 1) * (2 * w1) := (add_mul 1 1 (2 * w1)).symm
          rw [hw12, h22]
        rw [hNeg4w1, ← sub_eq_add_neg, ← mul_sub 2 wp (2 * w1)]
      rw [hGapL, div_eq_mul_inv]
      exact mul_nonneg
        (mul_nonneg (le_of_lt two_pos) (hyst_sub_nonneg_iff.mpr h2le))
        (le_of_lt (inv_pos (OrderedField.mul_pos h3Pos hDenL)))

  have h81lt9 : (1 : F) / m144_natF 81 < (1 : F) / m144_natF 9 := by
    apply lt_of_sub_pos
    have hDiff81 : (1 : F) / m144_natF 9 - (1 : F) / m144_natF 81 =
        (m144_natF 72 : F) / ((m144_natF 9 : F) * m144_natF 81) := by
      apply (eq_div_iff_mul_eq (mul_ne_zero h9Ne h81Ne)).mpr
      rw [mul_sub]
      have hA : ((m144_natF 9 : F) * m144_natF 81) * ((1 : F) / m144_natF 9) = m144_natF 81 := by
        calc
          ((m144_natF 9 : F) * m144_natF 81) * ((1 : F) / m144_natF 9)
            = ((m144_natF 9 : F) * ((1 : F) / m144_natF 9)) * m144_natF 81 := by
                rw [mul_assoc (m144_natF 9 : F) _ _, mul_comm (m144_natF 81 : F) _, ← mul_assoc]
          _ = m144_natF 81 := by rw [mul_div_cancel_left (1 : F) h9Ne, one_mul]
      have hB : ((m144_natF 9 : F) * m144_natF 81) * ((1 : F) / m144_natF 81) = m144_natF 9 := by
        rw [mul_assoc, mul_div_cancel_left (1 : F) h81Ne, mul_one]
      have h81m9 : (m144_natF 81 : F) - m144_natF 9 = m144_natF 72 := by
        have h72p9 : (m144_natF 81 : F) = m144_natF 72 + m144_natF 9 := m144_natF_add 72 9
        rw [h72p9, add_sub_cancel]
      rw [hA, hB, h81m9]
    rw [hDiff81]
    exact div_pos h72Pos (OrderedField.mul_pos h9Pos h81Pos)

  exact ⟨hZ1, hZ2, hCenter, hBand, hMinimax, h81lt9⟩

-- ============================================================================
-- THEOREM 10: 3-STAGE LOG-SYMMETRIC CASCADE INVARIANCE & BROADBAND BOUND
-- ============================================================================
theorem m144_three_stage_log_symmetric_cascade_broadband_bound
    {F : Type u} [OrderedField F]
    {w1 : F} (hw1 : (0 : F) < w1) :
    m144_threeStageLeak w1 w1 (2 * w1) (4 * w1) = 0 ∧
    m144_threeStageLeak (2 * w1) w1 (2 * w1) (4 * w1) = 0 ∧
    m144_threeStageLeak (4 * w1) w1 (2 * w1) (4 * w1) = 0 ∧
    (∀ w : F, (0 : F) < w →
      m144_threeStageLeak ((4 * sq w1) / w) w1 (2 * w1) (4 * w1) =
        m144_threeStageLeak w w1 (2 * w1) (4 * w1)) ∧
    (∀ w : F, w1 ≤ w → w ≤ 4 * w1 →
      (0 : F) ≤ m144_threeStageLeak w w1 (2 * w1) (4 * w1) ∧
      m144_threeStageLeak w w1 (2 * w1) (4 * w1) ≤
        (1 : F) / (m144_natF 81 * m144_natF 9)) := by
  have hw1Ne : w1 ≠ 0 := ne_of_gt hw1
  have hZ1 : m144_threeStageLeak w1 w1 (2 * w1) (4 * w1) = 0 := by
    dsimp only [m144_threeStageLeak]
    rw [sub_self, div_eq_mul_inv 0 _, zero_mul, m144_sq_eq_zero_iff.mpr rfl, zero_mul, zero_mul]
  have hZ2 : m144_threeStageLeak (2 * w1) w1 (2 * w1) (4 * w1) = 0 := by
    dsimp only [m144_threeStageLeak]
    rw [sub_self, div_eq_mul_inv 0 _, zero_mul, m144_sq_eq_zero_iff.mpr rfl, mul_zero, zero_mul]
  have hZ3 : m144_threeStageLeak (4 * w1) w1 (2 * w1) (4 * w1) = 0 := by
    dsimp only [m144_threeStageLeak]
    rw [sub_self, div_eq_mul_inv 0 _, zero_mul, m144_sq_eq_zero_iff.mpr rfl, mul_zero]

  have hLogSym : ∀ w : F, (0 : F) < w →
      m144_threeStageLeak ((4 * sq w1) / w) w1 (2 * w1) (4 * w1) =
        m144_threeStageLeak w w1 (2 * w1) (4 * w1) := by
    intro w hw
    have hwNe : w ≠ 0 := ne_of_gt hw
    have h4sqPos : (0 : F) < 4 * sq w1 :=
      OrderedField.mul_pos four_pos (sq_pos_of_ne_zero hw1Ne)
    let wInv := (4 * sq w1) / w
    have hwInvPos : (0 : F) < wInv := div_pos h4sqPos hw
    have hSwap : ∀ (a b : F), a * b = 4 → (0 : F) < a → (0 : F) < b →
        sq ((wInv - (a * w1)) / (wInv + (a * w1))) = sq ((w - (b * w1)) / (w + (b * w1))) := by
      intro a b hab haPos hbPos
      have hDenLNe : wInv + a * w1 ≠ 0 := ne_of_gt (add_pos hwInvPos (OrderedField.mul_pos haPos hw1))
      have hDenRNe : w + b * w1 ≠ 0 := ne_of_gt (add_pos hw (OrderedField.mul_pos hbPos hw1))
      have hNegFrac : (wInv - (a * w1)) / (wInv + (a * w1)) = -((w - (b * w1)) / (w + (b * w1))) := by
        apply Eq.symm
        apply (eq_div_iff_mul_eq hDenLNe).mpr
        apply eq_of_mul_right_cancel hwNe
        -- Multiply instead by nothing extra: clear w directly and factor a * w1!
        have h4eq : 4 * sq w1 = (a * w1) * (b * w1) := by
          dsimp only [sq]
          rw [mul_mul_mul_comm a w1 b w1, hab]
        have hLHS : ((wInv + a * w1) * (-((w - b * w1) / (w + b * w1)))) * w =
            (a * w1) * (b * w1 - w) := by
          dsimp only [wInv]
          calc
            (((4 * sq w1) / w + a * w1) * (-((w - b * w1) / (w + b * w1)))) * w
              = (((4 * sq w1) / w + a * w1) * w) * (-((w - b * w1) / (w + b * w1))) := by
                  rw [mul_assoc _ _ w, mul_comm _ w, ← mul_assoc]
            _ = (4 * sq w1 + (a * w1) * w) * (-((w - b * w1) / (w + b * w1))) := by
                  rw [add_mul, div_mul_cancel _ hwNe]
            _ = ((a * w1) * (w + b * w1)) * (-((w - b * w1) / (w + b * w1))) := by
                  rw [h4eq, ← mul_add (a * w1) (b * w1) w, add_comm (b * w1) w]
            _ = (a * w1) * (-((w + b * w1) * ((w - b * w1) / (w + b * w1)))) := by
                  rw [mul_assoc (a * w1) (w + b * w1) _, mul_neg (w + b * w1) _]
            _ = (a * w1) * (-(w - b * w1)) := by
                  rw [mul_div_cancel_left (w - b * w1) hDenRNe]
            _ = (a * w1) * (b * w1 - w) := by rw [neg_sub]
        have hRHS : (wInv - a * w1) * w =
            (a * w1) * (b * w1 - w) := by
          dsimp only [wInv]
          rw [sub_mul, div_mul_cancel _ hwNe, h4eq, ← mul_sub (a * w1) (b * w1) w]
        rw [hLHS, hRHS]
      rw [hNegFrac, m144_sq_neg]

    have h1x4 : (1 : F) * 4 = 4 := one_mul 4
    have h4x1 : (4 : F) * 1 = 4 := mul_one 4
    have h2x2 : (2 : F) * 2 = 4 := by
      show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
      rw [mul_add, mul_one]
    have hTerm1 := hSwap 1 4 h1x4 OrderedField.zero_lt_one four_pos
    have hTerm2 := hSwap 2 2 h2x2 two_pos two_pos
    have hTerm3 := hSwap 4 1 h4x1 four_pos OrderedField.zero_lt_one
    rw [one_mul] at hTerm1 hTerm3
    dsimp only [m144_threeStageLeak]
    show (sq ((wInv - w1) / (wInv + w1)) * sq ((wInv - 2 * w1) / (wInv + 2 * w1))) *
           sq ((wInv - 4 * w1) / (wInv + 4 * w1)) = _
    rw [hTerm1, hTerm2, hTerm3]
    let A := sq ((w - w1) / (w + w1))
    let B := sq ((w - 2 * w1) / (w + 2 * w1))
    let C := sq ((w - 4 * w1) / (w + 4 * w1))
    show (C * B) * A = (A * B) * C
    rw [mul_comm C B, mul_comm (B * C) A, ← mul_assoc A B C]

  have hBound : ∀ w : F, w1 ≤ w → w ≤ 4 * w1 →
      (0 : F) ≤ m144_threeStageLeak w w1 (2 * w1) (4 * w1) ∧
      m144_threeStageLeak w w1 (2 * w1) (4 * w1) ≤
        (1 : F) / (m144_natF 81 * m144_natF 9) := by
    intro w hwL hwU
    have hTwo := (m144_two_stage_geometric_mean_broadband_dominance hw1).2.2.2.1 w hwL hwU
    have hNonneg3 : (0 : F) ≤ m144_threeStageLeak w w1 (2 * w1) (4 * w1) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    have hwPos : (0 : F) < w := by
      cases (le_iff_lt_or_eq w1 w).mp hwL with
      | inl hlt => exact OrderedField.lt_trans hw1 hlt
      | inr heq =>
        rw [← heq]
        exact hw1
    have h9Pos : (0 : F) < m144_natF 9 := m144_natF_succ_pos 8
    have h81Pos : (0 : F) < m144_natF 81 := m144_natF_succ_pos 80
    have h8Pos : (0 : F) < m144_natF 8 := m144_natF_succ_pos 7
    have hD2Pos : (0 : F) < w + 2 * w1 := add_pos hwPos (OrderedField.mul_pos two_pos hw1)
    have hD2Ne : w + 2 * w1 ≠ 0 := ne_of_gt hD2Pos
    have hSqD2Pos : (0 : F) < sq (w + 2 * w1) := sq_pos_of_ne_zero hD2Ne
    have hMidLe9 : sq ((w - 2 * w1) / (w + 2 * w1)) ≤ (1 : F) / m144_natF 9 := by
      apply hyst_sub_nonneg_iff.mp
      have hMidPoly : sq (w + 2 * w1) - m144_natF 9 * sq (w - 2 * w1) =
          m144_natF 8 * ((w - w1) * (4 * w1 - w)) := by
        have hNat1 : (m144_natF 1 : F) = 1 := zero_add 1
        have hNat4 : (m144_natF 4 : F) = 4 := by
          have h2 : (m144_natF 2 : F) = 2 := by
            show (0 + 1) + 1 = 1 + 1
            rw [zero_add]
          have h4eq : m144_natF (2 + 2) = (m144_natF 2 : F) + m144_natF 2 := m144_natF_add 2 2
          rw [h2] at h4eq
          exact h4eq
        have h2x2 : (2 : F) * 2 = 4 := by
          show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
          rw [mul_add, mul_one]
        have hSqP : sq (w + 2 * w1) = (sq w + 4 * sq w1) + 4 * (w * w1) := by
          dsimp only [sq]
          rw [add_mul, mul_add, mul_add]
          have hw2 : w * (2 * w1) = 2 * (w * w1) := by
            rw [← mul_assoc w 2 w1, mul_comm w 2, mul_assoc 2 w w1]
          have h2w : (2 * w1) * w = 2 * (w * w1) := by rw [mul_assoc 2 w1 w, mul_comm w1 w]
          have h22 : (2 * w1) * (2 * w1) = 4 * (w1 * w1) := by
            rw [mul_mul_mul_comm 2 w1 2 w1, h2x2]
          rw [hw2, h2w, h22]
          rw [add_comm (2 * (w * w1)) (4 * (w1 * w1)), add_add_add_comm (w * w) (2 * (w * w1)) (4 * (w1 * w1)) (2 * (w * w1))]
          rw [← add_mul 2 2 (w * w1)]
          have h2p2 : (2 : F) + 2 = 4 := rfl
          rw [h2p2]
        have hSqM : sq (w - 2 * w1) = (sq w + 4 * sq w1) - 4 * (w * w1) := by
          dsimp only [sq]
          rw [sub_mul, mul_sub, mul_sub]
          have hw2 : w * (2 * w1) = 2 * (w * w1) := by
            rw [← mul_assoc w 2 w1, mul_comm w 2, mul_assoc 2 w w1]
          have h2w : (2 * w1) * w = 2 * (w * w1) := by rw [mul_assoc 2 w1 w, mul_comm w1 w]
          have h22 : (2 * w1) * (2 * w1) = 4 * (w1 * w1) := by
            rw [mul_mul_mul_comm 2 w1 2 w1, h2x2]
          rw [hw2, h2w, h22]
          rw [sub_eq_add_neg (w * w - 2 * (w * w1)) _, neg_sub, sub_eq_add_neg (w * w) _, sub_eq_add_neg (4 * (w1 * w1)) _]
          rw [add_add_add_comm (w * w) (-(2 * (w * w1))) (4 * (w1 * w1)) (-(2 * (w * w1)))]
          rw [← neg_add (2 * (w * w1)) (2 * (w * w1)), ← add_mul 2 2 (w * w1)]
          have h2p2 : (2 : F) + 2 = 4 := rfl
          rw [h2p2, ← sub_eq_add_neg]
        have h5 : (1 : F) + 4 = m144_natF 5 := by
          rw [← hNat1, ← hNat4, ← m144_natF_add 1 4]
        have hProdR : (w - w1) * (4 * w1 - w) = m144_natF 5 * (w * w1) - (sq w + 4 * sq w1) := by
          dsimp only [sq]
          rw [sub_mul, mul_sub, mul_sub]
          have hw4w1 : w * (4 * w1) = 4 * (w * w1) := by
            rw [← mul_assoc w 4 w1, mul_comm w 4, mul_assoc 4 w w1]
          have hw14w1 : w1 * (4 * w1) = 4 * (w1 * w1) := by
            rw [← mul_assoc w1 4 w1, mul_comm w1 4, mul_assoc 4 w1 w1]
          have hw1w : w1 * w = 1 * (w * w1) := by rw [mul_comm w1 w, one_mul]
          rw [hw4w1, hw14w1, hw1w]
          rw [sub_eq_add_neg (4 * (w * w1) - w * w) _, neg_sub, sub_eq_add_neg (1 * (w * w1)) _]
          rw [sub_eq_add_neg (4 * (w * w1)) (w * w)]
          rw [add_add_add_comm (4 * (w * w1)) (-(w * w)) (1 * (w * w1)) (-(4 * (w1 * w1)))]
          rw [add_comm (4 * (w * w1)) (1 * (w * w1)), ← add_mul 1 4 (w * w1), h5]
          rw [← neg_add (w * w) (4 * (w1 * w1)), ← sub_eq_add_neg]
        rw [hSqP, hSqM, hProdR, mul_sub (m144_natF 9), mul_sub (m144_natF 8)]
        rw [← mul_assoc (m144_natF 9) 4 (w * w1), ← mul_assoc (m144_natF 8) (m144_natF 5) (w * w1)]
        rw [← hNat4, ← m144_natF_mul 9 4, ← m144_natF_mul 8 5]
        let S := sq w + m144_natF 4 * sq w1
        let P := w * w1
        show (S + m144_natF 4 * P) - (m144_natF 9 * S - m144_natF 36 * P) =
             m144_natF 40 * P - m144_natF 8 * S
        rw [sub_eq_add_neg (S + m144_natF 4 * P) _, neg_sub, sub_eq_add_neg (m144_natF 36 * P) (m144_natF 9 * S)]
        rw [add_add_add_comm S (m144_natF 4 * P) (m144_natF 36 * P) (-(m144_natF 9 * S))]
        have hFix : ((S + m144_natF 36 * P) + (m144_natF 4 * P + -(m144_natF 9 * S))) =
            m144_natF 40 * P - m144_natF 8 * S := by
          rw [add_comm S (m144_natF 36 * P), add_add_add_comm (m144_natF 36 * P) S (m144_natF 4 * P) (-(m144_natF 9 * S))]
          rw [← add_mul (m144_natF 36) (m144_natF 4) P, ← m144_natF_add 36 4]
          have h9m1 : (m144_natF 9 : F) - 1 = m144_natF 8 := by
            have h8p1 : (m144_natF 9 : F) = m144_natF 8 + 1 := rfl
            rw [h8p1, add_sub_cancel]
          have hS8 : S + -(m144_natF 9 * S) = -(m144_natF 8 * S) := by
            calc
              S + -(m144_natF 9 * S) = -(m144_natF 9 * S - 1 * S) := by
                rw [one_mul, neg_sub, sub_eq_add_neg]
              _ = -((m144_natF 9 - 1) * S) := by rw [sub_mul]
              _ = -(m144_natF 8 * S) := by rw [h9m1]
          rw [hS8, ← sub_eq_add_neg]
        exact hFix
      have hMidGap : (1 : F) / m144_natF 9 - sq ((w - 2 * w1) / (w + 2 * w1)) =
          (m144_natF 8 * ((w - w1) * (4 * w1 - w))) / (m144_natF 9 * sq (w + 2 * w1)) := by
        rw [m144_sq_div (w - 2 * w1) hD2Ne]
        have h9Ne : (m144_natF 9 : F) ≠ 0 := ne_of_gt h9Pos
        have hSqD2Ne : sq (w + 2 * w1) ≠ 0 := ne_of_gt hSqD2Pos
        apply (eq_div_iff_mul_eq (mul_ne_zero h9Ne hSqD2Ne)).mpr
        rw [mul_sub]
        have hA : (m144_natF 9 * sq (w + 2 * w1)) * ((1 : F) / m144_natF 9) = sq (w + 2 * w1) := by
          calc
            (m144_natF 9 * sq (w + 2 * w1)) * ((1 : F) / m144_natF 9)
              = (m144_natF 9 * ((1 : F) / m144_natF 9)) * sq (w + 2 * w1) := by
                  rw [mul_assoc (m144_natF 9) _ _, mul_comm (sq (w + 2 * w1)) _, ← mul_assoc]
            _ = sq (w + 2 * w1) := by rw [mul_div_cancel_left 1 h9Ne, one_mul]
        have hB : (m144_natF 9 * sq (w + 2 * w1)) * (sq (w - 2 * w1) / sq (w + 2 * w1)) =
            m144_natF 9 * sq (w - 2 * w1) := by
          rw [mul_assoc, mul_div_cancel_left _ hSqD2Ne]
        rw [hA, hB, hMidPoly]
      rw [hMidGap, div_eq_mul_inv]
      exact mul_nonneg
        (mul_nonneg (le_of_lt h8Pos)
          (mul_nonneg (hyst_sub_nonneg_iff.mpr hwL) (hyst_sub_nonneg_iff.mpr hwU)))
        (le_of_lt (inv_pos (OrderedField.mul_pos h9Pos hSqD2Pos)))
    have hReord : m144_threeStageLeak w w1 (2 * w1) (4 * w1) =
        m144_twoStageLeak w w1 (4 * w1) * sq ((w - 2 * w1) / (w + 2 * w1)) := by
      dsimp only [m144_threeStageLeak, m144_twoStageLeak]
      rw [mul_assoc (sq ((w - w1) / (w + w1))) _ _, mul_comm (sq ((w - 2 * w1) / (w + 2 * w1))) _]
      rw [← mul_assoc]
    rw [hReord]
    have hStepA := m144_mul_le_mul_of_nonneg_right hTwo.2.2 (sq_nonneg ((w - 2 * w1) / (w + 2 * w1)))
    have hStepB : ((1 : F) / m144_natF 81) * sq ((w - 2 * w1) / (w + 2 * w1)) ≤
        ((1 : F) / m144_natF 81) * ((1 : F) / m144_natF 9) :=
      m144_mul_le_mul_of_nonneg_left hMidLe9 (le_of_lt (div_pos OrderedField.zero_lt_one h81Pos))
    have hProd81x9 : ((1 : F) / m144_natF 81) * ((1 : F) / m144_natF 9) =
        (1 : F) / (m144_natF 81 * m144_natF 9) := by
      rw [m144_div_mul_div (1 : F) 1 (ne_of_gt h81Pos) (ne_of_gt h9Pos), one_mul]
    rw [hProd81x9] at hStepB
    rw [hReord] at hNonneg3
    exact ⟨hNonneg3, hyst_le_trans hStepA hStepB⟩

  exact ⟨hZ1, hZ2, hZ3, hLogSym, hBound⟩


-- ============================================================================
-- HELPERS & THEOREM 11: COMPONENT MISMATCH FLOOR & I/Q CHIRALITY MODE CONVERSION
-- ============================================================================

private theorem m144_single_branch_mismatch_bound
    {F : Type u} [OrderedField F]
    {eps d : F}
    (heps0 : (0 : F) ≤ eps)
    (heps2 : eps < 2)
    (hdL : -eps ≤ d)
    (hdU : d ≤ eps) :
    (0 : F) < 2 + d ∧
    m144_irrInv (1 + d) ≤ sq (eps / (2 - eps)) ∧
    m144_normSq (m144_Hneg (1 + d)) ≤
      sq (eps / (2 - eps)) * m144_normSq (m144_Hpos (1 + d)) := by
  have h2mePos : (0 : F) < 2 - eps := sub_pos_of_lt heps2
  have h2meNe : (2 : F) - eps ≠ 0 := ne_of_gt h2mePos
  have hepsPlusD : (0 : F) ≤ eps + d := by
    have h := hyst_sub_nonneg_iff.mpr hdL
    rw [sub_eq_add_neg d (-eps), neg_neg, add_comm d eps] at h
    exact h
  have hepsMinusD : (0 : F) ≤ eps - d := hyst_sub_nonneg_iff.mpr hdU
  have h2pdEq : (2 : F) + d = (2 - eps) + (eps + d) := by
    rw [sub_eq_add_neg 2 eps, add_assoc 2 (-eps) (eps + d), ← add_assoc (-eps) eps d]
    rw [neg_add_cancel eps, zero_add]
  have h2pdPos : (0 : F) < 2 + d := by
    rw [h2pdEq]
    exact add_pos_of_pos_of_nonneg h2mePos hepsPlusD
  have h2pdNe : (2 : F) + d ≠ 0 := ne_of_gt h2pdPos
  have h1p1dEq : (1 : F) + (1 + d) = 2 + d := by
    rw [← add_assoc 1 1 d]
    exact rfl
  have h1p1dNe : (1 : F) + (1 + d) ≠ 0 := by
    rw [h1p1dEq]
    exact h2pdNe
  have h1m1dEq : (1 : F) - (1 + d) = -d := by
    rw [sub_eq_add_neg 1 (1 + d), neg_add, ← add_assoc 1 (-1) (-d), add_neg_cancel, zero_add]

  have hIrrEq : m144_irrInv (1 + d) = sq (d / (2 + d)) := by
    have hF := ((m144_single_stage_image_rejection_ratio_identity (1 + d)).1 h1p1dNe).1
    rw [hF, h1m1dEq, h1p1dEq, m144_sq_div (-d) h2pdNe, m144_sq_neg, ← m144_sq_div d h2pdNe]

  have hPolyMismatch :
      sq (eps * (2 + d)) - sq (d * (2 - eps)) =
      (2 * (eps + d)) * ((2 - eps) * (eps - d) + eps * (eps + d)) := by
    rw [← m144_diff_sq_factor (eps * (2 + d)) (d * (2 - eps))]
    have hSumFactor : eps * (2 + d) + d * (2 - eps) = 2 * (eps + d) := by
      rw [mul_add eps 2 d, mul_sub d 2 eps, sub_eq_add_neg (d * 2) (d * eps)]
      rw [mul_comm d eps, add_add_add_comm (eps * 2) (eps * d) (d * 2) (-(eps * d))]
      rw [add_neg_cancel (eps * d), add_zero, mul_comm eps 2, mul_comm d 2, ← mul_add 2 eps d]
    have hDiffFactor : eps * (2 + d) - d * (2 - eps) =
        (2 - eps) * (eps - d) + eps * (eps + d) := by
      have hL : eps * (2 + d) - d * (2 - eps) = (2 * eps - 2 * d) + 2 * (eps * d) := by
        rw [mul_add eps 2 d, mul_sub d 2 eps, mul_comm eps 2, mul_comm d 2, mul_comm d eps]
        rw [sub_eq_add_neg (2 * eps + eps * d) (2 * d - eps * d), neg_sub (2 * d) (eps * d)]
        rw [sub_eq_add_neg (eps * d) (2 * d)]
        rw [add_add_add_comm (2 * eps) (eps * d) (eps * d) (-(2 * d))]
        rw [add_comm (2 * eps + eps * d) (eps * d + -(2 * d))]
        rw [add_comm (eps * d) (-(2 * d)), add_add_add_comm (-(2 * d)) (eps * d) (2 * eps) (eps * d)]
        rw [add_comm (-(2 * d)) (2 * eps), ← sub_eq_add_neg (2 * eps) (2 * d)]
        have hTwoED : eps * d + eps * d = 2 * (eps * d) := by
          have hTwo : (2 : F) = 1 + 1 := rfl
          rw [hTwo, add_mul, one_mul]
        rw [hTwoED]
      have hR : (2 - eps) * (eps - d) + eps * (eps + d) = (2 * eps - 2 * d) + 2 * (eps * d) := by
        rw [sub_mul 2 eps (eps - d), mul_sub 2 eps d, mul_sub eps eps d, mul_add eps eps d]
        rw [sub_eq_add_neg (2 * eps - 2 * d) (eps * eps - eps * d), neg_sub (eps * eps) (eps * d)]
        rw [sub_eq_add_neg (eps * d) (eps * eps)]
        rw [add_comm (eps * eps) (eps * d)]
        rw [add_assoc (2 * eps - 2 * d) (eps * d + -(eps * eps)) (eps * d + eps * eps)]
        rw [add_add_add_comm (eps * d) (-(eps * eps)) (eps * d) (eps * eps)]
        rw [neg_add_cancel (eps * eps), add_zero]
        have hTwoED : eps * d + eps * d = 2 * (eps * d) := by
          have hTwo : (2 : F) = 1 + 1 := rfl
          rw [hTwo, add_mul, one_mul]
        rw [hTwoED]
      exact hL.trans hR.symm
    rw [hDiffFactor, hSumFactor, mul_comm]

  have hIrrBound : m144_irrInv (1 + d) ≤ sq (eps / (2 - eps)) := by
    rw [hIrrEq]
    apply hyst_sub_nonneg_iff.mp
    have hDenProdPos : (0 : F) < (2 - eps) * (2 + d) := OrderedField.mul_pos h2mePos h2pdPos
    have hDenProdNe : ((2 : F) - eps) * (2 + d) ≠ 0 := ne_of_gt hDenProdPos
    have hSqDenPos : (0 : F) < sq ((2 - eps) * (2 + d)) := sq_pos_of_ne_zero hDenProdNe
    have hSqDenNe : sq ((2 - eps) * (2 + d)) ≠ 0 := ne_of_gt hSqDenPos
    have hSubSq : sq (eps / (2 - eps)) - sq (d / (2 + d)) =
        (sq (eps * (2 + d)) - sq (d * (2 - eps))) / sq ((2 - eps) * (2 + d)) := by
      have hSq2meNe : sq (2 - eps) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero h2meNe)
      have hSq2pdNe : sq (2 + d) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero h2pdNe)
      rw [m144_sq_div eps h2meNe, m144_sq_div d h2pdNe, m144_sq_mul (2 - eps) (2 + d)]
      apply (eq_div_iff_mul_eq (mul_ne_zero hSq2meNe hSq2pdNe)).mpr
      rw [mul_sub]
      have hA : (sq (2 - eps) * sq (2 + d)) * (sq eps / sq (2 - eps)) = sq (eps * (2 + d)) := by
        calc
          (sq (2 - eps) * sq (2 + d)) * (sq eps / sq (2 - eps))
            = (sq (2 - eps) * (sq eps / sq (2 - eps))) * sq (2 + d) := by
                rw [mul_assoc (sq (2 - eps)) _ _, mul_comm (sq (2 + d)) _, ← mul_assoc]
          _ = sq eps * sq (2 + d) := by rw [mul_div_cancel_left _ hSq2meNe]
          _ = sq (eps * (2 + d)) := (m144_sq_mul eps (2 + d)).symm
      have hB : (sq (2 - eps) * sq (2 + d)) * (sq d / sq (2 + d)) = sq (d * (2 - eps)) := by
        calc
          (sq (2 - eps) * sq (2 + d)) * (sq d / sq (2 + d))
            = sq (2 - eps) * (sq (2 + d) * (sq d / sq (2 + d))) := mul_assoc _ _ _
          _ = sq (2 - eps) * sq d := by rw [mul_div_cancel_left _ hSq2pdNe]
          _ = sq d * sq (2 - eps) := mul_comm _ _
          _ = sq (d * (2 - eps)) := (m144_sq_mul d (2 - eps)).symm
      rw [hA, hB]
    rw [hSubSq, hPolyMismatch, div_eq_mul_inv]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (le_of_lt two_pos) hepsPlusD)
        (add_nonneg
          (mul_nonneg (le_of_lt h2mePos) hepsMinusD)
          (mul_nonneg heps0 hepsPlusD)))
      (le_of_lt (inv_pos hSqDenPos))

  have hPosNormPos : (0 : F) < m144_normSq (m144_Hpos (1 + d)) := by
    rw [m144_normSq_Hpos, h1p1dEq]
    exact div_pos (sq_pos_of_ne_zero h2pdNe) (m144_one_plus_sq_pos (1 + d))
  have hNegLePos :
      m144_normSq (m144_Hneg (1 + d)) ≤
      sq (eps / (2 - eps)) * m144_normSq (m144_Hpos (1 + d)) := by
    have hMul := m144_mul_le_mul_of_nonneg_right hIrrBound (le_of_lt hPosNormPos)
    dsimp only [m144_irrInv] at hMul
    rw [div_mul_cancel _ (ne_of_gt hPosNormPos)] at hMul
    exact hMul

  exact ⟨h2pdPos, hIrrBound, hNegLePos⟩

theorem m144_component_mismatch_irr_floor_bound
    {F : Type u} [OrderedField F] :
    (∀ {eps d0 d1 d2 d3 G0 G1 G2 G3 : F}
       {Vin_pos Vout_pos Vin_neg Vout_neg : m144_Polyphase4 F}
       (X : m144_Phasor2D F),
      (0 : F) ≤ eps → eps < 2 →
      -eps ≤ d0 → d0 ≤ eps →
      -eps ≤ d1 → d1 ≤ eps →
      -eps ≤ d2 → d2 ≤ eps →
      -eps ≤ d3 → d3 ≤ eps →
      (0 : F) < G0 → (0 : F) < G1 → (0 : F) < G2 → (0 : F) < G3 →
      m144_isPosSeq Vin_pos X →
      m144_isNegSeq Vin_neg X →
      m144_gingellMismatchedKCL G0 G1 G2 G3
        ((1 + d0) * G0) ((1 + d1) * G1) ((1 + d2) * G2) ((1 + d3) * G3) Vin_pos Vout_pos →
      m144_gingellMismatchedKCL G0 G1 G2 G3
        ((1 + d0) * G0) ((1 + d1) * G1) ((1 + d2) * G2) ((1 + d3) * G3) Vin_neg Vout_neg →
      m144_irrInv (1 + d0) ≤ sq (eps / (2 - eps)) ∧
      m144_fourPhaseNormSq Vout_neg ≤
        sq (eps / (2 - eps)) * m144_fourPhaseNormSq Vout_pos) ∧
    (∀ (eps : F) {G wC : F} {Vin_neg Vout_neg : m144_Polyphase4 F} (X : m144_Phasor2D F),
      (0 : F) < G → wC = (1 + eps) * G →
      m144_isNegSeq Vin_neg X →
      m144_gingellUnloadedKCL G wC Vin_neg Vout_neg →
      m144_projPos Vout_neg = m144_pZero) ∧
    (∀ (eps : F) {G0 G1 G2 G3 : F}
       {Vin_pos Vout_pos Vin_neg Vout_neg : m144_Polyphase4 F}
       (X : m144_Phasor2D F),
      (0 : F) < G0 → (0 : F) < G1 → (0 : F) < G2 → (0 : F) < G3 →
      m144_normSq X ≠ 0 →
      m144_isPosSeq Vin_pos X →
      m144_isNegSeq Vin_neg X →
      m144_gingellMismatchedKCL G0 G1 G2 G3
        ((1 + eps) * G0) ((1 - eps) * G1) ((1 + eps) * G2) ((1 - eps) * G3) Vin_pos Vout_pos →
      m144_gingellMismatchedKCL G0 G1 G2 G3
        ((1 + eps) * G0) ((1 - eps) * G1) ((1 + eps) * G2) ((1 - eps) * G3) Vin_neg Vout_neg →
      (0 : F) < 4 + sq (2 - sq eps) ∧
      m144_normSq (m144_projPos Vout_neg) / m144_normSq (m144_projPos Vout_pos) =
        (2 * sq eps) / (4 + sq (2 - sq eps)) ∧
      m144_normSq (m144_projNeg Vout_neg) / m144_normSq (m144_projPos Vout_pos) =
        sq (sq eps) / (4 + sq (2 - sq eps))) := by
  have hNodePos : ∀ {Gk u : F} {Y vOut : m144_Phasor2D F},
      (0 : F) < Gk →
      m144_nodeUnloadedKCL Gk (u * Gk) Y (m144_pNeg (m144_pRot90 Y)) vOut →
      vOut = m144_pMul (m144_Hpos u) Y := by
    intro Gk u Y vOut hGk hNode
    have hSol := m144_single_node_kcl_solve hGk rfl hNode
    rw [hSol, m144_pRot90_neg, m144_pRot90_rot90, m144_pNeg_neg]
    have hAdd : m144_pAdd Y (m144_pScale u Y) = m144_pScale (1 + u) Y := by
      apply m144_phasor_ext
      · dsimp only [m144_pAdd, m144_pScale]
        rw [add_mul, one_mul]
      · dsimp only [m144_pAdd, m144_pScale]
        rw [add_mul, one_mul]
    rw [hAdd, m144_pMul_scale_right, ← m144_Hpos_eq_scale_inv1ju]

  have hNodeNeg : ∀ {Gk u : F} {Y vOut : m144_Phasor2D F},
      (0 : F) < Gk →
      m144_nodeUnloadedKCL Gk (u * Gk) Y (m144_pRot90 Y) vOut →
      vOut = m144_pMul (m144_Hneg u) Y := by
    intro Gk u Y vOut hGk hNode
    have hSol := m144_single_node_kcl_solve hGk rfl hNode
    rw [hSol, m144_pRot90_rot90]
    have hAdd : m144_pAdd Y (m144_pScale u (m144_pNeg Y)) = m144_pScale (1 - u) Y := by
      apply m144_phasor_ext
      · dsimp only [m144_pAdd, m144_pScale, m144_pNeg]
        rw [mul_neg, ← sub_eq_add_neg, sub_mul, one_mul]
      · dsimp only [m144_pAdd, m144_pScale, m144_pNeg]
        rw [mul_neg, ← sub_eq_add_neg, sub_mul, one_mul]
    rw [hAdd, m144_pMul_scale_right, ← m144_Hneg_eq_scale_inv1ju]

  have hMismatchedSolvePos : ∀ {u0 u1 u2 u3 G0 G1 G2 G3 : F}
      {Vin Vout : m144_Polyphase4 F} (X : m144_Phasor2D F),
      (0 : F) < G0 → (0 : F) < G1 → (0 : F) < G2 → (0 : F) < G3 →
      m144_isPosSeq Vin X →
      m144_gingellMismatchedKCL G0 G1 G2 G3 (u0 * G0) (u1 * G1) (u2 * G2) (u3 * G3) Vin Vout →
      Vout.v0 = m144_pMul (m144_Hpos u0) X ∧
      Vout.v90 = m144_pNeg (m144_pRot90 (m144_pMul (m144_Hpos u1) X)) ∧
      Vout.v180 = m144_pNeg (m144_pMul (m144_Hpos u2) X) ∧
      Vout.v270 = m144_pRot90 (m144_pMul (m144_Hpos u3) X) := by
    intro u0 u1 u2 u3 G0 G1 G2 G3 Vin Vout X hG0 hG1 hG2 hG3 hIn hK
    rw [hIn] at hK
    dsimp only [m144_gingellMismatchedKCL, m144_mkPosSeq] at hK
    have hv0 : Vout.v0 = m144_pMul (m144_Hpos u0) X := hNodePos hG0 hK.1
    have hK1 : m144_nodeUnloadedKCL G1 (u1 * G1) (m144_pNeg (m144_pRot90 X))
        (m144_pNeg (m144_pRot90 (m144_pNeg (m144_pRot90 X)))) Vout.v90 := by
      have hEq : m144_pNeg (m144_pRot90 (m144_pNeg (m144_pRot90 X))) = m144_pNeg X := by
        rw [m144_pRot90_neg, m144_pRot90_rot90, m144_pNeg_neg]
      rw [hEq]
      exact hK.2.1
    have hv90 : Vout.v90 = m144_pNeg (m144_pRot90 (m144_pMul (m144_Hpos u1) X)) := by
      rw [hNodePos hG1 hK1, m144_pMul_neg_right, m144_pMul_rot90_right]
    have hK2 : m144_nodeUnloadedKCL G2 (u2 * G2) (m144_pNeg X)
        (m144_pNeg (m144_pRot90 (m144_pNeg X))) Vout.v180 := by
      have hEq : m144_pNeg (m144_pRot90 (m144_pNeg X)) = m144_pRot90 X := by
        rw [m144_pRot90_neg, m144_pNeg_neg]
      rw [hEq]
      exact hK.2.2.1
    have hv180 : Vout.v180 = m144_pNeg (m144_pMul (m144_Hpos u2) X) := by
      rw [hNodePos hG2 hK2, m144_pMul_neg_right]
    have hK3 : m144_nodeUnloadedKCL G3 (u3 * G3) (m144_pRot90 X)
        (m144_pNeg (m144_pRot90 (m144_pRot90 X))) Vout.v270 := by
      have hEq : m144_pNeg (m144_pRot90 (m144_pRot90 X)) = X := by
        rw [m144_pRot90_rot90, m144_pNeg_neg]
      rw [hEq]
      exact hK.2.2.2
    have hv270 : Vout.v270 = m144_pRot90 (m144_pMul (m144_Hpos u3) X) := by
      rw [hNodePos hG3 hK3, m144_pMul_rot90_right]
    exact ⟨hv0, hv90, hv180, hv270⟩

  have hMismatchedSolveNeg : ∀ {u0 u1 u2 u3 G0 G1 G2 G3 : F}
      {Vin Vout : m144_Polyphase4 F} (X : m144_Phasor2D F),
      (0 : F) < G0 → (0 : F) < G1 → (0 : F) < G2 → (0 : F) < G3 →
      m144_isNegSeq Vin X →
      m144_gingellMismatchedKCL G0 G1 G2 G3 (u0 * G0) (u1 * G1) (u2 * G2) (u3 * G3) Vin Vout →
      Vout.v0 = m144_pMul (m144_Hneg u0) X ∧
      Vout.v90 = m144_pRot90 (m144_pMul (m144_Hneg u1) X) ∧
      Vout.v180 = m144_pNeg (m144_pMul (m144_Hneg u2) X) ∧
      Vout.v270 = m144_pNeg (m144_pRot90 (m144_pMul (m144_Hneg u3) X)) := by
    intro u0 u1 u2 u3 G0 G1 G2 G3 Vin Vout X hG0 hG1 hG2 hG3 hIn hK
    rw [hIn] at hK
    dsimp only [m144_gingellMismatchedKCL, m144_mkNegSeq] at hK
    have hv0 : Vout.v0 = m144_pMul (m144_Hneg u0) X := hNodeNeg hG0 hK.1
    have hK1 : m144_nodeUnloadedKCL G1 (u1 * G1) (m144_pRot90 X)
        (m144_pRot90 (m144_pRot90 X)) Vout.v90 := hK.2.1
    have hv90 : Vout.v90 = m144_pRot90 (m144_pMul (m144_Hneg u1) X) := by
      rw [hNodeNeg hG1 hK1, m144_pMul_rot90_right]
    have hK2 : m144_nodeUnloadedKCL G2 (u2 * G2) (m144_pNeg X)
        (m144_pRot90 (m144_pNeg X)) Vout.v180 := hK.2.2.1
    have hv180 : Vout.v180 = m144_pNeg (m144_pMul (m144_Hneg u2) X) := by
      rw [hNodeNeg hG2 hK2, m144_pMul_neg_right]
    have hK3 : m144_nodeUnloadedKCL G3 (u3 * G3) (m144_pNeg (m144_pRot90 X))
        (m144_pRot90 (m144_pNeg (m144_pRot90 X))) Vout.v270 := by
      have hEq : m144_pRot90 (m144_pNeg (m144_pRot90 X)) = X := by
        rw [m144_pRot90_neg, m144_pRot90_rot90, m144_pNeg_neg]
      rw [hEq]
      exact hK.2.2.2
    have hv270 : Vout.v270 = m144_pNeg (m144_pRot90 (m144_pMul (m144_Hneg u3) X)) := by
      rw [hNodeNeg hG3 hK3, m144_pMul_neg_right, m144_pMul_rot90_right]
    exact ⟨hv0, hv90, hv180, hv270⟩

  have hPartA :
      ∀ {eps d0 d1 d2 d3 G0 G1 G2 G3 : F}
        {Vin_pos Vout_pos Vin_neg Vout_neg : m144_Polyphase4 F}
        (X : m144_Phasor2D F),
      (0 : F) ≤ eps → eps < 2 →
      -eps ≤ d0 → d0 ≤ eps →
      -eps ≤ d1 → d1 ≤ eps →
      -eps ≤ d2 → d2 ≤ eps →
      -eps ≤ d3 → d3 ≤ eps →
      (0 : F) < G0 → (0 : F) < G1 → (0 : F) < G2 → (0 : F) < G3 →
      m144_isPosSeq Vin_pos X →
      m144_isNegSeq Vin_neg X →
      m144_gingellMismatchedKCL G0 G1 G2 G3
        ((1 + d0) * G0) ((1 + d1) * G1) ((1 + d2) * G2) ((1 + d3) * G3) Vin_pos Vout_pos →
      m144_gingellMismatchedKCL G0 G1 G2 G3
        ((1 + d0) * G0) ((1 + d1) * G1) ((1 + d2) * G2) ((1 + d3) * G3) Vin_neg Vout_neg →
      m144_irrInv (1 + d0) ≤ sq (eps / (2 - eps)) ∧
      m144_fourPhaseNormSq Vout_neg ≤
        sq (eps / (2 - eps)) * m144_fourPhaseNormSq Vout_pos := by
    intro eps d0 d1 d2 d3 G0 G1 G2 G3 Vin_pos Vout_pos Vin_neg Vout_neg X
      heps0 heps2 hd0L hd0U hd1L hd1U hd2L hd2U hd3L hd3U hG0 hG1 hG2 hG3 hPosIn hNegIn hPosK hNegK
    have hb0 := m144_single_branch_mismatch_bound heps0 heps2 hd0L hd0U
    have hb1 := m144_single_branch_mismatch_bound heps0 heps2 hd1L hd1U
    have hb2 := m144_single_branch_mismatch_bound heps0 heps2 hd2L hd2U
    have hb3 := m144_single_branch_mismatch_bound heps0 heps2 hd3L hd3U
    have hPosOut := hMismatchedSolvePos X hG0 hG1 hG2 hG3 hPosIn hPosK
    have hNegOut := hMismatchedSolveNeg X hG0 hG1 hG2 hG3 hNegIn hNegK
    have hXnn : (0 : F) ≤ m144_normSq X := add_nonneg (sq_nonneg X.re) (sq_nonneg X.im)
    dsimp only [m144_fourPhaseNormSq]
    rw [hNegOut.1, hNegOut.2.1, hNegOut.2.2.1, hNegOut.2.2.2]
    rw [hPosOut.1, hPosOut.2.1, hPosOut.2.2.1, hPosOut.2.2.2]
    rw [m144_normSq_neg, m144_normSq_rot90, m144_normSq_neg, m144_normSq_neg, m144_normSq_rot90]
    rw [m144_normSq_rot90, m144_normSq_neg, m144_normSq_rot90]
    rw [m144_brahmagupta_normSq_mul, m144_brahmagupta_normSq_mul,
        m144_brahmagupta_normSq_mul, m144_brahmagupta_normSq_mul,
        m144_brahmagupta_normSq_mul, m144_brahmagupta_normSq_mul,
        m144_brahmagupta_normSq_mul, m144_brahmagupta_normSq_mul]
    let c := sq (eps / (2 - eps))
    have hi0 : m144_normSq (m144_Hneg (1 + d0)) * m144_normSq X ≤
        (c * m144_normSq (m144_Hpos (1 + d0))) * m144_normSq X :=
      m144_mul_le_mul_of_nonneg_right hb0.2.2 hXnn
    have hi1 : m144_normSq (m144_Hneg (1 + d1)) * m144_normSq X ≤
        (c * m144_normSq (m144_Hpos (1 + d1))) * m144_normSq X :=
      m144_mul_le_mul_of_nonneg_right hb1.2.2 hXnn
    have hi2 : m144_normSq (m144_Hneg (1 + d2)) * m144_normSq X ≤
        (c * m144_normSq (m144_Hpos (1 + d2))) * m144_normSq X :=
      m144_mul_le_mul_of_nonneg_right hb2.2.2 hXnn
    have hi3 : m144_normSq (m144_Hneg (1 + d3)) * m144_normSq X ≤
        (c * m144_normSq (m144_Hpos (1 + d3))) * m144_normSq X :=
      m144_mul_le_mul_of_nonneg_right hb3.2.2 hXnn
    have hSum4 := hyst_add_le_add (hyst_add_le_add hi0 hi1) (hyst_add_le_add hi2 hi3)
    rw [mul_assoc c _ (m144_normSq X), mul_assoc c _ (m144_normSq X),
        mul_assoc c _ (m144_normSq X), mul_assoc c _ (m144_normSq X)] at hSum4
    rw [← mul_add c _ _, ← mul_add c _ _, ← mul_add c _ _] at hSum4
    exact ⟨hb0.2.1, hSum4⟩

  have hPartCommonMode :
      ∀ (eps : F) {G wC : F} {Vin_neg Vout_neg : m144_Polyphase4 F} (X : m144_Phasor2D F),
      (0 : F) < G → wC = (1 + eps) * G →
      m144_isNegSeq Vin_neg X →
      m144_gingellUnloadedKCL G wC Vin_neg Vout_neg →
      m144_projPos Vout_neg = m144_pZero := by
    intro eps G wC Vin_neg Vout_neg X hG hwC hIn hK
    have hN := (m144_emergent_single_stage_sequence_asymmetric_transfer hG hwC).2.1
      Vin_neg Vout_neg X hIn hK
    have hOutEq : Vout_neg = m144_mkNegSeq (m144_pMul (m144_Hneg (1 + eps)) X) := hN.1
    rw [hOutEq]
    dsimp only [m144_projPos, m144_mkNegSeq]
    rw [m144_pRot90_rot90, m144_pNeg_neg, m144_pRot90_neg, m144_pRot90_rot90, m144_pNeg_neg]
    let Y := m144_pMul (m144_Hneg (1 + eps)) X
    apply m144_phasor_ext
    · dsimp only [m144_pScale, m144_pAdd, m144_pNeg, m144_pZero]
      rw [add_neg_cancel Y.re, zero_add, mul_zero]
    · dsimp only [m144_pScale, m144_pAdd, m144_pNeg, m144_pZero]
      rw [add_neg_cancel Y.im, zero_add, mul_zero]

  have hPartIQ :
      ∀ (eps : F) {G0 G1 G2 G3 : F}
        {Vin_pos Vout_pos Vin_neg Vout_neg : m144_Polyphase4 F}
        (X : m144_Phasor2D F),
      (0 : F) < G0 → (0 : F) < G1 → (0 : F) < G2 → (0 : F) < G3 →
      m144_normSq X ≠ 0 →
      m144_isPosSeq Vin_pos X →
      m144_isNegSeq Vin_neg X →
      m144_gingellMismatchedKCL G0 G1 G2 G3
        ((1 + eps) * G0) ((1 - eps) * G1) ((1 + eps) * G2) ((1 - eps) * G3) Vin_pos Vout_pos →
      m144_gingellMismatchedKCL G0 G1 G2 G3
        ((1 + eps) * G0) ((1 - eps) * G1) ((1 + eps) * G2) ((1 - eps) * G3) Vin_neg Vout_neg →
      (0 : F) < 4 + sq (2 - sq eps) ∧
      m144_normSq (m144_projPos Vout_neg) / m144_normSq (m144_projPos Vout_pos) =
        (2 * sq eps) / (4 + sq (2 - sq eps)) ∧
      m144_normSq (m144_projNeg Vout_neg) / m144_normSq (m144_projPos Vout_pos) =
        sq (sq eps) / (4 + sq (2 - sq eps)) := by
    intro eps G0 G1 G2 G3 Vin_pos Vout_pos Vin_neg Vout_neg X hG0 hG1 hG2 hG3 hXne hPosIn hNegIn hPosK hNegK
    have hDenIQPos : (0 : F) < 4 + sq (2 - sq eps) :=
      add_pos_of_pos_of_nonneg four_pos (sq_nonneg (2 - sq eps))
    have hDenIQNe : (4 : F) + sq (2 - sq eps) ≠ 0 := ne_of_gt hDenIQPos
    have hPosOut := hMismatchedSolvePos X hG0 hG1 hG2 hG3 hPosIn hPosK
    have hNegOut := hMismatchedSolveNeg X hG0 hG1 hG2 hG3 hNegIn hNegK

    have hQuarterTwo : ∀ (A B : m144_Phasor2D F),
        m144_pScale (1 / 4) (m144_pAdd (m144_pAdd A B) (m144_pAdd A B)) =
        m144_pScale (1 / 2) (m144_pAdd A B) := by
      intro A B
      have hHalf : ∀ (z : F), (1 / 4) * ((z) + (z)) = (1 / 2) * z := by
        intro z
        have hTwo : z + z = 2 * z := by
          have h2 : (2 : F) = 1 + 1 := rfl
          rw [h2, add_mul, one_mul]
        have h4eq22 : (4 : F) = 2 * 2 := by
          show (1 + 1) + (1 + 1) = (1 + 1) * (1 + 1)
          rw [mul_add, mul_one]
        have h14x2 : ((1 : F) / 4) * 2 = (1 : F) / 2 := by
          apply (eq_div_iff_mul_eq two_ne_zero).mpr
          calc
            (2 : F) * (((1 : F) / 4) * 2) = ((2 : F) * 2) * ((1 : F) / 4) := by
              rw [← mul_assoc (2 : F) ((1 : F) / 4) 2, mul_comm ((2 : F) * ((1 : F) / 4)) 2, ← mul_assoc (2 : F) 2 ((1 : F) / 4)]
            _ = (4 : F) * ((1 : F) / 4) := by rw [← h4eq22]
            _ = 1 := mul_div_cancel_left (1 : F) four_ne_zero
        rw [hTwo, ← mul_assoc (1 / 4) 2 z, h14x2]
      apply m144_phasor_ext
      · dsimp only [m144_pScale, m144_pAdd]
        exact hHalf (A.re + B.re)
      · dsimp only [m144_pScale, m144_pAdd]
        exact hHalf (A.im + B.im)

    have hMulAddLeft : ∀ (a b y : m144_Phasor2D F),
        m144_pMul (m144_pAdd a b) y = m144_pAdd (m144_pMul a y) (m144_pMul b y) := by
      intro a b y
      apply m144_phasor_ext
      · dsimp only [m144_pMul, m144_pAdd]
        rw [add_mul, add_mul, sub_add_sub_comm]
      · dsimp only [m144_pMul, m144_pAdd]
        rw [add_mul, add_mul, add_add_add_comm]

    have hMulSubLeft : ∀ (a b y : m144_Phasor2D F),
        m144_pMul (m144_pSub a b) y = m144_pSub (m144_pMul a y) (m144_pMul b y) := by
      intro a b y
      apply m144_phasor_ext
      · dsimp only [m144_pMul, m144_pSub]
        rw [sub_mul, sub_mul]
        let p1 := a.re * y.re
        let p2 := b.re * y.re
        let q1 := a.im * y.im
        let q2 := b.im * y.im
        show (p1 - p2) - (q1 - q2) = (p1 - q1) - (p2 - q2)
        rw [sub_eq_add_neg (p1 - p2) (q1 - q2), neg_sub q1 q2]
        rw [sub_eq_add_neg p1 p2, sub_eq_add_neg q2 q1]
        rw [add_add_add_comm p1 (-p2) q2 (-q1)]
        rw [sub_eq_add_neg (p1 - q1) (p2 - q2), neg_sub p2 q2]
        rw [sub_eq_add_neg p1 q1, sub_eq_add_neg q2 p2]
        rw [add_add_add_comm p1 (-q1) q2 (-p2), add_comm (-p2) (-q1)]
      · dsimp only [m144_pMul, m144_pSub]
        rw [sub_mul, sub_mul, sub_add_sub_comm]

    have hAddNegAsSub : ∀ (a b : m144_Phasor2D F),
        m144_pAdd a (m144_pNeg b) = m144_pSub a b := by
      intro a b
      apply m144_phasor_ext
      · dsimp only [m144_pAdd, m144_pNeg, m144_pSub]
        exact (sub_eq_add_neg a.re b.re).symm
      · dsimp only [m144_pAdd, m144_pNeg, m144_pSub]
        exact (sub_eq_add_neg a.im b.im).symm

    have hProjPosNeg : m144_projPos Vout_neg =
        m144_pMul (m144_pScale (1 / 2) (m144_pSub (m144_Hneg (1 + eps)) (m144_Hneg (1 - eps)))) X := by
      dsimp only [m144_projPos]
      rw [hNegOut.1, hNegOut.2.1, hNegOut.2.2.1, hNegOut.2.2.2]
      rw [m144_pRot90_rot90, m144_pNeg_neg, m144_pRot90_neg, m144_pRot90_rot90, m144_pNeg_neg]
      rw [hQuarterTwo, hAddNegAsSub, ← hMulSubLeft, ← m144_pMul_scale_left]

    have hProjNegNeg : m144_projNeg Vout_neg =
        m144_pMul (m144_pScale (1 / 2) (m144_pAdd (m144_Hneg (1 + eps)) (m144_Hneg (1 - eps)))) X := by
      dsimp only [m144_projNeg]
      rw [hNegOut.1, hNegOut.2.1, hNegOut.2.2.1, hNegOut.2.2.2]
      rw [m144_pRot90_rot90, m144_pNeg_neg, m144_pNeg_neg, m144_pRot90_neg, m144_pRot90_rot90, m144_pNeg_neg]
      rw [hQuarterTwo, ← hMulAddLeft, ← m144_pMul_scale_left]

    have hProjPosPos : m144_projPos Vout_pos =
        m144_pMul (m144_pScale (1 / 2) (m144_pAdd (m144_Hpos (1 + eps)) (m144_Hpos (1 - eps)))) X := by
      dsimp only [m144_projPos]
      rw [hPosOut.1, hPosOut.2.1, hPosOut.2.2.1, hPosOut.2.2.2]
      rw [m144_pRot90_neg, m144_pRot90_rot90, m144_pNeg_neg, m144_pNeg_neg]
      rw [hQuarterTwo, ← hMulAddLeft, ← m144_pMul_scale_left]

    -- Use common complex denominator d_iq = d_p * d_m = { re := sq eps, im := 2 }
    let dp : m144_Phasor2D F := { re := 1, im := 1 + eps }
    let dm : m144_Phasor2D F := { re := 1, im := 1 - eps }
    let diq : m144_Phasor2D F := m144_pMul dp dm
    have hMulComm : ∀ (a b : m144_Phasor2D F), m144_pMul a b = m144_pMul b a := by
      intro a b
      apply m144_phasor_ext
      · dsimp only [m144_pMul]
        rw [mul_comm a.re b.re, mul_comm a.im b.im]
      · dsimp only [m144_pMul]
        rw [mul_comm a.re b.im, mul_comm a.im b.re, add_comm]

    have hDiqVal : diq = { re := sq eps, im := 2 } := by
      apply m144_phasor_ext
      · dsimp only [diq, m144_pMul, dp, dm]
        rw [mul_one, mul_comm (1 + eps) (1 - eps), m144_diff_sq_factor 1 eps]
        have hSq1 : sq (1 : F) = 1 := mul_one 1
        rw [hSq1, sub_eq_add_neg 1 (1 - sq eps), neg_sub, sub_eq_add_neg (sq eps) 1]
        rw [add_comm 1 (sq eps + -1), add_assoc (sq eps) (-1) 1, neg_add_cancel, add_zero]
      · dsimp only [diq, m144_pMul, dp, dm]
        rw [one_mul, mul_one, sub_eq_add_neg 1 eps, add_add_add_comm 1 (-eps) 1 eps]
        rw [neg_add_cancel, add_zero]
        exact rfl

    have hDiqNormNe : m144_normSq diq ≠ 0 := by
      rw [hDiqVal]
      dsimp only [m144_normSq]
      have h4pos : (0 : F) < sq (2 : F) := sq_pos_of_ne_zero two_ne_zero
      exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg (sq eps)) h4pos)

    have hClear1ju : ∀ (u c : F),
        m144_pMul { re := 1, im := u } (m144_pScale c (m144_inv1ju u)) = { re := c, im := 0 } := by
      intro u c
      have hDenNe : (1 : F) + sq u ≠ 0 := m144_one_plus_sq_ne_zero u
      rw [m144_pMul_scale_right, m144_pMul_scale_left]
      have hUnit : m144_pMul { re := 1, im := u } (m144_inv1ju u) = m144_pOne := by
        have hInvEq : m144_inv1ju u = m144_pInv { re := 1, im := u } := by
          dsimp only [m144_inv1ju, m144_pInv, m144_normSq, sq]
          rw [mul_one]
        have hNormNe : m144_normSq ({ re := 1, im := u } : m144_Phasor2D F) ≠ 0 := by
          dsimp only [m144_normSq, sq]
          rw [mul_one]
          exact hDenNe
        rw [hMulComm { re := 1, im := u } (m144_inv1ju u), hInvEq]
        have h := m144_pMul_pInv_left hNormNe m144_pOne
        have hOneR : m144_pMul ({ re := 1, im := u } : m144_Phasor2D F) m144_pOne = { re := 1, im := u } := by
          apply m144_phasor_ext
          · dsimp only [m144_pMul, m144_pOne]
            rw [mul_one, mul_zero, sub_zero]
          · dsimp only [m144_pMul, m144_pOne]
            rw [mul_zero, mul_one, zero_add]
        rw [hOneR] at h
        exact h
      rw [hUnit]
      apply m144_phasor_ext
      · dsimp only [m144_pScale, m144_pOne]
        exact mul_one c
      · dsimp only [m144_pScale, m144_pOne]
        exact mul_zero c

    have hRealLeft : ∀ (c : F) (z : m144_Phasor2D F),
        m144_pMul { re := c, im := 0 } z = m144_pScale c z := by
      intro c z
      apply m144_phasor_ext
      · dsimp only [m144_pMul, m144_pScale]
        rw [zero_mul, sub_zero]
      · dsimp only [m144_pMul, m144_pScale]
        rw [zero_mul, add_zero]

    have hMulAddRight : ∀ (a x y : m144_Phasor2D F),
        m144_pMul a (m144_pAdd x y) = m144_pAdd (m144_pMul a x) (m144_pMul a y) := by
      intro a x y
      rw [hMulComm a (m144_pAdd x y), hMulAddLeft, hMulComm x a, hMulComm y a]

    have hMulSubRight : ∀ (a x y : m144_Phasor2D F),
        m144_pMul a (m144_pSub x y) = m144_pSub (m144_pMul a x) (m144_pMul a y) := by
      intro a x y
      rw [hMulComm a (m144_pSub x y), hMulSubLeft, hMulComm x a, hMulComm y a]

    have hDiqHnP : m144_pMul diq (m144_Hneg (1 + eps)) = m144_pScale (-eps) dm := by
      dsimp only [diq]
      rw [hMulComm dp dm, m144_pMul_assoc dm dp (m144_Hneg (1 + eps))]
      rw [m144_Hneg_eq_scale_inv1ju (1 + eps)]
      have h1m : (1 : F) - (1 + eps) = -eps := by
        rw [sub_eq_add_neg 1 (1 + eps), neg_add, ← add_assoc 1 (-1) (-eps), add_neg_cancel, zero_add]
      rw [h1m]
      dsimp only [dp]
      rw [hClear1ju (1 + eps) (-eps), hMulComm dm _, hRealLeft]

    have hDiqHnM : m144_pMul diq (m144_Hneg (1 - eps)) = m144_pScale eps dp := by
      dsimp only [diq]
      rw [m144_pMul_assoc dp dm (m144_Hneg (1 - eps))]
      rw [m144_Hneg_eq_scale_inv1ju (1 - eps)]
      have h1m : (1 : F) - (1 - eps) = eps := by
        rw [sub_eq_add_neg 1 (1 - eps), neg_sub, sub_eq_add_neg eps 1]
        rw [add_comm 1 (eps + -1), add_assoc eps (-1) 1, neg_add_cancel, add_zero]
      rw [h1m]
      dsimp only [dm]
      rw [hClear1ju (1 - eps) eps, hMulComm dp _, hRealLeft]

    have hDiqHpP : m144_pMul diq (m144_Hpos (1 + eps)) = m144_pScale (2 + eps) dm := by
      dsimp only [diq]
      rw [hMulComm dp dm, m144_pMul_assoc dm dp (m144_Hpos (1 + eps))]
      rw [m144_Hpos_eq_scale_inv1ju (1 + eps)]
      have h1p : (1 : F) + (1 + eps) = 2 + eps := by
        rw [← add_assoc 1 1 eps]
        exact rfl
      rw [h1p]
      dsimp only [dp]
      rw [hClear1ju (1 + eps) (2 + eps), hMulComm dm _, hRealLeft]

    have hDiqHpM : m144_pMul diq (m144_Hpos (1 - eps)) = m144_pScale (2 - eps) dp := by
      dsimp only [diq]
      rw [m144_pMul_assoc dp dm (m144_Hpos (1 - eps))]
      rw [m144_Hpos_eq_scale_inv1ju (1 - eps)]
      have h1p : (1 : F) + (1 - eps) = 2 - eps := by
        rw [sub_eq_add_neg 1 eps, ← add_assoc 1 1 (-eps), ← sub_eq_add_neg]
        exact rfl
      rw [h1p]
      dsimp only [dm]
      rw [hClear1ju (1 - eps) (2 - eps), hMulComm dp _, hRealLeft]

    have hHalfDouble : ∀ (z : F), (1 / 2) * (z + z) = z := by
      intro z
      have hTwo : z + z = 2 * z := by
        have h2 : (2 : F) = 1 + 1 := rfl
        rw [h2, add_mul, one_mul]
      rw [hTwo, ← mul_assoc (1 / 2) 2 z, div_mul_cancel 1 two_ne_zero, one_mul]

    have hOpPosNeg :
        m144_pMul diq (m144_pScale (1 / 2) (m144_pSub (m144_Hneg (1 + eps)) (m144_Hneg (1 - eps)))) =
        { re := -eps, im := -eps } := by
      rw [m144_pMul_scale_right, m144_pMul_scale_left, hMulSubRight, hDiqHnP, hDiqHnM]
      apply m144_phasor_ext
      · dsimp only [m144_pScale, m144_pSub, dm, dp]
        rw [mul_one, mul_one, sub_eq_add_neg (-eps) eps, hHalfDouble (-eps)]
      · dsimp only [m144_pScale, m144_pSub, dm, dp]
        rw [mul_sub (-eps) 1 eps, mul_add eps 1 eps, mul_one, mul_one, neg_mul]
        rw [sub_eq_add_neg (-eps - -(eps * eps)) (eps + eps * eps), neg_add]
        rw [sub_eq_add_neg (-eps) (-(eps * eps)), neg_neg]
        rw [add_add_add_comm (-eps) (eps * eps) (-eps) (-(eps * eps))]
        rw [add_neg_cancel (eps * eps), add_zero, hHalfDouble (-eps)]

    have hOpNegNeg :
        m144_pMul diq (m144_pScale (1 / 2) (m144_pAdd (m144_Hneg (1 + eps)) (m144_Hneg (1 - eps)))) =
        { re := 0, im := sq eps } := by
      rw [m144_pMul_scale_right, m144_pMul_scale_left, hMulAddRight, hDiqHnP, hDiqHnM]
      apply m144_phasor_ext
      · dsimp only [m144_pScale, m144_pAdd, dm, dp]
        rw [mul_one, mul_one, neg_add_cancel, mul_zero]
      · dsimp only [m144_pScale, m144_pAdd, dm, dp, sq]
        rw [mul_sub (-eps) 1 eps, mul_add eps 1 eps, mul_one, mul_one, neg_mul]
        rw [sub_eq_add_neg (-eps) (-(eps * eps)), neg_neg]
        rw [add_add_add_comm (-eps) (eps * eps) eps (eps * eps)]
        rw [neg_add_cancel eps, zero_add, hHalfDouble (eps * eps)]

    have hOpPosPos :
        m144_pMul diq (m144_pScale (1 / 2) (m144_pAdd (m144_Hpos (1 + eps)) (m144_Hpos (1 - eps)))) =
        { re := 2, im := 2 - sq eps } := by
      rw [m144_pMul_scale_right, m144_pMul_scale_left, hMulAddRight, hDiqHpP, hDiqHpM]
      apply m144_phasor_ext
      · dsimp only [m144_pScale, m144_pAdd, dm, dp]
        rw [mul_one, mul_one, sub_eq_add_neg 2 eps, add_add_add_comm 2 eps 2 (-eps)]
        rw [add_neg_cancel eps, add_zero, hHalfDouble 2]
      · dsimp only [m144_pScale, m144_pAdd, dm, dp, sq]
        have hSumIm : (2 + eps) * (1 - eps) + (2 - eps) * (1 + eps) =
            (2 - eps * eps) + (2 - eps * eps) := by
          rw [mul_sub (2 + eps) 1 eps, mul_add (2 - eps) 1 eps, mul_one, mul_one]
          rw [add_mul 2 eps eps, sub_mul 2 eps eps]
          rw [sub_eq_add_neg (2 + eps) (2 * eps + eps * eps), neg_add]
          rw [sub_eq_add_neg 2 eps, sub_eq_add_neg (2 * eps) (eps * eps)]
          rw [add_add_add_comm (2 + eps) (-(2 * eps) + -(eps * eps)) (2 + -eps) (2 * eps + -(eps * eps))]
          rw [add_add_add_comm 2 eps 2 (-eps), add_neg_cancel eps, add_zero]
          rw [add_add_add_comm (-(2 * eps)) (-(eps * eps)) (2 * eps) (-(eps * eps))]
          rw [neg_add_cancel (2 * eps), zero_add]
          rw [add_add_add_comm 2 2 (-(eps * eps)) (-(eps * eps)), ← sub_eq_add_neg]
        rw [hSumIm, hHalfDouble (2 - eps * eps)]

    let K_iq := m144_normSq diq * m144_normSq X
    have hKiqNe : K_iq ≠ 0 := mul_ne_zero hDiqNormNe hXne

    have hNormPosNeg : m144_normSq diq * m144_normSq (m144_projPos Vout_neg) =
        (2 * sq eps) * m144_normSq X := by
      rw [hProjPosNeg, ← m144_brahmagupta_normSq_mul diq _, ← m144_pMul_assoc, hOpPosNeg]
      rw [m144_brahmagupta_normSq_mul]
      dsimp only [m144_normSq]
      rw [m144_sq_neg]
      have hTwoSq : sq eps + sq eps = 2 * sq eps := by
        have hTwo : (2 : F) = 1 + 1 := rfl
        rw [hTwo, add_mul, one_mul]
      rw [hTwoSq]

    have hNormNegNeg : m144_normSq diq * m144_normSq (m144_projNeg Vout_neg) =
        sq (sq eps) * m144_normSq X := by
      rw [hProjNegNeg, ← m144_brahmagupta_normSq_mul diq _, ← m144_pMul_assoc, hOpNegNeg]
      rw [m144_brahmagupta_normSq_mul]
      dsimp only [m144_normSq]
      rw [m144_sq_eq_zero_iff.mpr rfl, zero_add]

    have hNormPosPos : m144_normSq diq * m144_normSq (m144_projPos Vout_pos) =
        (4 + sq (2 - sq eps)) * m144_normSq X := by
      rw [hProjPosPos, ← m144_brahmagupta_normSq_mul diq _, ← m144_pMul_assoc, hOpPosPos]
      rw [m144_brahmagupta_normSq_mul]
      dsimp only [m144_normSq]
      have hSq2 : sq (2 : F) = 4 := by
        show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
        rw [mul_add, mul_one]
      rw [hSq2]

    have hDenProjNe : m144_normSq (m144_projPos Vout_pos) ≠ 0 := by
      intro h0
      have hZ : (4 + sq (2 - sq eps)) * m144_normSq X = 0 := by
        rw [← hNormPosPos, h0, mul_zero]
      exact mul_ne_zero hDenIQNe hXne hZ

    have hRatio1 : m144_normSq (m144_projPos Vout_neg) / m144_normSq (m144_projPos Vout_pos) =
        (2 * sq eps) / (4 + sq (2 - sq eps)) := by
      apply Eq.symm
      apply (eq_div_iff_mul_eq hDenProjNe).mpr
      apply eq_of_mul_right_cancel hDiqNormNe
      calc
        (m144_normSq (m144_projPos Vout_pos) * ((2 * sq eps) / (4 + sq (2 - sq eps)))) * m144_normSq diq
          = (m144_normSq diq * m144_normSq (m144_projPos Vout_pos)) * ((2 * sq eps) / (4 + sq (2 - sq eps))) := by
              rw [mul_comm _ (m144_normSq diq), ← mul_assoc]
        _ = ((4 + sq (2 - sq eps)) * ((2 * sq eps) / (4 + sq (2 - sq eps)))) * m144_normSq X := by
              rw [hNormPosPos, mul_assoc (4 + sq (2 - sq eps)) (m144_normSq X) _,
                  mul_comm (m144_normSq X) _, ← mul_assoc]
        _ = (2 * sq eps) * m144_normSq X := by rw [mul_div_cancel_left _ hDenIQNe]
        _ = m144_normSq diq * m144_normSq (m144_projPos Vout_neg) := hNormPosNeg.symm
        _ = m144_normSq (m144_projPos Vout_neg) * m144_normSq diq := mul_comm _ _

    have hRatio2 : m144_normSq (m144_projNeg Vout_neg) / m144_normSq (m144_projPos Vout_pos) =
        sq (sq eps) / (4 + sq (2 - sq eps)) := by
      apply Eq.symm
      apply (eq_div_iff_mul_eq hDenProjNe).mpr
      apply eq_of_mul_right_cancel hDiqNormNe
      calc
        (m144_normSq (m144_projPos Vout_pos) * (sq (sq eps) / (4 + sq (2 - sq eps)))) * m144_normSq diq
          = (m144_normSq diq * m144_normSq (m144_projPos Vout_pos)) * (sq (sq eps) / (4 + sq (2 - sq eps))) := by
              rw [mul_comm _ (m144_normSq diq), ← mul_assoc]
        _ = ((4 + sq (2 - sq eps)) * (sq (sq eps) / (4 + sq (2 - sq eps)))) * m144_normSq X := by
              rw [hNormPosPos, mul_assoc (4 + sq (2 - sq eps)) (m144_normSq X) _,
                  mul_comm (m144_normSq X) _, ← mul_assoc]
        _ = sq (sq eps) * m144_normSq X := by rw [mul_div_cancel_left _ hDenIQNe]
        _ = m144_normSq diq * m144_normSq (m144_projNeg Vout_neg) := hNormNegNeg.symm
        _ = m144_normSq (m144_projNeg Vout_neg) * m144_normSq diq := mul_comm _ _

    exact ⟨hDenIQPos, hRatio1, hRatio2⟩

  exact ⟨hPartA, hPartCommonMode, hPartIQ⟩

-- ============================================================================
-- THEOREM 12: LOW-IF SDR RECEIVER RATIONAL MASTER WITNESS (MATCHING NGSPICE-39)
-- ============================================================================
theorem m144_low_if_sdr_receiver_rational_master_witness
    {F : Type u} [OrderedField F] :
    let eps1pct : F := (1 : F) / (m144_natF 10 * m144_natF 10)
    let wTest : F := m144_natF 6 / m144_natF 5
    let p1 : F := m144_natF 21 / m144_natF 20
    let p2 : F := m144_natF 7 / m144_natF 5
    let p3 : F := m144_natF 19 / m144_natF 10
    m144_normSq (m144_Hpos (1 : F)) = 2 ∧
    m144_Hneg (1 : F) = m144_pZero ∧
    m144_twoStageLeak (2 : F) 1 4 = (1 : F) / m144_natF 81 ∧
    m144_threeStageLeak wTest p1 p2 p3 =
      sq (m144_natF 7 / ((m144_natF 15 * m144_natF 13) * m144_natF 31)) ∧
    sq (eps1pct / (2 - eps1pct)) =
      (1 : F) / sq (2 * (m144_natF 10 * m144_natF 10) - 1) := by
  let eps1pct : F := (1 : F) / (m144_natF 10 * m144_natF 10)
  let wTest : F := m144_natF 6 / m144_natF 5
  let p1 : F := m144_natF 21 / m144_natF 20
  let p2 : F := m144_natF 7 / m144_natF 5
  let p3 : F := m144_natF 19 / m144_natF 10

  have hPosGain1 : m144_normSq (m144_Hpos (1 : F)) = 2 := by
    rw [m144_normSq_Hpos]
    have hTwo : (1 : F) + 1 = 2 := rfl
    have hSq1 : sq (1 : F) = 1 := mul_one 1
    rw [hSq1, hTwo]
    dsimp only [sq]
    exact mul_div_cancel_right 2 two_ne_zero

  have hNegNull1 : m144_Hneg (1 : F) = m144_pZero :=
    (m144_emergent_single_stage_sequence_asymmetric_transfer (G := 1) (wC := 1) (u := 1)
      OrderedField.zero_lt_one (mul_one 1).symm).2.2.1

  have hTwoStage14 : m144_twoStageLeak (2 : F) 1 4 = (1 : F) / m144_natF 81 := by
    have h := (m144_two_stage_geometric_mean_broadband_dominance (w1 := (1 : F))
      OrderedField.zero_lt_one).2.2.1
    rw [mul_one, mul_one] at h
    exact h

  have h5Ne : (m144_natF 5 : F) ≠ 0 := ne_of_gt (m144_natF_succ_pos 4)
  have h10Ne : (m144_natF 10 : F) ≠ 0 := ne_of_gt (m144_natF_succ_pos 9)
  have h13Ne : (m144_natF 13 : F) ≠ 0 := ne_of_gt (m144_natF_succ_pos 12)
  have h15Ne : (m144_natF 15 : F) ≠ 0 := ne_of_gt (m144_natF_succ_pos 14)
  have h20Ne : (m144_natF 20 : F) ≠ 0 := ne_of_gt (m144_natF_succ_pos 19)
  have h31Ne : (m144_natF 31 : F) ≠ 0 := ne_of_gt (m144_natF_succ_pos 30)

  have h6ov5_eq_24ov20 : (m144_natF 6 : F) / m144_natF 5 = m144_natF 24 / m144_natF 20 := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq h5Ne).mpr
    apply eq_of_mul_right_cancel h20Ne
    calc
      (m144_natF 5 * (m144_natF 24 / m144_natF 20)) * m144_natF 20
        = m144_natF 5 * ((m144_natF 24 / m144_natF 20) * m144_natF 20) := mul_assoc _ _ _
      _ = m144_natF 5 * m144_natF 24 := by rw [div_mul_cancel _ h20Ne]
      _ = m144_natF 6 * m144_natF 20 := by rw [← m144_natF_mul 5 24, ← m144_natF_mul 6 20]

  have h6ov5_eq_12ov10 : (m144_natF 6 : F) / m144_natF 5 = m144_natF 12 / m144_natF 10 := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq h5Ne).mpr
    apply eq_of_mul_right_cancel h10Ne
    calc
      (m144_natF 5 * (m144_natF 12 / m144_natF 10)) * m144_natF 10
        = m144_natF 5 * ((m144_natF 12 / m144_natF 10) * m144_natF 10) := mul_assoc _ _ _
      _ = m144_natF 5 * m144_natF 12 := by rw [div_mul_cancel _ h10Ne]
      _ = m144_natF 6 * m144_natF 10 := by rw [← m144_natF_mul 5 12, ← m144_natF_mul 6 10]

  have hF1 : sq ((wTest - p1) / (wTest + p1)) = sq ((1 : F) / m144_natF 15) := by
    dsimp only [wTest, p1]
    rw [h6ov5_eq_24ov20, m144_sub_div_same, m144_add_div_same]
    have hSub24 : (m144_natF 24 : F) - m144_natF 21 = m144_natF 3 := by
      have hA : (m144_natF 24 : F) = m144_natF 3 + m144_natF 21 := m144_natF_add 3 21
      rw [hA, add_sub_cancel]
    have hAdd24 : (m144_natF 24 : F) + m144_natF 21 = m144_natF 45 :=
      (m144_natF_add 24 21).symm
    have h45Ne : (m144_natF 45 : F) ≠ 0 := ne_of_gt (m144_natF_succ_pos 44)
    rw [hSub24, hAdd24, m144_div_div_cancel_denom _ h45Ne h20Ne]
    have h3ov45 : (m144_natF 3 : F) / m144_natF 45 = (1 : F) / m144_natF 15 := by
      apply Eq.symm
      apply (eq_div_iff_mul_eq h45Ne).mpr
      apply eq_of_mul_right_cancel h15Ne
      calc
        (m144_natF 45 * ((1 : F) / m144_natF 15)) * m144_natF 15
          = m144_natF 45 * (((1 : F) / m144_natF 15) * m144_natF 15) := mul_assoc _ _ _
        _ = m144_natF 45 * 1 := by rw [div_mul_cancel _ h15Ne]
        _ = m144_natF 45 := mul_one _
        _ = m144_natF 3 * m144_natF 15 := m144_natF_mul 3 15
    rw [h3ov45]

  have hF2 : sq ((wTest - p2) / (wTest + p2)) = sq ((1 : F) / m144_natF 13) := by
    rw [m144_sq_div_sub_comm wTest p2 (wTest + p2)]
    dsimp only [wTest, p2]
    rw [m144_sub_div_same, m144_add_div_same]
    have hSub7 : (m144_natF 7 : F) - m144_natF 6 = 1 := by
      have hA : (m144_natF 7 : F) = 1 + m144_natF 6 := by
        have h1 : (m144_natF 1 : F) = 1 := zero_add 1
        rw [← h1, ← m144_natF_add 1 6]
      rw [hA, add_sub_cancel]
    have hAdd7 : (m144_natF 6 : F) + m144_natF 7 = m144_natF 13 :=
      (m144_natF_add 6 7).symm
    rw [hSub7, hAdd7, m144_div_div_cancel_denom _ h13Ne h5Ne]

  have hF3 : sq ((wTest - p3) / (wTest + p3)) = sq ((m144_natF 7 : F) / m144_natF 31) := by
    rw [m144_sq_div_sub_comm wTest p3 (wTest + p3)]
    dsimp only [wTest, p3]
    rw [h6ov5_eq_12ov10, m144_sub_div_same, m144_add_div_same]
    have hSub19 : (m144_natF 19 : F) - m144_natF 12 = m144_natF 7 := by
      have hA : (m144_natF 19 : F) = m144_natF 7 + m144_natF 12 := m144_natF_add 7 12
      rw [hA, add_sub_cancel]
    have hAdd19 : (m144_natF 12 : F) + m144_natF 19 = m144_natF 31 :=
      (m144_natF_add 12 19).symm
    rw [hSub19, hAdd19, m144_div_div_cancel_denom _ h31Ne h10Ne]

  have hThreeStage :
      m144_threeStageLeak wTest p1 p2 p3 =
      sq (m144_natF 7 / ((m144_natF 15 * m144_natF 13) * m144_natF 31)) := by
    dsimp only [m144_threeStageLeak]
    rw [hF1, hF2, hF3, ← m144_sq_mul, ← m144_sq_mul]
    rw [m144_div_mul_div (1 : F) 1 h15Ne h13Ne, one_mul]
    rw [m144_div_mul_div (1 : F) (m144_natF 7) (mul_ne_zero h15Ne h13Ne) h31Ne, one_mul]

  have hMismatch1pct :
      sq (eps1pct / (2 - eps1pct)) =
      (1 : F) / sq (2 * (m144_natF 10 * m144_natF 10) - 1) := by
    let H := (m144_natF 10 : F) * m144_natF 10
    have hHPos : (0 : F) < H :=
      OrderedField.mul_pos (m144_natF_succ_pos 9) (m144_natF_succ_pos 9)
    have hHNe : H ≠ 0 := ne_of_gt hHPos
    have h1gt0 : (0 : F) < 1 := OrderedField.zero_lt_one
    have h10gt1 : (1 : F) < m144_natF 10 := by
      have hSplit : (m144_natF 10 : F) = (1 : F) + m144_natF 9 := by
        have h1 : (m144_natF 1 : F) = 1 := zero_add 1
        rw [← h1, ← m144_natF_add 1 9]
      apply lt_of_sub_pos
      rw [hSplit, add_comm (1 : F) (m144_natF 9), add_sub_cancel]
      exact m144_natF_succ_pos 8
    have h2Hgt1 : (1 : F) < 2 * H := by
      have hHgt1 : (1 : F) < H := by
        dsimp only [H]
        have h10Pos : (0 : F) < m144_natF 10 := m144_natF_succ_pos 9
        have hA : (1 : F) * 1 < m144_natF 10 * 1 := mul_lt_mul_of_pos_right h10gt1 h1gt0
        have hB : (m144_natF 10 : F) * 1 < m144_natF 10 * m144_natF 10 :=
          mul_lt_mul_of_pos_left h10gt1 h10Pos
        rw [one_mul] at hA
        exact OrderedField.lt_trans hA hB
      have h2H : 2 * H = H + H := by
        have hTwo : (2 : F) = 1 + 1 := rfl
        rw [hTwo, add_mul, one_mul]
      rw [h2H]
      exact OrderedField.lt_trans hHgt1 (lt_of_sub_pos (by rw [add_sub_cancel]; exact hHPos))
    have h2Hm1Ne : 2 * H - 1 ≠ 0 := ne_of_gt (sub_pos_of_lt h2Hgt1)
    have h2meNe : (2 : F) - eps1pct ≠ 0 := by
      have hId : (2 : F) - eps1pct = (2 * H - 1) / H := by
        dsimp only [eps1pct, H]
        apply (eq_div_iff_mul_eq hHNe).mpr
        rw [mul_sub, mul_comm H 2, mul_div_cancel_left 1 hHNe]
      rw [hId, div_eq_mul_inv]
      exact mul_ne_zero h2Hm1Ne (ne_of_gt (inv_pos hHPos))
    have hRatio : eps1pct / (2 - eps1pct) = (1 : F) / (2 * H - 1) := by
      apply Eq.symm
      apply (eq_div_iff_mul_eq h2meNe).mpr
      apply eq_of_mul_right_cancel hHNe
      have h2meH : (2 - eps1pct) * H = 2 * H - 1 := by
        dsimp only [eps1pct, H]
        rw [sub_mul, div_mul_cancel 1 hHNe]
      calc
        ((2 - eps1pct) * ((1 : F) / (2 * H - 1))) * H
          = ((2 - eps1pct) * H) * ((1 : F) / (2 * H - 1)) := by
              rw [mul_assoc (2 - eps1pct) _ H, mul_comm _ H, ← mul_assoc]
        _ = (2 * H - 1) * ((1 : F) / (2 * H - 1)) := by rw [h2meH]
        _ = 1 := mul_div_cancel_left 1 h2Hm1Ne
        _ = eps1pct * H := (div_mul_cancel 1 hHNe).symm
    rw [hRatio, m144_sq_div 1 h2Hm1Ne]
    have hSq1 : sq (1 : F) = 1 := mul_one 1
    rw [hSq1]

  exact ⟨hPosGain1, hNegNull1, hTwoStage14, hThreeStage, hMismatch1pct⟩

end M144PolyphaseRCChiralityImageRejectionModule
