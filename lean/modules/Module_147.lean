/-!
================================================================================
MODULE M147: EMERGENT MILLER VS BOOTSTRAP REACTANCE CROSSOVER, FINITE-GBW OP-AMP
FOLLOWER SYNTHETIC INDUCTANCE, PARASITIC NEGATIVE-RESISTANCE TRAP & EXACT
PASSIVE COMPENSATION
================================================================================
Constructed strictly bottom-up from raw KCL, Ohm's law, capacitive susceptance,
and 1-pole integrator op-amp branch primitives using real `(I, Q)` 2-tuple
phasors over an arbitrary `OrderedField F` (`Init`-only, zero external imports,
zero `simp`, zero `funext`, zero `propext`, zero `Quot.sound`, zero
`Classical.choice`, zero `sorryAx`, zero `OfNat` instances, zero postulated
passivity or stability decrees).
================================================================================
-/

section M147MillerGICFiniteGBWNegativeResistanceModule

structure m147_Phasor (F : Type u) where
  re : F
  im : F

def m147_pAdd {F : Type u} [OrderedField F] (z w : m147_Phasor F) : m147_Phasor F :=
  { re := z.re + w.re, im := z.im + w.im }

def m147_pSub {F : Type u} [OrderedField F] (z w : m147_Phasor F) : m147_Phasor F :=
  { re := z.re - w.re, im := z.im - w.im }

def m147_pScale {F : Type u} [OrderedField F] (c : F) (z : m147_Phasor F) : m147_Phasor F :=
  { re := c * z.re, im := c * z.im }

def m147_pMul {F : Type u} [OrderedField F] (z w : m147_Phasor F) : m147_Phasor F :=
  { re := z.re * w.re - z.im * w.im,
    im := z.re * w.im + z.im * w.re }

def m147_pNormSq {F : Type u} [OrderedField F] (z : m147_Phasor F) : F :=
  sq z.re + sq z.im

def m147_pDiv {F : Type u} [OrderedField F] (z w : m147_Phasor F) : m147_Phasor F :=
  { re := (z.re * w.re + z.im * w.im) / m147_pNormSq w,
    im := (z.im * w.re - z.re * w.im) / m147_pNormSq w }

def m147_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m147_natF k + 1

def m147_millerReq {F : Type u} [OrderedField F] (Ro A0 : F) : F :=
  Ro / (1 + A0)

def m147_millerCeq {F : Type u} [OrderedField F] (Cf A0 : F) : F :=
  (1 + A0) * Cf

def m147_millerZin {F : Type u} [OrderedField F] (Ro Cf A0 w : F) : m147_Phasor F :=
  { re := m147_millerReq Ro A0,
    im := -(1 / (w * m147_millerCeq Cf A0)) }

def m147_bootstrapSusceptance {F : Type u} [OrderedField F] (Cf K w : F) : F :=
  w * ((1 - K) * Cf)

def m147_bootstrapYin {F : Type u} [OrderedField F] (Cf K w : F) : m147_Phasor F :=
  { re := 0, im := m147_bootstrapSusceptance Cf K w }

def m147_followerZout {F : Type u} [OrderedField F] (Ro wt w : F) : m147_Phasor F :=
  { re := (Ro * sq w) / (sq wt + sq w),
    im := (Ro * w * wt) / (sq wt + sq w) }

def m147_followerSyntheticL {F : Type u} [OrderedField F] (Ro wt : F) : F :=
  Ro / wt

def m147_followerLagDen {F : Type u} [OrderedField F] (wt tau_in w : F) : F :=
  sq w + sq (sq w * tau_in - wt)

def m147_followerLagZout {F : Type u} [OrderedField F] (Ro wt tau_in w : F) : m147_Phasor F :=
  m147_pDiv
    { re := Ro * w, im := (Ro * w) * (w * tau_in) }
    { re := w, im := sq w * tau_in - wt }

def m147_followerLagZoutRe {F : Type u} [OrderedField F] (Ro wt tau_in w : F) : F :=
  (Ro * sq w * ((1 - wt * tau_in) + sq (w * tau_in))) / m147_followerLagDen wt tau_in w

def m147_sallenKeyDen {F : Type u} [OrderedField F] (R C K w : F) : m147_Phasor F :=
  { re := 1 - sq (w * (R * C)),
    im := (3 - K) * (w * (R * C)) }

def m147_antoniouGicL {F : Type u} [OrderedField F] (R1 R2 R3 C4 R5 : F) : F :=
  ((R1 * R3) * (R5 * C4)) / R2

def m147_antoniouGicZin {F : Type u} [OrderedField F] (R1 R2 R3 C4 R5 w : F) : m147_Phasor F :=
  { re := 0, im := w * m147_antoniouGicL R1 R2 R3 C4 R5 }

-- Private zero-axiom algebraic helpers (0 propext, 0 Classical.choice)
private theorem m147_phasor_ext {F : Type u} [OrderedField F]
    {a b : m147_Phasor F} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a with
  | mk ar ai =>
      cases b with
      | mk br bi =>
          dsimp only at hre him
          rw [hre, him]

private theorem m147_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m147_natF (a + b) : F) = m147_natF a + m147_natF b
  | 0 => by
      have h0 : (m147_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m147_natF (a + Nat.succ b) : F) = m147_natF (a + b) + 1 := rfl
      have hsb : (m147_natF (Nat.succ b) : F) = m147_natF b + 1 := rfl
      rw [hs, hsb, @m147_natF_add F _ a b, add_assoc]

private theorem m147_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m147_natF (a * b) : F) = m147_natF a * m147_natF b
  | 0 => by
      have h0 : (m147_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m147_natF (a * Nat.succ b) : F) = m147_natF (a * b + a) := rfl
      have hsb : (m147_natF (Nat.succ b) : F) = m147_natF b + 1 := rfl
      rw [hm, @m147_natF_add F _ (a * b) a, @m147_natF_mul F _ a b, hsb, mul_add, mul_one]

private theorem m147_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m147_natF (Nat.succ k)
  | 0 => by
      have h1 : (m147_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m147_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m147_pos_mul_pos {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a * b :=
  OrderedField.mul_pos ha hb

private theorem m147_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := by rw [mul_mul_mul_comm]
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m147_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  dsimp only [sq]
  exact m147_div_mul_div a a hb hb

private theorem m147_pos_of_mul_pos_left {F : Type u} [OrderedField F]
    {c x : F} (hc : (0 : F) < c) (hcx : (0 : F) < c * x) : (0 : F) < x := by
  have hmul : (0 : F) < inv c * (c * x) := m147_pos_mul_pos (inv_pos hc) hcx
  rw [← mul_assoc, inv_mul_cancel (ne_of_gt hc), one_mul] at hmul
  exact hmul

private theorem m147_neg_of_mul_neg_left {F : Type u} [OrderedField F]
    {c x : F} (hc : (0 : F) < c) (hcx : c * x < 0) : x < 0 := by
  have hpos : (0 : F) < -(c * x) := neg_pos_of_neg hcx
  rw [← mul_neg] at hpos
  have hnx : (0 : F) < -x := m147_pos_of_mul_pos_left hc hpos
  have h1 := OrderedField.add_lt_add_left hnx x
  rw [add_zero, add_neg_cancel] at h1
  exact h1

private theorem m147_mul_neg_of_pos_of_neg {F : Type u} [OrderedField F]
    {c x : F} (hc : (0 : F) < c) (hx : x < 0) : c * x < 0 := by
  have hmul : (0 : F) < c * (-x) := m147_pos_mul_pos hc (neg_pos_of_neg hx)
  rw [mul_neg] at hmul
  have h1 := OrderedField.add_lt_add_left hmul (c * x)
  rw [add_zero, add_neg_cancel] at h1
  exact h1

private theorem m147_pScale_cancel {F : Type u} [OrderedField F]
    {c : F} {a b : m147_Phasor F} (hc : c ≠ 0)
    (h : m147_pScale c a = m147_pScale c b) : a = b := by
  have hre : c * a.re = c * b.re := congrArg m147_Phasor.re h
  have him : c * a.im = c * b.im := congrArg m147_Phasor.im h
  apply m147_phasor_ext
  · apply eq_of_mul_right_cancel hc
    rw [mul_comm a.re c, hre, mul_comm]
  · apply eq_of_mul_right_cancel hc
    rw [mul_comm a.im c, him, mul_comm]

private theorem m147_pMul_pScale_right {F : Type u} [OrderedField F]
    (c : F) (a b : m147_Phasor F) :
    m147_pMul a (m147_pScale c b) = m147_pScale c (m147_pMul a b) := by
  apply m147_phasor_ext
  · dsimp only [m147_pMul, m147_pScale]
    rw [← mul_assoc a.re c b.re, mul_comm a.re c, mul_assoc c a.re b.re]
    rw [← mul_assoc a.im c b.im, mul_comm a.im c, mul_assoc c a.im b.im]
    rw [← mul_sub]
  · dsimp only [m147_pMul, m147_pScale]
    rw [← mul_assoc a.re c b.im, mul_comm a.re c, mul_assoc c a.re b.im]
    rw [← mul_assoc a.im c b.re, mul_comm a.im c, mul_assoc c a.im b.re]
    rw [← mul_add]

private theorem m147_pMul_pScale_left {F : Type u} [OrderedField F]
    (c : F) (a b : m147_Phasor F) :
    m147_pMul (m147_pScale c a) b = m147_pScale c (m147_pMul a b) := by
  apply m147_phasor_ext
  · dsimp only [m147_pMul, m147_pScale]
    rw [mul_assoc c a.re b.re, mul_assoc c a.im b.im, ← mul_sub]
  · dsimp only [m147_pMul, m147_pScale]
    rw [mul_assoc c a.re b.im, mul_assoc c a.im b.re, ← mul_add]

private theorem m147_pMul_assoc {F : Type u} [OrderedField F]
    (a b c : m147_Phasor F) :
    m147_pMul (m147_pMul a b) c = m147_pMul a (m147_pMul b c) := by
  apply m147_phasor_ext
  · dsimp only [m147_pMul]
    rw [sub_mul, add_mul, mul_sub, mul_add]
    rw [mul_assoc a.re b.re c.re, mul_assoc a.im b.im c.re, mul_assoc a.re b.im c.im, mul_assoc a.im b.re c.im]
    rw [sub_eq_add_neg ((a.re * (b.re * c.re)) - _) _, neg_add]
    rw [sub_eq_add_neg (a.re * (b.re * c.re)) (a.im * (b.im * c.re))]
    rw [add_add_add_comm]
    rw [← sub_eq_add_neg (a.re * (b.re * c.re)) (a.re * (b.im * c.im))]
    rw [add_comm (-(a.im * (b.im * c.re))) (-(a.im * (b.re * c.im)))]
    rw [← neg_add, ← sub_eq_add_neg]
  · dsimp only [m147_pMul]
    rw [sub_mul, add_mul, mul_add, mul_sub]
    rw [mul_assoc a.re b.re c.im, mul_assoc a.im b.im c.im, mul_assoc a.re b.im c.re, mul_assoc a.im b.re c.re]
    rw [sub_eq_add_neg (a.re * (b.re * c.im)) (a.im * (b.im * c.im))]
    rw [sub_eq_add_neg (a.im * (b.re * c.re)) (a.im * (b.im * c.im))]
    rw [add_add_add_comm]
    rw [add_comm (-(a.im * (b.im * c.im))) (a.im * (b.re * c.re))]

-- ============================================================================
-- THEOREM 1: CONSTRUCTIVE (I, Q) 2-TUPLE PHASOR DIVISION & CANCELLATION
-- ============================================================================
theorem m147_phasor_div_mul_identity {F : Type u} [OrderedField F]
    (z w : m147_Phasor F) (hw : (0 : F) < m147_pNormSq w) :
    m147_pMul (m147_pDiv z w) w = z ∧
    m147_pMul w (m147_pDiv z w) = z := by
  have hDne : m147_pNormSq w ≠ 0 := ne_of_gt hw
  have hComm : ∀ (a b : m147_Phasor F), m147_pMul a b = m147_pMul b a := by
    intro a b
    apply m147_phasor_ext
    · dsimp only [m147_pMul]
      rw [mul_comm a.re b.re, mul_comm a.im b.im]
    · dsimp only [m147_pMul]
      rw [mul_comm a.re b.im, mul_comm a.im b.re, add_comm]
  have hRight : m147_pMul (m147_pDiv z w) w = z := by
    apply m147_phasor_ext
    · dsimp only [m147_pMul, m147_pDiv]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      rw [mul_assoc (z.re * w.re + z.im * w.im) _ w.re, mul_comm (inv (m147_pNormSq w)) w.re, ← mul_assoc]
      rw [mul_assoc (z.im * w.re - z.re * w.im) _ w.im, mul_comm (inv (m147_pNormSq w)) w.im, ← mul_assoc]
      rw [← sub_mul, ← div_eq_mul_inv]
      apply Eq.symm
      apply (eq_div_iff_mul_eq hDne).mpr
      apply Eq.symm
      dsimp only [m147_pNormSq, sq]
      calc
        ((z.re * w.re + z.im * w.im) * w.re - (z.im * w.re - z.re * w.im) * w.im)
          = (z.re * (w.re * w.re) + (z.im * w.im) * w.re) -
              ((z.im * w.re) * w.im - z.re * (w.im * w.im)) := by
              rw [add_mul, sub_mul, mul_assoc z.re w.re w.re, mul_assoc z.re w.im w.im]
        _ = (z.re * (w.re * w.re) + (z.im * w.im) * w.re) -
              ((z.im * w.im) * w.re - z.re * (w.im * w.im)) := by
              have hSwap : (z.im * w.re) * w.im = (z.im * w.im) * w.re := by
                rw [mul_assoc z.im w.re w.im, mul_comm w.re w.im, ← mul_assoc]
              rw [hSwap]
        _ = z.re * (w.re * w.re) + z.re * (w.im * w.im) := by
              rw [sub_eq_add_neg (_ + _) (_ - _), sub_eq_add_neg ((z.im * w.im) * w.re) _]
              rw [neg_add, neg_neg, add_assoc (z.re * (w.re * w.re)) _ _, ← add_assoc ((z.im * w.im) * w.re) _ _, add_neg_cancel, zero_add]
        _ = (w.re * w.re + w.im * w.im) * z.re := by
              rw [← mul_add, mul_comm]
    · dsimp only [m147_pMul, m147_pDiv]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      rw [mul_assoc (z.re * w.re + z.im * w.im) _ w.im, mul_comm (inv (m147_pNormSq w)) w.im, ← mul_assoc]
      rw [mul_assoc (z.im * w.re - z.re * w.im) _ w.re, mul_comm (inv (m147_pNormSq w)) w.re, ← mul_assoc]
      rw [← add_mul, ← div_eq_mul_inv]
      apply Eq.symm
      apply (eq_div_iff_mul_eq hDne).mpr
      apply Eq.symm
      dsimp only [m147_pNormSq, sq]
      calc
        ((z.re * w.re + z.im * w.im) * w.im + (z.im * w.re - z.re * w.im) * w.re)
          = ((z.re * w.re) * w.im + z.im * (w.im * w.im)) +
              (z.im * (w.re * w.re) - (z.re * w.im) * w.re) := by
              rw [add_mul, sub_mul, mul_assoc z.im w.im w.im, mul_assoc z.im w.re w.re]
        _ = ((z.re * w.re) * w.im + z.im * (w.im * w.im)) +
              (z.im * (w.re * w.re) - (z.re * w.re) * w.im) := by
              have hSwap : (z.re * w.im) * w.re = (z.re * w.re) * w.im := by
                rw [mul_assoc z.re w.im w.re, mul_comm w.im w.re, ← mul_assoc]
              rw [hSwap]
        _ = z.im * (w.re * w.re) + z.im * (w.im * w.im) := by
              rw [sub_eq_add_neg (z.im * (w.re * w.re)) _]
              rw [add_comm ((z.re * w.re) * w.im) (z.im * (w.im * w.im))]
              rw [add_add_add_comm, add_neg_cancel, add_zero, add_comm]
        _ = (w.re * w.re + w.im * w.im) * z.im := by
              rw [← mul_add, mul_comm]
  exact ⟨hRight, (hComm w (m147_pDiv z w)).trans hRight⟩

-- ============================================================================
-- THEOREM 2: INVERTING MILLER CAPACITANCE & UNCONDITIONAL ALL-FREQ PASSIVITY
-- ============================================================================
theorem m147_inverting_miller_capacitance_unconditional_passivity {F : Type u} [OrderedField F]
    {Ro Cf A0 w : F} {Vin Vint Vout Iin : m147_Phasor F}
    (hRo : (0 : F) < Ro) (hCf : (0 : F) < Cf) (hA0 : (0 : F) < A0) (hw : (0 : F) < w)
    (hGain : Vint = m147_pScale (-A0) Vin)
    (hOutKCL : m147_pSub Vout Vint = m147_pScale Ro Iin)
    (hCapLaw : Iin = m147_pMul { re := 0, im := w * Cf } (m147_pSub Vin Vout)) :
    Vin = m147_pMul (m147_millerZin Ro Cf A0 w) Iin ∧
    (0 : F) < m147_millerReq Ro A0 ∧
    Cf < m147_millerCeq Cf A0 ∧
    m147_millerReq Ro A0 * m147_millerCeq Cf A0 = Ro * Cf ∧
    (0 : F) < (m147_millerZin Ro Cf A0 w).re ∧
    (m147_millerZin Ro Cf A0 w).im < 0 := by
  have h1pA0Pos : (0 : F) < 1 + A0 := add_pos OrderedField.zero_lt_one hA0
  have h1pA0Ne : 1 + A0 ≠ 0 := ne_of_gt h1pA0Pos
  have hCeqPos : (0 : F) < m147_millerCeq Cf A0 := m147_pos_mul_pos h1pA0Pos hCf
  have hwCeqPos : (0 : F) < w * m147_millerCeq Cf A0 := m147_pos_mul_pos hw hCeqPos
  have hwCeqNe : w * m147_millerCeq Cf A0 ≠ 0 := ne_of_gt hwCeqPos

  have hReqPos : (0 : F) < m147_millerReq Ro A0 := div_pos hRo h1pA0Pos
  have hCeqGt : Cf < m147_millerCeq Cf A0 := by
    dsimp only [m147_millerCeq]
    rw [add_mul, one_mul]
    apply lt_of_sub_pos
    rw [add_comm Cf (A0 * Cf), add_sub_cancel]
    exact m147_pos_mul_pos hA0 hCf
  have hTimeConst : m147_millerReq Ro A0 * m147_millerCeq Cf A0 = Ro * Cf := by
    dsimp only [m147_millerReq, m147_millerCeq]
    rw [← mul_assoc, div_mul_cancel _ h1pA0Ne]
  have hImNeg : (m147_millerZin Ro Cf A0 w).im < 0 := by
    dsimp only [m147_millerZin]
    have hPos : (0 : F) < 1 / (w * m147_millerCeq Cf A0) :=
      div_pos OrderedField.zero_lt_one hwCeqPos
    have h1 := OrderedField.add_lt_add_left hPos (-(1 / (w * m147_millerCeq Cf A0)))
    rw [add_zero, neg_add_cancel] at h1
    exact h1

  have hOutRe : Vout.re + A0 * Vin.re = Ro * Iin.re := by
    have h := congrArg m147_Phasor.re hOutKCL
    rw [hGain] at h
    dsimp only [m147_pSub, m147_pScale] at h
    rw [sub_eq_add_neg, neg_mul, neg_neg] at h
    exact h
  have hOutIm : Vout.im + A0 * Vin.im = Ro * Iin.im := by
    have h := congrArg m147_Phasor.im hOutKCL
    rw [hGain] at h
    dsimp only [m147_pSub, m147_pScale] at h
    rw [sub_eq_add_neg, neg_mul, neg_neg] at h
    exact h

  have hDiffRe : Vin.re - Vout.re = (1 + A0) * Vin.re - Ro * Iin.re := by
    calc
      Vin.re - Vout.re
        = (Vin.re + A0 * Vin.re) - (Vout.re + A0 * Vin.re) := by
            rw [sub_eq_add_neg (Vin.re + A0 * Vin.re) _, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
      _ = (1 + A0) * Vin.re - Ro * Iin.re := by
            rw [hOutRe, add_mul, one_mul]
  have hDiffIm : Vin.im - Vout.im = (1 + A0) * Vin.im - Ro * Iin.im := by
    calc
      Vin.im - Vout.im
        = (Vin.im + A0 * Vin.im) - (Vout.im + A0 * Vin.im) := by
            rw [sub_eq_add_neg (Vin.im + A0 * Vin.im) _, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
      _ = (1 + A0) * Vin.im - Ro * Iin.im := by
            rw [hOutIm, add_mul, one_mul]

  have hCapRe : Iin.re = -((w * Cf) * (Vin.im - Vout.im)) := by
    have h := congrArg m147_Phasor.re hCapLaw
    dsimp only [m147_pMul, m147_pSub] at h
    rw [zero_mul, sub_eq_add_neg, zero_add] at h
    exact h
  have hCapIm : Iin.im = (w * Cf) * (Vin.re - Vout.re) := by
    have h := congrArg m147_Phasor.im hCapLaw
    dsimp only [m147_pMul, m147_pSub] at h
    rw [zero_mul, zero_add] at h
    exact h

  have hPortLaw : Vin = m147_pMul (m147_millerZin Ro Cf A0 w) Iin := by
    have hDenRe : w * m147_millerCeq Cf A0 = (w * Cf) * (1 + A0) := by
      dsimp only [m147_millerCeq]
      rw [← mul_assoc w (1 + A0) Cf, mul_comm w (1 + A0), mul_assoc (1 + A0) w Cf, mul_comm (1 + A0) (w * Cf)]
    apply m147_phasor_ext
    · dsimp only [m147_pMul, m147_millerZin, m147_millerReq]
      rw [neg_mul, sub_eq_add_neg, neg_neg]
      apply eq_of_mul_right_cancel hwCeqNe
      rw [add_mul]
      have hT1 : ((Ro / (1 + A0)) * Iin.re) * (w * m147_millerCeq Cf A0) =
          (w * Cf) * (Ro * Iin.re) := by
        rw [hDenRe]
        calc
          ((Ro / (1 + A0)) * Iin.re) * ((w * Cf) * (1 + A0))
            = (((Ro / (1 + A0)) * (1 + A0)) * Iin.re) * (w * Cf) := by
                rw [mul_comm (w * Cf) (1 + A0), mul_mul_mul_comm (Ro / (1 + A0)) Iin.re (1 + A0) (w * Cf)]
                rw [← mul_assoc ((Ro / (1 + A0)) * (1 + A0)) Iin.re (w * Cf)]
          _ = (w * Cf) * (Ro * Iin.re) := by
                rw [div_mul_cancel _ h1pA0Ne, mul_comm]
      have hT2 : ((1 / (w * m147_millerCeq Cf A0)) * Iin.im) * (w * m147_millerCeq Cf A0) = Iin.im := by
        rw [mul_comm (1 / _) Iin.im, mul_assoc, div_mul_cancel _ hwCeqNe, mul_one]
      rw [hT1, hT2, hCapIm, hDiffRe, mul_sub]
      rw [add_comm ((w * Cf) * (Ro * Iin.re)) _, sub_add_cancel]
      rw [hDenRe, mul_comm Vin.re _, ← mul_assoc (w * Cf) (1 + A0) Vin.re]
    · dsimp only [m147_pMul, m147_millerZin, m147_millerReq]
      rw [neg_mul]
      apply eq_of_mul_right_cancel hwCeqNe
      rw [add_mul]
      have hT1 : ((Ro / (1 + A0)) * Iin.im) * (w * m147_millerCeq Cf A0) =
          (w * Cf) * (Ro * Iin.im) := by
        rw [hDenRe]
        calc
          ((Ro / (1 + A0)) * Iin.im) * ((w * Cf) * (1 + A0))
            = (((Ro / (1 + A0)) * (1 + A0)) * Iin.im) * (w * Cf) := by
                rw [mul_comm (w * Cf) (1 + A0), mul_mul_mul_comm (Ro / (1 + A0)) Iin.im (1 + A0) (w * Cf)]
                rw [← mul_assoc ((Ro / (1 + A0)) * (1 + A0)) Iin.im (w * Cf)]
          _ = (w * Cf) * (Ro * Iin.im) := by
                rw [div_mul_cancel _ h1pA0Ne, mul_comm]
      have hT2 : (-((1 / (w * m147_millerCeq Cf A0)) * Iin.re)) * (w * m147_millerCeq Cf A0) = -Iin.re := by
        rw [neg_mul, mul_comm (1 / _) Iin.re, mul_assoc, div_mul_cancel _ hwCeqNe, mul_one]
      rw [hT1, hT2, hCapRe, neg_neg, hDiffIm, mul_sub]
      rw [add_comm ((w * Cf) * (Ro * Iin.im)) _, sub_add_cancel]
      rw [hDenRe, mul_comm Vin.im _, ← mul_assoc (w * Cf) (1 + A0) Vin.im]

  exact ⟨hPortLaw, hReqPos, hCeqGt, hTimeConst, hReqPos, hImNeg⟩

-- ============================================================================
-- THEOREM 3: NON-INVERTING BOOTSTRAP NEGATIVE-CAPACITANCE CROSSOVER TRICHOTOMY
-- ============================================================================
theorem m147_noninverting_bootstrap_negative_capacitance_crossover_iff {F : Type u} [OrderedField F]
    {Cf K w : F} {Vin Vout Iin : m147_Phasor F}
    (hCf : (0 : F) < Cf) (hw : (0 : F) < w)
    (hGain : Vout = m147_pScale K Vin)
    (hCapLaw : Iin = m147_pMul { re := 0, im := w * Cf } (m147_pSub Vin Vout)) :
    Iin = m147_pMul (m147_bootstrapYin Cf K w) Vin ∧
    ((0 : F) < m147_bootstrapSusceptance Cf K w ↔ K < 1) ∧
    (m147_bootstrapSusceptance Cf K w = 0 ↔ K = 1) ∧
    (m147_bootstrapSusceptance Cf K w < 0 ↔ (1 : F) < K) := by
  have hSubScale : m147_pSub Vin Vout = m147_pScale (1 - K) Vin := by
    rw [hGain]
    apply m147_phasor_ext
    · dsimp only [m147_pSub, m147_pScale]
      rw [sub_mul, one_mul]
    · dsimp only [m147_pSub, m147_pScale]
      rw [sub_mul, one_mul]
  have hPort : Iin = m147_pMul (m147_bootstrapYin Cf K w) Vin := by
    rw [hCapLaw, hSubScale]
    apply m147_phasor_ext
    · dsimp only [m147_pMul, m147_pScale, m147_bootstrapYin, m147_bootstrapSusceptance]
      rw [zero_mul, zero_mul]
      have hRearr : (w * Cf) * ((1 - K) * Vin.im) = (w * ((1 - K) * Cf)) * Vin.im := by
        rw [← mul_assoc (w * Cf) (1 - K) Vin.im, mul_assoc w Cf (1 - K), mul_comm Cf (1 - K)]
      rw [hRearr]
    · dsimp only [m147_pMul, m147_pScale, m147_bootstrapYin, m147_bootstrapSusceptance]
      rw [zero_mul, zero_mul, zero_add, zero_add]
      rw [← mul_assoc (w * Cf) (1 - K) Vin.re, mul_assoc w Cf (1 - K), mul_comm Cf (1 - K)]

  have hwCfPos : (0 : F) < w * Cf := m147_pos_mul_pos hw hCf
  have hwCfNe : w * Cf ≠ 0 := ne_of_gt hwCfPos
  have hFact : m147_bootstrapSusceptance Cf K w = (w * Cf) * (1 - K) := by
    dsimp only [m147_bootstrapSusceptance]
    rw [mul_comm (1 - K) Cf, ← mul_assoc]

  have hPosIff : (0 : F) < m147_bootstrapSusceptance Cf K w ↔ K < 1 := by
    rw [hFact]
    constructor
    · intro h
      exact lt_of_sub_pos (m147_pos_of_mul_pos_left hwCfPos h)
    · intro h
      exact m147_pos_mul_pos hwCfPos (sub_pos_of_lt h)

  have hZeroIff : m147_bootstrapSusceptance Cf K w = 0 ↔ K = 1 := by
    rw [hFact]
    constructor
    · intro h0
      have h1mK : 1 - K = 0 := by
        apply eq_of_mul_right_cancel hwCfNe
        rw [mul_comm, h0, zero_mul]
      exact Eq.symm (sub_eq_zero_iff.mp h1mK)
    · intro hK1
      rw [hK1, sub_self, mul_zero]

  have hNegIff : m147_bootstrapSusceptance Cf K w < 0 ↔ (1 : F) < K := by
    rw [hFact]
    constructor
    · intro hNeg
      have h1mKNeg : 1 - K < 0 := m147_neg_of_mul_neg_left hwCfPos hNeg
      have hPos : (0 : F) < -(1 - K) := neg_pos_of_neg h1mKNeg
      rw [neg_sub] at hPos
      exact lt_of_sub_pos hPos
    · intro h1LtK
      have hPos : (0 : F) < K - 1 := sub_pos_of_lt h1LtK
      rw [← neg_sub 1 K] at hPos
      have h1 := OrderedField.add_lt_add_left hPos (1 - K)
      rw [add_zero, add_neg_cancel] at h1
      exact m147_mul_neg_of_pos_of_neg hwCfPos h1

  exact ⟨hPort, hPosIff, hZeroIff, hNegIff⟩

-- ============================================================================
-- THEOREM 4: MILLER VS BOOTSTRAP SIGN-FLIP DUALITY AT EQUAL GAIN MAGNITUDE
-- ============================================================================
theorem m147_miller_vs_bootstrap_reactance_duality {F : Type u} [OrderedField F]
    {Cf G w : F} (hCf : (0 : F) < Cf) (hG : (1 : F) < G) (hw : (0 : F) < w) :
    Cf < m147_millerCeq Cf G ∧
    m147_bootstrapSusceptance Cf G w < 0 ∧
    m147_millerCeq Cf G + (1 - G) * Cf = 2 * Cf := by
  have hGpos : (0 : F) < G := OrderedField.lt_trans OrderedField.zero_lt_one hG
  have hMilGt : Cf < m147_millerCeq Cf G := by
    dsimp only [m147_millerCeq]
    rw [add_mul, one_mul]
    apply lt_of_sub_pos
    rw [add_comm Cf (G * Cf), add_sub_cancel]
    exact m147_pos_mul_pos hGpos hCf
  have hBootNeg : m147_bootstrapSusceptance Cf G w < 0 := by
    dsimp only [m147_bootstrapSusceptance]
    rw [mul_comm (1 - G) Cf, ← mul_assoc]
    have hPos : (0 : F) < G - 1 := sub_pos_of_lt hG
    rw [← neg_sub 1 G] at hPos
    have h1 := OrderedField.add_lt_add_left hPos (1 - G)
    rw [add_zero, add_neg_cancel] at h1
    exact m147_mul_neg_of_pos_of_neg (m147_pos_mul_pos hw hCf) h1
  have hSum : m147_millerCeq Cf G + (1 - G) * Cf = 2 * Cf := by
    dsimp only [m147_millerCeq]
    rw [← add_mul]
    have hTwo : (1 + G) + (1 - G) = (2 : F) := by
      rw [sub_eq_add_neg 1 G, add_add_add_comm 1 G 1 (-G), add_neg_cancel, add_zero]
      exact rfl
    rw [hTwo]
  exact ⟨hMilGt, hBootNeg, hSum⟩

-- ============================================================================
-- THEOREM 5: FINITE-GBW OP-AMP FOLLOWER EMERGENT SYNTHETIC OUTPUT INDUCTANCE
-- ============================================================================
theorem m147_finite_gbw_follower_emergent_synthetic_output_inductance {F : Type u} [OrderedField F]
    {Ro wt w : F} {Vout Vint Itest : m147_Phasor F}
    (hRo : (0 : F) < Ro) (hwt : (0 : F) < wt) (hw : (0 : F) < w)
    (hIntegrator : Vint = m147_pMul { re := 0, im := -(wt / w) } (m147_pScale (-1) Vout))
    (hOutKCL : m147_pSub Vout Vint = m147_pScale Ro Itest) :
    Vout = m147_pMul (m147_followerZout Ro wt w) Itest ∧
    (0 : F) < (m147_followerZout Ro wt w).re ∧
    (m147_followerZout Ro wt w).re < Ro ∧
    (0 : F) < (m147_followerZout Ro wt w).im ∧
    (0 : F) < m147_followerSyntheticL Ro wt ∧
    sq (m147_followerZout Ro wt w).re + sq (m147_followerZout Ro wt w).im =
      Ro * (m147_followerZout Ro wt w).re := by
  have hwNe : w ≠ 0 := ne_of_gt hw
  have hwtNe : wt ≠ 0 := ne_of_gt hwt
  have hRoPosW : (0 : F) < Ro * w := m147_pos_mul_pos hRo hw
  have hRoWNe : Ro * w ≠ 0 := ne_of_gt hRoPosW
  have hSqWtPos : (0 : F) < sq wt := sq_pos_of_ne_zero hwtNe
  have hSqWPos : (0 : F) < sq w := sq_pos_of_ne_zero hwNe
  have hDenPos : (0 : F) < sq wt + sq w := add_pos hSqWtPos hSqWPos
  have hDenNe : sq wt + sq w ≠ 0 := ne_of_gt hDenPos

  have hVintSimp : Vint = m147_pMul { re := 0, im := wt / w } Vout := by
    rw [hIntegrator]
    apply m147_phasor_ext
    · dsimp only [m147_pMul, m147_pScale]
      rw [zero_mul, zero_mul, neg_mul 1, one_mul, neg_mul_neg]
    · dsimp only [m147_pMul, m147_pScale]
      rw [zero_mul, zero_mul, neg_mul 1, one_mul, neg_mul_neg]

  have hScaledKCL : m147_pScale (Ro * w) Itest = m147_pMul { re := w, im := -wt } Vout := by
    have hRe := congrArg m147_Phasor.re hOutKCL
    have hIm := congrArg m147_Phasor.im hOutKCL
    rw [hVintSimp] at hRe hIm
    dsimp only [m147_pSub, m147_pMul, m147_pScale] at hRe hIm
    rw [zero_mul, sub_eq_add_neg 0 _, zero_add] at hRe
    rw [zero_mul, zero_add] at hIm
    apply m147_phasor_ext
    · dsimp only [m147_pScale, m147_pMul]
      calc
        (Ro * w) * Itest.re
          = w * (Ro * Itest.re) := by rw [mul_comm Ro w, mul_assoc]
        _ = w * (Vout.re - (-(wt / w * Vout.im))) := by rw [← hRe]
        _ = w * Vout.re - (-wt) * Vout.im := by
            rw [sub_eq_add_neg Vout.re _, neg_neg, mul_add]
            rw [← mul_assoc w (wt / w) Vout.im, mul_div_cancel_left wt hwNe]
            rw [neg_mul, sub_eq_add_neg, neg_neg]
    · dsimp only [m147_pScale, m147_pMul]
      calc
        (Ro * w) * Itest.im
          = w * (Ro * Itest.im) := by rw [mul_comm Ro w, mul_assoc]
        _ = w * (Vout.im - (wt / w) * Vout.re) := by rw [← hIm]
        _ = w * Vout.im + (-wt) * Vout.re := by
            rw [mul_sub, ← mul_assoc w (wt / w) Vout.re, mul_div_cancel_left wt hwNe]
            rw [neg_mul, ← sub_eq_add_neg]

  have hZmulInv : m147_pMul (m147_followerZout Ro wt w) { re := w, im := -wt } =
      { re := Ro * w, im := 0 } := by
    apply m147_phasor_ext
    · dsimp only [m147_pMul, m147_followerZout]
      rw [mul_neg, sub_eq_add_neg, neg_neg]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      rw [mul_assoc (Ro * sq w) _ w, mul_comm (inv (sq wt + sq w)) w, ← mul_assoc]
      rw [mul_assoc (Ro * w * wt) _ wt, mul_comm (inv (sq wt + sq w)) wt, ← mul_assoc]
      rw [← add_mul, ← div_eq_mul_inv]
      apply Eq.symm
      apply (eq_div_iff_mul_eq hDenNe).mpr
      apply Eq.symm
      dsimp only [sq]
      calc
        (Ro * (w * w)) * w + ((Ro * w) * wt) * wt
          = (Ro * w) * (w * w) + (Ro * w) * (wt * wt) := by
              rw [← mul_assoc Ro w w, mul_assoc (Ro * w) w w, mul_assoc (Ro * w) wt wt]
        _ = (wt * wt + w * w) * (Ro * w) := by
              rw [← mul_add, add_comm (w * w) (wt * wt), mul_comm]
    · dsimp only [m147_pMul, m147_followerZout]
      rw [mul_neg]
      have hCancelTerm : ((Ro * sq w) / (sq wt + sq w)) * wt = ((Ro * w * wt) / (sq wt + sq w)) * w := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        rw [mul_assoc (Ro * sq w) _ wt, mul_comm (inv _) wt, ← mul_assoc]
        rw [mul_assoc (Ro * w * wt) _ w, mul_comm (inv _) w, ← mul_assoc]
        have hN : (Ro * sq w) * wt = (Ro * w * wt) * w := by
          dsimp only [sq]
          rw [← mul_assoc Ro w w, mul_assoc (Ro * w) w wt, mul_comm w wt, ← mul_assoc (Ro * w) wt w]
        rw [hN]
      rw [hCancelTerm, neg_add_cancel]

  have hPort : Vout = m147_pMul (m147_followerZout Ro wt w) Itest := by
    apply m147_pScale_cancel hRoWNe
    apply Eq.symm
    calc
      m147_pScale (Ro * w) (m147_pMul (m147_followerZout Ro wt w) Itest)
        = m147_pMul (m147_followerZout Ro wt w) (m147_pScale (Ro * w) Itest) :=
            Eq.symm (m147_pMul_pScale_right (Ro * w) _ Itest)
      _ = m147_pMul (m147_followerZout Ro wt w) (m147_pMul { re := w, im := -wt } Vout) := by
            rw [hScaledKCL]
      _ = m147_pMul (m147_pMul (m147_followerZout Ro wt w) { re := w, im := -wt }) Vout :=
            Eq.symm (m147_pMul_assoc _ _ Vout)
      _ = m147_pMul { re := Ro * w, im := 0 } Vout := by rw [hZmulInv]
      _ = m147_pScale (Ro * w) Vout := by
            apply m147_phasor_ext
            · dsimp only [m147_pMul, m147_pScale]
              rw [zero_mul, sub_zero]
            · dsimp only [m147_pMul, m147_pScale]
              rw [zero_mul, add_zero]

  have hRePos : (0 : F) < (m147_followerZout Ro wt w).re :=
    div_pos (m147_pos_mul_pos hRo hSqWPos) hDenPos
  have hReLtRo : (m147_followerZout Ro wt w).re < Ro := by
    dsimp only [m147_followerZout]
    apply lt_of_sub_pos
    have hDiff : Ro - (Ro * sq w) / (sq wt + sq w) = (Ro * sq wt) / (sq wt + sq w) := by
      apply (eq_div_iff_mul_eq hDenNe).mpr
      rw [mul_sub, mul_div_cancel_left _ hDenNe, add_mul, mul_comm (sq wt) Ro, mul_comm (sq w) Ro, add_sub_cancel]
    rw [hDiff]
    exact div_pos (m147_pos_mul_pos hRo hSqWtPos) hDenPos
  have hImPos : (0 : F) < (m147_followerZout Ro wt w).im :=
    div_pos (m147_pos_mul_pos (m147_pos_mul_pos hRo hw) hwt) hDenPos
  have hLPos : (0 : F) < m147_followerSyntheticL Ro wt := div_pos hRo hwt

  have hCircle : sq (m147_followerZout Ro wt w).re + sq (m147_followerZout Ro wt w).im =
      Ro * (m147_followerZout Ro wt w).re := by
    dsimp only [m147_followerZout]
    rw [m147_sq_div _ hDenNe, m147_sq_div _ hDenNe]
    rw [div_eq_mul_inv (sq (Ro * sq w)) _, div_eq_mul_inv (sq (Ro * w * wt)) _, ← add_mul, ← div_eq_mul_inv]
    have hSqDenNe : sq (sq wt + sq w) ≠ 0 := mul_ne_zero hDenNe hDenNe
    apply Eq.symm
    apply (eq_div_iff_mul_eq hSqDenNe).mpr
    dsimp only [sq]
    have hDenNeExp : wt * wt + w * w ≠ 0 := hDenNe
    calc
      ((wt * wt + w * w) * (wt * wt + w * w)) * (Ro * ((Ro * (w * w)) / (wt * wt + w * w)))
        = ((wt * wt + w * w) * Ro) * ((wt * wt + w * w) * ((Ro * (w * w)) / (wt * wt + w * w))) := by
            rw [mul_mul_mul_comm (wt * wt + w * w) (wt * wt + w * w) Ro _]
      _ = ((wt * wt + w * w) * Ro) * (Ro * (w * w)) := by
            rw [mul_div_cancel_left _ hDenNeExp]
      _ = (Ro * (w * w)) * (Ro * (w * w)) + ((Ro * w) * wt) * ((Ro * w) * wt) := by
            rw [add_mul (wt * wt) (w * w) Ro, add_mul]
            rw [add_comm (((wt * wt) * Ro) * (Ro * (w * w))) (((w * w) * Ro) * (Ro * (w * w)))]
            have h1 : ((w * w) * Ro) * (Ro * (w * w)) = (Ro * (w * w)) * (Ro * (w * w)) := by
              rw [mul_comm (w * w) Ro]
            have h2 : ((wt * wt) * Ro) * (Ro * (w * w)) = ((Ro * w) * wt) * ((Ro * w) * wt) := by
              apply Eq.symm
              calc
                ((Ro * w) * wt) * ((Ro * w) * wt)
                  = ((Ro * Ro) * (w * w)) * (wt * wt) := by
                      rw [mul_mul_mul_comm (Ro * w) wt (Ro * w) wt, mul_mul_mul_comm Ro w Ro w]
                _ = (wt * wt) * ((Ro * Ro) * (w * w)) := by rw [mul_comm]
                _ = ((wt * wt) * Ro) * (Ro * (w * w)) := by
                      rw [mul_assoc Ro Ro (w * w), ← mul_assoc (wt * wt) Ro (Ro * (w * w))]
            rw [h1, h2]

  exact ⟨hPort, hRePos, hReLtRo, hImPos, hLPos, hCircle⟩

-- ============================================================================
-- THEOREM 6: FOLLOWER PEAK SYNTHETIC REACTANCE AT CROSSOVER w = wt
-- ============================================================================
theorem m147_finite_gbw_follower_peak_reactance_at_crossover {F : Type u} [OrderedField F]
    {Ro wt w : F} (hRo : (0 : F) < Ro) (hwt : (0 : F) < wt) (hw : (0 : F) < w) :
    m147_followerZout Ro wt wt = { re := Ro / 2, im := Ro / 2 } ∧
    (m147_followerZout Ro wt w).im ≤ Ro / 2 := by
  have hwtNe : wt ≠ 0 := ne_of_gt hwt
  have hwNe : w ≠ 0 := ne_of_gt hw
  have hSqWtPos : (0 : F) < sq wt := sq_pos_of_ne_zero hwtNe
  have hDenPos : (0 : F) < sq wt + sq w := add_pos hSqWtPos (sq_pos_of_ne_zero hwNe)
  have hDenNe : sq wt + sq w ≠ 0 := ne_of_gt hDenPos
  have hDenWtNe : sq wt + sq wt ≠ 0 := ne_of_gt (add_pos hSqWtPos hSqWtPos)

  have hHalf : (Ro * sq wt) / (sq wt + sq wt) = Ro / 2 := by
    apply (eq_div_iff_mul_eq two_ne_zero).mpr
    apply eq_of_mul_right_cancel hDenWtNe
    calc
      (2 * ((Ro * sq wt) / (sq wt + sq wt))) * (sq wt + sq wt)
        = 2 * (((Ro * sq wt) / (sq wt + sq wt)) * (sq wt + sq wt)) := by rw [mul_assoc]
      _ = 2 * (Ro * sq wt) := by rw [div_mul_cancel _ hDenWtNe]
      _ = Ro * (sq wt + sq wt) := by
          have hTwo : (2 : F) = 1 + 1 := rfl
          rw [hTwo, add_mul, one_mul, ← mul_add]

  have hAtWt : m147_followerZout Ro wt wt = { re := Ro / 2, im := Ro / 2 } := by
    apply m147_phasor_ext
    · dsimp only [m147_followerZout]
      exact hHalf
    · dsimp only [m147_followerZout]
      have hrw : Ro * wt * wt = Ro * sq wt := by
        dsimp only [sq]
        rw [mul_assoc]
      rw [hrw]
      exact hHalf

  have hPeakLe : (m147_followerZout Ro wt w).im ≤ Ro / 2 := by
    apply hyst_sub_nonneg_iff.mp
    dsimp only [m147_followerZout]
    have hDiff : Ro / 2 - (Ro * w * wt) / (sq wt + sq w) =
        (Ro * sq (wt - w)) / (2 * (sq wt + sq w)) := by
      have h2DenNe : 2 * (sq wt + sq w) ≠ 0 := mul_ne_zero two_ne_zero hDenNe
      apply (eq_div_iff_mul_eq h2DenNe).mpr
      rw [mul_sub]
      have hL1 : (2 * (sq wt + sq w)) * (Ro / 2) = Ro * (sq wt + sq w) := by
        rw [mul_comm 2 (sq wt + sq w), mul_assoc (sq wt + sq w) 2 (Ro / 2)]
        rw [mul_div_cancel_left Ro two_ne_zero, mul_comm]
      have hL2 : (2 * (sq wt + sq w)) * ((Ro * w * wt) / (sq wt + sq w)) = Ro * ((w * wt) + (w * wt)) := by
        rw [mul_assoc 2 (sq wt + sq w) _, mul_div_cancel_left _ hDenNe]
        have hTwo : (2 : F) = 1 + 1 := rfl
        rw [hTwo, add_mul, one_mul, mul_assoc Ro w wt, ← mul_add]
      rw [hL1, hL2, ← mul_sub]
      have hSqSub : (sq wt + sq w) - (w * wt + w * wt) = sq (wt - w) := by
        dsimp only [sq]
        rw [sub_mul, mul_sub, mul_sub, mul_comm w wt]
        rw [sub_eq_add_neg (wt * wt - wt * w) _, sub_eq_add_neg (wt * wt) (wt * w), sub_eq_add_neg (wt * w) (w * w)]
        rw [neg_add, neg_neg]
        rw [add_assoc (wt * wt) (-(wt * w)) (-(wt * w) + w * w)]
        rw [← add_assoc (-(wt * w)) (-(wt * w)) (w * w)]
        rw [add_comm (-(wt * w) + -(wt * w)) (w * w)]
        rw [← add_assoc (wt * wt) (w * w) (-(wt * w) + -(wt * w))]
        rw [← neg_add, ← sub_eq_add_neg]
      rw [hSqSub]
    rw [hDiff, div_eq_mul_inv]
    apply mul_nonneg
    · exact mul_nonneg (le_of_lt hRo) (sq_nonneg (wt - w))
    · exact le_of_lt (inv_pos (m147_pos_mul_pos two_pos hDenPos))

  exact ⟨hAtWt, hPeakLe⟩

-- ============================================================================
-- THEOREM 7: FINITE-GBW PARASITIC NEGATIVE-RESISTANCE TRAP (FEEDBACK RC LAG)
-- ============================================================================
theorem m147_finite_gbw_parasitic_negative_resistance_trap {F : Type u} [OrderedField F]
    {Ro wt tau_in w : F} {Vout Vminus Vint Itest : m147_Phasor F}
    (hRo : (0 : F) < Ro) (hwt : (0 : F) < wt) (htau : (0 : F) < tau_in) (hw : (0 : F) < w)
    (hFbLag : Vout = m147_pMul { re := 1, im := w * tau_in } Vminus)
    (hIntegrator : Vint = m147_pMul { re := 0, im := -(wt / w) } (m147_pScale (-1) Vminus))
    (hOutKCL : m147_pSub Vout Vint = m147_pScale Ro Itest) :
    (0 : F) < m147_followerLagDen wt tau_in w ∧
    Vout = m147_pMul (m147_followerLagZout Ro wt tau_in w) Itest ∧
    (m147_followerLagZout Ro wt tau_in w).re = m147_followerLagZoutRe Ro wt tau_in w ∧
    ((m147_followerLagZout Ro wt tau_in w).re < 0 ↔ sq (w * tau_in) < wt * tau_in - 1) := by
  have _ := hwt
  have _ := htau
  have hwNe : w ≠ 0 := ne_of_gt hw
  have hRoWPos : (0 : F) < Ro * w := m147_pos_mul_pos hRo hw
  have hRoWNe : Ro * w ≠ 0 := ne_of_gt hRoWPos
  have hSqWPos : (0 : F) < sq w := sq_pos_of_ne_zero hwNe
  have hDenPos : (0 : F) < m147_followerLagDen wt tau_in w :=
    add_pos_of_pos_of_nonneg hSqWPos (sq_nonneg (sq w * tau_in - wt))

  let Dp : m147_Phasor F := { re := w, im := sq w * tau_in - wt }
  let Np : m147_Phasor F := { re := Ro * w, im := (Ro * w) * (w * tau_in) }

  have hNormDp : m147_pNormSq Dp = m147_followerLagDen wt tau_in w := rfl
  have hNormDpPos : (0 : F) < m147_pNormSq Dp := hDenPos

  have hVintSimp : Vint = m147_pMul { re := 0, im := wt / w } Vminus := by
    rw [hIntegrator]
    apply m147_phasor_ext
    · dsimp only [m147_pMul, m147_pScale]
      rw [zero_mul, zero_mul, neg_mul 1, one_mul, neg_mul_neg]
    · dsimp only [m147_pMul, m147_pScale]
      rw [zero_mul, zero_mul, neg_mul 1, one_mul, neg_mul_neg]

  have hScaledKCL : m147_pScale (Ro * w) Itest = m147_pMul Dp Vminus := by
    have hRe := congrArg m147_Phasor.re hOutKCL
    have hIm := congrArg m147_Phasor.im hOutKCL
    rw [hFbLag, hVintSimp] at hRe hIm
    dsimp only [m147_pSub, m147_pMul, m147_pScale] at hRe hIm
    rw [one_mul, zero_mul, sub_eq_add_neg 0 _, zero_add] at hRe
    rw [one_mul, zero_mul, zero_add] at hIm
    apply m147_phasor_ext
    · dsimp only [m147_pScale, m147_pMul, Dp]
      calc
        (Ro * w) * Itest.re
          = w * (Ro * Itest.re) := by rw [mul_comm Ro w, mul_assoc]
        _ = w * ((Vminus.re - (w * tau_in) * Vminus.im) - (-((wt / w) * Vminus.im))) := by rw [← hRe]
        _ = w * Vminus.re - (sq w * tau_in - wt) * Vminus.im := by
            dsimp only [sq]
            rw [sub_eq_add_neg (Vminus.re - _) _, neg_neg]
            rw [mul_add, mul_sub]
            rw [← mul_assoc w (w * tau_in) Vminus.im, ← mul_assoc w w tau_in]
            rw [← mul_assoc w (wt / w) Vminus.im, mul_div_cancel_left wt hwNe]
            rw [sub_mul (w * w * tau_in) wt Vminus.im]
            rw [sub_eq_add_neg (w * Vminus.re) (_ - _), sub_eq_add_neg ((w * w * tau_in) * Vminus.im) (wt * Vminus.im)]
            rw [neg_add, neg_neg, ← add_assoc, ← sub_eq_add_neg]
    · dsimp only [m147_pScale, m147_pMul, Dp]
      calc
        (Ro * w) * Itest.im
          = w * (Ro * Itest.im) := by rw [mul_comm Ro w, mul_assoc]
        _ = w * ((Vminus.im + (w * tau_in) * Vminus.re) - (wt / w) * Vminus.re) := by rw [← hIm]
        _ = w * Vminus.im + (sq w * tau_in - wt) * Vminus.re := by
            dsimp only [sq]
            rw [mul_sub, mul_add]
            rw [← mul_assoc w (w * tau_in) Vminus.re, ← mul_assoc w w tau_in]
            rw [← mul_assoc w (wt / w) Vminus.re, mul_div_cancel_left wt hwNe]
            rw [sub_mul (w * w * tau_in) wt Vminus.re]
            rw [sub_eq_add_neg (w * Vminus.im + _) (wt * Vminus.re), add_assoc, ← sub_eq_add_neg]

  have hNpScale : Np = m147_pScale (Ro * w) { re := 1, im := w * tau_in } := by
    apply m147_phasor_ext
    · dsimp only [Np, m147_pScale]
      rw [mul_one]
    · dsimp only [Np, m147_pScale]

  have hPort : Vout = m147_pMul (m147_followerLagZout Ro wt tau_in w) Itest := by
    apply m147_pScale_cancel hRoWNe
    apply Eq.symm
    calc
      m147_pScale (Ro * w) (m147_pMul (m147_followerLagZout Ro wt tau_in w) Itest)
        = m147_pMul (m147_followerLagZout Ro wt tau_in w) (m147_pScale (Ro * w) Itest) :=
            Eq.symm (m147_pMul_pScale_right (Ro * w) _ Itest)
      _ = m147_pMul (m147_pDiv Np Dp) (m147_pMul Dp Vminus) := by
            dsimp only [m147_followerLagZout]
            rw [hScaledKCL]
      _ = m147_pMul (m147_pMul (m147_pDiv Np Dp) Dp) Vminus :=
            Eq.symm (m147_pMul_assoc _ _ Vminus)
      _ = m147_pMul Np Vminus := by
            rw [(m147_phasor_div_mul_identity Np Dp hNormDpPos).1]
      _ = m147_pScale (Ro * w) Vout := by
            rw [hNpScale, m147_pMul_pScale_left, ← hFbLag]

  have hReFormula : (m147_followerLagZout Ro wt tau_in w).re = m147_followerLagZoutRe Ro wt tau_in w := by
    dsimp only [m147_followerLagZout, m147_followerLagZoutRe, m147_pDiv]
    rw [hNormDp]
    have hNum : (Ro * w) * w + ((Ro * w) * (w * tau_in)) * (sq w * tau_in - wt) =
        (Ro * sq w) * ((1 - wt * tau_in) + sq (w * tau_in)) := by
      dsimp only [sq]
      calc
        (Ro * w) * w + ((Ro * w) * (w * tau_in)) * ((w * w) * tau_in - wt)
          = (Ro * (w * w)) * 1 + (Ro * (w * w)) * (tau_in * ((w * w) * tau_in - wt)) := by
              rw [mul_assoc Ro w w, mul_one (Ro * (w * w))]
              have hFactor : ((Ro * w) * (w * tau_in)) * ((w * w) * tau_in - wt) =
                  (Ro * (w * w)) * (tau_in * ((w * w) * tau_in - wt)) := by
                rw [← mul_assoc (Ro * w) w tau_in, mul_assoc Ro w w, mul_assoc (Ro * (w * w)) tau_in _]
              rw [hFactor]
        _ = (Ro * (w * w)) * (1 + (tau_in * ((w * w) * tau_in) - tau_in * wt)) := by
              rw [← mul_add (Ro * (w * w)) 1 _, mul_sub tau_in ((w * w) * tau_in) wt]
        _ = (Ro * (w * w)) * ((1 - wt * tau_in) + (w * tau_in) * (w * tau_in)) := by
              have hSqT : tau_in * ((w * w) * tau_in) = (w * tau_in) * (w * tau_in) := by
                rw [mul_comm tau_in ((w * w) * tau_in), mul_assoc (w * w) tau_in tau_in]
                rw [mul_mul_mul_comm w tau_in w tau_in]
              rw [hSqT, mul_comm tau_in wt]
              rw [sub_eq_add_neg ((w * tau_in) * (w * tau_in)) (wt * tau_in)]
              rw [add_comm ((w * tau_in) * (w * tau_in)) (-(wt * tau_in))]
              rw [← add_assoc 1 (-(wt * tau_in)) _, ← sub_eq_add_neg 1 (wt * tau_in)]
    rw [hNum]

  have hNegIff : (m147_followerLagZout Ro wt tau_in w).re < 0 ↔ sq (w * tau_in) < wt * tau_in - 1 := by
    rw [hReFormula]
    dsimp only [m147_followerLagZoutRe]
    rw [div_eq_mul_inv]
    have hCoeffPos : (0 : F) < inv (m147_followerLagDen wt tau_in w) * (Ro * sq w) :=
      m147_pos_mul_pos (inv_pos hDenPos) (m147_pos_mul_pos hRo hSqWPos)
    have hSwap : ((Ro * sq w) * ((1 - wt * tau_in) + sq (w * tau_in))) * inv (m147_followerLagDen wt tau_in w) =
        (inv (m147_followerLagDen wt tau_in w) * (Ro * sq w)) * ((1 - wt * tau_in) + sq (w * tau_in)) := by
      rw [mul_comm _ (inv _), ← mul_assoc]
    rw [hSwap]
    have hInnerEq : (1 - wt * tau_in) + sq (w * tau_in) = sq (w * tau_in) - (wt * tau_in - 1) := by
      rw [← neg_sub (wt * tau_in) 1, add_comm, ← sub_eq_add_neg]
    rw [hInnerEq]
    constructor
    · intro hNeg
      have hCoreNeg := m147_neg_of_mul_neg_left hCoeffPos hNeg
      have hPos : (0 : F) < -(sq (w * tau_in) - (wt * tau_in - 1)) := neg_pos_of_neg hCoreNeg
      rw [neg_sub] at hPos
      exact lt_of_sub_pos hPos
    · intro hLt
      have hPos : (0 : F) < (wt * tau_in - 1) - sq (w * tau_in) := sub_pos_of_lt hLt
      rw [← neg_sub (sq (w * tau_in)) (wt * tau_in - 1)] at hPos
      have h1 := OrderedField.add_lt_add_left hPos (sq (w * tau_in) - (wt * tau_in - 1))
      rw [add_zero, add_neg_cancel] at h1
      exact m147_mul_neg_of_pos_of_neg hCoeffPos h1

  exact ⟨hDenPos, hPort, hReFormula, hNegIff⟩

-- ============================================================================
-- THEOREM 8: UNCONDITIONAL FOLLOWER PASSIVITY WHEN wt * tau_in <= 1
-- ============================================================================
theorem m147_parasitic_lag_unconditional_passivity_below_unity_threshold {F : Type u} [OrderedField F]
    {Ro wt tau_in w : F}
    (hRo : (0 : F) < Ro) (htau : (0 : F) < tau_in) (hw : (0 : F) < w)
    (hFast : wt * tau_in ≤ 1) :
    (0 : F) < m147_followerLagZoutRe Ro wt tau_in w := by
  have hwNe : w ≠ 0 := ne_of_gt hw
  have hSqWPos : (0 : F) < sq w := sq_pos_of_ne_zero hwNe
  have hDenPos : (0 : F) < m147_followerLagDen wt tau_in w :=
    add_pos_of_pos_of_nonneg hSqWPos (sq_nonneg (sq w * tau_in - wt))
  have h1mNn : (0 : F) ≤ 1 - wt * tau_in := hyst_sub_nonneg_iff.mpr hFast
  have hSqWTauPos : (0 : F) < sq (w * tau_in) :=
    sq_pos_of_ne_zero (ne_of_gt (m147_pos_mul_pos hw htau))
  have hCorePos : (0 : F) < (1 - wt * tau_in) + sq (w * tau_in) :=
    add_pos_of_nonneg_of_pos h1mNn hSqWTauPos
  dsimp only [m147_followerLagZoutRe]
  exact div_pos (m147_pos_mul_pos (m147_pos_mul_pos hRo hSqWPos) hCorePos) hDenPos

-- ============================================================================
-- THEOREM 9: EXACT PASSIVE OUTPUT ISOLATION COMPENSATION (ALL-FREQ PASSIVITY)
-- ============================================================================
theorem m147_exact_passive_compensation_restores_all_frequency_passivity {F : Type u} [OrderedField F]
    {Ro wt tau_in R_iso w : F}
    (hRo : (0 : F) < Ro) (htau : (0 : F) < tau_in) (hw : (0 : F) < w)
    (hTrapRegime : (1 : F) < wt * tau_in)
    (hComp : Ro * (wt * tau_in - 1) ≤ R_iso) :
    R_iso + m147_followerLagZoutRe Ro wt tau_in w =
      (R_iso - Ro * (wt * tau_in - 1)) +
        (Ro * ((wt * tau_in - 1) * sq (sq w * tau_in - wt) + sq w * sq (w * tau_in))) /
          m147_followerLagDen wt tau_in w ∧
    (0 : F) < R_iso + m147_followerLagZoutRe Ro wt tau_in w := by
  have hwNe : w ≠ 0 := ne_of_gt hw
  have hSqWPos : (0 : F) < sq w := sq_pos_of_ne_zero hwNe
  have hDenPos : (0 : F) < m147_followerLagDen wt tau_in w :=
    add_pos_of_pos_of_nonneg hSqWPos (sq_nonneg (sq w * tau_in - wt))
  have hDenNe : m147_followerLagDen wt tau_in w ≠ 0 := ne_of_gt hDenPos

  let A := wt * tau_in - 1
  let P := sq w
  let Q := sq (sq w * tau_in - wt)
  let S := sq (w * tau_in)

  have hSosEq : Ro * A + m147_followerLagZoutRe Ro wt tau_in w =
      (Ro * (A * Q + P * S)) / (P + Q) := by
    have hZeq : m147_followerLagZoutRe Ro wt tau_in w = ((Ro * P) * (S - A)) / (P + Q) := by
      dsimp only [m147_followerLagZoutRe, m147_followerLagDen, A, P, Q, S]
      have hNegA : (1 - wt * tau_in) + sq (w * tau_in) = sq (w * tau_in) - (wt * tau_in - 1) := by
        rw [← neg_sub (wt * tau_in) 1, add_comm, ← sub_eq_add_neg]
      rw [hNegA]
    rw [hZeq]
    have hDenPQ : P + Q ≠ 0 := hDenNe
    apply (eq_div_iff_mul_eq hDenPQ).mpr
    rw [mul_add, mul_div_cancel_left _ hDenPQ]
    rw [add_mul P Q (Ro * A), mul_sub (Ro * P) S A]
    have hT1 : P * (Ro * A) = (Ro * P) * A := by
      rw [← mul_assoc P Ro A, mul_comm P Ro]
    have hT2 : Q * (Ro * A) = Ro * (A * Q) := by
      rw [mul_comm Q (Ro * A), mul_assoc]
    rw [hT1, hT2]
    calc
      ((Ro * P) * A + Ro * (A * Q)) + ((Ro * P) * S - (Ro * P) * A)
        = Ro * (A * Q) + (((Ro * P) * S - (Ro * P) * A) + (Ro * P) * A) := by
            rw [add_comm ((Ro * P) * A) (Ro * (A * Q))]
            rw [add_assoc (Ro * (A * Q)) ((Ro * P) * A) _]
            rw [add_comm ((Ro * P) * A) _]
      _ = Ro * (A * Q + P * S) := by
            rw [sub_add_cancel, mul_assoc Ro P S, ← mul_add]

  have hSplitIso : R_iso + m147_followerLagZoutRe Ro wt tau_in w =
      (R_iso - Ro * A) + (Ro * A + m147_followerLagZoutRe Ro wt tau_in w) := by
    rw [← add_assoc (R_iso - Ro * A) (Ro * A) _, sub_add_cancel]

  have hExactId : R_iso + m147_followerLagZoutRe Ro wt tau_in w =
      (R_iso - Ro * (wt * tau_in - 1)) +
        (Ro * ((wt * tau_in - 1) * sq (sq w * tau_in - wt) + sq w * sq (w * tau_in))) /
          m147_followerLagDen wt tau_in w := by
    rw [hSplitIso, hSosEq]
    rfl

  have hMarginNn : (0 : F) ≤ R_iso - Ro * (wt * tau_in - 1) :=
    hyst_sub_nonneg_iff.mpr hComp
  have hAPos : (0 : F) < wt * tau_in - 1 := sub_pos_of_lt hTrapRegime
  have hAQNn : (0 : F) ≤ (wt * tau_in - 1) * sq (sq w * tau_in - wt) :=
    mul_nonneg (le_of_lt hAPos) (sq_nonneg _)
  have hPSPos : (0 : F) < sq w * sq (w * tau_in) :=
    m147_pos_mul_pos hSqWPos (sq_pos_of_ne_zero (ne_of_gt (m147_pos_mul_pos hw htau)))
  have hFracPos : (0 : F) <
      (Ro * ((wt * tau_in - 1) * sq (sq w * tau_in - wt) + sq w * sq (w * tau_in))) /
        m147_followerLagDen wt tau_in w :=
    div_pos (m147_pos_mul_pos hRo (add_pos_of_nonneg_of_pos hAQNn hPSPos)) hDenPos
  have hTotPos : (0 : F) < R_iso + m147_followerLagZoutRe Ro wt tau_in w := by
    rw [hExactId]
    exact add_pos_of_nonneg_of_pos hMarginNn hFracPos

  exact ⟨hExactId, hTotPos⟩

-- ============================================================================
-- THEOREM 10: EQUAL-COMPONENT SALLEN-KEY K < 3 ROUTH-BARKHAUSEN STABILITY IFF
-- ============================================================================
theorem m147_sallen_key_equal_component_k_lt_three_stability_iff {F : Type u} [OrderedField F]
    {R C K w : F} {Vin V1 V2 Vout : m147_Phasor F}
    (hR : (0 : F) < R) (hC : (0 : F) < C) (hw : (0 : F) < w)
    (hAmp : Vout = m147_pScale K V2)
    (hNode2KCL : m147_pSub V1 V2 = m147_pMul { re := 0, im := w * (R * C) } V2)
    (hNode1KCL : m147_pSub Vin V1 =
      m147_pAdd (m147_pSub V1 V2) (m147_pMul { re := 0, im := w * (R * C) } (m147_pSub V1 Vout))) :
    Vin = m147_pMul (m147_sallenKeyDen R C K w) V2 ∧
    ((0 : F) < (m147_sallenKeyDen R C K w).im ↔ K < 3) ∧
    m147_sallenKeyDen R C 3 (1 / (R * C)) = { re := 0, im := 0 } := by
  let x := w * (R * C)
  have hV1 : V1 = m147_pMul { re := 1, im := x } V2 := by
    have hRe := congrArg m147_Phasor.re hNode2KCL
    have hIm := congrArg m147_Phasor.im hNode2KCL
    dsimp only [m147_pSub, m147_pMul] at hRe hIm
    rw [zero_mul, sub_eq_add_neg 0 _] at hRe
    rw [zero_mul, zero_add] at hIm
    apply m147_phasor_ext
    · dsimp only [m147_pMul, x]
      calc
        V1.re = (V1.re - V2.re) + V2.re := by rw [sub_add_cancel]
        _ = 1 * V2.re - (w * (R * C)) * V2.im := by
            rw [hRe, zero_add, one_mul, add_comm, ← sub_eq_add_neg]
    · dsimp only [m147_pMul, x]
      calc
        V1.im = (V1.im - V2.im) + V2.im := by rw [sub_add_cancel]
        _ = 1 * V2.im + (w * (R * C)) * V2.re := by
            rw [hIm, one_mul, add_comm]

  have hLinRe : ∀ (vr A B C1 : F),
      ((-A) + ((-B) + (-C1))) + (vr + (-A)) = (vr - B) - ((A + A) + C1) := by
    intro vr A B C1
    rw [sub_eq_add_neg (vr - B) _, sub_eq_add_neg vr B, neg_add, neg_add]
    rw [add_comm vr (-A), add_add_add_comm (-A) ((-B) + (-C1)) (-A) vr]
    rw [add_comm ((-B) + (-C1)) vr, ← add_assoc (-A + -A) vr ((-B) + (-C1))]
    rw [add_assoc (-A + -A) vr (-B + -C1), ← add_assoc vr (-B) (-C1)]
    rw [add_comm (-A + -A) ((vr + -B) + -C1)]
    rw [add_assoc (vr + -B) (-C1) (-A + -A), add_comm (-C1) (-A + -A)]

  have hLinIm : ∀ (vi A B C1 : F),
      (A + (C1 - B)) + (vi + A) = (vi - B) + ((A + A) + C1) := by
    intro vi A B C1
    rw [sub_eq_add_neg C1 B, sub_eq_add_neg vi B]
    rw [add_comm C1 (-B), ← add_assoc A (-B) C1]
    rw [add_comm (A + -B) C1, add_add_add_comm C1 (A + -B) vi A]
    rw [add_comm C1 vi, add_assoc vi C1 ((A + -B) + A)]
    rw [add_comm (A + -B) A, ← add_assoc A A (-B)]
    rw [add_comm (A + A) (-B), ← add_assoc C1 (-B) (A + A)]
    rw [add_comm C1 (-B), ← add_assoc vi (-B + C1) (A + A)]
    rw [← add_assoc vi (-B) C1, add_assoc (vi + -B) C1 (A + A), add_comm C1 (A + A)]

  have hVinRel : Vin = m147_pMul (m147_sallenKeyDen R C K w) V2 := by
    have hRe := congrArg m147_Phasor.re hNode1KCL
    have hIm := congrArg m147_Phasor.im hNode1KCL
    rw [hAmp, hV1] at hRe hIm
    dsimp only [m147_pSub, m147_pAdd, m147_pMul, m147_pScale, x] at hRe hIm
    rw [one_mul, one_mul, zero_mul, sub_eq_add_neg 0 _, zero_add] at hRe
    rw [one_mul, one_mul, zero_mul, zero_add] at hIm
    have hThree : (3 : F) - K = (1 + 1) + (1 - K) := by
      have h3def : (3 : F) = (1 + 1) + 1 := rfl
      rw [h3def, sub_eq_add_neg ((1 + 1) + 1) K, add_assoc (1 + 1) 1 (-K), ← sub_eq_add_neg 1 K]
    apply m147_phasor_ext
    · dsimp only [m147_pMul, m147_sallenKeyDen, sq]
      calc
        Vin.re
          = (Vin.re - (V2.re - (w * (R * C)) * V2.im)) + (V2.re - (w * (R * C)) * V2.im) := by
              rw [sub_add_cancel]
        _ = (((V2.re - (w * (R * C)) * V2.im) - V2.re) +
              (-((w * (R * C)) * ((V2.im + (w * (R * C)) * V2.re) - K * V2.im)))) +
              (V2.re - (w * (R * C)) * V2.im) := by rw [hRe]
        _ = (1 - (w * (R * C)) * (w * (R * C))) * V2.re - ((3 - K) * (w * (R * C))) * V2.im := by
              have hS1 : (V2.re - (w * (R * C)) * V2.im) - V2.re = -((w * (R * C)) * V2.im) := by
                rw [sub_eq_add_neg V2.re _, add_comm V2.re _, sub_eq_add_neg (_ + V2.re) V2.re]
                rw [add_assoc, add_neg_cancel, add_zero]
              have hS2 : (V2.im + (w * (R * C)) * V2.re) - K * V2.im =
                  (w * (R * C)) * V2.re + (1 - K) * V2.im := by
                rw [sub_mul 1 K V2.im, one_mul, add_comm V2.im _, sub_eq_add_neg (_ + V2.im) _, add_assoc, ← sub_eq_add_neg V2.im _]
              rw [hS1, hS2, mul_add (w * (R * C)), neg_add]
              rw [← mul_assoc (w * (R * C)) (w * (R * C)) V2.re]
              rw [← mul_assoc (w * (R * C)) (1 - K) V2.im, mul_comm (w * (R * C)) (1 - K)]
              rw [sub_eq_add_neg V2.re ((w * (R * C)) * V2.im)]
              rw [hLinRe V2.re ((w * (R * C)) * V2.im) (((w * (R * C)) * (w * (R * C))) * V2.re) (((1 - K) * (w * (R * C))) * V2.im)]
              rw [sub_mul 1 ((w * (R * C)) * (w * (R * C))) V2.re, one_mul]
              rw [hThree, add_mul (1 + 1) (1 - K) (w * (R * C)), add_mul 1 1 (w * (R * C)), one_mul]
              rw [add_mul, add_mul]
    · dsimp only [m147_pMul, m147_sallenKeyDen, sq]
      calc
        Vin.im
          = (Vin.im - (V2.im + (w * (R * C)) * V2.re)) + (V2.im + (w * (R * C)) * V2.re) := by
              rw [sub_add_cancel]
        _ = (((V2.im + (w * (R * C)) * V2.re) - V2.im) +
              (w * (R * C)) * ((V2.re - (w * (R * C)) * V2.im) - K * V2.re)) +
              (V2.im + (w * (R * C)) * V2.re) := by rw [hIm]
        _ = (1 - (w * (R * C)) * (w * (R * C))) * V2.im + ((3 - K) * (w * (R * C))) * V2.re := by
              have hS1 : (V2.im + (w * (R * C)) * V2.re) - V2.im = (w * (R * C)) * V2.re := by
                rw [add_comm V2.im _, add_sub_cancel]
              have hS2 : (V2.re - (w * (R * C)) * V2.im) - K * V2.re =
                  (1 - K) * V2.re - (w * (R * C)) * V2.im := by
                rw [sub_mul 1 K V2.re, one_mul, sub_eq_add_neg (V2.re - _) (K * V2.re)]
                rw [sub_eq_add_neg V2.re ((w * (R * C)) * V2.im)]
                rw [add_assoc V2.re (-(w * (R * C) * V2.im)) (-(K * V2.re))]
                rw [add_comm (-(w * (R * C) * V2.im)) (-(K * V2.re))]
                rw [← add_assoc V2.re (-(K * V2.re)) _, ← sub_eq_add_neg V2.re (K * V2.re), ← sub_eq_add_neg]
              rw [hS1, hS2, mul_sub (w * (R * C))]
              rw [← mul_assoc (w * (R * C)) (1 - K) V2.re, mul_comm (w * (R * C)) (1 - K)]
              rw [← mul_assoc (w * (R * C)) (w * (R * C)) V2.im]
              rw [hLinIm V2.im ((w * (R * C)) * V2.re) (((w * (R * C)) * (w * (R * C))) * V2.im) (((1 - K) * (w * (R * C))) * V2.re)]
              rw [sub_mul 1 ((w * (R * C)) * (w * (R * C))) V2.im, one_mul]
              rw [hThree, add_mul (1 + 1) (1 - K) (w * (R * C)), add_mul 1 1 (w * (R * C)), one_mul]
              rw [add_mul, add_mul]

  have hXPos : (0 : F) < w * (R * C) := m147_pos_mul_pos hw (m147_pos_mul_pos hR hC)
  have hStabIff : (0 : F) < (m147_sallenKeyDen R C K w).im ↔ K < 3 := by
    dsimp only [m147_sallenKeyDen]
    rw [mul_comm (3 - K) (w * (R * C))]
    constructor
    · intro h
      exact lt_of_sub_pos (m147_pos_of_mul_pos_left hXPos h)
    · intro h
      exact m147_pos_mul_pos hXPos (sub_pos_of_lt h)

  have hRCNe : R * C ≠ 0 := ne_of_gt (m147_pos_mul_pos hR hC)
  have hBark : m147_sallenKeyDen R C 3 (1 / (R * C)) = { re := 0, im := 0 } := by
    apply m147_phasor_ext
    · dsimp only [m147_sallenKeyDen, sq]
      rw [div_mul_cancel 1 hRCNe, mul_one, sub_self]
    · dsimp only [m147_sallenKeyDen]
      rw [sub_self, zero_mul]

  exact ⟨hVinRel, hStabIff, hBark⟩

-- ============================================================================
-- THEOREM 11: ANTONIOU GIC COIL-LESS GROUNDED SYNTHETIC INDUCTOR POSITIVITY
-- ============================================================================
theorem m147_antoniou_gic_synthetic_inductance_pos {F : Type u} [OrderedField F]
    {R1 R2 R3 C4 R5 w : F} {V1 V2 V3 V4 V5 Iin : m147_Phasor F}
    (hR1 : (0 : F) < R1) (hR2 : (0 : F) < R2) (hR3 : (0 : F) < R3)
    (hC4 : (0 : F) < C4) (hR5 : (0 : F) < R5) (hw : (0 : F) < w)
    (hBranch1 : m147_pSub V1 V2 = m147_pScale R1 Iin)
    (hNode3KCL : m147_pScale R3 (m147_pSub V1 V2) = m147_pScale R2 (m147_pSub V4 V3))
    (hNode5KCL : m147_pMul { re := 0, im := w * (R5 * C4) } (m147_pSub V4 V5) = V5)
    (hVirt1 : V3 = V1)
    (hVirt2 : V5 = V1) :
    V1 = m147_pMul (m147_antoniouGicZin R1 R2 R3 C4 R5 w) Iin ∧
    (0 : F) < m147_antoniouGicL R1 R2 R3 C4 R5 ∧
    (0 : F) < (m147_antoniouGicZin R1 R2 R3 C4 R5 w).im := by
  have hR2Ne : R2 ≠ 0 := ne_of_gt hR2
  have hLPos : (0 : F) < m147_antoniouGicL R1 R2 R3 C4 R5 :=
    div_pos (m147_pos_mul_pos (m147_pos_mul_pos hR1 hR3) (m147_pos_mul_pos hR5 hC4)) hR2
  have hImPos : (0 : F) < (m147_antoniouGicZin R1 R2 R3 C4 R5 w).im :=
    m147_pos_mul_pos hw hLPos

  have hPort : V1 = m147_pMul (m147_antoniouGicZin R1 R2 R3 C4 R5 w) Iin := by
    apply m147_pScale_cancel hR2Ne
    have hK5 := hNode5KCL
    rw [hVirt2] at hK5
    have hK3 := hNode3KCL
    rw [hVirt1, hBranch1] at hK3
    have hScale13 : m147_pScale R3 (m147_pScale R1 Iin) = m147_pScale (R1 * R3) Iin := by
      apply m147_phasor_ext
      · dsimp only [m147_pScale]
        rw [← mul_assoc, mul_comm R3 R1]
      · dsimp only [m147_pScale]
        rw [← mul_assoc, mul_comm R3 R1]
    rw [hScale13] at hK3
    calc
      m147_pScale R2 V1
        = m147_pScale R2 (m147_pMul { re := 0, im := w * (R5 * C4) } (m147_pSub V4 V1)) :=
            congrArg (m147_pScale R2) (Eq.symm hK5)
      _ = m147_pMul { re := 0, im := w * (R5 * C4) } (m147_pScale R2 (m147_pSub V4 V1)) :=
            Eq.symm (m147_pMul_pScale_right R2 _ _)
      _ = m147_pMul { re := 0, im := w * (R5 * C4) } (m147_pScale (R1 * R3) Iin) := by
            rw [← hK3]
      _ = m147_pScale R2 (m147_pMul (m147_antoniouGicZin R1 R2 R3 C4 R5 w) Iin) := by
            apply m147_phasor_ext
            · dsimp only [m147_pMul, m147_pScale, m147_antoniouGicZin, m147_antoniouGicL]
              rw [zero_mul, zero_mul, sub_eq_add_neg 0 _, sub_eq_add_neg 0 _, zero_add, zero_add]
              rw [mul_neg]
              have hCoeff : (w * (R5 * C4)) * ((R1 * R3) * Iin.im) =
                  R2 * ((w * (((R1 * R3) * (R5 * C4)) / R2)) * Iin.im) := by
                rw [← mul_assoc R2 _ Iin.im, ← mul_assoc R2 w _, mul_comm R2 w, mul_assoc w R2 _]
                rw [mul_div_cancel_left _ hR2Ne]
                rw [← mul_assoc (w * (R5 * C4)) (R1 * R3) Iin.im]
                rw [mul_assoc w (R5 * C4) (R1 * R3), mul_comm (R5 * C4) (R1 * R3)]
              rw [hCoeff]
            · dsimp only [m147_pMul, m147_pScale, m147_antoniouGicZin, m147_antoniouGicL]
              rw [zero_mul, zero_mul, zero_add, zero_add]
              rw [← mul_assoc R2 _ Iin.re, ← mul_assoc R2 w _, mul_comm R2 w, mul_assoc w R2 _]
              rw [mul_div_cancel_left _ hR2Ne]
              rw [← mul_assoc (w * (R5 * C4)) (R1 * R3) Iin.re]
              rw [mul_assoc w (R5 * C4) (R1 * R3), mul_comm (R5 * C4) (R1 * R3)]

  exact ⟨hPort, hLPos, hImPos⟩

-- ============================================================================
-- THEOREM 12: TL072 ANALOG DESIGN RATIONAL MASTER WITNESS
-- ============================================================================
theorem m147_tl072_analog_design_rational_master_witness {F : Type u} [OrderedField F] :
    let Ro := (m147_natF 100 : F)
    let wt := (m147_natF 6 : F)
    let tau_in := (m147_natF 1 : F)
    let w_trap := (m147_natF 1 : F)
    let R_iso := (m147_natF 500 : F)
    m147_millerCeq (m147_natF 1 : F) (m147_natF 99) = (m147_natF 100 : F) ∧
    m147_millerReq Ro (m147_natF 99) = m147_natF 1 ∧
    m147_bootstrapSusceptance (m147_natF 1) (m147_natF 2) w_trap < 0 ∧
    m147_followerLagZoutRe Ro wt tau_in w_trap = -(m147_natF 200 / m147_natF 13) ∧
    m147_followerLagZoutRe Ro wt tau_in w_trap < 0 ∧
    (∀ w : F, (0 : F) < w → (0 : F) < R_iso + m147_followerLagZoutRe Ro wt tau_in w) ∧
    m147_antoniouGicL (m147_natF 10 : F) (m147_natF 10) (m147_natF 10) (m147_natF 1) (m147_natF 10) =
      (m147_natF 100 : F) := by
  let Ro := (m147_natF 100 : F)
  let wt := (m147_natF 6 : F)
  let tau_in := (m147_natF 1 : F)
  let w_trap := (m147_natF 1 : F)
  let R_iso := (m147_natF 500 : F)

  have h1 : (0 : F) < m147_natF 1 := m147_natF_succ_pos 0
  have h5 : (0 : F) < m147_natF 5 := m147_natF_succ_pos 4
  have h10 : (0 : F) < m147_natF 10 := m147_natF_succ_pos 9
  have h13 : (0 : F) < m147_natF 13 := m147_natF_succ_pos 12
  have h26 : (0 : F) < m147_natF 26 := m147_natF_succ_pos 25
  have h100 : (0 : F) < m147_natF 100 := m147_natF_succ_pos 99
  have h200 : (0 : F) < m147_natF 200 := m147_natF_succ_pos 199

  have hNat1 : (m147_natF 1 : F) = 1 := zero_add 1

  have hMilC : m147_millerCeq (m147_natF 1 : F) (m147_natF 99) = (m147_natF 100 : F) := by
    dsimp only [m147_millerCeq]
    rw [← hNat1, ← @m147_natF_add F _ 1 99, ← @m147_natF_mul F _ 100 1]

  have hMilR : m147_millerReq Ro (m147_natF 99) = m147_natF 1 := by
    dsimp only [m147_millerReq, Ro]
    rw [← hNat1, ← @m147_natF_add F _ 1 99]
    have r100 : (m147_natF (1 + 99) : F) = m147_natF 100 := rfl
    rw [r100]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h100)).mpr
    rw [← @m147_natF_mul F _ 100 1]

  have h1Lt2 : (1 : F) < m147_natF 2 := by
    rw [← hNat1]
    have hSplit : (m147_natF 2 : F) = m147_natF 1 + m147_natF 1 := @m147_natF_add F _ 1 1
    rw [hSplit]
    apply lt_of_sub_pos
    rw [add_sub_cancel]
    exact h1

  have hBootNeg : m147_bootstrapSusceptance (m147_natF 1) (m147_natF 2) w_trap < 0 :=
    (@m147_miller_vs_bootstrap_reactance_duality F _ (m147_natF 1) (m147_natF 2) w_trap h1 h1Lt2 h1).2.1

  have hTrapVal : m147_followerLagZoutRe Ro wt tau_in w_trap = -(m147_natF 200 / m147_natF 13) := by
    dsimp only [m147_followerLagZoutRe, m147_followerLagDen, Ro, wt, tau_in, w_trap, sq]
    rw [← hNat1]
    rw [← @m147_natF_mul F _ 1 1, ← @m147_natF_mul F _ 6 1]
    have r1 : (m147_natF (1 * 1) : F) = m147_natF 1 := rfl
    have r6 : (m147_natF (6 * 1) : F) = m147_natF 6 := rfl
    rw [r1, r6]
    have h1m6 : (m147_natF 1 : F) - m147_natF 6 = -(m147_natF 5) := by
      rw [← neg_sub (m147_natF 6) (m147_natF 1)]
      have hSplit : (m147_natF 6 : F) = m147_natF 1 + m147_natF 5 := @m147_natF_add F _ 1 5
      rw [hSplit, add_comm (m147_natF 1) (m147_natF 5), add_sub_cancel]
    rw [← @m147_natF_mul F _ 1 1, r1, h1m6]
    have hNegSq5 : (-(m147_natF 5 : F)) * (-(m147_natF 5)) = m147_natF 25 := by
      rw [neg_mul_neg, ← @m147_natF_mul F _ 5 5]
    rw [hNegSq5, ← @m147_natF_add F _ 1 25, ← @m147_natF_mul F _ 100 1]
    have r26 : (m147_natF (1 + 25) : F) = m147_natF 26 := rfl
    have r100 : (m147_natF (100 * 1) : F) = m147_natF 100 := rfl
    rw [r26, r100]
    have hNeg4 : (-(m147_natF 5 : F)) + m147_natF 1 = -(m147_natF 4) := by
      have hSplit : (m147_natF 5 : F) = m147_natF 4 + m147_natF 1 := @m147_natF_add F _ 4 1
      rw [hSplit, neg_add, add_assoc, neg_add_cancel, add_zero]
    rw [hNeg4, mul_neg, ← @m147_natF_mul F _ 100 4]
    have r400 : (m147_natF (100 * 4) : F) = m147_natF 400 := rfl
    rw [r400]
    have hNegDiv : (-(m147_natF 400 : F)) / m147_natF 26 = -(m147_natF 400 / m147_natF 26) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]
    rw [hNegDiv]
    have hSimpFrac : (m147_natF 400 : F) / m147_natF 26 = m147_natF 200 / m147_natF 13 := by
      apply (eq_div_iff_mul_eq (ne_of_gt h13)).mpr
      apply eq_of_mul_right_cancel (ne_of_gt h26)
      calc
        (m147_natF 13 * (m147_natF 400 / m147_natF 26)) * m147_natF 26
          = m147_natF 13 * ((m147_natF 400 / m147_natF 26) * m147_natF 26) := by rw [mul_assoc]
        _ = m147_natF 13 * m147_natF 400 := by rw [div_mul_cancel _ (ne_of_gt h26)]
        _ = m147_natF 200 * m147_natF 26 := by rw [← @m147_natF_mul F _ 13 400, ← @m147_natF_mul F _ 200 26]
    rw [hSimpFrac]

  have hTrapNeg : m147_followerLagZoutRe Ro wt tau_in w_trap < 0 := by
    rw [hTrapVal]
    have hPos : (0 : F) < m147_natF 200 / m147_natF 13 := div_pos h200 h13
    have hStep := OrderedField.add_lt_add_left hPos (-(m147_natF 200 / m147_natF 13))
    rw [add_zero, neg_add_cancel] at hStep
    exact hStep

  have hTrapRegime : (1 : F) < wt * tau_in := by
    dsimp only [wt, tau_in]
    rw [← hNat1, ← @m147_natF_mul F _ 6 1]
    have hSplit : (m147_natF (6 * 1) : F) = m147_natF 1 + m147_natF 5 := @m147_natF_add F _ 1 5
    rw [hSplit]
    apply lt_of_sub_pos
    rw [add_comm (m147_natF 1) (m147_natF 5), add_sub_cancel]
    exact h5

  have hIsoThresh : Ro * (wt * tau_in - 1) ≤ R_iso := by
    dsimp only [Ro, wt, tau_in, R_iso]
    rw [← hNat1, ← @m147_natF_mul F _ 6 1]
    have h6m1 : (m147_natF (6 * 1) : F) - m147_natF 1 = m147_natF 5 := by
      have hSplit : (m147_natF 6 : F) = m147_natF 1 + m147_natF 5 := @m147_natF_add F _ 1 5
      rw [hSplit, add_comm (m147_natF 1) (m147_natF 5), add_sub_cancel]
    rw [h6m1, ← @m147_natF_mul F _ 100 5]
    exact le_refl (m147_natF 500)

  have hCompAll : ∀ w : F, (0 : F) < w → (0 : F) < R_iso + m147_followerLagZoutRe Ro wt tau_in w :=
    fun w hw =>
      (m147_exact_passive_compensation_restores_all_frequency_passivity h100 h1 hw hTrapRegime hIsoThresh).2

  have hGic100 : m147_antoniouGicL (m147_natF 10 : F) (m147_natF 10) (m147_natF 10) (m147_natF 1) (m147_natF 10) =
      (m147_natF 100 : F) := by
    dsimp only [m147_antoniouGicL]
    rw [← @m147_natF_mul F _ 10 10, ← @m147_natF_mul F _ 10 1]
    have r100 : (m147_natF (10 * 10) : F) = m147_natF 100 := rfl
    have r10 : (m147_natF (10 * 1) : F) = m147_natF 10 := rfl
    rw [r100, r10, mul_div_cancel_right _ (ne_of_gt h10)]

  exact ⟨hMilC, hMilR, hBootNeg, hTrapVal, hTrapNeg, hCompAll, hGic100⟩

end M147MillerGICFiniteGBWNegativeResistanceModule
