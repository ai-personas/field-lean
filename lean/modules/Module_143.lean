/-!
================================================================================
MODULE M143: EMERGENT BOUCHEROT LCL & LCC PASSIVE IMMITTANCE GYRATOR,
DEAD-SHORT ZERO-SOURCE-CURRENT IMMUNITY & DUAL-FREQUENCY CC-TO-CV WIRELESS
EV BATTERY CHARGING
================================================================================
Constructed strictly bottom-up from raw elementary $(I, Q)$ 2-vector branch and
nodal equations over an arbitrary `OrderedField F` (`Init`-only, zero external
imports, zero `simp`, zero `funext`, zero `propext`, zero `Quot.sound`, zero
`Classical.choice`, zero `sorryAx`, zero custom `axiom`, zero local `OfNat`
instances, zero complex-number axioms, zero postulated conservation laws).
================================================================================
-/

section M143BoucherotLCCWirelessImmittanceModule

/-- Sinusoidal steady-state $(I, Q)$ 2-vector quadrature phasor over `OrderedField F`
    (zero complex-number axioms assumed). -/
structure m143_Phasor (F : Type u) where
  re : F
  im : F

def m143_pZero {F : Type u} [OrderedField F] : m143_Phasor F :=
  { re := 0, im := 0 }

def m143_pAdd {F : Type u} [OrderedField F] (a b : m143_Phasor F) : m143_Phasor F :=
  { re := a.re + b.re, im := a.im + b.im }

def m143_pSub {F : Type u} [OrderedField F] (a b : m143_Phasor F) : m143_Phasor F :=
  { re := a.re - b.re, im := a.im - b.im }

/-- Raw $(I, Q)$ quadrature operator product arising from $\frac{d}{dt}[\cos\omega t, -\sin\omega t]$:
    $(z_{\mathrm{re}}, z_{\mathrm{im}}) \otimes (i_{\mathrm{re}}, i_{\mathrm{im}})
      = (z_{\mathrm{re}} i_{\mathrm{re}} - z_{\mathrm{im}} i_{\mathrm{im}},
         z_{\mathrm{re}} i_{\mathrm{im}} + z_{\mathrm{im}} i_{\mathrm{re}})$. -/
def m143_pMul {F : Type u} [OrderedField F] (z i : m143_Phasor F) : m143_Phasor F :=
  { re := z.re * i.re - z.im * i.im, im := z.re * i.im + z.im * i.re }

def m143_pNormSq {F : Type u} [OrderedField F] (a : m143_Phasor F) : F :=
  sq a.re + sq a.im

def m143_pActivePower {F : Type u} [OrderedField F] (v i : m143_Phasor F) : F :=
  v.re * i.re + v.im * i.im

def m143_pReactivePower {F : Type u} [OrderedField F] (v i : m143_Phasor F) : F :=
  v.im * i.re - v.re * i.im

def m143_vSrc {F : Type u} [OrderedField F] (Vs : F) : m143_Phasor F :=
  { re := Vs, im := 0 }

def m143_iSrc {F : Type u} [OrderedField F] (Is : F) : m143_Phasor F :=
  { re := Is, im := 0 }

def m143_zRes {F : Type u} [OrderedField F] (R : F) : m143_Phasor F :=
  { re := R, im := 0 }

def m143_zInd {F : Type u} [OrderedField F] (X : F) : m143_Phasor F :=
  { re := 0, im := X }

def m143_zCap {F : Type u} [OrderedField F] (X : F) : m143_Phasor F :=
  { re := 0, im := -X }

def m143_zIndDCR {F : Type u} [OrderedField F] (r X : F) : m143_Phasor F :=
  { re := r, im := X }

/-- 4-element passive `LCC` (`L_f - C_f - C_s - L_p`) wireless resonant tank parameters. -/
structure m143_LCCTank (F : Type u) where
  Lf : F
  Cf : F
  Cs : F
  Lp : F

def m143_lccXf {F : Type u} [OrderedField F] (T : m143_LCCTank F) (w : F) : F :=
  w * T.Lf

def m143_lccXCf {F : Type u} [OrderedField F] (T : m143_LCCTank F) (w : F) : F :=
  1 / (w * T.Cf)

def m143_lccX2 {F : Type u} [OrderedField F] (T : m143_LCCTank F) (w : F) : F :=
  w * T.Lp - 1 / (w * T.Cs)

def m143_lclEfficiency {F : Type u} [OrderedField F] (X0 r_dcr R_L : F) : F :=
  (sq X0 * R_L) / ((r_dcr + R_L) * (sq X0 + sq r_dcr + r_dcr * R_L))

def m143_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m143_natF k + 1

-- ============================================================================
-- PRIVATE PURE-RW ALGEBRAIC HELPERS (ZERO AXIOMS, ZERO SIMP, ZERO OFNAT)
-- ============================================================================

private theorem m143_phasor_ext {F : Type u} {a b : m143_Phasor F}
    (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a with
  | mk ar ai =>
    cases b with
    | mk br bi =>
      dsimp only at hre him
      rw [hre, him]

private theorem m143_zero_sub {F : Type u} [OrderedField F] (a : F) :
    (0 : F) - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private theorem m143_div_self {F : Type u} [OrderedField F] {a : F} (ha : a ≠ 0) :
    a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m143_div_eq_of_mul_eq {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) (h : b * a = c) : c / b = a :=
  ((eq_div_iff_mul_eq hb).mpr h).symm

private theorem m143_div_ne_zero {F : Type u} [OrderedField F]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  intro h0
  have hm : (a / b) * b = 0 * b := congrArg (fun x => x * b) h0
  rw [div_mul_cancel a hb, zero_mul] at hm
  exact ha hm

private theorem m143_one_div_div {F : Type u} [OrderedField F]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : (1 : F) / (a / b) = b / a := by
  apply m143_div_eq_of_mul_eq (m143_div_ne_zero ha hb)
  calc
    (a / b) * (b / a) = ((a / b) * b) * (1 / a) := by
      rw [div_eq_mul_inv b a, ← one_mul (inv a), ← div_eq_mul_inv 1 a,
          ← mul_assoc (a / b) b (1 / a)]
    _ = a * (1 / a) := by rw [div_mul_cancel a hb]
    _ = 1 := mul_div_cancel_left 1 ha

private theorem m143_cancel_common_left {F : Type u} [OrderedField F]
    {k a b : F} (hk : k ≠ 0) (hb : b ≠ 0) : (k * a) / (k * b) = a / b := by
  apply m143_div_eq_of_mul_eq (mul_ne_zero hk hb)
  calc
    (k * b) * (a / b) = k * (b * (a / b)) := mul_assoc k b (a / b)
    _ = k * a := by rw [mul_div_cancel_left a hb]

private theorem m143_pMul_zInd {F : Type u} [OrderedField F] (X : F) (I : m143_Phasor F) :
    m143_pMul (m143_zInd X) I = { re := -(X * I.im), im := X * I.re } := by
  apply m143_phasor_ext
  · dsimp only [m143_pMul, m143_zInd]
    rw [zero_mul, m143_zero_sub]
  · dsimp only [m143_pMul, m143_zInd]
    rw [zero_mul, zero_add]

private theorem m143_pMul_zCap {F : Type u} [OrderedField F] (X : F) (I : m143_Phasor F) :
    m143_pMul (m143_zCap X) I = { re := X * I.im, im := -(X * I.re) } := by
  apply m143_phasor_ext
  · dsimp only [m143_pMul, m143_zCap]
    rw [zero_mul, neg_mul, m143_zero_sub, neg_neg]
  · dsimp only [m143_pMul, m143_zCap]
    rw [zero_mul, zero_add, neg_mul]

private theorem m143_pMul_zRes {F : Type u} [OrderedField F] (R : F) (I : m143_Phasor F) :
    m143_pMul (m143_zRes R) I = { re := R * I.re, im := R * I.im } := by
  apply m143_phasor_ext
  · dsimp only [m143_pMul, m143_zRes]
    rw [zero_mul, sub_zero]
  · dsimp only [m143_pMul, m143_zRes]
    rw [zero_mul, add_zero]

private theorem m143_pAdd_sub_cancel {F : Type u} [OrderedField F] (a b : m143_Phasor F) :
    m143_pAdd (m143_pSub a b) b = a := by
  apply m143_phasor_ext
  · dsimp only [m143_pAdd, m143_pSub]
    exact sub_add_cancel a.re b.re
  · dsimp only [m143_pAdd, m143_pSub]
    exact sub_add_cancel a.im b.im

private theorem m143_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m143_natF (a + b) : F) = m143_natF a + m143_natF b
  | 0 => by
      have h0 : (m143_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m143_natF (a + Nat.succ b) : F) = m143_natF (a + b) + 1 := rfl
      have hsb : (m143_natF (Nat.succ b) : F) = m143_natF b + 1 := rfl
      rw [hs, hsb, m143_natF_add a b, add_assoc]

private theorem m143_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m143_natF (a * b) : F) = m143_natF a * m143_natF b
  | 0 => by
      have h0 : (m143_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m143_natF (a * Nat.succ b) : F) = m143_natF (a * b + a) := rfl
      have hsb : (m143_natF (Nat.succ b) : F) = m143_natF b + 1 := rfl
      rw [hm, m143_natF_add (a * b) a, m143_natF_mul a b, hsb, mul_add, mul_one]

private theorem m143_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m143_natF (Nat.succ k)
  | 0 => by
      have h1 : (m143_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m143_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m143_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m143_div_mul_assoc {F : Type u} [OrderedField F] (a b c : F) :
    (a / b) * c = (a * c) / b := by
  rw [mul_comm (a / b) c, m143_mul_div_assoc, mul_comm c a]

private theorem m143_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := by rw [mul_mul_mul_comm]
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m143_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  dsimp only [sq]
  exact m143_div_mul_div a a hb hb

private theorem m143_sq_neg {F : Type u} [OrderedField F] (a : F) :
    sq (-a) = sq a := by
  dsimp only [sq]
  exact neg_mul_neg a a

private theorem m143_neg_div {F : Type u} [OrderedField F] (a b : F) :
    (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem m143_eq_zero_of_mul_left {F : Type u} [OrderedField F]
    {a b : F} (ha : a ≠ 0) (h : a * b = 0) : b = 0 := by
  apply eq_of_mul_right_cancel ha
  rw [mul_comm b a, h, zero_mul]

private theorem m143_sub_add_add_cancel {F : Type u} [OrderedField F] (a b c : F) :
    (a - c) + (b + c) = a + b := by
  calc
    (a - c) + (b + c)
      = ((a - c) + c) + b := by
          rw [add_comm b c, ← add_assoc (a - c) c b]
    _ = a + b := by rw [sub_add_cancel]

private theorem m143_add_sub_sub_cancel {F : Type u} [OrderedField F] (a b c : F) :
    (c + a) - (c - b) = a + b := by
  calc
    (c + a) - (c - b)
      = (a + c) + (-(c - b)) := by rw [add_comm c a, sub_eq_add_neg]
    _ = (a + c) + (b - c) := by rw [neg_sub]
    _ = a + (c + (b - c)) := by rw [add_assoc]
    _ = a + ((b - c) + c) := by rw [add_comm c (b - c)]
    _ = a + b := by rw [sub_add_cancel]

private theorem m143_scale_div_sq {F : Type u} [OrderedField F]
    {X0 : F} (R_L Vs : F) (hX0 : X0 ≠ 0) :
    X0 * ((R_L / sq X0) * Vs) = R_L * (Vs / X0) := by
  have hSqNe : sq X0 ≠ 0 := mul_ne_zero hX0 hX0
  apply eq_of_mul_right_cancel hX0
  calc
    (X0 * ((R_L / sq X0) * Vs)) * X0
      = (sq X0 * (R_L / sq X0)) * Vs := by
          dsimp only [sq]
          rw [mul_comm (X0 * ((R_L / (X0 * X0)) * Vs)) X0,
              ← mul_assoc X0 X0 ((R_L / (X0 * X0)) * Vs),
              ← mul_assoc (X0 * X0) (R_L / (X0 * X0)) Vs]
    _ = R_L * Vs := by rw [mul_div_cancel_left R_L hSqNe]
    _ = R_L * ((Vs / X0) * X0) := by rw [div_mul_cancel Vs hX0]
    _ = (R_L * (Vs / X0)) * X0 := (mul_assoc R_L (Vs / X0) X0).symm

private theorem m143_div_div_sq {F : Type u} [OrderedField F]
    {X0 : F} (R_L Vs : F) (hX0 : X0 ≠ 0) :
    (R_L * (Vs / X0)) / X0 = (R_L / sq X0) * Vs := by
  apply Eq.symm
  apply (eq_div_iff_mul_eq hX0).mpr
  exact m143_scale_div_sq R_L Vs hX0

private theorem m143_pMul_assoc {F : Type u} [OrderedField F]
    (a b c : m143_Phasor F) :
    m143_pMul (m143_pMul a b) c = m143_pMul a (m143_pMul b c) := by
  apply m143_phasor_ext
  · dsimp only [m143_pMul]
    rw [sub_mul, add_mul, mul_sub, mul_add]
    rw [mul_assoc a.re b.re c.re, mul_assoc a.im b.im c.re,
        mul_assoc a.re b.im c.im, mul_assoc a.im b.re c.im]
    rw [sub_eq_add_neg ((a.re * (b.re * c.re)) - (a.im * (b.im * c.re))) _,
        sub_eq_add_neg (a.re * (b.re * c.re)) (a.im * (b.im * c.re)),
        neg_add, add_assoc]
    rw [← add_assoc (-(a.im * (b.im * c.re))) (-(a.re * (b.im * c.im))) (-(a.im * (b.re * c.im)))]
    rw [add_comm (-(a.im * (b.im * c.re))) (-(a.re * (b.im * c.im)))]
    rw [add_assoc (-(a.re * (b.im * c.im))) (-(a.im * (b.im * c.re))) (-(a.im * (b.re * c.im)))]
    rw [← neg_add (a.im * (b.im * c.re)) (a.im * (b.re * c.im))]
    rw [add_comm (a.im * (b.im * c.re)) (a.im * (b.re * c.im))]
    rw [← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
  · dsimp only [m143_pMul]
    rw [sub_mul, add_mul, mul_add, mul_sub]
    rw [mul_assoc a.re b.re c.im, mul_assoc a.im b.im c.im,
        mul_assoc a.re b.im c.re, mul_assoc a.im b.re c.re]
    rw [sub_eq_add_neg (a.re * (b.re * c.im)) (a.im * (b.im * c.im)),
        sub_eq_add_neg (a.im * (b.re * c.re)) (a.im * (b.im * c.im))]
    rw [add_add_add_comm]
    rw [add_comm (a.re * (b.re * c.im)) (a.re * (b.im * c.re))]
    rw [add_comm (-(a.im * (b.im * c.im))) (a.im * (b.re * c.re))]

private theorem m143_pMul_add_left {F : Type u} [OrderedField F]
    (a b i : m143_Phasor F) :
    m143_pMul (m143_pAdd a b) i = m143_pAdd (m143_pMul a i) (m143_pMul b i) := by
  apply m143_phasor_ext
  · dsimp only [m143_pMul, m143_pAdd]
    rw [add_mul, add_mul, sub_add_sub_comm]
  · dsimp only [m143_pMul, m143_pAdd]
    rw [add_mul, add_mul, add_add_add_comm]

private theorem m143_pNormSq_mul {F : Type u} [OrderedField F]
    (z i : m143_Phasor F) :
    m143_pNormSq (m143_pMul z i) = m143_pNormSq z * m143_pNormSq i := by
  dsimp only [m143_pNormSq, m143_pMul, sq]
  have h1 : (z.re * i.re - z.im * i.im) * (z.re * i.re - z.im * i.im) =
      ((z.re * z.re) * (i.re * i.re) + (z.im * z.im) * (i.im * i.im)) -
      (((z.re * z.im) * (i.re * i.im)) + ((z.re * z.im) * (i.re * i.im))) := by
    rw [sub_mul, mul_sub, mul_sub]
    have p1 : (z.re * i.re) * (z.re * i.re) = (z.re * z.re) * (i.re * i.re) :=
      mul_mul_mul_comm z.re i.re z.re i.re
    have p2 : (z.im * i.im) * (z.im * i.im) = (z.im * z.im) * (i.im * i.im) :=
      mul_mul_mul_comm z.im i.im z.im i.im
    have p3 : (z.re * i.re) * (z.im * i.im) = (z.re * z.im) * (i.re * i.im) :=
      mul_mul_mul_comm z.re i.re z.im i.im
    have p4 : (z.im * i.im) * (z.re * i.re) = (z.re * z.im) * (i.re * i.im) := by
      rw [mul_comm (z.im * i.im) (z.re * i.re)]
      exact p3
    rw [p1, p2, p3, p4]
    rw [sub_eq_add_neg (((z.re * z.re) * (i.re * i.re)) - ((z.re * z.im) * (i.re * i.im))) _,
        sub_eq_add_neg ((z.re * z.re) * (i.re * i.re)) ((z.re * z.im) * (i.re * i.im)),
        sub_eq_add_neg ((z.re * z.im) * (i.re * i.im)) ((z.im * z.im) * (i.im * i.im)),
        neg_add, neg_neg]
    rw [add_assoc ((z.re * z.re) * (i.re * i.re)) _ _]
    rw [← add_assoc (-((z.re * z.im) * (i.re * i.im))) (-((z.re * z.im) * (i.re * i.im))) _]
    rw [add_comm (-((z.re * z.im) * (i.re * i.im)) + -((z.re * z.im) * (i.re * i.im))) _]
    rw [← add_assoc ((z.re * z.re) * (i.re * i.re)) ((z.im * z.im) * (i.im * i.im)) _]
    rw [← neg_add, ← sub_eq_add_neg]
  have h2 : (z.re * i.im + z.im * i.re) * (z.re * i.im + z.im * i.re) =
      ((z.re * z.re) * (i.im * i.im) + (z.im * z.im) * (i.re * i.re)) +
      (((z.re * z.im) * (i.re * i.im)) + ((z.re * z.im) * (i.re * i.im))) := by
    rw [add_mul, mul_add, mul_add]
    have q1 : (z.re * i.im) * (z.re * i.im) = (z.re * z.re) * (i.im * i.im) :=
      mul_mul_mul_comm z.re i.im z.re i.im
    have q2 : (z.im * i.re) * (z.im * i.re) = (z.im * z.im) * (i.re * i.re) :=
      mul_mul_mul_comm z.im i.re z.im i.re
    have q3 : (z.re * i.im) * (z.im * i.re) = (z.re * z.im) * (i.re * i.im) := by
      rw [mul_mul_mul_comm z.re i.im z.im i.re, mul_comm i.im i.re]
    have q4 : (z.im * i.re) * (z.re * i.im) = (z.re * z.im) * (i.re * i.im) := by
      rw [mul_comm (z.im * i.re) (z.re * i.im)]
      exact q3
    rw [q1, q2, q3, q4]
    rw [add_add_add_comm,
        add_comm ((z.re * z.im) * (i.re * i.im)) ((z.im * z.im) * (i.re * i.re)),
        ← add_add_add_comm]
  rw [h1, h2, m143_sub_add_add_cancel]
  rw [add_mul, mul_add, mul_add]
  rw [add_add_add_comm ((z.re * z.re) * (i.re * i.re)) ((z.im * z.im) * (i.im * i.im))
        ((z.re * z.re) * (i.im * i.im)) ((z.im * z.im) * (i.re * i.re))]
  rw [add_comm ((z.im * z.im) * (i.im * i.im)) ((z.im * z.im) * (i.re * i.re))]

private theorem m143_pActivePower_add_left {F : Type u} [OrderedField F]
    (u w i : m143_Phasor F) :
    m143_pActivePower (m143_pAdd u w) i = m143_pActivePower u i + m143_pActivePower w i := by
  dsimp only [m143_pActivePower, m143_pAdd]
  rw [add_mul, add_mul, add_add_add_comm]

private theorem m143_pActivePower_add_right {F : Type u} [OrderedField F]
    (v a b : m143_Phasor F) :
    m143_pActivePower v (m143_pAdd a b) = m143_pActivePower v a + m143_pActivePower v b := by
  dsimp only [m143_pActivePower, m143_pAdd]
  rw [mul_add, mul_add, add_add_add_comm]

private theorem m143_pReactivePower_add_left {F : Type u} [OrderedField F]
    (u w i : m143_Phasor F) :
    m143_pReactivePower (m143_pAdd u w) i =
      m143_pReactivePower u i + m143_pReactivePower w i := by
  dsimp only [m143_pReactivePower, m143_pAdd]
  rw [add_mul, add_mul, sub_add_sub_comm]

private theorem m143_pReactivePower_add_right {F : Type u} [OrderedField F]
    (v a b : m143_Phasor F) :
    m143_pReactivePower v (m143_pAdd a b) =
      m143_pReactivePower v a + m143_pReactivePower v b := by
  dsimp only [m143_pReactivePower, m143_pAdd]
  rw [mul_add, mul_add, sub_add_sub_comm]

-- ============================================================================
-- THEOREM 1: EMERGENT PHASOR BRANCH POWER & T-JUNCTION TELLEGEN BALANCE
-- ============================================================================
theorem m143_emergent_phasor_branch_and_t_junction_power_conservation
    {F : Type u} [OrderedField F]
    (Z I V_s V_C V_L V_1 V_2 I_in I_shunt I_L : m143_Phasor F)
    (hDrop1 : m143_pSub V_s V_C = V_1)
    (hDrop2 : m143_pSub V_C V_L = V_2)
    (hKCL : I_in = m143_pAdd I_shunt I_L) :
    m143_pActivePower (m143_pMul Z I) I = Z.re * m143_pNormSq I ∧
    m143_pReactivePower (m143_pMul Z I) I = Z.im * m143_pNormSq I ∧
    m143_pActivePower V_s I_in =
      ((m143_pActivePower V_1 I_in + m143_pActivePower V_C I_shunt) +
        m143_pActivePower V_2 I_L) + m143_pActivePower V_L I_L ∧
    m143_pReactivePower V_s I_in =
      ((m143_pReactivePower V_1 I_in + m143_pReactivePower V_C I_shunt) +
        m143_pReactivePower V_2 I_L) + m143_pReactivePower V_L I_L := by
  have hAct : m143_pActivePower (m143_pMul Z I) I = Z.re * m143_pNormSq I := by
    dsimp only [m143_pActivePower, m143_pMul, m143_pNormSq, sq]
    rw [sub_mul, add_mul]
    have hCross : (Z.im * I.re) * I.im = (Z.im * I.im) * I.re := by
      rw [mul_assoc Z.im I.re I.im, mul_comm I.re I.im, ← mul_assoc Z.im I.im I.re]
    rw [hCross, m143_sub_add_add_cancel]
    rw [mul_assoc Z.re I.re I.re, mul_assoc Z.re I.im I.im, ← mul_add]
  have hReact : m143_pReactivePower (m143_pMul Z I) I = Z.im * m143_pNormSq I := by
    dsimp only [m143_pReactivePower, m143_pMul, m143_pNormSq, sq]
    rw [add_mul, sub_mul]
    have hCross : (Z.re * I.im) * I.re = (Z.re * I.re) * I.im := by
      rw [mul_assoc Z.re I.im I.re, mul_comm I.im I.re, ← mul_assoc Z.re I.re I.im]
    rw [hCross, m143_add_sub_sub_cancel]
    rw [mul_assoc Z.im I.re I.re, mul_assoc Z.im I.im I.im, ← mul_add]
  have hVs : V_s = m143_pAdd V_1 V_C := by
    rw [← hDrop1, m143_pAdd_sub_cancel]
  have hVC : V_C = m143_pAdd V_2 V_L := by
    rw [← hDrop2, m143_pAdd_sub_cancel]
  have hTAct : m143_pActivePower V_s I_in =
      ((m143_pActivePower V_1 I_in + m143_pActivePower V_C I_shunt) +
        m143_pActivePower V_2 I_L) + m143_pActivePower V_L I_L := by
    calc
      m143_pActivePower V_s I_in
        = m143_pActivePower (m143_pAdd V_1 V_C) I_in := by rw [hVs]
      _ = m143_pActivePower V_1 I_in + m143_pActivePower V_C (m143_pAdd I_shunt I_L) := by
            rw [m143_pActivePower_add_left, ← hKCL]
      _ = m143_pActivePower V_1 I_in +
            (m143_pActivePower V_C I_shunt + m143_pActivePower (m143_pAdd V_2 V_L) I_L) := by
            rw [m143_pActivePower_add_right, ← hVC]
      _ = ((m143_pActivePower V_1 I_in + m143_pActivePower V_C I_shunt) +
            m143_pActivePower V_2 I_L) + m143_pActivePower V_L I_L := by
            rw [m143_pActivePower_add_left,
                ← add_assoc (m143_pActivePower V_1 I_in) (m143_pActivePower V_C I_shunt) _,
                ← add_assoc]
  have hTReact : m143_pReactivePower V_s I_in =
      ((m143_pReactivePower V_1 I_in + m143_pReactivePower V_C I_shunt) +
        m143_pReactivePower V_2 I_L) + m143_pReactivePower V_L I_L := by
    calc
      m143_pReactivePower V_s I_in
        = m143_pReactivePower (m143_pAdd V_1 V_C) I_in := by rw [hVs]
      _ = m143_pReactivePower V_1 I_in + m143_pReactivePower V_C (m143_pAdd I_shunt I_L) := by
            rw [m143_pReactivePower_add_left, ← hKCL]
      _ = m143_pReactivePower V_1 I_in +
            (m143_pReactivePower V_C I_shunt + m143_pReactivePower (m143_pAdd V_2 V_L) I_L) := by
            rw [m143_pReactivePower_add_right, ← hVC]
      _ = ((m143_pReactivePower V_1 I_in + m143_pReactivePower V_C I_shunt) +
            m143_pReactivePower V_2 I_L) + m143_pReactivePower V_L I_L := by
            rw [m143_pReactivePower_add_left,
                ← add_assoc (m143_pReactivePower V_1 I_in) (m143_pReactivePower V_C I_shunt) _,
                ← add_assoc]
  exact ⟨hAct, hReact, hTAct, hTReact⟩

-- ============================================================================
-- THEOREM 2: BOUCHEROT LCL T-NETWORK LOAD-INDEPENDENT CONSTANT CURRENT
-- ============================================================================
theorem m143_boucherot_lcl_load_independent_constant_current
    {F : Type u} [OrderedField F]
    {X0 R_L Vs : F}
    {I_in I_shunt I_L V_C V_L : m143_Phasor F}
    (hX0 : X0 ≠ 0)
    (hB1 : m143_pSub (m143_vSrc Vs) V_C = m143_pMul (m143_zInd X0) I_in)
    (hBsh : V_C = m143_pMul (m143_zCap X0) I_shunt)
    (hB2 : m143_pSub V_C V_L = m143_pMul (m143_zInd X0) I_L)
    (hBL : V_L = m143_pMul (m143_zRes R_L) I_L)
    (hKCL : I_in = m143_pAdd I_shunt I_L) :
    I_L = { re := 0, im := -(Vs / X0) } ∧
    m143_pNormSq I_L = sq (Vs / X0) ∧
    V_L = { re := 0, im := -(R_L * (Vs / X0)) } ∧
    V_C = { re := Vs, im := -(R_L * (Vs / X0)) } := by
  rw [m143_pMul_zInd] at hB1
  rw [m143_pMul_zCap] at hBsh
  rw [m143_pMul_zInd] at hB2
  rw [m143_pMul_zRes] at hBL
  have h1_re := congrArg m143_Phasor.re hB1
  have h1_im := congrArg m143_Phasor.im hB1
  have hc_re := congrArg m143_Phasor.re hBsh
  have hc_im := congrArg m143_Phasor.im hBsh
  have hk_re := congrArg m143_Phasor.re hKCL
  have hk_im := congrArg m143_Phasor.im hKCL
  dsimp only [m143_pSub, m143_vSrc, m143_pAdd] at h1_re h1_im hc_re hc_im hk_re hk_im
  rw [m143_zero_sub] at h1_im
  have hIL_re : I_L.re = 0 := by
    rw [hc_im, neg_neg, hk_re, mul_add] at h1_im
    have hCancel : X0 * I_shunt.re + 0 = X0 * I_shunt.re + X0 * I_L.re := by
      rw [add_zero]
      exact h1_im
    exact m143_eq_zero_of_mul_left hX0 (add_left_cancel hCancel).symm
  have hIL_im : I_L.im = -(Vs / X0) := by
    rw [hc_re, hk_im, mul_add, neg_add, sub_eq_add_neg] at h1_re
    have hEq : Vs = -(X0 * I_L.im) := by
      apply add_right_cancel (c := -(X0 * I_shunt.im))
      rw [h1_re, add_comm (-(X0 * I_shunt.im)) (-(X0 * I_L.im))]
    have hMul : X0 * I_L.im = -Vs := by
      rw [hEq, neg_neg]
    rw [(eq_div_iff_mul_eq hX0).mpr hMul, m143_neg_div]
  have hIL : I_L = { re := 0, im := -(Vs / X0) } := m143_phasor_ext hIL_re hIL_im
  have hNorm : m143_pNormSq I_L = sq (Vs / X0) := by
    rw [hIL]
    dsimp only [m143_pNormSq]
    have hSq0 : sq (0 : F) = 0 := mul_zero 0
    rw [hSq0, zero_add, m143_sq_neg]
  have hVL : V_L = { re := 0, im := -(R_L * (Vs / X0)) } := by
    rw [hBL, hIL]
    dsimp only
    rw [mul_zero, mul_neg]
  have hVC : V_C = { re := Vs, im := -(R_L * (Vs / X0)) } := by
    have h2_re := congrArg m143_Phasor.re hB2
    have h2_im := congrArg m143_Phasor.im hB2
    rw [hVL, hIL] at h2_re h2_im
    dsimp only [m143_pSub] at h2_re h2_im
    rw [sub_zero, mul_neg, neg_neg, mul_div_cancel_left Vs hX0] at h2_re
    rw [mul_zero] at h2_im
    exact m143_phasor_ext h2_re (sub_eq_zero_iff.mp h2_im)
  exact ⟨hIL, hNorm, hVL, hVC⟩

-- ============================================================================
-- THEOREM 3: BOUCHEROT LCL ALL-LOAD UNITY POWER FACTOR & IMMITTANCE GYRATION
-- ============================================================================
theorem m143_boucherot_lcl_all_load_unity_power_factor_gyration
    {F : Type u} [OrderedField F]
    {X0 R_L Vs : F}
    {I_in I_shunt I_L V_C V_L : m143_Phasor F}
    (hX0 : X0 ≠ 0)
    (hB1 : m143_pSub (m143_vSrc Vs) V_C = m143_pMul (m143_zInd X0) I_in)
    (hBsh : V_C = m143_pMul (m143_zCap X0) I_shunt)
    (hB2 : m143_pSub V_C V_L = m143_pMul (m143_zInd X0) I_L)
    (hBL : V_L = m143_pMul (m143_zRes R_L) I_L)
    (hKCL : I_in = m143_pAdd I_shunt I_L) :
    I_in = { re := (R_L / sq X0) * Vs, im := 0 } ∧
    m143_pReactivePower (m143_vSrc Vs) I_in = 0 ∧
    m143_pActivePower (m143_vSrc Vs) I_in = m143_pActivePower V_L I_L ∧
    (R_L ≠ 0 → m143_pMul (m143_zRes (sq X0 / R_L)) I_in = m143_vSrc Vs ∧
               (sq X0 / R_L) * R_L = sq X0) := by
  have hCC := m143_boucherot_lcl_load_independent_constant_current
    hX0 hB1 hBsh hB2 hBL hKCL
  have hB1' := hB1
  rw [m143_pMul_zInd, hCC.2.2.2] at hB1'
  have h1_re := congrArg m143_Phasor.re hB1'
  have h1_im := congrArg m143_Phasor.im hB1'
  dsimp only [m143_pSub, m143_vSrc] at h1_re h1_im
  rw [sub_self] at h1_re
  rw [m143_zero_sub, neg_neg] at h1_im
  have hIin_im : I_in.im = 0 :=
    m143_eq_zero_of_mul_left hX0 (eq_zero_of_neg_eq_zero h1_re.symm)
  have hIin_re : I_in.re = (R_L / sq X0) * Vs := by
    rw [(eq_div_iff_mul_eq hX0).mpr h1_im.symm]
    exact m143_div_div_sq R_L Vs hX0
  have hIin : I_in = { re := (R_L / sq X0) * Vs, im := 0 } :=
    m143_phasor_ext hIin_re hIin_im
  have hQ0 : m143_pReactivePower (m143_vSrc Vs) I_in = 0 := by
    rw [hIin]
    dsimp only [m143_pReactivePower, m143_vSrc]
    rw [zero_mul, mul_zero, sub_self]
  have hPeq : m143_pActivePower (m143_vSrc Vs) I_in = m143_pActivePower V_L I_L := by
    rw [hIin, hCC.2.2.1, hCC.1]
    dsimp only [m143_pActivePower, m143_vSrc]
    rw [zero_mul, add_zero, zero_add, neg_mul_neg]
    calc
      Vs * ((R_L / sq X0) * Vs)
        = (R_L / sq X0) * sq Vs := by
            dsimp only [sq]
            rw [mul_comm Vs ((R_L / (X0 * X0)) * Vs), mul_assoc]
      _ = (R_L * sq Vs) / sq X0 := m143_div_mul_assoc R_L (sq X0) (sq Vs)
      _ = R_L * (sq Vs / sq X0) := (m143_mul_div_assoc R_L (sq Vs) (sq X0)).symm
      _ = R_L * sq (Vs / X0) := by rw [← m143_sq_div Vs hX0]
      _ = (R_L * (Vs / X0)) * (Vs / X0) := (mul_assoc R_L (Vs / X0) (Vs / X0)).symm
  have hGyr : R_L ≠ 0 → m143_pMul (m143_zRes (sq X0 / R_L)) I_in = m143_vSrc Vs ∧
                        (sq X0 / R_L) * R_L = sq X0 := by
    intro hRL_ne
    have hSqNe : sq X0 ≠ 0 := mul_ne_zero hX0 hX0
    refine ⟨?_, div_mul_cancel (sq X0) hRL_ne⟩
    rw [m143_pMul_zRes, hIin]
    apply m143_phasor_ext
    · dsimp only [m143_vSrc]
      rw [← mul_assoc, m143_div_mul_div (sq X0) R_L hRL_ne hSqNe, mul_comm R_L (sq X0)]
      rw [m143_div_self (mul_ne_zero hSqNe hRL_ne), one_mul]
    · dsimp only [m143_vSrc]
      exact mul_zero _
  exact ⟨hIin, hQ0, hPeq, hGyr⟩

-- ============================================================================
-- THEOREM 4: BOUCHEROT DEAD-SHORT ZERO-SOURCE-CURRENT IMMUNITY VS OPEN-CIRCUIT
-- ============================================================================
theorem m143_dead_short_zero_source_current_vs_open_circuit_divergence
    {F : Type u} [OrderedField F]
    {X0 Vs : F}
    (hX0_pos : (0 : F) < X0)
    (hVs_pos : (0 : F) < Vs) :
    -- Part A: Dead-short (R_L = 0) clamps I_L = (0, -Vs/X0) while dropping I_in to EXACT ZERO!
    (∀ (I_in I_shunt I_L V_C V_L : m143_Phasor F),
      m143_pSub (m143_vSrc Vs) V_C = m143_pMul (m143_zInd X0) I_in →
      V_C = m143_pMul (m143_zCap X0) I_shunt →
      m143_pSub V_C V_L = m143_pMul (m143_zInd X0) I_L →
      V_L = m143_pMul (m143_zRes 0) I_L →
      I_in = m143_pAdd I_shunt I_L →
      I_in = m143_pZero ∧
      m143_pActivePower (m143_vSrc Vs) I_in = 0 ∧
      I_L = { re := 0, im := -(Vs / X0) } ∧
      m143_pNormSq I_L = sq (Vs / X0) ∧
      V_C = { re := Vs, im := 0 }) ∧
    -- Part B: Unbounded growth of I_in and V_C as R_L grows toward open-circuit
    (∀ (M : F), (0 : F) < M →
      ∃ (R_L : F) (I_in I_shunt I_L V_C V_L : m143_Phasor F),
        (0 : F) < R_L ∧
        m143_pSub (m143_vSrc Vs) V_C = m143_pMul (m143_zInd X0) I_in ∧
        V_C = m143_pMul (m143_zCap X0) I_shunt ∧
        m143_pSub V_C V_L = m143_pMul (m143_zInd X0) I_L ∧
        V_L = m143_pMul (m143_zRes R_L) I_L ∧
        I_in = m143_pAdd I_shunt I_L ∧
        M < I_in.re ∧
        M < -V_C.im ∧
        sq M < m143_pNormSq V_C) := by
  have hX0_ne : X0 ≠ 0 := ne_of_gt hX0_pos
  have hVs_ne : Vs ≠ 0 := ne_of_gt hVs_pos
  have hSqX0_pos : (0 : F) < sq X0 := sq_pos_of_ne_zero hX0_ne
  have hSqX0_ne : sq X0 ≠ 0 := ne_of_gt hSqX0_pos
  refine ⟨?_, ?_⟩
  · intro I_in I_shunt I_L V_C V_L hB1 hBsh hB2 hBL hKCL
    have hCC := m143_boucherot_lcl_load_independent_constant_current
      hX0_ne hB1 hBsh hB2 hBL hKCL
    have hUPF := m143_boucherot_lcl_all_load_unity_power_factor_gyration
      hX0_ne hB1 hBsh hB2 hBL hKCL
    have hZeroDiv : (0 : F) / sq X0 = 0 := by
      rw [div_eq_mul_inv, zero_mul]
    have hIin0 : I_in = m143_pZero := by
      rw [hUPF.1, hZeroDiv, zero_mul]
      rfl
    have hPin0 : m143_pActivePower (m143_vSrc Vs) I_in = 0 := by
      rw [hIin0]
      dsimp only [m143_pActivePower, m143_vSrc, m143_pZero]
      rw [mul_zero, zero_mul, add_zero]
    have hVC0 : V_C = { re := Vs, im := 0 } := by
      rw [hCC.2.2.2, zero_mul, neg_zero]
    exact ⟨hIin0, hPin0, hCC.1, hCC.2.1, hVC0⟩
  · intro M hM_pos
    let Mp1 : F := M + 1
    have hMp1_pos : (0 : F) < Mp1 := add_pos hM_pos OrderedField.zero_lt_one
    have hSumX_pos : (0 : F) < sq X0 + X0 := add_pos hSqX0_pos hX0_pos
    let R_L : F := (Mp1 * (sq X0 + X0)) / Vs
    have hRL_pos : (0 : F) < R_L := div_pos (OrderedField.mul_pos hMp1_pos hSumX_pos) hVs_pos
    let I_in : m143_Phasor F := { re := (R_L / sq X0) * Vs, im := 0 }
    let I_shunt : m143_Phasor F := { re := (R_L / sq X0) * Vs, im := Vs / X0 }
    let I_L : m143_Phasor F := { re := 0, im := -(Vs / X0) }
    let V_C : m143_Phasor F := { re := Vs, im := -(R_L * (Vs / X0)) }
    let V_L : m143_Phasor F := { re := 0, im := -(R_L * (Vs / X0)) }
    have hScale : X0 * ((R_L / sq X0) * Vs) = R_L * (Vs / X0) :=
      m143_scale_div_sq R_L Vs hX0_ne
    have hB1 : m143_pSub (m143_vSrc Vs) V_C = m143_pMul (m143_zInd X0) I_in := by
      rw [m143_pMul_zInd]
      apply m143_phasor_ext
      · dsimp only [m143_pSub, m143_vSrc, V_C, I_in]
        rw [sub_self, mul_zero, neg_zero]
      · dsimp only [m143_pSub, m143_vSrc, V_C, I_in]
        rw [m143_zero_sub, neg_neg, hScale]
    have hBsh : V_C = m143_pMul (m143_zCap X0) I_shunt := by
      rw [m143_pMul_zCap]
      apply m143_phasor_ext
      · dsimp only [V_C, I_shunt]
        rw [mul_div_cancel_left Vs hX0_ne]
      · dsimp only [V_C, I_shunt]
        rw [hScale]
    have hB2 : m143_pSub V_C V_L = m143_pMul (m143_zInd X0) I_L := by
      rw [m143_pMul_zInd]
      apply m143_phasor_ext
      · dsimp only [m143_pSub, V_C, V_L, I_L]
        rw [sub_zero, mul_neg, neg_neg, mul_div_cancel_left Vs hX0_ne]
      · dsimp only [m143_pSub, V_C, V_L, I_L]
        rw [sub_self, mul_zero]
    have hBL : V_L = m143_pMul (m143_zRes R_L) I_L := by
      rw [m143_pMul_zRes]
      apply m143_phasor_ext
      · dsimp only [V_L, I_L]
        rw [mul_zero]
      · dsimp only [V_L, I_L]
        rw [mul_neg]
    have hKCL : I_in = m143_pAdd I_shunt I_L := by
      apply m143_phasor_ext
      · dsimp only [I_in, m143_pAdd, I_shunt, I_L]
        rw [add_zero]
      · dsimp only [I_in, m143_pAdd, I_shunt, I_L]
        rw [add_neg_cancel]
    have hRL_mul_Vs : R_L * Vs = Mp1 * (sq X0 + X0) :=
      div_mul_cancel (Mp1 * (sq X0 + X0)) hVs_ne
    have hM_lt_Mp1 : M < Mp1 := by
      dsimp only [Mp1]
      apply lt_of_sub_pos
      rw [add_comm M 1, add_sub_cancel]
      exact OrderedField.zero_lt_one
    have hIin_gt : M < I_in.re := by
      dsimp only [I_in]
      have hRe : (R_L / sq X0) * Vs = Mp1 + (Mp1 * X0) / sq X0 := by
        rw [m143_div_mul_assoc, hRL_mul_Vs, mul_add]
        rw [div_eq_mul_inv (Mp1 * sq X0 + Mp1 * X0) (sq X0), add_mul,
            ← div_eq_mul_inv (Mp1 * sq X0) (sq X0),
            mul_div_cancel_right Mp1 hSqX0_ne, ← div_eq_mul_inv]
      rw [hRe]
      have hExtra : (0 : F) < (Mp1 * X0) / sq X0 :=
        div_pos (OrderedField.mul_pos hMp1_pos hX0_pos) hSqX0_pos
      have hStep : Mp1 < Mp1 + (Mp1 * X0) / sq X0 := by
        apply lt_of_sub_pos
        rw [add_comm Mp1 _, add_sub_cancel]
        exact hExtra
      exact OrderedField.lt_trans hM_lt_Mp1 hStep
    have hVCim_gt : M < -V_C.im := by
      dsimp only [V_C]
      rw [neg_neg, m143_mul_div_assoc, hRL_mul_Vs, mul_add]
      have hSplit : (Mp1 * sq X0 + Mp1 * X0) / X0 = Mp1 * X0 + Mp1 := by
        rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv (Mp1 * sq X0) X0,
            ← div_eq_mul_inv (Mp1 * X0) X0]
        dsimp only [sq]
        rw [← mul_assoc Mp1 X0 X0, mul_div_cancel_right (Mp1 * X0) hX0_ne,
            mul_div_cancel_right Mp1 hX0_ne]
      rw [hSplit]
      have hStep : Mp1 < Mp1 * X0 + Mp1 := by
        apply lt_of_sub_pos
        rw [add_sub_cancel]
        exact OrderedField.mul_pos hMp1_pos hX0_pos
      exact OrderedField.lt_trans hM_lt_Mp1 hStep
    have hNormVC_gt : sq M < m143_pNormSq V_C := by
      have hNegPos : (0 : F) < -V_C.im := OrderedField.lt_trans hM_pos hVCim_gt
      have hSqLt : sq M < sq (-V_C.im) := by
        dsimp only [sq]
        exact OrderedField.lt_trans
          (mul_lt_mul_of_pos_right hVCim_gt hM_pos)
          (mul_lt_mul_of_pos_left hVCim_gt hNegPos)
      rw [m143_sq_neg] at hSqLt
      have hNormStep : sq V_C.im < m143_pNormSq V_C := by
        dsimp only [m143_pNormSq, V_C]
        apply lt_of_sub_pos
        rw [add_sub_cancel]
        exact sq_pos_of_ne_zero hVs_ne
      exact OrderedField.lt_trans hSqLt hNormStep
    exact ⟨R_L, I_in, I_shunt, I_L, V_C, V_L, hRL_pos, hB1, hBsh, hB2, hBL, hKCL,
           hIin_gt, hVCim_gt, hNormVC_gt⟩

-- ============================================================================
-- THEOREM 5: DUAL C-L-C PI-NETWORK & REACTANCE-DUAL C-L-C RECIPROCITY
-- ============================================================================
theorem m143_dual_clc_pi_network_cv_to_cc_reciprocity
    {F : Type u} [OrderedField F]
    {X0 R_L G_L Vs Is : F}
    (hX0 : X0 ≠ 0) :
    -- (A) Reactance-dual C-L-C T-network / L-C-L Pi-network: +90 deg leading I_L = (0, +Vs / X0)
    (∀ (I_in I_p1 I_ser I_p2 I_L V_L : m143_Phasor F),
      (m143_vSrc Vs) = m143_pMul (m143_zInd X0) I_p1 →
      m143_pSub (m143_vSrc Vs) V_L = m143_pMul (m143_zCap X0) I_ser →
      V_L = m143_pMul (m143_zInd X0) I_p2 →
      V_L = m143_pMul (m143_zRes R_L) I_L →
      I_in = m143_pAdd I_p1 I_ser →
      I_ser = m143_pAdd I_p2 I_L →
      I_L = { re := 0, im := Vs / X0 } ∧
      I_in = { re := (R_L / sq X0) * Vs, im := 0 }) ∧
    -- (B) Planar-dual C-L-C Pi-network driven by current source I_s = (Is, 0): reciprocal CC-to-CV!
    (∀ (V_1 V_L I_p1 I_ser I_p2 I_L : m143_Phasor F),
      V_1 = m143_pMul (m143_zCap X0) I_p1 →
      m143_pSub V_1 V_L = m143_pMul (m143_zInd X0) I_ser →
      V_L = m143_pMul (m143_zCap X0) I_p2 →
      I_L = m143_pMul (m143_zRes G_L) V_L →
      m143_iSrc Is = m143_pAdd I_p1 I_ser →
      I_ser = m143_pAdd I_p2 I_L →
      V_L = { re := 0, im := -(X0 * Is) } ∧
      V_1 = { re := (G_L * sq X0) * Is, im := 0 }) := by
  refine ⟨?_, ?_⟩
  · intro I_in I_p1 I_ser I_p2 I_L V_L hP1 hSer hP2 hLoad hKin hKout
    rw [m143_pMul_zInd] at hP1
    rw [m143_pMul_zCap] at hSer
    rw [m143_pMul_zInd] at hP2
    rw [m143_pMul_zRes] at hLoad
    have hSer_re := congrArg m143_Phasor.re hSer
    have hSer_im := congrArg m143_Phasor.im hSer
    have hP2_re := congrArg m143_Phasor.re hP2
    have hP2_im := congrArg m143_Phasor.im hP2
    have hKo_re := congrArg m143_Phasor.re hKout
    have hKo_im := congrArg m143_Phasor.im hKout
    dsimp only [m143_pSub, m143_vSrc, m143_pAdd] at hSer_re hSer_im hP2_re hP2_im hKo_re hKo_im
    rw [m143_zero_sub] at hSer_im
    have hIL_re : I_L.re = 0 := by
      have hSer_im' := hSer_im
      rw [hP2_im, hKo_re, mul_add, neg_add] at hSer_im'
      have hCancel : -(X0 * I_p2.re) + 0 = -(X0 * I_p2.re) + -(X0 * I_L.re) := by
        rw [add_zero]
        exact hSer_im'
      have hNeg0 : -(X0 * I_L.re) = 0 := (add_left_cancel hCancel).symm
      exact m143_eq_zero_of_mul_left hX0 (eq_zero_of_neg_eq_zero hNeg0)
    have hIL_im : I_L.im = Vs / X0 := by
      have hSer_re' := hSer_re
      rw [hP2_re, sub_eq_add_neg, neg_neg, hKo_im, mul_add] at hSer_re'
      have hMul : X0 * I_L.im = Vs := by
        apply add_left_cancel (a := X0 * I_p2.im)
        rw [← hSer_re', add_comm (X0 * I_p2.im) Vs]
      exact (eq_div_iff_mul_eq hX0).mpr hMul
    have hIL : I_L = { re := 0, im := Vs / X0 } := m143_phasor_ext hIL_re hIL_im
    have hVL : V_L = { re := 0, im := R_L * (Vs / X0) } := by
      rw [hLoad, hIL]
      dsimp only
      rw [mul_zero]
    have hP1_re := congrArg m143_Phasor.re hP1
    have hP1_im := congrArg m143_Phasor.im hP1
    dsimp only [m143_vSrc] at hP1_re hP1_im
    have hIp1_re : I_p1.re = 0 := m143_eq_zero_of_mul_left hX0 hP1_im.symm
    have hIp1_im : I_p1.im = -(Vs / X0) := by
      have hMul : X0 * I_p1.im = -Vs := by
        rw [hP1_re, neg_neg]
      rw [(eq_div_iff_mul_eq hX0).mpr hMul, m143_neg_div]
    rw [hVL] at hSer_re hSer_im
    rw [sub_zero] at hSer_re
    have hIser_im : I_ser.im = Vs / X0 := (eq_div_iff_mul_eq hX0).mpr hSer_re.symm
    have hIser_re : I_ser.re = (R_L / sq X0) * Vs := by
      have hPos : X0 * I_ser.re = R_L * (Vs / X0) := by
        have hNeg := congrArg Neg.neg hSer_im
        dsimp only at hNeg
        rw [neg_neg, neg_neg] at hNeg
        exact hNeg.symm
      rw [(eq_div_iff_mul_eq hX0).mpr hPos]
      exact m143_div_div_sq R_L Vs hX0
    have hIin : I_in = { re := (R_L / sq X0) * Vs, im := 0 } := by
      rw [hKin]
      apply m143_phasor_ext
      · dsimp only [m143_pAdd]
        rw [hIp1_re, hIser_re, zero_add]
      · dsimp only [m143_pAdd]
        rw [hIp1_im, hIser_im, neg_add_cancel]
    exact ⟨hIL, hIin⟩
  · intro V_1 V_L I_p1 I_ser I_p2 I_L hP1 hSer hP2 hLoad hKin hKout
    rw [m143_pMul_zCap] at hP1
    rw [m143_pMul_zInd] at hSer
    rw [m143_pMul_zCap] at hP2
    rw [m143_pMul_zRes] at hLoad
    have hP1_re := congrArg m143_Phasor.re hP1
    have hP1_im := congrArg m143_Phasor.im hP1
    have hSer_re := congrArg m143_Phasor.re hSer
    have hSer_im := congrArg m143_Phasor.im hSer
    have hKi_re := congrArg m143_Phasor.re hKin
    have hKi_im := congrArg m143_Phasor.im hKin
    dsimp only [m143_pSub, m143_iSrc, m143_pAdd] at hP1_re hP1_im hSer_re hSer_im hKi_re hKi_im
    have hVL_im : V_L.im = -(X0 * Is) := by
      have hSer_im' := hSer_im
      rw [hP1_im, sub_eq_add_neg] at hSer_im'
      have hVLimNeg : -V_L.im = X0 * Is := by
        apply add_left_cancel (a := -(X0 * I_p1.re))
        rw [hSer_im', hKi_re, mul_add]
        rw [← add_assoc (-(X0 * I_p1.re)) (X0 * I_p1.re) (X0 * I_ser.re),
            neg_add_cancel, zero_add]
      have hNeg := congrArg Neg.neg hVLimNeg
      rw [neg_neg] at hNeg
      exact hNeg
    have hVL_re : V_L.re = 0 := by
      have hSer_re' := hSer_re
      rw [hP1_re] at hSer_re'
      have hZeroSum : X0 * I_p1.im + X0 * I_ser.im = 0 := by
        rw [← mul_add, ← hKi_im, mul_zero]
      have hSub : (X0 * I_p1.im - V_L.re) + (X0 * I_ser.im) = 0 := by
        rw [hSer_re', neg_add_cancel]
      rw [sub_eq_add_neg, add_assoc, add_comm (-V_L.re) (X0 * I_ser.im),
          ← add_assoc, hZeroSum, zero_add] at hSub
      exact eq_zero_of_neg_eq_zero hSub
    have hVL : V_L = { re := 0, im := -(X0 * Is) } := m143_phasor_ext hVL_re hVL_im
    have hIL : I_L = { re := 0, im := -(G_L * (X0 * Is)) } := by
      rw [hLoad, hVL]
      dsimp only
      rw [mul_zero, mul_neg]
    rw [hVL] at hP2
    have hP2_re := congrArg m143_Phasor.re hP2
    have hP2_im := congrArg m143_Phasor.im hP2
    dsimp only at hP2_re hP2_im
    have hIp2_im : I_p2.im = 0 := m143_eq_zero_of_mul_left hX0 hP2_re.symm
    have hIp2_re : I_p2.re = Is := by
      have hNeg := congrArg Neg.neg hP2_im
      rw [neg_neg, neg_neg] at hNeg
      exact eq_of_mul_right_cancel hX0 (by rw [mul_comm I_p2.re X0, ← hNeg, mul_comm X0 Is])
    have hIser : I_ser = { re := Is, im := -(G_L * (X0 * Is)) } := by
      rw [hKout, hIL]
      apply m143_phasor_ext
      · dsimp only [m143_pAdd]
        rw [hIp2_re, add_zero]
      · dsimp only [m143_pAdd]
        rw [hIp2_im, zero_add]
    rw [hVL, hIser] at hSer_re hSer_im
    rw [sub_zero, mul_neg, neg_neg] at hSer_re
    have hV1_re : V_1.re = (G_L * sq X0) * Is := by
      rw [hSer_re]
      dsimp only [sq]
      rw [← mul_assoc X0 G_L (X0 * Is), mul_comm X0 G_L,
          mul_assoc G_L X0 (X0 * Is), ← mul_assoc X0 X0 Is,
          ← mul_assoc G_L (X0 * X0) Is]
    have hV1_im : V_1.im = 0 := by
      rw [sub_eq_add_neg, neg_neg] at hSer_im
      apply add_right_cancel (c := X0 * Is)
      rw [hSer_im, zero_add]
    exact ⟨hVL, m143_phasor_ext hV1_re hV1_im⟩

-- ============================================================================
-- THEOREM 6: GENERAL 3-REACTANCE T-NETWORK MASTER TRANSFER EQUATION
-- ============================================================================
theorem m143_general_reactive_t_master_transfer_relation
    {F : Type u} [OrderedField F]
    {X1 Xcf X2 R_L : F}
    {V_s V_C V_out I_in I_Cf I_L : m143_Phasor F}
    (hXcf : Xcf ≠ 0)
    (hB1 : m143_pSub V_s V_C = m143_pMul (m143_zInd X1) I_in)
    (hBsh : V_C = m143_pMul (m143_zCap Xcf) I_Cf)
    (hB2 : m143_pSub V_C V_out = m143_pMul (m143_zInd X2) I_L)
    (hBL : V_out = m143_pMul (m143_zRes R_L) I_L)
    (hKCL : I_in = m143_pAdd I_Cf I_L) :
    V_C = m143_pMul { re := R_L, im := X2 } I_L ∧
    I_in = m143_pMul { re := 1 - X2 / Xcf, im := R_L / Xcf } I_L ∧
    V_s = m143_pMul { re := R_L * (1 - X1 / Xcf), im := (X1 + X2) - (X1 * X2) / Xcf } I_L := by
  have hVC : V_C = m143_pMul { re := R_L, im := X2 } I_L := by
    have hAdd : V_C = m143_pAdd (m143_pMul (m143_zInd X2) I_L) V_out := by
      rw [← hB2, m143_pAdd_sub_cancel]
    rw [hAdd, hBL, ← m143_pMul_add_left]
    have hZ : m143_pAdd (m143_zInd X2) (m143_zRes R_L) = { re := R_L, im := X2 } := by
      apply m143_phasor_ext
      · dsimp only [m143_pAdd, m143_zInd, m143_zRes]
        exact zero_add R_L
      · dsimp only [m143_pAdd, m143_zInd, m143_zRes]
        exact add_zero X2
    rw [hZ]
  have hICf : I_Cf = m143_pMul { re := -(X2 / Xcf), im := R_L / Xcf } I_L := by
    have hBsh' := hBsh
    rw [m143_pMul_zCap] at hBsh'
    have hc_re := congrArg m143_Phasor.re hBsh'
    have hc_im := congrArg m143_Phasor.im hBsh'
    dsimp only at hc_re hc_im
    have hIm : I_Cf.im = V_C.re / Xcf := (eq_div_iff_mul_eq hXcf).mpr hc_re.symm
    have hRe : I_Cf.re = (-V_C.im) / Xcf := by
      apply (eq_div_iff_mul_eq hXcf).mpr
      have hNeg := congrArg Neg.neg hc_im
      rw [neg_neg] at hNeg
      exact hNeg.symm
    have hInv : I_Cf = m143_pMul { re := (0 : F), im := (1 : F) / Xcf } V_C := by
      apply m143_phasor_ext
      · dsimp only [m143_pMul]
        rw [zero_mul, m143_zero_sub, m143_div_mul_assoc, one_mul, ← m143_neg_div]
        exact hRe
      · dsimp only [m143_pMul]
        rw [zero_mul, zero_add, m143_div_mul_assoc, one_mul]
        exact hIm
    rw [hInv, hVC, ← m143_pMul_assoc]
    have hProd : m143_pMul { re := (0 : F), im := (1 : F) / Xcf } { re := R_L, im := X2 } =
        { re := -(X2 / Xcf), im := R_L / Xcf } := by
      apply m143_phasor_ext
      · dsimp only [m143_pMul]
        rw [zero_mul, m143_zero_sub, m143_div_mul_assoc, one_mul]
      · dsimp only [m143_pMul]
        rw [zero_mul, zero_add, m143_div_mul_assoc, one_mul]
    rw [hProd]
  have hOneMul : I_L = m143_pMul (m143_zRes (1 : F)) I_L := by
    rw [m143_pMul_zRes]
    apply m143_phasor_ext
    · dsimp only
      exact (one_mul I_L.re).symm
    · dsimp only
      exact (one_mul I_L.im).symm
  have hIin : I_in = m143_pMul { re := 1 - X2 / Xcf, im := R_L / Xcf } I_L := by
    calc
      I_in = m143_pAdd I_Cf I_L := hKCL
      _ = m143_pAdd (m143_pMul { re := -(X2 / Xcf), im := R_L / Xcf } I_L)
                    (m143_pMul (m143_zRes (1 : F)) I_L) := by
            rw [hICf]
            exact congrArg (m143_pAdd (m143_pMul { re := -(X2 / Xcf), im := R_L / Xcf } I_L)) hOneMul
      _ = m143_pMul (m143_pAdd { re := -(X2 / Xcf), im := R_L / Xcf } (m143_zRes (1 : F))) I_L :=
            (m143_pMul_add_left _ _ I_L).symm
      _ = m143_pMul { re := 1 - X2 / Xcf, im := R_L / Xcf } I_L := by
            have hCoef : m143_pAdd { re := -(X2 / Xcf), im := R_L / Xcf } (m143_zRes (1 : F)) =
                { re := 1 - X2 / Xcf, im := R_L / Xcf } := by
              apply m143_phasor_ext
              · dsimp only [m143_pAdd, m143_zRes]
                rw [add_comm (-(X2 / Xcf)) 1, ← sub_eq_add_neg]
              · dsimp only [m143_pAdd, m143_zRes]
                exact add_zero _
            rw [hCoef]
  have hVs : V_s = m143_pMul { re := R_L * (1 - X1 / Xcf), im := (X1 + X2) - (X1 * X2) / Xcf } I_L := by
    have hAdd : V_s = m143_pAdd (m143_pMul (m143_zInd X1) I_in) V_C := by
      rw [← hB1, m143_pAdd_sub_cancel]
    rw [hAdd, hIin, hVC, ← m143_pMul_assoc, ← m143_pMul_add_left]
    have hCoef :
        m143_pAdd (m143_pMul (m143_zInd X1) { re := 1 - X2 / Xcf, im := R_L / Xcf })
                  { re := R_L, im := X2 } =
        { re := R_L * (1 - X1 / Xcf), im := (X1 + X2) - (X1 * X2) / Xcf } := by
      rw [m143_pMul_zInd]
      apply m143_phasor_ext
      · dsimp only [m143_pAdd]
        rw [add_comm (-(X1 * (R_L / Xcf))) R_L, ← sub_eq_add_neg]
        rw [mul_sub, mul_one, m143_mul_div_assoc X1 R_L Xcf,
            mul_comm X1 R_L, ← m143_mul_div_assoc R_L X1 Xcf]
      · dsimp only [m143_pAdd]
        rw [mul_sub, mul_one, m143_mul_div_assoc X1 X2 Xcf]
        rw [sub_eq_add_neg X1 ((X1 * X2) / Xcf),
            add_assoc X1 (-((X1 * X2) / Xcf)) X2,
            add_comm (-((X1 * X2) / Xcf)) X2, ← add_assoc, ← sub_eq_add_neg]
    rw [hCoef]
  exact ⟨hVC, hIin, hVs⟩

-- ============================================================================
-- THEOREM 7: 4-ELEMENT PASSIVE LCC DUAL-FREQUENCY CC-TO-CV HOPPING
-- ============================================================================
theorem m143_lcc_four_element_dual_frequency_cc_and_cv_hopping
    {F : Type u} [OrderedField F]
    (T : m143_LCCTank F)
    {w_CC w_CV Vs : F}
    (hXf_cc_ne : m143_lccXf T w_CC ≠ 0)
    (hCC_res1 : m143_lccXf T w_CC = m143_lccXCf T w_CC)
    (hCC_res2 : m143_lccX2 T w_CC = m143_lccXf T w_CC)
    (hXCf_cv_ne : m143_lccXCf T w_CV ≠ 0)
    (hCV_alpha_ne : (1 : F) - m143_lccXf T w_CV / m143_lccXCf T w_CV ≠ 0)
    (hCV_det_zero :
      (m143_lccXf T w_CV + m143_lccX2 T w_CV) -
        (m143_lccXf T w_CV * m143_lccX2 T w_CV) / m143_lccXCf T w_CV = 0) :
    -- (1) At w_CC: load-independent CC mode with exact zero reactive input power for ALL R_L >= 0
    (∀ (R_L : F) (I_in I_Cf I_L V_C V_out : m143_Phasor F),
      (0 : F) ≤ R_L →
      m143_pSub (m143_vSrc Vs) V_C = m143_pMul (m143_zInd (m143_lccXf T w_CC)) I_in →
      V_C = m143_pMul (m143_zCap (m143_lccXCf T w_CC)) I_Cf →
      m143_pSub V_C V_out = m143_pMul (m143_zInd (m143_lccX2 T w_CC)) I_L →
      V_out = m143_pMul (m143_zRes R_L) I_L →
      I_in = m143_pAdd I_Cf I_L →
      I_L = { re := 0, im := -(Vs / m143_lccXf T w_CC) } ∧
      I_in = { re := (R_L / sq (m143_lccXf T w_CC)) * Vs, im := 0 } ∧
      m143_pReactivePower (m143_vSrc Vs) I_in = 0) ∧
    -- (2) At w_CV: the EXACT SAME passive circuit switches to load-independent CV mode!
    (∀ (R_L : F), (0 : F) < R_L →
      (∃ (I_in I_Cf I_L V_C V_out : m143_Phasor F),
        m143_pSub (m143_vSrc Vs) V_C = m143_pMul (m143_zInd (m143_lccXf T w_CV)) I_in ∧
        V_C = m143_pMul (m143_zCap (m143_lccXCf T w_CV)) I_Cf ∧
        m143_pSub V_C V_out = m143_pMul (m143_zInd (m143_lccX2 T w_CV)) I_L ∧
        V_out = m143_pMul (m143_zRes R_L) I_L ∧
        I_in = m143_pAdd I_Cf I_L) ∧
      (∀ (I_in I_Cf I_L V_C V_out : m143_Phasor F),
        m143_pSub (m143_vSrc Vs) V_C = m143_pMul (m143_zInd (m143_lccXf T w_CV)) I_in →
        V_C = m143_pMul (m143_zCap (m143_lccXCf T w_CV)) I_Cf →
        m143_pSub V_C V_out = m143_pMul (m143_zInd (m143_lccX2 T w_CV)) I_L →
        V_out = m143_pMul (m143_zRes R_L) I_L →
        I_in = m143_pAdd I_Cf I_L →
        V_out = { re := Vs / (1 - m143_lccXf T w_CV / m143_lccXCf T w_CV), im := 0 })) := by
  refine ⟨?_, ?_⟩
  · intro R_L I_in I_Cf I_L V_C V_out _hRL hB1 hBsh hB2 hBL hKCL
    rw [← hCC_res1] at hBsh
    rw [hCC_res2] at hB2
    have hCC := m143_boucherot_lcl_load_independent_constant_current
      hXf_cc_ne hB1 hBsh hB2 hBL hKCL
    have hUPF := m143_boucherot_lcl_all_load_unity_power_factor_gyration
      hXf_cc_ne hB1 hBsh hB2 hBL hKCL
    exact ⟨hCC.1, hUPF.1, hUPF.2.1⟩
  · intro R_L hRL_pos
    have hRL_ne : R_L ≠ 0 := ne_of_gt hRL_pos
    let X1 : F := m143_lccXf T w_CV
    let Xcf : F := m143_lccXCf T w_CV
    let X2 : F := m143_lccX2 T w_CV
    let alpha : F := 1 - X1 / Xcf
    refine ⟨?_, ?_⟩
    · let Vout_val : F := Vs / alpha
      let IL_val : F := Vout_val / R_L
      let V_out : m143_Phasor F := { re := Vout_val, im := 0 }
      let I_L : m143_Phasor F := { re := IL_val, im := 0 }
      let V_C : m143_Phasor F := { re := Vout_val, im := X2 * IL_val }
      let I_Cf : m143_Phasor F :=
        { re := -((X2 * IL_val) / Xcf), im := Vout_val / Xcf }
      let I_in : m143_Phasor F :=
        { re := IL_val - (X2 * IL_val) / Xcf, im := Vout_val / Xcf }
      have hRL_IL : R_L * IL_val = Vout_val := mul_div_cancel_left Vout_val hRL_ne
      have hBL : V_out = m143_pMul (m143_zRes R_L) I_L := by
        rw [m143_pMul_zRes]
        apply m143_phasor_ext
        · dsimp only [V_out, I_L]
          exact hRL_IL.symm
        · dsimp only [V_out, I_L]
          exact (mul_zero R_L).symm
      have hB2 : m143_pSub V_C V_out = m143_pMul (m143_zInd X2) I_L := by
        rw [m143_pMul_zInd]
        apply m143_phasor_ext
        · dsimp only [m143_pSub, V_C, V_out, I_L]
          rw [sub_self, mul_zero, neg_zero]
        · dsimp only [m143_pSub, V_C, V_out, I_L]
          rw [sub_zero]
      have hBsh : V_C = m143_pMul (m143_zCap Xcf) I_Cf := by
        rw [m143_pMul_zCap]
        apply m143_phasor_ext
        · dsimp only [V_C, I_Cf]
          exact (mul_div_cancel_left Vout_val hXCf_cv_ne).symm
        · dsimp only [V_C, I_Cf]
          rw [mul_neg, neg_neg, mul_div_cancel_left (X2 * IL_val) hXCf_cv_ne]
      have hKCL : I_in = m143_pAdd I_Cf I_L := by
        apply m143_phasor_ext
        · dsimp only [I_in, m143_pAdd, I_Cf, I_L]
          rw [add_comm (-((X2 * IL_val) / Xcf)) IL_val, ← sub_eq_add_neg]
        · dsimp only [I_in, m143_pAdd, I_Cf, I_L]
          exact (add_zero (Vout_val / Xcf)).symm
      have hB1 : m143_pSub (m143_vSrc Vs) V_C = m143_pMul (m143_zInd X1) I_in := by
        rw [m143_pMul_zInd]
        apply m143_phasor_ext
        · dsimp only [m143_pSub, m143_vSrc, V_C, I_in]
          have hVsId : alpha * Vout_val = Vs := mul_div_cancel_left Vs hCV_alpha_ne
          have hStep1 : Vs - Vout_val = (alpha - 1) * Vout_val := by
            calc
              Vs - Vout_val
                = alpha * Vout_val - 1 * Vout_val := by rw [hVsId, one_mul]
              _ = (alpha - 1) * Vout_val := (sub_mul alpha 1 Vout_val).symm
          have hSubA : alpha - 1 = -(X1 / Xcf) := by
            dsimp only [alpha]
            rw [sub_eq_add_neg 1 (X1 / Xcf), add_comm 1 _, add_sub_cancel]
          rw [hStep1, hSubA, neg_mul,
              m143_div_mul_assoc X1 Xcf Vout_val,
              ← m143_mul_div_assoc X1 Vout_val Xcf]
        · dsimp only [m143_pSub, m143_vSrc, V_C, I_in]
          rw [m143_zero_sub]
          have hImId : X2 * IL_val + X1 * (IL_val - (X2 * IL_val) / Xcf) = 0 := by
            rw [add_comm]
            calc
              X1 * (IL_val - (X2 * IL_val) / Xcf) + X2 * IL_val
                = ((X1 + X2) - (X1 * X2) / Xcf) * IL_val := by
                    rw [mul_sub, sub_mul, add_mul]
                    have hMid : X1 * ((X2 * IL_val) / Xcf) = ((X1 * X2) / Xcf) * IL_val := by
                      rw [m143_mul_div_assoc, m143_div_mul_assoc, mul_assoc]
                    rw [hMid]
                    rw [sub_eq_add_neg (X1 * IL_val) _, add_assoc (X1 * IL_val) _ (X2 * IL_val),
                        add_comm (-(((X1 * X2) / Xcf) * IL_val)) (X2 * IL_val),
                        ← add_assoc, ← sub_eq_add_neg]
              _ = 0 * IL_val := by rw [hCV_det_zero]
              _ = 0 := zero_mul IL_val
          exact (eq_neg_of_add_eq_zero hImId).symm
      exact ⟨I_in, I_Cf, I_L, V_C, V_out, hB1, hBsh, hB2, hBL, hKCL⟩
    · intro I_in I_Cf I_L V_C V_out hB1 hBsh hB2 hBL hKCL
      have hMaster := (m143_general_reactive_t_master_transfer_relation
        hXCf_cv_ne hB1 hBsh hB2 hBL hKCL).2.2
      rw [hCV_det_zero] at hMaster
      have hFact :
          m143_pMul { re := R_L * alpha, im := (0 : F) } I_L =
          m143_pMul (m143_zRes alpha) V_out := by
        rw [hBL, ← m143_pMul_assoc]
        have hAlphaRL :
            m143_pMul (m143_zRes alpha) (m143_zRes R_L) =
            { re := R_L * alpha, im := (0 : F) } := by
          rw [m143_pMul_zRes]
          apply m143_phasor_ext
          · dsimp only [m143_zRes]
            exact mul_comm alpha R_L
          · dsimp only [m143_zRes]
            exact mul_zero alpha
        rw [hAlphaRL]
      have hVsOut : m143_vSrc Vs = m143_pMul (m143_zRes alpha) V_out := by
        calc
          m143_vSrc Vs = m143_pMul { re := R_L * alpha, im := (0 : F) } I_L := hMaster
          _ = m143_pMul (m143_zRes alpha) V_out := hFact
      rw [m143_pMul_zRes] at hVsOut
      have hOut_re := congrArg m143_Phasor.re hVsOut
      have hOut_im := congrArg m143_Phasor.im hVsOut
      dsimp only [m143_vSrc] at hOut_re hOut_im
      have hVre : V_out.re = Vs / alpha := (eq_div_iff_mul_eq hCV_alpha_ne).mpr hOut_re.symm
      have hVim : V_out.im = 0 := m143_eq_zero_of_mul_left hCV_alpha_ne hOut_im.symm
      exact m143_phasor_ext hVre hVim

-- ============================================================================
-- THEOREM 8: LCC CV-HOPPING POLYNOMIAL LOCUS & UNIVERSAL INDUCTANCE-RATIO GAIN
-- ============================================================================
theorem m143_lcc_cv_frequency_polynomial_and_inductance_ratio_gain_law
    {F : Type u} [OrderedField F]
    (T : m143_LCCTank F)
    {w_CC Omega Vs : F}
    (hLf : (0 : F) < T.Lf)
    (hCf : (0 : F) < T.Cf)
    (hCs : (0 : F) < T.Cs)
    (hLp : (0 : F) < T.Lp)
    (hwCC : (0 : F) < w_CC)
    (hOm : (0 : F) < Omega)
    (hCC_res1 : m143_lccXf T w_CC = m143_lccXCf T w_CC)
    (hCC_res2 : m143_lccX2 T w_CC = m143_lccXf T w_CC) :
    let w := Omega * w_CC
    (((m143_lccXf T w + m143_lccX2 T w) -
       (m143_lccXf T w * m143_lccX2 T w) / m143_lccXCf T w = 0) ↔
      sq (sq Omega - 1) = T.Lf / T.Lp) ∧
    (sq (sq Omega - 1) = T.Lf / T.Lp →
      ∀ (R_L : F) (I_in I_Cf I_L V_C V_out : m143_Phasor F),
        (0 : F) < R_L →
        m143_pSub (m143_vSrc Vs) V_C = m143_pMul (m143_zInd (m143_lccXf T w)) I_in →
        V_C = m143_pMul (m143_zCap (m143_lccXCf T w)) I_Cf →
        m143_pSub V_C V_out = m143_pMul (m143_zInd (m143_lccX2 T w)) I_L →
        V_out = m143_pMul (m143_zRes R_L) I_L →
        I_in = m143_pAdd I_Cf I_L →
        V_out.im = 0 ∧ sq V_out.re = (T.Lp / T.Lf) * sq Vs) := by
  let w : F := Omega * w_CC
  let X0 : F := w_CC * T.Lf
  have hLf_ne : T.Lf ≠ 0 := ne_of_gt hLf
  have hCf_ne : T.Cf ≠ 0 := ne_of_gt hCf
  have hCs_ne : T.Cs ≠ 0 := ne_of_gt hCs
  have hLp_ne : T.Lp ≠ 0 := ne_of_gt hLp
  have hwCC_ne : w_CC ≠ 0 := ne_of_gt hwCC
  have hOm_ne : Omega ≠ 0 := ne_of_gt hOm
  have hX0_pos : (0 : F) < X0 := OrderedField.mul_pos hwCC hLf
  have hX0_ne : X0 ≠ 0 := ne_of_gt hX0_pos
  have hwCf_ne : w_CC * T.Cf ≠ 0 := mul_ne_zero hwCC_ne hCf_ne
  have hwCs_ne : w_CC * T.Cs ≠ 0 := mul_ne_zero hwCC_ne hCs_ne
  have hXf_w : m143_lccXf T w = Omega * X0 := by
    dsimp only [m143_lccXf, w, X0]
    exact mul_assoc Omega w_CC T.Lf
  have hXCf_w : m143_lccXCf T w = X0 / Omega := by
    dsimp only [m143_lccXCf, w]
    have hX0_eq : X0 = 1 / (w_CC * T.Cf) := hCC_res1
    rw [hX0_eq, mul_assoc Omega w_CC T.Cf]
    apply m143_div_eq_of_mul_eq (mul_ne_zero hOm_ne hwCf_ne)
    calc
      (Omega * (w_CC * T.Cf)) * ((1 / (w_CC * T.Cf)) / Omega)
        = (w_CC * T.Cf) * (Omega * ((1 / (w_CC * T.Cf)) / Omega)) := by
            rw [mul_comm Omega (w_CC * T.Cf), mul_assoc]
      _ = (w_CC * T.Cf) * (1 / (w_CC * T.Cf)) := by
            rw [mul_div_cancel_left _ hOm_ne]
      _ = 1 := mul_div_cancel_left 1 hwCf_ne
  have hXCf_w_ne : m143_lccXCf T w ≠ 0 := by
    rw [hXCf_w]
    exact ne_of_gt (div_pos hX0_pos hOm)
  have hRatio : m143_lccXf T w / m143_lccXCf T w = sq Omega := by
    rw [hXf_w, hXCf_w]
    apply m143_div_eq_of_mul_eq (ne_of_gt (div_pos hX0_pos hOm))
    dsimp only [sq]
    calc
      (X0 / Omega) * (Omega * Omega)
        = ((X0 / Omega) * Omega) * Omega := (mul_assoc (X0 / Omega) Omega Omega).symm
      _ = X0 * Omega := by rw [div_mul_cancel X0 hOm_ne]
      _ = Omega * X0 := mul_comm X0 Omega
  have hX2_scale : Omega * m143_lccX2 T w = X0 * ((T.Lp / T.Lf) * (sq Omega - 1) + 1) := by
    dsimp only [m143_lccX2, w]
    rw [mul_sub, mul_assoc Omega w_CC T.Lp]
    have hSubCs : Omega * (1 / ((Omega * w_CC) * T.Cs)) = 1 / (w_CC * T.Cs) := by
      rw [mul_assoc Omega w_CC T.Cs]
      apply (eq_div_iff_mul_eq hwCs_ne).mpr
      calc
        (w_CC * T.Cs) * (Omega * (1 / (Omega * (w_CC * T.Cs))))
          = (Omega * (w_CC * T.Cs)) * (1 / (Omega * (w_CC * T.Cs))) := by
              rw [← mul_assoc (w_CC * T.Cs) Omega _, mul_comm (w_CC * T.Cs) Omega]
        _ = 1 := mul_div_cancel_left 1 (mul_ne_zero hOm_ne hwCs_ne)
    rw [hSubCs]
    have hCs_from_CC : (1 : F) / (w_CC * T.Cs) = w_CC * T.Lp - X0 := by
      have h2 : w_CC * T.Lp - 1 / (w_CC * T.Cs) = X0 := hCC_res2
      calc
        (1 : F) / (w_CC * T.Cs)
          = (w_CC * T.Lp) - ((w_CC * T.Lp) - 1 / (w_CC * T.Cs)) := by
              rw [sub_eq_add_neg (w_CC * T.Lp) _, neg_sub,
                  add_comm (w_CC * T.Lp) _, sub_add_cancel]
        _ = w_CC * T.Lp - X0 := by rw [h2]
    rw [hCs_from_CC]
    have hwLp : w_CC * T.Lp = X0 * (T.Lp / T.Lf) := by
      dsimp only [X0]
      rw [mul_assoc w_CC T.Lf (T.Lp / T.Lf), mul_div_cancel_left T.Lp hLf_ne]
    rw [hwLp, ← mul_assoc Omega Omega _, mul_comm (Omega * Omega) (X0 * (T.Lp / T.Lf))]
    have hSqOm : Omega * Omega = sq Omega := rfl
    rw [hSqOm, mul_assoc X0 (T.Lp / T.Lf) (sq Omega)]
    calc
      X0 * ((T.Lp / T.Lf) * sq Omega) - (X0 * (T.Lp / T.Lf) - X0)
        = X0 * ((T.Lp / T.Lf) * sq Omega) - (X0 * (T.Lp / T.Lf) - X0 * 1) := by rw [mul_one]
      _ = X0 * (((T.Lp / T.Lf) * sq Omega) - ((T.Lp / T.Lf) - 1)) := by
            rw [← mul_sub X0 (T.Lp / T.Lf) 1, ← mul_sub]
      _ = X0 * ((T.Lp / T.Lf) * (sq Omega - 1) + 1) := by
            have hInner : (T.Lp / T.Lf) * sq Omega - ((T.Lp / T.Lf) - 1) =
                (T.Lp / T.Lf) * (sq Omega - 1) + 1 := by
              rw [mul_sub, mul_one,
                  sub_eq_add_neg ((T.Lp / T.Lf) * sq Omega) ((T.Lp / T.Lf) - 1),
                  neg_sub, sub_eq_add_neg (1 : F) (T.Lp / T.Lf),
                  add_comm (1 : F) (-(T.Lp / T.Lf)),
                  ← add_assoc, ← sub_eq_add_neg]
            rw [hInner]
  have hDetIdentity :
      Omega * ((m143_lccXf T w + m143_lccX2 T w) -
               (m143_lccXf T w * m143_lccX2 T w) / m143_lccXCf T w) =
      X0 * (1 - (T.Lp / T.Lf) * sq (sq Omega - 1)) := by
    have hTerm : (m143_lccXf T w * m143_lccX2 T w) / m143_lccXCf T w =
        m143_lccX2 T w * sq Omega := by
      rw [mul_comm (m143_lccXf T w) (m143_lccX2 T w),
          ← m143_mul_div_assoc, hRatio]
    rw [hTerm]
    have hRearr : (m143_lccXf T w + m143_lccX2 T w) - m143_lccX2 T w * sq Omega =
        m143_lccXf T w + m143_lccX2 T w * (1 - sq Omega) := by
      rw [mul_sub, mul_one, sub_eq_add_neg (m143_lccXf T w + m143_lccX2 T w) _,
          add_assoc, ← sub_eq_add_neg]
    rw [hRearr, mul_add, hXf_w, ← mul_assoc Omega Omega X0,
        ← mul_assoc Omega (m143_lccX2 T w) (1 - sq Omega), hX2_scale]
    have hSqOm : Omega * Omega = sq Omega := rfl
    rw [hSqOm, mul_comm (sq Omega) X0, mul_assoc X0 _ (1 - sq Omega), ← mul_add]
    have hPoly : sq Omega + ((T.Lp / T.Lf) * (sq Omega - 1) + 1) * (1 - sq Omega) =
        1 - (T.Lp / T.Lf) * sq (sq Omega - 1) := by
      rw [add_mul, one_mul]
      have hNegSq : ((T.Lp / T.Lf) * (sq Omega - 1)) * (1 - sq Omega) =
          -((T.Lp / T.Lf) * sq (sq Omega - 1)) := by
        have hFlip : (1 : F) - sq Omega = -(sq Omega - 1) := (neg_sub (sq Omega) 1).symm
        rw [hFlip, mul_neg, mul_assoc (T.Lp / T.Lf) (sq Omega - 1) (sq Omega - 1)]
        rfl
      rw [hNegSq, add_comm (-((T.Lp / T.Lf) * sq (sq Omega - 1))) (1 - sq Omega),
          ← add_assoc (sq Omega) (1 - sq Omega) _]
      have hCancelU : sq Omega + (1 - sq Omega) = 1 := by
        rw [add_comm (sq Omega) (1 - sq Omega), sub_add_cancel]
      rw [hCancelU, ← sub_eq_add_neg]
    rw [hPoly]
  have hIff :
      ((m143_lccXf T w + m143_lccX2 T w) -
        (m143_lccXf T w * m143_lccX2 T w) / m143_lccXCf T w = 0) ↔
      sq (sq Omega - 1) = T.Lf / T.Lp := by
    constructor
    · intro hDet0
      have hRhs0 : X0 * (1 - (T.Lp / T.Lf) * sq (sq Omega - 1)) = 0 := by
        rw [← hDetIdentity, hDet0, mul_zero]
      have hSub0 : (1 : F) - (T.Lp / T.Lf) * sq (sq Omega - 1) = 0 :=
        m143_eq_zero_of_mul_left hX0_ne hRhs0
      have hProd1 : (T.Lp / T.Lf) * sq (sq Omega - 1) = 1 :=
        (sub_eq_zero_iff.mp hSub0).symm
      apply eq_of_mul_right_cancel (ne_of_gt (div_pos hLp hLf))
      rw [mul_comm (sq (sq Omega - 1)) (T.Lp / T.Lf), hProd1]
      rw [m143_div_mul_div T.Lf T.Lp hLp_ne hLf_ne, mul_comm T.Lf T.Lp,
          m143_div_self (mul_ne_zero hLp_ne hLf_ne)]
    · intro hSqEq
      have hProd1 : (T.Lp / T.Lf) * sq (sq Omega - 1) = 1 := by
        rw [hSqEq, m143_div_mul_div T.Lp T.Lf hLf_ne hLp_ne, mul_comm T.Lf T.Lp,
            m143_div_self (mul_ne_zero hLp_ne hLf_ne)]
      have hRhs0 : Omega * ((m143_lccXf T w + m143_lccX2 T w) -
          (m143_lccXf T w * m143_lccX2 T w) / m143_lccXCf T w) = 0 := by
        rw [hDetIdentity, hProd1, sub_self, mul_zero]
      exact m143_eq_zero_of_mul_left hOm_ne hRhs0
  refine ⟨hIff, ?_⟩
  intro hSqEq R_L I_in I_Cf I_L V_C V_out hRL_pos hB1 hBsh hB2 hBL hKCL
  have hDet0 := hIff.mpr hSqEq
  have hAlphaNe : (1 : F) - m143_lccXf T w / m143_lccXCf T w ≠ 0 := by
    rw [hRatio]
    intro hZero
    have hEq1 : (1 : F) = sq Omega := sub_eq_zero_iff.mp hZero
    have hSq0 : sq (sq Omega - 1) = 0 := by
      rw [← hEq1, sub_self]
      exact mul_zero 0
    rw [hSq0] at hSqEq
    exact ne_of_gt (div_pos hLf hLp) hSqEq.symm
  have hXf_cc_ne : m143_lccXf T w_CC ≠ 0 := hX0_ne
  have hHop := ((m143_lcc_four_element_dual_frequency_cc_and_cv_hopping
    T hXf_cc_ne hCC_res1 hCC_res2 hXCf_w_ne hAlphaNe hDet0).2 R_L hRL_pos).2
    I_in I_Cf I_L V_C V_out hB1 hBsh hB2 hBL hKCL
  have hVim : V_out.im = 0 := congrArg m143_Phasor.im hHop
  have hVre : V_out.re = Vs / (1 - sq Omega) := by
    have h := congrArg m143_Phasor.re hHop
    dsimp only at h
    rw [hRatio] at h
    exact h
  have hSqGain : sq V_out.re = (T.Lp / T.Lf) * sq Vs := by
    rw [hVre]
    have hDenNe : (1 : F) - sq Omega ≠ 0 := by
      rw [← hRatio]
      exact hAlphaNe
    rw [m143_sq_div Vs hDenNe]
    have hSqSym : sq ((1 : F) - sq Omega) = T.Lf / T.Lp := by
      have hFlip : (1 : F) - sq Omega = -(sq Omega - 1) := (neg_sub (sq Omega) 1).symm
      rw [hFlip, m143_sq_neg, hSqEq]
    rw [hSqSym]
    apply m143_div_eq_of_mul_eq (ne_of_gt (div_pos hLf hLp))
    rw [← mul_assoc, m143_div_mul_div T.Lf T.Lp hLp_ne hLf_ne,
        mul_comm T.Lf T.Lp, m143_div_self (mul_ne_zero hLp_ne hLf_ne), one_mul]
  exact ⟨hVim, hSqGain⟩

-- ============================================================================
-- THEOREM 9: DISSIPATIVE LCL UNITY-PF PRESERVATION & FIRST-LAW POWER BALANCE
-- ============================================================================
theorem m143_dissipative_lcl_exact_unity_pf_preservation_and_first_law
    {F : Type u} [OrderedField F]
    {X0 r_dcr R_L Vs : F}
    {I_in I_shunt I_L V_C V_L : m143_Phasor F}
    (hX0_pos : (0 : F) < X0)
    (hr_pos : (0 : F) < r_dcr)
    (hRL_nn : (0 : F) ≤ R_L)
    (hB1 : m143_pSub (m143_vSrc Vs) V_C = m143_pMul (m143_zIndDCR r_dcr X0) I_in)
    (hBsh : V_C = m143_pMul (m143_zCap X0) I_shunt)
    (hB2 : m143_pSub V_C V_L = m143_pMul (m143_zIndDCR r_dcr X0) I_L)
    (hBL : V_L = m143_pMul (m143_zRes R_L) I_L)
    (hKCL : I_in = m143_pAdd I_shunt I_L) :
    let D := sq X0 + r_dcr * (r_dcr + R_L)
    I_L = { re := 0, im := -((X0 * Vs) / D) } ∧
    I_in = { re := ((r_dcr + R_L) * Vs) / D, im := 0 } ∧
    m143_pReactivePower (m143_vSrc Vs) I_in = 0 ∧
    m143_pActivePower (m143_vSrc Vs) I_in =
      (R_L * m143_pNormSq I_L + r_dcr * m143_pNormSq I_in) + r_dcr * m143_pNormSq I_L := by
  let D : F := sq X0 + r_dcr * (r_dcr + R_L)
  have hX0_ne : X0 ≠ 0 := ne_of_gt hX0_pos
  have hrRL_pos : (0 : F) < r_dcr + R_L := add_pos_of_pos_of_nonneg hr_pos hRL_nn
  have hD_pos : (0 : F) < D :=
    add_pos (sq_pos_of_ne_zero hX0_ne) (OrderedField.mul_pos hr_pos hrRL_pos)
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hVC : V_C = m143_pMul { re := r_dcr + R_L, im := X0 } I_L := by
    have hAdd : V_C = m143_pAdd (m143_pMul (m143_zIndDCR r_dcr X0) I_L) V_L := by
      rw [← hB2, m143_pAdd_sub_cancel]
    rw [hAdd, hBL, ← m143_pMul_add_left]
    have hZ : m143_pAdd (m143_zIndDCR r_dcr X0) (m143_zRes R_L) =
        { re := r_dcr + R_L, im := X0 } := by
      apply m143_phasor_ext
      · rfl
      · dsimp only [m143_pAdd, m143_zIndDCR, m143_zRes]
        exact add_zero X0
    rw [hZ]
  have hIsh : I_shunt = m143_pMul { re := -(1 : F), im := (r_dcr + R_L) / X0 } I_L := by
    have hBsh' := hBsh
    rw [m143_pMul_zCap] at hBsh'
    have hc_re := congrArg m143_Phasor.re hBsh'
    have hc_im := congrArg m143_Phasor.im hBsh'
    dsimp only at hc_re hc_im
    have hIm : I_shunt.im = V_C.re / X0 := (eq_div_iff_mul_eq hX0_ne).mpr hc_re.symm
    have hRe : I_shunt.re = (-V_C.im) / X0 := by
      apply (eq_div_iff_mul_eq hX0_ne).mpr
      have hNeg := congrArg Neg.neg hc_im
      rw [neg_neg] at hNeg
      exact hNeg.symm
    have hInv : I_shunt = m143_pMul { re := (0 : F), im := (1 : F) / X0 } V_C := by
      apply m143_phasor_ext
      · dsimp only [m143_pMul]
        rw [zero_mul, m143_zero_sub, m143_div_mul_assoc, one_mul, ← m143_neg_div]
        exact hRe
      · dsimp only [m143_pMul]
        rw [zero_mul, zero_add, m143_div_mul_assoc, one_mul]
        exact hIm
    rw [hInv, hVC, ← m143_pMul_assoc]
    have hProd : m143_pMul { re := (0 : F), im := (1 : F) / X0 } { re := r_dcr + R_L, im := X0 } =
        { re := -(1 : F), im := (r_dcr + R_L) / X0 } := by
      apply m143_phasor_ext
      · dsimp only [m143_pMul]
        rw [zero_mul, m143_zero_sub, m143_div_mul_assoc, one_mul, m143_div_self hX0_ne]
      · dsimp only [m143_pMul]
        rw [zero_mul, zero_add, m143_div_mul_assoc, one_mul]
    rw [hProd]
  have hOneMul : I_L = m143_pMul (m143_zRes (1 : F)) I_L := by
    rw [m143_pMul_zRes]
    apply m143_phasor_ext
    · dsimp only
      exact (one_mul I_L.re).symm
    · dsimp only
      exact (one_mul I_L.im).symm
  have hIin_rel : I_in = m143_pMul { re := (0 : F), im := (r_dcr + R_L) / X0 } I_L := by
    calc
      I_in = m143_pAdd I_shunt I_L := hKCL
      _ = m143_pAdd (m143_pMul { re := -(1 : F), im := (r_dcr + R_L) / X0 } I_L)
                    (m143_pMul (m143_zRes (1 : F)) I_L) := by
            rw [hIsh]
            exact congrArg (m143_pAdd (m143_pMul { re := -(1 : F), im := (r_dcr + R_L) / X0 } I_L)) hOneMul
      _ = m143_pMul (m143_pAdd { re := -(1 : F), im := (r_dcr + R_L) / X0 } (m143_zRes (1 : F))) I_L :=
            (m143_pMul_add_left _ _ I_L).symm
      _ = m143_pMul { re := (0 : F), im := (r_dcr + R_L) / X0 } I_L := by
            have hCoef : m143_pAdd { re := -(1 : F), im := (r_dcr + R_L) / X0 } (m143_zRes (1 : F)) =
                { re := (0 : F), im := (r_dcr + R_L) / X0 } := by
              apply m143_phasor_ext
              · dsimp only [m143_pAdd, m143_zRes]
                exact neg_add_cancel 1
              · dsimp only [m143_pAdd, m143_zRes]
                exact add_zero _
            rw [hCoef]
  have hVs_rel : m143_vSrc Vs = m143_pMul { re := (0 : F), im := D / X0 } I_L := by
    have hAdd : m143_vSrc Vs = m143_pAdd (m143_pMul (m143_zIndDCR r_dcr X0) I_in) V_C := by
      rw [← hB1, m143_pAdd_sub_cancel]
    rw [hAdd, hIin_rel, hVC, ← m143_pMul_assoc, ← m143_pMul_add_left]
    have hCoef :
        m143_pAdd (m143_pMul (m143_zIndDCR r_dcr X0) { re := (0 : F), im := (r_dcr + R_L) / X0 })
                  { re := r_dcr + R_L, im := X0 } =
        { re := (0 : F), im := D / X0 } := by
      apply m143_phasor_ext
      · dsimp only [m143_pAdd, m143_pMul, m143_zIndDCR]
        rw [mul_zero, m143_zero_sub, mul_div_cancel_left (r_dcr + R_L) hX0_ne, neg_add_cancel]
      · dsimp only [m143_pAdd, m143_pMul, m143_zIndDCR, D]
        rw [mul_zero, add_zero, m143_mul_div_assoc, add_comm _ X0]
        apply (eq_div_iff_mul_eq hX0_ne).mpr
        rw [mul_add, mul_div_cancel_left _ hX0_ne]
        rfl
    rw [hCoef]
  have hDOverX_ne : D / X0 ≠ 0 := ne_of_gt (div_pos hD_pos hX0_pos)
  have hVs_re := congrArg m143_Phasor.re hVs_rel
  have hVs_im := congrArg m143_Phasor.im hVs_rel
  dsimp only [m143_vSrc, m143_pMul] at hVs_re hVs_im
  rw [zero_mul, m143_zero_sub] at hVs_re
  rw [zero_mul, zero_add] at hVs_im
  have hIL_re : I_L.re = 0 := m143_eq_zero_of_mul_left hDOverX_ne hVs_im.symm
  have hIL_im : I_L.im = -((X0 * Vs) / D) := by
    have hMul : (D / X0) * I_L.im = -Vs := by
      have hNeg := congrArg Neg.neg hVs_re
      rw [neg_neg] at hNeg
      exact hNeg.symm
    have hMulD : D * I_L.im = -(X0 * Vs) := by
      calc
        D * I_L.im = (X0 * (D / X0)) * I_L.im := by rw [mul_div_cancel_left D hX0_ne]
        _ = X0 * ((D / X0) * I_L.im) := mul_assoc X0 (D / X0) I_L.im
        _ = X0 * (-Vs) := by rw [hMul]
        _ = -(X0 * Vs) := mul_neg X0 Vs
    rw [(eq_div_iff_mul_eq hD_ne).mpr hMulD, m143_neg_div]
  have hIL : I_L = { re := 0, im := -((X0 * Vs) / D) } := m143_phasor_ext hIL_re hIL_im
  have hIin : I_in = { re := ((r_dcr + R_L) * Vs) / D, im := 0 } := by
    rw [hIin_rel, hIL]
    apply m143_phasor_ext
    · dsimp only [m143_pMul]
      rw [zero_mul, mul_neg, m143_zero_sub, neg_neg]
      rw [m143_div_mul_div (r_dcr + R_L) (X0 * Vs) hX0_ne hD_ne]
      have hReorder : (r_dcr + R_L) * (X0 * Vs) = X0 * ((r_dcr + R_L) * Vs) := by
        rw [← mul_assoc (r_dcr + R_L) X0 Vs, mul_comm (r_dcr + R_L) X0, mul_assoc]
      rw [hReorder]
      exact m143_cancel_common_left hX0_ne hD_ne
    · dsimp only [m143_pMul]
      rw [zero_mul, mul_zero, add_zero]
  have hQ0 : m143_pReactivePower (m143_vSrc Vs) I_in = 0 := by
    rw [hIin]
    dsimp only [m143_pReactivePower, m143_vSrc]
    rw [zero_mul, mul_zero, sub_self]
  have hCons := m143_emergent_phasor_branch_and_t_junction_power_conservation
    (m143_zIndDCR r_dcr X0) I_in
    (m143_vSrc Vs) V_C V_L
    (m143_pMul (m143_zIndDCR r_dcr X0) I_in)
    (m143_pMul (m143_zIndDCR r_dcr X0) I_L)
    I_in I_shunt I_L hB1 hB2 hKCL
  have hShuntP0 : m143_pActivePower V_C I_shunt = 0 := by
    rw [hBsh]
    have hP := (m143_emergent_phasor_branch_and_t_junction_power_conservation
      (m143_zCap X0) I_shunt V_C V_C V_C m143_pZero m143_pZero I_shunt I_shunt m143_pZero
      (m143_phasor_ext (sub_self V_C.re) (sub_self V_C.im))
      (m143_phasor_ext (sub_self V_C.re) (sub_self V_C.im))
      (m143_phasor_ext (add_zero I_shunt.re).symm (add_zero I_shunt.im).symm)).1
    rw [hP]
    dsimp only [m143_zCap]
    exact zero_mul _
  have hDcr2P : m143_pActivePower (m143_pMul (m143_zIndDCR r_dcr X0) I_L) I_L =
      r_dcr * m143_pNormSq I_L :=
    (m143_emergent_phasor_branch_and_t_junction_power_conservation
      (m143_zIndDCR r_dcr X0) I_L V_C V_C V_C m143_pZero m143_pZero I_L I_L m143_pZero
      (m143_phasor_ext (sub_self V_C.re) (sub_self V_C.im))
      (m143_phasor_ext (sub_self V_C.re) (sub_self V_C.im))
      (m143_phasor_ext (add_zero I_L.re).symm (add_zero I_L.im).symm)).1
  have hLoadP : m143_pActivePower V_L I_L = R_L * m143_pNormSq I_L := by
    rw [hBL]
    exact (m143_emergent_phasor_branch_and_t_junction_power_conservation
      (m143_zRes R_L) I_L V_C V_C V_C m143_pZero m143_pZero I_L I_L m143_pZero
      (m143_phasor_ext (sub_self V_C.re) (sub_self V_C.im))
      (m143_phasor_ext (sub_self V_C.re) (sub_self V_C.im))
      (m143_phasor_ext (add_zero I_L.re).symm (add_zero I_L.im).symm)).1
  have hFirstLaw :
      m143_pActivePower (m143_vSrc Vs) I_in =
      (R_L * m143_pNormSq I_L + r_dcr * m143_pNormSq I_in) + r_dcr * m143_pNormSq I_L := by
    rw [hCons.2.2.1, hCons.1, hShuntP0, add_zero, hDcr2P, hLoadP]
    dsimp only [m143_zIndDCR]
    rw [add_assoc (r_dcr * m143_pNormSq I_in) (r_dcr * m143_pNormSq I_L) (R_L * m143_pNormSq I_L),
        add_comm (r_dcr * m143_pNormSq I_L) (R_L * m143_pNormSq I_L),
        ← add_assoc, add_comm (r_dcr * m143_pNormSq I_in) (R_L * m143_pNormSq I_L)]
  exact ⟨hIL, hIin, hQ0, hFirstLaw⟩

-- ============================================================================
-- THEOREM 10: FINITE-DCR EFFICIENCY & UNIQUE GLOBAL MATCHED-LOAD OPTIMUM
-- ============================================================================
theorem m143_finite_inductor_dcr_efficiency_and_optimal_matched_load
    {F : Type u} [OrderedField F]
    {X0 r_dcr R_opt R_L Vs : F}
    {I_in I_shunt I_L V_C V_L : m143_Phasor F}
    (hX0_pos : (0 : F) < X0)
    (hr_pos : (0 : F) < r_dcr)
    (hRL_pos : (0 : F) < R_L)
    (hVs_ne : Vs ≠ 0)
    (hRopt_pos : (0 : F) < R_opt)
    (hRopt_sq : sq R_opt = sq X0 + sq r_dcr)
    (hB1 : m143_pSub (m143_vSrc Vs) V_C = m143_pMul (m143_zIndDCR r_dcr X0) I_in)
    (hBsh : V_C = m143_pMul (m143_zCap X0) I_shunt)
    (hB2 : m143_pSub V_C V_L = m143_pMul (m143_zIndDCR r_dcr X0) I_L)
    (hBL : V_L = m143_pMul (m143_zRes R_L) I_L)
    (hKCL : I_in = m143_pAdd I_shunt I_L) :
    m143_pActivePower (m143_vSrc Vs) I_in =
      (R_L * m143_pNormSq I_L + r_dcr * m143_pNormSq I_in) + r_dcr * m143_pNormSq I_L ∧
    (0 : F) < m143_pActivePower (m143_vSrc Vs) I_in ∧
    (R_L * m143_pNormSq I_L) / m143_pActivePower (m143_vSrc Vs) I_in =
      m143_lclEfficiency X0 r_dcr R_L ∧
    r_dcr < R_opt ∧
    m143_lclEfficiency X0 r_dcr R_opt = (R_opt - r_dcr) / (R_opt + r_dcr) ∧
    m143_lclEfficiency X0 r_dcr R_opt - m143_lclEfficiency X0 r_dcr R_L =
      (r_dcr * (R_opt - r_dcr) * sq (R_L - R_opt)) /
      ((R_opt + r_dcr) * (r_dcr + R_L) * (sq X0 + sq r_dcr + r_dcr * R_L)) ∧
    m143_lclEfficiency X0 r_dcr R_L ≤ m143_lclEfficiency X0 r_dcr R_opt ∧
    (R_L ≠ R_opt → m143_lclEfficiency X0 r_dcr R_L < m143_lclEfficiency X0 r_dcr R_opt) := by
  have hRL_nn : (0 : F) ≤ R_L := le_of_lt hRL_pos
  have hDiss := m143_dissipative_lcl_exact_unity_pf_preservation_and_first_law
    hX0_pos hr_pos hRL_nn hB1 hBsh hB2 hBL hKCL
  let D : F := sq X0 + r_dcr * (r_dcr + R_L)
  have hX0_ne : X0 ≠ 0 := ne_of_gt hX0_pos
  have hrRL_pos : (0 : F) < r_dcr + R_L := add_pos hr_pos hRL_pos
  have hrRL_ne : r_dcr + R_L ≠ 0 := ne_of_gt hrRL_pos
  have hD_pos : (0 : F) < D :=
    add_pos (sq_pos_of_ne_zero hX0_ne) (OrderedField.mul_pos hr_pos hrRL_pos)
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hD_expand : D = sq X0 + sq r_dcr + r_dcr * R_L := by
    dsimp only [D, sq]
    rw [mul_add, add_assoc]
  have hPin_val : m143_pActivePower (m143_vSrc Vs) I_in = ((r_dcr + R_L) * sq Vs) / D := by
    rw [hDiss.2.1]
    dsimp only [m143_pActivePower, m143_vSrc]
    rw [zero_mul, add_zero, m143_mul_div_assoc]
    have hNum : Vs * ((r_dcr + R_L) * Vs) = (r_dcr + R_L) * sq Vs := by
      dsimp only [sq]
      rw [mul_comm Vs ((r_dcr + R_L) * Vs), mul_assoc]
    rw [hNum]
  have hPin_pos : (0 : F) < m143_pActivePower (m143_vSrc Vs) I_in := by
    rw [hPin_val]
    exact div_pos (OrderedField.mul_pos hrRL_pos (sq_pos_of_ne_zero hVs_ne)) hD_pos
  have hPin_ne : m143_pActivePower (m143_vSrc Vs) I_in ≠ 0 := ne_of_gt hPin_pos
  have hPload_val : R_L * m143_pNormSq I_L = (R_L * (sq X0 * sq Vs)) / sq D := by
    rw [hDiss.1]
    dsimp only [m143_pNormSq]
    have hSq0 : sq (0 : F) = 0 := mul_zero 0
    rw [hSq0, zero_add, m143_sq_neg, m143_sq_div (X0 * Vs) hD_ne, m143_mul_div_assoc]
    have hSqMul : sq (X0 * Vs) = sq X0 * sq Vs := by
      dsimp only [sq]
      exact mul_mul_mul_comm X0 Vs X0 Vs
    rw [hSqMul]
  have hEffEq :
      (R_L * m143_pNormSq I_L) / m143_pActivePower (m143_vSrc Vs) I_in =
      m143_lclEfficiency X0 r_dcr R_L := by
    apply m143_div_eq_of_mul_eq hPin_ne
    rw [hPin_val, hPload_val]
    dsimp only [m143_lclEfficiency]
    rw [← hD_expand]
    have hDenNe : (r_dcr + R_L) * D ≠ 0 := mul_ne_zero hrRL_ne hD_ne
    have hSqD_ne : sq D ≠ 0 := mul_ne_zero hD_ne hD_ne
    rw [m143_div_mul_div ((r_dcr + R_L) * sq Vs) (sq X0 * R_L) hD_ne hDenNe]
    apply m143_div_eq_of_mul_eq (mul_ne_zero hD_ne hDenNe)
    apply eq_of_mul_right_cancel hSqD_ne
    calc
      ((D * ((r_dcr + R_L) * D)) * ((R_L * (sq X0 * sq Vs)) / sq D)) * sq D
        = (D * ((r_dcr + R_L) * D)) * (((R_L * (sq X0 * sq Vs)) / sq D) * sq D) :=
            mul_assoc _ _ (sq D)
      _ = (D * ((r_dcr + R_L) * D)) * (R_L * (sq X0 * sq Vs)) := by
            rw [div_mul_cancel _ hSqD_ne]
      _ = (((r_dcr + R_L) * sq Vs) * (sq X0 * R_L)) * sq D := by
            dsimp only [sq]
            rw [mul_comm D ((r_dcr + R_L) * D), mul_assoc (r_dcr + R_L) D D,
                mul_comm (r_dcr + R_L) (D * D),
                mul_assoc (D * D) (r_dcr + R_L) (R_L * ((X0 * X0) * (Vs * Vs))),
                mul_comm (D * D) _]
            have hCore : (r_dcr + R_L) * (R_L * ((X0 * X0) * (Vs * Vs))) =
                ((r_dcr + R_L) * (Vs * Vs)) * ((X0 * X0) * R_L) := by
              rw [mul_comm (X0 * X0) (Vs * Vs), ← mul_assoc R_L (Vs * Vs) (X0 * X0),
                  mul_comm R_L (Vs * Vs), mul_assoc (Vs * Vs) R_L (X0 * X0),
                  mul_comm R_L (X0 * X0), ← mul_assoc (r_dcr + R_L) (Vs * Vs) _]
            rw [hCore]
  have hDiffSq : (R_opt - r_dcr) * (R_opt + r_dcr) = sq X0 := by
    calc
      (R_opt - r_dcr) * (R_opt + r_dcr)
        = (R_opt - r_dcr) * R_opt + (R_opt - r_dcr) * r_dcr := mul_add _ R_opt r_dcr
      _ = (R_opt * R_opt - r_dcr * R_opt) + (R_opt * r_dcr - r_dcr * r_dcr) := by
            rw [sub_mul, sub_mul]
      _ = (R_opt * R_opt - R_opt * r_dcr) + (R_opt * r_dcr - r_dcr * r_dcr) := by
            rw [mul_comm r_dcr R_opt]
      _ = sq R_opt - sq r_dcr := sub_add_sub_cancel _ _ _
      _ = sq X0 := by rw [hRopt_sq, add_sub_cancel]
  have hRopt_sum_pos : (0 : F) < R_opt + r_dcr := add_pos hRopt_pos hr_pos
  have hRopt_sum_ne : R_opt + r_dcr ≠ 0 := ne_of_gt hRopt_sum_pos
  have hRopt_gt_r : r_dcr < R_opt := by
    apply lt_of_sub_pos
    have hDivPos : (0 : F) < sq X0 / (R_opt + r_dcr) :=
      div_pos (sq_pos_of_ne_zero hX0_ne) hRopt_sum_pos
    have hEqSub : R_opt - r_dcr = sq X0 / (R_opt + r_dcr) := by
      apply (eq_div_iff_mul_eq hRopt_sum_ne).mpr
      rw [mul_comm (R_opt + r_dcr) (R_opt - r_dcr)]
      exact hDiffSq
    rw [hEqSub]
    exact hDivPos
  have hRopt_ne : R_opt ≠ 0 := ne_of_gt hRopt_pos
  have hPeak : m143_lclEfficiency X0 r_dcr R_opt = (R_opt - r_dcr) / (R_opt + r_dcr) := by
    dsimp only [m143_lclEfficiency]
    rw [← hRopt_sq, ← hDiffSq]
    have hDopt : sq R_opt + r_dcr * R_opt = R_opt * (R_opt + r_dcr) := by
      dsimp only [sq]
      rw [mul_comm r_dcr R_opt, ← mul_add]
    rw [hDopt, add_comm r_dcr R_opt]
    have hDenOptNe : (R_opt + r_dcr) * (R_opt * (R_opt + r_dcr)) ≠ 0 :=
      mul_ne_zero hRopt_sum_ne (mul_ne_zero hRopt_ne hRopt_sum_ne)
    apply m143_div_eq_of_mul_eq hDenOptNe
    apply eq_of_mul_right_cancel hRopt_sum_ne
    calc
      (((R_opt + r_dcr) * (R_opt * (R_opt + r_dcr))) *
        ((R_opt - r_dcr) / (R_opt + r_dcr))) * (R_opt + r_dcr)
        = ((R_opt + r_dcr) * (R_opt * (R_opt + r_dcr))) *
            (((R_opt - r_dcr) / (R_opt + r_dcr)) * (R_opt + r_dcr)) := mul_assoc _ _ _
      _ = ((R_opt + r_dcr) * (R_opt * (R_opt + r_dcr))) * (R_opt - r_dcr) := by
            rw [div_mul_cancel _ hRopt_sum_ne]
      _ = (((R_opt - r_dcr) * (R_opt + r_dcr)) * R_opt) * (R_opt + r_dcr) := by
            rw [mul_comm ((R_opt + r_dcr) * (R_opt * (R_opt + r_dcr))) (R_opt - r_dcr),
                ← mul_assoc (R_opt - r_dcr) (R_opt + r_dcr) (R_opt * (R_opt + r_dcr)),
                ← mul_assoc ((R_opt - r_dcr) * (R_opt + r_dcr)) R_opt (R_opt + r_dcr)]
  have hD2_pos : (0 : F) < sq X0 + sq r_dcr + r_dcr * R_L := by
    rw [← hD_expand]
    exact hD_pos
  have hD2_ne : sq X0 + sq r_dcr + r_dcr * R_L ≠ 0 := ne_of_gt hD2_pos
  have hBigDen_pos :
      (0 : F) < (R_opt + r_dcr) * (r_dcr + R_L) * (sq X0 + sq r_dcr + r_dcr * R_L) :=
    OrderedField.mul_pos (OrderedField.mul_pos hRopt_sum_pos hrRL_pos) hD2_pos
  have hBigDen_ne :
      (R_opt + r_dcr) * (r_dcr + R_L) * (sq X0 + sq r_dcr + r_dcr * R_L) ≠ 0 :=
    ne_of_gt hBigDen_pos
  have hDenRL_ne : (r_dcr + R_L) * (sq X0 + sq r_dcr + r_dcr * R_L) ≠ 0 :=
    mul_ne_zero hrRL_ne hD2_ne
  have hGapId :
      m143_lclEfficiency X0 r_dcr R_opt - m143_lclEfficiency X0 r_dcr R_L =
      (r_dcr * (R_opt - r_dcr) * sq (R_L - R_opt)) /
      ((R_opt + r_dcr) * (r_dcr + R_L) * (sq X0 + sq r_dcr + r_dcr * R_L)) := by
    rw [hPeak]
    dsimp only [m143_lclEfficiency]
    apply (eq_div_iff_mul_eq hBigDen_ne).mpr
    have hAssocDen :
        (R_opt + r_dcr) * (r_dcr + R_L) * (sq X0 + sq r_dcr + r_dcr * R_L) =
        (R_opt + r_dcr) * ((r_dcr + R_L) * (sq X0 + sq r_dcr + r_dcr * R_L)) :=
      mul_assoc (R_opt + r_dcr) (r_dcr + R_L) _
    rw [hAssocDen, mul_sub]
    have hT1 :
        ((R_opt + r_dcr) * ((r_dcr + R_L) * (sq X0 + sq r_dcr + r_dcr * R_L))) *
          ((R_opt - r_dcr) / (R_opt + r_dcr)) =
        (R_opt - r_dcr) * ((r_dcr + R_L) * (sq X0 + sq r_dcr + r_dcr * R_L)) := by
      rw [mul_comm (R_opt + r_dcr) _, mul_assoc, mul_div_cancel_left _ hRopt_sum_ne, mul_comm]
    have hT2 :
        ((R_opt + r_dcr) * ((r_dcr + R_L) * (sq X0 + sq r_dcr + r_dcr * R_L))) *
          ((sq X0 * R_L) / ((r_dcr + R_L) * (sq X0 + sq r_dcr + r_dcr * R_L))) =
        (R_opt - r_dcr) * (sq (R_opt + r_dcr) * R_L) := by
      rw [mul_assoc (R_opt + r_dcr) _ _, mul_div_cancel_left _ hDenRL_ne, ← hDiffSq]
      dsimp only [sq]
      rw [mul_comm (R_opt + r_dcr) (((R_opt - r_dcr) * (R_opt + r_dcr)) * R_L),
          mul_assoc ((R_opt - r_dcr) * (R_opt + r_dcr)) R_L (R_opt + r_dcr),
          mul_comm R_L (R_opt + r_dcr),
          mul_assoc (R_opt - r_dcr) (R_opt + r_dcr) ((R_opt + r_dcr) * R_L),
          ← mul_assoc (R_opt + r_dcr) (R_opt + r_dcr) R_L]
    rw [hT1, hT2, ← mul_sub (R_opt - r_dcr) _ _, ← hRopt_sq]
    have hCompleteSq :
        (r_dcr + R_L) * (sq R_opt + r_dcr * R_L) - sq (R_opt + r_dcr) * R_L =
        r_dcr * sq (R_L - R_opt) := by
      dsimp only [sq]
      have hA : (r_dcr + R_L) * (R_opt * R_opt + r_dcr * R_L) =
          (r_dcr * (R_opt * R_opt) + r_dcr * (R_L * R_L)) +
          ((R_opt * R_opt) * R_L + (r_dcr * r_dcr) * R_L) := by
        rw [add_mul, mul_add, mul_add]
        have p1 : r_dcr * (r_dcr * R_L) = (r_dcr * r_dcr) * R_L := (mul_assoc _ _ _).symm
        have p2 : R_L * (R_opt * R_opt) = (R_opt * R_opt) * R_L := mul_comm _ _
        have p3 : R_L * (r_dcr * R_L) = r_dcr * (R_L * R_L) := by
          rw [mul_comm R_L (r_dcr * R_L), mul_assoc]
        rw [p1, p2, p3,
            add_comm ((R_opt * R_opt) * R_L) (r_dcr * (R_L * R_L)),
            add_add_add_comm,
            add_comm ((r_dcr * r_dcr) * R_L) ((R_opt * R_opt) * R_L)]
      have hB : ((R_opt + r_dcr) * (R_opt + r_dcr)) * R_L =
          ((R_opt * R_opt) * R_L + (r_dcr * r_dcr) * R_L) +
          (r_dcr * (R_opt * R_L) + r_dcr * (R_opt * R_L)) := by
        rw [add_mul, mul_add, mul_add, mul_comm r_dcr R_opt]
        rw [add_add_add_comm (R_opt * R_opt) (R_opt * r_dcr) (R_opt * r_dcr) (r_dcr * r_dcr),
            add_comm (R_opt * r_dcr) (r_dcr * r_dcr),
            ← add_add_add_comm (R_opt * R_opt) (r_dcr * r_dcr) (R_opt * r_dcr) (R_opt * r_dcr)]
        rw [add_mul, add_mul, add_mul]
        have q : (R_opt * r_dcr) * R_L = r_dcr * (R_opt * R_L) := by
          rw [mul_comm R_opt r_dcr, mul_assoc]
        rw [q]
      rw [hA, hB]
      have hSubMid : ∀ (U V W : F), (U + V) - (V + W) = U - W := by
        intro U V W
        rw [sub_eq_add_neg, neg_add, add_comm U V, add_add_add_comm V U (-V) (-W),
            add_neg_cancel, zero_add, ← sub_eq_add_neg]
      rw [hSubMid]
      have hC : (R_L - R_opt) * (R_L - R_opt) =
          (R_opt * R_opt + R_L * R_L) - (R_opt * R_L + R_opt * R_L) := by
        rw [sub_mul, mul_sub, mul_sub, mul_comm R_L R_opt]
        rw [sub_eq_add_neg (R_L * R_L - R_opt * R_L) _,
            sub_eq_add_neg (R_L * R_L) (R_opt * R_L),
            sub_eq_add_neg (R_opt * R_L) (R_opt * R_opt),
            neg_add, neg_neg]
        rw [add_assoc (R_L * R_L) _ _,
            ← add_assoc (-(R_opt * R_L)) (-(R_opt * R_L)) (R_opt * R_opt),
            add_comm (-(R_opt * R_L) + -(R_opt * R_L)) (R_opt * R_opt),
            ← add_assoc (R_L * R_L) (R_opt * R_opt) _,
            add_comm (R_L * R_L) (R_opt * R_opt),
            ← neg_add, ← sub_eq_add_neg]
      rw [hC, mul_sub, mul_add, mul_add]
    rw [hCompleteSq, ← mul_assoc (R_opt - r_dcr) r_dcr _, mul_comm (R_opt - r_dcr) r_dcr]
  have hDiffPos : (0 : F) < R_opt - r_dcr := sub_pos_of_lt hRopt_gt_r
  have hLe : m143_lclEfficiency X0 r_dcr R_L ≤ m143_lclEfficiency X0 r_dcr R_opt := by
    apply hyst_sub_nonneg_iff.mp
    rw [hGapId, div_eq_mul_inv]
    have hNumNN : (0 : F) ≤ (r_dcr * (R_opt - r_dcr)) * sq (R_L - R_opt) :=
      mul_nonneg (le_of_lt (OrderedField.mul_pos hr_pos hDiffPos)) (sq_nonneg (R_L - R_opt))
    exact mul_nonneg hNumNN (le_of_lt (inv_pos hBigDen_pos))
  have hStrict : R_L ≠ R_opt →
      m143_lclEfficiency X0 r_dcr R_L < m143_lclEfficiency X0 r_dcr R_opt := by
    intro hNe
    apply lt_of_sub_pos
    rw [hGapId]
    have hSubNe : R_L - R_opt ≠ 0 := fun h0 => hNe (sub_eq_zero_iff.mp h0)
    have hNumPos : (0 : F) < (r_dcr * (R_opt - r_dcr)) * sq (R_L - R_opt) :=
      OrderedField.mul_pos (OrderedField.mul_pos hr_pos hDiffPos) (sq_pos_of_ne_zero hSubNe)
    exact div_pos hNumPos hBigDen_pos
  exact ⟨hDiss.2.2.2, hPin_pos, hEffEq, hRopt_gt_r, hPeak, hGapId, hLe, hStrict⟩

-- ============================================================================
-- THEOREM 11: HIGH-Q TOROID DCR CURRENT-DROOP & NOMINAL EFFICIENCY BOUNDS
-- ============================================================================
theorem m143_high_q_dcr_current_regulation_and_efficiency_lower_bound
    {F : Type u} [OrderedField F]
    {X0 r_dcr R_L Vs : F}
    {I_in I_shunt I_L V_C V_L : m143_Phasor F}
    (hX0_pos : (0 : F) < X0)
    (hr_pos : (0 : F) < r_dcr)
    (hRL_nn : (0 : F) ≤ R_L)
    (hVs_pos : (0 : F) < Vs)
    (hB1 : m143_pSub (m143_vSrc Vs) V_C = m143_pMul (m143_zIndDCR r_dcr X0) I_in)
    (hBsh : V_C = m143_pMul (m143_zCap X0) I_shunt)
    (hB2 : m143_pSub V_C V_L = m143_pMul (m143_zIndDCR r_dcr X0) I_L)
    (hBL : V_L = m143_pMul (m143_zRes R_L) I_L)
    (hKCL : I_in = m143_pAdd I_shunt I_L) :
    (1 : F) - (-I_L.im) / (Vs / X0) =
      (r_dcr * (r_dcr + R_L)) / (sq X0 + r_dcr * (r_dcr + R_L)) ∧
    (0 : F) < (1 : F) - (-I_L.im) / (Vs / X0) ∧
    (1 : F) - (-I_L.im) / (Vs / X0) < (r_dcr * (r_dcr + R_L)) / sq X0 ∧
    m143_lclEfficiency X0 r_dcr X0 < (1 : F) / (1 + (2 * r_dcr) / X0) := by
  have hDiss := m143_dissipative_lcl_exact_unity_pf_preservation_and_first_law
    hX0_pos hr_pos hRL_nn hB1 hBsh hB2 hBL hKCL
  let eps : F := r_dcr * (r_dcr + R_L)
  let D : F := sq X0 + eps
  have hX0_ne : X0 ≠ 0 := ne_of_gt hX0_pos
  have hSqX0_pos : (0 : F) < sq X0 := sq_pos_of_ne_zero hX0_ne
  have hSqX0_ne : sq X0 ≠ 0 := ne_of_gt hSqX0_pos
  have heps_pos : (0 : F) < eps :=
    OrderedField.mul_pos hr_pos (add_pos_of_pos_of_nonneg hr_pos hRL_nn)
  have hD_pos : (0 : F) < D := add_pos hSqX0_pos heps_pos
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hId_pos : (0 : F) < Vs / X0 := div_pos hVs_pos hX0_pos
  have hId_ne : Vs / X0 ≠ 0 := ne_of_gt hId_pos
  have hRatio : (-I_L.im) / (Vs / X0) = sq X0 / D := by
    have hIL_im : I_L.im = -((X0 * Vs) / D) := congrArg m143_Phasor.im hDiss.1
    rw [hIL_im, neg_neg]
    apply m143_div_eq_of_mul_eq hId_ne
    apply eq_of_mul_right_cancel hD_ne
    calc
      ((Vs / X0) * (sq X0 / D)) * D
        = (Vs / X0) * ((sq X0 / D) * D) := mul_assoc _ _ D
      _ = (Vs / X0) * sq X0 := by rw [div_mul_cancel _ hD_ne]
      _ = X0 * Vs := by
            dsimp only [sq]
            rw [← mul_assoc (Vs / X0) X0 X0, div_mul_cancel Vs hX0_ne, mul_comm]
      _ = ((X0 * Vs) / D) * D := (div_mul_cancel (X0 * Vs) hD_ne).symm
  have hDroop : (1 : F) - (-I_L.im) / (Vs / X0) = eps / D := by
    rw [hRatio]
    apply (eq_div_iff_mul_eq hD_ne).mpr
    rw [mul_sub, mul_one, mul_div_cancel_left _ hD_ne]
    dsimp only [D]
    rw [add_comm (sq X0) eps, add_sub_cancel]
  have hDroopPos : (0 : F) < (1 : F) - (-I_L.im) / (Vs / X0) := by
    rw [hDroop]
    exact div_pos heps_pos hD_pos
  have hDroopLt : (1 : F) - (-I_L.im) / (Vs / X0) < eps / sq X0 := by
    rw [hDroop]
    have hSqLtD : sq X0 < D := by
      dsimp only [D]
      apply lt_of_sub_pos
      rw [add_comm (sq X0) eps, add_sub_cancel]
      exact heps_pos
    have hCross : eps * sq X0 < eps * D := mul_lt_mul_of_pos_left hSqLtD heps_pos
    have hStep := mul_lt_mul_of_pos_right hCross (inv_pos (OrderedField.mul_pos hD_pos hSqX0_pos))
    have hL : (eps * sq X0) * inv (D * sq X0) = eps / D := by
      rw [← div_eq_mul_inv]
      apply m143_div_eq_of_mul_eq (mul_ne_zero hD_ne hSqX0_ne)
      calc
        (D * sq X0) * (eps / D)
          = (D * (eps / D)) * sq X0 := by
              rw [mul_comm D (sq X0), mul_assoc (sq X0) D (eps / D), mul_comm (sq X0) _]
        _ = eps * sq X0 := by rw [mul_div_cancel_left eps hD_ne]
    have hR : (eps * D) * inv (D * sq X0) = eps / sq X0 := by
      rw [← div_eq_mul_inv]
      apply m143_div_eq_of_mul_eq (mul_ne_zero hD_ne hSqX0_ne)
      calc
        (D * sq X0) * (eps / sq X0)
          = D * (sq X0 * (eps / sq X0)) := mul_assoc D (sq X0) _
        _ = D * eps := by rw [mul_div_cancel_left eps hSqX0_ne]
        _ = eps * D := mul_comm D eps
    rw [hL, hR] at hStep
    exact hStep
  have hEffNomLt : m143_lclEfficiency X0 r_dcr X0 < (1 : F) / (1 + (2 * r_dcr) / X0) := by
    dsimp only [m143_lclEfficiency]
    have h1p_pos : (0 : F) < 1 + (2 * r_dcr) / X0 :=
      add_pos OrderedField.zero_lt_one (div_pos (OrderedField.mul_pos two_pos hr_pos) hX0_pos)
    have h1p_ne : (1 : F) + (2 * r_dcr) / X0 ≠ 0 := ne_of_gt h1p_pos
    have hX2r_pos : (0 : F) < X0 + 2 * r_dcr :=
      add_pos hX0_pos (OrderedField.mul_pos two_pos hr_pos)
    have hX2r_ne : X0 + 2 * r_dcr ≠ 0 := ne_of_gt hX2r_pos
    have hRhsSimpl : (1 : F) / (1 + (2 * r_dcr) / X0) = X0 / (X0 + 2 * r_dcr) := by
      apply m143_div_eq_of_mul_eq h1p_ne
      apply eq_of_mul_right_cancel hX2r_ne
      calc
        ((1 + (2 * r_dcr) / X0) * (X0 / (X0 + 2 * r_dcr))) * (X0 + 2 * r_dcr)
          = (1 + (2 * r_dcr) / X0) * ((X0 / (X0 + 2 * r_dcr)) * (X0 + 2 * r_dcr)) :=
              mul_assoc _ _ _
        _ = (1 + (2 * r_dcr) / X0) * X0 := by rw [div_mul_cancel X0 hX2r_ne]
        _ = X0 + 2 * r_dcr := by rw [add_mul, one_mul, div_mul_cancel (2 * r_dcr) hX0_ne]
        _ = 1 * (X0 + 2 * r_dcr) := (one_mul _).symm
    -- wait: double-check orientation of second m143_div_eq_of_mul_eq!
    -- Instead of nested m143_div_eq_of_mul_eq, prove directly via eq_of_mul_right_cancel!
    rw [hRhsSimpl]
    let DenNom : F := (r_dcr + X0) * (sq X0 + sq r_dcr + r_dcr * X0)
    have hDenNom_pos : (0 : F) < DenNom :=
      OrderedField.mul_pos (add_pos hr_pos hX0_pos)
        (add_pos (add_pos hSqX0_pos (sq_pos_of_ne_zero (ne_of_gt hr_pos)))
                 (OrderedField.mul_pos hr_pos hX0_pos))
    have hDenNom_ne : DenNom ≠ 0 := ne_of_gt hDenNom_pos
    have hExpandDiff :
        DenNom - sq X0 * (X0 + 2 * r_dcr) =
        r_dcr * ((r_dcr * X0 + r_dcr * X0) + sq r_dcr) := by
      dsimp only [DenNom, sq]
      have hTwo : (2 : F) * r_dcr = r_dcr + r_dcr := by
        show (1 + 1) * r_dcr = r_dcr + r_dcr
        rw [add_mul, one_mul]
      rw [hTwo, mul_add (X0 * X0) X0 (r_dcr + r_dcr), mul_add (X0 * X0) r_dcr r_dcr]
      rw [add_mul r_dcr X0 ((X0 * X0 + r_dcr * r_dcr) + r_dcr * X0)]
      rw [mul_add r_dcr (X0 * X0 + r_dcr * r_dcr) (r_dcr * X0),
          mul_add r_dcr (X0 * X0) (r_dcr * r_dcr)]
      rw [mul_add X0 (X0 * X0 + r_dcr * r_dcr) (r_dcr * X0),
          mul_add X0 (X0 * X0) (r_dcr * r_dcr)]
      have c1 : r_dcr * (X0 * X0) = (X0 * X0) * r_dcr := mul_comm _ _
      have c2 : X0 * (X0 * X0) = (X0 * X0) * X0 := mul_comm _ _
      have c3 : X0 * (r_dcr * X0) = (X0 * X0) * r_dcr := by
        rw [mul_comm r_dcr X0, mul_assoc]
      have c4 : X0 * (r_dcr * r_dcr) = r_dcr * (r_dcr * X0) := by
        rw [mul_comm X0 (r_dcr * r_dcr), mul_assoc]
      rw [c1, c2, c3, c4]
      have hGroup :
          (((X0 * X0) * r_dcr + r_dcr * (r_dcr * r_dcr)) + r_dcr * (r_dcr * X0)) +
          (((X0 * X0) * X0 + r_dcr * (r_dcr * X0)) + (X0 * X0) * r_dcr) =
          (r_dcr * ((r_dcr * X0 + r_dcr * X0) + r_dcr * r_dcr)) +
          ((X0 * X0) * X0 + ((X0 * X0) * r_dcr + (X0 * X0) * r_dcr)) := by
        rw [mul_add r_dcr (r_dcr * X0 + r_dcr * X0) (r_dcr * r_dcr),
            mul_add r_dcr (r_dcr * X0) (r_dcr * X0)]
        rw [add_assoc ((X0 * X0) * r_dcr) (r_dcr * (r_dcr * r_dcr)) (r_dcr * (r_dcr * X0)),
            add_comm (r_dcr * (r_dcr * r_dcr)) (r_dcr * (r_dcr * X0)),
            ← add_assoc ((X0 * X0) * r_dcr) (r_dcr * (r_dcr * X0)) (r_dcr * (r_dcr * r_dcr))]
        rw [add_add_add_comm
              (((X0 * X0) * r_dcr + r_dcr * (r_dcr * X0))) (r_dcr * (r_dcr * r_dcr))
              ((X0 * X0) * X0 + r_dcr * (r_dcr * X0)) ((X0 * X0) * r_dcr)]
        rw [add_comm ((X0 * X0) * X0) (r_dcr * (r_dcr * X0)),
            ← add_assoc ((X0 * X0) * r_dcr + r_dcr * (r_dcr * X0))
                        (r_dcr * (r_dcr * X0)) ((X0 * X0) * X0),
            add_assoc ((X0 * X0) * r_dcr) (r_dcr * (r_dcr * X0)) (r_dcr * (r_dcr * X0))]
        rw [add_add_add_comm
              ((X0 * X0) * r_dcr + (r_dcr * (r_dcr * X0) + r_dcr * (r_dcr * X0)))
              ((X0 * X0) * X0)
              (r_dcr * (r_dcr * r_dcr)) ((X0 * X0) * r_dcr)]
        rw [add_comm ((X0 * X0) * r_dcr) (r_dcr * (r_dcr * X0) + r_dcr * (r_dcr * X0)),
            add_assoc (r_dcr * (r_dcr * X0) + r_dcr * (r_dcr * X0))
                      ((X0 * X0) * r_dcr) (r_dcr * (r_dcr * r_dcr)),
            add_comm ((X0 * X0) * r_dcr) (r_dcr * (r_dcr * r_dcr)),
            ← add_assoc (r_dcr * (r_dcr * X0) + r_dcr * (r_dcr * X0))
                        (r_dcr * (r_dcr * r_dcr)) ((X0 * X0) * r_dcr)]
        rw [add_assoc ((r_dcr * (r_dcr * X0) + r_dcr * (r_dcr * X0)) + r_dcr * (r_dcr * r_dcr))
                      ((X0 * X0) * r_dcr) (((X0 * X0) * X0) + ((X0 * X0) * r_dcr))]
        rw [add_comm ((X0 * X0) * r_dcr) (((X0 * X0) * X0) + ((X0 * X0) * r_dcr)),
            add_assoc ((X0 * X0) * X0) ((X0 * X0) * r_dcr) ((X0 * X0) * r_dcr)]
      rw [hGroup, add_sub_cancel]
    have hDenGt : sq X0 * (X0 + 2 * r_dcr) < DenNom := by
      apply lt_of_sub_pos
      rw [hExpandDiff]
      have hrX_pos : (0 : F) < r_dcr * X0 := OrderedField.mul_pos hr_pos hX0_pos
      exact OrderedField.mul_pos hr_pos
        (add_pos (add_pos hrX_pos hrX_pos) (sq_pos_of_ne_zero (ne_of_gt hr_pos)))
    have hCross : (sq X0 * X0) * (X0 + 2 * r_dcr) < DenNom * X0 := by
      have hMulX := mul_lt_mul_of_pos_right hDenGt hX0_pos
      have hL : (sq X0 * (X0 + 2 * r_dcr)) * X0 = (sq X0 * X0) * (X0 + 2 * r_dcr) := by
        rw [mul_assoc (sq X0) (X0 + 2 * r_dcr) X0,
            mul_comm (X0 + 2 * r_dcr) X0, ← mul_assoc]
      rw [← hL]
      exact hMulX
    have hStep := mul_lt_mul_of_pos_right hCross
      (inv_pos (OrderedField.mul_pos hDenNom_pos hX2r_pos))
    have hL1 : ((sq X0 * X0) * (X0 + 2 * r_dcr)) * inv (DenNom * (X0 + 2 * r_dcr)) =
        (sq X0 * X0) / DenNom := by
      rw [← div_eq_mul_inv]
      apply m143_div_eq_of_mul_eq (mul_ne_zero hDenNom_ne hX2r_ne)
      calc
        (DenNom * (X0 + 2 * r_dcr)) * ((sq X0 * X0) / DenNom)
          = (DenNom * ((sq X0 * X0) / DenNom)) * (X0 + 2 * r_dcr) := by
              rw [mul_comm DenNom (X0 + 2 * r_dcr), mul_assoc, mul_comm (X0 + 2 * r_dcr) _]
        _ = (sq X0 * X0) * (X0 + 2 * r_dcr) := by
              rw [mul_div_cancel_left _ hDenNom_ne]
    have hR1 : (DenNom * X0) * inv (DenNom * (X0 + 2 * r_dcr)) = X0 / (X0 + 2 * r_dcr) := by
      rw [← div_eq_mul_inv]
      exact m143_cancel_common_left hDenNom_ne hX2r_ne
    rw [hL1, hR1] at hStep
    exact hStep
  exact ⟨hDroop, hDroopPos, hDroopLt, hEffNomLt⟩

-- ============================================================================
-- THEOREM 12: EV WIRELESS CHARGER & PYTHAGOREAN DCR RATIONAL MASTER WITNESS
-- ============================================================================
theorem m143_ev_wireless_charger_rational_master_witness
    {F : Type u} [OrderedField F] :
    let n10 : F := m143_natF 10
    let n100 : F := n10 * n10
    let X0 : F := n10 * n100
    let Vs : F := m143_natF 4 * n100
    let T : m143_LCCTank F :=
      { Lf := 1,
        Cf := 1,
        Cs := m143_natF 49 / m143_natF 32,
        Lp := m143_natF 81 / m143_natF 49 }
    let w_CC : F := 1
    let w_CV : F := m143_natF 4 / m143_natF 3
    let Vs_ev : F := m143_natF 35 * n10
    (∀ (I_in1 I_sh1 I_L1 V_C1 V_L1 I_in2 I_sh2 I_L2 V_C2 V_L2 : m143_Phasor F),
      m143_pSub (m143_vSrc Vs) V_C1 = m143_pMul (m143_zInd X0) I_in1 →
      V_C1 = m143_pMul (m143_zCap X0) I_sh1 →
      m143_pSub V_C1 V_L1 = m143_pMul (m143_zInd X0) I_L1 →
      V_L1 = m143_pMul (m143_zRes n100) I_L1 →
      I_in1 = m143_pAdd I_sh1 I_L1 →
      m143_pSub (m143_vSrc Vs) V_C2 = m143_pMul (m143_zInd X0) I_in2 →
      V_C2 = m143_pMul (m143_zCap X0) I_sh2 →
      m143_pSub V_C2 V_L2 = m143_pMul (m143_zInd X0) I_L2 →
      V_L2 = m143_pMul (m143_zRes (m143_natF 2 * X0)) I_L2 →
      I_in2 = m143_pAdd I_sh2 I_L2 →
      I_L1 = { re := 0, im := -(m143_natF 2 / m143_natF 5) } ∧
      I_L2 = I_L1 ∧
      I_in1 = { re := 1 / m143_natF 25, im := 0 } ∧
      I_in2 = { re := m143_natF 4 / m143_natF 5, im := 0 }) ∧
    (∀ (I_in0 I_sh0 I_L0 V_C0 V_L0 : m143_Phasor F),
      m143_pSub (m143_vSrc Vs) V_C0 = m143_pMul (m143_zInd X0) I_in0 →
      V_C0 = m143_pMul (m143_zCap X0) I_sh0 →
      m143_pSub V_C0 V_L0 = m143_pMul (m143_zInd X0) I_L0 →
      V_L0 = m143_pMul (m143_zRes 0) I_L0 →
      I_in0 = m143_pAdd I_sh0 I_L0 →
      I_in0 = m143_pZero ∧
      I_L0 = { re := 0, im := -(m143_natF 2 / m143_natF 5) }) ∧
    ((∀ (R_L : F) (I_in I_Cf I_L V_C V_out : m143_Phasor F),
        (0 : F) ≤ R_L →
        m143_pSub (m143_vSrc Vs_ev) V_C = m143_pMul (m143_zInd (m143_lccXf T w_CC)) I_in →
        V_C = m143_pMul (m143_zCap (m143_lccXCf T w_CC)) I_Cf →
        m143_pSub V_C V_out = m143_pMul (m143_zInd (m143_lccX2 T w_CC)) I_L →
        V_out = m143_pMul (m143_zRes R_L) I_L →
        I_in = m143_pAdd I_Cf I_L →
        I_L = { re := 0, im := -Vs_ev } ∧
        m143_pReactivePower (m143_vSrc Vs_ev) I_in = 0) ∧
     (∀ (R_L : F) (I_in I_Cf I_L V_C V_out : m143_Phasor F),
        (0 : F) < R_L →
        m143_pSub (m143_vSrc Vs_ev) V_C = m143_pMul (m143_zInd (m143_lccXf T w_CV)) I_in →
        V_C = m143_pMul (m143_zCap (m143_lccXCf T w_CV)) I_Cf →
        m143_pSub V_C V_out = m143_pMul (m143_zInd (m143_lccX2 T w_CV)) I_L →
        V_out = m143_pMul (m143_zRes R_L) I_L →
        I_in = m143_pAdd I_Cf I_L →
        V_out = { re := -(m143_natF 45 * n10), im := 0 })) ∧
    (sq (m143_natF 5 : F) = sq (m143_natF 4 : F) + sq (m143_natF 3 : F) ∧
     m143_lclEfficiency (m143_natF 4 : F) (m143_natF 3 : F) (m143_natF 5 : F) =
       (1 : F) / (m143_natF 4 : F) ∧
     ∀ (R_L : F), (0 : F) < R_L → R_L ≠ (m143_natF 5 : F) →
       m143_lclEfficiency (m143_natF 4 : F) (m143_natF 3 : F) R_L <
         (1 : F) / (m143_natF 4 : F)) := by
  let n10 : F := m143_natF 10
  let n100 : F := n10 * n10
  let X0 : F := n10 * n100
  let Vs : F := m143_natF 4 * n100
  let T : m143_LCCTank F :=
    { Lf := 1,
      Cf := 1,
      Cs := m143_natF 49 / m143_natF 32,
      Lp := m143_natF 81 / m143_natF 49 }
  let w_CC : F := 1
  let w_CV : F := m143_natF 4 / m143_natF 3
  let Vs_ev : F := m143_natF 35 * n10
  have h3_pos : (0 : F) < m143_natF 3 := m143_natF_succ_pos 2
  have h4_pos : (0 : F) < m143_natF 4 := m143_natF_succ_pos 3
  have h5_pos : (0 : F) < m143_natF 5 := m143_natF_succ_pos 4
  have h7_pos : (0 : F) < m143_natF 7 := m143_natF_succ_pos 6
  have h9_pos : (0 : F) < m143_natF 9 := m143_natF_succ_pos 8
  have h10_pos : (0 : F) < n10 := m143_natF_succ_pos 9
  have h25_pos : (0 : F) < m143_natF 25 := m143_natF_succ_pos 24
  have h32_pos : (0 : F) < m143_natF 32 := m143_natF_succ_pos 31
  have h49_pos : (0 : F) < m143_natF 49 := m143_natF_succ_pos 48
  have h81_pos : (0 : F) < m143_natF 81 := m143_natF_succ_pos 80
  have h100_pos : (0 : F) < n100 := OrderedField.mul_pos h10_pos h10_pos
  have hX0_pos : (0 : F) < X0 := OrderedField.mul_pos h10_pos h100_pos
  have hVs_pos : (0 : F) < Vs := OrderedField.mul_pos h4_pos h100_pos
  have hX0_ne : X0 ≠ 0 := ne_of_gt hX0_pos
  have h5_ne : (m143_natF 5 : F) ≠ 0 := ne_of_gt h5_pos
  have h25_ne : (m143_natF 25 : F) ≠ 0 := ne_of_gt h25_pos
  have hVsDivX0 : Vs / X0 = m143_natF 2 / m143_natF 5 := by
    apply m143_div_eq_of_mul_eq hX0_ne
    apply eq_of_mul_right_cancel h5_ne
    calc
      (X0 * (m143_natF 2 / m143_natF 5)) * m143_natF 5
        = X0 * ((m143_natF 2 / m143_natF 5) * m143_natF 5) := mul_assoc _ _ _
      _ = X0 * m143_natF 2 := by rw [div_mul_cancel _ h5_ne]
      _ = (m143_natF 2 * n10) * n100 := by
            dsimp only [X0]
            rw [mul_comm (n10 * n100) (m143_natF 2), ← mul_assoc]
      _ = (m143_natF 4 * m143_natF 5) * n100 := by
            dsimp only [n10]
            rw [← m143_natF_mul 2 10, ← m143_natF_mul 4 5]
      _ = Vs * m143_natF 5 := by
            dsimp only [Vs]
            rw [mul_assoc (m143_natF 4) (m143_natF 5) n100,
                mul_comm (m143_natF 5) n100, ← mul_assoc]
  have hPart1 :
      ∀ (I_in1 I_sh1 I_L1 V_C1 V_L1 I_in2 I_sh2 I_L2 V_C2 V_L2 : m143_Phasor F),
        m143_pSub (m143_vSrc Vs) V_C1 = m143_pMul (m143_zInd X0) I_in1 →
        V_C1 = m143_pMul (m143_zCap X0) I_sh1 →
        m143_pSub V_C1 V_L1 = m143_pMul (m143_zInd X0) I_L1 →
        V_L1 = m143_pMul (m143_zRes n100) I_L1 →
        I_in1 = m143_pAdd I_sh1 I_L1 →
        m143_pSub (m143_vSrc Vs) V_C2 = m143_pMul (m143_zInd X0) I_in2 →
        V_C2 = m143_pMul (m143_zCap X0) I_sh2 →
        m143_pSub V_C2 V_L2 = m143_pMul (m143_zInd X0) I_L2 →
        V_L2 = m143_pMul (m143_zRes (m143_natF 2 * X0)) I_L2 →
        I_in2 = m143_pAdd I_sh2 I_L2 →
        I_L1 = { re := 0, im := -(m143_natF 2 / m143_natF 5) } ∧
        I_L2 = I_L1 ∧
        I_in1 = { re := 1 / m143_natF 25, im := 0 } ∧
        I_in2 = { re := m143_natF 4 / m143_natF 5, im := 0 } := by
    intro I_in1 I_sh1 I_L1 V_C1 V_L1 I_in2 I_sh2 I_L2 V_C2 V_L2
      h1a h1b h1c h1d h1e h2a h2b h2c h2d h2e
    have c1 := m143_boucherot_lcl_load_independent_constant_current
      hX0_ne h1a h1b h1c h1d h1e
    have u1 := m143_boucherot_lcl_all_load_unity_power_factor_gyration
      hX0_ne h1a h1b h1c h1d h1e
    have c2 := m143_boucherot_lcl_load_independent_constant_current
      hX0_ne h2a h2b h2c h2d h2e
    have u2 := m143_boucherot_lcl_all_load_unity_power_factor_gyration
      hX0_ne h2a h2b h2c h2d h2e
    have hIL1_eq : I_L1 = { re := 0, im := -(m143_natF 2 / m143_natF 5) } := by
      rw [c1.1, hVsDivX0]
    have hIL2_eq : I_L2 = I_L1 := by
      rw [c2.1, c1.1]
    have hIn1_val : (n100 / sq X0) * Vs = 1 / m143_natF 25 := by
      rw [← m143_div_div_sq n100 Vs hX0_ne, hVsDivX0, m143_mul_div_assoc]
      apply m143_div_eq_of_mul_eq hX0_ne
      apply eq_of_mul_right_cancel h25_ne
      calc
        (X0 * (1 / m143_natF 25)) * m143_natF 25
          = X0 * ((1 / m143_natF 25) * m143_natF 25) := mul_assoc _ _ _
        _ = X0 := by rw [div_mul_cancel 1 h25_ne, mul_one]
        _ = (m143_natF 2 * m143_natF 5) * n100 := by
              dsimp only [X0, n10]
              rw [← m143_natF_mul 2 5]
        _ = ((n100 * m143_natF 2) / m143_natF 5) * m143_natF 25 := by
              have h25eq : (m143_natF 25 : F) = m143_natF 5 * m143_natF 5 := m143_natF_mul 5 5
              rw [h25eq, ← mul_assoc ((n100 * m143_natF 2) / m143_natF 5) (m143_natF 5) (m143_natF 5),
                  div_mul_cancel _ h5_ne, mul_comm n100 (m143_natF 2),
                  mul_assoc (m143_natF 2) n100 (m143_natF 5),
                  mul_comm n100 (m143_natF 5),
                  ← mul_assoc (m143_natF 2) (m143_natF 5) n100]
    have hIn2_val : ((m143_natF 2 * X0) / sq X0) * Vs = m143_natF 4 / m143_natF 5 := by
      rw [← m143_div_div_sq (m143_natF 2 * X0) Vs hX0_ne, hVsDivX0]
      have hCancelX : ((m143_natF 2 * X0) * (m143_natF 2 / m143_natF 5)) / X0 =
          m143_natF 2 * (m143_natF 2 / m143_natF 5) := by
        rw [mul_comm (m143_natF 2) X0, mul_assoc X0 (m143_natF 2) _,
            mul_comm X0 (m143_natF 2 * (m143_natF 2 / m143_natF 5)),
            mul_div_cancel_right _ hX0_ne]
      rw [hCancelX, m143_mul_div_assoc, ← m143_natF_mul 2 2]
    have hIn1_eq : I_in1 = { re := 1 / m143_natF 25, im := 0 } := by
      rw [u1.1, hIn1_val]
    have hIn2_eq : I_in2 = { re := m143_natF 4 / m143_natF 5, im := 0 } := by
      rw [u2.1, hIn2_val]
    exact ⟨hIL1_eq, hIL2_eq, hIn1_eq, hIn2_eq⟩
  have hPart2 :
      ∀ (I_in0 I_sh0 I_L0 V_C0 V_L0 : m143_Phasor F),
        m143_pSub (m143_vSrc Vs) V_C0 = m143_pMul (m143_zInd X0) I_in0 →
        V_C0 = m143_pMul (m143_zCap X0) I_sh0 →
        m143_pSub V_C0 V_L0 = m143_pMul (m143_zInd X0) I_L0 →
        V_L0 = m143_pMul (m143_zRes 0) I_L0 →
        I_in0 = m143_pAdd I_sh0 I_L0 →
        I_in0 = m143_pZero ∧
        I_L0 = { re := 0, im := -(m143_natF 2 / m143_natF 5) } := by
    intro I_in0 I_sh0 I_L0 V_C0 V_L0 ha hb hc hd he
    have hDS := (m143_dead_short_zero_source_current_vs_open_circuit_divergence
      hX0_pos hVs_pos).1 I_in0 I_sh0 I_L0 V_C0 V_L0 ha hb hc hd he
    have hIL0 : I_L0 = { re := 0, im := -(m143_natF 2 / m143_natF 5) } := by
      rw [hDS.2.2.1, hVsDivX0]
    exact ⟨hDS.1, hIL0⟩
  have hCC_Xf1 : m143_lccXf T w_CC = 1 := by
    dsimp only [m143_lccXf, T, w_CC]
    exact one_mul 1
  have hCC_res1 : m143_lccXf T w_CC = m143_lccXCf T w_CC := by
    rw [hCC_Xf1]
    dsimp only [m143_lccXCf, T, w_CC]
    rw [one_mul]
    exact (m143_div_self (ne_of_gt OrderedField.zero_lt_one)).symm
  have hCC_res2 : m143_lccX2 T w_CC = m143_lccXf T w_CC := by
    rw [hCC_Xf1]
    dsimp only [m143_lccX2, T, w_CC]
    rw [one_mul, one_mul, m143_one_div_div (ne_of_gt h49_pos) (ne_of_gt h32_pos),
        div_eq_mul_inv (m143_natF 81) _, div_eq_mul_inv (m143_natF 32) _,
        ← sub_mul, ← div_eq_mul_inv]
    have h81 : (m143_natF 81 : F) = m143_natF 32 + m143_natF 49 := m143_natF_add 32 49
    rw [h81, add_comm (m143_natF 32) (m143_natF 49), add_sub_cancel,
        m143_div_self (ne_of_gt h49_pos)]
  have hSqOm : sq (sq w_CV - 1) = T.Lf / T.Lp := by
    dsimp only [w_CV, T]
    have h3_ne : (m143_natF 3 : F) ≠ 0 := ne_of_gt h3_pos
    have h9_ne : (m143_natF 9 : F) ≠ 0 := ne_of_gt h9_pos
    have hSq43 : sq ((m143_natF 4 : F) / m143_natF 3) = m143_natF 16 / m143_natF 9 := by
      rw [m143_sq_div (m143_natF 4) h3_ne]
      dsimp only [sq]
      rw [← m143_natF_mul 4 4, ← m143_natF_mul 3 3]
    have hSub1 : (m143_natF 16 : F) / m143_natF 9 - 1 = m143_natF 7 / m143_natF 9 := by
      rw [← m143_div_self h9_ne, div_eq_mul_inv (m143_natF 16) _,
          div_eq_mul_inv (m143_natF 9) _, ← sub_mul, ← div_eq_mul_inv]
      have h16 : (m143_natF 16 : F) = m143_natF 9 + m143_natF 7 := m143_natF_add 9 7
      rw [h16, add_comm (m143_natF 9) (m143_natF 7), add_sub_cancel]
    rw [hSq43, hSub1, m143_sq_div (m143_natF 7) h9_ne,
        m143_one_div_div (ne_of_gt h81_pos) (ne_of_gt h49_pos)]
    dsimp only [sq]
    rw [← m143_natF_mul 7 7, ← m143_natF_mul 9 9]
  have hDetCV :
      (m143_lccXf T w_CV + m143_lccX2 T w_CV) -
        (m143_lccXf T w_CV * m143_lccX2 T w_CV) / m143_lccXCf T w_CV = 0 := by
    have hLocus := (m143_lcc_cv_frequency_polynomial_and_inductance_ratio_gain_law
      (Vs := Vs_ev) (w_CC := w_CC) (Omega := w_CV)
      T OrderedField.zero_lt_one OrderedField.zero_lt_one
      (div_pos h49_pos h32_pos) (div_pos h81_pos h49_pos)
      OrderedField.zero_lt_one (div_pos h4_pos h3_pos) hCC_res1 hCC_res2).1
    have hLocusMp := hLocus.mpr hSqOm
    have hwCV_id : w_CV * w_CC = w_CV := mul_one w_CV
    rw [hwCV_id] at hLocusMp
    exact hLocusMp
  have hXCf_cv_eq : m143_lccXCf T w_CV = m143_natF 3 / m143_natF 4 := by
    dsimp only [m143_lccXCf, T, w_CV]
    rw [mul_one]
    exact m143_one_div_div (ne_of_gt h4_pos) (ne_of_gt h3_pos)
  have hAlphaCV_eq :
      (1 : F) - m143_lccXf T w_CV / m143_lccXCf T w_CV = -(m143_natF 7 / m143_natF 9) := by
    rw [hXCf_cv_eq]
    dsimp only [m143_lccXf, T, w_CV]
    rw [mul_one]
    have hRatio169 : ((m143_natF 4 : F) / m143_natF 3) / (m143_natF 3 / m143_natF 4) =
        m143_natF 16 / m143_natF 9 := by
      apply m143_div_eq_of_mul_eq (ne_of_gt (div_pos h3_pos h4_pos))
      rw [m143_div_mul_div (m143_natF 3) (m143_natF 16) (ne_of_gt h4_pos) (ne_of_gt h9_pos)]
      apply m143_div_eq_of_mul_eq (mul_ne_zero (ne_of_gt h4_pos) (ne_of_gt h9_pos))
      apply eq_of_mul_right_cancel (ne_of_gt h3_pos)
      calc
        ((m143_natF 4 * m143_natF 9) * (m143_natF 4 / m143_natF 3)) * m143_natF 3
          = (m143_natF 4 * m143_natF 9) * ((m143_natF 4 / m143_natF 3) * m143_natF 3) :=
              mul_assoc _ _ _
        _ = (m143_natF 4 * m143_natF 9) * m143_natF 4 := by
              rw [div_mul_cancel _ (ne_of_gt h3_pos)]
        _ = (m143_natF 3 * m143_natF 16) * m143_natF 3 := by
              rw [mul_comm (m143_natF 4) (m143_natF 9),
                  mul_assoc (m143_natF 9) (m143_natF 4) (m143_natF 4),
                  ← m143_natF_mul 4 4, ← m143_natF_mul 9 16,
                  ← m143_natF_mul 3 16, ← m143_natF_mul 48 3]
    rw [hRatio169, ← neg_sub (m143_natF 16 / m143_natF 9) 1]
    have hSub1 : (m143_natF 16 : F) / m143_natF 9 - 1 = m143_natF 7 / m143_natF 9 := by
      rw [← m143_div_self (ne_of_gt h9_pos), div_eq_mul_inv (m143_natF 16) _,
          div_eq_mul_inv (m143_natF 9) _, ← sub_mul, ← div_eq_mul_inv]
      have h16 : (m143_natF 16 : F) = m143_natF 9 + m143_natF 7 := m143_natF_add 9 7
      rw [h16, add_comm (m143_natF 9) (m143_natF 7), add_sub_cancel]
    rw [hSub1]
  have hAlphaCV_ne : (1 : F) - m143_lccXf T w_CV / m143_lccXCf T w_CV ≠ 0 := by
    rw [hAlphaCV_eq]
    intro h0
    exact ne_of_gt (div_pos h7_pos h9_pos) (eq_zero_of_neg_eq_zero h0)
  have hXCf_cv_ne : m143_lccXCf T w_CV ≠ 0 := by
    rw [hXCf_cv_eq]
    exact ne_of_gt (div_pos h3_pos h4_pos)
  have hXf_cc_ne : m143_lccXf T w_CC ≠ 0 := by
    rw [hCC_Xf1]
    exact ne_of_gt OrderedField.zero_lt_one
  have hLCC := m143_lcc_four_element_dual_frequency_cc_and_cv_hopping
    (Vs := Vs_ev) T hXf_cc_ne hCC_res1 hCC_res2 hXCf_cv_ne hAlphaCV_ne hDetCV
  have hPart3a :
      ∀ (R_L : F) (I_in I_Cf I_L V_C V_out : m143_Phasor F),
        (0 : F) ≤ R_L →
        m143_pSub (m143_vSrc Vs_ev) V_C = m143_pMul (m143_zInd (m143_lccXf T w_CC)) I_in →
        V_C = m143_pMul (m143_zCap (m143_lccXCf T w_CC)) I_Cf →
        m143_pSub V_C V_out = m143_pMul (m143_zInd (m143_lccX2 T w_CC)) I_L →
        V_out = m143_pMul (m143_zRes R_L) I_L →
        I_in = m143_pAdd I_Cf I_L →
        I_L = { re := 0, im := -Vs_ev } ∧
        m143_pReactivePower (m143_vSrc Vs_ev) I_in = 0 := by
    intro R_L I_in I_Cf I_L V_C V_out hRL ha hb hc hd he
    have r := hLCC.1 R_L I_in I_Cf I_L V_C V_out hRL ha hb hc hd he
    have hDiv1' : Vs_ev / (1 : F) = Vs_ev := by
      apply m143_div_eq_of_mul_eq (ne_of_gt OrderedField.zero_lt_one)
      exact one_mul Vs_ev
    have hIL_ev : I_L = { re := 0, im := -Vs_ev } := by
      rw [r.1, hCC_Xf1, hDiv1']
    exact ⟨hIL_ev, r.2.2⟩
  have hPart3b :
      ∀ (R_L : F) (I_in I_Cf I_L V_C V_out : m143_Phasor F),
        (0 : F) < R_L →
        m143_pSub (m143_vSrc Vs_ev) V_C = m143_pMul (m143_zInd (m143_lccXf T w_CV)) I_in →
        V_C = m143_pMul (m143_zCap (m143_lccXCf T w_CV)) I_Cf →
        m143_pSub V_C V_out = m143_pMul (m143_zInd (m143_lccX2 T w_CV)) I_L →
        V_out = m143_pMul (m143_zRes R_L) I_L →
        I_in = m143_pAdd I_Cf I_L →
        V_out = { re := -(m143_natF 45 * n10), im := 0 } := by
    intro R_L I_in I_Cf I_L V_C V_out hRL ha hb hc hd he
    have r := (hLCC.2 R_L hRL).2 I_in I_Cf I_L V_C V_out ha hb hc hd he
    have h450 : Vs_ev / (1 - m143_lccXf T w_CV / m143_lccXCf T w_CV) =
        -(m143_natF 45 * n10) := by
      apply m143_div_eq_of_mul_eq hAlphaCV_ne
      rw [hAlphaCV_eq, neg_mul_neg]
      dsimp only [Vs_ev]
      calc
        (m143_natF 7 / m143_natF 9) * (m143_natF 45 * n10)
          = ((m143_natF 7 * m143_natF 45) / m143_natF 9) * n10 := by
              rw [← mul_assoc, m143_div_mul_assoc]
        _ = m143_natF 35 * n10 := by
              have h45 : (m143_natF 45 : F) = m143_natF 5 * m143_natF 9 := m143_natF_mul 5 9
              have h35 : (m143_natF 35 : F) = m143_natF 7 * m143_natF 5 := m143_natF_mul 7 5
              rw [h45, ← mul_assoc (m143_natF 7) (m143_natF 5) (m143_natF 9),
                  ← h35, mul_div_cancel_right _ (ne_of_gt h9_pos)]
    rw [r, h450]
  have hPyth : sq (m143_natF 5 : F) = sq (m143_natF 4 : F) + sq (m143_natF 3 : F) := by
    dsimp only [sq]
    rw [← m143_natF_mul (F := F) 5 5, ← m143_natF_mul (F := F) 4 4,
        ← m143_natF_mul (F := F) 3 3, ← m143_natF_add (F := F) 16 9]
  have hPeakEta : m143_lclEfficiency (m143_natF 4 : F) (m143_natF 3 : F) (m143_natF 5 : F) =
      (1 : F) / (m143_natF 4 : F) := by
    dsimp only [m143_lclEfficiency, sq]
    rw [← m143_natF_mul (F := F) 4 4, ← m143_natF_mul (F := F) 16 5,
        ← m143_natF_add (F := F) 3 5, ← m143_natF_mul (F := F) 3 3,
        ← m143_natF_add (F := F) 16 9, ← m143_natF_mul (F := F) 3 5,
        ← m143_natF_add (F := F) 25 15, ← m143_natF_mul (F := F) 8 40]
    have r80 : (m143_natF (16 * 5) : F) = (m143_natF 80 : F) * (1 : F) :=
      (mul_one (m143_natF 80 : F)).symm
    have hFact320 : (m143_natF (8 * 40) : F) = (m143_natF 80 : F) * (m143_natF 4 : F) := by
      have r320 : (m143_natF (8 * 40) : F) = m143_natF (80 * 4) := rfl
      rw [r320, m143_natF_mul (F := F) 80 4]
    rw [r80, hFact320]
    have h80_pos : (0 : F) < m143_natF 80 := m143_natF_succ_pos 79
    exact m143_cancel_common_left (ne_of_gt h80_pos) (ne_of_gt h4_pos)
  have hStrictAll :
      ∀ (R_L : F), (0 : F) < R_L → R_L ≠ (m143_natF 5 : F) →
        m143_lclEfficiency (m143_natF 4 : F) (m143_natF 3 : F) R_L <
          (1 : F) / (m143_natF 4 : F) := by
    intro R_L hRL_pos hRL_ne5
    let X4 : F := m143_natF 4
    let r3 : F := m143_natF 3
    let R5 : F := m143_natF 5
    have hrRL_pos : (0 : F) < r3 + R_L := add_pos h3_pos hRL_pos
    let D1 : F := sq X4 + r3 * (r3 + R_L)
    have hD1_pos : (0 : F) < D1 :=
      add_pos (sq_pos_of_ne_zero (ne_of_gt h4_pos)) (OrderedField.mul_pos h3_pos hrRL_pos)
    have hD1_ne : D1 ≠ 0 := ne_of_gt hD1_pos
    have hX4_ne : X4 ≠ 0 := ne_of_gt h4_pos
    let I_L : m143_Phasor F := { re := 0, im := -(X4 / D1) }
    let V_L : m143_Phasor F := m143_pMul (m143_zRes R_L) I_L
    let V_C : m143_Phasor F := m143_pAdd (m143_pMul (m143_zIndDCR r3 X4) I_L) V_L
    let I_sh : m143_Phasor F := m143_pMul { re := (0 : F), im := (1 : F) / X4 } V_C
    let I_in : m143_Phasor F := m143_pAdd I_sh I_L
    have hBL : V_L = m143_pMul (m143_zRes R_L) I_L := rfl
    have hKCL : I_in = m143_pAdd I_sh I_L := rfl
    have hB2 : m143_pSub V_C V_L = m143_pMul (m143_zIndDCR r3 X4) I_L := by
      dsimp only [V_C]
      apply m143_phasor_ext
      · dsimp only [m143_pSub, m143_pAdd]
        exact add_sub_cancel _ _
      · dsimp only [m143_pSub, m143_pAdd]
        exact add_sub_cancel _ _
    have hBsh : V_C = m143_pMul (m143_zCap X4) I_sh := by
      dsimp only [I_sh]
      rw [← m143_pMul_assoc]
      have hId : m143_pMul (m143_zCap X4) { re := (0 : F), im := (1 : F) / X4 } =
          m143_zRes (1 : F) := by
        rw [m143_pMul_zCap]
        apply m143_phasor_ext
        · dsimp only [m143_zRes]
          exact mul_div_cancel_left 1 hX4_ne
        · dsimp only [m143_zRes]
          rw [mul_zero, neg_zero]
      rw [hId, m143_pMul_zRes]
      apply m143_phasor_ext
      · dsimp only
        exact (one_mul V_C.re).symm
      · dsimp only
        exact (one_mul V_C.im).symm
    have hB1 : m143_pSub (m143_vSrc (1 : F)) V_C = m143_pMul (m143_zIndDCR r3 X4) I_in := by
      have hVC_eq : V_C = { re := ((X4 * X4) / D1), im := -(((r3 + R_L) * X4) / D1) } := by
        dsimp only [V_C, V_L, I_L]
        rw [m143_pMul_zRes]
        apply m143_phasor_ext
        · dsimp only [m143_pAdd, m143_pMul, m143_zIndDCR]
          rw [mul_zero, mul_neg, m143_zero_sub, neg_neg, mul_zero, add_zero, m143_mul_div_assoc]
        · dsimp only [m143_pAdd, m143_pMul, m143_zIndDCR]
          rw [mul_zero, add_zero, mul_neg, mul_neg, ← neg_add,
              m143_mul_div_assoc, m143_mul_div_assoc,
              div_eq_mul_inv (r3 * X4) D1, div_eq_mul_inv (R_L * X4) D1,
              ← add_mul, ← add_mul r3 R_L X4, ← div_eq_mul_inv]
      have hIin_eq : I_in = { re := (r3 + R_L) / D1, im := 0 } := by
        dsimp only [I_in, I_sh]
        rw [hVC_eq]
        apply m143_phasor_ext
        · dsimp only [m143_pAdd, m143_pMul, I_L]
          rw [zero_mul, mul_neg, m143_zero_sub, neg_neg, add_zero]
          rw [m143_div_mul_div 1 ((r3 + R_L) * X4) hX4_ne hD1_ne, one_mul,
              mul_comm (r3 + R_L) X4]
          exact m143_cancel_common_left hX4_ne hD1_ne
        · dsimp only [m143_pAdd, m143_pMul, I_L]
          rw [zero_mul, zero_add,
              m143_div_mul_div 1 (X4 * X4) hX4_ne hD1_ne, one_mul,
              m143_cancel_common_left hX4_ne hD1_ne, add_neg_cancel]
      rw [hVC_eq, hIin_eq]
      apply m143_phasor_ext
      · dsimp only [m143_pSub, m143_vSrc, m143_pMul, m143_zIndDCR]
        rw [mul_zero, sub_zero, m143_mul_div_assoc]
        rw [← m143_div_self hD1_ne]
        dsimp only [D1, sq]
        rw [div_eq_mul_inv (X4 * X4 + r3 * (r3 + R_L)) _,
            div_eq_mul_inv (X4 * X4) _, ← sub_mul,
            add_comm (X4 * X4) _, add_sub_cancel, ← div_eq_mul_inv]
      · dsimp only [m143_pSub, m143_vSrc, m143_pMul, m143_zIndDCR]
        rw [m143_zero_sub, neg_neg, mul_zero, zero_add,
            m143_mul_div_assoc, mul_comm X4 (r3 + R_L)]
    have hOpt := m143_finite_inductor_dcr_efficiency_and_optimal_matched_load
      (R_opt := R5) h4_pos h3_pos hRL_pos (ne_of_gt OrderedField.zero_lt_one) h5_pos hPyth
      hB1 hBsh hB2 hBL hKCL
    have hLt := hOpt.2.2.2.2.2.2.2 hRL_ne5
    rw [hPeakEta] at hLt
    exact hLt
  exact ⟨hPart1, hPart2, ⟨hPart3a, hPart3b⟩, ⟨hPyth, hPeakEta, hStrictAll⟩⟩


/-- **Lemma W2-S06.4 (`m143_boucherot_lc_short_firewall_nof`)**:
    Generalizes `M143`/`M186` Boucherot L-C gyrator short-circuit current firewall
    to ANY `[NonOrderedField K]` (`GF5`, `ComplexExt F`, and `OrderedField F`). -/
theorem m143_boucherot_lc_short_firewall_nof {K : Type u} [NonOrderedField K]
    (X0 : K) (hX0 : X0 ≠ 0) (vRe vIm : K) :
    let iLRe := vIm / X0
    let iLIm := -(vRe / X0)
    let iCRe := -(vIm / X0)
    let iCIm := vRe / X0
    (iLRe + iCRe = 0) ∧
    (iLIm + iCIm = 0) ∧
    (X0 * (-iLIm) = vRe) ∧
    (X0 * iLRe = vIm) := by
  have hLRe : vIm / X0 + -(vIm / X0) = 0 := NonOrderedField.add_neg_cancel (vIm / X0)
  have hLIm : -(vRe / X0) + vRe / X0 = 0 := NonOrderedField.neg_add_cancel (vRe / X0)
  have h_nn : -(-(vRe / X0)) = vRe / X0 := by
    have hs : -(vRe / X0) + vRe / X0 = 0 := NonOrderedField.neg_add_cancel (vRe / X0)
    have h2 := congrArg (fun t => -(-(vRe / X0)) + t) hs
    dsimp at h2
    rw [← NonOrderedField.add_assoc, NonOrderedField.neg_add_cancel,
        NonOrderedField.zero_add, m139_nof_add_zero] at h2
    exact h2.symm
  have h_cancel : ∀ x : K, X0 * (x / X0) = x := fun x => by
    rw [NonOrderedField.div_eq_mul_inv,
        NonOrderedField.mul_comm x (NonOrderedField.inv X0),
        ← NonOrderedField.mul_assoc X0 (NonOrderedField.inv X0) x,
        NonOrderedField.mul_inv_cancel hX0,
        NonOrderedField.one_mul]
  refine ⟨hLRe, hLIm, ?_, h_cancel vIm⟩
  dsimp only
  rw [h_nn]
  exact h_cancel vRe

#print axioms m143_boucherot_lc_short_firewall_nof

end M143BoucherotLCCWirelessImmittanceModule
