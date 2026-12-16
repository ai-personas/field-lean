/-!
================================================================================
MODULE M168: THE GALOIS ELEMENT-COUNT GAP REFUTING REICHERT'S THEOREM OVER Q,
EXACT BEZOUTIAN-SYLVESTER MINIMIZATION DISCRIMINANT IDENTITY & UNIVERSAL
SQRT-FREE RATIONAL RICHARDS-REGULARIZATION
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks
(resistor Ohm laws, inductor/capacitor Laplace and 2-tuple sinusoidal phasor
reactance laws, and local nodal KCL) over an arbitrary `OrderedField F`
(`Init`-only, zero external imports, zero custom axioms, zero `propext`,
zero `Quot.sound`, zero `Classical.choice`, zero `sorryAx`).
================================================================================
-/

section M168GaloisReichertRefutationRationalRichardsModule

/-- Constructive natural-number embedding into `OrderedField F`. -/
def m168_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m168_natF k + 1

/-- Formal signed-integer pair `(pos, neg)` representing `natF pos - natF neg ∈ F`
    for zero-axiom reflective univariate and bivariate polynomial verification. -/
structure m168_SInt where
  pos : Nat
  neg : Nat

/-- Evaluation of `m168_SInt` in `OrderedField F`. -/
def m168_sEval {F : Type u} [OrderedField F] (c : m168_SInt) : F :=
  m168_natF c.pos - m168_natF c.neg

/-- Formal addition on `m168_SInt`. -/
def m168_sAdd (a b : m168_SInt) : m168_SInt :=
  ⟨a.pos + b.pos, a.neg + b.neg⟩

/-- Formal multiplication on `m168_SInt`. -/
def m168_sMul (a b : m168_SInt) : m168_SInt :=
  ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos⟩

/-- Univariate integer-coefficient polynomial evaluation `∑ c_i x^i` in `OrderedField F`. -/
def m168_uEval {F : Type u} [OrderedField F] : List m168_SInt → F → F
  | [], _ => 0
  | c :: cs, x => m168_sEval c + x * m168_uEval cs x

/-- Univariate polynomial addition. -/
def m168_uAdd : List m168_SInt → List m168_SInt → List m168_SInt
  | [], qs => qs
  | p :: ps, [] => p :: ps
  | p :: ps, q :: qs => m168_sAdd p q :: m168_uAdd ps qs

/-- Univariate polynomial scalar multiplication. -/
def m168_uScale (c : m168_SInt) : List m168_SInt → List m168_SInt
  | [] => []
  | p :: ps => m168_sMul c p :: m168_uScale c ps

/-- Univariate polynomial Cauchy product. -/
def m168_uMul : List m168_SInt → List m168_SInt → List m168_SInt
  | [], _ => []
  | p :: ps, qs => m168_uAdd (m168_uScale p qs) (⟨0, 0⟩ :: m168_uMul ps qs)

/-- Decidable boolean zero test on a univariate polynomial list. -/
def m168_uAllZeroB : List m168_SInt → Bool
  | [] => true
  | c :: cs => Nat.beq c.pos c.neg && m168_uAllZeroB cs

/-- Decidable boolean coefficient-wise equality test on univariate polynomial lists. -/
def m168_uEqB : List m168_SInt → List m168_SInt → Bool
  | [], qs => m168_uAllZeroB qs
  | p :: ps, [] => Nat.beq p.pos p.neg && m168_uAllZeroB ps
  | p :: ps, q :: qs => Nat.beq (p.pos + q.neg) (q.pos + p.neg) && m168_uEqB ps qs

/-- Bivariate integer-coefficient polynomial evaluation `∑_i x^i * (∑_j c_{i,j} y^j)` in `F`. -/
def m168_bEval {F : Type u} [OrderedField F] : List (List m168_SInt) → F → F → F
  | [], _, _ => 0
  | row :: rows, x, y => m168_uEval row y + x * m168_bEval rows x y

/-- Bivariate polynomial addition. -/
def m168_bAdd : List (List m168_SInt) → List (List m168_SInt) → List (List m168_SInt)
  | [], qs => qs
  | p :: ps, [] => p :: ps
  | p :: ps, q :: qs => m168_uAdd p q :: m168_bAdd ps qs

/-- Bivariate polynomial multiplication by a `y`-polynomial row. -/
def m168_bScaleRow (row : List m168_SInt) : List (List m168_SInt) → List (List m168_SInt)
  | [] => []
  | p :: ps => m168_uMul row p :: m168_bScaleRow row ps

/-- Bivariate polynomial Cauchy product. -/
def m168_bMul : List (List m168_SInt) → List (List m168_SInt) → List (List m168_SInt)
  | [], _ => []
  | row :: rows, qs => m168_bAdd (m168_bScaleRow row qs) ([] :: m168_bMul rows qs)

/-- Decidable boolean zero test on a bivariate polynomial list. -/
def m168_bAllZeroB : List (List m168_SInt) → Bool
  | [] => true
  | row :: rows => m168_uAllZeroB row && m168_bAllZeroB rows

/-- Decidable boolean coefficient-wise equality test on bivariate polynomial lists. -/
def m168_bEqB : List (List m168_SInt) → List (List m168_SInt) → Bool
  | [], qs => m168_bAllZeroB qs
  | p :: ps, [] => m168_uAllZeroB p && m168_bAllZeroB ps
  | p :: ps, q :: qs => m168_uEqB p q && m168_bEqB ps qs

/-- Two-component real sinusoidal phasor `(re, im) ∈ F × F` (zero complex-number axioms). -/
structure m168_Phasor (F : Type u) where
  re : F
  im : F

/-- Phasor addition. -/
def m168_pAdd {F : Type u} [OrderedField F] (a b : m168_Phasor F) : m168_Phasor F :=
  ⟨a.re + b.re, a.im + b.im⟩

/-- Phasor subtraction. -/
def m168_pSub {F : Type u} [OrderedField F] (a b : m168_Phasor F) : m168_Phasor F :=
  ⟨a.re - b.re, a.im - b.im⟩

/-- Phasor multiplication `(a_re + j a_im)(b_re + j b_im)`. -/
def m168_pMul {F : Type u} [OrderedField F] (a b : m168_Phasor F) : m168_Phasor F :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

/-- Formal biquadratic rational immittance `(a2*s^2 + a1*s + a0) / (b2*s^2 + b1*s + b0)`. -/
structure m168_Biquad (F : Type u) where
  a2 : F
  a1 : F
  a0 : F
  b2 : F
  b1 : F
  b0 : F

/-- Numerator evaluation `a2*s^2 + a1*s + a0`. -/
def m168_biquadNum {F : Type u} [OrderedField F] (Z : m168_Biquad F) (s : F) : F :=
  (Z.a2 * sq s + Z.a1 * s) + Z.a0

/-- Denominator evaluation `b2*s^2 + b1*s + b0`. -/
def m168_biquadDen {F : Type u} [OrderedField F] (Z : m168_Biquad F) (s : F) : F :=
  (Z.b2 * sq s + Z.b1 * s) + Z.b0

/-- Driving-point impedance evaluation `Z(s)` at Laplace parameter `s ∈ F`. -/
def m168_biquadEval {F : Type u} [OrderedField F] (Z : m168_Biquad F) (s : F) : F :=
  m168_biquadNum Z s / m168_biquadDen Z s

/-- Dual admittance biquadratic `Y(s) = 1 / Z(s)`. -/
def m168_biquadDual {F : Type u} (Z : m168_Biquad F) : m168_Biquad F :=
  ⟨Z.b2, Z.b1, Z.b0, Z.a2, Z.a1, Z.a0⟩

/-- Algebraic real-part numerator `(a0 - a2*u)*(b0 - b2*u) + a1*b1*u` at `u = w^2`. -/
def m168_reNum {F : Type u} [OrderedField F] (Z : m168_Biquad F) (u : F) : F :=
  (Z.a0 - Z.a2 * u) * (Z.b0 - Z.b2 * u) + (Z.a1 * Z.b1) * u

/-- Algebraic impedance real-part denominator `(b0 - b2*u)^2 + b1^2 * u` at `u = w^2`. -/
def m168_reDenZ {F : Type u} [OrderedField F] (Z : m168_Biquad F) (u : F) : F :=
  sq (Z.b0 - Z.b2 * u) + sq Z.b1 * u

/-- Algebraic impedance real part `Re Z(j w)` as a rational function of `u = w^2 ∈ F`. -/
def m168_reZ {F : Type u} [OrderedField F] (Z : m168_Biquad F) (u : F) : F :=
  m168_reNum Z u / m168_reDenZ Z u

/-- Algebraic admittance real part `Re Y(j w)` as a rational function of `u = w^2 ∈ F`. -/
def m168_reY {F : Type u} [OrderedField F] (Z : m168_Biquad F) (u : F) : F :=
  m168_reZ (m168_biquadDual Z) u

/-- Constructive Jiang-Smith endpoint regularity predicate on a biquadratic over `OrderedField F`:
    at least one of `Re Z(ju) - Z(0)`, `Re Z(ju) - Z(∞)`, `Re Y(ju) - Y(0)`, `Re Y(ju) - Y(∞)`
    has non-negative linear and quadratic numerators for all `u ≥ 0`. -/
def m168_IsRegularBiquad {F : Type u} [OrderedField F] (Z : m168_Biquad F) : Prop :=
  let B := Z.a1 * Z.b1 - (Z.a2 * Z.b0 + Z.a0 * Z.b2)
  let Ez := sq Z.b1 - 2 * (Z.b0 * Z.b2)
  let Ey := sq Z.a1 - 2 * (Z.a0 * Z.a2)
  ((0 : F) ≤ (Z.a2 * Z.b0 - Z.a0 * Z.b2) * Z.b2 ∧ (0 : F) ≤ B * Z.b0 - Z.a0 * Ez) ∨
  ((0 : F) ≤ B * Z.b2 - Z.a2 * Ez ∧ (0 : F) ≤ (Z.a0 * Z.b2 - Z.a2 * Z.b0) * Z.b0) ∨
  ((0 : F) ≤ (Z.b2 * Z.a0 - Z.b0 * Z.a2) * Z.a2 ∧ (0 : F) ≤ B * Z.a0 - Z.b0 * Ey) ∨
  ((0 : F) ≤ B * Z.a2 - Z.b2 * Ey ∧ (0 : F) ≤ (Z.b0 * Z.a2 - Z.b2 * Z.a0) * Z.a0)

/-- The canonical 6-element rational Reichert-gap biquadratic `Z6(s) = (11s^2 + 12s + 9)/(6s^2 + 9s + 9)`. -/
def m168_Z6 {F : Type u} [OrderedField F] : m168_Biquad F :=
  ⟨m168_natF 11, m168_natF 12, m168_natF 9, m168_natF 6, m168_natF 9, m168_natF 9⟩

/-- The canonical non-regular rational biquadratic `Z*(s) = (4s^2 + s + 3)/(s^2 + 2s + 2)`
    whose Bott-Duffin series and shunt real-part minima are both quadratic irrationals over `Q`. -/
def m168_Zstar {F : Type u} [OrderedField F] : m168_Biquad F :=
  ⟨m168_natF 4, m168_natF 1, m168_natF 3, m168_natF 1, m168_natF 2, m168_natF 2⟩

/-- Bezoutian-Sylvester resultant `Res_s(p, q) = (a2*b0 - a0*b2)^2 - (a2*b1 - a1*b2)*(a1*b0 - a0*b1)`. -/
def m168_bezoutResultant {F : Type u} [OrderedField F] (Z : m168_Biquad F) : F :=
  sq (Z.a2 * Z.b0 - Z.a0 * Z.b2) - (Z.a2 * Z.b1 - Z.a1 * Z.b2) * (Z.a1 * Z.b0 - Z.a0 * Z.b1)

/-- Canceled Richards transformation biquadratic `F_mu(s) = (mu*Z(s) - s*Z(mu))/(mu*Z(mu) - s*Z(s))`. -/
def m168_richardsBiquad {F : Type u} [OrderedField F] (Z : m168_Biquad F) (mu : F) : m168_Biquad F :=
  let pm := m168_biquadNum Z mu
  let qm := m168_biquadDen Z mu
  { a2 := Z.b2 * pm
    a1 := (Z.a1 * Z.b2 * sq mu + ((Z.a0 * Z.b2 + Z.a1 * Z.b1) - Z.a2 * Z.b0) * mu) + Z.a0 * Z.b1
    a0 := Z.a0 * qm
    b2 := Z.a2 * qm
    b1 := (Z.a2 * Z.b1 * sq mu + ((Z.a1 * Z.b1 + Z.a2 * Z.b0) - Z.a0 * Z.b2) * mu) + Z.a1 * Z.b0
    b0 := Z.b0 * pm }

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC, REFLECTIVE POLYNOMIAL & NAT DESCENT HELPERS
-- ============================================================================

private theorem m168_and_true {b1 b2 : Bool} (h : (b1 && b2) = true) : b1 = true ∧ b2 = true := by
  cases b1 with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private theorem m168_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m168_natF (a + b) : F) = m168_natF a + m168_natF b
  | 0 => by
      have h0 : (m168_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m168_natF (a + Nat.succ b) : F) = m168_natF (a + b) + 1 := rfl
      have hsb : (m168_natF (Nat.succ b) : F) = m168_natF b + 1 := rfl
      rw [hs, hsb, m168_natF_add a b, add_assoc]

private theorem m168_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m168_natF (a * b) : F) = m168_natF a * m168_natF b
  | 0 => by
      have h0 : (m168_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m168_natF (a * Nat.succ b) : F) = m168_natF (a * b + a) := rfl
      have hsb : (m168_natF (Nat.succ b) : F) = m168_natF b + 1 := rfl
      rw [hm, m168_natF_add (a * b) a, m168_natF_mul a b, hsb, mul_add, mul_one]

private theorem m168_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m168_natF (Nat.succ k)
  | 0 => by
      have h1 : (m168_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m168_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m168_natF_sub_of_add {F : Type u} [OrderedField F]
    {a b c : Nat} (h : b + c = a) :
    (m168_natF a : F) - m168_natF b = m168_natF c := by
  rw [← h, m168_natF_add b c, add_comm (m168_natF b) (m168_natF c), add_sub_cancel]

private theorem m168_natF_lt_of_add_succ {F : Type u} [OrderedField F]
    {a d b : Nat} (h : a + Nat.succ d = b) :
    (m168_natF a : F) < m168_natF b := by
  apply lt_of_sub_pos
  rw [m168_natF_sub_of_add h]
  exact m168_natF_succ_pos d

private theorem m168_natF_eq_iff {F : Type u} [OrderedField F] :
    ∀ {a b : Nat}, (m168_natF a : F) = m168_natF b → a = b
  | 0, 0, _ => rfl
  | 0, Nat.succ k, h => False.elim (ne_of_gt (m168_natF_succ_pos k) h.symm)
  | Nat.succ k, 0, h => False.elim (ne_of_gt (m168_natF_succ_pos k) h)
  | Nat.succ a, Nat.succ b, h => by
      have ha : (m168_natF (Nat.succ a) : F) = m168_natF a + 1 := rfl
      have hb : (m168_natF (Nat.succ b) : F) = m168_natF b + 1 := rfl
      rw [ha, hb] at h
      exact congrArg Nat.succ (m168_natF_eq_iff (add_right_cancel h))

private theorem m168_sEval_pos {F : Type u} [OrderedField F] (n : Nat) :
    (m168_sEval ⟨n, 0⟩ : F) = m168_natF n := by
  unfold m168_sEval
  have h0 : (m168_natF 0 : F) = 0 := rfl
  rw [h0, sub_zero]

private theorem m168_sEval_neg {F : Type u} [OrderedField F] (n : Nat) :
    (m168_sEval ⟨0, n⟩ : F) = -(m168_natF n) := by
  unfold m168_sEval
  have h0 : (m168_natF 0 : F) = 0 := rfl
  rw [h0, sub_eq_add_neg, zero_add]

private theorem m168_sEval_eq {F : Type u} [OrderedField F] {a b : m168_SInt}
    (h : a.pos + b.neg = b.pos + a.neg) :
    (m168_sEval a : F) = m168_sEval b := by
  unfold m168_sEval
  have hF : (m168_natF a.pos : F) + m168_natF b.neg = m168_natF b.pos + m168_natF a.neg := by
    rw [← m168_natF_add a.pos b.neg, ← m168_natF_add b.pos a.neg, h]
  apply add_right_cancel (c := m168_natF a.neg + m168_natF b.neg)
  calc (m168_natF a.pos - m168_natF a.neg) + (m168_natF a.neg + m168_natF b.neg)
    _ = ((m168_natF a.pos - m168_natF a.neg) + m168_natF a.neg) + m168_natF b.neg :=
        (add_assoc _ _ _).symm
    _ = m168_natF a.pos + m168_natF b.neg := by rw [sub_add_cancel]
    _ = m168_natF b.pos + m168_natF a.neg := hF
    _ = ((m168_natF b.pos - m168_natF b.neg) + m168_natF b.neg) + m168_natF a.neg := by
        rw [sub_add_cancel]
    _ = (m168_natF b.pos - m168_natF b.neg) + (m168_natF a.neg + m168_natF b.neg) := by
        rw [add_assoc, add_comm (m168_natF b.neg) (m168_natF a.neg)]

private theorem m168_sEval_add {F : Type u} [OrderedField F] (a b : m168_SInt) :
    (m168_sEval (m168_sAdd a b) : F) = m168_sEval a + m168_sEval b := by
  unfold m168_sEval m168_sAdd
  show m168_natF (a.pos + b.pos) - m168_natF (a.neg + b.neg) =
       (m168_natF a.pos - m168_natF a.neg) + (m168_natF b.pos - m168_natF b.neg)
  rw [m168_natF_add a.pos b.pos, m168_natF_add a.neg b.neg, sub_add_sub_comm]

private theorem m168_sEval_mul {F : Type u} [OrderedField F] (a b : m168_SInt) :
    (m168_sEval (m168_sMul a b) : F) = m168_sEval a * m168_sEval b := by
  unfold m168_sEval m168_sMul
  show m168_natF (a.pos * b.pos + a.neg * b.neg) - m168_natF (a.pos * b.neg + a.neg * b.pos) =
       (m168_natF a.pos - m168_natF a.neg) * (m168_natF b.pos - m168_natF b.neg)
  rw [m168_natF_add, m168_natF_add, m168_natF_mul, m168_natF_mul, m168_natF_mul, m168_natF_mul]
  rw [sub_mul, mul_sub, mul_sub]
  rw [sub_eq_add_neg (_ - _) _, neg_sub]
  rw [sub_eq_add_neg (m168_natF a.pos * m168_natF b.pos) _,
      sub_eq_add_neg (m168_natF a.neg * m168_natF b.neg) _]
  rw [add_add_add_comm, ← neg_add, ← sub_eq_add_neg]

private theorem m168_uEval_add {F : Type u} [OrderedField F] (x : F) :
    ∀ (ps qs : List m168_SInt), m168_uEval (m168_uAdd ps qs) x = m168_uEval ps x + m168_uEval qs x
  | [], qs => by
      have h0 : m168_uAdd [] qs = qs := rfl
      have he0 : (m168_uEval [] x : F) = 0 := rfl
      rw [h0, he0, zero_add]
  | p :: ps, [] => by
      have h0 : m168_uAdd (p :: ps) [] = p :: ps := rfl
      have he0 : (m168_uEval [] x : F) = 0 := rfl
      rw [h0, he0, add_zero]
  | p :: ps, q :: qs => by
      show m168_sEval (m168_sAdd p q) + x * m168_uEval (m168_uAdd ps qs) x =
           (m168_sEval p + x * m168_uEval ps x) + (m168_sEval q + x * m168_uEval qs x)
      rw [m168_sEval_add, m168_uEval_add x ps qs, mul_add, add_add_add_comm]

private theorem m168_uEval_scale {F : Type u} [OrderedField F] (c : m168_SInt) (x : F) :
    ∀ (ps : List m168_SInt), m168_uEval (m168_uScale c ps) x = m168_sEval c * m168_uEval ps x
  | [] => by
      show (0 : F) = m168_sEval c * 0
      exact (mul_zero _).symm
  | p :: ps => by
      show m168_sEval (m168_sMul c p) + x * m168_uEval (m168_uScale c ps) x =
           m168_sEval c * (m168_sEval p + x * m168_uEval ps x)
      rw [m168_sEval_mul, m168_uEval_scale c x ps, mul_add, ← mul_assoc,
          mul_comm x (m168_sEval c), mul_assoc]

private theorem m168_uEval_mul {F : Type u} [OrderedField F] (x : F) :
    ∀ (ps qs : List m168_SInt), m168_uEval (m168_uMul ps qs) x = m168_uEval ps x * m168_uEval qs x
  | [], qs => by
      show (0 : F) = 0 * m168_uEval qs x
      exact (zero_mul _).symm
  | p :: ps, qs => by
      show m168_uEval (m168_uAdd (m168_uScale p qs) (⟨0, 0⟩ :: m168_uMul ps qs)) x =
           (m168_sEval p + x * m168_uEval ps x) * m168_uEval qs x
      rw [m168_uEval_add, m168_uEval_scale]
      have hz : (m168_sEval ⟨0, 0⟩ : F) = 0 := sub_self _
      show m168_sEval p * m168_uEval qs x + (m168_sEval ⟨0, 0⟩ + x * m168_uEval (m168_uMul ps qs) x) =
           (m168_sEval p + x * m168_uEval ps x) * m168_uEval qs x
      rw [hz, zero_add, m168_uEval_mul x ps qs, add_mul, mul_assoc]

private theorem m168_uEval_allZeroB {F : Type u} [OrderedField F] (x : F) :
    ∀ {ps : List m168_SInt}, m168_uAllZeroB ps = true → m168_uEval ps x = 0
  | [], _ => rfl
  | c :: cs, h => by
      have ⟨hc_b, hcs_b⟩ := m168_and_true h
      have hc : c.pos = c.neg := Nat.eq_of_beq_eq_true hc_b
      show (m168_natF c.pos - m168_natF c.neg) + x * m168_uEval cs x = 0
      rw [hc, sub_self, zero_add, m168_uEval_allZeroB x hcs_b, mul_zero]

private theorem m168_uEval_eqB {F : Type u} [OrderedField F] (x : F) :
    ∀ {ps qs : List m168_SInt}, m168_uEqB ps qs = true → m168_uEval ps x = m168_uEval qs x
  | [], qs, h => (m168_uEval_allZeroB x h).symm
  | p :: ps, [], h => by
      have ⟨hp_b, hps_b⟩ := m168_and_true h
      have hp : p.pos = p.neg := Nat.eq_of_beq_eq_true hp_b
      show (m168_natF p.pos - m168_natF p.neg) + x * m168_uEval ps x = 0
      rw [hp, sub_self, zero_add, m168_uEval_allZeroB x hps_b, mul_zero]
  | p :: ps, q :: qs, h => by
      have ⟨hpq_b, hrest_b⟩ := m168_and_true h
      have hpq : p.pos + q.neg = q.pos + p.neg := Nat.eq_of_beq_eq_true hpq_b
      show m168_sEval p + x * m168_uEval ps x = m168_sEval q + x * m168_uEval qs x
      rw [m168_sEval_eq hpq, m168_uEval_eqB x hrest_b]

private theorem m168_bEval_add {F : Type u} [OrderedField F] (x y : F) :
    ∀ (ps qs : List (List m168_SInt)),
      m168_bEval (m168_bAdd ps qs) x y = m168_bEval ps x y + m168_bEval qs x y
  | [], qs => by
      have h0 : m168_bAdd [] qs = qs := rfl
      have he0 : (m168_bEval [] x y : F) = 0 := rfl
      rw [h0, he0, zero_add]
  | p :: ps, [] => by
      have h0 : m168_bAdd (p :: ps) [] = p :: ps := rfl
      have he0 : (m168_bEval [] x y : F) = 0 := rfl
      rw [h0, he0, add_zero]
  | p :: ps, q :: qs => by
      show m168_uEval (m168_uAdd p q) y + x * m168_bEval (m168_bAdd ps qs) x y =
           (m168_uEval p y + x * m168_bEval ps x y) + (m168_uEval q y + x * m168_bEval qs x y)
      rw [m168_uEval_add, m168_bEval_add x y ps qs, mul_add, add_add_add_comm]

private theorem m168_bEval_scaleRow {F : Type u} [OrderedField F] (row : List m168_SInt) (x y : F) :
    ∀ (ps : List (List m168_SInt)),
      m168_bEval (m168_bScaleRow row ps) x y = m168_uEval row y * m168_bEval ps x y
  | [] => by
      show (0 : F) = m168_uEval row y * 0
      exact (mul_zero _).symm
  | p :: ps => by
      show m168_uEval (m168_uMul row p) y + x * m168_bEval (m168_bScaleRow row ps) x y =
           m168_uEval row y * (m168_uEval p y + x * m168_bEval ps x y)
      rw [m168_uEval_mul, m168_bEval_scaleRow row x y ps, mul_add, ← mul_assoc,
          mul_comm x (m168_uEval row y), mul_assoc]

private theorem m168_bEval_mul {F : Type u} [OrderedField F] (x y : F) :
    ∀ (ps qs : List (List m168_SInt)),
      m168_bEval (m168_bMul ps qs) x y = m168_bEval ps x y * m168_bEval qs x y
  | [], qs => by
      show (0 : F) = 0 * m168_bEval qs x y
      exact (zero_mul _).symm
  | row :: rows, qs => by
      show m168_bEval (m168_bAdd (m168_bScaleRow row qs) ([] :: m168_bMul rows qs)) x y =
           (m168_uEval row y + x * m168_bEval rows x y) * m168_bEval qs x y
      rw [m168_bEval_add, m168_bEval_scaleRow]
      have hz : (m168_uEval [] y : F) = 0 := rfl
      show m168_uEval row y * m168_bEval qs x y + (m168_uEval [] y + x * m168_bEval (m168_bMul rows qs) x y) =
           (m168_uEval row y + x * m168_bEval rows x y) * m168_bEval qs x y
      rw [hz, zero_add, m168_bEval_mul x y rows qs, add_mul, mul_assoc]

private theorem m168_bEval_allZeroB {F : Type u} [OrderedField F] (x y : F) :
    ∀ {ps : List (List m168_SInt)}, m168_bAllZeroB ps = true → m168_bEval ps x y = 0
  | [], _ => rfl
  | row :: rows, h => by
      have ⟨hr, hrs⟩ := m168_and_true h
      show m168_uEval row y + x * m168_bEval rows x y = 0
      rw [m168_uEval_allZeroB y hr, zero_add, m168_bEval_allZeroB x y hrs, mul_zero]

private theorem m168_bEval_eqB {F : Type u} [OrderedField F] (x y : F) :
    ∀ {ps qs : List (List m168_SInt)}, m168_bEqB ps qs = true → m168_bEval ps x y = m168_bEval qs x y
  | [], qs, h => (m168_bEval_allZeroB x y h).symm
  | p :: ps, [], h => by
      have ⟨hp, hps⟩ := m168_and_true h
      show m168_uEval p y + x * m168_bEval ps x y = 0
      rw [m168_uEval_allZeroB y hp, zero_add, m168_bEval_allZeroB x y hps, mul_zero]
  | p :: ps, q :: qs, h => by
      have ⟨hpq, hrest⟩ := m168_and_true h
      show m168_uEval p y + x * m168_bEval ps x y = m168_uEval q y + x * m168_bEval qs x y
      rw [m168_uEval_eqB y hpq, m168_bEval_eqB x y hrest]

-- Useful bridges from `m168_uEval` (degree <= 2, 3) to standard `biquadNum`/`biquadDen` expressions:
private theorem m168_uEval_quad {F : Type u} [OrderedField F] (c0 c1 c2 : m168_SInt) (s : F) :
    m168_uEval [c0, c1, c2] s = (m168_sEval c2 * sq s + m168_sEval c1 * s) + m168_sEval c0 := by
  show m168_sEval c0 + s * (m168_sEval c1 + s * (m168_sEval c2 + s * 0)) =
       (m168_sEval c2 * (s * s) + m168_sEval c1 * s) + m168_sEval c0
  rw [mul_zero, add_zero, mul_add, ← mul_assoc s s (m168_sEval c2),
      mul_comm (s * s) (m168_sEval c2), mul_comm s (m168_sEval c1),
      add_comm (m168_sEval c1 * s) (m168_sEval c2 * (s * s)),
      add_comm (m168_sEval c0) _]

private theorem m168_div_lt_div_of_cross {F : Type u} [OrderedField F]
    {a b c d : F} (hb : (0 : F) < b) (hd : (0 : F) < d) (h : a * d < c * b) :
    a / b < c / d := by
  have hbd : (0 : F) < b * d := OrderedField.mul_pos hb hd
  have hinv : (0 : F) < inv (b * d) := inv_pos hbd
  have hm := mul_lt_mul_of_pos_right h hinv
  have hL : (a * d) * inv (b * d) = a / b := by
    apply (eq_div_iff_mul_eq (ne_of_gt hb)).mpr
    calc b * ((a * d) * inv (b * d))
      _ = (a * (b * d)) * inv (b * d) := by
          rw [← mul_assoc b (a * d) _, ← mul_assoc b a d, mul_comm b a, mul_assoc a b d]
      _ = a * ((b * d) * inv (b * d)) := mul_assoc a (b * d) _
      _ = a := by rw [mul_inv_cancel (ne_of_gt hbd), mul_one]
  have hR : (c * b) * inv (b * d) = c / d := by
    apply (eq_div_iff_mul_eq (ne_of_gt hd)).mpr
    calc d * ((c * b) * inv (b * d))
      _ = (c * (b * d)) * inv (b * d) := by
          rw [← mul_assoc d (c * b) _, mul_comm d (c * b), mul_assoc c b d]
      _ = c * ((b * d) * inv (b * d)) := mul_assoc c (b * d) _
      _ = c := by rw [mul_inv_cancel (ne_of_gt hbd), mul_one]
  rw [hL, hR] at hm
  exact hm

private theorem m168_div_le_div_of_cross {F : Type u} [OrderedField F]
    {a b c d : F} (hb : (0 : F) < b) (hd : (0 : F) < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  cases (le_iff_lt_or_eq (a * d) (c * b)).mp h with
  | inl hlt => exact le_of_lt (m168_div_lt_div_of_cross hb hd hlt)
  | inr heq =>
      have h_eq : a / b = c / d := by
        apply Eq.symm
        apply (eq_div_iff_mul_eq (ne_of_gt hb)).mpr
        apply eq_of_mul_right_cancel (ne_of_gt hd)
        calc (b * (c / d)) * d
          _ = b * ((c / d) * d) := mul_assoc b (c / d) d
          _ = b * c := by rw [div_mul_cancel c (ne_of_gt hd)]
          _ = a * d := by rw [mul_comm b c, heq]
      rw [h_eq]
      exact le_refl _

private theorem m168_eq_zero_or_eq_zero_of_mul_eq_zero {F : Type u} [OrderedField F]
    {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases OrderedField.lt_trichotomy a 0 with
  | inl hlt =>
      have ha : a ≠ 0 := fun hz => OrderedField.lt_irrefl 0 (hz ▸ hlt)
      refine Or.inr ?_
      calc b
        _ = (inv a * a) * b := by rw [inv_mul_cancel ha, one_mul]
        _ = inv a * (a * b) := mul_assoc (inv a) a b
        _ = 0 := by rw [h, mul_zero]
  | inr hrest =>
      cases hrest with
      | inl hz => exact Or.inl hz
      | inr hgt =>
          have ha : a ≠ 0 := ne_of_gt hgt
          refine Or.inr ?_
          calc b
            _ = (inv a * a) * b := by rw [inv_mul_cancel ha, one_mul]
            _ = inv a * (a * b) := mul_assoc (inv a) a b
            _ = 0 := by rw [h, mul_zero]

-- Phasor commutative ring helpers for Theorem 2:
private theorem m168_phasor_ext {F : Type u} {a b : m168_Phasor F}
    (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a
  cases b
  cases hre
  cases him
  rfl

private theorem m168_pMul_comm {F : Type u} [OrderedField F] (a b : m168_Phasor F) :
    m168_pMul a b = m168_pMul b a := by
  apply m168_phasor_ext
  · show a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
    rw [mul_comm a.re b.re, mul_comm a.im b.im]
  · show a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
    rw [mul_comm a.re b.im, mul_comm a.im b.re, add_comm]

private theorem m168_pMul_add {F : Type u} [OrderedField F] (a b c : m168_Phasor F) :
    m168_pMul a (m168_pAdd b c) = m168_pAdd (m168_pMul a b) (m168_pMul a c) := by
  apply m168_phasor_ext
  · show a.re * (b.re + c.re) - a.im * (b.im + c.im) =
         (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [mul_add, mul_add, sub_add_sub_comm]
  · show a.re * (b.im + c.im) + a.im * (b.re + c.re) =
         (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [mul_add, mul_add, add_add_add_comm]

private theorem m168_pAdd_mul {F : Type u} [OrderedField F] (a b c : m168_Phasor F) :
    m168_pMul (m168_pAdd a b) c = m168_pAdd (m168_pMul a c) (m168_pMul b c) := by
  rw [m168_pMul_comm, m168_pMul_add, m168_pMul_comm c a, m168_pMul_comm c b]

private theorem m168_pMul_sub {F : Type u} [OrderedField F] (a b c : m168_Phasor F) :
    m168_pMul a (m168_pSub b c) = m168_pSub (m168_pMul a b) (m168_pMul a c) := by
  apply m168_phasor_ext
  · show a.re * (b.re - c.re) - a.im * (b.im - c.im) =
         (a.re * b.re - a.im * b.im) - (a.re * c.re - a.im * c.im)
    rw [mul_sub, mul_sub, sub_eq_add_neg (a.re * b.re - a.im * b.im) _, neg_sub,
        sub_eq_add_neg (a.re * b.re - a.re * c.re) _, neg_sub,
        sub_eq_add_neg (a.re * b.re) (a.im * b.im), sub_eq_add_neg (a.im * c.im) (a.re * c.re),
        sub_eq_add_neg (a.re * b.re) (a.re * c.re), sub_eq_add_neg (a.im * c.im) (a.im * b.im),
        add_add_add_comm, add_comm (-(a.re * c.re)) (-(a.im * b.im)), add_add_add_comm]
  · show a.re * (b.im - c.im) + a.im * (b.re - c.re) =
         (a.re * b.im + a.im * b.re) - (a.re * c.im + a.im * c.re)
    rw [mul_sub, mul_sub, sub_add_sub_comm]

-- ============================================================================
-- THEOREM 1: RAW NODE-KCL LAPLACE REALIZATION OF 6-ELEMENT RATIONAL BRIDGE Z6
-- ============================================================================
/-- **Theorem 1 (`m168_six_element_rational_bridge_laplace_kcl`)**:
    From raw 5-node branch Ohm/reactance equations (`R4 = 1/3` on `(1,2)`, `R1 = 1` on `(2,3)`,
    `L = 1` on `(3,0)`, `R2 = 1` on `(2,4)`, `R3 = 1` on `(4,0)`, diagonal capacitor `C = 1` on `(3,4)`)
    and local nodal KCL at internal nodes `2, 3, 4` (`Iin = iR1 + iR2`, `iR1 = iL + iC`, `iR2 + iC = iR3`),
    the driving-point voltage and current satisfy
    `(6*s^2 + 9*s + 9) * V1 = (11*s^2 + 12*s + 9) * Iin` and `V1 / Iin = Z6(s)` for all `s > 0`. -/
theorem m168_six_element_rational_bridge_laplace_kcl {F : Type u} [OrderedField F]
    (s V1 V2 V3 V4 Iin iR1 iR2 iR3 iL iC : F)
    (hs : (0 : F) < s)
    (h_R4 : m168_natF 3 * (V1 - V2) = Iin)
    (h_R1 : V2 - V3 = iR1)
    (h_L  : V3 = s * iL)
    (h_R2 : V2 - V4 = iR2)
    (h_R3 : V4 = iR3)
    (h_C  : iC = s * (V3 - V4))
    (h_kcl2 : Iin = iR1 + iR2)
    (h_kcl3 : iR1 = iL + iC)
    (h_kcl4 : iR2 + iC = iR3) :
    m168_biquadDen m168_Z6 s * V1 = m168_biquadNum m168_Z6 s * Iin ∧
    (Iin ≠ 0 → V1 / Iin = m168_biquadEval m168_Z6 s) := by
  have hs2Pos : (0 : F) < s + m168_natF 2 := add_pos hs (m168_natF_succ_pos 1)
  have hs2Ne  : s + m168_natF 2 ≠ 0 := ne_of_gt hs2Pos

  -- Node 4: (V2 - V4) + s*(V3 - V4) = V4  ==>  V2 + s*V3 = (s + 2)*V4
  have hNode4 : V2 + s * V3 = (s + m168_natF 2) * V4 := by
    have h4raw : (V2 - V4) + s * (V3 - V4) = V4 := by
      rw [h_R2, ← h_C, h_R3]
      exact h_kcl4
    have h4id : ((V2 - V4) + s * (V3 - V4)) + (s + m168_natF 1) * V4 = V2 + s * V3 := by
      have h1 : (m168_natF 1 : F) = 1 := zero_add 1
      rw [h1, mul_sub, add_mul, one_mul]
      calc ((V2 - V4) + (s * V3 - s * V4)) + (s * V4 + V4)
        _ = ((V2 + s * V3) - (V4 + s * V4)) + (s * V4 + V4) := by rw [sub_add_sub_comm]
        _ = (V2 + s * V3) := by rw [add_comm V4 (s * V4), sub_add_cancel]
    have h4rhs : V4 + (s + m168_natF 1) * V4 = (s + m168_natF 2) * V4 := by
      have h2 : (m168_natF 2 : F) = m168_natF 1 + 1 := rfl
      rw [h2, ← add_assoc s (m168_natF 1) 1, add_mul (s + m168_natF 1) 1 V4, one_mul, add_comm V4 _]
    rw [← h4id, h4raw, h4rhs]

  -- Node 3 (multiplied by s): s*(V2 - V3) = V3 + s*(s*(V3 - V4))  ==>  s*V2 + sq s * V4 = (sq s + s + 1)*V3
  have hNode3 : s * V2 + sq s * V4 = ((sq s + s) + m168_natF 1) * V3 := by
    have h3s : s * iR1 = V3 + s * iC := by
      rw [h_kcl3, mul_add, ← h_L]
    rw [← h_R1, h_C] at h3s
    have h1 : (m168_natF 1 : F) = 1 := zero_add 1
    unfold sq
    calc s * V2 + (s * s) * V4
      _ = (s * (V2 - V3) + s * V3) + (s * s) * V4 := by rw [mul_sub, sub_add_cancel]
      _ = ((V3 + s * (s * (V3 - V4))) + s * V3) + (s * s) * V4 := by rw [h3s]
      _ = ((s * s) * V3 + s * V3) + V3 := by
          rw [← mul_assoc s s (V3 - V4), mul_sub, add_comm V3 _,
              add_assoc ((s * s) * V3 - (s * s) * V4) V3 (s * V3),
              add_comm V3 (s * V3),
              add_assoc ((s * s) * V3 - (s * s) * V4) (s * V3 + V3) ((s * s) * V4),
              add_comm (s * V3 + V3) ((s * s) * V4),
              ← add_assoc ((s * s) * V3 - (s * s) * V4) ((s * s) * V4) (s * V3 + V3),
              sub_add_cancel, add_assoc]
      _ = (((s * s) + s) + m168_natF 1) * V3 := by
          rw [h1, add_mul, add_mul, one_mul]

  -- Multiply hNode3 by (s + 2) and substitute (s + 2)*V4 = V2 + s*V3:
  have hV3_rel : m168_uEval [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩] s * V2 =
                 m168_uEval [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] s * V3 := by
    have hmul := congrArg (fun z => (s + m168_natF 2) * z) hNode3
    dsimp only at hmul
    have hL : (s + m168_natF 2) * (s * V2 + sq s * V4) =
              m168_uEval [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩] s * V2 + m168_uEval [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] s * V3 := by
      rw [mul_add, ← mul_assoc (s + m168_natF 2) (sq s) V4,
          mul_comm (s + m168_natF 2) (sq s), mul_assoc (sq s) (s + m168_natF 2) V4,
          ← hNode4, mul_add, ← mul_assoc (s + m168_natF 2) s V2,
          add_comm ((s + m168_natF 2) * s * V2) (sq s * V2 + sq s * (s * V3)),
          add_assoc (sq s * V2) (sq s * (s * V3)) ((s + m168_natF 2) * s * V2),
          add_comm (sq s * (s * V3)) ((s + m168_natF 2) * s * V2),
          ← add_assoc (sq s * V2) ((s + m168_natF 2) * s * V2) (sq s * (s * V3)),
          ← add_mul]
      have hp1 : sq s + (s + m168_natF 2) * s = m168_uEval [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩] s := by
        have hp_lhs : sq s + (s + m168_natF 2) * s =
            m168_uEval (m168_uAdd [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] (m168_uMul [⟨2, 0⟩, ⟨1, 0⟩] [⟨0, 0⟩, ⟨1, 0⟩])) s := by
          rw [m168_uEval_add, m168_uEval_mul, m168_uEval_quad]
          show s * s + (s + m168_natF 2) * s =
               ((m168_sEval ⟨1, 0⟩ * sq s + m168_sEval ⟨0, 0⟩ * s) + m168_sEval ⟨0, 0⟩) +
               (m168_sEval ⟨2, 0⟩ + s * (m168_sEval ⟨1, 0⟩ + s * 0)) *
               (m168_sEval ⟨0, 0⟩ + s * (m168_sEval ⟨1, 0⟩ + s * 0))
          rw [m168_sEval_pos 1, m168_sEval_pos 0, m168_sEval_pos 2]
          have hz : (m168_natF 0 : F) = 0 := rfl
          have ho : (m168_natF 1 : F) = 1 := zero_add 1
          rw [hz, ho, one_mul, zero_mul, add_zero, add_zero, mul_zero, add_zero, mul_one, zero_add, add_comm (m168_natF 2) s]
          rfl
        rw [hp_lhs]
        exact m168_uEval_eqB s rfl
      have hp2 : sq s * (s * V3) = m168_uEval [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] s * V3 := by
        unfold sq
        show (s * s) * (s * V3) =
             (m168_sEval ⟨0, 0⟩ + s * (m168_sEval ⟨0, 0⟩ + s * (m168_sEval ⟨0, 0⟩ + s * (m168_sEval ⟨1, 0⟩ + s * 0)))) * V3
        rw [m168_sEval_pos 0, m168_sEval_pos 1]
        have hz : (m168_natF 0 : F) = 0 := rfl
        have ho : (m168_natF 1 : F) = 1 := zero_add 1
        rw [hz, ho, mul_zero, add_zero, mul_one, zero_add, zero_add, zero_add, ← mul_assoc (s * s) s V3, mul_assoc s s s]
      rw [hp1, hp2]
    have hR : (s + m168_natF 2) * (((sq s + s) + m168_natF 1) * V3) =
              (m168_uEval [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] s + m168_uEval [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] s) * V3 := by
      rw [← mul_assoc]
      apply congrArg (fun w => w * V3)
      have hr1 : (s + m168_natF 2) * ((sq s + s) + m168_natF 1) =
                 m168_uEval (m168_uMul [⟨2, 0⟩, ⟨1, 0⟩] [⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩]) s := by
        rw [m168_uEval_mul, m168_uEval_quad]
        show (s + m168_natF 2) * ((sq s + s) + m168_natF 1) =
             (m168_sEval ⟨2, 0⟩ + s * (m168_sEval ⟨1, 0⟩ + s * 0)) *
             ((m168_sEval ⟨1, 0⟩ * sq s + m168_sEval ⟨1, 0⟩ * s) + m168_sEval ⟨1, 0⟩)
        rw [m168_sEval_pos 2, m168_sEval_pos 1]
        have ho : (m168_natF 1 : F) = 1 := zero_add 1
        rw [ho, mul_zero, add_zero, mul_one, one_mul, one_mul, add_comm (m168_natF 2) s]
      rw [hr1, ← m168_uEval_add]
      exact m168_uEval_eqB s rfl
    rw [hL, hR, add_mul] at hmul
    exact add_right_cancel hmul

  -- Deduce V4 relation: m168_uEval [2,3,3] s * V4 = m168_uEval [1,1,2] s * V2
  have hV4_rel : m168_uEval [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] s * V4 =
                 m168_uEval [⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩] s * V2 := by
    apply eq_of_mul_right_cancel hs2Ne
    have hL4 : (m168_uEval [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] s * V4) * (s + m168_natF 2) =
               (m168_uEval [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] s +
                m168_uEval (m168_uMul [⟨0, 0⟩, ⟨1, 0⟩] [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩]) s) * V2 := by
      calc (m168_uEval [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] s * V4) * (s + m168_natF 2)
        _ = m168_uEval [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] s * ((s + m168_natF 2) * V4) := by
            rw [mul_assoc, mul_comm V4 (s + m168_natF 2)]
        _ = m168_uEval [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] s * V2 +
            s * (m168_uEval [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] s * V3) := by
            rw [← hNode4, mul_add, ← mul_assoc, mul_comm (m168_uEval _ s) s, mul_assoc]
        _ = (m168_uEval [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] s +
             s * m168_uEval [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩] s) * V2 := by
            rw [← hV3_rel, ← mul_assoc, ← add_mul]
        _ = _ := by
            apply congrArg (fun w => (m168_uEval [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] s + w) * V2)
            rw [m168_uEval_mul]
            have hs_id : m168_uEval [⟨0, 0⟩, ⟨1, 0⟩] s = s := by
              show m168_sEval ⟨0, 0⟩ + s * (m168_sEval ⟨1, 0⟩ + s * 0) = s
              rw [m168_sEval_pos 0, m168_sEval_pos 1]
              have hz : (m168_natF 0 : F) = 0 := rfl
              have ho : (m168_natF 1 : F) = 1 := zero_add 1
              rw [hz, ho, mul_zero, add_zero, mul_one, zero_add]
            rw [hs_id]
    have hR4 : (m168_uEval [⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩] s * V2) * (s + m168_natF 2) =
               m168_uEval (m168_uMul [⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩] [⟨2, 0⟩, ⟨1, 0⟩]) s * V2 := by
      rw [mul_comm _ (s + m168_natF 2), ← mul_assoc, mul_comm (s + m168_natF 2) _]
      apply congrArg (fun w => w * V2)
      rw [m168_uEval_mul]
      apply congrArg (fun w => m168_uEval [⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩] s * w)
      show s + m168_natF 2 = m168_sEval ⟨2, 0⟩ + s * (m168_sEval ⟨1, 0⟩ + s * 0)
      rw [m168_sEval_pos 2, m168_sEval_pos 1]
      have ho : (m168_natF 1 : F) = 1 := zero_add 1
      rw [ho, mul_zero, add_zero, mul_one, add_comm]
    rw [hL4, hR4, ← m168_uEval_add]
    exact congrArg (fun w => w * V2) (m168_uEval_eqB s rfl)

  -- Node 2: Iin = (V2 - V3) + (V2 - V4)  ==>  m168_uEval [2,3,3] s * Iin = m168_uEval [3,3,2] s * V2
  have hBridge : m168_uEval [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] s * Iin =
                 m168_uEval [⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩] s * V2 := by
    have hk2 : Iin = (V2 - V3) + (V2 - V4) := by rw [h_kcl2, ← h_R1, ← h_R2]
    rw [hk2, mul_add, mul_sub, mul_sub, ← hV3_rel, hV4_rel, ← sub_mul, ← sub_mul, ← add_mul]
    apply congrArg (fun w => w * V2)
    have hsub_u : (m168_uEval [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] s - m168_uEval [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩] s) +
                  (m168_uEval [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] s - m168_uEval [⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩] s) =
                  m168_uEval (m168_uAdd
                    (m168_uAdd [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] (m168_uScale ⟨0, 1⟩ [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩]))
                    (m168_uAdd [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] (m168_uScale ⟨0, 1⟩ [⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩]))) s := by
      rw [m168_uEval_add, m168_uEval_add, m168_uEval_add, m168_uEval_scale, m168_uEval_scale]
      rw [m168_sEval_neg 1]
      have ho : (m168_natF 1 : F) = 1 := zero_add 1
      rw [ho, neg_mul, one_mul, neg_mul, one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]
    rw [hsub_u]
    exact m168_uEval_eqB s rfl

  -- Series resistor R4 = 1/3: 3*V1 = 3*V2 + Iin
  have h3V1 : m168_natF 3 * V1 = m168_natF 3 * V2 + Iin := by
    rw [← h_R4, mul_sub, add_comm (m168_natF 3 * V2), sub_add_cancel]

  have hMain : m168_biquadDen m168_Z6 s * V1 = m168_biquadNum m168_Z6 s * Iin := by
    have hDen : m168_biquadDen m168_Z6 s =
                m168_uEval [⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩] s * m168_natF 3 := by
      unfold m168_biquadDen m168_Z6
      have hR : m168_uEval [⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩] s * m168_natF 3 =
                m168_uEval (m168_uMul [⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩] [⟨3, 0⟩]) s := by
        rw [m168_uEval_mul]
        apply congrArg (fun w => m168_uEval [⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩] s * w)
        show m168_natF 3 = m168_sEval ⟨3, 0⟩ + s * 0
        rw [m168_sEval_pos 3, mul_zero, add_zero]
      have hL : (m168_natF 6 * sq s + m168_natF 9 * s) + m168_natF 9 =
                m168_uEval [⟨9, 0⟩, ⟨9, 0⟩, ⟨6, 0⟩] s := by
        rw [m168_uEval_quad, m168_sEval_pos 6, m168_sEval_pos 9]
      rw [hL, hR]
      exact m168_uEval_eqB s rfl
    have hNum : m168_biquadNum m168_Z6 s =
                m168_natF 3 * m168_uEval [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] s +
                m168_uEval [⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩] s := by
      unfold m168_biquadNum m168_Z6
      have hL : (m168_natF 11 * sq s + m168_natF 12 * s) + m168_natF 9 =
                m168_uEval [⟨9, 0⟩, ⟨12, 0⟩, ⟨11, 0⟩] s := by
        rw [m168_uEval_quad, m168_sEval_pos 11, m168_sEval_pos 12, m168_sEval_pos 9]
      have hR : m168_natF 3 * m168_uEval [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] s +
                m168_uEval [⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩] s =
                m168_uEval (m168_uAdd (m168_uScale ⟨3, 0⟩ [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩])
                                      [⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩]) s := by
        rw [m168_uEval_add, m168_uEval_scale, m168_sEval_pos 3]
      rw [hL, hR]
      exact m168_uEval_eqB s rfl
    calc m168_biquadDen m168_Z6 s * V1
      _ = m168_uEval [⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩] s * (m168_natF 3 * V1) := by
          rw [hDen, mul_assoc]
      _ = m168_uEval [⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩] s * (m168_natF 3 * V2 + Iin) := by rw [h3V1]
      _ = m168_natF 3 * (m168_uEval [⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩] s * V2) +
          m168_uEval [⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩] s * Iin := by
          rw [mul_add, ← mul_assoc, mul_comm (m168_uEval _ s) (m168_natF 3), mul_assoc]
      _ = m168_natF 3 * (m168_uEval [⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩] s * Iin) +
          m168_uEval [⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩] s * Iin := by rw [← hBridge]
      _ = m168_biquadNum m168_Z6 s * Iin := by
          rw [← mul_assoc, ← add_mul, ← hNum]

  refine ⟨hMain, fun hI => ?_⟩
  have hDenPos : (0 : F) < m168_biquadDen m168_Z6 s := by
    unfold m168_biquadDen m168_Z6
    exact add_pos (add_pos (OrderedField.mul_pos (m168_natF_succ_pos 5) (sq_pos_of_ne_zero (ne_of_gt hs)))
                           (OrderedField.mul_pos (m168_natF_succ_pos 8) hs))
                  (m168_natF_succ_pos 8)
  apply Eq.symm
  apply (eq_div_iff_mul_eq hI).mpr
  apply eq_of_mul_right_cancel (ne_of_gt hDenPos)
  unfold m168_biquadEval
  calc (Iin * (m168_biquadNum m168_Z6 s / m168_biquadDen m168_Z6 s)) * m168_biquadDen m168_Z6 s
    _ = Iin * ((m168_biquadNum m168_Z6 s / m168_biquadDen m168_Z6 s) * m168_biquadDen m168_Z6 s) :=
        mul_assoc _ _ _
    _ = m168_biquadNum m168_Z6 s * Iin := by
        rw [div_mul_cancel _ (ne_of_gt hDenPos), mul_comm]
    _ = V1 * m168_biquadDen m168_Z6 s := by rw [← hMain, mul_comm]

/-- Exact 5-element diagonal-inductor `K4` Wheatstone bridge biquadratic (`g1` on `(1,3)`, `C` on `(3,0)`,
    `g2` on `(1,4)`, `g3` on `(4,0)`, inductor `L` with inverse-inductance `lv = 1/L` on diagonal `(3,4)`). -/
def m168_diagLBridgeBiquad {F : Type u} [OrderedField F] (g1 g2 g3 lv cv : F) : m168_Biquad F :=
  { a2 := cv * (g2 + g3)
    a1 := cv * lv + g1 * (g2 + g3)
    a0 := lv * ((g1 + g2) + g3)
    b2 := cv * ((g1 * g2 + g1 * g3) + g2 * g3)
    b1 := (cv * lv) * (g1 + g2) + (g1 * g2) * g3
    b0 := (lv * g3) * (g1 + g2) }

/-- Exact 5-element diagonal-capacitor `K4` Wheatstone bridge biquadratic (`g1` on `(1,3)`, `L` on `(3,0)`,
    `g2` on `(1,4)`, `g3` on `(4,0)`, capacitor `cv` on diagonal `(3,4)`). -/
def m168_diagCBridgeBiquad {F : Type u} [OrderedField F] (g1 g2 g3 lv cv : F) : m168_Biquad F :=
  { a2 := cv * ((g1 + g2) + g3)
    a1 := cv * lv + g1 * (g2 + g3)
    a0 := lv * (g2 + g3)
    b2 := (cv * g3) * (g1 + g2)
    b1 := (cv * lv) * (g1 + g2) + (g1 * g2) * g3
    b0 := lv * ((g1 * g2 + g1 * g3) + g2 * g3) }

private theorem m168_pAdd_comm {F : Type u} [OrderedField F] (a b : m168_Phasor F) :
    m168_pAdd a b = m168_pAdd b a :=
  m168_phasor_ext (add_comm a.re b.re) (add_comm a.im b.im)

private theorem m168_pAdd_assoc {F : Type u} [OrderedField F] (a b c : m168_Phasor F) :
    m168_pAdd (m168_pAdd a b) c = m168_pAdd a (m168_pAdd b c) :=
  m168_phasor_ext (add_assoc a.re b.re c.re) (add_assoc a.im b.im c.im)

private theorem m168_pSub_add_cancel {F : Type u} [OrderedField F] (a b : m168_Phasor F) :
    m168_pAdd (m168_pSub a b) b = a :=
  m168_phasor_ext (sub_add_cancel a.re b.re) (sub_add_cancel a.im b.im)

private theorem m168_pAdd_right_cancel {F : Type u} [OrderedField F]
    {a b c : m168_Phasor F} (h : m168_pAdd a c = m168_pAdd b c) : a = b :=
  m168_phasor_ext
    (add_right_cancel (congrArg m168_Phasor.re h))
    (add_right_cancel (congrArg m168_Phasor.im h))

private theorem m168_pMul_assoc {F : Type u} [OrderedField F] (a b c : m168_Phasor F) :
    m168_pMul (m168_pMul a b) c = m168_pMul a (m168_pMul b c) := by
  apply m168_phasor_ext
  · show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
         a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    rw [sub_mul, add_mul, mul_sub, mul_add]
    rw [mul_assoc a.re b.re c.re, mul_assoc a.im b.im c.re,
        mul_assoc a.re b.im c.im, mul_assoc a.im b.re c.im]
    rw [sub_eq_add_neg (_ - _) _, neg_add, sub_eq_add_neg (a.re * (b.re * c.re)) _,
        add_assoc (a.re * (b.re * c.re)) _ _,
        ← add_assoc (-(a.im * (b.im * c.re))) (-(a.re * (b.im * c.im))) _,
        add_comm (-(a.im * (b.im * c.re))) (-(a.re * (b.im * c.im))),
        add_assoc (-(a.re * (b.im * c.im))) (-(a.im * (b.im * c.re))) _,
        add_comm (-(a.im * (b.im * c.re))) (-(a.im * (b.re * c.im))),
        ← neg_add, ← add_assoc (a.re * (b.re * c.re)) _ _,
        ← sub_eq_add_neg, ← sub_eq_add_neg]
  · show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
         a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    rw [sub_mul, add_mul, mul_add, mul_sub]
    rw [mul_assoc a.re b.re c.im, mul_assoc a.im b.im c.im,
        mul_assoc a.re b.im c.re, mul_assoc a.im b.re c.re]
    rw [sub_eq_add_neg (a.re * (b.re * c.im)) _,
        add_assoc (a.re * (b.re * c.im)) _ _,
        add_comm (-(a.im * (b.im * c.im))) _,
        add_assoc (a.re * (b.im * c.re)) (a.im * (b.re * c.re)) _,
        ← sub_eq_add_neg,
        ← add_assoc (a.re * (b.re * c.im)) (a.re * (b.im * c.re)) _]

private theorem m168_pConj_cancel {F : Type u} [OrderedField F]
    {c x y : m168_Phasor F} (hc : (0 : F) < sq c.re + sq c.im)
    (h : m168_pMul c x = m168_pMul c y) : x = y := by
  let cbar : m168_Phasor F := ⟨c.re, -c.im⟩
  have hprod : m168_pMul cbar c = ⟨sq c.re + sq c.im, 0⟩ := by
    apply m168_phasor_ext
    · show c.re * c.re - (-c.im) * c.im = c.re * c.re + c.im * c.im
      rw [neg_mul, sub_eq_add_neg, neg_neg]
    · show c.re * c.im + (-c.im) * c.re = 0
      rw [neg_mul, mul_comm c.im c.re, add_neg_cancel]
  have hm := congrArg (fun z => m168_pMul cbar z) h
  dsimp only at hm
  rw [← m168_pMul_assoc cbar c x, ← m168_pMul_assoc cbar c y, hprod] at hm
  have hne : sq c.re + sq c.im ≠ 0 := ne_of_gt hc
  have hre : (sq c.re + sq c.im) * x.re = (sq c.re + sq c.im) * y.re := by
    have hr := congrArg m168_Phasor.re hm
    dsimp only [m168_pMul] at hr
    rw [zero_mul, sub_zero, zero_mul, sub_zero] at hr
    exact hr
  have him : (sq c.re + sq c.im) * x.im = (sq c.re + sq c.im) * y.im := by
    have hi := congrArg m168_Phasor.im hm
    dsimp only [m168_pMul] at hi
    rw [zero_mul, add_zero, zero_mul, add_zero] at hi
    exact hi
  apply m168_phasor_ext
  · rw [mul_comm _ x.re, mul_comm _ y.re] at hre
    exact eq_of_mul_right_cancel hne hre
  · rw [mul_comm _ x.im, mul_comm _ y.im] at him
    exact eq_of_mul_right_cancel hne him

-- ============================================================================
-- THEOREM 2: 2-TUPLE SINUSOIDAL PHASOR NODE-KCL REALIZATION OF Z6(jw)
-- ============================================================================
/-- **Theorem 2 (`m168_six_element_rational_bridge_sinusoidal_phasor_kcl`)**:
    Over `OrderedField F` (using 2-tuple real phasors `(re, im) ∈ F × F`, zero complex numbers),
    for ANY angular frequency `w ∈ F` (including `w = 0`), raw sinusoidal branch equations and
    internal node KCL at nodes `2, 3, 4` force:
    1. `(9 - 6*w^2 + j*9*w) * V1 = (9 - 11*w^2 + j*12*w) * Iin`;
    2. Under unit current excitation `Iin = (1, 0)`, `V1.re = Re_Z6(w^2) > 0`;
    3. Under unit voltage excitation `V1 = (1, 0)`, `Iin.re = Re_Y6(w^2) > 0`. -/
theorem m168_six_element_rational_bridge_sinusoidal_phasor_kcl {F : Type u} [OrderedField F]
    (w : F) (V1 V2 V3 V4 Iin iR1 iR2 iR3 iL iC : m168_Phasor F)
    (h_R4 : m168_pMul ⟨m168_natF 3, 0⟩ (m168_pSub V1 V2) = Iin)
    (h_R1 : m168_pSub V2 V3 = iR1)
    (h_L  : V3 = m168_pMul ⟨0, w⟩ iL)
    (h_R2 : m168_pSub V2 V4 = iR2)
    (h_R3 : V4 = iR3)
    (h_C  : iC = m168_pMul ⟨0, w⟩ (m168_pSub V3 V4))
    (h_kcl2 : Iin = m168_pAdd iR1 iR2)
    (h_kcl3 : iR1 = m168_pAdd iL iC)
    (h_kcl4 : m168_pAdd iR2 iC = iR3) :
    let D : m168_Phasor F := ⟨m168_natF 9 - m168_natF 6 * sq w, m168_natF 9 * w⟩
    let N : m168_Phasor F := ⟨m168_natF 9 - m168_natF 11 * sq w, m168_natF 12 * w⟩
    m168_pMul D V1 = m168_pMul N Iin ∧
    (Iin = ⟨1, 0⟩ → V1.re = m168_reZ m168_Z6 (sq w) ∧ (0 : F) < V1.re) ∧
    (V1 = ⟨1, 0⟩ → Iin.re = m168_reY m168_Z6 (sq w) ∧ (0 : F) < Iin.re) := by
  let S : m168_Phasor F := ⟨0, w⟩
  let P1 : m168_Phasor F := ⟨1, 0⟩
  let P2 : m168_Phasor F := ⟨m168_natF 2, 0⟩
  let P3 : m168_Phasor F := ⟨m168_natF 3, 0⟩
  let Splus2 : m168_Phasor F := ⟨m168_natF 2, w⟩
  have hSplus2_eq : m168_pAdd S P2 = Splus2 := by
    apply m168_phasor_ext
    · exact zero_add _
    · exact add_zero _
  have hSplus2_pos : (0 : F) < sq Splus2.re + sq Splus2.im :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt (m168_natF_succ_pos 1))) (sq_nonneg w)

  have hMulP1 : ∀ z : m168_Phasor F, m168_pMul P1 z = z := by
    intro z
    apply m168_phasor_ext
    · show 1 * z.re - 0 * z.im = z.re
      rw [one_mul, zero_mul, sub_zero]
    · show 1 * z.im + 0 * z.re = z.im
      rw [one_mul, zero_mul, add_zero]

  have hNode4 : m168_pAdd V2 (m168_pMul S V3) = m168_pMul Splus2 V4 := by
    have h4raw : m168_pAdd (m168_pSub V2 V4) (m168_pMul S (m168_pSub V3 V4)) = V4 := by
      rw [h_R2, ← h_C, h_R3]
      exact h_kcl4
    have hAddBoth := congrArg (fun z => m168_pAdd z (m168_pAdd V4 (m168_pMul S V4))) h4raw
    dsimp only at hAddBoth
    have hL : m168_pAdd (m168_pAdd (m168_pSub V2 V4) (m168_pMul S (m168_pSub V3 V4)))
                        (m168_pAdd V4 (m168_pMul S V4)) =
              m168_pAdd V2 (m168_pMul S V3) := by
      rw [m168_pMul_sub, m168_pAdd_assoc (m168_pSub V2 V4),
          ← m168_pAdd_assoc (m168_pSub (m168_pMul S V3) (m168_pMul S V4)) V4 _,
          m168_pAdd_comm (m168_pSub (m168_pMul S V3) (m168_pMul S V4)) V4,
          m168_pAdd_assoc V4 _ (m168_pMul S V4), m168_pSub_add_cancel,
          ← m168_pAdd_assoc (m168_pSub V2 V4) V4 _, m168_pSub_add_cancel]
    have hR : m168_pAdd V4 (m168_pAdd V4 (m168_pMul S V4)) = m168_pMul Splus2 V4 := by
      have h2 : (m168_natF 2 : F) = 1 + 1 := by
        show ((0 : F) + 1) + 1 = 1 + 1
        rw [zero_add]
      rw [← m168_pAdd_assoc V4 V4 _, m168_pAdd_comm (m168_pAdd V4 V4) _]
      rw [← hSplus2_eq, m168_pAdd_mul]
      apply congrArg (fun z => m168_pAdd (m168_pMul S V4) z)
      apply m168_phasor_ext
      · show V4.re + V4.re = m168_natF 2 * V4.re - 0 * V4.im
        rw [zero_mul, sub_zero, h2, add_mul, one_mul]
      · show V4.im + V4.im = m168_natF 2 * V4.im + 0 * V4.re
        rw [zero_mul, add_zero, h2, add_mul, one_mul]
    rw [hL, hR] at hAddBoth
    exact hAddBoth

  let S2 := m168_pMul S S
  have hNode3 : m168_pAdd (m168_pMul S V2) (m168_pMul S2 V4) =
                m168_pMul (m168_pAdd (m168_pAdd S2 S) P1) V3 := by
    have h3s : m168_pMul S (m168_pSub V2 V3) = m168_pAdd V3 (m168_pMul S2 (m168_pSub V3 V4)) := by
      rw [h_R1, h_kcl3, m168_pMul_add, ← h_L, h_C, ← m168_pMul_assoc S S _]
    have hAdd := congrArg (fun z => m168_pAdd (m168_pAdd z (m168_pMul S V3)) (m168_pMul S2 V4)) h3s
    dsimp only at hAdd
    rw [m168_pMul_sub S V2 V3, m168_pSub_add_cancel] at hAdd
    rw [m168_pMul_sub S2 V3 V4, m168_pAdd_comm V3 (m168_pSub (m168_pMul S2 V3) (m168_pMul S2 V4)),
        m168_pAdd_assoc _ V3 (m168_pMul S V3), m168_pAdd_assoc _ (m168_pAdd V3 (m168_pMul S V3)) _,
        m168_pAdd_comm (m168_pAdd V3 (m168_pMul S V3)) (m168_pMul S2 V4),
        ← m168_pAdd_assoc _ (m168_pMul S2 V4) _, m168_pSub_add_cancel] at hAdd
    rw [hAdd, m168_pAdd_mul, m168_pAdd_mul, hMulP1, m168_pAdd_comm V3 (m168_pMul S V3), m168_pAdd_assoc]

  let Q3 : m168_Phasor F := ⟨-(m168_natF 2 * sq w), m168_natF 2 * w⟩
  let P_br : m168_Phasor F := ⟨m168_natF 2 - m168_natF 3 * sq w, m168_natF 3 * w⟩
  let Q4 : m168_Phasor F := ⟨m168_natF 1 - m168_natF 2 * sq w, w⟩
  let D_br : m168_Phasor F := ⟨m168_natF 3 - m168_natF 2 * sq w, m168_natF 3 * w⟩

  have hS2_val : S2 = ⟨-(sq w), 0⟩ := by
    apply m168_phasor_ext
    · show 0 * 0 - w * w = -(w * w)
      rw [zero_mul, sub_eq_add_neg, zero_add]
    · show 0 * w + w * 0 = 0
      rw [zero_mul, mul_zero, add_zero]

  have hV3_rel : m168_pMul Q3 V2 = m168_pMul P_br V3 := by
    have hmul := congrArg (fun z => m168_pMul Splus2 z) hNode3
    dsimp only at hmul
    rw [m168_pMul_add, ← m168_pMul_assoc Splus2 S2 V4, m168_pMul_comm Splus2 S2,
        m168_pMul_assoc S2 Splus2 V4, ← hNode4, m168_pMul_add,
        ← m168_pMul_assoc Splus2 S V2, ← m168_pMul_assoc S2 S V3,
        m168_pAdd_comm (m168_pMul (m168_pMul Splus2 S) V2) _,
        m168_pAdd_assoc (m168_pMul S2 V2) _ _,
        m168_pAdd_comm (m168_pMul (m168_pMul S2 S) V3) _,
        ← m168_pAdd_assoc (m168_pMul S2 V2) _ _,
        ← m168_pAdd_mul, ← m168_pMul_assoc Splus2 _ V3] at hmul
    have hQ3_eq : m168_pAdd S2 (m168_pMul Splus2 S) = Q3 := by
      rw [hS2_val]
      apply m168_phasor_ext
      · show -(sq w) + (m168_natF 2 * 0 - w * w) = -(m168_natF 2 * sq w)
        have h2 : (m168_natF 2 : F) = 1 + 1 := by
          show ((0 : F) + 1) + 1 = 1 + 1; rw [zero_add]
        unfold sq
        rw [mul_zero, sub_eq_add_neg, zero_add, ← neg_add, h2, add_mul, one_mul]
      · show 0 + (m168_natF 2 * w + w * 0) = m168_natF 2 * w
        rw [mul_zero, add_zero, zero_add]
    have hPbr_eq : m168_pMul Splus2 (m168_pAdd (m168_pAdd S2 S) P1) =
                   m168_pAdd P_br (m168_pMul S2 S) := by
      rw [hS2_val]
      apply m168_phasor_ext
      · show m168_natF 2 * ((-(sq w) + 0) + 1) - w * ((0 + w) + 0) =
             (m168_natF 2 - m168_natF 3 * sq w) + (-(sq w) * 0 - 0 * w)
        rw [add_zero, zero_add, add_zero, mul_zero, zero_mul, sub_self, add_zero]
        have h3 : (m168_natF 3 : F) = m168_natF 2 + 1 := rfl
        unfold sq
        rw [mul_add, mul_one, mul_neg, add_comm (-(m168_natF 2 * (w * w))) (m168_natF 2),
            sub_eq_add_neg (_ + _) (w * w), add_assoc, ← neg_add, h3, add_mul, one_mul,
            ← sub_eq_add_neg]
      · show m168_natF 2 * ((0 + w) + 0) + w * ((-(sq w) + 0) + 1) =
             m168_natF 3 * w + (-(sq w) * w + 0 * 0)
        have h3 : (m168_natF 3 : F) = m168_natF 2 + 1 := rfl
        rw [zero_add, add_zero, add_zero, mul_add, mul_one, mul_zero, add_zero,
            mul_neg, neg_mul, mul_comm w (sq w), add_comm (-(sq w * w)) w,
            ← add_assoc (m168_natF 2 * w) w _, h3, add_mul, one_mul]
    rw [hQ3_eq, hPbr_eq, m168_pAdd_mul] at hmul
    exact m168_pAdd_right_cancel hmul

  have hV4_rel : m168_pMul P_br V4 = m168_pMul Q4 V2 := by
    apply m168_pConj_cancel hSplus2_pos
    calc m168_pMul Splus2 (m168_pMul P_br V4)
      _ = m168_pMul P_br (m168_pMul Splus2 V4) := by
          rw [← m168_pMul_assoc, m168_pMul_comm Splus2 P_br, m168_pMul_assoc]
      _ = m168_pAdd (m168_pMul P_br V2) (m168_pMul S (m168_pMul P_br V3)) := by
          rw [← hNode4, m168_pMul_add, ← m168_pMul_assoc P_br S V3,
              m168_pMul_comm P_br S, m168_pMul_assoc S P_br V3]
      _ = m168_pMul (m168_pAdd P_br (m168_pMul S Q3)) V2 := by
          rw [← hV3_rel, ← m168_pMul_assoc S Q3 V2, ← m168_pAdd_mul]
      _ = m168_pMul (m168_pMul Splus2 Q4) V2 := by
          apply congrArg (fun z => m168_pMul z V2)
          apply m168_phasor_ext
          · show (m168_natF 2 - m168_natF 3 * sq w) + (0 * -(m168_natF 2 * sq w) - w * (m168_natF 2 * w)) =
                 m168_natF 2 * (m168_natF 1 - m168_natF 2 * sq w) - w * w
            rw [zero_mul, sub_eq_add_neg 0 _, zero_add]
            have hw2 : w * (m168_natF 2 * w) = m168_natF 2 * sq w := by
              unfold sq; rw [← mul_assoc, mul_comm w (m168_natF 2), mul_assoc]
            have h4eq : m168_natF 2 * (m168_natF 2 * sq w) = m168_natF 4 * sq w := by
              rw [← mul_assoc, ← m168_natF_mul 2 2]
            have ho : (m168_natF 1 : F) = 1 := zero_add 1
            have h5a : m168_natF 3 * sq w + m168_natF 2 * sq w = m168_natF 5 * sq w := by
              rw [← add_mul, ← m168_natF_add 3 2]
            have h5b : m168_natF 4 * sq w + w * w = m168_natF 5 * sq w := by
              have h1w : w * w = m168_natF 1 * sq w := by unfold sq; rw [ho, one_mul]
              rw [h1w, ← add_mul, ← m168_natF_add 4 1]
            rw [hw2, mul_sub, ho, mul_one, h4eq,
                sub_eq_add_neg (m168_natF 2) (m168_natF 3 * sq w), add_assoc, ← neg_add, h5a,
                sub_eq_add_neg (m168_natF 2 - m168_natF 4 * sq w) (w * w),
                sub_eq_add_neg (m168_natF 2) (m168_natF 4 * sq w), add_assoc, ← neg_add, h5b]
          · show m168_natF 3 * w + (0 * (m168_natF 2 * w) + w * -(m168_natF 2 * sq w)) =
                 m168_natF 2 * w + w * (m168_natF 1 - m168_natF 2 * sq w)
            have ho : (m168_natF 1 : F) = 1 := zero_add 1
            have h3 : (m168_natF 3 : F) = m168_natF 2 + 1 := rfl
            rw [zero_mul, zero_add, mul_neg, mul_sub, ho, mul_one, h3, add_mul, one_mul,
                add_assoc (m168_natF 2 * w) w _, ← sub_eq_add_neg]
      _ = m168_pMul Splus2 (m168_pMul Q4 V2) := m168_pMul_assoc Splus2 Q4 V2

  have hBridge : m168_pMul P_br Iin = m168_pMul D_br V2 := by
    rw [h_kcl2, ← h_R1, ← h_R2, m168_pMul_add, m168_pMul_sub, m168_pMul_sub,
        ← hV3_rel, hV4_rel]
    have hSub : ∀ a b : m168_Phasor F, m168_pSub (m168_pMul a V2) (m168_pMul b V2) =
                                       m168_pMul (m168_pSub a b) V2 := by
      intro a b
      rw [m168_pMul_comm a V2, m168_pMul_comm b V2, ← m168_pMul_sub, m168_pMul_comm]
    rw [hSub P_br Q3, hSub P_br Q4, ← m168_pAdd_mul]
    apply congrArg (fun z => m168_pMul z V2)
    apply m168_phasor_ext
    · show ((m168_natF 2 - m168_natF 3 * sq w) - -(m168_natF 2 * sq w)) +
           ((m168_natF 2 - m168_natF 3 * sq w) - (m168_natF 1 - m168_natF 2 * sq w)) =
           m168_natF 3 - m168_natF 2 * sq w
      -- Clean direct reduction:
      -- (2 - 3u + 2u) + (2 - 3u - 1 + 2u) = (2 - u) + (1 - u) = 3 - 2u
      have h32 : m168_natF 3 * sq w - m168_natF 2 * sq w = sq w := by
        rw [← sub_mul, m168_natF_sub_of_add (rfl : 2 + 1 = 3)]
        have ho : (m168_natF 1 : F) = 1 := zero_add 1
        rw [ho, one_mul]
      have hA : (m168_natF 2 - m168_natF 3 * sq w) - -(m168_natF 2 * sq w) =
                m168_natF 2 - sq w := by
        calc (m168_natF 2 - m168_natF 3 * sq w) - -(m168_natF 2 * sq w)
          _ = (m168_natF 2 + -(m168_natF 3 * sq w)) + m168_natF 2 * sq w := by
              rw [sub_eq_add_neg _ (-(m168_natF 2 * sq w)), neg_neg, sub_eq_add_neg (m168_natF 2) _]
          _ = m168_natF 2 + (m168_natF 2 * sq w - m168_natF 3 * sq w) := by
              rw [add_assoc, add_comm (-(m168_natF 3 * sq w)) _, ← sub_eq_add_neg]
          _ = m168_natF 2 - sq w := by
              rw [← neg_sub (m168_natF 3 * sq w) (m168_natF 2 * sq w), h32, ← sub_eq_add_neg]
      have hB : (m168_natF 2 - m168_natF 3 * sq w) - (m168_natF 1 - m168_natF 2 * sq w) =
                m168_natF 1 - sq w := by
        calc (m168_natF 2 - m168_natF 3 * sq w) - (m168_natF 1 - m168_natF 2 * sq w)
          _ = (m168_natF 2 - m168_natF 1) - (m168_natF 3 * sq w - m168_natF 2 * sq w) := by
              rw [sub_eq_add_neg (m168_natF 2 - _) _, neg_sub,
                  sub_eq_add_neg (m168_natF 2) _, sub_eq_add_neg (m168_natF 2 * sq w) _,
                  add_comm (m168_natF 2 * sq w) (-(m168_natF 1)),
                  add_add_add_comm, ← sub_eq_add_neg (m168_natF 2) (m168_natF 1),
                  add_comm (-(m168_natF 3 * sq w)) (m168_natF 2 * sq w),
                  ← sub_eq_add_neg (m168_natF 2 * sq w) (m168_natF 3 * sq w),
                  ← neg_sub (m168_natF 3 * sq w) (m168_natF 2 * sq w), ← sub_eq_add_neg]
          _ = m168_natF 1 - sq w := by
              rw [m168_natF_sub_of_add (rfl : 1 + 1 = 2), h32]
      rw [hA, hB, sub_add_sub_comm, ← m168_natF_add 2 1]
      have h2u : sq w + sq w = m168_natF 2 * sq w := by
        have h2 : (m168_natF 2 : F) = 1 + 1 := by show ((0 : F) + 1) + 1 = 1 + 1; rw [zero_add]
        rw [h2, add_mul, one_mul]
      rw [h2u]
    · show (m168_natF 3 * w - m168_natF 2 * w) + (m168_natF 3 * w - w) = m168_natF 3 * w
      have ho : (1 : F) = m168_natF 1 := (zero_add 1).symm
      have hw1 : w = m168_natF 1 * w := by rw [← ho, one_mul]
      calc (m168_natF 3 * w - m168_natF 2 * w) + (m168_natF 3 * w - w)
        _ = (m168_natF 3 - m168_natF 2) * w + (m168_natF 3 * w - m168_natF 1 * w) := by
            rw [← sub_mul, ← hw1]
        _ = ((m168_natF 3 - m168_natF 2) + (m168_natF 3 - m168_natF 1)) * w := by
            rw [← sub_mul, ← add_mul]
        _ = m168_natF 3 * w := by
            rw [m168_natF_sub_of_add (rfl : 2 + 1 = 3),
                m168_natF_sub_of_add (rfl : 1 + 2 = 3), ← m168_natF_add 1 2]

  let D : m168_Phasor F := ⟨m168_natF 9 - m168_natF 6 * sq w, m168_natF 9 * w⟩
  let N : m168_Phasor F := ⟨m168_natF 9 - m168_natF 11 * sq w, m168_natF 12 * w⟩

  have h3V1 : m168_pMul P3 V1 = m168_pAdd (m168_pMul P3 V2) Iin := by
    rw [← h_R4, m168_pMul_sub, m168_pAdd_comm (m168_pMul P3 V2), m168_pSub_add_cancel]

  have hDN : m168_pMul D V1 = m168_pMul N Iin := by
    have hD_eq : D = m168_pMul D_br P3 := by
      apply m168_phasor_ext
      · show m168_natF 9 - m168_natF 6 * sq w =
             (m168_natF 3 - m168_natF 2 * sq w) * m168_natF 3 - (m168_natF 3 * w) * 0
        rw [mul_zero, sub_zero, sub_mul, ← m168_natF_mul 3 3,
            mul_comm (m168_natF 2 * sq w) (m168_natF 3),
            ← mul_assoc (m168_natF 3) (m168_natF 2) (sq w), ← m168_natF_mul 3 2]
      · show m168_natF 9 * w = (m168_natF 3 - m168_natF 2 * sq w) * 0 + (m168_natF 3 * w) * m168_natF 3
        rw [mul_zero, zero_add, mul_comm (m168_natF 3 * w) (m168_natF 3),
            ← mul_assoc, ← m168_natF_mul 3 3]
    have hN_eq : N = m168_pAdd (m168_pMul P3 P_br) D_br := by
      apply m168_phasor_ext
      · show m168_natF 9 - m168_natF 11 * sq w =
             (m168_natF 3 * (m168_natF 2 - m168_natF 3 * sq w) - 0 * (m168_natF 3 * w)) +
             (m168_natF 3 - m168_natF 2 * sq w)
        rw [zero_mul, sub_zero, mul_sub, ← m168_natF_mul 3 2,
            ← mul_assoc (m168_natF 3) (m168_natF 3) (sq w), ← m168_natF_mul 3 3,
            sub_add_sub_comm, ← m168_natF_add 6 3, ← add_mul, ← m168_natF_add 9 2]
      · show m168_natF 12 * w =
             (m168_natF 3 * (m168_natF 3 * w) + 0 * (m168_natF 2 - m168_natF 3 * sq w)) + m168_natF 3 * w
        rw [zero_mul, add_zero, ← mul_assoc, ← m168_natF_mul 3 3, ← add_mul, ← m168_natF_add 9 3]
    calc m168_pMul D V1
      _ = m168_pMul D_br (m168_pMul P3 V1) := by rw [hD_eq, m168_pMul_assoc]
      _ = m168_pAdd (m168_pMul P3 (m168_pMul D_br V2)) (m168_pMul D_br Iin) := by
          rw [h3V1, m168_pMul_add, ← m168_pMul_assoc D_br P3 V2,
              m168_pMul_comm D_br P3, m168_pMul_assoc P3 D_br V2]
      _ = m168_pMul N Iin := by
          rw [← hBridge, ← m168_pMul_assoc P3 P_br Iin, ← m168_pAdd_mul, ← hN_eq]

  -- Prove m168_reNum m168_Z6 (sq w) > 0 for ALL w via completing-the-square:
  -- 264 * ((9 - 11*u)*(9 - 6*u) + 108*u) = (132*u - 45)^2 + 19359 > 0!
  have hReNumPos : (0 : F) < m168_reNum m168_Z6 (sq w) := by
    have h264 : m168_natF 264 * m168_reNum m168_Z6 (sq w) =
                sq (m168_natF 132 * sq w - m168_natF 45) + m168_natF 19359 := by
      unfold m168_reNum m168_Z6 sq
      have hL : m168_natF 264 * ((m168_natF 9 - m168_natF 11 * (w * w)) *
                  (m168_natF 9 - m168_natF 6 * (w * w)) + (m168_natF 12 * m168_natF 9) * (w * w)) =
                m168_uEval (m168_uScale ⟨264, 0⟩
                  (m168_uAdd (m168_uMul [⟨9, 0⟩, ⟨0, 11⟩] [⟨9, 0⟩, ⟨0, 6⟩])
                             [⟨0, 0⟩, ⟨108, 0⟩])) (w * w) := by
        rw [m168_uEval_scale, m168_uEval_add, m168_uEval_mul, m168_sEval_pos 264]
        apply congrArg (fun z => m168_natF 264 * z)
        show (m168_natF 9 - m168_natF 11 * (w * w)) * (m168_natF 9 - m168_natF 6 * (w * w)) +
             (m168_natF 12 * m168_natF 9) * (w * w) =
             ((m168_sEval ⟨9, 0⟩ + (w * w) * (m168_sEval ⟨0, 11⟩ + (w * w) * 0)) *
              (m168_sEval ⟨9, 0⟩ + (w * w) * (m168_sEval ⟨0, 6⟩ + (w * w) * 0))) +
             (m168_sEval ⟨0, 0⟩ + (w * w) * (m168_sEval ⟨108, 0⟩ + (w * w) * 0))
        rw [m168_sEval_pos 9, m168_sEval_neg 11, m168_sEval_neg 6,
            m168_sEval_pos 0, m168_sEval_pos 108]
        have hz : (m168_natF 0 : F) = 0 := rfl
        rw [hz, mul_zero, add_zero, add_zero, add_zero, zero_add, mul_neg, mul_neg,
            mul_comm (w * w) (m168_natF 11), mul_comm (w * w) (m168_natF 6),
            ← sub_eq_add_neg, ← sub_eq_add_neg,
            mul_comm (w * w) (m168_natF 108), ← m168_natF_mul 12 9]
      have hR : (m168_natF 132 * (w * w) - m168_natF 45) *
                  (m168_natF 132 * (w * w) - m168_natF 45) + m168_natF 19359 =
                m168_uEval (m168_uAdd
                  (m168_uMul [⟨0, 45⟩, ⟨132, 0⟩] [⟨0, 45⟩, ⟨132, 0⟩])
                  [⟨19359, 0⟩]) (w * w) := by
        rw [m168_uEval_add, m168_uEval_mul]
        show (m168_natF 132 * (w * w) - m168_natF 45) *
               (m168_natF 132 * (w * w) - m168_natF 45) + m168_natF 19359 =
             ((m168_sEval ⟨0, 45⟩ + (w * w) * (m168_sEval ⟨132, 0⟩ + (w * w) * 0)) *
              (m168_sEval ⟨0, 45⟩ + (w * w) * (m168_sEval ⟨132, 0⟩ + (w * w) * 0))) +
             (m168_sEval ⟨19359, 0⟩ + (w * w) * 0)
        rw [m168_sEval_neg 45, m168_sEval_pos 132, m168_sEval_pos 19359,
            mul_zero, add_zero, add_zero, mul_comm (w * w) (m168_natF 132),
            add_comm (-(m168_natF 45)) _, ← sub_eq_add_neg]
      rw [hL, hR]
      exact m168_uEval_eqB (w * w) rfl
    have hRHS_pos : (0 : F) < m168_natF 264 * m168_reNum m168_Z6 (sq w) := by
      rw [h264]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (m168_natF_succ_pos 19358)
    have hm := OrderedField.mul_pos (inv_pos (m168_natF_succ_pos 263)) hRHS_pos
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt (m168_natF_succ_pos 263)), one_mul] at hm
    exact hm

  refine ⟨hDN, ?_, ?_⟩
  · intro hI1
    have hDN1 := hDN
    rw [hI1, m168_pMul_comm N P1, hMulP1] at hDN1
    let Dbar : m168_Phasor F := ⟨m168_natF 9 - m168_natF 6 * sq w, -(m168_natF 9 * w)⟩
    have hRe := congrArg (fun z => (m168_pMul Dbar z).re) hDN1
    dsimp only [m168_pMul] at hRe
    have hLre : (m168_natF 9 - m168_natF 6 * sq w) * (D.re * V1.re - D.im * V1.im) -
                -(m168_natF 9 * w) * (D.re * V1.im + D.im * V1.re) =
                m168_reDenZ m168_Z6 (sq w) * V1.re := by
      have hp := congrArg m168_Phasor.re (m168_pMul_assoc Dbar D V1)
      dsimp only [m168_pMul] at hp
      rw [← hp]
      have hIm0 : (m168_natF 9 - m168_natF 6 * sq w) * (m168_natF 9 * w) +
                  -(m168_natF 9 * w) * (m168_natF 9 - m168_natF 6 * sq w) = 0 := by
        rw [neg_mul, mul_comm (m168_natF 9 * w) _, add_neg_cancel]
      show ((m168_natF 9 - m168_natF 6 * sq w) * (m168_natF 9 - m168_natF 6 * sq w) -
            -(m168_natF 9 * w) * (m168_natF 9 * w)) * V1.re -
           ((m168_natF 9 - m168_natF 6 * sq w) * (m168_natF 9 * w) +
            -(m168_natF 9 * w) * (m168_natF 9 - m168_natF 6 * sq w)) * V1.im =
           (sq (m168_natF 9 - m168_natF 6 * sq w) + sq (m168_natF 9) * sq w) * V1.re
      rw [hIm0, zero_mul, sub_zero, neg_mul, sub_eq_add_neg, neg_neg]
      apply congrArg (fun z => (sq (m168_natF 9 - m168_natF 6 * sq w) + z) * V1.re)
      unfold sq
      exact mul_mul_mul_comm (m168_natF 9) w (m168_natF 9) w
    have hRre : (m168_natF 9 - m168_natF 6 * sq w) * (m168_natF 9 - m168_natF 11 * sq w) -
                -(m168_natF 9 * w) * (m168_natF 12 * w) =
                m168_reNum m168_Z6 (sq w) := by
      unfold m168_reNum m168_Z6
      rw [neg_mul, sub_eq_add_neg, neg_neg, mul_comm (m168_natF 9 - m168_natF 6 * sq w) _]
      apply congrArg (fun z => (m168_natF 9 - m168_natF 11 * sq w) * (m168_natF 9 - m168_natF 6 * sq w) + z)
      unfold sq
      rw [mul_mul_mul_comm (m168_natF 9) w (m168_natF 12) w, mul_comm (m168_natF 9) (m168_natF 12)]
    rw [hLre, hRre] at hRe
    have hDenPos : (0 : F) < m168_reDenZ m168_Z6 (sq w) := by
      unfold m168_reDenZ m168_Z6
      cases OrderedField.lt_trichotomy w 0 with
      | inl hlt =>
          have hne : w ≠ 0 := fun hz => OrderedField.lt_irrefl 0 (hz ▸ hlt)
          exact add_pos_of_nonneg_of_pos (sq_nonneg _)
            (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt (m168_natF_succ_pos 8))) (sq_pos_of_ne_zero hne))
      | inr hrest =>
          cases hrest with
          | inl hz =>
              unfold sq
              rw [hz, mul_zero, mul_zero, mul_zero, sub_zero, add_zero]
              exact OrderedField.mul_pos (m168_natF_succ_pos 8) (m168_natF_succ_pos 8)
          | inr hgt =>
              exact add_pos_of_nonneg_of_pos (sq_nonneg _)
                (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt (m168_natF_succ_pos 8)))
                                      (sq_pos_of_ne_zero (ne_of_gt hgt)))
    have hV1eq : V1.re = m168_reZ m168_Z6 (sq w) :=
      (eq_div_iff_mul_eq (ne_of_gt hDenPos)).mpr hRe
    exact ⟨hV1eq, hV1eq ▸ div_pos hReNumPos hDenPos⟩
  · intro hV1
    have hDN2 := hDN
    rw [hV1, m168_pMul_comm D P1, hMulP1] at hDN2
    let Nbar : m168_Phasor F := ⟨m168_natF 9 - m168_natF 11 * sq w, -(m168_natF 12 * w)⟩
    have hRe := congrArg (fun z => (m168_pMul Nbar z).re) hDN2.symm
    dsimp only [m168_pMul] at hRe
    have hLre : (m168_natF 9 - m168_natF 11 * sq w) * (N.re * Iin.re - N.im * Iin.im) -
                -(m168_natF 12 * w) * (N.re * Iin.im + N.im * Iin.re) =
                m168_reDenZ (m168_biquadDual m168_Z6) (sq w) * Iin.re := by
      have hp := congrArg m168_Phasor.re (m168_pMul_assoc Nbar N Iin)
      dsimp only [m168_pMul] at hp
      rw [← hp]
      have hIm0 : (m168_natF 9 - m168_natF 11 * sq w) * (m168_natF 12 * w) +
                  -(m168_natF 12 * w) * (m168_natF 9 - m168_natF 11 * sq w) = 0 := by
        rw [neg_mul, mul_comm (m168_natF 12 * w) _, add_neg_cancel]
      show ((m168_natF 9 - m168_natF 11 * sq w) * (m168_natF 9 - m168_natF 11 * sq w) -
            -(m168_natF 12 * w) * (m168_natF 12 * w)) * Iin.re -
           ((m168_natF 9 - m168_natF 11 * sq w) * (m168_natF 12 * w) +
            -(m168_natF 12 * w) * (m168_natF 9 - m168_natF 11 * sq w)) * Iin.im =
           (sq (m168_natF 9 - m168_natF 11 * sq w) + sq (m168_natF 12) * sq w) * Iin.re
      rw [hIm0, zero_mul, sub_zero, neg_mul, sub_eq_add_neg, neg_neg]
      apply congrArg (fun z => (sq (m168_natF 9 - m168_natF 11 * sq w) + z) * Iin.re)
      unfold sq
      exact mul_mul_mul_comm (m168_natF 12) w (m168_natF 12) w
    have hRre : (m168_natF 9 - m168_natF 11 * sq w) * (m168_natF 9 - m168_natF 6 * sq w) -
                -(m168_natF 12 * w) * (m168_natF 9 * w) =
                m168_reNum (m168_biquadDual m168_Z6) (sq w) := by
      unfold m168_reNum m168_biquadDual m168_Z6
      rw [neg_mul, sub_eq_add_neg, neg_neg, mul_comm (m168_natF 9 - m168_natF 11 * sq w) _]
      apply congrArg (fun z => (m168_natF 9 - m168_natF 6 * sq w) * (m168_natF 9 - m168_natF 11 * sq w) + z)
      unfold sq
      rw [mul_mul_mul_comm (m168_natF 12) w (m168_natF 9) w, mul_comm (m168_natF 12) (m168_natF 9)]
    have hNumSym : m168_reNum (m168_biquadDual m168_Z6) (sq w) = m168_reNum m168_Z6 (sq w) := by
      unfold m168_reNum m168_biquadDual
      rw [mul_comm (m168_Z6.b0 - m168_Z6.b2 * sq w) _, mul_comm m168_Z6.b1 m168_Z6.a1]
    rw [hLre, hRre] at hRe
    have hDenYPos : (0 : F) < m168_reDenZ (m168_biquadDual m168_Z6) (sq w) := by
      unfold m168_reDenZ m168_biquadDual m168_Z6
      cases OrderedField.lt_trichotomy w 0 with
      | inl hlt =>
          have hne : w ≠ 0 := fun hz => OrderedField.lt_irrefl 0 (hz ▸ hlt)
          exact add_pos_of_nonneg_of_pos (sq_nonneg _)
            (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt (m168_natF_succ_pos 11))) (sq_pos_of_ne_zero hne))
      | inr hrest =>
          cases hrest with
          | inl hz =>
              unfold sq
              rw [hz, mul_zero, mul_zero, mul_zero, sub_zero, add_zero]
              exact OrderedField.mul_pos (m168_natF_succ_pos 8) (m168_natF_succ_pos 8)
          | inr hgt =>
              exact add_pos_of_nonneg_of_pos (sq_nonneg _)
                (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt (m168_natF_succ_pos 11)))
                                      (sq_pos_of_ne_zero (ne_of_gt hgt)))
    have hIeq : Iin.re = m168_reY m168_Z6 (sq w) :=
      (eq_div_iff_mul_eq (ne_of_gt hDenYPos)).mpr hRe
    have hPosY : (0 : F) < m168_reY m168_Z6 (sq w) := by
      unfold m168_reY m168_reZ
      rw [hNumSym]
      exact div_pos hReNumPos hDenYPos
    exact ⟨hIeq, hIeq ▸ hPosY⟩

-- ============================================================================
-- THEOREM 3: DERIVATIVE-FREE DUAL INTERIOR NON-REGULARITY CERTIFICATE FOR Z6
-- ============================================================================
/-- **Theorem 3 (`m168_dual_interior_nonregularity_certificate`)**:
    Derivative-free rational interior dip certificate over `OrderedField F`:
    - `Z6(0) = 1 < 11/6 = Z6(∞)` and at `u1 = 1/4` (`w1 = 1/2`), `Re_Z6(1/4) = 197/204 < 1`;
    - `Y6(∞) = 6/11 < 1 = Y6(0)` and at `u2 = 4` (`w2 = 2`), `Re_Y6(4) = 957/1801 < 6/11`. -/
theorem m168_dual_interior_nonregularity_certificate {F : Type u} [OrderedField F] :
    let Z6 : m168_Biquad F := m168_Z6
    m168_biquadEval Z6 (0 : F) = (1 : F) ∧
    (1 : F) < Z6.a2 / Z6.b2 ∧
    m168_reZ Z6 ((1 : F) / m168_natF 4) = m168_natF 197 / m168_natF 204 ∧
    m168_reZ Z6 ((1 : F) / m168_natF 4) < m168_biquadEval Z6 (0 : F) ∧
    Z6.b2 / Z6.a2 < m168_biquadEval (m168_biquadDual Z6) (0 : F) ∧
    m168_reY Z6 (m168_natF 4) = m168_natF 957 / m168_natF 1801 ∧
    m168_reY Z6 (m168_natF 4) < Z6.b2 / Z6.a2 := by
  let Z6 : m168_Biquad F := m168_Z6
  have h4Ne : (m168_natF 4 : F) ≠ 0 := ne_of_gt (m168_natF_succ_pos 3)
  have h9Ne : (m168_natF 9 : F) ≠ 0 := ne_of_gt (m168_natF_succ_pos 8)
  have h01 : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have h11 : (1 : F) / (1 : F) = 1 := by
    apply Eq.symm
    exact (eq_div_iff_mul_eq (ne_of_gt h01)).mpr (mul_one (1 : F))

  have hZ0 : m168_biquadEval Z6 (0 : F) = (1 : F) := by
    unfold m168_biquadEval m168_biquadNum m168_biquadDen sq
    dsimp only [Z6, m168_Z6]
    rw [mul_zero, mul_zero, mul_zero, mul_zero, mul_zero, zero_add, zero_add]
    apply Eq.symm
    exact (eq_div_iff_mul_eq h9Ne).mpr (mul_one _)

  have hY0 : m168_biquadEval (m168_biquadDual Z6) (0 : F) = (1 : F) := by
    unfold m168_biquadEval m168_biquadNum m168_biquadDen m168_biquadDual sq
    dsimp only [Z6, m168_Z6]
    rw [mul_zero, mul_zero, mul_zero, mul_zero, mul_zero, zero_add, zero_add]
    apply Eq.symm
    exact (eq_div_iff_mul_eq h9Ne).mpr (mul_one _)

  have hZinf_gt : (1 : F) < Z6.a2 / Z6.b2 := by
    dsimp only [Z6, m168_Z6]
    have hc : (1 : F) * m168_natF 6 < m168_natF 11 * (1 : F) := by
      rw [one_mul, mul_one]
      exact m168_natF_lt_of_add_succ (rfl : 6 + 5 = 11)
    have hdiv := m168_div_lt_div_of_cross h01 (m168_natF_succ_pos 5) hc
    rw [h11] at hdiv
    exact hdiv

  have hYinf_lt : Z6.b2 / Z6.a2 < m168_biquadEval (m168_biquadDual Z6) (0 : F) := by
    rw [hY0]
    dsimp only [Z6, m168_Z6]
    have hc : (m168_natF 6 : F) * 1 < (1 : F) * m168_natF 11 := by
      rw [mul_one, one_mul]
      exact m168_natF_lt_of_add_succ (rfl : 6 + 5 = 11)
    have hdiv := m168_div_lt_div_of_cross (m168_natF_succ_pos 10) h01 hc
    rw [h11] at hdiv
    exact hdiv

  have hSubA : (m168_natF 4 : F) * (m168_natF 9 - m168_natF 11 * ((1 : F) / m168_natF 4)) = m168_natF 25 := by
    rw [mul_sub, ← m168_natF_mul 4 9,
        mul_comm (m168_natF 11) ((1 : F) / m168_natF 4), ← mul_assoc,
        mul_div_cancel_left (1 : F) h4Ne, one_mul]
    exact m168_natF_sub_of_add (rfl : 11 + 25 = 36)
  have hSubB : (m168_natF 4 : F) * (m168_natF 9 - m168_natF 6 * ((1 : F) / m168_natF 4)) = m168_natF 30 := by
    rw [mul_sub, ← m168_natF_mul 4 9,
        mul_comm (m168_natF 6) ((1 : F) / m168_natF 4), ← mul_assoc,
        mul_div_cancel_left (1 : F) h4Ne, one_mul]
    exact m168_natF_sub_of_add (rfl : 6 + 30 = 36)

  have h16Num : (m168_natF 16 : F) * m168_reNum Z6 ((1 : F) / m168_natF 4) = m168_natF 1182 := by
    unfold m168_reNum
    dsimp only [Z6, m168_Z6]
    have h16 : (m168_natF 16 : F) = m168_natF 4 * m168_natF 4 := m168_natF_mul 4 4
    rw [h16, mul_add, mul_mul_mul_comm (m168_natF 4) (m168_natF 4) _ _, hSubA, hSubB,
        ← m168_natF_mul 25 30, ← m168_natF_mul 12 9,
        mul_assoc (m168_natF 4) (m168_natF 4) _,
        mul_comm (m168_natF 4) ((m168_natF (12 * 9)) * ((1 : F) / m168_natF 4)),
        mul_assoc (m168_natF (12 * 9)) ((1 : F) / m168_natF 4) (m168_natF 4),
        div_mul_cancel (1 : F) h4Ne, mul_one, ← m168_natF_mul 4 (12 * 9), ← m168_natF_add (25 * 30) (4 * (12 * 9))]

  have h16Den : (m168_natF 16 : F) * m168_reDenZ Z6 ((1 : F) / m168_natF 4) = m168_natF 1224 := by
    unfold m168_reDenZ sq
    dsimp only [Z6, m168_Z6]
    have h16 : (m168_natF 16 : F) = m168_natF 4 * m168_natF 4 := m168_natF_mul 4 4
    rw [h16, mul_add, mul_mul_mul_comm (m168_natF 4) (m168_natF 4) _ _, hSubB,
        ← m168_natF_mul 30 30, ← m168_natF_mul 9 9,
        mul_assoc (m168_natF 4) (m168_natF 4) _,
        mul_comm (m168_natF 4) ((m168_natF (9 * 9)) * ((1 : F) / m168_natF 4)),
        mul_assoc (m168_natF (9 * 9)) ((1 : F) / m168_natF 4) (m168_natF 4),
        div_mul_cancel (1 : F) h4Ne, mul_one, ← m168_natF_mul 4 (9 * 9), ← m168_natF_add (30 * 30) (4 * (9 * 9))]

  have hDen14Pos : (0 : F) < m168_reDenZ Z6 ((1 : F) / m168_natF 4) := by
    have hpos : (0 : F) < m168_natF 16 * m168_reDenZ Z6 ((1 : F) / m168_natF 4) := by
      rw [h16Den]; exact m168_natF_succ_pos 1223
    have hm := OrderedField.mul_pos (inv_pos (m168_natF_succ_pos 15)) hpos
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt (m168_natF_succ_pos 15)), one_mul] at hm
    exact hm

  have hReZ_val : m168_reZ Z6 ((1 : F) / m168_natF 4) = m168_natF 197 / m168_natF 204 := by
    unfold m168_reZ
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt hDen14Pos)).mpr
    apply eq_of_mul_right_cancel (ne_of_gt (m168_natF_succ_pos 15))
    apply eq_of_mul_right_cancel (ne_of_gt (m168_natF_succ_pos 203))
    calc ((m168_reDenZ Z6 ((1 : F) / m168_natF 4) * (m168_natF 197 / m168_natF 204)) * m168_natF 16) * m168_natF 204
      _ = (m168_natF 16 * m168_reDenZ Z6 ((1 : F) / m168_natF 4)) *
          ((m168_natF 197 / m168_natF 204) * m168_natF 204) := by
          rw [mul_comm _ (m168_natF 16), ← mul_assoc (m168_natF 16), mul_assoc]
      _ = m168_natF 1224 * m168_natF 197 := by
          rw [h16Den, div_mul_cancel _ (ne_of_gt (m168_natF_succ_pos 203))]
      _ = m168_natF 1182 * m168_natF 204 := by
          rw [← m168_natF_mul 1224 197, ← m168_natF_mul 1182 204]
      _ = (m168_reNum Z6 ((1 : F) / m168_natF 4) * m168_natF 16) * m168_natF 204 := by
          rw [mul_comm _ (m168_natF 16), h16Num]

  have hReZ_lt : m168_reZ Z6 ((1 : F) / m168_natF 4) < m168_biquadEval Z6 (0 : F) := by
    rw [hReZ_val, hZ0]
    have hc : (m168_natF 197 : F) * 1 < (1 : F) * m168_natF 204 := by
      rw [mul_one, one_mul]
      exact m168_natF_lt_of_add_succ (rfl : 197 + 7 = 204)
    have hdiv := m168_div_lt_div_of_cross (m168_natF_succ_pos 203) h01 hc
    rw [h11] at hdiv
    exact hdiv

  have h9_24 : (m168_natF 9 : F) - m168_natF 6 * m168_natF 4 = -(m168_natF 15) := by
    rw [← m168_natF_mul 6 4, ← neg_sub (m168_natF (6 * 4)) (m168_natF 9),
        m168_natF_sub_of_add (rfl : 9 + 15 = 24)]
  have h9_44 : (m168_natF 9 : F) - m168_natF 11 * m168_natF 4 = -(m168_natF 35) := by
    rw [← m168_natF_mul 11 4, ← neg_sub (m168_natF (11 * 4)) (m168_natF 9),
        m168_natF_sub_of_add (rfl : 9 + 35 = 44)]

  have hNumY4 : m168_reNum (m168_biquadDual Z6) (m168_natF 4) = m168_natF 957 := by
    unfold m168_reNum m168_biquadDual
    dsimp only [Z6, m168_Z6]
    rw [h9_24, h9_44, neg_mul_neg, ← m168_natF_mul 15 35,
        ← m168_natF_mul 9 12, ← m168_natF_mul (9 * 12) 4, ← m168_natF_add (15 * 35) (9 * 12 * 4)]

  have hDenY4 : m168_reDenZ (m168_biquadDual Z6) (m168_natF 4) = m168_natF 1801 := by
    unfold m168_reDenZ m168_biquadDual sq
    dsimp only [Z6, m168_Z6]
    rw [h9_44, neg_mul_neg, ← m168_natF_mul 35 35,
        ← m168_natF_mul 12 12, ← m168_natF_mul (12 * 12) 4, ← m168_natF_add (35 * 35) (12 * 12 * 4)]

  have hReY_val : m168_reY Z6 (m168_natF 4) = m168_natF 957 / m168_natF 1801 := by
    unfold m168_reY m168_reZ
    rw [hNumY4, hDenY4]

  have hReY_lt : m168_reY Z6 (m168_natF 4) < Z6.b2 / Z6.a2 := by
    rw [hReY_val]
    dsimp only [Z6, m168_Z6]
    apply m168_div_lt_div_of_cross (m168_natF_succ_pos 1800) (m168_natF_succ_pos 10)
    show (m168_natF 957 : F) * m168_natF 11 < m168_natF 6 * m168_natF 1801
    rw [← m168_natF_mul 957 11, ← m168_natF_mul 6 1801]
    exact m168_natF_lt_of_add_succ (rfl : 10527 + 279 = 10806)

  exact ⟨hZ0, hZinf_gt, hReZ_val, hReZ_lt, hYinf_lt, hReY_val, hReY_lt⟩

-- ============================================================================
-- THEOREM 4: CONSTRUCTIVE REGULARITY ENDPOINT OBSTRUCTION FOR Z6
-- ============================================================================
private theorem m168_re_diff_zero_id {F : Type u} [OrderedField F] (Z : m168_Biquad F) (u : F) :
    let B := Z.a1 * Z.b1 - (Z.a2 * Z.b0 + Z.a0 * Z.b2)
    let Ez := sq Z.b1 - 2 * (Z.b0 * Z.b2)
    m168_reNum Z u * Z.b0 - Z.a0 * m168_reDenZ Z u =
      u * (((Z.a2 * Z.b0 - Z.a0 * Z.b2) * Z.b2) * u + (B * Z.b0 - Z.a0 * Ez)) := by
  unfold m168_reNum m168_reDenZ sq
  have h2 : (2 : F) = 1 + 1 := rfl
  have hprod1 : (Z.a0 - Z.a2 * u) * (Z.b0 - Z.b2 * u) =
                (Z.a0 * Z.b0 + (Z.a2 * Z.b2) * (u * u)) - (Z.a2 * Z.b0 + Z.a0 * Z.b2) * u := by
    rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg (_ - _) _, neg_sub,
        mul_mul_mul_comm Z.a2 u Z.b2 u,
        mul_comm (Z.a2 * u) Z.b0, ← mul_assoc Z.b0 Z.a2 u, mul_comm Z.b0 Z.a2,
        ← mul_assoc Z.a0 Z.b2 u,
        sub_eq_add_neg (Z.a0 * Z.b0) _, sub_eq_add_neg ((Z.a2 * Z.b2) * (u * u)) _,
        add_add_add_comm, ← neg_add, add_comm ((Z.a0 * Z.b2) * u) ((Z.a2 * Z.b0) * u),
        ← add_mul, ← sub_eq_add_neg]
  have hprod2 : (Z.b0 - Z.b2 * u) * (Z.b0 - Z.b2 * u) =
                (Z.b0 * Z.b0 + (Z.b2 * Z.b2) * (u * u)) - (2 * (Z.b0 * Z.b2)) * u := by
    rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg (_ - _) _, neg_sub,
        mul_mul_mul_comm Z.b2 u Z.b2 u,
        mul_comm (Z.b2 * u) Z.b0, ← mul_assoc Z.b0 Z.b2 u,
        sub_eq_add_neg (Z.b0 * Z.b0) _, sub_eq_add_neg ((Z.b2 * Z.b2) * (u * u)) _,
        add_add_add_comm, ← neg_add, h2, add_mul 1 1 (Z.b0 * Z.b2), one_mul, add_mul,
        ← sub_eq_add_neg]
  rw [hprod1, hprod2]
  have hLHS : (((Z.a0 * Z.b0 + (Z.a2 * Z.b2) * (u * u)) - (Z.a2 * Z.b0 + Z.a0 * Z.b2) * u) +
               (Z.a1 * Z.b1) * u) * Z.b0 -
              Z.a0 * (((Z.b0 * Z.b0 + (Z.b2 * Z.b2) * (u * u)) - (2 * (Z.b0 * Z.b2)) * u) +
                      (Z.b1 * Z.b1) * u) =
              (((Z.a2 * Z.b2) * Z.b0 - Z.a0 * (Z.b2 * Z.b2)) * (u * u)) +
              (((Z.a1 * Z.b1 - (Z.a2 * Z.b0 + Z.a0 * Z.b2)) * Z.b0 -
                Z.a0 * (Z.b1 * Z.b1 - 2 * (Z.b0 * Z.b2))) * u) := by
    have hmid1 : ((Z.a0 * Z.b0 + (Z.a2 * Z.b2) * (u * u)) - (Z.a2 * Z.b0 + Z.a0 * Z.b2) * u) +
                 (Z.a1 * Z.b1) * u =
                 (Z.a0 * Z.b0 + (Z.a2 * Z.b2) * (u * u)) +
                 (Z.a1 * Z.b1 - (Z.a2 * Z.b0 + Z.a0 * Z.b2)) * u := by
      rw [sub_mul, sub_eq_add_neg _ ((Z.a2 * Z.b0 + Z.a0 * Z.b2) * u),
          add_assoc, add_comm (-((Z.a2 * Z.b0 + Z.a0 * Z.b2) * u)) _, ← sub_eq_add_neg]
    have hmid2 : ((Z.b0 * Z.b0 + (Z.b2 * Z.b2) * (u * u)) - (2 * (Z.b0 * Z.b2)) * u) +
                 (Z.b1 * Z.b1) * u =
                 (Z.b0 * Z.b0 + (Z.b2 * Z.b2) * (u * u)) +
                 (Z.b1 * Z.b1 - 2 * (Z.b0 * Z.b2)) * u := by
      rw [sub_mul, sub_eq_add_neg _ ((2 * (Z.b0 * Z.b2)) * u),
          add_assoc, add_comm (-((2 * (Z.b0 * Z.b2)) * u)) _, ← sub_eq_add_neg]
    rw [hmid1, hmid2, add_mul, add_mul, mul_add, mul_add]
    rw [mul_comm ((Z.a2 * Z.b2) * (u * u)) Z.b0, ← mul_assoc Z.b0 (Z.a2 * Z.b2) (u * u),
        mul_comm Z.b0 (Z.a2 * Z.b2), ← mul_assoc Z.a0 (Z.b2 * Z.b2) (u * u),
        mul_comm ((Z.a1 * Z.b1 - (Z.a2 * Z.b0 + Z.a0 * Z.b2)) * u) Z.b0,
        ← mul_assoc Z.b0 _ u, mul_comm Z.b0 _,
        ← mul_assoc Z.a0 _ u, ← mul_assoc Z.a0 Z.b0 Z.b0]
    rw [← sub_add_sub_comm, ← sub_add_sub_comm, sub_self (Z.a0 * Z.b0 * Z.b0), zero_add,
        ← sub_mul, ← sub_mul]
  rw [hLHS]
  have hC2 : (Z.a2 * Z.b2) * Z.b0 - Z.a0 * (Z.b2 * Z.b2) = (Z.a2 * Z.b0 - Z.a0 * Z.b2) * Z.b2 := by
    rw [sub_mul, mul_assoc Z.a2 Z.b0 Z.b2, mul_comm Z.b0 Z.b2, ← mul_assoc Z.a2 Z.b2 Z.b0,
        ← mul_assoc Z.a0 Z.b2 Z.b2]
  rw [hC2, ← mul_assoc ((Z.a2 * Z.b0 - Z.a0 * Z.b2) * Z.b2) u u, ← add_mul, mul_comm _ u]

private theorem m168_re_diff_inf_id {F : Type u} [OrderedField F] (Z : m168_Biquad F) (u : F) :
    let B := Z.a1 * Z.b1 - (Z.a2 * Z.b0 + Z.a0 * Z.b2)
    let Ez := sq Z.b1 - 2 * (Z.b0 * Z.b2)
    m168_reNum Z u * Z.b2 - Z.a2 * m168_reDenZ Z u =
      (B * Z.b2 - Z.a2 * Ez) * u + (Z.a0 * Z.b2 - Z.a2 * Z.b0) * Z.b0 := by
  unfold m168_reNum m168_reDenZ sq
  have h2 : (2 : F) = 1 + 1 := rfl
  have hprod1 : (Z.a0 - Z.a2 * u) * (Z.b0 - Z.b2 * u) =
                (Z.a0 * Z.b0 + (Z.a2 * Z.b2) * (u * u)) - (Z.a2 * Z.b0 + Z.a0 * Z.b2) * u := by
    rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg (_ - _) _, neg_sub,
        mul_mul_mul_comm Z.a2 u Z.b2 u,
        mul_comm (Z.a2 * u) Z.b0, ← mul_assoc Z.b0 Z.a2 u, mul_comm Z.b0 Z.a2,
        ← mul_assoc Z.a0 Z.b2 u,
        sub_eq_add_neg (Z.a0 * Z.b0) _, sub_eq_add_neg ((Z.a2 * Z.b2) * (u * u)) _,
        add_add_add_comm, ← neg_add, add_comm ((Z.a0 * Z.b2) * u) ((Z.a2 * Z.b0) * u),
        ← add_mul, ← sub_eq_add_neg]
  have hprod2 : (Z.b0 - Z.b2 * u) * (Z.b0 - Z.b2 * u) =
                (Z.b0 * Z.b0 + (Z.b2 * Z.b2) * (u * u)) - (2 * (Z.b0 * Z.b2)) * u := by
    rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg (_ - _) _, neg_sub,
        mul_mul_mul_comm Z.b2 u Z.b2 u,
        mul_comm (Z.b2 * u) Z.b0, ← mul_assoc Z.b0 Z.b2 u,
        sub_eq_add_neg (Z.b0 * Z.b0) _, sub_eq_add_neg ((Z.b2 * Z.b2) * (u * u)) _,
        add_add_add_comm, ← neg_add, h2, add_mul 1 1 (Z.b0 * Z.b2), one_mul, add_mul,
        ← sub_eq_add_neg]
  rw [hprod1, hprod2]
  have hmid1 : ((Z.a0 * Z.b0 + (Z.a2 * Z.b2) * (u * u)) - (Z.a2 * Z.b0 + Z.a0 * Z.b2) * u) +
               (Z.a1 * Z.b1) * u =
               ((Z.a2 * Z.b2) * (u * u) + Z.a0 * Z.b0) +
               (Z.a1 * Z.b1 - (Z.a2 * Z.b0 + Z.a0 * Z.b2)) * u := by
    rw [add_comm (Z.a0 * Z.b0) _, sub_mul, sub_eq_add_neg _ ((Z.a2 * Z.b0 + Z.a0 * Z.b2) * u),
        add_assoc, add_comm (-((Z.a2 * Z.b0 + Z.a0 * Z.b2) * u)) _, ← sub_eq_add_neg]
  have hmid2 : ((Z.b0 * Z.b0 + (Z.b2 * Z.b2) * (u * u)) - (2 * (Z.b0 * Z.b2)) * u) +
               (Z.b1 * Z.b1) * u =
               ((Z.b2 * Z.b2) * (u * u) + Z.b0 * Z.b0) +
               (Z.b1 * Z.b1 - 2 * (Z.b0 * Z.b2)) * u := by
    rw [add_comm (Z.b0 * Z.b0) _, sub_mul, sub_eq_add_neg _ ((2 * (Z.b0 * Z.b2)) * u),
        add_assoc, add_comm (-((2 * (Z.b0 * Z.b2)) * u)) _, ← sub_eq_add_neg]
  rw [hmid1, hmid2, add_mul, add_mul, mul_add, mul_add]
  have hcancel2 : ((Z.a2 * Z.b2) * (u * u)) * Z.b2 = Z.a2 * ((Z.b2 * Z.b2) * (u * u)) := by
    rw [mul_comm _ Z.b2, ← mul_assoc Z.b2 (Z.a2 * Z.b2) (u * u),
        mul_comm Z.b2 (Z.a2 * Z.b2), mul_assoc Z.a2 Z.b2 Z.b2, ← mul_assoc Z.a2 (Z.b2 * Z.b2) (u * u)]
  rw [hcancel2,
      mul_comm ((Z.a1 * Z.b1 - (Z.a2 * Z.b0 + Z.a0 * Z.b2)) * u) Z.b2,
      ← mul_assoc Z.b2 _ u, mul_comm Z.b2 _,
      ← mul_assoc Z.a2 _ u]
  rw [← sub_add_sub_comm, ← sub_add_sub_comm, sub_self (Z.a2 * ((Z.b2 * Z.b2) * (u * u))), zero_add,
      ← sub_mul, add_comm ((Z.a0 * Z.b0) * Z.b2 - Z.a2 * (Z.b0 * Z.b0)) _,
      mul_comm Z.b2 (Z.a1 * Z.b1 - (Z.a2 * Z.b0 + Z.a0 * Z.b2))]
  apply congrArg (fun z => ((Z.a1 * Z.b1 - (Z.a2 * Z.b0 + Z.a0 * Z.b2)) * Z.b2 - Z.a2 * (Z.b1 * Z.b1 - 2 * (Z.b0 * Z.b2))) * u + z)
  rw [sub_mul, mul_assoc Z.a0 Z.b2 Z.b0, mul_comm Z.b2 Z.b0, ← mul_assoc Z.a0 Z.b0 Z.b2,
      ← mul_assoc Z.a2 Z.b0 Z.b0]

/-- **Theorem 4 (`m168_regular_biquadratic_endpoint_obstruction`)**:
    1. Every `m168_IsRegularBiquad` biquadratic with positive coefficients satisfies at least one
       global endpoint lower bound across all `u ≥ 0` (`Z(0) ≤ Re_Z(u)`, `Z(∞) ≤ Re_Z(u)`,
       `Y(0) ≤ Re_Y(u)`, or `Y(∞) ≤ Re_Y(u)`);
    2. Consequently, `Z6` is strictly non-regular (`¬ m168_IsRegularBiquad m168_Z6`), and no
       network realizing a regular biquadratic (covering all 106 regular Ladenheim series-parallel,
       same-kind `2L/2C`, and outer-reactive `K4` networks) can agree with `Z6` over `OrderedField F`. -/
theorem m168_regular_biquadratic_endpoint_obstruction {F : Type u} [OrderedField F] :
    (∀ (Z : m168_Biquad F),
      (0 : F) < Z.a2 → (0 : F) < Z.a0 → (0 : F) < Z.b2 → (0 : F) < Z.b0 →
      (∀ u : F, (0 : F) ≤ u → (0 : F) < m168_reDenZ Z u ∧ (0 : F) < m168_reDenZ (m168_biquadDual Z) u) →
      m168_IsRegularBiquad Z →
      ((∀ u : F, (0 : F) ≤ u → Z.a0 / Z.b0 ≤ m168_reZ Z u) ∨
       (∀ u : F, (0 : F) ≤ u → Z.a2 / Z.b2 ≤ m168_reZ Z u) ∨
       (∀ u : F, (0 : F) ≤ u → Z.b0 / Z.a0 ≤ m168_reY Z u) ∨
       (∀ u : F, (0 : F) ≤ u → Z.b2 / Z.a2 ≤ m168_reY Z u))) ∧
    ¬ m168_IsRegularBiquad (m168_Z6 (F := F)) := by
  have hMain : ∀ (Z : m168_Biquad F),
      (0 : F) < Z.a2 → (0 : F) < Z.a0 → (0 : F) < Z.b2 → (0 : F) < Z.b0 →
      (∀ u : F, (0 : F) ≤ u → (0 : F) < m168_reDenZ Z u ∧ (0 : F) < m168_reDenZ (m168_biquadDual Z) u) →
      m168_IsRegularBiquad Z →
      ((∀ u : F, (0 : F) ≤ u → Z.a0 / Z.b0 ≤ m168_reZ Z u) ∨
       (∀ u : F, (0 : F) ≤ u → Z.a2 / Z.b2 ≤ m168_reZ Z u) ∨
       (∀ u : F, (0 : F) ≤ u → Z.b0 / Z.a0 ≤ m168_reY Z u) ∨
       (∀ u : F, (0 : F) ≤ u → Z.b2 / Z.a2 ≤ m168_reY Z u)) := by
    intro Z ha2 ha0 hb2 hb0 hDen hReg
    cases hReg with
    | inl hZ0 =>
        refine Or.inl (fun u hu => ?_)
        unfold m168_reZ
        apply m168_div_le_div_of_cross hb0 (hDen u hu).1
        apply hyst_sub_nonneg_iff.mp
        rw [m168_re_diff_zero_id Z u]
        exact mul_nonneg hu (add_nonneg (mul_nonneg hZ0.1 hu) hZ0.2)
    | inr hrest1 =>
        cases hrest1 with
        | inl hZi =>
            refine Or.inr (Or.inl (fun u hu => ?_))
            unfold m168_reZ
            apply m168_div_le_div_of_cross hb2 (hDen u hu).1
            apply hyst_sub_nonneg_iff.mp
            rw [m168_re_diff_inf_id Z u]
            exact add_nonneg (mul_nonneg hZi.1 hu) hZi.2
        | inr hrest2 =>
            cases hrest2 with
            | inl hY0 =>
                refine Or.inr (Or.inr (Or.inl (fun u hu => ?_)))
                unfold m168_reY m168_reZ
                apply m168_div_le_div_of_cross ha0 (hDen u hu).2
                apply hyst_sub_nonneg_iff.mp
                have hid : m168_reNum (m168_biquadDual Z) u * (m168_biquadDual Z).b0 -
                           (m168_biquadDual Z).a0 * m168_reDenZ (m168_biquadDual Z) u = _ :=
                  m168_re_diff_zero_id (m168_biquadDual Z) u
                dsimp only [m168_biquadDual] at hid
                have hBsym : Z.b1 * Z.a1 - (Z.b2 * Z.a0 + Z.b0 * Z.a2) =
                             Z.a1 * Z.b1 - (Z.a2 * Z.b0 + Z.a0 * Z.b2) := by
                  rw [mul_comm Z.b1 Z.a1, mul_comm Z.b2 Z.a0, mul_comm Z.b0 Z.a2,
                      add_comm (Z.a0 * Z.b2) (Z.a2 * Z.b0)]
                dsimp only [m168_biquadDual]
                rw [hid, hBsym]
                exact mul_nonneg hu (add_nonneg (mul_nonneg hY0.1 hu) hY0.2)
            | inr hYi =>
                refine Or.inr (Or.inr (Or.inr (fun u hu => ?_)))
                unfold m168_reY m168_reZ
                apply m168_div_le_div_of_cross ha2 (hDen u hu).2
                apply hyst_sub_nonneg_iff.mp
                have hid : m168_reNum (m168_biquadDual Z) u * (m168_biquadDual Z).b2 -
                           (m168_biquadDual Z).a2 * m168_reDenZ (m168_biquadDual Z) u = _ :=
                  m168_re_diff_inf_id (m168_biquadDual Z) u
                dsimp only [m168_biquadDual] at hid
                have hBsym : Z.b1 * Z.a1 - (Z.b2 * Z.a0 + Z.b0 * Z.a2) =
                             Z.a1 * Z.b1 - (Z.a2 * Z.b0 + Z.a0 * Z.b2) := by
                  rw [mul_comm Z.b1 Z.a1, mul_comm Z.b2 Z.a0, mul_comm Z.b0 Z.a2,
                      add_comm (Z.a0 * Z.b2) (Z.a2 * Z.b0)]
                dsimp only [m168_biquadDual]
                rw [hid, hBsym]
                exact add_nonneg (mul_nonneg hYi.1 hu) hYi.2

  refine ⟨hMain, fun hRegZ6 => ?_⟩
  let Z6 : m168_Biquad F := m168_Z6
  have hCert := m168_dual_interior_nonregularity_certificate (F := F)
  have hDenZ6 : ∀ u : F, (0 : F) ≤ u →
      (0 : F) < m168_reDenZ Z6 u ∧ (0 : F) < m168_reDenZ (m168_biquadDual Z6) u := by
    intro u hu
    cases (le_iff_lt_or_eq (0 : F) u).mp hu with
    | inl hupos =>
        exact ⟨add_pos_of_nonneg_of_pos (sq_nonneg _)
                 (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt (m168_natF_succ_pos 8))) hupos),
               add_pos_of_nonneg_of_pos (sq_nonneg _)
                 (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt (m168_natF_succ_pos 11))) hupos)⟩
    | inr hu0 =>
        unfold m168_reDenZ m168_biquadDual
        dsimp only [Z6, m168_Z6]
        rw [← hu0]
        refine ⟨?_, ?_⟩
        · rw [mul_zero, sub_zero, mul_zero, add_zero]
          exact sq_pos_of_ne_zero (ne_of_gt (m168_natF_succ_pos 8))
        · rw [mul_zero, sub_zero, mul_zero, add_zero]
          exact sq_pos_of_ne_zero (ne_of_gt (m168_natF_succ_pos 8))
  have h4cases := hMain Z6 (m168_natF_succ_pos 10) (m168_natF_succ_pos 8)
                    (m168_natF_succ_pos 5) (m168_natF_succ_pos 8) hDenZ6 hRegZ6
  have hu1_nn : (0 : F) ≤ (1 : F) / m168_natF 4 :=
    le_of_lt (div_pos OrderedField.zero_lt_one (m168_natF_succ_pos 3))
  have hu2_nn : (0 : F) ≤ m168_natF 4 := le_of_lt (m168_natF_succ_pos 3)
  have h99 : Z6.a0 / Z6.b0 = m168_biquadEval Z6 (0 : F) := by
    unfold m168_biquadEval m168_biquadNum m168_biquadDen sq
    rw [mul_zero, mul_zero, mul_zero, mul_zero, mul_zero, zero_add, zero_add, zero_add]
  have h99Y : Z6.b0 / Z6.a0 = m168_biquadEval (m168_biquadDual Z6) (0 : F) := by
    unfold m168_biquadEval m168_biquadNum m168_biquadDen m168_biquadDual sq
    dsimp only
    rw [mul_zero, mul_zero, mul_zero, mul_zero, mul_zero, zero_add, zero_add, zero_add]
  cases h4cases with
  | inl c1 =>
      have hle := c1 ((1 : F) / m168_natF 4) hu1_nn
      rw [h99] at hle
      exact (hyst_not_lt_iff_le.mpr hle) hCert.2.2.2.1
  | inr r1 =>
      cases r1 with
      | inl c2 =>
          have hle := c2 ((1 : F) / m168_natF 4) hu1_nn
          have hlt : m168_reZ Z6 ((1 : F) / m168_natF 4) < Z6.a2 / Z6.b2 := by
            have h1 := hCert.2.2.2.1
            rw [hCert.1] at h1
            exact OrderedField.lt_trans h1 hCert.2.1
          exact (hyst_not_lt_iff_le.mpr hle) hlt
      | inr r2 =>
          cases r2 with
          | inl c3 =>
              have hle := c3 (m168_natF 4) hu2_nn
              rw [h99Y] at hle
              have hlt := OrderedField.lt_trans hCert.2.2.2.2.2.2 hCert.2.2.2.2.1
              exact (hyst_not_lt_iff_le.mpr hle) hlt
          | inr c4 =>
              have hle := c4 (m168_natF 4) hu2_nn
              exact (hyst_not_lt_iff_le.mpr hle) hCert.2.2.2.2.2.2

-- ============================================================================
-- THEOREM 5: DIAGONAL-INDUCTOR K4 BRIDGE ENDPOINT-SIGN OBSTRUCTION
-- ============================================================================
/-- **Theorem 5 (`m168_diagonal_inductor_bridge_endpoint_sign_obstruction`)**:
    For ANY positive element values `g1, g2, g3, lv, cv > 0` in `OrderedField F`:
    1. Raw node KCL of the 5-element diagonal-inductor `K4` Wheatstone bridge (`g1` on `(1,3)`,
       `C = cv` on `(3,0)`, `g2` on `(1,4)`, `g3` on `(4,0)`, `L = 1/lv` on diagonal `(3,4)`)
       yields `m168_biquadDen Z_L s * V1 = m168_biquadNum Z_L s * Iin` for `Z_L = m168_diagLBridgeBiquad`;
    2. Its endpoint determinant satisfies `a2*b0 - a0*b2 < 0` (`Z_L(∞) < Z_L(0)` strictly),
       obstructing any projective realization (`k > 0`) of `Z6` (`Z6(∞) > Z6(0)`). -/
theorem m168_diagonal_inductor_bridge_endpoint_sign_obstruction {F : Type u} [OrderedField F]
    (g1 g2 g3 lv cv : F)
    (hg1 : (0 : F) < g1) (hg2 : (0 : F) < g2) (hg3 : (0 : F) < g3)
    (hlv : (0 : F) < lv) (hcv : (0 : F) < cv) :
    let ZL := m168_diagLBridgeBiquad g1 g2 g3 lv cv
    let Z6 : m168_Biquad F := m168_Z6
    (∀ (s V1 V3 V4 Iin : F),
      (0 : F) < s →
      (V1 - V3) * g1 = (cv * s) * V3 + (lv / s) * (V3 - V4) →
      (V1 - V4) * g2 + (lv / s) * (V3 - V4) = g3 * V4 →
      Iin = (V1 - V3) * g1 + (V1 - V4) * g2 →
      m168_biquadDen ZL s * V1 = m168_biquadNum ZL s * Iin) ∧
    ZL.a2 * ZL.b0 - ZL.a0 * ZL.b2 < 0 ∧
    ¬ ∃ k : F, (0 : F) < k ∧
        ZL.a2 = k * Z6.a2 ∧ ZL.a0 = k * Z6.a0 ∧
        ZL.b2 = k * Z6.b2 ∧ ZL.b0 = k * Z6.b0 := by
  let ZL := m168_diagLBridgeBiquad g1 g2 g3 lv cv
  let Z6 : m168_Biquad F := m168_Z6
  have hs_kcl : ∀ (s V1 V3 V4 Iin : F),
      (0 : F) < s →
      (V1 - V3) * g1 = (cv * s) * V3 + (lv / s) * (V3 - V4) →
      (V1 - V4) * g2 + (lv / s) * (V3 - V4) = g3 * V4 →
      Iin = (V1 - V3) * g1 + (V1 - V4) * g2 →
      m168_biquadDen ZL s * V1 = m168_biquadNum ZL s * Iin := by
    intro s V1 V3 V4 Iin hs hk3 hk4 hkin
    have hsNe : s ≠ 0 := ne_of_gt hs
    have hlv_s : s * ((lv / s) * (V3 - V4)) = lv * (V3 - V4) := by
      rw [← mul_assoc, mul_div_cancel_left lv hsNe]
    have hsg1 : s * (V1 * g1) = (g1 * s) * V1 := by
      rw [← mul_assoc s V1 g1, mul_comm (s * V1) g1, ← mul_assoc g1 s V1]
    have hsg2 : s * (V1 * g2) = (g2 * s) * V1 := by
      rw [← mul_assoc s V1 g2, mul_comm (s * V1) g2, ← mul_assoc g2 s V1]
    have hE3 : (g1 * s) * V1 + lv * V4 = ((cv * sq s + g1 * s) + lv) * V3 := by
      have hm := congrArg (fun z => s * z) hk3
      dsimp only at hm
      rw [mul_add, hlv_s, sub_mul, mul_sub] at hm
      unfold sq
      calc (g1 * s) * V1 + lv * V4
        _ = ((s * (V1 * g1) - s * (V3 * g1)) + s * (V3 * g1)) + lv * V4 := by
            rw [sub_add_cancel, hsg1]
        _ = ((s * ((cv * s) * V3) + lv * (V3 - V4)) + s * (V3 * g1)) + lv * V4 := by rw [hm]
        _ = ((cv * (s * s) + g1 * s) + lv) * V3 := by
            rw [mul_sub lv V3 V4, add_comm (s * ((cv * s) * V3)) _,
                add_assoc (lv * V3 - lv * V4) _ (s * (V3 * g1)),
                add_assoc (lv * V3 - lv * V4) _ (lv * V4),
                add_comm _ (lv * V4), ← add_assoc (lv * V3 - lv * V4) (lv * V4) _,
                sub_add_cancel, add_mul, add_mul,
                ← mul_assoc s (cv * s) V3, mul_comm s (cv * s), mul_assoc cv s s,
                mul_comm V3 g1, ← mul_assoc s g1 V3, mul_comm s g1,
                add_comm (lv * V3) _, add_assoc]
    have hE4 : (g2 * s) * V1 + lv * V3 = ((g2 + g3) * s + lv) * V4 := by
      have hm := congrArg (fun z => s * z) hk4
      dsimp only at hm
      rw [mul_add, hlv_s, sub_mul, mul_sub, mul_sub lv V3 V4] at hm
      calc (g2 * s) * V1 + lv * V3
        _ = ((s * (V1 * g2) - s * (V4 * g2)) + (lv * V3 - lv * V4)) + (s * (V4 * g2) + lv * V4) := by
            rw [← hsg2,
                add_assoc (s * (V1 * g2) - s * (V4 * g2)) (lv * V3 - lv * V4) _,
                ← add_assoc (lv * V3 - lv * V4) (s * (V4 * g2)) (lv * V4),
                add_comm (lv * V3 - lv * V4) (s * (V4 * g2)),
                add_assoc (s * (V4 * g2)) (lv * V3 - lv * V4) (lv * V4),
                sub_add_cancel, ← add_assoc (s * (V1 * g2) - s * (V4 * g2)) _ (lv * V3),
                sub_add_cancel]
        _ = s * (g3 * V4) + (s * (V4 * g2) + lv * V4) := by rw [hm]
        _ = ((g2 + g3) * s + lv) * V4 := by
            rw [mul_comm V4 g2, ← mul_assoc s g3 V4, ← mul_assoc s g2 V4,
                mul_comm s g3, mul_comm s g2, ← add_assoc,
                add_comm ((g3 * s) * V4) ((g2 * s) * V4),
                ← add_mul (g2 * s) (g3 * s) V4, ← add_mul g2 g3 s, ← add_mul ((g2 + g3) * s) lv V4]
    let A3 := (cv * sq s + g1 * s) + lv
    let A4 := (g2 + g3) * s + lv
    have hDet : A3 * A4 - sq lv = s * m168_biquadNum ZL s := by
      unfold m168_biquadNum sq
      show ((cv * (s * s) + g1 * s) + lv) * ((g2 + g3) * s + lv) - lv * lv =
           s * (((cv * (g2 + g3)) * (s * s) + (cv * lv + g1 * (g2 + g3)) * s) + lv * ((g1 + g2) + g3))
      rw [add_mul (cv * (s * s) + g1 * s) lv ((g2 + g3) * s + lv),
          mul_add (cv * (s * s) + g1 * s) ((g2 + g3) * s) lv,
          mul_add lv ((g2 + g3) * s) lv,
          ← add_assoc _ (lv * ((g2 + g3) * s)) (lv * lv),
          add_sub_cancel,
          add_mul (cv * (s * s)) (g1 * s) ((g2 + g3) * s),
          add_mul (cv * (s * s)) (g1 * s) lv]
      calc (((cv * (s * s)) * ((g2 + g3) * s) + (g1 * s) * ((g2 + g3) * s)) +
            ((cv * (s * s)) * lv + (g1 * s) * lv)) + lv * ((g2 + g3) * s)
        _ = (s * ((cv * (g2 + g3)) * (s * s)) +
             (s * ((cv * lv) * s) + s * ((g1 * (g2 + g3)) * s))) +
            (s * (lv * g1) + s * (lv * (g2 + g3))) := by
            have t1 : (cv * (s * s)) * ((g2 + g3) * s) = s * ((cv * (g2 + g3)) * (s * s)) := by
              rw [mul_mul_mul_comm cv (s * s) (g2 + g3) s, mul_comm (s * s) s,
                  mul_comm (cv * (g2 + g3)) (s * (s * s)), mul_assoc s (s * s) (cv * (g2 + g3)),
                  mul_comm (s * s) (cv * (g2 + g3))]
            have t2 : (g1 * s) * ((g2 + g3) * s) = s * ((g1 * (g2 + g3)) * s) := by
              rw [mul_mul_mul_comm g1 s (g2 + g3) s, mul_comm (g1 * (g2 + g3)) (s * s),
                  mul_assoc s s (g1 * (g2 + g3)), mul_comm s (g1 * (g2 + g3))]
            have t3 : (cv * (s * s)) * lv = s * ((cv * lv) * s) := by
              rw [mul_comm (cv * (s * s)) lv, ← mul_assoc lv cv (s * s), mul_comm lv cv,
                  ← mul_assoc (cv * lv) s s, mul_comm ((cv * lv) * s) s]
            have t4 : (g1 * s) * lv = s * (lv * g1) := by
              rw [mul_comm (g1 * s) lv, ← mul_assoc lv g1 s, mul_comm (lv * g1) s]
            have t5 : lv * ((g2 + g3) * s) = s * (lv * (g2 + g3)) := by
              rw [← mul_assoc lv (g2 + g3) s, mul_comm (lv * (g2 + g3)) s]
            rw [t1, t2, t3, t4, t5]
            rw [add_assoc (s * ((cv * (g2 + g3)) * (s * s))) (s * ((g1 * (g2 + g3)) * s)) _,
                ← add_assoc (s * ((g1 * (g2 + g3)) * s)) (s * ((cv * lv) * s)) (s * (lv * g1)),
                add_comm (s * ((g1 * (g2 + g3)) * s)) (s * ((cv * lv) * s)),
                ← add_assoc (s * ((cv * (g2 + g3)) * (s * s)))
                            (s * ((cv * lv) * s) + s * ((g1 * (g2 + g3)) * s)) (s * (lv * g1)),
                add_assoc _ (s * (lv * g1)) (s * (lv * (g2 + g3)))]
        _ = s * (((cv * (g2 + g3)) * (s * s) + (cv * lv + g1 * (g2 + g3)) * s) + lv * ((g1 + g2) + g3)) := by
            rw [← mul_add s ((cv * lv) * s) ((g1 * (g2 + g3)) * s), ← add_mul (cv * lv) (g1 * (g2 + g3)) s,
                ← mul_add s ((cv * (g2 + g3)) * (s * s)) _,
                ← mul_add s (lv * g1) (lv * (g2 + g3)), ← mul_add lv g1 (g2 + g3),
                add_assoc g1 g2 g3, ← mul_add s _ _]
    have hV3_cram : m168_biquadNum ZL s * V3 =
                    (g1 * ((g2 + g3) * s + lv) + lv * g2) * V1 := by
      apply eq_of_mul_right_cancel hsNe
      have hm1 := congrArg (fun z => A4 * z) hE3
      have hm2 := congrArg (fun z => lv * z) hE4
      dsimp only at hm1 hm2
      have hc : (A3 * A4 - sq lv) * V3 = (A4 * (g1 * s) + lv * (g2 * s)) * V1 := by
        unfold sq
        calc (A3 * A4 - lv * lv) * V3
          _ = A4 * (A3 * V3) - lv * (lv * V3) := by
              rw [sub_mul, mul_comm A3 A4, mul_assoc A4 A3 V3, mul_assoc lv lv V3]
          _ = (A4 * ((g1 * s) * V1) + A4 * (lv * V4)) - (lv * (A4 * V4) - lv * ((g2 * s) * V1)) := by
              rw [← hm1, mul_add]
              have hv : lv * (lv * V3) = lv * (A4 * V4) - lv * ((g2 * s) * V1) := by
                rw [← hm2, mul_add, add_comm (lv * ((g2 * s) * V1)), add_sub_cancel]
              rw [hv]
          _ = (A4 * (g1 * s) + lv * (g2 * s)) * V1 := by
              have hcancel : A4 * (lv * V4) = lv * (A4 * V4) := by
                rw [← mul_assoc, mul_comm A4 lv, mul_assoc]
              rw [hcancel, sub_eq_add_neg _ (lv * (A4 * V4) - _), neg_sub,
                  sub_eq_add_neg (lv * ((g2 * s) * V1)) (lv * (A4 * V4)),
                  add_comm (lv * ((g2 * s) * V1)) (-(lv * (A4 * V4))),
                  add_assoc (A4 * ((g1 * s) * V1)) (lv * (A4 * V4)) _,
                  ← add_assoc (lv * (A4 * V4)) (-(lv * (A4 * V4))) _,
                  add_neg_cancel, zero_add, ← mul_assoc A4 (g1 * s) V1, ← mul_assoc lv (g2 * s) V1, ← add_mul]
      rw [hDet] at hc
      calc (m168_biquadNum ZL s * V3) * s
        _ = (s * m168_biquadNum ZL s) * V3 := by
            rw [mul_comm (m168_biquadNum ZL s * V3) s, ← mul_assoc]
        _ = (A4 * (g1 * s) + lv * (g2 * s)) * V1 := hc
        _ = ((g1 * A4 + lv * g2) * V1) * s := by
            have hfac : A4 * (g1 * s) + lv * (g2 * s) = (g1 * A4 + lv * g2) * s := by
              rw [← mul_assoc A4 g1 s, mul_comm A4 g1, ← mul_assoc lv g2 s, ← add_mul (g1 * A4) (lv * g2) s]
            rw [hfac, mul_assoc (g1 * A4 + lv * g2) s V1, mul_comm s V1, ← mul_assoc]
    have hV4_cram : m168_biquadNum ZL s * V4 =
                    (g2 * ((cv * sq s + g1 * s) + lv) + lv * g1) * V1 := by
      apply eq_of_mul_right_cancel hsNe
      have hm1 := congrArg (fun z => A3 * z) hE4
      have hm2 := congrArg (fun z => lv * z) hE3
      dsimp only at hm1 hm2
      have hc : (A3 * A4 - sq lv) * V4 = (A3 * (g2 * s) + lv * (g1 * s)) * V1 := by
        unfold sq
        calc (A3 * A4 - lv * lv) * V4
          _ = A3 * (A4 * V4) - lv * (lv * V4) := by
              rw [sub_mul, mul_assoc A3 A4 V4, mul_assoc lv lv V4]
          _ = (A3 * ((g2 * s) * V1) + A3 * (lv * V3)) - (lv * (A3 * V3) - lv * ((g1 * s) * V1)) := by
              rw [← hm1, mul_add]
              have hv : lv * (lv * V4) = lv * (A3 * V3) - lv * ((g1 * s) * V1) := by
                rw [← hm2, mul_add, add_comm (lv * ((g1 * s) * V1)), add_sub_cancel]
              rw [hv]
          _ = (A3 * (g2 * s) + lv * (g1 * s)) * V1 := by
              have hcancel : A3 * (lv * V3) = lv * (A3 * V3) := by
                rw [← mul_assoc, mul_comm A3 lv, mul_assoc]
              rw [hcancel, sub_eq_add_neg _ (lv * (A3 * V3) - _), neg_sub,
                  sub_eq_add_neg (lv * ((g1 * s) * V1)) (lv * (A3 * V3)),
                  add_comm (lv * ((g1 * s) * V1)) (-(lv * (A3 * V3))),
                  add_assoc (A3 * ((g2 * s) * V1)) (lv * (A3 * V3)) _,
                  ← add_assoc (lv * (A3 * V3)) (-(lv * (A3 * V3))) _,
                  add_neg_cancel, zero_add, ← mul_assoc A3 (g2 * s) V1, ← mul_assoc lv (g1 * s) V1, ← add_mul]
      rw [hDet] at hc
      calc (m168_biquadNum ZL s * V4) * s
        _ = (s * m168_biquadNum ZL s) * V4 := by
            rw [mul_comm (m168_biquadNum ZL s * V4) s, ← mul_assoc]
        _ = (A3 * (g2 * s) + lv * (g1 * s)) * V1 := hc
        _ = ((g2 * A3 + lv * g1) * V1) * s := by
            have hfac : A3 * (g2 * s) + lv * (g1 * s) = (g2 * A3 + lv * g1) * s := by
              rw [← mul_assoc A3 g2 s, mul_comm A3 g2, ← mul_assoc lv g1 s, ← add_mul (g2 * A3) (lv * g1) s]
            rw [hfac, mul_assoc (g2 * A3 + lv * g1) s V1, mul_comm s V1, ← mul_assoc]
    calc m168_biquadDen ZL s * V1
      _ = ((m168_biquadNum ZL s * V1 - m168_biquadNum ZL s * V3) * g1) +
          ((m168_biquadNum ZL s * V1 - m168_biquadNum ZL s * V4) * g2) := by
          let R3 := g1 * ((g2 + g3) * s + lv) + lv * g2
          let R4 := g2 * ((cv * sq s + g1 * s) + lv) + lv * g1
          have hv3 : m168_biquadNum ZL s * V3 = R3 * V1 := hV3_cram
          have hv4 : m168_biquadNum ZL s * V4 = R4 * V1 := hV4_cram
          rw [hv3, hv4, ← sub_mul, ← sub_mul,
              mul_comm ((m168_biquadNum ZL s - R3) * V1) g1,
              mul_comm ((m168_biquadNum ZL s - R4) * V1) g2,
              ← mul_assoc g1 (m168_biquadNum ZL s - R3) V1,
              ← mul_assoc g2 (m168_biquadNum ZL s - R4) V1,
              ← add_mul]
          apply congrArg (fun z => z * V1)
          have p1 : m168_biquadNum ZL s - R3 =
                    ((cv * (g2 + g3)) * sq s + (cv * lv) * s) + lv * g3 := by
            unfold m168_biquadNum
            dsimp only [ZL, R3, m168_diagLBridgeBiquad]
            rw [mul_add g1 ((g2 + g3) * s) lv, ← mul_assoc g1 (g2 + g3) s,
                add_mul (cv * lv) (g1 * (g2 + g3)) s,
                mul_add lv (g1 + g2) g3, mul_add lv g1 g2]
            have hgrp : (((cv * (g2 + g3)) * sq s + ((cv * lv) * s + (g1 * (g2 + g3)) * s)) +
                         ((lv * g1 + lv * g2) + lv * g3)) =
                        (((cv * (g2 + g3)) * sq s + (cv * lv) * s) + lv * g3) +
                        (((g1 * (g2 + g3)) * s + g1 * lv) + lv * g2) := by
              rw [← add_assoc ((cv * (g2 + g3)) * sq s) ((cv * lv) * s) ((g1 * (g2 + g3)) * s),
                  mul_comm g1 lv,
                  add_assoc (((cv * (g2 + g3)) * sq s + (cv * lv) * s)) ((g1 * (g2 + g3)) * s) _,
                  ← add_assoc ((g1 * (g2 + g3)) * s) (lv * g1 + lv * g2) (lv * g3),
                  add_comm (((g1 * (g2 + g3)) * s + (lv * g1 + lv * g2))) (lv * g3),
                  ← add_assoc (((cv * (g2 + g3)) * sq s + (cv * lv) * s)) (lv * g3) _,
                  add_assoc ((g1 * (g2 + g3)) * s) (lv * g1) (lv * g2)]
            rw [hgrp, add_sub_cancel]
          have p2 : m168_biquadNum ZL s - R4 =
                    ((cv * g3) * sq s + ((cv * lv) + (g1 * g3)) * s) + lv * g3 := by
            unfold m168_biquadNum
            dsimp only [ZL, R4, m168_diagLBridgeBiquad]
            have hex1 : (cv * (g2 + g3)) * sq s = (cv * g2) * sq s + (cv * g3) * sq s := by
              rw [mul_add cv g2 g3, add_mul]
            have hex2 : (cv * lv + g1 * (g2 + g3)) * s =
                        ((cv * lv + g1 * g3) * s) + (g2 * (g1 * s)) := by
              rw [mul_add g1 g2 g3, add_comm (g1 * g2) (g1 * g3), ← add_assoc (cv * lv) (g1 * g3) (g1 * g2),
                  add_mul, ← mul_assoc g2 g1 s, mul_comm g2 g1]
            have hex3 : lv * ((g1 + g2) + g3) = lv * g3 + (g2 * lv + lv * g1) := by
              rw [mul_add lv (g1 + g2) g3, mul_add lv g1 g2, add_comm (lv * g1) (lv * g2),
                  mul_comm lv g2, add_comm _ (lv * g3)]
            have hex4 : g2 * ((cv * sq s + g1 * s) + lv) + lv * g1 =
                        ((cv * g2) * sq s + g2 * (g1 * s)) + (g2 * lv + lv * g1) := by
              rw [mul_add g2 _ lv, mul_add g2 (cv * sq s) (g1 * s),
                  ← mul_assoc g2 cv (sq s), mul_comm g2 cv, add_assoc]
            rw [hex1, hex2, hex3, hex4]
            have hgrp2 : (((cv * g2) * sq s + (cv * g3) * sq s) +
                          (((cv * lv + g1 * g3) * s) + g2 * (g1 * s))) +
                         (lv * g3 + (g2 * lv + lv * g1)) =
                         (((cv * g3) * sq s + (cv * lv + g1 * g3) * s) + lv * g3) +
                         (((cv * g2) * sq s + g2 * (g1 * s)) + (g2 * lv + lv * g1)) := by
              rw [add_comm ((cv * g2) * sq s) ((cv * g3) * sq s),
                  add_add_add_comm ((cv * g3) * sq s) ((cv * g2) * sq s) _ (g2 * (g1 * s)),
                  add_add_add_comm _ _ (lv * g3) _]
            rw [hgrp2, add_sub_cancel]
          rw [p1, p2]
          unfold m168_biquadDen
          dsimp only [ZL, m168_diagLBridgeBiquad]
          rw [mul_add g1, mul_add g1, mul_add g2, mul_add g2,
              add_add_add_comm,
              add_add_add_comm (g1 * ((cv * (g2 + g3)) * sq s)) (g1 * ((cv * lv) * s))
                               (g2 * ((cv * g3) * sq s)) (g2 * ((cv * lv + g1 * g3) * s))]
          have c2eq : g1 * ((cv * (g2 + g3)) * sq s) + g2 * ((cv * g3) * sq s) =
                      (cv * ((g1 * g2 + g1 * g3) + g2 * g3)) * sq s := by
            rw [← mul_assoc g1 (cv * (g2 + g3)) (sq s), ← mul_assoc g2 (cv * g3) (sq s), ← add_mul,
                ← mul_assoc g1 cv (g2 + g3), mul_comm g1 cv, mul_assoc cv g1 (g2 + g3),
                mul_add g1 g2 g3, ← mul_assoc g2 cv g3, mul_comm g2 cv, mul_assoc cv g2 g3, ← mul_add cv]
          have c1eq : g1 * ((cv * lv) * s) + g2 * ((cv * lv + g1 * g3) * s) =
                      ((cv * lv) * (g1 + g2) + (g1 * g2) * g3) * s := by
            rw [← mul_assoc g1 (cv * lv) s, ← mul_assoc g2 (cv * lv + g1 * g3) s, ← add_mul,
                mul_add g2 (cv * lv) (g1 * g3),
                ← add_assoc (g1 * (cv * lv)) (g2 * (cv * lv)) _, ← add_mul g1 g2 (cv * lv),
                mul_comm (g1 + g2) (cv * lv), ← mul_assoc g2 g1 g3, mul_comm g2 g1]
          have c0eq : g1 * (lv * g3) + g2 * (lv * g3) = (lv * g3) * (g1 + g2) := by
            rw [← add_mul g1 g2 (lv * g3), mul_comm (g1 + g2) (lv * g3)]
          rw [c2eq, c1eq, c0eq]
      _ = m168_biquadNum ZL s * Iin := by
          rw [← mul_sub, ← mul_sub, mul_assoc (m168_biquadNum ZL s) (V1 - V3) g1,
              mul_assoc (m168_biquadNum ZL s) (V1 - V4) g2, ← mul_add, ← hkin]

  have hSign : ZL.a2 * ZL.b0 - ZL.a0 * ZL.b2 < 0 := by
    have hId : ZL.a0 * ZL.b2 - ZL.a2 * ZL.b0 =
               (cv * lv) * (g1 * ((g1 * g2 + g1 * g3) + (sq g2 + 2 * (g2 * g3)))) := by
      unfold sq
      dsimp only [ZL, m168_diagLBridgeBiquad]
      have h2 : (2 : F) = 1 + 1 := rfl
      have hL : (lv * ((g1 + g2) + g3)) * (cv * ((g1 * g2 + g1 * g3) + g2 * g3)) =
                (cv * lv) * (((g1 + g2) + g3) * ((g1 * g2 + g1 * g3) + g2 * g3)) := by
        rw [mul_mul_mul_comm lv _ cv _, mul_comm lv cv]
      have hR : (cv * (g2 + g3)) * ((lv * g3) * (g1 + g2)) =
                (cv * lv) * ((g2 + g3) * (g3 * (g1 + g2))) := by
        rw [mul_assoc lv g3 (g1 + g2), mul_mul_mul_comm cv (g2 + g3) lv (g3 * (g1 + g2))]
      rw [hL, hR, ← mul_sub]
      apply congrArg (fun z => (cv * lv) * z)
      have hs1 : ((g1 + g2) + g3) * ((g1 * g2 + g1 * g3) + g2 * g3) =
                 g1 * ((g1 * g2 + g1 * g3) + g2 * g3) +
                 (g2 + g3) * (g1 * g2 + (g1 * g3 + g2 * g3)) := by
        rw [add_assoc g1 g2 g3, add_mul g1 (g2 + g3)]
        apply congrArg (fun z => g1 * ((g1 * g2 + g1 * g3) + g2 * g3) + (g2 + g3) * z)
        rw [add_assoc (g1 * g2) (g1 * g3) (g2 * g3)]
      have hs2 : (g2 + g3) * (g3 * (g1 + g2)) = (g2 + g3) * (g1 * g3 + g2 * g3) := by
        rw [mul_add g3 g1 g2, mul_comm g3 g1, mul_comm g3 g2]
      have hs3 : (g2 + g3) * (g1 * g2 + (g1 * g3 + g2 * g3)) - (g2 + g3) * (g1 * g3 + g2 * g3) =
                 g1 * (g2 * g2 + g2 * g3) := by
        rw [← mul_sub, add_sub_cancel, add_mul g2 g3 (g1 * g2),
            mul_comm g2 (g1 * g2), mul_assoc g1 g2 g2,
            mul_comm g3 (g1 * g2), mul_assoc g1 g2 g3, ← mul_add g1]
      rw [hs1, hs2]
      calc (g1 * ((g1 * g2 + g1 * g3) + g2 * g3) + (g2 + g3) * (g1 * g2 + (g1 * g3 + g2 * g3))) -
             (g2 + g3) * (g1 * g3 + g2 * g3)
        _ = g1 * ((g1 * g2 + g1 * g3) + g2 * g3) +
            ((g2 + g3) * (g1 * g2 + (g1 * g3 + g2 * g3)) - (g2 + g3) * (g1 * g3 + g2 * g3)) := by
            rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
        _ = g1 * ((g1 * g2 + g1 * g3) + (g2 * g2 + 2 * (g2 * g3))) := by
            rw [hs3, ← mul_add g1,
                add_assoc (g1 * g2 + g1 * g3) (g2 * g3) (g2 * g2 + g2 * g3),
                add_comm (g2 * g3) (g2 * g2 + g2 * g3),
                add_assoc (g2 * g2) (g2 * g3) (g2 * g3),
                h2, add_mul 1 1 (g2 * g3), one_mul]
    have hPosDiff : (0 : F) < ZL.a0 * ZL.b2 - ZL.a2 * ZL.b0 := by
      rw [hId]
      exact OrderedField.mul_pos (OrderedField.mul_pos hcv hlv)
        (OrderedField.mul_pos hg1
          (add_pos (add_pos (OrderedField.mul_pos hg1 hg2) (OrderedField.mul_pos hg1 hg3))
                   (add_pos (sq_pos_of_ne_zero (ne_of_gt hg2))
                            (OrderedField.mul_pos two_pos (OrderedField.mul_pos hg2 hg3)))))
    have hlt := OrderedField.add_lt_add_left hPosDiff (ZL.a2 * ZL.b0 - ZL.a0 * ZL.b2)
    rw [add_zero, ← neg_sub (ZL.a0 * ZL.b2) (ZL.a2 * ZL.b0), neg_add_cancel,
        neg_sub (ZL.a0 * ZL.b2) (ZL.a2 * ZL.b0)] at hlt
    exact hlt

  refine ⟨hs_kcl, hSign, fun ⟨k, hk, ha2, ha0, hb2, hb0⟩ => ?_⟩
  have hZ6_pos : (0 : F) < ZL.a2 * ZL.b0 - ZL.a0 * ZL.b2 := by
    rw [ha2, hb0, ha0, hb2,
        mul_mul_mul_comm k Z6.a2 k Z6.b0,
        mul_mul_mul_comm k Z6.a0 k Z6.b2, ← mul_sub]
    have h45 : Z6.a2 * Z6.b0 - Z6.a0 * Z6.b2 = m168_natF 45 := by
      dsimp only [Z6, m168_Z6]
      rw [← m168_natF_mul 11 9, ← m168_natF_mul 9 6]
      exact m168_natF_sub_of_add (rfl : 54 + 45 = 99)
    rw [h45]
    exact OrderedField.mul_pos (OrderedField.mul_pos hk hk) (m168_natF_succ_pos 44)
  exact OrderedField.lt_irrefl 0 (OrderedField.lt_trans hZ6_pos hSign)

-- ============================================================================
-- REFLECTIVE AST COMBINATORS & ZERO-AXIOM NAT DESCENT NON-SQUARE ENGINE
-- ============================================================================

private def m168_uConst (n : Nat) : List m168_SInt := [⟨n, 0⟩]
private def m168_uVar : List m168_SInt := [⟨0, 0⟩, ⟨1, 0⟩]
private def m168_uSub (p q : List m168_SInt) : List m168_SInt :=
  m168_uAdd p (m168_uScale ⟨0, 1⟩ q)

private theorem m168_uEval_const {F : Type u} [OrderedField F] (n : Nat) (x : F) :
    m168_uEval (m168_uConst n) x = m168_natF n := by
  show m168_sEval ⟨n, 0⟩ + x * 0 = m168_natF n
  rw [m168_sEval_pos n, mul_zero, add_zero]

private theorem m168_uEval_var {F : Type u} [OrderedField F] (x : F) :
    m168_uEval m168_uVar x = x := by
  show m168_sEval ⟨0, 0⟩ + x * (m168_sEval ⟨1, 0⟩ + x * 0) = x
  rw [m168_sEval_pos 0, m168_sEval_pos 1]
  have hz : (m168_natF 0 : F) = 0 := rfl
  have ho : (m168_natF 1 : F) = 1 := zero_add 1
  rw [hz, ho, mul_zero, add_zero, mul_one, zero_add]

private theorem m168_uEval_sub {F : Type u} [OrderedField F] (p q : List m168_SInt) (x : F) :
    m168_uEval (m168_uSub p q) x = m168_uEval p x - m168_uEval q x := by
  unfold m168_uSub
  rw [m168_uEval_add, m168_uEval_scale, m168_sEval_neg 1]
  have ho : (m168_natF 1 : F) = 1 := zero_add 1
  rw [ho, neg_mul, one_mul, ← sub_eq_add_neg]

private def m168_bConst (n : Nat) : List (List m168_SInt) := [[⟨n, 0⟩]]
private def m168_bVarX : List (List m168_SInt) := [[], [⟨1, 0⟩]]
private def m168_bVarY : List (List m168_SInt) := [[⟨0, 0⟩, ⟨1, 0⟩]]
private def m168_bSub (p q : List (List m168_SInt)) : List (List m168_SInt) :=
  m168_bAdd p (m168_bScaleRow [⟨0, 1⟩] q)

private theorem m168_bEval_const {F : Type u} [OrderedField F] (n : Nat) (x y : F) :
    m168_bEval (m168_bConst n) x y = m168_natF n := by
  show m168_uEval (m168_uConst n) y + x * 0 = m168_natF n
  rw [m168_uEval_const n y, mul_zero, add_zero]

private theorem m168_bEval_varX {F : Type u} [OrderedField F] (x y : F) :
    m168_bEval m168_bVarX x y = x := by
  show (0 : F) + x * (m168_uEval (m168_uConst 1) y + x * 0) = x
  rw [m168_uEval_const 1 y]
  have ho : (m168_natF 1 : F) = 1 := zero_add 1
  rw [ho, mul_zero, add_zero, mul_one, zero_add]

private theorem m168_bEval_varY {F : Type u} [OrderedField F] (x y : F) :
    m168_bEval m168_bVarY x y = y := by
  show m168_uEval m168_uVar y + x * 0 = y
  rw [m168_uEval_var y, mul_zero, add_zero]

private theorem m168_bEval_sub {F : Type u} [OrderedField F]
    (p q : List (List m168_SInt)) (x y : F) :
    m168_bEval (m168_bSub p q) x y = m168_bEval p x y - m168_bEval q x y := by
  unfold m168_bSub
  rw [m168_bEval_add, m168_bEval_scaleRow]
  have hm1 : (m168_uEval [⟨0, 1⟩] y : F) = -(1 : F) := by
    show m168_sEval ⟨0, 1⟩ + y * 0 = -(1 : F)
    rw [m168_sEval_neg 1, mul_zero, add_zero]
    have ho : (m168_natF 1 : F) = 1 := zero_add 1
    rw [ho]
  rw [hm1, neg_mul, one_mul, ← sub_eq_add_neg]

private theorem m168_nat_le_trans : ∀ {a b c : Nat}, a ≤ b → b ≤ c → a ≤ c
  | _, _, _, h1, Nat.le.refl => h1
  | _, _, _, h1, Nat.le.step h2 => Nat.le.step (m168_nat_le_trans h1 h2)

private theorem m168_nat_zero_le : ∀ (n : Nat), 0 ≤ n
  | 0 => Nat.le.refl
  | n + 1 => Nat.le.step (m168_nat_zero_le n)

private theorem m168_nat_eq_zero_of_le_zero : ∀ {n : Nat}, n ≤ 0 → n = 0
  | 0, _ => rfl
  | Nat.succ _, h => False.elim (not_succ_le_zero h)

private theorem m168_nat_pred_le_of_le_succ : ∀ {q fuel : Nat}, q ≤ Nat.succ fuel → Nat.pred q ≤ fuel
  | 0, fuel, _ => m168_nat_zero_le fuel
  | Nat.succ _, _, h => pred_le_pred h

private def m168_rem2 : Nat → Nat
  | 0 => 0 | 1 => 1 | n + 2 => m168_rem2 n

private def m168_quo2 : Nat → Nat
  | 0 => 0 | 1 => 0 | n + 2 => m168_quo2 n + 1

private theorem m168_nat_add_assoc_r (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (m168_nat_add_assoc_r a b c)

private theorem m168_rem2_add2 (a : Nat) : ∀ (k : Nat), m168_rem2 (a + 2 * k) = m168_rem2 a
  | 0 => rfl
  | k + 1 => by
      have h1 : a + 2 * (k + 1) = (a + 2 * k) + 2 := (m168_nat_add_assoc_r a (2 * k) 2).symm
      rw [h1]
      exact m168_rem2_add2 a k

private theorem m168_div2_eq : ∀ (n : Nat),
    n = m168_rem2 n + 2 * m168_quo2 n ∧ (m168_rem2 n = 0 ∨ m168_rem2 n = 1)
  | 0 => ⟨rfl, Or.inl rfl⟩
  | 1 => ⟨rfl, Or.inr rfl⟩
  | n + 2 => by
      have ⟨heq, hr⟩ := m168_div2_eq n
      refine ⟨?_, hr⟩
      show n + 2 = m168_rem2 n + (2 * m168_quo2 n + 2)
      rw [← m168_nat_add_assoc_r (m168_rem2 n) (2 * m168_quo2 n) 2, ← heq]

private theorem m168_quo2_le_pred : ∀ (n : Nat), n ≠ 0 → m168_quo2 n ≤ Nat.pred n
  | 0, h => False.elim (h rfl)
  | 1, _ => Nat.le.refl
  | 2, _ => Nat.le.refl
  | 3, _ => Nat.le.step Nat.le.refl
  | n + 4, _ => by
      have ih := m168_quo2_le_pred (n + 2) (fun h => Nat.noConfusion h)
      show m168_quo2 (n + 2) + 1 ≤ n + 3
      exact Nat.le.step (Nat.succ_le_succ ih)

private def m168_rem3 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | n + 3 => m168_rem3 n

private def m168_quo3 : Nat → Nat
  | 0 => 0 | 1 => 0 | 2 => 0 | n + 3 => m168_quo3 n + 1

private theorem m168_rem3_add3 (a : Nat) : ∀ (k : Nat), m168_rem3 (a + 3 * k) = m168_rem3 a
  | 0 => rfl
  | k + 1 => by
      have h1 : a + 3 * (k + 1) = (a + 3 * k) + 3 := (m168_nat_add_assoc_r a (3 * k) 3).symm
      rw [h1]
      exact m168_rem3_add3 a k

private theorem m168_div3_eq : ∀ (n : Nat),
    n = m168_rem3 n + 3 * m168_quo3 n ∧ (m168_rem3 n = 0 ∨ m168_rem3 n = 1 ∨ m168_rem3 n = 2)
  | 0 => ⟨rfl, Or.inl rfl⟩
  | 1 => ⟨rfl, Or.inr (Or.inl rfl)⟩
  | 2 => ⟨rfl, Or.inr (Or.inr rfl)⟩
  | n + 3 => by
      have ⟨heq, hr⟩ := m168_div3_eq n
      refine ⟨?_, hr⟩
      show n + 3 = m168_rem3 n + (3 * m168_quo3 n + 3)
      rw [← m168_nat_add_assoc_r (m168_rem3 n) (3 * m168_quo3 n) 3, ← heq]

private theorem m168_quo3_le_pred : ∀ (n : Nat), n ≠ 0 → m168_quo3 n ≤ Nat.pred n
  | 0, h => False.elim (h rfl)
  | 1, _ => Nat.le.refl
  | 2, _ => Nat.le.step Nat.le.refl
  | 3, _ => Nat.le.step Nat.le.refl
  | n + 4, _ => by
      have ih := m168_quo3_le_pred (n + 1) (fun h => Nat.noConfusion h)
      show m168_quo3 (n + 1) + 1 ≤ n + 3
      exact Nat.le.step (Nat.le.step (Nat.succ_le_succ ih))

private def m168_rem5 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | n + 5 => m168_rem5 n

private def m168_quo5 : Nat → Nat
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | n + 5 => m168_quo5 n + 1

private theorem m168_rem5_add5 (a : Nat) : ∀ (k : Nat), m168_rem5 (a + 5 * k) = m168_rem5 a
  | 0 => rfl
  | k + 1 => by
      have h1 : a + 5 * (k + 1) = (a + 5 * k) + 5 := (m168_nat_add_assoc_r a (5 * k) 5).symm
      rw [h1]
      exact m168_rem5_add5 a k

private theorem m168_div5_eq : ∀ (n : Nat),
    n = m168_rem5 n + 5 * m168_quo5 n ∧
    (m168_rem5 n = 0 ∨ m168_rem5 n = 1 ∨ m168_rem5 n = 2 ∨ m168_rem5 n = 3 ∨ m168_rem5 n = 4)
  | 0 => ⟨rfl, Or.inl rfl⟩
  | 1 => ⟨rfl, Or.inr (Or.inl rfl)⟩
  | 2 => ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  | 3 => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  | 4 => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  | n + 5 => by
      have ⟨heq, hr⟩ := m168_div5_eq n
      refine ⟨?_, hr⟩
      show n + 5 = m168_rem5 n + (5 * m168_quo5 n + 5)
      rw [← m168_nat_add_assoc_r (m168_rem5 n) (5 * m168_quo5 n) 5, ← heq]

private theorem m168_quo5_le_pred : ∀ (n : Nat), n ≠ 0 → m168_quo5 n ≤ Nat.pred n
  | 0, h => False.elim (h rfl)
  | 1, _ => Nat.le.refl
  | 2, _ => Nat.le.step Nat.le.refl
  | 3, _ => Nat.le.step (Nat.le.step Nat.le.refl)
  | 4, _ => Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl))
  | 5, _ => Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl))
  | n + 6, _ => by
      have ih := m168_quo5_le_pred (n + 1) (fun h => Nat.noConfusion h)
      show m168_quo5 (n + 1) + 1 ≤ n + 5
      exact Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.succ_le_succ ih))))

private theorem m168_nat_mul_cancel_left {F : Type u} [OrderedField F]
    {k a b : Nat} (hk : (0 : F) < m168_natF k) (h : k * a = k * b) : a = b := by
  apply m168_natF_eq_iff (F := F)
  have hF : (m168_natF (k * a) : F) = m168_natF (k * b) := congrArg (m168_natF (F := F)) h
  rw [m168_natF_mul, m168_natF_mul, mul_comm (m168_natF k) (m168_natF a),
      mul_comm (m168_natF k) (m168_natF b)] at hF
  exact eq_of_mul_right_cancel (ne_of_gt hk) hF

private theorem m168_nat_weighted_sq_mod {F : Type u} [OrderedField F]
    (c m r q : Nat) :
    c * ((r + m * q) * (r + m * q)) = c * (r * r) + m * (c * (2 * (r * q) + m * (q * q))) := by
  apply m168_natF_eq_iff (F := F)
  rw [m168_natF_mul c _, m168_natF_mul (r + m * q) _, m168_natF_add r _, m168_natF_mul m q,
      m168_natF_add (c * (r * r)) _, m168_natF_mul c (r * r), m168_natF_mul r r,
      m168_natF_mul m _, m168_natF_mul c _, m168_natF_add (2 * (r * q)) _,
      m168_natF_mul 2 _, m168_natF_mul r q, m168_natF_mul m (q * q), m168_natF_mul q q]
  let C : F := m168_natF c
  let M : F := m168_natF m
  let R : F := m168_natF r
  let Q : F := m168_natF q
  show C * ((R + M * Q) * (R + M * Q)) =
       C * (R * R) + M * (C * (m168_natF 2 * (R * Q) + M * (Q * Q)))
  have h2 : (m168_natF 2 : F) = 1 + 1 := by show ((0 : F) + 1) + 1 = 1 + 1; rw [zero_add]
  rw [add_mul R (M * Q), mul_add R R (M * Q), mul_add (M * Q) R (M * Q),
      mul_comm (M * Q) R, ← mul_assoc R M Q, mul_comm R M, mul_assoc M R Q,
      mul_mul_mul_comm M Q M Q,
      ← add_assoc (R * R + M * (R * Q)) (M * (R * Q)) ((M * M) * (Q * Q)),
      add_assoc (R * R) (M * (R * Q)) (M * (R * Q)), ← mul_add M (R * Q) (R * Q),
      h2, add_mul (1 : F) 1 (R * Q), one_mul,
      add_assoc (R * R) (M * (R * Q + R * Q)) ((M * M) * (Q * Q)),
      mul_assoc M M (Q * Q), ← mul_add M (R * Q + R * Q) (M * (Q * Q)),
      mul_add C (R * R) _, ← mul_assoc C M _, mul_comm C M, mul_assoc M C _]

private theorem m168_nat_scale_sq {F : Type u} [OrderedField F] (m a : Nat) :
    (0 + m * a) * (0 + m * a) = m * (m * (a * a)) := by
  have h := m168_nat_weighted_sq_mod (F := F) 1 m 0 a
  apply m168_nat_mul_cancel_left (F := F) (m168_natF_succ_pos 0)
  rw [h]
  apply m168_natF_eq_iff (F := F)
  rw [m168_natF_add (1 * (0 * 0)) _, m168_natF_mul 1 (0 * 0), m168_natF_mul 0 0,
      m168_natF_mul m _, m168_natF_mul 1 _, m168_natF_add (2 * (0 * a)) _,
      m168_natF_mul 2 _, m168_natF_mul 0 a, m168_natF_mul m (a * a),
      m168_natF_mul 1 (m * (m * (a * a))), m168_natF_mul m (m * (a * a))]
  have hz : (m168_natF 0 : F) = 0 := rfl
  have ho : (m168_natF 1 : F) = 1 := zero_add 1
  rw [hz, ho, mul_zero, mul_zero, zero_add, one_mul, zero_mul, mul_zero, zero_add,
      one_mul, m168_natF_mul m (a * a)]

private theorem m168_nat_mul_assoc {F : Type u} [OrderedField F] (a b c : Nat) :
    (a * b) * c = a * (b * c) := by
  apply m168_natF_eq_iff (F := F)
  rw [m168_natF_mul (a * b) c, m168_natF_mul a b, m168_natF_mul a (b * c), m168_natF_mul b c, mul_assoc]

private theorem m168_nat_mul_comm {F : Type u} [OrderedField F] (a b : Nat) :
    a * b = b * a := by
  apply m168_natF_eq_iff (F := F)
  rw [m168_natF_mul a b, m168_natF_mul b a, mul_comm]

private theorem m168_nat_one_mul {F : Type u} [OrderedField F] (a : Nat) : 1 * a = a := by
  apply m168_natF_eq_iff (F := F)
  rw [m168_natF_mul 1 a]
  have ho : (m168_natF 1 : F) = 1 := zero_add 1
  rw [ho, one_mul]

private theorem m168_nat_zero_add_id {F : Type u} [OrderedField F] (a : Nat) : 0 + a = a := by
  apply m168_natF_eq_iff (F := F)
  rw [m168_natF_add 0 a]
  have hz : (m168_natF 0 : F) = 0 := rfl
  rw [hz, zero_add]

private theorem m168_no_sq_2k_fuel {F : Type u} [OrderedField F] {k : Nat}
    (hk : m168_rem2 k = 1) :
    ∀ (fuel : Nat) {p q : Nat}, q ≤ fuel → q ≠ 0 → p * p ≠ (2 * k) * (q * q)
  | 0, _, q, hle, hq, _ => False.elim (hq (m168_nat_eq_zero_of_le_zero hle))
  | Nat.succ fuel, p, q, hle, hq, heq => by
      have ⟨hp_eq, hp_r⟩ := m168_div2_eq p
      have h_rhs2 : (2 * k) * (q * q) = 0 + 2 * (k * (q * q)) := by
        rw [m168_nat_mul_assoc (F := F) 2 k (q * q), m168_nat_zero_add_id (F := F)]
      have hp_mod : m168_rem2 (p * p) = 0 := by
        rw [heq, h_rhs2, m168_rem2_add2]; rfl
      have hp_r0 : m168_rem2 p = 0 := by
        cases hp_r with
        | inl h0 => exact h0
        | inr h1 =>
            have hw := m168_nat_weighted_sq_mod (F := F) 1 2 (m168_rem2 p) (m168_quo2 p)
            rw [← hp_eq, m168_nat_one_mul (F := F), h1] at hw
            rw [hw, m168_rem2_add2] at hp_mod
            cases hp_mod
      let p' := m168_quo2 p
      have hp2 : p * p = 2 * (2 * (p' * p')) := by
        have hp0 : p = 0 + 2 * p' := by rw [← hp_r0]; exact hp_eq
        calc p * p = (0 + 2 * p') * (0 + 2 * p') := congrArg (fun z => z * z) hp0
          _ = 2 * (2 * (p' * p')) := m168_nat_scale_sq (F := F) 2 p'
      have h_mid : 2 * (p' * p') = k * (q * q) := by
        apply m168_nat_mul_cancel_left (F := F) (m168_natF_succ_pos 1)
        calc 2 * (2 * (p' * p')) = p * p := hp2.symm
          _ = (2 * k) * (q * q) := heq
          _ = 2 * (k * (q * q)) := m168_nat_mul_assoc (F := F) 2 k (q * q)
      have ⟨hq_eq, hq_r⟩ := m168_div2_eq q
      have hq_r0 : m168_rem2 q = 0 := by
        cases hq_r with
        | inl h0 => exact h0
        | inr h1 =>
            have hw := m168_nat_weighted_sq_mod (F := F) k 2 (m168_rem2 q) (m168_quo2 q)
            rw [← hq_eq, ← h_mid, h1] at hw
            have hm := congrArg m168_rem2 hw
            rw [← m168_nat_zero_add_id (F := F) (2 * (p' * p')), m168_rem2_add2,
                m168_rem2_add2, m168_nat_mul_comm (F := F) k 1, m168_nat_one_mul (F := F), hk] at hm
            cases hm
      let q' := m168_quo2 q
      have hq0 : q = 0 + 2 * q' := by rw [← hq_r0]; exact hq_eq
      have hq'_ne : q' ≠ 0 := fun hz => by rw [hz] at hq0; exact hq hq0
      have hq'_le : q' ≤ fuel :=
        m168_nat_le_trans (m168_quo2_le_pred q hq) (m168_nat_pred_le_of_le_succ hle)
      have hdesc : p' * p' = (2 * k) * (q' * q') := by
        apply m168_nat_mul_cancel_left (F := F) (m168_natF_succ_pos 1)
        calc 2 * (p' * p') = k * (q * q) := h_mid
          _ = k * ((0 + 2 * q') * (0 + 2 * q')) := congrArg (fun z => k * (z * z)) hq0
          _ = k * (2 * (2 * (q' * q'))) := congrArg (fun z => k * z) (m168_nat_scale_sq (F := F) 2 q')
          _ = 2 * ((2 * k) * (q' * q')) := by
              rw [← m168_nat_mul_assoc (F := F) k 2 _, m168_nat_mul_comm (F := F) k 2,
                  m168_nat_mul_assoc (F := F) 2 k _, ← m168_nat_mul_assoc (F := F) k 2 _,
                  m168_nat_mul_comm (F := F) k 2]
      exact m168_no_sq_2k_fuel (F := F) hk fuel hq'_le hq'_ne hdesc

private theorem m168_no_sq_3k_fuel {F : Type u} [OrderedField F] {k : Nat}
    (hk1 : m168_rem3 (k * 1) ≠ 0) (hk4 : m168_rem3 (k * 4) ≠ 0) :
    ∀ (fuel : Nat) {p q : Nat}, q ≤ fuel → q ≠ 0 → p * p ≠ (3 * k) * (q * q)
  | 0, _, q, hle, hq, _ => False.elim (hq (m168_nat_eq_zero_of_le_zero hle))
  | Nat.succ fuel, p, q, hle, hq, heq => by
      have ⟨hp_eq, hp_r⟩ := m168_div3_eq p
      have h_rhs3 : (3 * k) * (q * q) = 0 + 3 * (k * (q * q)) := by
        rw [m168_nat_mul_assoc (F := F) 3 k (q * q), m168_nat_zero_add_id (F := F)]
      have hp_mod : m168_rem3 (p * p) = 0 := by
        rw [heq, h_rhs3, m168_rem3_add3]; rfl
      have hp_r0 : m168_rem3 p = 0 := by
        cases hp_r with
        | inl h0 => exact h0
        | inr hr12 =>
            have hw := m168_nat_weighted_sq_mod (F := F) 1 3 (m168_rem3 p) (m168_quo3 p)
            rw [← hp_eq, m168_nat_one_mul (F := F)] at hw
            cases hr12 with
            | inl h1 => rw [h1] at hw; rw [hw, m168_rem3_add3] at hp_mod; cases hp_mod
            | inr h2 => rw [h2] at hw; rw [hw, m168_rem3_add3] at hp_mod; cases hp_mod
      let p' := m168_quo3 p
      have hp3 : p * p = 3 * (3 * (p' * p')) := by
        have hp0 : p = 0 + 3 * p' := by rw [← hp_r0]; exact hp_eq
        calc p * p = (0 + 3 * p') * (0 + 3 * p') := congrArg (fun z => z * z) hp0
          _ = 3 * (3 * (p' * p')) := m168_nat_scale_sq (F := F) 3 p'
      have h_mid : 3 * (p' * p') = k * (q * q) := by
        apply m168_nat_mul_cancel_left (F := F) (m168_natF_succ_pos 2)
        calc 3 * (3 * (p' * p')) = p * p := hp3.symm
          _ = (3 * k) * (q * q) := heq
          _ = 3 * (k * (q * q)) := m168_nat_mul_assoc (F := F) 3 k (q * q)
      have ⟨hq_eq, hq_r⟩ := m168_div3_eq q
      have hq_r0 : m168_rem3 q = 0 := by
        cases hq_r with
        | inl h0 => exact h0
        | inr hr12 =>
            have hw := m168_nat_weighted_sq_mod (F := F) k 3 (m168_rem3 q) (m168_quo3 q)
            rw [← hq_eq, ← h_mid] at hw
            have hm := congrArg m168_rem3 hw
            rw [← m168_nat_zero_add_id (F := F) (3 * (p' * p')), m168_rem3_add3, m168_rem3_add3] at hm
            cases hr12 with
            | inl h1 => rw [h1] at hm; exact False.elim (hk1 hm.symm)
            | inr h2 => rw [h2] at hm; exact False.elim (hk4 hm.symm)
      let q' := m168_quo3 q
      have hq0 : q = 0 + 3 * q' := by rw [← hq_r0]; exact hq_eq
      have hq'_ne : q' ≠ 0 := fun hz => by rw [hz] at hq0; exact hq hq0
      have hq'_le : q' ≤ fuel :=
        m168_nat_le_trans (m168_quo3_le_pred q hq) (m168_nat_pred_le_of_le_succ hle)
      have hdesc : p' * p' = (3 * k) * (q' * q') := by
        apply m168_nat_mul_cancel_left (F := F) (m168_natF_succ_pos 2)
        calc 3 * (p' * p') = k * (q * q) := h_mid
          _ = k * ((0 + 3 * q') * (0 + 3 * q')) := congrArg (fun z => k * (z * z)) hq0
          _ = k * (3 * (3 * (q' * q'))) := congrArg (fun z => k * z) (m168_nat_scale_sq (F := F) 3 q')
          _ = 3 * ((3 * k) * (q' * q')) := by
              rw [← m168_nat_mul_assoc (F := F) k 3 _, m168_nat_mul_comm (F := F) k 3,
                  m168_nat_mul_assoc (F := F) 3 k _, ← m168_nat_mul_assoc (F := F) k 3 _,
                  m168_nat_mul_comm (F := F) k 3]
      exact m168_no_sq_3k_fuel (F := F) hk1 hk4 fuel hq'_le hq'_ne hdesc

private theorem m168_no_sq_5_fuel {F : Type u} [OrderedField F] :
    ∀ (fuel : Nat) {p q : Nat}, q ≤ fuel → q ≠ 0 → p * p ≠ 5 * (q * q)
  | 0, _, q, hle, hq, _ => False.elim (hq (m168_nat_eq_zero_of_le_zero hle))
  | Nat.succ fuel, p, q, hle, hq, heq => by
      have ⟨hp_eq, hp_r⟩ := m168_div5_eq p
      have h_rhs5 : 5 * (q * q) = 0 + 5 * (q * q) := (m168_nat_zero_add_id (F := F) _).symm
      have hp_mod : m168_rem5 (p * p) = 0 := by
        rw [heq, h_rhs5, m168_rem5_add5]; rfl
      have hp_r0 : m168_rem5 p = 0 := by
        have hw := m168_nat_weighted_sq_mod (F := F) 1 5 (m168_rem5 p) (m168_quo5 p)
        rw [← hp_eq, m168_nat_one_mul (F := F)] at hw
        cases hp_r with
        | inl h0 => exact h0
        | inr hr =>
            cases hr with
            | inl h1 => rw [h1] at hw; rw [hw, m168_rem5_add5] at hp_mod; cases hp_mod
            | inr hr =>
                cases hr with
                | inl h2 => rw [h2] at hw; rw [hw, m168_rem5_add5] at hp_mod; cases hp_mod
                | inr hr =>
                    cases hr with
                    | inl h3 => rw [h3] at hw; rw [hw, m168_rem5_add5] at hp_mod; cases hp_mod
                    | inr h4 => rw [h4] at hw; rw [hw, m168_rem5_add5] at hp_mod; cases hp_mod
      let p' := m168_quo5 p
      have hp5 : p * p = 5 * (5 * (p' * p')) := by
        have hp0 : p = 0 + 5 * p' := by rw [← hp_r0]; exact hp_eq
        calc p * p = (0 + 5 * p') * (0 + 5 * p') := congrArg (fun z => z * z) hp0
          _ = 5 * (5 * (p' * p')) := m168_nat_scale_sq (F := F) 5 p'
      have h_mid : 5 * (p' * p') = q * q := by
        apply m168_nat_mul_cancel_left (F := F) (m168_natF_succ_pos 4)
        rw [← hp5, heq]
      have ⟨hq_eq, hq_r⟩ := m168_div5_eq q
      have hq_r0 : m168_rem5 q = 0 := by
        have hw := m168_nat_weighted_sq_mod (F := F) 1 5 (m168_rem5 q) (m168_quo5 q)
        rw [← hq_eq, m168_nat_one_mul (F := F), ← h_mid] at hw
        have hm := congrArg m168_rem5 hw
        rw [← m168_nat_zero_add_id (F := F) (5 * (p' * p')), m168_rem5_add5, m168_rem5_add5] at hm
        cases hq_r with
        | inl h0 => exact h0
        | inr hr =>
            cases hr with
            | inl h1 => rw [h1] at hm; cases hm
            | inr hr =>
                cases hr with
                | inl h2 => rw [h2] at hm; cases hm
                | inr hr =>
                    cases hr with
                    | inl h3 => rw [h3] at hm; cases hm
                    | inr h4 => rw [h4] at hm; cases hm
      let q' := m168_quo5 q
      have hq0 : q = 0 + 5 * q' := by rw [← hq_r0]; exact hq_eq
      have hq'_ne : q' ≠ 0 := fun hz => by rw [hz] at hq0; exact hq hq0
      have hq'_le : q' ≤ fuel :=
        m168_nat_le_trans (m168_quo5_le_pred q hq) (m168_nat_pred_le_of_le_succ hle)
      have hdesc : p' * p' = 5 * (q' * q') := by
        apply m168_nat_mul_cancel_left (F := F) (m168_natF_succ_pos 4)
        calc 5 * (p' * p') = q * q := h_mid
          _ = (0 + 5 * q') * (0 + 5 * q') := congrArg (fun z => z * z) hq0
          _ = 5 * (5 * (q' * q')) := m168_nat_scale_sq (F := F) 5 q'
      exact m168_no_sq_5_fuel (F := F) fuel hq'_le hq'_ne hdesc

private theorem m168_sEval_rational_no_sq {F : Type u} [OrderedField F]
    {d : Nat} (hnat : ∀ {p q : Nat}, q ≠ 0 → p * p ≠ d * (q * q))
    (num : m168_SInt) (den : Nat) (hden : den ≠ 0) :
    sq ((m168_sEval num : F) / m168_natF den) ≠ m168_natF d := by
  intro heq
  have hdenPos : (0 : F) < m168_natF den := by
    cases den with
    | zero => exact False.elim (hden rfl)
    | succ k => exact m168_natF_succ_pos k
  have hdenNe : (m168_natF den : F) ≠ 0 := ne_of_gt hdenPos
  have hclr : sq (m168_sEval num : F) = m168_natF d * sq (m168_natF den : F) := by
    have hm := congrArg (fun z => z * sq (m168_natF den : F)) heq
    dsimp only at hm
    have hL : sq ((m168_sEval num : F) / m168_natF den) * sq (m168_natF den : F) =
              sq (m168_sEval num : F) := by
      unfold sq
      rw [mul_mul_mul_comm, div_mul_cancel _ hdenNe]
    rw [hL] at hm
    exact hm
  have hdiff : ∀ (a b : Nat), (∃ c : Nat, a = b + c) ∨ (∃ c : Nat, b = a + c) := by
    intro a
    induction a with
    | zero =>
        intro b
        exact Or.inr ⟨b, (m168_nat_zero_add_id (F := F) b).symm⟩
    | succ a ih =>
        intro b
        cases b with
        | zero =>
            exact Or.inl ⟨Nat.succ a, (m168_nat_zero_add_id (F := F) (Nat.succ a)).symm⟩
        | succ b =>
            cases ih b with
            | inl hl =>
                rcases hl with ⟨c, hc⟩
                refine Or.inl ⟨c, ?_⟩
                calc Nat.succ a = Nat.succ (b + c) := congrArg Nat.succ hc
                  _ = Nat.succ b + c := by
                      apply m168_natF_eq_iff (F := F)
                      have hs1 : (m168_natF (Nat.succ (b + c)) : F) = m168_natF (b + c) + 1 := rfl
                      have hs2 : (m168_natF (Nat.succ b) : F) = m168_natF b + 1 := rfl
                      rw [hs1, m168_natF_add, m168_natF_add, hs2,
                          add_assoc (m168_natF b) 1 (m168_natF c),
                          add_comm (1 : F) (m168_natF c), ← add_assoc]
            | inr hr =>
                rcases hr with ⟨c, hc⟩
                refine Or.inr ⟨c, ?_⟩
                calc Nat.succ b = Nat.succ (a + c) := congrArg Nat.succ hc
                  _ = Nat.succ a + c := by
                      apply m168_natF_eq_iff (F := F)
                      have hs1 : (m168_natF (Nat.succ (a + c)) : F) = m168_natF (a + c) + 1 := rfl
                      have hs2 : (m168_natF (Nat.succ a) : F) = m168_natF a + 1 := rfl
                      rw [hs1, m168_natF_add, m168_natF_add, hs2,
                          add_assoc (m168_natF a) 1 (m168_natF c),
                          add_comm (1 : F) (m168_natF c), ← add_assoc]
  cases hdiff num.pos num.neg with
  | inl hl =>
      rcases hl with ⟨c, hc⟩
      have hs : (m168_sEval num : F) = m168_natF c := by
        unfold m168_sEval
        exact m168_natF_sub_of_add hc.symm
      rw [hs] at hclr
      unfold sq at hclr
      rw [← m168_natF_mul c c, ← m168_natF_mul den den, ← m168_natF_mul d (den * den)] at hclr
      exact hnat hden (m168_natF_eq_iff hclr)
  | inr hr =>
      rcases hr with ⟨c, hc⟩
      have hs : (m168_sEval num : F) = -(m168_natF c) := by
        unfold m168_sEval
        rw [← neg_sub (m168_natF num.neg) (m168_natF num.pos), m168_natF_sub_of_add hc.symm]
      rw [hs] at hclr
      unfold sq at hclr
      rw [neg_mul_neg, ← m168_natF_mul c c, ← m168_natF_mul den den, ← m168_natF_mul d (den * den)] at hclr
      exact hnat hden (m168_natF_eq_iff hclr)

-- ============================================================================
-- THEOREM 6: DIAGONAL-CAPACITOR 5-ELEMENT K4 QUARTIC GALOIS OBSTRUCTION & WITNESS
-- ============================================================================
/-- **Theorem 6 (`m168_diagonal_capacitor_bridge_quartic_galois_obstruction`)**:
    1. Raw nodal KCL of the 5-element diagonal-capacitor `K4` Wheatstone bridge (`g1` on `(1,3)`,
       `L = 1/lv` on `(3,0)`, `g2` on `(1,4)`, `g3` on `(4,0)`, `C = cv` on diagonal `(3,4)`)
       yields `m168_biquadDen ZC s * V1 = m168_biquadNum ZC s * Iin` for `ZC = m168_diagCBridgeBiquad`;
    2. Any positive projective realization (`g1, g2, g3, lv, cv, k > 0`) of `Z6` forces the quartic
       resultant factorization `(5*g3 + 24)^2 = 36*21 ∨ (361*g3 - 120)^2 = 15876*5`, hence requires
       `(∃ r : F, sq r = 21) ∨ (∃ r : F, sq r = 5)`;
    3. Conversely, whenever `F` contains `r > 0` with `sq r = 21` (e.g. `Q(√21)` or `R`), `Z6` IS
       realized by an explicit positive 5-element diagonal-capacitor `K4` bridge! -/
theorem m168_diagonal_capacitor_bridge_quartic_galois_obstruction {F : Type u} [OrderedField F] :
    let Z6 : m168_Biquad F := m168_Z6
    (∀ (g1 g2 g3 lv cv s V1 V3 V4 Iin : F),
      (0 : F) < s →
      (V1 - V3) * g1 = (lv / s) * V3 + (cv * s) * (V3 - V4) →
      (V1 - V4) * g2 + (cv * s) * (V3 - V4) = g3 * V4 →
      Iin = (V1 - V3) * g1 + (V1 - V4) * g2 →
      m168_biquadDen (m168_diagCBridgeBiquad g1 g2 g3 lv cv) s * V1 =
      m168_biquadNum (m168_diagCBridgeBiquad g1 g2 g3 lv cv) s * Iin) ∧
    (∀ (g1 g2 g3 lv cv k : F),
      (0 : F) < g1 → (0 : F) < g2 → (0 : F) < g3 → (0 : F) < lv → (0 : F) < cv → (0 : F) < k →
      let ZC := m168_diagCBridgeBiquad g1 g2 g3 lv cv
      ZC.a2 = k * Z6.a2 → ZC.a1 = k * Z6.a1 → ZC.a0 = k * Z6.a0 →
      ZC.b2 = k * Z6.b2 → ZC.b1 = k * Z6.b1 → ZC.b0 = k * Z6.b0 →
      (sq (m168_natF 5 * g3 + m168_natF 24) = m168_natF 36 * m168_natF 21 ∨
       sq (m168_natF 361 * g3 - m168_natF 120) = m168_natF 15876 * m168_natF 5) ∧
      ((∃ r : F, sq r = m168_natF 21) ∨ (∃ r : F, sq r = m168_natF 5))) ∧
    (∀ (r : F), (0 : F) < r → sq r = m168_natF 21 →
      ∃ (g1 g2 g3 lv cv k : F),
        (0 : F) < g1 ∧ (0 : F) < g2 ∧ (0 : F) < g3 ∧ (0 : F) < lv ∧ (0 : F) < cv ∧ (0 : F) < k ∧
        let ZC := m168_diagCBridgeBiquad g1 g2 g3 lv cv
        ZC.a2 = k * Z6.a2 ∧ ZC.a1 = k * Z6.a1 ∧ ZC.a0 = k * Z6.a0 ∧
        ZC.b2 = k * Z6.b2 ∧ ZC.b1 = k * Z6.b1 ∧ ZC.b0 = k * Z6.b0) := by
  let Z6 : m168_Biquad F := m168_Z6
  refine ⟨?_, ?_, ?_⟩
  -- Part 1: Raw KCL derivation for diagonal-capacitor 5-element K4 bridge
  · intro g1 g2 g3 lv cv s V1 V3 V4 Iin hs hk3 hk4 hkin
    let ZC := m168_diagCBridgeBiquad g1 g2 g3 lv cv
    have hsNe : s ≠ 0 := ne_of_gt hs
    have hlv_s : s * ((lv / s) * V3) = lv * V3 := by
      rw [← mul_assoc, mul_div_cancel_left lv hsNe]
    have hsg1 : s * (V1 * g1) = (g1 * s) * V1 := by
      rw [← mul_assoc s V1 g1, mul_comm (s * V1) g1, ← mul_assoc g1 s V1]
    have hE3 : (g1 * s) * V1 + (cv * sq s) * V4 = ((cv * sq s + g1 * s) + lv) * V3 := by
      have hm := congrArg (fun z => s * z) hk3
      dsimp only at hm
      rw [mul_add, hlv_s, sub_mul, mul_sub] at hm
      unfold sq
      calc (g1 * s) * V1 + (cv * (s * s)) * V4
        _ = ((s * (V1 * g1) - s * (V3 * g1)) + s * (V3 * g1)) + (cv * (s * s)) * V4 := by
            rw [sub_add_cancel, hsg1]
        _ = ((lv * V3 + s * ((cv * s) * (V3 - V4))) + s * (V3 * g1)) + (cv * (s * s)) * V4 := by rw [hm]
        _ = ((cv * (s * s) + g1 * s) + lv) * V3 := by
            have hcs : s * ((cv * s) * (V3 - V4)) = (cv * (s * s)) * V3 - (cv * (s * s)) * V4 := by
              rw [← mul_assoc s (cv * s) (V3 - V4), mul_comm s (cv * s), mul_assoc cv s s, mul_sub]
            rw [hcs, add_comm (lv * V3) _,
                add_assoc ((cv * (s * s)) * V3 - (cv * (s * s)) * V4) (lv * V3) (s * (V3 * g1)),
                add_assoc ((cv * (s * s)) * V3 - (cv * (s * s)) * V4) _ ((cv * (s * s)) * V4),
                add_comm (lv * V3 + s * (V3 * g1)) ((cv * (s * s)) * V4),
                ← add_assoc ((cv * (s * s)) * V3 - (cv * (s * s)) * V4) ((cv * (s * s)) * V4) _,
                sub_add_cancel, add_comm (lv * V3) (s * (V3 * g1)),
                mul_comm V3 g1, ← mul_assoc s g1 V3, mul_comm s g1,
                ← add_assoc ((cv * (s * s)) * V3) ((g1 * s) * V3) (lv * V3),
                ← add_mul, ← add_mul]
    have hE4 : g2 * V1 + (cv * s) * V3 = (cv * s + (g2 + g3)) * V4 := by
      have hm := hk4
      rw [sub_mul, mul_sub] at hm
      calc g2 * V1 + (cv * s) * V3
        _ = ((V1 * g2 - V4 * g2) + ((cv * s) * V3 - (cv * s) * V4)) + (V4 * g2 + (cv * s) * V4) := by
            rw [mul_comm g2 V1,
                add_assoc (V1 * g2 - V4 * g2) ((cv * s) * V3 - (cv * s) * V4) _,
                add_comm (V4 * g2) ((cv * s) * V4),
                ← add_assoc ((cv * s) * V3 - (cv * s) * V4) ((cv * s) * V4) (V4 * g2),
                sub_add_cancel,
                add_comm ((cv * s) * V3) (V4 * g2),
                ← add_assoc (V1 * g2 - V4 * g2) (V4 * g2) ((cv * s) * V3),
                sub_add_cancel]
        _ = g3 * V4 + (V4 * g2 + (cv * s) * V4) := by rw [hm]
        _ = (cv * s + (g2 + g3)) * V4 := by
            rw [mul_comm V4 g2, add_comm (g2 * V4) ((cv * s) * V4),
                add_comm (g3 * V4) _, add_assoc ((cv * s) * V4) (g2 * V4) (g3 * V4),
                ← add_mul g2 g3 V4, ← add_mul (cv * s) (g2 + g3) V4]
    let A3 := (cv * sq s + g1 * s) + lv
    let A4 := cv * s + (g2 + g3)
    have hDet : A3 * A4 - (cv * sq s) * (cv * s) = m168_biquadNum ZC s := by
      unfold m168_biquadNum sq
      show ((cv * (s * s) + g1 * s) + lv) * (cv * s + (g2 + g3)) - (cv * (s * s)) * (cv * s) =
           ((cv * ((g1 + g2) + g3)) * (s * s) + (cv * lv + g1 * (g2 + g3)) * s) + lv * (g2 + g3)
      rw [mul_add ((cv * (s * s) + g1 * s) + lv) (cv * s) (g2 + g3),
          add_mul (cv * (s * s) + g1 * s) lv (cv * s),
          add_mul (cv * (s * s)) (g1 * s) (cv * s),
          add_mul (cv * (s * s) + g1 * s) lv (g2 + g3),
          add_mul (cv * (s * s)) (g1 * s) (g2 + g3)]
      have hsub1 : ((((cv * (s * s)) * (cv * s) + (g1 * s) * (cv * s)) + lv * (cv * s)) +
                    (((cv * (s * s)) * (g2 + g3) + (g1 * s) * (g2 + g3)) + lv * (g2 + g3))) -
                   (cv * (s * s)) * (cv * s) =
                   (((g1 * s) * (cv * s) + (cv * (s * s)) * (g2 + g3)) +
                    (lv * (cv * s) + (g1 * s) * (g2 + g3))) + lv * (g2 + g3) := by
        rw [add_comm ((cv * (s * s)) * (cv * s)) ((g1 * s) * (cv * s)),
            add_assoc ((g1 * s) * (cv * s)) ((cv * (s * s)) * (cv * s)) (lv * (cv * s)),
            add_comm ((cv * (s * s)) * (cv * s)) (lv * (cv * s)),
            ← add_assoc ((g1 * s) * (cv * s)) (lv * (cv * s)) ((cv * (s * s)) * (cv * s)),
            add_comm (((g1 * s) * (cv * s) + lv * (cv * s)) + (cv * (s * s)) * (cv * s)) _,
            ← add_assoc (((cv * (s * s)) * (g2 + g3) + (g1 * s) * (g2 + g3)) + lv * (g2 + g3))
                        ((g1 * s) * (cv * s) + lv * (cv * s)) ((cv * (s * s)) * (cv * s)),
            add_sub_cancel,
            add_comm (((cv * (s * s)) * (g2 + g3) + (g1 * s) * (g2 + g3)) + lv * (g2 + g3)) _,
            ← add_assoc ((g1 * s) * (cv * s) + lv * (cv * s)) _ (lv * (g2 + g3)),
            add_add_add_comm ((g1 * s) * (cv * s)) (lv * (cv * s))
                             ((cv * (s * s)) * (g2 + g3)) ((g1 * s) * (g2 + g3))]
      rw [hsub1]
      apply congrArg (fun z => z + lv * (g2 + g3))
      have t2 : (g1 * s) * (cv * s) + (cv * (s * s)) * (g2 + g3) =
                (cv * ((g1 + g2) + g3)) * (s * s) := by
        rw [mul_mul_mul_comm g1 s cv s, mul_comm g1 cv,
            mul_comm (cv * (s * s)) (g2 + g3), ← mul_assoc (g2 + g3) cv (s * s),
            mul_comm (g2 + g3) cv, ← add_mul, ← mul_add cv g1 (g2 + g3), add_assoc g1 g2 g3]
      have t1 : lv * (cv * s) + (g1 * s) * (g2 + g3) =
                (cv * lv + g1 * (g2 + g3)) * s := by
        rw [← mul_assoc lv cv s, mul_comm lv cv,
            mul_comm (g1 * s) (g2 + g3), ← mul_assoc (g2 + g3) g1 s,
            mul_comm (g2 + g3) g1, ← add_mul]
      rw [t2, t1]
    have hV3_cram : m168_biquadNum ZC s * V3 =
                    (A4 * (g1 * s) + (cv * sq s) * g2) * V1 := by
      have hm1 := congrArg (fun z => A4 * z) hE3
      have hm2 := congrArg (fun z => (cv * sq s) * z) hE4
      dsimp only at hm1 hm2
      rw [← hDet]
      calc (A3 * A4 - (cv * sq s) * (cv * s)) * V3
        _ = A4 * (A3 * V3) - (cv * sq s) * ((cv * s) * V3) := by
            rw [sub_mul, mul_comm A3 A4, mul_assoc A4 A3 V3, mul_assoc (cv * sq s) (cv * s) V3]
        _ = (A4 * ((g1 * s) * V1) + A4 * ((cv * sq s) * V4)) -
            ((cv * sq s) * (A4 * V4) - (cv * sq s) * (g2 * V1)) := by
            rw [← hm1, mul_add]
            have hv : (cv * sq s) * ((cv * s) * V3) = (cv * sq s) * (A4 * V4) - (cv * sq s) * (g2 * V1) := by
              rw [← hm2, mul_add, add_comm ((cv * sq s) * (g2 * V1)), add_sub_cancel]
            rw [hv]
        _ = (A4 * (g1 * s) + (cv * sq s) * g2) * V1 := by
            have hcancel : A4 * ((cv * sq s) * V4) = (cv * sq s) * (A4 * V4) := by
              rw [← mul_assoc, mul_comm A4 (cv * sq s), mul_assoc]
            rw [hcancel, sub_eq_add_neg _ ((cv * sq s) * (A4 * V4) - _), neg_sub,
                sub_eq_add_neg ((cv * sq s) * (g2 * V1)) ((cv * sq s) * (A4 * V4)),
                add_comm ((cv * sq s) * (g2 * V1)) (-((cv * sq s) * (A4 * V4))),
                add_assoc (A4 * ((g1 * s) * V1)) ((cv * sq s) * (A4 * V4)) _,
                ← add_assoc ((cv * sq s) * (A4 * V4)) (-((cv * sq s) * (A4 * V4))) _,
                add_neg_cancel, zero_add,
                ← mul_assoc A4 (g1 * s) V1, ← mul_assoc (cv * sq s) g2 V1, ← add_mul]
    have hV4_cram : m168_biquadNum ZC s * V4 =
                    (A3 * g2 + (cv * s) * (g1 * s)) * V1 := by
      have hm1 := congrArg (fun z => A3 * z) hE4
      have hm2 := congrArg (fun z => (cv * s) * z) hE3
      dsimp only at hm1 hm2
      rw [← hDet]
      calc (A3 * A4 - (cv * sq s) * (cv * s)) * V4
        _ = A3 * (A4 * V4) - (cv * s) * ((cv * sq s) * V4) := by
            rw [sub_mul, mul_assoc A3 A4 V4, mul_comm (cv * sq s) (cv * s),
                mul_assoc (cv * s) (cv * sq s) V4]
        _ = (A3 * (g2 * V1) + A3 * ((cv * s) * V3)) -
            ((cv * s) * (A3 * V3) - (cv * s) * ((g1 * s) * V1)) := by
            rw [← hm1, mul_add]
            have hv : (cv * s) * ((cv * sq s) * V4) = (cv * s) * (A3 * V3) - (cv * s) * ((g1 * s) * V1) := by
              rw [← hm2, mul_add, add_comm ((cv * s) * ((g1 * s) * V1)), add_sub_cancel]
            rw [hv]
        _ = (A3 * g2 + (cv * s) * (g1 * s)) * V1 := by
            have hcancel : A3 * ((cv * s) * V3) = (cv * s) * (A3 * V3) := by
              rw [← mul_assoc, mul_comm A3 (cv * s), mul_assoc]
            rw [hcancel, sub_eq_add_neg _ ((cv * s) * (A3 * V3) - _), neg_sub,
                sub_eq_add_neg ((cv * s) * ((g1 * s) * V1)) ((cv * s) * (A3 * V3)),
                add_comm ((cv * s) * ((g1 * s) * V1)) (-((cv * s) * (A3 * V3))),
                add_assoc (A3 * (g2 * V1)) ((cv * s) * (A3 * V3)) _,
                ← add_assoc ((cv * s) * (A3 * V3)) (-((cv * s) * (A3 * V3))) _,
                add_neg_cancel, zero_add,
                ← mul_assoc A3 g2 V1, ← mul_assoc (cv * s) (g1 * s) V1, ← add_mul]
    calc m168_biquadDen ZC s * V1
      _ = ((m168_biquadNum ZC s * V1 - m168_biquadNum ZC s * V3) * g1) +
          ((m168_biquadNum ZC s * V1 - m168_biquadNum ZC s * V4) * g2) := by
          let R3 := A4 * (g1 * s) + (cv * sq s) * g2
          let R4 := A3 * g2 + (cv * s) * (g1 * s)
          have hv3 : m168_biquadNum ZC s * V3 = R3 * V1 := hV3_cram
          have hv4 : m168_biquadNum ZC s * V4 = R4 * V1 := hV4_cram
          rw [hv3, hv4, ← sub_mul, ← sub_mul,
              mul_comm ((m168_biquadNum ZC s - R3) * V1) g1,
              mul_comm ((m168_biquadNum ZC s - R4) * V1) g2,
              ← mul_assoc g1 (m168_biquadNum ZC s - R3) V1,
              ← mul_assoc g2 (m168_biquadNum ZC s - R4) V1,
              ← add_mul]
          apply congrArg (fun z => z * V1)
          have p1 : m168_biquadNum ZC s - R3 =
                    ((cv * g3) * sq s + (cv * lv) * s) + lv * (g2 + g3) := by
            unfold m168_biquadNum
            dsimp only [ZC, R3, A4, m168_diagCBridgeBiquad]
            have hr3 : (cv * s + (g2 + g3)) * (g1 * s) + (cv * sq s) * g2 =
                       ((cv * (g1 + g2)) * sq s) + (g1 * (g2 + g3)) * s := by
              unfold sq
              rw [add_mul (cv * s) (g2 + g3) (g1 * s),
                  mul_mul_mul_comm cv s g1 s,
                  mul_comm (cv * (s * s)) g2, ← mul_assoc g2 cv (s * s), mul_comm g2 cv,
                  add_comm ((cv * g1) * (s * s)) ((g2 + g3) * (g1 * s)),
                  add_assoc ((g2 + g3) * (g1 * s)) ((cv * g1) * (s * s)) ((cv * g2) * (s * s)),
                  ← add_mul (cv * g1) (cv * g2) (s * s), ← mul_add cv g1 g2,
                  add_comm ((g2 + g3) * (g1 * s)) _,
                  ← mul_assoc (g2 + g3) g1 s, mul_comm (g2 + g3) g1]
            rw [hr3, mul_add cv (g1 + g2) g3, add_mul (cv * (g1 + g2)) (cv * g3) (sq s),
                add_mul (cv * lv) (g1 * (g2 + g3)) s]
            have hgrp : ((((cv * (g1 + g2)) * sq s + (cv * g3) * sq s) +
                          ((cv * lv) * s + (g1 * (g2 + g3)) * s)) + lv * (g2 + g3)) =
                        (((cv * g3) * sq s + (cv * lv) * s) + lv * (g2 + g3)) +
                        (((cv * (g1 + g2)) * sq s) + (g1 * (g2 + g3)) * s) := by
              rw [add_comm ((cv * (g1 + g2)) * sq s) ((cv * g3) * sq s),
                  add_add_add_comm ((cv * g3) * sq s) ((cv * (g1 + g2)) * sq s)
                                   ((cv * lv) * s) ((g1 * (g2 + g3)) * s),
                  add_assoc ((cv * g3) * sq s + (cv * lv) * s) _ (lv * (g2 + g3)),
                  add_comm _ (lv * (g2 + g3)),
                  ← add_assoc ((cv * g3) * sq s + (cv * lv) * s) (lv * (g2 + g3)) _]
            rw [hgrp, add_sub_cancel]
          have p2 : m168_biquadNum ZC s - R4 =
                    ((cv * g3) * sq s + (cv * lv + g1 * g3) * s) + lv * g3 := by
            unfold m168_biquadNum
            dsimp only [ZC, R4, A3, m168_diagCBridgeBiquad]
            have hr4 : ((cv * sq s + g1 * s) + lv) * g2 + (cv * s) * (g1 * s) =
                       ((cv * (g1 + g2)) * sq s + (g1 * g2) * s) + lv * g2 := by
              unfold sq
              rw [add_mul (cv * (s * s) + g1 * s) lv g2,
                  add_mul (cv * (s * s)) (g1 * s) g2,
                  mul_comm (cv * (s * s)) g2, ← mul_assoc g2 cv (s * s), mul_comm g2 cv,
                  mul_comm (g1 * s) g2, ← mul_assoc g2 g1 s, mul_comm g2 g1,
                  mul_mul_mul_comm cv s g1 s,
                  add_assoc (((cv * g2) * (s * s) + (g1 * g2) * s)) (lv * g2) ((cv * g1) * (s * s)),
                  add_comm (lv * g2) ((cv * g1) * (s * s)),
                  ← add_assoc ((cv * g2) * (s * s) + (g1 * g2) * s) ((cv * g1) * (s * s)) (lv * g2),
                  add_comm ((cv * g2) * (s * s)) ((g1 * g2) * s),
                  add_assoc ((g1 * g2) * s) ((cv * g2) * (s * s)) ((cv * g1) * (s * s)),
                  add_comm ((cv * g2) * (s * s)) ((cv * g1) * (s * s)),
                  ← add_mul (cv * g1) (cv * g2) (s * s), ← mul_add cv g1 g2,
                  add_comm ((g1 * g2) * s) _]
            rw [hr4, mul_add cv (g1 + g2) g3, add_mul (cv * (g1 + g2)) (cv * g3) (sq s),
                mul_add g1 g2 g3, add_comm (g1 * g2) (g1 * g3),
                ← add_assoc (cv * lv) (g1 * g3) (g1 * g2), add_mul (cv * lv + g1 * g3) (g1 * g2) s,
                mul_add lv g2 g3, add_comm (lv * g2) (lv * g3)]
            have hgrp2 : ((((cv * (g1 + g2)) * sq s + (cv * g3) * sq s) +
                           ((cv * lv + g1 * g3) * s + (g1 * g2) * s)) +
                          (lv * g3 + lv * g2)) =
                         (((cv * g3) * sq s + (cv * lv + g1 * g3) * s) + lv * g3) +
                         (((cv * (g1 + g2)) * sq s + (g1 * g2) * s) + lv * g2) := by
              rw [add_comm ((cv * (g1 + g2)) * sq s) ((cv * g3) * sq s),
                  add_add_add_comm ((cv * g3) * sq s) ((cv * (g1 + g2)) * sq s)
                                   ((cv * lv + g1 * g3) * s) ((g1 * g2) * s),
                  add_add_add_comm _ _ (lv * g3) (lv * g2)]
            rw [hgrp2, add_sub_cancel]
          rw [p1, p2]
          unfold m168_biquadDen
          dsimp only [ZC, m168_diagCBridgeBiquad]
          rw [mul_add g1, mul_add g1, mul_add g2, mul_add g2,
              add_add_add_comm,
              add_add_add_comm (g1 * ((cv * g3) * sq s)) (g1 * ((cv * lv) * s))
                               (g2 * ((cv * g3) * sq s)) (g2 * ((cv * lv + g1 * g3) * s))]
          have c2eq : g1 * ((cv * g3) * sq s) + g2 * ((cv * g3) * sq s) =
                      ((cv * g3) * (g1 + g2)) * sq s := by
            rw [← mul_assoc g1 (cv * g3) (sq s), ← mul_assoc g2 (cv * g3) (sq s), ← add_mul,
                ← add_mul g1 g2 (cv * g3), mul_comm (g1 + g2) (cv * g3)]
          have c1eq : g1 * ((cv * lv) * s) + g2 * ((cv * lv + g1 * g3) * s) =
                      ((cv * lv) * (g1 + g2) + (g1 * g2) * g3) * s := by
            rw [← mul_assoc g1 (cv * lv) s, ← mul_assoc g2 (cv * lv + g1 * g3) s, ← add_mul,
                mul_add g2 (cv * lv) (g1 * g3),
                ← add_assoc (g1 * (cv * lv)) (g2 * (cv * lv)) _, ← add_mul g1 g2 (cv * lv),
                mul_comm (g1 + g2) (cv * lv), ← mul_assoc g2 g1 g3, mul_comm g2 g1]
          have c0eq : g1 * (lv * (g2 + g3)) + g2 * (lv * g3) =
                      lv * ((g1 * g2 + g1 * g3) + g2 * g3) := by
            rw [← mul_assoc g1 lv (g2 + g3), mul_comm g1 lv, mul_assoc lv g1 (g2 + g3),
                mul_add g1 g2 g3, ← mul_assoc g2 lv g3, mul_comm g2 lv, mul_assoc lv g2 g3,
                ← mul_add lv]
          rw [c2eq, c1eq, c0eq]
      _ = m168_biquadNum ZC s * Iin := by
          rw [← mul_sub, ← mul_sub, mul_assoc (m168_biquadNum ZC s) (V1 - V3) g1,
              mul_assoc (m168_biquadNum ZC s) (V1 - V4) g2, ← mul_add, ← hkin]

  -- Part 2: Quartic elimination & Galois obstruction over OrderedField F
  · intro g1 g2 g3 lv cv k hg1 hg2 hg3 hlv hcv hk ZC ha2 ha1 ha0 hb2 hb1 hb0
    dsimp only [ZC] at ha2 ha1 ha0 hb2 hb1 hb0
    dsimp only [m168_diagCBridgeBiquad, Z6, m168_Z6] at ha2 ha1 ha0 hb2 hb1 hb0
    -- Step 1: 6 * E1 = 11 * E4 (cancel cv > 0) => (11*g3 - 6)*(g1 + g2) = 6*g3
    let d := m168_natF 11 * g3 - m168_natF 6
    let g1_num := (m168_natF 6 * g3 + m168_natF 6 * g2) - (m168_natF 11 * g2) * g3
    have hd_S : d * (g1 + g2) = m168_natF 6 * g3 := by
      have h6_11 : (cv * ((g1 + g2) + g3)) * m168_natF 6 = ((cv * g3) * (g1 + g2)) * m168_natF 11 := by
        rw [ha2, hb2, mul_assoc k (m168_natF 11) (m168_natF 6),
            mul_assoc k (m168_natF 6) (m168_natF 11), mul_comm (m168_natF 11) (m168_natF 6)]
      have hcv_cancel : ((g1 + g2) + g3) * m168_natF 6 = (g3 * (g1 + g2)) * m168_natF 11 := by
        apply eq_of_mul_right_cancel (ne_of_gt hcv)
        calc (((g1 + g2) + g3) * m168_natF 6) * cv
          _ = (cv * ((g1 + g2) + g3)) * m168_natF 6 := by
              rw [mul_comm _ cv, mul_assoc cv _ (m168_natF 6)]
          _ = ((cv * g3) * (g1 + g2)) * m168_natF 11 := h6_11
          _ = ((g3 * (g1 + g2)) * m168_natF 11) * cv := by
              rw [mul_assoc cv g3 (g1 + g2), mul_comm cv (g3 * (g1 + g2)),
                  mul_assoc (g3 * (g1 + g2)) cv (m168_natF 11), mul_comm cv (m168_natF 11),
                  ← mul_assoc (g3 * (g1 + g2)) (m168_natF 11) cv]
      calc (m168_natF 11 * g3 - m168_natF 6) * (g1 + g2)
        _ = (g3 * (g1 + g2)) * m168_natF 11 - (g1 + g2) * m168_natF 6 := by
            rw [sub_mul, mul_comm (m168_natF 11) g3, mul_assoc g3 (m168_natF 11) (g1 + g2),
                mul_comm (m168_natF 11) (g1 + g2), ← mul_assoc g3 (g1 + g2) (m168_natF 11),
                mul_comm (m168_natF 6) (g1 + g2)]
        _ = m168_natF 6 * g3 := by
            rw [← hcv_cancel, add_mul (g1 + g2) g3 (m168_natF 6),
                add_comm ((g1 + g2) * m168_natF 6) (g3 * m168_natF 6), add_sub_cancel,
                mul_comm g3 (m168_natF 6)]
    have hdPos : (0 : F) < d := by
      have hSpos : (0 : F) < g1 + g2 := add_pos hg1 hg2
      have hprodPos : (0 : F) < d * (g1 + g2) := by
        rw [hd_S]; exact OrderedField.mul_pos (m168_natF_succ_pos 5) hg3
      have hm := OrderedField.mul_pos hprodPos (inv_pos hSpos)
      rw [mul_assoc, mul_inv_cancel (ne_of_gt hSpos), mul_one] at hm
      exact hm
    have hd_g1 : d * g1 = g1_num := by
      calc d * g1
        _ = d * (g1 + g2) - d * g2 := by rw [mul_add d g1 g2, add_sub_cancel]
        _ = m168_natF 6 * g3 - (m168_natF 11 * g3 - m168_natF 6) * g2 := by rw [hd_S]
        _ = g1_num := by
            dsimp only [g1_num]
            rw [sub_mul, sub_eq_add_neg (m168_natF 6 * g3) _, neg_sub,
                sub_eq_add_neg (m168_natF 6 * g2) ((m168_natF 11 * g3) * g2),
                ← add_assoc (m168_natF 6 * g3) (m168_natF 6 * g2) _,
                ← sub_eq_add_neg,
                mul_comm (m168_natF 11 * g3) g2,
                ← mul_assoc g2 (m168_natF 11) g3, mul_comm g2 (m168_natF 11)]
    have hg1nPos : (0 : F) < g1_num := by
      rw [← hd_g1]; exact OrderedField.mul_pos hdPos hg1
    have hd_tot : d * ((g1 + g2) + g3) = m168_natF 11 * sq g3 := by
      rw [mul_add d (g1 + g2) g3, hd_S]
      dsimp only [d]
      unfold sq
      rw [sub_mul, mul_assoc (m168_natF 11) g3 g3, add_comm (m168_natF 6 * g3), sub_add_cancel]

    -- Step 2: E6 = E3 (cancel lv > 0, multiply by d) => eqA(g2, g3) = 0
    let eqA_bpoly : List (List m168_SInt) :=
      [[⟨0, 0⟩, ⟨0, 6⟩, ⟨5, 0⟩], [⟨0, 6⟩, ⟨5, 0⟩], [⟨0, 6⟩, ⟨11, 0⟩]]
    have heqA_zero : m168_bEval eqA_bpoly g2 g3 = 0 := by
      have h36 : (g2 + g3) - ((g1 * g2 + g1 * g3) + g2 * g3) = 0 := by
        apply eq_of_mul_right_cancel (ne_of_gt hlv)
        rw [zero_mul, sub_mul, mul_comm (g2 + g3) lv, mul_comm _ lv, ha0, hb0, sub_self]
      have hd36 := congrArg (fun z => d * z) h36
      dsimp only at hd36
      rw [mul_zero, mul_sub, ← mul_add g1 g2 g3, mul_add d (g1 * (g2 + g3)) (g2 * g3),
          ← mul_assoc d g1 (g2 + g3), hd_g1] at hd36
      have hAST : d * (g2 + g3) - (g1_num * (g2 + g3) + d * (g2 * g3)) =
                  m168_bEval eqA_bpoly g2 g3 := by
        let X := m168_bVarX
        let Y := m168_bVarY
        let d_bp := m168_bSub (m168_bMul (m168_bConst 11) Y) (m168_bConst 6)
        let g1n_bp := m168_bSub (m168_bAdd (m168_bMul (m168_bConst 6) Y) (m168_bMul (m168_bConst 6) X))
                                (m168_bMul (m168_bMul (m168_bConst 11) X) Y)
        let lhs_bp := m168_bSub (m168_bMul d_bp (m168_bAdd X Y))
                                (m168_bAdd (m168_bMul g1n_bp (m168_bAdd X Y))
                                           (m168_bMul d_bp (m168_bMul X Y)))
        have hL : d * (g2 + g3) - (g1_num * (g2 + g3) + d * (g2 * g3)) = m168_bEval lhs_bp g2 g3 := by
          dsimp only [lhs_bp, g1n_bp, d_bp, X, Y, g1_num, d]
          repeat (first | rw [m168_bEval_sub] | rw [m168_bEval_add] | rw [m168_bEval_mul] | rw [m168_bEval_const] | rw [m168_bEval_varX] | rw [m168_bEval_varY])
        rw [hL]
        exact m168_bEval_eqB g2 g3 rfl
      rw [← hAST]
      exact hd36

    -- Step 3: 3 * E2 = 4 * E5 (multiplied by d) and 16 * E1 * E3 = 11 * E2^2 => eqB(g2, g3) = 0
    let CL9 := g1_num * ((m168_natF 3 * g2 + m168_natF 3 * g3) - m168_natF 4 * (g2 * g3))
    have hCL9 : (m168_natF 9 * (m168_natF 2 - g3)) * (cv * lv) = CL9 := by
      have h34 : m168_natF 3 * (cv * lv + g1 * (g2 + g3)) -
                 m168_natF 4 * ((cv * lv) * (g1 + g2) + (g1 * g2) * g3) = 0 := by
        rw [ha1, hb1, ← mul_assoc (m168_natF 3) k (m168_natF 12), mul_comm (m168_natF 3) k,
            mul_assoc k (m168_natF 3) (m168_natF 12), ← m168_natF_mul 3 12,
            ← mul_assoc (m168_natF 4) k (m168_natF 9), mul_comm (m168_natF 4) k,
            mul_assoc k (m168_natF 4) (m168_natF 9), ← m168_natF_mul 4 9, sub_self]
      have hd34 := congrArg (fun z => d * z) h34
      dsimp only at hd34
      rw [mul_zero, mul_sub] at hd34
      have hpart1 : d * (m168_natF 3 * (cv * lv + g1 * (g2 + g3))) =
                    (m168_natF 3 * d) * (cv * lv) + g1_num * (m168_natF 3 * g2 + m168_natF 3 * g3) := by
        rw [mul_add (m168_natF 3), mul_add d, ← mul_assoc d (m168_natF 3) (cv * lv),
            mul_comm d (m168_natF 3),
            ← mul_assoc d (m168_natF 3) (g1 * (g2 + g3)), mul_comm d (m168_natF 3),
            mul_assoc (m168_natF 3) d (g1 * (g2 + g3)), ← mul_assoc d g1 (g2 + g3), hd_g1,
            ← mul_assoc (m168_natF 3) g1_num (g2 + g3), mul_comm (m168_natF 3) g1_num,
            mul_assoc g1_num (m168_natF 3) (g2 + g3), mul_add (m168_natF 3) g2 g3]
      have hpart2 : d * (m168_natF 4 * ((cv * lv) * (g1 + g2) + (g1 * g2) * g3)) =
                    (m168_natF 24 * g3) * (cv * lv) + g1_num * (m168_natF 4 * (g2 * g3)) := by
        rw [mul_add (m168_natF 4), mul_add d]
        have hp2a : d * (m168_natF 4 * ((cv * lv) * (g1 + g2))) = (m168_natF 24 * g3) * (cv * lv) := by
          rw [mul_comm (cv * lv) (g1 + g2), ← mul_assoc (m168_natF 4) (g1 + g2) (cv * lv),
              ← mul_assoc d (m168_natF 4 * (g1 + g2)) (cv * lv),
              ← mul_assoc d (m168_natF 4) (g1 + g2), mul_comm d (m168_natF 4),
              mul_assoc (m168_natF 4) d (g1 + g2), hd_S,
              ← mul_assoc (m168_natF 4) (m168_natF 6) g3, ← m168_natF_mul 4 6]
        have hp2b : d * (m168_natF 4 * ((g1 * g2) * g3)) = g1_num * (m168_natF 4 * (g2 * g3)) := by
          rw [mul_assoc g1 g2 g3, ← mul_assoc d (m168_natF 4) (g1 * (g2 * g3)),
              mul_comm d (m168_natF 4), mul_assoc (m168_natF 4) d (g1 * (g2 * g3)),
              ← mul_assoc d g1 (g2 * g3), hd_g1,
              ← mul_assoc (m168_natF 4) g1_num (g2 * g3), mul_comm (m168_natF 4) g1_num,
              mul_assoc g1_num (m168_natF 4) (g2 * g3)]
        rw [hp2a, hp2b]
      rw [hpart1, hpart2, ← sub_add_sub_comm, ← sub_mul _ _ (cv * lv), ← mul_sub g1_num] at hd34
      have hcoeff : m168_natF 3 * d - m168_natF 24 * g3 = -(m168_natF 9 * (m168_natF 2 - g3)) := by
        dsimp only [d]
        have hL : m168_natF 3 * (m168_natF 11 * g3 - m168_natF 6) - m168_natF 24 * g3 =
                  m168_uEval (m168_uSub (m168_uMul (m168_uConst 3)
                                                   (m168_uSub (m168_uMul (m168_uConst 11) m168_uVar)
                                                              (m168_uConst 6)))
                                        (m168_uMul (m168_uConst 24) m168_uVar)) g3 := by
          rw [m168_uEval_sub, m168_uEval_mul, m168_uEval_sub, m168_uEval_mul, m168_uEval_mul,
              m168_uEval_const, m168_uEval_const, m168_uEval_const, m168_uEval_const, m168_uEval_var]
        have hR : -(m168_natF 9 * (m168_natF 2 - g3)) =
                  m168_uEval (m168_uSub (m168_uConst 0)
                                        (m168_uMul (m168_uConst 9)
                                                   (m168_uSub (m168_uConst 2) m168_uVar))) g3 := by
          rw [m168_uEval_sub, m168_uEval_const, m168_uEval_mul, m168_uEval_const,
              m168_uEval_sub, m168_uEval_const, m168_uEval_var]
          have hz : (m168_natF 0 : F) = 0 := rfl
          rw [hz, sub_eq_add_neg (0 : F) _, zero_add]
        rw [hL, hR]
        exact m168_uEval_eqB g3 rfl
      rw [hcoeff, neg_mul] at hd34
      have hadd := congrArg (fun z => z + (m168_natF 9 * (m168_natF 2 - g3)) * (cv * lv)) hd34
      dsimp only at hadd
      rw [zero_add, add_comm (-(_)) CL9, add_assoc CL9 _ _, neg_add_cancel, add_zero] at hadd
      exact hadd.symm

    let eqB_bpoly : List (List m168_SInt) :=
      [[⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 324⟩, ⟨540, 0⟩, ⟨0, 297⟩],
       [⟨0, 0⟩, ⟨0, 648⟩, ⟨864, 0⟩, ⟨0, 414⟩, ⟨396, 0⟩],
       [⟨0, 324⟩, ⟨0, 540⟩, ⟨2655, 0⟩, ⟨0, 1782⟩],
       [⟨0, 864⟩, ⟨3168, 0⟩, ⟨0, 3630⟩, ⟨1331, 0⟩]]

    have heqB_zero : m168_bEval eqB_bpoly g2 g3 = 0 := by
      -- From 16 * E1 * E3 = 11 * E2^2:
      have h16_11 : m168_natF 16 * ((cv * ((g1 + g2) + g3)) * (lv * (g2 + g3))) -
                    m168_natF 11 * sq (cv * lv + g1 * (g2 + g3)) = 0 := by
        unfold sq
        rw [ha2, ha0, ha1,
            mul_mul_mul_comm k (m168_natF 11) k (m168_natF 9),
            mul_mul_mul_comm k (m168_natF 12) k (m168_natF 12),
            ← mul_assoc (m168_natF 16) (k * k) _, mul_comm (m168_natF 16) (k * k),
            mul_assoc (k * k) (m168_natF 16) _, ← m168_natF_mul 11 9, ← m168_natF_mul 16 (11 * 9),
            ← mul_assoc (m168_natF 11) (k * k) _, mul_comm (m168_natF 11) (k * k),
            mul_assoc (k * k) (m168_natF 11) _, ← m168_natF_mul 12 12, ← m168_natF_mul 11 (12 * 12),
            sub_self]
      let W := m168_natF 9 * (m168_natF 2 - g3)
      have hscaled := congrArg (fun z => (sq W * sq d) * z) h16_11
      dsimp only at hscaled
      rw [mul_zero, mul_sub] at hscaled
      have hS1 : (sq W * sq d) * (m168_natF 16 * ((cv * ((g1 + g2) + g3)) * (lv * (g2 + g3)))) =
                 m168_natF 16 * ((d * CL9) * (W * ((m168_natF 11 * sq g3) * (g2 + g3)))) := by
        unfold sq at *
        have h_rearr : ((W * W) * (d * d)) * ((cv * ((g1 + g2) + g3)) * (lv * (g2 + g3))) =
                             (d * (W * (cv * lv))) * (W * ((d * ((g1 + g2) + g3)) * (g2 + g3))) := by
          have hc1 : (cv * ((g1 + g2) + g3)) * (lv * (g2 + g3)) =
                     (cv * lv) * (((g1 + g2) + g3) * (g2 + g3)) :=
            mul_mul_mul_comm cv _ lv _
          rw [hc1, mul_mul_mul_comm (W * W) (d * d) (cv * lv) _,
              mul_comm (W * W) (cv * lv),
              ← mul_assoc (cv * lv) W W, mul_comm (cv * lv) W,
              ← mul_assoc ((W * (cv * lv)) * W) (d * d) _,
              mul_mul_mul_comm (W * (cv * lv)) W d d,
              mul_comm (W * (cv * lv)) d,
              mul_assoc (d * (W * (cv * lv))) (W * d) _]
          apply congrArg (fun z => (d * (W * (cv * lv))) * z)
          rw [mul_assoc W d (((g1 + g2) + g3) * (g2 + g3)),
              ← mul_assoc d ((g1 + g2) + g3) (g2 + g3)]
        rw [← mul_assoc (W * W * (d * d)) (m168_natF 16) _,
            mul_comm (W * W * (d * d)) (m168_natF 16),
            mul_assoc (m168_natF 16) _ _, h_rearr, hCL9, hd_tot]
      have hS2 : (sq W * sq d) * (m168_natF 11 * sq (cv * lv + g1 * (g2 + g3))) =
                 m168_natF 11 * sq (d * CL9 + W * (g1_num * (g2 + g3))) := by
        have hinner : (W * d) * (cv * lv + g1 * (g2 + g3)) =
                      d * CL9 + W * (g1_num * (g2 + g3)) := by
          rw [mul_add, mul_comm W d, mul_assoc d W (cv * lv), hCL9,
              mul_comm d W, mul_assoc W d (g1 * (g2 + g3)), ← mul_assoc d g1 (g2 + g3), hd_g1]
        unfold sq at *
        rw [← mul_assoc ((W * W) * (d * d)) (m168_natF 11) _,
            mul_comm ((W * W) * (d * d)) (m168_natF 11), mul_assoc (m168_natF 11),
            ← mul_mul_mul_comm W d W d,
            mul_mul_mul_comm (W * d) (W * d) _ _, hinner]
      rw [hS1, hS2] at hscaled
      have hFact : m168_natF 16 * ((d * CL9) * (W * ((m168_natF 11 * sq g3) * (g2 + g3)))) -
                   m168_natF 11 * sq (d * CL9 + W * (g1_num * (g2 + g3))) =
                   (m168_natF 176 * (sq g3 * g1_num)) * m168_bEval eqB_bpoly g2 g3 := by
        -- Factor out g1_num from CL9 = g1_num * M34 so the remaining bivariate degree is only 4!
        let M34 := (m168_natF 3 * g2 + m168_natF 3 * g3) - m168_natF 4 * (g2 * g3)
        have hPull : m168_natF 16 * ((d * CL9) * (W * ((m168_natF 11 * sq g3) * (g2 + g3)))) -
                     m168_natF 11 * sq (d * CL9 + W * (g1_num * (g2 + g3))) =
                     g1_num * (m168_natF 176 * ((d * M34) * (W * (sq g3 * (g2 + g3)))) -
                               (m168_natF 11 * g1_num) * sq (d * M34 + W * (g2 + g3))) := by
          dsimp only [CL9, M34]
          unfold sq
          have pA : m168_natF 16 * ((d * (g1_num * ((m168_natF 3 * g2 + m168_natF 3 * g3) - m168_natF 4 * (g2 * g3)))) *
                      (W * ((m168_natF 11 * (g3 * g3)) * (g2 + g3)))) =
                    g1_num * (m168_natF 176 * ((d * ((m168_natF 3 * g2 + m168_natF 3 * g3) - m168_natF 4 * (g2 * g3))) *
                      (W * ((g3 * g3) * (g2 + g3))))) := by
            rw [← mul_assoc d g1_num _, mul_comm d g1_num, mul_assoc g1_num d _,
                mul_assoc g1_num _ (W * _),
                ← mul_assoc (m168_natF 16) g1_num _, mul_comm (m168_natF 16) g1_num,
                mul_assoc g1_num (m168_natF 16) _]
            apply congrArg (fun z => g1_num * z)
            rw [mul_assoc (m168_natF 11) (g3 * g3) (g2 + g3),
                ← mul_assoc W (m168_natF 11) ((g3 * g3) * (g2 + g3)),
                mul_comm W (m168_natF 11),
                mul_assoc (m168_natF 11) W ((g3 * g3) * (g2 + g3)),
                ← mul_assoc (d * _) (m168_natF 11) _, mul_comm (d * _) (m168_natF 11),
                mul_assoc (m168_natF 11) (d * _) _,
                ← mul_assoc (m168_natF 16) (m168_natF 11) _, ← m168_natF_mul 16 11]
          have pB : m168_natF 11 * ((d * (g1_num * M34) + W * (g1_num * (g2 + g3))) *
                                    (d * (g1_num * M34) + W * (g1_num * (g2 + g3)))) =
                    g1_num * ((m168_natF 11 * g1_num) * ((d * M34 + W * (g2 + g3)) * (d * M34 + W * (g2 + g3)))) := by
            have hin : d * (g1_num * M34) + W * (g1_num * (g2 + g3)) =
                       g1_num * (d * M34 + W * (g2 + g3)) := by
              rw [← mul_assoc d g1_num M34, mul_comm d g1_num, mul_assoc g1_num d M34,
                  ← mul_assoc W g1_num (g2 + g3), mul_comm W g1_num, mul_assoc g1_num W (g2 + g3),
                  ← mul_add g1_num]
            change m168_natF 11 * ((d * (g1_num * M34) + W * (g1_num * (g2 + g3))) *
                                   (d * (g1_num * M34) + W * (g1_num * (g2 + g3)))) = _
            rw [hin, mul_mul_mul_comm g1_num _ g1_num _,
                ← mul_assoc (m168_natF 11) (g1_num * g1_num) _,
                ← mul_assoc (m168_natF 11) g1_num g1_num,
                mul_comm (m168_natF 11) g1_num, mul_assoc g1_num (m168_natF 11) g1_num,
                mul_comm g1_num (m168_natF 11),
                mul_assoc g1_num (m168_natF 11 * g1_num) _]
          dsimp only [M34] at pB
          rw [pA, pB, ← mul_sub g1_num]
        rw [hPull, mul_comm (m168_natF 176) (sq g3 * g1_num), mul_comm (sq g3) g1_num,
            mul_assoc g1_num (sq g3) (m168_natF 176), mul_assoc g1_num _ (m168_bEval eqB_bpoly g2 g3)]
        apply congrArg (fun z => g1_num * z)
        -- Now verify the degree-4 polynomial identity via compact literal lists!
        let d_lit : List (List m168_SInt) := [[⟨0, 6⟩, ⟨11, 0⟩]]
        let m34_lit : List (List m168_SInt) := [[⟨0, 0⟩, ⟨3, 0⟩], [⟨3, 0⟩, ⟨0, 4⟩]]
        let w_lit : List (List m168_SInt) := [[⟨18, 0⟩, ⟨0, 9⟩]]
        let xy_lit : List (List m168_SInt) := [[⟨0, 0⟩, ⟨1, 0⟩], [⟨1, 0⟩]]
        let y2_lit : List (List m168_SInt) := [[⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]]
        let g1n_lit : List (List m168_SInt) := [[⟨0, 0⟩, ⟨6, 0⟩], [⟨6, 0⟩, ⟨0, 11⟩]]
        let dm_bp := m168_bMul d_lit m34_lit
        let s_bp  := m168_bAdd dm_bp (m168_bMul w_lit xy_lit)
        let lhs_bp := m168_bSub
          (m168_bScaleRow (m168_uConst 176) (m168_bMul dm_bp (m168_bMul w_lit (m168_bMul y2_lit xy_lit))))
          (m168_bMul (m168_bScaleRow (m168_uConst 11) g1n_lit) (m168_bMul s_bp s_bp))
        let rhs_bp := m168_bMul (m168_bScaleRow (m168_uConst 176) y2_lit) eqB_bpoly
        have hdl : m168_bEval d_lit g2 g3 = d := by
          let Y := m168_bVarY
          have h1 : d = m168_bEval (m168_bSub (m168_bMul (m168_bConst 11) Y) (m168_bConst 6)) g2 g3 := by
            dsimp only [d, Y]; rw [m168_bEval_sub, m168_bEval_mul, m168_bEval_const, m168_bEval_const, m168_bEval_varY]
          rw [h1]; exact m168_bEval_eqB g2 g3 rfl
        have hml : m168_bEval m34_lit g2 g3 = M34 := by
          let X := m168_bVarX; let Y := m168_bVarY
          have h1 : M34 = m168_bEval (m168_bSub (m168_bAdd (m168_bMul (m168_bConst 3) X) (m168_bMul (m168_bConst 3) Y))
                                                (m168_bMul (m168_bConst 4) (m168_bMul X Y))) g2 g3 := by
            dsimp only [M34, X, Y]
            repeat (first | rw [m168_bEval_sub] | rw [m168_bEval_add] | rw [m168_bEval_mul] | rw [m168_bEval_const] | rw [m168_bEval_varX] | rw [m168_bEval_varY])
          rw [h1]; exact m168_bEval_eqB g2 g3 rfl
        have hwl : m168_bEval w_lit g2 g3 = W := by
          let Y := m168_bVarY
          have h1 : W = m168_bEval (m168_bMul (m168_bConst 9) (m168_bSub (m168_bConst 2) Y)) g2 g3 := by
            dsimp only [W, Y]; rw [m168_bEval_mul, m168_bEval_const, m168_bEval_sub, m168_bEval_const, m168_bEval_varY]
          rw [h1]; exact m168_bEval_eqB g2 g3 rfl
        have hxyl : m168_bEval xy_lit g2 g3 = g2 + g3 := by
          have h1 : g2 + g3 = m168_bEval (m168_bAdd m168_bVarX m168_bVarY) g2 g3 := by
            rw [m168_bEval_add, m168_bEval_varX, m168_bEval_varY]
          rw [h1]; exact m168_bEval_eqB g2 g3 rfl
        have hy2l : m168_bEval y2_lit g2 g3 = sq g3 := by
          have h1 : sq g3 = m168_bEval (m168_bMul m168_bVarY m168_bVarY) g2 g3 := by
            unfold sq; rw [m168_bEval_mul, m168_bEval_varY]
          rw [h1]; exact m168_bEval_eqB g2 g3 rfl
        have hgl : m168_bEval g1n_lit g2 g3 = g1_num := by
          let X := m168_bVarX; let Y := m168_bVarY
          have h1 : g1_num = m168_bEval (m168_bSub (m168_bAdd (m168_bMul (m168_bConst 6) Y) (m168_bMul (m168_bConst 6) X))
                                                   (m168_bMul (m168_bMul (m168_bConst 11) X) Y)) g2 g3 := by
            dsimp only [g1_num, X, Y]
            repeat (first | rw [m168_bEval_sub] | rw [m168_bEval_add] | rw [m168_bEval_mul] | rw [m168_bEval_const] | rw [m168_bEval_varX] | rw [m168_bEval_varY])
          rw [h1]; exact m168_bEval_eqB g2 g3 rfl
        have hL : m168_natF 176 * ((d * M34) * (W * (sq g3 * (g2 + g3)))) -
                  (m168_natF 11 * g1_num) * sq (d * M34 + W * (g2 + g3)) =
                  m168_bEval lhs_bp g2 g3 := by
          dsimp only [lhs_bp, s_bp, dm_bp]
          rw [m168_bEval_sub, m168_bEval_scaleRow, m168_uEval_const,
              m168_bEval_mul, m168_bEval_mul, m168_bEval_mul, m168_bEval_mul,
              m168_bEval_mul, m168_bEval_scaleRow, m168_uEval_const, m168_bEval_mul,
              m168_bEval_add, m168_bEval_mul, m168_bEval_mul,
              hdl, hml, hwl, hy2l, hxyl, hgl]
          unfold sq; rfl
        have hR : (sq g3 * m168_natF 176) * m168_bEval eqB_bpoly g2 g3 =
                  m168_bEval rhs_bp g2 g3 := by
          dsimp only [rhs_bp]
          rw [m168_bEval_mul, m168_bEval_scaleRow, m168_uEval_const, hy2l, mul_comm (sq g3) (m168_natF 176)]
        rw [hL, hR]
        exact m168_bEval_eqB g2 g3 rfl
      rw [hFact] at hscaled
      have hPrePos : (0 : F) < m168_natF 176 * (sq g3 * g1_num) :=
        OrderedField.mul_pos (m168_natF_succ_pos 175)
          (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt hg3)) hg1nPos)
      apply eq_of_mul_right_cancel (ne_of_gt hPrePos)
      rw [zero_mul, mul_comm _ (m168_natF 176 * (sq g3 * g1_num))]
      exact hscaled

    -- Step 4: Bezout elimination U * eqA + V * eqB = g3^4 * (11*g3 - 6)^2 * (5*g3^2 + 48*g3 - 36) * (361*g3^2 - 240*g3 - 180) = 0
    let U_bpoly : List (List m168_SInt) :=
      [[⟨0, 0⟩, ⟨174960, 0⟩, ⟨0, 1283040⟩, ⟨3979368, 0⟩, ⟨0, 6597936⟩, ⟨6331851, 0⟩, ⟨0, 3580110⟩, ⟨972015, 0⟩, ⟨43681, 0⟩],
       [⟨174960, 0⟩, ⟨0, 991440⟩, ⟨2015928, 0⟩, ⟨0, 1138536⟩, ⟨0, 1376541⟩, ⟨1459755, 0⟩, ⟨534468, 0⟩, ⟨0, 676390⟩],
       [⟨466560, 0⟩, ⟨0, 3888000⟩, ⟨13647528, 0⟩, ⟨0, 25795044⟩, ⟨27703962, 0⟩, ⟨0, 16230819⟩, ⟨4374997, 0⟩, ⟨0, 278179⟩]]
    let V_bpoly : List (List m168_SInt) :=
      [[⟨0, 3240⟩, ⟨21060, 0⟩, ⟨0, 56142⟩, ⟨73359, 0⟩, ⟨0, 44944⟩, ⟨9713, 0⟩],
       [⟨0, 3240⟩, ⟨21060, 0⟩, ⟨0, 53442⟩, ⟨63459, 0⟩, ⟨0, 31141⟩, ⟨2299, 0⟩]]
    let q21 := (m168_natF 5 * sq g3 + m168_natF 48 * g3) - m168_natF 36
    let q5  := (m168_natF 361 * sq g3 - m168_natF 240 * g3) - m168_natF 180

    have hBez : (sq (sq g3) * sq d) * (q21 * q5) = 0 := by
      have hcomb : m168_bEval (m168_bAdd (m168_bMul U_bpoly eqA_bpoly)
                                         (m168_bMul V_bpoly eqB_bpoly)) g2 g3 = 0 := by
        rw [m168_bEval_add, m168_bEval_mul, m168_bEval_mul, heqA_zero, heqB_zero,
            mul_zero, mul_zero, add_zero]
      let Y := m168_bVarY
      let y2 := m168_bMul Y Y
      let d_bp := m168_bSub (m168_bMul (m168_bConst 11) Y) (m168_bConst 6)
      let q21_bp := m168_bSub (m168_bAdd (m168_bMul (m168_bConst 5) y2) (m168_bMul (m168_bConst 48) Y))
                              (m168_bConst 36)
      let q5_bp  := m168_bSub (m168_bSub (m168_bMul (m168_bConst 361) y2) (m168_bMul (m168_bConst 240) Y))
                              (m168_bConst 180)
      let tgt_bp := m168_bMul (m168_bMul (m168_bMul y2 y2) (m168_bMul d_bp d_bp))
                              (m168_bMul q21_bp q5_bp)
      have hTgt : (sq (sq g3) * sq d) * (q21 * q5) = m168_bEval tgt_bp g2 g3 := by
        dsimp only [tgt_bp, q21_bp, q5_bp, d_bp, y2, Y, q21, q5, d]
        unfold sq
        repeat (first | rw [m168_bEval_sub] | rw [m168_bEval_add] | rw [m168_bEval_mul] | rw [m168_bEval_const] | rw [m168_bEval_varX] | rw [m168_bEval_varY])
      rw [hTgt, ← m168_bEval_eqB g2 g3 (rfl : m168_bEqB (m168_bAdd (m168_bMul U_bpoly eqA_bpoly) (m168_bMul V_bpoly eqB_bpoly)) tgt_bp = true)]
      exact hcomb

    have hPre2Pos : (0 : F) < sq (sq g3) * sq d :=
      OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hg3))))
                           (sq_pos_of_ne_zero (ne_of_gt hdPos))
    have hq_prod : q21 * q5 = 0 := by
      apply eq_of_mul_right_cancel (ne_of_gt hPre2Pos)
      rw [zero_mul, mul_comm (q21 * q5) _]
      exact hBez

    have hSplit : sq (m168_natF 5 * g3 + m168_natF 24) = m168_natF 36 * m168_natF 21 ∨
                  sq (m168_natF 361 * g3 - m168_natF 120) = m168_natF 15876 * m168_natF 5 := by
      cases m168_eq_zero_or_eq_zero_of_mul_eq_zero hq_prod with
      | inl h21 =>
          refine Or.inl ?_
          have hid : sq (m168_natF 5 * g3 + m168_natF 24) - m168_natF 36 * m168_natF 21 =
                     m168_natF 5 * q21 := by
            let L_u := m168_uSub (m168_uMul (m168_uAdd (m168_uMul (m168_uConst 5) m168_uVar) (m168_uConst 24))
                                            (m168_uAdd (m168_uMul (m168_uConst 5) m168_uVar) (m168_uConst 24)))
                                 (m168_uMul (m168_uConst 36) (m168_uConst 21))
            let R_u := m168_uMul (m168_uConst 5)
                        (m168_uSub (m168_uAdd (m168_uMul (m168_uConst 5) (m168_uMul m168_uVar m168_uVar))
                                              (m168_uMul (m168_uConst 48) m168_uVar))
                                   (m168_uConst 36))
            have hL : sq (m168_natF 5 * g3 + m168_natF 24) - m168_natF 36 * m168_natF 21 =
                      m168_uEval L_u g3 := by
              unfold sq
              dsimp only [L_u]
              repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
            have hR : m168_natF 5 * q21 = m168_uEval R_u g3 := by
              dsimp only [R_u, q21]
              unfold sq
              repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
            rw [hL, hR]
            exact m168_uEval_eqB g3 rfl
          rw [h21, mul_zero] at hid
          have hadd := congrArg (fun z => z + m168_natF 36 * m168_natF 21) hid
          dsimp only at hadd
          rw [sub_add_cancel, zero_add] at hadd
          exact hadd
      | inr h5 =>
          refine Or.inr ?_
          have hid : sq (m168_natF 361 * g3 - m168_natF 120) - m168_natF 15876 * m168_natF 5 =
                     m168_natF 361 * q5 := by
            let L_u := m168_uSub (m168_uMul (m168_uSub (m168_uMul (m168_uConst 361) m168_uVar) (m168_uConst 120))
                                            (m168_uSub (m168_uMul (m168_uConst 361) m168_uVar) (m168_uConst 120)))
                                 (m168_uMul (m168_uConst 15876) (m168_uConst 5))
            let R_u := m168_uMul (m168_uConst 361)
                        (m168_uSub (m168_uSub (m168_uMul (m168_uConst 361) (m168_uMul m168_uVar m168_uVar))
                                              (m168_uMul (m168_uConst 240) m168_uVar))
                                   (m168_uConst 180))
            have hL : sq (m168_natF 361 * g3 - m168_natF 120) - m168_natF 15876 * m168_natF 5 =
                      m168_uEval L_u g3 := by
              unfold sq
              dsimp only [L_u]
              repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
            have hR : m168_natF 361 * q5 = m168_uEval R_u g3 := by
              dsimp only [R_u, q5]
              unfold sq
              repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
            rw [hL, hR]
            exact m168_uEval_eqB g3 rfl
          rw [h5, mul_zero] at hid
          have hadd := congrArg (fun z => z + m168_natF 15876 * m168_natF 5) hid
          dsimp only at hadd
          rw [sub_add_cancel, zero_add] at hadd
          exact hadd

    refine ⟨hSplit, ?_⟩
    cases hSplit with
    | inl h21 =>
        refine Or.inl ⟨(m168_natF 5 * g3 + m168_natF 24) / m168_natF 6, ?_⟩
        have h6Ne : (m168_natF 6 : F) ≠ 0 := ne_of_gt (m168_natF_succ_pos 5)
        have h36Pos : (0 : F) < m168_natF 6 * m168_natF 6 :=
          OrderedField.mul_pos (m168_natF_succ_pos 5) (m168_natF_succ_pos 5)
        apply eq_of_mul_right_cancel (ne_of_gt h36Pos)
        unfold sq
        rw [mul_mul_mul_comm _ _ (m168_natF 6) (m168_natF 6), div_mul_cancel _ h6Ne]
        change sq (m168_natF 5 * g3 + m168_natF 24) = m168_natF 21 * (m168_natF 6 * m168_natF 6)
        rw [h21, ← m168_natF_mul 6 6, mul_comm (m168_natF 21)]
    | inr h5 =>
        refine Or.inr ⟨(m168_natF 361 * g3 - m168_natF 120) / m168_natF 126, ?_⟩
        have h126Ne : (m168_natF 126 : F) ≠ 0 := ne_of_gt (m168_natF_succ_pos 125)
        have h126SqPos : (0 : F) < m168_natF 126 * m168_natF 126 :=
          OrderedField.mul_pos (m168_natF_succ_pos 125) (m168_natF_succ_pos 125)
        apply eq_of_mul_right_cancel (ne_of_gt h126SqPos)
        unfold sq
        rw [mul_mul_mul_comm _ _ (m168_natF 126) (m168_natF 126), div_mul_cancel _ h126Ne]
        change sq (m168_natF 361 * g3 - m168_natF 120) = m168_natF 5 * (m168_natF 126 * m168_natF 126)
        rw [h5, ← m168_natF_mul 126 126, mul_comm (m168_natF 5)]

  -- Part 3: Explicit positive 5-element witness whenever F contains r > 0 with sq r = 21
  · intro r hrPos hrSq
    -- First deduce 2*r > 9 (since (2*r)^2 = 84 > 81 = 9^2 and 2*r + 9 > 0)!
    have h2r_gt_9 : (m168_natF 9 : F) < m168_natF 2 * r := by
      have hdiff_sq : (m168_natF 2 * r - m168_natF 9) * (m168_natF 2 * r + m168_natF 9) = m168_natF 3 := by
        have h84 : (m168_natF 2 * r - m168_natF 9) * (m168_natF 2 * r + m168_natF 9) =
                   m168_natF 4 * sq r - m168_natF 81 := by
          let L_u := m168_uMul (m168_uSub (m168_uMul (m168_uConst 2) m168_uVar) (m168_uConst 9))
                               (m168_uAdd (m168_uMul (m168_uConst 2) m168_uVar) (m168_uConst 9))
          let R_u := m168_uSub (m168_uMul (m168_uConst 4) (m168_uMul m168_uVar m168_uVar)) (m168_uConst 81)
          have hL : (m168_natF 2 * r - m168_natF 9) * (m168_natF 2 * r + m168_natF 9) = m168_uEval L_u r := by
            dsimp only [L_u]
            repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
          have hR : m168_natF 4 * sq r - m168_natF 81 = m168_uEval R_u r := by
            unfold sq; dsimp only [R_u]
            repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
          rw [hL, hR]; exact m168_uEval_eqB r rfl
        rw [h84, hrSq, ← m168_natF_mul 4 21]
        exact m168_natF_sub_of_add (rfl : 81 + 3 = 84)
      have hsumPos : (0 : F) < m168_natF 2 * r + m168_natF 9 :=
        add_pos (OrderedField.mul_pos (m168_natF_succ_pos 1) hrPos) (m168_natF_succ_pos 8)
      apply lt_of_sub_pos
      have hp : (0 : F) < (m168_natF 2 * r - m168_natF 9) * (m168_natF 2 * r + m168_natF 9) := by
        rw [hdiff_sq]; exact m168_natF_succ_pos 2
      have hm := OrderedField.mul_pos hp (inv_pos hsumPos)
      rw [mul_assoc, mul_inv_cancel (ne_of_gt hsumPos), mul_one] at hm
      exact hm
    have h2r_sub_9 : (0 : F) < m168_natF 2 * r - m168_natF 9 := sub_pos_of_lt h2r_gt_9

    let g1 := (m168_natF 3 * r - m168_natF 7) / m168_natF 14
    let g2 : F := m168_natF 2
    let g3 := (m168_natF 6 * r - m168_natF 24) / m168_natF 5
    let lv := (m168_natF 15 * r - m168_natF 63) / m168_natF 14
    let cv := (m168_natF 10 * r - m168_natF 42) / m168_natF 9
    let k  := (lv * (g2 + g3)) / m168_natF 9

    have hg1Pos : (0 : F) < g1 := by
      apply div_pos _ (m168_natF_succ_pos 13)
      have hid : m168_natF 2 * (m168_natF 3 * r - m168_natF 7) =
                 m168_natF 3 * (m168_natF 2 * r - m168_natF 9) + m168_natF 13 := by
        have hL : m168_natF 2 * (m168_natF 3 * r - m168_natF 7) =
                  m168_uEval (m168_uMul (m168_uConst 2) (m168_uSub (m168_uMul (m168_uConst 3) m168_uVar) (m168_uConst 7))) r := by
          repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
        have hR : m168_natF 3 * (m168_natF 2 * r - m168_natF 9) + m168_natF 13 =
                  m168_uEval (m168_uAdd (m168_uMul (m168_uConst 3) (m168_uSub (m168_uMul (m168_uConst 2) m168_uVar) (m168_uConst 9))) (m168_uConst 13)) r := by
          repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
        rw [hL, hR]; exact m168_uEval_eqB r rfl
      have h2pos : (0 : F) < m168_natF 2 * (m168_natF 3 * r - m168_natF 7) := by
        rw [hid]; exact add_pos (OrderedField.mul_pos (m168_natF_succ_pos 2) h2r_sub_9) (m168_natF_succ_pos 12)
      have hm := OrderedField.mul_pos (inv_pos (m168_natF_succ_pos 1)) h2pos
      rw [← mul_assoc, inv_mul_cancel (ne_of_gt (m168_natF_succ_pos 1)), one_mul] at hm
      exact hm
    have hg2Pos : (0 : F) < g2 := m168_natF_succ_pos 1
    have hg3Pos : (0 : F) < g3 := by
      apply div_pos _ (m168_natF_succ_pos 4)
      have hid : m168_natF 6 * r - m168_natF 24 =
                 m168_natF 3 * (m168_natF 2 * r - m168_natF 9) + m168_natF 3 := by
        have hL : m168_natF 6 * r - m168_natF 24 =
                  m168_uEval (m168_uSub (m168_uMul (m168_uConst 6) m168_uVar) (m168_uConst 24)) r := by
          repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
        have hR : m168_natF 3 * (m168_natF 2 * r - m168_natF 9) + m168_natF 3 =
                  m168_uEval (m168_uAdd (m168_uMul (m168_uConst 3) (m168_uSub (m168_uMul (m168_uConst 2) m168_uVar) (m168_uConst 9))) (m168_uConst 3)) r := by
          repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
        rw [hL, hR]; exact m168_uEval_eqB r rfl
      rw [hid]; exact add_pos (OrderedField.mul_pos (m168_natF_succ_pos 2) h2r_sub_9) (m168_natF_succ_pos 2)
    have hlvPos : (0 : F) < lv := by
      apply div_pos _ (m168_natF_succ_pos 13)
      have hid : m168_natF 2 * (m168_natF 15 * r - m168_natF 63) =
                 m168_natF 15 * (m168_natF 2 * r - m168_natF 9) + m168_natF 9 := by
        have hL : m168_natF 2 * (m168_natF 15 * r - m168_natF 63) =
                  m168_uEval (m168_uMul (m168_uConst 2) (m168_uSub (m168_uMul (m168_uConst 15) m168_uVar) (m168_uConst 63))) r := by
          repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
        have hR : m168_natF 15 * (m168_natF 2 * r - m168_natF 9) + m168_natF 9 =
                  m168_uEval (m168_uAdd (m168_uMul (m168_uConst 15) (m168_uSub (m168_uMul (m168_uConst 2) m168_uVar) (m168_uConst 9))) (m168_uConst 9)) r := by
          repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
        rw [hL, hR]; exact m168_uEval_eqB r rfl
      have h2pos : (0 : F) < m168_natF 2 * (m168_natF 15 * r - m168_natF 63) := by
        rw [hid]; exact add_pos (OrderedField.mul_pos (m168_natF_succ_pos 14) h2r_sub_9) (m168_natF_succ_pos 8)
      have hm := OrderedField.mul_pos (inv_pos (m168_natF_succ_pos 1)) h2pos
      rw [← mul_assoc, inv_mul_cancel (ne_of_gt (m168_natF_succ_pos 1)), one_mul] at hm
      exact hm
    have hcvPos : (0 : F) < cv := by
      apply div_pos _ (m168_natF_succ_pos 8)
      have hid : m168_natF 10 * r - m168_natF 42 =
                 m168_natF 5 * (m168_natF 2 * r - m168_natF 9) + m168_natF 3 := by
        have hL : m168_natF 10 * r - m168_natF 42 =
                  m168_uEval (m168_uSub (m168_uMul (m168_uConst 10) m168_uVar) (m168_uConst 42)) r := by
          repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
        have hR : m168_natF 5 * (m168_natF 2 * r - m168_natF 9) + m168_natF 3 =
                  m168_uEval (m168_uAdd (m168_uMul (m168_uConst 5) (m168_uSub (m168_uMul (m168_uConst 2) m168_uVar) (m168_uConst 9))) (m168_uConst 3)) r := by
          repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
        rw [hL, hR]; exact m168_uEval_eqB r rfl
      rw [hid]; exact add_pos (OrderedField.mul_pos (m168_natF_succ_pos 4) h2r_sub_9) (m168_natF_succ_pos 2)
    have hkPos : (0 : F) < k :=
      div_pos (OrderedField.mul_pos hlvPos (add_pos hg2Pos hg3Pos)) (m168_natF_succ_pos 8)

    -- Clear denominators using g1N = 14*g1, g3N = 5*g3, lvN = 14*lv, cvN = 9*cv, kN = 630*k:
    have h14Ne : (m168_natF 14 : F) ≠ 0 := ne_of_gt (m168_natF_succ_pos 13)
    have h5Ne  : (m168_natF 5 : F) ≠ 0 := ne_of_gt (m168_natF_succ_pos 4)
    have h9Ne  : (m168_natF 9 : F) ≠ 0 := ne_of_gt (m168_natF_succ_pos 8)
    let g1N := m168_natF 3 * r - m168_natF 7
    let g3N := m168_natF 6 * r - m168_natF 24
    let lvN := m168_natF 15 * r - m168_natF 63
    let cvN := m168_natF 10 * r - m168_natF 42
    have hg1_c : g1 * m168_natF 14 = g1N := div_mul_cancel g1N h14Ne
    have hg3_c : g3 * m168_natF 5  = g3N := div_mul_cancel g3N h5Ne
    have hlv_c : lv * m168_natF 14 = lvN := div_mul_cancel lvN h14Ne
    have hcv_c : cv * m168_natF 9  = cvN := div_mul_cancel cvN h9Ne
    have h23_c : (g2 + g3) * m168_natF 5 = m168_natF 10 + g3N := by
      rw [add_mul, hg3_c]; dsimp only [g2]; rw [← m168_natF_mul 2 5]
    have h12_c : (g1 + g2) * m168_natF 14 = g1N + m168_natF 28 := by
      rw [add_mul, hg1_c]; dsimp only [g2]; rw [← m168_natF_mul 2 14]
    have h123_c : ((g1 + g2) + g3) * m168_natF 70 =
                  m168_natF 5 * (g1N + m168_natF 28) + m168_natF 14 * g3N := by
      have h70a : (m168_natF 70 : F) = m168_natF 14 * m168_natF 5 := m168_natF_mul 14 5
      rw [h70a, add_mul (g1 + g2) g3 _, ← mul_assoc (g1 + g2) (m168_natF 14) (m168_natF 5),
          h12_c, mul_comm (g1N + m168_natF 28) (m168_natF 5),
          mul_comm (m168_natF 14) (m168_natF 5), ← mul_assoc g3 (m168_natF 5) (m168_natF 14),
          hg3_c, mul_comm g3N (m168_natF 14)]
    have hk_c : (k * m168_natF 9) * m168_natF 70 = lvN * (m168_natF 10 + g3N) := by
      dsimp only [k]
      have h70a : (m168_natF 70 : F) = m168_natF 14 * m168_natF 5 := m168_natF_mul 14 5
      rw [div_mul_cancel _ h9Ne, h70a, mul_mul_mul_comm lv (g2 + g3) (m168_natF 14) (m168_natF 5),
          hlv_c, h23_c]

    have hmin_zero : sq r - m168_natF 21 = 0 := by rw [hrSq, sub_self]

    -- Compact literal univariate polynomial lists in `r` (instant `rfl` evaluation!):
    let g1N_u : List m168_SInt := [⟨0, 7⟩, ⟨3, 0⟩]
    let g3N_u : List m168_SInt := [⟨0, 24⟩, ⟨6, 0⟩]
    let lvN_u : List m168_SInt := [⟨0, 63⟩, ⟨15, 0⟩]
    let cvN_u : List m168_SInt := [⟨0, 42⟩, ⟨10, 0⟩]
    let c10_g3_u : List m168_SInt := [⟨0, 14⟩, ⟨6, 0⟩]
    let g1_28_u  : List m168_SInt := [⟨21, 0⟩, ⟨3, 0⟩]
    let k630_u : List m168_SInt := m168_uMul lvN_u c10_g3_u
    let min_u  : List m168_SInt := [⟨0, 21⟩, ⟨0, 0⟩, ⟨1, 0⟩]
    have hg1N_ev : m168_uEval g1N_u r = g1N := by
      have h1 : g1N = m168_uEval (m168_uSub (m168_uMul (m168_uConst 3) m168_uVar) (m168_uConst 7)) r := by
        dsimp only [g1N]; rw [m168_uEval_sub, m168_uEval_mul, m168_uEval_const, m168_uEval_var, m168_uEval_const]
      rw [h1]; exact m168_uEval_eqB r rfl
    have hg3N_ev : m168_uEval g3N_u r = g3N := by
      have h1 : g3N = m168_uEval (m168_uSub (m168_uMul (m168_uConst 6) m168_uVar) (m168_uConst 24)) r := by
        dsimp only [g3N]; rw [m168_uEval_sub, m168_uEval_mul, m168_uEval_const, m168_uEval_var, m168_uEval_const]
      rw [h1]; exact m168_uEval_eqB r rfl
    have hlvN_ev : m168_uEval lvN_u r = lvN := by
      have h1 : lvN = m168_uEval (m168_uSub (m168_uMul (m168_uConst 15) m168_uVar) (m168_uConst 63)) r := by
        dsimp only [lvN]; rw [m168_uEval_sub, m168_uEval_mul, m168_uEval_const, m168_uEval_var, m168_uEval_const]
      rw [h1]; exact m168_uEval_eqB r rfl
    have hcvN_ev : m168_uEval cvN_u r = cvN := by
      have h1 : cvN = m168_uEval (m168_uSub (m168_uMul (m168_uConst 10) m168_uVar) (m168_uConst 42)) r := by
        dsimp only [cvN]; rw [m168_uEval_sub, m168_uEval_mul, m168_uEval_const, m168_uEval_var, m168_uEval_const]
      rw [h1]; exact m168_uEval_eqB r rfl
    have hc10_ev : m168_uEval c10_g3_u r = m168_natF 10 + g3N := by
      rw [← hg3N_ev, ← m168_uEval_const (F := F) 10, ← m168_uEval_add]
      exact m168_uEval_eqB r rfl
    have hg128_ev : m168_uEval g1_28_u r = g1N + m168_natF 28 := by
      rw [← hg1N_ev, ← m168_uEval_const (F := F) 28, ← m168_uEval_add]
      exact m168_uEval_eqB r rfl
    have hk630_ev : m168_uEval k630_u r = lvN * (m168_natF 10 + g3N) := by
      dsimp only [k630_u]; rw [m168_uEval_mul, hlvN_ev, hc10_ev]
    have hmin_eval : m168_uEval min_u r = 0 := by
      have h1 : sq r - m168_natF 21 = m168_uEval (m168_uSub (m168_uMul m168_uVar m168_uVar) (m168_uConst 21)) r := by
        unfold sq; rw [m168_uEval_sub, m168_uEval_mul, m168_uEval_var, m168_uEval_const]
      have h2 : m168_uEval min_u r = sq r - m168_natF 21 := by
        rw [h1]; exact m168_uEval_eqB r rfl
      rw [h2, hmin_zero]
    have hcn : ∀ n : Nat, m168_uEval [⟨n, 0⟩] r = (m168_natF n : F) :=
      fun n => m168_uEval_const n r

    refine ⟨g1, g2, g3, lv, cv, k, hg1Pos, hg2Pos, hg3Pos, hlvPos, hcvPos, hkPos, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1) ZC.a2 = k * 11: multiply both sides by 9 * 70
    · dsimp only [m168_diagCBridgeBiquad, Z6, m168_Z6]
      apply eq_of_mul_right_cancel h9Ne
      apply eq_of_mul_right_cancel (ne_of_gt (m168_natF_succ_pos 69))
      rw [mul_assoc (cv * ((g1 + g2) + g3)) (m168_natF 9) (m168_natF 70),
          mul_mul_mul_comm cv ((g1 + g2) + g3) (m168_natF 9) (m168_natF 70), hcv_c, h123_c,
          mul_comm k (m168_natF 11), mul_assoc (m168_natF 11) k (m168_natF 9),
          mul_assoc (m168_natF 11) (k * m168_natF 9) (m168_natF 70), hk_c]
      let L_u := m168_uMul cvN_u (m168_uAdd (m168_uMul [⟨5, 0⟩] g1_28_u) (m168_uMul [⟨14, 0⟩] g3N_u))
      let R_u := m168_uMul [⟨11, 0⟩] k630_u
      have hL : cvN * (m168_natF 5 * (g1N + m168_natF 28) + m168_natF 14 * g3N) = m168_uEval L_u r := by
        dsimp only [L_u]
        have hc5 : m168_uEval [⟨5, 0⟩] r = (m168_natF 5 : F) := hcn 5
        have hc14 : m168_uEval [⟨14, 0⟩] r = (m168_natF 14 : F) := hcn 14
        rw [m168_uEval_mul, m168_uEval_add, m168_uEval_mul, m168_uEval_mul, hcvN_ev, hc5, hg128_ev, hc14, hg3N_ev]
      have hR : m168_natF 11 * (lvN * (m168_natF 10 + g3N)) = m168_uEval R_u r := by
        dsimp only [R_u]
        have hc11 : m168_uEval [⟨11, 0⟩] r = (m168_natF 11 : F) := hcn 11
        rw [m168_uEval_mul, hc11, hk630_ev]
      rw [hL, hR]
      exact m168_uEval_eqB r rfl
    -- 2) ZC.a1 = k * 12: multiply both sides by 9 * 70
    · dsimp only [m168_diagCBridgeBiquad, Z6, m168_Z6]
      apply eq_of_mul_right_cancel h9Ne
      apply eq_of_mul_right_cancel (ne_of_gt (m168_natF_succ_pos 69))
      have hLHS : ((cv * lv + g1 * (g2 + g3)) * m168_natF 9) * m168_natF 70 =
                  m168_natF 5 * (cvN * lvN) + m168_natF 9 * (g1N * (m168_natF 10 + g3N)) := by
        have h70a : (m168_natF 70 : F) = m168_natF 14 * m168_natF 5 := m168_natF_mul 14 5
        rw [add_mul, add_mul]
        have pA : ((cv * lv) * m168_natF 9) * m168_natF 70 = m168_natF 5 * (cvN * lvN) := by
          rw [h70a, mul_assoc cv lv (m168_natF 9), mul_comm lv (m168_natF 9),
              ← mul_assoc cv (m168_natF 9) lv, hcv_c,
              ← mul_assoc (cvN * lv) (m168_natF 14) (m168_natF 5),
              mul_assoc cvN lv (m168_natF 14), hlv_c, mul_comm _ (m168_natF 5)]
        have pB : ((g1 * (g2 + g3)) * m168_natF 9) * m168_natF 70 =
                  m168_natF 9 * (g1N * (m168_natF 10 + g3N)) := by
          rw [mul_comm _ (m168_natF 9), mul_assoc (m168_natF 9) (g1 * (g2 + g3)) (m168_natF 70),
              h70a, mul_mul_mul_comm g1 (g2 + g3) (m168_natF 14) (m168_natF 5), hg1_c, h23_c]
        rw [pA, pB]
      rw [hLHS, mul_comm k (m168_natF 12), mul_assoc (m168_natF 12) k (m168_natF 9),
          mul_assoc (m168_natF 12) (k * m168_natF 9) (m168_natF 70), hk_c]
      have hdiff0 : (m168_natF 5 * (cvN * lvN) + m168_natF 9 * (g1N * (m168_natF 10 + g3N))) -
                    m168_natF 12 * (lvN * (m168_natF 10 + g3N)) =
                    m168_uEval (m168_uMul [⟨0, 168⟩] min_u) r := by
        let L_u := m168_uSub
          (m168_uAdd (m168_uMul [⟨5, 0⟩] (m168_uMul cvN_u lvN_u))
                     (m168_uMul [⟨9, 0⟩] (m168_uMul g1N_u c10_g3_u)))
          (m168_uMul [⟨12, 0⟩] k630_u)
        have hc5 : m168_uEval [⟨5, 0⟩] r = (m168_natF 5 : F) := hcn 5
        have hc9 : m168_uEval [⟨9, 0⟩] r = (m168_natF 9 : F) := hcn 9
        have hc12 : m168_uEval [⟨12, 0⟩] r = (m168_natF 12 : F) := hcn 12
        have hL : (m168_natF 5 * (cvN * lvN) + m168_natF 9 * (g1N * (m168_natF 10 + g3N))) -
                  m168_natF 12 * (lvN * (m168_natF 10 + g3N)) = m168_uEval L_u r := by
          dsimp only [L_u]
          rw [m168_uEval_sub, m168_uEval_add, m168_uEval_mul, m168_uEval_mul, m168_uEval_mul,
              m168_uEval_mul, m168_uEval_mul, hc5, hcvN_ev, hlvN_ev, hc9, hg1N_ev, hc10_ev, hc12, hk630_ev]
        rw [hL]
        exact m168_uEval_eqB r rfl
      rw [m168_uEval_mul, hmin_eval, mul_zero] at hdiff0
      have ha := congrArg (fun z => z + m168_natF 12 * (lvN * (m168_natF 10 + g3N))) hdiff0
      dsimp only at ha; rw [sub_add_cancel, zero_add] at ha; exact ha
    -- 3) ZC.a0 = k * 9: immediate from definition of k!
    · dsimp only [m168_diagCBridgeBiquad, Z6, m168_Z6, k]
      exact (div_mul_cancel (lv * (g2 + g3)) h9Ne).symm
    -- 4) ZC.b2 = k * 6: multiply both sides by 9 * 70
    · dsimp only [m168_diagCBridgeBiquad, Z6, m168_Z6]
      apply eq_of_mul_right_cancel h9Ne
      apply eq_of_mul_right_cancel (ne_of_gt (m168_natF_succ_pos 69))
      have hLHS : (((cv * g3) * (g1 + g2)) * m168_natF 9) * m168_natF 70 =
                  (cvN * g3N) * (g1N + m168_natF 28) := by
        have h70a : (m168_natF 70 : F) = m168_natF 5 * m168_natF 14 := m168_natF_mul 5 14
        rw [mul_assoc (cv * g3) (g1 + g2) (m168_natF 9), mul_comm (g1 + g2) (m168_natF 9),
            ← mul_assoc (cv * g3) (m168_natF 9) (g1 + g2),
            mul_assoc cv g3 (m168_natF 9), mul_comm g3 (m168_natF 9),
            ← mul_assoc cv (m168_natF 9) g3, hcv_c, h70a,
            mul_mul_mul_comm (cvN * g3) (g1 + g2) (m168_natF 5) (m168_natF 14),
            mul_assoc cvN g3 (m168_natF 5), hg3_c, h12_c]
      rw [hLHS, mul_comm k (m168_natF 6), mul_assoc (m168_natF 6) k (m168_natF 9),
          mul_assoc (m168_natF 6) (k * m168_natF 9) (m168_natF 70), hk_c]
      have hdiff0 : (cvN * g3N) * (g1N + m168_natF 28) -
                    m168_natF 6 * (lvN * (m168_natF 10 + g3N)) =
                    m168_uEval (m168_uMul [⟨0, 756⟩, ⟨180, 0⟩] min_u) r := by
        let L_u := m168_uSub (m168_uMul (m168_uMul cvN_u g3N_u) g1_28_u) (m168_uMul [⟨6, 0⟩] k630_u)
        have hc6 : m168_uEval [⟨6, 0⟩] r = (m168_natF 6 : F) := hcn 6
        have hL : (cvN * g3N) * (g1N + m168_natF 28) -
                  m168_natF 6 * (lvN * (m168_natF 10 + g3N)) = m168_uEval L_u r := by
          dsimp only [L_u]
          rw [m168_uEval_sub, m168_uEval_mul, m168_uEval_mul, m168_uEval_mul, hcvN_ev, hg3N_ev, hg128_ev, hc6, hk630_ev]
        rw [hL]
        exact m168_uEval_eqB r rfl
      rw [m168_uEval_mul, hmin_eval, mul_zero] at hdiff0
      have ha := congrArg (fun z => z + m168_natF 6 * (lvN * (m168_natF 10 + g3N))) hdiff0
      dsimp only at ha; rw [sub_add_cancel, zero_add] at ha; exact ha
    -- 5) ZC.b1 = k * 9: multiply both sides by (9 * 70) * 14
    · dsimp only [m168_diagCBridgeBiquad, Z6, m168_Z6]
      apply eq_of_mul_right_cancel h9Ne
      apply eq_of_mul_right_cancel (ne_of_gt (m168_natF_succ_pos 69))
      apply eq_of_mul_right_cancel h14Ne
      have hLHS : ((((cv * lv) * (g1 + g2) + (g1 * g2) * g3) * m168_natF 9) * m168_natF 70) * m168_natF 14 =
                  m168_natF 5 * ((cvN * lvN) * (g1N + m168_natF 28)) +
                  m168_natF 252 * (g1N * g3N) := by
        have h70a : (m168_natF 70 : F) = m168_natF 14 * m168_natF 5 := m168_natF_mul 14 5
        rw [add_mul, add_mul, add_mul]
        have pA : ((((cv * lv) * (g1 + g2)) * m168_natF 9) * m168_natF 70) * m168_natF 14 =
                  m168_natF 5 * ((cvN * lvN) * (g1N + m168_natF 28)) := by
          rw [h70a, mul_assoc (cv * lv) (g1 + g2) (m168_natF 9), mul_comm (g1 + g2) (m168_natF 9),
              ← mul_assoc (cv * lv) (m168_natF 9) (g1 + g2),
              mul_assoc cv lv (m168_natF 9), mul_comm lv (m168_natF 9),
              ← mul_assoc cv (m168_natF 9) lv, hcv_c,
              mul_mul_mul_comm (cvN * lv) (g1 + g2) (m168_natF 14) (m168_natF 5),
              mul_assoc cvN lv (m168_natF 14), hlv_c,
              mul_assoc (cvN * lvN) ((g1 + g2) * m168_natF 5) (m168_natF 14),
              mul_comm (g1 + g2) (m168_natF 5), mul_assoc (m168_natF 5) (g1 + g2) (m168_natF 14),
              h12_c, ← mul_assoc (cvN * lvN) (m168_natF 5) _,
              mul_comm (cvN * lvN) (m168_natF 5), mul_assoc (m168_natF 5) (cvN * lvN) _]
        have pB : ((((g1 * g2) * g3) * m168_natF 9) * m168_natF 70) * m168_natF 14 =
                  m168_natF 252 * (g1N * g3N) := by
          dsimp only [g2]
          rw [mul_comm g1 (m168_natF 2), mul_assoc (m168_natF 2) g1 g3,
              mul_assoc (m168_natF 2) (g1 * g3) (m168_natF 9),
              mul_comm (g1 * g3) (m168_natF 9),
              ← mul_assoc (m168_natF 2) (m168_natF 9) (g1 * g3), ← m168_natF_mul 2 9,
              h70a, mul_assoc (m168_natF (2 * 9)) (g1 * g3) (m168_natF 14 * m168_natF 5),
              mul_mul_mul_comm g1 g3 (m168_natF 14) (m168_natF 5), hg1_c, hg3_c,
              mul_comm (m168_natF (2 * 9)) (g1N * g3N),
              mul_assoc (g1N * g3N) (m168_natF (2 * 9)) (m168_natF 14),
              ← m168_natF_mul (2 * 9) 14,
              mul_comm (g1N * g3N) (m168_natF ((2 * 9) * 14))]
        rw [pA, pB]
      rw [hLHS, mul_comm k (m168_natF 9), mul_assoc (m168_natF 9) k (m168_natF 9),
          mul_assoc (m168_natF 9) (k * m168_natF 9) (m168_natF 70), hk_c,
          mul_comm _ (m168_natF 14), ← mul_assoc (m168_natF 14) (m168_natF 9) _,
          ← m168_natF_mul 14 9]
      have hdiff0 : (m168_natF 5 * ((cvN * lvN) * (g1N + m168_natF 28)) + m168_natF 252 * (g1N * g3N)) -
                    m168_natF (14 * 9) * (lvN * (m168_natF 10 + g3N)) =
                    m168_uEval (m168_uMul [⟨0, 9954⟩, ⟨2250, 0⟩] min_u) r := by
        let L_u := m168_uSub
          (m168_uAdd (m168_uMul [⟨5, 0⟩] (m168_uMul (m168_uMul cvN_u lvN_u) g1_28_u))
                     (m168_uMul [⟨252, 0⟩] (m168_uMul g1N_u g3N_u)))
          (m168_uMul [⟨126, 0⟩] k630_u)
        have hc5 : m168_uEval [⟨5, 0⟩] r = (m168_natF 5 : F) := hcn 5
        have hc252 : m168_uEval [⟨252, 0⟩] r = (m168_natF 252 : F) := hcn 252
        have hc126 : m168_uEval [⟨126, 0⟩] r = (m168_natF (14 * 9) : F) := hcn 126
        have hL : (m168_natF 5 * ((cvN * lvN) * (g1N + m168_natF 28)) + m168_natF 252 * (g1N * g3N)) -
                  m168_natF (14 * 9) * (lvN * (m168_natF 10 + g3N)) = m168_uEval L_u r := by
          dsimp only [L_u]
          rw [m168_uEval_sub, m168_uEval_add, m168_uEval_mul, m168_uEval_mul, m168_uEval_mul,
              m168_uEval_mul, m168_uEval_mul, m168_uEval_mul, hc5, hcvN_ev, hlvN_ev, hg128_ev,
              hc252, hg1N_ev, hg3N_ev, hc126, hk630_ev]
        rw [hL]
        exact m168_uEval_eqB r rfl
      rw [m168_uEval_mul, hmin_eval, mul_zero] at hdiff0
      have ha := congrArg (fun z => z + m168_natF (14 * 9) * (lvN * (m168_natF 10 + g3N))) hdiff0
      dsimp only at ha; rw [sub_add_cancel, zero_add] at ha; exact ha
    -- 6) ZC.b0 = k * 9: multiply both sides by 70 * 14
    · dsimp only [m168_diagCBridgeBiquad, Z6, m168_Z6]
      apply eq_of_mul_right_cancel (ne_of_gt (m168_natF_succ_pos 69))
      apply eq_of_mul_right_cancel h14Ne
      have hLHS : ((lv * ((g1 * g2 + g1 * g3) + g2 * g3)) * m168_natF 70) * m168_natF 14 =
                  lvN * ((m168_natF 10 * g1N + g1N * g3N) + m168_natF 28 * g3N) := by
        have h70a : (m168_natF 70 : F) = m168_natF 14 * m168_natF 5 := m168_natF_mul 14 5
        dsimp only [g2]
        rw [h70a, mul_mul_mul_comm lv _ (m168_natF 14) (m168_natF 5), hlv_c,
            mul_assoc lvN _ (m168_natF 14)]
        apply congrArg (fun z => lvN * z)
        rw [add_mul, add_mul, add_mul, add_mul]
        have q1 : ((g1 * m168_natF 2) * m168_natF 5) * m168_natF 14 = m168_natF 10 * g1N := by
          rw [mul_assoc g1 (m168_natF 2) (m168_natF 5), ← m168_natF_mul 2 5,
              mul_comm g1 (m168_natF (2 * 5)), mul_assoc (m168_natF (2 * 5)) g1 (m168_natF 14), hg1_c]
        have q2 : ((g1 * g3) * m168_natF 5) * m168_natF 14 = g1N * g3N := by
          rw [mul_assoc g1 g3 (m168_natF 5), hg3_c, mul_comm g1 g3N,
              mul_assoc g3N g1 (m168_natF 14), hg1_c, mul_comm g3N g1N]
        have q3 : ((m168_natF 2 * g3) * m168_natF 5) * m168_natF 14 = m168_natF 28 * g3N := by
          rw [mul_assoc (m168_natF 2) g3 (m168_natF 5), hg3_c,
              mul_comm (m168_natF 2 * g3N) (m168_natF 14),
              ← mul_assoc (m168_natF 14) (m168_natF 2) g3N, ← m168_natF_mul 14 2]
        rw [q1, q2, q3]
      rw [hLHS, hk_c]
      have hdiff0 : lvN * ((m168_natF 10 * g1N + g1N * g3N) + m168_natF 28 * g3N) -
                    (lvN * (m168_natF 10 + g3N)) * m168_natF 14 =
                    m168_uEval (m168_uMul [⟨0, 1134⟩, ⟨270, 0⟩] min_u) r := by
        let L_u := m168_uSub
          (m168_uMul lvN_u (m168_uAdd (m168_uAdd (m168_uMul [⟨10, 0⟩] g1N_u) (m168_uMul g1N_u g3N_u))
                                      (m168_uMul [⟨28, 0⟩] g3N_u)))
          (m168_uMul k630_u [⟨14, 0⟩])
        have hc10 : m168_uEval [⟨10, 0⟩] r = (m168_natF 10 : F) := hcn 10
        have hc28 : m168_uEval [⟨28, 0⟩] r = (m168_natF 28 : F) := hcn 28
        have hc14 : m168_uEval [⟨14, 0⟩] r = (m168_natF 14 : F) := hcn 14
        have hL : lvN * ((m168_natF 10 * g1N + g1N * g3N) + m168_natF 28 * g3N) -
                  (lvN * (m168_natF 10 + g3N)) * m168_natF 14 = m168_uEval L_u r := by
          dsimp only [L_u]
          rw [m168_uEval_sub, m168_uEval_mul, m168_uEval_add, m168_uEval_add, m168_uEval_mul,
              m168_uEval_mul, m168_uEval_mul, m168_uEval_mul, hlvN_ev, hc10, hg1N_ev, hg3N_ev,
              hc28, hk630_ev, hc14]
        rw [hL]
        exact m168_uEval_eqB r rfl
      rw [m168_uEval_mul, hmin_eval, mul_zero] at hdiff0
      have ha := congrArg (fun z => z + (lvN * (m168_natF 10 + g3N)) * m168_natF 14) hdiff0
      dsimp only at ha; rw [sub_add_cancel, zero_add] at ha; exact ha

-- ============================================================================
-- THEOREM 7: RATIONAL NON-EXISTENCE OF SQRT(5) & SQRT(21) AND REICHERT REFUTATION
-- ============================================================================
/-- **Theorem 7 (`m168_rational_no_sqrt5_no_sqrt21_reichert_refutation`)**:
    1. Constructive zero-axiom integer-pair non-square proofs: for all `p, q : Nat` with `q ≠ 0`,
       `p * p ≠ 5 * (q * q)` and `p * p ≠ 21 * (q * q)`;
    2. For all signed integer pairs `num : m168_SInt` and `den : Nat` (`den ≠ 0`) in `OrderedField F`,
       `sq (m168_sEval num / m168_natF den) ≠ 5` and `sq (m168_sEval num / m168_natF den) ≠ 21`;
    3. Over any purely rational `OrderedField F` (`∀ x : F, ∃ (num : m168_SInt) (k : Nat), x = m168_sEval num / m168_natF (Nat.succ k)`),
       `Z6(s)` is realized by a 6-element (`1L, 1C, 4R`) positive rational network (Theorem 1), yet
       NO 5-element regular, diagonal-`L`, or diagonal-`C` positive `RLC` network over `F` can
       realize `Z6(s)` — strictly refuting Reichert's 5-element theorem over `Q`! -/
theorem m168_rational_no_sqrt5_no_sqrt21_reichert_refutation {F : Type u} [OrderedField F] :
    let Z6 : m168_Biquad F := m168_Z6
    (∀ {p q : Nat}, q ≠ 0 → p * p ≠ 5 * (q * q) ∧ p * p ≠ 21 * (q * q)) ∧
    (∀ (num : m168_SInt) (den : Nat), den ≠ 0 →
      sq ((m168_sEval num : F) / m168_natF den) ≠ m168_natF 5 ∧
      sq ((m168_sEval num : F) / m168_natF den) ≠ m168_natF 21) ∧
    ((∀ x : F, ∃ (num : m168_SInt) (k : Nat), x = m168_sEval num / m168_natF (Nat.succ k)) →
      ¬ m168_IsRegularBiquad Z6 ∧
      (¬ ∃ (g1 g2 g3 lv cv k : F),
          (0 : F) < g1 ∧ (0 : F) < g2 ∧ (0 : F) < g3 ∧ (0 : F) < lv ∧ (0 : F) < cv ∧ (0 : F) < k ∧
          let ZL := m168_diagLBridgeBiquad g1 g2 g3 lv cv
          ZL.a2 = k * Z6.a2 ∧ ZL.a0 = k * Z6.a0 ∧ ZL.b2 = k * Z6.b2 ∧ ZL.b0 = k * Z6.b0) ∧
      (¬ ∃ (g1 g2 g3 lv cv k : F),
          (0 : F) < g1 ∧ (0 : F) < g2 ∧ (0 : F) < g3 ∧ (0 : F) < lv ∧ (0 : F) < cv ∧ (0 : F) < k ∧
          let ZC := m168_diagCBridgeBiquad g1 g2 g3 lv cv
          ZC.a2 = k * Z6.a2 ∧ ZC.a1 = k * Z6.a1 ∧ ZC.a0 = k * Z6.a0 ∧
          ZC.b2 = k * Z6.b2 ∧ ZC.b1 = k * Z6.b1 ∧ ZC.b0 = k * Z6.b0)) := by
  have hNat5 : ∀ {p q : Nat}, q ≠ 0 → p * p ≠ 5 * (q * q) :=
    fun hq => m168_no_sq_5_fuel (F := F) _ Nat.le.refl hq
  have hNat21 : ∀ {p q : Nat}, q ≠ 0 → p * p ≠ 21 * (q * q) :=
    fun hq => m168_no_sq_3k_fuel (F := F) (k := 7)
      (fun h => Nat.noConfusion h) (fun h => Nat.noConfusion h) _ Nat.le.refl hq
  have hRat : ∀ (num : m168_SInt) (den : Nat), den ≠ 0 →
      sq ((m168_sEval num : F) / m168_natF den) ≠ m168_natF 5 ∧
      sq ((m168_sEval num : F) / m168_natF den) ≠ m168_natF 21 :=
    fun num den hden => ⟨m168_sEval_rational_no_sq hNat5 num den hden,
                         m168_sEval_rational_no_sq hNat21 num den hden⟩
  refine ⟨fun hq => ⟨hNat5 hq, hNat21 hq⟩, hRat, fun hQ => ⟨?_, ?_, ?_⟩⟩
  · exact (m168_regular_biquadratic_endpoint_obstruction (F := F)).2
  · rintro ⟨g1, g2, g3, lv, cv, k, hg1, hg2, hg3, hlv, hcv, hk, ha2, ha0, hb2, hb0⟩
    exact (m168_diagonal_inductor_bridge_endpoint_sign_obstruction g1 g2 g3 lv cv hg1 hg2 hg3 hlv hcv).2.2
      ⟨k, hk, ha2, ha0, hb2, hb0⟩
  · rintro ⟨g1, g2, g3, lv, cv, k, hg1, hg2, hg3, hlv, hcv, hk, ha2, ha1, ha0, hb2, hb1, hb0⟩
    have hGal := (m168_diagonal_capacitor_bridge_quartic_galois_obstruction (F := F)).2.1
      g1 g2 g3 lv cv k hg1 hg2 hg3 hlv hcv hk ha2 ha1 ha0 hb2 hb1 hb0
    cases hGal.2 with
    | inl hr21 =>
        rcases hr21 with ⟨r, hr⟩
        rcases hQ r with ⟨num, kd, rfl⟩
        exact (hRat num (Nat.succ kd) (fun h => Nat.noConfusion h)).2 hr
    | inr hr5 =>
        rcases hr5 with ⟨r, hr⟩
        rcases hQ r with ⟨num, kd, rfl⟩
        exact (hRat num (Nat.succ kd) (fun h => Nat.noConfusion h)).1 hr

-- ============================================================================
-- THEOREM 8: EXACT BEZOUTIAN-SYLVESTER MINIMIZATION DISCRIMINANT IDENTITY
-- ============================================================================
/-- **Theorem 8 (`m168_bezoutian_sylvester_minimization_discriminant_identity`)**:
    For ANY biquadratic `Z : m168_Biquad F` over `OrderedField F`:
    1. `reNum(Z, u) - R * reDenZ(Z, u) = c2(R)*u^2 + c1(R)*u + c0(R)` with
       `c2(R) = b2*(a2 - R*b2)`, `c1(R) = (a1*b1 - (a2*b0 + a0*b2)) - R*(b1^2 - 2*b0*b2)`,
       `c0(R) = b0*(a0 - R*b0)`;
    2. Its tangency discriminant `Δ_Z(R) := c1(R)^2 - 4*c2(R)*c0(R) = A_Z*R^2 + B_Z*R + C_Z`
       has exact discriminant `Disc_R(Δ_Z) := B_Z^2 - 4*A_Z*C_Z = 16 * b0 * b1^2 * b2 * Res_s(p, q)`!
    3. Dually, `Δ_Y(G) = A_Y*G^2 + B_Y*G + C_Y` has `Disc_G(Δ_Y) = 16 * a0 * a1^2 * a2 * Res_s(p, q)`! -/
theorem m168_bezoutian_sylvester_minimization_discriminant_identity {F : Type u} [OrderedField F]
    (Z : m168_Biquad F) :
    let M20 := Z.a2 * Z.b0 - Z.a0 * Z.b2
    let M21 := Z.a2 * Z.b1 - Z.a1 * Z.b2
    let M10 := Z.a1 * Z.b0 - Z.a0 * Z.b1
    let alphaZ := sq Z.b1 - m168_natF 4 * (Z.b0 * Z.b2)
    let betaZ  := -(m168_natF 2 * (Z.b0 * M21 - Z.b2 * M10))
    let AZ := alphaZ * sq Z.b1
    let BZ := -(Z.b1 * (m168_natF 2 * (alphaZ * Z.a1) + betaZ))
    let CZ := (alphaZ * sq Z.a1 + betaZ * Z.a1) + sq M20
    let alphaY := sq Z.a1 - m168_natF 4 * (Z.a0 * Z.a2)
    let betaY  := m168_natF 2 * (Z.a0 * M21 - Z.a2 * M10)
    let AY := alphaY * sq Z.a1
    let BY := -(Z.a1 * (m168_natF 2 * (alphaY * Z.b1) + betaY))
    let CY := (alphaY * sq Z.b1 + betaY * Z.b1) + sq M20
    (∀ (u R : F),
      let c2 := Z.b2 * (Z.a2 - R * Z.b2)
      let c1 := (Z.a1 * Z.b1 - (Z.a2 * Z.b0 + Z.a0 * Z.b2)) - R * (sq Z.b1 - 2 * (Z.b0 * Z.b2))
      let c0 := Z.b0 * (Z.a0 - R * Z.b0)
      m168_reNum Z u - R * m168_reDenZ Z u = (c2 * sq u + c1 * u) + c0 ∧
      sq c1 - m168_natF 4 * (c2 * c0) = (AZ * sq R + BZ * R) + CZ) ∧
    sq BZ - m168_natF 4 * (AZ * CZ) =
      m168_natF 16 * ((Z.b0 * sq Z.b1 * Z.b2) * m168_bezoutResultant Z) ∧
    sq BY - m168_natF 4 * (AY * CY) =
      m168_natF 16 * ((Z.a0 * sq Z.a1 * Z.a2) * m168_bezoutResultant Z) := by
  have hCore : ∀ (W : m168_Biquad F),
      let M20 := W.a2 * W.b0 - W.a0 * W.b2
      let M21 := W.a2 * W.b1 - W.a1 * W.b2
      let M10 := W.a1 * W.b0 - W.a0 * W.b1
      let alpha := sq W.b1 - m168_natF 4 * (W.b0 * W.b2)
      let beta  := -(m168_natF 2 * (W.b0 * M21 - W.b2 * M10))
      let A := alpha * sq W.b1
      let B := -(W.b1 * (m168_natF 2 * (alpha * W.a1) + beta))
      let C := (alpha * sq W.a1 + beta * W.a1) + sq M20
      (∀ (u R : F),
        let c2 := W.b2 * (W.a2 - R * W.b2)
        let c1 := (W.a1 * W.b1 - (W.a2 * W.b0 + W.a0 * W.b2)) - R * (sq W.b1 - 2 * (W.b0 * W.b2))
        let c0 := W.b0 * (W.a0 - R * W.b0)
        m168_reNum W u - R * m168_reDenZ W u = (c2 * sq u + c1 * u) + c0 ∧
        sq c1 - m168_natF 4 * (c2 * c0) = (A * sq R + B * R) + C) ∧
      sq B - m168_natF 4 * (A * C) =
        m168_natF 16 * ((W.b0 * sq W.b1 * W.b2) * m168_bezoutResultant W) := by
    intro W
    let M20 := W.a2 * W.b0 - W.a0 * W.b2
    let M21 := W.a2 * W.b1 - W.a1 * W.b2
    let M10 := W.a1 * W.b0 - W.a0 * W.b1
    let alpha := sq W.b1 - m168_natF 4 * (W.b0 * W.b2)
    let beta  := -(m168_natF 2 * (W.b0 * M21 - W.b2 * M10))
    let A := alpha * sq W.b1
    let B := -(W.b1 * (m168_natF 2 * (alpha * W.a1) + beta))
    let C := (alpha * sq W.a1 + beta * W.a1) + sq M20
    have h2eq : (m168_natF 2 : F) = 2 := by
      show ((0 : F) + 1) + 1 = 2; rw [zero_add]; rfl
    have h4eq : (m168_natF 4 : F) = m168_natF 2 * m168_natF 2 := m168_natF_mul 2 2
    have h16eq : (m168_natF 16 : F) = m168_natF 4 * m168_natF 4 := m168_natF_mul 4 4

    -- 4-Step Zero-Expansion Proof:
    -- Step A: For any x, z, (b0*x + b2*z)^2 - (b0*x - b2*z)^2 = 4*(b0*x)*(b2*z)
    have hStepA : ∀ (x z : F),
        sq (W.b0 * x + W.b2 * z) - sq (W.b0 * x - W.b2 * z) =
        m168_natF 4 * ((W.b2 * x) * (W.b0 * z)) := by
      intro x z
      let X := m168_bVarX -- W.b0 * x
      let Y := m168_bVarY -- W.b2 * z
      have hId : sq (W.b0 * x + W.b2 * z) - sq (W.b0 * x - W.b2 * z) =
                 m168_natF 4 * ((W.b0 * x) * (W.b2 * z)) := by
        let L_bp := m168_bSub (m168_bMul (m168_bAdd X Y) (m168_bAdd X Y))
                              (m168_bMul (m168_bSub X Y) (m168_bSub X Y))
        let R_bp := m168_bMul (m168_bConst 4) (m168_bMul X Y)
        have hL : sq (W.b0 * x + W.b2 * z) - sq (W.b0 * x - W.b2 * z) =
                  m168_bEval L_bp (W.b0 * x) (W.b2 * z) := by
          unfold sq; dsimp only [L_bp, X, Y]
          repeat (first | rw [m168_bEval_sub] | rw [m168_bEval_add] | rw [m168_bEval_mul] | rw [m168_bEval_const] | rw [m168_bEval_varX] | rw [m168_bEval_varY])
        have hR : m168_natF 4 * ((W.b0 * x) * (W.b2 * z)) =
                  m168_bEval R_bp (W.b0 * x) (W.b2 * z) := by
          dsimp only [R_bp, X, Y]
          repeat (first | rw [m168_bEval_sub] | rw [m168_bEval_add] | rw [m168_bEval_mul] | rw [m168_bEval_const] | rw [m168_bEval_varX] | rw [m168_bEval_varY])
        rw [hL, hR]; exact m168_bEval_eqB (W.b0 * x) (W.b2 * z) rfl
      rw [hId, mul_mul_mul_comm W.b0 x W.b2 z, mul_comm W.b0 W.b2, ← mul_mul_mul_comm W.b2 x W.b0 z]

    refine ⟨fun u R => ⟨?_, ?_⟩, ?_⟩
    -- 1) Quadratic expansion of reNum(W, u) - R * reDenZ(W, u) in u:
    · have h0 := m168_re_diff_zero_id W u
      -- Direct clean proof from `reNum` and `reDenZ`:
      unfold m168_reNum m168_reDenZ sq
      have h2_11 : (2 : F) = 1 + 1 := rfl
      have hp1 : (W.a0 - W.a2 * u) * (W.b0 - W.b2 * u) + (W.a1 * W.b1) * u =
                 ((W.b2 * W.a2) * (u * u) + (W.a1 * W.b1 - (W.a2 * W.b0 + W.a0 * W.b2)) * u) + W.b0 * W.a0 := by
        rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg (_ - _) _, neg_sub,
            mul_mul_mul_comm W.a2 u W.b2 u, mul_comm W.a2 W.b2,
            mul_comm (W.a2 * u) W.b0, ← mul_assoc W.b0 W.a2 u, mul_comm W.b0 W.a2,
            ← mul_assoc W.a0 W.b2 u, mul_comm W.a0 W.b0,
            sub_eq_add_neg (W.b0 * W.a0) _, sub_eq_add_neg ((W.b2 * W.a2) * (u * u)) _,
            add_add_add_comm, ← neg_add, add_comm ((W.a0 * W.b2) * u) ((W.a2 * W.b0) * u),
            ← add_mul, add_comm (W.b0 * W.a0) _,
            add_assoc ((W.b2 * W.a2) * (u * u) + W.b0 * W.a0) _ ((W.a1 * W.b1) * u),
            add_comm (-((W.a2 * W.b0 + W.a0 * W.b2) * u)) ((W.a1 * W.b1) * u),
            ← sub_eq_add_neg ((W.a1 * W.b1) * u) _, ← sub_mul,
            add_assoc ((W.b2 * W.a2) * (u * u)) (W.b0 * W.a0) _,
            add_comm (W.b0 * W.a0) _, ← add_assoc]
      have hp2 : R * ((W.b0 - W.b2 * u) * (W.b0 - W.b2 * u) + (W.b1 * W.b1) * u) =
                 (((W.b2 * (R * W.b2)) * (u * u) + (R * (W.b1 * W.b1 - 2 * (W.b0 * W.b2))) * u) +
                  W.b0 * (R * W.b0)) := by
        rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg (_ - _) _, neg_sub,
            mul_mul_mul_comm W.b2 u W.b2 u,
            mul_comm (W.b2 * u) W.b0, ← mul_assoc W.b0 W.b2 u,
            sub_eq_add_neg (W.b0 * W.b0) _, sub_eq_add_neg ((W.b2 * W.b2) * (u * u)) _,
            add_add_add_comm, ← neg_add, ← add_mul]
        have h2b : W.b0 * W.b2 + W.b0 * W.b2 = 2 * (W.b0 * W.b2) := by
          rw [h2_11, add_mul, one_mul]
        rw [h2b, add_comm (W.b0 * W.b0) _,
            add_assoc ((W.b2 * W.b2) * (u * u) + W.b0 * W.b0) _ ((W.b1 * W.b1) * u),
            add_comm (-((2 * (W.b0 * W.b2)) * u)) ((W.b1 * W.b1) * u),
            ← sub_eq_add_neg ((W.b1 * W.b1) * u) _, ← sub_mul,
            add_assoc ((W.b2 * W.b2) * (u * u)) (W.b0 * W.b0) _,
            add_comm (W.b0 * W.b0) _, ← add_assoc,
            mul_add R, mul_add R,
            ← mul_assoc R (W.b2 * W.b2) (u * u), ← mul_assoc R _ u]
        have hRb : ∀ b : F, R * (b * b) = b * (R * b) := fun b =>
          calc R * (b * b)
            _ = (R * b) * b := (mul_assoc R b b).symm
            _ = (b * R) * b := by rw [mul_comm R b]
            _ = b * (R * b) := mul_assoc b R b
        rw [hRb W.b2, hRb W.b0]
      have _ := h0
      rw [hp1, hp2, ← sub_add_sub_comm, ← sub_add_sub_comm,
          ← sub_mul, ← sub_mul, ← mul_sub W.b2, ← mul_sub W.b0]
    -- 2) Δ_W(R) = c1(R)^2 - 4*c2(R)*c0(R) = A*R^2 + B*R + C:
    · let x := W.a2 - R * W.b2
      let z := W.a0 - R * W.b0
      let t := W.a1 - R * W.b1
      let S := W.b0 * x + W.b2 * z
      have hDiff : W.b0 * x - W.b2 * z = M20 := by
        dsimp only [x, z, M20]
        rw [mul_sub, mul_sub, mul_comm W.b0 W.a2, mul_comm W.b2 W.a0,
            ← mul_assoc W.b0 R W.b2, mul_comm W.b0 R, mul_assoc R W.b0 W.b2,
            ← mul_assoc W.b2 R W.b0, mul_comm W.b2 R, mul_assoc R W.b2 W.b0,
            mul_comm W.b2 W.b0,
            sub_eq_add_neg (W.a2 * W.b0 - _) _, neg_sub,
            sub_eq_add_neg (W.a2 * W.b0) _, sub_eq_add_neg (R * (W.b0 * W.b2)) _,
            add_assoc (W.a2 * W.b0) _ _,
            ← add_assoc (-(R * (W.b0 * W.b2))) (R * (W.b0 * W.b2)) _,
            neg_add_cancel, zero_add, ← sub_eq_add_neg]
      have hc1_S : ((W.a1 * W.b1 - (W.a2 * W.b0 + W.a0 * W.b2)) - R * (sq W.b1 - 2 * (W.b0 * W.b2))) =
                   W.b1 * t - S := by
        dsimp only [t, S, x, z]
        unfold sq
        have h2_11 : (2 : F) = 1 + 1 := rfl
        rw [mul_sub W.b1 W.a1 (R * W.b1), mul_comm W.b1 W.a1,
            ← mul_assoc W.b1 R W.b1, mul_comm W.b1 R, mul_assoc R W.b1 W.b1,
            mul_sub W.b0 W.a2 (R * W.b2), mul_comm W.b0 W.a2,
            mul_sub W.b2 W.a0 (R * W.b0), mul_comm W.b2 W.a0,
            ← mul_assoc W.b0 R W.b2, mul_comm W.b0 R, mul_assoc R W.b0 W.b2,
            ← mul_assoc W.b2 R W.b0, mul_comm W.b2 R, mul_assoc R W.b2 W.b0, mul_comm W.b2 W.b0,
            sub_add_sub_comm (W.a2 * W.b0) _ (W.a0 * W.b2) _,
            h2_11, add_mul (1 : F) 1 (W.b0 * W.b2), one_mul, mul_sub R (W.b1 * W.b1) _,
            mul_add R (W.b0 * W.b2) (W.b0 * W.b2),
            sub_eq_add_neg (W.a1 * W.b1 - _) (R * (W.b1 * W.b1) - _), neg_sub,
            sub_eq_add_neg (W.a1 * W.b1 - R * (W.b1 * W.b1)) (_ - _), neg_sub,
            sub_eq_add_neg (W.a1 * W.b1) (W.a2 * W.b0 + W.a0 * W.b2),
            sub_eq_add_neg (R * (W.b0 * W.b2) + R * (W.b0 * W.b2)) (R * (W.b1 * W.b1)),
            sub_eq_add_neg (W.a1 * W.b1) (R * (W.b1 * W.b1)),
            sub_eq_add_neg (R * (W.b0 * W.b2) + R * (W.b0 * W.b2)) (W.a2 * W.b0 + W.a0 * W.b2),
            add_comm (R * (W.b0 * W.b2) + R * (W.b0 * W.b2)) (-(R * (W.b1 * W.b1))),
            add_add_add_comm,
            add_comm (-(W.a2 * W.b0 + W.a0 * W.b2)) (R * (W.b0 * W.b2) + R * (W.b0 * W.b2))]
      have hb1_S : W.b1 * S = (W.b0 * M21 - W.b2 * M10) + (m168_natF 2 * (W.b0 * W.b2)) * t := by
        dsimp only [S, x, z, t, M21, M10]
        rw [h2eq]
        have h2_11 : (2 : F) = 1 + 1 := rfl
        rw [h2_11, add_mul (1 : F) 1 (W.b0 * W.b2), one_mul, add_mul,
            mul_sub (W.b0 * W.b2) W.a1 (R * W.b1)]
        -- Note W.b1*(W.b0*(a2 - R*b2)) = W.b0*(a2*b1) - (b0*b2)*(R*b1)
        have pL : W.b1 * (W.b0 * (W.a2 - R * W.b2)) =
                  W.b0 * (W.a2 * W.b1) - (W.b0 * W.b2) * (R * W.b1) := by
          rw [mul_sub W.b0, mul_sub W.b1,
              ← mul_assoc W.b1 W.b0 W.a2, mul_comm W.b1 W.b0, mul_assoc W.b0 W.b1 W.a2, mul_comm W.b1 W.a2,
              ← mul_assoc W.b1 W.b0 (R * W.b2), mul_mul_mul_comm W.b1 W.b0 R W.b2,
              mul_comm W.b1 R, mul_comm (R * W.b1) (W.b0 * W.b2)]
        have pR : W.b1 * (W.b2 * (W.a0 - R * W.b0)) =
                  W.b2 * (W.a0 * W.b1) - (W.b0 * W.b2) * (R * W.b1) := by
          rw [mul_sub W.b2, mul_sub W.b1,
              ← mul_assoc W.b1 W.b2 W.a0, mul_comm W.b1 W.b2, mul_assoc W.b2 W.b1 W.a0, mul_comm W.b1 W.a0,
              ← mul_assoc W.b1 W.b2 (R * W.b0), mul_mul_mul_comm W.b1 W.b2 R W.b0,
              mul_comm W.b1 R, mul_comm W.b2 W.b0, mul_comm (R * W.b1) (W.b0 * W.b2)]
        rw [mul_add W.b1, pL, pR,
            mul_sub W.b0 (W.a2 * W.b1) (W.a1 * W.b2),
            mul_sub W.b2 (W.a1 * W.b0) (W.a0 * W.b1)]
        have hcA : W.b0 * (W.a1 * W.b2) = (W.b0 * W.b2) * W.a1 := by
          rw [← mul_assoc W.b0 W.a1 W.b2, mul_comm W.b0 W.a1, mul_assoc W.a1 W.b0 W.b2, mul_comm W.a1 (W.b0 * W.b2)]
        have hcB : W.b2 * (W.a1 * W.b0) = (W.b0 * W.b2) * W.a1 := by
          rw [← mul_assoc W.b2 W.a1 W.b0, mul_comm W.b2 W.a1, mul_assoc W.a1 W.b2 W.b0, mul_comm W.b2 W.b0, mul_comm W.a1 (W.b0 * W.b2)]
        rw [hcA, hcB]
        -- Now cancel the `(W.b0 * W.b2) * W.a1` terms cleanly!
        let P1 := W.b0 * (W.a2 * W.b1)
        let P2 := W.b2 * (W.a0 * W.b1)
        let Q1 := (W.b0 * W.b2) * W.a1
        let Q2 := (W.b0 * W.b2) * (R * W.b1)
        change (P1 - Q2) + (P2 - Q2) = ((P1 - Q1) - (Q1 - P2)) + ((Q1 - Q2) + (Q1 - Q2))
        rw [sub_eq_add_neg (P1 - Q1) (Q1 - P2), neg_sub,
            add_add_add_comm (P1 - Q1) (P2 - Q1) (Q1 - Q2) (Q1 - Q2),
            sub_eq_add_neg P1 Q1, add_assoc P1 (-Q1) (Q1 - Q2),
            sub_eq_add_neg Q1 Q2, ← add_assoc (-Q1) Q1 (-Q2), neg_add_cancel, zero_add,
            sub_eq_add_neg P2 Q1, add_assoc P2 (-Q1) (Q1 + -Q2),
            ← add_assoc (-Q1) Q1 (-Q2), neg_add_cancel, zero_add,
            ← sub_eq_add_neg P1 Q2, ← sub_eq_add_neg P2 Q2]

      have hStepA_inst := hStepA x z
      rw [hDiff] at hStepA_inst
      -- Therefore 4*c2*c0 = sq S - sq M20, so sq (W.b1*t - S) - 4*c2*c0 = (sq (W.b1*t - S) - sq S) + sq M20!
      have hQuadT : sq (W.b1 * t - S) - m168_natF 4 * ((W.b2 * x) * (W.b0 * z)) =
                    (alpha * sq t + beta * t) + sq M20 := by
        rw [← hStepA_inst]
        -- Note sq (W.b1*t - S) - (sq S - sq M20) = (sq (W.b1*t) - 2*(W.b1*S)*t) + sq M20!
        have hsq_diff : sq (W.b1 * t - S) - (sq S - sq M20) =
                        (sq W.b1 * sq t - m168_natF 2 * ((W.b1 * S) * t)) + sq M20 := by
          let Uv := m168_bVarX -- W.b1 * t
          let Sv := m168_bVarY -- S
          have h1 : sq (W.b1 * t - S) - sq S = sq (W.b1 * t) - m168_natF 2 * ((W.b1 * t) * S) := by
            let L_bp := m168_bSub (m168_bMul (m168_bSub Uv Sv) (m168_bSub Uv Sv)) (m168_bMul Sv Sv)
            let R_bp := m168_bSub (m168_bMul Uv Uv) (m168_bMul (m168_bConst 2) (m168_bMul Uv Sv))
            have hL : sq (W.b1 * t - S) - sq S = m168_bEval L_bp (W.b1 * t) S := by
              unfold sq; dsimp only [L_bp, Uv, Sv]
              repeat (first | rw [m168_bEval_sub] | rw [m168_bEval_add] | rw [m168_bEval_mul] | rw [m168_bEval_const] | rw [m168_bEval_varX] | rw [m168_bEval_varY])
            have hR : sq (W.b1 * t) - m168_natF 2 * ((W.b1 * t) * S) = m168_bEval R_bp (W.b1 * t) S := by
              unfold sq; dsimp only [R_bp, Uv, Sv]
              repeat (first | rw [m168_bEval_sub] | rw [m168_bEval_add] | rw [m168_bEval_mul] | rw [m168_bEval_const] | rw [m168_bEval_varX] | rw [m168_bEval_varY])
            rw [hL, hR]; exact m168_bEval_eqB (W.b1 * t) S rfl
          rw [sub_eq_add_neg _ (sq S - sq M20), neg_sub, sub_eq_add_neg (sq M20) (sq S), add_comm (sq M20) (-sq S),
              ← add_assoc, ← sub_eq_add_neg (sq (W.b1 * t - S)) (sq S), h1]
          apply congrArg (fun w => w + sq M20)
          have hbt : sq (W.b1 * t) = sq W.b1 * sq t := by
            unfold sq; exact mul_mul_mul_comm W.b1 t W.b1 t
          have hbs : (W.b1 * t) * S = (W.b1 * S) * t := by
            rw [mul_assoc W.b1 t S, mul_comm t S, ← mul_assoc W.b1 S t]
          rw [hbt, hbs]
        rw [hsq_diff, hb1_S]
        apply congrArg (fun w => w + sq M20)
        dsimp only [alpha, beta]
        unfold sq
        rw [add_mul (W.b0 * M21 - W.b2 * M10) _ t, mul_add (m168_natF 2),
            ← mul_assoc (m168_natF 2) (W.b0 * M21 - W.b2 * M10) t]
        have h4t : m168_natF 2 * (((m168_natF 2 * (W.b0 * W.b2)) * t) * t) =
                   (m168_natF 4 * (W.b0 * W.b2)) * (t * t) := by
          rw [mul_assoc (m168_natF 2 * (W.b0 * W.b2)) t t,
              ← mul_assoc (m168_natF 2) (m168_natF 2 * (W.b0 * W.b2)) (t * t),
              ← mul_assoc (m168_natF 2) (m168_natF 2) (W.b0 * W.b2), ← h4eq]
        rw [h4t, sub_eq_add_neg ((W.b1 * W.b1) * (t * t)) _, neg_add,
            add_comm (-((m168_natF 2 * (W.b0 * M21 - W.b2 * M10)) * t)) _,
            ← add_assoc ((W.b1 * W.b1) * (t * t)) _ _,
            ← sub_eq_add_neg ((W.b1 * W.b1) * (t * t)) _, ← sub_mul,
            neg_mul]
      -- Expand (alpha * sq (W.a1 - R * W.b1) + beta * (W.a1 - R * W.b1)) + sq M20 in R:
      rw [hc1_S, hQuadT]
      rw [← add_assoc (A * sq R + B * R) (alpha * sq W.a1 + beta * W.a1) (sq M20)]
      apply congrArg (fun w => w + sq M20)
      dsimp only [t, A, B]
      -- Notice this is identically true for ANY alpha, beta, a1, b1, R:
      have hsq_t : sq (W.a1 - R * W.b1) = (sq W.b1 * sq R - m168_natF 2 * ((W.a1 * W.b1) * R)) + sq W.a1 := by
        let Av := m168_bVarX -- W.a1
        let Bv := m168_bVarY -- R * W.b1
        have h1 : sq (W.a1 - R * W.b1) = (sq (R * W.b1) - m168_natF 2 * (W.a1 * (R * W.b1))) + sq W.a1 := by
          let L_bp := m168_bMul (m168_bSub Av Bv) (m168_bSub Av Bv)
          let R_bp := m168_bAdd (m168_bSub (m168_bMul Bv Bv) (m168_bMul (m168_bConst 2) (m168_bMul Av Bv)))
                                (m168_bMul Av Av)
          have hL : sq (W.a1 - R * W.b1) = m168_bEval L_bp W.a1 (R * W.b1) := by
            unfold sq; dsimp only [L_bp, Av, Bv]
            repeat (first | rw [m168_bEval_sub] | rw [m168_bEval_add] | rw [m168_bEval_mul] | rw [m168_bEval_const] | rw [m168_bEval_varX] | rw [m168_bEval_varY])
          have hR : (sq (R * W.b1) - m168_natF 2 * (W.a1 * (R * W.b1))) + sq W.a1 =
                    m168_bEval R_bp W.a1 (R * W.b1) := by
            unfold sq; dsimp only [R_bp, Av, Bv]
            repeat (first | rw [m168_bEval_sub] | rw [m168_bEval_add] | rw [m168_bEval_mul] | rw [m168_bEval_const] | rw [m168_bEval_varX] | rw [m168_bEval_varY])
          rw [hL, hR]; exact m168_bEval_eqB W.a1 (R * W.b1) rfl
        rw [h1]
        apply congrArg (fun w => w + sq W.a1)
        have hs1 : sq (R * W.b1) = sq W.b1 * sq R := by
          unfold sq; rw [mul_mul_mul_comm R W.b1 R W.b1, mul_comm (R * R) (W.b1 * W.b1)]
        have hs2 : W.a1 * (R * W.b1) = (W.a1 * W.b1) * R := by
          rw [← mul_assoc W.a1 R W.b1, mul_comm (W.a1 * R) W.b1, ← mul_assoc W.b1 W.a1 R, mul_comm W.b1 W.a1]
        rw [hs1, hs2]
      rw [hsq_t, mul_add alpha, mul_sub alpha, mul_sub beta,
          ← mul_assoc alpha (sq W.b1) (sq R),
          ← mul_assoc (m168_natF 2) (W.a1 * W.b1) R,
          ← mul_assoc alpha (m168_natF 2 * (W.a1 * W.b1)) R,
          ← mul_assoc beta R W.b1, mul_comm beta R, mul_assoc R beta W.b1, mul_comm R (beta * W.b1)]
      -- Group R terms and W.a1 terms:
      have hmid : alpha * (m168_natF 2 * (W.a1 * W.b1)) = W.b1 * (m168_natF 2 * (alpha * W.a1)) := by
        rw [← mul_assoc (m168_natF 2) W.a1 W.b1, ← mul_assoc alpha (m168_natF 2 * W.a1) W.b1,
            mul_comm _ W.b1, ← mul_assoc alpha (m168_natF 2) W.a1, mul_comm alpha (m168_natF 2),
            mul_assoc (m168_natF 2) alpha W.a1]
      rw [hmid, mul_comm beta W.b1,
          sub_eq_add_neg ((alpha * sq W.b1) * sq R) _,
          sub_eq_add_neg (beta * W.a1) _,
          add_comm (beta * W.a1) (-((W.b1 * beta) * R)),
          add_add_add_comm (((alpha * sq W.b1) * sq R) + _) (alpha * sq W.a1) (-((W.b1 * beta) * R)) (beta * W.a1),
          add_assoc ((alpha * sq W.b1) * sq R) _ (-((W.b1 * beta) * R)),
          ← neg_add, ← add_mul, ← mul_add W.b1, ← neg_mul (W.b1 * (m168_natF 2 * (alpha * W.a1) + beta)) R]
    -- 3) Discriminant B^2 - 4*A*C = sq W.b1 * (beta^2 - 4*alpha*sq M20) = 16*b0*b1^2*b2*Res:
    · -- Step C: Linear-substitution discriminant invariance B^2 - 4*A*C = sq W.b1 * (sq beta - 4*alpha*sq M20)
      have hLinDisc : sq B - m168_natF 4 * (A * C) =
                      sq W.b1 * (sq beta - m168_natF 4 * (alpha * sq M20)) := by
        dsimp only [A, B, C]
        have hBsq : sq (-(W.b1 * (m168_natF 2 * (alpha * W.a1) + beta))) =
                    sq W.b1 * sq (m168_natF 2 * (alpha * W.a1) + beta) := by
          unfold sq; rw [neg_mul_neg]; exact mul_mul_mul_comm W.b1 _ W.b1 _
        have hAC : m168_natF 4 * ((alpha * sq W.b1) * ((alpha * sq W.a1 + beta * W.a1) + sq M20)) =
                   sq W.b1 * (m168_natF 4 * ((sq (alpha * W.a1) + (alpha * W.a1) * beta) + alpha * sq M20)) := by
          rw [mul_comm alpha (sq W.b1), mul_assoc (sq W.b1) alpha _,
              ← mul_assoc (m168_natF 4) (sq W.b1) _, mul_comm (m168_natF 4) (sq W.b1),
              mul_assoc (sq W.b1) (m168_natF 4) _]
          apply congrArg (fun w => sq W.b1 * (m168_natF 4 * w))
          rw [mul_add alpha (alpha * sq W.a1 + beta * W.a1) (sq M20),
              mul_add alpha (alpha * sq W.a1) (beta * W.a1)]
          apply congrArg (fun w => w + alpha * sq M20)
          have h1 : alpha * (alpha * sq W.a1) = sq (alpha * W.a1) := by
            unfold sq; rw [← mul_assoc alpha alpha (W.a1 * W.a1), mul_mul_mul_comm alpha alpha W.a1 W.a1]
          have h2 : alpha * (beta * W.a1) = (alpha * W.a1) * beta := by
            rw [← mul_assoc alpha beta W.a1, mul_comm (alpha * beta) W.a1,
                ← mul_assoc W.a1 alpha beta, mul_comm W.a1 alpha]
          rw [h1, h2]
        rw [hBsq, hAC, ← mul_sub (sq W.b1)]
        apply congrArg (fun w => sq W.b1 * w)
        -- Now (2*U + V)^2 - 4*(U^2 + U*V + M) = V^2 - 4*M where U = alpha*W.a1, V = beta!
        let U := alpha * W.a1
        have hUV : sq (m168_natF 2 * U + beta) - m168_natF 4 * (sq U + U * beta) = sq beta := by
          let Xv := m168_bVarX -- U
          let Yv := m168_bVarY -- beta
          let L_bp := m168_bSub (m168_bMul (m168_bAdd (m168_bMul (m168_bConst 2) Xv) Yv)
                                           (m168_bAdd (m168_bMul (m168_bConst 2) Xv) Yv))
                                (m168_bMul (m168_bConst 4) (m168_bAdd (m168_bMul Xv Xv) (m168_bMul Xv Yv)))
          let R_bp := m168_bMul Yv Yv
          have hL : sq (m168_natF 2 * U + beta) - m168_natF 4 * (sq U + U * beta) =
                    m168_bEval L_bp U beta := by
            unfold sq; dsimp only [L_bp, Xv, Yv]
            repeat (first | rw [m168_bEval_sub] | rw [m168_bEval_add] | rw [m168_bEval_mul] | rw [m168_bEval_const] | rw [m168_bEval_varX] | rw [m168_bEval_varY])
          have hR : sq beta = m168_bEval R_bp U beta := by
            unfold sq; dsimp only [R_bp, Yv]
            rw [m168_bEval_mul, m168_bEval_varY]
          rw [hL, hR]; exact m168_bEval_eqB U beta rfl
        rw [mul_add (m168_natF 4) (sq U + U * beta) (alpha * sq M20),
            sub_eq_add_neg _ (m168_natF 4 * (sq U + U * beta) + _), neg_add,
            ← add_assoc, ← sub_eq_add_neg _ (m168_natF 4 * (sq U + U * beta)), hUV,
            ← sub_eq_add_neg]

      -- Step D: Plücker-Bezout identity `b0 * M21 + b2 * M10 = b1 * M20`!
      have hPlucker : W.b0 * M21 + W.b2 * M10 = W.b1 * M20 := by
        dsimp only [M21, M10, M20]
        rw [mul_sub W.b0, mul_sub W.b2, mul_sub W.b1]
        have p1 : W.b0 * (W.a2 * W.b1) = W.b1 * (W.a2 * W.b0) := by
          rw [← mul_assoc W.b0 W.a2 W.b1, mul_comm (W.b0 * W.a2) W.b1, mul_comm W.b0 W.a2]
        have p2 : W.b2 * (W.a0 * W.b1) = W.b1 * (W.a0 * W.b2) := by
          rw [← mul_assoc W.b2 W.a0 W.b1, mul_comm (W.b2 * W.a0) W.b1, mul_comm W.b2 W.a0]
        rw [p1, p2]
        have hc : W.b0 * (W.a1 * W.b2) = W.b2 * (W.a1 * W.b0) := by
          rw [← mul_assoc W.b0 W.a1 W.b2, mul_comm (W.b0 * W.a1) W.b2, mul_comm W.b0 W.a1]
        rw [hc]
        let A1 := W.b1 * (W.a2 * W.b0)
        let A2 := W.b2 * (W.a1 * W.b0)
        let A3 := W.b1 * (W.a0 * W.b2)
        change (A1 - A2) + (A2 - A3) = A1 - A3
        exact sub_add_sub_cancel A1 A2 A3

      -- Substitute Step D + Step A into `sq beta - 4 * alpha * sq M20`:
      rw [hLinDisc]
      have hBetaSq : sq beta = m168_natF 4 * sq (W.b0 * M21 - W.b2 * M10) := by
        dsimp only [beta]; unfold sq
        rw [neg_mul_neg, mul_mul_mul_comm (m168_natF 2) _ (m168_natF 2) _, ← h4eq]
      have h4alpha : m168_natF 4 * (alpha * sq M20) =
                     m168_natF 4 * (sq (W.b0 * M21 + W.b2 * M10) - m168_natF 4 * ((W.b0 * W.b2) * sq M20)) := by
        dsimp only [alpha]
        rw [sub_mul (sq W.b1) (m168_natF 4 * (W.b0 * W.b2)) (sq M20),
            mul_assoc (m168_natF 4) (W.b0 * W.b2) (sq M20)]
        have hb1M : sq W.b1 * sq M20 = sq (W.b0 * M21 + W.b2 * M10) := by
          rw [hPlucker]; unfold sq; exact (mul_mul_mul_comm W.b1 M20 W.b1 M20).symm
        rw [hb1M]
      rw [hBetaSq, h4alpha, ← mul_sub (m168_natF 4)]
      -- Note sq (X - Y) - (sq (X + Y) - 4*B*M) = 4*B*M - 4*X*Y = 4*(B*M - X*Y)!
      have hStepA_M := hStepA M21 M10
      have hXY : sq (W.b0 * M21 - W.b2 * M10) - (sq (W.b0 * M21 + W.b2 * M10) - m168_natF 4 * ((W.b0 * W.b2) * sq M20)) =
                 m168_natF 4 * ((W.b0 * W.b2) * m168_bezoutResultant W) := by
        unfold m168_bezoutResultant
        have hcomm_m : (W.b2 * M21) * (W.b0 * M10) = (W.b0 * W.b2) * (M21 * M10) := by
          rw [mul_mul_mul_comm W.b2 M21 W.b0 M10, mul_comm W.b2 W.b0]
        rw [hcomm_m] at hStepA_M
        calc sq (W.b0 * M21 - W.b2 * M10) - (sq (W.b0 * M21 + W.b2 * M10) - m168_natF 4 * ((W.b0 * W.b2) * sq M20))
          _ = m168_natF 4 * ((W.b0 * W.b2) * sq M20) -
              (sq (W.b0 * M21 + W.b2 * M10) - sq (W.b0 * M21 - W.b2 * M10)) := by
              let P := sq (W.b0 * M21 - W.b2 * M10)
              let Q := sq (W.b0 * M21 + W.b2 * M10)
              let T := m168_natF 4 * ((W.b0 * W.b2) * sq M20)
              change P - (Q - T) = T - (Q - P)
              rw [sub_eq_add_neg P (Q - T), neg_sub, sub_eq_add_neg T (Q - P), neg_sub,
                  sub_eq_add_neg T Q, sub_eq_add_neg P Q,
                  add_comm P (T + -Q), add_assoc T (-Q) P, add_comm (-Q) P]
          _ = m168_natF 4 * ((W.b0 * W.b2) * (sq M20 - M21 * M10)) := by
              rw [hStepA_M, ← mul_sub (m168_natF 4), ← mul_sub (W.b0 * W.b2)]
      rw [hXY, ← mul_assoc (m168_natF 4) (m168_natF 4) _, ← h16eq,
          ← mul_assoc (sq W.b1) (m168_natF 16) _, mul_comm (sq W.b1) (m168_natF 16),
          mul_assoc (m168_natF 16) (sq W.b1) _,
          ← mul_assoc (sq W.b1) (W.b0 * W.b2) _,
          ← mul_assoc (sq W.b1) W.b0 W.b2, mul_comm (sq W.b1) W.b0]

  have hZ := hCore Z
  have hY := hCore (m168_biquadDual Z)
  refine ⟨hZ.1, hZ.2, ?_⟩
  -- Check dual symmetry for Y = m168_biquadDual Z:
  have hDualDisc := hY.2
  have hResSym : m168_bezoutResultant (m168_biquadDual Z) = m168_bezoutResultant Z := by
    unfold m168_bezoutResultant m168_biquadDual sq
    dsimp only
    have hM20 : (Z.b2 * Z.a0 - Z.b0 * Z.a2) * (Z.b2 * Z.a0 - Z.b0 * Z.a2) =
                (Z.a2 * Z.b0 - Z.a0 * Z.b2) * (Z.a2 * Z.b0 - Z.a0 * Z.b2) := by
      rw [mul_comm Z.b2 Z.a0, mul_comm Z.b0 Z.a2, ← neg_sub (Z.a2 * Z.b0) (Z.a0 * Z.b2), neg_mul_neg]
    have hM21 : (Z.b2 * Z.a1 - Z.b1 * Z.a2) * (Z.b1 * Z.a0 - Z.b0 * Z.a1) =
                (Z.a2 * Z.b1 - Z.a1 * Z.b2) * (Z.a1 * Z.b0 - Z.a0 * Z.b1) := by
      rw [mul_comm Z.b2 Z.a1, mul_comm Z.b1 Z.a2, ← neg_sub (Z.a2 * Z.b1) (Z.a1 * Z.b2),
          mul_comm Z.b1 Z.a0, mul_comm Z.b0 Z.a1, ← neg_sub (Z.a1 * Z.b0) (Z.a0 * Z.b1), neg_mul_neg]
    rw [hM20, hM21]
  rw [hResSym] at hDualDisc
  dsimp only [m168_biquadDual] at hDualDisc
  have hBetaDual : -(m168_natF 2 * (Z.a0 * (Z.b2 * Z.a1 - Z.b1 * Z.a2) - Z.a2 * (Z.b1 * Z.a0 - Z.b0 * Z.a1))) =
                   m168_natF 2 * (Z.a0 * (Z.a2 * Z.b1 - Z.a1 * Z.b2) - Z.a2 * (Z.a1 * Z.b0 - Z.a0 * Z.b1)) := by
    rw [mul_comm Z.b2 Z.a1, mul_comm Z.b1 Z.a2, ← neg_sub (Z.a2 * Z.b1) (Z.a1 * Z.b2), mul_neg,
        mul_comm Z.b1 Z.a0, mul_comm Z.b0 Z.a1, ← neg_sub (Z.a1 * Z.b0) (Z.a0 * Z.b1), mul_neg,
        sub_eq_add_neg (-(Z.a0 * _)) _, neg_neg,
        add_comm (-(Z.a0 * _)) (Z.a2 * _), ← sub_eq_add_neg,
        ← neg_sub (Z.a0 * _) (Z.a2 * _), mul_neg, neg_neg]
  have hM20Dual : sq (Z.b2 * Z.a0 - Z.b0 * Z.a2) = sq (Z.a2 * Z.b0 - Z.a0 * Z.b2) := by
    unfold sq; rw [mul_comm Z.b2 Z.a0, mul_comm Z.b0 Z.a2, ← neg_sub (Z.a2 * Z.b0) (Z.a0 * Z.b2), neg_mul_neg]
  rw [hBetaDual, hM20Dual] at hDualDisc
  exact hDualDisc

-- ============================================================================
-- THEOREM 9: Z*(s) GALOIS MINIMIZATION & REAL 2-REACTIVE OBSTRUCTIONS
-- ============================================================================
/-- **Theorem 9 (`m168_zstar_minimization_and_real_two_reactive_obstruction`)**:
    For `Z*(s) = (4*s^2 + s + 3)/(s^2 + 2*s + 2)`:
    1. Strict positive-realness (`16 * reNum(Z*, u) = (8*u - 9)^2 + 15 > 0`) with dual interior dips
       `reZ(Z*, 1) = 1/5 < 3/2 = Z*(0) < 4 = Z*(∞)` and `reY(Z*, 2) = 4/27 < 1/4 = Y*(∞) < 2/3 = Y*(0)`,
       forcing `¬ m168_IsRegularBiquad Z*`;
    2. `Res_s(p*, q*) = 53`, so `Disc_R(Δ_{Z*}) = 64 * 106` and `Disc_G(Δ_{Y*}) = 64 * 159`, while
       neither `106` nor `159` is a rational square (`sq (num / den) ≠ 106 ∧ sq (num / den) ≠ 159`),
       obstructing both series and shunt Bott-Duffin resistance/conductance minimization over `Q`;
    3. Over ANY `OrderedField F` (including `R`!), `Z*(s)` admits ZERO 2-reactive realizations:
       neither regular, nor diagonal-`L` (`Z*(∞) > Z*(0)`), nor diagonal-`C` `K4` bridge! -/
theorem m168_zstar_minimization_and_real_two_reactive_obstruction {F : Type u} [OrderedField F] :
    let Zs : m168_Biquad F := m168_Zstar
    (∀ u : F, m168_natF 16 * m168_reNum Zs u = sq (m168_natF 8 * u - m168_natF 9) + m168_natF 15 ∧
              (0 : F) < m168_reNum Zs u) ∧
    m168_reZ Zs (1 : F) = (1 : F) / m168_natF 5 ∧
    m168_reZ Zs (1 : F) < Zs.a0 / Zs.b0 ∧ Zs.a0 / Zs.b0 < Zs.a2 / Zs.b2 ∧
    m168_reY Zs (m168_natF 2) = m168_natF 4 / m168_natF 27 ∧
    m168_reY Zs (m168_natF 2) < Zs.b2 / Zs.a2 ∧ Zs.b2 / Zs.a2 < Zs.b0 / Zs.a0 ∧
    ¬ m168_IsRegularBiquad Zs ∧
    m168_bezoutResultant Zs = m168_natF 53 ∧
    (∀ (num : m168_SInt) (den : Nat), den ≠ 0 →
      sq ((m168_sEval num : F) / m168_natF den) ≠ m168_natF 106 ∧
      sq ((m168_sEval num : F) / m168_natF den) ≠ m168_natF 159) ∧
    (¬ ∃ (g1 g2 g3 lv cv k : F),
        (0 : F) < g1 ∧ (0 : F) < g2 ∧ (0 : F) < g3 ∧ (0 : F) < lv ∧ (0 : F) < cv ∧ (0 : F) < k ∧
        let ZL := m168_diagLBridgeBiquad g1 g2 g3 lv cv
        ZL.a2 = k * Zs.a2 ∧ ZL.a0 = k * Zs.a0 ∧ ZL.b2 = k * Zs.b2 ∧ ZL.b0 = k * Zs.b0) ∧
    (¬ ∃ (g1 g2 g3 lv cv k : F),
        (0 : F) < g1 ∧ (0 : F) < g2 ∧ (0 : F) < g3 ∧ (0 : F) < lv ∧ (0 : F) < cv ∧ (0 : F) < k ∧
        let ZC := m168_diagCBridgeBiquad g1 g2 g3 lv cv
        ZC.a2 = k * Zs.a2 ∧ ZC.a1 = k * Zs.a1 ∧ ZC.a0 = k * Zs.a0 ∧
        ZC.b2 = k * Zs.b2 ∧ ZC.b1 = k * Zs.b1 ∧ ZC.b0 = k * Zs.b0) := by
  let Zs : m168_Biquad F := m168_Zstar
  have h01 : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have ho : (m168_natF 1 : F) = 1 := zero_add 1

  -- 1) 16 * reNum(Z*, u) = (8*u - 9)^2 + 15 > 0
  have hSOS : ∀ u : F, m168_natF 16 * m168_reNum Zs u = sq (m168_natF 8 * u - m168_natF 9) + m168_natF 15 ∧
                       (0 : F) < m168_reNum Zs u := by
    intro u
    have hid : m168_natF 16 * m168_reNum Zs u = sq (m168_natF 8 * u - m168_natF 9) + m168_natF 15 := by
      unfold m168_reNum sq
      dsimp only [Zs, m168_Zstar]
      let L_u := m168_uMul (m168_uConst 16)
        (m168_uAdd (m168_uMul (m168_uSub (m168_uConst 3) (m168_uMul (m168_uConst 4) m168_uVar))
                              (m168_uSub (m168_uConst 2) (m168_uMul (m168_uConst 1) m168_uVar)))
                   (m168_uMul (m168_uMul (m168_uConst 1) (m168_uConst 2)) m168_uVar))
      let M := m168_uSub (m168_uMul (m168_uConst 8) m168_uVar) (m168_uConst 9)
      let R_u := m168_uAdd (m168_uMul M M) (m168_uConst 15)
      have hL : m168_natF 16 * ((m168_natF 3 - m168_natF 4 * u) * (m168_natF 2 - m168_natF 1 * u) +
                                (m168_natF 1 * m168_natF 2) * u) = m168_uEval L_u u := by
        dsimp only [L_u]
        repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
      have hR : (m168_natF 8 * u - m168_natF 9) * (m168_natF 8 * u - m168_natF 9) + m168_natF 15 =
                m168_uEval R_u u := by
        dsimp only [R_u, M]
        repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
      rw [hL, hR]; exact m168_uEval_eqB u rfl
    have h16pos : (0 : F) < m168_natF 16 * m168_reNum Zs u := by
      rw [hid]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) (m168_natF_succ_pos 14)
    have hm := OrderedField.mul_pos (inv_pos (m168_natF_succ_pos 15)) h16pos
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt (m168_natF_succ_pos 15)), one_mul] at hm
    exact ⟨hid, hm⟩

  -- 2) reZ(Z*, 1) = 1/5 < 3/2 < 4 and reY(Z*, 2) = 4/27 < 1/4 < 2/3
  have hReZ1 : m168_reZ Zs (1 : F) = (1 : F) / m168_natF 5 := by
    unfold m168_reZ m168_reNum m168_reDenZ sq
    dsimp only [Zs, m168_Zstar]
    have hN : (m168_natF 3 - m168_natF 4 * (1 : F)) * (m168_natF 2 - m168_natF 1 * (1 : F)) +
              (m168_natF 1 * m168_natF 2) * (1 : F) = (1 : F) := by
      rw [mul_one, mul_one, mul_one, ← neg_sub (m168_natF 4) (m168_natF 3),
          m168_natF_sub_of_add (rfl : 3 + 1 = 4), m168_natF_sub_of_add (rfl : 1 + 1 = 2),
          ho, one_mul, neg_mul, one_mul, add_comm (-(1 : F)) (m168_natF 2), ← sub_eq_add_neg,
          ← ho, m168_natF_sub_of_add (rfl : 1 + 1 = 2), ho]
    have hD : (m168_natF 2 - m168_natF 1 * (1 : F)) * (m168_natF 2 - m168_natF 1 * (1 : F)) +
              (m168_natF 2 * m168_natF 2) * (1 : F) = m168_natF 5 := by
      rw [mul_one, mul_one, m168_natF_sub_of_add (rfl : 1 + 1 = 2),
          ← m168_natF_mul 1 1, ← m168_natF_mul 2 2, ← m168_natF_add 1 4]
    rw [hN, hD]

  have hZ1_lt : m168_reZ Zs (1 : F) < Zs.a0 / Zs.b0 := by
    rw [hReZ1]; dsimp only [Zs, m168_Zstar]
    apply m168_div_lt_div_of_cross (m168_natF_succ_pos 4) (m168_natF_succ_pos 1)
    rw [one_mul, ← m168_natF_mul 3 5]
    exact m168_natF_lt_of_add_succ (rfl : 2 + 13 = 15)

  have hZ0_lt_Zinf : Zs.a0 / Zs.b0 < Zs.a2 / Zs.b2 := by
    dsimp only [Zs, m168_Zstar]
    apply m168_div_lt_div_of_cross (m168_natF_succ_pos 1) (m168_natF_succ_pos 0)
    rw [← m168_natF_mul 3 1, ← m168_natF_mul 4 2]
    exact m168_natF_lt_of_add_succ (rfl : 3 + 5 = 8)

  have hReY2 : m168_reY Zs (m168_natF 2) = m168_natF 4 / m168_natF 27 := by
    unfold m168_reY m168_reZ m168_reNum m168_reDenZ m168_biquadDual sq
    dsimp only [Zs, m168_Zstar]
    have h22 : (m168_natF 2 : F) - m168_natF 1 * m168_natF 2 = 0 := by
      rw [← m168_natF_mul 1 2, sub_self]
    have h38 : (m168_natF 3 : F) - m168_natF 4 * m168_natF 2 = -(m168_natF 5) := by
      rw [← m168_natF_mul 4 2, ← neg_sub (m168_natF (4 * 2)) (m168_natF 3),
          m168_natF_sub_of_add (rfl : 3 + 5 = 8)]
    rw [h22, h38, zero_mul, zero_add, neg_mul_neg,
        ← m168_natF_mul 2 1, ← m168_natF_mul (2 * 1) 2,
        ← m168_natF_mul 5 5, ← m168_natF_mul 1 1, ← m168_natF_mul (1 * 1) 2,
        ← m168_natF_add (5 * 5) (1 * 1 * 2)]

  have hY2_lt : m168_reY Zs (m168_natF 2) < Zs.b2 / Zs.a2 := by
    rw [hReY2]; dsimp only [Zs, m168_Zstar]
    apply m168_div_lt_div_of_cross (m168_natF_succ_pos 26) (m168_natF_succ_pos 3)
    rw [← m168_natF_mul 4 4, ← m168_natF_mul 1 27]
    exact m168_natF_lt_of_add_succ (rfl : 16 + 11 = 27)

  have hYinf_lt_Y0 : Zs.b2 / Zs.a2 < Zs.b0 / Zs.a0 := by
    dsimp only [Zs, m168_Zstar]
    apply m168_div_lt_div_of_cross (m168_natF_succ_pos 3) (m168_natF_succ_pos 2)
    rw [← m168_natF_mul 1 3, ← m168_natF_mul 2 4]
    exact m168_natF_lt_of_add_succ (rfl : 3 + 5 = 8)

  -- Non-regularity of Zs via Theorem 4:
  have hNonReg : ¬ m168_IsRegularBiquad Zs := by
    intro hReg
    have hDenZs : ∀ u : F, (0 : F) ≤ u →
        (0 : F) < m168_reDenZ Zs u ∧ (0 : F) < m168_reDenZ (m168_biquadDual Zs) u := by
      intro u hu
      cases (le_iff_lt_or_eq (0 : F) u).mp hu with
      | inl hupos =>
          exact ⟨add_pos_of_nonneg_of_pos (sq_nonneg _)
                   (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt (m168_natF_succ_pos 1))) hupos),
                 add_pos_of_nonneg_of_pos (sq_nonneg _)
                   (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt (m168_natF_succ_pos 0))) hupos)⟩
      | inr hu0 =>
          unfold m168_reDenZ m168_biquadDual; dsimp only [Zs, m168_Zstar]
          rw [← hu0]
          refine ⟨?_, ?_⟩
          · rw [mul_zero, sub_zero, mul_zero, add_zero]
            exact sq_pos_of_ne_zero (ne_of_gt (m168_natF_succ_pos 1))
          · rw [mul_zero, sub_zero, mul_zero, add_zero]
            exact sq_pos_of_ne_zero (ne_of_gt (m168_natF_succ_pos 2))
    have h4 := (m168_regular_biquadratic_endpoint_obstruction (F := F)).1 Zs
      (m168_natF_succ_pos 3) (m168_natF_succ_pos 2) (m168_natF_succ_pos 0) (m168_natF_succ_pos 1)
      hDenZs hReg
    have hu1 : (0 : F) ≤ (1 : F) := le_of_lt h01
    have hu2 : (0 : F) ≤ m168_natF 2 := le_of_lt (m168_natF_succ_pos 1)
    cases h4 with
    | inl c1 => exact (hyst_not_lt_iff_le.mpr (c1 1 hu1)) hZ1_lt
    | inr r1 =>
        cases r1 with
        | inl c2 => exact (hyst_not_lt_iff_le.mpr (c2 1 hu1)) (OrderedField.lt_trans hZ1_lt hZ0_lt_Zinf)
        | inr r2 =>
            cases r2 with
            | inl c3 => exact (hyst_not_lt_iff_le.mpr (c3 (m168_natF 2) hu2)) (OrderedField.lt_trans hY2_lt hYinf_lt_Y0)
            | inr c4 => exact (hyst_not_lt_iff_le.mpr (c4 (m168_natF 2) hu2)) hY2_lt

  -- Resultant = 53 and rational non-squares 106, 159:
  have hRes53 : m168_bezoutResultant Zs = m168_natF 53 := by
    unfold m168_bezoutResultant sq
    dsimp only [Zs, m168_Zstar]
    have hm20 : (m168_natF 4 : F) * m168_natF 2 - m168_natF 3 * m168_natF 1 = m168_natF 5 := by
      rw [← m168_natF_mul 4 2, ← m168_natF_mul 3 1]
      exact m168_natF_sub_of_add (rfl : 3 + 5 = 8)
    have hm21 : (m168_natF 4 : F) * m168_natF 2 - m168_natF 1 * m168_natF 1 = m168_natF 7 := by
      rw [← m168_natF_mul 4 2, ← m168_natF_mul 1 1]
      exact m168_natF_sub_of_add (rfl : 1 + 7 = 8)
    have hm10 : (m168_natF 1 : F) * m168_natF 2 - m168_natF 3 * m168_natF 2 = -(m168_natF 4) := by
      rw [← m168_natF_mul 1 2, ← m168_natF_mul 3 2,
          ← neg_sub (m168_natF (3 * 2)) (m168_natF (1 * 2)),
          m168_natF_sub_of_add (rfl : 2 + 4 = 6)]
    rw [hm20, hm21, hm10, mul_neg, sub_eq_add_neg, neg_neg,
        ← m168_natF_mul 5 5, ← m168_natF_mul 7 4, ← m168_natF_add 25 28]

  have hNoSq106_159 : ∀ (num : m168_SInt) (den : Nat), den ≠ 0 →
      sq ((m168_sEval num : F) / m168_natF den) ≠ m168_natF 106 ∧
      sq ((m168_sEval num : F) / m168_natF den) ≠ m168_natF 159 :=
    fun num den hden =>
      ⟨m168_sEval_rational_no_sq (fun hq => m168_no_sq_2k_fuel (F := F) (k := 53) rfl _ Nat.le.refl hq) num den hden,
       m168_sEval_rational_no_sq (fun hq => m168_no_sq_3k_fuel (F := F) (k := 53)
         (fun h => Nat.noConfusion h) (fun h => Nat.noConfusion h) _ Nat.le.refl hq) num den hden⟩

  -- Diagonal-L endpoint sign obstruction for Zs (Zs.a2 * Zs.b0 - Zs.a0 * Zs.b2 = 5 > 0):
  have hNoDiagL : ¬ ∃ (g1 g2 g3 lv cv k : F),
      (0 : F) < g1 ∧ (0 : F) < g2 ∧ (0 : F) < g3 ∧ (0 : F) < lv ∧ (0 : F) < cv ∧ (0 : F) < k ∧
      let ZL := m168_diagLBridgeBiquad g1 g2 g3 lv cv
      ZL.a2 = k * Zs.a2 ∧ ZL.a0 = k * Zs.a0 ∧ ZL.b2 = k * Zs.b2 ∧ ZL.b0 = k * Zs.b0 := by
    rintro ⟨g1, g2, g3, lv, cv, k, hg1, hg2, hg3, hlv, hcv, hk, ha2, ha0, hb2, hb0⟩
    have hNeg := (m168_diagonal_inductor_bridge_endpoint_sign_obstruction g1 g2 g3 lv cv hg1 hg2 hg3 hlv hcv).2.1
    have hPos : (0 : F) < (m168_diagLBridgeBiquad g1 g2 g3 lv cv).a2 * (m168_diagLBridgeBiquad g1 g2 g3 lv cv).b0 -
                          (m168_diagLBridgeBiquad g1 g2 g3 lv cv).a0 * (m168_diagLBridgeBiquad g1 g2 g3 lv cv).b2 := by
      rw [ha2, hb0, ha0, hb2, mul_mul_mul_comm k Zs.a2 k Zs.b0, mul_mul_mul_comm k Zs.a0 k Zs.b2, ← mul_sub]
      have h5 : Zs.a2 * Zs.b0 - Zs.a0 * Zs.b2 = m168_natF 5 := by
        dsimp only [Zs, m168_Zstar]
        rw [← m168_natF_mul 4 2, ← m168_natF_mul 3 1]
        exact m168_natF_sub_of_add (rfl : 3 + 5 = 8)
      rw [h5]
      exact OrderedField.mul_pos (OrderedField.mul_pos hk hk) (m168_natF_succ_pos 4)
    exact OrderedField.lt_irrefl 0 (OrderedField.lt_trans hPos hNeg)

  -- Diagonal-C K4 bridge obstruction over ANY OrderedField F (including R!) via Bezout + 30*Q4 SOS > 0!
  have hNoDiagC : ¬ ∃ (g1 g2 g3 lv cv k : F),
      (0 : F) < g1 ∧ (0 : F) < g2 ∧ (0 : F) < g3 ∧ (0 : F) < lv ∧ (0 : F) < cv ∧ (0 : F) < k ∧
      let ZC := m168_diagCBridgeBiquad g1 g2 g3 lv cv
      ZC.a2 = k * Zs.a2 ∧ ZC.a1 = k * Zs.a1 ∧ ZC.a0 = k * Zs.a0 ∧
      ZC.b2 = k * Zs.b2 ∧ ZC.b1 = k * Zs.b1 ∧ ZC.b0 = k * Zs.b0 := by
    rintro ⟨g1, g2, g3, lv, cv, k, hg1, hg2, hg3, hlv, hcv, _, ha2, ha1, ha0, hb2, hb1, hb0⟩
    dsimp only [m168_diagCBridgeBiquad, Zs, m168_Zstar] at ha2 ha1 ha0 hb2 hb1 hb0
    -- Step 1: E1 = 4 * E4 => ds * (g1 + g2) = g3 where ds = 4*g3 - 1 > 0
    let ds := m168_natF 4 * g3 - m168_natF 1
    let g1n := g3 - ds * g2
    have hds_S : ds * (g1 + g2) = g3 := by
      have h14 : cv * ((g1 + g2) + g3) = ((cv * g3) * (g1 + g2)) * m168_natF 4 := by
        rw [ha2, hb2, mul_assoc k (m168_natF 1) (m168_natF 4), ← m168_natF_mul 1 4]
      have hcv_c : (g1 + g2) + g3 = (g3 * (g1 + g2)) * m168_natF 4 := by
        apply eq_of_mul_right_cancel (ne_of_gt hcv)
        calc ((g1 + g2) + g3) * cv = cv * ((g1 + g2) + g3) := mul_comm _ cv
          _ = ((cv * g3) * (g1 + g2)) * m168_natF 4 := h14
          _ = ((g3 * (g1 + g2)) * m168_natF 4) * cv := by
              rw [mul_assoc cv g3 (g1 + g2), mul_comm cv (g3 * (g1 + g2)),
                  mul_assoc (g3 * (g1 + g2)) cv (m168_natF 4), mul_comm cv (m168_natF 4),
                  ← mul_assoc (g3 * (g1 + g2)) (m168_natF 4) cv]
      calc (m168_natF 4 * g3 - m168_natF 1) * (g1 + g2)
        _ = (g3 * (g1 + g2)) * m168_natF 4 - (g1 + g2) := by
            rw [sub_mul, ho, one_mul, mul_comm (m168_natF 4) g3,
                mul_assoc g3 (m168_natF 4) (g1 + g2), mul_comm (m168_natF 4) (g1 + g2),
                ← mul_assoc g3 (g1 + g2) (m168_natF 4)]
        _ = g3 := by rw [← hcv_c, add_comm (g1 + g2) g3, add_sub_cancel]
    have hdsPos : (0 : F) < ds := by
      have hS : (0 : F) < g1 + g2 := add_pos hg1 hg2
      have hp : (0 : F) < ds * (g1 + g2) := by rw [hds_S]; exact hg3
      have hm := OrderedField.mul_pos hp (inv_pos hS)
      rw [mul_assoc, mul_inv_cancel (ne_of_gt hS), mul_one] at hm
      exact hm
    have hds_g1 : ds * g1 = g1n := by
      calc ds * g1 = ds * (g1 + g2) - ds * g2 := by rw [mul_add ds g1 g2, add_sub_cancel]
        _ = g1n := by rw [hds_S]
    have hg1nPos : (0 : F) < g1n := by rw [← hds_g1]; exact OrderedField.mul_pos hdsPos hg1
    have hds_tot : ds * ((g1 + g2) + g3) = m168_natF 4 * sq g3 := by
      rw [mul_add ds (g1 + g2) g3, hds_S]
      dsimp only [ds]; unfold sq
      rw [sub_mul, ho, one_mul, mul_assoc (m168_natF 4) g3 g3, add_comm g3 _, sub_add_cancel]

    -- Step 2: 3 * E6 = 2 * E3 (cancel lv > 0, multiply by ds) => eq1_bpoly(g2, g3) = 0
    let eq1_bpoly : List (List m168_SInt) :=
      [[⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 5⟩], [⟨2, 0⟩, ⟨0, 5⟩], [⟨3, 0⟩, ⟨0, 12⟩]]
    have heq1_zero : m168_bEval eq1_bpoly g2 g3 = 0 := by
      have h32 : m168_natF 3 * ((g1 * g2 + g1 * g3) + g2 * g3) - m168_natF 2 * (g2 + g3) = 0 := by
        apply eq_of_mul_right_cancel (ne_of_gt hlv)
        rw [zero_mul, sub_mul]
        have pA : (m168_natF 3 * ((g1 * g2 + g1 * g3) + g2 * g3)) * lv =
                  m168_natF 3 * (lv * ((g1 * g2 + g1 * g3) + g2 * g3)) := by
          rw [mul_assoc, mul_comm _ lv]
        have pB : (m168_natF 2 * (g2 + g3)) * lv = m168_natF 2 * (lv * (g2 + g3)) := by
          rw [mul_assoc, mul_comm _ lv]
        rw [pA, pB, hb0, ha0,
            ← mul_assoc (m168_natF 3) k (m168_natF 2), mul_comm (m168_natF 3) k,
            mul_assoc k (m168_natF 3) (m168_natF 2), ← m168_natF_mul 3 2,
            ← mul_assoc (m168_natF 2) k (m168_natF 3), mul_comm (m168_natF 2) k,
            mul_assoc k (m168_natF 2) (m168_natF 3), ← m168_natF_mul 2 3, sub_self]
      have hd32 := congrArg (fun z => ds * z) h32
      dsimp only at hd32
      rw [mul_zero, mul_sub, ← mul_add g1 g2 g3,
          ← mul_assoc ds (m168_natF 3) _, mul_comm ds (m168_natF 3), mul_assoc (m168_natF 3) ds _,
          mul_add ds (g1 * (g2 + g3)) (g2 * g3), ← mul_assoc ds g1 (g2 + g3), hds_g1,
          ← mul_assoc ds (m168_natF 2) _, mul_comm ds (m168_natF 2), mul_assoc (m168_natF 2) ds _] at hd32
      have hAST : m168_natF 3 * (g1n * (g2 + g3) + ds * (g2 * g3)) - m168_natF 2 * (ds * (g2 + g3)) =
                  m168_bEval eq1_bpoly g2 g3 := by
        let X := m168_bVarX; let Y := m168_bVarY
        let ds_bp := m168_bSub (m168_bMul (m168_bConst 4) Y) (m168_bConst 1)
        let g1n_bp := m168_bSub Y (m168_bMul ds_bp X)
        let lhs_bp := m168_bSub
          (m168_bMul (m168_bConst 3) (m168_bAdd (m168_bMul g1n_bp (m168_bAdd X Y))
                                                (m168_bMul ds_bp (m168_bMul X Y))))
          (m168_bMul (m168_bConst 2) (m168_bMul ds_bp (m168_bAdd X Y)))
        have hL : m168_natF 3 * (g1n * (g2 + g3) + ds * (g2 * g3)) - m168_natF 2 * (ds * (g2 + g3)) =
                  m168_bEval lhs_bp g2 g3 := by
          dsimp only [lhs_bp, g1n_bp, ds_bp, X, Y, g1n, ds]
          repeat (first | rw [m168_bEval_sub] | rw [m168_bEval_add] | rw [m168_bEval_mul] | rw [m168_bEval_const] | rw [m168_bEval_varX] | rw [m168_bEval_varY])
        rw [hL]; exact m168_bEval_eqB g2 g3 rfl
      rw [← hAST]; exact hd32

    -- Step 3: 2 * E2 = E5 (multiplied by ds) and E1 * E3 = 12 * E2^2 => eq2_bpoly(g2, g3) = 0
    let CL_num := g1n * ((m168_natF 2 * g2 + m168_natF 2 * g3) - g2 * g3)
    have hCL : (m168_natF 2 - m168_natF 7 * g3) * (cv * lv) = CL_num := by
      have h25 : m168_natF 2 * (cv * lv + g1 * (g2 + g3)) -
                 ((cv * lv) * (g1 + g2) + (g1 * g2) * g3) = 0 := by
        rw [ha1, hb1, ← mul_assoc (m168_natF 2) k (m168_natF 1), mul_comm (m168_natF 2) k,
            mul_assoc k (m168_natF 2) (m168_natF 1), ← m168_natF_mul 2 1, sub_self]
      have hd25 := congrArg (fun z => ds * z) h25
      dsimp only at hd25
      rw [mul_zero, mul_sub] at hd25
      have hp1 : ds * (m168_natF 2 * (cv * lv + g1 * (g2 + g3))) =
                 (m168_natF 2 * ds) * (cv * lv) + g1n * (m168_natF 2 * g2 + m168_natF 2 * g3) := by
        rw [mul_add (m168_natF 2), mul_add ds, ← mul_assoc ds (m168_natF 2) (cv * lv),
            mul_comm ds (m168_natF 2),
            ← mul_assoc ds (m168_natF 2) (g1 * (g2 + g3)), mul_comm ds (m168_natF 2),
            mul_assoc (m168_natF 2) ds (g1 * (g2 + g3)), ← mul_assoc ds g1 (g2 + g3), hds_g1,
            ← mul_assoc (m168_natF 2) g1n (g2 + g3), mul_comm (m168_natF 2) g1n,
            mul_assoc g1n (m168_natF 2) (g2 + g3), mul_add (m168_natF 2) g2 g3]
      have hp2 : ds * ((cv * lv) * (g1 + g2) + (g1 * g2) * g3) =
                 g3 * (cv * lv) + g1n * (g2 * g3) := by
        rw [mul_add ds, mul_comm (cv * lv) (g1 + g2), ← mul_assoc ds (g1 + g2) (cv * lv), hds_S,
            mul_assoc g1 g2 g3, ← mul_assoc ds g1 (g2 * g3), hds_g1]
      rw [hp1, hp2, ← sub_add_sub_comm, ← sub_mul _ _ (cv * lv), ← mul_sub g1n] at hd25
      have hc : m168_natF 2 * ds - g3 = -(m168_natF 2 - m168_natF 7 * g3) := by
        dsimp only [ds]
        have hL : m168_natF 2 * (m168_natF 4 * g3 - m168_natF 1) - g3 =
                  m168_uEval (m168_uSub (m168_uMul (m168_uConst 2)
                                                   (m168_uSub (m168_uMul (m168_uConst 4) m168_uVar) (m168_uConst 1)))
                                        m168_uVar) g3 := by
          repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
        have hR : -(m168_natF 2 - m168_natF 7 * g3) =
                  m168_uEval (m168_uSub (m168_uConst 0)
                                        (m168_uSub (m168_uConst 2) (m168_uMul (m168_uConst 7) m168_uVar))) g3 := by
          repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
          have hz : (m168_natF 0 : F) = 0 := rfl
          rw [hz, sub_eq_add_neg (0 : F) _, zero_add]
        rw [hL, hR]; exact m168_uEval_eqB g3 rfl
      rw [hc, neg_mul] at hd25
      have ha := congrArg (fun z => z + (m168_natF 2 - m168_natF 7 * g3) * (cv * lv)) hd25
      dsimp only at ha
      rw [zero_add, add_comm (-(_)) CL_num, add_assoc CL_num _ _, neg_add_cancel, add_zero] at ha
      exact ha.symm

    let eq2_bpoly : List (List m168_SInt) :=
      [[⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨27, 0⟩, ⟨0, 56⟩],
       [⟨0, 0⟩, ⟨0, 8⟩, ⟨47, 0⟩, ⟨0, 91⟩, ⟨28, 0⟩],
       [⟨0, 4⟩, ⟨8, 0⟩, ⟨49, 0⟩, ⟨0, 116⟩],
       [⟨0, 12⟩, ⟨96, 0⟩, ⟨0, 240⟩, ⟨192, 0⟩]]

    have heq2_zero : m168_bEval eq2_bpoly g2 g3 = 0 := by
      have h12 : (cv * ((g1 + g2) + g3)) * (lv * (g2 + g3)) -
                 m168_natF 12 * sq (cv * lv + g1 * (g2 + g3)) = 0 := by
        unfold sq
        rw [ha2, ha0, ha1,
            mul_mul_mul_comm k (m168_natF 4) k (m168_natF 3),
            mul_mul_mul_comm k (m168_natF 1) k (m168_natF 1),
            ← mul_assoc (m168_natF 12) (k * k) _, mul_comm (m168_natF 12) (k * k),
            mul_assoc (k * k) (m168_natF 12) _,
            ← m168_natF_mul 4 3, ← m168_natF_mul 1 1, ← m168_natF_mul 12 1, sub_self]
      let W := m168_natF 2 - m168_natF 7 * g3
      have hsc := congrArg (fun z => (sq W * sq ds) * z) h12
      dsimp only at hsc
      rw [mul_zero, mul_sub] at hsc
      have hS1 : (sq W * sq ds) * ((cv * ((g1 + g2) + g3)) * (lv * (g2 + g3))) =
                 (ds * CL_num) * (W * ((m168_natF 4 * sq g3) * (g2 + g3))) := by
        unfold sq at *
        have hc1 : (cv * ((g1 + g2) + g3)) * (lv * (g2 + g3)) =
                   (cv * lv) * (((g1 + g2) + g3) * (g2 + g3)) := mul_mul_mul_comm cv _ lv _
        rw [hc1, mul_mul_mul_comm (W * W) (ds * ds) (cv * lv) _,
            mul_comm (W * W) (cv * lv), ← mul_assoc (cv * lv) W W, mul_comm (cv * lv) W,
            ← mul_assoc ((W * (cv * lv)) * W) (ds * ds) _,
            mul_mul_mul_comm (W * (cv * lv)) W ds ds, mul_comm (W * (cv * lv)) ds, hCL,
            mul_assoc (ds * CL_num) (W * ds) _]
        apply congrArg (fun z => (ds * CL_num) * z)
        rw [mul_assoc W ds (((g1 + g2) + g3) * (g2 + g3)),
            ← mul_assoc ds ((g1 + g2) + g3) (g2 + g3), hds_tot]
      have hS2 : (sq W * sq ds) * (m168_natF 12 * sq (cv * lv + g1 * (g2 + g3))) =
                 m168_natF 12 * sq (ds * CL_num + W * (g1n * (g2 + g3))) := by
        have hinner : (W * ds) * (cv * lv + g1 * (g2 + g3)) =
                      ds * CL_num + W * (g1n * (g2 + g3)) := by
          rw [mul_add, mul_comm W ds, mul_assoc ds W (cv * lv), hCL,
              mul_comm ds W, mul_assoc W ds (g1 * (g2 + g3)), ← mul_assoc ds g1 (g2 + g3), hds_g1]
        unfold sq at *
        rw [← mul_assoc ((W * W) * (ds * ds)) (m168_natF 12) _,
            mul_comm ((W * W) * (ds * ds)) (m168_natF 12), mul_assoc (m168_natF 12),
            ← mul_mul_mul_comm W ds W ds, mul_mul_mul_comm (W * ds) (W * ds) _ _, hinner]
      rw [hS1, hS2] at hsc
      have hFact : (ds * CL_num) * (W * ((m168_natF 4 * sq g3) * (g2 + g3))) -
                   m168_natF 12 * sq (ds * CL_num + W * (g1n * (g2 + g3))) =
                   (m168_natF 4 * (sq g3 * g1n)) * m168_bEval eq2_bpoly g2 g3 := by
        let M21 := (m168_natF 2 * g2 + m168_natF 2 * g3) - g2 * g3
        have hPull : (ds * CL_num) * (W * ((m168_natF 4 * sq g3) * (g2 + g3))) -
                     m168_natF 12 * sq (ds * CL_num + W * (g1n * (g2 + g3))) =
                     g1n * ((ds * M21) * (W * ((m168_natF 4 * sq g3) * (g2 + g3))) -
                            (m168_natF 12 * g1n) * sq (ds * M21 + W * (g2 + g3))) := by
          dsimp only [CL_num, M21]; unfold sq
          have pA : (ds * (g1n * ((m168_natF 2 * g2 + m168_natF 2 * g3) - g2 * g3))) *
                      (W * ((m168_natF 4 * (g3 * g3)) * (g2 + g3))) =
                    g1n * ((ds * ((m168_natF 2 * g2 + m168_natF 2 * g3) - g2 * g3)) *
                      (W * ((m168_natF 4 * (g3 * g3)) * (g2 + g3)))) := by
            rw [← mul_assoc ds g1n _, mul_comm ds g1n, mul_assoc g1n ds _, mul_assoc g1n _ _]
          have pB : m168_natF 12 * ((ds * (g1n * M21) + W * (g1n * (g2 + g3))) *
                                    (ds * (g1n * M21) + W * (g1n * (g2 + g3)))) =
                    g1n * ((m168_natF 12 * g1n) * ((ds * M21 + W * (g2 + g3)) * (ds * M21 + W * (g2 + g3)))) := by
            have hin : ds * (g1n * M21) + W * (g1n * (g2 + g3)) = g1n * (ds * M21 + W * (g2 + g3)) := by
              rw [← mul_assoc ds g1n M21, mul_comm ds g1n, mul_assoc g1n ds M21,
                  ← mul_assoc W g1n (g2 + g3), mul_comm W g1n, mul_assoc g1n W (g2 + g3), ← mul_add g1n]
            change m168_natF 12 * ((ds * (g1n * M21) + W * (g1n * (g2 + g3))) *
                                   (ds * (g1n * M21) + W * (g1n * (g2 + g3)))) = _
            rw [hin, mul_mul_mul_comm g1n _ g1n _, ← mul_assoc (m168_natF 12) (g1n * g1n) _,
                ← mul_assoc (m168_natF 12) g1n g1n, mul_comm (m168_natF 12) g1n,
                mul_assoc g1n (m168_natF 12) g1n, mul_comm g1n (m168_natF 12),
                mul_assoc g1n (m168_natF 12 * g1n) _]
          dsimp only [M21] at pB
          rw [pA, pB, ← mul_sub g1n]
        rw [hPull, mul_comm (m168_natF 4) (sq g3 * g1n), mul_comm (sq g3) g1n,
            mul_assoc g1n (sq g3) (m168_natF 4), mul_assoc g1n _ (m168_bEval eq2_bpoly g2 g3)]
        apply congrArg (fun z => g1n * z)
        let ds_lit : List (List m168_SInt) := [[⟨0, 1⟩, ⟨4, 0⟩]]
        let m21_lit : List (List m168_SInt) := [[⟨0, 0⟩, ⟨2, 0⟩], [⟨2, 0⟩, ⟨0, 1⟩]]
        let w_lit : List (List m168_SInt) := [[⟨2, 0⟩, ⟨0, 7⟩]]
        let xy_lit : List (List m168_SInt) := [[⟨0, 0⟩, ⟨1, 0⟩], [⟨1, 0⟩]]
        let y2_4_lit : List (List m168_SInt) := [[⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩]]
        let g1n_lit : List (List m168_SInt) := [[⟨0, 0⟩, ⟨1, 0⟩], [⟨1, 0⟩, ⟨0, 4⟩]]
        let dm_bp := m168_bMul ds_lit m21_lit
        let s_bp  := m168_bAdd dm_bp (m168_bMul w_lit xy_lit)
        let lhs_bp := m168_bSub
          (m168_bMul dm_bp (m168_bMul w_lit (m168_bMul y2_4_lit xy_lit)))
          (m168_bMul (m168_bScaleRow (m168_uConst 12) g1n_lit) (m168_bMul s_bp s_bp))
        let rhs_bp := m168_bMul y2_4_lit eq2_bpoly
        have hdl : m168_bEval ds_lit g2 g3 = ds := by
          have h1 : ds = m168_bEval (m168_bSub (m168_bMul (m168_bConst 4) m168_bVarY) (m168_bConst 1)) g2 g3 := by
            dsimp only [ds]; rw [m168_bEval_sub, m168_bEval_mul, m168_bEval_const, m168_bEval_const, m168_bEval_varY]
          rw [h1]; exact m168_bEval_eqB g2 g3 rfl
        have hml : m168_bEval m21_lit g2 g3 = M21 := by
          let X := m168_bVarX; let Y := m168_bVarY
          have h1 : M21 = m168_bEval (m168_bSub (m168_bAdd (m168_bMul (m168_bConst 2) X) (m168_bMul (m168_bConst 2) Y))
                                                (m168_bMul X Y)) g2 g3 := by
            dsimp only [M21, X, Y]
            repeat (first | rw [m168_bEval_sub] | rw [m168_bEval_add] | rw [m168_bEval_mul] | rw [m168_bEval_const] | rw [m168_bEval_varX] | rw [m168_bEval_varY])
          rw [h1]; exact m168_bEval_eqB g2 g3 rfl
        have hwl : m168_bEval w_lit g2 g3 = W := by
          have h1 : W = m168_bEval (m168_bSub (m168_bConst 2) (m168_bMul (m168_bConst 7) m168_bVarY)) g2 g3 := by
            dsimp only [W]; rw [m168_bEval_sub, m168_bEval_const, m168_bEval_mul, m168_bEval_const, m168_bEval_varY]
          rw [h1]; exact m168_bEval_eqB g2 g3 rfl
        have hxyl : m168_bEval xy_lit g2 g3 = g2 + g3 := by
          have h1 : g2 + g3 = m168_bEval (m168_bAdd m168_bVarX m168_bVarY) g2 g3 := by
            rw [m168_bEval_add, m168_bEval_varX, m168_bEval_varY]
          rw [h1]; exact m168_bEval_eqB g2 g3 rfl
        have hy2l : m168_bEval y2_4_lit g2 g3 = m168_natF 4 * sq g3 := by
          have h1 : m168_natF 4 * sq g3 = m168_bEval (m168_bMul (m168_bConst 4) (m168_bMul m168_bVarY m168_bVarY)) g2 g3 := by
            unfold sq; rw [m168_bEval_mul, m168_bEval_const, m168_bEval_mul, m168_bEval_varY]
          rw [h1]; exact m168_bEval_eqB g2 g3 rfl
        have hgl : m168_bEval g1n_lit g2 g3 = g1n := by
          let X := m168_bVarX; let Y := m168_bVarY
          have h1 : g1n = m168_bEval (m168_bSub Y (m168_bMul (m168_bSub (m168_bMul (m168_bConst 4) Y) (m168_bConst 1)) X)) g2 g3 := by
            dsimp only [g1n, ds, X, Y]
            repeat (first | rw [m168_bEval_sub] | rw [m168_bEval_add] | rw [m168_bEval_mul] | rw [m168_bEval_const] | rw [m168_bEval_varX] | rw [m168_bEval_varY])
          rw [h1]; exact m168_bEval_eqB g2 g3 rfl
        have hL : (ds * M21) * (W * ((m168_natF 4 * sq g3) * (g2 + g3))) -
                  (m168_natF 12 * g1n) * sq (ds * M21 + W * (g2 + g3)) =
                  m168_bEval lhs_bp g2 g3 := by
          dsimp only [lhs_bp, s_bp, dm_bp]
          rw [m168_bEval_sub, m168_bEval_mul, m168_bEval_mul, m168_bEval_mul, m168_bEval_mul,
              m168_bEval_mul, m168_bEval_scaleRow, m168_uEval_const, m168_bEval_mul,
              m168_bEval_add, m168_bEval_mul, m168_bEval_mul,
              hdl, hml, hwl, hy2l, hxyl, hgl]
          unfold sq; rfl
        have hR : (sq g3 * m168_natF 4) * m168_bEval eq2_bpoly g2 g3 =
                  m168_bEval rhs_bp g2 g3 := by
          dsimp only [rhs_bp]
          rw [m168_bEval_mul, hy2l, mul_comm (sq g3) (m168_natF 4)]
        rw [hL, hR]
        exact m168_bEval_eqB g2 g3 rfl
      rw [hFact] at hsc
      have hPrePos : (0 : F) < m168_natF 4 * (sq g3 * g1n) :=
        OrderedField.mul_pos (m168_natF_succ_pos 3)
          (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt hg3)) hg1nPos)
      apply eq_of_mul_right_cancel (ne_of_gt hPrePos)
      rw [zero_mul, mul_comm _ (m168_natF 4 * (sq g3 * g1n))]
      exact hsc

    -- Step 4: Bezout U_s * eq1 + V_s * eq2 = -9 * g3^4 * (4*g3 - 1)^4 * Q4(g3) = 0, while 30*Q4(g3) > 0!
    let Us_bpoly : List (List m168_SInt) :=
      [[⟨0, 0⟩, ⟨96, 0⟩, ⟨0, 2472⟩, ⟨27720, 0⟩, ⟨0, 175113⟩, ⟨671508, 0⟩, ⟨0, 1556919⟩, ⟨1993152, 0⟩, ⟨0, 967584⟩, ⟨0, 396288⟩, ⟨389376, 0⟩],
       [⟨96, 0⟩, ⟨0, 2160⟩, ⟨20964, 0⟩, ⟨0, 114264⟩, ⟨382221, 0⟩, ⟨0, 807408⟩, ⟨1064604, 0⟩, ⟨0, 796176⟩, ⟨172608, 0⟩, ⟨158976, 0⟩],
       [⟨288, 0⟩, ⟨0, 7344⟩, ⟨81684, 0⟩, ⟨0, 517968⟩, ⟨2054592, 0⟩, ⟨0, 5266944⟩, ⟨8713152, 0⟩, ⟨0, 9006336⟩, ⟨5354496, 0⟩, ⟨0, 1437696⟩]]
    let Vs_bpoly : List (List m168_SInt) :=
      [[⟨48, 0⟩, ⟨0, 1032⟩, ⟨9474, 0⟩, ⟨0, 47904⟩, ⟨143133, 0⟩, ⟨0, 250080⟩, ⟨231312, 0⟩, ⟨0, 81792⟩],
       [⟨72, 0⟩, ⟨0, 1548⟩, ⟨13941, 0⟩, ⟨0, 67536⟩, ⟨187740, 0⟩, ⟨0, 295632⟩, ⟨244800, 0⟩, ⟨0, 89856⟩]]
    let Q4_u : List m168_SInt := [⟨72, 0⟩, ⟨0, 668⟩, ⟨2167, 0⟩, ⟨0, 2341⟩, ⟨845, 0⟩]

    -- Scale by -30: -30 * (-9 * g3^4 * ds^4 * Q4) = 270 * g3^4 * ds^4 * Q4 = 9 * g3^4 * ds^4 * (30 * Q4)
    have hBezZstar : ((m168_natF 9 * (sq (sq g3) * sq (sq ds))) * (m168_natF 30 * m168_uEval Q4_u g3)) = 0 := by
      have hcomb : m168_bEval (m168_bScaleRow [⟨0, 30⟩]
                     (m168_bAdd (m168_bMul Us_bpoly eq1_bpoly) (m168_bMul Vs_bpoly eq2_bpoly))) g2 g3 = 0 := by
        rw [m168_bEval_scaleRow, m168_bEval_add, m168_bEval_mul, m168_bEval_mul,
            heq1_zero, heq2_zero, mul_zero, mul_zero, add_zero, mul_zero]
      let Y := m168_bVarY
      let y2 := m168_bMul Y Y
      let ds_bp := m168_bSub (m168_bMul (m168_bConst 4) Y) (m168_bConst 1)
      let ds2 := m168_bMul ds_bp ds_bp
      let tgt_bp := m168_bMul (m168_bMul (m168_bConst 9) (m168_bMul (m168_bMul y2 y2) (m168_bMul ds2 ds2)))
                              (m168_bMul (m168_bConst 30) [Q4_u])
      have hTgt : ((m168_natF 9 * (sq (sq g3) * sq (sq ds))) * (m168_natF 30 * m168_uEval Q4_u g3)) =
                  m168_bEval tgt_bp g2 g3 := by
        unfold sq; dsimp only [tgt_bp, ds2, ds_bp, y2, Y, ds]
        have hQ4b : m168_bEval [Q4_u] g2 g3 = m168_uEval Q4_u g3 := by
          show m168_uEval Q4_u g3 + g2 * 0 = m168_uEval Q4_u g3
          rw [mul_zero, add_zero]
        repeat (first | rw [m168_bEval_sub] | rw [m168_bEval_add] | rw [m168_bEval_mul] | rw [m168_bEval_const] | rw [m168_bEval_varX] | rw [m168_bEval_varY])
        rw [hQ4b]
      rw [hTgt, ← m168_bEval_eqB g2 g3 (rfl : m168_bEqB (m168_bScaleRow [⟨0, 30⟩] (m168_bAdd (m168_bMul Us_bpoly eq1_bpoly) (m168_bMul Vs_bpoly eq2_bpoly))) tgt_bp = true)]
      exact hcomb

    -- Prove 30 * Q4(g3) = 15*(41*g3^2 - 56*g3 + 10)^2 + 15*(3*g3^2 - 15*g3 + 3)^2 + (45*g3 - 21)^2 + 84 > 0!
    have h30Q4Pos : (0 : F) < m168_natF 30 * m168_uEval Q4_u g3 := by
      let P1 := (m168_natF 41 * sq g3 - m168_natF 56 * g3) + m168_natF 10
      let P2 := (m168_natF 3 * sq g3 - m168_natF 15 * g3) + m168_natF 3
      let P3 := m168_natF 45 * g3 - m168_natF 21
      have hSOS30 : m168_natF 30 * m168_uEval Q4_u g3 =
                    ((m168_natF 15 * sq P1 + m168_natF 15 * sq P2) + sq P3) + m168_natF 84 := by
        let y2_u := m168_uMul m168_uVar m168_uVar
        let p1_u := m168_uAdd (m168_uSub (m168_uMul (m168_uConst 41) y2_u) (m168_uMul (m168_uConst 56) m168_uVar)) (m168_uConst 10)
        let p2_u := m168_uAdd (m168_uSub (m168_uMul (m168_uConst 3) y2_u) (m168_uMul (m168_uConst 15) m168_uVar)) (m168_uConst 3)
        let p3_u := m168_uSub (m168_uMul (m168_uConst 45) m168_uVar) (m168_uConst 21)
        let rhs_u := m168_uAdd
          (m168_uAdd (m168_uAdd (m168_uMul (m168_uConst 15) (m168_uMul p1_u p1_u))
                                (m168_uMul (m168_uConst 15) (m168_uMul p2_u p2_u)))
                     (m168_uMul p3_u p3_u))
          (m168_uConst 84)
        have hL : m168_natF 30 * m168_uEval Q4_u g3 = m168_uEval (m168_uMul (m168_uConst 30) Q4_u) g3 := by
          rw [m168_uEval_mul, m168_uEval_const]
        have hR : ((m168_natF 15 * sq P1 + m168_natF 15 * sq P2) + sq P3) + m168_natF 84 =
                  m168_uEval rhs_u g3 := by
          dsimp only [rhs_u, p1_u, p2_u, p3_u, y2_u, P1, P2, P3]; unfold sq
          repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
        rw [hL, hR]; exact m168_uEval_eqB g3 rfl
      rw [hSOS30]
      exact add_pos_of_nonneg_of_pos
        (add_nonneg
          (add_nonneg (mul_nonneg (le_of_lt (m168_natF_succ_pos 14)) (sq_nonneg _))
                      (mul_nonneg (le_of_lt (m168_natF_succ_pos 14)) (sq_nonneg _)))
          (sq_nonneg _))
        (m168_natF_succ_pos 83)

    have hLHS_pos : (0 : F) < (m168_natF 9 * (sq (sq g3) * sq (sq ds))) * (m168_natF 30 * m168_uEval Q4_u g3) :=
      OrderedField.mul_pos
        (OrderedField.mul_pos (m168_natF_succ_pos 8)
          (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hg3))))
                                (sq_pos_of_ne_zero (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hdsPos))))))
        h30Q4Pos
    exact ne_of_gt hLHS_pos hBezZstar

  exact ⟨hSOS, hReZ1, hZ1_lt, hZ0_lt_Zinf, hReY2, hY2_lt, hYinf_lt_Y0,
         hNonReg, hRes53, hNoSq106_159, hNoDiagL, hNoDiagC⟩

-- Private zero-axiom OrderedField helpers for Theorems 10–12:
private theorem m168_lt_trans {F : Type u} [OrderedField F] {a b c : F}
    (h1 : a < b) (h2 : b < c) : a < c :=
  OrderedField.lt_trans h1 h2

private theorem m168_add_lt_add_left {F : Type u} [OrderedField F] {a b : F}
    (h : a < b) (c : F) : c + a < c + b :=
  OrderedField.add_lt_add_left h c

private theorem m168_lt_of_lt_of_le {F : Type u} [OrderedField F] {a b c : F}
    (h1 : a < b) (h2 : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp h2 with
  | inl hlt => exact OrderedField.lt_trans h1 hlt
  | inr heq => rw [← heq]; exact h1

private theorem m168_not_lt_of_ge {F : Type u} [OrderedField F] {a b : F}
    (h : b ≤ a) : ¬ (a < b) := by
  intro hab
  exact OrderedField.lt_irrefl a (m168_lt_of_lt_of_le hab h)

private theorem m168_neg_lt_zero {F : Type u} [OrderedField F] {a : F}
    (h : (0 : F) < a) : -a < 0 := by
  have h1 := OrderedField.add_lt_add_left h (-a)
  rw [neg_add_cancel, add_zero] at h1
  exact h1

private theorem m168_sub_neg_eq_add {F : Type u} [OrderedField F] (a b : F) :
    a - (-b) = a + b := by
  rw [sub_eq_add_neg, neg_neg]

private theorem m168_sub_eq_neg_add {F : Type u} [OrderedField F] (a b : F) :
    a - b = -b + a := by
  rw [sub_eq_add_neg, add_comm]

private theorem m168_add_congr {F : Type u} [OrderedField F] {a1 a2 b1 b2 : F}
    (h1 : a1 = a2) (h2 : b1 = b2) : a1 + b1 = a2 + b2 := by
  rw [h1, h2]

private theorem m168_div_eq_of_den_mul {F : Type u} [OrderedField F] {d n V1 Iin : F}
    (hd : (0 : F) < d) (hI : Iin ≠ 0) (hMain : d * V1 = n * Iin) :
    V1 / Iin = n / d := by
  apply eq_of_mul_right_cancel hI
  apply eq_of_mul_right_cancel (ne_of_gt hd)
  calc ((V1 / Iin) * Iin) * d
    _ = V1 * d := by rw [div_mul_cancel V1 hI]
    _ = d * V1 := mul_comm V1 d
    _ = n * Iin := hMain
    _ = ((n / d) * d) * Iin := by rw [div_mul_cancel n (ne_of_gt hd)]
    _ = ((n / d) * Iin) * d := by rw [mul_assoc (n / d) d Iin, mul_comm d Iin, ← mul_assoc]

-- ============================================================================
-- DEFINITIONS FOR THEOREMS 10–12 (MINIMUM-RESISTANCE BIQUAD & RICHARDS BOUND)
-- ============================================================================

/-- Minimum-resistance rational biquadratic `Z_min(s) = (s^2 + s + 1)/(s^2 + s + 4)`
    with irrational imaginary-axis resistance null `w_0 = sqrt(2) ∉ Q` (`reNum(u) = (u - 2)^2`),
    all four Jiang-Smith regularity margins strictly obstructed, yet rational Bott-Duffin
    extraction frequency `mu* = 1 ∈ Q` (`Z_min(1) = 1/2`). -/
def m168_Zmin {F : Type u} [OrderedField F] : m168_Biquad F :=
  ⟨m168_natF 1, m168_natF 1, m168_natF 1, m168_natF 1, m168_natF 1, m168_natF 4⟩

/-- Universal `sqrt`-free rational Richards regularization threshold
    `mu_reg(rho, c1, d1, d0) = (d0 + 1) + 4*d0/d1 + 4*rho*d0/c1` over any `OrderedField F`. -/
def m168_richardsRegBound {F : Type u} [OrderedField F] (rho c1 d1 d0 : F) : F :=
  ((d0 + 1) + (m168_natF 4 * d0) / d1) + (m168_natF 4 * (rho * d0)) / c1

-- ============================================================================
-- THEOREM 10: IRRATIONAL RESISTANCE-NULL BIQUAD & 8-ELEMENT RATIONAL SYNTHESIS
-- ============================================================================
/-- **Theorem 10 (`m168_minimum_function_irrational_null_rational_synthesis`)**:
    For `Z_min(s) = (s^2 + s + 1)/(s^2 + s + 4)`:
    1. `Z_min` is strictly non-regular (`¬ m168_IsRegularBiquad m168_Zmin`) and its real-part
       numerator satisfies `m168_reNum m168_Zmin u = sq (u - 2) ≥ 0` (vanishing iff `u = 2`,
       i.e. at the irrational boundary null `w_0 = sqrt(2)`);
    2. Constructive zero-axiom rational strict passivity: for all `p, q : Nat` (`q ≠ 0`),
       `p * p ≠ 2 * (q * q)`, so at every rational frequency `w = m168_sEval num / m168_natF den`
       (`den ≠ 0`), `sq w ≠ 2` and `0 < m168_reZ m168_Zmin (sq w)`;
    3. Exact 8-element (`3L, 3C, 2R`) positive rational Bott-Duffin KCL realization at `mu* = 1`:
       `LA0 = 1/2, RA1 = 1, CA2 = 2/3, LA2 = 3/4, CB0 = 2, RB1 = 1/4, LB2 = 1/6, CB2 = 3`
       are all strictly positive in `F`, and from raw branch laws + local nodal KCL they satisfy
       `(s^2 + s + 4) * V1 = (s^2 + s + 1) * Iin` and `V1 / Iin = Z_min(s)` for all `s > 0`. -/
theorem m168_minimum_function_irrational_null_rational_synthesis {F : Type u} [OrderedField F] :
    let Zmin : m168_Biquad F := m168_Zmin
    let LA0 : F := m168_natF 1 / m168_natF 2
    let RA1 : F := m168_natF 1
    let CA2 : F := m168_natF 2 / m168_natF 3
    let LA2 : F := m168_natF 3 / m168_natF 4
    let CB0 : F := m168_natF 2
    let RB1 : F := m168_natF 1 / m168_natF 4
    let LB2 : F := m168_natF 1 / m168_natF 6
    let CB2 : F := m168_natF 3
    (¬ m168_IsRegularBiquad Zmin ∧
      ∀ u : F, m168_reNum Zmin u = sq (u - m168_natF 2) ∧ (0 : F) ≤ m168_reNum Zmin u) ∧
    ((∀ {p q : Nat}, q ≠ 0 → p * p ≠ 2 * (q * q)) ∧
      ∀ (num : m168_SInt) (den : Nat), den ≠ 0 →
        let w : F := m168_sEval num / m168_natF den
        sq w ≠ m168_natF 2 ∧ (0 : F) < m168_reZ Zmin (sq w)) ∧
    ((0 : F) < LA0 ∧ (0 : F) < RA1 ∧ (0 : F) < CA2 ∧ (0 : F) < LA2 ∧
      (0 : F) < CB0 ∧ (0 : F) < RB1 ∧ (0 : F) < LB2 ∧ (0 : F) < CB2 ∧
      ∀ (s V1 VM VA2 VB2 Iin iLA0 iRA1 iCA2 iLA2 iCB0 iRB1 iLB2 : F),
        (0 : F) < s →
        V1 - VM = (LA0 * s) * iLA0 →
        V1 - VA2 = RA1 * iRA1 →
        iCA2 = (CA2 * s) * (VA2 - VM) →
        VA2 - VM = (LA2 * s) * iLA2 →
        Iin = iLA0 + iRA1 →
        iRA1 = iCA2 + iLA2 →
        iCB0 = (CB0 * s) * VM →
        VM = RB1 * iRB1 →
        VM - VB2 = (LB2 * s) * iLB2 →
        iLB2 = (CB2 * s) * VB2 →
        Iin = (iCB0 + iRB1) + iLB2 →
        m168_biquadDen Zmin s * V1 = m168_biquadNum Zmin s * Iin ∧
        (Iin ≠ 0 → V1 / Iin = m168_biquadEval Zmin s)) := by
  let Zmin : m168_Biquad F := m168_Zmin
  have h1eq : (m168_natF 1 : F) = 1 := zero_add 1
  have h2eq : (m168_natF 2 : F) = 2 := by show ((0 : F) + 1) + 1 = 2; rw [zero_add]; rfl
  have hNat2 : ∀ {p q : Nat}, q ≠ 0 → p * p ≠ 2 * (q * q) :=
    fun hq => m168_no_sq_2k_fuel (F := F) (k := 1) rfl _ Nat.le.refl hq

  refine ⟨⟨?_, ?_⟩, ⟨hNat2, ?_⟩, ?_⟩

  -- 1a) Strict non-regularity of Zmin (`Z0: -9 < 0`, `Zinf: -12 < 0`, `Y0: -3 < 0`, `Yinf: -3 < 0`):
  · intro hReg
    dsimp only [m168_IsRegularBiquad, Zmin, m168_Zmin] at hReg
    have hB : m168_natF 1 * m168_natF 1 - (m168_natF 1 * m168_natF 4 + m168_natF 1 * m168_natF 1) =
              -(m168_natF 4 : F) := by
      rw [← m168_natF_mul 1 1, ← m168_natF_mul 1 4, ← m168_natF_add 4 1,
          ← neg_sub (m168_natF 5) (m168_natF 1), m168_natF_sub_of_add (rfl : 1 + 4 = 5)]
    have hEz : sq (m168_natF 1 : F) - 2 * (m168_natF 4 * m168_natF 1) = -(m168_natF 7 : F) := by
      unfold sq
      rw [← h2eq, ← m168_natF_mul 1 1, ← m168_natF_mul 4 1, ← m168_natF_mul 2 4,
          ← neg_sub (m168_natF 8) (m168_natF 1), m168_natF_sub_of_add (rfl : 1 + 7 = 8)]
    have hEy : sq (m168_natF 1 : F) - 2 * (m168_natF 1 * m168_natF 1) = -(m168_natF 1 : F) := by
      unfold sq
      rw [← h2eq, ← m168_natF_mul 1 1, ← m168_natF_mul 2 1,
          ← neg_sub (m168_natF 2) (m168_natF 1), m168_natF_sub_of_add (rfl : 1 + 1 = 2)]
    cases hReg with
    | inl hZ0 =>
        have hm := hZ0.2
        rw [hB, hEz, neg_mul, ← m168_natF_mul 4 4, mul_neg, m168_sub_neg_eq_add,
            ← m168_natF_mul 1 7, ← m168_sub_eq_neg_add,
            ← neg_sub (m168_natF 16) (m168_natF 7), m168_natF_sub_of_add (rfl : 7 + 9 = 16)] at hm
        exact m168_not_lt_of_ge hm (m168_neg_lt_zero (m168_natF_succ_pos 8))
    | inr hRest1 =>
        cases hRest1 with
        | inl hZi =>
            have hm := hZi.2
            rw [← m168_natF_mul 1 1, ← m168_natF_mul 1 4,
                ← neg_sub (m168_natF 4) (m168_natF 1), m168_natF_sub_of_add (rfl : 1 + 3 = 4),
                neg_mul, ← m168_natF_mul 3 4] at hm
            exact m168_not_lt_of_ge hm (m168_neg_lt_zero (m168_natF_succ_pos 11))
        | inr hRest2 =>
            cases hRest2 with
            | inl hY0 =>
                have hm := hY0.1
                rw [← m168_natF_mul 1 1, ← m168_natF_mul 4 1,
                    ← neg_sub (m168_natF 4) (m168_natF 1), m168_natF_sub_of_add (rfl : 1 + 3 = 4),
                    neg_mul, ← m168_natF_mul 3 1] at hm
                exact m168_not_lt_of_ge hm (m168_neg_lt_zero (m168_natF_succ_pos 2))
            | inr hYi =>
                have hm := hYi.1
                rw [hB, hEy, neg_mul, ← m168_natF_mul 4 1, mul_neg, m168_sub_neg_eq_add,
                    ← m168_natF_mul 1 1, ← m168_sub_eq_neg_add,
                    ← neg_sub (m168_natF 4) (m168_natF 1), m168_natF_sub_of_add (rfl : 1 + 3 = 4)] at hm
                exact m168_not_lt_of_ge hm (m168_neg_lt_zero (m168_natF_succ_pos 2))

  -- 1b) `m168_reNum Zmin u = sq (u - 2) ≥ 0`:
  · intro u
    have hid : m168_reNum Zmin u = sq (u - m168_natF 2) := by
      let L_u := m168_uAdd (m168_uMul (m168_uSub (m168_uConst 1) (m168_uMul (m168_uConst 1) m168_uVar))
                                      (m168_uSub (m168_uConst 4) (m168_uMul (m168_uConst 1) m168_uVar)))
                           (m168_uMul (m168_uMul (m168_uConst 1) (m168_uConst 1)) m168_uVar)
      let R_u := m168_uMul (m168_uSub m168_uVar (m168_uConst 2)) (m168_uSub m168_uVar (m168_uConst 2))
      have hL : m168_reNum Zmin u = m168_uEval L_u u := by
        dsimp only [m168_reNum, Zmin, m168_Zmin, L_u]
        repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
      have hR : sq (u - m168_natF 2) = m168_uEval R_u u := by
        unfold sq; dsimp only [R_u]
        repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
      rw [hL, hR]; exact m168_uEval_eqB u rfl
    exact ⟨hid, hid ▸ sq_nonneg (u - m168_natF 2)⟩

  -- 2b) Strict positivity `0 < m168_reZ Zmin (sq w)` at every rational frequency `w`:
  · intro num den hden
    let w : F := m168_sEval num / m168_natF den
    have hNe2 : sq w ≠ m168_natF 2 := m168_sEval_rational_no_sq hNat2 num den hden
    refine ⟨hNe2, ?_⟩
    unfold m168_reZ
    have hNumSq : m168_reNum Zmin (sq w) = sq (sq w - m168_natF 2) := by
      let L_u := m168_uAdd (m168_uMul (m168_uSub (m168_uConst 1) (m168_uMul (m168_uConst 1) m168_uVar))
                                      (m168_uSub (m168_uConst 4) (m168_uMul (m168_uConst 1) m168_uVar)))
                           (m168_uMul (m168_uMul (m168_uConst 1) (m168_uConst 1)) m168_uVar)
      let R_u := m168_uMul (m168_uSub m168_uVar (m168_uConst 2)) (m168_uSub m168_uVar (m168_uConst 2))
      have hL : m168_reNum Zmin (sq w) = m168_uEval L_u (sq w) := by
        dsimp only [m168_reNum, Zmin, m168_Zmin, L_u]
        repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
      have hR : sq (sq w - m168_natF 2) = m168_uEval R_u (sq w) := by
        unfold sq; dsimp only [R_u]
        repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
      rw [hL, hR]; exact m168_uEval_eqB (sq w) rfl
    have hSubNe : sq w - m168_natF 2 ≠ 0 := fun h0 => by
      have ha := congrArg (fun z => z + m168_natF 2) h0
      dsimp only at ha; rw [sub_add_cancel, zero_add] at ha
      exact hNe2 ha
    have hNumPos : (0 : F) < m168_reNum Zmin (sq w) := by
      rw [hNumSq]; exact sq_pos_of_ne_zero hSubNe
    have hDenPos : (0 : F) < m168_reDenZ Zmin (sq w) := by
      unfold m168_reDenZ
      dsimp only [Zmin, m168_Zmin]
      cases OrderedField.lt_trichotomy w 0 with
      | inl hlt =>
          have hwNe : w ≠ 0 := fun hz => OrderedField.lt_irrefl 0 (hz ▸ hlt)
          exact add_pos_of_nonneg_of_pos (sq_nonneg _)
            (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt (m168_natF_succ_pos 0))) (sq_pos_of_ne_zero hwNe))
      | inr hrest =>
          cases hrest with
          | inl hz =>
              rw [hz]
              have h0sq : sq (0 : F) = 0 := mul_zero 0
              rw [h0sq, mul_zero, sub_zero, mul_zero, add_zero]
              exact sq_pos_of_ne_zero (ne_of_gt (m168_natF_succ_pos 3))
          | inr hgt =>
              exact add_pos_of_nonneg_of_pos (sq_nonneg _)
                (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt (m168_natF_succ_pos 0))) (sq_pos_of_ne_zero (ne_of_gt hgt)))
    exact div_pos hNumPos hDenPos

  -- 3) Exact 8-element rational Bott-Duffin KCL realization at `mu* = 1`:
  · have hPos1 : (0 : F) < m168_natF 1 := m168_natF_succ_pos 0
    have hPos2 : (0 : F) < m168_natF 2 := m168_natF_succ_pos 1
    have hPos3 : (0 : F) < m168_natF 3 := m168_natF_succ_pos 2
    have hPos4 : (0 : F) < m168_natF 4 := m168_natF_succ_pos 3
    have hPos6 : (0 : F) < m168_natF 6 := m168_natF_succ_pos 5
    refine ⟨div_pos hPos1 hPos2, hPos1, div_pos hPos2 hPos3, div_pos hPos3 hPos4,
            hPos2, div_pos hPos1 hPos4, div_pos hPos1 hPos6, hPos3, ?_⟩
    intro s V1 VM VA2 VB2 Iin iLA0 iRA1 iCA2 iLA2 iCB0 iRB1 iLB2 hs
          hLA0 hRA1 hCA2 hLA2 hkclA1 hkclA2 hCB0 hRB1 hLB2 hCB2 hkclB
    let VA := V1 - VM
    let VA2s := VA2 - VM
    have hVA_split : V1 - VA2 = VA - VA2s := by
      dsimp only [VA, VA2s]
      rw [sub_eq_add_neg (V1 - VM) (VA2 - VM), neg_sub, sub_eq_add_neg V1 VM, sub_eq_add_neg VM VA2,
          add_assoc V1 (-VM) (VM + -VA2), ← add_assoc (-VM) VM (-VA2), neg_add_cancel, zero_add,
          ← sub_eq_add_neg V1 VA2]
    have hLA0_c : m168_natF 2 * VA = s * iLA0 := by
      dsimp only [VA]
      calc m168_natF 2 * (V1 - VM)
        _ = m168_natF 2 * (((m168_natF 1 / m168_natF 2) * s) * iLA0) := by rw [hLA0]
        _ = ((m168_natF 2 * (m168_natF 1 / m168_natF 2)) * s) * iLA0 := by
            rw [← mul_assoc (m168_natF 2) _ iLA0, ← mul_assoc (m168_natF 2) _ s]
        _ = s * iLA0 := by
            rw [mul_comm (m168_natF 2) _, div_mul_cancel _ (ne_of_gt hPos2), h1eq, one_mul]
    have hRA1_c : VA - VA2s = iRA1 := by
      rw [← hVA_split, hRA1, h1eq, one_mul]
    have hCA2_c : m168_natF 3 * iCA2 = (m168_natF 2 * s) * VA2s := by
      dsimp only [VA2s]
      rw [hCA2, ← mul_assoc (m168_natF 3) _ (VA2 - VM), ← mul_assoc (m168_natF 3) _ s,
          mul_comm (m168_natF 3) _, div_mul_cancel _ (ne_of_gt hPos3)]
    have hLA2_c : m168_natF 4 * VA2s = (m168_natF 3 * s) * iLA2 := by
      dsimp only [VA2s]
      rw [hLA2, ← mul_assoc (m168_natF 4) _ iLA2, ← mul_assoc (m168_natF 4) _ s,
          mul_comm (m168_natF 4) _, div_mul_cancel _ (ne_of_gt hPos4)]
    have hRB1_c : m168_natF 4 * VM = iRB1 := by
      calc m168_natF 4 * VM
        _ = m168_natF 4 * ((m168_natF 1 / m168_natF 4) * iRB1) := by rw [hRB1]
        _ = (m168_natF 4 * (m168_natF 1 / m168_natF 4)) * iRB1 := (mul_assoc _ _ _).symm
        _ = iRB1 := by rw [mul_comm (m168_natF 4) _, div_mul_cancel _ (ne_of_gt hPos4), h1eq, one_mul]
    have hLB2_c : m168_natF 6 * (VM - VB2) = s * iLB2 := by
      rw [hLB2, ← mul_assoc (m168_natF 6) _ iLB2, ← mul_assoc (m168_natF 6) _ s,
          mul_comm (m168_natF 6) _, div_mul_cancel _ (ne_of_gt hPos6), h1eq, one_mul]

    have hSubA : (m168_natF 3 * s) * iRA1 = (m168_natF 2 * sq s + m168_natF 4) * VA2s := by
      rw [hkclA2, mul_add]
      have p1 : (m168_natF 3 * s) * iCA2 = (m168_natF 2 * sq s) * VA2s := by
        calc (m168_natF 3 * s) * iCA2
          _ = s * (m168_natF 3 * iCA2) := by rw [mul_comm (m168_natF 3) s, mul_assoc]
          _ = s * ((m168_natF 2 * s) * VA2s) := by rw [hCA2_c]
          _ = (m168_natF 2 * sq s) * VA2s := by
              unfold sq
              rw [← mul_assoc s (m168_natF 2 * s) VA2s, ← mul_assoc s (m168_natF 2) s,
                  mul_comm s (m168_natF 2), mul_assoc (m168_natF 2) s s]
      rw [p1, ← hLA2_c, add_mul]
    have hVA2s_eq : VA2s = VA - iRA1 := by
      calc VA2s
        _ = VA - (VA - VA2s) := by
            rw [sub_eq_add_neg VA (VA - VA2s), neg_sub, sub_eq_add_neg VA2s VA,
                add_comm VA2s (-VA), ← add_assoc VA (-VA) VA2s, add_neg_cancel, zero_add]
        _ = VA - iRA1 := by rw [hRA1_c]
    have hiRA1_rel : ((m168_natF 2 * sq s + m168_natF 3 * s) + m168_natF 4) * iRA1 =
                     (m168_natF 2 * sq s + m168_natF 4) * VA := by
      rw [hVA2s_eq, mul_sub] at hSubA
      have ha := congrArg (fun z => z + (m168_natF 2 * sq s + m168_natF 4) * iRA1) hSubA
      dsimp only at ha
      rw [sub_add_cancel, ← add_mul,
          add_comm (m168_natF 3 * s) (m168_natF 2 * sq s + m168_natF 4),
          add_assoc (m168_natF 2 * sq s) (m168_natF 4) (m168_natF 3 * s),
          add_comm (m168_natF 4) (m168_natF 3 * s), ← add_assoc] at ha
      exact ha
    let D3 := m168_uEval [⟨8, 0⟩, ⟨10, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩] s
    have hStageA : D3 * VA = m168_uEval [⟨0, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩] s * Iin := by
      have h1 : (((m168_natF 2 * sq s + m168_natF 3 * s) + m168_natF 4) * s) * Iin =
                (((m168_natF 2 * sq s + m168_natF 3 * s) + m168_natF 4) * m168_natF 2 +
                 s * (m168_natF 2 * sq s + m168_natF 4)) * VA := by
        rw [hkclA1, mul_add,
            mul_assoc ((m168_natF 2 * sq s + m168_natF 3 * s) + m168_natF 4) s iLA0,
            ← hLA0_c, ← mul_assoc ((m168_natF 2 * sq s + m168_natF 3 * s) + m168_natF 4) (m168_natF 2) VA,
            mul_comm ((m168_natF 2 * sq s + m168_natF 3 * s) + m168_natF 4) s,
            mul_assoc s ((m168_natF 2 * sq s + m168_natF 3 * s) + m168_natF 4) iRA1,
            hiRA1_rel, ← mul_assoc s (m168_natF 2 * sq s + m168_natF 4) VA, ← add_mul]
      have hL_p : (((m168_natF 2 * sq s + m168_natF 3 * s) + m168_natF 4) * m168_natF 2 +
                   s * (m168_natF 2 * sq s + m168_natF 4)) = D3 := by
        let q_u := m168_uAdd (m168_uAdd (m168_uMul (m168_uConst 2) (m168_uMul m168_uVar m168_uVar))
                                        (m168_uMul (m168_uConst 3) m168_uVar))
                             (m168_uConst 4)
        let p_u := m168_uAdd (m168_uMul q_u (m168_uConst 2))
                             (m168_uMul m168_uVar (m168_uAdd (m168_uMul (m168_uConst 2) (m168_uMul m168_uVar m168_uVar))
                                                             (m168_uConst 4)))
        have hp : (((m168_natF 2 * sq s + m168_natF 3 * s) + m168_natF 4) * m168_natF 2 +
                   s * (m168_natF 2 * sq s + m168_natF 4)) = m168_uEval p_u s := by
          unfold sq; dsimp only [p_u, q_u]
          repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
        rw [hp]; exact m168_uEval_eqB s rfl
      have hR_p : (((m168_natF 2 * sq s + m168_natF 3 * s) + m168_natF 4) * s) =
                  m168_uEval [⟨0, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩] s := by
        let q_u := m168_uMul (m168_uAdd (m168_uAdd (m168_uMul (m168_uConst 2) (m168_uMul m168_uVar m168_uVar))
                                                   (m168_uMul (m168_uConst 3) m168_uVar))
                                        (m168_uConst 4)) m168_uVar
        have hq : (((m168_natF 2 * sq s + m168_natF 3 * s) + m168_natF 4) * s) = m168_uEval q_u s := by
          unfold sq; dsimp only [q_u]
          repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
        rw [hq]; exact m168_uEval_eqB s rfl
      rw [hL_p, hR_p] at h1
      exact h1.symm

    have hiLB2_rel : (sq s + m168_natF 2) * iLB2 = (m168_natF 6 * s) * VM := by
      have hm := congrArg (fun z => (m168_natF 3 * s) * z) hLB2_c
      dsimp only at hm
      rw [mul_sub (m168_natF 6) VM VB2, mul_sub (m168_natF 3 * s),
          ← mul_assoc (m168_natF 3 * s) (m168_natF 6) VM,
          mul_comm (m168_natF 3 * s) (m168_natF 6),
          ← mul_assoc (m168_natF 6) (m168_natF 3) s, ← m168_natF_mul 6 3,
          ← mul_assoc (m168_natF 3 * s) (m168_natF 6) VB2,
          mul_comm (m168_natF 3 * s) (m168_natF 6),
          mul_assoc (m168_natF 6) (m168_natF 3 * s) VB2, ← hCB2,
          ← mul_assoc (m168_natF 3 * s) s iLB2,
          mul_assoc (m168_natF 3) s s] at hm
      change (m168_natF 18 * s) * VM - m168_natF 6 * iLB2 = (m168_natF 3 * sq s) * iLB2 at hm
      have ha := congrArg (fun z => z + m168_natF 6 * iLB2) hm
      dsimp only at ha
      rw [sub_add_cancel, ← add_mul] at ha
      have hFact3 : m168_natF 3 * ((sq s + m168_natF 2) * iLB2) = m168_natF 3 * ((m168_natF 6 * s) * VM) := by
        rw [← mul_assoc (m168_natF 3) (sq s + m168_natF 2) iLB2,
            mul_add (m168_natF 3) (sq s) (m168_natF 2), ← m168_natF_mul 3 2, ← ha,
            ← mul_assoc (m168_natF 3) (m168_natF 6 * s) VM,
            ← mul_assoc (m168_natF 3) (m168_natF 6) s, ← m168_natF_mul 3 6]
      apply eq_of_mul_right_cancel (ne_of_gt hPos3)
      rw [mul_comm _ (m168_natF 3), hFact3, mul_comm (m168_natF 3)]
    have hStageB : D3 * VM = m168_uEval [⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] s * Iin := by
      have h1 : (sq s + m168_natF 2) * Iin =
                ((sq s + m168_natF 2) * (m168_natF 2 * s + m168_natF 4) + m168_natF 6 * s) * VM := by
        rw [hkclB, mul_add, mul_add, hCB0, ← hRB1_c,
            ← mul_assoc (sq s + m168_natF 2) (m168_natF 2 * s) VM,
            ← mul_assoc (sq s + m168_natF 2) (m168_natF 4) VM,
            ← add_mul, ← mul_add (sq s + m168_natF 2) (m168_natF 2 * s) (m168_natF 4),
            hiLB2_rel, ← add_mul]
      have hL_p : ((sq s + m168_natF 2) * (m168_natF 2 * s + m168_natF 4) + m168_natF 6 * s) = D3 := by
        let p_u := m168_uAdd (m168_uMul (m168_uAdd (m168_uMul m168_uVar m168_uVar) (m168_uConst 2))
                                        (m168_uAdd (m168_uMul (m168_uConst 2) m168_uVar) (m168_uConst 4)))
                             (m168_uMul (m168_uConst 6) m168_uVar)
        have hp : ((sq s + m168_natF 2) * (m168_natF 2 * s + m168_natF 4) + m168_natF 6 * s) =
                  m168_uEval p_u s := by
          unfold sq; dsimp only [p_u]
          repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
        rw [hp]; exact m168_uEval_eqB s rfl
      have hR_p : sq s + m168_natF 2 = m168_uEval [⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] s := by
        let q_u := m168_uAdd (m168_uMul m168_uVar m168_uVar) (m168_uConst 2)
        have hq : sq s + m168_natF 2 = m168_uEval q_u s := by
          unfold sq; dsimp only [q_u]
          rw [m168_uEval_add, m168_uEval_mul, m168_uEval_var, m168_uEval_const]
        rw [hq]; exact m168_uEval_eqB s rfl
      rw [hL_p, hR_p] at h1
      exact h1.symm

    have hV1_sum : V1 = VA + VM := by dsimp only [VA]; exact (sub_add_cancel V1 VM).symm
    have hSum3 : D3 * V1 =
                 m168_uEval (m168_uAdd [⟨0, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩] [⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]) s * Iin := by
      rw [hV1_sum, mul_add, hStageA, hStageB, ← add_mul, ← m168_uEval_add]
    have hD3_fact : D3 = (m168_natF 2 * (s + m168_natF 1)) * m168_biquadDen Zmin s := by
      let f1_u := m168_uMul (m168_uConst 2) (m168_uAdd m168_uVar (m168_uConst 1))
      let f2_u := m168_uAdd (m168_uAdd (m168_uMul (m168_uConst 1) (m168_uMul m168_uVar m168_uVar))
                                       (m168_uMul (m168_uConst 1) m168_uVar))
                            (m168_uConst 4)
      have hR : (m168_natF 2 * (s + m168_natF 1)) * m168_biquadDen Zmin s =
                m168_uEval (m168_uMul f1_u f2_u) s := by
        dsimp only [m168_biquadDen, Zmin, m168_Zmin, f1_u, f2_u]; unfold sq
        repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
      rw [hR]; exact m168_uEval_eqB s rfl
    have hN3_fact : m168_uEval (m168_uAdd [⟨0, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩] [⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]) s =
                    (m168_natF 2 * (s + m168_natF 1)) * m168_biquadNum Zmin s := by
      let f1_u := m168_uMul (m168_uConst 2) (m168_uAdd m168_uVar (m168_uConst 1))
      let f2_u := m168_uAdd (m168_uAdd (m168_uMul (m168_uConst 1) (m168_uMul m168_uVar m168_uVar))
                                       (m168_uMul (m168_uConst 1) m168_uVar))
                            (m168_uConst 1)
      have hR : (m168_natF 2 * (s + m168_natF 1)) * m168_biquadNum Zmin s =
                m168_uEval (m168_uMul f1_u f2_u) s := by
        dsimp only [m168_biquadNum, Zmin, m168_Zmin, f1_u, f2_u]; unfold sq
        repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
      rw [hR]; exact m168_uEval_eqB s rfl
    rw [hD3_fact, hN3_fact] at hSum3
    have hCancelPos : (0 : F) < m168_natF 2 * (s + m168_natF 1) :=
      OrderedField.mul_pos hPos2 (add_pos hs hPos1)
    have hMain : m168_biquadDen Zmin s * V1 = m168_biquadNum Zmin s * Iin := by
      apply eq_of_mul_right_cancel (ne_of_gt hCancelPos)
      rw [mul_comm (m168_biquadDen Zmin s * V1) _, ← mul_assoc, hSum3,
          mul_assoc, mul_comm (m168_natF 2 * (s + m168_natF 1))]
    refine ⟨hMain, fun hI => ?_⟩
    have hDenZPos : (0 : F) < m168_biquadDen Zmin s := by
      dsimp only [m168_biquadDen, Zmin, m168_Zmin]
      exact add_pos (add_pos (OrderedField.mul_pos hPos1 (sq_pos_of_ne_zero (ne_of_gt hs)))
                             (OrderedField.mul_pos hPos1 hs)) hPos4
    unfold m168_biquadEval
    exact m168_div_eq_of_den_mul hDenZPos hI hMain

-- ============================================================================
-- THEOREM 11: UNIVERSAL RICHARDS CANCELLATION, SKEW-SYMMETRIC CROSSOVER &
--             SQRT-FREE RATIONAL REGULARIZATION OVER ANY ORDERED FIELD
-- ============================================================================
/-- **Theorem 11 (`m168_richards_crossover_skew_symmetric_regularization`)**:
    1. Universal `(mu - s)` Richards cancellation & Bott-Duffin series KCL identity: for every
       biquadratic `Z : m168_Biquad F` and `mu, s : F`, `F_mu := m168_richardsBiquad Z mu` satisfies
       `(mu - s) * num(F_mu, s) = mu * (p(s) * q(mu)) - s * (q(s) * p(mu))`,
       `(mu - s) * den(F_mu, s) = mu * (q(s) * p(mu)) - s * (p(s) * q(mu))`, and
       `((s * p(mu)) * den(F_mu, s) + (mu * p(mu)) * num(F_mu, s)) * q(s) =
         p(s) * (q(mu) * (mu * den(F_mu, s) + s * num(F_mu, s)))`;
    2. Equal-endpoint skew-symmetric Richards crossover identity: for any normalized equal-endpoint
       biquadratic `Z = ⟨rho, c1, rho * d0, 1, d1, d0⟩`, letting `R_Z := d0 * d1 * (c1 - rho * d1)`
       and `R_Y := -(rho * d0 * c1 * (c1 - rho * d1))`:
       - `R_Z * R_Y = -(rho * sq d0 * (c1 * d1) * sq (c1 - rho * d1))` (strictly `< 0` whenever
         `rho, c1, d1, d0 > 0` and `c1 ≠ rho * d1`);
       - `F_mu.a2 * F_mu.b0 - F_mu.a0 * F_mu.b2 = d0 * mu * (c1 - rho * d1) * (p(mu) + rho * q(mu))`;
       - `B_F * F_mu.b0 - F_mu.a0 * Ez_F = d0 * (c1 - rho * d1) * q(mu) *
           (d1 * sq (mu * (rho * mu + c1)) - rho * d0 * (2 * (mu * (mu * (rho * mu + c1))) + d0 * ((rho * mu + c1) + rho * mu)))`;
       - `B_F * F_mu.a0 - F_mu.b0 * Ey_F = d0 * (rho * d1 - c1) * p(mu) *
           (c1 * sq (mu * (mu + d1)) - rho * d0 * (2 * (mu * (mu * (mu + d1))) + d0 * ((mu + d1) + mu)))`;
    3. Universal `sqrt`-free rational Richards regularization: for ANY `rho, c1, d1, d0 ∈ F_{>0}`
       over ANY `OrderedField F`, `0 < m168_richardsRegBound rho c1 d1 d0` and for EVERY
       `mu ≥ m168_richardsRegBound rho c1 d1 d0`, `m168_IsRegularBiquad (m168_richardsBiquad Z mu)` holds! -/
theorem m168_richards_crossover_skew_symmetric_regularization {F : Type u} [OrderedField F] :
    (∀ (Z : m168_Biquad F) (mu s : F),
      let Fm := m168_richardsBiquad Z mu
      let ps := m168_biquadNum Z s
      let qs := m168_biquadDen Z s
      let pm := m168_biquadNum Z mu
      let qm := m168_biquadDen Z mu
      let Fn := m168_biquadNum Fm s
      let Fd := m168_biquadDen Fm s
      (mu - s) * Fn = mu * (ps * qm) - s * (qs * pm) ∧
      (mu - s) * Fd = mu * (qs * pm) - s * (ps * qm) ∧
      ((s * pm) * Fd + (mu * pm) * Fn) * qs = ps * (qm * (mu * Fd + s * Fn))) ∧
    (∀ (rho c1 d1 d0 mu : F),
      let Z : m168_Biquad F := ⟨rho, c1, rho * d0, 1, d1, d0⟩
      let Fm := m168_richardsBiquad Z mu
      let pm := m168_biquadNum Z mu
      let qm := m168_biquadDen Z mu
      let BF := Fm.a1 * Fm.b1 - (Fm.a2 * Fm.b0 + Fm.a0 * Fm.b2)
      let EzF := sq Fm.b1 - 2 * (Fm.b0 * Fm.b2)
      let EyF := sq Fm.a1 - 2 * (Fm.a0 * Fm.a2)
      let RZ := (d0 * d1) * (c1 - rho * d1)
      let RY := -((rho * d0 * c1) * (c1 - rho * d1))
      let X := rho * mu + c1
      let Y := mu + d1
      RZ * RY = -((rho * sq d0 * (c1 * d1)) * sq (c1 - rho * d1)) ∧
      ((0 : F) < rho → (0 : F) < c1 → (0 : F) < d1 → (0 : F) < d0 → c1 ≠ rho * d1 → RZ * RY < 0) ∧
      Fm.a2 * Fm.b0 - Fm.a0 * Fm.b2 = (d0 * mu * (c1 - rho * d1)) * (pm + rho * qm) ∧
      BF * Fm.b0 - Fm.a0 * EzF =
        (d0 * (c1 - rho * d1) * qm) *
          (d1 * sq (mu * X) - (rho * d0) * (m168_natF 2 * (mu * (mu * X)) + d0 * (X + rho * mu))) ∧
      BF * Fm.a0 - Fm.b0 * EyF =
        (d0 * (rho * d1 - c1) * pm) *
          (c1 * sq (mu * Y) - (rho * d0) * (m168_natF 2 * (mu * (mu * Y)) + d0 * (Y + mu)))) ∧
    (∀ (rho c1 d1 d0 : F),
      (0 : F) < rho → (0 : F) < c1 → (0 : F) < d1 → (0 : F) < d0 →
      let Z : m168_Biquad F := ⟨rho, c1, rho * d0, 1, d1, d0⟩
      let muReg := m168_richardsRegBound rho c1 d1 d0
      (0 : F) < muReg ∧
      ∀ (mu : F), muReg ≤ mu → m168_IsRegularBiquad (m168_richardsBiquad Z mu)) := by
  have h2eq : (m168_natF 2 : F) = 2 := by show ((0 : F) + 1) + 1 = 2; rw [zero_add]; rfl

  -- Helper A: `(mu - s) * ((A2 * sq s + A1 * s) + A0)` cubic grouping in `s`
  have hLinQuad : ∀ (mu s A2 A1 A0 : F),
      (mu - s) * ((A2 * sq s + A1 * s) + A0) =
      (-(A2 * (s * sq s)) + (mu * A2 - A1) * sq s) + ((mu * A1 - A0) * s + mu * A0) := by
    intro mu s A2 A1 A0
    have p1 : mu * ((A2 * sq s + A1 * s) + A0) =
              ((mu * A2) * sq s + (mu * A1) * s) + mu * A0 := by
      rw [mul_add, mul_add, ← mul_assoc mu A2 (sq s), ← mul_assoc mu A1 s]
    have p2 : s * ((A2 * sq s + A1 * s) + A0) =
              (A2 * (s * sq s) + A1 * sq s) + A0 * s := by
      unfold sq
      rw [mul_add, mul_add, ← mul_assoc s A2 (s * s), mul_comm s A2, mul_assoc A2 s (s * s),
          ← mul_assoc s A1 s, mul_comm s A1, mul_assoc A1 s s, mul_comm s A0]
    rw [sub_mul, p1, p2, sub_eq_add_neg (_ + _) _, neg_add, neg_add,
        add_assoc ((mu * A2) * sq s) ((mu * A1) * s) (mu * A0),
        add_assoc (-(A2 * (s * sq s))) (-(A1 * sq s)) (-(A0 * s)),
        add_comm (((mu * A2) * sq s) + _) _,
        add_add_add_comm (-(A2 * (s * sq s))) (-(A1 * sq s) + -(A0 * s))
                         ((mu * A2) * sq s) (((mu * A1) * s) + mu * A0),
        add_comm (-(A2 * (s * sq s))) ((mu * A2) * sq s),
        add_assoc (-(A1 * sq s)) (-(A0 * s)) (((mu * A1) * s) + mu * A0),
        ← add_assoc (-(A0 * s)) ((mu * A1) * s) (mu * A0),
        add_comm (-(A0 * s)) ((mu * A1) * s),
        ← sub_eq_add_neg ((mu * A1) * s) (A0 * s), ← sub_mul,
        ← add_assoc ((mu * A2) * sq s + -(A2 * (s * sq s))) (-(A1 * sq s)) _,
        add_assoc ((mu * A2) * sq s) (-(A2 * (s * sq s))) (-(A1 * sq s)),
        add_comm (-(A2 * (s * sq s))) (-(A1 * sq s)),
        ← add_assoc ((mu * A2) * sq s) (-(A1 * sq s)) (-(A2 * (s * sq s))),
        ← sub_eq_add_neg ((mu * A2) * sq s) (A1 * sq s), ← sub_mul,
        add_comm ((mu * A2 - A1) * sq s) (-(A2 * (s * sq s)))]

  -- Helper B: `mu * (((a2*sq s + a1*s) + a0)*qm) - s * (((b2*sq s + b1*s) + b0)*pm)` cubic grouping in `s`
  have hRawCubic : ∀ (mu s a2 a1 a0 b2 b1 b0 pm qm : F),
      mu * (((a2 * sq s + a1 * s) + a0) * qm) - s * (((b2 * sq s + b1 * s) + b0) * pm) =
      (-((b2 * pm) * (s * sq s)) + (mu * (a2 * qm) - b1 * pm) * sq s) +
      ((mu * (a1 * qm) - b0 * pm) * s + mu * (a0 * qm)) := by
    intro mu s a2 a1 a0 b2 b1 b0 pm qm
    have p1 : mu * (((a2 * sq s + a1 * s) + a0) * qm) =
              ((mu * (a2 * qm)) * sq s + (mu * (a1 * qm)) * s) + mu * (a0 * qm) := by
      rw [add_mul, add_mul, mul_comm (a2 * sq s) qm, ← mul_assoc qm a2 (sq s), mul_comm qm a2,
          mul_comm (a1 * s) qm, ← mul_assoc qm a1 s, mul_comm qm a1,
          mul_add, mul_add, ← mul_assoc mu (a2 * qm) (sq s), ← mul_assoc mu (a1 * qm) s]
    have p2 : s * (((b2 * sq s + b1 * s) + b0) * pm) =
              ((b2 * pm) * (s * sq s) + (b1 * pm) * sq s) + (b0 * pm) * s := by
      unfold sq
      rw [add_mul, add_mul,
          mul_comm (b2 * (s * s)) pm, ← mul_assoc pm b2 (s * s), mul_comm pm b2,
          mul_comm (b1 * s) pm, ← mul_assoc pm b1 s, mul_comm pm b1,
          mul_add, mul_add,
          ← mul_assoc s (b2 * pm) (s * s), mul_comm s (b2 * pm), mul_assoc (b2 * pm) s (s * s),
          ← mul_assoc s (b1 * pm) s, mul_comm s (b1 * pm), mul_assoc (b1 * pm) s s,
          mul_comm s (b0 * pm)]
    rw [p1, p2, sub_eq_add_neg (_ + _) _, neg_add, neg_add,
        add_assoc ((mu * (a2 * qm)) * sq s) ((mu * (a1 * qm)) * s) (mu * (a0 * qm)),
        add_assoc (-((b2 * pm) * (s * sq s))) (-((b1 * pm) * sq s)) (-((b0 * pm) * s)),
        add_comm (((mu * (a2 * qm)) * sq s) + _) _,
        add_add_add_comm (-((b2 * pm) * (s * sq s))) (-((b1 * pm) * sq s) + -((b0 * pm) * s))
                         ((mu * (a2 * qm)) * sq s) (((mu * (a1 * qm)) * s) + mu * (a0 * qm)),
        add_comm (-((b2 * pm) * (s * sq s))) ((mu * (a2 * qm)) * sq s),
        add_assoc (-((b1 * pm) * sq s)) (-((b0 * pm) * s)) (((mu * (a1 * qm)) * s) + mu * (a0 * qm)),
        ← add_assoc (-((b0 * pm) * s)) ((mu * (a1 * qm)) * s) (mu * (a0 * qm)),
        add_comm (-((b0 * pm) * s)) ((mu * (a1 * qm)) * s),
        ← sub_eq_add_neg ((mu * (a1 * qm)) * s) ((b0 * pm) * s), ← sub_mul,
        ← add_assoc ((mu * (a2 * qm)) * sq s + -((b2 * pm) * (s * sq s))) (-((b1 * pm) * sq s)) _,
        add_assoc ((mu * (a2 * qm)) * sq s) (-((b2 * pm) * (s * sq s))) (-((b1 * pm) * sq s)),
        add_comm (-((b2 * pm) * (s * sq s))) (-((b1 * pm) * sq s)),
        ← add_assoc ((mu * (a2 * qm)) * sq s) (-((b1 * pm) * sq s)) (-((b2 * pm) * (s * sq s))),
        ← sub_eq_add_neg ((mu * (a2 * qm)) * sq s) ((b1 * pm) * sq s), ← sub_mul,
        add_comm ((mu * (a2 * qm) - b1 * pm) * sq s) (-((b2 * pm) * (s * sq s)))]

  -- Universal `(mu - s) * Fn` cancellation lemma for arbitrary `W : m168_Biquad F`:
  have hNumCancel : ∀ (W : m168_Biquad F) (mu s : F),
      (mu - s) * m168_biquadNum (m168_richardsBiquad W mu) s =
      mu * (m168_biquadNum W s * m168_biquadDen W mu) -
      s * (m168_biquadDen W s * m168_biquadNum W mu) := by
    intro W mu s
    let pm := m168_biquadNum W mu
    let qm := m168_biquadDen W mu
    let Fm := m168_richardsBiquad W mu
    rw [show m168_biquadNum Fm s = (Fm.a2 * sq s + Fm.a1 * s) + Fm.a0 from rfl,
        hLinQuad mu s Fm.a2 Fm.a1 Fm.a0,
        show m168_biquadNum W s = (W.a2 * sq s + W.a1 * s) + W.a0 from rfl,
        show m168_biquadDen W s = (W.b2 * sq s + W.b1 * s) + W.b0 from rfl,
        hRawCubic mu s W.a2 W.a1 W.a0 W.b2 W.b1 W.b0 pm qm]
    have hc2 : mu * Fm.a2 - Fm.a1 = mu * (W.a2 * qm) - W.b1 * pm := by
      dsimp only [Fm, m168_richardsBiquad, pm, qm, m168_biquadNum, m168_biquadDen]
      have hL : mu * (W.b2 * ((W.a2 * sq mu + W.a1 * mu) + W.a0)) -
                (((W.a1 * W.b2) * sq mu + ((W.a0 * W.b2 + W.a1 * W.b1) - W.a2 * W.b0) * mu) + W.a0 * W.b1) =
                ((W.a2 * W.b2) * (mu * sq mu) + (W.a2 * W.b0 - W.a1 * W.b1) * mu) - W.a0 * W.b1 := by
        rw [mul_add W.b2, mul_add W.b2, mul_add mu, mul_add mu]
        have t1 : mu * (W.b2 * (W.a2 * sq mu)) = (W.a2 * W.b2) * (mu * sq mu) := by
          rw [← mul_assoc W.b2 W.a2 (sq mu), mul_comm W.b2 W.a2,
              ← mul_assoc mu (W.a2 * W.b2) (sq mu), mul_comm mu (W.a2 * W.b2), mul_assoc (W.a2 * W.b2) mu (sq mu)]
        have t2 : mu * (W.b2 * (W.a1 * mu)) = (W.a1 * W.b2) * sq mu := by
          unfold sq
          rw [← mul_assoc W.b2 W.a1 mu, mul_comm W.b2 W.a1,
              ← mul_assoc mu (W.a1 * W.b2) mu, mul_comm mu (W.a1 * W.b2), mul_assoc (W.a1 * W.b2) mu mu]
        have t3 : mu * (W.b2 * W.a0) = (W.a0 * W.b2) * mu := by
          rw [mul_comm W.b2 W.a0, mul_comm mu (W.a0 * W.b2)]
        rw [t1, t2, t3, sub_mul ((W.a0 * W.b2 + W.a1 * W.b1)) (W.a2 * W.b0) mu,
            add_mul (W.a0 * W.b2) (W.a1 * W.b1) mu,
            sub_mul (W.a2 * W.b0) (W.a1 * W.b1) mu]
        let A := (W.a2 * W.b2) * (mu * sq mu)
        let B := (W.a1 * W.b2) * sq mu
        let C := (W.a0 * W.b2) * mu
        let D := (W.a1 * W.b1) * mu
        let E := (W.a2 * W.b0) * mu
        change ((A + B) + C) - ((B + ((C + D) - E)) + W.a0 * W.b1) =
               (A + (E - D)) - W.a0 * W.b1
        rw [sub_eq_add_neg (((A + B) + C)) _, neg_add, ← add_assoc (((A + B) + C)) _ _,
            ← sub_eq_add_neg _ (W.a0 * W.b1)]
        apply congrArg (fun z => z - W.a0 * W.b1)
        rw [neg_add, sub_eq_add_neg (C + D) E, neg_add, neg_add C D, neg_neg,
            add_assoc (A + B) C (-B + ((-C + -D) + E)),
            add_comm C (-B + ((-C + -D) + E)),
            add_assoc (-B) ((-C + -D) + E) C,
            add_assoc ((-C + -D)) E C, add_comm E C,
            add_comm (-C) (-D),
            add_assoc (-D) (-C) (C + E), ← add_assoc (-C) C E, neg_add_cancel, zero_add,
            ← add_assoc (A + B) (-B) (-D + E),
            add_assoc A B (-B), add_neg_cancel, add_zero,
            add_comm (-D) E, ← sub_eq_add_neg E D]
      have hR : mu * (W.a2 * ((W.b2 * sq mu + W.b1 * mu) + W.b0)) -
                W.b1 * ((W.a2 * sq mu + W.a1 * mu) + W.a0) =
                ((W.a2 * W.b2) * (mu * sq mu) + (W.a2 * W.b0 - W.a1 * W.b1) * mu) - W.a0 * W.b1 := by
        rw [mul_add W.a2, mul_add W.a2, mul_add mu, mul_add mu, mul_add W.b1, mul_add W.b1]
        have s1 : mu * (W.a2 * (W.b2 * sq mu)) = (W.a2 * W.b2) * (mu * sq mu) := by
          rw [← mul_assoc W.a2 W.b2 (sq mu), ← mul_assoc mu (W.a2 * W.b2) (sq mu),
              mul_comm mu (W.a2 * W.b2), mul_assoc (W.a2 * W.b2) mu (sq mu)]
        have s2 : mu * (W.a2 * (W.b1 * mu)) = (W.a2 * W.b1) * sq mu := by
          unfold sq
          rw [← mul_assoc W.a2 W.b1 mu, ← mul_assoc mu (W.a2 * W.b1) mu,
              mul_comm mu (W.a2 * W.b1), mul_assoc (W.a2 * W.b1) mu mu]
        have s3 : mu * (W.a2 * W.b0) = (W.a2 * W.b0) * mu := mul_comm mu (W.a2 * W.b0)
        have s4 : W.b1 * (W.a2 * sq mu) = (W.a2 * W.b1) * sq mu := by
          rw [← mul_assoc W.b1 W.a2 (sq mu), mul_comm W.b1 W.a2]
        have s5 : W.b1 * (W.a1 * mu) = (W.a1 * W.b1) * mu := by
          rw [← mul_assoc W.b1 W.a1 mu, mul_comm W.b1 W.a1]
        have s6 : W.b1 * W.a0 = W.a0 * W.b1 := mul_comm W.b1 W.a0
        rw [s1, s2, s3, s4, s5, s6]
        let A := (W.a2 * W.b2) * (mu * sq mu)
        let B := (W.a2 * W.b1) * sq mu
        let E := (W.a2 * W.b0) * mu
        let D := (W.a1 * W.b1) * mu
        rw [sub_mul]
        change ((A + B) + E) - ((B + D) + W.a0 * W.b1) = (A + (E - D)) - W.a0 * W.b1
        rw [sub_eq_add_neg ((A + B) + E) _, neg_add, ← add_assoc ((A + B) + E) _ _,
            ← sub_eq_add_neg _ (W.a0 * W.b1)]
        apply congrArg (fun z => z - W.a0 * W.b1)
        rw [neg_add, add_comm (A + B) E, ← add_assoc E A B,
            ← add_assoc ((E + A) + B) (-B) (-D),
            add_assoc (E + A) B (-B), add_neg_cancel, add_zero,
            add_comm E A, add_assoc A E (-D), ← sub_eq_add_neg E D]
      rw [hL, hR]
    have hc1 : mu * Fm.a1 - Fm.a0 = mu * (W.a1 * qm) - W.b0 * pm := by
      dsimp only [Fm, m168_richardsBiquad, pm, qm, m168_biquadNum, m168_biquadDen]
      have hL : mu * (((W.a1 * W.b2) * sq mu + ((W.a0 * W.b2 + W.a1 * W.b1) - W.a2 * W.b0) * mu) + W.a0 * W.b1) -
                W.a0 * ((W.b2 * sq mu + W.b1 * mu) + W.b0) =
                ((W.a1 * W.b2) * (mu * sq mu) + (W.a1 * W.b1 - W.a2 * W.b0) * sq mu) - W.a0 * W.b0 := by
        rw [mul_add mu, mul_add mu, mul_add W.a0, mul_add W.a0]
        have t1 : mu * ((W.a1 * W.b2) * sq mu) = (W.a1 * W.b2) * (mu * sq mu) := by
          rw [← mul_assoc mu (W.a1 * W.b2) (sq mu), mul_comm mu (W.a1 * W.b2), mul_assoc (W.a1 * W.b2) mu (sq mu)]
        have t2 : mu * (((W.a0 * W.b2 + W.a1 * W.b1) - W.a2 * W.b0) * mu) =
                  ((W.a0 * W.b2 + W.a1 * W.b1) - W.a2 * W.b0) * sq mu := by
          unfold sq
          rw [← mul_assoc mu _ mu, mul_comm mu ((W.a0 * W.b2 + W.a1 * W.b1) - W.a2 * W.b0), mul_assoc]
        have t3 : mu * (W.a0 * W.b1) = (W.a0 * W.b1) * mu := mul_comm mu (W.a0 * W.b1)
        have t4 : W.a0 * (W.b2 * sq mu) = (W.a0 * W.b2) * sq mu := (mul_assoc W.a0 W.b2 (sq mu)).symm
        have t5 : W.a0 * (W.b1 * mu) = (W.a0 * W.b1) * mu := (mul_assoc W.a0 W.b1 mu).symm
        rw [t1, t2, t3, t4, t5,
            sub_mul (W.a0 * W.b2 + W.a1 * W.b1) (W.a2 * W.b0) (sq mu),
            add_mul (W.a0 * W.b2) (W.a1 * W.b1) (sq mu),
            sub_mul (W.a1 * W.b1) (W.a2 * W.b0) (sq mu)]
        let A := (W.a1 * W.b2) * (mu * sq mu)
        let C := (W.a0 * W.b2) * sq mu
        let D := (W.a1 * W.b1) * sq mu
        let E := (W.a2 * W.b0) * sq mu
        let B := (W.a0 * W.b1) * mu
        change ((A + ((C + D) - E)) + B) - ((C + B) + W.a0 * W.b0) = (A + (D - E)) - W.a0 * W.b0
        rw [sub_eq_add_neg _ ((C + B) + W.a0 * W.b0), neg_add, ← add_assoc _ (-(C + B)) _,
            ← sub_eq_add_neg _ (W.a0 * W.b0)]
        apply congrArg (fun z => z - W.a0 * W.b0)
        rw [neg_add, add_comm (-C) (-B), ← add_assoc ((A + ((C + D) - E)) + B) (-B) (-C),
            add_assoc (A + ((C + D) - E)) B (-B), add_neg_cancel, add_zero,
            add_assoc A ((C + D) - E) (-C),
            sub_eq_add_neg (C + D) E, add_comm (C + D) (-E),
            add_assoc (-E) (C + D) (-C), add_comm C D,
            add_assoc D C (-C), add_neg_cancel, add_zero,
            add_comm (-E) D, ← sub_eq_add_neg D E]
      have hR : mu * (W.a1 * ((W.b2 * sq mu + W.b1 * mu) + W.b0)) -
                W.b0 * ((W.a2 * sq mu + W.a1 * mu) + W.a0) =
                ((W.a1 * W.b2) * (mu * sq mu) + (W.a1 * W.b1 - W.a2 * W.b0) * sq mu) - W.a0 * W.b0 := by
        rw [mul_add W.a1, mul_add W.a1, mul_add mu, mul_add mu, mul_add W.b0, mul_add W.b0]
        have s1 : mu * (W.a1 * (W.b2 * sq mu)) = (W.a1 * W.b2) * (mu * sq mu) := by
          rw [← mul_assoc W.a1 W.b2 (sq mu), ← mul_assoc mu (W.a1 * W.b2) (sq mu),
              mul_comm mu (W.a1 * W.b2), mul_assoc (W.a1 * W.b2) mu (sq mu)]
        have s2 : mu * (W.a1 * (W.b1 * mu)) = (W.a1 * W.b1) * sq mu := by
          unfold sq
          rw [← mul_assoc W.a1 W.b1 mu, ← mul_assoc mu (W.a1 * W.b1) mu,
              mul_comm mu (W.a1 * W.b1), mul_assoc (W.a1 * W.b1) mu mu]
        have s3 : mu * (W.a1 * W.b0) = (W.a1 * W.b0) * mu := mul_comm mu (W.a1 * W.b0)
        have s4 : W.b0 * (W.a2 * sq mu) = (W.a2 * W.b0) * sq mu := by
          rw [← mul_assoc W.b0 W.a2 (sq mu), mul_comm W.b0 W.a2]
        have s5 : W.b0 * (W.a1 * mu) = (W.a1 * W.b0) * mu := by
          rw [← mul_assoc W.b0 W.a1 mu, mul_comm W.b0 W.a1]
        have s6 : W.b0 * W.a0 = W.a0 * W.b0 := mul_comm W.b0 W.a0
        rw [s1, s2, s3, s4, s5, s6, sub_mul]
        let A := (W.a1 * W.b2) * (mu * sq mu)
        let D := (W.a1 * W.b1) * sq mu
        let B := (W.a1 * W.b0) * mu
        let E := (W.a2 * W.b0) * sq mu
        change ((A + D) + B) - ((E + B) + W.a0 * W.b0) = (A + (D - E)) - W.a0 * W.b0
        rw [sub_eq_add_neg ((A + D) + B) _, neg_add, ← add_assoc ((A + D) + B) _ _,
            ← sub_eq_add_neg _ (W.a0 * W.b0)]
        apply congrArg (fun z => z - W.a0 * W.b0)
        rw [neg_add, add_comm (-E) (-B), ← add_assoc ((A + D) + B) (-B) (-E),
            add_assoc (A + D) B (-B), add_neg_cancel, add_zero,
            add_assoc A D (-E), ← sub_eq_add_neg D E]
      rw [hL, hR]
    rw [hc2, hc1]
    dsimp only [Fm, m168_richardsBiquad, pm, qm]

  have hDenCancel : ∀ (W : m168_Biquad F) (mu s : F),
      (mu - s) * m168_biquadDen (m168_richardsBiquad W mu) s =
      mu * (m168_biquadDen W s * m168_biquadNum W mu) -
      s * (m168_biquadNum W s * m168_biquadDen W mu) := by
    intro W mu s
    have hDualEq : m168_biquadDen (m168_richardsBiquad W mu) s =
                   m168_biquadNum (m168_richardsBiquad (m168_biquadDual W) mu) s := by
      dsimp only [m168_biquadDen, m168_biquadNum, m168_richardsBiquad, m168_biquadDual]
      have hb1 : ((W.a2 * W.b1) * sq mu + ((W.a1 * W.b1 + W.a2 * W.b0) - W.a0 * W.b2) * mu) + W.a1 * W.b0 =
                 ((W.b1 * W.a2) * sq mu + ((W.b0 * W.a2 + W.b1 * W.a1) - W.b2 * W.a0) * mu) + W.b0 * W.a1 := by
        rw [mul_comm W.a2 W.b1, mul_comm W.a1 W.b1, mul_comm W.a2 W.b0, mul_comm W.a0 W.b2,
            mul_comm W.a1 W.b0, add_comm (W.b1 * W.a1) (W.b0 * W.a2)]
      rw [hb1]
    rw [hDualEq]
    exact hNumCancel (m168_biquadDual W) mu s

  -- Equal-endpoint core algebraic helper (reused in Parts 2 and 3!):
  have hEqEndIdentities : ∀ (rho c1 d1 d0 mu : F),
      let Z : m168_Biquad F := ⟨rho, c1, rho * d0, 1, d1, d0⟩
      let Fm := m168_richardsBiquad Z mu
      let pm := m168_biquadNum Z mu
      let qm := m168_biquadDen Z mu
      let BF := Fm.a1 * Fm.b1 - (Fm.a2 * Fm.b0 + Fm.a0 * Fm.b2)
      let EzF := sq Fm.b1 - 2 * (Fm.b0 * Fm.b2)
      let EyF := sq Fm.a1 - 2 * (Fm.a0 * Fm.a2)
      let X := rho * mu + c1
      let Y := mu + d1
      Fm.a2 * Fm.b0 - Fm.a0 * Fm.b2 = (d0 * mu * (c1 - rho * d1)) * (pm + rho * qm) ∧
      BF * Fm.b0 - Fm.a0 * EzF =
        (d0 * (c1 - rho * d1) * qm) *
          (d1 * sq (mu * X) - (rho * d0) * (m168_natF 2 * (mu * (mu * X)) + d0 * (X + rho * mu))) ∧
      BF * Fm.a0 - Fm.b0 * EyF =
        (d0 * (rho * d1 - c1) * pm) *
          (c1 * sq (mu * Y) - (rho * d0) * (m168_natF 2 * (mu * (mu * Y)) + d0 * (Y + mu))) := by
    intro rho c1 d1 d0 mu
    let Z : m168_Biquad F := ⟨rho, c1, rho * d0, 1, d1, d0⟩
    let Fm := m168_richardsBiquad Z mu
    let pm := m168_biquadNum Z mu
    let qm := m168_biquadDen Z mu
    let X := rho * mu + c1
    let Y := mu + d1
    let delta := c1 - rho * d1
    let U := mu * X
    let V := mu * Y

    have hpm_U : pm = U + rho * d0 := by
      dsimp only [pm, m168_biquadNum, Z, U, X]
      unfold sq
      rw [mul_add mu (rho * mu) c1, ← mul_assoc mu rho mu, mul_comm mu rho, mul_assoc rho mu mu, mul_comm mu c1]
    have hqm_V : qm = V + d0 := by
      dsimp only [qm, m168_biquadDen, Z, V, Y]
      unfold sq
      rw [one_mul, mul_add mu mu d1, mul_comm mu d1]
    have hdelta_XY : X - rho * Y = delta := by
      dsimp only [X, Y, delta]
      rw [mul_add rho mu d1, sub_eq_add_neg (rho * mu + c1) _, neg_add,
          add_comm (rho * mu) c1, add_assoc c1 (rho * mu) _,
          ← add_assoc (rho * mu) (-(rho * mu)) (-(rho * d1)), add_neg_cancel, zero_add,
          ← sub_eq_add_neg]
    have hpm_sub_rqm : pm - rho * qm = delta * mu := by
      rw [hpm_U, hqm_V]
      dsimp only [U, V]
      rw [mul_add rho (mu * Y) d0,
          sub_eq_add_neg (mu * X + rho * d0) _, neg_add,
          add_assoc (mu * X) (rho * d0) (-(rho * (mu * Y)) + -(rho * d0)),
          add_comm (-(rho * (mu * Y))) (-(rho * d0)),
          ← add_assoc (rho * d0) (-(rho * d0)) _, add_neg_cancel, zero_add,
          ← mul_assoc rho mu Y, mul_comm rho mu, mul_assoc mu rho Y,
          ← sub_eq_add_neg, ← mul_sub mu X (rho * Y), hdelta_XY, mul_comm mu delta]

    -- Endpoint difference `Fm.a2 * Fm.b0 - Fm.a0 * Fm.b2 = d0 * (sq pm - sq (rho * qm))`:
    have hEndDiff : Fm.a2 * Fm.b0 - Fm.a0 * Fm.b2 = (d0 * mu * delta) * (pm + rho * qm) := by
      have h1 : Fm.a2 * Fm.b0 - Fm.a0 * Fm.b2 = d0 * (sq pm - sq (rho * qm)) := by
        dsimp only [Fm, m168_richardsBiquad, Z]
        unfold sq
        rw [one_mul]
        have p1 : pm * (d0 * pm) = d0 * (pm * pm) := by
          rw [← mul_assoc pm d0 pm, mul_comm pm d0, mul_assoc d0 pm pm]
        have p2 : ((rho * d0) * qm) * (rho * qm) = d0 * ((rho * qm) * (rho * qm)) := by
          rw [mul_comm rho d0, mul_assoc d0 rho qm, mul_assoc d0 (rho * qm) (rho * qm)]
        rw [p1, p2, ← mul_sub]
      have hsq : sq pm - sq (rho * qm) = (pm - rho * qm) * (pm + rho * qm) := by
        unfold sq
        rw [sub_mul, mul_add pm pm (rho * qm), mul_add (rho * qm) pm (rho * qm),
            mul_comm (rho * qm) pm,
            sub_eq_add_neg (pm * pm + pm * (rho * qm)) _, neg_add,
            add_assoc (pm * pm) (pm * (rho * qm)) _,
            ← add_assoc (pm * (rho * qm)) (-(pm * (rho * qm))) _, add_neg_cancel, zero_add,
            ← sub_eq_add_neg]
      rw [h1, hsq, hpm_sub_rqm, ← mul_assoc d0 (delta * mu) _,
          ← mul_assoc d0 delta mu, mul_assoc d0 delta mu, mul_comm delta mu, ← mul_assoc d0 mu delta]

    -- Compact forms of `Fm.a1` and `Fm.b1`:
    have hfa1 : Fm.a1 = c1 * qm - delta * d0 := by
      dsimp only [Fm, m168_richardsBiquad, Z]
      rw [mul_one, mul_one]
      have hmid : ((rho * d0 + c1 * d1) - rho * d0) = c1 * d1 := by
        rw [add_comm (rho * d0) (c1 * d1), add_sub_cancel]
      rw [hmid, hqm_V]
      dsimp only [V, Y, delta]
      unfold sq
      rw [mul_add mu mu d1, mul_add c1 (mu * mu + mu * d1) d0, mul_add c1 (mu * mu) (mu * d1),
          sub_mul c1 (rho * d1) d0,
          ← mul_assoc c1 mu mu, mul_comm mu d1, ← mul_assoc c1 d1 mu,
          sub_eq_add_neg _ (c1 * d0 - (rho * d1) * d0), neg_sub,
          sub_eq_add_neg ((rho * d1) * d0) (c1 * d0), add_comm ((rho * d1) * d0) (-(c1 * d0)),
          add_assoc (((c1 * mu) * mu) + (c1 * d1) * mu) (c1 * d0) (-(c1 * d0) + (rho * d1) * d0),
          ← add_assoc (c1 * d0) (-(c1 * d0)) ((rho * d1) * d0), add_neg_cancel, zero_add,
          mul_assoc rho d1 d0, mul_comm d1 d0, ← mul_assoc rho d0 d1]
    have hfb1 : Fm.b1 = d1 * pm + delta * d0 := by
      dsimp only [Fm, m168_richardsBiquad, Z]
      have hmid : ((c1 * d1 + rho * d0) - (rho * d0) * 1) = c1 * d1 := by
        rw [mul_one, add_sub_cancel]
      rw [hmid, hpm_U]
      dsimp only [U, X, delta]
      unfold sq
      rw [mul_add mu (rho * mu) c1, mul_add d1 _ (rho * d0), mul_add d1 (mu * (rho * mu)) (mu * c1),
          sub_mul c1 (rho * d1) d0,
          ← mul_assoc mu rho mu, mul_comm mu rho, mul_assoc rho mu mu,
          ← mul_assoc d1 rho (mu * mu), mul_comm d1 rho,
          ← mul_assoc d1 mu c1, mul_comm d1 mu, mul_assoc mu d1 c1, mul_comm d1 c1, mul_comm mu (c1 * d1),
          ← mul_assoc d1 rho d0, mul_comm d1 rho,
          add_assoc (((rho * d1) * (mu * mu)) + (c1 * d1) * mu) ((rho * d1) * d0) (c1 * d0 - (rho * d1) * d0),
          add_comm ((rho * d1) * d0) (c1 * d0 - (rho * d1) * d0), sub_add_cancel]

    -- General 2-term identity `(a1*b1 - (a2*b0 + a0*b2))*b0 - a0*(sq b1 - 2*(b0*b2)) = b1*(a1*b0 - a0*b1) - b0*(a2*b0 - a0*b2)`:
    have hGenMargin : ∀ (A2 A1 A0 B2 B1 B0 : F),
        (A1 * B1 - (A2 * B0 + A0 * B2)) * B0 - A0 * (sq B1 - 2 * (B0 * B2)) =
        B1 * (A1 * B0 - A0 * B1) - B0 * (A2 * B0 - A0 * B2) := by
      intro A2 A1 A0 B2 B1 B0
      unfold sq
      have h2_11 : (2 : F) = 1 + 1 := rfl
      rw [h2_11, add_mul (1 : F) 1 (B0 * B2), one_mul]
      let T1 := (A1 * B1) * B0
      let T2 := (A2 * B0) * B0
      let T3 := (A0 * B2) * B0
      let T4 := A0 * (B1 * B1)
      have p1 : (A1 * B1 - (A2 * B0 + A0 * B2)) * B0 = T1 - (T2 + T3) := by
        rw [sub_mul, add_mul]
      have p2 : A0 * ((B1 * B1) - (B0 * B2 + B0 * B2)) = T4 - (T3 + T3) := by
        rw [mul_sub, mul_add]
        have hc : A0 * (B0 * B2) = T3 := by
          dsimp only [T3]; rw [mul_comm B0 B2, mul_assoc A0 B2 B0]
        rw [hc]
      have p3 : B1 * (A1 * B0 - A0 * B1) = T1 - T4 := by
        rw [mul_sub]
        have hc1 : B1 * (A1 * B0) = T1 := by
          dsimp only [T1]; rw [← mul_assoc B1 A1 B0, mul_comm B1 A1]
        have hc2 : B1 * (A0 * B1) = T4 := by
          dsimp only [T4]; rw [← mul_assoc B1 A0 B1, mul_comm B1 A0, mul_assoc A0 B1 B1]
        rw [hc1, hc2]
      have p4 : B0 * (A2 * B0 - A0 * B2) = T2 - T3 := by
        rw [mul_sub, mul_comm B0 (A2 * B0), mul_comm B0 (A0 * B2)]
      rw [p1, p2, p3, p4,
          sub_eq_add_neg (T1 - (T2 + T3)) (T4 - (T3 + T3)), neg_sub,
          sub_eq_add_neg (T1 - T4) (T2 - T3), neg_sub,
          sub_eq_add_neg T1 (T2 + T3), neg_add,
          sub_eq_add_neg (T3 + T3) T4,
          add_assoc T1 (-T2 + -T3) ((T3 + T3) + -T4),
          add_assoc (-T2) (-T3) ((T3 + T3) + -T4),
          ← add_assoc (-T3) (T3 + T3) (-T4),
          ← add_assoc (-T3) T3 T3, neg_add_cancel, zero_add,
          add_comm T3 (-T4), ← add_assoc (-T2) (-T4) T3,
          add_comm (-T2) (-T4), add_assoc (-T4) (-T2) T3,
          ← add_assoc T1 (-T4) (-T2 + T3),
          ← sub_eq_add_neg T1 T4, add_comm (-T2) T3, ← sub_eq_add_neg T3 T2]

    -- Shared `Fm.a1 * Fm.b0 - Fm.a0 * Fm.b1 = (d0 * delta) * (pm * qm - d0 * (pm + rho * qm))`:
    have hM10 : Fm.a1 * Fm.b0 - Fm.a0 * Fm.b1 =
                (d0 * delta) * (pm * qm - d0 * (pm + rho * qm)) := by
      have ha0 : Fm.a0 = (rho * d0) * qm := rfl
      have hb0 : Fm.b0 = d0 * pm := rfl
      rw [hfa1, hfb1, ha0, hb0]
      calc (c1 * qm - delta * d0) * (d0 * pm) - ((rho * d0) * qm) * (d1 * pm + delta * d0)
        _ = d0 * ((c1 * qm - delta * d0) * pm - (rho * qm) * (d1 * pm + delta * d0)) := by
            have q1 : (c1 * qm - delta * d0) * (d0 * pm) = d0 * ((c1 * qm - delta * d0) * pm) := by
              rw [mul_comm d0 pm, ← mul_assoc _ pm d0, mul_comm _ d0]
            have q2 : ((rho * d0) * qm) * (d1 * pm + delta * d0) = d0 * ((rho * qm) * (d1 * pm + delta * d0)) := by
              rw [mul_comm rho d0, mul_assoc d0 rho qm, mul_assoc d0 (rho * qm) _]
            rw [q1, q2, ← mul_sub]
        _ = (d0 * delta) * (pm * qm - d0 * (pm + rho * qm)) := by
            rw [mul_assoc d0 delta _]
            apply congrArg (fun z => d0 * z)
            rw [sub_mul (c1 * qm) (delta * d0) pm,
                mul_add (rho * qm) (d1 * pm) (delta * d0)]
            have r1 : (c1 * qm) * pm = c1 * (pm * qm) := by
              rw [mul_assoc c1 qm pm, mul_comm qm pm]
            have r2 : (rho * qm) * (d1 * pm) = (rho * d1) * (pm * qm) := by
              rw [mul_mul_mul_comm rho qm d1 pm, mul_comm qm pm]
            have r3 : (delta * d0) * pm = delta * (d0 * pm) := mul_assoc delta d0 pm
            have r4 : (rho * qm) * (delta * d0) = delta * (d0 * (rho * qm)) := by
              rw [mul_comm (rho * qm) (delta * d0), mul_assoc delta d0 (rho * qm)]
            rw [r1, r2, r3, r4,
                sub_eq_add_neg (c1 * (pm * qm) - _) _, neg_add,
                sub_eq_add_neg (c1 * (pm * qm)) _,
                add_add_add_comm (c1 * (pm * qm)) (-(delta * (d0 * pm))) (-((rho * d1) * (pm * qm))) (-(delta * (d0 * (rho * qm)))),
                ← sub_eq_add_neg (c1 * (pm * qm)) _, ← sub_mul c1 (rho * d1) (pm * qm),
                ← neg_add (delta * (d0 * pm)) (delta * (d0 * (rho * qm))),
                ← mul_add delta (d0 * pm) (d0 * (rho * qm)),
                ← mul_add d0 pm (rho * qm),
                ← sub_eq_add_neg, ← mul_sub delta (pm * qm) _]

    refine ⟨hEndDiff, ?_, ?_⟩

    -- 2a) `Z0` margin exact factorization:
    · rw [hGenMargin Fm.a2 Fm.a1 Fm.a0 Fm.b2 Fm.b1 Fm.b0, hM10, hEndDiff]
      have hb0 : Fm.b0 = d0 * pm := rfl
      rw [hfb1, hb0]
      let B1 := d1 * pm + delta * d0
      -- Pull out `d0 * delta`:
      have hPull : B1 * ((d0 * delta) * (pm * qm - d0 * (pm + rho * qm))) -
                   (d0 * pm) * ((d0 * mu * delta) * (pm + rho * qm)) =
                   (d0 * delta) * (B1 * (pm * qm - d0 * (pm + rho * qm)) - (d0 * mu * pm) * (pm + rho * qm)) := by
        have p1 : B1 * ((d0 * delta) * (pm * qm - d0 * (pm + rho * qm))) =
                  (d0 * delta) * (B1 * (pm * qm - d0 * (pm + rho * qm))) := by
          rw [← mul_assoc B1 (d0 * delta) _, mul_comm B1 (d0 * delta), mul_assoc (d0 * delta) B1 _]
        have p2 : (d0 * pm) * ((d0 * mu * delta) * (pm + rho * qm)) =
                  (d0 * delta) * ((d0 * mu * pm) * (pm + rho * qm)) := by
          rw [mul_comm (d0 * mu) delta, ← mul_assoc delta d0 mu,
              ← mul_assoc (d0 * pm) (delta * d0 * mu) _,
              ← mul_assoc (d0 * pm) (delta * d0) mu,
              mul_comm (d0 * pm) (delta * d0), mul_assoc (delta * d0) (d0 * pm) mu,
              mul_comm delta d0, mul_assoc (d0 * delta) _ _,
              mul_comm (d0 * pm) mu, ← mul_assoc mu d0 pm, mul_comm mu d0]
        rw [p1, p2, ← mul_sub]
      rw [hPull, mul_assoc (d0 * delta) qm _]
      apply congrArg (fun z => (d0 * delta) * z)
      -- Now use `(B1 + mu * pm) = X * qm` to factor out `qm`!
      have hXqm : B1 + mu * pm = X * qm := by
        dsimp only [B1]
        rw [add_comm (d1 * pm) (delta * d0), add_assoc (delta * d0) (d1 * pm) (mu * pm),
            ← add_mul d1 mu pm, add_comm d1 mu]
        change delta * d0 + Y * pm = X * qm
        rw [← hdelta_XY, sub_mul X (rho * Y) d0, hpm_U, hqm_V,
            mul_add Y U (rho * d0), mul_add X V d0]
        dsimp only [U, V]
        rw [mul_comm rho Y, mul_assoc Y rho d0,
            add_comm (X * d0 - Y * (rho * d0)) _,
            add_assoc (Y * (mu * X)) (Y * (rho * d0)) _,
            add_comm (Y * (rho * d0)) (X * d0 - Y * (rho * d0)), sub_add_cancel,
            ← mul_assoc Y mu X, mul_comm Y mu, mul_comm (mu * Y) X]
      have hSplitQm : B1 * (pm * qm - d0 * (pm + rho * qm)) - (d0 * mu * pm) * (pm + rho * qm) =
                      qm * (B1 * U - (d0 * pm) * (rho * mu + X)) := by
        rw [mul_add d0 pm (rho * qm),
            sub_eq_add_neg (pm * qm) (d0 * pm + d0 * (rho * qm)), neg_add,
            add_comm (-(d0 * pm)) (-(d0 * (rho * qm))),
            ← add_assoc (pm * qm) (-(d0 * (rho * qm))) (-(d0 * pm)),
            ← sub_eq_add_neg (pm * qm) (d0 * (rho * qm)),
            ← mul_assoc d0 rho qm, mul_comm d0 rho, ← sub_mul pm (rho * d0) qm]
        have hpm_sub : pm - rho * d0 = U := by rw [hpm_U, add_sub_cancel]
        rw [hpm_sub, mul_add B1 (U * qm) (-(d0 * pm)), mul_neg,
            mul_add (d0 * mu * pm) pm (rho * qm),
            sub_eq_add_neg (B1 * (U * qm) + -(B1 * (d0 * pm))) _, neg_add,
            add_assoc (B1 * (U * qm)) (-(B1 * (d0 * pm))) _,
            ← add_assoc (-(B1 * (d0 * pm))) (-((d0 * mu * pm) * pm)) (-((d0 * mu * pm) * (rho * qm))),
            ← neg_add (B1 * (d0 * pm)) ((d0 * mu * pm) * pm)]
        have hc1 : (d0 * mu * pm) * pm = (mu * pm) * (d0 * pm) := by
          rw [mul_comm d0 mu, mul_assoc mu d0 pm, mul_assoc mu (d0 * pm) pm,
              mul_comm (d0 * pm) pm, ← mul_assoc mu pm (d0 * pm)]
        rw [hc1, ← add_mul B1 (mu * pm) (d0 * pm), hXqm,
            mul_comm U qm, ← mul_assoc B1 qm U, mul_comm B1 qm, mul_assoc qm B1 U,
            mul_comm (X * qm) (d0 * pm), ← mul_assoc (d0 * pm) X qm, mul_comm ((d0 * pm) * X) qm,
            ← mul_assoc (d0 * mu * pm) rho qm, mul_comm ((d0 * mu * pm) * rho) qm,
            ← neg_add (qm * ((d0 * pm) * X)) (qm * ((d0 * mu * pm) * rho)),
            ← mul_add qm ((d0 * pm) * X) ((d0 * mu * pm) * rho),
            ← mul_neg qm _, ← mul_add qm (B1 * U) _, ← sub_eq_add_neg]
        apply congrArg (fun z => qm * (B1 * U - z))
        rw [add_comm ((d0 * pm) * X) _, mul_assoc d0 mu pm, mul_comm mu pm, ← mul_assoc d0 pm mu,
            mul_assoc (d0 * pm) mu rho, mul_comm mu rho, ← mul_add (d0 * pm) (rho * mu) X]
      rw [hSplitQm]
      apply congrArg (fun z => qm * z)
      -- Simplify `B1 * U - (d0 * pm) * (rho * mu + X)` to `d1 * sq U - (rho * d0) * (2 * (mu * U) + d0 * (X + rho * mu))`:
      have hB1 : B1 = d1 * U + c1 * d0 := by
        dsimp only [B1, delta]
        rw [hpm_U, mul_add d1 U (rho * d0), sub_mul c1 (rho * d1) d0,
            ← mul_assoc d1 rho d0, mul_comm d1 rho,
            add_assoc (d1 * U) ((rho * d1) * d0) (c1 * d0 - (rho * d1) * d0),
            add_comm ((rho * d1) * d0) _, sub_add_cancel]
      rw [hB1, hpm_U, add_mul (d1 * U) (c1 * d0) U,
          mul_add d0 U (rho * d0), add_mul (d0 * U) (d0 * (rho * d0)) (rho * mu + X),
          mul_assoc d1 U U]
      change (d1 * sq U + (c1 * d0) * U) - ((d0 * U) * (rho * mu + X) + (d0 * (rho * d0)) * (rho * mu + X)) = _
      have hSubU : (c1 * d0) * U - (d0 * U) * (rho * mu + X) = -((rho * d0) * (m168_natF 2 * (mu * U))) := by
        have hX2 : rho * mu + X = m168_natF 2 * (rho * mu) + c1 := by
          dsimp only [X]
          rw [h2eq]
          have h2_11 : (2 : F) = 1 + 1 := rfl
          rw [h2_11, add_mul (1 : F) 1 (rho * mu), one_mul, add_assoc]
        rw [hX2, mul_comm c1 d0, mul_add (d0 * U) (m168_natF 2 * (rho * mu)) c1,
            mul_comm (d0 * U) c1]
        have hc : c1 * (d0 * U) = (d0 * c1) * U := by
          rw [← mul_assoc c1 d0 U, mul_comm c1 d0]
        rw [hc, add_comm ((d0 * U) * (m168_natF 2 * (rho * mu))) ((d0 * c1) * U),
            sub_eq_add_neg ((d0 * c1) * U) _, neg_add,
            ← add_assoc ((d0 * c1) * U) (-((d0 * c1) * U)) _, add_neg_cancel, zero_add]
        apply congrArg Neg.neg
        rw [← mul_assoc (d0 * U) (m168_natF 2) (rho * mu),
            mul_comm (d0 * U) (m168_natF 2), mul_assoc (m168_natF 2) (d0 * U) (rho * mu),
            mul_mul_mul_comm d0 U rho mu, mul_comm U mu, mul_comm d0 rho,
            ← mul_assoc (m168_natF 2) (rho * d0) (mu * U),
            mul_comm (m168_natF 2) (rho * d0), mul_assoc (rho * d0) (m168_natF 2) (mu * U)]
      have hLast : (d0 * (rho * d0)) * (rho * mu + X) = (rho * d0) * (d0 * (X + rho * mu)) := by
        rw [mul_comm d0 (rho * d0), mul_assoc (rho * d0) d0 _, add_comm (rho * mu) X]
      rw [hLast, sub_eq_add_neg (d1 * sq U + (c1 * d0) * U) _, neg_add,
          add_assoc (d1 * sq U) ((c1 * d0) * U) _,
          ← add_assoc ((c1 * d0) * U) (-((d0 * U) * (rho * mu + X))) _,
          ← sub_eq_add_neg ((c1 * d0) * U) _, hSubU,
          ← neg_add, ← mul_add (rho * d0), ← sub_eq_add_neg]

    -- 2b) `Y0` margin exact mirror factorization:
    · have hBF_sym : Fm.a1 * Fm.b1 - (Fm.a2 * Fm.b0 + Fm.a0 * Fm.b2) =
                     Fm.b1 * Fm.a1 - (Fm.b2 * Fm.a0 + Fm.b0 * Fm.a2) := by
        rw [mul_comm Fm.a1 Fm.b1, mul_comm Fm.a2 Fm.b0, mul_comm Fm.a0 Fm.b2,
            add_comm (Fm.b0 * Fm.a2) (Fm.b2 * Fm.a0)]
      have hEy_sym : sq Fm.a1 - 2 * (Fm.a0 * Fm.a2) = sq Fm.a1 - 2 * (Fm.a0 * Fm.a2) := rfl
      rw [hBF_sym, hGenMargin Fm.b2 Fm.b1 Fm.b0 Fm.a2 Fm.a1 Fm.a0]
      have hM10_neg : Fm.b1 * Fm.a0 - Fm.b0 * Fm.a1 = (d0 * (rho * d1 - c1)) * (pm * qm - d0 * (pm + rho * qm)) := by
        have h1 : Fm.b1 * Fm.a0 - Fm.b0 * Fm.a1 = -(Fm.a1 * Fm.b0 - Fm.a0 * Fm.b1) := by
          rw [mul_comm Fm.b1 Fm.a0, mul_comm Fm.b0 Fm.a1, neg_sub]
        have hnd : -(d0 * delta) = d0 * (rho * d1 - c1) := by
          dsimp only [delta]; rw [← mul_neg d0, neg_sub]
        rw [h1, hM10, ← neg_mul (d0 * delta), hnd]
      have hEnd_neg : Fm.b2 * Fm.a0 - Fm.b0 * Fm.a2 = (d0 * mu * (rho * d1 - c1)) * (pm + rho * qm) := by
        have h1 : Fm.b2 * Fm.a0 - Fm.b0 * Fm.a2 = -(Fm.a2 * Fm.b0 - Fm.a0 * Fm.b2) := by
          rw [mul_comm Fm.b2 Fm.a0, mul_comm Fm.b0 Fm.a2, neg_sub]
        have hnd : -(d0 * mu * delta) = d0 * mu * (rho * d1 - c1) := by
          dsimp only [delta]; rw [← mul_neg (d0 * mu), neg_sub]
        rw [h1, hEndDiff, ← neg_mul (d0 * mu * delta), hnd]
      rw [hM10_neg, hEnd_neg]
      have ha0 : Fm.a0 = (rho * d0) * qm := rfl
      rw [ha0]
      let nd := rho * d1 - c1
      let A1 := Fm.a1
      have hPull : A1 * ((d0 * nd) * (pm * qm - d0 * (pm + rho * qm))) -
                   ((rho * d0) * qm) * ((d0 * mu * nd) * (pm + rho * qm)) =
                   (d0 * nd) * (A1 * (pm * qm - d0 * (pm + rho * qm)) - ((rho * d0) * mu * qm) * (pm + rho * qm)) := by
        have p1 : A1 * ((d0 * nd) * (pm * qm - d0 * (pm + rho * qm))) =
                  (d0 * nd) * (A1 * (pm * qm - d0 * (pm + rho * qm))) := by
          rw [← mul_assoc A1 (d0 * nd) _, mul_comm A1 (d0 * nd), mul_assoc (d0 * nd) A1 _]
        have p2 : ((rho * d0) * qm) * ((d0 * mu * nd) * (pm + rho * qm)) =
                  (d0 * nd) * (((rho * d0) * mu * qm) * (pm + rho * qm)) := by
          rw [mul_comm (d0 * mu) nd, ← mul_assoc nd d0 mu, mul_comm nd d0,
              ← mul_assoc ((rho * d0) * qm) ((d0 * nd) * mu) _,
              ← mul_assoc ((rho * d0) * qm) (d0 * nd) mu,
              mul_comm ((rho * d0) * qm) (d0 * nd),
              mul_assoc (d0 * nd) ((rho * d0) * qm) mu,
              mul_assoc (d0 * nd) _ _,
              mul_assoc (rho * d0) qm mu, mul_comm qm mu, ← mul_assoc (rho * d0) mu qm]
        rw [p1, p2, ← mul_sub]
      rw [hPull, mul_assoc (d0 * nd) pm _]
      apply congrArg (fun z => (d0 * nd) * z)
      have hYpm : A1 + (rho * mu) * qm = Y * pm := by
        dsimp only [A1]
        rw [hfa1, sub_eq_add_neg (c1 * qm) (delta * d0),
            add_comm (c1 * qm) (-(delta * d0)), add_assoc (-(delta * d0)) (c1 * qm) ((rho * mu) * qm),
            ← add_mul c1 (rho * mu) qm, add_comm c1 (rho * mu)]
        change -(delta * d0) + X * qm = Y * pm
        rw [← hdelta_XY, sub_mul X (rho * Y) d0, neg_sub, hpm_U, hqm_V,
            mul_add X V d0, mul_add Y U (rho * d0)]
        dsimp only [U, V]
        rw [mul_comm rho Y, mul_assoc Y rho d0,
            sub_eq_add_neg (Y * (rho * d0)) (X * d0),
            add_assoc (Y * (rho * d0)) (-(X * d0)) (X * (mu * Y) + X * d0),
            add_comm (X * (mu * Y)) (X * d0),
            ← add_assoc (-(X * d0)) (X * d0) (X * (mu * Y)), neg_add_cancel, zero_add,
            add_comm (Y * (rho * d0)) _,
            ← mul_assoc X mu Y, mul_comm (X * mu) Y, mul_comm X mu]
      have hSplitPm : A1 * (pm * qm - d0 * (pm + rho * qm)) - ((rho * d0) * mu * qm) * (pm + rho * qm) =
                      pm * (A1 * V - ((rho * d0) * qm) * (mu + Y)) := by
        rw [mul_add d0 pm (rho * qm),
            sub_eq_add_neg (pm * qm) (d0 * pm + d0 * (rho * qm)), neg_add,
            ← add_assoc (pm * qm) (-(d0 * pm)) (-(d0 * (rho * qm))),
            ← sub_eq_add_neg (pm * qm) (d0 * pm),
            mul_comm pm qm]
        have hq1 : qm * pm - d0 * pm = V * pm := by
          rw [← sub_mul qm d0 pm, hqm_V, add_sub_cancel]
        rw [hq1, mul_add A1 (V * pm) (-(d0 * (rho * qm))), mul_neg,
            mul_add ((rho * d0) * mu * qm) pm (rho * qm),
            sub_eq_add_neg (A1 * (V * pm) + -(A1 * (d0 * (rho * qm)))) _, neg_add,
            add_assoc (A1 * (V * pm)) (-(A1 * (d0 * (rho * qm)))) _,
            add_comm (-(((rho * d0) * mu * qm) * pm)) (-(((rho * d0) * mu * qm) * (rho * qm))),
            ← add_assoc (-(A1 * (d0 * (rho * qm)))) (-(((rho * d0) * mu * qm) * (rho * qm))) _,
            ← neg_add (A1 * (d0 * (rho * qm))) (((rho * d0) * mu * qm) * (rho * qm))]
        have hc0 : d0 * (rho * qm) = (rho * d0) * qm := by
          rw [← mul_assoc d0 rho qm, mul_comm d0 rho]
        have hc1 : ((rho * d0) * mu * qm) * (rho * qm) = ((rho * mu) * qm) * ((rho * d0) * qm) := by
          rw [mul_mul_mul_comm ((rho * d0) * mu) qm rho qm,
              mul_assoc (rho * d0) mu rho, mul_comm mu rho,
              mul_comm (rho * d0) (rho * mu),
              ← mul_mul_mul_comm (rho * mu) (rho * d0) qm qm]
        rw [hc0, hc1, ← add_mul A1 ((rho * mu) * qm) ((rho * d0) * qm), hYpm,
            mul_comm V pm, ← mul_assoc A1 pm V, mul_comm A1 pm, mul_assoc pm A1 V,
            mul_comm (Y * pm) ((rho * d0) * qm), ← mul_assoc ((rho * d0) * qm) Y pm,
            mul_comm (((rho * d0) * qm) * Y) pm,
            mul_comm (((rho * d0) * mu * qm)) pm,
            ← neg_add (pm * (((rho * d0) * qm) * Y)) (pm * ((rho * d0) * mu * qm)),
            ← mul_add pm (((rho * d0) * qm) * Y) ((rho * d0) * mu * qm),
            ← mul_neg pm _, ← mul_add pm (A1 * V) _, ← sub_eq_add_neg]
        apply congrArg (fun z => pm * (A1 * V - z))
        rw [add_comm (((rho * d0) * qm) * Y) _,
            mul_assoc (rho * d0) mu qm, mul_comm mu qm, ← mul_assoc (rho * d0) qm mu,
            ← mul_add ((rho * d0) * qm) mu Y]
      rw [hSplitPm]
      apply congrArg (fun z => pm * z)
      have hA1 : A1 = c1 * V + (rho * d0) * d1 := by
        dsimp only [A1, delta]
        rw [hfa1, hqm_V, mul_add c1 V d0, sub_mul c1 (rho * d1) d0,
            sub_eq_add_neg (c1 * V + c1 * d0) _, neg_sub,
            sub_eq_add_neg ((rho * d1) * d0) (c1 * d0), add_comm ((rho * d1) * d0) (-(c1 * d0)),
            add_assoc (c1 * V) (c1 * d0) _,
            ← add_assoc (c1 * d0) (-(c1 * d0)) _, add_neg_cancel, zero_add,
            mul_assoc rho d1 d0, mul_comm d1 d0, ← mul_assoc rho d0 d1]
      rw [hA1, hqm_V, add_mul (c1 * V) ((rho * d0) * d1) V,
          mul_add (rho * d0) V d0, add_mul ((rho * d0) * V) ((rho * d0) * d0) (mu + Y),
          mul_assoc c1 V V]
      change (c1 * sq V + ((rho * d0) * d1) * V) -
             (((rho * d0) * V) * (mu + Y) + ((rho * d0) * d0) * (mu + Y)) = _
      have hSubV : ((rho * d0) * d1) * V - ((rho * d0) * V) * (mu + Y) =
                   -((rho * d0) * (m168_natF 2 * (mu * V))) := by
        have hY2 : mu + Y = m168_natF 2 * mu + d1 := by
          dsimp only [Y]; rw [h2eq]
          have h2_11 : (2 : F) = 1 + 1 := rfl
          rw [h2_11, add_mul (1 : F) 1 mu, one_mul, add_assoc]
        rw [hY2, mul_add ((rho * d0) * V) (m168_natF 2 * mu) d1,
            mul_assoc (rho * d0) V d1, mul_comm V d1, ← mul_assoc (rho * d0) d1 V,
            add_comm (((rho * d0) * V) * (m168_natF 2 * mu)) (((rho * d0) * d1) * V),
            sub_eq_add_neg (((rho * d0) * d1) * V) _, neg_add,
            ← add_assoc (((rho * d0) * d1) * V) (-(((rho * d0) * d1) * V)) _, add_neg_cancel, zero_add]
        apply congrArg Neg.neg
        rw [mul_assoc (rho * d0) V (m168_natF 2 * mu),
            ← mul_assoc V (m168_natF 2) mu, mul_comm V (m168_natF 2), mul_assoc (m168_natF 2) V mu, mul_comm V mu]
      have hLast : ((rho * d0) * d0) * (mu + Y) = (rho * d0) * (d0 * (Y + mu)) := by
        rw [mul_assoc (rho * d0) d0 _, add_comm mu Y]
      rw [hLast, sub_eq_add_neg (c1 * sq V + ((rho * d0) * d1) * V) _, neg_add,
          add_assoc (c1 * sq V) (((rho * d0) * d1) * V) _,
          ← add_assoc (((rho * d0) * d1) * V) (-(((rho * d0) * V) * (mu + Y))) _,
          ← sub_eq_add_neg (((rho * d0) * d1) * V) _, hSubV,
          ← neg_add, ← mul_add (rho * d0), ← sub_eq_add_neg]

  refine ⟨?_, ?_, ?_⟩

  -- PART 1: Universal `(mu - s)` Richards cancellation & series KCL reconstruction
  · intro Z mu s
    let Fm := m168_richardsBiquad Z mu
    let ps := m168_biquadNum Z s
    let qs := m168_biquadDen Z s
    let pm := m168_biquadNum Z mu
    let qm := m168_biquadDen Z mu
    let Fn := m168_biquadNum Fm s
    let Fd := m168_biquadDen Fm s
    have hN := hNumCancel Z mu s
    have hD := hDenCancel Z mu s
    refine ⟨hN, hD, ?_⟩
    have hReconNe : mu - s ≠ 0 →
        ((s * pm) * Fd + (mu * pm) * Fn) * qs = ps * (qm * (mu * Fd + s * Fn)) := by
      intro hNe
      have hLinComb : ∀ (U V X Y : F),
          (mu - s) * U = mu * X - s * Y →
          (mu - s) * V = mu * Y - s * X →
          mu * U + s * V = (mu + s) * X := by
        intro U V X Y hU hV
        apply eq_of_mul_right_cancel hNe
        calc (mu * U + s * V) * (mu - s)
          _ = mu * ((mu - s) * U) + s * ((mu - s) * V) := by
              rw [mul_comm _ (mu - s), mul_add,
                  ← mul_assoc (mu - s) mu U, mul_comm (mu - s) mu, mul_assoc mu (mu - s) U,
                  ← mul_assoc (mu - s) s V, mul_comm (mu - s) s, mul_assoc s (mu - s) V]
          _ = mu * (mu * X - s * Y) + s * (mu * Y - s * X) := by rw [hU, hV]
          _ = (sq mu - sq s) * X := by
              unfold sq
              rw [mul_sub, mul_sub, sub_mul,
                  ← mul_assoc mu mu X, ← mul_assoc s s X,
                  ← mul_assoc mu s Y, ← mul_assoc s mu Y, mul_comm s mu]
              rw [sub_eq_add_neg ((mu * mu) * X) ((mu * s) * Y),
                  sub_eq_add_neg ((mu * s) * Y) ((s * s) * X),
                  add_assoc ((mu * mu) * X) (-((mu * s) * Y)) _,
                  ← add_assoc (-((mu * s) * Y)) ((mu * s) * Y) (-((s * s) * X)),
                  neg_add_cancel, zero_add, ← sub_eq_add_neg]
          _ = ((mu + s) * X) * (mu - s) := by
              have hdiff : sq mu - sq s = (mu + s) * (mu - s) := by
                unfold sq
                rw [mul_sub (mu + s) mu s, add_mul mu s mu, add_mul mu s s, mul_comm s mu,
                    sub_eq_add_neg (mu * mu + mu * s) (mu * s + s * s), neg_add,
                    add_assoc (mu * mu) (mu * s) (-(mu * s) + -(s * s)),
                    ← add_assoc (mu * s) (-(mu * s)) (-(s * s)), add_neg_cancel, zero_add,
                    ← sub_eq_add_neg]
              rw [hdiff, mul_assoc (mu + s) (mu - s) X, mul_comm (mu - s) X, ← mul_assoc]
      have hSum1 : mu * Fn + s * Fd = (mu + s) * (ps * qm) :=
        hLinComb Fn Fd (ps * qm) (qs * pm) hN hD
      have hSum2 : mu * Fd + s * Fn = (mu + s) * (qs * pm) :=
        hLinComb Fd Fn (qs * pm) (ps * qm) hD hN
      have hLHS : ((s * pm) * Fd + (mu * pm) * Fn) * qs =
                  (pm * (mu * Fn + s * Fd)) * qs := by
        apply congrArg (fun z => z * qs)
        rw [mul_comm s pm, mul_assoc pm s Fd, mul_comm mu pm, mul_assoc pm mu Fn,
            ← mul_add pm (s * Fd) (mu * Fn), add_comm (s * Fd) (mu * Fn)]
      rw [hLHS, hSum1, hSum2]
      calc (pm * ((mu + s) * (ps * qm))) * qs
        _ = (pm * ((mu + s) * (qm * ps))) * qs := by rw [mul_comm ps qm]
        _ = (ps * (qm * ((mu + s) * pm))) * qs := by
            rw [← mul_assoc (mu + s) qm ps, mul_comm ((mu + s) * qm) ps,
                ← mul_assoc pm ps ((mu + s) * qm), mul_comm pm ps,
                mul_assoc ps pm ((mu + s) * qm), mul_comm pm ((mu + s) * qm),
                mul_comm (mu + s) qm, mul_assoc qm (mu + s) pm]
        _ = ps * (qm * ((mu + s) * (pm * qs))) := by
            rw [mul_assoc ps _ qs, mul_assoc qm _ qs, mul_assoc (mu + s) pm qs]
        _ = ps * (qm * ((mu + s) * (qs * pm))) := by rw [mul_comm pm qs]
    cases OrderedField.lt_trichotomy s mu with
    | inl hlt => exact hReconNe (ne_of_gt (sub_pos_of_lt hlt))
    | inr hrest =>
        cases hrest with
        | inl heq =>
            rw [heq]
            calc ((mu * m168_biquadNum Z mu) * m168_biquadDen Fm mu +
                  (mu * m168_biquadNum Z mu) * m168_biquadNum Fm mu) * m168_biquadDen Z mu
              _ = ((m168_biquadNum Z mu * (mu * (m168_biquadDen Fm mu + m168_biquadNum Fm mu)))) * m168_biquadDen Z mu := by
                  rw [← mul_add (mu * m168_biquadNum Z mu), mul_comm mu (m168_biquadNum Z mu), mul_assoc (m168_biquadNum Z mu) mu _]
              _ = m168_biquadNum Z mu * (m168_biquadDen Z mu * (mu * m168_biquadDen Fm mu + mu * m168_biquadNum Fm mu)) := by
                  rw [mul_assoc (m168_biquadNum Z mu) _ (m168_biquadDen Z mu),
                      mul_comm (mu * _) (m168_biquadDen Z mu), mul_add mu]
        | inr hgt =>
            have hlt0 : mu - s < 0 := by
              have hp : (0 : F) < s - mu := sub_pos_of_lt hgt
              have hn := m168_neg_lt_zero hp
              rw [neg_sub] at hn
              exact hn
            exact hReconNe (fun hz => OrderedField.lt_irrefl 0 (hz ▸ hlt0))

  -- PART 2: Skew-symmetric equal-endpoint Richards crossover identity
  · intro rho c1 d1 d0 mu
    have ⟨hE1, hE2, hE3⟩ := hEqEndIdentities rho c1 d1 d0 mu
    have hProd : ((d0 * d1) * (c1 - rho * d1)) * (-((rho * d0 * c1) * (c1 - rho * d1))) =
                 -((rho * sq d0 * (c1 * d1)) * sq (c1 - rho * d1)) := by
      unfold sq
      rw [mul_neg]
      apply congrArg Neg.neg
      rw [mul_mul_mul_comm (d0 * d1) (c1 - rho * d1) (rho * d0 * c1) (c1 - rho * d1)]
      apply congrArg (fun z => z * ((c1 - rho * d1) * (c1 - rho * d1)))
      rw [mul_assoc rho d0 c1, mul_comm (d0 * d1) (rho * (d0 * c1)),
          mul_assoc rho (d0 * c1) (d0 * d1),
          mul_mul_mul_comm d0 c1 d0 d1,
          ← mul_assoc rho (d0 * d0) (c1 * d1)]
    have hProdNeg : (0 : F) < rho → (0 : F) < c1 → (0 : F) < d1 → (0 : F) < d0 → c1 ≠ rho * d1 →
        ((d0 * d1) * (c1 - rho * d1)) * (-((rho * d0 * c1) * (c1 - rho * d1))) < 0 := by
      intro hrho hc1 hd1 hd0 hNe
      rw [hProd]
      apply m168_neg_lt_zero
      have hSubNe : c1 - rho * d1 ≠ 0 := fun h0 => by
        have ha := congrArg (fun z => z + rho * d1) h0
        dsimp only at ha; rw [sub_add_cancel, zero_add] at ha
        exact hNe ha
      exact OrderedField.mul_pos
        (OrderedField.mul_pos (OrderedField.mul_pos hrho (sq_pos_of_ne_zero (ne_of_gt hd0)))
                              (OrderedField.mul_pos hc1 hd1))
        (sq_pos_of_ne_zero hSubNe)
    exact ⟨hProd, hProdNeg, hE1, hE2, hE3⟩

  -- PART 3: Universal `sqrt`-free rational Richards regularization over ANY `OrderedField F`
  · intro rho c1 d1 d0 hrho hc1 hd1 hd0
    let Z : m168_Biquad F := ⟨rho, c1, rho * d0, 1, d1, d0⟩
    let muReg := m168_richardsRegBound rho c1 d1 d0
    have hPos4 : (0 : F) < m168_natF 4 := m168_natF_succ_pos 3
    have hPos2 : (0 : F) < m168_natF 2 := m168_natF_succ_pos 1
    have ht1Pos : (0 : F) < d0 + 1 := add_pos hd0 OrderedField.zero_lt_one
    have ht2Pos : (0 : F) < (m168_natF 4 * d0) / d1 :=
      div_pos (OrderedField.mul_pos hPos4 hd0) hd1
    have ht3Pos : (0 : F) < (m168_natF 4 * (rho * d0)) / c1 :=
      div_pos (OrderedField.mul_pos hPos4 (OrderedField.mul_pos hrho hd0)) hc1
    have hmuRegPos : (0 : F) < muReg := add_pos (add_pos ht1Pos ht2Pos) ht3Pos
    refine ⟨hmuRegPos, fun mu hmuGe => ?_⟩
    have hmuPos : (0 : F) < mu := m168_lt_of_lt_of_le hmuRegPos hmuGe
    -- Extract the three strict lower bounds on `mu` from `mu ≥ (d0 + 1) + 4*d0/d1 + 4*rho*d0/c1`:
    have hmu_gt_d01 : d0 + 1 < mu := by
      have hlt : d0 + 1 < muReg := by
        dsimp only [muReg, m168_richardsRegBound]
        rw [add_assoc]
        have h1 : d0 + 1 = (d0 + 1) + 0 := (add_zero _).symm
        have h2 := m168_add_lt_add_left (add_pos ht2Pos ht3Pos) (d0 + 1)
        rw [add_zero] at h2
        exact h2
      exact m168_lt_of_lt_of_le hlt hmuGe
    have hmu_gt_4d0_d1 : (m168_natF 4 * d0) / d1 < mu := by
      have hlt : (m168_natF 4 * d0) / d1 < muReg := by
        dsimp only [muReg, m168_richardsRegBound]
        rw [add_comm (d0 + 1) _, add_assoc]
        have h2 := m168_add_lt_add_left (add_pos ht1Pos ht3Pos) ((m168_natF 4 * d0) / d1)
        rw [add_zero] at h2
        exact h2
      exact m168_lt_of_lt_of_le hlt hmuGe
    have hmu_gt_4rd0_c1 : (m168_natF 4 * (rho * d0)) / c1 < mu := by
      have hlt : (m168_natF 4 * (rho * d0)) / c1 < muReg := by
        dsimp only [muReg, m168_richardsRegBound]
        rw [add_comm ((d0 + 1) + _) _]
        have h2 := m168_add_lt_add_left (add_pos ht1Pos ht2Pos) ((m168_natF 4 * (rho * d0)) / c1)
        rw [add_zero] at h2
        exact h2
      exact m168_lt_of_lt_of_le hlt hmuGe

    -- Deduce `d0 < sq mu` (since `mu > d0 + 1 > 0` implies `sq mu > sq (d0 + 1) = sq d0 + 2*d0 + 1 > d0`):
    have hd0_lt_sqmu : d0 < sq mu := by
      have h1 : d0 < sq (d0 + 1) := by
        unfold sq
        rw [mul_add (d0 + 1) d0 1, add_mul d0 1 d0, one_mul, mul_one,
            add_assoc (d0 * d0) d0 (d0 + 1), add_comm (d0 * d0) _, add_assoc d0 (d0 + 1) (d0 * d0)]
        have hextra : (0 : F) < (d0 + 1) + d0 * d0 :=
          add_pos ht1Pos (OrderedField.mul_pos hd0 hd0)
        have h2 := m168_add_lt_add_left hextra d0
        rw [add_zero] at h2
        exact h2
      have h2 : sq (d0 + 1) < sq mu := by
        unfold sq
        exact m168_lt_trans (mul_lt_mul_of_pos_left hmu_gt_d01 ht1Pos)
                       (mul_lt_mul_of_pos_right hmu_gt_d01 hmuPos)
      exact m168_lt_trans h1 h2

    have ⟨hE1, hE2, hE3⟩ := hEqEndIdentities rho c1 d1 d0 mu
    let Fm := m168_richardsBiquad Z mu
    let pm := m168_biquadNum Z mu
    let qm := m168_biquadDen Z mu
    have hpmPos : (0 : F) < pm := by
      dsimp only [pm, m168_biquadNum, Z]
      exact add_pos (add_pos (OrderedField.mul_pos hrho (sq_pos_of_ne_zero (ne_of_gt hmuPos)))
                             (OrderedField.mul_pos hc1 hmuPos))
                    (OrderedField.mul_pos hrho hd0)
    have hqmPos : (0 : F) < qm := by
      dsimp only [qm, m168_biquadDen, Z]
      rw [one_mul]
      exact add_pos (add_pos (sq_pos_of_ne_zero (ne_of_gt hmuPos))
                             (OrderedField.mul_pos hd1 hmuPos)) hd0
    have hSumPQPos : (0 : F) < pm + rho * qm :=
      add_pos hpmPos (OrderedField.mul_pos hrho hqmPos)
    have hFb2Pos : (0 : F) < Fm.b2 := OrderedField.mul_pos hrho hqmPos
    have hFa2Pos : (0 : F) < Fm.a2 := by
      dsimp only [Fm, m168_richardsBiquad, Z]; rw [one_mul]; exact hpmPos

    -- Now split trichotomously on `c1` vs `rho * d1`:
    cases OrderedField.lt_trichotomy c1 (rho * d1) with
    | inl hc1_lt =>
        -- Case `c1 < rho * d1`: `Fm` is `Y0`-regular (3rd disjunct of `m168_IsRegularBiquad`)!
        refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
        · have hEndNeg : Fm.b2 * Fm.a0 - Fm.b0 * Fm.a2 =
                         (d0 * mu * (rho * d1 - c1)) * (pm + rho * qm) := by
            have h1 : Fm.b2 * Fm.a0 - Fm.b0 * Fm.a2 = -(Fm.a2 * Fm.b0 - Fm.a0 * Fm.b2) := by
              rw [mul_comm Fm.b2 Fm.a0, mul_comm Fm.b0 Fm.a2, neg_sub]
            rw [h1, hE1, ← neg_mul (d0 * mu * (c1 - rho * d1)), ← mul_neg (d0 * mu), neg_sub]
          rw [hEndNeg]
          exact le_of_lt (OrderedField.mul_pos
            (OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos hd0 hmuPos) (sub_pos_of_lt hc1_lt))
                                  hSumPQPos)
            hFa2Pos)
        · rw [hE3]
          apply le_of_lt
          apply OrderedField.mul_pos
            (OrderedField.mul_pos (OrderedField.mul_pos hd0 (sub_pos_of_lt hc1_lt)) hpmPos)
          -- Prove `0 < c1 * sq (mu * Y) - (rho * d0) * (2 * (mu * (mu * Y)) + d0 * (Y + mu))`:
          let Y := mu + d1
          have hYPos : (0 : F) < Y := add_pos hmuPos hd1
          have hVPos : (0 : F) < mu * Y := OrderedField.mul_pos hmuPos hYPos
          apply sub_pos_of_lt
          -- First bound `2 * (mu * (mu * Y)) + d0 * (Y + mu) < 4 * (mu * (mu * Y))`:
          have hNegBound : m168_natF 2 * (mu * (mu * Y)) + d0 * (Y + mu) <
                           m168_natF 4 * (mu * (mu * Y)) := by
            have hb1 : Y + mu < m168_natF 2 * Y := by
              dsimp only [Y]
              rw [h2eq]
              have h2_11 : (2 : F) = 1 + 1 := rfl
              rw [h2_11, add_mul (1 : F) 1 (mu + d1), one_mul,
                  add_comm (mu + d1) mu, ← add_assoc mu mu d1]
              have hrhs : (mu + d1) + (mu + d1) = ((mu + mu) + d1) + d1 := by
                rw [add_add_add_comm mu d1 mu d1, ← add_assoc (mu + mu) d1 d1]
              rw [hrhs]
              have h2 := m168_add_lt_add_left hd1 ((mu + mu) + d1)
              rw [add_zero] at h2
              exact h2
            have hb2 : d0 * (Y + mu) < d0 * (m168_natF 2 * Y) := mul_lt_mul_of_pos_left hb1 hd0
            have hb3 : d0 * (m168_natF 2 * Y) < sq mu * (m168_natF 2 * Y) :=
              mul_lt_mul_of_pos_right hd0_lt_sqmu (OrderedField.mul_pos hPos2 hYPos)
            have hsq_eq : sq mu * (m168_natF 2 * Y) = m168_natF 2 * (mu * (mu * Y)) := by
              unfold sq
              rw [← mul_assoc (mu * mu) (m168_natF 2) Y, mul_comm (mu * mu) (m168_natF 2),
                  mul_assoc (m168_natF 2) (mu * mu) Y, mul_assoc mu mu Y]
            rw [hsq_eq] at hb3
            have hb4 := m168_add_lt_add_left (m168_lt_trans hb2 hb3) (m168_natF 2 * (mu * (mu * Y)))
            have h22 : m168_natF 2 * (mu * (mu * Y)) + m168_natF 2 * (mu * (mu * Y)) =
                       m168_natF 4 * (mu * (mu * Y)) := by
              rw [← add_mul, ← m168_natF_add 2 2]
            rw [h22] at hb4
            exact hb4
          have hStep1 : (rho * d0) * (m168_natF 2 * (mu * (mu * Y)) + d0 * (Y + mu)) <
                        (m168_natF 4 * (rho * d0)) * (mu * (mu * Y)) := by
            have hm := mul_lt_mul_of_pos_left hNegBound (OrderedField.mul_pos hrho hd0)
            rw [← mul_assoc (rho * d0) (m168_natF 4) _, mul_comm (rho * d0) (m168_natF 4)] at hm
            exact hm
          -- Next show `(4 * (rho * d0)) * (mu * (mu * Y)) < c1 * sq (mu * Y)`:
          have hc1_mu : m168_natF 4 * (rho * d0) < c1 * mu := by
            have hm := mul_lt_mul_of_pos_right hmu_gt_4rd0_c1 hc1
            rw [div_mul_cancel _ (ne_of_gt hc1), mul_comm mu c1] at hm
            exact hm
          have hc1_Y : m168_natF 4 * (rho * d0) < c1 * Y := by
            have hmu_lt_Y : mu < Y := by
              dsimp only [Y]
              have h2 := m168_add_lt_add_left hd1 mu
              rw [add_zero] at h2; exact h2
            exact m168_lt_trans hc1_mu (mul_lt_mul_of_pos_left hmu_lt_Y hc1)
          have hStep2 : (m168_natF 4 * (rho * d0)) * (mu * (mu * Y)) < c1 * sq (mu * Y) := by
            have hm := mul_lt_mul_of_pos_right hc1_Y (OrderedField.mul_pos hmuPos hVPos)
            have hr : (c1 * Y) * (mu * (mu * Y)) = c1 * sq (mu * Y) := by
              unfold sq
              rw [mul_assoc c1 Y (mu * (mu * Y)), mul_comm Y (mu * (mu * Y)),
                  mul_assoc mu (mu * Y) Y, mul_comm (mu * Y) Y, ← mul_assoc mu Y (mu * Y)]
            rw [hr] at hm
            exact hm
          exact m168_lt_trans hStep1 hStep2

    | inr hrest =>
        cases hrest with
        | inl hc1_eq =>
            -- Case `c1 = rho * d1`: both `Z0` margins equal `0 ≥ 0`!
            refine Or.inl ⟨?_, ?_⟩
            · rw [hE1, hc1_eq, sub_self, mul_zero, zero_mul, zero_mul]
              exact le_refl 0
            · rw [hE2, hc1_eq, sub_self, mul_zero, zero_mul, zero_mul]
              exact le_refl 0
        | inr hc1_gt =>
            -- Case `c1 > rho * d1`: `Fm` is `Z0`-regular (1st disjunct of `m168_IsRegularBiquad`)!
            refine Or.inl ⟨?_, ?_⟩
            · rw [hE1]
              exact le_of_lt (OrderedField.mul_pos
                (OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos hd0 hmuPos) (sub_pos_of_lt hc1_gt))
                                      hSumPQPos)
                hFb2Pos)
            · rw [hE2]
              apply le_of_lt
              apply OrderedField.mul_pos
                (OrderedField.mul_pos (OrderedField.mul_pos hd0 (sub_pos_of_lt hc1_gt)) hqmPos)
              let X := rho * mu + c1
              have hrmPos : (0 : F) < rho * mu := OrderedField.mul_pos hrho hmuPos
              have hXPos : (0 : F) < X := add_pos hrmPos hc1
              have hUPos : (0 : F) < mu * X := OrderedField.mul_pos hmuPos hXPos
              apply sub_pos_of_lt
              have hNegBound : m168_natF 2 * (mu * (mu * X)) + d0 * (X + rho * mu) <
                               m168_natF 4 * (mu * (mu * X)) := by
                have hb1 : X + rho * mu < m168_natF 2 * X := by
                  dsimp only [X]
                  rw [h2eq]
                  have h2_11 : (2 : F) = 1 + 1 := rfl
                  rw [h2_11, add_mul (1 : F) 1 (rho * mu + c1), one_mul,
                      add_comm (rho * mu + c1) (rho * mu), ← add_assoc (rho * mu) (rho * mu) c1]
                  have hrhs : (rho * mu + c1) + (rho * mu + c1) = ((rho * mu + rho * mu) + c1) + c1 := by
                    rw [add_add_add_comm (rho * mu) c1 (rho * mu) c1, ← add_assoc (rho * mu + rho * mu) c1 c1]
                  rw [hrhs]
                  have h2 := m168_add_lt_add_left hc1 ((rho * mu + rho * mu) + c1)
                  rw [add_zero] at h2
                  exact h2
                have hb2 : d0 * (X + rho * mu) < d0 * (m168_natF 2 * X) := mul_lt_mul_of_pos_left hb1 hd0
                have hb3 : d0 * (m168_natF 2 * X) < sq mu * (m168_natF 2 * X) :=
                  mul_lt_mul_of_pos_right hd0_lt_sqmu (OrderedField.mul_pos hPos2 hXPos)
                have hsq_eq : sq mu * (m168_natF 2 * X) = m168_natF 2 * (mu * (mu * X)) := by
                  unfold sq
                  rw [← mul_assoc (mu * mu) (m168_natF 2) X, mul_comm (mu * mu) (m168_natF 2),
                      mul_assoc (m168_natF 2) (mu * mu) X, mul_assoc mu mu X]
                rw [hsq_eq] at hb3
                have hb4 := m168_add_lt_add_left (m168_lt_trans hb2 hb3) (m168_natF 2 * (mu * (mu * X)))
                have h22 : m168_natF 2 * (mu * (mu * X)) + m168_natF 2 * (mu * (mu * X)) =
                           m168_natF 4 * (mu * (mu * X)) := by
                  rw [← add_mul, ← m168_natF_add 2 2]
                rw [h22] at hb4
                exact hb4
              have hStep1 : (rho * d0) * (m168_natF 2 * (mu * (mu * X)) + d0 * (X + rho * mu)) <
                            (m168_natF 4 * (rho * d0)) * (mu * (mu * X)) := by
                have hm := mul_lt_mul_of_pos_left hNegBound (OrderedField.mul_pos hrho hd0)
                rw [← mul_assoc (rho * d0) (m168_natF 4) _, mul_comm (rho * d0) (m168_natF 4)] at hm
                exact hm
              have hd1_mu : m168_natF 4 * d0 < d1 * mu := by
                have hm := mul_lt_mul_of_pos_right hmu_gt_4d0_d1 hd1
                rw [div_mul_cancel _ (ne_of_gt hd1), mul_comm mu d1] at hm
                exact hm
              have hd1_rmu : m168_natF 4 * (rho * d0) < d1 * (rho * mu) := by
                have hm := mul_lt_mul_of_pos_left hd1_mu hrho
                rw [← mul_assoc rho (m168_natF 4) d0, mul_comm rho (m168_natF 4),
                    mul_assoc (m168_natF 4) rho d0,
                    ← mul_assoc rho d1 mu, mul_comm rho d1, mul_assoc d1 rho mu] at hm
                exact hm
              have hd1_X : m168_natF 4 * (rho * d0) < d1 * X := by
                have hrm_lt_X : rho * mu < X := by
                  dsimp only [X]
                  have h2 := m168_add_lt_add_left hc1 (rho * mu)
                  rw [add_zero] at h2; exact h2
                exact m168_lt_trans hd1_rmu (mul_lt_mul_of_pos_left hrm_lt_X hd1)
              have hStep2 : (m168_natF 4 * (rho * d0)) * (mu * (mu * X)) < d1 * sq (mu * X) := by
                have hm := mul_lt_mul_of_pos_right hd1_X (OrderedField.mul_pos hmuPos hUPos)
                have hr : (d1 * X) * (mu * (mu * X)) = d1 * sq (mu * X) := by
                  unfold sq
                  rw [mul_assoc d1 X (mu * (mu * X)), mul_comm X (mu * (mu * X)),
                      mul_assoc mu (mu * X) X, mul_comm (mu * X) X, ← mul_assoc mu X (mu * X)]
                rw [hr] at hm
                exact hm
              exact m168_lt_trans hStep1 hStep2

-- ============================================================================
-- THEOREM 12: EXACT 12-ELEMENT SQRT-FREE RATIONAL RICHARDS KCL WITNESS FOR Z*
-- ============================================================================
/-- **Theorem 12 (`m168_zstar_twelve_element_rational_richards_kcl_witness`)**:
    For `Z*(s) = (4s^2 + s + 3)/(s^2 + 2s + 2)` (which Theorem 9 proved lacks ANY `Q`-rational
    or `R`-real 2-reactive realization and has both Bott-Duffin series and shunt real-part minima
    in quadratic extensions `Q(sqrt 106)` and `Q(sqrt 159)`):
    1. At the `sqrt`-free rational Richards extraction point `mu = 3`, the canceled Richards
       biquadratic `F_3(s) = (42s^2 + 6s + 51)/(68s^2 + 95s + 84)` is strictly `Yinf`-regular
       (`m168_IsRegularBiquad (m168_richardsBiquad m168_Zstar 3)`);
    2. All 12 purely rational component values (`6R, 3L, 3C`):
       `LA0 = 14/17, RA1 = 4, CA2 = 119/597, RA2 = 356409/8959, LA3 = 425552346/102823021, RA3 = 7128180/102823021`,
       `CB0 = 17/126, RB1 = 441/289, LB2 = 4116/3383, RB2 = 6076/39601, CB3 = 23641797/34867322, RB3 = 17433661/198005`
       are strictly positive in `OrderedField F`;
    3. From the 12 raw branch Ohm/reactance laws and local nodal KCL across Stage A and Stage B,
       `(s^2 + 2s + 2) * V1 = (4s^2 + s + 3) * Iin` and `V1 / Iin = Z*(s)` for all `s > 0`. -/
theorem m168_zstar_twelve_element_rational_richards_kcl_witness {F : Type u} [OrderedField F] :
    let Zs : m168_Biquad F := m168_Zstar
    let F3 : m168_Biquad F := m168_richardsBiquad Zs (m168_natF 3)
    let p17 : F := m168_natF 17
    let p31 : F := m168_natF 31
    let p49 : F := m168_natF 49
    let p53 : F := m168_natF 53
    let p137 : F := m168_natF 137
    let p199 : F := m168_natF 199
    let LA0 : F := m168_natF 14 / p17
    let RA1 : F := m168_natF 4
    let CA2 : F := (m168_natF 7 * p17) / (m168_natF 3 * p199)
    let RA2 : F := (m168_natF 9 * sq p199) / (sq p17 * p31)
    let LA3 : F := (m168_natF 54 * (p199 * sq p199)) / ((p49 * sq p17) * (p53 * p137))
    let RA3 : F := (m168_natF 180 * sq p199) / ((p49 * sq p17) * (p53 * p137))
    let CB0 : F := p17 / m168_natF 126
    let RB1 : F := (m168_natF 9 * p49) / sq p17
    let LB2 : F := (m168_natF 84 * p49) / (p17 * p199)
    let RB2 : F := (m168_natF 196 * p31) / sq p199
    let CB3 : F := (m168_natF 3 * (p199 * sq p199)) / ((m168_natF 2 * sq p49) * (p53 * p137))
    let RB3 : F := (sq p49 * (p53 * p137)) / (m168_natF 5 * sq p199)
    (F3.a2 = m168_natF 42 ∧ F3.a1 = m168_natF 6 ∧ F3.a0 = m168_natF 51 ∧
      F3.b2 = m168_natF 68 ∧ F3.b1 = m168_natF 95 ∧ F3.b0 = m168_natF 84 ∧
      m168_IsRegularBiquad F3) ∧
    ((0 : F) < LA0 ∧ (0 : F) < RA1 ∧ (0 : F) < CA2 ∧ (0 : F) < RA2 ∧ (0 : F) < LA3 ∧ (0 : F) < RA3 ∧
      (0 : F) < CB0 ∧ (0 : F) < RB1 ∧ (0 : F) < LB2 ∧ (0 : F) < RB2 ∧ (0 : F) < CB3 ∧ (0 : F) < RB3) ∧
    (∀ (s V1 VM VA2 VA3 VB2 VB3 Iin iLA0 iRA1 iCA2 iRA2 iLA3 iCB0 iRB1 iLB2 iCB3 iRB3 : F),
      (0 : F) < s →
      V1 - VM = (LA0 * s) * iLA0 →
      V1 - VA2 = RA1 * iRA1 →
      iCA2 = (CA2 * s) * (VA2 - VM) →
      VA2 - VM = RA2 * iRA2 →
      VA2 - VA3 = (LA3 * s) * iLA3 →
      VA3 - VM = RA3 * iLA3 →
      Iin = iLA0 + iRA1 →
      iRA1 = (iCA2 + iRA2) + iLA3 →
      iCB0 = (CB0 * s) * VM →
      VM = RB1 * iRB1 →
      VM - VB2 = (LB2 * s) * iLB2 →
      VB2 - VB3 = RB2 * iLB2 →
      iCB3 = (CB3 * s) * VB3 →
      VB3 = RB3 * iRB3 →
      Iin = (iCB0 + iRB1) + iLB2 →
      iLB2 = iCB3 + iRB3 →
      m168_biquadDen Zs s * V1 = m168_biquadNum Zs s * Iin ∧
      (Iin ≠ 0 → V1 / Iin = m168_biquadEval Zs s)) := by
  let Zs : m168_Biquad F := m168_Zstar
  let F3 : m168_Biquad F := m168_richardsBiquad Zs (m168_natF 3)
  have h2eq : (m168_natF 2 : F) = 2 := by show ((0 : F) + 1) + 1 = 2; rw [zero_add]; rfl

  -- Fast `Nat` kernel arithmetic helper keeping `m168_natF` unexpanded:
  have hNatMul : ∀ (a b : Nat), (m168_natF a : F) * m168_natF b = m168_natF (a * b) :=
    fun a b => (m168_natF_mul a b).symm
  have hNatAdd : ∀ (a b : Nat), (m168_natF a : F) + m168_natF b = m168_natF (a + b) :=
    fun a b => (m168_natF_add a b).symm

  -- 1) Evaluate `F3 = ⟨42, 6, 51, 68, 95, 84⟩` and prove `m168_IsRegularBiquad F3` (`Yinf`-regular):
  have hpm3 : m168_biquadNum Zs (m168_natF 3) = m168_natF 42 := by
    dsimp only [m168_biquadNum, Zs, m168_Zstar]; unfold sq
    rw [hNatMul 3 3, hNatMul 4 9, hNatMul 1 3, hNatAdd 36 3, hNatAdd 39 3]
  have hqm3 : m168_biquadDen Zs (m168_natF 3) = m168_natF 17 := by
    dsimp only [m168_biquadDen, Zs, m168_Zstar]; unfold sq
    rw [hNatMul 3 3, hNatMul 1 9, hNatMul 2 3, hNatAdd 9 6, hNatAdd 15 2]
  have hFa2 : F3.a2 = m168_natF 42 := by
    dsimp only [F3, m168_richardsBiquad]; rw [hpm3]; dsimp only [Zs, m168_Zstar]; rw [hNatMul 1 42]
  have hFa1 : F3.a1 = m168_natF 6 := by
    dsimp only [F3, m168_richardsBiquad, Zs, m168_Zstar]; unfold sq
    rw [hNatMul 1 1, hNatMul 3 3, hNatMul 1 9, hNatMul 3 1, hNatMul 1 2, hNatMul 4 2,
        hNatAdd 3 2, ← neg_sub (m168_natF 8) (m168_natF 5), m168_natF_sub_of_add (rfl : 5 + 3 = 8),
        neg_mul, hNatMul 3 3, ← sub_eq_add_neg (m168_natF 9) (m168_natF 9), sub_self, zero_add,
        hNatMul 3 2]
  have hFa0 : F3.a0 = m168_natF 51 := by
    dsimp only [F3, m168_richardsBiquad]; rw [hqm3]; dsimp only [Zs, m168_Zstar]; rw [hNatMul 3 17]
  have hFb2 : F3.b2 = m168_natF 68 := by
    dsimp only [F3, m168_richardsBiquad]; rw [hqm3]; dsimp only [Zs, m168_Zstar]; rw [hNatMul 4 17]
  have hFb1 : F3.b1 = m168_natF 95 := by
    dsimp only [F3, m168_richardsBiquad, Zs, m168_Zstar]; unfold sq
    rw [hNatMul 4 2, hNatMul 3 3, hNatMul 8 9, hNatMul 1 2, hNatMul 3 1,
        hNatAdd 2 8, m168_natF_sub_of_add (rfl : 3 + 7 = 10), hNatMul 7 3, hNatAdd 72 21, hNatAdd 93 2]
  have hFb0 : F3.b0 = m168_natF 84 := by
    dsimp only [F3, m168_richardsBiquad]; rw [hpm3]; dsimp only [Zs, m168_Zstar]; rw [hNatMul 2 42]
  have hF3Reg : m168_IsRegularBiquad F3 := by
    unfold m168_IsRegularBiquad
    refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
    · rw [hFa2, hFa1, hFa0, hFb2, hFb1, hFb0]
      unfold sq
      rw [← h2eq, hNatMul 6 95, hNatMul 42 84, hNatMul 51 68, hNatAdd (42 * 84) (51 * 68),
          ← neg_sub (m168_natF (42 * 84 + 51 * 68)) (m168_natF (6 * 95)),
          m168_natF_sub_of_add (rfl : 6 * 95 + 6426 = 42 * 84 + 51 * 68),
          neg_mul, hNatMul 6426 42,
          hNatMul 6 6, hNatMul 51 42, hNatMul 2 (51 * 42),
          ← neg_sub (m168_natF (2 * (51 * 42))) (m168_natF (6 * 6)),
          m168_natF_sub_of_add (rfl : 6 * 6 + 4248 = 2 * (51 * 42)),
          mul_neg, hNatMul 68 4248, m168_sub_neg_eq_add, ← m168_sub_eq_neg_add,
          m168_natF_sub_of_add (rfl : 6426 * 42 + (158 * 120 + 12) = 68 * 4248),
          m168_natF_add (158 * 120) 12, m168_natF_mul 158 120]
      exact le_of_lt (add_pos (OrderedField.mul_pos (m168_natF_succ_pos 157) (m168_natF_succ_pos 119))
                              (m168_natF_succ_pos 11))
    · rw [hFa2, hFa0, hFb2, hFb0, hNatMul 84 42, hNatMul 68 51,
          m168_natF_sub_of_add (rfl : 68 * 51 + 60 = 84 * 42), hNatMul 60 51,
          m168_natF_mul 60 51]
      exact le_of_lt (OrderedField.mul_pos (m168_natF_succ_pos 59) (m168_natF_succ_pos 50))

  -- Positivity of all small prime/composite constants `<= 199`:
  let p17 : F := m168_natF 17
  let p31 : F := m168_natF 31
  let p49 : F := m168_natF 49
  let p53 : F := m168_natF 53
  let p137 : F := m168_natF 137
  let p199 : F := m168_natF 199
  have hp2 : (0 : F) < m168_natF 2 := m168_natF_succ_pos 1
  have hp3 : (0 : F) < m168_natF 3 := m168_natF_succ_pos 2
  have hp4 : (0 : F) < m168_natF 4 := m168_natF_succ_pos 3
  have hp5 : (0 : F) < m168_natF 5 := m168_natF_succ_pos 4
  have hp7 : (0 : F) < m168_natF 7 := m168_natF_succ_pos 6
  have hp9 : (0 : F) < m168_natF 9 := m168_natF_succ_pos 8
  have hp14 : (0 : F) < m168_natF 14 := m168_natF_succ_pos 13
  have hp17 : (0 : F) < p17 := m168_natF_succ_pos 16
  have hp31 : (0 : F) < p31 := m168_natF_succ_pos 30
  have hp49 : (0 : F) < p49 := m168_natF_succ_pos 48
  have hp53 : (0 : F) < p53 := m168_natF_succ_pos 52
  have hp54 : (0 : F) < m168_natF 54 := m168_natF_succ_pos 53
  have hp84 : (0 : F) < m168_natF 84 := m168_natF_succ_pos 83
  have hp98 : (0 : F) < m168_natF 98 := m168_natF_succ_pos 97
  have hp126 : (0 : F) < m168_natF 126 := m168_natF_succ_pos 125
  have hp137 : (0 : F) < p137 := m168_natF_succ_pos 136
  have hp180 : (0 : F) < m168_natF 180 := m168_natF_succ_pos 179
  have hp196 : (0 : F) < m168_natF 196 := m168_natF_succ_pos 195
  have hp199 : (0 : F) < p199 := m168_natF_succ_pos 198

  have hsq17 : (0 : F) < sq p17 := sq_pos_of_ne_zero (ne_of_gt hp17)
  have hsq49 : (0 : F) < sq p49 := sq_pos_of_ne_zero (ne_of_gt hp49)
  have hsq199 : (0 : F) < sq p199 := sq_pos_of_ne_zero (ne_of_gt hp199)
  have hcu199 : (0 : F) < p199 * sq p199 := OrderedField.mul_pos hp199 hsq199
  have hp53_137 : (0 : F) < p53 * p137 := OrderedField.mul_pos hp53 hp137
  have hDA3Pos : (0 : F) < (p49 * sq p17) * (p53 * p137) :=
    OrderedField.mul_pos (OrderedField.mul_pos hp49 hsq17) hp53_137
  have hDB3Pos : (0 : F) < (m168_natF 2 * sq p49) * (p53 * p137) :=
    OrderedField.mul_pos (OrderedField.mul_pos hp2 hsq49) hp53_137

  refine ⟨⟨hFa2, hFa1, hFa0, hFb2, hFb1, hFb0, hF3Reg⟩,
          ⟨div_pos hp14 hp17, hp4,
           div_pos (OrderedField.mul_pos hp7 hp17) (OrderedField.mul_pos hp3 hp199),
           div_pos (OrderedField.mul_pos hp9 hsq199) (OrderedField.mul_pos hsq17 hp31),
           div_pos (OrderedField.mul_pos hp54 hcu199) hDA3Pos,
           div_pos (OrderedField.mul_pos hp180 hsq199) hDA3Pos,
           div_pos hp17 hp126,
           div_pos (OrderedField.mul_pos hp9 hp49) hsq17,
           div_pos (OrderedField.mul_pos hp84 hp49) (OrderedField.mul_pos hp17 hp199),
           div_pos (OrderedField.mul_pos hp196 hp31) hsq199,
           div_pos (OrderedField.mul_pos hp3 hcu199) hDB3Pos,
           div_pos (OrderedField.mul_pos hsq49 hp53_137) (OrderedField.mul_pos hp5 hsq199)⟩,
          ?_⟩

  -- 3) Bottom-up 12-element branch-law + nodal KCL cascade:
  intro s V1 VM VA2 VA3 VB2 VB3 Iin iLA0 iRA1 iCA2 iRA2 iLA3 iCB0 iRB1 iLB2 iCB3 iRB3 hs
        hLA0 hRA1 hCA2 hRA2 hLA3 hRA3 hkclA1 hkclA2
        hCB0 hRB1 hLB2 hRB2 hCB3 hRB3 hkclB1 hkclB2

  let VA := V1 - VM
  let VA2s := VA2 - VM
  have hDiffSplit : ∀ (a b c : F), (a - b) + (b - c) = a - c := fun a b c => by
    rw [sub_eq_add_neg a b, sub_eq_add_neg b c, add_assoc a (-b) (b + -c),
        ← add_assoc (-b) b (-c), neg_add_cancel, zero_add, ← sub_eq_add_neg a c]
  have hVA_split : V1 - VA2 = VA - VA2s := by
    dsimp only [VA, VA2s]
    rw [sub_eq_add_neg (V1 - VM) (VA2 - VM), neg_sub, sub_eq_add_neg V1 VM, sub_eq_add_neg VM VA2,
        add_assoc V1 (-VM) (VM + -VA2), ← add_assoc (-VM) VM (-VA2), neg_add_cancel, zero_add,
        ← sub_eq_add_neg V1 VA2]
  have hCancelDen : ∀ {d n x y : F}, d ≠ 0 → y = ((n / d) * x) → d * y = n * x := by
    intro d n x y hd hy
    rw [hy, ← mul_assoc d (n / d) x, mul_comm d (n / d), div_mul_cancel n hd]
  have hCancelDenS : ∀ {d n s0 x y : F}, d ≠ 0 → y = (((n / d) * s0) * x) → d * y = (n * s0) * x := by
    intro d n s0 x y hd hy
    rw [hy, ← mul_assoc d _ x, ← mul_assoc d (n / d) s0, mul_comm d (n / d), div_mul_cancel n hd]

  -- Clear denominators on all 12 branch equations without expanding large `m168_natF`!
  have hLA0_c : p17 * VA = (m168_natF 14 * s) * iLA0 :=
    hCancelDenS (ne_of_gt hp17) hLA0
  have hRA1_c : VA - VA2s = m168_natF 4 * iRA1 := by
    rw [← hVA_split, hRA1]
  have hCA2_c : (m168_natF 3 * p199) * iCA2 = ((m168_natF 7 * p17) * s) * VA2s :=
    hCancelDenS (ne_of_gt (OrderedField.mul_pos hp3 hp199)) hCA2
  have hRA2_c : (sq p17 * p31) * VA2s = (m168_natF 9 * sq p199) * iRA2 :=
    hCancelDen (ne_of_gt (OrderedField.mul_pos hsq17 hp31)) hRA2
  have hLA3_c : ((p49 * sq p17) * (p53 * p137)) * (VA2 - VA3) = ((m168_natF 54 * (p199 * sq p199)) * s) * iLA3 :=
    hCancelDenS (ne_of_gt hDA3Pos) hLA3
  have hRA3_c : ((p49 * sq p17) * (p53 * p137)) * (VA3 - VM) = (m168_natF 180 * sq p199) * iLA3 :=
    hCancelDen (ne_of_gt hDA3Pos) hRA3

  have hCB0_c : m168_natF 126 * iCB0 = (p17 * s) * VM :=
    hCancelDenS (ne_of_gt hp126) hCB0
  have hRB1_c : sq p17 * VM = (m168_natF 9 * p49) * iRB1 :=
    hCancelDen (ne_of_gt hsq17) hRB1
  have hLB2_c : (p17 * p199) * (VM - VB2) = ((m168_natF 84 * p49) * s) * iLB2 :=
    hCancelDenS (ne_of_gt (OrderedField.mul_pos hp17 hp199)) hLB2
  have hRB2_c : sq p199 * (VB2 - VB3) = (m168_natF 196 * p31) * iLB2 :=
    hCancelDen (ne_of_gt hsq199) hRB2
  have hCB3_c : ((m168_natF 2 * sq p49) * (p53 * p137)) * iCB3 = ((m168_natF 3 * (p199 * sq p199)) * s) * VB3 :=
    hCancelDenS (ne_of_gt hDB3Pos) hCB3
  have hRB3_c : (m168_natF 5 * sq p199) * VB3 = (sq p49 * (p53 * p137)) * iRB3 :=
    hCancelDen (ne_of_gt (OrderedField.mul_pos hp5 hsq199)) hRB3

  -- Key constant identity `620 + 49 * (53 * 137) = 9 * 199^2` (via C GMP `Nat` kernel `rfl`!):
  have hKey356409 : m168_natF 62 * m168_natF 10 + p49 * (p53 * p137) = m168_natF 9 * sq p199 := by
    dsimp only [p49, p53, p137, p199]; unfold sq
    rw [hNatMul 62 10, hNatMul 53 137, hNatMul 49 (53 * 137), hNatAdd (62 * 10) (49 * (53 * 137)),
        hNatMul 199 199, hNatMul 9 (199 * 199)]

  let p597 : F := m168_natF 597
  have hp597_eq : m168_natF 3 * p199 = p597 := hNatMul 3 199
  have hp597Pos : (0 : F) < p597 := by rw [← hp597_eq]; exact OrderedField.mul_pos hp3 hp199
  let L1 := p597 * s + m168_natF 10
  have hL1Pos : (0 : F) < L1 := add_pos (OrderedField.mul_pos hp597Pos hs) (m168_natF_succ_pos 9)

  -- Stage A Step 1: `((p49 * sq p17) * (p53 * p137)) * VA2s = ((m168_natF 18 * sq p199) * L1) * iLA3`
  have hStepA1 : ((p49 * sq p17) * (p53 * p137)) * VA2s = ((m168_natF 18 * sq p199) * L1) * iLA3 := by
    have hsum : VA2s = (VA2 - VA3) + (VA3 - VM) := (hDiffSplit VA2 VA3 VM).symm
    rw [hsum, mul_add, hLA3_c, hRA3_c, ← add_mul]
    apply congrArg (fun z => z * iLA3)
    dsimp only [L1]
    rw [mul_add (m168_natF 18 * sq p199) (p597 * s) (m168_natF 10),
        ← hp597_eq,
        ← mul_assoc (m168_natF 18 * sq p199) (m168_natF 3 * p199) s,
        mul_mul_mul_comm (m168_natF 18) (sq p199) (m168_natF 3) p199,
        hNatMul 18 3, mul_comm (sq p199) p199,
        mul_comm (m168_natF 18) (sq p199), mul_assoc (sq p199) (m168_natF 18) (m168_natF 10),
        hNatMul 18 10, mul_comm (sq p199) (m168_natF 180)]

  -- Stage A Step 2: `((m168_natF 6 * p199) * L1) * (iRA2 + iLA3) = (sq p17 * (m168_natF 62 * s + p597)) * VA2s`
  have hStepA2 : ((m168_natF 6 * p199) * L1) * (iRA2 + iLA3) =
                 (sq p17 * (m168_natF 62 * s + p597)) * VA2s := by
    have hm1 := congrArg (fun z => (m168_natF 2 * L1) * z) hRA2_c
    dsimp only at hm1
    have hL1_2 : (m168_natF 2 * L1) * ((m168_natF 9 * sq p199) * iRA2) =
                 ((m168_natF 18 * sq p199) * L1) * iRA2 := by
      rw [← mul_assoc (m168_natF 2 * L1) (m168_natF 9 * sq p199) iRA2,
          mul_mul_mul_comm (m168_natF 2) L1 (m168_natF 9) (sq p199),
          hNatMul 2 9, mul_comm L1 (sq p199), ← mul_assoc (m168_natF 18) (sq p199) L1]
    rw [hL1_2] at hm1
    have hsum := m168_add_congr hm1.symm hStepA1.symm
    rw [← mul_add ((m168_natF 18 * sq p199) * L1) iRA2 iLA3] at hsum
    -- Factor `(3 * p199)` out of both sides of `hsum`:
    have hRHS_fact : (m168_natF 2 * L1) * ((sq p17 * p31) * VA2s) + ((p49 * sq p17) * (p53 * p137)) * VA2s =
                     (p597 * (sq p17 * (m168_natF 62 * s + p597))) * VA2s := by
      rw [← mul_assoc (m168_natF 2 * L1) (sq p17 * p31) VA2s, ← add_mul]
      apply congrArg (fun z => z * VA2s)
      have q1 : (m168_natF 2 * L1) * (sq p17 * p31) = sq p17 * (m168_natF 62 * L1) := by
        rw [mul_comm (sq p17) p31, mul_mul_mul_comm (m168_natF 2) L1 p31 (sq p17),
            hNatMul 2 31, mul_comm L1 (sq p17), ← mul_assoc (m168_natF 62) (sq p17) L1,
            mul_comm (m168_natF 62) (sq p17), mul_assoc (sq p17) (m168_natF 62) L1]
      have q2 : (p49 * sq p17) * (p53 * p137) = sq p17 * (p49 * (p53 * p137)) := by
        rw [mul_comm p49 (sq p17), mul_assoc (sq p17) p49 _]
      rw [q1, q2, ← mul_add (sq p17),
          mul_comm p597 (sq p17 * _), mul_assoc (sq p17) _ p597]
      apply congrArg (fun z => sq p17 * z)
      dsimp only [L1]
      rw [mul_add (m168_natF 62) (p597 * s) (m168_natF 10), add_assoc, hKey356409,
          add_mul (m168_natF 62 * s) p597 p597,
          ← mul_assoc (m168_natF 62) p597 s, mul_comm (m168_natF 62) p597,
          mul_assoc p597 (m168_natF 62) s, mul_comm p597 (m168_natF 62 * s),
          ← hp597_eq]
      apply congrArg (fun z => (m168_natF 62 * s) * (m168_natF 3 * p199) + z)
      unfold sq
      rw [mul_mul_mul_comm (m168_natF 3) p199 (m168_natF 3) p199, hNatMul 3 3]
    have hLHS_fact : ((m168_natF 18 * sq p199) * L1) * (iRA2 + iLA3) =
                     p597 * (((m168_natF 6 * p199) * L1) * (iRA2 + iLA3)) := by
      rw [← hp597_eq]
      unfold sq
      rw [← mul_assoc (m168_natF 3 * p199) ((m168_natF 6 * p199) * L1) _,
          ← mul_assoc (m168_natF 3 * p199) (m168_natF 6 * p199) L1,
          mul_mul_mul_comm (m168_natF 3) p199 (m168_natF 6) p199, hNatMul 3 6]
    rw [hLHS_fact, hRHS_fact, mul_assoc p597 (sq p17 * _) VA2s] at hsum
    apply eq_of_mul_right_cancel (ne_of_gt hp597Pos)
    rw [mul_comm _ p597, hsum, mul_comm p597]

  -- Stage A Step 3: `(m168_natF 2 * L1) * iRA1 = (p17 * ((m168_natF 14 * sq s + m168_natF 2 * s) + p17)) * VA2s`
  let Q14 := (m168_natF 14 * sq s + m168_natF 2 * s) + p17
  have hStepA3 : (m168_natF 2 * L1) * iRA1 = (p17 * Q14) * VA2s := by
    have hCA2_s : ((m168_natF 6 * p199) * L1) * iCA2 = (p17 * ((m168_natF 14 * s) * L1)) * VA2s := by
      have hc : (m168_natF 6 * p199) * L1 = (m168_natF 2 * L1) * (m168_natF 3 * p199) := by
        rw [mul_mul_mul_comm (m168_natF 2) L1 (m168_natF 3) p199, hNatMul 2 3, mul_comm L1 p199,
            ← mul_assoc (m168_natF 6) p199 L1]
      rw [hc, mul_assoc (m168_natF 2 * L1) (m168_natF 3 * p199) iCA2, hCA2_c,
          ← mul_assoc (m168_natF 2 * L1) ((m168_natF 7 * p17) * s) VA2s]
      apply congrArg (fun z => z * VA2s)
      rw [mul_comm (m168_natF 7) p17, mul_assoc p17 (m168_natF 7) s,
          mul_comm (m168_natF 2 * L1) (p17 * (m168_natF 7 * s)),
          mul_assoc p17 (m168_natF 7 * s) (m168_natF 2 * L1),
          mul_comm (m168_natF 7 * s) (m168_natF 2 * L1),
          mul_comm (m168_natF 2) L1,
          mul_assoc L1 (m168_natF 2) (m168_natF 7 * s),
          mul_comm L1 _,
          ← mul_assoc (m168_natF 2) (m168_natF 7) s, hNatMul 2 7]
    have hsum := m168_add_congr hCA2_s hStepA2
    have hkcl_r : iRA1 = iCA2 + (iRA2 + iLA3) := by rw [hkclA2, add_assoc]
    rw [← mul_add ((m168_natF 6 * p199) * L1) iCA2 (iRA2 + iLA3), ← hkcl_r] at hsum
    -- Factor `p597 = 3 * p199` out of both sides:
    have hPoly3 : (m168_natF 14 * s) * L1 + p17 * (m168_natF 62 * s + p597) = p597 * Q14 := by
      dsimp only [L1, Q14, p597, p17]
      let L_u := m168_uAdd (m168_uMul (m168_uMul (m168_uConst 14) m168_uVar)
                                      (m168_uAdd (m168_uMul (m168_uConst 597) m168_uVar) (m168_uConst 10)))
                           (m168_uMul (m168_uConst 17) (m168_uAdd (m168_uMul (m168_uConst 62) m168_uVar) (m168_uConst 597)))
      let R_u := m168_uMul (m168_uConst 597)
                           (m168_uAdd (m168_uAdd (m168_uMul (m168_uConst 14) (m168_uMul m168_uVar m168_uVar))
                                                 (m168_uMul (m168_uConst 2) m168_uVar))
                                      (m168_uConst 17))
      have hL : (m168_natF 14 * s) * (m168_natF 597 * s + m168_natF 10) +
                m168_natF 17 * (m168_natF 62 * s + m168_natF 597) = m168_uEval L_u s := by
        dsimp only [L_u]
        repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
      have hR : m168_natF 597 * ((m168_natF 14 * sq s + m168_natF 2 * s) + m168_natF 17) = m168_uEval R_u s := by
        unfold sq; dsimp only [R_u]
        repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
      rw [hL, hR]; exact m168_uEval_eqB s rfl
    have hRHS : (p17 * ((m168_natF 14 * s) * L1)) * VA2s + (sq p17 * (m168_natF 62 * s + p597)) * VA2s =
                p597 * ((p17 * Q14) * VA2s) := by
      unfold sq
      rw [← add_mul, mul_assoc p17 p17 _, ← mul_add p17, hPoly3,
          ← mul_assoc p17 p597 Q14, mul_comm p17 p597, mul_assoc p597 p17 Q14, mul_assoc p597 (p17 * Q14) VA2s]
    have hLHS : ((m168_natF 6 * p199) * L1) * iRA1 = p597 * ((m168_natF 2 * L1) * iRA1) := by
      rw [← hp597_eq, ← mul_assoc (m168_natF 3 * p199) (m168_natF 2 * L1) iRA1,
          ← mul_assoc (m168_natF 3 * p199) (m168_natF 2) L1,
          mul_comm (m168_natF 3) p199, mul_assoc p199 (m168_natF 3) (m168_natF 2),
          hNatMul 3 2, mul_comm p199 (m168_natF 6)]
    rw [hLHS, hRHS] at hsum
    apply eq_of_mul_right_cancel (ne_of_gt hp597Pos)
    rw [mul_comm _ p597, hsum, mul_comm p597]

  -- Stage A Step 4 & 5: `(p17 * (s + 3) * biquadDen Zs s) * VA = (s * Q68) * Iin`
  let Q68 := (m168_natF 68 * sq s + m168_natF 95 * s) + m168_natF 84
  have hStepA4 : (m168_natF 14 * Q68) * iRA1 = (p17 * Q14) * VA := by
    have hVA2s_eq : VA2s = VA - m168_natF 4 * iRA1 := by
      calc VA2s
        _ = VA - (VA - VA2s) := by
            rw [sub_eq_add_neg VA (VA - VA2s), neg_sub, sub_eq_add_neg VA2s VA,
                add_comm VA2s (-VA), ← add_assoc VA (-VA) VA2s, add_neg_cancel, zero_add]
        _ = VA - m168_natF 4 * iRA1 := by rw [hRA1_c]
    rw [hVA2s_eq, mul_sub] at hStepA3
    have ha := congrArg (fun z => z + (p17 * Q14) * (m168_natF 4 * iRA1)) hStepA3
    dsimp only at ha
    rw [sub_add_cancel, ← mul_assoc (p17 * Q14) (m168_natF 4) iRA1, ← add_mul] at ha
    have hPoly4 : m168_natF 2 * L1 + (p17 * Q14) * m168_natF 4 = m168_natF 14 * Q68 := by
      dsimp only [L1, Q14, Q68, p597, p17]
      let L_u := m168_uAdd (m168_uMul (m168_uConst 2) (m168_uAdd (m168_uMul (m168_uConst 597) m168_uVar) (m168_uConst 10)))
                           (m168_uMul (m168_uMul (m168_uConst 17)
                                                 (m168_uAdd (m168_uAdd (m168_uMul (m168_uConst 14) (m168_uMul m168_uVar m168_uVar))
                                                                       (m168_uMul (m168_uConst 2) m168_uVar))
                                                            (m168_uConst 17)))
                                      (m168_uConst 4))
      let R_u := m168_uMul (m168_uConst 14)
                           (m168_uAdd (m168_uAdd (m168_uMul (m168_uConst 68) (m168_uMul m168_uVar m168_uVar))
                                                 (m168_uMul (m168_uConst 95) m168_uVar))
                                      (m168_uConst 84))
      have hL : m168_natF 2 * (m168_natF 597 * s + m168_natF 10) +
                (m168_natF 17 * ((m168_natF 14 * sq s + m168_natF 2 * s) + m168_natF 17)) * m168_natF 4 =
                m168_uEval L_u s := by
        unfold sq; dsimp only [L_u]
        repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
      have hR : m168_natF 14 * ((m168_natF 68 * sq s + m168_natF 95 * s) + m168_natF 84) = m168_uEval R_u s := by
        unfold sq; dsimp only [R_u]
        repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
      rw [hL, hR]; exact m168_uEval_eqB s rfl
    rw [hPoly4] at ha
    exact ha

  let D_common := (p17 * (s + m168_natF 3)) * m168_biquadDen Zs s
  have hStepA5 : D_common * VA = (s * Q68) * Iin := by
    have h1 : (m168_natF 14 * (s * Q68)) * Iin =
              (Q68 * (p17 * VA)) + (s * ((p17 * Q14) * VA)) := by
      rw [hkclA1, mul_add]
      have p1 : (m168_natF 14 * (s * Q68)) * iLA0 = Q68 * (p17 * VA) := by
        rw [← mul_assoc (m168_natF 14) s Q68, mul_comm (m168_natF 14 * s) Q68,
            mul_assoc Q68 (m168_natF 14 * s) iLA0, ← hLA0_c]
      have p2 : (m168_natF 14 * (s * Q68)) * iRA1 = s * ((p17 * Q14) * VA) := by
        rw [mul_comm s Q68, ← mul_assoc (m168_natF 14) Q68 s, mul_comm (m168_natF 14 * Q68) s,
            mul_assoc s (m168_natF 14 * Q68) iRA1, hStepA4]
      rw [p1, p2]
    have hRHS : (Q68 * (p17 * VA)) + (s * ((p17 * Q14) * VA)) = m168_natF 14 * (D_common * VA) := by
      rw [← mul_assoc Q68 p17 VA, ← mul_assoc s (p17 * Q14) VA, ← add_mul, ← mul_assoc (m168_natF 14) D_common VA]
      apply congrArg (fun z => z * VA)
      dsimp only [D_common, Q68, Q14, p17, m168_biquadDen, Zs, m168_Zstar]
      let L_u := m168_uAdd (m168_uMul (m168_uAdd (m168_uAdd (m168_uMul (m168_uConst 68) (m168_uMul m168_uVar m168_uVar))
                                                            (m168_uMul (m168_uConst 95) m168_uVar))
                                                 (m168_uConst 84))
                                      (m168_uConst 17))
                           (m168_uMul m168_uVar
                                      (m168_uMul (m168_uConst 17)
                                                 (m168_uAdd (m168_uAdd (m168_uMul (m168_uConst 14) (m168_uMul m168_uVar m168_uVar))
                                                                       (m168_uMul (m168_uConst 2) m168_uVar))
                                                            (m168_uConst 17))))
      let R_u := m168_uMul (m168_uConst 14)
                           (m168_uMul (m168_uMul (m168_uConst 17) (m168_uAdd m168_uVar (m168_uConst 3)))
                                      (m168_uAdd (m168_uAdd (m168_uMul (m168_uConst 1) (m168_uMul m168_uVar m168_uVar))
                                                            (m168_uMul (m168_uConst 2) m168_uVar))
                                                 (m168_uConst 2)))
      have hL : ((m168_natF 68 * sq s + m168_natF 95 * s) + m168_natF 84) * m168_natF 17 +
                s * (m168_natF 17 * ((m168_natF 14 * sq s + m168_natF 2 * s) + m168_natF 17)) =
                m168_uEval L_u s := by
        unfold sq; dsimp only [L_u]
        repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
      have hR : m168_natF 14 * ((m168_natF 17 * (s + m168_natF 3)) *
                  ((m168_natF 1 * sq s + m168_natF 2 * s) + m168_natF 2)) = m168_uEval R_u s := by
        unfold sq; dsimp only [R_u]
        repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
      rw [hL, hR]; exact m168_uEval_eqB s rfl
    rw [hRHS, mul_assoc (m168_natF 14) (s * Q68) Iin] at h1
    apply eq_of_mul_right_cancel (ne_of_gt hp14)
    rw [mul_comm _ (m168_natF 14), ← h1, mul_comm (m168_natF 14)]

  -- Stage B Step 1: `((m168_natF 2 * sq p49) * (p53 * p137)) * iLB2 = (sq p199 * L1) * VB3`
  have hStepB1 : ((m168_natF 2 * sq p49) * (p53 * p137)) * iLB2 = (sq p199 * L1) * VB3 := by
    rw [hkclB2, mul_add, hCB3_c]
    have hRB3_2 : ((m168_natF 2 * sq p49) * (p53 * p137)) * iRB3 = (m168_natF 10 * sq p199) * VB3 := by
      have hm := congrArg (fun z => m168_natF 2 * z) hRB3_c.symm
      dsimp only at hm
      rw [← mul_assoc (m168_natF 2) (sq p49 * (p53 * p137)) iRB3,
          ← mul_assoc (m168_natF 2) (m168_natF 5 * sq p199) VB3,
          ← mul_assoc (m168_natF 2) (m168_natF 5) (sq p199), hNatMul 2 5] at hm
      rw [← mul_assoc (m168_natF 2) (sq p49) (p53 * p137)] at hm
      exact hm
    rw [hRB3_2, ← add_mul]
    apply congrArg (fun z => z * VB3)
    dsimp only [L1]
    rw [mul_add (sq p199) (p597 * s) (m168_natF 10), ← hp597_eq,
        ← mul_assoc (sq p199) (m168_natF 3 * p199) s,
        mul_comm (sq p199) (m168_natF 3 * p199), mul_assoc (m168_natF 3) p199 (sq p199),
        mul_comm (sq p199) (m168_natF 10)]

  -- Stage B Step 2: `(p199 * L1) * VB2 = ((m168_natF 6 * p49) * (m168_natF 62 * s + p597)) * iLB2`
  have hStepB2 : (p199 * L1) * VB2 = ((m168_natF 6 * p49) * (m168_natF 62 * s + p597)) * iLB2 := by
    have hVB2_split : VB2 = (VB2 - VB3) + VB3 := by
      rw [sub_add_cancel]
    have hm := congrArg (fun z => L1 * z) hRB2_c
    dsimp only at hm
    rw [← mul_assoc L1 (sq p199) (VB2 - VB3), mul_comm L1 (sq p199)] at hm
    have hsum := m168_add_congr hm hStepB1.symm
    rw [← mul_add (sq p199 * L1) (VB2 - VB3) VB3, ← hVB2_split] at hsum
    have hRHS : L1 * ((m168_natF 196 * p31) * iLB2) + ((m168_natF 2 * sq p49) * (p53 * p137)) * iLB2 =
                p199 * (((m168_natF 6 * p49) * (m168_natF 62 * s + p597)) * iLB2) := by
      rw [← mul_assoc L1 (m168_natF 196 * p31) iLB2, ← add_mul,
          ← mul_assoc p199 ((m168_natF 6 * p49) * _) iLB2]
      apply congrArg (fun z => z * iLB2)
      have q1 : L1 * (m168_natF 196 * p31) = (m168_natF 2 * p49) * (m168_natF 62 * L1) := by
        have h196 : (m168_natF 196 : F) = (m168_natF 2 * p49) * m168_natF 2 := by
          dsimp only [p49]; rw [hNatMul 2 49, hNatMul (2 * 49) 2]
        rw [h196, mul_assoc (m168_natF 2 * p49) (m168_natF 2) p31, hNatMul 2 31,
            mul_comm L1 _, mul_assoc (m168_natF 2 * p49) (m168_natF 62) L1]
      have q2 : (m168_natF 2 * sq p49) * (p53 * p137) = (m168_natF 2 * p49) * (p49 * (p53 * p137)) := by
        unfold sq; rw [← mul_assoc (m168_natF 2) p49 p49, mul_assoc (m168_natF 2 * p49) p49 _]
      rw [q1, q2, ← mul_add (m168_natF 2 * p49)]
      have q3 : p199 * ((m168_natF 6 * p49) * (m168_natF 62 * s + p597)) =
                (m168_natF 2 * p49) * (p597 * (m168_natF 62 * s + p597)) := by
        have h6 : (m168_natF 6 : F) = m168_natF 2 * m168_natF 3 := (hNatMul 2 3).symm
        rw [h6, mul_assoc (m168_natF 2) (m168_natF 3) p49, mul_comm (m168_natF 3) p49,
            ← mul_assoc (m168_natF 2) p49 (m168_natF 3),
            ← mul_assoc p199 _ _, ← mul_assoc p199 (m168_natF 2 * p49) (m168_natF 3),
            mul_comm p199 (m168_natF 2 * p49), mul_assoc (m168_natF 2 * p49) p199 (m168_natF 3),
            mul_comm p199 (m168_natF 3), hp597_eq, mul_assoc (m168_natF 2 * p49) p597 _]
      rw [q3]
      apply congrArg (fun z => (m168_natF 2 * p49) * z)
      dsimp only [L1]
      rw [mul_add (m168_natF 62) (p597 * s) (m168_natF 10), add_assoc, hKey356409,
          mul_add p597 (m168_natF 62 * s) p597,
          ← mul_assoc (m168_natF 62) p597 s, mul_comm (m168_natF 62) p597, mul_assoc p597 (m168_natF 62) s]
      apply congrArg (fun z => p597 * (m168_natF 62 * s) + z)
      rw [← hp597_eq]; unfold sq
      rw [mul_mul_mul_comm (m168_natF 3) p199 (m168_natF 3) p199, hNatMul 3 3]
    have hLHS : (sq p199 * L1) * VB2 = p199 * ((p199 * L1) * VB2) := by
      unfold sq; rw [mul_assoc p199 p199 L1, mul_assoc p199 (p199 * L1) VB2]
    rw [hLHS, hRHS] at hsum
    apply eq_of_mul_right_cancel (ne_of_gt hp199)
    rw [mul_comm _ p199, hsum, mul_comm p199]

  -- Stage B Step 3: `(p17 * L1) * VM = ((m168_natF 18 * p49) * Q14) * iLB2`
  have hStepB3 : (p17 * L1) * VM = ((m168_natF 18 * p49) * Q14) * iLB2 := by
    have hVM_split : VM = (VM - VB2) + VB2 := by rw [sub_add_cancel]
    have hm1 := congrArg (fun z => L1 * z) hLB2_c
    dsimp only at hm1
    have hm2 := congrArg (fun z => p17 * z) hStepB2
    dsimp only at hm2
    have h1 : L1 * ((p17 * p199) * (VM - VB2)) + p17 * ((p199 * L1) * VB2) =
              p199 * ((p17 * L1) * VM) := by
      have c1 : L1 * ((p17 * p199) * (VM - VB2)) = p199 * ((p17 * L1) * (VM - VB2)) := by
        rw [← mul_assoc L1 (p17 * p199) _, mul_comm L1 (p17 * p199),
            mul_comm p17 p199, mul_assoc p199 p17 L1, mul_assoc p199 (p17 * L1) _]
      have c2 : p17 * ((p199 * L1) * VB2) = p199 * ((p17 * L1) * VB2) := by
        rw [← mul_assoc p17 (p199 * L1) VB2, ← mul_assoc p17 p199 L1, mul_comm p17 p199,
            mul_assoc p199 p17 L1, mul_assoc p199 (p17 * L1) VB2]
      rw [c1, c2, ← mul_add p199, ← mul_add (p17 * L1), ← hVM_split]
    have hsum := m168_add_congr hm1 hm2
    rw [h1] at hsum
    have hPoly3 : (m168_natF 14 * s) * L1 + p17 * (m168_natF 62 * s + p597) = p597 * Q14 := by
      dsimp only [L1, Q14, p597, p17]
      let L_u := m168_uAdd (m168_uMul (m168_uMul (m168_uConst 14) m168_uVar)
                                      (m168_uAdd (m168_uMul (m168_uConst 597) m168_uVar) (m168_uConst 10)))
                           (m168_uMul (m168_uConst 17) (m168_uAdd (m168_uMul (m168_uConst 62) m168_uVar) (m168_uConst 597)))
      let R_u := m168_uMul (m168_uConst 597)
                           (m168_uAdd (m168_uAdd (m168_uMul (m168_uConst 14) (m168_uMul m168_uVar m168_uVar))
                                                 (m168_uMul (m168_uConst 2) m168_uVar))
                                      (m168_uConst 17))
      have hL : (m168_natF 14 * s) * (m168_natF 597 * s + m168_natF 10) +
                m168_natF 17 * (m168_natF 62 * s + m168_natF 597) = m168_uEval L_u s := by
        dsimp only [L_u]
        repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
      have hR : m168_natF 597 * ((m168_natF 14 * sq s + m168_natF 2 * s) + m168_natF 17) = m168_uEval R_u s := by
        unfold sq; dsimp only [R_u]
        repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
      rw [hL, hR]; exact m168_uEval_eqB s rfl
    have hRHS : L1 * (((m168_natF 84 * p49) * s) * iLB2) + p17 * (((m168_natF 6 * p49) * (m168_natF 62 * s + p597)) * iLB2) =
                p199 * (((m168_natF 18 * p49) * Q14) * iLB2) := by
      rw [← mul_assoc L1 _ iLB2, ← mul_assoc p17 _ iLB2, ← add_mul,
          ← mul_assoc p199 _ iLB2]
      apply congrArg (fun z => z * iLB2)
      have r1 : L1 * ((m168_natF 84 * p49) * s) = (m168_natF 6 * p49) * ((m168_natF 14 * s) * L1) := by
        have h84 : (m168_natF 84 : F) = m168_natF 6 * m168_natF 14 := (hNatMul 6 14).symm
        rw [h84, mul_assoc (m168_natF 6) (m168_natF 14) p49, mul_comm (m168_natF 14) p49,
            ← mul_assoc (m168_natF 6) p49 (m168_natF 14),
            mul_assoc (m168_natF 6 * p49) (m168_natF 14) s,
            mul_comm L1 _, mul_assoc (m168_natF 6 * p49) (m168_natF 14 * s) L1]
      have r2 : p17 * ((m168_natF 6 * p49) * (m168_natF 62 * s + p597)) =
                (m168_natF 6 * p49) * (p17 * (m168_natF 62 * s + p597)) := by
        rw [← mul_assoc p17 (m168_natF 6 * p49) _, mul_comm p17 (m168_natF 6 * p49), mul_assoc]
      rw [r1, r2, ← mul_add (m168_natF 6 * p49), hPoly3, ← hp597_eq,
          ← mul_assoc (m168_natF 6 * p49) (m168_natF 3 * p199) Q14,
          mul_comm (m168_natF 3) p199,
          ← mul_assoc (m168_natF 6 * p49) p199 (m168_natF 3),
          mul_comm (m168_natF 6 * p49) p199, mul_assoc p199 (m168_natF 6 * p49) (m168_natF 3),
          mul_comm (m168_natF 6) p49, mul_assoc p49 (m168_natF 6) (m168_natF 3), hNatMul 6 3,
          mul_comm p49 (m168_natF 18), mul_assoc p199 (m168_natF 18 * p49) Q14]
    rw [hRHS] at hsum
    apply eq_of_mul_right_cancel (ne_of_gt hp199)
    rw [mul_comm _ p199, hsum, mul_comm p199]

  -- Stage B Step 5: `D_common * VM = (m168_natF 9 * Q14) * Iin`
  have hStepB5 : D_common * VM = (m168_natF 9 * Q14) * Iin := by
    have h882_eq : m168_natF 18 * p49 = m168_natF 882 := by dsimp only [p49]; exact hNatMul 18 49
    rw [h882_eq] at hStepB3
    have hCB0_882 : m168_natF 882 * iCB0 = (m168_natF 119 * s) * VM := by
      have h882 : (m168_natF 882 : F) = m168_natF 7 * m168_natF 126 := (hNatMul 7 126).symm
      rw [h882, mul_assoc (m168_natF 7) (m168_natF 126) iCB0, hCB0_c,
          ← mul_assoc (m168_natF 7) (p17 * s) VM, ← mul_assoc (m168_natF 7) p17 s]
      dsimp only [p17]; rw [hNatMul 7 17]
    have hRB1_882 : m168_natF 882 * iRB1 = m168_natF 578 * VM := by
      have h882 : (m168_natF 882 : F) = m168_natF 2 * (m168_natF 9 * p49) := by
        dsimp only [p49]; rw [hNatMul 9 49, hNatMul 2 (9 * 49)]
      rw [h882, mul_assoc (m168_natF 2) (m168_natF 9 * p49) iRB1, ← hRB1_c,
          ← mul_assoc (m168_natF 2) (sq p17) VM]
      dsimp only [p17]; unfold sq; rw [hNatMul 17 17, hNatMul 2 (17 * 17)]
    have h1 : (m168_natF 882 * Q14) * Iin =
              (Q14 * ((m168_natF 119 * s + m168_natF 578) * VM)) + ((p17 * L1) * VM) := by
      rw [hkclB1, mul_add, mul_add]
      have p1 : (m168_natF 882 * Q14) * iCB0 = Q14 * ((m168_natF 119 * s) * VM) := by
        rw [mul_comm (m168_natF 882) Q14, mul_assoc Q14 (m168_natF 882) iCB0, hCB0_882]
      have p2 : (m168_natF 882 * Q14) * iRB1 = Q14 * (m168_natF 578 * VM) := by
        rw [mul_comm (m168_natF 882) Q14, mul_assoc Q14 (m168_natF 882) iRB1, hRB1_882]
      rw [p1, p2, ← hStepB3, ← mul_add Q14, ← add_mul]
    have hRHS : (Q14 * ((m168_natF 119 * s + m168_natF 578) * VM)) + ((p17 * L1) * VM) =
                m168_natF 98 * (D_common * VM) := by
      rw [← mul_assoc Q14 _ VM, ← add_mul, ← mul_assoc (m168_natF 98) D_common VM]
      apply congrArg (fun z => z * VM)
      dsimp only [D_common, Q14, L1, p597, p17, m168_biquadDen, Zs, m168_Zstar]
      let L_u := m168_uAdd (m168_uMul (m168_uAdd (m168_uAdd (m168_uMul (m168_uConst 14) (m168_uMul m168_uVar m168_uVar))
                                                            (m168_uMul (m168_uConst 2) m168_uVar))
                                                 (m168_uConst 17))
                                      (m168_uAdd (m168_uMul (m168_uConst 119) m168_uVar) (m168_uConst 578)))
                           (m168_uMul (m168_uConst 17) (m168_uAdd (m168_uMul (m168_uConst 597) m168_uVar) (m168_uConst 10)))
      let R_u := m168_uMul (m168_uConst 98)
                           (m168_uMul (m168_uMul (m168_uConst 17) (m168_uAdd m168_uVar (m168_uConst 3)))
                                      (m168_uAdd (m168_uAdd (m168_uMul (m168_uConst 1) (m168_uMul m168_uVar m168_uVar))
                                                            (m168_uMul (m168_uConst 2) m168_uVar))
                                                 (m168_uConst 2)))
      have hL : ((m168_natF 14 * sq s + m168_natF 2 * s) + m168_natF 17) * (m168_natF 119 * s + m168_natF 578) +
                m168_natF 17 * (m168_natF 597 * s + m168_natF 10) = m168_uEval L_u s := by
        unfold sq; dsimp only [L_u]
        repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
      have hR : m168_natF 98 * ((m168_natF 17 * (s + m168_natF 3)) *
                  ((m168_natF 1 * sq s + m168_natF 2 * s) + m168_natF 2)) = m168_uEval R_u s := by
        unfold sq; dsimp only [R_u]
        repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
      rw [hL, hR]; exact m168_uEval_eqB s rfl
    have h882_98 : (m168_natF 882 : F) = m168_natF 98 * m168_natF 9 := (hNatMul 98 9).symm
    rw [hRHS, h882_98, mul_assoc (m168_natF 98) (m168_natF 9) Q14,
        mul_assoc (m168_natF 98) (m168_natF 9 * Q14) Iin] at h1
    apply eq_of_mul_right_cancel (ne_of_gt hp98)
    rw [mul_comm _ (m168_natF 98), ← h1, mul_comm (m168_natF 98)]

  -- Final Series Sum (`V1 = VA + VM`) and McMillan `(17 * (s + 3)) > 0` cancellation:
  have hV1_sum : V1 = VA + VM := by dsimp only [VA]; exact (sub_add_cancel V1 VM).symm
  have hSumFull : D_common * V1 = (s * Q68 + m168_natF 9 * Q14) * Iin := by
    rw [hV1_sum, mul_add, hStepA5, hStepB5, ← add_mul]
  have hNumFact : s * Q68 + m168_natF 9 * Q14 = (p17 * (s + m168_natF 3)) * m168_biquadNum Zs s := by
    dsimp only [Q68, Q14, p17, m168_biquadNum, Zs, m168_Zstar]
    let L_u := m168_uAdd (m168_uMul m168_uVar
                                    (m168_uAdd (m168_uAdd (m168_uMul (m168_uConst 68) (m168_uMul m168_uVar m168_uVar))
                                                          (m168_uMul (m168_uConst 95) m168_uVar))
                                               (m168_uConst 84)))
                         (m168_uMul (m168_uConst 9)
                                    (m168_uAdd (m168_uAdd (m168_uMul (m168_uConst 14) (m168_uMul m168_uVar m168_uVar))
                                                          (m168_uMul (m168_uConst 2) m168_uVar))
                                               (m168_uConst 17)))
    let R_u := m168_uMul (m168_uMul (m168_uConst 17) (m168_uAdd m168_uVar (m168_uConst 3)))
                         (m168_uAdd (m168_uAdd (m168_uMul (m168_uConst 4) (m168_uMul m168_uVar m168_uVar))
                                               (m168_uMul (m168_uConst 1) m168_uVar))
                                    (m168_uConst 3))
    have hL : s * ((m168_natF 68 * sq s + m168_natF 95 * s) + m168_natF 84) +
              m168_natF 9 * ((m168_natF 14 * sq s + m168_natF 2 * s) + m168_natF 17) =
              m168_uEval L_u s := by
      unfold sq; dsimp only [L_u]
      repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
    have hR : (m168_natF 17 * (s + m168_natF 3)) *
                ((m168_natF 4 * sq s + m168_natF 1 * s) + m168_natF 3) = m168_uEval R_u s := by
      unfold sq; dsimp only [R_u]
      repeat (first | rw [m168_uEval_sub] | rw [m168_uEval_add] | rw [m168_uEval_mul] | rw [m168_uEval_const] | rw [m168_uEval_var])
    rw [hL, hR]; exact m168_uEval_eqB s rfl
  rw [hNumFact] at hSumFull
  dsimp only [D_common] at hSumFull
  have hCancelPos : (0 : F) < p17 * (s + m168_natF 3) :=
    OrderedField.mul_pos hp17 (add_pos hs hp3)
  have hMain : m168_biquadDen Zs s * V1 = m168_biquadNum Zs s * Iin := by
    apply eq_of_mul_right_cancel (ne_of_gt hCancelPos)
    rw [mul_comm (m168_biquadDen Zs s * V1) _, ← mul_assoc, hSumFull,
        mul_assoc, mul_comm (p17 * (s + m168_natF 3))]
  refine ⟨hMain, fun hI => ?_⟩
  have hDenZPos : (0 : F) < m168_biquadDen Zs s := by
    dsimp only [m168_biquadDen, Zs, m168_Zstar]
    exact add_pos (add_pos (OrderedField.mul_pos (m168_natF_succ_pos 0) (sq_pos_of_ne_zero (ne_of_gt hs)))
                           (OrderedField.mul_pos hp2 hs)) hp2
  unfold m168_biquadEval
  exact m168_div_eq_of_den_mul hDenZPos hI hMain

end M168GaloisReichertRefutationRationalRichardsModule
