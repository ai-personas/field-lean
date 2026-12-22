/-! ## Module 39: Emergent Discrete Johnson-Nyquist Fluctuation-Dissipation Theorem, Exact Step-Size-Invariant Langevin Equipartition, & Two-Temperature Stochastic Radiative Second Law -/

section FluctuationDissipationAndEquipartitionModule

variable {F : Type u} [OrderedField F]

/-- Constructive finite probability ensemble over `Fin Omega` on any `OrderedField F`
    (zero measure-theory imports, zero assumed Fluctuation-Dissipation axioms, zero `Classical.choice`). -/
structure EnsembleSpace (F : Type u) [OrderedField F] (Omega : Nat) where
  p       : Fin Omega → F
  nonneg  : ∀ s : Fin Omega, (0 : F) ≤ p s
  sum_one : finSum Omega p = 1

/-- Constructive finite-ensemble expectation operator:
    `ensExpect p X = ∑_{s < Omega} p(s) · X(s)`. -/
def ensExpect {Omega : Nat} (p : Fin Omega → F) (X : Fin Omega → F) : F :=
  finSum Omega (fun s => p s * X s)

/-- Constructive finite-ensemble variance operator:
    `ensVar p X = E[(X - E[X])²]`. -/
def ensVar {Omega : Nat} (p : Fin Omega → F) (X : Fin Omega → F) : F :=
  ensExpect p (fun s => sq (X s - ensExpect p X))

/-- Constructive finite-ensemble covariance operator:
    `ensCov p X Y = E[(X - E[X]) · (Y - E[Y])]`. -/
def ensCov {Omega : Nat} (p : Fin Omega → F) (X Y : Fin Omega → F) : F :=
  ensExpect p (fun s => (X s - ensExpect p X) * (Y s - ensExpect p Y))

/-- Concrete two-point Rademacher coin-flip uniform weight `p(0) = 1/2, p(1) = 1/2` on `Fin 2`. -/
def rademacherProb : Fin 2 → F :=
  fun _ => (1 : F) / 2

/-- Concrete two-point Rademacher thermal fluctuation `ξ(0) = +σ, ξ(1) = -σ` on `Fin 2`. -/
def rademacherNoise (sigma : F) (s : Fin 2) : F :=
  if s.val = 0 then sigma else -sigma

/-- Concrete four-point product Rademacher uniform weight `p(s) = 1/4` on `Fin 4`. -/
def rademacherPairProb : Fin 4 → F :=
  fun _ => (1 : F) / 4

/-- First independent Rademacher thermal noise channel `( +σ₁, +σ₁, -σ₁, -σ₁ )` on `Fin 4`. -/
def rademacherPairNoise1 (sigma1 : F) (s : Fin 4) : F :=
  if s.val = 0 then sigma1 else if s.val = 1 then sigma1 else -sigma1

/-- Second independent Rademacher thermal noise channel `( +σ₂, -σ₂, +σ₂, -σ₂ )` on `Fin 4`. -/
def rademacherPairNoise2 (sigma2 : F) (s : Fin 4) : F :=
  if s.val = 0 then sigma2 else if s.val = 2 then sigma2 else -sigma2

/-- Constructive natural-number power `a^k` in `OrderedField F` for multi-step Langevin contraction. -/
def m39_powF (a : F) : Nat → F
  | 0 => 1
  | k + 1 => m39_powF a k * a

/-! ### Local Field & Finite-Sum Algebraic Helpers (`m39_` prefixed) -/

private theorem m39_two_mul (a : F) : 2 * a = a + a := by
  show (1 + 1) * a = a + a
  rw [add_mul, one_mul]

private theorem m39_mul_two (a : F) : a * 2 = a + a := by
  rw [mul_comm, m39_two_mul]

private theorem m39_four_eq_two_mul_two : (4 : F) = 2 * 2 := by
  show (1 + 1) + (1 + 1) = (1 + 1) * 2
  rw [add_mul, one_mul]
  rfl

private theorem m39_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m39_zero_div (a : F) : (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m39_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem m39_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private theorem m39_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem m39_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m39_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  apply eq_of_mul_right_cancel (mul_ne_zero ha hb)
  calc inv (a * b) * (a * b)
    _ = 1 := inv_mul_cancel (mul_ne_zero ha hb)
    _ = 1 * 1 := (mul_one 1).symm
    _ = (inv a * a) * (inv b * b) := by rw [inv_mul_cancel ha, inv_mul_cancel hb]
    _ = (inv a * inv b) * (a * b) := mul_mul_mul_comm (inv a) a (inv b) b

private theorem m39_div_mul_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv a b, div_eq_mul_inv c d, div_eq_mul_inv (a * c) (b * d),
      m39_inv_mul hb hd, mul_mul_mul_comm]

private theorem m39_sq_div {a b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  unfold sq
  exact m39_div_mul_div hb hb

private theorem m39_sq_neg (a : F) : sq (-a) = sq a := by
  unfold sq
  exact neg_mul_neg a a

private theorem m39_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m39_sq_zero : sq (0 : F) = 0 := by
  unfold sq
  exact mul_zero 0

private theorem m39_eq_of_mul_left_cancel {a b k : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, mul_comm b k]
  exact h

theorem m39_mul_eq_zero_iff_right {k x : F} (hk : k ≠ 0) : k * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply m39_eq_of_mul_left_cancel hk
    rw [h, mul_zero]
  · intro h
    rw [h, mul_zero]

private theorem m39_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m39_nonneg_of_mul_pos_left {k x : F} (hk : (0 : F) < k) (h : (0 : F) ≤ k * x) :
    (0 : F) ≤ x := by
  have h1 : (0 : F) ≤ inv k * (k * x) := mul_nonneg (le_of_lt (inv_pos hk)) h
  rw [← mul_assoc, inv_mul_cancel (ne_of_gt hk), one_mul] at h1
  exact h1

private theorem m39_sq_add (a b : F) : sq (a + b) = (sq a + 2 * (a * b)) + sq b := by
  unfold sq
  calc (a + b) * (a + b)
    _ = (a + b) * a + (a + b) * b := mul_add (a + b) a b
    _ = (a * a + b * a) + (a * b + b * b) := by rw [add_mul, add_mul]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [mul_comm b a]
    _ = ((a * a + a * b) + a * b) + b * b := (add_assoc (a * a + a * b) (a * b) (b * b)).symm
    _ = (a * a + (a * b + a * b)) + b * b := by rw [add_assoc (a * a) (a * b) (a * b)]
    _ = (a * a + 2 * (a * b)) + b * b := by rw [← m39_two_mul (a * b)]

private theorem m39_sq_sub (a b : F) : sq (a - b) = (sq a - 2 * (a * b)) + sq b := by
  calc sq (a - b)
    _ = sq (a + (-b)) := by rw [sub_eq_add_neg]
    _ = (sq a + 2 * (a * (-b))) + sq (-b) := m39_sq_add a (-b)
    _ = (sq a - 2 * (a * b)) + sq b := by
        rw [mul_neg a b, mul_neg 2 (a * b), ← sub_eq_add_neg (sq a) (2 * (a * b)), m39_sq_neg]

private theorem m39_sq_add_sub_sq_sub (a b : F) : sq (a + b) - sq (a - b) = 4 * (a * b) := by
  have h1 : ((sq a + 2 * (a * b)) + sq b) - ((sq a - 2 * (a * b)) + sq b) =
      (sq a + 2 * (a * b)) - (sq a - 2 * (a * b)) := by
    calc ((sq a + 2 * (a * b)) + sq b) - ((sq a - 2 * (a * b)) + sq b)
      _ = (((sq a + 2 * (a * b)) + sq b) - sq b) - (sq a - 2 * (a * b)) := by
          rw [sub_eq_add_neg ((sq a + 2 * (a * b)) + sq b),
              neg_add (sq a - 2 * (a * b)) (sq b),
              add_comm (-(sq a - 2 * (a * b))) (-(sq b)),
              ← add_assoc ((sq a + 2 * (a * b)) + sq b) (-(sq b)) (-(sq a - 2 * (a * b))),
              ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = (sq a + 2 * (a * b)) - (sq a - 2 * (a * b)) := by rw [add_sub_cancel]
  rw [m39_sq_add, m39_sq_sub, h1]
  calc (sq a + 2 * (a * b)) - (sq a - 2 * (a * b))
    _ = (sq a + 2 * (a * b)) + (-(sq a) + 2 * (a * b)) := by
        rw [sub_eq_add_neg (sq a) (2 * (a * b)), sub_eq_add_neg, neg_add, neg_neg]
    _ = (sq a + (-(sq a))) + (2 * (a * b) + 2 * (a * b)) := add_add_add_comm _ _ _ _
    _ = 2 * (a * b) + 2 * (a * b) := by rw [add_neg_cancel, zero_add]
    _ = 4 * (a * b) := by
        rw [← m39_two_mul (2 * (a * b)), ← mul_assoc 2 2 (a * b), ← m39_four_eq_two_mul_two]

theorem m39_sq_sub_add_four_mul (a b : F) : sq (a - b) + 4 * (a * b) = sq (a + b) := by
  rw [← m39_sq_add_sub_sq_sub a b, add_comm (sq (a - b)), sub_add_cancel]

theorem m39_sq_sub_sub_sq_add (a b : F) : sq (a - b) - sq (a + b) = -(4 * (a * b)) := by
  rw [← neg_sub (sq (a + b)) (sq (a - b)), m39_sq_add_sub_sq_sub]

private theorem m39_finSum_mul : ∀ (n : Nat) (f : Fin n → F) (c : F),
    finSum n f * c = finSum n (fun i => f i * c)
  | 0, _, c => zero_mul c
  | n + 1, f, c => by
    show (finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) * c =
         finSum n (fun i => f (castSuccFin i) * c) + f (lastFin n) * c
    rw [add_mul, m39_finSum_mul n]

/-! ### Part 1: Constructive Finite Ensemble Expectation, Variance, Cauchy-Schwarz, & Rademacher Witnesses -/

theorem ensExpect_congr {Omega : Nat} (p : Fin Omega → F) {X Y : Fin Omega → F}
    (h : ∀ s : Fin Omega, X s = Y s) :
    ensExpect p X = ensExpect p Y :=
  finSum_congr (fun s => by rw [h s])

theorem ensExpect_zero {Omega : Nat} (p : Fin Omega → F) :
    ensExpect p (fun _ => (0 : F)) = 0 := by
  unfold ensExpect
  calc finSum Omega (fun s => p s * 0)
    _ = finSum Omega (fun _ => (0 : F)) := finSum_congr (fun s => mul_zero (p s))
    _ = 0 := finSum_zero Omega

theorem ensExpect_const {Omega : Nat} (p : Fin Omega → F) (hp_one : finSum Omega p = 1) (c : F) :
    ensExpect p (fun _ => c) = c := by
  unfold ensExpect
  rw [← m39_finSum_mul Omega p c, hp_one, one_mul]

theorem ensExpect_add {Omega : Nat} (p X Y : Fin Omega → F) :
    ensExpect p (fun s => X s + Y s) = ensExpect p X + ensExpect p Y := by
  unfold ensExpect
  calc finSum Omega (fun s => p s * (X s + Y s))
    _ = finSum Omega (fun s => p s * X s + p s * Y s) :=
        finSum_congr (fun s => mul_add (p s) (X s) (Y s))
    _ = finSum Omega (fun s => p s * X s) + finSum Omega (fun s => p s * Y s) :=
        finSum_add Omega _ _

theorem ensExpect_sub {Omega : Nat} (p X Y : Fin Omega → F) :
    ensExpect p (fun s => X s - Y s) = ensExpect p X - ensExpect p Y := by
  unfold ensExpect
  calc finSum Omega (fun s => p s * (X s - Y s))
    _ = finSum Omega (fun s => p s * X s - p s * Y s) :=
        finSum_congr (fun s => mul_sub (p s) (X s) (Y s))
    _ = finSum Omega (fun s => p s * X s) - finSum Omega (fun s => p s * Y s) :=
        finSum_sub Omega _ _

theorem ensExpect_neg {Omega : Nat} (p X : Fin Omega → F) :
    ensExpect p (fun s => -(X s)) = -(ensExpect p X) := by
  unfold ensExpect
  calc finSum Omega (fun s => p s * (-(X s)))
    _ = finSum Omega (fun s => -(p s * X s)) :=
        finSum_congr (fun s => mul_neg (p s) (X s))
    _ = -(finSum Omega (fun s => p s * X s)) :=
        finSum_neg Omega _

theorem ensExpect_smul {Omega : Nat} (p : Fin Omega → F) (c : F) (X : Fin Omega → F) :
    ensExpect p (fun s => c * X s) = c * ensExpect p X := by
  unfold ensExpect
  rw [mul_finSum]
  exact finSum_congr (fun s => by rw [← mul_assoc (p s) c (X s), mul_comm (p s) c, mul_assoc])

theorem ensExpect_mul_const {Omega : Nat} (p : Fin Omega → F) (X : Fin Omega → F) (c : F) :
    ensExpect p (fun s => X s * c) = ensExpect p X * c := by
  unfold ensExpect
  rw [m39_finSum_mul]
  exact finSum_congr (fun s => (mul_assoc (p s) (X s) c).symm)

theorem ensExpect_div_const {Omega : Nat} (p : Fin Omega → F) (X : Fin Omega → F) (c : F) :
    ensExpect p (fun s => X s / c) = ensExpect p X / c := by
  calc ensExpect p (fun s => X s / c)
    _ = ensExpect p (fun s => X s * inv c) := ensExpect_congr p (fun s => div_eq_mul_inv (X s) c)
    _ = ensExpect p X * inv c := ensExpect_mul_const p X (inv c)
    _ = ensExpect p X / c := (div_eq_mul_inv (ensExpect p X) c).symm

theorem ensExpect_nonneg {Omega : Nat} (p X : Fin Omega → F)
    (hp_nn : ∀ s : Fin Omega, (0 : F) ≤ p s)
    (hX_nn : ∀ s : Fin Omega, (0 : F) ≤ X s) :
    (0 : F) ≤ ensExpect p X :=
  finSum_nonneg Omega (fun s => p s * X s) (fun s => mul_nonneg (hp_nn s) (hX_nn s))

theorem ensExpect_mono {Omega : Nat} (p X Y : Fin Omega → F)
    (hp_nn : ∀ s : Fin Omega, (0 : F) ≤ p s)
    (hXY : ∀ s : Fin Omega, X s ≤ Y s) :
    ensExpect p X ≤ ensExpect p Y := by
  apply hyst_sub_nonneg_iff.mp
  rw [← ensExpect_sub]
  exact ensExpect_nonneg p (fun s => Y s - X s) hp_nn (fun s => hyst_sub_nonneg_iff.mpr (hXY s))

/-- **Theorem 39.1 (`ensExpect_linearity_and_positivity`)**:
    Constructive finite-ensemble expectation satisfies exact scalar-linear combination,
    constant normalization, and order-preserving positivity on `OrderedField F`. -/
theorem ensExpect_linearity_and_positivity {Omega : Nat}
    (E : EnsembleSpace F Omega) (a b c : F) (X Y : Fin Omega → F) :
    (ensExpect E.p (fun s => a * X s + b * Y s) = a * ensExpect E.p X + b * ensExpect E.p Y) ∧
    (ensExpect E.p (fun _ => c) = c) ∧
    ((∀ s : Fin Omega, (0 : F) ≤ X s) → (0 : F) ≤ ensExpect E.p X) := by
  refine ⟨?_, ensExpect_const E.p E.sum_one c, ensExpect_nonneg E.p X E.nonneg⟩
  rw [ensExpect_add, ensExpect_smul, ensExpect_smul]

/-- **Theorem 39.2 (`ensExpect_variance_nonneg_and_decomposition`)**:
    1. Constructive variance non-negativity `0 ≤ E[(X - E[X])²]` under `∀ s, 0 ≤ p s`,
    2. Exact König-Huygens variance identity `E[(X - E[X])²] = E[X²] - (E[X])²` under `finSum Omega p = 1`,
    3. Jensen quadratic inequality `(E[X])² ≤ E[X²]`. -/
theorem ensExpect_variance_nonneg_and_decomposition {Omega : Nat}
    (p X : Fin Omega → F)
    (hp_nn : ∀ s : Fin Omega, (0 : F) ≤ p s)
    (hp_one : finSum Omega p = 1) :
    ((0 : F) ≤ ensExpect p (fun s => sq (X s - ensExpect p X))) ∧
    (ensExpect p (fun s => sq (X s - ensExpect p X)) =
      ensExpect p (fun s => sq (X s)) - sq (ensExpect p X)) ∧
    (sq (ensExpect p X) ≤ ensExpect p (fun s => sq (X s))) := by
  let mu := ensExpect p X
  have h_nn : (0 : F) ≤ ensExpect p (fun s => sq (X s - mu)) :=
    ensExpect_nonneg p (fun s => sq (X s - mu)) hp_nn (fun s => sq_nonneg (X s - mu))
  have h_decomp :
      ensExpect p (fun s => sq (X s - mu)) =
        ensExpect p (fun s => sq (X s)) - sq mu := by
    have h_pt : ∀ s : Fin Omega,
        sq (X s - mu) = (sq (X s) - (2 * mu) * X s) + sq mu := by
      intro s
      rw [m39_sq_sub (X s) mu, mul_comm (X s) mu, mul_assoc 2 mu (X s)]
    rw [ensExpect_congr p h_pt, ensExpect_add, ensExpect_sub,
        ensExpect_smul p (2 * mu) X, ensExpect_const p hp_one (sq mu)]
    show (ensExpect p (fun s => sq (X s)) - (2 * mu) * mu) + sq mu =
         ensExpect p (fun s => sq (X s)) - sq mu
    have h2mu : (2 * mu) * mu = sq mu + sq mu := by
      rw [mul_assoc 2 mu mu, m39_two_mul]
      rfl
    rw [h2mu, sub_eq_add_neg (ensExpect p (fun s => sq (X s))) (sq mu + sq mu),
        neg_add (sq mu) (sq mu),
        add_assoc (ensExpect p (fun s => sq (X s))) (-(sq mu) + -(sq mu)) (sq mu),
        add_assoc (-(sq mu)) (-(sq mu)) (sq mu),
        neg_add_cancel (sq mu), add_zero, ← sub_eq_add_neg]
  have h_jensen : sq mu ≤ ensExpect p (fun s => sq (X s)) := by
    apply hyst_sub_nonneg_iff.mp
    rw [← h_decomp]
    exact h_nn
  exact ⟨h_nn, h_decomp, h_jensen⟩

/-- **Theorem 39.3 (`ensExpect_cauchy_schwarz`)**:
    **Exact Double-Sum Lagrange Identity & Constructive Ensemble Cauchy-Schwarz Inequality**:
    For ANY non-negative ensemble weights `∀ s, 0 ≤ p s` over `OrderedField F` (zero square-roots,
    zero division, zero `Classical.choice`):
    1. `∑_s ∑_t p(s) p(t) (X(s) Y(t) - X(t) Y(s))² = 2 · (E[X²] · E[Y²] - (E[X Y])²)`,
    2. `(E[X Y])² ≤ E[X²] · E[Y²]`,
    3. Under `finSum Omega p = 1`, `(ensCov p X Y)² ≤ ensVar p X · ensVar p Y`. -/
theorem ensExpect_cauchy_schwarz {Omega : Nat}
    (p X Y : Fin Omega → F)
    (hp_nn : ∀ s : Fin Omega, (0 : F) ≤ p s) :
    (finSum Omega (fun s => finSum Omega (fun t =>
      (p s * p t) * sq (X s * Y t - X t * Y s))) =
        2 * (ensExpect p (fun s => sq (X s)) * ensExpect p (fun s => sq (Y s)) -
             sq (ensExpect p (fun s => X s * Y s)))) ∧
    (sq (ensExpect p (fun s => X s * Y s)) ≤
      ensExpect p (fun s => sq (X s)) * ensExpect p (fun s => sq (Y s))) ∧
    (finSum Omega p = 1 → sq (ensCov p X Y) ≤ ensVar p X * ensVar p Y) := by
  have h_lagrange_core : ∀ (U V : Fin Omega → F),
      finSum Omega (fun s => finSum Omega (fun t =>
        (p s * p t) * sq (U s * V t - U t * V s))) =
      2 * (ensExpect p (fun s => sq (U s)) * ensExpect p (fun s => sq (V s)) -
           sq (ensExpect p (fun s => U s * V s))) := by
    intro U V
    have h_inner_pt : ∀ (s t : Fin Omega),
        (p s * p t) * sq (U s * V t - U t * V s) =
          (((p s * sq (U s)) * (p t * sq (V t)) -
            2 * ((p s * (U s * V s)) * (p t * (U t * V t)))) +
           (p s * sq (V s)) * (p t * sq (U t))) := by
      intro s t
      rw [m39_sq_sub (U s * V t) (U t * V s),
          m39_sq_mul (U s) (V t), m39_sq_mul (U t) (V s),
          mul_add (p s * p t), mul_sub (p s * p t)]
      have ht1 : (p s * p t) * (sq (U s) * sq (V t)) =
          (p s * sq (U s)) * (p t * sq (V t)) :=
        mul_mul_mul_comm (p s) (p t) (sq (U s)) (sq (V t))
      have ht3 : (p s * p t) * (sq (U t) * sq (V s)) =
          (p s * sq (V s)) * (p t * sq (U t)) := by
        rw [mul_comm (sq (U t)) (sq (V s))]
        exact mul_mul_mul_comm (p s) (p t) (sq (V s)) (sq (U t))
      have ht2 : (p s * p t) * (2 * ((U s * V t) * (U t * V s))) =
          2 * ((p s * (U s * V s)) * (p t * (U t * V t))) := by
        have h_uv : (U s * V t) * (U t * V s) = (U s * V s) * (U t * V t) := by
          calc (U s * V t) * (U t * V s)
            _ = (U s * V t) * (V s * U t) := by rw [mul_comm (U t) (V s)]
            _ = (U s * V s) * (V t * U t) := mul_mul_mul_comm (U s) (V t) (V s) (U t)
            _ = (U s * V s) * (U t * V t) := by rw [mul_comm (V t) (U t)]
        rw [h_uv, ← mul_assoc (p s * p t) 2, mul_comm (p s * p t) 2, mul_assoc 2 (p s * p t),
            mul_mul_mul_comm (p s) (p t) (U s * V s) (U t * V t)]
      rw [ht1, ht2, ht3]
    have h_outer :
        finSum Omega (fun s => finSum Omega (fun t =>
          (p s * p t) * sq (U s * V t - U t * V s))) =
        ((ensExpect p (fun s => sq (U s)) * ensExpect p (fun s => sq (V s)) -
          2 * sq (ensExpect p (fun s => U s * V s))) +
         ensExpect p (fun s => sq (V s)) * ensExpect p (fun s => sq (U s))) := by
      calc finSum Omega (fun s => finSum Omega (fun t =>
              (p s * p t) * sq (U s * V t - U t * V s)))
        _ = finSum Omega (fun s =>
              ((p s * sq (U s)) * ensExpect p (fun t => sq (V t)) -
               2 * ((p s * (U s * V s)) * ensExpect p (fun t => U t * V t))) +
              (p s * sq (V s)) * ensExpect p (fun t => sq (U t))) := by
            apply finSum_congr
            intro s
            rw [finSum_congr (fun t => h_inner_pt s t), finSum_add, finSum_sub]
            unfold ensExpect
            rw [← mul_finSum Omega (p s * sq (U s)),
                ← mul_finSum Omega (p s * sq (V s)),
                ← mul_finSum Omega 2,
                ← mul_finSum Omega (p s * (U s * V s))]
        _ = ((ensExpect p (fun s => sq (U s)) * ensExpect p (fun t => sq (V t)) -
              2 * (ensExpect p (fun s => U s * V s) * ensExpect p (fun t => U t * V t))) +
             ensExpect p (fun s => sq (V s)) * ensExpect p (fun t => sq (U t))) := by
            rw [finSum_add, finSum_sub]
            unfold ensExpect
            rw [← m39_finSum_mul Omega (fun s => p s * sq (U s)),
                ← m39_finSum_mul Omega (fun s => p s * sq (V s)),
                ← mul_finSum Omega 2,
                ← m39_finSum_mul Omega (fun s => p s * (U s * V s))]
        _ = ((ensExpect p (fun s => sq (U s)) * ensExpect p (fun s => sq (V s)) -
              2 * sq (ensExpect p (fun s => U s * V s))) +
             ensExpect p (fun s => sq (V s)) * ensExpect p (fun s => sq (U s))) := rfl
    rw [h_outer]
    let A := ensExpect p (fun s => sq (U s)) * ensExpect p (fun s => sq (V s))
    let C2 := sq (ensExpect p (fun s => U s * V s))
    have h_sym : ensExpect p (fun s => sq (V s)) * ensExpect p (fun s => sq (U s)) = A :=
      mul_comm _ _
    rw [h_sym]
    calc (A - 2 * C2) + A
      _ = (A + (-(C2 + C2))) + A := by rw [m39_two_mul C2, sub_eq_add_neg]
      _ = (A + A) + (-(C2 + C2)) := by
          rw [add_assoc A (-(C2 + C2)) A, add_comm (-(C2 + C2)) A, ← add_assoc]
      _ = (A + A) - (C2 + C2) := (sub_eq_add_neg (A + A) (C2 + C2)).symm
      _ = 2 * (A - C2) := by
          rw [← m39_two_mul A, ← m39_two_mul C2, ← mul_sub 2 A C2]
  have h_cs_core : ∀ (U V : Fin Omega → F),
      sq (ensExpect p (fun s => U s * V s)) ≤
        ensExpect p (fun s => sq (U s)) * ensExpect p (fun s => sq (V s)) := by
    intro U V
    have h_dbl_nn : (0 : F) ≤
        finSum Omega (fun s => finSum Omega (fun t =>
          (p s * p t) * sq (U s * V t - U t * V s))) :=
      finSum_nonneg Omega _ (fun s =>
        finSum_nonneg Omega _ (fun t =>
          mul_nonneg (mul_nonneg (hp_nn s) (hp_nn t)) (sq_nonneg _)))
    rw [h_lagrange_core U V] at h_dbl_nn
    exact hyst_sub_nonneg_iff.mp (m39_nonneg_of_mul_pos_left two_pos h_dbl_nn)
  refine ⟨h_lagrange_core X Y, h_cs_core X Y, ?_⟩
  intro _
  unfold ensCov ensVar
  exact h_cs_core (fun s => X s - ensExpect p X) (fun s => Y s - ensExpect p Y)

theorem m39_fin2_lt0 : 0 < 2 := Nat.zero_lt_succ 1
theorem m39_fin2_lt1 : 1 < 2 := Nat.succ_lt_succ (Nat.zero_lt_succ 0)

theorem m39_finSum_two (f : Fin 2 → F) :
    finSum 2 f = f ⟨0, m39_fin2_lt0⟩ + f ⟨1, m39_fin2_lt1⟩ := by
  show (0 + f ⟨0, _⟩) + f ⟨1, _⟩ = f ⟨0, m39_fin2_lt0⟩ + f ⟨1, m39_fin2_lt1⟩
  rw [zero_add]

private theorem m39_half_add_half : (1 : F) / 2 + (1 : F) / 2 = 1 := by
  rw [← m39_add_div 1 1 2]
  exact m39_div_self two_ne_zero

/-- Concrete two-point Rademacher `EnsembleSpace F 2` witness. -/
def rademacherEnsemble : EnsembleSpace F 2 where
  p := rademacherProb
  nonneg := fun _ => le_of_lt (div_pos OrderedField.zero_lt_one two_pos)
  sum_one := by
    rw [m39_finSum_two]
    exact m39_half_add_half

/-- **Theorem 39.4 (`rademacher_coin_flip_ensemble_witness`)**:
    Constructive non-vacuity witness for finite probability ensembles on `OrderedField F`:
    the two-point Rademacher coin flip `Omega = 2, p(0) = 1/2, p(1) = 1/2, ξ = (+σ, -σ)`
    satisfies `∀ s, 0 < p(s)`, `finSum 2 p = 1`, `ensExpect p ξ = 0`, `ensExpect p (ξ²) = σ²`,
    and `ensVar p ξ = σ²`! -/
theorem rademacher_coin_flip_ensemble_witness (sigma : F) :
    (∀ s : Fin 2, (0 : F) < rademacherProb (F := F) s) ∧
    (finSum 2 (rademacherProb (F := F)) = 1) ∧
    (rademacherNoise sigma ⟨0, m39_fin2_lt0⟩ = sigma) ∧
    (rademacherNoise sigma ⟨1, m39_fin2_lt1⟩ = -sigma) ∧
    (ensExpect rademacherProb (rademacherNoise sigma) = 0) ∧
    (ensExpect rademacherProb (fun s => sq (rademacherNoise sigma s)) = sq sigma) ∧
    (ensVar rademacherProb (rademacherNoise sigma) = sq sigma) := by
  have hp_pos : ∀ s : Fin 2, (0 : F) < rademacherProb (F := F) s :=
    fun _ => div_pos OrderedField.zero_lt_one two_pos
  have hp_one : finSum 2 (rademacherProb (F := F)) = 1 :=
    rademacherEnsemble.sum_one
  have h_mean : ensExpect rademacherProb (rademacherNoise sigma) = 0 := by
    unfold ensExpect
    rw [m39_finSum_two]
    show ((1 : F) / 2) * sigma + ((1 : F) / 2) * (-sigma) = 0
    rw [← mul_add ((1 : F) / 2) sigma (-sigma), add_neg_cancel, mul_zero]
  have h_sq : ensExpect rademacherProb (fun s => sq (rademacherNoise sigma s)) = sq sigma := by
    unfold ensExpect
    rw [m39_finSum_two]
    show ((1 : F) / 2) * sq sigma + ((1 : F) / 2) * sq (-sigma) = sq sigma
    rw [m39_sq_neg, ← add_mul ((1 : F) / 2) ((1 : F) / 2) (sq sigma),
        m39_half_add_half, one_mul]
  have h_var : ensVar rademacherProb (rademacherNoise sigma) = sq sigma := by
    unfold ensVar
    rw [(ensExpect_variance_nonneg_and_decomposition rademacherProb (rademacherNoise sigma)
          rademacherEnsemble.nonneg hp_one).2.1,
        h_sq, h_mean, m39_sq_zero, sub_zero]
  exact ⟨hp_pos, hp_one, rfl, rfl, h_mean, h_sq, h_var⟩

theorem m39_fin4_lt0 : 0 < 4 := Nat.zero_lt_succ 3
theorem m39_fin4_lt1 : 1 < 4 := Nat.succ_lt_succ (Nat.zero_lt_succ 2)
theorem m39_fin4_lt2 : 2 < 4 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
theorem m39_fin4_lt3 : 3 < 4 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))

theorem m39_finSum_four (f : Fin 4 → F) :
    finSum 4 f =
      ((f ⟨0, m39_fin4_lt0⟩ + f ⟨1, m39_fin4_lt1⟩) + f ⟨2, m39_fin4_lt2⟩) + f ⟨3, m39_fin4_lt3⟩ := by
  show (((0 + f ⟨0, _⟩) + f ⟨1, _⟩) + f ⟨2, _⟩) + f ⟨3, _⟩ =
       ((f ⟨0, m39_fin4_lt0⟩ + f ⟨1, m39_fin4_lt1⟩) + f ⟨2, m39_fin4_lt2⟩) + f ⟨3, m39_fin4_lt3⟩
  rw [zero_add]

theorem m39_quarter_sum_four :
    ((((1 : F) / 4 + (1 : F) / 4) + (1 : F) / 4) + (1 : F) / 4) = 1 := by
  rw [← m39_add_div 1 1 4, ← m39_add_div (1 + 1) 1 4, ← m39_add_div ((1 + 1) + 1) 1 4]
  have h4 : (((1 : F) + 1) + 1) + 1 = 4 := by
    show (((1 : F) + 1) + 1) + 1 = (1 + 1) + (1 + 1)
    exact add_assoc (1 + 1) 1 1
  rw [h4]
  exact m39_div_self four_ne_zero

/-- **Theorem 39.5 (`independent_two_rademacher_ensemble_witness`)**:
    Constructive 4-state (`Omega = 4`, `p(s) = 1/4`) product Rademacher witness proving non-vacuity
    of **two uncorrelated independent thermal noise sources** `(ξ₁, ξ₂)` with arbitrary amplitudes
    `σ₁, σ₂ : F` (`E[ξ₁] = 0`, `E[ξ₂] = 0`, `E[ξ₁²] = σ₁²`, `E[ξ₂²] = σ₂²`, `E[ξ₁ ξ₂] = 0`). -/
theorem independent_two_rademacher_ensemble_witness (sigma1 sigma2 : F) :
    (∀ s : Fin 4, (0 : F) < rademacherPairProb (F := F) s) ∧
    (finSum 4 (rademacherPairProb (F := F)) = 1) ∧
    (ensExpect rademacherPairProb (rademacherPairNoise1 sigma1) = 0) ∧
    (ensExpect rademacherPairProb (rademacherPairNoise2 sigma2) = 0) ∧
    (ensExpect rademacherPairProb (fun s => sq (rademacherPairNoise1 sigma1 s)) = sq sigma1) ∧
    (ensExpect rademacherPairProb (fun s => sq (rademacherPairNoise2 sigma2 s)) = sq sigma2) ∧
    (ensExpect rademacherPairProb
      (fun s => rademacherPairNoise1 sigma1 s * rademacherPairNoise2 sigma2 s) = 0) := by
  have hp_pos : ∀ s : Fin 4, (0 : F) < rademacherPairProb (F := F) s :=
    fun _ => div_pos OrderedField.zero_lt_one four_pos
  have hp_one : finSum 4 (rademacherPairProb (F := F)) = 1 := by
    rw [m39_finSum_four]
    exact m39_quarter_sum_four
  have hm1 : ensExpect rademacherPairProb (rademacherPairNoise1 sigma1) = 0 := by
    unfold ensExpect
    rw [m39_finSum_four]
    show ((((1 : F) / 4) * sigma1 + ((1 : F) / 4) * sigma1) + ((1 : F) / 4) * (-sigma1)) +
         ((1 : F) / 4) * (-sigma1) = 0
    rw [← mul_add ((1 : F) / 4) sigma1 sigma1,
        add_assoc (((1 : F) / 4) * (sigma1 + sigma1)),
        ← mul_add ((1 : F) / 4) (-sigma1) (-sigma1),
        ← mul_add ((1 : F) / 4) (sigma1 + sigma1) ((-sigma1) + (-sigma1)),
        ← neg_add sigma1 sigma1, add_neg_cancel, mul_zero]
  have hm2 : ensExpect rademacherPairProb (rademacherPairNoise2 sigma2) = 0 := by
    unfold ensExpect
    rw [m39_finSum_four]
    show ((((1 : F) / 4) * sigma2 + ((1 : F) / 4) * (-sigma2)) + ((1 : F) / 4) * sigma2) +
         ((1 : F) / 4) * (-sigma2) = 0
    rw [← mul_add ((1 : F) / 4) sigma2 (-sigma2), add_neg_cancel, mul_zero, zero_add,
        ← mul_add ((1 : F) / 4) sigma2 (-sigma2), add_neg_cancel, mul_zero]
  have hv1 :
      ensExpect rademacherPairProb (fun s => sq (rademacherPairNoise1 sigma1 s)) = sq sigma1 := by
    unfold ensExpect
    rw [m39_finSum_four]
    show ((((1 : F) / 4) * sq sigma1 + ((1 : F) / 4) * sq sigma1) +
          ((1 : F) / 4) * sq (-sigma1)) + ((1 : F) / 4) * sq (-sigma1) = sq sigma1
    rw [m39_sq_neg, ← add_mul, ← add_mul, ← add_mul, m39_quarter_sum_four, one_mul]
  have hv2 :
      ensExpect rademacherPairProb (fun s => sq (rademacherPairNoise2 sigma2 s)) = sq sigma2 := by
    unfold ensExpect
    rw [m39_finSum_four]
    show ((((1 : F) / 4) * sq sigma2 + ((1 : F) / 4) * sq (-sigma2)) +
          ((1 : F) / 4) * sq sigma2) + ((1 : F) / 4) * sq (-sigma2) = sq sigma2
    rw [m39_sq_neg, ← add_mul, ← add_mul, ← add_mul, m39_quarter_sum_four, one_mul]
  have hind :
      ensExpect rademacherPairProb
        (fun s => rademacherPairNoise1 sigma1 s * rademacherPairNoise2 sigma2 s) = 0 := by
    unfold ensExpect
    rw [m39_finSum_four]
    show ((((1 : F) / 4) * (sigma1 * sigma2) + ((1 : F) / 4) * (sigma1 * (-sigma2))) +
          ((1 : F) / 4) * ((-sigma1) * sigma2)) + ((1 : F) / 4) * ((-sigma1) * (-sigma2)) = 0
    rw [mul_neg sigma1 sigma2, neg_mul sigma1 sigma2, neg_mul_neg sigma1 sigma2,
        ← mul_add ((1 : F) / 4) (sigma1 * sigma2) (-(sigma1 * sigma2)),
        add_neg_cancel, mul_zero, zero_add,
        ← mul_add ((1 : F) / 4) (-(sigma1 * sigma2)) (sigma1 * sigma2),
        neg_add_cancel, mul_zero]
  exact ⟨hp_pos, hp_one, hm1, hm2, hv1, hv2, hind⟩

/-! ### Part 2: Exact Step-Size-Invariant Implicit-Midpoint Johnson-Nyquist Fluctuation-Dissipation Theorem -/

/-- Helper (`m39_four_mul_half`): `(4 * K) * (x / 2) = (2 * K) * x`. -/
theorem m39_four_mul_half (K x : F) : (4 * K) * (x / 2) = (2 * K) * x := by
  rw [m39_four_eq_two_mul_two, mul_assoc 2 2 K, mul_comm 2 (2 * K),
      mul_assoc (2 * K) 2 (x / 2), mul_div_cancel_left x two_ne_zero]

/-- Helper (`m39_midpoint_linear_step_iff`): Single-sample Implicit-Midpoint linear branch equivalence
    `M * (x1 - x0) = dt * (-(K * ((x1 + x0) / 2)) + f) ↔ (2 * M + dt * K) * x1 = (2 * M - dt * K) * x0 + 2 * dt * f`. -/
theorem m39_midpoint_linear_step_iff (M K dt x0 x1 f : F) :
    M * (x1 - x0) = dt * (-(K * ((x1 + x0) / 2)) + f) ↔
      (2 * M + dt * K) * x1 = (2 * M - dt * K) * x0 + 2 * dt * f := by
  have h_lhs : (M * (x1 - x0)) * 2 = (2 * M) * x1 - (2 * M) * x0 := by
    calc (M * (x1 - x0)) * 2
      _ = 2 * (M * (x1 - x0)) := mul_comm _ 2
      _ = (2 * M) * (x1 - x0) := (mul_assoc 2 M (x1 - x0)).symm
      _ = (2 * M) * x1 - (2 * M) * x0 := mul_sub (2 * M) x1 x0
  have h_rhs :
      (dt * (-(K * ((x1 + x0) / 2)) + f)) * 2 =
        (-((dt * K) * x1) - (dt * K) * x0) + 2 * dt * f := by
    calc (dt * (-(K * ((x1 + x0) / 2)) + f)) * 2
      _ = (dt * (-(K * ((x1 + x0) / 2)))) * 2 + (dt * f) * 2 := by
          rw [mul_add dt, add_mul]
      _ = -((dt * K) * (((x1 + x0) / 2) * 2)) + 2 * dt * f := by
          rw [mul_neg dt, neg_mul, ← mul_assoc dt K ((x1 + x0) / 2),
              mul_assoc (dt * K) ((x1 + x0) / 2) 2,
              mul_comm (dt * f) 2, ← mul_assoc 2 dt f]
      _ = -((dt * K) * (x1 + x0)) + 2 * dt * f := by
          rw [div_mul_cancel (x1 + x0) two_ne_zero]
      _ = (-((dt * K) * x1) - (dt * K) * x0) + 2 * dt * f := by
          rw [mul_add (dt * K) x1 x0, neg_add, ← sub_eq_add_neg]
  have h_rearr :
      ((2 * M) * x1 - (2 * M) * x0 = (-((dt * K) * x1) - (dt * K) * x0) + 2 * dt * f) ↔
      ((2 * M + dt * K) * x1 = (2 * M - dt * K) * x0 + 2 * dt * f) := by
    constructor
    · intro h
      have h1 := congrArg (fun z => z + ((2 * M) * x0 + (dt * K) * x1)) h
      dsimp at h1
      have hl : ((2 * M) * x1 - (2 * M) * x0) + ((2 * M) * x0 + (dt * K) * x1) =
          (2 * M + dt * K) * x1 := by
        rw [← add_assoc, sub_add_cancel, ← add_mul]
      have hr : ((-((dt * K) * x1) - (dt * K) * x0) + 2 * dt * f) + ((2 * M) * x0 + (dt * K) * x1) =
          (2 * M - dt * K) * x0 + 2 * dt * f := by
        calc ((-((dt * K) * x1) - (dt * K) * x0) + 2 * dt * f) + ((2 * M) * x0 + (dt * K) * x1)
          _ = ((-((dt * K) * x1) + (dt * K) * x1) + ((2 * M) * x0 - (dt * K) * x0)) + 2 * dt * f := by
              rw [sub_eq_add_neg (-((dt * K) * x1)),
                  add_comm ((2 * M) * x0) ((dt * K) * x1),
                  add_assoc (-((dt * K) * x1) + -((dt * K) * x0)) (2 * dt * f) ((dt * K) * x1 + (2 * M) * x0),
                  add_comm (2 * dt * f) ((dt * K) * x1 + (2 * M) * x0),
                  ← add_assoc (-((dt * K) * x1) + -((dt * K) * x0)) ((dt * K) * x1 + (2 * M) * x0) (2 * dt * f),
                  add_add_add_comm (-((dt * K) * x1)) (-((dt * K) * x0)) ((dt * K) * x1) ((2 * M) * x0),
                  add_comm (-((dt * K) * x0)) ((2 * M) * x0),
                  ← sub_eq_add_neg ((2 * M) * x0) ((dt * K) * x0)]
          _ = (2 * M - dt * K) * x0 + 2 * dt * f := by
              rw [neg_add_cancel, zero_add, ← sub_mul]
      rw [hl, hr] at h1
      exact h1
    · intro h
      have h1 := congrArg (fun z => z - ((2 * M) * x0 + (dt * K) * x1)) h
      dsimp at h1
      have hl : (2 * M + dt * K) * x1 - ((2 * M) * x0 + (dt * K) * x1) =
          (2 * M) * x1 - (2 * M) * x0 := by
        rw [add_mul (2 * M) (dt * K) x1, sub_eq_add_neg, neg_add ((2 * M) * x0) ((dt * K) * x1),
            add_comm (-((2 * M) * x0)) (-((dt * K) * x1)),
            add_assoc ((2 * M) * x1) ((dt * K) * x1) (-((dt * K) * x1) + -((2 * M) * x0)),
            ← add_assoc ((dt * K) * x1) (-((dt * K) * x1)) (-((2 * M) * x0)),
            add_neg_cancel, zero_add, ← sub_eq_add_neg]
      have hr : ((2 * M - dt * K) * x0 + 2 * dt * f) - ((2 * M) * x0 + (dt * K) * x1) =
          (-((dt * K) * x1) - (dt * K) * x0) + 2 * dt * f := by
        rw [sub_mul (2 * M) (dt * K) x0, sub_eq_add_neg ((2 * M) * x0) ((dt * K) * x0),
            sub_eq_add_neg (((2 * M) * x0 + -((dt * K) * x0)) + 2 * dt * f),
            neg_add ((2 * M) * x0) ((dt * K) * x1),
            add_comm (((2 * M) * x0 + -((dt * K) * x0))) (2 * dt * f),
            add_assoc (2 * dt * f) ((2 * M) * x0 + -((dt * K) * x0)) (-((2 * M) * x0) + -((dt * K) * x1)),
            add_add_add_comm ((2 * M) * x0) (-((dt * K) * x0)) (-((2 * M) * x0)) (-((dt * K) * x1)),
            add_neg_cancel, zero_add,
            add_comm (-((dt * K) * x0)) (-((dt * K) * x1)),
            ← sub_eq_add_neg (-((dt * K) * x1)) ((dt * K) * x0),
            add_comm (2 * dt * f)]
      rw [hl, hr] at h1
      exact h1
  constructor
  · intro h
    have h2 : (M * (x1 - x0)) * 2 = (dt * (-(K * ((x1 + x0) / 2)) + f)) * 2 := by rw [h]
    rw [h_lhs, h_rhs] at h2
    exact h_rearr.mp h2
  · intro h
    apply eq_of_mul_right_cancel two_ne_zero
    rw [h_lhs, h_rhs]
    exact h_rearr.mpr h

/-- **Theorem 39.6 (`implicit_midpoint_rc_langevin_step_solvability`)**:
    For `0 < C`, `0 < G`, `0 < dt`, the Implicit-Midpoint shunt R-C Langevin denominator
    `2 * C + dt * G` is strictly positive, and the Implicit-Midpoint branch law is uniquely
    solvable sample-by-sample as `v1 s = ((2 * C - dt * G) * v0 s + 2 * dt * i_N s) / (2 * C + dt * G)`. -/
theorem implicit_midpoint_rc_langevin_step_solvability {Omega : Nat}
    {C G dt : F} (hC : (0 : F) < C) (hG : (0 : F) < G) (hdt : (0 : F) < dt)
    (v0 v1 i_N : Fin Omega → F) :
    ((0 : F) < 2 * C + dt * G) ∧
    ((∀ s : Fin Omega, C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2)) + i_N s)) ↔
     (∀ s : Fin Omega, v1 s = ((2 * C - dt * G) * v0 s + 2 * dt * i_N s) / (2 * C + dt * G))) := by
  have hD_pos : (0 : F) < 2 * C + dt * G :=
    add_pos (OrderedField.mul_pos two_pos hC) (OrderedField.mul_pos hdt hG)
  have hD_ne : 2 * C + dt * G ≠ 0 := ne_of_gt hD_pos
  refine ⟨hD_pos, ?_⟩
  constructor
  · intro h s
    exact (eq_div_iff_mul_eq hD_ne).mpr ((m39_midpoint_linear_step_iff C G dt (v0 s) (v1 s) (i_N s)).mp (h s))
  · intro h s
    exact (m39_midpoint_linear_step_iff C G dt (v0 s) (v1 s) (i_N s)).mpr ((eq_div_iff_mul_eq hD_ne).mp (h s))

/-- Helper (`m39_midpoint_samplewise_energy_identity`):
    Exact samplewise energy increment identity for ANY Implicit-Midpoint linear dissipative branch
    `(2 * M + dt * K) * x1 = (2 * M - dt * K) * x0 + 2 * dt * f` (`2 * M + dt * K ≠ 0`):
    `(M * sq x1) / 2 - (M * sq x0) / 2 =
      ((2 * M * dt) / sq (2 * M + dt * K)) *
        ((dt * sq f - 4 * K * ((M * sq x0) / 2)) + (2 * M - dt * K) * (x0 * f))`. -/
theorem m39_midpoint_samplewise_energy_identity
    {M K dt x0 x1 f : F}
    (hD_ne : 2 * M + dt * K ≠ 0)
    (h_lin : (2 * M + dt * K) * x1 = (2 * M - dt * K) * x0 + 2 * dt * f) :
    (M * sq x1) / 2 - (M * sq x0) / 2 =
      ((2 * M * dt) / sq (2 * M + dt * K)) *
        ((dt * sq f - 4 * K * ((M * sq x0) / 2)) + (2 * M - dt * K) * (x0 * f)) := by
  let D := 2 * M + dt * K
  let N := 2 * M - dt * K
  have hD2_ne : sq D ≠ 0 := mul_ne_zero hD_ne hD_ne
  apply eq_of_mul_right_cancel hD2_ne
  apply eq_of_mul_right_cancel two_ne_zero
  have h_lhs : (((M * sq x1) / 2 - (M * sq x0) / 2) * sq D) * 2 =
      M * (sq (D * x1) - sq (D * x0)) := by
    calc (((M * sq x1) / 2 - (M * sq x0) / 2) * sq D) * 2
      _ = (((M * sq x1) / 2 - (M * sq x0) / 2) * 2) * sq D := by
          rw [mul_assoc _ (sq D) 2, mul_comm (sq D) 2, ← mul_assoc]
      _ = (M * sq x1 - M * sq x0) * sq D := by
          rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
      _ = M * (sq D * sq x1 - sq D * sq x0) := by
          rw [← mul_sub M (sq x1) (sq x0), mul_assoc M, sub_mul,
              mul_comm (sq x1) (sq D), mul_comm (sq x0) (sq D)]
      _ = M * (sq (D * x1) - sq (D * x0)) := by rw [← m39_sq_mul D x1, ← m39_sq_mul D x0]
  have h_diff_Dx :
      sq (D * x1) - sq (D * x0) =
        (4 * sq dt * sq f - (4 * ((2 * M) * (dt * K))) * sq x0) +
        (4 * dt * N) * (x0 * f) := by
    rw [h_lin, m39_sq_add (N * x0) (2 * dt * f), m39_sq_mul N x0, m39_sq_mul (2 * dt) f, m39_sq_mul D x0]
    have h2dt_sq : sq (2 * dt) = 4 * sq dt := by
      rw [m39_sq_mul 2 dt]
      have h22 : sq (2 : F) = 4 := m39_four_eq_two_mul_two.symm
      rw [h22]
    have h_cross : 2 * ((N * x0) * (2 * dt * f)) = (4 * dt * N) * (x0 * f) := by
      calc 2 * ((N * x0) * (2 * dt * f))
        _ = 2 * ((N * (2 * dt)) * (x0 * f)) := by
            rw [mul_mul_mul_comm N x0 (2 * dt) f]
        _ = ((2 * 2) * dt * N) * (x0 * f) := by
            rw [← mul_assoc 2 (N * (2 * dt)) (x0 * f),
                mul_comm N (2 * dt), ← mul_assoc 2 (2 * dt) N, ← mul_assoc 2 2 dt]
        _ = (4 * dt * N) * (x0 * f) := by rw [← m39_four_eq_two_mul_two]
    have h_nd : sq N * sq x0 - sq D * sq x0 = -((4 * ((2 * M) * (dt * K))) * sq x0) := by
      rw [← sub_mul (sq N) (sq D) (sq x0)]
      show (sq (2 * M - dt * K) - sq (2 * M + dt * K)) * sq x0 = _
      rw [m39_sq_sub_sub_sq_add (2 * M) (dt * K), neg_mul]
    rw [h2dt_sq, h_cross]
    calc ((sq N * sq x0 + (4 * dt * N) * (x0 * f)) + (4 * sq dt) * sq f) - sq D * sq x0
      _ = ((4 * sq dt) * sq f + (sq N * sq x0 - sq D * sq x0)) + (4 * dt * N) * (x0 * f) := by
          rw [add_comm (sq N * sq x0) ((4 * dt * N) * (x0 * f)),
              add_assoc ((4 * dt * N) * (x0 * f)) (sq N * sq x0) ((4 * sq dt) * sq f),
              add_comm (sq N * sq x0) ((4 * sq dt) * sq f),
              sub_eq_add_neg,
              add_assoc ((4 * dt * N) * (x0 * f)) ((4 * sq dt) * sq f + sq N * sq x0) (-(sq D * sq x0)),
              add_assoc ((4 * sq dt) * sq f) (sq N * sq x0) (-(sq D * sq x0)),
              ← sub_eq_add_neg (sq N * sq x0) (sq D * sq x0),
              add_comm ((4 * dt * N) * (x0 * f))]
      _ = (4 * sq dt * sq f - (4 * ((2 * M) * (dt * K))) * sq x0) + (4 * dt * N) * (x0 * f) := by
          rw [h_nd, ← sub_eq_add_neg]
  have h_rhs :
      ((((2 * M * dt) / sq D) *
        ((dt * sq f - 4 * K * ((M * sq x0) / 2)) + N * (x0 * f))) * sq D) * 2 =
      M * ((4 * sq dt * sq f - (4 * ((2 * M) * (dt * K))) * sq x0) + (4 * dt * N) * (x0 * f)) := by
    have h_cancel_D2 :
        (((2 * M * dt) / sq D) *
          ((dt * sq f - 4 * K * ((M * sq x0) / 2)) + N * (x0 * f))) * sq D =
        (2 * M * dt) * ((dt * sq f - 4 * K * ((M * sq x0) / 2)) + N * (x0 * f)) := by
      rw [mul_comm (((2 * M * dt) / sq D)) _,
          mul_assoc _ ((2 * M * dt) / sq D) (sq D),
          div_mul_cancel _ hD2_ne, mul_comm]
    have h_4K_half : (4 * K) * ((M * sq x0) / 2) = (2 * K * M) * sq x0 := by
      rw [m39_four_mul_half K (M * sq x0), mul_assoc (2 * K) M (sq x0)]
    rw [h_cancel_D2, h_4K_half]
    calc ((2 * M * dt) * ((dt * sq f - (2 * K * M) * sq x0) + N * (x0 * f))) * 2
      _ = (M * (4 * dt)) * ((dt * sq f - (2 * K * M) * sq x0) + N * (x0 * f)) := by
          rw [mul_comm _ 2, ← mul_assoc 2 (2 * M * dt) _,
              mul_assoc 2 M dt, ← mul_assoc 2 2 (M * dt), ← m39_four_eq_two_mul_two,
              ← mul_assoc 4 M dt, mul_comm 4 M, mul_assoc M 4 dt]
      _ = M * ((4 * dt) * ((dt * sq f - (2 * K * M) * sq x0) + N * (x0 * f))) :=
          mul_assoc M (4 * dt) _
      _ = M * ((4 * sq dt * sq f - (4 * ((2 * M) * (dt * K))) * sq x0) +
               (4 * dt * N) * (x0 * f)) := by
          apply congrArg (fun z => M * z)
          rw [mul_add (4 * dt), mul_sub (4 * dt)]
          have p1 : (4 * dt) * (dt * sq f) = 4 * sq dt * sq f := by
            unfold sq
            rw [← mul_assoc (4 * dt) dt (f * f), mul_assoc 4 dt dt]
          have p2 : (4 * dt) * ((2 * K * M) * sq x0) = (4 * ((2 * M) * (dt * K))) * sq x0 := by
            rw [← mul_assoc (4 * dt) (2 * K * M) (sq x0)]
            apply congrArg (fun z => z * sq x0)
            calc (4 * dt) * ((2 * K) * M)
              _ = 4 * (dt * ((2 * K) * M)) := mul_assoc 4 dt _
              _ = 4 * ((2 * M) * (dt * K)) := by
                  apply congrArg (fun z => 4 * z)
                  rw [mul_comm (2 * K) M, ← mul_assoc M 2 K, mul_comm M 2,
                      ← mul_assoc dt (2 * M) K, mul_comm dt (2 * M), mul_assoc (2 * M) dt K]
          have p3 : (4 * dt) * (N * (x0 * f)) = (4 * dt * N) * (x0 * f) :=
            (mul_assoc (4 * dt) N (x0 * f)).symm
          rw [p1, p2, p3]
  rw [h_lhs, h_diff_Dx, h_rhs]

/-- **Theorem 39.7 (`emergent_implicit_midpoint_rc_energy_evolution`)**:
    **Exact Non-Approximate Step-Size-Invariant Ensemble Energy Evolution Identity**:
    For a capacitor `0 < C` shunted by conductance `0 < G` over ANY discrete time step `0 < dt`
    (even huge `dt`!) driven by an uncorrelated thermal current fluctuation `i_N`
    (`ensExpect p (fun s => v0 s * i_N s) = 0`) obeying the Implicit-Midpoint branch law
    `∀ s, C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2)) + i_N s)`:
    `E[(C v1²)/2] - E[(C v0²)/2] = ((2 * C * dt) / (2 * C + dt * G)²) * (dt * E[i_N²] - 4 * G * E[(C v0²)/2])`! -/
theorem emergent_implicit_midpoint_rc_energy_evolution {Omega : Nat}
    {C G dt : F} (hC : (0 : F) < C) (hG : (0 : F) < G) (hdt : (0 : F) < dt)
    (p v0 v1 i_N : Fin Omega → F)
    (h_uncorr : ensExpect p (fun s => v0 s * i_N s) = 0)
    (h_step : ∀ s : Fin Omega, C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2)) + i_N s)) :
    ensExpect p (fun s => (C * sq (v1 s)) / 2) - ensExpect p (fun s => (C * sq (v0 s)) / 2) =
      ((2 * C * dt) / sq (2 * C + dt * G)) *
        (dt * ensExpect p (fun s => sq (i_N s)) -
         4 * G * ensExpect p (fun s => (C * sq (v0 s)) / 2)) := by
  have hD_pos : (0 : F) < 2 * C + dt * G :=
    add_pos (OrderedField.mul_pos two_pos hC) (OrderedField.mul_pos hdt hG)
  have hD_ne : 2 * C + dt * G ≠ 0 := ne_of_gt hD_pos
  have h_pt : ∀ s : Fin Omega,
      (C * sq (v1 s)) / 2 - (C * sq (v0 s)) / 2 =
        ((2 * C * dt) / sq (2 * C + dt * G)) *
          ((dt * sq (i_N s) - 4 * G * ((C * sq (v0 s)) / 2)) +
           (2 * C - dt * G) * (v0 s * i_N s)) :=
    fun s => m39_midpoint_samplewise_energy_identity hD_ne
      ((m39_midpoint_linear_step_iff C G dt (v0 s) (v1 s) (i_N s)).mp (h_step s))
  rw [← ensExpect_sub, ensExpect_congr p h_pt,
      ensExpect_smul p ((2 * C * dt) / sq (2 * C + dt * G)),
      ensExpect_add, ensExpect_sub,
      ensExpect_smul p dt (fun s => sq (i_N s)),
      ensExpect_smul p (4 * G) (fun s => (C * sq (v0 s)) / 2),
      ensExpect_smul p (2 * C - dt * G) (fun s => v0 s * i_N s),
      h_uncorr, mul_zero, add_zero]

/-- **Theorem 39.8 (`emergent_implicit_midpoint_fluctuation_dissipation_iff`)**:
    **Out-of-the-Blue Exact Step-Size-Invariant Implicit-Midpoint Johnson-Nyquist Fluctuation-Dissipation Theorem**:
    For ANY `0 < C`, `0 < G`, and ANY discrete time step `0 < dt` (with ZERO `dt → 0` truncation error!),
    under uncorrelated thermal current noise `ensExpect p (fun s => v0 s * i_N s) = 0` and
    initial Maxwell-Boltzmann equipartition `ensExpect p (fun s => (C * sq (v0 s)) / 2) = kB_T / 2`:
    Thermal equipartition is stationary (`ensExpect p (fun s => (C * sq (v1 s)) / 2) = kB_T / 2`)
    **IF AND ONLY IF** the **Johnson-Nyquist Fluctuation-Dissipation Law** holds:
    `ensExpect p (fun s => sq (i_N s)) = (2 * G * kB_T) / dt`! -/
theorem emergent_implicit_midpoint_fluctuation_dissipation_iff {Omega : Nat}
    {C G dt kB_T : F} (hC : (0 : F) < C) (hG : (0 : F) < G) (hdt : (0 : F) < dt)
    (p v0 v1 i_N : Fin Omega → F)
    (h_uncorr : ensExpect p (fun s => v0 s * i_N s) = 0)
    (h_step : ∀ s : Fin Omega, C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2)) + i_N s))
    (h_eq0 : ensExpect p (fun s => (C * sq (v0 s)) / 2) = kB_T / 2) :
    ensExpect p (fun s => (C * sq (v1 s)) / 2) = kB_T / 2 ↔
      ensExpect p (fun s => sq (i_N s)) = (2 * G * kB_T) / dt := by
  have h_evol := emergent_implicit_midpoint_rc_energy_evolution hC hG hdt p v0 v1 i_N h_uncorr h_step
  rw [h_eq0, m39_four_mul_half G kB_T] at h_evol
  have hD_pos : (0 : F) < 2 * C + dt * G :=
    add_pos (OrderedField.mul_pos two_pos hC) (OrderedField.mul_pos hdt hG)
  have h_pref_pos : (0 : F) < (2 * C * dt) / sq (2 * C + dt * G) :=
    div_pos (OrderedField.mul_pos (OrderedField.mul_pos two_pos hC) hdt)
            (sq_pos_of_ne_zero (ne_of_gt hD_pos))
  have h_pref_ne : (2 * C * dt) / sq (2 * C + dt * G) ≠ 0 := ne_of_gt h_pref_pos
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  calc ensExpect p (fun s => (C * sq (v1 s)) / 2) = kB_T / 2
    _ ↔ ensExpect p (fun s => (C * sq (v1 s)) / 2) - kB_T / 2 = 0 := sub_eq_zero_iff.symm
    _ ↔ ((2 * C * dt) / sq (2 * C + dt * G)) *
          (dt * ensExpect p (fun s => sq (i_N s)) - 2 * G * kB_T) = 0 := by rw [h_evol]
    _ ↔ dt * ensExpect p (fun s => sq (i_N s)) - 2 * G * kB_T = 0 :=
        m39_mul_eq_zero_iff_right h_pref_ne
    _ ↔ dt * ensExpect p (fun s => sq (i_N s)) = 2 * G * kB_T := sub_eq_zero_iff
    _ ↔ ensExpect p (fun s => sq (i_N s)) = (2 * G * kB_T) / dt := (eq_div_iff_mul_eq hdt_ne).symm

/-- **Theorem 39.9 (`emergent_implicit_midpoint_equipartition_geometric_convergence`)**:
    **Exact Exponential Geometric Contraction of Equipartition Discrepancy**:
    Under the Johnson-Nyquist Fluctuation-Dissipation Law `ensExpect p (fun s => sq (i_N s)) = (2 * G * kB_T) / dt`,
    for EVERY initial distribution `v0` (arbitrarily far from thermal equilibrium!) and EVERY `dt > 0`:
    1. `E[(C v1²)/2] - kB_T / 2 = ((2 * C - dt * G) / (2 * C + dt * G))² * (E[(C v0²)/2] - kB_T / 2)`,
    2. `0 ≤ ((2 * C - dt * G) / (2 * C + dt * G))² < 1`! -/
theorem emergent_implicit_midpoint_equipartition_geometric_convergence {Omega : Nat}
    {C G dt kB_T : F} (hC : (0 : F) < C) (hG : (0 : F) < G) (hdt : (0 : F) < dt)
    (p v0 v1 i_N : Fin Omega → F)
    (h_uncorr : ensExpect p (fun s => v0 s * i_N s) = 0)
    (h_step : ∀ s : Fin Omega, C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2)) + i_N s))
    (h_fdt : ensExpect p (fun s => sq (i_N s)) = (2 * G * kB_T) / dt) :
    (ensExpect p (fun s => (C * sq (v1 s)) / 2) - kB_T / 2 =
      sq ((2 * C - dt * G) / (2 * C + dt * G)) *
        (ensExpect p (fun s => (C * sq (v0 s)) / 2) - kB_T / 2)) ∧
    ((0 : F) ≤ sq ((2 * C - dt * G) / (2 * C + dt * G))) ∧
    (sq ((2 * C - dt * G) / (2 * C + dt * G)) < 1) := by
  have hD_pos : (0 : F) < 2 * C + dt * G :=
    add_pos (OrderedField.mul_pos two_pos hC) (OrderedField.mul_pos hdt hG)
  have hD_ne : 2 * C + dt * G ≠ 0 := ne_of_gt hD_pos
  have hD2_pos : (0 : F) < sq (2 * C + dt * G) := sq_pos_of_ne_zero hD_ne
  have hD2_ne : sq (2 * C + dt * G) ≠ 0 := ne_of_gt hD2_pos
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have h_one_minus_rho :
      1 - sq ((2 * C - dt * G) / (2 * C + dt * G)) =
        (4 * ((2 * C) * (dt * G))) / sq (2 * C + dt * G) := by
    rw [m39_sq_div hD_ne, ← m39_div_self hD2_ne, ← m39_sub_div,
        m39_sq_add_sub_sq_sub (2 * C) (dt * G)]
  have h_rho_lt_one : sq ((2 * C - dt * G) / (2 * C + dt * G)) < 1 := by
    apply lt_of_sub_pos
    rw [h_one_minus_rho]
    exact div_pos
      (OrderedField.mul_pos four_pos
        (OrderedField.mul_pos (OrderedField.mul_pos two_pos hC) (OrderedField.mul_pos hdt hG)))
      hD2_pos
  have h_evol := emergent_implicit_midpoint_rc_energy_evolution hC hG hdt p v0 v1 i_N h_uncorr h_step
  rw [h_fdt, mul_div_cancel_left (2 * G * kB_T) hdt_ne, ← m39_four_mul_half G kB_T] at h_evol
  let U1 := ensExpect p (fun s => (C * sq (v1 s)) / 2)
  let U0 := ensExpect p (fun s => (C * sq (v0 s)) / 2)
  have h_contract :
      U1 - kB_T / 2 = sq ((2 * C - dt * G) / (2 * C + dt * G)) * (U0 - kB_T / 2) := by
    calc U1 - kB_T / 2
      _ = (U1 - U0) + (U0 - kB_T / 2) := (sub_add_sub_cancel U1 U0 (kB_T / 2)).symm
      _ = ((2 * C * dt) / sq (2 * C + dt * G)) * ((4 * G) * (kB_T / 2 - U0)) + (U0 - kB_T / 2) := by
          rw [h_evol, ← mul_sub (4 * G) (kB_T / 2) U0]
      _ = (1 - ((2 * C * dt) * (4 * G)) / sq (2 * C + dt * G)) * (U0 - kB_T / 2) := by
          have h_neg_flip : kB_T / 2 - U0 = -(U0 - kB_T / 2) := (neg_sub U0 (kB_T / 2)).symm
          have h_rate_combine :
              ((2 * C * dt) / sq (2 * C + dt * G)) * (4 * G) =
                ((2 * C * dt) * (4 * G)) / sq (2 * C + dt * G) := by
            rw [div_eq_mul_inv (2 * C * dt), div_eq_mul_inv ((2 * C * dt) * (4 * G)),
                mul_assoc (2 * C * dt) (inv (sq (2 * C + dt * G))) (4 * G),
                mul_comm (inv (sq (2 * C + dt * G))) (4 * G),
                ← mul_assoc (2 * C * dt) (4 * G)]
          rw [h_neg_flip, mul_neg (4 * G), mul_neg ((2 * C * dt) / sq (2 * C + dt * G)),
              ← mul_assoc ((2 * C * dt) / sq (2 * C + dt * G)) (4 * G) (U0 - kB_T / 2),
              h_rate_combine, add_comm, ← sub_eq_add_neg,
              sub_mul 1 (((2 * C * dt) * (4 * G)) / sq (2 * C + dt * G)) (U0 - kB_T / 2),
              one_mul]
      _ = sq ((2 * C - dt * G) / (2 * C + dt * G)) * (U0 - kB_T / 2) := by
          have h_num : (2 * C * dt) * (4 * G) = 4 * ((2 * C) * (dt * G)) := by
            calc ((2 * C) * dt) * (4 * G)
              _ = ((2 * C) * 4) * (dt * G) := mul_mul_mul_comm (2 * C) dt 4 G
              _ = 4 * ((2 * C) * (dt * G)) := by
                  rw [mul_comm (2 * C) 4, mul_assoc 4 (2 * C) (dt * G)]
          have h_id : 1 - (4 * ((2 * C) * (dt * G))) / sq (2 * C + dt * G) =
              sq ((2 * C - dt * G) / (2 * C + dt * G)) := by
            rw [← h_one_minus_rho, sub_eq_add_neg 1, neg_sub, add_comm, sub_add_cancel]
          rw [h_num, h_id]
  exact ⟨h_contract, sq_nonneg _, h_rho_lt_one⟩

/-- **Theorem 39.10 (`emergent_multi_step_equipartition_geometric_convergence`)**:
    Multi-step `K`-step discrete Langevin trajectory induction (`K : Nat`):
    under step-by-step uncorrelated Johnson-Nyquist thermal current noise `E[(i_N k)²] = (2 * G * kB_T) / dt`,
    the equipartition discrepancy contracts geometrically as `ρ^K` across `K` arbitrary-`dt` steps! -/
theorem emergent_multi_step_equipartition_geometric_convergence {Omega : Nat}
    {C G dt kB_T : F} (hC : (0 : F) < C) (hG : (0 : F) < G) (hdt : (0 : F) < dt)
    (p : Fin Omega → F)
    (v i_N : Nat → Fin Omega → F)
    (h_uncorr : ∀ k : Nat, ensExpect p (fun s => v k s * i_N k s) = 0)
    (h_step : ∀ (k : Nat) (s : Fin Omega),
      C * (v (k + 1) s - v k s) = dt * (-(G * ((v (k + 1) s + v k s) / 2)) + i_N k s))
    (h_fdt : ∀ k : Nat, ensExpect p (fun s => sq (i_N k s)) = (2 * G * kB_T) / dt)
    (K : Nat) :
    ensExpect p (fun s => (C * sq (v K s)) / 2) - kB_T / 2 =
      m39_powF (sq ((2 * C - dt * G) / (2 * C + dt * G))) K *
        (ensExpect p (fun s => (C * sq (v 0 s)) / 2) - kB_T / 2) := by
  induction K with
  | zero =>
    show ensExpect p (fun s => (C * sq (v 0 s)) / 2) - kB_T / 2 =
         1 * (ensExpect p (fun s => (C * sq (v 0 s)) / 2) - kB_T / 2)
    exact (one_mul _).symm
  | succ k ih =>
    have h_k := (emergent_implicit_midpoint_equipartition_geometric_convergence
      hC hG hdt p (v k) (v (k + 1)) (i_N k) (h_uncorr k) (h_step k) (h_fdt k)).1
    rw [h_k, ih]
    show sq ((2 * C - dt * G) / (2 * C + dt * G)) *
           (m39_powF (sq ((2 * C - dt * G) / (2 * C + dt * G))) k *
             (ensExpect p (fun s => (C * sq (v 0 s)) / 2) - kB_T / 2)) =
         (m39_powF (sq ((2 * C - dt * G) / (2 * C + dt * G))) k *
           sq ((2 * C - dt * G) / (2 * C + dt * G))) *
           (ensExpect p (fun s => (C * sq (v 0 s)) / 2) - kB_T / 2)
    rw [← mul_assoc, mul_comm (sq ((2 * C - dt * G) / (2 * C + dt * G)))
                              (m39_powF (sq ((2 * C - dt * G) / (2 * C + dt * G))) k)]

/-! ### Part 3: Dual Magnetic Inductor Equipartition & Coupled Damped R-L-C Joint Equipartition Invariance -/

/-- **Theorem 39.11 (`emergent_inductor_johnson_nyquist_voltage_equipartition`)**:
    **Exact Dual Series R-L Magnetic Fluctuation-Dissipation & Equipartition Theorem**:
    For an inductor `0 < L` in series with resistance `0 < R` over ANY discrete time step `0 < dt`,
    driven by an uncorrelated thermal Johnson-Nyquist voltage fluctuation `v_N`
    (`ensExpect p (fun s => i0 s * v_N s) = 0`) obeying the Implicit-Midpoint branch law
    `∀ s, L * (i1 s - i0 s) = dt * (-(R * ((i1 s + i0 s) / 2)) + v_N s)`:
    1. Unique step solvability `i1 s = ((2 * L - dt * R) * i0 s + 2 * dt * v_N s) / (2 * L + dt * R)` (`0 < 2 * L + dt * R`),
    2. Exact step-size-invariant magnetic energy evolution for every `dt > 0`:
       `E[(L i1²)/2] - E[(L i0²)/2] = ((2 * L * dt) / (2 * L + dt * R)²) * (dt * E[v_N²] - 4 * R * E[(L i0²)/2])`,
    3. Magnetic equipartition `E[(L i²)/2] = kB_T / 2` is stationary **IF AND ONLY IF**
       `ensExpect p (fun s => sq (v_N s)) = (2 * R * kB_T) / dt`,
    4. Under `E[v_N²] = (2 * R * kB_T) / dt`, magnetic equipartition discrepancy contracts geometrically
       with factor `0 ≤ ((2 * L - dt * R) / (2 * L + dt * R))² < 1`! -/
theorem emergent_inductor_johnson_nyquist_voltage_equipartition {Omega : Nat}
    {L R dt kB_T : F} (hL : (0 : F) < L) (hR : (0 : F) < R) (hdt : (0 : F) < dt)
    (p i0 i1 v_N : Fin Omega → F)
    (h_uncorr : ensExpect p (fun s => i0 s * v_N s) = 0)
    (h_step : ∀ s : Fin Omega, L * (i1 s - i0 s) = dt * (-(R * ((i1 s + i0 s) / 2)) + v_N s)) :
    ((0 : F) < 2 * L + dt * R) ∧
    (∀ s : Fin Omega, i1 s = ((2 * L - dt * R) * i0 s + 2 * dt * v_N s) / (2 * L + dt * R)) ∧
    (ensExpect p (fun s => (L * sq (i1 s)) / 2) - ensExpect p (fun s => (L * sq (i0 s)) / 2) =
      ((2 * L * dt) / sq (2 * L + dt * R)) *
        (dt * ensExpect p (fun s => sq (v_N s)) -
         4 * R * ensExpect p (fun s => (L * sq (i0 s)) / 2))) ∧
    (ensExpect p (fun s => (L * sq (i0 s)) / 2) = kB_T / 2 →
      (ensExpect p (fun s => (L * sq (i1 s)) / 2) = kB_T / 2 ↔
       ensExpect p (fun s => sq (v_N s)) = (2 * R * kB_T) / dt)) ∧
    (ensExpect p (fun s => sq (v_N s)) = (2 * R * kB_T) / dt →
      (ensExpect p (fun s => (L * sq (i1 s)) / 2) - kB_T / 2 =
        sq ((2 * L - dt * R) / (2 * L + dt * R)) *
          (ensExpect p (fun s => (L * sq (i0 s)) / 2) - kB_T / 2)) ∧
      ((0 : F) ≤ sq ((2 * L - dt * R) / (2 * L + dt * R))) ∧
      (sq ((2 * L - dt * R) / (2 * L + dt * R)) < 1)) := by
  have h_sol := implicit_midpoint_rc_langevin_step_solvability hL hR hdt i0 i1 v_N
  refine ⟨h_sol.1, h_sol.2.mp h_step,
          emergent_implicit_midpoint_rc_energy_evolution hL hR hdt p i0 i1 v_N h_uncorr h_step,
          fun h_eq0 => emergent_implicit_midpoint_fluctuation_dissipation_iff
            hL hR hdt p i0 i1 v_N h_uncorr h_step h_eq0,
          fun h_fdt => emergent_implicit_midpoint_equipartition_geometric_convergence
            hL hR hdt p i0 i1 v_N h_uncorr h_step h_fdt⟩

/-- Helper (`m39_orthog_bilinear_expect`): Bilinear ensemble expectation expansion for orthogonal
    initial state channels `(A, B)` and noise channels `(W1, W2)`. -/
theorem m39_orthog_bilinear_expect {Omega : Nat}
    (p A B W1 W2 : Fin Omega → F)
    (c1 c2 c3 d1 d2 d3 : F)
    (hAB  : ensExpect p (fun s => A s * B s) = 0)
    (hAW1 : ensExpect p (fun s => A s * W1 s) = 0)
    (hAW2 : ensExpect p (fun s => A s * W2 s) = 0)
    (hBW1 : ensExpect p (fun s => B s * W1 s) = 0)
    (hBW2 : ensExpect p (fun s => B s * W2 s) = 0) :
    ensExpect p (fun s =>
      ((c1 * A s + c2 * B s) + c3 * W1 s) * ((d1 * A s + d2 * B s) + d3 * W2 s)) =
      ((c1 * d1) * ensExpect p (fun s => sq (A s)) +
       (c2 * d2) * ensExpect p (fun s => sq (B s))) +
      (c3 * d3) * ensExpect p (fun s => W1 s * W2 s) := by
  have h_pt : ∀ s : Fin Omega,
      ((c1 * A s + c2 * B s) + c3 * W1 s) * ((d1 * A s + d2 * B s) + d3 * W2 s) =
        ((((c1 * d1) * sq (A s) + (c1 * d2) * (A s * B s)) +
          ((c2 * d1) * (A s * B s) + (c2 * d2) * sq (B s))) +
         ((c1 * d3) * (A s * W2 s) + (c2 * d3) * (B s * W2 s))) +
        (((c3 * d1) * (A s * W1 s) + (c3 * d2) * (B s * W1 s)) +
         (c3 * d3) * (W1 s * W2 s)) := by
    intro s
    unfold sq
    rw [add_mul (c1 * A s + c2 * B s) (c3 * W1 s),
        mul_add (c1 * A s + c2 * B s) (d1 * A s + d2 * B s) (d3 * W2 s),
        add_mul (c1 * A s) (c2 * B s) (d1 * A s + d2 * B s),
        mul_add (c1 * A s) (d1 * A s) (d2 * B s),
        mul_add (c2 * B s) (d1 * A s) (d2 * B s),
        add_mul (c1 * A s) (c2 * B s) (d3 * W2 s),
        mul_add (c3 * W1 s) (d1 * A s + d2 * B s) (d3 * W2 s),
        mul_add (c3 * W1 s) (d1 * A s) (d2 * B s),
        mul_mul_mul_comm c1 (A s) d1 (A s),
        mul_mul_mul_comm c1 (A s) d2 (B s),
        mul_mul_mul_comm c2 (B s) d1 (A s), mul_comm (B s) (A s),
        mul_mul_mul_comm c2 (B s) d2 (B s),
        mul_mul_mul_comm c1 (A s) d3 (W2 s),
        mul_mul_mul_comm c2 (B s) d3 (W2 s),
        mul_mul_mul_comm c3 (W1 s) d1 (A s), mul_comm (W1 s) (A s),
        mul_mul_mul_comm c3 (W1 s) d2 (B s), mul_comm (W1 s) (B s),
        mul_mul_mul_comm c3 (W1 s) d3 (W2 s)]
  rw [ensExpect_congr p h_pt,
      ensExpect_add, ensExpect_add, ensExpect_add, ensExpect_add,
      ensExpect_add, ensExpect_add, ensExpect_add, ensExpect_add,
      ensExpect_smul, ensExpect_smul, ensExpect_smul, ensExpect_smul,
      ensExpect_smul, ensExpect_smul, ensExpect_smul, ensExpect_smul, ensExpect_smul,
      hAB, hAW1, hAW2, hBW1, hBW2,
      mul_zero, mul_zero, mul_zero, mul_zero, mul_zero, mul_zero,
      add_zero, zero_add, add_zero, zero_add, add_zero]

/-- Helper (`m39_rlc_cramer_solve`): Samplewise 2×2 Cayley-Cramér linear inversion for the
    coupled Implicit-Midpoint damped R-L-C resonator. -/
theorem m39_rlc_cramer_solve
    {C L G R dt v0 v1 i0 i1 i_N v_N : F}
    (h_cap : C * (v1 - v0) = dt * (-(G * ((v1 + v0) / 2) + (i1 + i0) / 2) + i_N))
    (h_ind : L * (i1 - i0) = dt * (-(R * ((i1 + i0) / 2) - (v1 + v0) / 2) + v_N)) :
    let a_p := 2 * C + dt * G
    let a_m := 2 * C - dt * G
    let b_p := 2 * L + dt * R
    let b_m := 2 * L - dt * R
    let Delta := a_p * b_p + sq dt
    let yC := (a_m * v0 + (-dt) * i0) + (2 * dt) * i_N
    let yL := (dt * v0 + b_m * i0) + (2 * dt) * v_N
    (Delta * v1 = b_p * yC - dt * yL) ∧
    (Delta * i1 = dt * yC + a_p * yL) := by
  have h1 : (2 * C + dt * G) * v1 + dt * i1 =
      ((2 * C - dt * G) * v0 + (-dt) * i0) + (2 * dt) * i_N := by
    have h_mul2 : (C * (v1 - v0)) * 2 =
        (dt * (-(G * ((v1 + v0) / 2) + (i1 + i0) / 2) + i_N)) * 2 := by rw [h_cap]
    have hl : (C * (v1 - v0)) * 2 = (2 * C) * v1 - (2 * C) * v0 := by
      rw [mul_comm _ 2, ← mul_assoc 2 C (v1 - v0), mul_sub (2 * C) v1 v0]
    have hr : (dt * (-(G * ((v1 + v0) / 2) + (i1 + i0) / 2) + i_N)) * 2 =
        (-((dt * G) * v1 + dt * i1) - ((dt * G) * v0 + dt * i0)) + (2 * dt) * i_N := by
      calc (dt * (-(G * ((v1 + v0) / 2) + (i1 + i0) / 2) + i_N)) * 2
        _ = -(dt * ((G * ((v1 + v0) / 2) + (i1 + i0) / 2) * 2)) + (2 * dt) * i_N := by
            rw [mul_add dt, add_mul, mul_neg dt, neg_mul, mul_assoc dt _ 2,
                mul_comm (dt * i_N) 2, ← mul_assoc 2 dt i_N]
        _ = -(dt * (G * (v1 + v0) + (i1 + i0))) + (2 * dt) * i_N := by
            rw [add_mul, mul_assoc G ((v1 + v0) / 2) 2,
                div_mul_cancel (v1 + v0) two_ne_zero, div_mul_cancel (i1 + i0) two_ne_zero]
        _ = (-((dt * G) * v1 + dt * i1) - ((dt * G) * v0 + dt * i0)) + (2 * dt) * i_N := by
            rw [mul_add dt, ← mul_assoc dt G (v1 + v0), mul_add (dt * G) v1 v0, mul_add dt i1 i0,
                add_add_add_comm ((dt * G) * v1) ((dt * G) * v0) (dt * i1) (dt * i0),
                neg_add, ← sub_eq_add_neg]
    rw [hl, hr] at h_mul2
    have h_shift := congrArg (fun z => z + ((2 * C) * v0 + ((dt * G) * v1 + dt * i1))) h_mul2
    dsimp at h_shift
    have hsl : ((2 * C) * v1 - (2 * C) * v0) + ((2 * C) * v0 + ((dt * G) * v1 + dt * i1)) =
        (2 * C + dt * G) * v1 + dt * i1 := by
      rw [← add_assoc ((2 * C) * v1 - (2 * C) * v0) ((2 * C) * v0),
          sub_add_cancel, ← add_assoc ((2 * C) * v1) ((dt * G) * v1) (dt * i1), ← add_mul]
    have hsr :
        ((-((dt * G) * v1 + dt * i1) - ((dt * G) * v0 + dt * i0)) + (2 * dt) * i_N) +
          ((2 * C) * v0 + ((dt * G) * v1 + dt * i1)) =
        ((2 * C - dt * G) * v0 + (-dt) * i0) + (2 * dt) * i_N := by
      rw [sub_eq_add_neg (-((dt * G) * v1 + dt * i1)),
          add_comm ((2 * C) * v0) ((dt * G) * v1 + dt * i1),
          add_assoc _ ((2 * dt) * i_N) (((dt * G) * v1 + dt * i1) + (2 * C) * v0),
          add_comm ((2 * dt) * i_N) (((dt * G) * v1 + dt * i1) + (2 * C) * v0),
          ← add_assoc,
          add_add_add_comm (-((dt * G) * v1 + dt * i1)) (-((dt * G) * v0 + dt * i0))
                           ((dt * G) * v1 + dt * i1) ((2 * C) * v0),
          neg_add_cancel, zero_add,
          neg_add ((dt * G) * v0) (dt * i0),
          add_comm (-((dt * G) * v0) + -(dt * i0)) ((2 * C) * v0),
          ← add_assoc ((2 * C) * v0) (-((dt * G) * v0)) (-(dt * i0)),
          ← sub_eq_add_neg ((2 * C) * v0) ((dt * G) * v0),
          ← sub_mul (2 * C) (dt * G) v0, ← neg_mul dt i0]
    rw [hsl, hsr] at h_shift
    exact h_shift
  have h2 : (2 * L + dt * R) * i1 - dt * v1 =
      (dt * v0 + (2 * L - dt * R) * i0) + (2 * dt) * v_N := by
    have h_mul2 : (L * (i1 - i0)) * 2 =
        (dt * (-(R * ((i1 + i0) / 2) - (v1 + v0) / 2) + v_N)) * 2 := by rw [h_ind]
    have hl : (L * (i1 - i0)) * 2 = (2 * L) * i1 - (2 * L) * i0 := by
      rw [mul_comm _ 2, ← mul_assoc 2 L (i1 - i0), mul_sub (2 * L) i1 i0]
    have hr : (dt * (-(R * ((i1 + i0) / 2) - (v1 + v0) / 2) + v_N)) * 2 =
        ((dt * v1 - (dt * R) * i1) + (dt * v0 - (dt * R) * i0)) + (2 * dt) * v_N := by
      calc (dt * (-(R * ((i1 + i0) / 2) - (v1 + v0) / 2) + v_N)) * 2
        _ = (dt * (((v1 + v0) / 2 - R * ((i1 + i0) / 2)) * 2)) + (2 * dt) * v_N := by
            rw [neg_sub, mul_add dt, add_mul, mul_assoc dt _ 2,
                mul_comm (dt * v_N) 2, ← mul_assoc 2 dt v_N]
        _ = (dt * ((v1 + v0) - R * (i1 + i0))) + (2 * dt) * v_N := by
            rw [sub_mul, div_mul_cancel (v1 + v0) two_ne_zero,
                mul_assoc R ((i1 + i0) / 2) 2, div_mul_cancel (i1 + i0) two_ne_zero]
        _ = ((dt * v1 - (dt * R) * i1) + (dt * v0 - (dt * R) * i0)) + (2 * dt) * v_N := by
            rw [mul_sub dt, mul_add dt v1 v0, ← mul_assoc dt R (i1 + i0),
                mul_add (dt * R) i1 i0, ← sub_add_sub_comm]
    rw [hl, hr] at h_mul2
    have h_shift := congrArg (fun z => z + ((2 * L) * i0 - (dt * v1 - (dt * R) * i1))) h_mul2
    dsimp at h_shift
    have hsl : ((2 * L) * i1 - (2 * L) * i0) + ((2 * L) * i0 - (dt * v1 - (dt * R) * i1)) =
        (2 * L + dt * R) * i1 - dt * v1 := by
      rw [sub_eq_add_neg ((2 * L) * i0), ← add_assoc ((2 * L) * i1 - (2 * L) * i0) ((2 * L) * i0),
          sub_add_cancel, neg_sub,
          sub_eq_add_neg ((dt * R) * i1) (dt * v1),
          ← add_assoc ((2 * L) * i1) ((dt * R) * i1) (-(dt * v1)),
          ← add_mul, ← sub_eq_add_neg]
    have hsr :
        (((dt * v1 - (dt * R) * i1) + (dt * v0 - (dt * R) * i0)) + (2 * dt) * v_N) +
          ((2 * L) * i0 - (dt * v1 - (dt * R) * i1)) =
        (dt * v0 + (2 * L - dt * R) * i0) + (2 * dt) * v_N := by
      rw [sub_eq_add_neg ((2 * L) * i0), add_comm ((2 * L) * i0),
          add_assoc _ ((2 * dt) * v_N),
          add_comm ((2 * dt) * v_N) (-(dt * v1 - (dt * R) * i1) + (2 * L) * i0),
          ← add_assoc,
          add_add_add_comm (dt * v1 - (dt * R) * i1) (dt * v0 - (dt * R) * i0)
                           (-(dt * v1 - (dt * R) * i1)) ((2 * L) * i0),
          add_neg_cancel, zero_add,
          sub_eq_add_neg (dt * v0) ((dt * R) * i0),
          add_assoc (dt * v0) (-((dt * R) * i0)) ((2 * L) * i0),
          add_comm (-((dt * R) * i0)) ((2 * L) * i0),
          ← sub_eq_add_neg ((2 * L) * i0) ((dt * R) * i0), ← sub_mul (2 * L) (dt * R) i0]
    rw [hsl, hsr] at h_shift
    exact h_shift
  dsimp only
  let a_p := 2 * C + dt * G
  let b_p := 2 * L + dt * R
  refine ⟨?_, ?_⟩
  · rw [← h1, ← h2]
    unfold sq
    calc (a_p * b_p + dt * dt) * v1
      _ = (b_p * (a_p * v1) + 0) + (dt * dt) * v1 := by
          rw [add_mul, mul_comm a_p b_p, mul_assoc b_p a_p v1, add_zero]
      _ = (b_p * (a_p * v1) + ((b_p * dt) * i1 - (b_p * dt) * i1)) + (dt * dt) * v1 := by
          rw [sub_self]
      _ = b_p * (a_p * v1 + dt * i1) - dt * (b_p * i1 - dt * v1) := by
          rw [mul_add b_p (a_p * v1) (dt * i1), ← mul_assoc b_p dt i1,
              mul_sub dt (b_p * i1) (dt * v1), ← mul_assoc dt b_p i1, mul_comm dt b_p,
              ← mul_assoc dt dt v1, sub_eq_add_neg (b_p * (a_p * v1) + (b_p * dt) * i1),
              neg_sub, sub_eq_add_neg ((dt * dt) * v1) ((b_p * dt) * i1),
              add_comm ((dt * dt) * v1) (-((b_p * dt) * i1)),
              ← add_assoc (b_p * (a_p * v1) + (b_p * dt) * i1) (-((b_p * dt) * i1)) ((dt * dt) * v1),
              add_assoc (b_p * (a_p * v1)) ((b_p * dt) * i1) (-((b_p * dt) * i1)),
              ← sub_eq_add_neg ((b_p * dt) * i1) ((b_p * dt) * i1)]
  · rw [← h1, ← h2]
    unfold sq
    calc (a_p * b_p + dt * dt) * i1
      _ = ((dt * dt) * i1 + (a_p * b_p) * i1) + 0 := by
          rw [add_comm (a_p * b_p) (dt * dt), add_mul, add_zero]
      _ = ((dt * a_p) * v1 + (dt * dt) * i1) + ((a_p * b_p) * i1 - (a_p * dt) * v1) := by
          rw [mul_comm a_p dt, sub_eq_add_neg ((a_p * b_p) * i1) ((dt * a_p) * v1),
              add_comm ((dt * a_p) * v1) ((dt * dt) * i1),
              add_add_add_comm ((dt * dt) * i1) ((dt * a_p) * v1)
                               ((a_p * b_p) * i1) (-((dt * a_p) * v1)),
              add_neg_cancel]
      _ = dt * (a_p * v1 + dt * i1) + a_p * (b_p * i1 - dt * v1) := by
          rw [mul_add dt (a_p * v1) (dt * i1), mul_sub a_p (b_p * i1) (dt * v1),
              ← mul_assoc dt a_p v1, ← mul_assoc dt dt i1,
              ← mul_assoc a_p b_p i1, ← mul_assoc a_p dt v1]

/-- Helper (`m39_rlc_poly_identities`): Pure polynomial identities underlying exact step-size-invariant
    joint equipartition of the coupled damped R-L-C resonator. -/
theorem m39_rlc_poly_identities (C L G R dt : F) :
    let a_p := 2 * C + dt * G
    let a_m := 2 * C - dt * G
    let b_p := 2 * L + dt * R
    let b_m := 2 * L - dt * R
    let Delta := a_p * b_p + sq dt
    (L * a_m - C * b_m = C * b_p - L * a_p) ∧
    ((sq b_p * (L * sq a_p + C * sq dt) -
      (2 * (b_p * dt)) * (dt * (C * b_p - L * a_p))) +
     sq dt * (L * sq dt + C * sq b_p) = L * sq Delta) ∧
    ((sq dt * (L * sq a_p + C * sq dt) +
      (2 * (dt * a_p)) * (dt * (C * b_p - L * a_p))) +
     sq a_p * (L * sq dt + C * sq b_p) = C * sq Delta) ∧
    (((b_p * dt) * (L * sq a_p + C * sq dt) +
      (a_p * b_p - sq dt) * (dt * (C * b_p - L * a_p))) -
     (dt * a_p) * (L * sq dt + C * sq b_p) = 0) := by
  dsimp only
  let a_p := 2 * C + dt * G
  let b_p := 2 * L + dt * R
  have h_cross_sym :
      L * (2 * C - dt * G) - C * (2 * L - dt * R) = C * b_p - L * a_p := by
    have h2LC : L * (2 * C) = C * (2 * L) := by
      rw [← mul_assoc L 2 C, mul_comm L 2, mul_assoc 2 L C, mul_comm L C,
          ← mul_assoc 2 C L, mul_comm 2 C, mul_assoc C 2 L]
    have hl : L * (2 * C - dt * G) - C * (2 * L - dt * R) = C * (dt * R) - L * (dt * G) := by
      rw [mul_sub L, mul_sub C, h2LC,
          sub_eq_add_neg (C * (2 * L) - L * (dt * G)),
          neg_sub (C * (2 * L)) (C * (dt * R)),
          sub_eq_add_neg (C * (2 * L)) (L * (dt * G)),
          sub_eq_add_neg (C * (dt * R)) (C * (2 * L)),
          add_comm (C * (dt * R)) (-(C * (2 * L))),
          add_add_add_comm (C * (2 * L)) (-(L * (dt * G))) (-(C * (2 * L))) (C * (dt * R)),
          add_neg_cancel, zero_add, add_comm (-(L * (dt * G))) (C * (dt * R)), ← sub_eq_add_neg]
    have hr : C * (2 * L + dt * R) - L * (2 * C + dt * G) = C * (dt * R) - L * (dt * G) := by
      rw [mul_add C, mul_add L, h2LC,
          ← sub_add_sub_comm (C * (2 * L)) (C * (2 * L)) (C * (dt * R)) (L * (dt * G)),
          sub_self, zero_add]
    exact hl.trans hr.symm
  have h_v :
      (sq b_p * (L * sq a_p + C * sq dt) -
       (2 * (b_p * dt)) * (dt * (C * b_p - L * a_p))) +
      sq dt * (L * sq dt + C * sq b_p) = L * sq (a_p * b_p + sq dt) := by
    have t_mid :
        (2 * (b_p * dt)) * (dt * (C * b_p - L * a_p)) =
          (2 * (C * (sq b_p * sq dt))) - (L * (2 * ((a_p * b_p) * sq dt))) := by
      have p_dist : (b_p * dt) * (dt * (C * b_p - L * a_p)) =
          C * (sq b_p * sq dt) - L * ((a_p * b_p) * sq dt) := by
        unfold sq
        rw [← mul_assoc (b_p * dt) dt, mul_assoc b_p dt dt,
            mul_sub (b_p * (dt * dt)) (C * b_p) (L * a_p)]
        have q1 : (b_p * (dt * dt)) * (C * b_p) = C * ((b_p * b_p) * (dt * dt)) := by
          rw [mul_comm C b_p, mul_mul_mul_comm b_p (dt * dt) b_p C,
              mul_comm (dt * dt) C, ← mul_assoc (b_p * b_p) C (dt * dt),
              mul_comm (b_p * b_p) C, mul_assoc C (b_p * b_p) (dt * dt)]
        have q2 : (b_p * (dt * dt)) * (L * a_p) = L * ((a_p * b_p) * (dt * dt)) := by
          rw [mul_mul_mul_comm b_p (dt * dt) L a_p, mul_comm b_p L,
              mul_comm (dt * dt) a_p, mul_assoc L b_p,
              ← mul_assoc b_p a_p (dt * dt), mul_comm b_p a_p]
        rw [q1, q2]
      rw [mul_assoc 2 (b_p * dt), p_dist, mul_sub 2,
          ← mul_assoc 2 L ((a_p * b_p) * sq dt), mul_comm 2 L, mul_assoc L 2]
    have t1 : sq b_p * (L * sq a_p + C * sq dt) =
        L * sq (a_p * b_p) + C * (sq b_p * sq dt) := by
      rw [mul_add (sq b_p), ← mul_assoc (sq b_p) L (sq a_p), mul_comm (sq b_p) L,
          mul_assoc L (sq b_p) (sq a_p), mul_comm (sq b_p) (sq a_p), ← m39_sq_mul a_p b_p,
          ← mul_assoc (sq b_p) C (sq dt), mul_comm (sq b_p) C, mul_assoc C (sq b_p) (sq dt)]
    have t3 : sq dt * (L * sq dt + C * sq b_p) =
        L * sq (sq dt) + C * (sq b_p * sq dt) := by
      unfold sq at *
      rw [mul_add (dt * dt), ← mul_assoc (dt * dt) L (dt * dt), mul_comm (dt * dt) L,
          mul_assoc L (dt * dt) (dt * dt),
          ← mul_assoc (dt * dt) C (b_p * b_p), mul_comm (dt * dt) C,
          mul_assoc C (dt * dt) (b_p * b_p), mul_comm (dt * dt) (b_p * b_p)]
    rw [t1, t_mid, t3, m39_sq_add (a_p * b_p) (sq dt), mul_add L, mul_add L]
    let X1 := L * sq (a_p * b_p)
    let X2 := L * (2 * ((a_p * b_p) * sq dt))
    let X3 := L * sq (sq dt)
    let Y := C * (sq b_p * sq dt)
    show ((X1 + Y) - (2 * Y - X2)) + (X3 + Y) = (X1 + X2) + X3
    rw [m39_two_mul Y,
        sub_eq_add_neg (X1 + Y) ((Y + Y) - X2),
        neg_sub (Y + Y) X2,
        sub_eq_add_neg X2 (Y + Y), neg_add Y Y,
        add_comm X3 Y,
        ← add_assoc ((X1 + Y) + (X2 + (-Y + -Y))) Y X3]
    have h_inner_cancel : ((X1 + Y) + (X2 + (-Y + -Y))) + Y = X1 + X2 := by
      calc ((X1 + Y) + (X2 + (-Y + -Y))) + Y
        _ = (X1 + X2) + ((Y + -Y) + (-Y + Y)) := by
            rw [add_assoc (X1 + Y) (X2 + (-Y + -Y)) Y,
                add_assoc X2 (-Y + -Y) Y,
                add_assoc (-Y) (-Y) Y,
                add_add_add_comm X1 Y X2 (-Y + (-Y + Y)),
                ← add_assoc Y (-Y) (-Y + Y)]
        _ = X1 + X2 := by rw [add_neg_cancel, neg_add_cancel, add_zero, add_zero]
    rw [h_inner_cancel]
  have h_i :
      (sq dt * (L * sq a_p + C * sq dt) +
       (2 * (dt * a_p)) * (dt * (C * b_p - L * a_p))) +
      sq a_p * (L * sq dt + C * sq b_p) = C * sq (a_p * b_p + sq dt) := by
    have t_mid :
        (2 * (dt * a_p)) * (dt * (C * b_p - L * a_p)) =
          (C * (2 * ((a_p * b_p) * sq dt))) - (2 * (L * (sq a_p * sq dt))) := by
      have p_dist : (dt * a_p) * (dt * (C * b_p - L * a_p)) =
          C * ((a_p * b_p) * sq dt) - L * (sq a_p * sq dt) := by
        unfold sq
        rw [mul_comm dt a_p, ← mul_assoc (a_p * dt) dt, mul_assoc a_p dt dt,
            mul_sub (a_p * (dt * dt)) (C * b_p) (L * a_p)]
        have q1 : (a_p * (dt * dt)) * (C * b_p) = C * ((a_p * b_p) * (dt * dt)) := by
          rw [mul_mul_mul_comm a_p (dt * dt) C b_p, mul_comm a_p C,
              mul_comm (dt * dt) b_p, mul_assoc C a_p, ← mul_assoc a_p b_p (dt * dt)]
        have q2 : (a_p * (dt * dt)) * (L * a_p) = L * ((a_p * a_p) * (dt * dt)) := by
          rw [mul_comm L a_p, mul_mul_mul_comm a_p (dt * dt) a_p L,
              mul_comm (dt * dt) L, ← mul_assoc (a_p * a_p) L (dt * dt),
              mul_comm (a_p * a_p) L, mul_assoc L (a_p * a_p) (dt * dt)]
        rw [q1, q2]
      rw [mul_assoc 2 (dt * a_p), p_dist, mul_sub 2,
          ← mul_assoc 2 C ((a_p * b_p) * sq dt), mul_comm 2 C, mul_assoc C 2]
    have t1 : sq dt * (L * sq a_p + C * sq dt) =
        L * (sq a_p * sq dt) + C * sq (sq dt) := by
      unfold sq at *
      rw [mul_add (dt * dt), ← mul_assoc (dt * dt) L (a_p * a_p), mul_comm (dt * dt) L,
          mul_assoc L (dt * dt) (a_p * a_p), mul_comm (dt * dt) (a_p * a_p),
          ← mul_assoc (dt * dt) C (dt * dt), mul_comm (dt * dt) C, mul_assoc C (dt * dt) (dt * dt)]
    have t3 : sq a_p * (L * sq dt + C * sq b_p) =
        L * (sq a_p * sq dt) + C * sq (a_p * b_p) := by
      rw [mul_add (sq a_p), ← mul_assoc (sq a_p) L (sq dt), mul_comm (sq a_p) L,
          mul_assoc L (sq a_p) (sq dt),
          ← mul_assoc (sq a_p) C (sq b_p), mul_comm (sq a_p) C,
          mul_assoc C (sq a_p) (sq b_p), ← m39_sq_mul a_p b_p]
    rw [t1, t_mid, t3, m39_sq_add (a_p * b_p) (sq dt), mul_add C, mul_add C]
    let Z1 := C * sq (a_p * b_p)
    let Z2 := C * (2 * ((a_p * b_p) * sq dt))
    let Z3 := C * sq (sq dt)
    let W := L * (sq a_p * sq dt)
    show ((W + Z3) + (Z2 - 2 * W)) + (W + Z1) = (Z1 + Z2) + Z3
    rw [m39_two_mul W, sub_eq_add_neg Z2 (W + W), neg_add W W]
    calc ((W + Z3) + (Z2 + (-W + -W))) + (W + Z1)
      _ = (((Z1 + Z2) + Z3) + ((W + -W) + (-W + W))) := by
          rw [add_comm W Z1, ← add_assoc ((W + Z3) + (Z2 + (-W + -W))) Z1 W,
              add_comm ((W + Z3) + (Z2 + (-W + -W))) Z1,
              add_assoc Z1 ((W + Z3) + (Z2 + (-W + -W))) W,
              add_comm W Z3,
              add_add_add_comm Z3 W Z2 (-W + -W),
              add_comm Z3 Z2,
              add_assoc (Z2 + Z3) (W + (-W + -W)) W,
              ← add_assoc W (-W) (-W),
              add_assoc (W + -W) (-W) W,
              ← add_assoc Z1 (Z2 + Z3),
              ← add_assoc Z1 Z2 Z3]
      _ = (Z1 + Z2) + Z3 := by rw [add_neg_cancel, neg_add_cancel, add_zero, add_zero]
  have h_vi :
      ((b_p * dt) * (L * sq a_p + C * sq dt) +
       (a_p * b_p - sq dt) * (dt * (C * b_p - L * a_p))) -
      (dt * a_p) * (L * sq dt + C * sq b_p) = 0 := by
    apply sub_eq_zero_iff.mpr
    have p1 : (b_p * dt) * (L * sq a_p + C * sq dt) =
        L * (dt * (sq a_p * b_p)) + C * (dt * (b_p * sq dt)) := by
      rw [mul_add (b_p * dt)]
      have q1 : (b_p * dt) * (L * sq a_p) = L * (dt * (sq a_p * b_p)) := by
        rw [mul_mul_mul_comm b_p dt L (sq a_p), mul_comm b_p L,
            mul_assoc L b_p (dt * sq a_p),
            ← mul_assoc b_p dt (sq a_p), mul_comm b_p dt,
            mul_assoc dt b_p (sq a_p), mul_comm b_p (sq a_p)]
      have q2 : (b_p * dt) * (C * sq dt) = C * (dt * (b_p * sq dt)) := by
        rw [mul_mul_mul_comm b_p dt C (sq dt), mul_comm b_p C,
            mul_assoc C b_p (dt * sq dt), ← mul_assoc b_p dt (sq dt),
            mul_comm b_p dt, mul_assoc dt b_p (sq dt)]
      rw [q1, q2]
    have p2 : (a_p * b_p - sq dt) * (dt * (C * b_p - L * a_p)) =
        (C * (dt * (a_p * sq b_p)) - L * (dt * (sq a_p * b_p))) +
        (L * (dt * (a_p * sq dt)) - C * (dt * (b_p * sq dt))) := by
      rw [sub_mul (a_p * b_p) (sq dt),
          ← mul_assoc (a_p * b_p) dt, mul_comm (a_p * b_p) dt, mul_assoc dt (a_p * b_p),
          ← mul_assoc (sq dt) dt, mul_comm (sq dt) dt, mul_assoc dt (sq dt),
          mul_sub (a_p * b_p) (C * b_p) (L * a_p),
          mul_sub dt,
          mul_sub (sq dt) (C * b_p) (L * a_p),
          mul_sub dt]
      have r1 : dt * ((a_p * b_p) * (C * b_p)) = C * (dt * (a_p * sq b_p)) := by
        unfold sq
        rw [mul_mul_mul_comm a_p b_p C b_p, mul_comm a_p C, mul_assoc C a_p (b_p * b_p),
            ← mul_assoc dt C, mul_comm dt C, mul_assoc C dt]
      have r2 : dt * ((a_p * b_p) * (L * a_p)) = L * (dt * (sq a_p * b_p)) := by
        unfold sq
        rw [mul_comm L a_p, mul_mul_mul_comm a_p b_p a_p L, mul_comm b_p L,
            ← mul_assoc (a_p * a_p) L b_p, mul_comm (a_p * a_p) L, mul_assoc L (a_p * a_p) b_p,
            ← mul_assoc dt L, mul_comm dt L, mul_assoc L dt]
      have r3 : dt * (sq dt * (C * b_p)) = C * (dt * (b_p * sq dt)) := by
        rw [mul_comm (sq dt) (C * b_p), mul_assoc C b_p (sq dt),
            ← mul_assoc dt C, mul_comm dt C, mul_assoc C dt]
      have r4 : dt * (sq dt * (L * a_p)) = L * (dt * (a_p * sq dt)) := by
        rw [mul_comm (sq dt) (L * a_p), mul_assoc L a_p (sq dt),
            ← mul_assoc dt L, mul_comm dt L, mul_assoc L dt]
      rw [r1, r2, r3, r4,
          sub_eq_add_neg (C * (dt * (a_p * sq b_p)) - L * (dt * (sq a_p * b_p))),
          neg_sub (C * (dt * (b_p * sq dt))) (L * (dt * (a_p * sq dt)))]
    have p3 : (dt * a_p) * (L * sq dt + C * sq b_p) =
        L * (dt * (a_p * sq dt)) + C * (dt * (a_p * sq b_p)) := by
      rw [mul_add (dt * a_p)]
      have s1 : (dt * a_p) * (L * sq dt) = L * (dt * (a_p * sq dt)) := by
        rw [mul_mul_mul_comm dt a_p L (sq dt), mul_comm dt L, mul_assoc L dt]
      have s2 : (dt * a_p) * (C * sq b_p) = C * (dt * (a_p * sq b_p)) := by
        rw [mul_mul_mul_comm dt a_p C (sq b_p), mul_comm dt C, mul_assoc C dt]
      rw [s1, s2]
    rw [p1, p2, p3]
    let U1 := L * (dt * (sq a_p * b_p))
    let U2 := C * (dt * (b_p * sq dt))
    let V1 := C * (dt * (a_p * sq b_p))
    let V2 := L * (dt * (a_p * sq dt))
    show (U1 + U2) + ((V1 - U1) + (V2 - U2)) = V2 + V1
    rw [add_add_add_comm U1 U2 (V1 - U1) (V2 - U2),
        add_comm U1 (V1 - U1), sub_add_cancel V1 U1,
        add_comm U2 (V2 - U2), sub_add_cancel V2 U2, add_comm V1 V2]
  exact ⟨h_cross_sym, h_v, h_i, h_vi⟩

/-- **Theorem 39.12 (`emergent_coupled_rlc_joint_equipartition_invariance`)**:
    **Exact Step-Size-Invariant Joint Electro-Magnetic Equipartition of a Damped Coupled R-L-C Resonator**:
    Consider a coupled damped R-L-C resonator (`0 < C`, `0 < L`, `0 < G`, `0 < R`) integrated over
    ANY discrete time step `0 < dt` (even when electric and magnetic damping rates differ `G / C ≠ R / L`
    and `dt` exceeds the LC oscillation period!) via Implicit-Midpoint KCL & KVL:
    - `∀ s, C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2) + (i1 s + i0 s) / 2) + i_N s)`
    - `∀ s, L * (i1 s - i0 s) = dt * (-(R * ((i1 s + i0 s) / 2) - (v1 s + v0 s) / 2) + v_N s)`
    driven by independent uncorrelated Johnson-Nyquist thermal current and voltage fluctuations
    `E[i_N²] = (2 * G * kB_T) / dt`, `E[v_N²] = (2 * R * kB_T) / dt`, `E[i_N * v_N] = 0`.
    If at step 0 the resonator is in joint Maxwell-Boltzmann equipartition
    `E[(C v0²)/2] = kB_T / 2`, `E[(L i0²)/2] = kB_T / 2`, and `E[v0 * i0] = 0`,
    then at step 1 **ALL THREE** joint Maxwell-Boltzmann equipartition invariants are preserved
    **with ZERO `dt → 0` truncation error**:
    `E[(C v1²)/2] = kB_T / 2 ∧ E[(L i1²)/2] = kB_T / 2 ∧ E[v1 * i1] = 0`! -/
theorem emergent_coupled_rlc_joint_equipartition_invariance {Omega : Nat}
    {C L G R dt kB_T : F}
    (hC : (0 : F) < C) (hL : (0 : F) < L)
    (hG : (0 : F) < G) (hR : (0 : F) < R) (hdt : (0 : F) < dt)
    (p v0 v1 i0 i1 i_N v_N : Fin Omega → F)
    (h_cap : ∀ s : Fin Omega,
      C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2) + (i1 s + i0 s) / 2) + i_N s))
    (h_ind : ∀ s : Fin Omega,
      L * (i1 s - i0 s) = dt * (-(R * ((i1 s + i0 s) / 2) - (v1 s + v0 s) / 2) + v_N s))
    (h_vi0  : ensExpect p (fun s => v0 s * i0 s) = 0)
    (h_viN  : ensExpect p (fun s => v0 s * i_N s) = 0)
    (h_iiN  : ensExpect p (fun s => i0 s * i_N s) = 0)
    (h_vvN  : ensExpect p (fun s => v0 s * v_N s) = 0)
    (h_ivN  : ensExpect p (fun s => i0 s * v_N s) = 0)
    (h_iNvN : ensExpect p (fun s => i_N s * v_N s) = 0)
    (h_fdt_i : ensExpect p (fun s => sq (i_N s)) = (2 * G * kB_T) / dt)
    (h_fdt_v : ensExpect p (fun s => sq (v_N s)) = (2 * R * kB_T) / dt)
    (h_eqC0  : ensExpect p (fun s => (C * sq (v0 s)) / 2) = kB_T / 2)
    (h_eqL0  : ensExpect p (fun s => (L * sq (i0 s)) / 2) = kB_T / 2) :
    (ensExpect p (fun s => (C * sq (v1 s)) / 2) = kB_T / 2) ∧
    (ensExpect p (fun s => (L * sq (i1 s)) / 2) = kB_T / 2) ∧
    (ensExpect p (fun s => v1 s * i1 s) = 0) := by
  let a_p := 2 * C + dt * G
  let a_m := 2 * C - dt * G
  let b_p := 2 * L + dt * R
  let b_m := 2 * L - dt * R
  let Delta := a_p * b_p + sq dt
  let yC : Fin Omega → F := fun s => (a_m * v0 s + (-dt) * i0 s) + (2 * dt) * i_N s
  let yL : Fin Omega → F := fun s => (dt * v0 s + b_m * i0 s) + (2 * dt) * v_N s
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have hDelta_pos : (0 : F) < Delta :=
    add_pos
      (OrderedField.mul_pos
        (add_pos (OrderedField.mul_pos two_pos hC) (OrderedField.mul_pos hdt hG))
        (add_pos (OrderedField.mul_pos two_pos hL) (OrderedField.mul_pos hdt hR)))
      (sq_pos_of_ne_zero hdt_ne)
  have hDelta_ne : Delta ≠ 0 := ne_of_gt hDelta_pos
  have hDelta2_ne : sq Delta ≠ 0 := mul_ne_zero hDelta_ne hDelta_ne
  have hCv0 : C * ensExpect p (fun s => sq (v0 s)) = kB_T := by
    have h2 := congrArg (fun z => z * 2) h_eqC0
    dsimp at h2
    rw [← ensExpect_mul_const, ensExpect_congr p (fun s => div_mul_cancel _ two_ne_zero),
        ensExpect_smul, div_mul_cancel _ two_ne_zero] at h2
    exact h2
  have hLi0 : L * ensExpect p (fun s => sq (i0 s)) = kB_T := by
    have h2 := congrArg (fun z => z * 2) h_eqL0
    dsimp at h2
    rw [← ensExpect_mul_const, ensExpect_congr p (fun s => div_mul_cancel _ two_ne_zero),
        ensExpect_smul, div_mul_cancel _ two_ne_zero] at h2
    exact h2
  have hdtiN : dt * ensExpect p (fun s => sq (i_N s)) = 2 * G * kB_T := by
    rw [h_fdt_i]
    exact mul_div_cancel_left _ hdt_ne
  have hdtvN : dt * ensExpect p (fun s => sq (v_N s)) = 2 * R * kB_T := by
    rw [h_fdt_v]
    exact mul_div_cancel_left _ hdt_ne
  have h_yC2 :
      (C * L) * ensExpect p (fun s => sq (yC s)) = (L * sq a_p + C * sq dt) * kB_T := by
    have hm : ensExpect p (fun s => sq (yC s)) =
        (sq a_m * ensExpect p (fun s => sq (v0 s)) +
         sq (-dt) * ensExpect p (fun s => sq (i0 s))) +
        sq (2 * dt) * ensExpect p (fun s => i_N s * i_N s) :=
      m39_orthog_bilinear_expect p v0 i0 i_N i_N a_m (-dt) (2 * dt) a_m (-dt) (2 * dt)
        h_vi0 h_viN h_viN h_iiN h_iiN
    rw [hm, m39_sq_neg dt]
    have ht1 : (C * L) * (sq a_m * ensExpect p (fun s => sq (v0 s))) = (L * sq a_m) * kB_T := by
      calc (C * L) * (sq a_m * ensExpect p (fun s => sq (v0 s)))
        _ = (L * sq a_m) * (C * ensExpect p (fun s => sq (v0 s))) := by
            rw [mul_comm C L, mul_mul_mul_comm L C (sq a_m) _]
        _ = (L * sq a_m) * kB_T := by rw [hCv0]
    have ht2 : (C * L) * (sq dt * ensExpect p (fun s => sq (i0 s))) = (C * sq dt) * kB_T := by
      calc (C * L) * (sq dt * ensExpect p (fun s => sq (i0 s)))
        _ = (C * sq dt) * (L * ensExpect p (fun s => sq (i0 s))) :=
            mul_mul_mul_comm C L (sq dt) _
        _ = (C * sq dt) * kB_T := by rw [hLi0]
    have ht3 : (C * L) * (sq (2 * dt) * ensExpect p (fun s => i_N s * i_N s)) =
        (L * (4 * ((2 * C) * (dt * G)))) * kB_T := by
      have h2dt2 : sq (2 * dt) = (4 * dt) * dt := by
        rw [m39_sq_mul 2 dt]
        have h4 : sq (2 : F) = 4 := m39_four_eq_two_mul_two.symm
        unfold sq at h4 ⊢
        rw [h4, ← mul_assoc 4 dt dt]
      calc (C * L) * (sq (2 * dt) * ensExpect p (fun s => sq (i_N s)))
        _ = ((C * L) * (4 * dt)) * (dt * ensExpect p (fun s => sq (i_N s))) := by
            rw [h2dt2, mul_assoc (4 * dt) dt _, ← mul_assoc (C * L) (4 * dt) _]
        _ = ((C * L) * (4 * dt)) * (2 * G * kB_T) := by rw [hdtiN]
        _ = (L * (4 * ((2 * C) * (dt * G)))) * kB_T := by
            rw [← mul_assoc ((C * L) * (4 * dt)) (2 * G) kB_T]
            apply congrArg (fun z => z * kB_T)
            rw [mul_comm C L, mul_assoc L C (4 * dt), mul_assoc L (C * (4 * dt)) (2 * G),
                mul_comm C (4 * dt), mul_assoc 4 dt C,
                mul_mul_mul_comm 4 (dt * C) 2 G,
                mul_assoc 4 2 ((dt * C) * G),
                mul_comm dt C, mul_assoc C dt G, ← mul_assoc 2 C (dt * G)]
    rw [mul_add (C * L), mul_add (C * L), ht1, ht2, ht3,
        ← add_mul, ← add_mul,
        add_comm (L * sq a_m) (C * sq dt),
        add_assoc (C * sq dt) (L * sq a_m) (L * (4 * ((2 * C) * (dt * G)))),
        ← mul_add L (sq a_m) (4 * ((2 * C) * (dt * G))),
        m39_sq_sub_add_four_mul (2 * C) (dt * G),
        add_comm (C * sq dt) (L * sq a_p)]
  have h_yL2 :
      (C * L) * ensExpect p (fun s => sq (yL s)) = (L * sq dt + C * sq b_p) * kB_T := by
    have hm : ensExpect p (fun s => sq (yL s)) =
        (sq dt * ensExpect p (fun s => sq (v0 s)) +
         sq b_m * ensExpect p (fun s => sq (i0 s))) +
        sq (2 * dt) * ensExpect p (fun s => v_N s * v_N s) :=
      m39_orthog_bilinear_expect p v0 i0 v_N v_N dt b_m (2 * dt) dt b_m (2 * dt)
        h_vi0 h_vvN h_vvN h_ivN h_ivN
    rw [hm]
    have ht1 : (C * L) * (sq dt * ensExpect p (fun s => sq (v0 s))) = (L * sq dt) * kB_T := by
      calc (C * L) * (sq dt * ensExpect p (fun s => sq (v0 s)))
        _ = (L * sq dt) * (C * ensExpect p (fun s => sq (v0 s))) := by
            rw [mul_comm C L, mul_mul_mul_comm L C (sq dt) _]
        _ = (L * sq dt) * kB_T := by rw [hCv0]
    have ht2 : (C * L) * (sq b_m * ensExpect p (fun s => sq (i0 s))) = (C * sq b_m) * kB_T := by
      calc (C * L) * (sq b_m * ensExpect p (fun s => sq (i0 s)))
        _ = (C * sq b_m) * (L * ensExpect p (fun s => sq (i0 s))) :=
            mul_mul_mul_comm C L (sq b_m) _
        _ = (C * sq b_m) * kB_T := by rw [hLi0]
    have ht3 : (C * L) * (sq (2 * dt) * ensExpect p (fun s => v_N s * v_N s)) =
        (C * (4 * ((2 * L) * (dt * R)))) * kB_T := by
      have h2dt2 : sq (2 * dt) = (4 * dt) * dt := by
        rw [m39_sq_mul 2 dt]
        have h4 : sq (2 : F) = 4 := m39_four_eq_two_mul_two.symm
        unfold sq at h4 ⊢
        rw [h4, ← mul_assoc 4 dt dt]
      calc (C * L) * (sq (2 * dt) * ensExpect p (fun s => sq (v_N s)))
        _ = ((C * L) * (4 * dt)) * (dt * ensExpect p (fun s => sq (v_N s))) := by
            rw [h2dt2, mul_assoc (4 * dt) dt _, ← mul_assoc (C * L) (4 * dt) _]
        _ = ((C * L) * (4 * dt)) * (2 * R * kB_T) := by rw [hdtvN]
        _ = (C * (4 * ((2 * L) * (dt * R)))) * kB_T := by
            rw [← mul_assoc ((C * L) * (4 * dt)) (2 * R) kB_T]
            apply congrArg (fun z => z * kB_T)
            rw [mul_assoc C L (4 * dt), mul_assoc C (L * (4 * dt)) (2 * R),
                mul_comm L (4 * dt), mul_assoc 4 dt L,
                mul_mul_mul_comm 4 (dt * L) 2 R,
                mul_assoc 4 2 ((dt * L) * R),
                mul_comm dt L, mul_assoc L dt R, ← mul_assoc 2 L (dt * R)]
    rw [mul_add (C * L), mul_add (C * L), ht1, ht2, ht3,
        ← add_mul, ← add_mul,
        add_assoc (L * sq dt) (C * sq b_m) (C * (4 * ((2 * L) * (dt * R)))),
        ← mul_add C (sq b_m) (4 * ((2 * L) * (dt * R))),
        m39_sq_sub_add_four_mul (2 * L) (dt * R)]
  have h_poly := m39_rlc_poly_identities C L G R dt
  have h_yCyL :
      (C * L) * ensExpect p (fun s => yC s * yL s) = (dt * (C * b_p - L * a_p)) * kB_T := by
    have hm := m39_orthog_bilinear_expect p v0 i0 i_N v_N a_m (-dt) (2 * dt) dt b_m (2 * dt)
      h_vi0 h_viN h_vvN h_iiN h_ivN
    rw [h_iNvN, mul_zero, add_zero] at hm
    change ensExpect p (fun s => yC s * yL s) = _ at hm
    rw [hm, mul_add (C * L)]
    have ht1 : (C * L) * ((a_m * dt) * ensExpect p (fun s => sq (v0 s))) =
        (dt * (L * a_m)) * kB_T := by
      calc (C * L) * ((a_m * dt) * ensExpect p (fun s => sq (v0 s)))
        _ = (L * (a_m * dt)) * (C * ensExpect p (fun s => sq (v0 s))) := by
            rw [mul_comm C L, mul_mul_mul_comm L C (a_m * dt) _]
        _ = (dt * (L * a_m)) * kB_T := by
            rw [hCv0, mul_comm a_m dt, ← mul_assoc L dt a_m, mul_comm L dt, mul_assoc dt L a_m]
    have ht2 : (C * L) * (((-dt) * b_m) * ensExpect p (fun s => sq (i0 s))) =
        -((dt * (C * b_m)) * kB_T) := by
      calc (C * L) * (((-dt) * b_m) * ensExpect p (fun s => sq (i0 s)))
        _ = (C * ((-dt) * b_m)) * (L * ensExpect p (fun s => sq (i0 s))) :=
            mul_mul_mul_comm C L ((-dt) * b_m) _
        _ = -((dt * (C * b_m)) * kB_T) := by
            rw [hLi0, neg_mul dt b_m, mul_neg C (dt * b_m), neg_mul,
                ← mul_assoc C dt b_m, mul_comm C dt, mul_assoc dt C b_m]
    rw [ht1, ht2, ← sub_eq_add_neg, ← sub_mul, ← mul_sub dt (L * a_m) (C * b_m), h_poly.1]
  have h_cramer : ∀ s : Fin Omega,
      (Delta * v1 s = b_p * yC s - dt * yL s) ∧
      (Delta * i1 s = dt * yC s + a_p * yL s) :=
    fun s => m39_rlc_cramer_solve (h_cap s) (h_ind s)
  have h_eqC1 : ensExpect p (fun s => (C * sq (v1 s)) / 2) = kB_T / 2 := by
    have h_Dv1 :
        (C * L) * ensExpect p (fun s => sq (Delta * v1 s)) = (L * sq Delta) * kB_T := by
      have h_pt : ∀ s : Fin Omega,
          sq (Delta * v1 s) =
            (sq b_p * sq (yC s) - (2 * (b_p * dt)) * (yC s * yL s)) + sq dt * sq (yL s) := by
        intro s
        rw [(h_cramer s).1, m39_sq_sub (b_p * yC s) (dt * yL s),
            m39_sq_mul b_p (yC s), m39_sq_mul dt (yL s),
            mul_mul_mul_comm b_p (yC s) dt (yL s), mul_assoc 2 (b_p * dt) (yC s * yL s)]
      rw [ensExpect_congr p h_pt, ensExpect_add, ensExpect_sub,
          ensExpect_smul, ensExpect_smul, ensExpect_smul,
          mul_add (C * L), mul_sub (C * L),
          ← mul_assoc (C * L) (sq b_p), mul_comm (C * L) (sq b_p), mul_assoc (sq b_p) (C * L),
          ← mul_assoc (C * L) (2 * (b_p * dt)), mul_comm (C * L) (2 * (b_p * dt)),
          mul_assoc (2 * (b_p * dt)) (C * L),
          ← mul_assoc (C * L) (sq dt), mul_comm (C * L) (sq dt), mul_assoc (sq dt) (C * L),
          h_yC2, h_yCyL, h_yL2,
          ← mul_assoc (sq b_p), ← mul_assoc (2 * (b_p * dt)), ← mul_assoc (sq dt),
          ← sub_mul, ← add_mul, h_poly.2.1]
    have h_scale_lhs :
        (C * L) * ensExpect p (fun s => sq (Delta * v1 s)) =
          (L * sq Delta) * (C * ensExpect p (fun s => sq (v1 s))) := by
      have h_pt : ∀ s : Fin Omega, sq (Delta * v1 s) = sq Delta * sq (v1 s) :=
        fun s => m39_sq_mul Delta (v1 s)
      rw [ensExpect_congr p h_pt, ensExpect_smul,
          mul_comm C L, mul_mul_mul_comm L C (sq Delta) _]
    rw [h_scale_lhs] at h_Dv1
    have hCv1 : C * ensExpect p (fun s => sq (v1 s)) = kB_T :=
      m39_eq_of_mul_left_cancel (mul_ne_zero hL_ne hDelta2_ne) h_Dv1
    rw [ensExpect_div_const, ensExpect_smul, hCv1]
  have h_eqL1 : ensExpect p (fun s => (L * sq (i1 s)) / 2) = kB_T / 2 := by
    have h_Di1 :
        (C * L) * ensExpect p (fun s => sq (Delta * i1 s)) = (C * sq Delta) * kB_T := by
      have h_pt : ∀ s : Fin Omega,
          sq (Delta * i1 s) =
            (sq dt * sq (yC s) + (2 * (dt * a_p)) * (yC s * yL s)) + sq a_p * sq (yL s) := by
        intro s
        rw [(h_cramer s).2, m39_sq_add (dt * yC s) (a_p * yL s),
            m39_sq_mul dt (yC s), m39_sq_mul a_p (yL s),
            mul_mul_mul_comm dt (yC s) a_p (yL s), mul_assoc 2 (dt * a_p) (yC s * yL s)]
      rw [ensExpect_congr p h_pt, ensExpect_add, ensExpect_add,
          ensExpect_smul, ensExpect_smul, ensExpect_smul,
          mul_add (C * L), mul_add (C * L),
          ← mul_assoc (C * L) (sq dt), mul_comm (C * L) (sq dt), mul_assoc (sq dt) (C * L),
          ← mul_assoc (C * L) (2 * (dt * a_p)), mul_comm (C * L) (2 * (dt * a_p)),
          mul_assoc (2 * (dt * a_p)) (C * L),
          ← mul_assoc (C * L) (sq a_p), mul_comm (C * L) (sq a_p), mul_assoc (sq a_p) (C * L),
          h_yC2, h_yCyL, h_yL2,
          ← mul_assoc (sq dt), ← mul_assoc (2 * (dt * a_p)), ← mul_assoc (sq a_p),
          ← add_mul, ← add_mul, h_poly.2.2.1]
    have h_scale_lhs :
        (C * L) * ensExpect p (fun s => sq (Delta * i1 s)) =
          (C * sq Delta) * (L * ensExpect p (fun s => sq (i1 s))) := by
      have h_pt : ∀ s : Fin Omega, sq (Delta * i1 s) = sq Delta * sq (i1 s) :=
        fun s => m39_sq_mul Delta (i1 s)
      rw [ensExpect_congr p h_pt, ensExpect_smul, mul_mul_mul_comm C L (sq Delta) _]
    rw [h_scale_lhs] at h_Di1
    have hLi1 : L * ensExpect p (fun s => sq (i1 s)) = kB_T :=
      m39_eq_of_mul_left_cancel (mul_ne_zero hC_ne hDelta2_ne) h_Di1
    rw [ensExpect_div_const, ensExpect_smul, hLi1]
  have h_vi1 : ensExpect p (fun s => v1 s * i1 s) = 0 := by
    have h_Dvi1 :
        (C * L) * ensExpect p (fun s => (Delta * v1 s) * (Delta * i1 s)) = 0 := by
      have h_pt : ∀ s : Fin Omega,
          (Delta * v1 s) * (Delta * i1 s) =
            (((b_p * dt) * sq (yC s) + (a_p * b_p - sq dt) * (yC s * yL s)) -
             (dt * a_p) * sq (yL s)) := by
        intro s
        unfold sq
        rw [(h_cramer s).1, (h_cramer s).2,
            sub_mul (b_p * yC s) (dt * yL s) (dt * yC s + a_p * yL s),
            mul_add (b_p * yC s) (dt * yC s) (a_p * yL s),
            mul_add (dt * yL s) (dt * yC s) (a_p * yL s),
            mul_mul_mul_comm b_p (yC s) dt (yC s),
            mul_mul_mul_comm b_p (yC s) a_p (yL s), mul_comm b_p a_p,
            mul_mul_mul_comm dt (yL s) dt (yC s), mul_comm (yL s) (yC s),
            mul_mul_mul_comm dt (yL s) a_p (yL s),
            sub_eq_add_neg ((b_p * dt) * (yC s * yC s) + (a_p * b_p) * (yC s * yL s)),
            neg_add ((dt * dt) * (yC s * yL s)) ((dt * a_p) * (yL s * yL s)),
            ← add_assoc ((b_p * dt) * (yC s * yC s) + (a_p * b_p) * (yC s * yL s))
                        (-((dt * dt) * (yC s * yL s))) (-((dt * a_p) * (yL s * yL s))),
            add_assoc ((b_p * dt) * (yC s * yC s))
                      ((a_p * b_p) * (yC s * yL s)) (-((dt * dt) * (yC s * yL s))),
            ← sub_eq_add_neg ((a_p * b_p) * (yC s * yL s)) ((dt * dt) * (yC s * yL s)),
            ← sub_mul (a_p * b_p) (dt * dt) (yC s * yL s),
            ← sub_eq_add_neg]
      rw [ensExpect_congr p h_pt, ensExpect_sub, ensExpect_add,
          ensExpect_smul, ensExpect_smul, ensExpect_smul,
          mul_sub (C * L), mul_add (C * L),
          ← mul_assoc (C * L) (b_p * dt), mul_comm (C * L) (b_p * dt), mul_assoc (b_p * dt) (C * L),
          ← mul_assoc (C * L) (a_p * b_p - sq dt), mul_comm (C * L) (a_p * b_p - sq dt),
          mul_assoc (a_p * b_p - sq dt) (C * L),
          ← mul_assoc (C * L) (dt * a_p), mul_comm (C * L) (dt * a_p), mul_assoc (dt * a_p) (C * L),
          h_yC2, h_yCyL, h_yL2,
          ← mul_assoc (b_p * dt), ← mul_assoc (a_p * b_p - sq dt), ← mul_assoc (dt * a_p),
          ← add_mul, ← sub_mul, h_poly.2.2.2, zero_mul]
    have h_scale_lhs :
        (C * L) * ensExpect p (fun s => (Delta * v1 s) * (Delta * i1 s)) =
          ((C * L) * sq Delta) * ensExpect p (fun s => v1 s * i1 s) := by
      have h_pt : ∀ s : Fin Omega,
          (Delta * v1 s) * (Delta * i1 s) = sq Delta * (v1 s * i1 s) :=
        fun s => mul_mul_mul_comm Delta (v1 s) Delta (i1 s)
      rw [ensExpect_congr p h_pt, ensExpect_smul, mul_assoc (C * L) (sq Delta)]
    rw [h_scale_lhs] at h_Dvi1
    exact (m39_mul_eq_zero_iff_right (mul_ne_zero (mul_ne_zero hC_ne hL_ne) hDelta2_ne)).mp h_Dvi1
  exact ⟨h_eqC1, h_eqL1, h_vi1⟩

/-! ### Part 4: Two-Resistor Thermal Noise Heat-Transfer Second Law, Zero Self-Rectification, Nyquist Matched Bound, & Stochastic Clausius Entropy -/

/-- Helper (`m39_two_resistor_samplewise_power`):
    Under parallel KCL `(G1 + G2) * v = i_N1 + i_N2`,
    1. `i_N2 - G2 * v = -(i_N1 - G1 * v)` (exact branch-current anti-symmetry),
    2. `sq (G1 + G2) * (v * (i_N1 - G1 * v)) = (G2 * sq i_N1 - G1 * sq i_N2) + (G2 - G1) * (i_N1 * i_N2)`. -/
theorem m39_two_resistor_samplewise_power
    {G1 G2 v i_N1 i_N2 : F}
    (h_kcl : (G1 + G2) * v = i_N1 + i_N2) :
    (i_N2 - G2 * v = -(i_N1 - G1 * v)) ∧
    (sq (G1 + G2) * (v * (i_N1 - G1 * v)) =
      (G2 * sq i_N1 - G1 * sq i_N2) + (G2 - G1) * (i_N1 * i_N2)) := by
  have h_sum_zero : (i_N1 - G1 * v) + (i_N2 - G2 * v) = 0 := by
    rw [sub_add_sub_comm, ← add_mul G1 G2 v, h_kcl, sub_self]
  have h_anti : i_N2 - G2 * v = -(i_N1 - G1 * v) :=
    eq_neg_of_add_eq_zero h_sum_zero
  have h_curr_scale : (G1 + G2) * (i_N1 - G1 * v) = G2 * i_N1 - G1 * i_N2 := by
    calc (G1 + G2) * (i_N1 - G1 * v)
      _ = (G1 * i_N1 + G2 * i_N1) - G1 * ((G1 + G2) * v) := by
          rw [mul_sub, add_mul G1 G2 i_N1, ← mul_assoc (G1 + G2) G1 v,
              mul_comm (G1 + G2) G1, mul_assoc G1 (G1 + G2) v]
      _ = (G1 * i_N1 + G2 * i_N1) - (G1 * i_N1 + G1 * i_N2) := by
          rw [h_kcl, mul_add]
      _ = G2 * i_N1 - G1 * i_N2 := by
          rw [← sub_add_sub_comm (G1 * i_N1) (G1 * i_N1) (G2 * i_N1) (G1 * i_N2),
              sub_self, zero_add]
  have h_quad :
      sq (G1 + G2) * (v * (i_N1 - G1 * v)) =
        (G2 * sq i_N1 - G1 * sq i_N2) + (G2 - G1) * (i_N1 * i_N2) := by
    unfold sq
    calc ((G1 + G2) * (G1 + G2)) * (v * (i_N1 - G1 * v))
      _ = ((G1 + G2) * v) * ((G1 + G2) * (i_N1 - G1 * v)) :=
          mul_mul_mul_comm (G1 + G2) (G1 + G2) v (i_N1 - G1 * v)
      _ = (i_N1 + i_N2) * (G2 * i_N1 - G1 * i_N2) := by rw [h_kcl, h_curr_scale]
      _ = (i_N1 * (G2 * i_N1) - i_N1 * (G1 * i_N2)) +
          (i_N2 * (G2 * i_N1) - i_N2 * (G1 * i_N2)) := by
          rw [add_mul, mul_sub, mul_sub]
      _ = (G2 * (i_N1 * i_N1) - G1 * (i_N1 * i_N2)) +
          (G2 * (i_N1 * i_N2) - G1 * (i_N2 * i_N2)) := by
          rw [← mul_assoc i_N1 G2 i_N1, mul_comm i_N1 G2, mul_assoc G2 i_N1 i_N1,
              ← mul_assoc i_N1 G1 i_N2, mul_comm i_N1 G1, mul_assoc G1 i_N1 i_N2,
              ← mul_assoc i_N2 G2 i_N1, mul_comm i_N2 G2, mul_assoc G2 i_N2 i_N1,
              mul_comm i_N2 i_N1,
              ← mul_assoc i_N2 G1 i_N2, mul_comm i_N2 G1, mul_assoc G1 i_N2 i_N2]
      _ = (G2 * (i_N1 * i_N1) - G1 * (i_N2 * i_N2)) + (G2 - G1) * (i_N1 * i_N2) := by
          rw [sub_mul G2 G1 (i_N1 * i_N2),
              sub_eq_add_neg (G2 * (i_N1 * i_N1)) (G1 * (i_N1 * i_N2)),
              sub_eq_add_neg (G2 * (i_N1 * i_N2)) (G1 * (i_N2 * i_N2)),
              add_add_add_comm (G2 * (i_N1 * i_N1)) (-(G1 * (i_N1 * i_N2)))
                               (G2 * (i_N1 * i_N2)) (-(G1 * (i_N2 * i_N2))),
              add_comm (G2 * (i_N1 * i_N1)) (G2 * (i_N1 * i_N2)),
              add_add_add_comm (G2 * (i_N1 * i_N2)) (G2 * (i_N1 * i_N1))
                               (-(G1 * (i_N1 * i_N2))) (-(G1 * (i_N2 * i_N2))),
              ← sub_eq_add_neg (G2 * (i_N1 * i_N2)) (G1 * (i_N1 * i_N2)),
              ← sub_eq_add_neg (G2 * (i_N1 * i_N1)) (G1 * (i_N2 * i_N2)),
              add_comm (G2 * (i_N1 * i_N2) - G1 * (i_N1 * i_N2))]
  exact ⟨h_anti, h_quad⟩

/-- **Theorem 39.13 (`emergent_nyquist_two_temperature_heat_flow_second_law`)**:
    **Two-Resistor Thermal Noise Heat-Transfer Second Law & Zero Self-Rectification**:
    Connect two noisy resistors `(G1, kB_T1)` and `(G2, kB_T2)` (`0 < G1`, `0 < G2`, `0 < dt`)
    with independent Johnson-Nyquist current sources `i_N1, i_N2`
    (`E[i_N1²] = (2 * G1 * kB_T1) / dt`, `E[i_N2²] = (2 * G2 * kB_T2) / dt`, `E[i_N1 * i_N2] = 0`)
    in parallel (`∀ s, (G1 + G2) * v s = i_N1 s + i_N2 s`).
    For the net ensemble electrical fluctuation power `P_1_to_2 := ensExpect p (fun s => v s * (i_N1 s - G1 * v s))`
    flowing from resistor 1 into resistor 2:
    1. **Exact Stochastic Power Conservation**: `ensExpect p (fun s => v s * (i_N2 s - G2 * v s)) = - P_1_to_2`,
    2. **Exact Fluctuation Fourier Heat-Transfer Law**:
       `P_1_to_2 = ((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) * (kB_T1 - kB_T2)`
       (equivalently `(G1 + G2) * P_1_to_2 = ((2 * (G1 * G2)) / ((G1 + G2) * dt)) * (kB_T1 - kB_T2)`),
    3. **Thermal Detailed Balance / Zero Self-Rectification**:
       `P_1_to_2 = 0 ↔ kB_T1 = kB_T2` (in particular, when `kB_T1 = kB_T2`, `P_1_to_2 = 0` identically:
       thermal noise at uniform temperature can NEVER self-rectify or deliver net directed power!),
    4. **Emergent Stochastic Second Law**:
       `0 < P_1_to_2 ↔ kB_T2 < kB_T1` (fluctuation energy flows strictly from the hotter resistor to the colder resistor!). -/
theorem emergent_nyquist_two_temperature_heat_flow_second_law {Omega : Nat}
    {G1 G2 kB_T1 kB_T2 dt : F}
    (hG1 : (0 : F) < G1) (hG2 : (0 : F) < G2) (hdt : (0 : F) < dt)
    (p v i_N1 i_N2 : Fin Omega → F)
    (h_var1 : ensExpect p (fun s => sq (i_N1 s)) = (2 * G1 * kB_T1) / dt)
    (h_var2 : ensExpect p (fun s => sq (i_N2 s)) = (2 * G2 * kB_T2) / dt)
    (h_indep : ensExpect p (fun s => i_N1 s * i_N2 s) = 0)
    (h_kcl : ∀ s : Fin Omega, (G1 + G2) * v s = i_N1 s + i_N2 s) :
    let P_1_to_2 := ensExpect p (fun s => v s * (i_N1 s - G1 * v s))
    (ensExpect p (fun s => v s * (i_N2 s - G2 * v s)) = -P_1_to_2) ∧
    (P_1_to_2 = ((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) * (kB_T1 - kB_T2)) ∧
    ((G1 + G2) * P_1_to_2 = ((2 * (G1 * G2)) / ((G1 + G2) * dt)) * (kB_T1 - kB_T2)) ∧
    (kB_T1 = kB_T2 → P_1_to_2 = 0) ∧
    (P_1_to_2 = 0 ↔ kB_T1 = kB_T2) ∧
    ((0 : F) < P_1_to_2 ↔ kB_T2 < kB_T1) := by
  dsimp only
  let P_1_to_2 := ensExpect p (fun s => v s * (i_N1 s - G1 * v s))
  have hG12_pos : (0 : F) < G1 + G2 := add_pos hG1 hG2
  have hG12_ne : G1 + G2 ≠ 0 := ne_of_gt hG12_pos
  have hG12_sq_pos : (0 : F) < sq (G1 + G2) := sq_pos_of_ne_zero hG12_ne
  have hG12_sq_ne : sq (G1 + G2) ≠ 0 := ne_of_gt hG12_sq_pos
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have h_anti : ensExpect p (fun s => v s * (i_N2 s - G2 * v s)) = -P_1_to_2 := by
    calc ensExpect p (fun s => v s * (i_N2 s - G2 * v s))
      _ = ensExpect p (fun s => -(v s * (i_N1 s - G1 * v s))) :=
          ensExpect_congr p (fun s => by
            rw [(m39_two_resistor_samplewise_power (h_kcl s)).1, mul_neg])
      _ = -P_1_to_2 := ensExpect_neg p _
  have h_scaled :
      sq (G1 + G2) * P_1_to_2 = ((2 * (G1 * G2)) / dt) * (kB_T1 - kB_T2) := by
    calc sq (G1 + G2) * P_1_to_2
      _ = ensExpect p (fun s => sq (G1 + G2) * (v s * (i_N1 s - G1 * v s))) :=
          (ensExpect_smul p (sq (G1 + G2)) _).symm
      _ = ensExpect p (fun s =>
            (G2 * sq (i_N1 s) - G1 * sq (i_N2 s)) + (G2 - G1) * (i_N1 s * i_N2 s)) :=
          ensExpect_congr p (fun s => (m39_two_resistor_samplewise_power (h_kcl s)).2)
      _ = (G2 * ((2 * G1 * kB_T1) / dt) - G1 * ((2 * G2 * kB_T2) / dt)) + (G2 - G1) * 0 := by
          rw [ensExpect_add, ensExpect_sub,
              ensExpect_smul p G2, ensExpect_smul p G1, ensExpect_smul p (G2 - G1),
              h_var1, h_var2, h_indep]
      _ = ((2 * (G1 * G2)) * kB_T1) / dt - ((2 * (G1 * G2)) * kB_T2) / dt := by
          rw [mul_zero, add_zero, m39_mul_div_assoc G2, m39_mul_div_assoc G1]
          have c1 : G2 * (2 * G1 * kB_T1) = (2 * (G1 * G2)) * kB_T1 := by
            rw [← mul_assoc G2 (2 * G1) kB_T1, mul_comm G2 (2 * G1), mul_assoc 2 G1 G2]
          have c2 : G1 * (2 * G2 * kB_T2) = (2 * (G1 * G2)) * kB_T2 := by
            rw [← mul_assoc G1 (2 * G2) kB_T2, ← mul_assoc G1 2 G2, mul_comm G1 2, mul_assoc 2 G1 G2]
          rw [c1, c2]
      _ = ((2 * (G1 * G2)) / dt) * (kB_T1 - kB_T2) := by
          rw [← m39_sub_div, ← mul_sub (2 * (G1 * G2)) kB_T1 kB_T2,
              div_eq_mul_inv ((2 * (G1 * G2)) * (kB_T1 - kB_T2)) dt,
              mul_assoc (2 * (G1 * G2)) (kB_T1 - kB_T2) (inv dt),
              mul_comm (kB_T1 - kB_T2) (inv dt),
              ← mul_assoc (2 * (G1 * G2)) (inv dt) (kB_T1 - kB_T2),
              ← div_eq_mul_inv (2 * (G1 * G2)) dt]
  have h_law : P_1_to_2 = ((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) * (kB_T1 - kB_T2) := by
    apply m39_eq_of_mul_left_cancel hG12_sq_ne
    rw [h_scaled]
    calc ((2 * (G1 * G2)) / dt) * (kB_T1 - kB_T2)
      _ = (sq (G1 + G2) * ((2 * (G1 * G2)) / (sq (G1 + G2) * dt))) * (kB_T1 - kB_T2) := by
          apply congrArg (fun z => z * (kB_T1 - kB_T2))
          rw [div_eq_mul_inv (2 * (G1 * G2)) (sq (G1 + G2) * dt),
              m39_inv_mul hG12_sq_ne hdt_ne,
              ← mul_assoc (2 * (G1 * G2)) (inv (sq (G1 + G2))) (inv dt),
              ← mul_assoc (sq (G1 + G2)) ((2 * (G1 * G2)) * inv (sq (G1 + G2))) (inv dt),
              mul_comm (2 * (G1 * G2)) (inv (sq (G1 + G2))),
              ← mul_assoc (sq (G1 + G2)) (inv (sq (G1 + G2))) (2 * (G1 * G2)),
              mul_inv_cancel hG12_sq_ne, one_mul, ← div_eq_mul_inv]
      _ = sq (G1 + G2) * (((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) * (kB_T1 - kB_T2)) :=
          mul_assoc _ _ _
  have h_law_gsum :
      (G1 + G2) * P_1_to_2 = ((2 * (G1 * G2)) / ((G1 + G2) * dt)) * (kB_T1 - kB_T2) := by
    apply m39_eq_of_mul_left_cancel hG12_ne
    have h_sq_assoc : (G1 + G2) * ((G1 + G2) * P_1_to_2) = sq (G1 + G2) * P_1_to_2 :=
      (mul_assoc (G1 + G2) (G1 + G2) P_1_to_2).symm
    rw [h_sq_assoc, h_scaled]
    calc ((2 * (G1 * G2)) / dt) * (kB_T1 - kB_T2)
      _ = ((G1 + G2) * ((2 * (G1 * G2)) / ((G1 + G2) * dt))) * (kB_T1 - kB_T2) := by
          apply congrArg (fun z => z * (kB_T1 - kB_T2))
          rw [div_eq_mul_inv (2 * (G1 * G2)) ((G1 + G2) * dt),
              m39_inv_mul hG12_ne hdt_ne,
              ← mul_assoc (2 * (G1 * G2)) (inv (G1 + G2)) (inv dt),
              ← mul_assoc (G1 + G2) ((2 * (G1 * G2)) * inv (G1 + G2)) (inv dt),
              mul_comm (2 * (G1 * G2)) (inv (G1 + G2)),
              ← mul_assoc (G1 + G2) (inv (G1 + G2)) (2 * (G1 * G2)),
              mul_inv_cancel hG12_ne, one_mul, ← div_eq_mul_inv]
      _ = (G1 + G2) * (((2 * (G1 * G2)) / ((G1 + G2) * dt)) * (kB_T1 - kB_T2)) :=
          mul_assoc _ _ _
  have h_coeff_pos : (0 : F) < (2 * (G1 * G2)) / (sq (G1 + G2) * dt) :=
    div_pos (OrderedField.mul_pos two_pos (OrderedField.mul_pos hG1 hG2))
            (OrderedField.mul_pos hG12_sq_pos hdt)
  have h_coeff_ne : (2 * (G1 * G2)) / (sq (G1 + G2) * dt) ≠ 0 := ne_of_gt h_coeff_pos
  have h_zero_iff : P_1_to_2 = 0 ↔ kB_T1 = kB_T2 := by
    rw [h_law]
    exact (m39_mul_eq_zero_iff_right h_coeff_ne).trans sub_eq_zero_iff
  have h_second_law : (0 : F) < P_1_to_2 ↔ kB_T2 < kB_T1 := by
    rw [h_law]
    constructor
    · intro hP
      have h_sub_pos : (0 : F) < kB_T1 - kB_T2 := by
        have hm := OrderedField.mul_pos (inv_pos h_coeff_pos) hP
        rw [← mul_assoc, inv_mul_cancel h_coeff_ne, one_mul] at hm
        exact hm
      exact lt_of_sub_pos h_sub_pos
    · intro hlt
      exact OrderedField.mul_pos h_coeff_pos (sub_pos_of_lt hlt)
  exact ⟨h_anti, h_law, h_law_gsum, h_zero_iff.mpr, h_zero_iff, h_second_law⟩

/-- **Theorem 39.14 (`emergent_nyquist_universal_matched_power_bound`)**:
    **Nyquist 1928 Universal Conductance-Independent Maximum Thermal Power Theorem**:
    Under the hypotheses of `emergent_nyquist_two_temperature_heat_flow_second_law`:
    1. Exact Impedance-Matching Quantum-Channel Decomposition:
       `P_1_to_2 = ((4 * (G1 * G2)) / sq (G1 + G2)) * ((kB_T1 - kB_T2) / (2 * dt))`,
    2. Universal Conductance-Independent Upper Bound (for `kB_T2 ≤ kB_T1`):
       `P_1_to_2 ≤ (kB_T1 - kB_T2) / (2 * dt)`,
    3. Conductance-Independent Matched-Load Equality (`G1 = G2`):
       `G1 = G2 → P_1_to_2 = (kB_T1 - kB_T2) / (2 * dt)` (strictly independent of `G1`!). -/
theorem emergent_nyquist_universal_matched_power_bound {Omega : Nat}
    {G1 G2 kB_T1 kB_T2 dt : F}
    (hG1 : (0 : F) < G1) (hG2 : (0 : F) < G2) (hdt : (0 : F) < dt)
    (p v i_N1 i_N2 : Fin Omega → F)
    (h_var1 : ensExpect p (fun s => sq (i_N1 s)) = (2 * G1 * kB_T1) / dt)
    (h_var2 : ensExpect p (fun s => sq (i_N2 s)) = (2 * G2 * kB_T2) / dt)
    (h_indep : ensExpect p (fun s => i_N1 s * i_N2 s) = 0)
    (h_kcl : ∀ s : Fin Omega, (G1 + G2) * v s = i_N1 s + i_N2 s) :
    let P_1_to_2 := ensExpect p (fun s => v s * (i_N1 s - G1 * v s))
    (P_1_to_2 = ((4 * (G1 * G2)) / sq (G1 + G2)) * ((kB_T1 - kB_T2) / (2 * dt))) ∧
    (kB_T2 ≤ kB_T1 → P_1_to_2 ≤ (kB_T1 - kB_T2) / (2 * dt)) ∧
    (G1 = G2 → P_1_to_2 = (kB_T1 - kB_T2) / (2 * dt)) := by
  have h_law := (emergent_nyquist_two_temperature_heat_flow_second_law
    hG1 hG2 hdt p v i_N1 i_N2 h_var1 h_var2 h_indep h_kcl).2.1
  dsimp only at h_law ⊢
  have hG12_pos : (0 : F) < G1 + G2 := add_pos hG1 hG2
  have hG12_ne : G1 + G2 ≠ 0 := ne_of_gt hG12_pos
  have hG12_sq_pos : (0 : F) < sq (G1 + G2) := sq_pos_of_ne_zero hG12_ne
  have hG12_sq_ne : sq (G1 + G2) ≠ 0 := ne_of_gt hG12_sq_pos
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have h2dt_pos : (0 : F) < 2 * dt := OrderedField.mul_pos two_pos hdt
  have h2dt_ne : 2 * dt ≠ 0 := ne_of_gt h2dt_pos
  have h_decomp :
      ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) =
        ((4 * (G1 * G2)) / sq (G1 + G2)) * ((kB_T1 - kB_T2) / (2 * dt)) := by
    rw [h_law, m39_div_mul_div hG12_sq_ne h2dt_ne]
    calc ((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) * (kB_T1 - kB_T2)
      _ = ((2 * (G1 * G2)) * (kB_T1 - kB_T2)) / (sq (G1 + G2) * dt) := by
          rw [div_eq_mul_inv, div_eq_mul_inv,
              mul_assoc (2 * (G1 * G2)) (inv (sq (G1 + G2) * dt)) (kB_T1 - kB_T2),
              mul_comm (inv (sq (G1 + G2) * dt)) (kB_T1 - kB_T2),
              ← mul_assoc]
      _ = ((4 * (G1 * G2)) * (kB_T1 - kB_T2)) / (sq (G1 + G2) * (2 * dt)) := by
          rw [m39_four_eq_two_mul_two, mul_assoc 2 2 (G1 * G2),
              mul_assoc 2 (2 * (G1 * G2)) (kB_T1 - kB_T2),
              ← mul_assoc (sq (G1 + G2)) 2 dt, mul_comm (sq (G1 + G2)) 2,
              mul_assoc 2 (sq (G1 + G2)) dt,
              div_eq_mul_inv (2 * ((2 * (G1 * G2)) * (kB_T1 - kB_T2))),
              m39_inv_mul two_ne_zero (mul_ne_zero hG12_sq_ne hdt_ne),
              mul_mul_mul_comm 2 ((2 * (G1 * G2)) * (kB_T1 - kB_T2)) (inv 2) _,
              mul_inv_cancel two_ne_zero, one_mul, ← div_eq_mul_inv]
  have h_deficit :
      1 - (4 * (G1 * G2)) / sq (G1 + G2) = sq (G1 - G2) / sq (G1 + G2) := by
    rw [← m39_div_self hG12_sq_ne, ← m39_sub_div, ← m39_sq_sub_add_four_mul G1 G2,
        add_sub_cancel]
  refine ⟨h_decomp, ?_, ?_⟩
  · intro hT_le
    apply hyst_sub_nonneg_iff.mp
    rw [h_decomp]
    have h_diff :
        (kB_T1 - kB_T2) / (2 * dt) -
          ((4 * (G1 * G2)) / sq (G1 + G2)) * ((kB_T1 - kB_T2) / (2 * dt)) =
        (sq (G1 - G2) / sq (G1 + G2)) * ((kB_T1 - kB_T2) / (2 * dt)) := by
      calc (kB_T1 - kB_T2) / (2 * dt) -
             ((4 * (G1 * G2)) / sq (G1 + G2)) * ((kB_T1 - kB_T2) / (2 * dt))
        _ = (1 - (4 * (G1 * G2)) / sq (G1 + G2)) * ((kB_T1 - kB_T2) / (2 * dt)) := by
            rw [sub_mul, one_mul]
        _ = (sq (G1 - G2) / sq (G1 + G2)) * ((kB_T1 - kB_T2) / (2 * dt)) := by
            rw [h_deficit]
    rw [h_diff]
    exact mul_nonneg
      (m39_div_nonneg (sq_nonneg (G1 - G2)) hG12_sq_pos)
      (m39_div_nonneg (hyst_sub_nonneg_iff.mpr hT_le) h2dt_pos)
  · intro h_eqG
    rw [h_decomp, h_eqG]
    have h_match : (4 * (G2 * G2)) / sq (G2 + G2) = 1 := by
      have h_num_den : 4 * (G2 * G2) = sq (G2 + G2) := by
        rw [← m39_sq_sub_add_four_mul G2 G2, sub_self, m39_sq_zero, zero_add]
      rw [h_num_den]
      have h2G_ne : G2 + G2 ≠ 0 := ne_of_gt (add_pos hG2 hG2)
      exact m39_div_self (mul_ne_zero h2G_ne h2G_ne)
    rw [h_match, one_mul]

/-- **Theorem 39.15 (`emergent_two_temperature_stochastic_clausius_entropy_production`)**:
    **Emergent Two-Temperature Stochastic Clausius Entropy Production Theorem**:
    For positive absolute thermal energy scales `0 < kB_T1` and `0 < kB_T2`, the net stochastic
    Clausius entropy production rate `P_1_to_2 / kB_T2 - P_1_to_2 / kB_T1` satisfies:
    1. Exact Sum-of-Squares Formula:
       `P_1_to_2 / kB_T2 - P_1_to_2 / kB_T1 = ((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) * (sq (kB_T1 - kB_T2) / (kB_T1 * kB_T2))`,
    2. Unconditional Second-Law Non-Negativity: `0 ≤ P_1_to_2 / kB_T2 - P_1_to_2 / kB_T1`,
    3. Strict Positivity off Isothermal Equilibrium:
       `0 < P_1_to_2 / kB_T2 - P_1_to_2 / kB_T1 ↔ kB_T1 ≠ kB_T2`! -/
theorem emergent_two_temperature_stochastic_clausius_entropy_production {Omega : Nat}
    {G1 G2 kB_T1 kB_T2 dt : F}
    (hG1 : (0 : F) < G1) (hG2 : (0 : F) < G2) (hdt : (0 : F) < dt)
    (hT1 : (0 : F) < kB_T1) (hT2 : (0 : F) < kB_T2)
    (p v i_N1 i_N2 : Fin Omega → F)
    (h_var1 : ensExpect p (fun s => sq (i_N1 s)) = (2 * G1 * kB_T1) / dt)
    (h_var2 : ensExpect p (fun s => sq (i_N2 s)) = (2 * G2 * kB_T2) / dt)
    (h_indep : ensExpect p (fun s => i_N1 s * i_N2 s) = 0)
    (h_kcl : ∀ s : Fin Omega, (G1 + G2) * v s = i_N1 s + i_N2 s) :
    let P_1_to_2 := ensExpect p (fun s => v s * (i_N1 s - G1 * v s))
    (P_1_to_2 / kB_T2 - P_1_to_2 / kB_T1 =
      ((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) *
        (sq (kB_T1 - kB_T2) / (kB_T1 * kB_T2))) ∧
    ((0 : F) ≤ P_1_to_2 / kB_T2 - P_1_to_2 / kB_T1) ∧
    ((0 : F) < P_1_to_2 / kB_T2 - P_1_to_2 / kB_T1 ↔ kB_T1 ≠ kB_T2) := by
  have h_law := (emergent_nyquist_two_temperature_heat_flow_second_law
    hG1 hG2 hdt p v i_N1 i_N2 h_var1 h_var2 h_indep h_kcl).2.1
  dsimp only at h_law ⊢
  have hT1_ne : kB_T1 ≠ 0 := ne_of_gt hT1
  have hT2_ne : kB_T2 ≠ 0 := ne_of_gt hT2
  have hT12_pos : (0 : F) < kB_T1 * kB_T2 := OrderedField.mul_pos hT1 hT2
  have hG12_sq_pos : (0 : F) < sq (G1 + G2) := sq_pos_of_ne_zero (ne_of_gt (add_pos hG1 hG2))
  have h_coeff_pos : (0 : F) < (2 * (G1 * G2)) / (sq (G1 + G2) * dt) :=
    div_pos (OrderedField.mul_pos two_pos (OrderedField.mul_pos hG1 hG2))
            (OrderedField.mul_pos hG12_sq_pos hdt)
  have h_inv_diff : inv kB_T2 - inv kB_T1 = (kB_T1 - kB_T2) / (kB_T1 * kB_T2) := by
    apply eq_of_mul_right_cancel (ne_of_gt hT12_pos)
    rw [div_mul_cancel _ (ne_of_gt hT12_pos), sub_mul]
    have t1 : inv kB_T2 * (kB_T1 * kB_T2) = kB_T1 := by
      rw [mul_comm kB_T1 kB_T2, ← mul_assoc, inv_mul_cancel hT2_ne, one_mul]
    have t2 : inv kB_T1 * (kB_T1 * kB_T2) = kB_T2 := by
      rw [← mul_assoc, inv_mul_cancel hT1_ne, one_mul]
    rw [t1, t2]
  have h_sos :
      ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) / kB_T2 -
        ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) / kB_T1 =
        ((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) *
          (sq (kB_T1 - kB_T2) / (kB_T1 * kB_T2)) := by
    calc ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) / kB_T2 -
           ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) / kB_T1
      _ = ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) * (inv kB_T2 - inv kB_T1) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub]
      _ = (((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) * (kB_T1 - kB_T2)) *
            ((kB_T1 - kB_T2) / (kB_T1 * kB_T2)) := by
          rw [h_law, h_inv_diff]
      _ = ((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) *
            (sq (kB_T1 - kB_T2) / (kB_T1 * kB_T2)) := by
          rw [mul_assoc, m39_mul_div_assoc (kB_T1 - kB_T2) (kB_T1 - kB_T2) (kB_T1 * kB_T2)]
          rfl
  have h_nn :
      (0 : F) ≤ ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) / kB_T2 -
                  ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) / kB_T1 := by
    rw [h_sos]
    exact mul_nonneg (le_of_lt h_coeff_pos)
                     (m39_div_nonneg (sq_nonneg (kB_T1 - kB_T2)) hT12_pos)
  have h_strict :
      ((0 : F) < ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) / kB_T2 -
                   ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) / kB_T1) ↔
        kB_T1 ≠ kB_T2 := by
    rw [h_sos]
    constructor
    · intro hpos heq
      rw [heq, sub_self, m39_sq_zero, m39_zero_div, mul_zero] at hpos
      exact OrderedField.lt_irrefl 0 hpos
    · intro hne
      have h_sub_ne : kB_T1 - kB_T2 ≠ 0 := fun h0 => hne (sub_eq_zero_iff.mp h0)
      exact OrderedField.mul_pos h_coeff_pos
        (div_pos (sq_pos_of_ne_zero h_sub_ne) hT12_pos)
  exact ⟨h_sos, h_nn, h_strict⟩

end FluctuationDissipationAndEquipartitionModule
