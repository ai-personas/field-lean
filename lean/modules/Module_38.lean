/-! ## Module 38: Emergent Manley-Rowe Three-Wave Parametric Power-Frequency Invariants, Up-Converter Conversion Gain, & Difference-Frequency Negative-Resistance Parametric Amplification -/

section ManleyRoweParametricMixingModule

variable {F : Type u} [OrderedField F]

/-! ### Local Algebraic, Division, Complex-Quadrature, & Natural-Harmonic Helpers (`m38_`) -/

/-- Helper (`m38_one_ne_zero`): `1 ≠ 0` in any `OrderedField F`. -/
private theorem m38_one_ne_zero : (1 : F) ≠ 0 :=
  ne_of_gt OrderedField.zero_lt_one

/-- Helper (`m38_eq_of_mul_left_cancel`): Left multiplicative cancellation for `k ≠ 0`. -/
private theorem m38_eq_of_mul_left_cancel {a b k : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

/-- Helper (`m38_eq_zero_of_mul_right`): `a * k = 0` with `k ≠ 0` forces `a = 0` constructively. -/
theorem m38_eq_zero_of_mul_right {a k : F} (hk : k ≠ 0) (h : a * k = 0) : a = 0 :=
  eq_of_mul_right_cancel hk (h.trans (zero_mul k).symm)

/-- Helper (`m38_div_self`): `a / a = 1` for `a ≠ 0`. -/
private theorem m38_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

/-- Helper (`m38_neg_div`): `(-a) / b = -(a / b)`. -/
private theorem m38_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]

/-- Helper (`m38_add_div`): `(a + b) / c = a / c + b / c`. -/
private theorem m38_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- Helper (`m38_sub_div`): `(a - b) / c = a / c - b / c`. -/
private theorem m38_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- Helper (`m38_mul_div_assoc`): `(a * b) / c = a * (b / c)`. -/
private theorem m38_mul_div_assoc (a b c : F) : (a * b) / c = a * (b / c) := by
  rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]

/-- Helper (`m38_mul_div_cancel_left`): `(b * a) / b = a` for `b ≠ 0`. -/
private theorem m38_mul_div_cancel_left (a : F) {b : F} (hb : b ≠ 0) : (b * a) / b = a := by
  rw [mul_comm b a, mul_div_cancel_right a hb]

/-- Helper (`m38_div_nonneg`): `0 ≤ a / b` when `0 ≤ a` and `0 < b`. -/
private theorem m38_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

/-- Helper (`m38_neg_lt_zero_of_pos`): `0 < a → -a < 0`. -/
private theorem m38_neg_lt_zero_of_pos {a : F} (ha : (0 : F) < a) : -a < 0 := by
  have h := OrderedField.add_lt_add_left ha (-a)
  rw [add_zero, neg_add_cancel] at h
  exact h

/-- Helper (`m38_finSum_div`): Division distributes over arbitrary finite sums `finSum n`. -/
private theorem m38_finSum_div (n : Nat) (f : Fin n → F) (c : F) :
    finSum n (fun i => f i / c) = (finSum n f) / c := by
  rw [div_eq_mul_inv, mul_comm _ (inv c), mul_finSum]
  apply finSum_congr
  intro i
  rw [mul_comm (inv c) (f i), ← div_eq_mul_inv]

/-- Helper (`m38_cumTrajectorySum_telescope`):
    If `E (k + 1) - E k = d k` for all `k`, then `cumTrajectorySum d K = E K - E 0`. -/
theorem m38_cumTrajectorySum_telescope (E d : Nat → F)
    (h_step : ∀ k : Nat, E (k + 1) - E k = d k) :
    ∀ K : Nat, cumTrajectorySum d K = E K - E 0
  | 0 => (sub_self (E 0)).symm
  | k + 1 => by
    show cumTrajectorySum d k + d k = E (k + 1) - E 0
    rw [m38_cumTrajectorySum_telescope E d h_step k, ← h_step k,
        add_comm (E k - E 0) (E (k + 1) - E k),
        sub_add_sub_cancel (E (k + 1)) (E k) (E 0)]

/-- Helper (`m38_cumTrajectorySum_add`): Additivity of `cumTrajectorySum`. -/
private theorem m38_cumTrajectorySum_add (f g : Nat → F) :
    ∀ K : Nat, cumTrajectorySum (fun k => f k + g k) K =
      cumTrajectorySum f K + cumTrajectorySum g K
  | 0 => (add_zero (0 : F)).symm
  | k + 1 => by
    show cumTrajectorySum (fun j => f j + g j) k + (f k + g k) =
         (cumTrajectorySum f k + f k) + (cumTrajectorySum g k + g k)
    rw [m38_cumTrajectorySum_add f g k]
    exact add_add_add_comm _ _ _ _

/-- Helper (`m38_cumTrajectorySum_neg`): Negation commutes with `cumTrajectorySum`. -/
private theorem m38_cumTrajectorySum_neg (f : Nat → F) :
    ∀ K : Nat, cumTrajectorySum (fun k => -(f k)) K = -(cumTrajectorySum f K)
  | 0 => (neg_zero (F := F)).symm
  | k + 1 => by
    show cumTrajectorySum (fun j => -(f j)) k + (-(f k)) =
         -(cumTrajectorySum f k + f k)
    rw [m38_cumTrajectorySum_neg f k]
    exact (neg_add _ _).symm

/-- Helper (`m38_mul_cumTrajectorySum`): Scalar multiplication distributes over `cumTrajectorySum`. -/
private theorem m38_mul_cumTrajectorySum (c : F) (f : Nat → F) :
    ∀ K : Nat, c * cumTrajectorySum f K = cumTrajectorySum (fun k => c * f k) K
  | 0 => mul_zero c
  | k + 1 => by
    show c * (cumTrajectorySum f k + f k) =
         cumTrajectorySum (fun j => c * f j) k + c * f k
    rw [mul_add, m38_mul_cumTrajectorySum c f k]

/-- Helper (`m38_diff_sq`): `(a - b) * (a + b) = sq a - sq b`. -/
private theorem m38_diff_sq (a b : F) : (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

/-- Helper (`m38_sub_mul_sub`): `(a - b) * (c - d) = (a * c + b * d) - (a * d + b * c)`. -/
private theorem m38_sub_mul_sub (a b c d : F) :
    (a - b) * (c - d) = (a * c + b * d) - (a * d + b * c) := by
  calc (a - b) * (c - d)
    _ = (a - b) * c - (a - b) * d := mul_sub (a - b) c d
    _ = (a * c - b * c) + (-((a - b) * d)) := by
        rw [sub_mul a b c, sub_eq_add_neg (a * c - b * c) ((a - b) * d)]
    _ = (a * c - b * c) + (b * d - a * d) := by
        rw [sub_mul a b d, neg_sub (a * d) (b * d)]
    _ = (a * c + b * d) - (b * c + a * d) := sub_add_sub_comm (a * c) (b * c) (b * d) (a * d)
    _ = (a * c + b * d) - (a * d + b * c) := by rw [add_comm (b * c) (a * d)]

/-- Helper (`m38_add_mul_add`): `(a + b) * (c + d) = (a * c + b * d) + (a * d + b * c)`. -/
private theorem m38_add_mul_add (a b c d : F) :
    (a + b) * (c + d) = (a * c + b * d) + (a * d + b * c) := by
  calc (a + b) * (c + d)
    _ = (a * c + b * c) + (a * d + b * d) := by rw [mul_add, add_mul, add_mul]
    _ = (a * c + a * d) + (b * c + b * d) := add_add_add_comm _ _ _ _
    _ = (a * c + a * d) + (b * d + b * c) := by rw [add_comm (b * c) (b * d)]
    _ = (a * c + b * d) + (a * d + b * c) := add_add_add_comm _ _ _ _

/-- Helper (`m38_cmulX`): Real part of 2D quadrature product `(x1 + i y1)(x2 + i y2)`. -/
def m38_cmulX (x1 y1 x2 y2 : F) : F := x1 * x2 - y1 * y2

/-- Helper (`m38_cmulY`): Imaginary part of 2D quadrature product `(x1 + i y1)(x2 + i y2)`. -/
def m38_cmulY (x1 y1 x2 y2 : F) : F := x1 * y2 + y1 * x2

/-- Helper (`m38_cdot`): 2D Euclidean quadrature inner product `Re(conj(u) * v) = uX * vX + uY * vY`. -/
def m38_cdot (uX uY vX vY : F) : F := uX * vX + uY * vY

/-- Helper (`m38_cwedge`): 2D symplectic quadrature torque `Im(conj(v) * u) = uY * vX - uX * vY`. -/
def m38_cwedge (uX uY vX vY : F) : F := uY * vX - uX * vY

/-- Planar `SO(2)` cosine-sine quadrature X-rotation `x' = c * x - s * y`. -/
def threeWaveRotX (c s x y : F) : F := c * x - s * y

/-- Planar `SO(2)` cosine-sine quadrature Y-rotation `y' = s * x + c * y`. -/
def threeWaveRotY (c s x y : F) : F := s * x + c * y

/-- Helper (`m38_rotQuad_as_cmul`): Planar `SO(2)` rotation `(threeWaveRotX, threeWaveRotY)` equals `(m38_cmulX, m38_cmulY)`. -/
theorem m38_rotQuad_as_cmul (c s x y : F) :
    threeWaveRotX c s x y = m38_cmulX c s x y ∧ threeWaveRotY c s x y = m38_cmulY c s x y := by
  refine ⟨rfl, ?_⟩
  unfold threeWaveRotY m38_cmulY
  exact add_comm (s * x) (c * y)

/-- Helper (`m38_cmul_comm`): Commutativity of 2D quadrature multiplication. -/
theorem m38_cmul_comm (a b c d : F) :
    m38_cmulX a b c d = m38_cmulX c d a b ∧ m38_cmulY a b c d = m38_cmulY c d a b := by
  unfold m38_cmulX m38_cmulY
  refine ⟨by rw [mul_comm a c, mul_comm b d], ?_⟩
  rw [mul_comm a d, mul_comm b c, add_comm (d * a) (c * b)]

/-- Helper (`m38_cmul_assoc`): Associativity of 2D quadrature multiplication. -/
theorem m38_cmul_assoc (a1 b1 a2 b2 a3 b3 : F) :
    m38_cmulX (m38_cmulX a1 b1 a2 b2) (m38_cmulY a1 b1 a2 b2) a3 b3 =
      m38_cmulX a1 b1 (m38_cmulX a2 b2 a3 b3) (m38_cmulY a2 b2 a3 b3) ∧
    m38_cmulY (m38_cmulX a1 b1 a2 b2) (m38_cmulY a1 b1 a2 b2) a3 b3 =
      m38_cmulY a1 b1 (m38_cmulX a2 b2 a3 b3) (m38_cmulY a2 b2 a3 b3) := by
  unfold m38_cmulX m38_cmulY
  constructor
  · have h_rearr : ∀ p q r s : F, (p - q) - (r + s) = (p - r) - (s + q) := by
      intro p q r s
      calc (p - q) - (r + s)
        _ = (p + (-q)) + ((-r) + (-s)) := by
            rw [sub_eq_add_neg (p - q) (r + s), sub_eq_add_neg p q, neg_add r s]
        _ = (p + (-r)) + ((-q) + (-s)) := add_add_add_comm p (-q) (-r) (-s)
        _ = (p + (-r)) + ((-s) + (-q)) := by rw [add_comm (-q) (-s)]
        _ = (p - r) - (s + q) := by
            rw [← sub_eq_add_neg p r, ← neg_add s q, ← sub_eq_add_neg (p - r) (s + q)]
    calc (a1 * a2 - b1 * b2) * a3 - (a1 * b2 + b1 * a2) * b3
      _ = ((a1 * a2) * a3 - (b1 * b2) * a3) - ((a1 * b2) * b3 + (b1 * a2) * b3) := by
          rw [sub_mul, add_mul]
      _ = (a1 * (a2 * a3) - b1 * (b2 * a3)) - (a1 * (b2 * b3) + b1 * (a2 * b3)) := by
          rw [mul_assoc a1 a2 a3, mul_assoc b1 b2 a3, mul_assoc a1 b2 b3, mul_assoc b1 a2 b3]
      _ = (a1 * (a2 * a3) - a1 * (b2 * b3)) - (b1 * (a2 * b3) + b1 * (b2 * a3)) :=
          h_rearr _ _ _ _
      _ = a1 * (a2 * a3 - b2 * b3) - b1 * (a2 * b3 + b2 * a3) := by
          rw [← mul_sub, ← mul_add]
  · have h_rearr : ∀ p q r s : F, (p - q) + (r + s) = (r + p) + (s - q) := by
      intro p q r s
      calc (p - q) + (r + s)
        _ = (p + (-q)) + (r + s) := by rw [sub_eq_add_neg p q]
        _ = (p + r) + ((-q) + s) := add_add_add_comm p (-q) r s
        _ = (r + p) + (s - q) := by rw [add_comm p r, add_comm (-q) s, ← sub_eq_add_neg s q]
    calc (a1 * a2 - b1 * b2) * b3 + (a1 * b2 + b1 * a2) * a3
      _ = ((a1 * a2) * b3 - (b1 * b2) * b3) + ((a1 * b2) * a3 + (b1 * a2) * a3) := by
          rw [sub_mul, add_mul]
      _ = (a1 * (a2 * b3) - b1 * (b2 * b3)) + (a1 * (b2 * a3) + b1 * (a2 * a3)) := by
          rw [mul_assoc a1 a2 b3, mul_assoc b1 b2 b3, mul_assoc a1 b2 a3, mul_assoc b1 a2 a3]
      _ = (a1 * (b2 * a3) + a1 * (a2 * b3)) + (b1 * (a2 * a3) - b1 * (b2 * b3)) :=
          h_rearr _ _ _ _
      _ = (a1 * (a2 * b3) + a1 * (b2 * a3)) + (b1 * (a2 * a3) - b1 * (b2 * b3)) := by
          rw [add_comm (a1 * (b2 * a3)) (a1 * (a2 * b3))]
      _ = a1 * (a2 * b3 + b2 * a3) + b1 * (a2 * a3 - b2 * b3) := by
          rw [← mul_add, ← mul_sub]

/-- Helper (`m38_cmul_four_interchange`):
    `(w1 * z1) * (w2 * z2) = (w1 * w2) * (z1 * z2)` for 2D quadrature pairs! -/
theorem m38_cmul_four_interchange (c1 s1 x1 y1 c2 s2 x2 y2 : F) :
    m38_cmulX (m38_cmulX c1 s1 x1 y1) (m38_cmulY c1 s1 x1 y1)
              (m38_cmulX c2 s2 x2 y2) (m38_cmulY c2 s2 x2 y2) =
      m38_cmulX (m38_cmulX c1 s1 c2 s2) (m38_cmulY c1 s1 c2 s2)
                (m38_cmulX x1 y1 x2 y2) (m38_cmulY x1 y1 x2 y2) ∧
    m38_cmulY (m38_cmulX c1 s1 x1 y1) (m38_cmulY c1 s1 x1 y1)
              (m38_cmulX c2 s2 x2 y2) (m38_cmulY c2 s2 x2 y2) =
      m38_cmulY (m38_cmulX c1 s1 c2 s2) (m38_cmulY c1 s1 c2 s2)
                (m38_cmulX x1 y1 x2 y2) (m38_cmulY x1 y1 x2 y2) := by
  have h1 := m38_cmul_assoc c1 s1 x1 y1 (m38_cmulX c2 s2 x2 y2) (m38_cmulY c2 s2 x2 y2)
  have h2 := m38_cmul_assoc x1 y1 c2 s2 x2 y2
  have hc := m38_cmul_comm x1 y1 c2 s2
  have h3 := m38_cmul_assoc c2 s2 x1 y1 x2 y2
  have h4 := m38_cmul_assoc c1 s1 c2 s2 (m38_cmulX x1 y1 x2 y2) (m38_cmulY x1 y1 x2 y2)
  constructor
  · rw [h1.1, ← h2.1, ← h2.2, hc.1, hc.2, h3.1, h3.2, ← h4.1]
  · rw [h1.2, ← h2.1, ← h2.2, hc.1, hc.2, h3.1, h3.2, ← h4.2]

/-- Helper (`m38_cdot_rot_scale`):
    Rotating both arguments `(uX, uY)` and `(vX, vY)` of `m38_cdot` by `(c, s)` scales the inner
    product by `sq c + sq s` (`= 1` on `SO(2)`). -/
theorem m38_cdot_rot_scale (c s uX uY vX vY : F) :
    m38_cdot (threeWaveRotX c s uX uY) (threeWaveRotY c s uX uY)
             (threeWaveRotX c s vX vY) (threeWaveRotY c s vX vY) =
      (sq c + sq s) * m38_cdot uX uY vX vY := by
  unfold m38_cdot threeWaveRotX threeWaveRotY sq
  have h_t1 :
      (c * uX - s * uY) * (c * vX - s * vY) =
        ((c * c) * (uX * vX) + (s * s) * (uY * vY)) -
        ((c * s) * (uX * vY) + (c * s) * (uY * vX)) := by
    rw [m38_sub_mul_sub,
        mul_mul_mul_comm c uX c vX, mul_mul_mul_comm s uY s vY,
        mul_mul_mul_comm c uX s vY, mul_mul_mul_comm s uY c vX,
        mul_comm s c]
  have h_t2 :
      (s * uX + c * uY) * (s * vX + c * vY) =
        ((s * s) * (uX * vX) + (c * c) * (uY * vY)) +
        ((c * s) * (uX * vY) + (c * s) * (uY * vX)) := by
    rw [m38_add_mul_add,
        mul_mul_mul_comm s uX s vX, mul_mul_mul_comm c uY c vY,
        mul_mul_mul_comm s uX c vY, mul_mul_mul_comm c uY s vX,
        mul_comm s c]
  have h_cancel : ∀ d1 d2 cr : F, (d1 - cr) + (d2 + cr) = d1 + d2 := by
    intro d1 d2 cr
    calc (d1 - cr) + (d2 + cr)
      _ = ((d1 - cr) + cr) + d2 := by
          rw [add_comm d2 cr, ← add_assoc (d1 - cr) cr d2]
      _ = d1 + d2 := by rw [sub_add_cancel d1 cr]
  rw [h_t1, h_t2, h_cancel]
  calc ((c * c) * (uX * vX) + (s * s) * (uY * vY)) + ((s * s) * (uX * vX) + (c * c) * (uY * vY))
    _ = ((c * c) * (uX * vX) + (s * s) * (uX * vX)) +
        ((s * s) * (uY * vY) + (c * c) * (uY * vY)) := add_add_add_comm _ _ _ _
    _ = ((c * c) * (uX * vX) + (s * s) * (uX * vX)) +
        ((c * c) * (uY * vY) + (s * s) * (uY * vY)) := by
        rw [add_comm ((s * s) * (uY * vY)) ((c * c) * (uY * vY))]
    _ = (c * c + s * s) * (uX * vX) + (c * c + s * s) * (uY * vY) := by
        rw [← add_mul, ← add_mul]
    _ = (c * c + s * s) * (uX * vX + uY * vY) := (mul_add _ _ _).symm

/-- Helper (`m38_cwedge_rot_scale`):
    Rotating both arguments `(uX, uY)` and `(vX, vY)` of `m38_cwedge` by `(c, s)` scales the
    symplectic torque by `sq c + sq s` (`= 1` on `SO(2)`), proved directly from `m38_cdot_rot_scale`
    via 90-degree phase conjugation `(uY, -uX)`. -/
theorem m38_cwedge_rot_scale (c s uX uY vX vY : F) :
    m38_cwedge (threeWaveRotX c s uX uY) (threeWaveRotY c s uX uY)
               (threeWaveRotX c s vX vY) (threeWaveRotY c s vX vY) =
      (sq c + sq s) * m38_cwedge uX uY vX vY := by
  have h_wedge_as_dot : ∀ a b x y : F, m38_cwedge a b x y = m38_cdot b (-a) x y := by
    intro a b x y
    unfold m38_cwedge m38_cdot
    rw [neg_mul, ← sub_eq_add_neg]
  have h_rotX_j : threeWaveRotX c s uY (-uX) = threeWaveRotY c s uX uY := by
    unfold threeWaveRotX threeWaveRotY
    rw [sub_eq_add_neg, mul_neg, neg_neg, add_comm]
  have h_rotY_j : threeWaveRotY c s uY (-uX) = -(threeWaveRotX c s uX uY) := by
    unfold threeWaveRotX threeWaveRotY
    rw [neg_sub, mul_neg, ← sub_eq_add_neg]
  rw [h_wedge_as_dot, ← h_rotX_j, ← h_rotY_j,
      m38_cdot_rot_scale c s uY (-uX) vX vY, ← h_wedge_as_dot]

/-- Helper (`m38_brahmagupta_fibonacci`):
    Norm-squared multiplicativity `sq (c1 * c2 - s1 * s2) + sq (s1 * c2 + c1 * s2) = (sq c1 + sq s1) * (sq c2 + sq s2)`. -/
private theorem m38_brahmagupta_fibonacci (c1 s1 c2 s2 : F) :
    sq (c1 * c2 - s1 * s2) + sq (s1 * c2 + c1 * s2) =
      (sq c1 + sq s1) * (sq c2 + sq s2) :=
  m38_cdot_rot_scale c1 s1 c2 s2 c2 s2

/-- Helper (`m38_natScale`): Constructive `Nat`-fold repeated addition `k • x` in `OrderedField F`. -/
def m38_natScale : Nat → F → F
  | 0, _ => 0
  | k + 1, x => m38_natScale k x + x

/-- Helper (`m38_natScale_mul`): `(k • 1) * x = k • x`. -/
theorem m38_natScale_mul : ∀ (k : Nat) (x : F),
    m38_natScale k (1 : F) * x = m38_natScale k x
  | 0, x => zero_mul x
  | k + 1, x => by
    show (m38_natScale k (1 : F) + 1) * x = m38_natScale k x + x
    rw [add_mul, m38_natScale_mul k x, one_mul]

/-- Helper (`m38_natScale_nonneg`): `0 ≤ x → 0 ≤ m38_natScale k x`. -/
theorem m38_natScale_nonneg : ∀ (k : Nat) {x : F}, (0 : F) ≤ x → (0 : F) ≤ m38_natScale k x
  | 0, _, _ => le_refl 0
  | k + 1, _, hx => add_nonneg (m38_natScale_nonneg k hx) hx

/-- Helper (`m38_natScale_succ_pos`): `0 < x → 0 < m38_natScale (k + 1) x`. -/
theorem m38_natScale_succ_pos (k : Nat) {x : F} (hx : (0 : F) < x) :
    (0 : F) < m38_natScale (k + 1) x :=
  add_pos_of_nonneg_of_pos (m38_natScale_nonneg k (le_of_lt hx)) hx

/-! ### 1. Discrete-Time 3-Port Phase-Secant Coupler & Exact Action-Torque Manley-Rowe Emergence -/

/-- **Theorem 38.1 (`emergent_three_port_phase_secant_action_coupling`)**:
    **Discrete-Time 3-Port Phase-Difference Coupler — Emergence of `W_k = ± w_k * dJ` & Resonant Matching**:
    Consider ANY 3-port nonlinear reactive dielectric / Josephson phase-mixing element whose stored
    coupling energy `U_mix` depends only on the resonant phase combination `psi = phi1 + phi2 - phi3`,
    obeying the 1D discrete-gradient secant law across step `(0 → 1)`:
    `((phi1_1 - phi1_0) + (phi2_1 - phi2_0) - (phi3_1 - phi3_0)) * tau_bar = U_mix_1 - U_mix_0`,
    with reactive port works entering the coupler from modes 1, 2, 3 given by
    `W_cpl1 = (phi1_1 - phi1_0) * tau_bar`, `W_cpl2 = (phi2_1 - phi2_0) * tau_bar`,
    `W_cpl3 = -((phi3_1 - phi3_0) * tau_bar)`.
    Under AC phase-frequency increments `phi1_1 - phi1_0 = dt * w1`, `phi2_1 - phi2_0 = dt * w2`,
    `phi3_1 - phi3_0 = dt * w3` with discrete exchanged action `dJ := dt * tau_bar`:
    1. Exact 3-port step First Law: `W_cpl1 + W_cpl2 + W_cpl3 = U_mix_1 - U_mix_0`,
    2. Frequency-proportional port works **emerge automatically** (zero `P_k = w_k * T_mix` postulate!):
       `W_cpl1 = w1 * (dt * tau_bar)`, `W_cpl2 = w2 * (dt * tau_bar)`, `W_cpl3 = -(w3 * (dt * tau_bar))`,
    3. Coupler storage increment equals detuning times exchanged action:
       `U_mix_1 - U_mix_0 = ((w1 + w2) - w3) * (dt * tau_bar)`,
    4. **Discrete Noether Resonance Equivalence**: for any active step (`dt * tau_bar ≠ 0`),
       the mixing potential is invariant (`U_mix_1 = U_mix_0`, i.e., `W_cpl1 + W_cpl2 + W_cpl3 = 0`)
       **IF AND ONLY IF** the three-wave resonant frequency-matching law `w3 = w1 + w2` holds! -/
theorem emergent_three_port_phase_secant_action_coupling
    {phi1_0 phi1_1 phi2_0 phi2_1 phi3_0 phi3_1 tau_bar U_mix_0 U_mix_1
     W_cpl1 W_cpl2 W_cpl3 dt w1 w2 w3 : F}
    (h_secant : ((phi1_1 - phi1_0) + (phi2_1 - phi2_0) - (phi3_1 - phi3_0)) * tau_bar =
                  U_mix_1 - U_mix_0)
    (hW1 : W_cpl1 = (phi1_1 - phi1_0) * tau_bar)
    (hW2 : W_cpl2 = (phi2_1 - phi2_0) * tau_bar)
    (hW3 : W_cpl3 = -((phi3_1 - phi3_0) * tau_bar))
    (h_ac1 : phi1_1 - phi1_0 = dt * w1)
    (h_ac2 : phi2_1 - phi2_0 = dt * w2)
    (h_ac3 : phi3_1 - phi3_0 = dt * w3) :
    (W_cpl1 + W_cpl2 + W_cpl3 = U_mix_1 - U_mix_0) ∧
    (W_cpl1 = w1 * (dt * tau_bar) ∧
     W_cpl2 = w2 * (dt * tau_bar) ∧
     W_cpl3 = -(w3 * (dt * tau_bar))) ∧
    (U_mix_1 - U_mix_0 = ((w1 + w2) - w3) * (dt * tau_bar)) ∧
    (dt * tau_bar ≠ 0 → (U_mix_1 = U_mix_0 ↔ w3 = w1 + w2)) := by
  have h_first_law : W_cpl1 + W_cpl2 + W_cpl3 = U_mix_1 - U_mix_0 := by
    rw [hW1, hW2, hW3, ← add_mul, ← sub_eq_add_neg, ← sub_mul]
    exact h_secant
  have h_p1 : W_cpl1 = w1 * (dt * tau_bar) := by
    rw [hW1, h_ac1, mul_comm dt w1, mul_assoc]
  have h_p2 : W_cpl2 = w2 * (dt * tau_bar) := by
    rw [hW2, h_ac2, mul_comm dt w2, mul_assoc]
  have h_p3 : W_cpl3 = -(w3 * (dt * tau_bar)) := by
    rw [hW3, h_ac3, mul_comm dt w3, mul_assoc]
  have h_detune : U_mix_1 - U_mix_0 = ((w1 + w2) - w3) * (dt * tau_bar) := by
    rw [← h_first_law, h_p1, h_p2, h_p3, ← add_mul, ← sub_eq_add_neg, ← sub_mul]
  refine ⟨h_first_law, ⟨h_p1, h_p2, h_p3⟩, h_detune, ?_⟩
  intro h_act
  constructor
  · intro hU
    have h0 : ((w1 + w2) - w3) * (dt * tau_bar) = 0 := by
      rw [← h_detune, hU, sub_self]
    exact (sub_eq_zero_iff.mp (m38_eq_zero_of_mul_right h_act h0)).symm
  · intro hw
    apply sub_eq_zero_iff.mp
    rw [h_detune, hw, sub_self, zero_mul]

/-- **Theorem 38.2 (`emergent_three_wave_action_resonance_iff`)**:
    **Exact Discrete Action-Torque 3-Oscillator Coupling & Resonant Frequency-Matching Characterization**:
    When three coupled electromagnetic modes at frequencies `(w1, w2, w3)` exchange discrete action
    increment `dJ` with external port work inputs `(W_ext1, W_ext2, W_ext3)` so that mode energy
    increments satisfy `dE1 = -(w1 * dJ) + W_ext1`, `dE2 = -(w2 * dJ) + W_ext2`, and
    `dE3 = w3 * dJ + W_ext3`:
    1. Net internal coupler energy transfer equals `(w3 - (w1 + w2)) * dJ`:
       `(-(w1 * dJ)) + (-(w2 * dJ)) + (w3 * dJ) = (w3 - (w1 + w2)) * dJ`,
    2. For non-zero action exchange (`dJ ≠ 0`), total internal coupler energy is conserved
       (`(-(w1 * dJ)) + (-(w2 * dJ)) + (w3 * dJ) = 0`) **IF AND ONLY IF** `w3 = w1 + w2`,
    3. Under `w3 = w1 + w2`, total 3-mode energy conservation `dE1 + dE2 + dE3 = W_ext1 + W_ext2 + W_ext3`
       holds for EVERY transient or steady-state step! -/
theorem emergent_three_wave_action_resonance_iff
    {w1 w2 w3 dJ dE1 dE2 dE3 W_ext1 W_ext2 W_ext3 : F}
    (hE1 : dE1 = -(w1 * dJ) + W_ext1)
    (hE2 : dE2 = -(w2 * dJ) + W_ext2)
    (hE3 : dE3 = w3 * dJ + W_ext3) :
    ((-(w1 * dJ)) + (-(w2 * dJ)) + (w3 * dJ) = (w3 - (w1 + w2)) * dJ) ∧
    (dJ ≠ 0 → ((-(w1 * dJ)) + (-(w2 * dJ)) + (w3 * dJ) = 0 ↔ w3 = w1 + w2)) ∧
    (w3 = w1 + w2 → dE1 + dE2 + dE3 = W_ext1 + W_ext2 + W_ext3) := by
  have h_cpl : (-(w1 * dJ)) + (-(w2 * dJ)) + (w3 * dJ) = (w3 - (w1 + w2)) * dJ := by
    calc (-(w1 * dJ)) + (-(w2 * dJ)) + (w3 * dJ)
      _ = (w3 * dJ) + ((-(w1 * dJ)) + (-(w2 * dJ))) := add_comm _ (w3 * dJ)
      _ = (w3 * dJ) - (w1 * dJ + w2 * dJ) := by
          rw [← neg_add (w1 * dJ) (w2 * dJ), ← sub_eq_add_neg]
      _ = (w3 - (w1 + w2)) * dJ := by rw [← add_mul, ← sub_mul]
  refine ⟨h_cpl, ?_, ?_⟩
  · intro hdJ
    rw [h_cpl]
    constructor
    · intro h0
      exact sub_eq_zero_iff.mp (m38_eq_zero_of_mul_right hdJ h0)
    · intro hw
      rw [hw, sub_self, zero_mul]
  · intro hw
    calc dE1 + dE2 + dE3
      _ = ((-(w1 * dJ)) + W_ext1 + ((-(w2 * dJ)) + W_ext2)) + (w3 * dJ + W_ext3) := by
          rw [hE1, hE2, hE3]
      _ = (((-(w1 * dJ)) + (-(w2 * dJ))) + (W_ext1 + W_ext2)) + (w3 * dJ + W_ext3) := by
          rw [add_add_add_comm (-(w1 * dJ)) W_ext1 (-(w2 * dJ)) W_ext2]
      _ = ((-(w1 * dJ)) + (-(w2 * dJ)) + (w3 * dJ)) + ((W_ext1 + W_ext2) + W_ext3) :=
          add_add_add_comm _ _ _ _
      _ = (w3 - (w1 + w2)) * dJ + (W_ext1 + W_ext2 + W_ext3) := by rw [h_cpl]
      _ = W_ext1 + W_ext2 + W_ext3 := by rw [hw, sub_self, zero_mul, zero_add]

/-- **Theorem 38.3 (`emergent_manley_rowe_two_invariants`)**:
    **Emergent 1956 Manley-Rowe Three-Wave Action / Power-Frequency Conservation Relations**
    (Zero Double Fourier Integrals, Zero Assumed Photon Postulates!):
    When three resonantly coupled modes (`w3 = w1 + w2`, `0 < w1`, `0 < w2`, `0 < w3`) operate in
    periodic/steady state (`dE1 = 0`, `dE2 = 0`, `dE3 = 0`) under action-torque rate `T_mix`
    (`dE1 = -(w1 * T_mix) + P1`, `dE2 = -(w2 * T_mix) + P2`, `dE3 = w3 * T_mix + P3`),
    the external powers `(P1, P2, P3)` entering the three ports satisfy:
    1. **First Manley-Rowe Invariant**: `P1 / w1 + P3 / w3 = 0`,
    2. **Second Manley-Rowe Invariant**: `P2 / w2 + P3 / w3 = 0`,
    3. **Equal Signal/Pump Action Flux**: `P1 / w1 = P2 / w2` (`= T_mix`, with `P3 / w3 = -T_mix`),
    4. **Total Three-Port Lossless RF Power Conservation**: `P1 + P2 + P3 = 0`! -/
theorem emergent_manley_rowe_two_invariants
    {w1 w2 w3 T_mix dE1 dE2 dE3 P1 P2 P3 : F}
    (hw1 : (0 : F) < w1) (hw2 : (0 : F) < w2) (hw3 : (0 : F) < w3)
    (h_res : w3 = w1 + w2)
    (hE1 : dE1 = -(w1 * T_mix) + P1)
    (hE2 : dE2 = -(w2 * T_mix) + P2)
    (hE3 : dE3 = w3 * T_mix + P3)
    (h_ss1 : dE1 = 0) (h_ss2 : dE2 = 0) (h_ss3 : dE3 = 0) :
    (P1 / w1 + P3 / w3 = 0) ∧
    (P2 / w2 + P3 / w3 = 0) ∧
    (P1 / w1 = P2 / w2) ∧
    (P1 + P2 + P3 = 0) := by
  have hp1 : P1 = w1 * T_mix := by
    have h0 : -(w1 * T_mix) + P1 = 0 := hE1.symm.trans h_ss1
    rw [eq_neg_of_add_eq_zero h0, neg_neg]
  have hp2 : P2 = w2 * T_mix := by
    have h0 : -(w2 * T_mix) + P2 = 0 := hE2.symm.trans h_ss2
    rw [eq_neg_of_add_eq_zero h0, neg_neg]
  have hp3 : P3 = -(w3 * T_mix) :=
    eq_neg_of_add_eq_zero (hE3.symm.trans h_ss3)
  have hq1 : P1 / w1 = T_mix := by
    rw [hp1, m38_mul_div_cancel_left T_mix (ne_of_gt hw1)]
  have hq2 : P2 / w2 = T_mix := by
    rw [hp2, m38_mul_div_cancel_left T_mix (ne_of_gt hw2)]
  have hq3 : P3 / w3 = -T_mix := by
    rw [hp3, m38_neg_div, m38_mul_div_cancel_left T_mix (ne_of_gt hw3)]
  have h_sum_zero : P1 + P2 + P3 = 0 := by
    have h_tot := (emergent_three_wave_action_resonance_iff hE1 hE2 hE3).2.2 h_res
    rw [h_ss1, h_ss2, h_ss3, add_zero, add_zero] at h_tot
    exact h_tot.symm
  exact ⟨by rw [hq1, hq3, add_neg_cancel],
         by rw [hq2, hq3, add_neg_cancel],
         hq1.trans hq2.symm,
         h_sum_zero⟩

/-- **Corollary 38.3b (`emergent_manley_rowe_periodic_trajectory_invariants`)**:
    **Exact Multi-Step Beat-Period Trajectory Manley-Rowe Invariants (Zero Steady-State Assumption)**:
    Along ANY `K`-step discrete-time simulation trajectory (`K : Nat`) where mode energies `(E1, E2, E3)`
    fluctuate arbitrarily at intermediate steps (`E_i (k + 1) - E_i k = ∓ w_i * dJ k + dW_i k`)
    and return to their initial state after a periodic beat cycle (`E1 K = E1 0`, `E2 K = E2 0`, `E3 K = E3 0`),
    the cumulative cycle port works `W_i := cumTrajectorySum dW_i K` satisfy ALL FOUR Manley-Rowe
    invariants identically! -/
theorem emergent_manley_rowe_periodic_trajectory_invariants
    (K : Nat) {w1 w2 w3 : F}
    (E1 E2 E3 dJ dW1 dW2 dW3 : Nat → F)
    (hw1 : (0 : F) < w1) (hw2 : (0 : F) < w2) (hw3 : (0 : F) < w3)
    (h_res : w3 = w1 + w2)
    (h_step1 : ∀ k : Nat, E1 (k + 1) - E1 k = -(w1 * dJ k) + dW1 k)
    (h_step2 : ∀ k : Nat, E2 (k + 1) - E2 k = -(w2 * dJ k) + dW2 k)
    (h_step3 : ∀ k : Nat, E3 (k + 1) - E3 k = w3 * dJ k + dW3 k)
    (h_per1 : E1 K = E1 0) (h_per2 : E2 K = E2 0) (h_per3 : E3 K = E3 0) :
    let W1 := cumTrajectorySum dW1 K
    let W2 := cumTrajectorySum dW2 K
    let W3 := cumTrajectorySum dW3 K
    (W1 / w1 + W3 / w3 = 0) ∧
    (W2 / w2 + W3 / w3 = 0) ∧
    (W1 / w1 = W2 / w2) ∧
    (W1 + W2 + W3 = 0) := by
  let J_tot := cumTrajectorySum dJ K
  have h1 : E1 K - E1 0 = -(w1 * J_tot) + cumTrajectorySum dW1 K := by
    rw [← m38_cumTrajectorySum_telescope E1 _ h_step1 K,
        m38_cumTrajectorySum_add, m38_cumTrajectorySum_neg, ← m38_mul_cumTrajectorySum]
  have h2 : E2 K - E2 0 = -(w2 * J_tot) + cumTrajectorySum dW2 K := by
    rw [← m38_cumTrajectorySum_telescope E2 _ h_step2 K,
        m38_cumTrajectorySum_add, m38_cumTrajectorySum_neg, ← m38_mul_cumTrajectorySum]
  have h3 : E3 K - E3 0 = w3 * J_tot + cumTrajectorySum dW3 K := by
    rw [← m38_cumTrajectorySum_telescope E3 _ h_step3 K,
        m38_cumTrajectorySum_add, ← m38_mul_cumTrajectorySum]
  exact emergent_manley_rowe_two_invariants hw1 hw2 hw3 h_res h1 h2 h3
    (sub_eq_zero_iff.mpr h_per1)
    (sub_eq_zero_iff.mpr h_per2)
    (sub_eq_zero_iff.mpr h_per3)

/-! ### 2. Explicit Quadrature 3-Wave Algebra: `SO(2)` Noether Invariance & Hamiltonian Torque -/

/-- Real cosine/sine quadrature 3-wave nonlinear dielectric / Josephson mixing potential
    `U_mix = g_mix * Re((x1 + i y1) * (x2 + i y2) * conj(x3 + i y3))`
    `= g_mix * ((x1 * x2 - y1 * y2) * x3 + (x1 * y2 + y1 * x2) * y3)`. -/
def threeWaveMixPotential (g_mix x1 y1 x2 y2 x3 y3 : F) : F :=
  g_mix * ((x1 * x2 - y1 * y2) * x3 + (x1 * y2 + y1 * x2) * y3)

/-- Real cosine/sine quadrature 3-wave reactive exchange torque
    `T_mix = g_mix * ((x1 * y2 + y1 * x2) * x3 - (x1 * x2 - y1 * y2) * y3)`. -/
def threeWaveMixTorque (g_mix x1 y1 x2 y2 x3 y3 : F) : F :=
  g_mix * ((x1 * y2 + y1 * x2) * x3 - (x1 * x2 - y1 * y2) * y3)

/-- Exact partial algebraic gradients of `threeWaveMixPotential` with respect to modes 1, 2, 3. -/
def threeWaveGradX1 (g_mix x2 y2 x3 y3 : F) : F := g_mix * (x2 * x3 + y2 * y3)
def threeWaveGradY1 (g_mix x2 y2 x3 y3 : F) : F := g_mix * (x2 * y3 - y2 * x3)
def threeWaveGradX2 (g_mix x1 y1 x3 y3 : F) : F := g_mix * (x1 * x3 + y1 * y3)
def threeWaveGradY2 (g_mix x1 y1 x3 y3 : F) : F := g_mix * (x1 * y3 - y1 * x3)
def threeWaveGradX3 (g_mix x1 y1 x2 y2 : F) : F := g_mix * (x1 * x2 - y1 * y2)
def threeWaveGradY3 (g_mix x1 y1 x2 y2 : F) : F := g_mix * (x1 * y2 + y1 * x2)

/-- **Theorem 38.4 (`emergent_three_wave_quadrature_rotation_invariance`)**:
    **Exact Finite `SO(2)` Noether Phase-Rotation Gauge Invariance of Quadrature 3-Wave Mixing**:
    For ANY finite planar rotations `(c1, s1)` on mode 1, `(c2, s2)` on mode 2, and `(c3, s3)` on mode 3
    satisfying the unit-circle laws `sq c1 + sq s1 = 1`, `sq c2 + sq s2 = 1`, and the resonant
    three-wave angle-addition law `c3 = c1 * c2 - s1 * s2`, `s3 = s1 * c2 + c1 * s2`:
    1. `(c3, s3)` automatically lies on the unit circle (`sq c3 + sq s3 = 1`),
    2. **`threeWaveMixPotential` is 100% EXACTLY INVARIANT** (`U_mix_rot = U_mix`),
    3. **`threeWaveMixTorque` is ALSO 100% EXACTLY INVARIANT** (`T_mix_rot = T_mix`)! -/
theorem emergent_three_wave_quadrature_rotation_invariance
    (g_mix c1 s1 c2 s2 c3 s3 x1 y1 x2 y2 x3 y3 : F)
    (h_u1 : sq c1 + sq s1 = 1)
    (h_u2 : sq c2 + sq s2 = 1)
    (hc3  : c3 = c1 * c2 - s1 * s2)
    (hs3  : s3 = s1 * c2 + c1 * s2) :
    (sq c3 + sq s3 = 1) ∧
    (threeWaveMixPotential g_mix
      (threeWaveRotX c1 s1 x1 y1) (threeWaveRotY c1 s1 x1 y1)
      (threeWaveRotX c2 s2 x2 y2) (threeWaveRotY c2 s2 x2 y2)
      (threeWaveRotX c3 s3 x3 y3) (threeWaveRotY c3 s3 x3 y3) =
        threeWaveMixPotential g_mix x1 y1 x2 y2 x3 y3) ∧
    (threeWaveMixTorque g_mix
      (threeWaveRotX c1 s1 x1 y1) (threeWaveRotY c1 s1 x1 y1)
      (threeWaveRotX c2 s2 x2 y2) (threeWaveRotY c2 s2 x2 y2)
      (threeWaveRotX c3 s3 x3 y3) (threeWaveRotY c3 s3 x3 y3) =
        threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3) := by
  have h_u3 : sq c3 + sq s3 = 1 := by
    rw [hc3, hs3, m38_brahmagupta_fibonacci, h_u1, h_u2, mul_one]
  have h_as_dot : ∀ g a1 b1 a2 b2 a3 b3 : F,
      threeWaveMixPotential g a1 b1 a2 b2 a3 b3 =
        g * m38_cdot (m38_cmulX a1 b1 a2 b2) (m38_cmulY a1 b1 a2 b2) a3 b3 :=
    fun _ _ _ _ _ _ _ => rfl
  have h_as_wedge : ∀ g a1 b1 a2 b2 a3 b3 : F,
      threeWaveMixTorque g a1 b1 a2 b2 a3 b3 =
        g * m38_cwedge (m38_cmulX a1 b1 a2 b2) (m38_cmulY a1 b1 a2 b2) a3 b3 :=
    fun _ _ _ _ _ _ _ => rfl
  have hr1 := m38_rotQuad_as_cmul c1 s1 x1 y1
  have hr2 := m38_rotQuad_as_cmul c2 s2 x2 y2
  have hr12 := m38_rotQuad_as_cmul c3 s3 (m38_cmulX x1 y1 x2 y2) (m38_cmulY x1 y1 x2 y2)
  have h_c3_eq : m38_cmulX c1 s1 c2 s2 = c3 := hc3.symm
  have h_s3_eq : m38_cmulY c1 s1 c2 s2 = s3 := by
    unfold m38_cmulY
    rw [add_comm (c1 * s2) (s1 * c2)]
    exact hs3.symm
  have h_prod := m38_cmul_four_interchange c1 s1 x1 y1 c2 s2 x2 y2
  have h_prodX :
      m38_cmulX (threeWaveRotX c1 s1 x1 y1) (threeWaveRotY c1 s1 x1 y1)
                (threeWaveRotX c2 s2 x2 y2) (threeWaveRotY c2 s2 x2 y2) =
        threeWaveRotX c3 s3 (m38_cmulX x1 y1 x2 y2) (m38_cmulY x1 y1 x2 y2) := by
    rw [hr1.1, hr1.2, hr2.1, hr2.2, h_prod.1, h_c3_eq, h_s3_eq, ← hr12.1]
  have h_prodY :
      m38_cmulY (threeWaveRotX c1 s1 x1 y1) (threeWaveRotY c1 s1 x1 y1)
                (threeWaveRotX c2 s2 x2 y2) (threeWaveRotY c2 s2 x2 y2) =
        threeWaveRotY c3 s3 (m38_cmulX x1 y1 x2 y2) (m38_cmulY x1 y1 x2 y2) := by
    rw [hr1.1, hr1.2, hr2.1, hr2.2, h_prod.2, h_c3_eq, h_s3_eq, ← hr12.2]
  refine ⟨h_u3, ?_, ?_⟩
  · rw [h_as_dot, h_as_dot g_mix x1 y1 x2 y2 x3 y3, h_prodX, h_prodY,
        m38_cdot_rot_scale, h_u3, one_mul]
  · rw [h_as_wedge, h_as_wedge g_mix x1 y1 x2 y2 x3 y3, h_prodX, h_prodY,
        m38_cwedge_rot_scale, h_u3, one_mul]

/-- **Theorem 38.5 (`emergent_three_wave_quadrature_hamiltonian_torque`)**:
    **Exact Polynomial Directional-Derivative / Hamiltonian Torque Emergence from `U_mix`**:
    1. `U_mix = threeWaveMixPotential g_mix x1 y1 x2 y2 x3 y3` decomposes linearly into exact
       gradients in each mode (`gradX_k * x_k + gradY_k * y_k = U_mix` for `k = 1, 2, 3`),
    2. Evaluating each mode's exact gradient along harmonic phase rotation
       `(dx_k, dy_k) = (-(w_k * y_k), w_k * x_k)` yields the reactive exchange power rates:
       - Mode 1: `gradX1 * (-(w1 * y1)) + gradY1 * (w1 * x1) = -(w1 * T_mix)`,
       - Mode 2: `gradX2 * (-(w2 * y2)) + gradY2 * (w2 * x2) = -(w2 * T_mix)`,
       - Mode 3: `gradX3 * (-(w3 * y3)) + gradY3 * (w3 * x3) = w3 * T_mix`,
    3. The total directional derivative of `U_mix` along all three rotating modes equals
       `(w3 - (w1 + w2)) * T_mix`, vanishing identically whenever `w3 = w1 + w2`! -/
theorem emergent_three_wave_quadrature_hamiltonian_torque
    (g_mix w1 w2 w3 x1 y1 x2 y2 x3 y3 : F) :
    let U := threeWaveMixPotential g_mix x1 y1 x2 y2 x3 y3
    let T := threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3
    let dU1 := threeWaveGradX1 g_mix x2 y2 x3 y3 * (-(w1 * y1)) +
               threeWaveGradY1 g_mix x2 y2 x3 y3 * (w1 * x1)
    let dU2 := threeWaveGradX2 g_mix x1 y1 x3 y3 * (-(w2 * y2)) +
               threeWaveGradY2 g_mix x1 y1 x3 y3 * (w2 * x2)
    let dU3 := threeWaveGradX3 g_mix x1 y1 x2 y2 * (-(w3 * y3)) +
               threeWaveGradY3 g_mix x1 y1 x2 y2 * (w3 * x3)
    (threeWaveGradX1 g_mix x2 y2 x3 y3 * x1 + threeWaveGradY1 g_mix x2 y2 x3 y3 * y1 = U ∧
     threeWaveGradX2 g_mix x1 y1 x3 y3 * x2 + threeWaveGradY2 g_mix x1 y1 x3 y3 * y2 = U ∧
     threeWaveGradX3 g_mix x1 y1 x2 y2 * x3 + threeWaveGradY3 g_mix x1 y1 x2 y2 * y3 = U) ∧
    (dU1 = -(w1 * T) ∧ dU2 = -(w2 * T) ∧ dU3 = w3 * T) ∧
    (dU1 + dU2 + dU3 = (w3 - (w1 + w2)) * T) := by
  have h_e1 : ∀ a1 b1 : F,
      threeWaveGradX1 g_mix x2 y2 x3 y3 * a1 + threeWaveGradY1 g_mix x2 y2 x3 y3 * b1 =
        threeWaveMixPotential g_mix a1 b1 x2 y2 x3 y3 := by
    intro a1 b1
    unfold threeWaveGradX1 threeWaveGradY1 threeWaveMixPotential
    rw [mul_assoc g_mix _ a1, mul_assoc g_mix _ b1, ← mul_add]
    apply congrArg (fun z => g_mix * z)
    calc (x2 * x3 + y2 * y3) * a1 + (x2 * y3 - y2 * x3) * b1
      _ = ((a1 * x2) * x3 + (a1 * y2) * y3) + ((b1 * x2) * y3 - (b1 * y2) * x3) := by
          rw [add_mul, sub_mul,
              mul_comm (x2 * x3) a1, mul_assoc a1 x2 x3,
              mul_comm (y2 * y3) a1, mul_assoc a1 y2 y3,
              mul_comm (x2 * y3) b1, mul_assoc b1 x2 y3,
              mul_comm (y2 * x3) b1, mul_assoc b1 y2 x3]
      _ = ((a1 * x2) * x3 + (a1 * y2) * y3) + ((-((b1 * y2) * x3)) + (b1 * x2) * y3) := by
          rw [sub_eq_add_neg ((b1 * x2) * y3) ((b1 * y2) * x3),
              add_comm ((b1 * x2) * y3) (-((b1 * y2) * x3))]
      _ = ((a1 * x2) * x3 - (b1 * y2) * x3) + ((a1 * y2) * y3 + (b1 * x2) * y3) := by
          rw [add_add_add_comm, ← sub_eq_add_neg]
      _ = (a1 * x2 - b1 * y2) * x3 + (a1 * y2 + b1 * x2) * y3 := by
          rw [← sub_mul, ← add_mul]
  have h_e2 : ∀ a2 b2 : F,
      threeWaveGradX2 g_mix x1 y1 x3 y3 * a2 + threeWaveGradY2 g_mix x1 y1 x3 y3 * b2 =
        threeWaveMixPotential g_mix x1 y1 a2 b2 x3 y3 := by
    intro a2 b2
    unfold threeWaveGradX2 threeWaveGradY2 threeWaveMixPotential
    rw [mul_assoc g_mix _ a2, mul_assoc g_mix _ b2, ← mul_add]
    apply congrArg (fun z => g_mix * z)
    calc (x1 * x3 + y1 * y3) * a2 + (x1 * y3 - y1 * x3) * b2
      _ = ((x1 * a2) * x3 + (y1 * a2) * y3) + ((x1 * b2) * y3 - (y1 * b2) * x3) := by
          rw [add_mul, sub_mul,
              mul_assoc x1 x3 a2, mul_comm x3 a2, ← mul_assoc x1 a2 x3,
              mul_assoc y1 y3 a2, mul_comm y3 a2, ← mul_assoc y1 a2 y3,
              mul_assoc x1 y3 b2, mul_comm y3 b2, ← mul_assoc x1 b2 y3,
              mul_assoc y1 x3 b2, mul_comm x3 b2, ← mul_assoc y1 b2 x3]
      _ = ((x1 * a2) * x3 + (y1 * a2) * y3) + ((-((y1 * b2) * x3)) + (x1 * b2) * y3) := by
          rw [sub_eq_add_neg ((x1 * b2) * y3) ((y1 * b2) * x3),
              add_comm ((x1 * b2) * y3) (-((y1 * b2) * x3))]
      _ = ((x1 * a2) * x3 - (y1 * b2) * x3) + ((y1 * a2) * y3 + (x1 * b2) * y3) := by
          rw [add_add_add_comm, ← sub_eq_add_neg]
      _ = (x1 * a2 - y1 * b2) * x3 + (x1 * b2 + y1 * a2) * y3 := by
          rw [add_comm ((y1 * a2) * y3) ((x1 * b2) * y3), ← sub_mul, ← add_mul]
  have h_e3 : ∀ a3 b3 : F,
      threeWaveGradX3 g_mix x1 y1 x2 y2 * a3 + threeWaveGradY3 g_mix x1 y1 x2 y2 * b3 =
        threeWaveMixPotential g_mix x1 y1 x2 y2 a3 b3 := by
    intro a3 b3
    unfold threeWaveGradX3 threeWaveGradY3 threeWaveMixPotential
    rw [mul_assoc, mul_assoc, ← mul_add]
  have h_d1 :
      threeWaveGradX1 g_mix x2 y2 x3 y3 * (-(w1 * y1)) +
      threeWaveGradY1 g_mix x2 y2 x3 y3 * (w1 * x1) =
        -(w1 * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3) := by
    calc threeWaveGradX1 g_mix x2 y2 x3 y3 * (-(w1 * y1)) +
           threeWaveGradY1 g_mix x2 y2 x3 y3 * (w1 * x1)
      _ = w1 * (threeWaveGradX1 g_mix x2 y2 x3 y3 * (-y1) +
                threeWaveGradY1 g_mix x2 y2 x3 y3 * x1) := by
          rw [← mul_neg w1 y1,
              ← mul_assoc (threeWaveGradX1 g_mix x2 y2 x3 y3) w1 (-y1),
              mul_comm (threeWaveGradX1 g_mix x2 y2 x3 y3) w1,
              mul_assoc w1 (threeWaveGradX1 g_mix x2 y2 x3 y3) (-y1),
              ← mul_assoc (threeWaveGradY1 g_mix x2 y2 x3 y3) w1 x1,
              mul_comm (threeWaveGradY1 g_mix x2 y2 x3 y3) w1,
              mul_assoc w1 (threeWaveGradY1 g_mix x2 y2 x3 y3) x1,
              ← mul_add]
      _ = w1 * threeWaveMixPotential g_mix (-y1) x1 x2 y2 x3 y3 := by rw [h_e1 (-y1) x1]
      _ = -(w1 * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3) := by
          rw [← mul_neg]
          apply congrArg (fun z => w1 * z)
          unfold threeWaveMixPotential threeWaveMixTorque
          rw [← mul_neg]
          apply congrArg (fun z => g_mix * z)
          rw [neg_sub, sub_eq_add_neg ((x1 * x2 - y1 * y2) * y3),
              neg_mul y1 x2, neg_mul y1 y2,
              sub_eq_add_neg (-(y1 * x2)) (x1 * y2),
              ← neg_add (y1 * x2) (x1 * y2), add_comm (y1 * x2) (x1 * y2),
              neg_mul (x1 * y2 + y1 * x2) x3,
              add_comm (-(y1 * y2)) (x1 * x2), ← sub_eq_add_neg (x1 * x2) (y1 * y2),
              add_comm (-((x1 * y2 + y1 * x2) * x3)) ((x1 * x2 - y1 * y2) * y3)]
  have h_d2 :
      threeWaveGradX2 g_mix x1 y1 x3 y3 * (-(w2 * y2)) +
      threeWaveGradY2 g_mix x1 y1 x3 y3 * (w2 * x2) =
        -(w2 * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3) := by
    calc threeWaveGradX2 g_mix x1 y1 x3 y3 * (-(w2 * y2)) +
           threeWaveGradY2 g_mix x1 y1 x3 y3 * (w2 * x2)
      _ = w2 * (threeWaveGradX2 g_mix x1 y1 x3 y3 * (-y2) +
                threeWaveGradY2 g_mix x1 y1 x3 y3 * x2) := by
          rw [← mul_neg w2 y2,
              ← mul_assoc (threeWaveGradX2 g_mix x1 y1 x3 y3) w2 (-y2),
              mul_comm (threeWaveGradX2 g_mix x1 y1 x3 y3) w2,
              mul_assoc w2 (threeWaveGradX2 g_mix x1 y1 x3 y3) (-y2),
              ← mul_assoc (threeWaveGradY2 g_mix x1 y1 x3 y3) w2 x2,
              mul_comm (threeWaveGradY2 g_mix x1 y1 x3 y3) w2,
              mul_assoc w2 (threeWaveGradY2 g_mix x1 y1 x3 y3) x2,
              ← mul_add]
      _ = w2 * threeWaveMixPotential g_mix x1 y1 (-y2) x2 x3 y3 := by rw [h_e2 (-y2) x2]
      _ = -(w2 * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3) := by
          rw [← mul_neg]
          apply congrArg (fun z => w2 * z)
          unfold threeWaveMixPotential threeWaveMixTorque
          rw [← mul_neg]
          apply congrArg (fun z => g_mix * z)
          rw [neg_sub, sub_eq_add_neg ((x1 * x2 - y1 * y2) * y3),
              mul_neg x1 y2, mul_neg y1 y2,
              sub_eq_add_neg (-(x1 * y2)) (y1 * x2),
              ← neg_add (x1 * y2) (y1 * x2),
              neg_mul (x1 * y2 + y1 * x2) x3,
              ← sub_eq_add_neg (x1 * x2) (y1 * y2),
              add_comm (-((x1 * y2 + y1 * x2) * x3)) ((x1 * x2 - y1 * y2) * y3)]
  have h_d3 :
      threeWaveGradX3 g_mix x1 y1 x2 y2 * (-(w3 * y3)) +
      threeWaveGradY3 g_mix x1 y1 x2 y2 * (w3 * x3) =
        w3 * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3 := by
    calc threeWaveGradX3 g_mix x1 y1 x2 y2 * (-(w3 * y3)) +
           threeWaveGradY3 g_mix x1 y1 x2 y2 * (w3 * x3)
      _ = w3 * (threeWaveGradX3 g_mix x1 y1 x2 y2 * (-y3) +
                threeWaveGradY3 g_mix x1 y1 x2 y2 * x3) := by
          rw [← mul_neg w3 y3,
              ← mul_assoc (threeWaveGradX3 g_mix x1 y1 x2 y2) w3 (-y3),
              mul_comm (threeWaveGradX3 g_mix x1 y1 x2 y2) w3,
              mul_assoc w3 (threeWaveGradX3 g_mix x1 y1 x2 y2) (-y3),
              ← mul_assoc (threeWaveGradY3 g_mix x1 y1 x2 y2) w3 x3,
              mul_comm (threeWaveGradY3 g_mix x1 y1 x2 y2) w3,
              mul_assoc w3 (threeWaveGradY3 g_mix x1 y1 x2 y2) x3,
              ← mul_add]
      _ = w3 * threeWaveMixPotential g_mix x1 y1 x2 y2 (-y3) x3 := by rw [h_e3 (-y3) x3]
      _ = w3 * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3 := by
          apply congrArg (fun z => w3 * z)
          unfold threeWaveMixPotential threeWaveMixTorque
          apply congrArg (fun z => g_mix * z)
          rw [mul_neg (x1 * x2 - y1 * y2) y3,
              add_comm (-((x1 * x2 - y1 * y2) * y3)) ((x1 * y2 + y1 * x2) * x3),
              ← sub_eq_add_neg]
  have h_sum :
      (-(w1 * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3)) +
      (-(w2 * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3)) +
      (w3 * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3) =
        (w3 - (w1 + w2)) * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3 := by
    let T := threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3
    show (-(w1 * T)) + (-(w2 * T)) + (w3 * T) = (w3 - (w1 + w2)) * T
    rw [add_comm ((-(w1 * T)) + (-(w2 * T))) (w3 * T),
        ← neg_add (w1 * T) (w2 * T), ← sub_eq_add_neg, ← add_mul, ← sub_mul]
  refine ⟨⟨h_e1 x1 y1, h_e2 x2 y2, h_e3 x3 y3⟩, ⟨h_d1, h_d2, h_d3⟩, ?_⟩
  show (threeWaveGradX1 g_mix x2 y2 x3 y3 * (-(w1 * y1)) +
        threeWaveGradY1 g_mix x2 y2 x3 y3 * (w1 * x1)) +
       (threeWaveGradX2 g_mix x1 y1 x3 y3 * (-(w2 * y2)) +
        threeWaveGradY2 g_mix x1 y1 x3 y3 * (w2 * x2)) +
       (threeWaveGradX3 g_mix x1 y1 x2 y2 * (-(w3 * y3)) +
        threeWaveGradY3 g_mix x1 y1 x2 y2 * (w3 * x3)) =
         (w3 - (w1 + w2)) * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3
  rw [h_d1, h_d2, h_d3]
  exact h_sum

/-- Rational Weierstrass stereographic `SO(2)` cosine `(1 - u²) / (1 + u²)` over any `OrderedField F`. -/
def threeWaveWeierstrassCos (u : F) : F := (1 - sq u) / (1 + sq u)

/-- Rational Weierstrass stereographic `SO(2)` sine `(2 u) / (1 + u²)` over any `OrderedField F`. -/
def threeWaveWeierstrassSin (u : F) : F := (2 * u) / (1 + sq u)

/-- **Corollary 38.4b (`emergent_three_wave_weierstrass_rational_so2_witness`)**:
    **Constructive Rational `SO(2)` Witness for Three-Wave Quadrature Invariance over ANY `OrderedField F`**:
    For ANY rational slopes `u1, u2 : F` (zero transcendental trigonometric axioms required!),
    `(threeWaveWeierstrassCos u, threeWaveWeierstrassSin u)` lies strictly on the unit circle (`0 < 1 + sq u` and
    `sq c + sq s = 1`), providing concrete non-vacuous `SO(2)` gauge transformations over `ℚ` under
    which `threeWaveMixPotential` and `threeWaveMixTorque` are both identically invariant! -/
theorem emergent_three_wave_weierstrass_rational_so2_witness
    (g_mix u1 u2 x1 y1 x2 y2 x3 y3 : F) :
    let c1 := threeWaveWeierstrassCos u1
    let s1 := threeWaveWeierstrassSin u1
    let c2 := threeWaveWeierstrassCos u2
    let s2 := threeWaveWeierstrassSin u2
    let c3 := c1 * c2 - s1 * s2
    let s3 := s1 * c2 + c1 * s2
    ((0 : F) < 1 + sq u1 ∧ (0 : F) < 1 + sq u2) ∧
    (sq c1 + sq s1 = 1 ∧ sq c2 + sq s2 = 1 ∧ sq c3 + sq s3 = 1) ∧
    (threeWaveMixPotential g_mix
      (threeWaveRotX c1 s1 x1 y1) (threeWaveRotY c1 s1 x1 y1)
      (threeWaveRotX c2 s2 x2 y2) (threeWaveRotY c2 s2 x2 y2)
      (threeWaveRotX c3 s3 x3 y3) (threeWaveRotY c3 s3 x3 y3) =
        threeWaveMixPotential g_mix x1 y1 x2 y2 x3 y3) ∧
    (threeWaveMixTorque g_mix
      (threeWaveRotX c1 s1 x1 y1) (threeWaveRotY c1 s1 x1 y1)
      (threeWaveRotX c2 s2 x2 y2) (threeWaveRotY c2 s2 x2 y2)
      (threeWaveRotX c3 s3 x3 y3) (threeWaveRotY c3 s3 x3 y3) =
        threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3) := by
  have h_pos : ∀ u : F, (0 : F) < 1 + sq u :=
    fun u => add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg u)
  have h_unit : ∀ u : F, sq (threeWaveWeierstrassCos u) + sq (threeWaveWeierstrassSin u) = 1 := by
    intro u
    have hd : (1 : F) + sq u ≠ 0 := ne_of_gt (h_pos u)
    apply eq_of_mul_right_cancel hd
    apply eq_of_mul_right_cancel hd
    have h_scale_sq : ∀ a d : F, d ≠ 0 → ((sq (a / d)) * d) * d = sq a := by
      intro a d hd_ne
      unfold sq
      calc (((a / d) * (a / d)) * d) * d
        _ = ((a / d) * ((a / d) * d)) * d := by rw [mul_assoc (a / d) (a / d) d]
        _ = ((a / d) * a) * d := by rw [div_mul_cancel a hd_ne]
        _ = a * ((a / d) * d) := by rw [mul_comm (a / d) a, mul_assoc]
        _ = a * a := by rw [div_mul_cancel a hd_ne]
    unfold threeWaveWeierstrassCos threeWaveWeierstrassSin
    rw [add_mul, add_mul, h_scale_sq (1 - sq u) (1 + sq u) hd,
        h_scale_sq (2 * u) (1 + sq u) hd, one_mul]
    have h_diff : sq (1 + sq u) - sq (1 - sq u) = sq (2 * u) := by
      rw [← m38_diff_sq (1 + sq u) (1 - sq u)]
      have h_sub : (1 + sq u) - (1 - sq u) = 2 * sq u := by
        calc (1 + sq u) - (1 - sq u)
          _ = (1 + sq u) + (sq u - 1) := by rw [sub_eq_add_neg, neg_sub]
          _ = (sq u + 1) + (sq u - 1) := by rw [add_comm (1 : F) (sq u)]
          _ = (sq u + sq u) + (1 - 1) := by
              rw [sub_eq_add_neg (sq u) 1, add_add_add_comm, ← sub_eq_add_neg]
          _ = sq u + sq u := by rw [sub_self, add_zero]
          _ = (1 + 1) * sq u := by rw [add_mul, one_mul]
          _ = 2 * sq u := rfl
      have h_add : (1 + sq u) + (1 - sq u) = 2 := by
        calc (1 + sq u) + (1 - sq u)
          _ = (1 + 1) + (sq u - sq u) := by
              rw [sub_eq_add_neg 1 (sq u), add_add_add_comm, ← sub_eq_add_neg]
          _ = 2 := by rw [sub_self, add_zero]; rfl
      rw [h_sub, h_add]
      unfold sq
      calc (2 * (u * u)) * 2
        _ = ((2 * u) * u) * 2 := by rw [← mul_assoc 2 u u]
        _ = (2 * u) * (u * 2) := mul_assoc (2 * u) u 2
        _ = (2 * u) * (2 * u) := by rw [mul_comm u 2]
    calc sq (1 - sq u) + sq (2 * u)
      _ = sq (1 - sq u) + (sq (1 + sq u) - sq (1 - sq u)) := by rw [← h_diff]
      _ = (sq (1 + sq u) - sq (1 - sq u)) + sq (1 - sq u) := add_comm _ _
      _ = sq (1 + sq u) := sub_add_cancel _ _
      _ = (1 + sq u) * (1 + sq u) := rfl
  have hu1 := h_unit u1
  have hu2 := h_unit u2
  have h_inv := emergent_three_wave_quadrature_rotation_invariance
    g_mix (threeWaveWeierstrassCos u1) (threeWaveWeierstrassSin u1)
    (threeWaveWeierstrassCos u2) (threeWaveWeierstrassSin u2)
    (threeWaveWeierstrassCos u1 * threeWaveWeierstrassCos u2 -
      threeWaveWeierstrassSin u1 * threeWaveWeierstrassSin u2)
    (threeWaveWeierstrassSin u1 * threeWaveWeierstrassCos u2 +
      threeWaveWeierstrassCos u1 * threeWaveWeierstrassSin u2)
    x1 y1 x2 y2 x3 y3 hu1 hu2 rfl rfl
  exact ⟨⟨h_pos u1, h_pos u2⟩, ⟨hu1, hu2, h_inv.1⟩, h_inv.2.1, h_inv.2.2⟩

/-! ### 3. Sum-Frequency Parametric Up-Converter Power Gain & Unconditional Stability -/

/-- **Theorem 38.6 (`emergent_manley_rowe_upconverter_gain_and_stability`)**:
    **Sum-Frequency Parametric Up-Converter Power Gain & Unconditional Passive Stability**:
    Let a lossless nonlinear reactive mixer couple a low-frequency signal port (`0 < w_sig`), a pump
    port (`0 < w_pump`), and the sum-frequency output port (`w_sum = w_sig + w_pump`) satisfying
    the two Manley-Rowe invariants `P_sig / w_sig + P_sum / w_sum = 0` and
    `P_pump / w_pump + P_sum / w_sum = 0`:
    1. **No Negative-Resistance Instability (`P_sum ≤ 0 → 0 ≤ P_sig`, `P_sum ≤ 0 ↔ 0 ≤ P_sig`)**:
       Whenever the sum-frequency port terminates in ANY passive load (`P_sum ≤ 0`, energy extracted
       at `w_sum`), both `0 ≤ P_sig` and `0 ≤ P_pump` hold — the signal input port presents a strictly
       passive/non-negative input resistance and can **NEVER** spontaneously oscillate!
    2. **Exact Manley-Rowe Up-Converter Power Gain (`0 < P_sig`)**:
       When positive signal power `0 < P_sig` enters the low-frequency signal port:
       - Positive sum-frequency power is extracted (`P_sum < 0`, i.e., `0 < -P_sum`),
       - Positive pump power supplies the energy difference (`0 < P_pump` and `(-P_sum) - P_sig = P_pump`),
       - **Exact Conversion Power Gain**: `(-P_sum) / P_sig = w_sum / w_sig = 1 + w_pump / w_sig`,
       - **Strict Power Amplification Above Unity**: `1 < (-P_sum) / P_sig` (`P_sig < -P_sum`)! -/
theorem emergent_manley_rowe_upconverter_gain_and_stability
    {w_sig w_pump w_sum P_sig P_pump P_sum : F}
    (hw_sig  : (0 : F) < w_sig)
    (hw_pump : (0 : F) < w_pump)
    (h_freq  : w_sum = w_sig + w_pump)
    (h_mr1   : P_sig / w_sig + P_sum / w_sum = 0)
    (h_mr2   : P_pump / w_pump + P_sum / w_sum = 0) :
    (P_sum ≤ 0 → (0 : F) ≤ P_sig) ∧
    (P_sum ≤ 0 ↔ (0 : F) ≤ P_sig) ∧
    (P_sum ≤ 0 → (0 : F) ≤ P_pump) ∧
    ((0 : F) < P_sig →
      P_sum < 0 ∧
      (0 : F) < -P_sum ∧
      (0 : F) < P_pump ∧
      (-P_sum) - P_sig = P_pump ∧
      (-P_sum) / P_sig = w_sum / w_sig ∧
      w_sum / w_sig = 1 + w_pump / w_sig ∧
      (1 : F) < (-P_sum) / P_sig) := by
  have hw_sum : (0 : F) < w_sum := by
    rw [h_freq]
    exact add_pos hw_sig hw_pump
  have h_qsum_neg : P_sum / w_sum = -(P_sig / w_sig) :=
    eq_neg_of_add_eq_zero h_mr1
  have h_qsig_eq : P_sig / w_sig = (-P_sum) / w_sum := by
    rw [m38_neg_div, h_qsum_neg, neg_neg]
  have h_qpump_eq : P_pump / w_pump = (-P_sum) / w_sum := by
    have hq2 : P_sum / w_sum = -(P_pump / w_pump) := eq_neg_of_add_eq_zero h_mr2
    rw [m38_neg_div, hq2, neg_neg]
  have h_psig_from_psum : P_sig = w_sig * ((-P_sum) / w_sum) := by
    calc P_sig
      _ = w_sig * (P_sig / w_sig) := (mul_div_cancel_left P_sig (ne_of_gt hw_sig)).symm
      _ = w_sig * ((-P_sum) / w_sum) := by rw [h_qsig_eq]
  have h_ppump_from_psum : P_pump = w_pump * ((-P_sum) / w_sum) := by
    calc P_pump
      _ = w_pump * (P_pump / w_pump) := (mul_div_cancel_left P_pump (ne_of_gt hw_pump)).symm
      _ = w_pump * ((-P_sum) / w_sum) := by rw [h_qpump_eq]
  have h_neg_psum_from_psig : -P_sum = w_sum * (P_sig / w_sig) := by
    calc -P_sum
      _ = w_sum * ((-P_sum) / w_sum) := (mul_div_cancel_left (-P_sum) (ne_of_gt hw_sum)).symm
      _ = w_sum * (P_sig / w_sig) := by rw [← h_qsig_eq]
  have h_ppump_from_psig : P_pump = w_pump * (P_sig / w_sig) := by
    rw [h_ppump_from_psum, ← h_qsig_eq]
  have h_stab_sig : P_sum ≤ 0 → (0 : F) ≤ P_sig := by
    intro h_le
    have h_npsum_nn : (0 : F) ≤ -P_sum := by
      have hn := hyst_neg_le_neg h_le
      rw [neg_zero] at hn
      exact hn
    rw [h_psig_from_psum]
    exact mul_nonneg (le_of_lt hw_sig) (m38_div_nonneg h_npsum_nn hw_sum)
  have h_stab_conv : (0 : F) ≤ P_sig → P_sum ≤ 0 := by
    intro h_sig_nn
    apply nonpos_of_neg_nonneg
    rw [h_neg_psum_from_psig]
    exact mul_nonneg (le_of_lt hw_sum) (m38_div_nonneg h_sig_nn hw_sig)
  have h_stab_pump : P_sum ≤ 0 → (0 : F) ≤ P_pump := by
    intro h_le
    have h_npsum_nn : (0 : F) ≤ -P_sum := by
      have hn := hyst_neg_le_neg h_le
      rw [neg_zero] at hn
      exact hn
    rw [h_ppump_from_psum]
    exact mul_nonneg (le_of_lt hw_pump) (m38_div_nonneg h_npsum_nn hw_sum)
  refine ⟨h_stab_sig, ⟨h_stab_sig, h_stab_conv⟩, h_stab_pump, ?_⟩
  intro h_sig_pos
  have h_q_pos : (0 : F) < P_sig / w_sig := div_pos h_sig_pos hw_sig
  have h_npsum_pos : (0 : F) < -P_sum := by
    rw [h_neg_psum_from_psig]
    exact OrderedField.mul_pos hw_sum h_q_pos
  have h_psum_neg : P_sum < 0 := by
    have hn := m38_neg_lt_zero_of_pos h_npsum_pos
    rw [neg_neg] at hn
    exact hn
  have h_ppump_pos : (0 : F) < P_pump := by
    rw [h_ppump_from_psig]
    exact OrderedField.mul_pos hw_pump h_q_pos
  have h_diff_pump : (-P_sum) - P_sig = P_pump := by
    calc (-P_sum) - P_sig
      _ = w_sum * (P_sig / w_sig) - w_sig * (P_sig / w_sig) := by
          rw [h_neg_psum_from_psig, mul_div_cancel_left P_sig (ne_of_gt hw_sig)]
      _ = (w_sum - w_sig) * (P_sig / w_sig) := (sub_mul w_sum w_sig (P_sig / w_sig)).symm
      _ = w_pump * (P_sig / w_sig) := by
          rw [h_freq, add_comm w_sig w_pump, add_sub_cancel]
      _ = P_pump := h_ppump_from_psig.symm
  have h_gain_eq : (-P_sum) / P_sig = w_sum / w_sig := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h_sig_pos)).mpr
    apply Eq.symm
    calc -P_sum
      _ = w_sum * (P_sig * inv w_sig) := by
          rw [h_neg_psum_from_psig, div_eq_mul_inv]
      _ = P_sig * (w_sum * inv w_sig) := by
          rw [← mul_assoc w_sum P_sig (inv w_sig), mul_comm w_sum P_sig, mul_assoc]
      _ = P_sig * (w_sum / w_sig) := by rw [← div_eq_mul_inv]
  have h_ratio_expand : w_sum / w_sig = 1 + w_pump / w_sig := by
    rw [h_freq, m38_add_div, m38_div_self (ne_of_gt hw_sig)]
  have h_gain_gt_one : (1 : F) < (-P_sum) / P_sig := by
    rw [h_gain_eq, h_ratio_expand]
    have h_excess : (0 : F) < w_pump / w_sig := div_pos hw_pump hw_sig
    have h_lt := OrderedField.add_lt_add_left h_excess 1
    rw [add_zero] at h_lt
    exact h_lt
  exact ⟨h_psum_neg, h_npsum_pos, h_ppump_pos, h_diff_pump, h_gain_eq, h_ratio_expand, h_gain_gt_one⟩

/-! ### 4. Difference-Frequency Parametric Amplifier & Synthesized Negative Resistance -/

/-- **Theorem 38.7 (`emergent_manley_rowe_downconverter_negative_resistance_gain`)**:
    **Difference-Frequency Parametric Amplifier & Simultaneous Dual-Mode Emission (Negative Resistance)**:
    Relabel the highest resonant frequency as the **pump** `w_pump = w_sig + w_idl` (`0 < w_sig`, `0 < w_idl`)
    coupling to a signal mode `w_sig` and idler mode `w_idl` under the Manley-Rowe invariants
    `P_sig / w_sig + P_pump / w_pump = 0` and `P_idl / w_idl + P_pump / w_pump = 0`.
    Whenever positive pump power is injected (`0 < P_pump`):
    1. `P_sig = -((w_sig / w_pump) * P_pump)` and `P_sig < 0`,
    2. `P_idl = -((w_idl / w_pump) * P_pump)` and `P_idl < 0`,
    3. **Simultaneous Signal & Idler Power Emission**: BOTH `0 < -P_sig` AND `0 < -P_idl`
       (a single high-frequency pump quantum splits coherently into one emitted signal quantum at `w_sig`
       and one emitted idler quantum at `w_idl`, synthesizing active negative resistance at `w_sig`!),
    4. **Exact Quantum-Proportionate Pump Partition**: `(-P_sig) + (-P_idl) = P_pump` AND
       `(-P_sig) / w_sig = (-P_idl) / w_idl`! -/
theorem emergent_manley_rowe_downconverter_negative_resistance_gain
    {w_sig w_idl w_pump P_sig P_idl P_pump : F}
    (hw_sig  : (0 : F) < w_sig)
    (hw_idl  : (0 : F) < w_idl)
    (h_freq  : w_pump = w_sig + w_idl)
    (h_mr1   : P_sig / w_sig + P_pump / w_pump = 0)
    (h_mr2   : P_idl / w_idl + P_pump / w_pump = 0)
    (hP_pump : (0 : F) < P_pump) :
    (P_sig = -((w_sig / w_pump) * P_pump) ∧ P_sig < 0) ∧
    (P_idl = -((w_idl / w_pump) * P_pump) ∧ P_idl < 0) ∧
    ((0 : F) < -P_sig ∧ (0 : F) < -P_idl) ∧
    ((-P_sig) + (-P_idl) = P_pump ∧ (-P_sig) / w_sig = (-P_idl) / w_idl) := by
  have hw_pump : (0 : F) < w_pump := by
    rw [h_freq]
    exact add_pos hw_sig hw_idl
  have h_qsig : P_sig / w_sig = -(P_pump / w_pump) := by
    rw [add_comm] at h_mr1
    exact eq_neg_of_add_eq_zero h_mr1
  have h_qidl : P_idl / w_idl = -(P_pump / w_pump) := by
    rw [add_comm] at h_mr2
    exact eq_neg_of_add_eq_zero h_mr2
  have h_psig_eq : P_sig = -((w_sig / w_pump) * P_pump) := by
    calc P_sig
      _ = w_sig * (P_sig / w_sig) := (mul_div_cancel_left P_sig (ne_of_gt hw_sig)).symm
      _ = w_sig * (-(P_pump / w_pump)) := by rw [h_qsig]
      _ = -(w_sig * (P_pump * inv w_pump)) := by rw [mul_neg, div_eq_mul_inv]
      _ = -((w_sig * inv w_pump) * P_pump) := by
          rw [mul_comm P_pump (inv w_pump), ← mul_assoc w_sig (inv w_pump) P_pump]
      _ = -((w_sig / w_pump) * P_pump) := by rw [← div_eq_mul_inv]
  have h_pidl_eq : P_idl = -((w_idl / w_pump) * P_pump) := by
    calc P_idl
      _ = w_idl * (P_idl / w_idl) := (mul_div_cancel_left P_idl (ne_of_gt hw_idl)).symm
      _ = w_idl * (-(P_pump / w_pump)) := by rw [h_qidl]
      _ = -(w_idl * (P_pump * inv w_pump)) := by rw [mul_neg, div_eq_mul_inv]
      _ = -((w_idl * inv w_pump) * P_pump) := by
          rw [mul_comm P_pump (inv w_pump), ← mul_assoc w_idl (inv w_pump) P_pump]
      _ = -((w_idl / w_pump) * P_pump) := by rw [← div_eq_mul_inv]
  have h_emit_sig_pos : (0 : F) < (w_sig / w_pump) * P_pump :=
    OrderedField.mul_pos (div_pos hw_sig hw_pump) hP_pump
  have h_emit_idl_pos : (0 : F) < (w_idl / w_pump) * P_pump :=
    OrderedField.mul_pos (div_pos hw_idl hw_pump) hP_pump
  have h_npsig_pos : (0 : F) < -P_sig := by
    rw [h_psig_eq, neg_neg]
    exact h_emit_sig_pos
  have h_npidl_pos : (0 : F) < -P_idl := by
    rw [h_pidl_eq, neg_neg]
    exact h_emit_idl_pos
  have h_psig_neg : P_sig < 0 := by
    rw [h_psig_eq]
    exact m38_neg_lt_zero_of_pos h_emit_sig_pos
  have h_pidl_neg : P_idl < 0 := by
    rw [h_pidl_eq]
    exact m38_neg_lt_zero_of_pos h_emit_idl_pos
  have h_split : (-P_sig) + (-P_idl) = P_pump := by
    rw [h_psig_eq, h_pidl_eq, neg_neg, neg_neg, ← add_mul, ← m38_add_div,
        ← h_freq, m38_div_self (ne_of_gt hw_pump), one_mul]
  have h_action_eq : (-P_sig) / w_sig = (-P_idl) / w_idl := by
    rw [m38_neg_div, m38_neg_div, h_qsig, h_qidl]
  exact ⟨⟨h_psig_eq, h_psig_neg⟩, ⟨h_pidl_eq, h_pidl_neg⟩,
         ⟨h_npsig_pos, h_npidl_pos⟩, ⟨h_split, h_action_eq⟩⟩

/-- **Corollary 38.7b (`emergent_parametric_amplifier_synthesized_negative_resistance`)**:
    **Synthesized Negative Input Resistance & Degenerate `2 * w_sig` JPA 50/50 Pump Splitting**:
    1. When the signal port carries non-zero current amplitude `I_sig ≠ 0` with Ohm/port relation
       `P_sig = R_in * sq I_sig`, difference-frequency pumping (`w_pump = w_sig + w_idl`, `0 < P_pump`)
       synthesizes a **strictly negative effective input resistance**:
       `R_in = -(((w_sig / w_pump) * P_pump) / sq I_sig) < 0`!
    2. In the **degenerate parametric amplifier / Josephson JPA** (`w_idl = w_sig`, so `w_pump = 2 * w_sig`),
       injected pump power divides in an exact **50/50 quantum split**:
       `-P_sig = P_pump / 2` and `-P_idl = P_pump / 2`! -/
theorem emergent_parametric_amplifier_synthesized_negative_resistance
    {w_sig w_idl w_pump P_sig P_idl P_pump I_sig R_in : F}
    (hw_sig  : (0 : F) < w_sig)
    (hw_idl  : (0 : F) < w_idl)
    (h_freq  : w_pump = w_sig + w_idl)
    (h_mr1   : P_sig / w_sig + P_pump / w_pump = 0)
    (h_mr2   : P_idl / w_idl + P_pump / w_pump = 0)
    (hP_pump : (0 : F) < P_pump)
    (hI_sig  : I_sig ≠ 0)
    (h_ohm   : P_sig = R_in * sq I_sig) :
    (R_in = -(((w_sig / w_pump) * P_pump) / sq I_sig) ∧ R_in < 0) ∧
    (w_idl = w_sig → (-P_sig = P_pump / 2 ∧ -P_idl = P_pump / 2)) := by
  have h_down := emergent_manley_rowe_downconverter_negative_resistance_gain
    hw_sig hw_idl h_freq h_mr1 h_mr2 hP_pump
  have h_isq_pos : (0 : F) < sq I_sig := sq_pos_of_ne_zero hI_sig
  have hw_pump : (0 : F) < w_pump := by
    rw [h_freq]
    exact add_pos hw_sig hw_idl
  have h_rin_eq : R_in = -(((w_sig / w_pump) * P_pump) / sq I_sig) := by
    calc R_in
      _ = (R_in * sq I_sig) / sq I_sig := (mul_div_cancel_right R_in (ne_of_gt h_isq_pos)).symm
      _ = (-((w_sig / w_pump) * P_pump)) / sq I_sig := by rw [← h_ohm, h_down.1.1]
      _ = -(((w_sig / w_pump) * P_pump) / sq I_sig) := m38_neg_div _ _
  have h_rin_neg : R_in < 0 := by
    rw [h_rin_eq]
    have h_num_pos : (0 : F) < (w_sig / w_pump) * P_pump :=
      OrderedField.mul_pos (div_pos hw_sig hw_pump) hP_pump
    exact m38_neg_lt_zero_of_pos (div_pos h_num_pos h_isq_pos)
  refine ⟨⟨h_rin_eq, h_rin_neg⟩, ?_⟩
  intro h_deg
  have h_eq_emit : -P_sig = -P_idl := by
    rw [h_down.1.1, h_down.2.1.1, h_deg]
  have h_two_sig : (-P_sig) * 2 = P_pump := by
    calc (-P_sig) * 2
      _ = (-P_sig) * (1 + 1) := rfl
      _ = (-P_sig) + (-P_sig) := by rw [mul_add, mul_one]
      _ = (-P_sig) + (-P_idl) := by rw [← h_eq_emit]
      _ = P_pump := h_down.2.2.2.1
  have h_half_sig : -P_sig = P_pump / 2 := by
    apply (eq_div_iff_mul_eq two_ne_zero).mpr
    rw [mul_comm 2 (-P_sig)]
    exact h_two_sig
  exact ⟨h_half_sig, h_eq_emit.symm.trans h_half_sig⟩

/-! ### 5. General `(M, N)` Multi-Harmonic Lattice Manley-Rowe Theorem (via `finSum_comm` Fubini) -/

/-- **Theorem 38.8 (`emergent_general_mn_manley_rowe_lattice`)**:
    **General `(M, N)` Multi-Harmonic Sideband Lattice Manley-Rowe Theorem**:
    Consider an `M × N` lattice of harmonic sidebands at frequencies `w m n = a m * w1 + b n * w2`
    (covering arbitrary positive/negative/rational harmonic indices `a : Fin M → F`, `b : Fin N → F`)
    exchanging discrete action packets `dJ : Fin M → Fin N → F` with two fundamental modes `(w1, w2)`:
    - Fundamental 1 work/power: `W1 = finSum M (fun m => finSum N (fun n => (a m * w1) * dJ m n))`,
    - Fundamental 2 work/power: `W2 = finSum N (fun n => finSum M (fun m => (b n * w2) * dJ m n))`,
    - Sideband `(m, n)` external work/power: `W_sb m n = -(w m n * dJ m n)`.
    Proved purely via `finSum` double-sum Fubini commutation (`finSum_comm`):
    1. **Exact Global `(M, N)` Multi-Harmonic Power/Work Conservation**:
       `W1 + W2 + finSum M (fun m => finSum N (fun n => W_sb m n)) = 0`
       (holds unconditionally even if some sidebands vanish!),
    2. **First General `(M, N)` Manley-Rowe Sum** (for `w1 ≠ 0` and `∀ m n, w m n ≠ 0`):
       `W1 / w1 + finSum M (fun m => finSum N (fun n => (a m * W_sb m n) / w m n)) = 0`,
    3. **Second General `(M, N)` Manley-Rowe Sum** (for `w2 ≠ 0` and `∀ m n, w m n ≠ 0`, in BOTH
       `(N, M)` and Fubini-swapped `(M, N)` orders):
       `W2 / w2 + finSum N (fun n => finSum M (fun m => (b n * W_sb m n) / w m n)) = 0` AND
       `W2 / w2 + finSum M (fun m => finSum N (fun n => (b n * W_sb m n) / w m n)) = 0`! -/
theorem emergent_general_mn_manley_rowe_lattice
    {M N : Nat} {w1 w2 W1 W2 : F}
    (a : Fin M → F) (b : Fin N → F)
    (w dJ W_sb : Fin M → Fin N → F)
    (hw_def : ∀ (m : Fin M) (n : Fin N), w m n = a m * w1 + b n * w2)
    (hW1 : W1 = finSum M (fun m => finSum N (fun n => (a m * w1) * dJ m n)))
    (hW2 : W2 = finSum N (fun n => finSum M (fun m => (b n * w2) * dJ m n)))
    (hW_sb : ∀ (m : Fin M) (n : Fin N), W_sb m n = -(w m n * dJ m n)) :
    (W1 + W2 + finSum M (fun m => finSum N (fun n => W_sb m n)) = 0) ∧
    (w1 ≠ 0 → (∀ (m : Fin M) (n : Fin N), w m n ≠ 0) →
      W1 / w1 + finSum M (fun m => finSum N (fun n => (a m * W_sb m n) / w m n)) = 0) ∧
    (w2 ≠ 0 → (∀ (m : Fin M) (n : Fin N), w m n ≠ 0) →
      W2 / w2 + finSum N (fun n => finSum M (fun m => (b n * W_sb m n) / w m n)) = 0 ∧
      W2 / w2 + finSum M (fun m => finSum N (fun n => (b n * W_sb m n) / w m n)) = 0) := by
  have hW2_fubini : W2 = finSum M (fun m => finSum N (fun n => (b n * w2) * dJ m n)) := by
    rw [hW2]
    exact finSum_comm N M (fun n m => (b n * w2) * dJ m n)
  have h_energy : W1 + W2 + finSum M (fun m => finSum N (fun n => W_sb m n)) = 0 := by
    rw [hW1, hW2_fubini, ← finSum_add, ← finSum_add]
    calc finSum M (fun m =>
           (finSum N (fun n => (a m * w1) * dJ m n) +
            finSum N (fun n => (b n * w2) * dJ m n)) +
           finSum N (fun n => W_sb m n))
      _ = finSum M (fun m =>
            finSum N (fun n =>
              ((a m * w1) * dJ m n + (b n * w2) * dJ m n) + W_sb m n)) := by
          apply finSum_congr
          intro m
          rw [← finSum_add, ← finSum_add]
      _ = finSum M (fun _ => (0 : F)) := by
          apply finSum_congr
          intro m
          calc finSum N (fun n => ((a m * w1) * dJ m n + (b n * w2) * dJ m n) + W_sb m n)
            _ = finSum N (fun _ => (0 : F)) := by
                apply finSum_congr
                intro n
                rw [← add_mul (a m * w1) (b n * w2) (dJ m n), ← hw_def m n,
                    hW_sb m n, add_neg_cancel]
            _ = 0 := finSum_zero N
      _ = 0 := finSum_zero M
  refine ⟨h_energy, ?_, ?_⟩
  · intro hw1 hw_ne
    have hW1_div : W1 / w1 = finSum M (fun m => finSum N (fun n => a m * dJ m n)) := by
      rw [hW1, ← m38_finSum_div]
      apply finSum_congr
      intro m
      rw [← m38_finSum_div]
      apply finSum_congr
      intro n
      calc ((a m * w1) * dJ m n) / w1
        _ = (w1 * (a m * dJ m n)) / w1 := by
            rw [mul_comm (a m) w1, mul_assoc w1 (a m) (dJ m n)]
        _ = a m * dJ m n := m38_mul_div_cancel_left _ hw1
    have h_sb1 :
        finSum M (fun m => finSum N (fun n => (a m * W_sb m n) / w m n)) =
          -(finSum M (fun m => finSum N (fun n => a m * dJ m n))) := by
      calc finSum M (fun m => finSum N (fun n => (a m * W_sb m n) / w m n))
        _ = finSum M (fun m => finSum N (fun n => -(a m * dJ m n))) := by
            apply finSum_congr
            intro m
            apply finSum_congr
            intro n
            rw [hW_sb m n, mul_neg, m38_neg_div]
            apply congrArg Neg.neg
            calc (a m * (w m n * dJ m n)) / w m n
              _ = (w m n * (a m * dJ m n)) / w m n := by
                  rw [← mul_assoc (a m) (w m n) (dJ m n), mul_comm (a m) (w m n),
                      mul_assoc (w m n) (a m) (dJ m n)]
              _ = a m * dJ m n := m38_mul_div_cancel_left _ (hw_ne m n)
        _ = finSum M (fun m => -(finSum N (fun n => a m * dJ m n))) :=
            finSum_congr (fun _ => finSum_neg N _)
        _ = -(finSum M (fun m => finSum N (fun n => a m * dJ m n))) := finSum_neg M _
    rw [hW1_div, h_sb1, add_neg_cancel]
  · intro hw2 hw_ne
    have hW2_div : W2 / w2 = finSum N (fun n => finSum M (fun m => b n * dJ m n)) := by
      rw [hW2, ← m38_finSum_div]
      apply finSum_congr
      intro n
      rw [← m38_finSum_div]
      apply finSum_congr
      intro m
      calc ((b n * w2) * dJ m n) / w2
        _ = (w2 * (b n * dJ m n)) / w2 := by
            rw [mul_comm (b n) w2, mul_assoc w2 (b n) (dJ m n)]
        _ = b n * dJ m n := m38_mul_div_cancel_left _ hw2
    have h_sb2_nm :
        finSum N (fun n => finSum M (fun m => (b n * W_sb m n) / w m n)) =
          -(finSum N (fun n => finSum M (fun m => b n * dJ m n))) := by
      calc finSum N (fun n => finSum M (fun m => (b n * W_sb m n) / w m n))
        _ = finSum N (fun n => finSum M (fun m => -(b n * dJ m n))) := by
            apply finSum_congr
            intro n
            apply finSum_congr
            intro m
            rw [hW_sb m n, mul_neg, m38_neg_div]
            apply congrArg Neg.neg
            calc (b n * (w m n * dJ m n)) / w m n
              _ = (w m n * (b n * dJ m n)) / w m n := by
                  rw [← mul_assoc (b n) (w m n) (dJ m n), mul_comm (b n) (w m n),
                      mul_assoc (w m n) (b n) (dJ m n)]
              _ = b n * dJ m n := m38_mul_div_cancel_left _ (hw_ne m n)
        _ = finSum N (fun n => -(finSum M (fun m => b n * dJ m n))) :=
            finSum_congr (fun _ => finSum_neg M _)
        _ = -(finSum N (fun n => finSum M (fun m => b n * dJ m n))) := finSum_neg N _
    have h_nm_zero :
        W2 / w2 + finSum N (fun n => finSum M (fun m => (b n * W_sb m n) / w m n)) = 0 := by
      rw [hW2_div, h_sb2_nm, add_neg_cancel]
    have h_mn_zero :
        W2 / w2 + finSum M (fun m => finSum N (fun n => (b n * W_sb m n) / w m n)) = 0 := by
      rw [finSum_comm M N (fun m n => (b n * W_sb m n) / w m n)]
      exact h_nm_zero
    exact ⟨h_nm_zero, h_mn_zero⟩

/-- **Corollary 38.8b (`emergent_general_mn_manley_rowe_implies_power_conservation`)**:
    **Converse Synthesis — Global Multi-Harmonic Power Conservation Emerges from the Two `(M, N)` Manley-Rowe Sums**:
    For ANY two fundamental powers `(P1, P2)` and ANY `M × N` sideband power matrix `P_sb : Fin M → Fin N → F`
    at frequencies `w m n = a m * w1 + b n * w2` (`w1 ≠ 0`, `w2 ≠ 0`, `∀ m n, w m n ≠ 0`) obeying the
    two general `(M, N)` Manley-Rowe relations, multiplying the first relation by `w1` and the second by
    `w2` and commuting the double sum via `finSum_comm` automatically yields global power conservation:
    `P1 + P2 + finSum M (fun m => finSum N (fun n => P_sb m n)) = 0`! -/
theorem emergent_general_mn_manley_rowe_implies_power_conservation
    {M N : Nat} {w1 w2 P1 P2 : F}
    (a : Fin M → F) (b : Fin N → F)
    (w P_sb : Fin M → Fin N → F)
    (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0)
    (hw_def : ∀ (m : Fin M) (n : Fin N), w m n = a m * w1 + b n * w2)
    (hw_ne  : ∀ (m : Fin M) (n : Fin N), w m n ≠ 0)
    (h_mr1  : P1 / w1 + finSum M (fun m => finSum N (fun n => (a m * P_sb m n) / w m n)) = 0)
    (h_mr2  : P2 / w2 + finSum N (fun n => finSum M (fun m => (b n * P_sb m n) / w m n)) = 0) :
    P1 + P2 + finSum M (fun m => finSum N (fun n => P_sb m n)) = 0 := by
  have h1_scaled :
      P1 + finSum M (fun m => finSum N (fun n => ((a m * w1) * P_sb m n) / w m n)) = 0 := by
    have h0 : w1 * (P1 / w1 + finSum M (fun m => finSum N (fun n => (a m * P_sb m n) / w m n))) = 0 := by
      rw [h_mr1, mul_zero]
    rw [mul_add, mul_div_cancel_left P1 hw1, mul_finSum] at h0
    have h_inner :
        finSum M (fun m => w1 * finSum N (fun n => (a m * P_sb m n) / w m n)) =
          finSum M (fun m => finSum N (fun n => ((a m * w1) * P_sb m n) / w m n)) := by
      apply finSum_congr
      intro m
      rw [mul_finSum]
      apply finSum_congr
      intro n
      rw [div_eq_mul_inv, ← mul_assoc w1 (a m * P_sb m n) (inv (w m n)),
          ← mul_assoc w1 (a m) (P_sb m n), mul_comm w1 (a m), ← div_eq_mul_inv]
    rw [h_inner] at h0
    exact h0
  have h2_scaled :
      P2 + finSum M (fun m => finSum N (fun n => ((b n * w2) * P_sb m n) / w m n)) = 0 := by
    have h0 : w2 * (P2 / w2 + finSum N (fun n => finSum M (fun m => (b n * P_sb m n) / w m n))) = 0 := by
      rw [h_mr2, mul_zero]
    rw [mul_add, mul_div_cancel_left P2 hw2, mul_finSum] at h0
    have h_inner :
        finSum N (fun n => w2 * finSum M (fun m => (b n * P_sb m n) / w m n)) =
          finSum M (fun m => finSum N (fun n => ((b n * w2) * P_sb m n) / w m n)) := by
      calc finSum N (fun n => w2 * finSum M (fun m => (b n * P_sb m n) / w m n))
        _ = finSum N (fun n => finSum M (fun m => ((b n * w2) * P_sb m n) / w m n)) := by
            apply finSum_congr
            intro n
            rw [mul_finSum]
            apply finSum_congr
            intro m
            rw [div_eq_mul_inv, ← mul_assoc w2 (b n * P_sb m n) (inv (w m n)),
                ← mul_assoc w2 (b n) (P_sb m n), mul_comm w2 (b n), ← div_eq_mul_inv]
        _ = finSum M (fun m => finSum N (fun n => ((b n * w2) * P_sb m n) / w m n)) :=
            finSum_comm N M _
    rw [h_inner] at h0
    exact h0
  have h_sum_both :
      (P1 + finSum M (fun m => finSum N (fun n => ((a m * w1) * P_sb m n) / w m n))) +
      (P2 + finSum M (fun m => finSum N (fun n => ((b n * w2) * P_sb m n) / w m n))) = 0 := by
    rw [h1_scaled, h2_scaled, add_zero]
  rw [add_add_add_comm, ← finSum_add] at h_sum_both
  have h_collapse :
      finSum M (fun m =>
        finSum N (fun n => ((a m * w1) * P_sb m n) / w m n) +
        finSum N (fun n => ((b n * w2) * P_sb m n) / w m n)) =
      finSum M (fun m => finSum N (fun n => P_sb m n)) := by
    apply finSum_congr
    intro m
    rw [← finSum_add]
    apply finSum_congr
    intro n
    rw [← m38_add_div, ← add_mul (a m * w1) (b n * w2) (P_sb m n),
        ← hw_def m n, m38_mul_div_cancel_left _ (hw_ne m n)]
  rw [h_collapse] at h_sum_both
  exact h_sum_both

/-- **Corollary 38.8c (`emergent_nat_harmonic_grid_manley_rowe`)**:
    **Positive-Integer `(m + 1, n + 1)` Harmonic Sideband Grid Specialization**:
    On the concrete natural-number harmonic grid `w(m, n) = (m + 1) • w1 + (n + 1) • w2` with
    `0 < w1` and `0 < w2`, every sideband frequency is **unconditionally strictly positive**
    (`0 < w(m, n)`), and BOTH general `(M, N)` Manley-Rowe sums plus total power conservation
    hold constructively without any external non-vanishing sideband assumptions! -/
theorem emergent_nat_harmonic_grid_manley_rowe
    {M N : Nat} {w1 w2 : F}
    (hw1 : (0 : F) < w1) (hw2 : (0 : F) < w2)
    (dJ : Fin M → Fin N → F) :
    let a : Fin M → F := fun m => m38_natScale (m.val + 1) (1 : F)
    let b : Fin N → F := fun n => m38_natScale (n.val + 1) (1 : F)
    let w : Fin M → Fin N → F :=
      fun m n => m38_natScale (m.val + 1) w1 + m38_natScale (n.val + 1) w2
    let W1 : F := finSum M (fun m => finSum N (fun n => m38_natScale (m.val + 1) w1 * dJ m n))
    let W2 : F := finSum N (fun n => finSum M (fun m => m38_natScale (n.val + 1) w2 * dJ m n))
    let W_sb : Fin M → Fin N → F := fun m n => -(w m n * dJ m n)
    (∀ (m : Fin M) (n : Fin N), (0 : F) < w m n) ∧
    (W1 + W2 + finSum M (fun m => finSum N (fun n => W_sb m n)) = 0) ∧
    (W1 / w1 + finSum M (fun m => finSum N (fun n => (a m * W_sb m n) / w m n)) = 0) ∧
    (W2 / w2 + finSum N (fun n => finSum M (fun m => (b n * W_sb m n) / w m n)) = 0 ∧
     W2 / w2 + finSum M (fun m => finSum N (fun n => (b n * W_sb m n) / w m n)) = 0) := by
  let a : Fin M → F := fun m => m38_natScale (m.val + 1) (1 : F)
  let b : Fin N → F := fun n => m38_natScale (n.val + 1) (1 : F)
  let w : Fin M → Fin N → F :=
    fun m n => m38_natScale (m.val + 1) w1 + m38_natScale (n.val + 1) w2
  let W1 : F := finSum M (fun m => finSum N (fun n => m38_natScale (m.val + 1) w1 * dJ m n))
  let W2 : F := finSum N (fun n => finSum M (fun m => m38_natScale (n.val + 1) w2 * dJ m n))
  let W_sb : Fin M → Fin N → F := fun m n => -(w m n * dJ m n)
  have hw_pos : ∀ (m : Fin M) (n : Fin N), (0 : F) < w m n :=
    fun m n => add_pos (m38_natScale_succ_pos m.val hw1) (m38_natScale_succ_pos n.val hw2)
  have hw_ne : ∀ (m : Fin M) (n : Fin N), w m n ≠ 0 :=
    fun m n => ne_of_gt (hw_pos m n)
  have hw_def : ∀ (m : Fin M) (n : Fin N), w m n = a m * w1 + b n * w2 := by
    intro m n
    show m38_natScale (m.val + 1) w1 + m38_natScale (n.val + 1) w2 =
         m38_natScale (m.val + 1) (1 : F) * w1 + m38_natScale (n.val + 1) (1 : F) * w2
    rw [m38_natScale_mul, m38_natScale_mul]
  have hW1_eq : W1 = finSum M (fun m => finSum N (fun n => (a m * w1) * dJ m n)) := by
    apply finSum_congr
    intro m
    apply finSum_congr
    intro n
    show m38_natScale (m.val + 1) w1 * dJ m n = (m38_natScale (m.val + 1) (1 : F) * w1) * dJ m n
    rw [m38_natScale_mul]
  have hW2_eq : W2 = finSum N (fun n => finSum M (fun m => (b n * w2) * dJ m n)) := by
    apply finSum_congr
    intro n
    apply finSum_congr
    intro m
    show m38_natScale (n.val + 1) w2 * dJ m n = (m38_natScale (n.val + 1) (1 : F) * w2) * dJ m n
    rw [m38_natScale_mul]
  have h_main := emergent_general_mn_manley_rowe_lattice
    a b w dJ W_sb hw_def hW1_eq hW2_eq (fun _ _ => rfl)
  exact ⟨hw_pos,
         h_main.1,
         h_main.2.1 (ne_of_gt hw1) hw_ne,
         h_main.2.2 (ne_of_gt hw2) hw_ne⟩

end ManleyRoweParametricMixingModule
