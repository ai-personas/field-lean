/-!
================================================================================
MODULE M142: EMERGENT SWITCHED-CAPACITOR CHARGE-MULTIPLIER CONSERVATION,
DICKSON VS COCKCROFT-WALTON CUBIC-TO-LINEAR IMPEDANCE COLLAPSE &
CAUCHY-SCHWARZ OPTIMAL DIE-AREA TAPERING
================================================================================
Constructed strictly bottom-up from raw two-phase (`phi_1, phi_2`) capacitor KCL,
linear plate constitutives (`q = C * v`), and switched-branch equilibrium over an
arbitrary `OrderedField F` (`Init`-only, zero external imports, zero custom
`axiom`, zero `sorry`, zero `Classical.choice`, zero `propext`, zero `Quot.sound`,
zero `simp`, zero `funext`, zero `instance : OfNat` declarations, and zero
postulated top-down energy conservation laws).
================================================================================
-/

section M142DicksonCockcroftImpedanceHierarchyModule

-- ============================================================================
-- SECTION 1: CONSTRUCTIVE DEFINITIONS & MULTIPLIER TOPOLOGY PRIMITIVES
-- ============================================================================

def m142_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m142_natF k + 1

def m142_powF {F : Type u} [OrderedField F] (x : F) : Nat → F
  | 0 => 1
  | Nat.succ k => x * m142_powF x k

def m142_sumIdNat : Nat → Nat
  | 0 => 0
  | Nat.succ n => m142_sumIdNat n + (n + 1)

def m142_sumSqNat : Nat → Nat
  | 0 => 0
  | Nat.succ n => m142_sumSqNat n + (n + 1) * (n + 1)

def m142_succFin {n : Nat} (i : Fin n) : Fin (n + 1) :=
  ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

def m142_rSSL {F : Type u} [OrderedField F] {n : Nat}
    (f_sw : F) (a C : Fin n → F) : F :=
  (1 / f_sw) * finSum n (fun k => sq (a k) / C k)

def m142_rFSL {F : Type u} [OrderedField F] {m : Nat}
    (b Ron D : Fin m → F) : F :=
  finSum m (fun j => (sq (b j) * Ron j) / D j)

def m142_cycleJouleHeat {F : Type u} [OrderedField F] {n : Nat}
    (q_out : F) (a C : Fin n → F) : F :=
  finSum n (fun k => (sq (a k) * sq q_out) / C k)

def m142_dicksonWeight {F : Type u} [OrderedField F] (N : Nat) : Fin N → F :=
  fun _ => 1

def m142_cwWeight {F : Type u} [OrderedField F] (N : Nat) : Fin N → F :=
  fun k => m142_natF (k.val + 1)

def m142_uniformCap {F : Type u} [OrderedField F] (N : Nat) (C_tot : F) : Fin N → F :=
  fun _ => C_tot / m142_natF N

def m142_vec3 {F : Type u} [OrderedField F] (x0 x1 x2 : F) : Fin 3 → F :=
  fun k =>
    if k.val = 0 then x0
    else if k.val = 1 then x1
    else x2

def m142_alphaSubstep {F : Type u} [OrderedField F]
    (R_ssl R_fsl : F) (K : Nat) : F :=
  m142_powF (1 / (1 + (2 * R_ssl) / (m142_natF K * R_fsl))) K

def m142_rOutSubstep {F : Type u} [OrderedField F]
    (R_ssl R_fsl : F) (K : Nat) : F :=
  let alpha := m142_alphaSubstep R_ssl R_fsl K
  R_ssl * ((1 + alpha) / (1 - alpha))

-- ============================================================================
-- SECTION 2: ZERO-PROPEXT CONSTRUCTIVE NAT & FIELD ALGEBRA HELPERS
-- ============================================================================

private theorem m142_nat_zero_add : ∀ (n : Nat), 0 + n = n
  | 0 => rfl
  | Nat.succ k => congrArg Nat.succ (m142_nat_zero_add k)

private theorem m142_nat_succ_add (a : Nat) : ∀ (b : Nat), Nat.succ a + b = Nat.succ (a + b)
  | 0 => rfl
  | Nat.succ k => congrArg Nat.succ (m142_nat_succ_add a k)

private theorem m142_nat_add_assoc (a b : Nat) : ∀ (c : Nat), (a + b) + c = a + (b + c)
  | 0 => rfl
  | Nat.succ k => congrArg Nat.succ (m142_nat_add_assoc a b k)

private theorem m142_nat_add_comm (a : Nat) : ∀ (b : Nat), a + b = b + a
  | 0 => (m142_nat_zero_add a).symm
  | Nat.succ k => (congrArg Nat.succ (m142_nat_add_comm a k)).trans (m142_nat_succ_add k a).symm

private theorem m142_nat_zero_mul : ∀ (n : Nat), 0 * n = 0
  | 0 => rfl
  | Nat.succ k => m142_nat_zero_mul k

private theorem m142_nat_succ_mul (a : Nat) : ∀ (b : Nat), Nat.succ a * b = a * b + b
  | 0 => rfl
  | Nat.succ k => by
      show Nat.succ (Nat.succ a * k + a) = Nat.succ ((a * k + a) + k)
      rw [m142_nat_succ_mul a k, m142_nat_add_assoc (a * k) k a,
          m142_nat_add_comm k a, ← m142_nat_add_assoc (a * k) a k]

private theorem m142_nat_mul_comm (a : Nat) : ∀ (b : Nat), a * b = b * a
  | 0 => (m142_nat_zero_mul a).symm
  | Nat.succ k => by
      show a * k + a = Nat.succ k * a
      rw [m142_nat_mul_comm a k, m142_nat_succ_mul k a]

private theorem m142_nat_mul_one (a : Nat) : a * 1 = a :=
  m142_nat_zero_add a

private theorem m142_nat_one_mul (a : Nat) : 1 * a = a :=
  (m142_nat_mul_comm 1 a).trans (m142_nat_mul_one a)

private theorem m142_nat_mul_add (a b : Nat) : ∀ (c : Nat), a * (b + c) = a * b + a * c
  | 0 => rfl
  | Nat.succ k => by
      show a * (b + k) + a = a * b + (a * k + a)
      rw [m142_nat_mul_add a b k, m142_nat_add_assoc]

private theorem m142_nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [m142_nat_mul_comm (a + b) c, m142_nat_mul_add c a b,
      m142_nat_mul_comm c a, m142_nat_mul_comm c b]

private theorem m142_nat_mul_assoc (a b : Nat) : ∀ (c : Nat), (a * b) * c = a * (b * c)
  | 0 => rfl
  | Nat.succ k => by
      show (a * b) * k + a * b = a * (b * k + b)
      rw [m142_nat_mul_assoc a b k, m142_nat_mul_add a (b * k) b]

private theorem m142_div_eq_of_mul_eq {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) (h : b * a = c) : c / b = a :=
  ((eq_div_iff_mul_eq hb).mpr h).symm

private theorem m142_sub_sub_eq_sub_add {F : Type u} [OrderedField F] (x a b : F) :
    (x - a) - b = x - (a + b) := by
  rw [sub_eq_add_neg (x - a) b, sub_eq_add_neg x a, add_assoc, ← neg_add, ← sub_eq_add_neg]

private theorem m142_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m142_natF (a + b) : F) = m142_natF a + m142_natF b
  | 0 => by
      have h0 : (m142_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m142_natF (a + Nat.succ b) : F) = m142_natF (a + b) + 1 := rfl
      have hsb : (m142_natF (Nat.succ b) : F) = m142_natF b + 1 := rfl
      rw [hs, hsb, m142_natF_add a b, add_assoc]

private theorem m142_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m142_natF (a * b) : F) = m142_natF a * m142_natF b
  | 0 => by
      have h0 : (m142_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m142_natF (a * Nat.succ b) : F) = m142_natF (a * b + a) := rfl
      have hsb : (m142_natF (Nat.succ b) : F) = m142_natF b + 1 := rfl
      rw [hm, m142_natF_add (a * b) a, m142_natF_mul a b, hsb, mul_add, mul_one]

private theorem m142_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m142_natF (Nat.succ k)
  | 0 => by
      have h1 : (m142_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m142_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m142_inv_ne_zero {F : Type u} [OrderedField F]
    {c : F} (hc : c ≠ 0) : inv c ≠ 0 := by
  intro h0
  have h1 : (1 : F) = 0 := by
    rw [← mul_inv_cancel hc, h0, mul_zero]
  exact ne_of_gt OrderedField.zero_lt_one h1

private theorem m142_div_ne_zero {F : Type u} [OrderedField F]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  rw [div_eq_mul_inv]
  exact mul_ne_zero ha (m142_inv_ne_zero hb)

private theorem m142_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m142_div_mul_eq {F : Type u} [OrderedField F] (a b c : F) :
    (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc a (inv b) c, mul_comm (inv b) c, ← mul_assoc]

private theorem m142_add_div {F : Type u} [OrderedField F] (a b c : F) :
    (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem m142_sub_div {F : Type u} [OrderedField F] (a b c : F) :
    (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private theorem m142_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := by rw [mul_mul_mul_comm]
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m142_div_same_den {F : Type u} [OrderedField F]
    {b c : F} (a : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / c) / (b / c) = a / b := by
  apply m142_div_eq_of_mul_eq (m142_div_ne_zero hb hc)
  apply eq_of_mul_right_cancel hc
  calc
    ((b / c) * (a / b)) * c
      = ((b / c) * c) * (a / b) := by
          rw [mul_assoc, mul_comm (a / b) c, ← mul_assoc]
    _ = b * (a / b) := by rw [div_mul_cancel b hc]
    _ = a := mul_div_cancel_left a hb
    _ = (a / c) * c := (div_mul_cancel a hc).symm

private theorem m142_div_div_flip {F : Type u} [OrderedField F]
    {b c : F} (a : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    a / (b / c) = (a * c) / b := by
  apply m142_div_eq_of_mul_eq (m142_div_ne_zero hb hc)
  calc
    (b / c) * ((a * c) / b)
      = (b * ((a * c) / b)) / c := by
          rw [div_eq_mul_inv b c, mul_assoc b (inv c) _, mul_comm (inv c) _,
              ← mul_assoc b _ (inv c), ← div_eq_mul_inv]
    _ = (a * c) / c := by rw [mul_div_cancel_left (a * c) hb]
    _ = a := mul_div_cancel_right a hc

private theorem m142_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  dsimp only [sq]
  exact m142_div_mul_div a a hb hb

private theorem m142_sq_mul {F : Type u} [OrderedField F] (a b : F) :
    sq (a * b) = sq a * sq b := by
  dsimp only [sq]
  exact mul_mul_mul_comm a b a b

private theorem m142_sq_neg {F : Type u} [OrderedField F] (a : F) :
    sq (-a) = sq a := by
  dsimp only [sq]
  exact neg_mul_neg a a

private theorem m142_sq_one {F : Type u} [OrderedField F] :
    sq (1 : F) = 1 := by
  dsimp only [sq]
  exact mul_one 1

private theorem m142_div_nonneg {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m142_mul_le_mul_of_nonneg_left {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

private theorem m142_mul_le_mul_of_nonneg_right {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact m142_mul_le_mul_of_nonneg_left hab hc

private theorem m142_lt_of_le_of_lt {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt => exact OrderedField.lt_trans hlt hbc
  | inr heq =>
      rw [heq]
      exact hbc

private theorem m142_lt_of_lt_of_le {F : Type u} [OrderedField F]
    {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp hbc with
  | inl hlt => exact OrderedField.lt_trans hab hlt
  | inr heq =>
      rw [← heq]
      exact hab

private theorem m142_finSum_const {F : Type u} [OrderedField F] :
    ∀ (n : Nat) (c : F), finSum n (fun _ => c) = m142_natF n * c
  | 0, c => by
      show (0 : F) = 0 * c
      exact (zero_mul c).symm
  | Nat.succ n, c => by
      show finSum n (fun _ => c) + c = (m142_natF n + 1) * c
      rw [m142_finSum_const n c, add_mul, one_mul]

private theorem m142_finSum_mul_right {F : Type u} [OrderedField F] :
    ∀ (n : Nat) (f : Fin n → F) (c : F),
      finSum n (fun i => f i * c) = finSum n f * c
  | 0, _, c => by
      show (0 : F) = 0 * c
      exact (zero_mul c).symm
  | Nat.succ n, f, c => by
      show finSum n (fun i => f (castSuccFin i) * c) + f (lastFin n) * c =
           (finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) * c
      rw [m142_finSum_mul_right n, add_mul]

private theorem m142_finSum_div_const {F : Type u} [OrderedField F]
    (n : Nat) (f : Fin n → F) (c : F) :
    finSum n (fun i => f i / c) = finSum n f / c := by
  calc
    finSum n (fun i => f i / c)
      = finSum n (fun i => f i * inv c) :=
          finSum_congr (fun i => div_eq_mul_inv (f i) c)
    _ = finSum n f * inv c := m142_finSum_mul_right n f (inv c)
    _ = finSum n f / c := (div_eq_mul_inv (finSum n f) c).symm

private theorem m142_finSum_vec3 {F : Type u} [OrderedField F] (x0 x1 x2 : F) :
    finSum 3 (m142_vec3 x0 x1 x2) = (x0 + x1) + x2 := by
  show ((0 + m142_vec3 x0 x1 x2 (castSuccFin (castSuccFin (lastFin 0)))) +
        m142_vec3 x0 x1 x2 (castSuccFin (lastFin 1))) +
       m142_vec3 x0 x1 x2 (lastFin 2) = (x0 + x1) + x2
  have h0 : m142_vec3 x0 x1 x2 (castSuccFin (castSuccFin (lastFin 0))) = x0 := rfl
  have h1 : m142_vec3 x0 x1 x2 (castSuccFin (lastFin 1)) = x1 := rfl
  have h2 : m142_vec3 x0 x1 x2 (lastFin 2) = x2 := rfl
  rw [h0, h1, h2, zero_add]

private theorem m142_lagrange_two_squares {F : Type u} [OrderedField F]
    (A B x y : F) :
    (A + B) * (A * sq x + B * sq y) = sq (A * x + B * y) + A * B * sq (x - y) := by
  dsimp only [sq]
  have hL : (A + B) * (A * (x * x) + B * (y * y)) =
      (A * (A * (x * x)) + B * (B * (y * y))) + (A * (B * (y * y)) + B * (A * (x * x))) := by
    rw [add_mul, mul_add, mul_add]
    rw [add_comm (B * (A * (x * x))) (B * (B * (y * y)))]
    rw [add_add_add_comm]
  have h1 : (A * x + B * y) * (A * x + B * y) =
      (A * (A * (x * x)) + B * (B * (y * y))) + ((A * B) * (x * y) + (A * B) * (x * y)) := by
    rw [add_mul, mul_add, mul_add]
    have hAA : (A * x) * (A * x) = A * (A * (x * x)) := by
      rw [mul_mul_mul_comm, mul_assoc]
    have hBB : (B * y) * (B * y) = B * (B * (y * y)) := by
      rw [mul_mul_mul_comm, mul_assoc]
    have hAB : (A * x) * (B * y) = (A * B) * (x * y) := by
      rw [mul_mul_mul_comm]
    have hBA : (B * y) * (A * x) = (A * B) * (x * y) := by
      rw [mul_mul_mul_comm, mul_comm B A, mul_comm y x]
    rw [hAA, hBB, hAB, hBA]
    rw [add_comm ((A * B) * (x * y)) (B * (B * (y * y)))]
    rw [add_add_add_comm]
  have h2 : A * B * ((x - y) * (x - y)) =
      (A * (B * (y * y)) + B * (A * (x * x))) - ((A * B) * (x * y) + (A * B) * (x * y)) := by
    have hxy : (x - y) * (x - y) = (y * y + x * x) - (x * y + x * y) := by
      rw [sub_mul, mul_sub, mul_sub, mul_comm y x]
      rw [sub_eq_add_neg (x * x - x * y) _, sub_eq_add_neg (x * x) (x * y),
          sub_eq_add_neg (x * y) (y * y)]
      rw [neg_add, neg_neg]
      rw [add_assoc (x * x) (-(x * y)) (-(x * y) + y * y)]
      rw [← add_assoc (-(x * y)) (-(x * y)) (y * y)]
      rw [add_comm (-(x * y) + -(x * y)) (y * y)]
      rw [← add_assoc (x * x) (y * y) (-(x * y) + -(x * y))]
      rw [add_comm (x * x) (y * y), ← neg_add, ← sub_eq_add_neg]
    rw [hxy, mul_sub, mul_add, mul_add]
    have hByy : (A * B) * (y * y) = A * (B * (y * y)) := by rw [mul_assoc]
    have hBxx : (A * B) * (x * x) = B * (A * (x * x)) := by
      rw [mul_comm A B, mul_assoc]
    rw [hByy, hBxx]
  rw [hL, h1, h2]
  apply Eq.symm
  calc
    ((A * (A * (x * x)) + B * (B * (y * y))) + ((A * B) * (x * y) + (A * B) * (x * y))) +
        ((A * (B * (y * y)) + B * (A * (x * x))) - ((A * B) * (x * y) + (A * B) * (x * y)))
      = (A * (A * (x * x)) + B * (B * (y * y))) +
        (((A * B) * (x * y) + (A * B) * (x * y)) +
          ((A * (B * (y * y)) + B * (A * (x * x))) - ((A * B) * (x * y) + (A * B) * (x * y)))) := by
          rw [add_assoc]
    _ = (A * (A * (x * x)) + B * (B * (y * y))) +
        (((A * (B * (y * y)) + B * (A * (x * x))) - ((A * B) * (x * y) + (A * B) * (x * y))) +
          ((A * B) * (x * y) + (A * B) * (x * y))) := by
          rw [add_comm ((A * B) * (x * y) + (A * B) * (x * y)) _]
    _ = (A * (A * (x * x)) + B * (B * (y * y))) +
        (A * (B * (y * y)) + B * (A * (x * x))) := by
          rw [sub_add_cancel]

private theorem m142_sq_sub_expand {F : Type u} [OrderedField F] (u v : F) :
    sq (u - v) = (sq u - 2 * (u * v)) + sq v := by
  dsimp only [sq]
  have htwo : (2 : F) * (u * v) = u * v + u * v := by
    show (1 + 1) * (u * v) = u * v + u * v
    rw [add_mul, one_mul]
  rw [htwo, sub_mul, mul_sub, mul_sub, mul_comm v u]
  rw [sub_eq_add_neg (u * u - u * v) (u * v - v * v)]
  rw [sub_eq_add_neg (u * u) (u * v), sub_eq_add_neg (u * v) (v * v)]
  rw [neg_add, neg_neg]
  rw [add_assoc (u * u) (-(u * v)) (-(u * v) + v * v)]
  rw [← add_assoc (-(u * v)) (-(u * v)) (v * v)]
  rw [← add_assoc (u * u) (-(u * v) + -(u * v)) (v * v)]
  rw [← neg_add, ← sub_eq_add_neg]

-- ============================================================================
-- PUBLIC THEOREM 1: EMERGENT TWO-PHASE PERIODIC CHARGE NEUTRALITY & PAIRWISE HEAT
-- ============================================================================

/-- **Theorem 1 (`m142_emergent_two_phase_periodic_charge_neutrality_and_pairwise_heat`)**:
    From raw linear plate laws (`q = C * v`), two-phase periodic steady-state capacitor KCL
    (`dq_phi1 + dq_phi2 = 0`), and pairwise switched-branch voltage equilibrium
    (`G_sw * (va' - vb') = 0`), proves strictly bottom-up:
    1. Opposite-phase charge packet equality `dq_phi2 = -(a_k * q_out)` and exact voltage swing
       `v_phi1 - v_phi2 = (a_k * q_out) / C_k`,
    2. Exact additive decomposition of pairwise two-capacitor charge-sharing Lagrange Joule heat:
       `(Ca * va^2 + Cb * vb^2) - (Ca * va'^2 + Cb * vb'^2) = dq^2 / Ca + dq^2 / Cb`,
    3. Exact full-cycle (`phi_1 + phi_2`) single-capacitor Joule dissipation
       `(dq_phi1^2 / C_k + dq_phi2^2 / C_k) / 2 = (a_k^2 * q_out^2) / C_k ≥ 0`. -/
theorem m142_emergent_two_phase_periodic_charge_neutrality_and_pairwise_heat
    {F : Type u} [OrderedField F]
    {Ck v_phi1 v_phi2 q_phi1 q_phi2 dq_phi1 dq_phi2 ak q_out : F}
    {Ca Cb va vb qa qb qa' qb' va' vb' dq G_sw : F}
    (hCk : (0 : F) < Ck)
    (hq1 : q_phi1 = Ck * v_phi1)
    (hq2 : q_phi2 = Ck * v_phi2)
    (hdq1_def : dq_phi1 = q_phi1 - q_phi2)
    (hdq1_mult : dq_phi1 = ak * q_out)
    (h_periodic : dq_phi1 + dq_phi2 = 0)
    (hCa : (0 : F) < Ca)
    (hCb : (0 : F) < Cb)
    (hqa : qa = Ca * va)
    (hqb : qb = Cb * vb)
    (hqa' : qa' = Ca * va')
    (hqb' : qb' = Cb * vb')
    (hKCLa : qa' = qa - dq)
    (hKCLb : qb' = qb + dq)
    (hWire : G_sw * (va' - vb') = 0)
    (hG : G_sw ≠ 0) :
    dq_phi2 = -(ak * q_out) ∧
    v_phi1 - v_phi2 = (ak * q_out) / Ck ∧
    (Ca * sq va + Cb * sq vb) - (Ca * sq va' + Cb * sq vb') =
      sq dq / Ca + sq dq / Cb ∧
    (sq dq_phi1 / Ck + sq dq_phi2 / Ck) / 2 = (sq ak * sq q_out) / Ck ∧
    (0 : F) ≤ (sq ak * sq q_out) / Ck := by
  have hCkNe : Ck ≠ 0 := ne_of_gt hCk
  have hCaNe : Ca ≠ 0 := ne_of_gt hCa
  have hCbNe : Cb ≠ 0 := ne_of_gt hCb
  have hCabPos : (0 : F) < Ca + Cb := add_pos hCa hCb
  have hCabNe : Ca + Cb ≠ 0 := ne_of_gt hCabPos

  have hdq2 : dq_phi2 = -(ak * q_out) := by
    have hp : ak * q_out + dq_phi2 = 0 := by
      rw [← hdq1_mult]
      exact h_periodic
    exact eq_neg_of_add_eq_zero hp

  have hv_swing : v_phi1 - v_phi2 = (ak * q_out) / Ck := by
    apply (eq_div_iff_mul_eq hCkNe).mpr
    rw [mul_sub, ← hq1, ← hq2, ← hdq1_def, hdq1_mult]

  have hva_eq_vb : va' = vb' := by
    cases OrderedField.lt_trichotomy (va' - vb') 0 with
    | inl hlt =>
        have hne : va' - vb' ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hlt)
        exact False.elim (mul_ne_zero hG hne hWire)
    | inr hrest =>
        cases hrest with
        | inl heq => exact sub_eq_zero_iff.mp heq
        | inr hgt =>
            exact False.elim (mul_ne_zero hG (ne_of_gt hgt) hWire)

  have hSumQ : (Ca + Cb) * va' = Ca * va + Cb * vb := by
    calc
      (Ca + Cb) * va'
        = Ca * va' + Cb * vb' := by rw [add_mul, hva_eq_vb]
      _ = (qa - dq) + (qb + dq) := by rw [← hqa', ← hqb', hKCLa, hKCLb]
      _ = qa + qb := by
          rw [sub_eq_add_neg, add_add_add_comm, neg_add_cancel, add_zero]
      _ = Ca * va + Cb * vb := by rw [hqa, hqb]

  have hva'_val : va' = (Ca * va + Cb * vb) / (Ca + Cb) := by
    apply (eq_div_iff_mul_eq hCabNe).mpr
    exact hSumQ

  have hdq_val : dq = (Ca * Cb * (va - vb)) / (Ca + Cb) := by
    have hdq_a : dq = Ca * (va - va') := by
      have h1 : Ca * va' = Ca * va - dq := by rw [← hqa', hKCLa, hqa]
      have h2 : Ca * va' + dq = Ca * va := by
        rw [h1]
        exact sub_add_cancel (Ca * va) dq
      calc
        dq = (Ca * va' + dq) - Ca * va' := by
            rw [add_comm (Ca * va') dq, add_sub_cancel]
        _ = Ca * va - Ca * va' := by rw [h2]
        _ = Ca * (va - va') := (mul_sub Ca va va').symm
    rw [hdq_a, hva'_val]
    apply (eq_div_iff_mul_eq hCabNe).mpr
    calc
      (Ca + Cb) * (Ca * (va - (Ca * va + Cb * vb) / (Ca + Cb)))
        = Ca * ((Ca + Cb) * va - (Ca + Cb) * ((Ca * va + Cb * vb) / (Ca + Cb))) := by
            rw [← mul_assoc, mul_comm (Ca + Cb) Ca, mul_assoc, mul_sub]
      _ = Ca * ((Ca * va + Cb * va) - (Ca * va + Cb * vb)) := by
            rw [add_mul Ca Cb va, mul_div_cancel_left _ hCabNe]
      _ = Ca * (Cb * va - Cb * vb) := by
            rw [sub_eq_add_neg (Ca * va + Cb * va) _, neg_add, add_add_add_comm,
                add_neg_cancel, zero_add, ← sub_eq_add_neg]
      _ = Ca * Cb * (va - vb) := by
            rw [← mul_sub Cb va vb, ← mul_assoc]

  have hPairHeat :
      (Ca * sq va + Cb * sq vb) - (Ca * sq va' + Cb * sq vb') =
        sq dq / Ca + sq dq / Cb := by
    have hDrop :
        (Ca * sq va + Cb * sq vb) - (Ca * sq va' + Cb * sq vb') =
          (Ca * Cb * sq (va - vb)) / (Ca + Cb) := by
      rw [← hva_eq_vb, ← add_mul Ca Cb (sq va'), hva'_val, m142_sq_div _ hCabNe]
      apply (eq_div_iff_mul_eq hCabNe).mpr
      rw [mul_sub]
      have hCancelSq :
          (Ca + Cb) * ((Ca + Cb) * (sq (Ca * va + Cb * vb) / sq (Ca + Cb))) =
            sq (Ca * va + Cb * vb) := by
        dsimp only [sq]
        rw [← mul_assoc (Ca + Cb) (Ca + Cb) _,
            mul_div_cancel_left _ (mul_ne_zero hCabNe hCabNe)]
      rw [hCancelSq, m142_lagrange_two_squares Ca Cb va vb,
          add_comm (sq (Ca * va + Cb * vb)) _, add_sub_cancel]
    have hSplit :
        sq dq / Ca + sq dq / Cb = (Ca * Cb * sq (va - vb)) / (Ca + Cb) := by
      have hSqCabNe : sq (Ca + Cb) ≠ 0 := mul_ne_zero hCabNe hCabNe
      have hProdNe : Ca * Cb ≠ 0 := mul_ne_zero hCaNe hCbNe
      have hL_mul :
          (Ca * Cb) * (sq dq / Ca + sq dq / Cb) = sq dq * (Ca + Cb) := by
        rw [mul_add]
        have hA : (Ca * Cb) * (sq dq / Ca) = sq dq * Cb := by
          calc
            (Ca * Cb) * (sq dq / Ca)
              = Cb * (Ca * (sq dq / Ca)) := by rw [mul_comm Ca Cb, mul_assoc]
            _ = sq dq * Cb := by rw [mul_div_cancel_left _ hCaNe, mul_comm]
        have hB : (Ca * Cb) * (sq dq / Cb) = sq dq * Ca := by
          calc
            (Ca * Cb) * (sq dq / Cb)
              = Ca * (Cb * (sq dq / Cb)) := by rw [mul_assoc]
            _ = sq dq * Ca := by rw [mul_div_cancel_left _ hCbNe, mul_comm]
        rw [hA, hB, add_comm (sq dq * Cb) (sq dq * Ca), ← mul_add]
      apply eq_of_mul_right_cancel hProdNe
      apply eq_of_mul_right_cancel hSqCabNe
      calc
        ((sq dq / Ca + sq dq / Cb) * (Ca * Cb)) * sq (Ca + Cb)
          = (sq dq * (Ca + Cb)) * sq (Ca + Cb) := by
              rw [mul_comm (sq dq / Ca + sq dq / Cb) (Ca * Cb), hL_mul]
        _ = (sq dq * sq (Ca + Cb)) * (Ca + Cb) := by
              rw [mul_assoc, mul_comm (Ca + Cb) (sq (Ca + Cb)), ← mul_assoc]
        _ = sq (Ca * Cb * (va - vb)) * (Ca + Cb) := by
              rw [hdq_val, m142_sq_div _ hCabNe, div_mul_cancel _ hSqCabNe]
        _ = (((Ca * Cb * sq (va - vb)) * (Ca * Cb)) * (Ca + Cb)) := by
              rw [m142_sq_mul (Ca * Cb) (va - vb)]
              have hSqProd : sq (Ca * Cb) = (Ca * Cb) * (Ca * Cb) := rfl
              rw [hSqProd, mul_assoc (Ca * Cb) (Ca * Cb) (sq (va - vb)),
                  mul_comm (Ca * Cb) (Ca * Cb * sq (va - vb))]
        _ = ((Ca * Cb * sq (va - vb)) * (Ca * Cb)) * ((Ca + Cb) * 1) := by
              rw [mul_one]
        _ = (((Ca * Cb * sq (va - vb)) / (Ca + Cb)) * (Ca * Cb)) * sq (Ca + Cb) := by
              have hSqCabDef : sq (Ca + Cb) = (Ca + Cb) * (Ca + Cb) := rfl
              rw [mul_one, hSqCabDef]
              calc
                ((Ca * Cb * sq (va - vb)) * (Ca * Cb)) * (Ca + Cb)
                  = (((Ca + Cb) * ((Ca * Cb * sq (va - vb)) / (Ca + Cb))) * (Ca * Cb)) *
                    (Ca + Cb) := by
                      rw [mul_div_cancel_left _ hCabNe]
                _ = (((Ca * Cb * sq (va - vb)) / (Ca + Cb)) * (Ca * Cb)) *
                    ((Ca + Cb) * (Ca + Cb)) := by
                      rw [mul_comm (Ca + Cb) ((Ca * Cb * sq (va - vb)) / (Ca + Cb)),
                          mul_assoc ((Ca * Cb * sq (va - vb)) / (Ca + Cb)) (Ca + Cb) (Ca * Cb),
                          mul_comm (Ca + Cb) (Ca * Cb),
                          ← mul_assoc ((Ca * Cb * sq (va - vb)) / (Ca + Cb)) (Ca * Cb) (Ca + Cb),
                          mul_assoc _ (Ca + Cb) (Ca + Cb)]
    rw [hDrop, ← hSplit]

  have hCycle :
      (sq dq_phi1 / Ck + sq dq_phi2 / Ck) / 2 = (sq ak * sq q_out) / Ck := by
    rw [hdq1_mult, hdq2, m142_sq_neg, m142_sq_mul ak q_out]
    apply m142_div_eq_of_mul_eq two_ne_zero
    show (1 + 1) * ((sq ak * sq q_out) / Ck) =
      (sq ak * sq q_out) / Ck + (sq ak * sq q_out) / Ck
    rw [add_mul, one_mul]

  have hNonneg : (0 : F) ≤ (sq ak * sq q_out) / Ck :=
    m142_div_nonneg (mul_nonneg (sq_nonneg ak) (sq_nonneg q_out)) hCk

  exact ⟨hdq2, hv_swing, hPairHeat, hCycle, hNonneg⟩

-- ============================================================================
-- PUBLIC THEOREM 2: EMERGENT DICKSON CHARGE-MULTIPLIER VECTOR (a_k = 1)
-- ============================================================================

private theorem m142_dickson_chain_charge_induction {F : Type u} [OrderedField F] :
    ∀ (N : Nat) (dq_chg dq_dis : Fin (N + 1) → F) (q_out : F),
      (∀ i : Fin (N + 1), dq_chg i + dq_dis i = 0) →
      (∀ k : Fin N, dq_dis (castSuccFin k) + dq_chg (m142_succFin k) = 0) →
      dq_dis (lastFin N) + q_out = 0 →
      ∀ i : Fin (N + 1), dq_chg i = q_out ∧ dq_dis i = -q_out
  | 0, dq_chg, dq_dis, q_out, h_per, _, h_out, i => by
      have hi : i = lastFin 0 := by
        cases lt_or_eq_of_lt_succ i.isLt with
        | inl hlt => exact False.elim (not_lt_zero hlt)
        | inr heq => exact fin_eq_of_val_eq heq
      rw [hi]
      have hdis : dq_dis (lastFin 0) = -q_out := by
        rw [add_comm] at h_out
        exact eq_neg_of_add_eq_zero h_out
      have hchg : dq_chg (lastFin 0) = q_out := by
        have hp := h_per (lastFin 0)
        rw [hdis, ← sub_eq_add_neg] at hp
        exact sub_eq_zero_iff.mp hp
      exact ⟨hchg, hdis⟩
  | Nat.succ n, dq_chg, dq_dis, q_out, h_per, h_link, h_out, i => by
      have hdis_last : dq_dis (lastFin (Nat.succ n)) = -q_out := by
        rw [add_comm] at h_out
        exact eq_neg_of_add_eq_zero h_out
      have hchg_last : dq_chg (lastFin (Nat.succ n)) = q_out := by
        have hp := h_per (lastFin (Nat.succ n))
        rw [hdis_last, ← sub_eq_add_neg] at hp
        exact sub_eq_zero_iff.mp hp
      have h_sub_out : dq_dis (castSuccFin (lastFin n)) + q_out = 0 := by
        have hl := h_link (lastFin n)
        have hsucc_eq : m142_succFin (lastFin n) = lastFin (Nat.succ n) :=
          fin_eq_of_val_eq rfl
        rw [hsucc_eq, hchg_last] at hl
        exact hl
      have h_ih :=
        m142_dickson_chain_charge_induction n
          (fun j => dq_chg (castSuccFin j))
          (fun j => dq_dis (castSuccFin j))
          q_out
          (fun j => h_per (castSuccFin j))
          (fun k => by
            show dq_dis (castSuccFin (castSuccFin k)) +
                 dq_chg (castSuccFin (m142_succFin k)) = 0
            have hk := h_link (castSuccFin k)
            have hs : castSuccFin (m142_succFin k) = m142_succFin (castSuccFin k) :=
              fin_eq_of_val_eq rfl
            rw [hs]
            exact hk)
          h_sub_out
      cases lt_or_eq_of_lt_succ i.isLt with
      | inl hlt =>
          let w : Fin (Nat.succ n) := ⟨i.val, hlt⟩
          have hw : i = castSuccFin w := fin_eq_of_val_eq rfl
          rw [hw]
          exact h_ih w
      | inr heq =>
          have hlast : i = lastFin (Nat.succ n) := fin_eq_of_val_eq heq
          rw [hlast]
          exact ⟨hchg_last, hdis_last⟩

/-- **Theorem 2 (`m142_emergent_dickson_charge_multiplier_vector`)**:
    Strictly from two-phase node KCL and periodic steady-state capacitor neutrality
    (`dq_phi1 + dq_phi2 = 0`) with **zero energy postulates**:
    1. In the explicit `N = 3` (`4x`) two-phase Dickson parallel-pumped multiplier
       (`S_1, S_3` in `phi_1`; `S_2, S_4` in `phi_2`), every flying capacitor shuttles
       unit output charge packet (`dq1_p1 = q_out`, `dq2_p2 = q_out`, `dq3_p1 = q_out`,
       i.e., `a_k^Dickson = 1` for `k = 1, 2, 3`),
    2. In the general `(N + 1)`-flying-stage (`Fin (N + 1)`) parallel-pumped Dickson chain,
       every stage `i : Fin (N + 1)` shuttles `dq_chg i = q_out` and `dq_dis i = -q_out`
       (`a_i^Dickson = 1`). -/
theorem m142_emergent_dickson_charge_multiplier_vector
    {F : Type u} [OrderedField F]
    {dq1_p1 dq1_p2 dq2_p1 dq2_p2 dq3_p1 dq3_p2 q_out : F}
    (h_per1 : dq1_p1 + dq1_p2 = 0)
    (h_per2 : dq2_p1 + dq2_p2 = 0)
    (h_per3 : dq3_p1 + dq3_p2 = 0)
    (h_kcl_s2 : dq1_p2 + dq2_p2 = 0)
    (h_kcl_s3 : dq2_p1 + dq3_p1 = 0)
    (h_kcl_out : dq3_p2 + q_out = 0)
    (N : Nat) (dq_chg dq_dis : Fin (N + 1) → F)
    (h_perN : ∀ i : Fin (N + 1), dq_chg i + dq_dis i = 0)
    (h_linkN : ∀ k : Fin N, dq_dis (castSuccFin k) + dq_chg (m142_succFin k) = 0)
    (h_outN : dq_dis (lastFin N) + q_out = 0) :
    (dq1_p1 = q_out ∧ dq2_p2 = q_out ∧ dq3_p1 = q_out) ∧
    (∀ i : Fin (N + 1), dq_chg i = q_out ∧ dq_dis i = -q_out) := by
  have hdq3_p2 : dq3_p2 = -q_out := by
    rw [add_comm] at h_kcl_out
    exact eq_neg_of_add_eq_zero h_kcl_out
  have hdq3_p1 : dq3_p1 = q_out := by
    rw [hdq3_p2, ← sub_eq_add_neg] at h_per3
    exact sub_eq_zero_iff.mp h_per3
  have hdq2_p1 : dq2_p1 = -q_out := by
    rw [hdq3_p1, add_comm] at h_kcl_s3
    exact eq_neg_of_add_eq_zero h_kcl_s3
  have hdq2_p2 : dq2_p2 = q_out := by
    rw [add_comm, hdq2_p1, ← sub_eq_add_neg] at h_per2
    exact sub_eq_zero_iff.mp h_per2
  have hdq1_p2 : dq1_p2 = -q_out := by
    rw [hdq2_p2, add_comm] at h_kcl_s2
    exact eq_neg_of_add_eq_zero h_kcl_s2
  have hdq1_p1 : dq1_p1 = q_out := by
    rw [hdq1_p2, ← sub_eq_add_neg] at h_per1
    exact sub_eq_zero_iff.mp h_per1
  exact ⟨⟨hdq1_p1, hdq2_p2, hdq3_p1⟩,
         m142_dickson_chain_charge_induction N dq_chg dq_dis q_out h_perN h_linkN h_outN⟩

-- ============================================================================
-- PUBLIC THEOREM 3: EMERGENT DC-TRANSFORMER INPUT CHARGE & DICKSON VOLTAGE LAW
-- ============================================================================

private theorem m142_dickson_voltage_ladder_induction {F : Type u} [OrderedField F] :
    ∀ (N : Nat) (V_in q_out : F) (C : Fin N → F) (v_node : Nat → F),
      v_node 0 = V_in →
      (∀ k : Fin N, v_node (k.val + 1) = V_in + (v_node k.val - q_out / C k)) →
      v_node N = (m142_natF N + 1) * V_in - q_out * finSum N (fun k => 1 / C k)
  | 0, V_in, q_out, _, v_node, hv0, _ => by
      show v_node 0 = (0 + 1) * V_in - q_out * 0
      rw [hv0, zero_add, one_mul, mul_zero, sub_zero]
  | Nat.succ n, V_in, q_out, C, v_node, hv0, hstep => by
      have h_ih :=
        m142_dickson_voltage_ladder_induction n V_in q_out
          (fun k => C (castSuccFin k)) v_node hv0
          (fun k => hstep (castSuccFin k))
      have h_last := hstep (lastFin n)
      have h_val : (lastFin n).val = n := rfl
      rw [h_val, h_ih] at h_last
      show v_node (n + 1) =
        ((m142_natF n + 1) + 1) * V_in -
          q_out * (finSum n (fun k => 1 / C (castSuccFin k)) + 1 / C (lastFin n))
      rw [h_last, add_mul (m142_natF n + 1) 1 V_in, one_mul, mul_add]
      have h_qdiv : q_out * (1 / C (lastFin n)) = q_out / C (lastFin n) := by
        rw [m142_mul_div_assoc, mul_one]
      rw [h_qdiv]
      calc
        V_in + (((m142_natF n + 1) * V_in -
            q_out * finSum n (fun k => 1 / C (castSuccFin k))) - q_out / C (lastFin n))
          = (V_in + (m142_natF n + 1) * V_in) -
            (q_out * finSum n (fun k => 1 / C (castSuccFin k)) + q_out / C (lastFin n)) := by
              rw [sub_eq_add_neg ((m142_natF n + 1) * V_in) _,
                  sub_eq_add_neg _ (q_out / C (lastFin n)),
                  add_assoc ((m142_natF n + 1) * V_in) _ _,
                  ← add_assoc V_in ((m142_natF n + 1) * V_in) _,
                  ← neg_add, ← sub_eq_add_neg]
        _ = ((m142_natF n + 1) * V_in + V_in) -
            (q_out * finSum n (fun k => 1 / C (castSuccFin k)) + q_out / C (lastFin n)) := by
              rw [add_comm V_in ((m142_natF n + 1) * V_in)]

/-- **Theorem 3 (`m142_emergent_dc_transformer_input_charge_law`)**:
    Strictly from two-phase KCL at the `V_in` supply rail (input switch top-plate charge
    `q_in_sw = q_out` plus bottom-plate clock-driver charges `q_bot k = -dq_dis k` with
    `dq_dis k = -q_out` across all `N` parallel-pumped flying stages) and switched-capacitor
    voltage equilibria (`v_node 0 = V_in`, `v_node (k+1) = V_in + (v_node k - q_out / C_k)`),
    with **zero energy conservation assumptions**:
    1. Total input charge per cycle is `q_in = (N + 1) * q_out` (so `I_in = (N + 1) * I_out`),
    2. Loaded output voltage is `V_out = (N + 1) * V_in - q_out * sum_{k=0}^{N-1} (1 / C_k)`,
    3. Unloaded (`q_out = 0`) output voltage is `V_out_unloaded = (N + 1) * V_in`. -/
theorem m142_emergent_dc_transformer_input_charge_law
    {F : Type u} [OrderedField F]
    (N : Nat) {V_in V_out V_out_unloaded q_in q_in_sw q_out f_sw I_in I_out : F}
    (C : Fin N → F) (q_bot dq_dis : Fin N → F) (v_node v_unloaded : Nat → F)
    (hq_sw : q_in_sw = q_out)
    (hdq_dis : ∀ k : Fin N, dq_dis k = -q_out)
    (hq_bot : ∀ k : Fin N, q_bot k = -(dq_dis k))
    (hq_in_kcl : q_in = q_in_sw + finSum N q_bot)
    (hI_in : I_in = f_sw * q_in)
    (hI_out : I_out = f_sw * q_out)
    (hv0 : v_node 0 = V_in)
    (hv_step : ∀ k : Fin N, v_node (k.val + 1) = V_in + (v_node k.val - q_out / C k))
    (hV_out : V_out = v_node N)
    (hvu0 : v_unloaded 0 = V_in)
    (hvu_step : ∀ k : Fin N, v_unloaded (k.val + 1) = V_in + (v_unloaded k.val - 0 / C k))
    (hV_unloaded : V_out_unloaded = v_unloaded N) :
    q_in = (m142_natF N + 1) * q_out ∧
    I_in = (m142_natF N + 1) * I_out ∧
    V_out = (m142_natF N + 1) * V_in - q_out * finSum N (fun k => 1 / C k) ∧
    V_out_unloaded = (m142_natF N + 1) * V_in := by
  have hbot_const : finSum N q_bot = m142_natF N * q_out := by
    calc
      finSum N q_bot
        = finSum N (fun _ => q_out) := by
            apply finSum_congr
            intro k
            rw [hq_bot k, hdq_dis k, neg_neg]
      _ = m142_natF N * q_out := m142_finSum_const N q_out
  have hqin : q_in = (m142_natF N + 1) * q_out := by
    rw [hq_in_kcl, hq_sw, hbot_const, add_comm q_out (m142_natF N * q_out),
        add_mul, one_mul]
  have hIin : I_in = (m142_natF N + 1) * I_out := by
    rw [hI_in, hqin, hI_out, ← mul_assoc, mul_comm f_sw (m142_natF N + 1), mul_assoc]
  have hV : V_out = (m142_natF N + 1) * V_in - q_out * finSum N (fun k => 1 / C k) := by
    rw [hV_out]
    exact m142_dickson_voltage_ladder_induction N V_in q_out C v_node hv0 hv_step
  have hVu : V_out_unloaded = (m142_natF N + 1) * V_in := by
    rw [hV_unloaded]
    have h0 := m142_dickson_voltage_ladder_induction N V_in 0 C v_unloaded hvu0 hvu_step
    rw [zero_mul, sub_zero] at h0
    exact h0
  exact ⟨hqin, hIin, hV, hVu⟩

-- ============================================================================
-- PUBLIC THEOREM 4: EMERGENT COCKCROFT-WALTON CASCADED CHARGE ACCUMULATION
-- ============================================================================

private theorem m142_cw_series_charge_induction {F : Type u} [OrderedField F] :
    ∀ (N : Nat) (q_stage : Nat → F) (q_out : F),
      q_stage 0 = 0 →
      (∀ k : Nat, k < N → q_stage (k + 1) - q_stage k = q_out) →
      ∀ j : Nat, j ≤ N → q_stage j = m142_natF j * q_out
  | 0, q_stage, q_out, h0, _, j, hj => by
      have hj0 : j = 0 := by
        cases j with
        | zero => rfl
        | succ m => exact False.elim (not_succ_le_zero hj)
      rw [hj0, h0]
      show (0 : F) = 0 * q_out
      exact (zero_mul q_out).symm
  | Nat.succ n, q_stage, q_out, h0, hrec, j, hj => by
      cases lt_or_eq_of_lt_succ (Nat.lt_succ_of_le hj) with
      | inl hlt =>
          have hle : j ≤ n := pred_le_pred hlt
          exact m142_cw_series_charge_induction n q_stage q_out h0
            (fun k hk => hrec k (Nat.lt_succ_of_lt hk)) j hle
      | inr heq =>
          rw [heq]
          have hprev := m142_cw_series_charge_induction n q_stage q_out h0
            (fun k hk => hrec k (Nat.lt_succ_of_lt hk)) n Nat.le.refl
          have hstep := hrec n (Nat.lt_succ_self n)
          calc
            q_stage (n + 1)
              = (q_stage (n + 1) - q_stage n) + q_stage n := (sub_add_cancel _ _).symm
            _ = q_out + m142_natF n * q_out := by rw [hstep, hprev]
            _ = (m142_natF n + 1) * q_out := by
                rw [add_comm q_out _, add_mul, one_mul]

/-- **Theorem 4 (`m142_emergent_cockcroft_walton_cascaded_charge_accumulation`)**:
    Strictly from two-phase node KCL on a series-coupled Cockcroft-Walton (`CW`) AC/pulsed ladder
    (where internal coupling node `A_k` joins top plate `+q_{c,k}` and downstream bottom plate
    `-q_{c,k+1}`, forcing `dq_c(k, phi_2) - dq_c(k+1, phi_2) + q_tap = 0`), with **zero energy
    postulates**:
    1. On the `N = 3` series coupling column (`q_tap = q_out` per stage), bottom stages must
       shuttle cumulative downstream charge packets:
       `dq_c3_p1 = 1 * q_out`, `dq_c2_p1 = 2 * q_out`, `dq_c1_p1 = 3 * q_out`
       (`(a_1, a_2, a_3) = (3, 2, 1)` vs Dickson `(1, 1, 1)`),
    2. On the 6-capacitor full half-wave CW cascade (interleaved coupling & series-DC column
       capacitors `q_lad 1 .. q_lad 6` with single-phase tap KCL `q_lad (m+1) - q_lad m = q_out`),
       the 6 capacitors carry exact staircase weights `(2k-1, 2k)` = `(1, 2, 3, 4, 5, 6) * q_out`
       from top to bottom,
    3. For general `N`-stage series coupling (indexed top-down `j = 1 .. N`), stage `j` from
       the top shuttles `m142_natF j * q_out`. -/
theorem m142_emergent_cockcroft_walton_cascaded_charge_accumulation
    {F : Type u} [OrderedField F]
    {dq_c1_p1 dq_c1_p2 dq_c2_p1 dq_c2_p2 dq_c3_p1 dq_c3_p2 q_out : F}
    (h_per1 : dq_c1_p1 + dq_c1_p2 = 0)
    (h_per2 : dq_c2_p1 + dq_c2_p2 = 0)
    (h_per3 : dq_c3_p1 + dq_c3_p2 = 0)
    (h_kcl_a3 : dq_c3_p2 + q_out = 0)
    (h_kcl_a2 : (dq_c2_p2 - dq_c3_p2) + q_out = 0)
    (h_kcl_a1 : (dq_c1_p2 - dq_c2_p2) + q_out = 0)
    (q_lad6 : Nat → F)
    (h_lad0 : q_lad6 0 = 0)
    (h_lad_kcl : ∀ m : Nat, m < 6 → q_lad6 (m + 1) - q_lad6 m = q_out)
    (N : Nat) (q_topdown : Nat → F)
    (h_td0 : q_topdown 0 = 0)
    (h_td_kcl : ∀ k : Nat, k < N → q_topdown (k + 1) - q_topdown k = q_out) :
    (dq_c3_p1 = m142_natF 1 * q_out ∧
     dq_c2_p1 = m142_natF 2 * q_out ∧
     dq_c1_p1 = m142_natF 3 * q_out) ∧
    (q_lad6 1 = m142_natF 1 * q_out ∧
     q_lad6 2 = m142_natF 2 * q_out ∧
     q_lad6 3 = m142_natF 3 * q_out ∧
     q_lad6 4 = m142_natF 4 * q_out ∧
     q_lad6 5 = m142_natF 5 * q_out ∧
     q_lad6 6 = m142_natF 6 * q_out) ∧
    (∀ j : Nat, j ≤ N → q_topdown j = m142_natF j * q_out) := by
  have hn1 : (m142_natF 1 : F) = 1 := zero_add 1
  have hdq3_p2 : dq_c3_p2 = -q_out := by
    rw [add_comm] at h_kcl_a3
    exact eq_neg_of_add_eq_zero h_kcl_a3
  have hdq3_p1 : dq_c3_p1 = m142_natF 1 * q_out := by
    rw [hdq3_p2, ← sub_eq_add_neg] at h_per3
    rw [sub_eq_zero_iff.mp h_per3, hn1, one_mul]
  have hdq2_p2 : dq_c2_p2 = -(m142_natF 2 * q_out) := by
    have h2 : dq_c2_p2 + m142_natF 2 * q_out = 0 := by
      have hm2 : (m142_natF 2 : F) * q_out = q_out + q_out := by
        show ((0 + 1) + 1) * q_out = q_out + q_out
        rw [zero_add, add_mul, one_mul]
      rw [hm2, ← add_assoc]
      rw [hdq3_p2, sub_eq_add_neg dq_c2_p2 (-q_out), neg_neg] at h_kcl_a2
      exact h_kcl_a2
    rw [add_comm] at h2
    exact eq_neg_of_add_eq_zero h2
  have hdq2_p1 : dq_c2_p1 = m142_natF 2 * q_out := by
    rw [hdq2_p2, ← sub_eq_add_neg] at h_per2
    exact sub_eq_zero_iff.mp h_per2
  have hdq1_p2 : dq_c1_p2 = -(m142_natF 3 * q_out) := by
    have h3 : dq_c1_p2 + m142_natF 3 * q_out = 0 := by
      have hm3 : (m142_natF 3 : F) * q_out = m142_natF 2 * q_out + q_out := by
        show (m142_natF 2 + 1) * q_out = m142_natF 2 * q_out + q_out
        rw [add_mul, one_mul]
      rw [hm3, ← add_assoc]
      rw [hdq2_p2, sub_eq_add_neg dq_c1_p2 (-(m142_natF 2 * q_out)), neg_neg] at h_kcl_a1
      exact h_kcl_a1
    rw [add_comm] at h3
    exact eq_neg_of_add_eq_zero h3
  have hdq1_p1 : dq_c1_p1 = m142_natF 3 * q_out := by
    rw [hdq1_p2, ← sub_eq_add_neg] at h_per1
    exact sub_eq_zero_iff.mp h_per1

  have h6 := m142_cw_series_charge_induction 6 q_lad6 q_out h_lad0 h_lad_kcl
  have hle1 : (1 : Nat) ≤ 6 :=
    Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl))))
  have hle2 : (2 : Nat) ≤ 6 :=
    Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl)))
  have hle3 : (3 : Nat) ≤ 6 :=
    Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl))
  have hle4 : (4 : Nat) ≤ 6 :=
    Nat.le.step (Nat.le.step Nat.le.refl)
  have hle5 : (5 : Nat) ≤ 6 :=
    Nat.le.step Nat.le.refl
  have hle6 : (6 : Nat) ≤ 6 := Nat.le.refl

  exact ⟨⟨hdq3_p1, hdq2_p1, hdq1_p1⟩,
         ⟨h6 1 hle1, h6 2 hle2, h6 3 hle3, h6 4 hle4, h6 5 hle5, h6 6 hle6⟩,
         m142_cw_series_charge_induction N q_topdown q_out h_td0 h_td_kcl⟩

-- ============================================================================
-- PUBLIC THEOREM 5: EMERGENT 3-STAGE COCKCROFT-WALTON LOADED VOLTAGE DROOP LAW
-- ============================================================================

/-- **Theorem 5 (`m142_emergent_cw_loaded_voltage_droop_law`)**:
    Strictly from raw two-phase switch voltage equilibria on the 3-stage symmetrical /
    series-coupled Cockcroft-Walton (`CW`) ladder (`va1 = V_in`, `va1 + va2 = V_in + vb1`,
    `va1 + va2 + va3 = V_in + vb1 + vb2`, `V_out = V_in + vb1 + vb2 + vb3`) and capacitor
    voltage swings (`va_k - vb_k = ((4 - k) * q_out) / C_stage_k`) plus input-rail KCL
    (`q_in = q_sw1 + q_clk_bot1` with `q_sw1 = q_out`, `q_clk_bot1 = 3 * q_out`), proves
    with **zero energy conservation postulates**:
    1. `q_in = 4 * q_out` (same `4:1` DC charge-transformer ratio as 3-stage Dickson!),
    2. `V_out = 4 * V_in - q_out * (3^2 / C1 + 2^2 / C2 + 1^2 / C3)` (quadratic `9, 4, 1`
       impedance amplification from double cascade of cumulative charge and series voltage!). -/
theorem m142_emergent_cw_loaded_voltage_droop_law
    {F : Type u} [OrderedField F]
    {V_in V_out q_out q_in q_sw1 q_clk1 C1 C2 C3 va1 va2 va3 vb1 vb2 vb3 : F}
    (hq_sw1 : q_sw1 = q_out)
    (hq_clk1 : q_clk1 = m142_natF 3 * q_out)
    (hq_in : q_in = q_sw1 + q_clk1)
    (heq1 : va1 = V_in)
    (heq2 : va1 + va2 = V_in + vb1)
    (heq3 : (va1 + va2) + va3 = (V_in + vb1) + vb2)
    (heq4 : V_out = ((V_in + vb1) + vb2) + vb3)
    (hsw1 : va1 - vb1 = (m142_natF 3 * q_out) / C1)
    (hsw2 : va2 - vb2 = (m142_natF 2 * q_out) / C2)
    (hsw3 : va3 - vb3 = (m142_natF 1 * q_out) / C3) :
    q_in = m142_natF 4 * q_out ∧
    V_out = m142_natF 4 * V_in -
      q_out * ((sq (m142_natF 3) / C1 + sq (m142_natF 2) / C2) + sq (m142_natF 1) / C3) := by
  have hqin4 : q_in = m142_natF 4 * q_out := by
    rw [hq_in, hq_sw1, hq_clk1]
    have h4 : (m142_natF 4 : F) = m142_natF 3 + 1 := rfl
    rw [h4, add_mul, one_mul, add_comm]

  let d1 : F := (m142_natF 3 * q_out) / C1
  let d2 : F := (m142_natF 2 * q_out) / C2
  let d3 : F := (m142_natF 1 * q_out) / C3

  have hvb1 : vb1 = V_in - d1 := by
    calc
      vb1 = va1 - (va1 - vb1) := by
          rw [sub_eq_add_neg va1 (va1 - vb1), neg_sub, add_comm va1 (vb1 - va1), sub_add_cancel]
      _ = V_in - d1 := by rw [hsw1, heq1]

  have hva2 : va2 = V_in - d1 := by
    have h2 : V_in + va2 = V_in + vb1 := by
      calc
        V_in + va2 = va1 + va2 := by rw [heq1]
        _ = V_in + vb1 := heq2
    rw [add_left_cancel h2, hvb1]

  have hvb2 : vb2 = (V_in - d1) - d2 := by
    calc
      vb2 = va2 - (va2 - vb2) := by
          rw [sub_eq_add_neg va2 (va2 - vb2), neg_sub, add_comm va2 (vb2 - va2), sub_add_cancel]
      _ = (V_in - d1) - d2 := by rw [hsw2, hva2]

  have hva3 : va3 = (V_in - d1) - d2 := by
    have h3 : (V_in + vb1) + va3 = (V_in + vb1) + vb2 := by
      calc
        (V_in + vb1) + va3 = (va1 + va2) + va3 := by rw [heq2]
        _ = (V_in + vb1) + vb2 := heq3
    rw [add_left_cancel h3, hvb2]

  have hvb3 : vb3 = ((V_in - d1) - d2) - d3 := by
    calc
      vb3 = va3 - (va3 - vb3) := by
          rw [sub_eq_add_neg va3 (va3 - vb3), neg_sub, add_comm va3 (vb3 - va3), sub_add_cancel]
      _ = ((V_in - d1) - d2) - d3 := by rw [hsw3, hva3]

  have hVsum :
      V_out = m142_natF 4 * V_in - ((m142_natF 3 * d1 + m142_natF 2 * d2) + m142_natF 1 * d3) := by
    rw [heq4, hvb1, hvb2, hvb3]
    have h4V : (m142_natF 4 : F) * V_in = ((V_in + V_in) + V_in) + V_in := by
      show ((((0 + 1) + 1) + 1) + 1) * V_in = ((V_in + V_in) + V_in) + V_in
      rw [zero_add, add_mul, add_mul, add_mul, one_mul]
    have h3d : (m142_natF 3 : F) * d1 = (d1 + d1) + d1 := by
      show (((0 + 1) + 1) + 1) * d1 = (d1 + d1) + d1
      rw [zero_add, add_mul, add_mul, one_mul]
    have h2d : (m142_natF 2 : F) * d2 = d2 + d2 := by
      show ((0 + 1) + 1) * d2 = d2 + d2
      rw [zero_add, add_mul, one_mul]
    have h1d : (m142_natF 1 : F) * d3 = d3 := by
      show (0 + 1) * d3 = d3
      rw [zero_add, one_mul]
    rw [h4V, h3d, h2d, h1d]
    have hStepA : V_in + (V_in - d1) = (V_in + V_in) - d1 := by
      rw [sub_eq_add_neg, ← add_assoc, ← sub_eq_add_neg]
    have hStepB : ((V_in + V_in) - d1) + ((V_in - d1) - d2) =
        ((V_in + V_in) + V_in) - ((d1 + d1) + d2) := by
      rw [m142_sub_sub_eq_sub_add V_in d1 d2, sub_add_sub_comm, ← add_assoc d1 d1 d2]
    have hStepC : (((V_in + V_in) + V_in) - ((d1 + d1) + d2)) + (((V_in - d1) - d2) - d3) =
        (((V_in + V_in) + V_in) + V_in) - (((d1 + d1) + d1) + (d2 + d2) + d3) := by
      rw [m142_sub_sub_eq_sub_add (V_in - d1) d2 d3,
          m142_sub_sub_eq_sub_add V_in d1 (d2 + d3),
          ← add_assoc d1 d2 d3, sub_add_sub_comm]
      have hRearr : ((d1 + d1) + d2) + ((d1 + d2) + d3) =
          (((d1 + d1) + d1) + (d2 + d2)) + d3 := by
        rw [← add_assoc ((d1 + d1) + d2) (d1 + d2) d3]
        rw [add_add_add_comm (d1 + d1) d2 d1 d2]
      rw [hRearr]
    rw [hStepA, hStepB]
    exact hStepC

  have hTerms :
      (m142_natF 3 * d1 + m142_natF 2 * d2) + m142_natF 1 * d3 =
        q_out * ((sq (m142_natF 3) / C1 + sq (m142_natF 2) / C2) + sq (m142_natF 1) / C3) := by
    dsimp only [d1, d2, d3, sq]
    have ht1 : m142_natF 3 * ((m142_natF 3 * q_out) / C1) =
        q_out * ((m142_natF 3 * m142_natF 3) / C1) := by
      rw [m142_mul_div_assoc, m142_mul_div_assoc, ← mul_assoc (m142_natF 3) (m142_natF 3) q_out,
          mul_comm (m142_natF 3 * m142_natF 3) q_out]
    have ht2 : m142_natF 2 * ((m142_natF 2 * q_out) / C2) =
        q_out * ((m142_natF 2 * m142_natF 2) / C2) := by
      rw [m142_mul_div_assoc, m142_mul_div_assoc, ← mul_assoc (m142_natF 2) (m142_natF 2) q_out,
          mul_comm (m142_natF 2 * m142_natF 2) q_out]
    have ht3 : m142_natF 1 * ((m142_natF 1 * q_out) / C3) =
        q_out * ((m142_natF 1 * m142_natF 1) / C3) := by
      rw [m142_mul_div_assoc, m142_mul_div_assoc, ← mul_assoc (m142_natF 1) (m142_natF 1) q_out,
          mul_comm (m142_natF 1 * m142_natF 1) q_out]
    rw [ht1, ht2, ht3, ← mul_add, ← mul_add]

  rw [hTerms] at hVsum
  exact ⟨hqin4, hVsum⟩

-- ============================================================================
-- PUBLIC THEOREM 6: EMERGENT SSL OUTPUT IMPEDANCE & FIRST-LAW POWER BALANCE
-- ============================================================================

/-- **Theorem 6 (`m142_emergent_ssl_output_impedance_from_joule_heat`)**:
    For any `n`-capacitor `(N + 1)x` two-phase switched-capacitor multiplier with charge-multiplier
    weights `a : Fin n → F`, capacitances `C : Fin n → F` (`C k > 0`), clock frequency `f_sw > 0`,
    `I_out = f_sw * q_out`, emergent input-charge KCL `I_in = (N + 1) * I_out`, and emergent
    switch-equilibrium voltage law `(N + 1) * V_in - V_out = q_out * sum_k (a_k^2 / C_k)`:
    1. Slow-Switching-Limit voltage drop satisfies `(N + 1) * V_in - V_out = R_SSL * I_out`,
       where `R_SSL = (1 / f_sw) * sum_k (a_k^2 / C_k) ≥ 0`,
    2. Cycle pairwise capacitor Joule heat rate `f_sw * H_cycle` equals `I_out^2 * R_SSL`,
    3. **Emergent First-Law Cycle Power Balance** (`zero` top-down energy postulates!):
       `V_in * I_in - V_out * I_out = I_out^2 * R_SSL = f_sw * H_cycle ≥ 0`,
    4. Exact conversion efficiency `eta = (V_out * I_out) / (V_in * I_in) = V_out / ((N + 1) * V_in)`. -/
theorem m142_emergent_ssl_output_impedance_from_joule_heat
    {F : Type u} [OrderedField F] {n : Nat}
    (N : Nat) {f_sw V_in V_out q_out I_in I_out : F}
    (a C : Fin n → F)
    (hf : (0 : F) < f_sw)
    (hC : ∀ k : Fin n, (0 : F) < C k)
    (hI_out : I_out = f_sw * q_out)
    (hI_in : I_in = (m142_natF N + 1) * I_out)
    (hV_law : (m142_natF N + 1) * V_in - V_out = q_out * finSum n (fun k => sq (a k) / C k))
    (hV_in_ne : V_in ≠ 0)
    (hI_out_ne : I_out ≠ 0) :
    (m142_natF N + 1) * V_in - V_out = m142_rSSL f_sw a C * I_out ∧
    f_sw * m142_cycleJouleHeat q_out a C = sq I_out * m142_rSSL f_sw a C ∧
    V_in * I_in - V_out * I_out = sq I_out * m142_rSSL f_sw a C ∧
    (0 : F) ≤ sq I_out * m142_rSSL f_sw a C ∧
    (V_out * I_out) / (V_in * I_in) = V_out / ((m142_natF N + 1) * V_in) := by
  have hfNe : f_sw ≠ 0 := ne_of_gt hf
  have hNp1Pos : (0 : F) < m142_natF N + 1 := m142_natF_succ_pos N
  have hNp1Ne : (m142_natF N + 1 : F) ≠ 0 := ne_of_gt hNp1Pos
  let S : F := finSum n (fun k => sq (a k) / C k)

  have hDroop : (m142_natF N + 1) * V_in - V_out = m142_rSSL f_sw a C * I_out := by
    dsimp only [m142_rSSL]
    rw [hV_law, hI_out]
    change q_out * S = ((1 / f_sw) * S) * (f_sw * q_out)
    apply Eq.symm
    calc
      ((1 / f_sw) * S) * (f_sw * q_out)
        = ((1 / f_sw) * f_sw) * (S * q_out) := mul_mul_mul_comm (1 / f_sw) S f_sw q_out
      _ = q_out * S := by rw [div_mul_cancel 1 hfNe, one_mul, mul_comm S q_out]

  have hHeatRate : f_sw * m142_cycleJouleHeat q_out a C = sq I_out * m142_rSSL f_sw a C := by
    dsimp only [m142_cycleJouleHeat, m142_rSSL]
    have hPullQ :
        finSum n (fun k => (sq (a k) * sq q_out) / C k) = S * sq q_out := by
      dsimp only [S]
      calc
        finSum n (fun k => (sq (a k) * sq q_out) / C k)
          = finSum n (fun k => (sq (a k) / C k) * sq q_out) :=
              finSum_congr (fun k => (m142_div_mul_eq (sq (a k)) (C k) (sq q_out)).symm)
        _ = finSum n (fun k => sq (a k) / C k) * sq q_out :=
              m142_finSum_mul_right n (fun k => sq (a k) / C k) (sq q_out)
    rw [hPullQ, hI_out, m142_sq_mul f_sw q_out]
    change f_sw * (S * sq q_out) = (sq f_sw * sq q_out) * ((1 / f_sw) * S)
    have hSqF : sq f_sw = f_sw * f_sw := rfl
    rw [hSqF]
    apply Eq.symm
    calc
      ((f_sw * f_sw) * sq q_out) * ((1 / f_sw) * S)
        = ((f_sw * f_sw) * (1 / f_sw)) * (sq q_out * S) :=
            mul_mul_mul_comm (f_sw * f_sw) (sq q_out) (1 / f_sw) S
      _ = (f_sw * (f_sw * (1 / f_sw))) * (S * sq q_out) := by
            rw [mul_assoc f_sw f_sw (1 / f_sw), mul_comm (sq q_out) S]
      _ = f_sw * (S * sq q_out) := by
            rw [mul_div_cancel_left 1 hfNe, mul_one]

  have hPowerBalance : V_in * I_in - V_out * I_out = sq I_out * m142_rSSL f_sw a C := by
    rw [hI_in, ← mul_assoc V_in (m142_natF N + 1) I_out,
        mul_comm V_in (m142_natF N + 1), ← sub_mul, hDroop]
    dsimp only [sq]
    rw [mul_assoc (m142_rSSL f_sw a C) I_out I_out,
        mul_comm (m142_rSSL f_sw a C) (I_out * I_out)]

  have hRsslNonneg : (0 : F) ≤ m142_rSSL f_sw a C := by
    dsimp only [m142_rSSL]
    apply mul_nonneg (le_of_lt (div_pos OrderedField.zero_lt_one hf))
    apply finSum_nonneg n
    intro k
    exact m142_div_nonneg (sq_nonneg (a k)) (hC k)

  have hDissNonneg : (0 : F) ≤ sq I_out * m142_rSSL f_sw a C :=
    mul_nonneg (sq_nonneg I_out) hRsslNonneg

  have hEta :
      (V_out * I_out) / (V_in * I_in) = V_out / ((m142_natF N + 1) * V_in) := by
    rw [hI_in, ← mul_assoc V_in (m142_natF N + 1) I_out,
        mul_comm V_in (m142_natF N + 1)]
    apply m142_div_eq_of_mul_eq (mul_ne_zero (mul_ne_zero hNp1Ne hV_in_ne) hI_out_ne)
    calc
      (((m142_natF N + 1) * V_in) * I_out) * (V_out / ((m142_natF N + 1) * V_in))
        = (((m142_natF N + 1) * V_in) * (V_out / ((m142_natF N + 1) * V_in))) * I_out := by
            rw [mul_assoc, mul_comm I_out _, ← mul_assoc]
      _ = V_out * I_out := by
            rw [mul_div_cancel_left V_out (mul_ne_zero hNp1Ne hV_in_ne)]

  exact ⟨hDroop, hHeatRate, hPowerBalance, hDissNonneg, hEta⟩

-- ============================================================================
-- PUBLIC THEOREM 7: CONSTRUCTIVE FAULHABER SUM OF SQUARES & LINEAR SUM
-- ============================================================================

private theorem m142_nat_two_sumId :
    ∀ (N : Nat), 2 * m142_sumIdNat N = N * (N + 1)
  | 0 => rfl
  | Nat.succ n => by
      show 2 * (m142_sumIdNat n + (n + 1)) = (n + 1) * (n + 2)
      rw [m142_nat_mul_add, m142_nat_two_sumId n, m142_nat_mul_comm n (n + 1),
          m142_nat_mul_comm 2 (n + 1), ← m142_nat_mul_add (n + 1) n 2]

private theorem m142_nat_six_sumSq :
    ∀ (N : Nat), 6 * m142_sumSqNat N = (N * (N + 1)) * (2 * N + 1)
  | 0 => rfl
  | Nat.succ n => by
      show 6 * (m142_sumSqNat n + (n + 1) * (n + 1)) =
           ((n + 1) * (n + 2)) * (2 * (n + 1) + 1)
      rw [m142_nat_mul_add, m142_nat_six_sumSq n]
      have hL :
          (n * (n + 1)) * (2 * n + 1) + 6 * ((n + 1) * (n + 1)) =
            (n + 1) * (n * (2 * n + 1) + 6 * (n + 1)) := by
        rw [m142_nat_mul_comm n (n + 1), m142_nat_mul_assoc (n + 1) n (2 * n + 1)]
        rw [← m142_nat_mul_assoc 6 (n + 1) (n + 1),
            m142_nat_mul_comm (6 * (n + 1)) (n + 1)]
        rw [← m142_nat_mul_add (n + 1) (n * (2 * n + 1)) (6 * (n + 1))]
      have hR :
          ((n + 1) * (n + 2)) * (2 * (n + 1) + 1) =
            (n + 1) * ((n + 2) * (2 * n + 3)) := by
        have h2n3 : 2 * (n + 1) + 1 = 2 * n + 3 := by
          rw [m142_nat_mul_add 2 n 1, m142_nat_add_assoc (2 * n) 2 1]
        rw [h2n3, m142_nat_mul_assoc]
      have hQuad : n * (2 * n + 1) + 6 * (n + 1) = (n + 2) * (2 * n + 3) := by
        have hQ1 : n * (2 * n + 1) + 6 * (n + 1) = (n * (2 * n) + 7 * n) + 6 := by
          rw [m142_nat_mul_add n (2 * n) 1, m142_nat_mul_one,
              m142_nat_mul_add 6 n 1, m142_nat_mul_one]
          rw [← m142_nat_add_assoc (n * (2 * n) + n) (6 * n) 6]
          rw [m142_nat_add_assoc (n * (2 * n)) n (6 * n)]
          have h1p6 : n + 6 * n = 7 * n := by
            calc
              n + 6 * n = 1 * n + 6 * n := by rw [m142_nat_one_mul]
              _ = 7 * n := (m142_nat_add_mul 1 6 n).symm
          rw [h1p6]
        have hQ2 : (n + 2) * (2 * n + 3) = (n * (2 * n) + 7 * n) + 6 := by
          rw [m142_nat_add_mul n 2 (2 * n + 3),
              m142_nat_mul_add n (2 * n) 3, m142_nat_mul_add 2 (2 * n) 3]
          have h22 : 2 * (2 * n) = 4 * n := by
            rw [← m142_nat_mul_assoc 2 2 n]
          have hn3 : n * 3 = 3 * n := m142_nat_mul_comm n 3
          have h23 : 2 * 3 = 6 := rfl
          rw [h22, hn3, h23]
          rw [← m142_nat_add_assoc (n * (2 * n) + 3 * n) (4 * n) 6]
          rw [m142_nat_add_assoc (n * (2 * n)) (3 * n) (4 * n)]
          rw [← m142_nat_add_mul 3 4 n]
        rw [hQ1, hQ2]
      rw [hL, hR, hQuad]

private theorem m142_finSum_cw_id {F : Type u} [OrderedField F] :
    ∀ (N : Nat), finSum N (m142_cwWeight N : Fin N → F) = m142_natF (m142_sumIdNat N)
  | 0 => rfl
  | Nat.succ n => by
      show finSum n (fun k => (m142_cwWeight (n + 1) : Fin (n + 1) → F) (castSuccFin k)) +
           (m142_cwWeight (n + 1) : Fin (n + 1) → F) (lastFin n) =
           m142_natF (m142_sumIdNat n + (n + 1))
      have h_head :
          finSum n (fun k => (m142_cwWeight (n + 1) : Fin (n + 1) → F) (castSuccFin k)) =
            finSum n (m142_cwWeight n : Fin n → F) := rfl
      have h_last :
          (m142_cwWeight (n + 1) : Fin (n + 1) → F) (lastFin n) = m142_natF (n + 1) := rfl
      rw [h_head, h_last, m142_finSum_cw_id n, ← m142_natF_add (m142_sumIdNat n) (n + 1)]

private theorem m142_finSum_cw_sq {F : Type u} [OrderedField F] :
    ∀ (N : Nat),
      finSum N (fun k => sq ((m142_cwWeight N : Fin N → F) k)) =
        m142_natF (m142_sumSqNat N)
  | 0 => rfl
  | Nat.succ n => by
      show finSum n (fun k => sq ((m142_cwWeight (n + 1) : Fin (n + 1) → F) (castSuccFin k))) +
           sq ((m142_cwWeight (n + 1) : Fin (n + 1) → F) (lastFin n)) =
           m142_natF (m142_sumSqNat n + (n + 1) * (n + 1))
      have h_head :
          finSum n (fun k => sq ((m142_cwWeight (n + 1) : Fin (n + 1) → F) (castSuccFin k))) =
            finSum n (fun k => sq ((m142_cwWeight n : Fin n → F) k)) := rfl
      have h_last :
          sq ((m142_cwWeight (n + 1) : Fin (n + 1) → F) (lastFin n)) =
            m142_natF ((n + 1) * (n + 1)) := by
        dsimp only [sq, m142_cwWeight, lastFin]
        exact (m142_natF_mul (n + 1) (n + 1)).symm
      rw [h_head, h_last, m142_finSum_cw_sq n,
          ← m142_natF_add (m142_sumSqNat n) ((n + 1) * (n + 1))]

/-- **Theorem 7 (`m142_faulhaber_sum_of_squares_constructive`)**:
    Constructive `Init`-only (`zero`-axiom, `zero`-`propext`) `Nat` induction and `OrderedField F`
    embedding for the Cockcroft-Walton linear charge sum and cubic squared-charge Faulhaber sum:
    1. `2 * sum_{k=1}^N k = N * (N + 1)` over `Nat` and `OrderedField F`,
    2. `6 * sum_{k=1}^N k^2 = N * (N + 1) * (2 * N + 1)` over `Nat` and `OrderedField F`. -/
theorem m142_faulhaber_sum_of_squares_constructive
    {F : Type u} [OrderedField F] (N : Nat) :
    2 * m142_sumIdNat N = N * (N + 1) ∧
    6 * m142_sumSqNat N = (N * (N + 1)) * (2 * N + 1) ∧
    (m142_natF 2 : F) * finSum N (m142_cwWeight N : Fin N → F) =
      m142_natF N * m142_natF (N + 1) ∧
    (m142_natF 6 : F) * finSum N (fun k => sq ((m142_cwWeight N : Fin N → F) k)) =
      (m142_natF N * m142_natF (N + 1)) * m142_natF (2 * N + 1) := by
  have hIdF :
      (m142_natF 2 : F) * finSum N (m142_cwWeight N : Fin N → F) =
        m142_natF N * m142_natF (N + 1) := by
    rw [m142_finSum_cw_id N, ← m142_natF_mul 2 (m142_sumIdNat N),
        m142_nat_two_sumId N, m142_natF_mul N (N + 1)]
  have hSqF :
      (m142_natF 6 : F) * finSum N (fun k => sq ((m142_cwWeight N : Fin N → F) k)) =
        (m142_natF N * m142_natF (N + 1)) * m142_natF (2 * N + 1) := by
    rw [m142_finSum_cw_sq N, ← m142_natF_mul 6 (m142_sumSqNat N),
        m142_nat_six_sumSq N, m142_natF_mul (N * (N + 1)) (2 * N + 1),
        m142_natF_mul N (N + 1)]
  exact ⟨m142_nat_two_sumId N, m142_nat_six_sumSq N, hIdF, hSqF⟩

-- ============================================================================
-- PUBLIC THEOREM 8: CUBIC CW VS LINEAR DICKSON SSL IMPEDANCE DOMINANCE
-- ============================================================================

private theorem m142_rSSL_uniform_formula {F : Type u} [OrderedField F]
    (N : Nat) {f_sw C_tot : F} (a : Fin N → F)
    (hN : (m142_natF N : F) ≠ 0) (hf : f_sw ≠ 0) (hC : C_tot ≠ 0) :
    m142_rSSL f_sw a (m142_uniformCap N C_tot) =
      (m142_natF N * finSum N (fun k => sq (a k))) / (f_sw * C_tot) := by
  dsimp only [m142_rSSL, m142_uniformCap]
  have hEach :
      finSum N (fun k => sq (a k) / (C_tot / m142_natF N)) =
        (m142_natF N * finSum N (fun k => sq (a k))) / C_tot := by
    calc
      finSum N (fun k => sq (a k) / (C_tot / m142_natF N))
        = finSum N (fun k => (m142_natF N * sq (a k)) / C_tot) := by
            apply finSum_congr
            intro k
            rw [m142_div_div_flip (sq (a k)) hC hN, mul_comm (sq (a k)) (m142_natF N)]
      _ = finSum N (fun k => m142_natF N * sq (a k)) / C_tot :=
            m142_finSum_div_const N _ C_tot
      _ = (m142_natF N * finSum N (fun k => sq (a k))) / C_tot := by
            rw [← mul_finSum N (m142_natF N) (fun k => sq (a k))]
  rw [hEach, m142_div_mul_div 1 (m142_natF N * finSum N (fun k => sq (a k))) hf hC, one_mul]

/-- **Theorem 8 (`m142_cubic_cw_vs_linear_dickson_ssl_impedance_dominance`)**:
    For equal total flying capacitance `C_tot > 0` split uniformly across stages at `f_sw > 0`:
    1. At `N = 3`: CW coupling column has `sum(a_k^2) = 1^2 + 2^2 + 3^2 = 14` vs Dickson
       `1^2 + 1^2 + 1^2 = 3`, giving `R_SSL^CW(3) = 42 / (f_sw * C_tot)`,
       `R_SSL^Dickson(3) = 9 / (f_sw * C_tot)`, exact **`14 / 3` (`4.6667x`)** impedance ratio,
       and strict dominance `R_SSL^Dickson(3) < R_SSL^CW(3)`,
    2. For general `N = m + 1` at fixed per-stage capacitance `C0 > 0`: CW scales cubically
       (`6 * f_sw * C0 * R_SSL^CW(N) = N * (N + 1) * (2 * N + 1)`) whereas Dickson scales
       linearly (`f_sw * C0 * R_SSL^Dickson(N) = N`),
    3. For general `N = m + 2` (`N ≥ 2`) at equal total capacitance `C_tot > 0`: exact ratio
       `R_SSL^CW(N) / R_SSL^Dickson(N) = ((N + 1) * (2 * N + 1)) / 6` and strict dominance
       `R_SSL^Dickson(N) < R_SSL^CW(N)`. -/
theorem m142_cubic_cw_vs_linear_dickson_ssl_impedance_dominance
    {F : Type u} [OrderedField F]
    {f_sw C_tot C0 : F} (m : Nat)
    (hf : (0 : F) < f_sw)
    (hCtot : (0 : F) < C_tot)
    (hC0 : (0 : F) < C0) :
    finSum 3 (fun k => sq ((m142_cwWeight 3 : Fin 3 → F) k)) = m142_natF 14 ∧
    finSum 3 (fun k => sq ((m142_dicksonWeight 3 : Fin 3 → F) k)) = m142_natF 3 ∧
    m142_rSSL f_sw (m142_cwWeight 3) (m142_uniformCap 3 C_tot) =
      m142_natF 42 / (f_sw * C_tot) ∧
    m142_rSSL f_sw (m142_dicksonWeight 3) (m142_uniformCap 3 C_tot) =
      m142_natF 9 / (f_sw * C_tot) ∧
    m142_rSSL f_sw (m142_cwWeight 3) (m142_uniformCap 3 C_tot) /
      m142_rSSL f_sw (m142_dicksonWeight 3) (m142_uniformCap 3 C_tot) =
      m142_natF 14 / m142_natF 3 ∧
    m142_rSSL f_sw (m142_dicksonWeight 3) (m142_uniformCap 3 C_tot) <
      m142_rSSL f_sw (m142_cwWeight 3) (m142_uniformCap 3 C_tot) ∧
    m142_natF 6 * ((f_sw * C0) *
      m142_rSSL f_sw (m142_cwWeight (m + 1)) (fun _ => C0)) =
      (m142_natF (m + 1) * m142_natF (m + 2)) * m142_natF (2 * (m + 1) + 1) ∧
    (f_sw * C0) * m142_rSSL f_sw (m142_dicksonWeight (m + 1)) (fun _ => C0) =
      m142_natF (m + 1) ∧
    m142_rSSL f_sw (m142_cwWeight (m + 2)) (m142_uniformCap (m + 2) C_tot) /
      m142_rSSL f_sw (m142_dicksonWeight (m + 2)) (m142_uniformCap (m + 2) C_tot) =
      (m142_natF (m + 3) * m142_natF (2 * (m + 2) + 1)) / m142_natF 6 ∧
    m142_rSSL f_sw (m142_dicksonWeight (m + 2)) (m142_uniformCap (m + 2) C_tot) <
      m142_rSSL f_sw (m142_cwWeight (m + 2)) (m142_uniformCap (m + 2) C_tot) := by
  have hfNe : f_sw ≠ 0 := ne_of_gt hf
  have hCtotNe : C_tot ≠ 0 := ne_of_gt hCtot
  have hC0Ne : C0 ≠ 0 := ne_of_gt hC0
  have hfC_pos : (0 : F) < f_sw * C_tot := OrderedField.mul_pos hf hCtot
  have hfC_ne : f_sw * C_tot ≠ 0 := ne_of_gt hfC_pos
  have h3Pos : (0 : F) < m142_natF 3 := m142_natF_succ_pos 2
  have h6Pos : (0 : F) < m142_natF 6 := m142_natF_succ_pos 5
  have h9Pos : (0 : F) < m142_natF 9 := m142_natF_succ_pos 8
  have h3Ne : (m142_natF 3 : F) ≠ 0 := ne_of_gt h3Pos
  have h6Ne : (m142_natF 6 : F) ≠ 0 := ne_of_gt h6Pos
  have h9Ne : (m142_natF 9 : F) ≠ 0 := ne_of_gt h9Pos

  have hDickSq :
      ∀ (N : Nat),
        finSum N (fun k => sq ((m142_dicksonWeight N : Fin N → F) k)) = m142_natF N := by
    intro N
    calc
      finSum N (fun k => sq ((m142_dicksonWeight N : Fin N → F) k))
        = finSum N (fun _ => (1 : F)) := finSum_congr (fun _ => m142_sq_one)
      _ = m142_natF N * 1 := m142_finSum_const N 1
      _ = m142_natF N := mul_one (m142_natF N)

  have hCw3Sq : finSum 3 (fun k => sq ((m142_cwWeight 3 : Fin 3 → F) k)) = m142_natF 14 := by
    rw [m142_finSum_cw_sq 3]
    exact rfl

  have hDick3Sq : finSum 3 (fun k => sq ((m142_dicksonWeight 3 : Fin 3 → F) k)) = m142_natF 3 :=
    hDickSq 3

  have hCw3Unif :
      m142_rSSL f_sw (m142_cwWeight 3) (m142_uniformCap 3 C_tot) =
        m142_natF 42 / (f_sw * C_tot) := by
    rw [m142_rSSL_uniform_formula 3 (m142_cwWeight 3) h3Ne hfNe hCtotNe, hCw3Sq]
    rw [← m142_natF_mul 3 14]

  have hDick3Unif :
      m142_rSSL f_sw (m142_dicksonWeight 3) (m142_uniformCap 3 C_tot) =
        m142_natF 9 / (f_sw * C_tot) := by
    rw [m142_rSSL_uniform_formula 3 (m142_dicksonWeight 3) h3Ne hfNe hCtotNe, hDick3Sq]
    rw [← m142_natF_mul 3 3]

  have hRatio3 :
      m142_rSSL f_sw (m142_cwWeight 3) (m142_uniformCap 3 C_tot) /
        m142_rSSL f_sw (m142_dicksonWeight 3) (m142_uniformCap 3 C_tot) =
        m142_natF 14 / m142_natF 3 := by
    rw [hCw3Unif, hDick3Unif, m142_div_same_den (m142_natF 42) h9Ne hfC_ne]
    apply m142_div_eq_of_mul_eq h9Ne
    apply eq_of_mul_right_cancel h3Ne
    calc
      (m142_natF 9 * (m142_natF 14 / m142_natF 3)) * m142_natF 3
        = m142_natF 9 * ((m142_natF 14 / m142_natF 3) * m142_natF 3) := by rw [mul_assoc]
      _ = m142_natF 9 * m142_natF 14 := by rw [div_mul_cancel _ h3Ne]
      _ = m142_natF 42 * m142_natF 3 := by
            rw [← m142_natF_mul 9 14, ← m142_natF_mul 42 3]

  have hLt3 :
      m142_rSSL f_sw (m142_dicksonWeight 3) (m142_uniformCap 3 C_tot) <
        m142_rSSL f_sw (m142_cwWeight 3) (m142_uniformCap 3 C_tot) := by
    rw [hDick3Unif, hCw3Unif]
    apply lt_of_sub_pos
    rw [← m142_sub_div]
    have h42_sub_9 : (m142_natF 42 : F) - m142_natF 9 = m142_natF 33 := by
      have hsplit : (m142_natF 42 : F) = m142_natF 33 + m142_natF 9 := m142_natF_add 33 9
      rw [hsplit, add_sub_cancel]
    rw [h42_sub_9]
    exact div_pos (m142_natF_succ_pos 32) hfC_pos

  have hFixedCore :
      ∀ (N : Nat) (a : Fin N → F),
        (f_sw * C0) * m142_rSSL f_sw a (fun _ => C0) = finSum N (fun k => sq (a k)) := by
    intro N a
    dsimp only [m142_rSSL]
    rw [m142_finSum_div_const N (fun k => sq (a k)) C0]
    rw [m142_div_mul_div 1 (finSum N (fun k => sq (a k))) hfNe hC0Ne, one_mul]
    exact mul_div_cancel_left _ (mul_ne_zero hfNe hC0Ne)

  have hCubicFixed :
      m142_natF 6 * ((f_sw * C0) *
        m142_rSSL f_sw (m142_cwWeight (m + 1)) (fun _ => C0)) =
        (m142_natF (m + 1) * m142_natF (m + 2)) * m142_natF (2 * (m + 1) + 1) := by
    rw [hFixedCore (m + 1) (m142_cwWeight (m + 1))]
    exact (m142_faulhaber_sum_of_squares_constructive (F := F) (m + 1)).2.2.2

  have hLinearFixed :
      (f_sw * C0) * m142_rSSL f_sw (m142_dicksonWeight (m + 1)) (fun _ => C0) =
        m142_natF (m + 1) := by
    rw [hFixedCore (m + 1) (m142_dicksonWeight (m + 1)), hDickSq (m + 1)]

  let N2 : Nat := m + 2
  have hN2Pos : (0 : F) < m142_natF N2 := m142_natF_succ_pos (m + 1)
  have hN2Ne : (m142_natF N2 : F) ≠ 0 := ne_of_gt hN2Pos
  have hN2SqNe : sq (m142_natF N2 : F) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hN2Ne)

  have hCwN2 :
      m142_rSSL f_sw (m142_cwWeight N2) (m142_uniformCap N2 C_tot) =
        (m142_natF N2 * finSum N2 (fun k => sq ((m142_cwWeight N2 : Fin N2 → F) k))) /
          (f_sw * C_tot) :=
    m142_rSSL_uniform_formula N2 (m142_cwWeight N2) hN2Ne hfNe hCtotNe

  have hDickN2 :
      m142_rSSL f_sw (m142_dicksonWeight N2) (m142_uniformCap N2 C_tot) =
        sq (m142_natF N2 : F) / (f_sw * C_tot) := by
    rw [m142_rSSL_uniform_formula N2 (m142_dicksonWeight N2) hN2Ne hfNe hCtotNe, hDickSq N2]
    exact rfl

  have hRatioN2 :
      m142_rSSL f_sw (m142_cwWeight N2) (m142_uniformCap N2 C_tot) /
        m142_rSSL f_sw (m142_dicksonWeight N2) (m142_uniformCap N2 C_tot) =
        (m142_natF (m + 3) * m142_natF (2 * (m + 2) + 1)) / m142_natF 6 := by
    rw [hCwN2, hDickN2, m142_div_same_den _ hN2SqNe hfC_ne]
    apply m142_div_eq_of_mul_eq hN2SqNe
    apply eq_of_mul_right_cancel h6Ne
    have hFaul := (m142_faulhaber_sum_of_squares_constructive (F := F) N2).2.2.2
    calc
      (sq (m142_natF N2 : F) *
          ((m142_natF (m + 3) * m142_natF (2 * (m + 2) + 1)) / m142_natF 6)) * m142_natF 6
        = sq (m142_natF N2 : F) *
          (((m142_natF (m + 3) * m142_natF (2 * (m + 2) + 1)) / m142_natF 6) * m142_natF 6) := by
            rw [mul_assoc]
      _ = (m142_natF N2 * m142_natF N2) *
          (m142_natF (N2 + 1) * m142_natF (2 * N2 + 1)) := by
            rw [div_mul_cancel _ h6Ne]
            exact rfl
      _ = m142_natF N2 * ((m142_natF N2 * m142_natF (N2 + 1)) * m142_natF (2 * N2 + 1)) := by
            rw [mul_assoc (m142_natF N2) (m142_natF N2) _,
                ← mul_assoc (m142_natF N2) (m142_natF (N2 + 1)) _]
      _ = m142_natF N2 * (m142_natF 6 * finSum N2 (fun k => sq ((m142_cwWeight N2 : Fin N2 → F) k))) := by
            rw [← hFaul]
      _ = (m142_natF N2 * finSum N2 (fun k => sq ((m142_cwWeight N2 : Fin N2 → F) k))) *
          m142_natF 6 := by
            rw [← mul_assoc (m142_natF N2) (m142_natF 6) _,
                mul_comm (m142_natF N2 * m142_natF 6) _,
                ← mul_assoc, mul_comm _ (m142_natF N2)]

  have hLtN2 :
      m142_rSSL f_sw (m142_dicksonWeight N2) (m142_uniformCap N2 C_tot) <
        m142_rSSL f_sw (m142_cwWeight N2) (m142_uniformCap N2 C_tot) := by
    rw [hDickN2, hCwN2]
    have h6_lt_prod :
        (m142_natF 6 : F) < m142_natF (N2 + 1) * m142_natF (2 * N2 + 1) := by
      have hNatExpand : (m + 3) * (2 * (m + 2) + 1) = (2 * (m * m) + 11 * m + 9) + 6 := by
        have h1 : 2 * (m + 2) + 1 = 2 * m + 5 := by
          rw [m142_nat_mul_add 2 m 2, m142_nat_add_assoc (2 * m) 4 1]
        rw [h1, m142_nat_add_mul m 3 (2 * m + 5),
            m142_nat_mul_add m (2 * m) 5, m142_nat_mul_add 3 (2 * m) 5]
        have hm2 : m * (2 * m) = 2 * (m * m) := by
          rw [← m142_nat_mul_assoc m 2 m, m142_nat_mul_comm m 2, m142_nat_mul_assoc 2 m m]
        have hm5 : m * 5 = 5 * m := m142_nat_mul_comm m 5
        have h32 : 3 * (2 * m) = 6 * m := by rw [← m142_nat_mul_assoc 3 2 m]
        have h35 : 3 * 5 = 9 + 6 := rfl
        rw [hm2, hm5, h32, h35]
        rw [← m142_nat_add_assoc (2 * (m * m) + 5 * m) (6 * m) (9 + 6)]
        rw [m142_nat_add_assoc (2 * (m * m)) (5 * m) (6 * m), ← m142_nat_add_mul 5 6 m]
      show (m142_natF 6 : F) < m142_natF (m + 3) * m142_natF (2 * (m + 2) + 1)
      rw [← m142_natF_mul (m + 3) (2 * (m + 2) + 1), hNatExpand,
          m142_natF_add (2 * (m * m) + 11 * m + 9) 6]
      apply lt_of_sub_pos
      rw [add_sub_cancel]
      exact m142_natF_succ_pos (2 * (m * m) + 11 * m + 8)
    have hSumGt :
        m142_natF N2 < finSum N2 (fun k => sq ((m142_cwWeight N2 : Fin N2 → F) k)) := by
      have hMul := mul_lt_mul_of_pos_left h6_lt_prod hN2Pos
      rw [mul_comm (m142_natF N2) (m142_natF 6), ← mul_assoc (m142_natF N2)] at hMul
      rw [← (m142_faulhaber_sum_of_squares_constructive (F := F) N2).2.2.2] at hMul
      have hDiv6 := mul_lt_mul_of_pos_left hMul (inv_pos h6Pos)
      rw [← mul_assoc (inv (m142_natF 6)) (m142_natF 6) _,
          ← mul_assoc (inv (m142_natF 6)) (m142_natF 6) _,
          inv_mul_cancel h6Ne, one_mul, one_mul] at hDiv6
      exact hDiv6
    have hNumLt :
        sq (m142_natF N2 : F) <
          m142_natF N2 * finSum N2 (fun k => sq ((m142_cwWeight N2 : Fin N2 → F) k)) :=
      mul_lt_mul_of_pos_left hSumGt hN2Pos
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right hNumLt (inv_pos hfC_pos)

  exact ⟨hCw3Sq, hDick3Sq, hCw3Unif, hDick3Unif, hRatio3, hLt3,
         hCubicFixed, hLinearFixed, hRatioN2, hLtN2⟩

-- ============================================================================
-- PUBLIC THEOREM 9: WEIGHTED LAGRANGE CAUCHY-SCHWARZ HARMONIC RESIDUAL IDENTITY
-- ============================================================================

/-- **Theorem 9 (`m142_lagrange_cauchy_schwarz_weighted_harmonic_identity`)**:
    Exact constructive residual-square Lagrange Cauchy-Schwarz identity over `OrderedField F`
    for arbitrary dimension `n : Nat`, positive capacitances `C : Fin n → F` (`C k > 0`), and
    charge-multiplier weights `a : Fin n → F` (with `C_tot = finSum n C`, `A_tot = finSum n a`):
    `sq C_tot * finSum n (fun k => sq (a k) / C k) - C_tot * sq A_tot =
       finSum n (fun k => sq (a k * C_tot - C k * A_tot) / C k) ≥ 0`. -/
theorem m142_lagrange_cauchy_schwarz_weighted_harmonic_identity
    {F : Type u} [OrderedField F] {n : Nat}
    (a C : Fin n → F)
    (hC : ∀ k : Fin n, (0 : F) < C k) :
    let C_tot := finSum n C
    let A_tot := finSum n a
    sq C_tot * finSum n (fun k => sq (a k) / C k) - C_tot * sq A_tot =
      finSum n (fun k => sq (a k * C_tot - C k * A_tot) / C k) ∧
    (0 : F) ≤ finSum n (fun k => sq (a k * C_tot - C k * A_tot) / C k) := by
  let C_tot := finSum n C
  let A_tot := finSum n a
  have hPointwise :
      ∀ k : Fin n,
        sq (a k * C_tot - C k * A_tot) / C k =
          (sq C_tot * (sq (a k) / C k) - (2 * (C_tot * A_tot)) * a k) + C k * sq A_tot := by
    intro k
    have hCkNe : C k ≠ 0 := ne_of_gt (hC k)
    rw [m142_sq_sub_expand (a k * C_tot) (C k * A_tot)]
    rw [m142_add_div, m142_sub_div]
    have hT1 : sq (a k * C_tot) / C k = sq C_tot * (sq (a k) / C k) := by
      rw [m142_sq_mul, mul_comm (sq (a k)) (sq C_tot), ← m142_mul_div_assoc]
    have hT2 : (2 * ((a k * C_tot) * (C k * A_tot))) / C k =
        (2 * (C_tot * A_tot)) * a k := by
      apply m142_div_eq_of_mul_eq hCkNe
      have hInner : ((C_tot * A_tot) * a k) * C k = (a k * C_tot) * (C k * A_tot) := by
        calc
          ((C_tot * A_tot) * a k) * C k
            = (a k * (C_tot * A_tot)) * C k := by rw [mul_comm (C_tot * A_tot) (a k)]
          _ = ((a k * C_tot) * A_tot) * C k := by rw [← mul_assoc (a k) C_tot A_tot]
          _ = (a k * C_tot) * (A_tot * C k) := mul_assoc (a k * C_tot) A_tot (C k)
          _ = (a k * C_tot) * (C k * A_tot) := by rw [mul_comm A_tot (C k)]
      calc
        C k * ((2 * (C_tot * A_tot)) * a k)
          = (2 * ((C_tot * A_tot) * a k)) * C k := by
              rw [mul_comm (C k) _, mul_assoc 2 (C_tot * A_tot) (a k)]
        _ = 2 * (((C_tot * A_tot) * a k) * C k) :=
              mul_assoc 2 ((C_tot * A_tot) * a k) (C k)
        _ = 2 * ((a k * C_tot) * (C k * A_tot)) := by rw [hInner]
    have hT3 : sq (C k * A_tot) / C k = C k * sq A_tot := by
      apply m142_div_eq_of_mul_eq hCkNe
      calc
        C k * (C k * sq A_tot)
          = sq (C k) * sq A_tot := (mul_assoc (C k) (C k) (sq A_tot)).symm
        _ = sq (C k * A_tot) := (m142_sq_mul (C k) A_tot).symm
    rw [hT1, hT2, hT3]

  have hSum :
      finSum n (fun k => sq (a k * C_tot - C k * A_tot) / C k) =
        sq C_tot * finSum n (fun k => sq (a k) / C k) - C_tot * sq A_tot := by
    calc
      finSum n (fun k => sq (a k * C_tot - C k * A_tot) / C k)
        = finSum n (fun k =>
            (sq C_tot * (sq (a k) / C k) - (2 * (C_tot * A_tot)) * a k) + C k * sq A_tot) :=
            finSum_congr hPointwise
      _ = (finSum n (fun k => sq C_tot * (sq (a k) / C k)) -
            finSum n (fun k => (2 * (C_tot * A_tot)) * a k)) +
            finSum n (fun k => C k * sq A_tot) := by
            rw [finSum_add, finSum_sub]
      _ = (sq C_tot * finSum n (fun k => sq (a k) / C k) -
            (2 * (C_tot * A_tot)) * A_tot) + C_tot * sq A_tot := by
            rw [← mul_finSum n (sq C_tot) _, ← mul_finSum n (2 * (C_tot * A_tot)) a,
                m142_finSum_mul_right n C (sq A_tot)]
      _ = sq C_tot * finSum n (fun k => sq (a k) / C k) - C_tot * sq A_tot := by
            have hTwo : (2 * (C_tot * A_tot)) * A_tot = C_tot * sq A_tot + C_tot * sq A_tot := by
              dsimp only [sq]
              show ((1 + 1) * (C_tot * A_tot)) * A_tot =
                C_tot * (A_tot * A_tot) + C_tot * (A_tot * A_tot)
              rw [add_mul, one_mul, add_mul, mul_assoc C_tot A_tot A_tot]
            rw [hTwo, sub_eq_add_neg _ (C_tot * sq A_tot + C_tot * sq A_tot),
                neg_add, add_assoc, add_assoc (-(C_tot * sq A_tot)) (-(C_tot * sq A_tot)) _,
                neg_add_cancel, add_zero, ← sub_eq_add_neg]

  have hNonneg : (0 : F) ≤ finSum n (fun k => sq (a k * C_tot - C k * A_tot) / C k) :=
    finSum_nonneg n _ (fun k => m142_div_nonneg (sq_nonneg _) (hC k))

  exact ⟨hSum.symm, hNonneg⟩

-- ============================================================================
-- PUBLIC THEOREM 10: CAUCHY-SCHWARZ OPTIMAL CAPACITOR DIE-AREA TAPERING (`iff`)
-- ============================================================================

/-- **Theorem 10 (`m142_cauchy_schwarz_optimal_capacitor_die_area_tapering`)**:
    Over `OrderedField F`, for ANY positive charge-multiplier weight vector `a : Fin (m + 1) → F`
    (`a k > 0`), switching frequency `f_sw > 0`, and positive capacitor allocation
    `C : Fin (m + 1) → F` (`C k > 0`) under fixed silicon/MLCC die-area budget
    `finSum (m + 1) C = C_tot`:
    1. Universal lower bound: `sq (finSum (m + 1) a) / (f_sw * C_tot) ≤ R_SSL(f_sw, a, C)`,
    2. Constructive uniqueness (`↔`, zero `Classical.choice`!): equality holds **if and only if**
       every capacitor is tapered proportionally to its charge weight:
       `∀ k, C k / C_tot = a k / finSum (m + 1) a`,
    3. On 3-stage Cockcroft-Walton (`(1, 2, 3)` weights), `3:2:1` tapering reduces `f_sw * C_tot * R_SSL`
       from `3 * 14 = 42` down to `(1 + 2 + 3)^2 = 36` (`7 / 6` speedup), while Dickson's `(1, 1, 1)`
       achieves `3 * 3 = 9` — proving an irreducible **`4.000x` fundamental topological floor
       advantage** (`4 * R_SSL^Dickson ≤ R_SSL^CW(C)` for EVERY positive CW allocation `C`!). -/
theorem m142_cauchy_schwarz_optimal_capacitor_die_area_tapering
    {F : Type u} [OrderedField F] {m : Nat}
    {f_sw C_tot : F}
    (a C : Fin (m + 1) → F)
    (hf : (0 : F) < f_sw)
    (ha : ∀ k : Fin (m + 1), (0 : F) < a k)
    (hC : ∀ k : Fin (m + 1), (0 : F) < C k)
    (hBudget : finSum (m + 1) C = C_tot)
    (C_cw : Fin 3 → F)
    (hC_cw : ∀ k : Fin 3, (0 : F) < C_cw k)
    (hBudget_cw : finSum 3 C_cw = C_tot) :
    let A_tot := finSum (m + 1) a
    let C_cw_opt := m142_vec3
      ((m142_natF 1 * C_tot) / m142_natF 6)
      ((m142_natF 2 * C_tot) / m142_natF 6)
      ((m142_natF 3 * C_tot) / m142_natF 6)
    sq A_tot / (f_sw * C_tot) ≤ m142_rSSL f_sw a C ∧
    (m142_rSSL f_sw a C = sq A_tot / (f_sw * C_tot) ↔
      ∀ k : Fin (m + 1), C k / C_tot = a k / A_tot) ∧
    m142_rSSL f_sw (m142_cwWeight 3) C_cw_opt =
      m142_natF 36 / (f_sw * C_tot) ∧
    m142_rSSL f_sw (m142_cwWeight 3) (m142_uniformCap 3 C_tot) /
      m142_rSSL f_sw (m142_cwWeight 3) C_cw_opt =
      m142_natF 7 / m142_natF 6 ∧
    m142_natF 4 * m142_rSSL f_sw (m142_dicksonWeight 3) (m142_uniformCap 3 C_tot) =
      m142_rSSL f_sw (m142_cwWeight 3) C_cw_opt ∧
    m142_natF 4 * m142_rSSL f_sw (m142_dicksonWeight 3) (m142_uniformCap 3 C_tot) ≤
      m142_rSSL f_sw (m142_cwWeight 3) C_cw := by
  let n := m + 1
  let A_tot := finSum n a
  have hfNe : f_sw ≠ 0 := ne_of_gt hf
  have hCtotPos : (0 : F) < C_tot := by
    rw [← hBudget]
    exact finSum_pos_of_pos_at n C (fun k => le_of_lt (hC k)) (lastFin m) (hC (lastFin m))
  have hCtotNe : C_tot ≠ 0 := ne_of_gt hCtotPos
  have hAtotPos : (0 : F) < A_tot :=
    finSum_pos_of_pos_at n a (fun k => le_of_lt (ha k)) (lastFin m) (ha (lastFin m))
  have hAtotNe : A_tot ≠ 0 := ne_of_gt hAtotPos
  have hfC_pos : (0 : F) < f_sw * C_tot := OrderedField.mul_pos hf hCtotPos
  have hfC_ne : f_sw * C_tot ≠ 0 := ne_of_gt hfC_pos

  have hLag := m142_lagrange_cauchy_schwarz_weighted_harmonic_identity a C hC
  let Res := finSum n (fun k => sq (a k * C_tot - C k * A_tot) / C k)
  have hId : sq C_tot * finSum n (fun k => sq (a k) / C k) - C_tot * sq A_tot = Res := by
    dsimp only [Res]
    rw [← hBudget]
    exact hLag.1
  have hResNonneg : (0 : F) ≤ Res := by
    dsimp only [Res]
    rw [← hBudget]
    exact hLag.2

  have hDiffR :
      m142_rSSL f_sw a C - sq A_tot / (f_sw * C_tot) =
        Res / (f_sw * sq C_tot) := by
    dsimp only [m142_rSSL]
    have hSqCNe : sq C_tot ≠ 0 := mul_ne_zero hCtotNe hCtotNe
    apply (eq_div_iff_mul_eq (mul_ne_zero hfNe hSqCNe)).mpr
    rw [mul_sub, ← hId]
    have hL1 :
        (f_sw * sq C_tot) * ((1 / f_sw) * finSum n (fun k => sq (a k) / C k)) =
          sq C_tot * finSum n (fun k => sq (a k) / C k) := by
      calc
        (f_sw * sq C_tot) * ((1 / f_sw) * finSum n (fun k => sq (a k) / C k))
          = (f_sw * (1 / f_sw)) * (sq C_tot * finSum n (fun k => sq (a k) / C k)) := by
              rw [mul_mul_mul_comm]
        _ = sq C_tot * finSum n (fun k => sq (a k) / C k) := by
              rw [mul_div_cancel_left 1 hfNe, one_mul]
    have hL2 :
        (f_sw * sq C_tot) * (sq A_tot / (f_sw * C_tot)) = C_tot * sq A_tot := by
      dsimp only [sq]
      calc
        (f_sw * (C_tot * C_tot)) * ((A_tot * A_tot) / (f_sw * C_tot))
          = C_tot * ((f_sw * C_tot) * ((A_tot * A_tot) / (f_sw * C_tot))) := by
              rw [← mul_assoc f_sw C_tot C_tot, mul_comm (f_sw * C_tot) C_tot, mul_assoc]
        _ = C_tot * (A_tot * A_tot) := by
              rw [mul_div_cancel_left _ hfC_ne]
    rw [hL1, hL2]

  have hSqCPos : (0 : F) < sq C_tot := sq_pos_of_ne_zero hCtotNe
  have hBound : sq A_tot / (f_sw * C_tot) ≤ m142_rSSL f_sw a C := by
    apply hyst_sub_nonneg_iff.mp
    rw [hDiffR]
    exact m142_div_nonneg hResNonneg (OrderedField.mul_pos hf hSqCPos)

  have hIff :
      m142_rSSL f_sw a C = sq A_tot / (f_sw * C_tot) ↔
        ∀ k : Fin n, C k / C_tot = a k / A_tot := by
    constructor
    · intro hEq k0
      have hSubZero : m142_rSSL f_sw a C - sq A_tot / (f_sw * C_tot) = 0 :=
        sub_eq_zero_iff.mpr hEq
      rw [hDiffR] at hSubZero
      have hResZero : Res = 0 := by
        calc
          Res = (f_sw * sq C_tot) * (Res / (f_sw * sq C_tot)) :=
            (mul_div_cancel_left Res (mul_ne_zero hfNe (ne_of_gt hSqCPos))).symm
          _ = (f_sw * sq C_tot) * 0 := by rw [hSubZero]
          _ = 0 := mul_zero _
      have hCrossZero : a k0 * C_tot - C k0 * A_tot = 0 := by
        cases OrderedField.lt_trichotomy (a k0 * C_tot - C k0 * A_tot) 0 with
        | inl hlt =>
            have hne : a k0 * C_tot - C k0 * A_tot ≠ 0 :=
              fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hlt)
            have hTermPos : (0 : F) < sq (a k0 * C_tot - C k0 * A_tot) / C k0 :=
              div_pos (sq_pos_of_ne_zero hne) (hC k0)
            have hSumPos : (0 : F) < Res :=
              finSum_pos_of_pos_at n _
                (fun k => m142_div_nonneg (sq_nonneg _) (hC k)) k0 hTermPos
            rw [hResZero] at hSumPos
            exact False.elim (OrderedField.lt_irrefl 0 hSumPos)
        | inr hrest =>
            cases hrest with
            | inl hz => exact hz
            | inr hgt =>
                have hTermPos : (0 : F) < sq (a k0 * C_tot - C k0 * A_tot) / C k0 :=
                  div_pos (sq_pos_of_ne_zero (ne_of_gt hgt)) (hC k0)
                have hSumPos : (0 : F) < Res :=
                  finSum_pos_of_pos_at n _
                    (fun k => m142_div_nonneg (sq_nonneg _) (hC k)) k0 hTermPos
                rw [hResZero] at hSumPos
                exact False.elim (OrderedField.lt_irrefl 0 hSumPos)
      have hCrossEq : C k0 * A_tot = a k0 * C_tot :=
        (sub_eq_zero_iff.mp hCrossZero).symm
      apply m142_div_eq_of_mul_eq hCtotNe
      apply eq_of_mul_right_cancel hAtotNe
      calc
        (C_tot * (a k0 / A_tot)) * A_tot
          = C_tot * ((a k0 / A_tot) * A_tot) := by rw [mul_assoc]
        _ = a k0 * C_tot := by rw [div_mul_cancel _ hAtotNe, mul_comm]
        _ = C k0 * A_tot := hCrossEq.symm
    · intro hProp
      have hResZero : Res = 0 := by
        dsimp only [Res]
        calc
          finSum n (fun k => sq (a k * C_tot - C k * A_tot) / C k)
            = finSum n (fun _ => (0 : F)) := by
                apply finSum_congr
                intro k
                have hk : C_tot * (a k / A_tot) = C k :=
                  (eq_div_iff_mul_eq hCtotNe).mp (hProp k).symm
                have hk2 : C k * A_tot = a k * C_tot := by
                  calc
                    C k * A_tot
                      = (C_tot * (a k / A_tot)) * A_tot := by rw [hk]
                    _ = C_tot * ((a k / A_tot) * A_tot) := by rw [mul_assoc]
                    _ = a k * C_tot := by rw [div_mul_cancel _ hAtotNe, mul_comm]
                rw [hk2, sub_self]
                dsimp only [sq]
                rw [mul_zero, div_eq_mul_inv, zero_mul]
          _ = 0 := finSum_zero n
      apply sub_eq_zero_iff.mp
      rw [hDiffR, hResZero, div_eq_mul_inv, zero_mul]

  let C_cw_opt := m142_vec3
    ((m142_natF 1 * C_tot) / m142_natF 6)
    ((m142_natF 2 * C_tot) / m142_natF 6)
    ((m142_natF 3 * C_tot) / m142_natF 6)
  have h6Pos : (0 : F) < m142_natF 6 := m142_natF_succ_pos 5
  have h6Ne : (m142_natF 6 : F) ≠ 0 := ne_of_gt h6Pos
  have h36Pos : (0 : F) < m142_natF 36 := m142_natF_succ_pos 35
  have h36Ne : (m142_natF 36 : F) ≠ 0 := ne_of_gt h36Pos

  have hCwId3 : finSum 3 (m142_cwWeight 3 : Fin 3 → F) = m142_natF 6 := by
    rw [m142_finSum_cw_id 3]
    exact rfl

  have hCwOptBudget : finSum 3 C_cw_opt = C_tot := by
    dsimp only [C_cw_opt]
    rw [m142_finSum_vec3, ← m142_add_div, ← m142_add_div,
        ← add_mul, ← add_mul, ← m142_natF_add 1 2, ← m142_natF_add 3 3]
    have h6eq : (m142_natF (3 + 3) : F) = m142_natF 6 := rfl
    rw [h6eq, mul_comm (m142_natF 6) C_tot, mul_div_cancel_right C_tot h6Ne]

  have hCwOptPos : ∀ k : Fin 3, (0 : F) < C_cw_opt k := by
    intro k
    cases lt_or_eq_of_lt_succ k.isLt with
    | inl hlt2 =>
        cases lt_or_eq_of_lt_succ hlt2 with
        | inl hlt1 =>
            cases lt_or_eq_of_lt_succ hlt1 with
            | inl hlt0 => exact False.elim (not_lt_zero hlt0)
            | inr heq0 =>
                have hk0 : k = castSuccFin (castSuccFin (lastFin 0)) := fin_eq_of_val_eq heq0
                rw [hk0]
                exact div_pos (OrderedField.mul_pos (m142_natF_succ_pos 0) hCtotPos) h6Pos
        | inr heq1 =>
            have hk1 : k = castSuccFin (lastFin 1) := fin_eq_of_val_eq heq1
            rw [hk1]
            exact div_pos (OrderedField.mul_pos (m142_natF_succ_pos 1) hCtotPos) h6Pos
    | inr heq2 =>
        have hk2 : k = lastFin 2 := fin_eq_of_val_eq heq2
        rw [hk2]
        exact div_pos (OrderedField.mul_pos (m142_natF_succ_pos 2) hCtotPos) h6Pos

  have hCwOptEval :
      m142_rSSL f_sw (m142_cwWeight 3) C_cw_opt = m142_natF 36 / (f_sw * C_tot) := by
    have hLag3 := m142_lagrange_cauchy_schwarz_weighted_harmonic_identity
      (m142_cwWeight 3) C_cw_opt hCwOptPos
    have hRes3Zero :
        finSum 3 (fun k =>
          sq ((m142_cwWeight 3 : Fin 3 → F) k * finSum 3 C_cw_opt -
              C_cw_opt k * finSum 3 (m142_cwWeight 3 : Fin 3 → F)) / C_cw_opt k) = 0 := by
      rw [hCwOptBudget, hCwId3]
      calc
        finSum 3 (fun k =>
            sq ((m142_cwWeight 3 : Fin 3 → F) k * C_tot - C_cw_opt k * m142_natF 6) / C_cw_opt k)
          = finSum 3 (fun _ => (0 : F)) := by
              apply finSum_congr
              intro k
              have hkMatch :
                  C_cw_opt k * m142_natF 6 = (m142_cwWeight 3 : Fin 3 → F) k * C_tot := by
                cases lt_or_eq_of_lt_succ k.isLt with
                | inl hlt2 =>
                    cases lt_or_eq_of_lt_succ hlt2 with
                    | inl hlt1 =>
                        cases lt_or_eq_of_lt_succ hlt1 with
                        | inl hlt0 => exact False.elim (not_lt_zero hlt0)
                        | inr heq0 =>
                            have hk0 : k = castSuccFin (castSuccFin (lastFin 0)) :=
                              fin_eq_of_val_eq heq0
                            rw [hk0]
                            exact div_mul_cancel (m142_natF 1 * C_tot) h6Ne
                    | inr heq1 =>
                        have hk1 : k = castSuccFin (lastFin 1) := fin_eq_of_val_eq heq1
                        rw [hk1]
                        exact div_mul_cancel (m142_natF 2 * C_tot) h6Ne
                | inr heq2 =>
                    have hk2 : k = lastFin 2 := fin_eq_of_val_eq heq2
                    rw [hk2]
                    exact div_mul_cancel (m142_natF 3 * C_tot) h6Ne
              rw [hkMatch, sub_self]
              dsimp only [sq]
              rw [mul_zero, div_eq_mul_inv, zero_mul]
        _ = 0 := finSum_zero 3
    have hEqSum :
        sq C_tot * finSum 3 (fun k => sq ((m142_cwWeight 3 : Fin 3 → F) k) / C_cw_opt k) =
          C_tot * sq (m142_natF 6 : F) := by
      apply sub_eq_zero_iff.mp
      have h1 := hLag3.1
      rw [hRes3Zero] at h1
      rw [hCwOptBudget, hCwId3] at h1
      exact h1
    have hSumVal :
        finSum 3 (fun k => sq ((m142_cwWeight 3 : Fin 3 → F) k) / C_cw_opt k) =
          m142_natF 36 / C_tot := by
      apply (eq_div_iff_mul_eq hCtotNe).mpr
      apply eq_of_mul_right_cancel hCtotNe
      have h36 : sq (m142_natF 6 : F) = m142_natF 36 := by
        dsimp only [sq]
        rw [← m142_natF_mul 6 6]
      calc
        (C_tot * finSum 3 (fun k => sq ((m142_cwWeight 3 : Fin 3 → F) k) / C_cw_opt k)) * C_tot
          = sq C_tot * finSum 3 (fun k => sq ((m142_cwWeight 3 : Fin 3 → F) k) / C_cw_opt k) := by
              dsimp only [sq]
              rw [mul_comm _ C_tot, ← mul_assoc]
        _ = m142_natF 36 * C_tot := by rw [hEqSum, h36, mul_comm]
    dsimp only [m142_rSSL]
    rw [hSumVal, m142_div_mul_div 1 (m142_natF 36) hfNe hCtotNe, one_mul]

  have hThm8 := m142_cubic_cw_vs_linear_dickson_ssl_impedance_dominance (F := F) 0 hf hCtotPos hCtotPos
  have hCwUnif3 := hThm8.2.2.1
  have hDickUnif3 := hThm8.2.2.2.1

  have hSpeedup76 :
      m142_rSSL f_sw (m142_cwWeight 3) (m142_uniformCap 3 C_tot) /
        m142_rSSL f_sw (m142_cwWeight 3) C_cw_opt =
        m142_natF 7 / m142_natF 6 := by
    rw [hCwUnif3, hCwOptEval, m142_div_same_den (m142_natF 42) h36Ne hfC_ne]
    apply m142_div_eq_of_mul_eq h36Ne
    apply eq_of_mul_right_cancel h6Ne
    calc
      (m142_natF 36 * (m142_natF 7 / m142_natF 6)) * m142_natF 6
        = m142_natF 36 * ((m142_natF 7 / m142_natF 6) * m142_natF 6) := by rw [mul_assoc]
      _ = m142_natF 36 * m142_natF 7 := by rw [div_mul_cancel _ h6Ne]
      _ = m142_natF 42 * m142_natF 6 := by
            rw [← m142_natF_mul 36 7, ← m142_natF_mul 42 6]

  have hFloor4xEq :
      m142_natF 4 * m142_rSSL f_sw (m142_dicksonWeight 3) (m142_uniformCap 3 C_tot) =
        m142_rSSL f_sw (m142_cwWeight 3) C_cw_opt := by
    rw [hDickUnif3, hCwOptEval, m142_mul_div_assoc, ← m142_natF_mul 4 9]

  have hLagArb := m142_lagrange_cauchy_schwarz_weighted_harmonic_identity
    (m142_cwWeight 3) C_cw hC_cw
  have hFloor4xAny :
      m142_natF 4 * m142_rSSL f_sw (m142_dicksonWeight 3) (m142_uniformCap 3 C_tot) ≤
        m142_rSSL f_sw (m142_cwWeight 3) C_cw := by
    rw [hFloor4xEq, hCwOptEval]
    apply hyst_sub_nonneg_iff.mp
    dsimp only [m142_rSSL]
    have hIdArb := hLagArb.1
    rw [hBudget_cw, hCwId3] at hIdArb
    have h36 : sq (m142_natF 6 : F) = m142_natF 36 := by
      dsimp only [sq]
      rw [← m142_natF_mul 6 6]
    rw [h36] at hIdArb
    have hDiffArb :
        (1 / f_sw) * finSum 3 (fun k => sq ((m142_cwWeight 3 : Fin 3 → F) k) / C_cw k) -
          m142_natF 36 / (f_sw * C_tot) =
          finSum 3 (fun k =>
            sq ((m142_cwWeight 3 : Fin 3 → F) k * finSum 3 C_cw -
                C_cw k * finSum 3 (m142_cwWeight 3 : Fin 3 → F)) /
              C_cw k) / (f_sw * sq C_tot) := by
      rw [hBudget_cw, hCwId3, ← hIdArb]
      apply (eq_div_iff_mul_eq (mul_ne_zero hfNe (ne_of_gt hSqCPos))).mpr
      rw [mul_sub]
      have hA1 :
          (f_sw * sq C_tot) *
              ((1 / f_sw) * finSum 3 (fun k => sq ((m142_cwWeight 3 : Fin 3 → F) k) / C_cw k)) =
            sq C_tot * finSum 3 (fun k => sq ((m142_cwWeight 3 : Fin 3 → F) k) / C_cw k) := by
        rw [mul_mul_mul_comm, mul_div_cancel_left 1 hfNe, one_mul]
      have hA2 :
          (f_sw * sq C_tot) * (m142_natF 36 / (f_sw * C_tot)) = C_tot * m142_natF 36 := by
        dsimp only [sq]
        calc
          (f_sw * (C_tot * C_tot)) * (m142_natF 36 / (f_sw * C_tot))
            = C_tot * ((f_sw * C_tot) * (m142_natF 36 / (f_sw * C_tot))) := by
                rw [← mul_assoc f_sw C_tot C_tot, mul_comm (f_sw * C_tot) C_tot, mul_assoc]
          _ = C_tot * m142_natF 36 := by rw [mul_div_cancel_left _ hfC_ne]
      rw [hA1, hA2]
    rw [hDiffArb]
    exact m142_div_nonneg hLagArb.2 (OrderedField.mul_pos hf hSqCPos)

  exact ⟨hBound, hIff, hCwOptEval, hSpeedup76, hFloor4xEq, hFloor4xAny⟩

-- ============================================================================
-- PUBLIC THEOREM 11: FSL SWITCH-RESISTANCE LIMIT & TWO-SIDED SSL-FSL ENVELOPE
-- ============================================================================

private theorem m142_bernoulli_powF {F : Type u} [OrderedField F]
    {z : F} (hz : (0 : F) < z) :
    ∀ (K : Nat), 1 + m142_natF K * z ≤ m142_powF (1 + z) K
  | 0 => by
      dsimp only [m142_natF, m142_powF]
      rw [zero_mul, add_zero]
      exact le_refl 1
  | Nat.succ k => by
      dsimp only [m142_powF]
      have h1pz_pos : (0 : F) < 1 + z := add_pos OrderedField.zero_lt_one hz
      have hStep1 :
          (1 + z) * (1 + m142_natF k * z) ≤ (1 + z) * m142_powF (1 + z) k :=
        m142_mul_le_mul_of_nonneg_left (m142_bernoulli_powF hz k) (le_of_lt h1pz_pos)
      have hStep2 :
          1 + m142_natF (Nat.succ k) * z ≤ (1 + z) * (1 + m142_natF k * z) := by
        have hexp :
            (1 + z) * (1 + m142_natF k * z) =
              (1 + m142_natF (Nat.succ k) * z) + m142_natF k * sq z := by
          dsimp only [m142_natF, sq]
          rw [mul_add (1 + z) 1 (m142_natF k * z), mul_one (1 + z),
              add_mul 1 z (m142_natF k * z), one_mul, add_mul (m142_natF k) 1 z, one_mul]
          rw [mul_comm z (m142_natF k * z), mul_assoc (m142_natF k) z z]
          rw [add_assoc 1 z (m142_natF k * z + m142_natF k * (z * z))]
          rw [← add_assoc z (m142_natF k * z) (m142_natF k * (z * z))]
          rw [add_comm z (m142_natF k * z)]
          rw [← add_assoc 1 (m142_natF k * z + z) (m142_natF k * (z * z))]
        apply hyst_sub_nonneg_iff.mp
        rw [hexp, add_comm (1 + m142_natF (Nat.succ k) * z) _, add_sub_cancel]
        have hk_nn : (0 : F) ≤ m142_natF k := by
          cases k with
          | zero => exact le_refl 0
          | succ j => exact le_of_lt (m142_natF_succ_pos j)
        exact mul_nonneg hk_nn (sq_nonneg z)
      exact hyst_le_trans hStep2 hStep1

private theorem m142_powF_pos {F : Type u} [OrderedField F]
    {x : F} (hx : (0 : F) < x) :
    ∀ (K : Nat), (0 : F) < m142_powF x K
  | 0 => OrderedField.zero_lt_one
  | Nat.succ k => OrderedField.mul_pos hx (m142_powF_pos hx k)

private theorem m142_powF_inv {F : Type u} [OrderedField F]
    {x : F} (hx : x ≠ 0) :
    ∀ (K : Nat), m142_powF (1 / x) K = 1 / m142_powF x K
  | 0 => by
      dsimp only [m142_powF]
      apply Eq.symm
      apply m142_div_eq_of_mul_eq (ne_of_gt OrderedField.zero_lt_one)
      exact mul_one 1
  | Nat.succ k => by
      dsimp only [m142_powF]
      rw [m142_powF_inv hx k]
      have hpkNe : m142_powF x k ≠ 0 := by
        induction k with
        | zero => exact ne_of_gt OrderedField.zero_lt_one
        | succ j ih => exact mul_ne_zero hx ih
      rw [m142_div_mul_div 1 1 hx hpkNe, mul_one]

private theorem m142_powF_strict_mono_succ {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hab : a < b) :
    ∀ (m : Nat), m142_powF a (m + 1) < m142_powF b (m + 1)
  | 0 => by
      dsimp only [m142_powF]
      rw [mul_one, mul_one]
      exact hab
  | Nat.succ k => by
      have hb : (0 : F) < b := OrderedField.lt_trans ha hab
      have hih := m142_powF_strict_mono_succ ha hab k
      show a * m142_powF a (k + 1) < b * m142_powF b (k + 1)
      exact OrderedField.lt_trans
        (mul_lt_mul_of_pos_right hab (m142_powF_pos ha (k + 1)))
        (mul_lt_mul_of_pos_left hih hb)

private theorem m142_cayley_prod_le {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) (hab1 : a + b < 1) :
    ((1 + a) / (1 - a)) * ((1 + b) / (1 - b)) ≤ (1 + (a + b)) / (1 - (a + b)) := by
  have h1ab_pos : (0 : F) < 1 - (a + b) := sub_pos_of_lt hab1
  have h1a_pos : (0 : F) < 1 - a := by
    have ha_lt_ab : a < a + b := by
      have h := OrderedField.add_lt_add_left hb a
      rw [add_zero] at h
      exact h
    exact sub_pos_of_lt (OrderedField.lt_trans ha_lt_ab hab1)
  have h1b_pos : (0 : F) < 1 - b := by
    have hb_le_ab : b ≤ a + b := by
      apply hyst_sub_nonneg_iff.mp
      rw [add_sub_cancel]
      exact ha
    exact sub_pos_of_lt (m142_lt_of_le_of_lt hb_le_ab hab1)
  let s := a + b
  let p := a * b
  have hPolyDiff :
      (1 + s) * ((1 - a) * (1 - b)) - ((1 + a) * (1 + b)) * (1 - s) =
        2 * (s * p) := by
    have h1ma_1mb : (1 - a) * (1 - b) = (1 - s) + p := by
      dsimp only [s, p]
      rw [sub_mul 1 a (1 - b), one_mul, mul_sub a 1 b, mul_one]
      rw [sub_eq_add_neg (1 - b) (a - a * b), sub_eq_add_neg a (a * b), neg_add, neg_neg]
      rw [sub_eq_add_neg 1 b, add_assoc 1 (-b) (-a + a * b),
          ← add_assoc (-b) (-a) (a * b), add_comm (-b) (-a), ← neg_add,
          ← add_assoc 1 (-(a + b)) (a * b), ← sub_eq_add_neg]
    have h1pa_1pb : (1 + a) * (1 + b) = (1 + s) + p := by
      dsimp only [s, p]
      rw [add_mul 1 a (1 + b), one_mul, mul_add a 1 b, mul_one]
      rw [add_assoc 1 b (a + a * b), ← add_assoc b a (a * b), add_comm b a,
          ← add_assoc 1 (a + b) (a * b)]
    rw [h1ma_1mb, h1pa_1pb]
    rw [mul_add (1 + s) (1 - s) p, add_mul (1 + s) p (1 - s)]
    rw [sub_eq_add_neg ((1 + s) * (1 - s) + (1 + s) * p) _,
        neg_add, add_add_add_comm, add_neg_cancel, zero_add]
    rw [mul_comm p (1 - s), ← sub_eq_add_neg, ← sub_mul (1 + s) (1 - s) p]
    have h2s : (1 + s) - (1 - s) = 2 * s := by
      show (1 + s) - (1 - s) = (1 + 1) * s
      rw [sub_eq_add_neg (1 + s) (1 - s), sub_eq_add_neg 1 s, neg_add, neg_neg,
          add_add_add_comm, add_neg_cancel, zero_add, add_mul, one_mul]
    rw [h2s, mul_assoc 2 s p]
  have hs_nn : (0 : F) ≤ s := add_nonneg ha (le_of_lt hb)
  have hp_nn : (0 : F) ≤ p := mul_nonneg ha (le_of_lt hb)
  have hNumNonneg :
      (0 : F) ≤ (1 + s) * ((1 - a) * (1 - b)) - ((1 + a) * (1 + b)) * (1 - s) := by
    rw [hPolyDiff]
    exact mul_nonneg (le_of_lt two_pos) (mul_nonneg hs_nn hp_nn)
  have hDen1 : (0 : F) < (1 - a) * (1 - b) := OrderedField.mul_pos h1a_pos h1b_pos
  have hDenTot : (0 : F) < ((1 - a) * (1 - b)) * (1 - s) :=
    OrderedField.mul_pos hDen1 h1ab_pos
  rw [m142_div_mul_div (1 + a) (1 + b) (ne_of_gt h1a_pos) (ne_of_gt h1b_pos)]
  apply hyst_sub_nonneg_iff.mp
  have hFracSub :
      (1 + s) / (1 - s) - ((1 + a) * (1 + b)) / ((1 - a) * (1 - b)) =
        ((1 + s) * ((1 - a) * (1 - b)) - ((1 + a) * (1 + b)) * (1 - s)) /
          (((1 - a) * (1 - b)) * (1 - s)) := by
    apply (eq_div_iff_mul_eq (ne_of_gt hDenTot)).mpr
    rw [mul_sub]
    have hF1 :
        (((1 - a) * (1 - b)) * (1 - s)) * ((1 + s) / (1 - s)) =
          (1 + s) * ((1 - a) * (1 - b)) := by
      calc
        (((1 - a) * (1 - b)) * (1 - s)) * ((1 + s) / (1 - s))
          = ((1 - a) * (1 - b)) * ((1 - s) * ((1 + s) / (1 - s))) := by rw [mul_assoc]
        _ = (1 + s) * ((1 - a) * (1 - b)) := by
              rw [mul_div_cancel_left _ (ne_of_gt h1ab_pos), mul_comm]
    have hF2 :
        (((1 - a) * (1 - b)) * (1 - s)) * (((1 + a) * (1 + b)) / ((1 - a) * (1 - b))) =
          ((1 + a) * (1 + b)) * (1 - s) := by
      calc
        (((1 - a) * (1 - b)) * (1 - s)) * (((1 + a) * (1 + b)) / ((1 - a) * (1 - b)))
          = (1 - s) * (((1 - a) * (1 - b)) * (((1 + a) * (1 + b)) / ((1 - a) * (1 - b)))) := by
              rw [mul_comm ((1 - a) * (1 - b)) (1 - s), mul_assoc]
        _ = ((1 + a) * (1 + b)) * (1 - s) := by
              rw [mul_div_cancel_left _ (ne_of_gt hDen1), mul_comm]
    rw [hF1, hF2]
  rw [hFracSub]
  exact m142_div_nonneg hNumNonneg hDenTot

private theorem m142_cayley_powF_le {F : Type u} [OrderedField F]
    {y : F} (hy : (0 : F) < y) :
    ∀ (k : Nat),
      m142_natF k * y < 1 →
      m142_powF ((1 + y) / (1 - y)) k ≤ (1 + m142_natF k * y) / (1 - m142_natF k * y)
  | 0, _ => by
      dsimp only [m142_powF, m142_natF]
      rw [zero_mul, add_zero, sub_zero]
      have h11 : (1 : F) / 1 = 1 :=
        m142_div_eq_of_mul_eq (ne_of_gt OrderedField.zero_lt_one) (mul_one 1)
      rw [h11]
      exact le_refl 1
  | Nat.succ j, hlt => by
      dsimp only [m142_powF]
      have hj_nn : (0 : F) ≤ m142_natF j := by
        cases j with
        | zero => exact le_refl 0
        | succ r => exact le_of_lt (m142_natF_succ_pos r)
      have hSplit : m142_natF (Nat.succ j) * y = m142_natF j * y + y := by
        show (m142_natF j + 1) * y = m142_natF j * y + y
        rw [add_mul, one_mul]
      rw [hSplit] at hlt
      have hj_lt1 : m142_natF j * y < 1 := by
        have hlt_step : m142_natF j * y < m142_natF j * y + y := by
          have h := OrderedField.add_lt_add_left hy (m142_natF j * y)
          rw [add_zero] at h
          exact h
        exact OrderedField.lt_trans hlt_step hlt
      have hy_lt1 : y < 1 := by
        have hle_step : y ≤ m142_natF j * y + y := by
          apply hyst_sub_nonneg_iff.mp
          rw [add_sub_cancel]
          exact mul_nonneg hj_nn (le_of_lt hy)
        exact m142_lt_of_le_of_lt hle_step hlt
      have hBasePos : (0 : F) < (1 + y) / (1 - y) :=
        div_pos (add_pos OrderedField.zero_lt_one hy) (sub_pos_of_lt hy_lt1)
      have hIH := m142_cayley_powF_le hy j hj_lt1
      have hMul :
          ((1 + y) / (1 - y)) * m142_powF ((1 + y) / (1 - y)) j ≤
            ((1 + m142_natF j * y) / (1 - m142_natF j * y)) * ((1 + y) / (1 - y)) := by
        have hm := m142_mul_le_mul_of_nonneg_left hIH (le_of_lt hBasePos)
        rw [mul_comm ((1 + m142_natF j * y) / (1 - m142_natF j * y)) ((1 + y) / (1 - y))]
        exact hm
      have hStep := m142_cayley_prod_le (mul_nonneg hj_nn (le_of_lt hy)) hy hlt
      rw [hSplit]
      exact hyst_le_trans hMul hStep

/-- **Theorem 11 (`m142_fsl_switch_resistance_limit_and_ssl_fsl_upper_bound`)**:
    Constructive bottom-up Fast-Switching-Limit (`FSL`) switch impedance and universal two-sided
    `SSL-to-FSL` discrete relaxation impedance envelope over `OrderedField F`:
    1. Across two equal sub-intervals of an active switch phase (`D_j > 0`, `Ron_j > 0`) carrying
       sub-currents `(i1_j, i2_j)` whose total phase charge is `(D_j / 2) * (i1_j + i2_j) = b_j * I_out`,
       average switch Joule dissipation satisfies `P_sw ≥ I_out^2 * R_FSL` (with equality when
       intra-phase current ripple vanishes, `i1_j = i2_j = (b_j / D_j) * I_out`),
    2. For **every** discrete backward-Euler Ohm+KCL substep resolution `K = k + 1` (`K ≥ 1`)
       and all `R_ssl > 0, R_fsl > 0`, the constructive `K`-substep effective output impedance
       `m142_rOutSubstep R_ssl R_fsl K = R_ssl * (1 + alpha_K) / (1 - alpha_K)` obeys the exact
       two-sided envelope:
       `R_ssl < R_out^(K)`, `R_fsl < R_out^(K)`, and `R_out^(K) ≤ R_ssl + R_fsl`,
    3. At the exact SSL-FSL corner frequency `f_corner = (sum_i a_i^2 / C_i) / R_fsl`,
       `R_SSL(f_corner) = R_fsl`. -/
theorem m142_fsl_switch_resistance_limit_and_ssl_fsl_upper_bound
    {F : Type u} [OrderedField F] {n m : Nat}
    {I_out R_ssl R_fsl : F} (k : Nat)
    (a C : Fin n → F)
    (b Ron D i1 i2 : Fin m → F)
    (hC : ∀ idx : Fin n, (0 : F) < C idx)
    (ha_pos : ∃ idx0 : Fin n, a idx0 ≠ 0)
    (hRon : ∀ j : Fin m, (0 : F) < Ron j)
    (hD : ∀ j : Fin m, (0 : F) < D j)
    (hi_charge : ∀ j : Fin m, (D j / 2) * (i1 j + i2 j) = b j * I_out)
    (hRssl : (0 : F) < R_ssl)
    (hRfsl : (0 : F) < R_fsl) :
    sq I_out * m142_rFSL b Ron D ≤
      finSum m (fun j => (D j / 2) * (Ron j * (sq (i1 j) + sq (i2 j)))) ∧
    R_ssl < m142_rOutSubstep R_ssl R_fsl (k + 1) ∧
    R_fsl < m142_rOutSubstep R_ssl R_fsl (k + 1) ∧
    m142_rOutSubstep R_ssl R_fsl (k + 1) ≤ R_ssl + R_fsl ∧
    m142_rSSL (finSum n (fun idx => sq (a idx) / C idx) / R_fsl) a C = R_fsl := by
  have hSwBound :
      sq I_out * m142_rFSL b Ron D ≤
        finSum m (fun j => (D j / 2) * (Ron j * (sq (i1 j) + sq (i2 j)))) := by
    dsimp only [m142_rFSL]
    rw [mul_finSum m (sq I_out)]
    apply hyst_sub_nonneg_iff.mp
    rw [← finSum_sub]
    apply finSum_nonneg m
    intro j
    have hDjNe : D j ≠ 0 := ne_of_gt (hD j)
    have hTwoSq : 2 * (sq (i1 j) + sq (i2 j)) = sq (i1 j + i2 j) + sq (i1 j - i2 j) := by
      have hL11 := m142_lagrange_two_squares (1 : F) 1 (i1 j) (i2 j)
      show (1 + 1) * (sq (i1 j) + sq (i2 j)) = sq (i1 j + i2 j) + sq (i1 j - i2 j)
      rw [one_mul, one_mul, one_mul, one_mul, one_mul, one_mul] at hL11
      exact hL11
    have hSumI : i1 j + i2 j = (2 * (b j * I_out)) / D j := by
      apply (eq_div_iff_mul_eq hDjNe).mpr
      calc
        D j * (i1 j + i2 j)
          = 2 * ((D j / 2) * (i1 j + i2 j)) := by
              rw [← mul_assoc 2 (D j / 2) _, mul_comm 2 (D j / 2), div_mul_cancel (D j) two_ne_zero]
        _ = 2 * (b j * I_out) := by rw [hi_charge j]
    have hDiffJ :
        (D j / 2) * (Ron j * (sq (i1 j) + sq (i2 j))) -
          sq I_out * ((sq (b j) * Ron j) / D j) =
          ((D j * Ron j) * sq (i1 j - i2 j)) / 4 := by
      have hFirst :
          (D j / 2) * (Ron j * (sq (i1 j) + sq (i2 j))) =
            ((D j * Ron j) * (2 * (sq (i1 j) + sq (i2 j)))) / 4 := by
        apply Eq.symm
        apply m142_div_eq_of_mul_eq four_ne_zero
        have h4 : (4 : F) = 2 * 2 := by
          show (1 + 1) + (1 + 1) = (1 + 1) * (1 + 1)
          rw [mul_add, mul_one]
        rw [h4]
        calc
          (2 * 2) * ((D j / 2) * (Ron j * (sq (i1 j) + sq (i2 j))))
            = (2 * (D j / 2)) * (2 * (Ron j * (sq (i1 j) + sq (i2 j)))) := by
                rw [mul_mul_mul_comm]
          _ = D j * (Ron j * (2 * (sq (i1 j) + sq (i2 j)))) := by
                rw [mul_div_cancel_left (D j) two_ne_zero,
                    ← mul_assoc 2 (Ron j) _, mul_comm 2 (Ron j), mul_assoc (Ron j) 2 _]
          _ = (D j * Ron j) * (2 * (sq (i1 j) + sq (i2 j))) :=
                (mul_assoc (D j) (Ron j) _).symm
      rw [hFirst, hTwoSq, mul_add (D j * Ron j), m142_add_div]
      have hMeanTerm :
          ((D j * Ron j) * sq (i1 j + i2 j)) / 4 =
            sq I_out * ((sq (b j) * Ron j) / D j) := by
        rw [hSumI, m142_sq_div _ hDjNe, m142_sq_mul 2 (b j * I_out), m142_sq_mul (b j) I_out]
        let Q : F := sq (b j) * sq I_out
        change ((D j * Ron j) * ((sq (2 : F) * Q) / sq (D j))) / 4 =
          sq I_out * ((sq (b j) * Ron j) / D j)
        have hSq2 : sq (2 : F) = 4 := by
          dsimp only [sq]
          show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
          rw [mul_add, mul_one]
        have hSqD : sq (D j) = D j * D j := rfl
        rw [hSq2]
        apply m142_div_eq_of_mul_eq four_ne_zero
        apply eq_of_mul_right_cancel hDjNe
        calc
          (4 * (sq I_out * ((sq (b j) * Ron j) / D j))) * D j
            = 4 * (sq I_out * (((sq (b j) * Ron j) / D j) * D j)) := by
                rw [mul_assoc, mul_assoc (sq I_out)]
          _ = 4 * (sq I_out * (sq (b j) * Ron j)) := by
                rw [div_mul_cancel _ hDjNe]
          _ = (4 * Q) * Ron j := by
                dsimp only [Q]
                rw [← mul_assoc (sq I_out) (sq (b j)) (Ron j),
                    mul_comm (sq I_out) (sq (b j)),
                    ← mul_assoc 4 (sq (b j) * sq I_out) (Ron j)]
          _ = (sq (D j) * ((4 * Q) / sq (D j))) * Ron j := by
                have hSqDNe : sq (D j) ≠ 0 := by
                  rw [hSqD]
                  exact mul_ne_zero hDjNe hDjNe
                rw [mul_div_cancel_left (4 * Q) hSqDNe]
          _ = ((D j * Ron j) * ((4 * Q) / sq (D j))) * D j := by
                let W : F := (4 * Q) / sq (D j)
                change (sq (D j) * W) * Ron j = ((D j * Ron j) * W) * D j
                calc
                  (sq (D j) * W) * Ron j
                    = ((D j * D j) * W) * Ron j := by rw [hSqD]
                  _ = (D j * (D j * W)) * Ron j := by rw [mul_assoc (D j) (D j) W]
                  _ = D j * ((D j * W) * Ron j) := mul_assoc (D j) (D j * W) (Ron j)
                  _ = D j * (D j * (W * Ron j)) := by rw [mul_assoc (D j) W (Ron j)]
                  _ = D j * (D j * (Ron j * W)) := by rw [mul_comm W (Ron j)]
                  _ = D j * ((D j * Ron j) * W) := by rw [← mul_assoc (D j) (Ron j) W]
                  _ = ((D j * Ron j) * W) * D j := mul_comm (D j) ((D j * Ron j) * W)
      rw [hMeanTerm, add_comm, add_sub_cancel]
    rw [hDiffJ]
    exact m142_div_nonneg
      (mul_nonneg (le_of_lt (OrderedField.mul_pos (hD j) (hRon j))) (sq_nonneg _))
      four_pos

  let K : Nat := k + 1
  have hKPos : (0 : F) < m142_natF K := m142_natF_succ_pos k
  have hKNe : (m142_natF K : F) ≠ 0 := ne_of_gt hKPos
  let u : F := (2 * R_ssl) / R_fsl
  have huPos : (0 : F) < u := div_pos (OrderedField.mul_pos two_pos hRssl) hRfsl
  let z : F := (2 * R_ssl) / (m142_natF K * R_fsl)
  have hzPos : (0 : F) < z :=
    div_pos (OrderedField.mul_pos two_pos hRssl) (OrderedField.mul_pos hKPos hRfsl)
  have hKz : m142_natF K * z = u := by
    dsimp only [z, u]
    apply (eq_div_iff_mul_eq (ne_of_gt hRfsl)).mpr
    calc
      R_fsl * (m142_natF K * ((2 * R_ssl) / (m142_natF K * R_fsl)))
        = (m142_natF K * R_fsl) * ((2 * R_ssl) / (m142_natF K * R_fsl)) := by
            rw [← mul_assoc, mul_comm R_fsl (m142_natF K)]
      _ = 2 * R_ssl := mul_div_cancel_left _ (mul_ne_zero hKNe (ne_of_gt hRfsl))

  let P : F := m142_powF (1 + z) K
  have h1pzPos : (0 : F) < 1 + z := add_pos OrderedField.zero_lt_one hzPos
  have hP_ge : 1 + u ≤ P := by
    dsimp only [P]
    rw [← hKz]
    exact m142_bernoulli_powF hzPos K
  have h1_lt_1pu : (1 : F) < 1 + u := by
    have h := OrderedField.add_lt_add_left huPos 1
    rw [add_zero] at h
    exact h
  have h1_lt_P : (1 : F) < P := m142_lt_of_lt_of_le h1_lt_1pu hP_ge
  have hPPos : (0 : F) < P := OrderedField.lt_trans OrderedField.zero_lt_one h1_lt_P
  have hPm1Pos : (0 : F) < P - 1 := sub_pos_of_lt h1_lt_P

  let alpha : F := m142_alphaSubstep R_ssl R_fsl K
  have hAlphaEq : alpha = 1 / P := by
    dsimp only [alpha, m142_alphaSubstep, P, z]
    exact m142_powF_inv (ne_of_gt h1pzPos) K

  have hRatioP : (1 + alpha) / (1 - alpha) = 1 + 2 / (P - 1) := by
    rw [hAlphaEq]
    have hNum : 1 + 1 / P = (P + 1) / P := by
      apply (eq_div_iff_mul_eq (ne_of_gt hPPos)).mpr
      rw [mul_add, mul_one, mul_div_cancel_left 1 (ne_of_gt hPPos)]
    have hDen : 1 - 1 / P = (P - 1) / P := by
      apply (eq_div_iff_mul_eq (ne_of_gt hPPos)).mpr
      rw [mul_sub, mul_one, mul_div_cancel_left 1 (ne_of_gt hPPos)]
    rw [hNum, hDen, m142_div_same_den (P + 1) (ne_of_gt hPm1Pos) (ne_of_gt hPPos)]
    apply m142_div_eq_of_mul_eq (ne_of_gt hPm1Pos)
    rw [mul_add, mul_one, mul_div_cancel_left 2 (ne_of_gt hPm1Pos)]
    show (P - 1) + (1 + 1) = P + 1
    rw [← add_assoc (P - 1) 1 1, sub_add_cancel]

  have hGtRssl : R_ssl < m142_rOutSubstep R_ssl R_fsl K := by
    dsimp only [m142_rOutSubstep]
    change R_ssl < R_ssl * ((1 + alpha) / (1 - alpha))
    rw [hRatioP, mul_add, mul_one]
    have hExtraPos : (0 : F) < R_ssl * (2 / (P - 1)) :=
      OrderedField.mul_pos hRssl (div_pos two_pos hPm1Pos)
    have h := OrderedField.add_lt_add_left hExtraPos R_ssl
    rw [add_zero] at h
    exact h

  have hLeSum : m142_rOutSubstep R_ssl R_fsl K ≤ R_ssl + R_fsl := by
    dsimp only [m142_rOutSubstep]
    change R_ssl * ((1 + alpha) / (1 - alpha)) ≤ R_ssl + R_fsl
    rw [hRatioP, mul_add, mul_one]
    apply hyst_add_le_add (le_refl R_ssl)
    have hu_le_Pm1 : u ≤ P - 1 := by
      apply hyst_sub_nonneg_iff.mp
      have hSub : (P - 1) - u = P - (1 + u) := m142_sub_sub_eq_sub_add P 1 u
      rw [hSub]
      exact hyst_sub_nonneg_iff.mpr hP_ge
    have hInvLe : 2 / (P - 1) ≤ 2 / u := by
      apply hyst_sub_nonneg_iff.mp
      have hFrac :
          2 / u - 2 / (P - 1) = (2 * ((P - 1) - u)) / (u * (P - 1)) := by
        apply (eq_div_iff_mul_eq (mul_ne_zero (ne_of_gt huPos) (ne_of_gt hPm1Pos))).mpr
        rw [mul_sub (u * (P - 1)) (2 / u) (2 / (P - 1))]
        have h1 : (u * (P - 1)) * (2 / u) = 2 * (P - 1) := by
          rw [mul_comm u (P - 1), mul_assoc, mul_div_cancel_left 2 (ne_of_gt huPos), mul_comm]
        have h2 : (u * (P - 1)) * (2 / (P - 1)) = 2 * u := by
          rw [mul_assoc, mul_div_cancel_left 2 (ne_of_gt hPm1Pos), mul_comm]
        rw [h1, h2, ← mul_sub 2 (P - 1) u]
      rw [hFrac]
      exact m142_div_nonneg
        (mul_nonneg (le_of_lt two_pos) (hyst_sub_nonneg_iff.mpr hu_le_Pm1))
        (OrderedField.mul_pos huPos hPm1Pos)
    have hMulR := m142_mul_le_mul_of_nonneg_left hInvLe (le_of_lt hRssl)
    have hR2u : R_ssl * (2 / u) = R_fsl := by
      dsimp only [u]
      rw [m142_div_div_flip 2 (ne_of_gt (OrderedField.mul_pos two_pos hRssl)) (ne_of_gt hRfsl)]
      rw [m142_mul_div_assoc, mul_comm R_ssl (2 * R_fsl), mul_assoc 2 R_fsl R_ssl,
          mul_comm R_fsl R_ssl, ← mul_assoc 2 R_ssl R_fsl, mul_comm (2 * R_ssl) R_fsl,
          mul_div_cancel_right R_fsl (ne_of_gt (OrderedField.mul_pos two_pos hRssl))]
    rw [hR2u] at hMulR
    exact hMulR

  have hGtRfsl : R_fsl < m142_rOutSubstep R_ssl R_fsl K := by
    cases OrderedField.lt_trichotomy u 2 with
    | inr h_ge2 =>
        have hRfsl_le_Rssl : R_fsl ≤ R_ssl := by
          have h2_le_u : (2 : F) ≤ u := by
            cases h_ge2 with
            | inl heq =>
                rw [heq]
                exact le_refl 2
            | inr hgt => exact le_of_lt hgt
          have hm1 := m142_mul_le_mul_of_nonneg_right h2_le_u (le_of_lt hRfsl)
          dsimp only [u] at hm1
          rw [div_mul_cancel (2 * R_ssl) (ne_of_gt hRfsl)] at hm1
          have hm2 := m142_mul_le_mul_of_nonneg_left hm1
            (le_of_lt (inv_pos two_pos))
          rw [← mul_assoc (inv 2) 2 R_fsl, ← mul_assoc (inv 2) 2 R_ssl,
              inv_mul_cancel two_ne_zero, one_mul, one_mul] at hm2
          exact hm2
        exact m142_lt_of_le_of_lt hRfsl_le_Rssl hGtRssl
    | inl hu_lt2 =>
        let y : F := z / 2
        have hyPos : (0 : F) < y := div_pos hzPos two_pos
        have h2y : 2 * y = z := mul_div_cancel_left z two_ne_zero
        have hKy : m142_natF K * y = u / 2 := by
          dsimp only [y]
          rw [m142_mul_div_assoc, hKz]
        have hKy_lt1 : m142_natF K * y < 1 := by
          rw [hKy]
          have h := mul_lt_mul_of_pos_right hu_lt2 (inv_pos two_pos)
          rw [← div_eq_mul_inv u 2, mul_inv_cancel two_ne_zero] at h
          exact h
        have hy_lt1 : y < 1 := by
          have hk_nn : (0 : F) ≤ m142_natF k := by
            cases k with
            | zero => exact le_refl 0
            | succ r => exact le_of_lt (m142_natF_succ_pos r)
          have hle : y ≤ m142_natF K * y := by
            show y ≤ (m142_natF k + 1) * y
            rw [add_mul, one_mul]
            apply hyst_sub_nonneg_iff.mp
            rw [add_sub_cancel]
            exact mul_nonneg hk_nn (le_of_lt hyPos)
          exact m142_lt_of_le_of_lt hle hKy_lt1
        have h1myPos : (0 : F) < 1 - y := sub_pos_of_lt hy_lt1
        have hBaseLt : 1 + z < (1 + y) / (1 - y) := by
          rw [← h2y]
          have hProdLt : (1 - y) * (1 + 2 * y) < 1 + y := by
            have hExp : (1 - y) * (1 + 2 * y) = (1 + y) - 2 * sq y := by
              dsimp only [sq]
              show (1 - y) * (1 + (1 + 1) * y) = (1 + y) - (1 + 1) * (y * y)
              rw [add_mul 1 1 y, one_mul, add_mul 1 1 (y * y), one_mul]
              rw [sub_mul, one_mul, mul_add y 1 (y + y), mul_one, mul_add y y y]
              rw [sub_eq_add_neg (1 + (y + y)) (y + (y * y + y * y)), neg_add]
              rw [add_assoc 1 (y + y) (-y + -(y * y + y * y))]
              rw [← add_assoc (y + y) (-y) (-(y * y + y * y))]
              rw [add_assoc y y (-y), add_neg_cancel, add_zero]
              rw [← add_assoc 1 y (-(y * y + y * y)), ← sub_eq_add_neg]
            rw [hExp]
            apply lt_of_sub_pos
            rw [sub_eq_add_neg (1 + y) ((1 + y) - 2 * sq y), neg_sub,
                add_comm (1 + y) _, sub_add_cancel]
            exact OrderedField.mul_pos two_pos (sq_pos_of_ne_zero (ne_of_gt hyPos))
          have hDiv := mul_lt_mul_of_pos_right hProdLt (inv_pos h1myPos)
          rw [mul_comm (1 - y) (1 + 2 * y), mul_assoc (1 + 2 * y) (1 - y) (inv (1 - y)),
              mul_inv_cancel (ne_of_gt h1myPos), mul_one, ← div_eq_mul_inv (1 + y) (1 - y)] at hDiv
          exact hDiv
        have hPowLt : P < m142_powF ((1 + y) / (1 - y)) K :=
          m142_powF_strict_mono_succ h1pzPos hBaseLt k
        have hCay := m142_cayley_powF_le hyPos K hKy_lt1
        have hP_lt_frac : P < (1 + u / 2) / (1 - u / 2) := by
          rw [hKy] at hCay
          exact m142_lt_of_lt_of_le hPowLt hCay
        have h1mu2Pos : (0 : F) < 1 - u / 2 := by
          rw [← hKy]
          exact sub_pos_of_lt hKy_lt1
        have hPm1_lt : P - 1 < u / (1 - u / 2) := by
          have hSub : (1 + u / 2) / (1 - u / 2) - 1 = u / (1 - u / 2) := by
            apply (eq_div_iff_mul_eq (ne_of_gt h1mu2Pos)).mpr
            rw [mul_sub, mul_one, mul_div_cancel_left _ (ne_of_gt h1mu2Pos)]
            rw [sub_eq_add_neg (1 + u / 2) (1 - u / 2), sub_eq_add_neg 1 (u / 2),
                neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add]
            calc
              u / 2 + u / 2 = (1 + 1) * (u / 2) := by rw [add_mul, one_mul]
              _ = u := mul_div_cancel_left u two_ne_zero
          rw [← hSub]
          have h := OrderedField.add_lt_add_left hP_lt_frac (-1)
          rw [add_comm (-1) P, ← sub_eq_add_neg,
              add_comm (-1) ((1 + u / 2) / (1 - u / 2)), ← sub_eq_add_neg] at h
          exact h
        have h2div_gt : 2 / u < 1 + 2 / (P - 1) := by
          have hm1 := mul_lt_mul_of_pos_right hPm1_lt h1mu2Pos
          rw [div_mul_cancel u (ne_of_gt h1mu2Pos)] at hm1
          have hm2 := mul_lt_mul_of_pos_left hm1 two_pos
          have hExpand2 : 2 * ((P - 1) * (1 - u / 2)) = 2 * (P - 1) - (P - 1) * u := by
            rw [mul_sub (P - 1) 1 (u / 2), mul_one, mul_sub 2 (P - 1) _]
            rw [← mul_assoc 2 (P - 1) (u / 2), mul_comm 2 (P - 1),
                mul_assoc (P - 1) 2 (u / 2), mul_div_cancel_left u two_ne_zero]
          rw [hExpand2] at hm2
          have hm3 := OrderedField.add_lt_add_left hm2 ((P - 1) * u)
          rw [add_comm ((P - 1) * u) (2 * (P - 1) - (P - 1) * u), sub_add_cancel] at hm3
          have hRhsU : (P - 1) * u + 2 * u = ((P - 1) + 2) * u := (add_mul (P - 1) 2 u).symm
          rw [hRhsU] at hm3
          have hDivBoth := mul_lt_mul_of_pos_right hm3
            (inv_pos (OrderedField.mul_pos huPos hPm1Pos))
          have hL_simp :
              (2 * (P - 1)) * inv (u * (P - 1)) = 2 / u := by
            rw [← div_eq_mul_inv]
            apply m142_div_eq_of_mul_eq (mul_ne_zero (ne_of_gt huPos) (ne_of_gt hPm1Pos))
            calc
              (u * (P - 1)) * (2 / u)
                = (P - 1) * (u * (2 / u)) := by rw [mul_comm u (P - 1), mul_assoc]
              _ = 2 * (P - 1) := by rw [mul_div_cancel_left 2 (ne_of_gt huPos), mul_comm]
          have hR_simp :
              (((P - 1) + 2) * u) * inv (u * (P - 1)) = 1 + 2 / (P - 1) := by
            rw [← div_eq_mul_inv]
            apply m142_div_eq_of_mul_eq (mul_ne_zero (ne_of_gt huPos) (ne_of_gt hPm1Pos))
            rw [mul_add, mul_one]
            have hSub2 : (u * (P - 1)) * (2 / (P - 1)) = 2 * u := by
              rw [mul_assoc, mul_div_cancel_left 2 (ne_of_gt hPm1Pos), mul_comm]
            rw [hSub2, mul_comm u (P - 1), ← add_mul (P - 1) 2 u]
          rw [hL_simp, hR_simp] at hDivBoth
          exact hDivBoth
        dsimp only [m142_rOutSubstep]
        change R_fsl < R_ssl * ((1 + alpha) / (1 - alpha))
        rw [hRatioP]
        have hMulR := mul_lt_mul_of_pos_left h2div_gt hRssl
        have hR2u : R_ssl * (2 / u) = R_fsl := by
          dsimp only [u]
          rw [m142_div_div_flip 2 (ne_of_gt (OrderedField.mul_pos two_pos hRssl)) (ne_of_gt hRfsl)]
          rw [m142_mul_div_assoc, mul_comm R_ssl (2 * R_fsl), mul_assoc 2 R_fsl R_ssl,
              mul_comm R_fsl R_ssl, ← mul_assoc 2 R_ssl R_fsl, mul_comm (2 * R_ssl) R_fsl,
              mul_div_cancel_right R_fsl (ne_of_gt (OrderedField.mul_pos two_pos hRssl))]
        rw [hR2u] at hMulR
        exact hMulR

  have hSumPos : (0 : F) < finSum n (fun idx => sq (a idx) / C idx) := by
    cases ha_pos with
    | intro idx0 ha0 =>
        exact finSum_pos_of_pos_at n _
          (fun idx => m142_div_nonneg (sq_nonneg (a idx)) (hC idx))
          idx0
          (div_pos (sq_pos_of_ne_zero ha0) (hC idx0))
  have hCorner :
      m142_rSSL (finSum n (fun idx => sq (a idx) / C idx) / R_fsl) a C = R_fsl := by
    dsimp only [m142_rSSL]
    rw [m142_div_div_flip 1 (ne_of_gt hSumPos) (ne_of_gt hRfsl), one_mul]
    rw [div_mul_cancel R_fsl (ne_of_gt hSumPos)]

  exact ⟨hSwBound, hGtRssl, hGtRfsl, hLeSum, hCorner⟩

-- ============================================================================
-- PUBLIC THEOREM 12: RATIONAL 4X CHARGE-PUMP HARDWARE MASTER WITNESS (PACK 32)
-- ============================================================================

/-- **Theorem 12 (`m142_rational_4x_charge_pump_master_witness`)**:
    Exact rational hardware master witness over any `OrderedField F` matching `ngspice-39`
    SPICE Pack 32 (`V_in = 5/2 V = 2.5 V`, `N = 3` (`4x` step-up), `I_out = 1/2 mA`,
    `f_sw = 100 kHz`, `C_tot = 3/10 uF = 300 nF`, so `f_sw * C_tot = 30 mA/V`):
    - Unloaded voltage `4 * V_in = 10 V`, input current `4 * I_out = 2 mA`,
    - 3-stage Dickson (`3 x 100 nF`): `R_SSL = 3/10 kOhm` (`300 Ohm`), `V_out = 197/20 V` (`9.85 V`),
    - 3-stage Uniform CW (`C_tot = 300 nF`): `R_SSL = 7/5 kOhm` (`1400 Ohm`), `V_out = 93/10 V` (`9.30 V`),
      droop ratio `14 / 3`,
    - 3-stage Cauchy-Schwarz `3:2:1` Tapered CW (`C_tot = 300 nF`): `R_SSL = 6/5 kOhm` (`1200 Ohm`),
      `V_out = 47/5 V` (`9.40 V`), speedup `7 / 6` vs uniform CW and exact `4x` topological gap vs Dickson. -/
theorem m142_rational_4x_charge_pump_master_witness
    {F : Type u} [OrderedField F] :
    let V_in : F := m142_natF 5 / m142_natF 2
    let I_out : F := m142_natF 1 / m142_natF 2
    let f_sw : F := m142_natF 100
    let C_tot : F := m142_natF 3 / m142_natF 10
    let C_cw_opt := m142_vec3
      ((m142_natF 1 * C_tot) / m142_natF 6)
      ((m142_natF 2 * C_tot) / m142_natF 6)
      ((m142_natF 3 * C_tot) / m142_natF 6)
    let R_dick := m142_rSSL f_sw (m142_dicksonWeight 3) (m142_uniformCap 3 C_tot)
    let R_cw_unif := m142_rSSL f_sw (m142_cwWeight 3) (m142_uniformCap 3 C_tot)
    let R_cw_opt := m142_rSSL f_sw (m142_cwWeight 3) C_cw_opt
    m142_natF 4 * V_in = m142_natF 10 ∧
    m142_natF 4 * I_out = m142_natF 2 ∧
    R_dick = m142_natF 3 / m142_natF 10 ∧
    R_cw_unif = m142_natF 7 / m142_natF 5 ∧
    R_cw_opt = m142_natF 6 / m142_natF 5 ∧
    m142_natF 4 * V_in - R_dick * I_out =
      (m142_natF 10 * m142_natF 19 + m142_natF 7) / m142_natF 20 ∧
    m142_natF 4 * V_in - R_cw_unif * I_out =
      (m142_natF 10 * m142_natF 9 + m142_natF 3) / m142_natF 10 ∧
    m142_natF 4 * V_in - R_cw_opt * I_out = m142_natF 47 / m142_natF 5 ∧
    R_cw_unif / R_dick = m142_natF 14 / m142_natF 3 ∧
    R_cw_unif / R_cw_opt = m142_natF 7 / m142_natF 6 ∧
    m142_natF 4 * R_dick = R_cw_opt := by
  let V_in : F := m142_natF 5 / m142_natF 2
  let I_out : F := m142_natF 1 / m142_natF 2
  let f_sw : F := m142_natF 100
  let C_tot : F := m142_natF 3 / m142_natF 10
  let C_cw_opt := m142_vec3
    ((m142_natF 1 * C_tot) / m142_natF 6)
    ((m142_natF 2 * C_tot) / m142_natF 6)
    ((m142_natF 3 * C_tot) / m142_natF 6)

  have h2Pos : (0 : F) < m142_natF 2 := m142_natF_succ_pos 1
  have h3Pos : (0 : F) < m142_natF 3 := m142_natF_succ_pos 2
  have h5Pos : (0 : F) < m142_natF 5 := m142_natF_succ_pos 4
  have h6Pos : (0 : F) < m142_natF 6 := m142_natF_succ_pos 5
  have h10Pos : (0 : F) < m142_natF 10 := m142_natF_succ_pos 9
  have h20Pos : (0 : F) < m142_natF 20 := m142_natF_succ_pos 19
  have h30Pos : (0 : F) < m142_natF 30 := m142_natF_succ_pos 29
  have h100Pos : (0 : F) < m142_natF 100 := m142_natF_succ_pos 99
  have h2Ne : (m142_natF 2 : F) ≠ 0 := ne_of_gt h2Pos
  have h5Ne : (m142_natF 5 : F) ≠ 0 := ne_of_gt h5Pos
  have h6Ne : (m142_natF 6 : F) ≠ 0 := ne_of_gt h6Pos
  have h10Ne : (m142_natF 10 : F) ≠ 0 := ne_of_gt h10Pos
  have h20Ne : (m142_natF 20 : F) ≠ 0 := ne_of_gt h20Pos
  have h30Ne : (m142_natF 30 : F) ≠ 0 := ne_of_gt h30Pos
  have hCtotPos : (0 : F) < C_tot := div_pos h3Pos h10Pos

  have hfC : f_sw * C_tot = m142_natF 30 := by
    dsimp only [f_sw, C_tot]
    rw [m142_mul_div_assoc]
    apply m142_div_eq_of_mul_eq h10Ne
    rw [← m142_natF_mul 10 30, ← m142_natF_mul 100 3]

  have hUnloaded : m142_natF 4 * V_in = m142_natF 10 := by
    dsimp only [V_in]
    rw [m142_mul_div_assoc]
    apply m142_div_eq_of_mul_eq h2Ne
    rw [← m142_natF_mul 2 10, ← m142_natF_mul 4 5]

  have hIin : m142_natF 4 * I_out = m142_natF 2 := by
    dsimp only [I_out]
    rw [m142_mul_div_assoc]
    apply m142_div_eq_of_mul_eq h2Ne
    rw [← m142_natF_mul 2 2, ← m142_natF_mul 4 1]

  have hThm8 := m142_cubic_cw_vs_linear_dickson_ssl_impedance_dominance (F := F) 0 h100Pos hCtotPos hCtotPos

  have hOptBudget : finSum 3 C_cw_opt = C_tot := by
    dsimp only [C_cw_opt]
    rw [m142_finSum_vec3, ← m142_add_div, ← m142_add_div,
        ← add_mul, ← add_mul, ← m142_natF_add 1 2, ← m142_natF_add 3 3]
    have h6eq : (m142_natF (3 + 3) : F) = m142_natF 6 := rfl
    rw [h6eq, mul_comm (m142_natF 6) C_tot, mul_div_cancel_right C_tot h6Ne]

  have hOptPos : ∀ k : Fin 3, (0 : F) < C_cw_opt k := by
    intro k
    cases lt_or_eq_of_lt_succ k.isLt with
    | inl hlt2 =>
        cases lt_or_eq_of_lt_succ hlt2 with
        | inl hlt1 =>
            cases lt_or_eq_of_lt_succ hlt1 with
            | inl hlt0 => exact False.elim (not_lt_zero hlt0)
            | inr heq0 =>
                have hk0 : k = castSuccFin (castSuccFin (lastFin 0)) := fin_eq_of_val_eq heq0
                rw [hk0]
                exact div_pos (OrderedField.mul_pos (m142_natF_succ_pos 0) hCtotPos) h6Pos
        | inr heq1 =>
            have hk1 : k = castSuccFin (lastFin 1) := fin_eq_of_val_eq heq1
            rw [hk1]
            exact div_pos (OrderedField.mul_pos (m142_natF_succ_pos 1) hCtotPos) h6Pos
    | inr heq2 =>
        have hk2 : k = lastFin 2 := fin_eq_of_val_eq heq2
        rw [hk2]
        exact div_pos (OrderedField.mul_pos (m142_natF_succ_pos 2) hCtotPos) h6Pos

  have hThm10 := m142_cauchy_schwarz_optimal_capacitor_die_area_tapering
    (m142_cwWeight 3) C_cw_opt h100Pos
    (fun k => m142_natF_succ_pos k.val)
    hOptPos hOptBudget C_cw_opt hOptPos hOptBudget

  have hRdick :
      m142_rSSL f_sw (m142_dicksonWeight 3) (m142_uniformCap 3 C_tot) =
        m142_natF 3 / m142_natF 10 := by
    rw [hThm8.2.2.2.1, hfC]
    apply m142_div_eq_of_mul_eq h30Ne
    apply eq_of_mul_right_cancel h10Ne
    calc
      (m142_natF 30 * (m142_natF 3 / m142_natF 10)) * m142_natF 10
        = m142_natF 30 * ((m142_natF 3 / m142_natF 10) * m142_natF 10) := by rw [mul_assoc]
      _ = m142_natF 30 * m142_natF 3 := by rw [div_mul_cancel _ h10Ne]
      _ = m142_natF 9 * m142_natF 10 := by rw [← m142_natF_mul 30 3, ← m142_natF_mul 9 10]

  have hRcwUnif :
      m142_rSSL f_sw (m142_cwWeight 3) (m142_uniformCap 3 C_tot) =
        m142_natF 7 / m142_natF 5 := by
    rw [hThm8.2.2.1, hfC]
    apply m142_div_eq_of_mul_eq h30Ne
    apply eq_of_mul_right_cancel h5Ne
    calc
      (m142_natF 30 * (m142_natF 7 / m142_natF 5)) * m142_natF 5
        = m142_natF 30 * ((m142_natF 7 / m142_natF 5) * m142_natF 5) := by rw [mul_assoc]
      _ = m142_natF 30 * m142_natF 7 := by rw [div_mul_cancel _ h5Ne]
      _ = m142_natF 42 * m142_natF 5 := by rw [← m142_natF_mul 30 7, ← m142_natF_mul 42 5]

  have hRcwOpt :
      m142_rSSL f_sw (m142_cwWeight 3) C_cw_opt =
        m142_natF 6 / m142_natF 5 := by
    rw [hThm10.2.2.1, hfC]
    apply m142_div_eq_of_mul_eq h30Ne
    apply eq_of_mul_right_cancel h5Ne
    calc
      (m142_natF 30 * (m142_natF 6 / m142_natF 5)) * m142_natF 5
        = m142_natF 30 * ((m142_natF 6 / m142_natF 5) * m142_natF 5) := by rw [mul_assoc]
      _ = m142_natF 30 * m142_natF 6 := by rw [div_mul_cancel _ h5Ne]
      _ = m142_natF 36 * m142_natF 5 := by rw [← m142_natF_mul 30 6, ← m142_natF_mul 36 5]

  have hVdick :
      m142_natF 4 * V_in -
        m142_rSSL f_sw (m142_dicksonWeight 3) (m142_uniformCap 3 C_tot) * I_out =
        (m142_natF 10 * m142_natF 19 + m142_natF 7) / m142_natF 20 := by
    rw [hUnloaded, hRdick]
    dsimp only [I_out]
    rw [m142_div_mul_div (m142_natF 3) (m142_natF 1) h10Ne h2Ne]
    rw [← m142_natF_mul 3 1, ← m142_natF_mul 10 2]
    have h20eq : (m142_natF (10 * 2) : F) = m142_natF 20 := rfl
    have h3eq : (m142_natF (3 * 1) : F) = m142_natF 3 := rfl
    rw [h20eq, h3eq]
    apply (eq_div_iff_mul_eq h20Ne).mpr
    rw [mul_sub, mul_div_cancel_left _ h20Ne]
    rw [← m142_natF_mul 20 10, ← m142_natF_mul 10 19, ← m142_natF_add (10 * 19) 7]
    have hSplit200 : (m142_natF (20 * 10) : F) = m142_natF (10 * 19 + 7) + m142_natF 3 :=
      m142_natF_add 197 3
    rw [hSplit200, add_sub_cancel]

  have hVcwUnif :
      m142_natF 4 * V_in -
        m142_rSSL f_sw (m142_cwWeight 3) (m142_uniformCap 3 C_tot) * I_out =
        (m142_natF 10 * m142_natF 9 + m142_natF 3) / m142_natF 10 := by
    rw [hUnloaded, hRcwUnif]
    dsimp only [I_out]
    rw [m142_div_mul_div (m142_natF 7) (m142_natF 1) h5Ne h2Ne]
    rw [← m142_natF_mul 7 1, ← m142_natF_mul 5 2]
    have h10eq : (m142_natF (5 * 2) : F) = m142_natF 10 := rfl
    have h7eq : (m142_natF (7 * 1) : F) = m142_natF 7 := rfl
    rw [h10eq, h7eq]
    apply (eq_div_iff_mul_eq h10Ne).mpr
    rw [mul_sub, mul_div_cancel_left _ h10Ne]
    rw [← m142_natF_mul 10 10, ← m142_natF_mul 10 9, ← m142_natF_add (10 * 9) 3]
    have hSplit100 : (m142_natF (10 * 10) : F) = m142_natF (10 * 9 + 3) + m142_natF 7 :=
      m142_natF_add 93 7
    rw [hSplit100, add_sub_cancel]

  have hVcwOpt :
      m142_natF 4 * V_in -
        m142_rSSL f_sw (m142_cwWeight 3) C_cw_opt * I_out =
        m142_natF 47 / m142_natF 5 := by
    rw [hUnloaded, hRcwOpt]
    dsimp only [I_out]
    rw [m142_div_mul_div (m142_natF 6) (m142_natF 1) h5Ne h2Ne]
    apply (eq_div_iff_mul_eq h5Ne).mpr
    rw [mul_sub]
    have hCanc5 :
        (m142_natF 5 : F) * ((m142_natF 6 * m142_natF 1) / (m142_natF 5 * m142_natF 2)) =
          m142_natF 3 := by
      apply eq_of_mul_right_cancel h2Ne
      calc
        (m142_natF 5 * ((m142_natF 6 * m142_natF 1) / (m142_natF 5 * m142_natF 2))) * m142_natF 2
          = (m142_natF 5 * m142_natF 2) *
            ((m142_natF 6 * m142_natF 1) / (m142_natF 5 * m142_natF 2)) := by
              rw [mul_comm _ (m142_natF 2), ← mul_assoc (m142_natF 2) (m142_natF 5) _,
                  mul_comm (m142_natF 2) (m142_natF 5)]
        _ = m142_natF 6 * m142_natF 1 :=
              mul_div_cancel_left _ (mul_ne_zero h5Ne h2Ne)
        _ = m142_natF 3 * m142_natF 2 := by rw [← m142_natF_mul 6 1, ← m142_natF_mul 3 2]
    rw [hCanc5, ← m142_natF_mul 5 10]
    have hSplit50 : (m142_natF (5 * 10) : F) = m142_natF 47 + m142_natF 3 :=
      m142_natF_add 47 3
    rw [hSplit50, add_sub_cancel]

  exact ⟨hUnloaded, hIin, hRdick, hRcwUnif, hRcwOpt,
         hVdick, hVcwUnif, hVcwOpt,
         hThm8.2.2.2.2.1, hThm10.2.2.2.1, hThm10.2.2.2.2.1⟩

end M142DicksonCockcroftImpedanceHierarchyModule
