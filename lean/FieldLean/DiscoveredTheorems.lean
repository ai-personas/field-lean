import FieldLean.Categorical

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-!
================================================================================
AUTO-DISCOVERED MULTI-SYSTEM THEOREMS (`FieldLean.DiscoveredTheorems`)
================================================================================
Generated from the live output of `field_lean_discovery --module FieldLean.Categorical`:
  - Pass 1 (OrderFreeLifter): 151 kernel-certified order-free `OrderedField` theorems
    (113 excluding structure field lemmas) automatically liftable to `[NonOrderedField K]`,
    `ComplexExt F`, `GF5`, and `m177_CommRingCore`.
  - Pass 2 (CategoricalComposer): 188 declarations touching categorical interfaces
    with composable `m177_CircuitGraphECat` / `m177_CircuitGraphHom` / cochain pullback chains.

All theorems below are proved constructively (`Init`-only, 0 `propext`, 0 `Quot.sound`,
0 `Classical.choice`, 0 `sorryAx`, 0 `simp`, 0 `funext`).
================================================================================
-/

section NoFHelpers

variable {K : Type u} [NonOrderedField K]

private theorem disc_nof_add_assoc (a b c : K) : (a + b) + c = a + (b + c) :=
  NonOrderedField.add_assoc a b c

private theorem disc_nof_add_comm (a b : K) : a + b = b + a :=
  NonOrderedField.add_comm a b

private theorem disc_nof_zero_add (a : K) : (0 : K) + a = a :=
  NonOrderedField.zero_add a

private theorem disc_nof_add_zero (a : K) : a + (0 : K) = a :=
  NonOrderedField.add_zero a

private theorem disc_nof_add_neg_cancel (a : K) : a + (-a) = (0 : K) :=
  NonOrderedField.add_neg_cancel a

private theorem disc_nof_neg_add_cancel (a : K) : (-a) + a = (0 : K) :=
  NonOrderedField.neg_add_cancel a

private theorem disc_nof_sub_def (a b : K) : a - b = a + (-b) :=
  NonOrderedField.sub_def a b

private theorem disc_nof_mul_assoc (a b c : K) : (a * b) * c = a * (b * c) :=
  NonOrderedField.mul_assoc a b c

private theorem disc_nof_mul_comm (a b : K) : a * b = b * a :=
  NonOrderedField.mul_comm a b

private theorem disc_nof_left_distrib (a b c : K) : a * (b + c) = a * b + a * c :=
  NonOrderedField.left_distrib a b c

private theorem disc_nof_right_distrib (a b c : K) : (a + b) * c = a * c + b * c :=
  NonOrderedField.right_distrib a b c

private theorem disc_nof_add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← disc_nof_add_assoc, ← disc_nof_add_assoc,
      disc_nof_neg_add_cancel, disc_nof_zero_add, disc_nof_zero_add] at h1
  exact h1

private theorem disc_nof_mul_zero (a : K) : a * (0 : K) = (0 : K) := by
  have h : a * (0 : K) + (0 : K) = a * (0 : K) + a * (0 : K) := by
    rw [disc_nof_add_zero, ← disc_nof_left_distrib, disc_nof_add_zero]
  exact (disc_nof_add_left_cancel h).symm

private theorem disc_nof_eq_neg_of_add_eq_zero {a b : K} (h : a + b = (0 : K)) : b = -a := by
  have h1 : (-a) + (a + b) = (-a) + (0 : K) := congrArg ((-a) + ·) h
  rw [← disc_nof_add_assoc, disc_nof_neg_add_cancel, disc_nof_zero_add, disc_nof_add_zero] at h1
  exact h1

private theorem disc_nof_neg_zero : (-(0 : K)) = (0 : K) := by
  have h : (0 : K) + (0 : K) = (0 : K) := disc_nof_add_zero (0 : K)
  exact (disc_nof_eq_neg_of_add_eq_zero h).symm

private theorem disc_nof_neg_add (a b : K) : -(a + b) = (-a) + (-b) := by
  apply Eq.symm
  apply disc_nof_eq_neg_of_add_eq_zero
  calc
    (a + b) + ((-a) + (-b)) = a + (b + ((-a) + (-b))) := disc_nof_add_assoc a b _
    _ = a + (((-a) + (-b)) + b) := by rw [disc_nof_add_comm b ((-a) + (-b))]
    _ = a + ((-a) + ((-b) + b)) := by rw [disc_nof_add_assoc (-a) (-b) b]
    _ = a + ((-a) + (0 : K)) := by rw [disc_nof_neg_add_cancel b]
    _ = a + (-a) := by rw [disc_nof_add_zero (-a)]
    _ = (0 : K) := disc_nof_add_neg_cancel a

private theorem disc_nof_mul_neg (a b : K) : a * (-b) = -(a * b) := by
  apply disc_nof_eq_neg_of_add_eq_zero
  rw [← disc_nof_left_distrib, disc_nof_add_neg_cancel, disc_nof_mul_zero]

private theorem disc_nof_neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [disc_nof_mul_comm (-a) b, disc_nof_mul_neg, disc_nof_mul_comm]

private theorem disc_nof_neg_neg (a : K) : -(-a) = a := by
  have h : (-a) + a = (0 : K) := disc_nof_neg_add_cancel a
  exact (disc_nof_eq_neg_of_add_eq_zero h).symm

private theorem disc_nof_neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [disc_nof_neg_mul, disc_nof_mul_neg, disc_nof_neg_neg]

private theorem disc_nof_mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [disc_nof_sub_def, disc_nof_left_distrib, disc_nof_mul_neg, ← disc_nof_sub_def]

private theorem disc_nof_sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [disc_nof_sub_def, disc_nof_right_distrib, disc_nof_neg_mul, ← disc_nof_sub_def]

private theorem disc_nof_add_add_add_comm (a b c d : K) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  calc
    (a + b) + (c + d) = a + (b + (c + d)) := disc_nof_add_assoc a b _
    _ = a + ((b + c) + d) := by rw [← disc_nof_add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [disc_nof_add_comm b c]
    _ = a + (c + (b + d)) := by rw [disc_nof_add_assoc c b d]
    _ = (a + c) + (b + d) := (disc_nof_add_assoc a c _).symm

private theorem disc_nof_finSum_congr {n : Nat} (f g : Fin n → K) (h : ∀ i, f i = g i) :
    m175_nof_finSum n f = m175_nof_finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [m175_nof_finSum]
    rw [ih (fun i => f (castSuccFin i)) (fun i => g (castSuccFin i)) (fun i => h (castSuccFin i)),
        h (lastFin k)]

private theorem disc_nof_finSum_zero (n : Nat) :
    m175_nof_finSum n (fun _ => (0 : K)) = (0 : K) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [m175_nof_finSum]
    rw [ih, disc_nof_add_zero]

/-! ### Pass 1 Lifted Theorems (`[NonOrderedField K]`) -/

/-- Discovered Lift 1 (from `finSum_add`): linearity of finite sums over any `NonOrderedField K`. -/
theorem disc_nof_finSum_add (n : Nat) (f g : Fin n → K) :
    m175_nof_finSum n (fun i => f i + g i) = m175_nof_finSum n f + m175_nof_finSum n g := by
  induction n with
  | zero => exact (disc_nof_add_zero (0 : K)).symm
  | succ k ih =>
    dsimp only [m175_nof_finSum]
    rw [ih (fun i => f (castSuccFin i)) (fun i => g (castSuccFin i)), disc_nof_add_add_add_comm]

/-- Discovered Lift 2 (from `finSum_neg`): negation commutes with finite sums over any `NonOrderedField K`. -/
theorem disc_nof_finSum_neg (n : Nat) (f : Fin n → K) :
    m175_nof_finSum n (fun i => -f i) = -m175_nof_finSum n f := by
  induction n with
  | zero => exact disc_nof_neg_zero.symm
  | succ k ih =>
    dsimp only [m175_nof_finSum]
    rw [ih (fun i => f (castSuccFin i)), disc_nof_neg_add]

/-- Discovered Lift 3 (from `finSum_sub`): subtraction commutes with finite sums over any `NonOrderedField K`. -/
theorem disc_nof_finSum_sub (n : Nat) (f g : Fin n → K) :
    m175_nof_finSum n (fun i => f i - g i) = m175_nof_finSum n f - m175_nof_finSum n g := by
  calc
    m175_nof_finSum n (fun i => f i - g i)
        = m175_nof_finSum n (fun i => f i + (-g i)) := by
            apply disc_nof_finSum_congr
            intro i; exact disc_nof_sub_def (f i) (g i)
    _ = m175_nof_finSum n f + m175_nof_finSum n (fun i => -g i) := disc_nof_finSum_add n f _
    _ = m175_nof_finSum n f + (-m175_nof_finSum n g) := by rw [disc_nof_finSum_neg]
    _ = m175_nof_finSum n f - m175_nof_finSum n g := (disc_nof_sub_def _ _).symm

/-- Discovered Lift 4 (from `mul_finSum`): left distributivity over finite sums over any `NonOrderedField K`. -/
theorem disc_nof_mul_finSum (c : K) (n : Nat) (f : Fin n → K) :
    c * m175_nof_finSum n f = m175_nof_finSum n (fun i => c * f i) := by
  induction n with
  | zero => exact disc_nof_mul_zero c
  | succ k ih =>
    dsimp only [m175_nof_finSum]
    rw [disc_nof_left_distrib, ih (fun i => f (castSuccFin i))]

/-- Discovered Lift 5 (from `finSum_comm`): Fubini double-sum exchange over any `NonOrderedField K`. -/
theorem disc_nof_finSum_comm (n m : Nat) (f : Fin n → Fin m → K) :
    m175_nof_finSum n (fun i => m175_nof_finSum m (fun j => f i j)) =
      m175_nof_finSum m (fun j => m175_nof_finSum n (fun i => f i j)) := by
  induction n with
  | zero =>
    dsimp only [m175_nof_finSum]
    exact (disc_nof_finSum_zero m).symm
  | succ k ih =>
    dsimp only [m175_nof_finSum]
    rw [ih (fun i j => f (castSuccFin i) j), ← disc_nof_finSum_add]

/-- Discovered Lift 6 (from `mul_ite_zero`): Kronecker-delta multiplication collapse over any `NonOrderedField K`. -/
theorem disc_nof_mul_ite_zero (a b : K) (p : Prop) [Decidable p] :
    a * (if p then b else (0 : K)) = if p then a * b else (0 : K) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos hp]
  · rw [if_neg hp, if_neg hp, disc_nof_mul_zero]

/-- Discovered Lift 7 (from `dot_sub_left`): inner-product subtraction linearity over any `NonOrderedField K`. -/
theorem disc_nof_dot_sub_left {n : Nat} (u v w : Fin n → K) :
    m175_nof_dot (fun i => u i - v i) w = m175_nof_dot u w - m175_nof_dot v w := by
  dsimp only [m175_nof_dot]
  calc
    m175_nof_finSum n (fun i => (u i - v i) * w i)
        = m175_nof_finSum n (fun i => u i * w i - v i * w i) := by
            apply disc_nof_finSum_congr
            intro i; exact disc_nof_sub_mul (u i) (v i) (w i)
    _ = m175_nof_finSum n (fun i => u i * w i) - m175_nof_finSum n (fun i => v i * w i) :=
          disc_nof_finSum_sub n _ _

/-- Discovered Lift 8 (from `sub_add_sub_comm`): abelian four-term difference rearrangement over `NonOrderedField K`. -/
theorem disc_nof_sub_add_sub_comm (a b c d : K) :
    (a - b) + (c - d) = (a + c) - (b + d) := by
  rw [disc_nof_sub_def a b, disc_nof_sub_def c d, disc_nof_sub_def (a + c) (b + d),
      disc_nof_add_add_add_comm, ← disc_nof_neg_add]

/-- Discovered Lift 9 (from `four_term_expand_ord`): four-term bilinear expansion over `NonOrderedField K`. -/
theorem disc_nof_four_term_expand (a b c d : K) :
    (a + b) * (c + d) = a * c + a * d + b * c + b * d := by
  calc
    (a + b) * (c + d) = a * (c + d) + b * (c + d) := disc_nof_right_distrib a b (c + d)
    _ = (a * c + a * d) + (b * c + b * d) := by
          rw [disc_nof_left_distrib a c d, disc_nof_left_distrib b c d]
    _ = ((a * c + a * d) + b * c) + b * d := (disc_nof_add_assoc _ _ _).symm

/-- Discovered Lift 10 (from `emergent_two_cap_charge_conservation`):
    two-capacitor charge conservation holds over any `NonOrderedField K` (order-free). -/
theorem disc_nof_two_cap_charge_conservation (dq1 dq2 iLoop : K)
    (h1 : dq1 = -iLoop) (h2 : dq2 = iLoop) :
    dq1 + dq2 = (0 : K) := by
  rw [h1, h2, disc_nof_neg_add_cancel]

/-- Discovered Lift 11 (from `emergent_two_cap_power_identity`):
    two-capacitor power exchange identity holds over any `NonOrderedField K`. -/
theorem disc_nof_two_cap_power_identity (v1 v2 dq1 dq2 iLoop : K)
    (h1 : dq1 = -iLoop) (h2 : dq2 = iLoop) :
    v1 * dq1 + v2 * dq2 = (v2 - v1) * iLoop := by
  rw [h1, h2, disc_nof_mul_neg, disc_nof_sub_mul, disc_nof_sub_def,
      disc_nof_add_comm (-(v1 * iLoop)) (v2 * iLoop)]

/-- Discovered Lift 12 (from `transformer_det_expand`):
    2×2 transformer determinant expansion holds over any `NonOrderedField K`. -/
theorem disc_nof_transformer_det_expand (a1 b1 c1 d1 a2 b2 c2 d2 : K) :
    (a1 * a2 + b1 * c2) * (c1 * b2 + d1 * d2) -
      (a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2) =
    (a1 * d1 - b1 * c1) * (a2 * d2 - b2 * c2) := by
  rw [disc_nof_four_term_expand, disc_nof_four_term_expand,
      disc_nof_mul_sub, disc_nof_sub_mul, disc_nof_sub_mul]
  rw [disc_nof_sub_def, disc_nof_sub_def, disc_nof_sub_def, disc_nof_sub_def]
  repeat rw [disc_nof_neg_add]
  repeat rw [disc_nof_mul_neg]
  repeat rw [disc_nof_neg_mul]
  repeat rw [disc_nof_neg_neg]
  -- Cancel the 4 opposite cross terms using pure AC algebra
  have ac_swap : ∀ x y z : K, (x + y) + z = (x + z) + y := fun x y z => by
    rw [disc_nof_add_assoc, disc_nof_add_comm y z, ← disc_nof_add_assoc]
  have mul4 : ∀ w x y z : K, w * x * (y * z) = w * z * (x * y) := fun w x y z => by
    calc
      w * x * (y * z) = w * (x * (y * z)) := disc_nof_mul_assoc _ _ _
      _ = w * ((x * y) * z) := by rw [disc_nof_mul_assoc x y z]
      _ = w * (z * (x * y)) := by rw [disc_nof_mul_comm (x * y) z]
      _ = w * z * (x * y) := (disc_nof_mul_assoc _ _ _).symm
  have m_eq1 : a1 * a2 * (c1 * b2) = a1 * b2 * (c1 * a2) := by
    calc
      a1 * a2 * (c1 * b2) = a1 * (a2 * (c1 * b2)) := disc_nof_mul_assoc _ _ _
      _ = a1 * (c1 * b2 * a2) := by rw [disc_nof_mul_comm a2 (c1 * b2)]
      _ = a1 * ((b2 * c1) * a2) := by rw [disc_nof_mul_comm c1 b2]
      _ = a1 * (b2 * (c1 * a2)) := by rw [disc_nof_mul_assoc b2 c1 a2]
      _ = a1 * b2 * (c1 * a2) := (disc_nof_mul_assoc _ _ _).symm
  have m_eq2 : b1 * c2 * (d1 * d2) = b1 * d2 * (d1 * c2) := by
    calc
      b1 * c2 * (d1 * d2) = b1 * (c2 * (d1 * d2)) := disc_nof_mul_assoc _ _ _
      _ = b1 * (c2 * (d2 * d1)) := by rw [disc_nof_mul_comm d1 d2]
      _ = b1 * ((c2 * d2) * d1) := by rw [← disc_nof_mul_assoc c2 d2 d1]
      _ = b1 * ((d2 * c2) * d1) := by rw [disc_nof_mul_comm c2 d2]
      _ = b1 * (d2 * (c2 * d1)) := by rw [disc_nof_mul_assoc d2 c2 d1]
      _ = b1 * (d2 * (d1 * c2)) := by rw [disc_nof_mul_comm c2 d1]
      _ = b1 * d2 * (d1 * c2) := (disc_nof_mul_assoc _ _ _).symm
  have m_eq3 : a1 * a2 * (d1 * d2) = a1 * d1 * (a2 * d2) := by
    calc
      a1 * a2 * (d1 * d2) = a1 * (a2 * (d1 * d2)) := disc_nof_mul_assoc _ _ _
      _ = a1 * ((a2 * d1) * d2) := by rw [← disc_nof_mul_assoc a2 d1 d2]
      _ = a1 * ((d1 * a2) * d2) := by rw [disc_nof_mul_comm a2 d1]
      _ = a1 * (d1 * (a2 * d2)) := by rw [disc_nof_mul_assoc d1 a2 d2]
      _ = a1 * d1 * (a2 * d2) := (disc_nof_mul_assoc _ _ _).symm
  have m_eq4 : b1 * c2 * (c1 * b2) = b1 * c1 * (b2 * c2) := by
    calc
      b1 * c2 * (c1 * b2) = b1 * (c2 * (c1 * b2)) := disc_nof_mul_assoc _ _ _
      _ = b1 * ((c2 * c1) * b2) := by rw [← disc_nof_mul_assoc c2 c1 b2]
      _ = b1 * ((c1 * c2) * b2) := by rw [disc_nof_mul_comm c2 c1]
      _ = b1 * (c1 * (c2 * b2)) := by rw [disc_nof_mul_assoc c1 c2 b2]
      _ = b1 * (c1 * (b2 * c2)) := by rw [disc_nof_mul_comm c2 b2]
      _ = b1 * c1 * (b2 * c2) := (disc_nof_mul_assoc _ _ _).symm
  have m_eq5 : a1 * b2 * (d1 * c2) = a1 * d1 * (b2 * c2) := by
    calc
      a1 * b2 * (d1 * c2) = a1 * (b2 * (d1 * c2)) := disc_nof_mul_assoc _ _ _
      _ = a1 * ((b2 * d1) * c2) := by rw [← disc_nof_mul_assoc b2 d1 c2]
      _ = a1 * ((d1 * b2) * c2) := by rw [disc_nof_mul_comm b2 d1]
      _ = a1 * (d1 * (b2 * c2)) := by rw [disc_nof_mul_assoc d1 b2 c2]
      _ = a1 * d1 * (b2 * c2) := (disc_nof_mul_assoc _ _ _).symm
  have m_eq6 : b1 * d2 * (c1 * a2) = b1 * c1 * (a2 * d2) := by
    calc
      b1 * d2 * (c1 * a2) = b1 * (d2 * (c1 * a2)) := disc_nof_mul_assoc _ _ _
      _ = b1 * ((d2 * c1) * a2) := by rw [← disc_nof_mul_assoc d2 c1 a2]
      _ = b1 * ((c1 * d2) * a2) := by rw [disc_nof_mul_comm d2 c1]
      _ = b1 * (c1 * (d2 * a2)) := by rw [disc_nof_mul_assoc c1 d2 a2]
      _ = b1 * (c1 * (a2 * d2)) := by rw [disc_nof_mul_comm d2 a2]
      _ = b1 * c1 * (a2 * d2) := (disc_nof_mul_assoc _ _ _).symm
  rw [m_eq1, m_eq2, m_eq3, m_eq4, m_eq5, m_eq6]
  have swap_mid : ∀ p q r : K, (p + q) + r = (p + r) + q := fun p q r => by
    rw [disc_nof_add_assoc, disc_nof_add_comm q r, ← disc_nof_add_assoc]
  have add_cancel_pair : ∀ x p q : K, (p + x) + (q + (-x)) = p + q := fun x p q => by
    rw [disc_nof_add_add_add_comm p x q (-x), disc_nof_add_neg_cancel, disc_nof_add_zero]
  let t1 := a1 * b2 * (c1 * a2)
  let t2 := a1 * d1 * (a2 * d2)
  let t3 := b1 * c1 * (b2 * c2)
  let t4 := b1 * d2 * (d1 * c2)
  let s1 := a1 * d1 * (b2 * c2)
  let s2 := b1 * c1 * (a2 * d2)
  -- lhs = (((t1 + t2) + t3) + t4) + (((-t1) + (-s1)) + (-s2) + (-t4))
  -- rhs = (t2 + (-s1)) + ((-s2) + t3)
  calc
    (((t1 + t2) + t3) + t4) + (((-t1) + (-s1)) + (-s2) + (-t4))
        = ((((t1 + t2) + t3) + t4) + (((-t1) + (-s1)) + (-s2))) + (-t4) := by
            rw [disc_nof_add_assoc (((t1 + t2) + t3) + t4) _ (-t4)]
    _ = (((((t1 + t2) + t3) + (((-t1) + (-s1)) + (-s2))) + t4) + (-t4)) := by
          rw [swap_mid ((t1 + t2) + t3) t4 (((-t1) + (-s1)) + (-s2))]
    _ = ((t1 + t2) + t3) + (((-t1) + (-s1)) + (-s2)) := by
          rw [disc_nof_add_assoc, disc_nof_add_neg_cancel, disc_nof_add_zero]
    _ = (t1 + (t2 + t3)) + ((-t1) + ((-s1) + (-s2))) := by
          rw [disc_nof_add_assoc t1 t2 t3, disc_nof_add_assoc (-t1) (-s1) (-s2)]
    _ = (t2 + t3) + ((-s1) + (-s2)) := by
          rw [disc_nof_add_comm t1 (t2 + t3), disc_nof_add_comm (-t1) ((-s1) + (-s2))]
          exact add_cancel_pair t1 (t2 + t3) ((-s1) + (-s2))
    _ = (t2 + (-s2)) + (t3 + (-s1)) := by
          rw [disc_nof_add_comm (-s1) (-s2)]
          exact disc_nof_add_add_add_comm t2 t3 (-s2) (-s1)
    _ = (t2 + (-s2)) + ((-s1) + t3) := by rw [disc_nof_add_comm t3 (-s1)]

/-- Discovered Lift 13 (from `transformer_emergent_reciprocity`):
    ideal transformer reciprocity (`v1 * i1 + v2 * i2 = 0`) over any `NonOrderedField K`. -/
theorem disc_nof_transformer_emergent_reciprocity (n v1 v2 i1 i2 : K)
    (hv : v2 = n * v1) (hi : i1 = -(n * i2)) :
    v1 * i1 + v2 * i2 = (0 : K) := by
  rw [hv, hi, disc_nof_mul_neg, disc_nof_mul_assoc n v1 i2,
      disc_nof_mul_comm v1 (n * i2), disc_nof_mul_assoc n i2 v1,
      disc_nof_mul_comm i2 v1, disc_nof_neg_add_cancel]

/-- Discovered Lift 14 (from `qCubic_diff_factor`):
    cubic difference factorization `a^3 - b^3 = (a - b)(a^2 + a*b + b^2)` over `NonOrderedField K`. -/
theorem disc_nof_qCubic_diff_factor (a b : K) :
    a * a * a - b * b * b = (a - b) * (a * a + a * b + b * b) := by
  apply Eq.symm
  calc
    (a - b) * (a * a + a * b + b * b)
        = a * (a * a + a * b + b * b) - b * (a * a + a * b + b * b) :=
            disc_nof_sub_mul a b _
    _ = (a * (a * a) + a * (a * b) + a * (b * b)) -
        (b * (a * a) + b * (a * b) + b * (b * b)) := by
          repeat rw [disc_nof_left_distrib]
    _ = (a * a * a + a * a * b + a * b * b) -
        (a * a * b + a * b * b + b * b * b) := by
          have h1 : a * (a * a) = a * a * a := (disc_nof_mul_assoc a a a).symm
          have h2 : a * (a * b) = a * a * b := (disc_nof_mul_assoc a a b).symm
          have h3 : a * (b * b) = a * b * b := (disc_nof_mul_assoc a b b).symm
          have h4 : b * (a * a) = a * a * b := disc_nof_mul_comm b (a * a)
          have h5 : b * (a * b) = a * b * b := by
            rw [disc_nof_mul_comm a b, ← disc_nof_mul_assoc b b a, disc_nof_mul_comm (b * b) a,
                ← disc_nof_mul_assoc a b b, disc_nof_mul_comm a b]
          have h6 : b * (b * b) = b * b * b := (disc_nof_mul_assoc b b b).symm
          rw [h1, h2, h3, h4, h5, h6]
    _ = a * a * a - b * b * b := by
          rw [disc_nof_sub_def, disc_nof_neg_add, disc_nof_neg_add]
          rw [disc_nof_add_assoc (a * a * a) (a * a * b) (a * b * b)]
          rw [disc_nof_add_assoc (a * a * a) _ _]
          rw [← disc_nof_add_assoc (a * a * b + a * b * b) (-(a * a * b) + -(a * b * b)) (-(b * b * b))]
          rw [← disc_nof_neg_add (a * a * b) (a * b * b), disc_nof_add_neg_cancel, disc_nof_zero_add]
          rw [← disc_nof_sub_def]

end NoFHelpers

/-! ### Pass 1 Lifted Theorem over `m177_CommRingCore R` (Ring-Level, Zero Division & Zero Order) -/

/-- Discovered Lift 15: transformer reciprocity holds over any commutative ring `m177_CommRingCore R`,
    requiring neither multiplicative inverses nor order! -/
theorem disc_commRing_transformer_reciprocity {R : Type u} (C : m177_CommRingCore R)
    (n v1 v2 i1 i2 : R)
    (hv : v2 = C.mul n v1) (hi : i1 = C.neg (C.mul n i2)) :
    C.add (C.mul v1 i1) (C.mul v2 i2) = C.zero := by
  have mul_neg : ∀ a b : R, C.mul a (C.neg b) = C.neg (C.mul a b) := fun a b => by
    have h0 : C.mul a C.zero = C.zero := by
      have h : C.add (C.mul a C.zero) C.zero = C.add (C.mul a C.zero) (C.mul a C.zero) := by
        rw [C.add_zero, ← C.left_distrib, C.add_zero]
      have h1 := congrArg (C.add (C.neg (C.mul a C.zero))) h
      rw [← C.add_assoc, ← C.add_assoc, C.neg_add_cancel, C.zero_add, C.zero_add] at h1
      exact h1.symm
    have hadd : C.add (C.mul a b) (C.mul a (C.neg b)) = C.zero := by
      rw [← C.left_distrib, C.add_neg_cancel, h0]
    have h1 := congrArg (C.add (C.neg (C.mul a b))) hadd
    rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h1
    exact h1
  rw [hv, hi, mul_neg]
  have heq : C.mul (C.mul n v1) i2 = C.mul v1 (C.mul n i2) := by
    calc
      C.mul (C.mul n v1) i2 = C.mul n (C.mul v1 i2) := C.mul_assoc n v1 i2
      _ = C.mul n (C.mul i2 v1) := by rw [C.mul_comm v1 i2]
      _ = C.mul (C.mul n i2) v1 := (C.mul_assoc n i2 v1).symm
      _ = C.mul v1 (C.mul n i2) := C.mul_comm (C.mul n i2) v1
  rw [heq, C.neg_add_cancel]

/-! ### Pass 2 Categorical Composition (`m177_CircuitGraphHom` Pullback Naturality) -/

/-- Discovered Composition 16 (from Pass 2 `m177_CircuitGraphECat` → `m177_cochain_pullback_naturality_b`):
    composing two graph morphisms `f : G1 ⟶ G2` and `g : G2 ⟶ G3` in `m177_CircuitGraphECat`
    yields a naturality square for the discrete coboundary operator over any `[NonOrderedField K]`. -/
theorem disc_cat_circuit_graph_cochain_pullback_comp
    {K : Type u} [NonOrderedField K]
    {G1 G2 G3 : m177_CircuitGraphObj}
    (f : m177_CircuitGraphHom G1 G2)
    (g : m177_CircuitGraphHom G2 G3)
    (phi3 : Fin G3.V → K) (e1 : Fin G1.E) :
    m175_nof_coboundary G1.graph
      (m177_pullback0Cochain_b (m177_CircuitGraphECat.comp f g) phi3) e1 =
      m177_pullback1Cochain_b f
        (m177_pullback1Cochain_b g (m175_nof_coboundary G3.graph phi3)) e1 := by
  exact m177_cochain_pullback_naturality_b (m177_CircuitGraphECat.comp f g) phi3 e1

/-! ### Simultaneous 3-Carrier Instantiations (`OrderedField F` × `ComplexExt F` × `GF5`) -/

/-- Simultaneous Fubini double-sum exchange across `OrderedField F`, `ComplexExt F`, and `GF5`. -/
theorem disc_simultaneous_finSum_comm {F : Type u} [OrderedField F] (n m : Nat) :
    (∀ f : Fin n → Fin m → F,
      m175_nof_finSum n (fun i => m175_nof_finSum m (fun j => f i j)) =
        m175_nof_finSum m (fun j => m175_nof_finSum n (fun i => f i j))) ∧
    (∀ f : Fin n → Fin m → ComplexExt F,
      m175_nof_finSum n (fun i => m175_nof_finSum m (fun j => f i j)) =
        m175_nof_finSum m (fun j => m175_nof_finSum n (fun i => f i j))) ∧
    (∀ f : Fin n → Fin m → GF5,
      m175_nof_finSum n (fun i => m175_nof_finSum m (fun j => f i j)) =
        m175_nof_finSum m (fun j => m175_nof_finSum n (fun i => f i j))) :=
  ⟨disc_nof_finSum_comm n m, disc_nof_finSum_comm n m, disc_nof_finSum_comm n m⟩

/-- Simultaneous transformer reciprocity across `OrderedField F`, `ComplexExt F`, and `GF5`. -/
theorem disc_simultaneous_transformer_reciprocity {F : Type u} [OrderedField F] :
    (∀ n v1 v2 i1 i2 : F, v2 = n * v1 → i1 = -(n * i2) → v1 * i1 + v2 * i2 = (0 : F)) ∧
    (∀ n v1 v2 i1 i2 : ComplexExt F,
      v2 = n * v1 → i1 = -(n * i2) → v1 * i1 + v2 * i2 = (0 : ComplexExt F)) ∧
    (∀ n v1 v2 i1 i2 : GF5, v2 = n * v1 → i1 = -(n * i2) → v1 * i1 + v2 * i2 = (0 : GF5)) :=
  ⟨disc_nof_transformer_emergent_reciprocity,
   disc_nof_transformer_emergent_reciprocity,
   disc_nof_transformer_emergent_reciprocity⟩

/-- Simultaneous two-capacitor charge conservation across `OrderedField F`, `ComplexExt F`, and `GF5`. -/
theorem disc_simultaneous_two_cap_charge_conservation {F : Type u} [OrderedField F] :
    (∀ dq1 dq2 iLoop : F, dq1 = -iLoop → dq2 = iLoop → dq1 + dq2 = (0 : F)) ∧
    (∀ dq1 dq2 iLoop : ComplexExt F,
      dq1 = -iLoop → dq2 = iLoop → dq1 + dq2 = (0 : ComplexExt F)) ∧
    (∀ dq1 dq2 iLoop : GF5, dq1 = -iLoop → dq2 = iLoop → dq1 + dq2 = (0 : GF5)) :=
  ⟨disc_nof_two_cap_charge_conservation,
   disc_nof_two_cap_charge_conservation,
   disc_nof_two_cap_charge_conservation⟩

/-- Simultaneous cubic difference factorization across `OrderedField F`, `ComplexExt F`, and `GF5`. -/
theorem disc_simultaneous_qCubic_diff_factor {F : Type u} [OrderedField F] :
    (∀ a b : F, a * a * a - b * b * b = (a - b) * (a * a + a * b + b * b)) ∧
    (∀ a b : ComplexExt F, a * a * a - b * b * b = (a - b) * (a * a + a * b + b * b)) ∧
    (∀ a b : GF5, a * a * a - b * b * b = (a - b) * (a * a + a * b + b * b)) :=
  ⟨disc_nof_qCubic_diff_factor, disc_nof_qCubic_diff_factor, disc_nof_qCubic_diff_factor⟩

/-- Simultaneous categorical cochain pullback composition across `OrderedField F`, `ComplexExt F`, and `GF5`. -/
theorem disc_simultaneous_cochain_pullback_comp
    {F : Type u} [OrderedField F]
    {G1 G2 G3 : m177_CircuitGraphObj}
    (f : m177_CircuitGraphHom G1 G2)
    (g : m177_CircuitGraphHom G2 G3) (e1 : Fin G1.E) :
    (∀ phi3 : Fin G3.V → F,
      m175_nof_coboundary G1.graph
        (m177_pullback0Cochain_b (m177_CircuitGraphECat.comp f g) phi3) e1 =
      m177_pullback1Cochain_b f
        (m177_pullback1Cochain_b g (m175_nof_coboundary G3.graph phi3)) e1) ∧
    (∀ phi3 : Fin G3.V → ComplexExt F,
      m175_nof_coboundary G1.graph
        (m177_pullback0Cochain_b (m177_CircuitGraphECat.comp f g) phi3) e1 =
      m177_pullback1Cochain_b f
        (m177_pullback1Cochain_b g (m175_nof_coboundary G3.graph phi3)) e1) ∧
    (∀ phi3 : Fin G3.V → GF5,
      m175_nof_coboundary G1.graph
        (m177_pullback0Cochain_b (m177_CircuitGraphECat.comp f g) phi3) e1 =
      m177_pullback1Cochain_b f
        (m177_pullback1Cochain_b g (m175_nof_coboundary G3.graph phi3)) e1) :=
  ⟨fun phi3 => disc_cat_circuit_graph_cochain_pullback_comp f g phi3 e1,
   fun phi3 => disc_cat_circuit_graph_cochain_pullback_comp f g phi3 e1,
   fun phi3 => disc_cat_circuit_graph_cochain_pullback_comp f g phi3 e1⟩

/-! ### Kernel Zero-Axiom Audits (`#print axioms`) -/

#print axioms disc_nof_finSum_add
#print axioms disc_nof_finSum_neg
#print axioms disc_nof_finSum_sub
#print axioms disc_nof_mul_finSum
#print axioms disc_nof_finSum_comm
#print axioms disc_nof_mul_ite_zero
#print axioms disc_nof_dot_sub_left
#print axioms disc_nof_sub_add_sub_comm
#print axioms disc_nof_four_term_expand
#print axioms disc_nof_two_cap_charge_conservation
#print axioms disc_nof_two_cap_power_identity
#print axioms disc_nof_transformer_det_expand
#print axioms disc_nof_transformer_emergent_reciprocity
#print axioms disc_nof_qCubic_diff_factor
#print axioms disc_commRing_transformer_reciprocity
#print axioms disc_cat_circuit_graph_cochain_pullback_comp
#print axioms disc_simultaneous_finSum_comm
#print axioms disc_simultaneous_transformer_reciprocity
#print axioms disc_simultaneous_two_cap_charge_conservation
#print axioms disc_simultaneous_qCubic_diff_factor
#print axioms disc_simultaneous_cochain_pullback_comp

end AxiomaticCircuits
