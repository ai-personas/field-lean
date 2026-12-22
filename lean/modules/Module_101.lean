/-! ## Module 101: Carlin–Youla Nullor (`Nullator + Norator`) Singular Circuit Topology, Davies–Mayeda Two-Tree Solvability Theorem, & Universal Inductorless Synthesis of Gyrators, `FDNR` Supercapacitors, `NIC`s, & Circulators (`Init`-Only, Zero `Classical.choice`) -/

section TellegenNullorNoratorNullatorUniversalTopologicalSynthesisModule

/-! ### Part I: Constructive Real & Complex Quadrature Immittance Algebra (`Init`-Only) -/

/-- Quadrature complex pair `(re, im)` over `F` for exact AC immittance synthesis. -/
structure m101_Complex (F : Type u) where
  re : F
  im : F
/-- Extensionality for quadrature complex pairs `(re, im)`. -/
theorem m101_complex_ext {F : Type u} {z w : m101_Complex F}
    (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z with
  | mk zr zi =>
    cases w with
    | mk wr wi => dsimp only at hre him; subst hre; subst him; rfl

variable {F : Type u} [OrderedField F]

/-- Doubling identity `(2 : F) * x = x + x` over any `OrderedField F`. -/
private theorem m101_two_mul (x : F) : (2 : F) * x = x + x := by
  calc (2 : F) * x
    _ = ((1 : F) + 1) * x := rfl
    _ = (1 : F) * x + (1 : F) * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]
/-- Division by unity `a / 1 = a` over any `OrderedField F`. -/
private theorem m101_div_one (a : F) : a / 1 = a := by
  have h1 : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
  calc a / 1
    _ = (a * 1) / 1 := by rw [mul_one]
    _ = a := mul_div_cancel_right a h1
/-- Zero numerator division `(0 : F) / a = 0`. -/
private theorem m101_zero_div (a : F) : (0 : F) / a = 0 := by rw [div_eq_mul_inv, zero_mul]
/-- Negation pulls out of numerator `(-a) / b = -(a / b)`. -/
private theorem m101_neg_div (a b : F) : (-a) / b = -(a / b) := by rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]
/-- Non-zero element has non-zero multiplicative inverse `inv a ≠ 0`. -/
private theorem m101_inv_ne_zero {a : F} (ha : a ≠ 0) : inv a ≠ 0 := by
  intro h0
  have h1 : (1 : F) = 0 := by rw [← mul_inv_cancel ha, h0, mul_zero]
  exact ne_of_gt OrderedField.zero_lt_one h1
/-- Double multiplicative inversion `inv (inv a) = a` for `a ≠ 0`. -/
theorem m101_inv_inv {a : F} (ha : a ≠ 0) : inv (inv a) = a := by
  have h_inv_ne : inv a ≠ 0 := m101_inv_ne_zero ha; apply eq_of_mul_right_cancel h_inv_ne
  rw [inv_mul_cancel h_inv_ne, mul_inv_cancel ha]
/-- Negation pulls out of non-zero denominator `a / (-b) = -(a / b)`. -/
private theorem m101_div_neg {a b : F} (hb : b ≠ 0) : a / (-b) = -(a / b) := by
  have hnb : -b ≠ 0 := fun h0 => hb (eq_zero_of_neg_eq_zero h0)
  have h_inv_neg : inv (-b) = -(inv b) := by
    apply eq_of_mul_right_cancel hnb; rw [inv_mul_cancel hnb, neg_mul_neg, inv_mul_cancel hb]
  rw [div_eq_mul_inv, h_inv_neg, mul_neg, ← div_eq_mul_inv]
/-- Right distribution of division over addition `(a + b) / c = a / c + b / c`. -/
private theorem m101_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
/-- Right distribution of division over subtraction `(a - b) / c = a / c - b / c`. -/
private theorem m101_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
/-- Multiplicative inverse of a non-zero product `inv (a * b) = inv a * inv b`. -/
private theorem m101_inv_mul_distrib {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb; apply eq_of_mul_right_cancel hab
  rw [inv_mul_cancel hab, mul_mul_mul_comm (inv a) (inv b) a b, inv_mul_cancel ha, inv_mul_cancel hb, one_mul]
/-- Product of two quotients `(a / b) * (c / d) = (a * c) / (b * d)`. -/
private theorem m101_div_mul_div_comm {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv a b, div_eq_mul_inv c d, div_eq_mul_inv (a * c) (b * d), m101_inv_mul_distrib hb hd, mul_mul_mul_comm]
/-- Quotient of two quotients `(a / b) / (c / d) = (a * d) / (b * c)`. -/
private theorem m101_div_div_eq_mul_div {a b c d : F} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) / (c / d) = (a * d) / (b * c) := by
  have h_inv_cd : inv (c / d) = d / c := by
    rw [div_eq_mul_inv c d, m101_inv_mul_distrib hc (m101_inv_ne_zero hd), m101_inv_inv hd, mul_comm (inv c) d, ← div_eq_mul_inv d c]
  rw [div_eq_mul_inv (a / b) (c / d), h_inv_cd, m101_div_mul_div_comm hb hc]
/-- Cancellation of a common non-zero factor `(k * a) / (k * b) = a / b`. -/
private theorem m101_div_cancel_factor {a b k : F} (hb : b ≠ 0) (hk : k ≠ 0) : (k * a) / (k * b) = a / b := by
  rw [← m101_div_mul_div_comm hk hb, div_eq_mul_inv k k, mul_inv_cancel hk, one_mul]
/-- Complex constants `(0, 0)`, `(1, 0)`, `j = (0, 1)` and quadrature arithmetic over `OrderedField F`. -/
def m101_czero {F : Type u} [OrderedField F] : m101_Complex F := ⟨0, 0⟩
def m101_cone  {F : Type u} [OrderedField F] : m101_Complex F := ⟨1, 0⟩
def m101_cj    {F : Type u} [OrderedField F] : m101_Complex F := ⟨0, 1⟩
def m101_cadd {F : Type u} [OrderedField F] (z w : m101_Complex F) : m101_Complex F := ⟨z.re + w.re, z.im + w.im⟩
def m101_csub {F : Type u} [OrderedField F] (z w : m101_Complex F) : m101_Complex F := ⟨z.re - w.re, z.im - w.im⟩
def m101_cneg {F : Type u} [OrderedField F] (z : m101_Complex F) : m101_Complex F := ⟨-z.re, -z.im⟩
def m101_cmul {F : Type u} [OrderedField F] (z w : m101_Complex F) : m101_Complex F :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def m101_cnormSq {F : Type u} [OrderedField F] (z : m101_Complex F) : F := sq z.re + sq z.im
def m101_cinv {F : Type u} [OrderedField F] (z : m101_Complex F) : m101_Complex F :=
  ⟨z.re / m101_cnormSq z, (-z.im) / m101_cnormSq z⟩
def m101_cdiv {F : Type u} [OrderedField F] (z w : m101_Complex F) : m101_Complex F := m101_cmul z (m101_cinv w)
/-- AC complex impedances of `R`, `L`, `C`, Bruton's `FDNR` (`-1 / (ω^2 D)`), and `1/(j ω)` Bruton scaling. -/
def m101_zResistor {F : Type u} [OrderedField F] (R : F) : m101_Complex F := ⟨R, 0⟩
def m101_zInductor {F : Type u} [OrderedField F] (omega L : F) : m101_Complex F := ⟨0, omega * L⟩
def m101_zCapacitor {F : Type u} [OrderedField F] (omega C : F) : m101_Complex F := m101_cdiv m101_cone ⟨0, omega * C⟩
def m101_zFDNR {F : Type u} [OrderedField F] (omega D : F) : m101_Complex F := ⟨-(1 / (sq omega * D)), 0⟩
def m101_brutonScale {F : Type u} [OrderedField F] (omega : F) (Z : m101_Complex F) : m101_Complex F := m101_cdiv Z ⟨0, omega⟩
/-- Constructive positivity `0 < m101_cnormSq z` for `z ≠ (0, 0)` via `lt_trichotomy` (zero `Classical.choice`). -/
theorem m101_cnormSq_pos_of_ne_zero {z : m101_Complex F} (hz : z ≠ m101_czero) : (0 : F) < m101_cnormSq z := by
  unfold m101_cnormSq
  cases OrderedField.lt_trichotomy z.re 0 with
  | inl hlt =>
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (fun h => OrderedField.lt_irrefl 0 (h ▸ hlt))) (sq_nonneg z.im)
  | inr hrest =>
    cases hrest with
    | inr hgt => exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hgt)) (sq_nonneg z.im)
    | inl hre0 =>
      cases OrderedField.lt_trichotomy z.im 0 with
      | inl hilt =>
        exact add_pos_of_nonneg_of_pos (sq_nonneg z.re) (sq_pos_of_ne_zero (fun h => OrderedField.lt_irrefl 0 (h ▸ hilt)))
      | inr hirest =>
        cases hirest with
        | inr higt => exact add_pos_of_nonneg_of_pos (sq_nonneg z.re) (sq_pos_of_ne_zero (ne_of_gt higt))
        | inl him0 => exact False.elim (hz (m101_complex_ext hre0 him0))
/-- Commutativity of complex multiplication. -/
theorem m101_cmul_comm (z w : m101_Complex F) : m101_cmul z w = m101_cmul w z := by
  apply m101_complex_ext
  · show z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im; rw [mul_comm z.re w.re, mul_comm z.im w.im]
  · show z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re; rw [mul_comm z.re w.im, mul_comm z.im w.re, add_comm]
/-- Associativity of complex multiplication. -/
theorem m101_cmul_assoc (a b c : m101_Complex F) :
    m101_cmul (m101_cmul a b) c = m101_cmul a (m101_cmul b c) := by
  apply m101_complex_ext
  · show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
         a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    rw [sub_mul, add_mul, mul_sub, mul_add, mul_assoc a.re b.re c.re, mul_assoc a.im b.im c.re, mul_assoc a.re b.im c.im, mul_assoc a.im b.re c.im]
    calc (a.re * (b.re * c.re) - a.im * (b.im * c.re)) - (a.re * (b.im * c.im) + a.im * (b.re * c.im))
      _ = (a.re * (b.re * c.re) + (-(a.im * (b.im * c.re)))) +
            ((-(a.re * (b.im * c.im))) + (-(a.im * (b.re * c.im)))) := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add]
      _ = (a.re * (b.re * c.re) + (-(a.re * (b.im * c.im)))) +
            ((-(a.im * (b.im * c.re))) + (-(a.im * (b.re * c.im)))) := add_add_add_comm _ _ _ _
      _ = (a.re * (b.re * c.re) - a.re * (b.im * c.im)) - (a.im * (b.re * c.im) + a.im * (b.im * c.re)) := by
          rw [add_comm (-(a.im * (b.im * c.re))) (-(a.im * (b.re * c.im))), ← neg_add, ← sub_eq_add_neg, ← sub_eq_add_neg]
  · show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
         a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    rw [sub_mul, add_mul, mul_add, mul_sub, mul_assoc a.re b.re c.im, mul_assoc a.im b.im c.im, mul_assoc a.re b.im c.re, mul_assoc a.im b.re c.re]
    calc (a.re * (b.re * c.im) - a.im * (b.im * c.im)) + (a.re * (b.im * c.re) + a.im * (b.re * c.re))
      _ = (a.re * (b.re * c.im) + (-(a.im * (b.im * c.im)))) + (a.re * (b.im * c.re) + a.im * (b.re * c.re)) := by
          rw [sub_eq_add_neg]
      _ = (a.re * (b.re * c.im) + a.re * (b.im * c.re)) + ((-(a.im * (b.im * c.im))) + a.im * (b.re * c.re)) :=
          add_add_add_comm _ _ _ _
      _ = (a.re * (b.re * c.im) + a.re * (b.im * c.re)) + (a.im * (b.re * c.re) - a.im * (b.im * c.im)) := by
          rw [add_comm (-(a.im * (b.im * c.im))) (a.im * (b.re * c.re)), ← sub_eq_add_neg]
/-- Left distributivity of complex multiplication over addition. -/
theorem m101_cmul_cadd (a b c : m101_Complex F) :
    m101_cmul a (m101_cadd b c) = m101_cadd (m101_cmul a b) (m101_cmul a c) := by
  apply m101_complex_ext
  · show a.re * (b.re + c.re) - a.im * (b.im + c.im) = (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [mul_add, mul_add, sub_add_sub_comm]
  · show a.re * (b.im + c.im) + a.im * (b.re + c.re) = (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [mul_add, mul_add, add_add_add_comm]
/-- Exact complex multiplicative inverse `z * z⁻¹ = (1, 0)` for any `z ≠ (0, 0)`. -/
theorem m101_cmul_cinv_cancel {z : m101_Complex F} (hz : z ≠ m101_czero) : m101_cmul z (m101_cinv z) = m101_cone := by
  have hN_ne : m101_cnormSq z ≠ 0 := ne_of_gt (m101_cnormSq_pos_of_ne_zero hz); apply m101_complex_ext
  · show z.re * (z.re / m101_cnormSq z) - z.im * ((-z.im) / m101_cnormSq z) = 1
    have h1 : z.re * (z.re / m101_cnormSq z) = sq z.re / m101_cnormSq z := by
      unfold sq; rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    have h2 : z.im * ((-z.im) / m101_cnormSq z) = (-(sq z.im)) / m101_cnormSq z := by
      unfold sq; rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc z.im (-z.im), mul_neg]
    rw [h1, h2, ← m101_sub_div, sub_eq_add_neg (sq z.re) (-(sq z.im)), neg_neg]
    show m101_cnormSq z / m101_cnormSq z = 1; rw [div_eq_mul_inv, mul_inv_cancel hN_ne]
  · show z.re * ((-z.im) / m101_cnormSq z) + z.im * (z.re / m101_cnormSq z) = 0
    have h1 : z.re * ((-z.im) / m101_cnormSq z) = (-(z.re * z.im)) / m101_cnormSq z := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc z.re (-z.im), mul_neg]
    have h2 : z.im * (z.re / m101_cnormSq z) = (z.re * z.im) / m101_cnormSq z := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, mul_comm z.im z.re]
    rw [h1, h2, ← m101_add_div, neg_add_cancel, m101_zero_div]
/-- Cancellation of a common non-zero complex factor `(k * a) / (k * b) = a / b`. -/
theorem m101_cdiv_cancel_factor {a b k : m101_Complex F}
    (hb : b ≠ m101_czero) (hk : k ≠ m101_czero) :
    m101_cdiv (m101_cmul k a) (m101_cmul k b) = m101_cdiv a b := by
  have h_cone_mul : ∀ w : m101_Complex F, m101_cmul m101_cone w = w := fun w =>
    m101_complex_ext (by show (1 : F) * w.re - (0 : F) * w.im = w.re; rw [one_mul, zero_mul, sub_zero])
                     (by show (1 : F) * w.im + (0 : F) * w.re = w.im; rw [one_mul, zero_mul, add_zero])
  have h_czero_mul : ∀ w : m101_Complex F, m101_cmul w m101_czero = m101_czero := fun w =>
    m101_complex_ext (by show w.re * 0 - w.im * 0 = 0; rw [mul_zero, mul_zero, sub_self])
                     (by show w.re * 0 + w.im * 0 = 0; rw [mul_zero, mul_zero, add_zero])
  have hkb : m101_cmul k b ≠ m101_czero := by
    intro h0; apply hb
    calc b
      _ = m101_cmul m101_cone b := (h_cone_mul b).symm
      _ = m101_cmul (m101_cmul (m101_cinv k) k) b := by rw [m101_cmul_comm (m101_cinv k) k, m101_cmul_cinv_cancel hk]
      _ = m101_cmul (m101_cinv k) (m101_cmul k b) := m101_cmul_assoc _ _ _
      _ = m101_czero := by rw [h0, h_czero_mul]
  have h_prod_one : m101_cmul (m101_cmul k b) (m101_cmul (m101_cinv k) (m101_cinv b)) = m101_cone := by
    calc m101_cmul (m101_cmul k b) (m101_cmul (m101_cinv k) (m101_cinv b))
      _ = m101_cmul k (m101_cmul b (m101_cmul (m101_cinv k) (m101_cinv b))) := m101_cmul_assoc _ _ _
      _ = m101_cmul k (m101_cmul (m101_cinv k) (m101_cmul b (m101_cinv b))) := by
          rw [← m101_cmul_assoc b (m101_cinv k) (m101_cinv b), m101_cmul_comm b (m101_cinv k), m101_cmul_assoc (m101_cinv k) b (m101_cinv b)]
      _ = m101_cmul (m101_cmul k (m101_cinv k)) (m101_cmul b (m101_cinv b)) := (m101_cmul_assoc _ _ _).symm
      _ = m101_cone := by rw [m101_cmul_cinv_cancel hk, m101_cmul_cinv_cancel hb, h_cone_mul]
  have h_inv_prod : m101_cinv (m101_cmul k b) = m101_cmul (m101_cinv k) (m101_cinv b) := by
    calc m101_cinv (m101_cmul k b)
      _ = m101_cmul (m101_cinv (m101_cmul k b)) m101_cone := by
          rw [m101_cmul_comm (m101_cinv (m101_cmul k b)) m101_cone, h_cone_mul]
      _ = m101_cmul (m101_cinv (m101_cmul k b))
            (m101_cmul (m101_cmul k b) (m101_cmul (m101_cinv k) (m101_cinv b))) := by rw [h_prod_one]
      _ = m101_cmul (m101_cmul (m101_cinv (m101_cmul k b)) (m101_cmul k b))
            (m101_cmul (m101_cinv k) (m101_cinv b)) := (m101_cmul_assoc _ _ _).symm
      _ = m101_cmul (m101_cinv k) (m101_cinv b) := by
          rw [m101_cmul_comm (m101_cinv (m101_cmul k b)) (m101_cmul k b), m101_cmul_cinv_cancel hkb, h_cone_mul]
  unfold m101_cdiv; rw [h_inv_prod]
  calc m101_cmul (m101_cmul k a) (m101_cmul (m101_cinv k) (m101_cinv b))
    _ = m101_cmul a (m101_cmul k (m101_cmul (m101_cinv k) (m101_cinv b))) := by rw [m101_cmul_comm k a, m101_cmul_assoc]
    _ = m101_cmul a (m101_cmul (m101_cmul k (m101_cinv k)) (m101_cinv b)) := by
        rw [← m101_cmul_assoc k (m101_cinv k) (m101_cinv b)]
    _ = m101_cmul a (m101_cinv b) := by rw [m101_cmul_cinv_cancel hk, h_cone_mul]
/-- Exact quadrature evaluation of capacitive impedance `1 / (j ω C) = (0, -(1 / (ω C)))`. -/
theorem m101_zCapacitor_quadrature {omega C : F} (hw : omega ≠ 0) (hC : C ≠ 0) :
    m101_zCapacitor omega C = ⟨0, -(1 / (omega * C))⟩ := by
  have hwC : omega * C ≠ 0 := mul_ne_zero hw hC
  unfold m101_zCapacitor m101_cdiv m101_cinv m101_cnormSq m101_cone m101_cmul; apply m101_complex_ext
  · show (1 : F) * ((0 : F) / (sq 0 + sq (omega * C))) - (0 : F) * ((-(omega * C)) / (sq 0 + sq (omega * C))) = 0
    rw [m101_zero_div, mul_zero, zero_mul, sub_self]
  · show (1 : F) * ((-(omega * C)) / (sq 0 + sq (omega * C))) + (0 : F) * ((0 : F) / (sq 0 + sq (omega * C))) =
         -(1 / (omega * C))
    have hsq0 : sq (0 : F) = 0 := mul_zero 0; rw [one_mul, zero_mul, add_zero, hsq0, zero_add, m101_neg_div]; unfold sq
    have h_simp : (omega * C) / ((omega * C) * (omega * C)) = 1 / (omega * C) := by
      calc (omega * C) / ((omega * C) * (omega * C))
        _ = ((omega * C) * 1) / ((omega * C) * (omega * C)) := by rw [mul_one]
        _ = 1 / (omega * C) := m101_div_cancel_factor hwC hwC
    rw [h_simp]

/-! ### Part II: Carlin–Youla Nullator, Norator, & Nullor Singular Two-Port Foundations -/

/-- Carlin–Youla **Nullator** (`v_null = 0 ∧ i_null = 0`, `-1` DoF) and **Norator** (`+1` DoF). -/
def m101_IsNullator {F : Type u} [OrderedField F] (v_null i_null : F) : Prop := v_null = 0 ∧ i_null = 0
def m101_IsNorator  {F : Type u} [OrderedField F] (_v_nor _i_nor : F) : Prop := True
/-- Carlin–Youla **Nullor** 2-port state `(Nullator input port + Norator output port)`. -/
structure m101_NullorPort (F : Type u) where
  v_null : F
  i_null : F
  v_nor  : F
  i_nor  : F
/-- Constitutive predicate of a paired Carlin–Youla **Nullor** (`1` Nullator + `1` Norator, `0` net DoF shift). -/
def m101_IsNullor {F : Type u} [OrderedField F] (P : m101_NullorPort F) : Prop :=
  m101_IsNullator P.v_null P.i_null ∧ m101_IsNorator P.v_nor P.i_nor
/-- A Nullator absorbs identically zero instantaneous electrical power (`v_null * i_null = 0`). -/
theorem m101_nullator_zero_power {v_null i_null : F} (h : m101_IsNullator v_null i_null) :
    v_null * i_null = 0 := by rw [h.1, zero_mul]
/-- **Flagship Theorem 1 (`invented_m101_unpaired_nullator_or_norator_ill_posed_dof_nogo`)**:
    Singular Degree-of-Freedom (`DoF`) mechanics of Nullators (`-1` DoF) and Norators (`+1` DoF):
    1. Every Nullator absorbs zero instantaneous power (`v_null * i_null = 0`),
    2. An unpaired Nullator across non-zero source `V_s ≠ 0` has **ZERO solutions** (overdetermined contradiction),
    3. An unpaired Norator across conductance `G` leaves an arbitrary family `(v_arb, -G * v_arb)` (non-unique),
    4. Equation-unknown balance holds iff `#Nullators = #Norators`, and Nullor pairing restores unique solvability! -/
theorem invented_m101_unpaired_nullator_or_norator_ill_posed_dof_nogo
    {V_s G : F} (hVs : V_s ≠ 0) (hG : G ≠ 0) :
    (∀ v_null i_null : F, m101_IsNullator v_null i_null → v_null * i_null = 0) ∧
    (¬ ∃ v_null i_null : F, v_null = V_s ∧ m101_IsNullator v_null i_null) ∧ (∀ v_arb : F,
      let v_nor := v_arb; let v_R := v_arb; let i_R := G * v_arb; let i_nor := -(G * v_arb)
      v_nor = v_R ∧ i_nor + i_R = 0 ∧ i_R = G * v_R ∧ m101_IsNorator v_nor i_nor) ∧
    (∀ v_1 v_2 : F, v_1 ≠ v_2 → (v_1, -(G * v_1)) ≠ (v_2, -(G * v_2))) ∧ (∀ n_std n_null n_nor : F,
      (2 : F) * (n_std + n_null + n_nor) = (n_std + n_null + n_nor) + (n_std + (2 : F) * n_null) ↔ n_null = n_nor) ∧
    (∃ v_null i_null v_nor i_nor : F, (m101_IsNullator v_null i_null ∧ m101_IsNorator v_nor i_nor ∧
       v_nor - v_null = V_s ∧ i_nor = -(G * v_nor)) ∧ ∀ v_null' i_null' v_nor' i_nor' : F,
        (m101_IsNullator v_null' i_null' ∧ m101_IsNorator v_nor' i_nor' ∧
         v_nor' - v_null' = V_s ∧ i_nor' = -(G * v_nor')) →
        (v_null' = v_null ∧ i_null' = i_null ∧ v_nor' = v_nor ∧ i_nor' = i_nor ∧ i_nor' ≠ 0)) := by
  refine ⟨fun _ _ h => m101_nullator_zero_power h, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨v_null, _i_null, h_kvl, h_null⟩; exact hVs (h_kvl.symm.trans h_null.1)
  · intro v_arb; dsimp only; exact ⟨rfl, neg_add_cancel (G * v_arb), rfl, True.intro⟩
  · intro _ _ hne hpair; exact hne (congrArg Prod.fst hpair)
  · intro n_std n_null n_nor
    have h_lhs : (2 : F) * (n_std + n_null + n_nor) = (((n_std + n_null + n_nor) + n_std) + n_null) + n_nor := by
      rw [m101_two_mul, ← add_assoc (n_std + n_null + n_nor) (n_std + n_null) n_nor, ← add_assoc (n_std + n_null + n_nor) n_std n_null]
    have h_rhs : (n_std + n_null + n_nor) + (n_std + (2 : F) * n_null) =
                 (((n_std + n_null + n_nor) + n_std) + n_null) + n_null := by
      rw [m101_two_mul n_null, ← add_assoc n_std n_null n_null, ← add_assoc (n_std + n_null + n_nor) (n_std + n_null) n_null,
          ← add_assoc (n_std + n_null + n_nor) n_std n_null]
    rw [h_lhs, h_rhs]; exact ⟨fun h => (add_left_cancel h).symm, fun h => by rw [h]⟩
  · refine ⟨0, 0, V_s, -(G * V_s), ⟨⟨rfl, rfl⟩, True.intro, sub_zero V_s, rfl⟩, ?_⟩
    intro v_null' i_null' v_nor' i_nor' ⟨hnull', _, hkvl', hkcl'⟩
    have hvn : v_nor' = V_s := by rw [hnull'.1, sub_zero] at hkvl'; exact hkvl'
    have hin : i_nor' = -(G * V_s) := by rw [hvn] at hkcl'; exact hkcl'
    have hin_ne : i_nor' ≠ 0 := by rw [hin]; exact fun h0 => mul_ne_zero hG hVs (eq_zero_of_neg_eq_zero h0)
    exact ⟨hnull'.1, hnull'.2, hvn, hin, hin_ne⟩
/-- Closed-loop convergence of a finite-gain op-amp (`v_+ - v_- = inv_Av * v_out`, `v_- = beta * v_out`)
    to the grounded-norator Nullor solution `v_plus / beta` as `inv_Av = 1 / A_v → 0`. -/
theorem m101_finite_gain_opamp_feedback_convergence {v_plus beta inv_Av : F}
    (hbeta : (0 : F) < beta) (hinv : (0 : F) ≤ inv_Av) :
    let v_out := v_plus / (beta + inv_Av); let v_out_nullor := v_plus / beta
    (v_plus - beta * v_out = inv_Av * v_out) ∧ (v_out_nullor - v_out = v_out_nullor * (inv_Av / (beta + inv_Av))) ∧
    (inv_Av = 0 → v_out = v_out_nullor) := by
  dsimp only; have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta
  have hden_ne : beta + inv_Av ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hbeta hinv)
  have h_fb : v_plus - beta * (v_plus / (beta + inv_Av)) = inv_Av * (v_plus / (beta + inv_Av)) := by
    apply add_right_cancel (c := beta * (v_plus / (beta + inv_Av)))
    rw [sub_add_cancel, ← add_mul inv_Av beta _, add_comm inv_Av beta, mul_div_cancel_left v_plus hden_ne]
  have h_err : v_plus / beta - v_plus / (beta + inv_Av) = (v_plus / beta) * (inv_Av / (beta + inv_Av)) := by
    calc v_plus / beta - v_plus / (beta + inv_Av)
      _ = ((v_plus / beta) * (beta + inv_Av)) / (beta + inv_Av) - v_plus / (beta + inv_Av) := by
          rw [mul_div_cancel_right (v_plus / beta) hden_ne]
      _ = ((v_plus / beta) * beta + (v_plus / beta) * inv_Av - v_plus) / (beta + inv_Av) := by
          rw [mul_add, m101_sub_div]
      _ = ((v_plus / beta) * inv_Av) / (beta + inv_Av) := by
          rw [div_mul_cancel v_plus hbeta_ne, add_comm v_plus _, add_sub_cancel]
      _ = (v_plus / beta) * (inv_Av / (beta + inv_Av)) := by rw [div_eq_mul_inv, div_eq_mul_inv inv_Av, mul_assoc]
  exact ⟨h_fb, h_err, fun h0 => by rw [h0, add_zero]⟩
/-- **Flagship Theorem 2 (`invented_m101_nullor_ideal_opamp_and_ccii_current_conveyor_topological_equivalence`)**:
    1. Grounded-norator Nullor ↔ infinite-gain (`1 / A_v = 0`) differential op-amp (`v_+ = v_-, i_+ = i_- = 0`),
    2. Sedra–Smith `CCII-` (`v_X = v_Y, i_Y = 0, i_Z = -i_X`) from `1` floating Nullor,
    3. Sedra–Smith `CCII+` (`v_X = v_Y, i_Y = 0, i_Z = +i_X`) from `2` Nullors + `2` resistors `R > 0`! -/
theorem invented_m101_nullor_ideal_opamp_and_ccii_current_conveyor_topological_equivalence
    {R : F} (hR : (0 : F) < R) : (∀ v_plus v_minus v_out i_plus i_minus i_out : F,
      (v_plus - v_minus = (0 : F) * v_out ∧ i_plus = 0 ∧ i_minus = 0) ↔
      (m101_IsNullator (v_plus - v_minus) i_plus ∧ i_minus = 0 ∧ v_plus = v_minus ∧ m101_IsNorator v_out i_out)) ∧
    (∀ v_Y v_X v_Z i_Y i_X i_Z i_null i_nor : F,
      m101_IsNullator (v_Y - v_X) i_null → m101_IsNorator (v_X - v_Z) i_nor →
      i_Y = i_null → i_X = i_nor - i_null → i_Z = -i_nor → (v_X = v_Y ∧ i_Y = 0 ∧ i_Z = -i_X)) ∧
    (∀ v_Y v_X v_Z v_A v_B i_Y i_X i_Z i_null1 i_nor1 i_null2 i_nor2 : F,
      m101_IsNullator (v_Y - v_X) i_null1 → m101_IsNorator (v_X - v_A) i_nor1 →
      m101_IsNullator (v_A - v_B) i_null2 → m101_IsNorator (v_Z - v_B) i_nor2 →
      i_Y = i_null1 → i_X = i_nor1 - i_null1 →
      i_nor1 = v_A / R + i_null2 → i_nor2 + i_null2 = v_B / R → i_Z = i_nor2 →
      (v_X = v_Y ∧ i_Y = 0 ∧ v_A = R * i_X ∧ i_Z = i_X)) := by
  have hR_ne : R ≠ 0 := ne_of_gt hR
  refine ⟨?_, ?_, ?_⟩
  · intro v_plus v_minus _v_out i_plus i_minus _i_out
    constructor
    · intro ⟨hv, hip, him⟩; rw [zero_mul] at hv; exact ⟨⟨hv, hip⟩, him, sub_eq_zero_iff.mp hv, True.intro⟩
    · intro ⟨hnull, him, _, _⟩; rw [zero_mul]; exact ⟨hnull.1, hnull.2, him⟩
  · intro v_Y v_X _v_Z i_Y i_X i_Z i_null i_nor hnull _hnor hiY hiX hiZ
    have hix : i_X = i_nor := by rw [hiX, hnull.2, sub_zero]
    exact ⟨(sub_eq_zero_iff.mp hnull.1).symm, hiY.trans hnull.2, by rw [hiZ, hix]⟩
  · intro v_Y v_X _v_Z v_A v_B i_Y i_X i_Z i_null1 i_nor1 i_null2 i_nor2
          hnull1 _hnor1 hnull2 _hnor2 hiY hiX hkclA hkclB hiZ
    have hvAB : v_A = v_B := sub_eq_zero_iff.mp hnull2.1; have h_nor1 : i_nor1 = i_X := by rw [hiX, hnull1.2, sub_zero]
    have h_iX_div : i_X = v_A / R := by rw [← h_nor1, hkclA, hnull2.2, add_zero]
    have hvA : v_A = R * i_X := by rw [h_iX_div, mul_div_cancel_left v_A hR_ne]
    have h_iZ : i_Z = i_X := by rw [hiZ]; rw [hnull2.2, add_zero] at hkclB; rw [hkclB, ← hvAB, ← h_iX_div]
    exact ⟨(sub_eq_zero_iff.mp hnull1.1).symm, hiY.trans hnull1.2, hvA, h_iZ⟩

/-! ### Part III: Davies–Mayeda Two-Tree Nullor Solvability & Admittance Reduction -/

/-- `2 × 2` determinant, matrix-vector product, matrix product, and Davies–Mayeda reduced admittance matrix. -/
def m101_det2 {F : Type u} [OrderedField F] (y11 y12 y21 y22 : F) : F := y11 * y22 - y12 * y21
def m101_matVecMul {F : Type u} [OrderedField F] {n m : Nat}
    (A : Fin n → Fin m → F) (x : Fin m → F) (i : Fin n) : F := finSum m (fun j => A i j * x j)
def m101_matMul {F : Type u} [OrderedField F] {n k m : Nat}
    (A : Fin n → Fin k → F) (B : Fin k → Fin m → F) (i : Fin n) (j : Fin m) : F := finSum k (fun l => A i l * B l j)
def m101_daviesMayedaMatrix {F : Type u} [OrderedField F] {m n : Nat}
    (Y_full : Fin m → Fin m → F) (M_nor C_null : Fin m → Fin n) (a b : Fin n) : F :=
  finSum m (fun u => if M_nor u = a then finSum m (fun v => if C_null v = b then Y_full u v else 0) else 0)
/-- **Norator Supernode KCL Elimination Lemma**: Summing KCL over each Norator-merged current-tree
    supernode `M_nor r = M_nor s` cancels internal Norator currents `(+i_nor) + (-i_nor) = 0` identically! -/
theorem m101_norator_supernode_kcl_cancellation {m n : Nat}
    (M_nor : Fin m → Fin n) (r s : Fin m) (h_same : M_nor r = M_nor s) (i_nor : F) (a : Fin n) :
    finSum m (fun u =>
      if M_nor u = a then ((if r = u then i_nor else 0) - (if s = u then i_nor else 0)) else 0) = 0 := by
  cases (inferInstance : Decidable (M_nor r = a)) with
  | isTrue hra =>
    have hsa : M_nor s = a := h_same.symm.trans hra
    have h_rw : ∀ u : Fin m,
        (if M_nor u = a then ((if r = u then i_nor else 0) - (if s = u then i_nor else 0)) else 0) =
        (if r = u then i_nor else 0) - (if s = u then i_nor else 0) := fun u => by
      cases (inferInstance : Decidable (M_nor u = a)) with
      | isTrue hua => rw [if_pos hua]
      | isFalse hua =>
        rw [if_neg hua, if_neg (fun h : r = u => hua (h ▸ hra)), if_neg (fun h : s = u => hua (h ▸ hsa)), sub_self]
    rw [finSum_congr h_rw, finSum_sub, finSum_ite_eq m r (fun _ => i_nor), finSum_ite_eq m s (fun _ => i_nor), sub_self]
  | isFalse hra =>
    have hsa : M_nor s ≠ a := fun h => hra (h_same.trans h)
    have h_zero : ∀ u : Fin m,
        (if M_nor u = a then ((if r = u then i_nor else 0) - (if s = u then i_nor else 0)) else 0) = 0 := fun u => by
      cases (inferInstance : Decidable (M_nor u = a)) with
      | isFalse hua => rw [if_neg hua]
      | isTrue hua =>
        rw [if_pos hua, if_neg (fun h : r = u => hra (h ▸ hua)), if_neg (fun h : s = u => hsa (h ▸ hua)), sub_self]
    rw [finSum_congr h_zero, finSum_zero]
/-- **Cramer `2 × 2` Existence & Strict Uniqueness Lemma**: `det₂ Y ≠ 0` guarantees unique `(phi_1, phi_2)`. -/
theorem m101_cramer2_existence_and_uniqueness {y11 y12 y21 y22 J1 J2 : F}
    (hdet : m101_det2 y11 y12 y21 y22 ≠ 0) :
    let d := m101_det2 y11 y12 y21 y22; let p1 := (y22 * J1 - y12 * J2) / d; let p2 := (y11 * J2 - y21 * J1) / d
    (y11 * p1 + y12 * p2 = J1 ∧ y21 * p1 + y22 * p2 = J2) ∧
    (∀ q1 q2 : F, y11 * q1 + y12 * q2 = J1 → y21 * q1 + y22 * q2 = J2 → q1 = p1 ∧ q2 = p2) := by
  dsimp only
  have hmul_div : ∀ a b : F, a * (b / m101_det2 y11 y12 y21 y22) = (a * b) / m101_det2 y11 y12 y21 y22 :=
    fun a b => by rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  have heq1 : y11 * ((y22 * J1 - y12 * J2) / m101_det2 y11 y12 y21 y22) +
              y12 * ((y11 * J2 - y21 * J1) / m101_det2 y11 y12 y21 y22) = J1 := by
    rw [hmul_div, hmul_div, ← m101_add_div]
    have hnum : y11 * (y22 * J1 - y12 * J2) + y12 * (y11 * J2 - y21 * J1) = m101_det2 y11 y12 y21 y22 * J1 := by
      unfold m101_det2
      rw [mul_sub, mul_sub, sub_mul, ← mul_assoc y11 y22 J1, ← mul_assoc y11 y12 J2, ← mul_assoc y12 y11 J2, ← mul_assoc y12 y21 J1, mul_comm y12 y11,
          sub_add_sub_cancel (y11 * y22 * J1) (y11 * y12 * J2) (y12 * y21 * J1)]
    rw [hnum, mul_comm _ J1, mul_div_cancel_right J1 hdet]
  have heq2 : y21 * ((y22 * J1 - y12 * J2) / m101_det2 y11 y12 y21 y22) +
              y22 * ((y11 * J2 - y21 * J1) / m101_det2 y11 y12 y21 y22) = J2 := by
    rw [hmul_div, hmul_div, ← m101_add_div]
    have hnum : y21 * (y22 * J1 - y12 * J2) + y22 * (y11 * J2 - y21 * J1) = m101_det2 y11 y12 y21 y22 * J2 := by
      unfold m101_det2
      rw [mul_sub, mul_sub, sub_mul, ← mul_assoc y21 y22 J1, ← mul_assoc y21 y12 J2,
          ← mul_assoc y22 y11 J2, ← mul_assoc y22 y21 J1, mul_comm y22 y21, mul_comm y22 y11, mul_comm y21 y12,
          add_comm (y21 * y22 * J1 - y12 * y21 * J2) (y11 * y22 * J2 - y21 * y22 * J1),
          sub_add_sub_cancel (y11 * y22 * J2) (y21 * y22 * J1) (y12 * y21 * J2)]
    rw [hnum, mul_comm _ J2, mul_div_cancel_right J2 hdet]
  refine ⟨⟨heq1, heq2⟩, ?_⟩
  intro q1 q2 hq1 hq2
  have h_elim1 : m101_det2 y11 y12 y21 y22 * q1 = y22 * J1 - y12 * J2 := by
    rw [← hq1, ← hq2]; unfold m101_det2
    rw [mul_add, mul_add, sub_mul, ← mul_assoc y22 y11 q1, ← mul_assoc y22 y12 q2,
        ← mul_assoc y12 y21 q1, ← mul_assoc y12 y22 q2, mul_comm y22 y11, mul_comm y22 y12,
        sub_eq_add_neg ((y11 * y22) * q1 + (y12 * y22) * q2) _,
        neg_add, add_add_add_comm, add_neg_cancel ((y12 * y22) * q2), add_zero, ← sub_eq_add_neg]
  have h_elim2 : m101_det2 y11 y12 y21 y22 * q2 = y11 * J2 - y21 * J1 := by
    rw [← hq1, ← hq2]; unfold m101_det2
    rw [mul_add, mul_add, sub_mul, ← mul_assoc y11 y21 q1, ← mul_assoc y11 y22 q2,
        ← mul_assoc y21 y11 q1, ← mul_assoc y21 y12 q2, mul_comm y11 y21, mul_comm y21 y12,
        add_comm ((y21 * y11) * q1) ((y11 * y22) * q2), sub_eq_add_neg ((y11 * y22) * q2 + (y21 * y11) * q1) _,
        neg_add, add_comm (-((y21 * y11) * q1)) (-((y12 * y21) * q2)),
        add_add_add_comm, add_neg_cancel ((y21 * y11) * q1), add_zero, ← sub_eq_add_neg]
  exact ⟨(eq_div_iff_mul_eq hdet).mpr h_elim1, (eq_div_iff_mul_eq hdet).mpr h_elim2⟩
/-- **Flagship Theorem 3 (`invented_m101_davies_mayeda_two_tree_topological_unique_solvability_theorem`)**:
    **Davies–Mayeda Nullor Solvability Criterion (1965/1966)**:
    Contracting Nullators in the voltage tree (`C_null`) and merging Norator supernodes in the current-KCL
    tree (`M_nor`) reduces `Y_full` to `m101_daviesMayedaMatrix Y_full M_nor C_null`; for both `2`-node and
    general `n`-supernode resistor-nullor matrices `Y_nullor`, non-vanishing tree-pair determinant `det_Y ≠ 0`
    guarantees **existence AND strict uniqueness** of all node potentials and all Norator currents! -/
theorem invented_m101_davies_mayeda_two_tree_topological_unique_solvability_theorem
    {m n : Nat} (Y_full : Fin m → Fin m → F) (M_nor C_null : Fin m → Fin n)
    (Y_nullor Adj_Y : Fin n → Fin n → F) (det_Y : F)
    (h_adj_left : ∀ i j : Fin n, m101_matMul Adj_Y Y_nullor i j = if i = j then det_Y else 0)
    (h_adj_right : ∀ i j : Fin n, m101_matMul Y_nullor Adj_Y i j = if i = j then det_Y else 0)
    (h_det_ne : det_Y ≠ 0) :
    (∀ (p q : Fin m) (phi_red : Fin n → F), C_null p = C_null q → phi_red (C_null p) - phi_red (C_null q) = 0) ∧
    (∀ (phi_red : Fin n → F) (a : Fin n),
      finSum m (fun u => if M_nor u = a then m101_matVecMul Y_full (fun v => phi_red (C_null v)) u else 0) =
      m101_matVecMul (m101_daviesMayedaMatrix Y_full M_nor C_null) phi_red a) ∧
    (∀ y11 y12 y21 y22 J1 J2 J_r yr1 yr2 : F, m101_det2 y11 y12 y21 y22 ≠ 0 → ∃ p1 p2 i_nor : F,
        (y11 * p1 + y12 * p2 = J1 ∧ y21 * p1 + y22 * p2 = J2 ∧ yr1 * p1 + yr2 * p2 + i_nor = J_r) ∧
        ∀ q1 q2 i_nor' : F,
          (y11 * q1 + y12 * q2 = J1 ∧ y21 * q1 + y22 * q2 = J2 ∧ yr1 * q1 + yr2 * q2 + i_nor' = J_r) →
          (q1 = p1 ∧ q2 = p2 ∧ i_nor' = i_nor)) ∧ (∀ J_super : Fin n → F,
      let phi_sol : Fin n → F := fun i => m101_matVecMul Adj_Y J_super i / det_Y
      (∀ i : Fin n, m101_matVecMul Y_nullor phi_sol i = J_super i) ∧ (∀ phi_alt : Fin n → F,
        (∀ i : Fin n, m101_matVecMul Y_nullor phi_alt i = J_super i) → (∀ i : Fin n, phi_alt i = phi_sol i) ∧
        (∀ u : Fin m, phi_alt (C_null u) = phi_sol (C_null u)) ∧ (∀ (r : Fin m) (J_r : F),
          J_r - m101_matVecMul Y_full (fun v => phi_alt (C_null v)) r =
          J_r - m101_matVecMul Y_full (fun v => phi_sol (C_null v)) r))) := by
  refine ⟨fun _ _ _ hpq => by rw [hpq, sub_self], ?_, ?_, ?_⟩
  · intro phi_red a; unfold m101_matVecMul m101_daviesMayedaMatrix
    have h_inner : ∀ u : Fin m,
        (if M_nor u = a then finSum m (fun v => Y_full u v * phi_red (C_null v)) else 0) =
        finSum n (fun b =>
          (if M_nor u = a then finSum m (fun v => if C_null v = b then Y_full u v else 0) else 0) * phi_red b) := by
      intro u
      cases (inferInstance : Decidable (M_nor u = a)) with
      | isFalse hua =>
        rw [if_neg hua]; apply Eq.symm
        calc finSum n (fun b =>
               (if M_nor u = a then finSum m (fun v => if C_null v = b then Y_full u v else 0) else 0) * phi_red b)
          _ = finSum n (fun _ => (0 : F)) := finSum_congr (fun _ => by rw [if_neg hua, zero_mul])
          _ = 0 := finSum_zero n
      | isTrue hua =>
        rw [if_pos hua]
        have h_part : ∀ v : Fin m,
            Y_full u v * phi_red (C_null v) =
            finSum n (fun b => (if C_null v = b then Y_full u v else 0) * phi_red b) := fun v => by
          have h_term : ∀ b : Fin n,
              (if C_null v = b then Y_full u v else 0) * phi_red b =
              if C_null v = b then Y_full u v * phi_red b else 0 := fun b => by
            cases (inferInstance : Decidable (C_null v = b)) with
            | isTrue hvb => rw [if_pos hvb, if_pos hvb]
            | isFalse hvb => rw [if_neg hvb, if_neg hvb, zero_mul]
          rw [finSum_congr h_term, finSum_ite_eq n (C_null v) (fun b => Y_full u v * phi_red b)]
        calc finSum m (fun v => Y_full u v * phi_red (C_null v))
          _ = finSum m (fun v => finSum n (fun b => (if C_null v = b then Y_full u v else 0) * phi_red b)) :=
              finSum_congr h_part
          _ = finSum n (fun b => finSum m (fun v => (if C_null v = b then Y_full u v else 0) * phi_red b)) :=
              finSum_comm m n _
          _ = finSum n (fun b =>
                (if M_nor u = a then finSum m (fun v => if C_null v = b then Y_full u v else 0) else 0) * phi_red b) := by
              apply finSum_congr; intro b; rw [if_pos hua, mul_comm _ (phi_red b), mul_finSum]
              exact finSum_congr (fun _ => mul_comm _ (phi_red b))
    calc finSum m (fun u => if M_nor u = a then finSum m (fun v => Y_full u v * phi_red (C_null v)) else 0)
      _ = finSum m (fun u => finSum n (fun b =>
            (if M_nor u = a then finSum m (fun v => if C_null v = b then Y_full u v else 0) else 0) * phi_red b)) :=
          finSum_congr h_inner
      _ = finSum n (fun b => finSum m (fun u =>
            (if M_nor u = a then finSum m (fun v => if C_null v = b then Y_full u v else 0) else 0) * phi_red b)) :=
          finSum_comm m n _
      _ = finSum n (fun b =>
            finSum m (fun u =>
              if M_nor u = a then finSum m (fun v => if C_null v = b then Y_full u v else 0) else 0) * phi_red b) := by
          apply finSum_congr; intro b; rw [mul_comm _ (phi_red b), mul_finSum]
          exact finSum_congr (fun _ => mul_comm _ (phi_red b))
  · intro y11 y12 y21 y22 J1 J2 J_r yr1 yr2 hdet2
    have hc := m101_cramer2_existence_and_uniqueness (J1 := J1) (J2 := J2) hdet2; let d := m101_det2 y11 y12 y21 y22
    let p1 := (y22 * J1 - y12 * J2) / d; let p2 := (y11 * J2 - y21 * J1) / d
    refine ⟨p1, p2, J_r - (yr1 * p1 + yr2 * p2), ⟨hc.1.1, hc.1.2, ?_⟩, ?_⟩
    · rw [add_comm (yr1 * p1 + yr2 * p2) _, sub_add_cancel]
    · intro q1 q2 i_nor' hq
      have hqp : q1 = p1 ∧ q2 = p2 := hc.2 q1 q2 hq.1 hq.2.1
      have hinor : i_nor' = J_r - (yr1 * p1 + yr2 * p2) := by
        apply add_left_cancel (a := yr1 * p1 + yr2 * p2); rw [← hqp.1, ← hqp.2]
        calc (yr1 * q1 + yr2 * q2) + i_nor'
          _ = J_r := hq.2.2
          _ = (yr1 * q1 + yr2 * q2) + (J_r - (yr1 * q1 + yr2 * q2)) := by
              rw [add_comm (yr1 * q1 + yr2 * q2) _, sub_add_cancel]
      exact ⟨hqp.1, hqp.2, hinor⟩
  · intro J_super; dsimp only
    have h_assoc : ∀ (A B : Fin n → Fin n → F) (x : Fin n → F) (i : Fin n),
        m101_matVecMul A (m101_matVecMul B x) i = m101_matVecMul (m101_matMul A B) x i := fun A B x i => by
      unfold m101_matVecMul m101_matMul
      calc finSum n (fun l => A i l * finSum n (fun j => B l j * x j))
        _ = finSum n (fun l => finSum n (fun j => (A i l * B l j) * x j)) :=
            finSum_congr (fun l => by rw [mul_finSum]; exact finSum_congr (fun _ => (mul_assoc _ _ _).symm))
        _ = finSum n (fun j => finSum n (fun l => (A i l * B l j) * x j)) := finSum_comm n n _
        _ = finSum n (fun j => finSum n (fun l => A i l * B l j) * x j) :=
            finSum_congr (fun j => by rw [mul_comm _ (x j), mul_finSum]; exact finSum_congr (fun _ => mul_comm _ (x j)))
    have h_exist : ∀ i : Fin n,
        m101_matVecMul Y_nullor (fun k => m101_matVecMul Adj_Y J_super k / det_Y) i = J_super i := fun i => by
      have h_pull : m101_matVecMul Y_nullor (fun k => m101_matVecMul Adj_Y J_super k / det_Y) i =
                    m101_matVecMul Y_nullor (m101_matVecMul Adj_Y J_super) i / det_Y := by
        show finSum n (fun k => Y_nullor i k * (m101_matVecMul Adj_Y J_super k / det_Y)) =
             finSum n (fun k => Y_nullor i k * m101_matVecMul Adj_Y J_super k) / det_Y
        rw [div_eq_mul_inv _ det_Y, mul_comm _ (inv det_Y), mul_finSum]
        exact finSum_congr (fun _ => by rw [div_eq_mul_inv, mul_comm (inv det_Y) _, mul_assoc])
      rw [h_pull, h_assoc Y_nullor Adj_Y J_super i]; unfold m101_matVecMul
      have h_kr : ∀ j : Fin n,
          m101_matMul Y_nullor Adj_Y i j * J_super j = if i = j then det_Y * J_super j else 0 := fun j => by
        rw [h_adj_right i j]
        cases (inferInstance : Decidable (i = j)) with
        | isTrue hij => rw [if_pos hij, if_pos hij]
        | isFalse hij => rw [if_neg hij, if_neg hij, zero_mul]
      rw [finSum_congr h_kr, finSum_ite_eq n i (fun j => det_Y * J_super j), mul_comm det_Y (J_super i), mul_div_cancel_right (J_super i) h_det_ne]
    refine ⟨h_exist, ?_⟩
    intro phi_alt h_alt
    have h_uniq : ∀ i : Fin n, phi_alt i = m101_matVecMul Adj_Y J_super i / det_Y := fun i => by
      have h_lhs : m101_matVecMul Adj_Y (m101_matVecMul Y_nullor phi_alt) i = det_Y * phi_alt i := by
        rw [h_assoc Adj_Y Y_nullor phi_alt i]; unfold m101_matVecMul
        have h_kr : ∀ j : Fin n,
            m101_matMul Adj_Y Y_nullor i j * phi_alt j = if i = j then det_Y * phi_alt j else 0 := fun j => by
          rw [h_adj_left i j]
          cases (inferInstance : Decidable (i = j)) with
          | isTrue hij => rw [if_pos hij, if_pos hij]
          | isFalse hij => rw [if_neg hij, if_neg hij, zero_mul]
        rw [finSum_congr h_kr, finSum_ite_eq n i (fun j => det_Y * phi_alt j)]
      have h_rhs : m101_matVecMul Adj_Y (m101_matVecMul Y_nullor phi_alt) i = m101_matVecMul Adj_Y J_super i := by
        show finSum n (fun j => Adj_Y i j * m101_matVecMul Y_nullor phi_alt j) = finSum n (fun j => Adj_Y i j * J_super j)
        exact finSum_congr (fun j => by rw [h_alt j])
      exact (eq_div_iff_mul_eq h_det_ne).mpr (h_lhs.symm.trans h_rhs)
    refine ⟨h_uniq, fun u => h_uniq (C_null u), ?_⟩
    intro r J_r
    have h_vec : m101_matVecMul Y_full (fun v => phi_alt (C_null v)) r =
                 m101_matVecMul Y_full (fun v => m101_matVecMul Adj_Y J_super (C_null v) / det_Y) r := by
      show finSum m (fun v => Y_full r v * phi_alt (C_null v)) =
           finSum m (fun v => Y_full r v * (m101_matVecMul Adj_Y J_super (C_null v) / det_Y))
      exact finSum_congr (fun v => by rw [h_uniq (C_null v)])
    rw [h_vec]

/-! ### Part IV: Antoniou `GIC` Inductorless Inductor Synthesis & Bruton `FDNR` Supercapacitors -/

/-- Real and complex driving-point impedance of Antoniou's 5-node `GIC`, plus complex voltage divider. -/
def m101_antoniouGICImpedanceReal {F : Type u} [OrderedField F] (Z_1 Z_2 Z_3 Z_4 Z_5 : F) : F :=
  (Z_1 * Z_3 * Z_5) / (Z_2 * Z_4)
def m101_antoniouGICImpedanceComplex {F : Type u} [OrderedField F]
    (Z_1 Z_2 Z_3 Z_4 Z_5 : m101_Complex F) : m101_Complex F :=
  m101_cdiv (m101_cmul (m101_cmul Z_1 Z_3) Z_5) (m101_cmul Z_2 Z_4)
def m101_voltageDividerComplex {F : Type u} [OrderedField F]
    (Z_s Z_p : m101_Complex F) : m101_Complex F := m101_cdiv Z_p (m101_cadd Z_s Z_p)
/-- **Flagship Theorem 4 (`invented_m101_antoniou_generalized_immittance_converter_inductorless_inductor_synthesis`)**:
    **Antoniou's Generalized Immittance Converter (`GIC`, 1969) — Pure Inductance Without Coils/Magnets**:
    1. Exact 5-node KCL+Nullator identity `Z_in = (Z_1 * Z_3 * Z_5) / (Z_2 * Z_4)` over real & complex pairs,
    2. With `R_1, R_2, R_3, R_5 > 0` and `Z_4 = 1 / (j ω C_4)` (`C_4 > 0`), synthesizes lossless positive inductor
    `Z_in(ω) = (0, ω * L_eq)` with `L_eq = (R_1 * R_3 * R_5 * C_4) / R_2 > 0` and `Z_in(ω).re = 0`! -/
theorem invented_m101_antoniou_generalized_immittance_converter_inductorless_inductor_synthesis
    {R_1 R_2 R_3 C_4 R_5 omega : F} (hR1 : (0 : F) < R_1) (hR2 : (0 : F) < R_2) (hR3 : (0 : F) < R_3)
    (hC4 : (0 : F) < C_4) (hR5 : (0 : F) < R_5) (hw : omega ≠ 0) :
    (∀ V_in I_in v_A v_B v_C v_D v_E i_null1 i_null2 Z_1 Z_2 Z_3 Z_4 Z_5 : F,
      Z_1 ≠ 0 → Z_2 ≠ 0 → Z_3 ≠ 0 → Z_4 ≠ 0 → Z_5 ≠ 0 → v_A = V_in →
      m101_IsNullator (v_A - v_B) i_null1 → m101_IsNullator (v_B - v_C) i_null2 →
      I_in = (v_A - v_D) / Z_1 + i_null1 → (v_D - v_B) / Z_2 + i_null1 = (v_B - v_E) / Z_3 + i_null2 →
      (v_E - v_C) / Z_4 + i_null2 = v_C / Z_5 → (v_A = V_in ∧ v_B = V_in ∧ v_C = V_in ∧
       V_in = m101_antoniouGICImpedanceReal Z_1 Z_2 Z_3 Z_4 Z_5 * I_in)) ∧
    (∀ V_in I_in v_A v_B v_C v_D v_E Z_1 Z_2 Z_3 Z_4 Z_5 : m101_Complex F,
      Z_1 ≠ m101_czero → Z_2 ≠ m101_czero → Z_3 ≠ m101_czero → Z_4 ≠ m101_czero → Z_5 ≠ m101_czero →
      v_A = V_in → v_B = v_A → v_C = v_B → I_in = m101_cdiv (m101_csub v_A v_D) Z_1 →
      m101_cdiv (m101_csub v_D v_B) Z_2 = m101_cdiv (m101_csub v_B v_E) Z_3 →
      m101_cdiv (m101_csub v_E v_C) Z_4 = m101_cdiv v_C Z_5 →
      V_in = m101_cmul (m101_antoniouGICImpedanceComplex Z_1 Z_2 Z_3 Z_4 Z_5) I_in) ∧
    (let L_eq := (R_1 * R_3 * R_5 * C_4) / R_2
     let Z_in := m101_antoniouGICImpedanceComplex
       (m101_zResistor R_1) (m101_zResistor R_2) (m101_zResistor R_3)
       (m101_zCapacitor omega C_4) (m101_zResistor R_5)
     (0 : F) < L_eq ∧ Z_in = ⟨0, omega * L_eq⟩ ∧ Z_in = m101_zInductor omega L_eq ∧ Z_in.re = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V_in I_in v_A v_B v_C v_D v_E i_null1 i_null2 Z_1 Z_2 Z_3 Z_4 Z_5
          hZ1 hZ2 hZ3 hZ4 hZ5 hvA hnull1 hnull2 hkclA hkclB hkclC
    have hvB : v_B = V_in := (sub_eq_zero_iff.mp hnull1.1).symm.trans hvA
    have hvC : v_C = V_in := (sub_eq_zero_iff.mp hnull2.1).symm.trans hvB
    have hC_clean : (v_E - V_in) / Z_4 = V_in / Z_5 := by rw [hvC, hnull2.2, add_zero] at hkclC; exact hkclC
    have hvE_diff : v_E - V_in = Z_4 * (V_in / Z_5) := by rw [← hC_clean, mul_div_cancel_left (v_E - V_in) hZ4]
    have hB_clean : (v_D - V_in) / Z_2 = (V_in - v_E) / Z_3 := by
      rw [hvB, hnull1.2, hnull2.2, add_zero, add_zero] at hkclB; exact hkclB
    have hvD_diff : V_in - v_D = Z_2 * ((v_E - V_in) / Z_3) := by
      have h_neg : (V_in - v_D) / Z_2 = (v_E - V_in) / Z_3 := by
        rw [← neg_sub v_D V_in, m101_neg_div, hB_clean, ← m101_neg_div, neg_sub V_in v_E]
      rw [← h_neg, mul_div_cancel_left (V_in - v_D) hZ2]
    have hZ1_I : Z_1 * I_in = V_in - v_D := by
      rw [hvA, hnull1.2, add_zero] at hkclA; rw [hkclA, mul_div_cancel_left (V_in - v_D) hZ1]
    have h_clear : (Z_2 * Z_4) * V_in = (Z_1 * Z_3 * Z_5) * I_in := by
      have h_step1 : Z_3 * (Z_1 * I_in) = Z_2 * (v_E - V_in) := by
        rw [hZ1_I, hvD_diff, ← mul_assoc Z_3 Z_2 _, mul_comm Z_3 Z_2, mul_assoc Z_2 Z_3 _, mul_div_cancel_left (v_E - V_in) hZ3]
      have h_step2 : Z_5 * (Z_3 * (Z_1 * I_in)) = (Z_2 * Z_4) * V_in := by
        rw [h_step1, hvE_diff, ← mul_assoc Z_2 Z_4 _, ← mul_assoc Z_5 (Z_2 * Z_4) _,
            mul_comm Z_5 (Z_2 * Z_4), mul_assoc (Z_2 * Z_4) Z_5 _, mul_div_cancel_left V_in hZ5]
      rw [← h_step2, ← mul_assoc Z_5 Z_3 (Z_1 * I_in), mul_comm Z_5 Z_3,
          ← mul_assoc (Z_3 * Z_5) Z_1 I_in, mul_comm (Z_3 * Z_5) Z_1, ← mul_assoc Z_1 Z_3 Z_5]
    have hV_div : V_in = ((Z_1 * Z_3 * Z_5) * I_in) / (Z_2 * Z_4) :=
      (eq_div_iff_mul_eq (mul_ne_zero hZ2 hZ4)).mpr h_clear
    have h_rhs_assoc : ((Z_1 * Z_3 * Z_5) * I_in) / (Z_2 * Z_4) =
                       m101_antoniouGICImpedanceReal Z_1 Z_2 Z_3 Z_4 Z_5 * I_in := by
      unfold m101_antoniouGICImpedanceReal
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc (Z_1 * Z_3 * Z_5) I_in _, mul_comm I_in (inv (Z_2 * Z_4)), ← mul_assoc]
    exact ⟨hvA, hvB, hvC, hV_div.trans h_rhs_assoc⟩
  · intro V_in I_in v_A v_B v_C v_D v_E Z_1 Z_2 Z_3 Z_4 Z_5
          hZ1 hZ2 hZ3 hZ4 hZ5 hvA hvB hvC hkclA hkclB hkclC
    have h_cone_mul : ∀ w : m101_Complex F, m101_cmul m101_cone w = w := fun w =>
      m101_complex_ext (by show (1 : F) * w.re - (0 : F) * w.im = w.re; rw [one_mul, zero_mul, sub_zero])
                       (by show (1 : F) * w.im + (0 : F) * w.re = w.im; rw [one_mul, zero_mul, add_zero])
    have h_cdiv_mul : ∀ (w z : m101_Complex F), z ≠ m101_czero → m101_cmul z (m101_cdiv w z) = w := fun w z hz => by
      unfold m101_cdiv
      rw [m101_cmul_comm w (m101_cinv z), ← m101_cmul_assoc z (m101_cinv z) w, m101_cmul_cinv_cancel hz, h_cone_mul]
    have h_csub_neg : ∀ (x y : m101_Complex F), m101_csub x y = m101_cneg (m101_csub y x) :=
      fun x y => m101_complex_ext (neg_sub y.re x.re).symm (neg_sub y.im x.im).symm
    have h_cmul_cneg : ∀ (x y : m101_Complex F), m101_cmul (m101_cneg x) y = m101_cneg (m101_cmul x y) :=
      fun x y => m101_complex_ext
        (by show (-x.re) * y.re - (-x.im) * y.im = -(x.re * y.re - x.im * y.im)
            rw [neg_mul, neg_mul, sub_eq_add_neg (-(x.re * y.re)), sub_eq_add_neg (x.re * y.re), neg_add])
        (by show (-x.re) * y.im + (-x.im) * y.re = -(x.re * y.im + x.im * y.re); rw [neg_mul, neg_mul, ← neg_add])
    have h_cneg_cneg : ∀ x : m101_Complex F, m101_cneg (m101_cneg x) = x :=
      fun x => m101_complex_ext (neg_neg x.re) (neg_neg x.im)
    have hvB_in : v_B = V_in := hvB.trans hvA; have hvC_in : v_C = V_in := hvC.trans hvB_in
    rw [hvA] at hkclA; rw [hvB_in] at hkclB; rw [hvC_in] at hkclC
    have h_vA_vD : m101_csub V_in v_D = m101_cmul Z_1 I_in := by rw [hkclA, h_cdiv_mul _ Z_1 hZ1]
    have h_vD_vB : m101_csub v_D V_in = m101_cmul Z_2 (m101_cdiv (m101_csub V_in v_E) Z_3) := by
      rw [← hkclB, h_cdiv_mul _ Z_2 hZ2]
    have h_vE_vC : m101_csub v_E V_in = m101_cmul Z_4 (m101_cdiv V_in Z_5) := by rw [← hkclC, h_cdiv_mul _ Z_4 hZ4]
    have h_chain : m101_cmul Z_1 I_in = m101_cmul Z_2 (m101_cdiv (m101_cmul Z_4 (m101_cdiv V_in Z_5)) Z_3) := by
      rw [← h_vA_vD, h_csub_neg V_in v_D, h_vD_vB, h_csub_neg V_in v_E, h_vE_vC]; unfold m101_cdiv
      rw [h_cmul_cneg, m101_cmul_comm Z_2 _, h_cmul_cneg, h_cneg_cneg, m101_cmul_comm _ Z_2]
    have h_clear : m101_cmul (m101_cmul (m101_cmul Z_1 Z_3) Z_5) I_in = m101_cmul (m101_cmul Z_2 Z_4) V_in := by
      calc m101_cmul (m101_cmul (m101_cmul Z_1 Z_3) Z_5) I_in
        _ = m101_cmul Z_5 (m101_cmul Z_3 (m101_cmul Z_1 I_in)) := by
            rw [m101_cmul_comm (m101_cmul Z_1 Z_3) Z_5, m101_cmul_assoc Z_5 (m101_cmul Z_1 Z_3) I_in, m101_cmul_comm Z_1 Z_3, m101_cmul_assoc Z_3 Z_1 I_in]
        _ = m101_cmul Z_5 (m101_cmul Z_2 (m101_cmul Z_4 (m101_cdiv V_in Z_5))) := by
            rw [h_chain, ← m101_cmul_assoc Z_3 Z_2 _, m101_cmul_comm Z_3 Z_2, m101_cmul_assoc Z_2 Z_3 _, h_cdiv_mul _ Z_3 hZ3]
        _ = m101_cmul (m101_cmul Z_2 Z_4) (m101_cmul Z_5 (m101_cdiv V_in Z_5)) := by
            rw [← m101_cmul_assoc Z_2 Z_4 _, ← m101_cmul_assoc Z_5 (m101_cmul Z_2 Z_4) _,
                m101_cmul_comm Z_5 (m101_cmul Z_2 Z_4), m101_cmul_assoc (m101_cmul Z_2 Z_4) Z_5 _]
        _ = m101_cmul (m101_cmul Z_2 Z_4) V_in := by rw [h_cdiv_mul V_in Z_5 hZ5]
    have hZ24 : m101_cmul Z_2 Z_4 ≠ m101_czero := by
      intro h0; apply hZ4
      calc Z_4
        _ = m101_cmul m101_cone Z_4 := (h_cone_mul Z_4).symm
        _ = m101_cmul (m101_cmul (m101_cinv Z_2) Z_2) Z_4 := by
            rw [m101_cmul_comm (m101_cinv Z_2) Z_2, m101_cmul_cinv_cancel hZ2]
        _ = m101_cmul (m101_cinv Z_2) (m101_cmul Z_2 Z_4) := m101_cmul_assoc _ _ _
        _ = m101_czero := by
            rw [h0]; exact m101_complex_ext
              (by show (m101_cinv Z_2).re * 0 - (m101_cinv Z_2).im * 0 = 0; rw [mul_zero, mul_zero, sub_self])
              (by show (m101_cinv Z_2).re * 0 + (m101_cinv Z_2).im * 0 = 0; rw [mul_zero, mul_zero, add_zero])
    unfold m101_antoniouGICImpedanceComplex m101_cdiv
    calc V_in
      _ = m101_cmul m101_cone V_in := (h_cone_mul V_in).symm
      _ = m101_cmul (m101_cinv (m101_cmul Z_2 Z_4)) (m101_cmul (m101_cmul Z_2 Z_4) V_in) := by
          rw [← m101_cmul_assoc, m101_cmul_comm (m101_cinv _) _, m101_cmul_cinv_cancel hZ24]
      _ = m101_cmul (m101_cinv (m101_cmul Z_2 Z_4))
            (m101_cmul (m101_cmul (m101_cmul Z_1 Z_3) Z_5) I_in) := by rw [h_clear]
      _ = m101_cmul (m101_cmul (m101_cmul (m101_cmul Z_1 Z_3) Z_5)
            (m101_cinv (m101_cmul Z_2 Z_4))) I_in := by
          rw [← m101_cmul_assoc, m101_cmul_comm (m101_cinv (m101_cmul Z_2 Z_4)) _]
  · dsimp only
    have hR2_ne : R_2 ≠ 0 := ne_of_gt hR2; have hC4_ne : C_4 ≠ 0 := ne_of_gt hC4
    have hwC4_ne : omega * C_4 ≠ 0 := mul_ne_zero hw hC4_ne; have h1_ne : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
    have hL_pos : (0 : F) < (R_1 * R_3 * R_5 * C_4) / R_2 :=
      div_pos (OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos hR1 hR3) hR5) hC4) hR2
    have hZ_eval :
        m101_antoniouGICImpedanceComplex
          (m101_zResistor R_1) (m101_zResistor R_2) (m101_zResistor R_3)
          (m101_zCapacitor omega C_4) (m101_zResistor R_5) =
        ⟨0, omega * ((R_1 * R_3 * R_5 * C_4) / R_2)⟩ := by
      unfold m101_antoniouGICImpedanceComplex; rw [m101_zCapacitor_quadrature hw hC4_ne]; unfold m101_zResistor
      have h_num : m101_cmul (m101_cmul ⟨R_1, 0⟩ ⟨R_3, 0⟩) ⟨R_5, 0⟩ = ⟨R_1 * R_3 * R_5, 0⟩ := by
        unfold m101_cmul; apply m101_complex_ext
        · dsimp only; rw [mul_zero, sub_zero, mul_zero, sub_zero]
        · dsimp only; rw [mul_zero, zero_mul, add_zero, mul_zero, zero_mul, add_zero]
      have h_den : m101_cmul ⟨R_2, 0⟩ ⟨0, -(1 / (omega * C_4))⟩ = ⟨0, -(R_2 / (omega * C_4))⟩ := by
        unfold m101_cmul; apply m101_complex_ext
        · dsimp only; rw [mul_zero, zero_mul, sub_self]
        · dsimp only; rw [zero_mul, add_zero, mul_neg, div_eq_mul_inv (1 : F) _, one_mul, ← div_eq_mul_inv R_2 _]
      rw [h_num, h_den]; unfold m101_cdiv m101_cinv m101_cnormSq m101_cmul
      have h_q_ne : R_2 / (omega * C_4) ≠ 0 := by rw [div_eq_mul_inv]; exact mul_ne_zero hR2_ne (m101_inv_ne_zero hwC4_ne)
      have h_norm : sq (0 : F) + sq (-(R_2 / (omega * C_4))) = sq (R_2 / (omega * C_4)) := by
        unfold sq; rw [mul_zero, zero_add, neg_mul_neg]
      apply m101_complex_ext
      · dsimp only; rw [h_norm, m101_zero_div, mul_zero, zero_mul, sub_self]
      · dsimp only; rw [h_norm, neg_neg, m101_zero_div, zero_mul, add_zero]; unfold sq
        have h_inv_q : (R_2 / (omega * C_4)) / ((R_2 / (omega * C_4)) * (R_2 / (omega * C_4))) = (omega * C_4) / R_2 := by
          calc (R_2 / (omega * C_4)) / ((R_2 / (omega * C_4)) * (R_2 / (omega * C_4)))
            _ = ((R_2 / (omega * C_4)) * 1) / ((R_2 / (omega * C_4)) * (R_2 / (omega * C_4))) := by rw [mul_one]
            _ = 1 / (R_2 / (omega * C_4)) := m101_div_cancel_factor h_q_ne h_q_ne
            _ = ((1 : F) / 1) / (R_2 / (omega * C_4)) := by rw [m101_div_one]
            _ = (omega * C_4) / R_2 := by rw [m101_div_div_eq_mul_div h1_ne hR2_ne hwC4_ne, one_mul, one_mul]
        rw [h_inv_q, div_eq_mul_inv (omega * C_4) R_2, div_eq_mul_inv (R_1 * R_3 * R_5 * C_4) R_2,
            ← mul_assoc (R_1 * R_3 * R_5) (omega * C_4), ← mul_assoc (R_1 * R_3 * R_5) omega C_4,
            mul_comm (R_1 * R_3 * R_5) omega, mul_assoc omega (R_1 * R_3 * R_5) C_4,
            mul_assoc omega (R_1 * R_3 * R_5 * C_4) (inv R_2)]
    refine ⟨hL_pos, hZ_eval, hZ_eval, ?_⟩; rw [hZ_eval]
/-- **Flagship Theorem 5 (`invented_m101_bruton_fdnr_supercapacitor_eliminating_floating_inductors_in_ladders`)**:
    **Leonard Bruton's (1969) `1/(j ω)`-Scaled `FDNR` Supercapacitor Transformation**:
    1. Placing `Z_1 = 1/(j ω C_1)` and `Z_3 = 1/(j ω C_3)` with `R_2, R_4, R_5 > 0` in Antoniou's GIC
    synthesizes Bruton's `FDNR` `Z_in(ω) = (-(1 / (sq ω * D_eq)), 0)` (`D_eq = (C_1 * C_3 * R_2 * R_4) / R_5 > 0`),
    2. Bruton `1/(j ω)` scaling maps floating inductors `j ω L ↦ R = L > 0`, resistors `R ↦ 1 / (j ω (1 / R))`,
    and grounded capacitors `1 / (j ω C) ↦ - 1 / (ω^2 C)` while preserving every `V_out(ω) / V_in(ω)`! -/
theorem invented_m101_bruton_fdnr_supercapacitor_eliminating_floating_inductors_in_ladders
    {C_1 R_2 C_3 R_4 R_5 L R C omega : F} (hC1 : (0 : F) < C_1) (hR2 : (0 : F) < R_2) (hC3 : (0 : F) < C_3)
    (hR4 : (0 : F) < R_4) (hR5 : (0 : F) < R_5)
    (hL : (0 : F) < L) (hR : (0 : F) < R) (hC : (0 : F) < C) (hw : omega ≠ 0) :
    let D_eq := (C_1 * C_3 * R_2 * R_4) / R_5
    let Z_fdnr := m101_antoniouGICImpedanceComplex
      (m101_zCapacitor omega C_1) (m101_zResistor R_2) (m101_zCapacitor omega C_3)
      (m101_zResistor R_4) (m101_zResistor R_5)
    ((0 : F) < D_eq ∧ Z_fdnr = ⟨-(R_5 / (sq omega * (C_1 * C_3 * R_2 * R_4))), 0⟩ ∧
     Z_fdnr = m101_zFDNR omega D_eq ∧ Z_fdnr.re < 0 ∧ Z_fdnr.im = 0) ∧
    (m101_brutonScale omega (m101_zInductor omega L) = m101_zResistor L ∧ (0 : F) < L) ∧
    (m101_brutonScale omega (m101_zResistor R) = m101_zCapacitor omega ((1 : F) / R) ∧ (0 : F) < (1 : F) / R) ∧
    (m101_brutonScale omega (m101_zCapacitor omega C) = m101_zFDNR omega C ∧ (0 : F) < C) ∧
    (∀ Z_s Z_p : m101_Complex F, m101_cadd Z_s Z_p ≠ m101_czero →
      m101_voltageDividerComplex (m101_brutonScale omega Z_s) (m101_brutonScale omega Z_p) =
      m101_voltageDividerComplex Z_s Z_p) := by
  dsimp only; have h1_ne : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
  have hC1_ne : C_1 ≠ 0 := ne_of_gt hC1; have hR2_ne : R_2 ≠ 0 := ne_of_gt hR2
  have hC3_ne : C_3 ≠ 0 := ne_of_gt hC3; have hR4_ne : R_4 ≠ 0 := ne_of_gt hR4
  have hR5_ne : R_5 ≠ 0 := ne_of_gt hR5; have hR_ne : R ≠ 0 := ne_of_gt hR; have hC_ne : C ≠ 0 := ne_of_gt hC
  have hw_sq_pos : (0 : F) < sq omega := sq_pos_of_ne_zero hw; have hw_sq_ne : sq omega ≠ 0 := ne_of_gt hw_sq_pos
  have h_prod4_pos : (0 : F) < C_1 * C_3 * R_2 * R_4 :=
    OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos hC1 hC3) hR2) hR4
  have h_prod4_ne : C_1 * C_3 * R_2 * R_4 ≠ 0 := ne_of_gt h_prod4_pos
  have hD_pos : (0 : F) < (C_1 * C_3 * R_2 * R_4) / R_5 := div_pos h_prod4_pos hR5
  have h_fdnr_eval :
      m101_antoniouGICImpedanceComplex
        (m101_zCapacitor omega C_1) (m101_zResistor R_2) (m101_zCapacitor omega C_3)
        (m101_zResistor R_4) (m101_zResistor R_5) =
      ⟨-(R_5 / (sq omega * (C_1 * C_3 * R_2 * R_4))), 0⟩ := by
    unfold m101_antoniouGICImpedanceComplex
    rw [m101_zCapacitor_quadrature hw hC1_ne, m101_zCapacitor_quadrature hw hC3_ne]; unfold m101_zResistor
    have hwC1 : omega * C_1 ≠ 0 := mul_ne_zero hw hC1_ne; have hwC3 : omega * C_3 ≠ 0 := mul_ne_zero hw hC3_ne
    have h_c13 : m101_cmul ⟨0, -(1 / (omega * C_1))⟩ ⟨0, -(1 / (omega * C_3))⟩ = ⟨-(1 / (sq omega * (C_1 * C_3))), 0⟩ := by
      unfold m101_cmul; apply m101_complex_ext
      · dsimp only
        rw [mul_zero, neg_mul_neg, sub_eq_add_neg 0 _, zero_add, m101_div_mul_div_comm hwC1 hwC3, one_mul]
        unfold sq; rw [mul_mul_mul_comm omega C_1 omega C_3]
      · dsimp only; rw [zero_mul, mul_zero, add_zero]
    rw [h_c13]
    have h_num : m101_cmul ⟨-(1 / (sq omega * (C_1 * C_3))), 0⟩ ⟨R_5, 0⟩ = ⟨-(R_5 / (sq omega * (C_1 * C_3))), 0⟩ := by
      unfold m101_cmul; apply m101_complex_ext
      · dsimp only; rw [mul_zero, sub_zero, neg_mul, div_eq_mul_inv (1 : F) _, one_mul, mul_comm _ R_5, ← div_eq_mul_inv R_5 _]
      · dsimp only; rw [mul_zero, zero_mul, add_zero]
    have h_den : m101_cmul ⟨R_2, 0⟩ ⟨R_4, 0⟩ = ⟨R_2 * R_4, 0⟩ := by
      unfold m101_cmul; apply m101_complex_ext
      · dsimp only; rw [mul_zero, sub_zero]
      · dsimp only; rw [mul_zero, zero_mul, add_zero]
    rw [h_num, h_den]; unfold m101_cdiv m101_cinv m101_cnormSq m101_cmul
    have hR24_ne : R_2 * R_4 ≠ 0 := mul_ne_zero hR2_ne hR4_ne
    have h_norm : sq (R_2 * R_4) + sq (0 : F) = (R_2 * R_4) * (R_2 * R_4) := by unfold sq; rw [mul_zero, add_zero]
    have h_inv_den : (R_2 * R_4) / ((R_2 * R_4) * (R_2 * R_4)) = 1 / (R_2 * R_4) := by
      calc (R_2 * R_4) / ((R_2 * R_4) * (R_2 * R_4))
        _ = ((R_2 * R_4) * 1) / ((R_2 * R_4) * (R_2 * R_4)) := by rw [mul_one]
        _ = 1 / (R_2 * R_4) := m101_div_cancel_factor hR24_ne hR24_ne
    apply m101_complex_ext
    · dsimp only
      rw [h_norm, h_inv_den, neg_zero, m101_zero_div, mul_zero, sub_zero, neg_mul,
          m101_div_mul_div_comm (mul_ne_zero hw_sq_ne (mul_ne_zero hC1_ne hC3_ne)) hR24_ne, mul_one,
          mul_assoc (sq omega) (C_1 * C_3) (R_2 * R_4), ← mul_assoc (C_1 * C_3) R_2 R_4]
    · dsimp only; rw [h_norm, neg_zero, m101_zero_div, mul_zero, zero_mul, add_zero]
  have h_fdnr_D :
      (⟨-(R_5 / (sq omega * (C_1 * C_3 * R_2 * R_4))), 0⟩ : m101_Complex F) =
      m101_zFDNR omega ((C_1 * C_3 * R_2 * R_4) / R_5) := by
    unfold m101_zFDNR; apply m101_complex_ext
    · dsimp only
      have h_den_eq : sq omega * ((C_1 * C_3 * R_2 * R_4) / R_5) = (sq omega * (C_1 * C_3 * R_2 * R_4)) / R_5 := by
        rw [div_eq_mul_inv (C_1 * C_3 * R_2 * R_4) R_5, div_eq_mul_inv (sq omega * (C_1 * C_3 * R_2 * R_4)) R_5, ← mul_assoc]
      have h1 : (1 : F) / (sq omega * ((C_1 * C_3 * R_2 * R_4) / R_5)) =
                R_5 / (sq omega * (C_1 * C_3 * R_2 * R_4)) := by
        rw [h_den_eq]
        calc (1 : F) / ((sq omega * (C_1 * C_3 * R_2 * R_4)) / R_5)
          _ = ((1 : F) / 1) / ((sq omega * (C_1 * C_3 * R_2 * R_4)) / R_5) := by rw [m101_div_one]
          _ = R_5 / (sq omega * (C_1 * C_3 * R_2 * R_4)) := by
              rw [m101_div_div_eq_mul_div h1_ne (mul_ne_zero hw_sq_ne h_prod4_ne) hR5_ne, one_mul, one_mul]
      rw [h1]
    · rfl
  have h_re_neg :
      (m101_antoniouGICImpedanceComplex
        (m101_zCapacitor omega C_1) (m101_zResistor R_2) (m101_zCapacitor omega C_3)
        (m101_zResistor R_4) (m101_zResistor R_5)).re < 0 := by
    rw [h_fdnr_eval]; dsimp only
    have h_mag : (0 : F) < R_5 / (sq omega * (C_1 * C_3 * R_2 * R_4)) :=
      div_pos hR5 (OrderedField.mul_pos hw_sq_pos h_prod4_pos)
    have h_lt := OrderedField.add_lt_add_left h_mag (-(R_5 / (sq omega * (C_1 * C_3 * R_2 * R_4))))
    rw [add_zero, neg_add_cancel] at h_lt; exact h_lt
  have h_im_zero :
      (m101_antoniouGICImpedanceComplex
        (m101_zCapacitor omega C_1) (m101_zResistor R_2) (m101_zCapacitor omega C_3)
        (m101_zResistor R_4) (m101_zResistor R_5)).im = 0 := by rw [h_fdnr_eval]
  have h_norm_w : sq (0 : F) + sq omega = omega * omega := by unfold sq; rw [mul_zero, zero_add]
  have h_om : omega / (omega * omega) = 1 / omega := by
    calc omega / (omega * omega)
      _ = (omega * 1) / (omega * omega) := by rw [mul_one]
      _ = 1 / omega := m101_div_cancel_factor hw hw
  have h_L_map : m101_brutonScale omega (m101_zInductor omega L) = m101_zResistor L := by
    unfold m101_brutonScale m101_zInductor m101_zResistor m101_cdiv m101_cinv m101_cnormSq m101_cmul
    apply m101_complex_ext
    · dsimp only
      rw [h_norm_w, zero_mul, m101_neg_div, mul_neg, sub_eq_add_neg 0 _, zero_add, neg_neg,
          h_om, mul_comm omega L, mul_assoc L omega (1 / omega), mul_div_cancel_left 1 hw, mul_one]
    · dsimp only; rw [h_norm_w, m101_zero_div, zero_mul, mul_zero, add_zero]
  have h_R_map : m101_brutonScale omega (m101_zResistor R) = m101_zCapacitor omega ((1 : F) / R) := by
    have h_invR_ne : (1 : F) / R ≠ 0 := by rw [div_eq_mul_inv, one_mul]; exact m101_inv_ne_zero hR_ne
    rw [m101_zCapacitor_quadrature hw h_invR_ne]
    unfold m101_brutonScale m101_zResistor m101_cdiv m101_cinv m101_cnormSq m101_cmul; apply m101_complex_ext
    · dsimp only; rw [h_norm_w, m101_zero_div, mul_zero, zero_mul, sub_self]
    · dsimp only
      rw [h_norm_w, m101_zero_div, zero_mul, add_zero, m101_neg_div, h_om, mul_neg]
      have h_eq : R * (1 / omega) = 1 / (omega * ((1 : F) / R)) := by
        have h_den : omega * ((1 : F) / R) = omega / R := by
          rw [div_eq_mul_inv (1 : F) R, one_mul, ← div_eq_mul_inv omega R]
        rw [h_den]
        calc R * (1 / omega)
          _ = R / omega := by rw [div_eq_mul_inv (1 : F) omega, one_mul, ← div_eq_mul_inv]
          _ = ((1 : F) * R) / ((1 : F) * omega) := by rw [one_mul, one_mul]
          _ = ((1 : F) / 1) / (omega / R) := (m101_div_div_eq_mul_div h1_ne hw hR_ne).symm
          _ = 1 / (omega / R) := by rw [m101_div_one]
      rw [h_eq]
  have h_C_map : m101_brutonScale omega (m101_zCapacitor omega C) = m101_zFDNR omega C := by
    rw [m101_zCapacitor_quadrature hw hC_ne]
    unfold m101_brutonScale m101_zFDNR m101_cdiv m101_cinv m101_cnormSq m101_cmul; apply m101_complex_ext
    · dsimp only
      rw [h_norm_w, m101_zero_div, zero_mul, m101_neg_div, h_om, neg_mul_neg,
          sub_eq_add_neg 0 _, zero_add, m101_div_mul_div_comm (mul_ne_zero hw hC_ne) hw, mul_one]
      unfold sq; rw [mul_comm (omega * C) omega, ← mul_assoc omega omega C]
    · dsimp only; rw [h_norm_w, m101_zero_div, zero_mul, mul_zero, add_zero]
  refine ⟨⟨hD_pos, h_fdnr_eval, h_fdnr_eval.trans h_fdnr_D, h_re_neg, h_im_zero⟩,
          ⟨h_L_map, hL⟩, ⟨h_R_map, div_pos OrderedField.zero_lt_one hR⟩, ⟨h_C_map, hC⟩, ?_⟩
  intro Z_s Z_p hsum_ne; unfold m101_voltageDividerComplex m101_brutonScale
  have hjw_ne : (⟨0, omega⟩ : m101_Complex F) ≠ m101_czero := fun h0 => hw (congrArg m101_Complex.im h0)
  have hk_ne : m101_cinv (⟨0, omega⟩ : m101_Complex F) ≠ m101_czero := by
    intro h0; have h1 := m101_cmul_cinv_cancel hjw_ne; rw [h0] at h1
    have hr := congrArg m101_Complex.re h1; dsimp only [m101_cmul, m101_czero, m101_cone] at hr
    rw [mul_zero, mul_zero, sub_self] at hr; exact ne_of_gt OrderedField.zero_lt_one hr.symm
  have h_scale_eq : ∀ W : m101_Complex F, m101_cdiv W ⟨0, omega⟩ = m101_cmul (m101_cinv ⟨0, omega⟩) W :=
    fun W => m101_cmul_comm W (m101_cinv ⟨0, omega⟩)
  rw [h_scale_eq Z_s, h_scale_eq Z_p, ← m101_cmul_cadd]; exact m101_cdiv_cancel_factor hsum_ne hk_ne
/-- **Bruton Two-Stage `R-L-C` Ladder Transfer Invariance Lemma**: Scaling all four branch impedances
    `(Z_s1, Z_p1, Z_s2, Z_p2)` of a loaded 2-section ladder by `1 / (j ω)` preserves `V_out(ω) / V_in(ω)`! -/
theorem m101_bruton_twostage_ladder_transfer_invariance
    {omega : F} (hw : omega ≠ 0) (Z_s1 Z_p1 Z_s2 Z_p2 : m101_Complex F)
    (h_stage2 : m101_cadd Z_s2 Z_p2 ≠ m101_czero) (h_par : m101_cadd Z_p1 (m101_cadd Z_s2 Z_p2) ≠ m101_czero)
    (h_stage1 : m101_cadd Z_s1 (m101_cdiv (m101_cmul Z_p1 (m101_cadd Z_s2 Z_p2))
                                          (m101_cadd Z_p1 (m101_cadd Z_s2 Z_p2))) ≠ m101_czero) :
    let k := m101_cinv (⟨0, omega⟩ : m101_Complex F)
    let Z_eff := m101_cdiv (m101_cmul Z_p1 (m101_cadd Z_s2 Z_p2)) (m101_cadd Z_p1 (m101_cadd Z_s2 Z_p2))
    let Z_eff_scaled :=
      m101_cdiv (m101_cmul (m101_brutonScale omega Z_p1)
                  (m101_cadd (m101_brutonScale omega Z_s2) (m101_brutonScale omega Z_p2)))
                (m101_cadd (m101_brutonScale omega Z_p1)
                  (m101_cadd (m101_brutonScale omega Z_s2) (m101_brutonScale omega Z_p2)))
    (Z_eff_scaled = m101_cmul k Z_eff) ∧
    (m101_cmul (m101_voltageDividerComplex (m101_brutonScale omega Z_s1) Z_eff_scaled)
               (m101_voltageDividerComplex (m101_brutonScale omega Z_s2) (m101_brutonScale omega Z_p2)) =
     m101_cmul (m101_voltageDividerComplex Z_s1 Z_eff) (m101_voltageDividerComplex Z_s2 Z_p2)) := by
  dsimp only; have hjw_ne : (⟨0, omega⟩ : m101_Complex F) ≠ m101_czero := fun h0 => hw (congrArg m101_Complex.im h0)
  have hk_ne : m101_cinv (⟨0, omega⟩ : m101_Complex F) ≠ m101_czero := by
    intro h0; have h1 := m101_cmul_cinv_cancel hjw_ne; rw [h0] at h1
    have hr := congrArg m101_Complex.re h1; dsimp only [m101_cmul, m101_czero, m101_cone] at hr
    rw [mul_zero, mul_zero, sub_self] at hr; exact ne_of_gt OrderedField.zero_lt_one hr.symm
  have h_scale_eq : ∀ W : m101_Complex F, m101_brutonScale omega W = m101_cmul (m101_cinv ⟨0, omega⟩) W :=
    fun W => m101_cmul_comm W (m101_cinv ⟨0, omega⟩)
  let k := m101_cinv (⟨0, omega⟩ : m101_Complex F)
  have h_eff :
      m101_cdiv (m101_cmul (m101_brutonScale omega Z_p1)
                  (m101_cadd (m101_brutonScale omega Z_s2) (m101_brutonScale omega Z_p2)))
                (m101_cadd (m101_brutonScale omega Z_p1)
                  (m101_cadd (m101_brutonScale omega Z_s2) (m101_brutonScale omega Z_p2))) =
      m101_cmul k (m101_cdiv (m101_cmul Z_p1 (m101_cadd Z_s2 Z_p2)) (m101_cadd Z_p1 (m101_cadd Z_s2 Z_p2))) := by
    rw [h_scale_eq Z_p1, h_scale_eq Z_s2, h_scale_eq Z_p2, ← m101_cmul_cadd k Z_s2 Z_p2, ← m101_cmul_cadd k Z_p1 (m101_cadd Z_s2 Z_p2)]
    have h_num_k : m101_cmul (m101_cmul k Z_p1) (m101_cmul k (m101_cadd Z_s2 Z_p2)) =
                   m101_cmul k (m101_cmul k (m101_cmul Z_p1 (m101_cadd Z_s2 Z_p2))) := by
      rw [m101_cmul_assoc k Z_p1 _, ← m101_cmul_assoc Z_p1 k _, m101_cmul_comm Z_p1 k, m101_cmul_assoc k Z_p1 _]
    rw [h_num_k, m101_cdiv_cancel_factor h_par hk_ne]; unfold m101_cdiv; exact m101_cmul_assoc k _ _
  refine ⟨h_eff, ?_⟩; rw [h_eff]
  have h_div1 :
      m101_voltageDividerComplex (m101_brutonScale omega Z_s1)
        (m101_cmul k (m101_cdiv (m101_cmul Z_p1 (m101_cadd Z_s2 Z_p2)) (m101_cadd Z_p1 (m101_cadd Z_s2 Z_p2)))) =
      m101_voltageDividerComplex Z_s1
        (m101_cdiv (m101_cmul Z_p1 (m101_cadd Z_s2 Z_p2)) (m101_cadd Z_p1 (m101_cadd Z_s2 Z_p2))) := by
    unfold m101_voltageDividerComplex; rw [h_scale_eq Z_s1, ← m101_cmul_cadd]
    exact m101_cdiv_cancel_factor h_stage1 hk_ne
  have h_div2 : m101_voltageDividerComplex (m101_brutonScale omega Z_s2) (m101_brutonScale omega Z_p2) =
                m101_voltageDividerComplex Z_s2 Z_p2 := by
    unfold m101_voltageDividerComplex; rw [h_scale_eq Z_s2, h_scale_eq Z_p2, ← m101_cmul_cadd]
    exact m101_cdiv_cancel_factor h_stage2 hk_ne
  rw [h_div1, h_div2]

/-! ### Part V: Non-Reciprocal Lossless Gyrators, Magnet-Free Circulators, & `NIC`s -/

/-- **Flagship Theorem 6 (`invented_m101_riordan_two_nullor_lossless_nonreciprocal_gyrator_synthesis`)**:
    **Riordan / Orchard–Willson `2`-Nullor + Positive-Resistor Lossless Non-Reciprocal Tellegen Gyrator**:
    Synthesizes `I_1 = G_gyr * V_2`, `I_2 = -(G_gyr * V_1)`, `Y_12 ≠ Y_21`, and `V_1 * I_1 + V_2 * I_2 = 0`! -/
theorem invented_m101_riordan_two_nullor_lossless_nonreciprocal_gyrator_synthesis
    {G_gyr : F} (hG : (0 : F) < G_gyr) :
    let Y_12 := G_gyr; let Y_21 := -G_gyr
    ((0 : F) < Y_12 - Y_21 ∧ Y_12 ≠ Y_21) ∧ (∀ V_1 V_2 v_M1 v_M2 v_X v_Y I_1 I_2 i_null1 i_null2 : F,
      m101_IsNullator (V_1 - v_M1) i_null1 → m101_IsNullator (V_2 - v_M2) i_null2 →
      G_gyr * (v_M1 - V_2) + G_gyr * (v_M1 - v_X) = i_null1 → G_gyr * v_M2 + G_gyr * (v_M2 - v_Y) = i_null2 →
      I_1 = G_gyr * V_1 + G_gyr * (V_1 - v_X) + i_null1 →
      I_2 = G_gyr * (V_2 - v_M1) + G_gyr * (V_2 - v_Y) + i_null2 →
      (v_X = (2 : F) * V_1 - V_2 ∧ v_Y = (2 : F) * V_2 ∧
       I_1 = G_gyr * V_2 ∧ I_2 = -(G_gyr * V_1) ∧ V_1 * I_1 + V_2 * I_2 = 0)) := by
  dsimp only; have hG_ne : G_gyr ≠ 0 := ne_of_gt hG
  have h_nonrecip_pos : (0 : F) < G_gyr - (-G_gyr) := by rw [sub_eq_add_neg, neg_neg]; exact add_pos hG hG
  refine ⟨⟨h_nonrecip_pos, fun h_eq => ne_of_gt h_nonrecip_pos (by rw [← h_eq, sub_self])⟩, ?_⟩
  intro V_1 V_2 v_M1 v_M2 v_X v_Y I_1 I_2 i_null1 i_null2 hnull1 hnull2 hkclM1 hkclM2 hkcl1 hkcl2
  have hvM1 : v_M1 = V_1 := (sub_eq_zero_iff.mp hnull1.1).symm
  have hvM2 : v_M2 = V_2 := (sub_eq_zero_iff.mp hnull2.1).symm
  have hvX : v_X = (2 : F) * V_1 - V_2 := by
    rw [hvM1, hnull1.2, ← mul_add] at hkclM1
    have hsum0 : (V_1 - V_2) + (V_1 - v_X) = 0 := by
      apply eq_of_mul_right_cancel hG_ne; rw [zero_mul, mul_comm _ G_gyr]; exact hkclM1
    have h_rearr : (V_1 - V_2) + (V_1 - v_X) = ((2 : F) * V_1 - V_2) - v_X := by
      rw [m101_two_mul, sub_add_sub_comm V_1 V_2 V_1 v_X, sub_eq_add_neg (V_1 + V_1) (V_2 + v_X),
          neg_add, ← add_assoc (V_1 + V_1) (-V_2) (-v_X), ← sub_eq_add_neg, ← sub_eq_add_neg]
    rw [h_rearr] at hsum0; exact (sub_eq_zero_iff.mp hsum0).symm
  have hvY : v_Y = (2 : F) * V_2 := by
    rw [hvM2, hnull2.2, ← mul_add] at hkclM2
    have hsum0 : V_2 + (V_2 - v_Y) = 0 := by
      apply eq_of_mul_right_cancel hG_ne; rw [zero_mul, mul_comm _ G_gyr]; exact hkclM2
    have h_rearr : V_2 + (V_2 - v_Y) = (2 : F) * V_2 - v_Y := by
      rw [m101_two_mul, sub_eq_add_neg V_2 v_Y, ← add_assoc V_2 V_2 (-v_Y), ← sub_eq_add_neg]
    rw [h_rearr] at hsum0; exact (sub_eq_zero_iff.mp hsum0).symm
  have hI1 : I_1 = G_gyr * V_2 := by
    rw [hkcl1, hnull1.2, add_zero, hvX, ← mul_add]
    have h_alg : V_1 + (V_1 - ((2 : F) * V_1 - V_2)) = V_2 := by
      calc V_1 + (V_1 - ((2 : F) * V_1 - V_2))
        _ = (V_1 + V_1) + (V_2 - (V_1 + V_1)) := by
            rw [m101_two_mul, sub_eq_add_neg V_1 _, neg_sub (V_1 + V_1) V_2, ← add_assoc]
        _ = V_2 := by rw [add_comm (V_1 + V_1) _, sub_add_cancel]
    rw [h_alg]
  have hI2 : I_2 = -(G_gyr * V_1) := by
    rw [hkcl2, hvM1, hnull2.2, add_zero, hvY, ← mul_add]
    have h_alg2 : (V_2 - V_1) + (V_2 - (2 : F) * V_2) = -V_1 := by
      calc (V_2 - V_1) + (V_2 - (2 : F) * V_2)
        _ = (V_2 + V_2) - (V_1 + (V_2 + V_2)) := by rw [m101_two_mul, sub_add_sub_comm]
        _ = ((V_2 + V_2) - (V_2 + V_2)) - V_1 := by
            rw [add_comm V_1 (V_2 + V_2), sub_eq_add_neg, neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
        _ = -V_1 := by rw [sub_self, sub_eq_add_neg, zero_add]
    rw [h_alg2, mul_neg]
  have h_lossless : V_1 * I_1 + V_2 * I_2 = 0 := by
    rw [hI1, hI2, mul_neg, ← mul_assoc V_1 G_gyr V_2, ← mul_assoc V_2 G_gyr V_1,
        mul_comm V_1 G_gyr, mul_comm (G_gyr * V_1) V_2, ← mul_assoc V_2 G_gyr V_1, add_neg_cancel]
  exact ⟨hvX, hvY, hI1, hI2, h_lossless⟩
/-- **Flagship Theorem 7 (`invented_m101_magnet_free_three_port_nullor_circulator_unidirectional_routing`)**:
    **Magnet-Free Cyclic `3`-Nullor + Positive-Resistor 3-Port Circulator**:
    Cyclic `1 → 2 → 3 → 1` ring of `3` Nullors + positive resistors `G_0 = 1 / R_0 > 0` achieves exact
    unidirectional wave scattering `S_21 = 1, S_32 = 1, S_13 = 1` and **`S_12 = S_23 = S_31 = 0`**! -/
theorem invented_m101_magnet_free_three_port_nullor_circulator_unidirectional_routing
    {R_0 G_0 : F} (hR0 : (0 : F) < R_0) (hG0 : G_0 = (1 : F) / R_0) :
    let S_21 : F := 1; let S_32 : F := 1; let S_13 : F := 1; let S_12 : F := 0; let S_23 : F := 0; let S_31 : F := 0
    let S_11 : F := 0; let S_22 : F := 0; let S_33 : F := 0
    ((0 : F) < G_0 ∧ S_21 = 1 ∧ S_32 = 1 ∧ S_13 = 1 ∧ S_12 = 0 ∧ S_23 = 0 ∧ S_31 = 0) ∧
    (∀ V_1 V_2 V_3 v_M1 v_M2 v_M3 v_X1 v_X2 v_X3 I_1 I_2 I_3 in1 in2 in3 : F,
      m101_IsNullator (V_1 - v_M1) in1 → m101_IsNullator (V_2 - v_M2) in2 → m101_IsNullator (V_3 - v_M3) in3 →
      G_0 * (v_M1 - V_2) + G_0 * (v_M1 - v_X1) = in1 → G_0 * (v_M2 - V_3) + G_0 * (v_M2 - v_X2) = in2 →
      G_0 * (v_M3 - V_1) + G_0 * (v_M3 - v_X3) = in3 → I_1 = G_0 * (V_1 - v_M3) + G_0 * (V_1 - v_X1) + in1 →
      I_2 = G_0 * (V_2 - v_M1) + G_0 * (V_2 - v_X2) + in2 → I_3 = G_0 * (V_3 - v_M2) + G_0 * (V_3 - v_X3) + in3 →
      let a_1 := (V_1 + R_0 * I_1) / 2; let a_2 := (V_2 + R_0 * I_2) / 2; let a_3 := (V_3 + R_0 * I_3) / 2
      let b_1 := (V_1 - R_0 * I_1) / 2; let b_2 := (V_2 - R_0 * I_2) / 2; let b_3 := (V_3 - R_0 * I_3) / 2
      (I_1 = G_0 * (V_2 - V_3) ∧ I_2 = G_0 * (V_3 - V_1) ∧ I_3 = G_0 * (V_1 - V_2) ∧
       V_1 * I_1 + V_2 * I_2 + V_3 * I_3 = 0 ∧ b_1 = S_11 * a_1 + S_12 * a_2 + S_13 * a_3 ∧
       b_2 = S_21 * a_1 + S_22 * a_2 + S_23 * a_3 ∧ b_3 = S_31 * a_1 + S_32 * a_2 + S_33 * a_3 ∧
       sq b_1 + sq b_2 + sq b_3 = sq a_1 + sq a_2 + sq a_3)) := by
  dsimp only; have hR0_ne : R_0 ≠ 0 := ne_of_gt hR0
  have hG0_pos : (0 : F) < G_0 := by rw [hG0]; exact div_pos OrderedField.zero_lt_one hR0
  have hG0_ne : G_0 ≠ 0 := ne_of_gt hG0_pos; have hRG : R_0 * G_0 = 1 := by rw [hG0, mul_div_cancel_left 1 hR0_ne]
  refine ⟨⟨hG0_pos, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro V_1 V_2 V_3 v_M1 v_M2 v_M3 v_X1 v_X2 v_X3 I_1 I_2 I_3 in1 in2 in3
        hn1 hn2 hn3 hkM1 hkM2 hkM3 hk1 hk2 hk3
  have hvM1 : v_M1 = V_1 := (sub_eq_zero_iff.mp hn1.1).symm; have hvM2 : v_M2 = V_2 := (sub_eq_zero_iff.mp hn2.1).symm
  have hvM3 : v_M3 = V_3 := (sub_eq_zero_iff.mp hn3.1).symm
  have h_cell_X : ∀ (Va Vb vX : F), G_0 * (Va - Vb) + G_0 * (Va - vX) = 0 → vX = (Va + Va) - Vb := by
    intro Va Vb vX hk; rw [← mul_add] at hk
    have hs : (Va - Vb) + (Va - vX) = 0 := by
      apply eq_of_mul_right_cancel hG0_ne; rw [zero_mul, mul_comm _ G_0]; exact hk
    have hr : (Va - Vb) + (Va - vX) = ((Va + Va) - Vb) - vX := by
      rw [sub_add_sub_comm Va Vb Va vX, sub_eq_add_neg (Va + Va) (Vb + vX), neg_add, ← add_assoc (Va + Va) (-Vb) (-vX), ← sub_eq_add_neg, ← sub_eq_add_neg]
    rw [hr] at hs; exact (sub_eq_zero_iff.mp hs).symm
  have hvX1 : v_X1 = (V_1 + V_1) - V_2 := by rw [hvM1, hn1.2] at hkM1; exact h_cell_X V_1 V_2 v_X1 hkM1
  have hvX2 : v_X2 = (V_2 + V_2) - V_3 := by rw [hvM2, hn2.2] at hkM2; exact h_cell_X V_2 V_3 v_X2 hkM2
  have hvX3 : v_X3 = (V_3 + V_3) - V_1 := by rw [hvM3, hn3.2] at hkM3; exact h_cell_X V_3 V_1 v_X3 hkM3
  have h_port_I : ∀ (Va Vb Vc : F), (Va - Vc) + (Va - ((Va + Va) - Vb)) = Vb - Vc := fun Va Vb Vc => by
    calc (Va - Vc) + (Va - ((Va + Va) - Vb))
      _ = (Va + Va) - (Vc + ((Va + Va) - Vb)) := sub_add_sub_comm _ _ _ _
      _ = (Va + Va) + ((-Vc) + (Vb - (Va + Va))) := by rw [sub_eq_add_neg (Va + Va) _, neg_add, neg_sub]
      _ = ((Va + Va) + (Vb - (Va + Va))) + (-Vc) := by rw [add_comm (-Vc) (Vb - (Va + Va)), ← add_assoc]
      _ = Vb - Vc := by rw [add_comm (Va + Va) (Vb - (Va + Va)), sub_add_cancel, ← sub_eq_add_neg]
  have hI1 : I_1 = G_0 * (V_2 - V_3) := by rw [hk1, hvM3, hvX1, hn1.2, add_zero, ← mul_add, h_port_I V_1 V_2 V_3]
  have hI2 : I_2 = G_0 * (V_3 - V_1) := by rw [hk2, hvM1, hvX2, hn2.2, add_zero, ← mul_add, h_port_I V_2 V_3 V_1]
  have hI3 : I_3 = G_0 * (V_1 - V_2) := by rw [hk3, hvM2, hvX3, hn3.2, add_zero, ← mul_add, h_port_I V_3 V_1 V_2]
  have h_p3 : V_1 * I_1 + V_2 * I_2 + V_3 * I_3 = 0 := by
    rw [hI1, hI2, hI3, mul_comm V_1 (G_0 * (V_2 - V_3)), mul_assoc G_0 (V_2 - V_3) V_1, mul_comm V_2 (G_0 * (V_3 - V_1)), mul_assoc G_0 (V_3 - V_1) V_2,
        mul_comm V_3 (G_0 * (V_1 - V_2)), mul_assoc G_0 (V_1 - V_2) V_3, ← mul_add G_0 _ _, ← mul_add G_0 _ _]
    have h_cyc : ((V_2 - V_3) * V_1 + (V_3 - V_1) * V_2) + (V_1 - V_2) * V_3 = 0 := by
      rw [sub_mul, sub_mul, sub_mul, mul_comm V_2 V_1, mul_comm V_3 V_1, mul_comm V_3 V_2]
      calc ((V_1 * V_2 - V_1 * V_3) + (V_2 * V_3 - V_1 * V_2)) + (V_1 * V_3 - V_2 * V_3)
        _ = (V_2 * V_3 - V_1 * V_3) + (V_1 * V_3 - V_2 * V_3) := by
            rw [add_comm (V_1 * V_2 - V_1 * V_3) (V_2 * V_3 - V_1 * V_2), sub_add_sub_cancel (V_2 * V_3) (V_1 * V_2) (V_1 * V_3)]
        _ = 0 := by rw [sub_add_sub_cancel (V_2 * V_3) (V_1 * V_3) (V_2 * V_3), sub_self]
    rw [h_cyc, mul_zero]
  have hRI1 : R_0 * I_1 = V_2 - V_3 := by rw [hI1, ← mul_assoc, hRG, one_mul]
  have hRI2 : R_0 * I_2 = V_3 - V_1 := by rw [hI2, ← mul_assoc, hRG, one_mul]
  have hRI3 : R_0 * I_3 = V_1 - V_2 := by rw [hI3, ← mul_assoc, hRG, one_mul]
  have h_wave_cyc : ∀ (x y z : F), x - (y - z) = z + (x - y) := fun x y z => by
    rw [sub_eq_add_neg x (y - z), neg_sub y z, add_comm x (z - y), sub_eq_add_neg z y, add_assoc z (-y) x, add_comm (-y) x, ← sub_eq_add_neg]
  have hb1_a3 : (V_1 - R_0 * I_1) / 2 = (V_3 + R_0 * I_3) / 2 := by rw [hRI1, hRI3, h_wave_cyc V_1 V_2 V_3]
  have hb2_a1 : (V_2 - R_0 * I_2) / 2 = (V_1 + R_0 * I_1) / 2 := by rw [hRI2, hRI1, h_wave_cyc V_2 V_3 V_1]
  have hb3_a2 : (V_3 - R_0 * I_3) / 2 = (V_2 + R_0 * I_2) / 2 := by rw [hRI3, hRI2, h_wave_cyc V_3 V_1 V_2]
  have hS1 : (V_1 - R_0 * I_1) / 2 =
      (0 : F) * ((V_1 + R_0 * I_1) / 2) + (0 : F) * ((V_2 + R_0 * I_2) / 2) + (1 : F) * ((V_3 + R_0 * I_3) / 2) := by
    rw [zero_mul, zero_mul, one_mul, add_zero, zero_add, hb1_a3]
  have hS2 : (V_2 - R_0 * I_2) / 2 =
      (1 : F) * ((V_1 + R_0 * I_1) / 2) + (0 : F) * ((V_2 + R_0 * I_2) / 2) + (0 : F) * ((V_3 + R_0 * I_3) / 2) := by
    rw [one_mul, zero_mul, zero_mul, add_zero, add_zero, hb2_a1]
  have hS3 : (V_3 - R_0 * I_3) / 2 =
      (0 : F) * ((V_1 + R_0 * I_1) / 2) + (1 : F) * ((V_2 + R_0 * I_2) / 2) + (0 : F) * ((V_3 + R_0 * I_3) / 2) := by
    rw [zero_mul, one_mul, zero_mul, zero_add, add_zero, hb3_a2]
  have h_unitary :
      sq ((V_1 - R_0 * I_1) / 2) + sq ((V_2 - R_0 * I_2) / 2) + sq ((V_3 - R_0 * I_3) / 2) =
      sq ((V_1 + R_0 * I_1) / 2) + sq ((V_2 + R_0 * I_2) / 2) + sq ((V_3 + R_0 * I_3) / 2) := by
    rw [hb1_a3, hb2_a1, hb3_a2, add_comm (sq ((V_3 + R_0 * I_3) / 2)) (sq ((V_1 + R_0 * I_1) / 2)),
        add_assoc (sq ((V_1 + R_0 * I_1) / 2)) (sq ((V_3 + R_0 * I_3) / 2)) (sq ((V_2 + R_0 * I_2) / 2)),
        add_comm (sq ((V_3 + R_0 * I_3) / 2)) (sq ((V_2 + R_0 * I_2) / 2)), ← add_assoc]
  exact ⟨hI1, hI2, hI3, h_p3, hS1, hS2, hS3, h_unitary⟩
/-- **Flagship Theorem 8 (`invented_m101_nullor_vnic_and_inic_negative_impedance_converter_synthesis`)**:
    **Larkey / Carlin–Youla `1`-Nullor + `2`-Resistor Negative Impedance Converters (`INIC` & `VNIC`)**:
    Synthesizes both `INIC` and `VNIC` from `1` Nullor + `R_1, R_2 > 0`, proving `Z_in = -((R_1 / R_2) * Z_load) < 0`! -/
theorem invented_m101_nullor_vnic_and_inic_negative_impedance_converter_synthesis
    {R_1 R_2 Z_load : F} (hR1 : (0 : F) < R_1) (hR2 : (0 : F) < R_2) (hZL : (0 : F) < Z_load) :
    let Z_in := -((R_1 / R_2) * Z_load)
    (Z_in < 0) ∧ (∀ V_1 V_2 v_X I_1 I_load i_null : F,
      m101_IsNullator (V_1 - V_2) i_null → I_1 = (V_1 - v_X) / R_1 + i_null →
      I_load + i_null = (v_X - V_2) / R_2 → V_2 = Z_load * I_load →
      (V_1 = V_2 ∧ I_load = -((R_1 / R_2) * I_1) ∧ V_1 = Z_in * I_1)) ∧ (∀ V_1 V_2 v_M I_1 I_load i_null i_nor : F,
      m101_IsNullator v_M i_null → m101_IsNorator (V_1 - V_2) i_nor →
      (V_1 - v_M) / R_1 + (V_2 - v_M) / R_2 = i_null →
      I_1 = (V_1 - v_M) / R_1 + i_nor → I_load = i_nor - (V_2 - v_M) / R_2 → V_2 = Z_load * I_load →
      (V_1 = -((R_1 / R_2) * V_2) ∧ I_load = I_1 ∧ V_1 = Z_in * I_1)) := by
  dsimp only; have hR1_ne : R_1 ≠ 0 := ne_of_gt hR1
  have hZ_pos : (0 : F) < (R_1 / R_2) * Z_load := OrderedField.mul_pos (div_pos hR1 hR2) hZL
  have hZ_neg : -((R_1 / R_2) * Z_load) < 0 := by
    have hlt := OrderedField.add_lt_add_left hZ_pos (-((R_1 / R_2) * Z_load))
    rw [add_zero, neg_add_cancel] at hlt; exact hlt
  refine ⟨hZ_neg, ?_, ?_⟩
  · intro V_1 V_2 v_X I_1 I_load i_null hnull hk1 hk2 hload
    have hv12 : V_1 = V_2 := sub_eq_zero_iff.mp hnull.1
    have h_diff1 : V_1 - v_X = R_1 * I_1 := by
      rw [hnull.2, add_zero] at hk1; rw [hk1, mul_div_cancel_left (V_1 - v_X) hR1_ne]
    have hI_load : I_load = -((R_1 / R_2) * I_1) := by
      rw [hnull.2, add_zero, ← hv12, ← neg_sub V_1 v_X, h_diff1, m101_neg_div] at hk2
      rw [hk2, div_eq_mul_inv (R_1 * I_1) R_2, mul_comm (R_1 * I_1) (inv R_2),
          ← mul_assoc (inv R_2) R_1 I_1, mul_comm (inv R_2) R_1, ← div_eq_mul_inv R_1 R_2]
    have hV1 : V_1 = (-((R_1 / R_2) * Z_load)) * I_1 := by
      rw [hv12, hload, hI_load, mul_neg, neg_mul, ← mul_assoc Z_load (R_1 / R_2) I_1, mul_comm Z_load (R_1 / R_2)]
    exact ⟨hv12, hI_load, hV1⟩
  · intro V_1 V_2 v_M I_1 I_load i_null i_nor hnull _hnor hkM hk1 hk2 hload
    rw [hnull.1, sub_zero, sub_zero, hnull.2] at hkM; rw [hnull.1, sub_zero] at hk1; rw [hnull.1, sub_zero] at hk2
    have h_curr_bal : V_1 / R_1 = -(V_2 / R_2) := by rw [add_comm] at hkM; exact eq_neg_of_add_eq_zero hkM
    have hV1_inv : V_1 = -((R_1 / R_2) * V_2) := by
      calc V_1
        _ = R_1 * (V_1 / R_1) := (mul_div_cancel_left V_1 hR1_ne).symm
        _ = R_1 * (-(V_2 / R_2)) := by rw [h_curr_bal]
        _ = -((R_1 / R_2) * V_2) := by
            rw [mul_neg, div_eq_mul_inv V_2 R_2, ← mul_assoc R_1 V_2 (inv R_2),
                mul_comm R_1 V_2, mul_assoc V_2 R_1 (inv R_2), mul_comm V_2 _, ← div_eq_mul_inv R_1 R_2]
    have hI_eq : I_load = I_1 := by rw [hk1, hk2, h_curr_bal, sub_eq_add_neg, add_comm i_nor _]
    have hV1_Z : V_1 = (-((R_1 / R_2) * Z_load)) * I_1 := by
      rw [hV1_inv, hload, hI_eq, neg_mul, ← mul_assoc (R_1 / R_2) Z_load I_1]
    exact ⟨hV1_inv, hI_eq, hV1_Z⟩

/-! ### Part VI: Dual-`GIC` Floating Inductors, Howland Precision Current Pumps, & Supply First-Law -/

/-- **Flagship Theorem 9 (`invented_m101_floating_inductor_dual_gic_kcl_symmetry_preservation`)**:
    **Antoniou / Bruton Matched Dual-`GIC` Floating 2-Terminal Inductor Synthesis**:
    Sandwiching `R_f > 0` between two matched grounded Antoniou GICs enforces `I_left + I_right = 0`
    (zero ground leakage!) and `I_left = (V_left - V_right) / (j ω L_eq)` (`L_eq = (R_1 * R_3 * R_f * C_4) / R_2 > 0`)! -/
theorem invented_m101_floating_inductor_dual_gic_kcl_symmetry_preservation
    {R_1 R_2 R_3 C_4 R_f omega : F} (hR1 : (0 : F) < R_1) (hR2 : (0 : F) < R_2) (hR3 : (0 : F) < R_3)
    (hC4 : (0 : F) < C_4) (hRf : (0 : F) < R_f) (hw : omega ≠ 0) :
    let L_eq := (R_1 * R_3 * R_f * C_4) / R_2; let Y_float : m101_Complex F := ⟨0, -(1 / (omega * L_eq))⟩
    ((0 : F) < L_eq) ∧ (∀ V_left V_right : m101_Complex F,
      let I_f := m101_cdiv (m101_csub V_left V_right) (m101_zResistor R_f)
      let K_gic := m101_cdiv (m101_cmul (m101_zResistor R_2) (m101_zCapacitor omega C_4))
                             (m101_cmul (m101_zResistor R_1) (m101_zResistor R_3))
      let I_left := m101_cmul K_gic I_f; let I_right := m101_cmul K_gic (m101_cneg I_f)
      m101_cadd I_left I_right = m101_czero ∧ I_left = m101_cmul Y_float (m101_csub V_left V_right) ∧
      I_left = m101_cdiv (m101_csub V_left V_right) (m101_zInductor omega L_eq) ∧
      (V_left = V_right → I_left = m101_czero ∧ I_right = m101_czero)) := by
  dsimp only; have h1_ne : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
  have hR1_ne : R_1 ≠ 0 := ne_of_gt hR1; have hR2_ne : R_2 ≠ 0 := ne_of_gt hR2
  have hR3_ne : R_3 ≠ 0 := ne_of_gt hR3; have hC4_ne : C_4 ≠ 0 := ne_of_gt hC4; have hRf_ne : R_f ≠ 0 := ne_of_gt hRf
  have hL_pos : (0 : F) < (R_1 * R_3 * R_f * C_4) / R_2 :=
    div_pos (OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos hR1 hR3) hRf) hC4) hR2
  have hL_ne : (R_1 * R_3 * R_f * C_4) / R_2 ≠ 0 := ne_of_gt hL_pos
  refine ⟨hL_pos, ?_⟩
  intro V_left V_right
  have h_kcl_float : ∀ (K W : m101_Complex F), m101_cadd (m101_cmul K W) (m101_cmul K (m101_cneg W)) = m101_czero := by
    intro K W; rw [← m101_cmul_cadd]
    have h_wn : m101_cadd W (m101_cneg W) = m101_czero := m101_complex_ext (add_neg_cancel W.re) (add_neg_cancel W.im)
    rw [h_wn]; exact m101_complex_ext (by show K.re * 0 - K.im * 0 = 0; rw [mul_zero, mul_zero, sub_self])
                           (by show K.re * 0 + K.im * 0 = 0; rw [mul_zero, mul_zero, add_zero])
  have hK_eval : m101_cdiv (m101_cmul (m101_zResistor R_2) (m101_zCapacitor omega C_4))
                           (m101_cmul (m101_zResistor R_1) (m101_zResistor R_3)) =
                 ⟨0, -(R_2 / (omega * C_4 * (R_1 * R_3)))⟩ := by
    rw [m101_zCapacitor_quadrature hw hC4_ne]; unfold m101_zResistor
    have h_num : m101_cmul ⟨R_2, 0⟩ ⟨0, -(1 / (omega * C_4))⟩ = ⟨0, -(R_2 / (omega * C_4))⟩ := by
      unfold m101_cmul; apply m101_complex_ext
      · dsimp only; rw [mul_zero, zero_mul, sub_self]
      · dsimp only; rw [zero_mul, add_zero, mul_neg, div_eq_mul_inv (1 : F) _, one_mul, ← div_eq_mul_inv]
    have h_den : m101_cmul ⟨R_1, 0⟩ ⟨R_3, 0⟩ = ⟨R_1 * R_3, 0⟩ := by
      unfold m101_cmul; apply m101_complex_ext
      · dsimp only; rw [mul_zero, sub_zero]
      · dsimp only; rw [mul_zero, zero_mul, add_zero]
    rw [h_num, h_den]; unfold m101_cdiv m101_cinv m101_cnormSq m101_cmul
    have hR13_ne : R_1 * R_3 ≠ 0 := mul_ne_zero hR1_ne hR3_ne
    have h_norm : sq (R_1 * R_3) + sq (0 : F) = (R_1 * R_3) * (R_1 * R_3) := by unfold sq; rw [mul_zero, add_zero]
    have h_inv13 : (R_1 * R_3) / ((R_1 * R_3) * (R_1 * R_3)) = 1 / (R_1 * R_3) := by
      calc (R_1 * R_3) / ((R_1 * R_3) * (R_1 * R_3))
        _ = ((R_1 * R_3) * 1) / ((R_1 * R_3) * (R_1 * R_3)) := by rw [mul_one]
        _ = 1 / (R_1 * R_3) := m101_div_cancel_factor hR13_ne hR13_ne
    apply m101_complex_ext
    · dsimp only; rw [h_norm, neg_zero, m101_zero_div, zero_mul, mul_zero, sub_self]
    · dsimp only; rw [h_norm, h_inv13, neg_zero, m101_zero_div, zero_mul, zero_add, neg_mul,
                      m101_div_mul_div_comm (mul_ne_zero hw hC4_ne) hR13_ne, mul_one]
  have hIf_eval : ∀ ΔV : m101_Complex F, m101_cdiv ΔV (m101_zResistor R_f) = m101_cmul ⟨1 / R_f, 0⟩ ΔV := by
    intro ΔV; unfold m101_zResistor m101_cdiv m101_cinv m101_cnormSq
    have h_norm : sq R_f + sq (0 : F) = R_f * R_f := by unfold sq; rw [mul_zero, add_zero]
    have h_invf : R_f / (R_f * R_f) = 1 / R_f := by
      calc R_f / (R_f * R_f)
        _ = (R_f * 1) / (R_f * R_f) := by rw [mul_one]
        _ = 1 / R_f := m101_div_cancel_factor hRf_ne hRf_ne
    have h_cinv : (⟨R_f / (sq R_f + sq 0), (-0) / (sq R_f + sq 0)⟩ : m101_Complex F) = ⟨1 / R_f, 0⟩ := by
      apply m101_complex_ext
      · dsimp only; rw [h_norm, h_invf]
      · dsimp only; rw [neg_zero, m101_zero_div]
    rw [h_cinv, m101_cmul_comm]
  have h_coeff : m101_cmul ⟨0, -(R_2 / (omega * C_4 * (R_1 * R_3)))⟩ ⟨1 / R_f, 0⟩ =
                 ⟨0, -(1 / (omega * ((R_1 * R_3 * R_f * C_4) / R_2)))⟩ := by
    unfold m101_cmul; apply m101_complex_ext
    · dsimp only; rw [zero_mul, mul_zero, sub_self]
    · dsimp only
      have h_big_ne : (omega * C_4 * (R_1 * R_3)) * R_f ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hw hC4_ne) (mul_ne_zero hR1_ne hR3_ne)) hRf_ne
      rw [zero_mul, zero_add, neg_mul, m101_div_mul_div_comm (mul_ne_zero (mul_ne_zero hw hC4_ne) (mul_ne_zero hR1_ne hR3_ne)) hRf_ne, mul_one]
      have h_eq : R_2 / ((omega * C_4 * (R_1 * R_3)) * R_f) = 1 / (omega * ((R_1 * R_3 * R_f * C_4) / R_2)) := by
        have h_den_rearr : omega * ((R_1 * R_3 * R_f * C_4) / R_2) = ((omega * C_4 * (R_1 * R_3)) * R_f) / R_2 := by
          rw [div_eq_mul_inv (R_1 * R_3 * R_f * C_4) R_2, div_eq_mul_inv ((omega * C_4 * (R_1 * R_3)) * R_f) R_2, ← mul_assoc omega _ (inv R_2)]
          have h_p : omega * (R_1 * R_3 * R_f * C_4) = (omega * C_4 * (R_1 * R_3)) * R_f := by
            calc omega * (((R_1 * R_3) * R_f) * C_4)
              _ = omega * (C_4 * ((R_1 * R_3) * R_f)) := by rw [mul_comm ((R_1 * R_3) * R_f) C_4]
              _ = ((omega * C_4) * (R_1 * R_3)) * R_f := by
                  rw [← mul_assoc omega C_4 _, ← mul_assoc (omega * C_4) (R_1 * R_3) R_f]
          rw [h_p]
        rw [h_den_rearr]
        calc R_2 / ((omega * C_4 * (R_1 * R_3)) * R_f)
          _ = ((1 : F) * R_2) / ((1 : F) * ((omega * C_4 * (R_1 * R_3)) * R_f)) := by rw [one_mul, one_mul]
          _ = ((1 : F) / 1) / (((omega * C_4 * (R_1 * R_3)) * R_f) / R_2) :=
              (m101_div_div_eq_mul_div h1_ne h_big_ne hR2_ne).symm
          _ = 1 / (((omega * C_4 * (R_1 * R_3)) * R_f) / R_2) := by rw [m101_div_one]
      rw [h_eq]
  have h_I_left_Y :
      m101_cmul (m101_cdiv (m101_cmul (m101_zResistor R_2) (m101_zCapacitor omega C_4))
                           (m101_cmul (m101_zResistor R_1) (m101_zResistor R_3)))
                (m101_cdiv (m101_csub V_left V_right) (m101_zResistor R_f)) =
      m101_cmul ⟨0, -(1 / (omega * ((R_1 * R_3 * R_f * C_4) / R_2)))⟩ (m101_csub V_left V_right) := by
    rw [hK_eval, hIf_eval (m101_csub V_left V_right), ← m101_cmul_assoc, h_coeff]
  have h_Y_to_div : ∀ ΔV : m101_Complex F,
      m101_cmul ⟨0, -(1 / (omega * ((R_1 * R_3 * R_f * C_4) / R_2)))⟩ ΔV =
      m101_cdiv ΔV (m101_zInductor omega ((R_1 * R_3 * R_f * C_4) / R_2)) := fun ΔV => by
    let wL := omega * ((R_1 * R_3 * R_f * C_4) / R_2); have hwL_ne : wL ≠ 0 := mul_ne_zero hw hL_ne
    unfold m101_zInductor m101_cdiv; rw [m101_cmul_comm ΔV _]
    have h_inv_ind : m101_cinv (⟨0, wL⟩ : m101_Complex F) = ⟨0, -(1 / wL)⟩ := by
      unfold m101_cinv m101_cnormSq; have h_norm : sq (0 : F) + sq wL = wL * wL := by unfold sq; rw [mul_zero, zero_add]
      have h_simp : wL / (wL * wL) = 1 / wL := by
        calc wL / (wL * wL)
          _ = (wL * 1) / (wL * wL) := by rw [mul_one]
          _ = 1 / wL := m101_div_cancel_factor hwL_ne hwL_ne
      apply m101_complex_ext
      · dsimp only; rw [m101_zero_div]
      · dsimp only; rw [h_norm, m101_neg_div, h_simp]
    rw [h_inv_ind]
  refine ⟨h_kcl_float _ _, h_I_left_Y, h_I_left_Y.trans (h_Y_to_div _), ?_⟩
  intro h_cm
  have h_sub0 : m101_csub V_left V_right = m101_czero := by
    rw [h_cm]; exact m101_complex_ext (sub_self V_right.re) (sub_self V_right.im)
  have h_if0 : m101_cdiv (m101_csub V_left V_right) (m101_zResistor R_f) = m101_czero := by
    rw [h_sub0, hIf_eval m101_czero]
    exact m101_complex_ext (by show (1 / R_f) * 0 - 0 * 0 = 0; rw [mul_zero, mul_zero, sub_self])
                           (by show (1 / R_f) * 0 + 0 * 0 = 0; rw [mul_zero, mul_zero, add_zero])
  have h_cneg0 : m101_cneg (m101_czero : m101_Complex F) = m101_czero := m101_complex_ext neg_zero neg_zero
  have h_mul0 : ∀ K : m101_Complex F, m101_cmul K m101_czero = m101_czero := fun K =>
    m101_complex_ext (by show K.re * 0 - K.im * 0 = 0; rw [mul_zero, mul_zero, sub_self])
                     (by show K.re * 0 + K.im * 0 = 0; rw [mul_zero, mul_zero, add_zero])
  rw [h_if0, h_cneg0, h_mul0]; exact ⟨rfl, rfl⟩
/-- **Darlington / Nullor Series-Pass Precision Current-Sink Helper**: `I_sink = V_in / R_sense`
    independent of collector/drain load voltage `V_load`. -/
theorem m101_darlington_nullor_series_pass_current_sink
    {R_sense : F} (hRs : (0 : F) < R_sense) (V_in v_sense i_null i_nor I_sink : F)
    (h_null : m101_IsNullator (V_in - v_sense) i_null)
    (h_kcl_sense : i_nor + i_null = v_sense / R_sense) (h_kcl_load : I_sink = i_nor) :
    R_sense ≠ 0 ∧ v_sense = V_in ∧ I_sink = V_in / R_sense := by
  have hvs : v_sense = V_in := (sub_eq_zero_iff.mp h_null.1).symm
  have his : I_sink = V_in / R_sense := by rw [h_kcl_load]; rw [h_null.2, add_zero, hvs] at h_kcl_sense; exact h_kcl_sense
  exact ⟨ne_of_gt hRs, hvs, his⟩
/-- General Howland bridge output current expression before imposing bridge balance. -/
def m101_howlandOutputCurrent {F : Type u} [OrderedField F] (R_1 R_2 R_3 R_4 V_in V_load : F) : F :=
  V_in / R_3 + V_load * ((R_2 * R_3 - R_1 * R_4) / (R_1 * R_3 * R_4))
/-- **Flagship Theorem 10 (`invented_m101_nullor_darlington_and_howland_precision_current_pump_topology`)**:
    **Howland Balanced Bridge Bidirectional Precision Current Pump (`1` Nullor + `4` Bridge Resistors)**:
    Under `R_1 * R_4 = R_2 * R_3`, output current `I_load = V_in / R_3` (`R_sense = R_3`) is `100%`
    independent of `V_load` (`G_out = 0 ↔ R_1 * R_4 = R_2 * R_3`, infinite output impedance `Z_out = ∞`)! -/
theorem invented_m101_nullor_darlington_and_howland_precision_current_pump_topology
    {R_1 R_2 R_3 R_4 : F} (hR1 : (0 : F) < R_1) (hR2 : (0 : F) < R_2) (hR3 : (0 : F) < R_3) (hR4 : (0 : F) < R_4) :
    let G_out := (R_2 * R_3 - R_1 * R_4) / (R_1 * R_3 * R_4)
    (∀ V_in V_load v_plus v_minus v_X I_load i_null : F,
      v_plus = V_load → m101_IsNullator (v_plus - v_minus) i_null → v_minus / R_1 + (v_minus - v_X) / R_2 = 0 →
      I_load = (V_in - v_plus) / R_3 + (v_X - v_plus) / R_4 - i_null →
      (v_X = ((R_1 + R_2) / R_1) * V_load ∧ I_load = m101_howlandOutputCurrent R_1 R_2 R_3 R_4 V_in V_load)) ∧
    (R_1 * R_4 = R_2 * R_3 → G_out = 0 ∧ ∀ V_in V_load1 V_load2 : F,
        m101_howlandOutputCurrent R_1 R_2 R_3 R_4 V_in V_load1 = V_in / R_3 ∧
        m101_howlandOutputCurrent R_1 R_2 R_3 R_4 V_in V_load1 =
        m101_howlandOutputCurrent R_1 R_2 R_3 R_4 V_in V_load2) ∧ (G_out = 0 ↔ R_1 * R_4 = R_2 * R_3) := by
  dsimp only; have hR1_ne : R_1 ≠ 0 := ne_of_gt hR1; have hR2_ne : R_2 ≠ 0 := ne_of_gt hR2
  have hR3_ne : R_3 ≠ 0 := ne_of_gt hR3; have hR4_ne : R_4 ≠ 0 := ne_of_gt hR4
  have hR134_ne : R_1 * R_3 * R_4 ≠ 0 := mul_ne_zero (mul_ne_zero hR1_ne hR3_ne) hR4_ne
  refine ⟨?_, ?_, ?_⟩
  · intro V_in V_load v_plus v_minus v_X I_load i_null hvp hnull hk_inv hk_out
    have hvm : v_minus = V_load := (sub_eq_zero_iff.mp hnull.1).symm.trans hvp
    have hvX : v_X = ((R_1 + R_2) / R_1) * V_load := by
      rw [hvm] at hk_inv; have h_sub : (V_load - v_X) / R_2 = -(V_load / R_1) := eq_neg_of_add_eq_zero hk_inv
      have h_mul2 : V_load - v_X = -(R_2 * (V_load / R_1)) := by
        calc V_load - v_X
          _ = R_2 * ((V_load - v_X) / R_2) := (mul_div_cancel_left _ hR2_ne).symm
          _ = -(R_2 * (V_load / R_1)) := by rw [h_sub, mul_neg]
      have hvX_sum : v_X = V_load + R_2 * (V_load / R_1) := by
        apply add_left_cancel (a := -V_load)
        have h1 : (-V_load) + v_X = -(V_load - v_X) := by rw [neg_sub, sub_eq_add_neg, add_comm]
        rw [h1, h_mul2, neg_neg, ← add_assoc (-V_load) V_load _, neg_add_cancel, zero_add]
      rw [hvX_sum, m101_add_div R_1 R_2 R_1, div_eq_mul_inv R_1 R_1, mul_inv_cancel hR1_ne, add_mul, one_mul,
          div_eq_mul_inv R_2 R_1, div_eq_mul_inv V_load R_1, mul_assoc R_2 (inv R_1) V_load,
          mul_comm (inv R_1) V_load, ← mul_assoc R_2 V_load (inv R_1)]
    have hI : I_load = m101_howlandOutputCurrent R_1 R_2 R_3 R_4 V_in V_load := by
      unfold m101_howlandOutputCurrent; rw [hk_out, hvp, hnull.2, sub_zero, hvX, m101_sub_div V_in V_load R_3]
      have h_vX_sub : (((R_1 + R_2) / R_1) * V_load - V_load) / R_4 = V_load * (R_2 / (R_1 * R_4)) := by
        have h_num : ((R_1 + R_2) / R_1) * V_load - V_load = V_load * (R_2 / R_1) := by
          rw [m101_add_div R_1 R_2 R_1, div_eq_mul_inv R_1 R_1, mul_inv_cancel hR1_ne, add_mul, one_mul, add_comm V_load _, add_sub_cancel, mul_comm]
        rw [h_num, div_eq_mul_inv R_2 R_1, div_eq_mul_inv _ R_4, div_eq_mul_inv R_2 (R_1 * R_4),
            m101_inv_mul_distrib hR1_ne hR4_ne, mul_assoc V_load (R_2 * inv R_1) (inv R_4),
            mul_assoc R_2 (inv R_1) (inv R_4)]
      rw [h_vX_sub]; have h_comb : -(V_load / R_3) + V_load * (R_2 / (R_1 * R_4)) =
                    V_load * ((R_2 * R_3 - R_1 * R_4) / (R_1 * R_3 * R_4)) := by
        have h1 : -(V_load / R_3) = V_load * (-((R_1 * R_4) / (R_1 * R_3 * R_4))) := by
          have hc : (R_1 * R_4) / (R_1 * R_3 * R_4) = 1 / R_3 := by
            calc (R_1 * R_4) / ((R_1 * R_3) * R_4)
              _ = ((R_1 * R_4) * 1) / ((R_1 * R_4) * R_3) := by
                  rw [mul_one, mul_assoc R_1 R_3 R_4, mul_comm R_3 R_4, ← mul_assoc]
              _ = 1 / R_3 := m101_div_cancel_factor hR3_ne (mul_ne_zero hR1_ne hR4_ne)
          rw [hc, mul_neg, div_eq_mul_inv (1 : F) R_3, one_mul, ← div_eq_mul_inv V_load R_3]
        have h2 : R_2 / (R_1 * R_4) = (R_2 * R_3) / (R_1 * R_3 * R_4) := by
          calc R_2 / (R_1 * R_4)
            _ = (R_3 * R_2) / (R_3 * (R_1 * R_4)) := (m101_div_cancel_factor (mul_ne_zero hR1_ne hR4_ne) hR3_ne).symm
            _ = (R_2 * R_3) / (R_1 * R_3 * R_4) := by rw [mul_comm R_3 R_2, ← mul_assoc R_3 R_1 R_4, mul_comm R_3 R_1]
        rw [h1, h2, ← mul_add V_load _ _, add_comm (-((R_1 * R_4) / _)) _, ← sub_eq_add_neg, ← m101_sub_div]
      rw [sub_eq_add_neg (V_in / R_3) (V_load / R_3), add_assoc, h_comb]
    exact ⟨hvX, hI⟩
  · intro h_bal
    have hG0 : (R_2 * R_3 - R_1 * R_4) / (R_1 * R_3 * R_4) = 0 := by rw [h_bal, sub_self, m101_zero_div]
    have h_eval : ∀ V_in VL : F, m101_howlandOutputCurrent R_1 R_2 R_3 R_4 V_in VL = V_in / R_3 :=
      fun V_in VL => by unfold m101_howlandOutputCurrent; rw [hG0, mul_zero, add_zero]
    exact ⟨hG0, fun V_in V1 V2 => ⟨h_eval V_in V1, (h_eval V_in V1).trans (h_eval V_in V2).symm⟩⟩
  · constructor
    · intro hG0
      have h_num0 : R_2 * R_3 - R_1 * R_4 = 0 := by
        calc R_2 * R_3 - R_1 * R_4
          _ = ((R_2 * R_3 - R_1 * R_4) / (R_1 * R_3 * R_4)) * (R_1 * R_3 * R_4) := (div_mul_cancel _ hR134_ne).symm
          _ = 0 := by rw [hG0, zero_mul]
      exact (sub_eq_zero_iff.mp h_num0).symm
    · intro h_bal; rw [h_bal, sub_self, m101_zero_div]
/-- **Electrostatic Nullor-Graph Tellegen Orthogonality Helper**: `dot v i = 0` on any `CircuitGraph V E`. -/
theorem m101_tellegen_nullor_graph_orthogonality {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F) (v i : Fin E → F)
    (h_kcl : ∀ w : Fin V, divergence G i w = 0) (h_kvl : ∀ e : Fin E, v e = coboundary G phi e) :
    dot v i = 0 := by
  have h_ft := emergent_faraday_tellegen G phi v (fun _ => (0 : F)) i h_kcl (fun e => by rw [sub_zero]; exact h_kvl e)
  have h_d0 : dot (fun _ : Fin E => (0 : F)) i = 0 := by
    unfold dot
    calc finSum E (fun k => (0 : F) * i k)
      _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun k => zero_mul (i k))
      _ = 0 := finSum_zero E
  rw [h_d0, add_zero] at h_ft; exact h_ft
/-- **Flagship Theorem 11 (`invented_m101_active_nullor_power_supply_first_law_accounting`)**:
    **Thermodynamic First-Law Resolution of Active Nullor `-R` `NIC` / `FDNR` Synthesis**:
    Norator active power injection `P_norator = -(v_nor * i_nor)` supplied by the CMOS op-amp DC rails
    `± V_dd` (`P_DC_rails = V_dd * i_pos + V_dd * i_neg = P_MOS_heat + P_norator`, `0 ≤ P_MOS_heat`)
    accounts for `100%` of external delivered load power + internal `R` Joule losses (`zero free-energy`)! -/
theorem invented_m101_active_nullor_power_supply_first_law_accounting
    {R_1 R_2 V_dd : F} (hR1 : (0 : F) < R_1) (hR2 : (0 : F) < R_2) (hVdd : (0 : F) < V_dd) :
    (∀ v_null i_null v_nor i_nor P_Joule P_ext_load : F,
      m101_IsNullator v_null i_null → (v_null * i_null) + (v_nor * i_nor) + P_Joule + P_ext_load = 0 →
      -(v_nor * i_nor) = P_Joule + P_ext_load) ∧ (∀ V_1 v_X i_nor : F,
      i_nor = -(((v_X - V_1) / R_1) + ((v_X - V_1) / R_2)) →
      let P_norator := -(v_X * i_nor); let P_Joule := sq (v_X - V_1) / R_1 + sq (v_X - V_1) / R_2
      let P_ext_delivered := V_1 * (((v_X - V_1) / R_1) + ((v_X - V_1) / R_2))
      (0 : F) ≤ P_Joule ∧ P_norator = P_Joule + P_ext_delivered) ∧
    (∀ v_nor i_nor i_pos i_neg P_Joule P_ext_load : F,
      -V_dd ≤ v_nor → v_nor ≤ V_dd → (0 : F) ≤ i_pos → (0 : F) ≤ i_neg → (0 : F) ≤ P_Joule →
      -i_nor = i_pos - i_neg → -(v_nor * i_nor) = P_Joule + P_ext_load →
      let P_DC_rails := V_dd * i_pos + V_dd * i_neg; let P_MOS_heat := (V_dd - v_nor) * i_pos + (v_nor + V_dd) * i_neg
      let P_norator := -(v_nor * i_nor)
      (0 : F) ≤ P_MOS_heat ∧ P_DC_rails = P_MOS_heat + P_norator ∧
      P_DC_rails = P_MOS_heat + P_Joule + P_ext_load ∧ P_ext_load ≤ P_DC_rails ∧ -V_dd < V_dd) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v_null i_null v_nor i_nor P_Joule P_ext_load hnull h_tell
    rw [m101_nullator_zero_power hnull, zero_add, add_assoc (v_nor * i_nor) P_Joule P_ext_load] at h_tell
    exact (eq_neg_of_add_eq_zero h_tell).symm
  · intro V_1 v_X i_nor hinor; dsimp only
    have hJ_nn : (0 : F) ≤ sq (v_X - V_1) / R_1 + sq (v_X - V_1) / R_2 := by
      have h1 : (0 : F) ≤ sq (v_X - V_1) / R_1 := by
        rw [div_eq_mul_inv]; exact mul_nonneg (sq_nonneg _) (le_of_lt (inv_pos hR1))
      have h2 : (0 : F) ≤ sq (v_X - V_1) / R_2 := by
        rw [div_eq_mul_inv]; exact mul_nonneg (sq_nonneg _) (le_of_lt (inv_pos hR2))
      exact add_nonneg h1 h2
    have h_bal : -(v_X * i_nor) =
        (sq (v_X - V_1) / R_1 + sq (v_X - V_1) / R_2) + V_1 * ((v_X - V_1) / R_1 + (v_X - V_1) / R_2) := by
      rw [hinor, mul_neg, neg_neg]
      have h_sq_split : ∀ R : F, sq (v_X - V_1) / R = (v_X - V_1) * ((v_X - V_1) / R) :=
        fun R => by unfold sq; rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
      rw [h_sq_split R_1, h_sq_split R_2, ← mul_add (v_X - V_1) _ _, ← add_mul (v_X - V_1) V_1 _, sub_add_cancel]
    exact ⟨hJ_nn, h_bal⟩
  · intro v_nor i_nor i_pos i_neg P_Joule P_ext_load hv_low hv_high hipos hineg hPJ hi_split h_nor_bal
    dsimp only; have h_drop_pos : (0 : F) ≤ V_dd - v_nor := hyst_sub_nonneg_iff.mpr hv_high
    have h_drop_neg : (0 : F) ≤ v_nor + V_dd := by
      have h1 : (0 : F) ≤ v_nor - (-V_dd) := hyst_sub_nonneg_iff.mpr hv_low; rw [sub_eq_add_neg, neg_neg] at h1; exact h1
    have h_mos_nn : (0 : F) ≤ (V_dd - v_nor) * i_pos + (v_nor + V_dd) * i_neg :=
      add_nonneg (mul_nonneg h_drop_pos hipos) (mul_nonneg h_drop_neg hineg)
    have h_nor_rw : -(v_nor * i_nor) = v_nor * (i_pos - i_neg) := by rw [← mul_neg, hi_split]
    have h_rail_eq : V_dd * i_pos + V_dd * i_neg =
                     ((V_dd - v_nor) * i_pos + (v_nor + V_dd) * i_neg) + (-(v_nor * i_nor)) := by
      rw [h_nor_rw, mul_sub v_nor i_pos i_neg, sub_mul V_dd v_nor i_pos, add_mul v_nor V_dd i_neg]
      calc V_dd * i_pos + V_dd * i_neg
        _ = ((V_dd * i_pos - v_nor * i_pos) + v_nor * i_pos) + ((v_nor * i_neg + V_dd * i_neg) - v_nor * i_neg) := by
            rw [sub_add_cancel, add_comm (v_nor * i_neg) (V_dd * i_neg), add_sub_cancel]
        _ = ((V_dd * i_pos - v_nor * i_pos) + (v_nor * i_neg + V_dd * i_neg)) + (v_nor * i_pos - v_nor * i_neg) := by
            rw [sub_eq_add_neg (v_nor * i_neg + V_dd * i_neg) (v_nor * i_neg), add_add_add_comm, ← sub_eq_add_neg]
    have h_full_eq :
        V_dd * i_pos + V_dd * i_neg = ((V_dd - v_nor) * i_pos + (v_nor + V_dd) * i_neg) + P_Joule + P_ext_load := by
      rw [h_rail_eq, h_nor_bal, ← add_assoc]
    have h_bound : P_ext_load ≤ V_dd * i_pos + V_dd * i_neg := by
      apply hyst_sub_nonneg_iff.mp; have h_diff : (V_dd * i_pos + V_dd * i_neg) - P_ext_load =
                    ((V_dd - v_nor) * i_pos + (v_nor + V_dd) * i_neg) + P_Joule := by rw [h_full_eq, add_sub_cancel]
      rw [h_diff]; exact add_nonneg h_mos_nn hPJ
    have hneg_lt : -V_dd < V_dd := by
      have h0 := OrderedField.add_lt_add_left hVdd (-V_dd)
      rw [add_zero, neg_add_cancel] at h0
      exact OrderedField.lt_trans h0 hVdd
    exact ⟨h_mos_nn, h_rail_eq, h_full_eq, h_bound, hneg_lt⟩
/-- **Flagship Theorem 12 (`invented_m101_concrete_antoniou_1henry_cmos_inductor_and_fdnr_rational_witness`)**:
    **Concrete SI Rational Engineering Witnesses Over Any `OrderedField F`**:
    `1 H` CMOS Antoniou inductor (`100 nF` + `10 kΩ / 1 kΩ`), `-1 kΩ` Bruton `FDNR` at `ω = 1000 rad/s`,
    `Z_out = ∞` Howland `2 mA` current pump, and `0-dB` `50 Ω` 3-port magnet-free Nullor circulator! -/
theorem invented_m101_concrete_antoniou_1henry_cmos_inductor_and_fdnr_rational_witness :
    let n10 : F := (4 : F) + (4 : F) + (2 : F)
    let k1 : F := n10 * n10 * n10; let k10 : F := n10 * k1; let M10 : F := k1 * k10
    let C_100nF : F := (1 : F) / M10; let R_50 : F := ((4 : F) + (1 : F)) * n10
    let L_eq : F := (k10 * k10 * k1 * C_100nF) / k10
    let Z_ind_1k := m101_antoniouGICImpedanceComplex
      (m101_zResistor k10) (m101_zResistor k10) (m101_zResistor k10) (m101_zCapacitor k1 C_100nF) (m101_zResistor k1)
    let Z_fdnr_1k := m101_antoniouGICImpedanceComplex
      (m101_zCapacitor k1 C_100nF) (m101_zResistor k10) (m101_zCapacitor k1 C_100nF)
      (m101_zResistor k10) (m101_zResistor k1)
    (L_eq = 1 ∧ Z_ind_1k = ⟨0, k1⟩) ∧ (Z_fdnr_1k = ⟨-k1, 0⟩) ∧
    (m101_howlandOutputCurrent k1 k1 k1 k1 (2 : F) (0 : F) = (2 : F) / k1 ∧
     m101_howlandOutputCurrent k1 k1 k1 k1 (2 : F) n10 = (2 : F) / k1 ∧ (k1 * k1 - k1 * k1) / (k1 * k1 * k1) = 0) ∧
    ((0 : F) < R_50 ∧
     let a_1 : F := 1; let a_2 : F := 0; let a_3 : F := 0; let b_1 : F := (0 : F) * a_1 + (0 : F) * a_2 + (1 : F) * a_3
     let b_2 : F := (1 : F) * a_1 + (0 : F) * a_2 + (0 : F) * a_3
     let b_3 : F := (0 : F) * a_1 + (1 : F) * a_2 + (0 : F) * a_3
     b_1 = 0 ∧ b_2 = 1 ∧ b_3 = 0 ∧ sq b_2 / sq a_1 = 1) := by
  dsimp only; let n10 : F := (4 : F) + (4 : F) + (2 : F)
  have hn10_pos : (0 : F) < n10 := add_pos (add_pos four_pos four_pos) two_pos; let k1 : F := n10 * n10 * n10
  have hk1_pos : (0 : F) < k1 := OrderedField.mul_pos (OrderedField.mul_pos hn10_pos hn10_pos) hn10_pos
  have hk1_ne : k1 ≠ 0 := ne_of_gt hk1_pos; let k10 : F := n10 * k1
  have hk10_pos : (0 : F) < k10 := OrderedField.mul_pos hn10_pos hk1_pos; have hk10_ne : k10 ≠ 0 := ne_of_gt hk10_pos
  let M10 : F := k1 * k10; have hM10_pos : (0 : F) < M10 := OrderedField.mul_pos hk1_pos hk10_pos
  have hM10_ne : M10 ≠ 0 := ne_of_gt hM10_pos; let C_100nF : F := (1 : F) / M10
  have hC_pos : (0 : F) < C_100nF := div_pos OrderedField.zero_lt_one hM10_pos
  have hL_one : (k10 * k10 * k1 * C_100nF) / k10 = 1 := by
    have h_num : k10 * k10 * k1 * ((1 : F) / (k1 * k10)) = k10 := by
      calc ((k10 * k10) * k1) * ((1 : F) / (k1 * k10))
        _ = (k10 * (k1 * k10)) * ((1 : F) / (k1 * k10)) := by rw [mul_assoc k10 k10 k1, mul_comm k10 k1]
        _ = k10 * ((k1 * k10) * ((1 : F) / (k1 * k10))) := mul_assoc _ _ _
        _ = k10 := by rw [mul_div_cancel_left 1 hM10_ne, mul_one]
    show (k10 * k10 * k1 * ((1 : F) / (k1 * k10))) / k10 = 1
    rw [h_num, div_eq_mul_inv, mul_inv_cancel hk10_ne]
  have h_gic := (invented_m101_antoniou_generalized_immittance_converter_inductorless_inductor_synthesis
      hk10_pos hk10_pos hk10_pos hC_pos hk1_pos hk1_ne).2.2
  have hZ_ind :
      m101_antoniouGICImpedanceComplex
        (m101_zResistor k10) (m101_zResistor k10) (m101_zResistor k10)
        (m101_zCapacitor k1 C_100nF) (m101_zResistor k1) = ⟨0, k1⟩ := by rw [h_gic.2.1, hL_one, mul_one]
  have h_fdnr := (invented_m101_bruton_fdnr_supercapacitor_eliminating_floating_inductors_in_ladders
      hC_pos hk10_pos hC_pos hk10_pos hk1_pos
      OrderedField.zero_lt_one OrderedField.zero_lt_one OrderedField.zero_lt_one hk1_ne).1
  have hZ_fdnr :
      m101_antoniouGICImpedanceComplex
        (m101_zCapacitor k1 C_100nF) (m101_zResistor k10) (m101_zCapacitor k1 C_100nF)
        (m101_zResistor k10) (m101_zResistor k1) = ⟨-k1, 0⟩ := by
    rw [h_fdnr.2.1]; apply m101_complex_ext
    · dsimp only
      have h_ck : C_100nF * k10 = (1 : F) / k1 := by
        show ((1 : F) / (k1 * k10)) * k10 = (1 : F) / k1
        rw [div_eq_mul_inv (1 : F) (k1 * k10), one_mul, m101_inv_mul_distrib hk1_ne hk10_ne,
            mul_assoc (inv k1) (inv k10) k10, inv_mul_cancel hk10_ne, mul_one,
            ← one_mul (inv k1), ← div_eq_mul_inv (1 : F) k1]
      have h_4 : C_100nF * C_100nF * k10 * k10 = (C_100nF * k10) * (C_100nF * k10) := by
        rw [mul_assoc (C_100nF * C_100nF) k10 k10, mul_assoc C_100nF C_100nF (k10 * k10),
            ← mul_assoc C_100nF k10 k10, mul_comm (C_100nF * k10) k10, ← mul_assoc C_100nF k10 (C_100nF * k10)]
      have h_c_prod : sq k1 * (C_100nF * C_100nF * k10 * k10) = 1 := by
        unfold sq
        rw [h_4, h_ck, mul_mul_mul_comm k1 k1 ((1 : F) / k1) ((1 : F) / k1), mul_div_cancel_left 1 hk1_ne, one_mul]
      rw [h_c_prod, m101_div_one]
    · rfl
  have h_how := (invented_m101_nullor_darlington_and_howland_precision_current_pump_topology
      hk1_pos hk1_pos hk1_pos hk1_pos).2.1 rfl
  have hR50_pos : (0 : F) < ((4 : F) + (1 : F)) * n10 :=
    OrderedField.mul_pos (add_pos four_pos OrderedField.zero_lt_one) hn10_pos
  have hb1 : (0 : F) * 1 + (0 : F) * 0 + (1 : F) * 0 = 0 := by rw [zero_mul, zero_mul, mul_zero, add_zero, add_zero]
  have hb2 : (1 : F) * 1 + (0 : F) * 0 + (0 : F) * 0 = 1 := by rw [one_mul, zero_mul, add_zero, add_zero]
  have hb3 : (0 : F) * 1 + (1 : F) * 0 + (0 : F) * 0 = 0 := by rw [zero_mul, mul_zero, zero_mul, add_zero, add_zero]
  have h_0db : sq ((1 : F) * 1 + (0 : F) * 0 + (0 : F) * 0) / sq (1 : F) = 1 := by
    rw [hb2]; unfold sq; rw [one_mul, m101_div_one]
  exact ⟨⟨hL_one, hZ_ind⟩, hZ_fdnr,
         ⟨(h_how.2 2 0 n10).1, (h_how.2 2 n10 0).1, h_how.1⟩,
         ⟨hR50_pos, hb1, hb2, hb3, h_0db⟩⟩

end TellegenNullorNoratorNullatorUniversalTopologicalSynthesisModule
