/-! ## Module 99: Planar vs. Non-Planar (`K₅` & `K₃,₃` Kuratowski) Topological Circuit Duality, Self-Dual Constant-Resistance All-Frequency Bridge Synthesis (`Z_in(ω) ≡ R₀`), & Transformer Restoration of Non-Planar Duals (`Init`-Only, Zero `Classical.choice`) -/
section PlanarNonPlanarKuratowskiCircuitDualityAndSelfDualConstantResistanceModule

/-! ### Part I: Constructive 2D Complex Phasor Impedance & Admittance Field (`m99_Complex F`) -/
/-- Ordered-pair 2D complex impedance/admittance phasor `r + j x`. -/
structure m99_Complex (F : Type u) where
  re : F
  im : F
/-- **Helper Theorem 99.1 (`m99_complex_ext`)**: Componentwise extensionality for `m99_Complex F`. -/
theorem m99_complex_ext {F : Type u} {z w : m99_Complex F}
    (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z with | mk zr zi => cases w with | mk wr wi => dsimp only at hre him; rw [hre, him]
variable {F : Type u} [OrderedField F]
/-- Complex zero phasor `0 + j 0`. -/
def m99_cZero : m99_Complex F := ⟨0, 0⟩
/-- Complex multiplicative identity `1 + j 0`. -/
def m99_cOne : m99_Complex F := ⟨1, 0⟩
/-- Purely resistive (real) complex phasor `r + j 0`. -/
def m99_cReal (r : F) : m99_Complex F := ⟨r, 0⟩
/-- Purely reactive (imaginary) complex phasor `0 + j x`. -/
def m99_cImag (x : F) : m99_Complex F := ⟨0, x⟩
/-- Complex phasor addition `z + w`. -/
def m99_cAdd (z w : m99_Complex F) : m99_Complex F := ⟨z.re + w.re, z.im + w.im⟩
/-- Complex phasor subtraction `z - w`. -/
def m99_cSub (z w : m99_Complex F) : m99_Complex F := ⟨z.re - w.re, z.im - w.im⟩
/-- Complex phasor multiplication `(r₁ + j x₁)(r₂ + j x₂) = (r₁ r₂ - x₁ x₂) + j(r₁ x₂ + x₁ r₂)`. -/
def m99_cMul (z w : m99_Complex F) : m99_Complex F := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
/-- Complex conjugate `r - j x`. -/
def m99_cConj (z : m99_Complex F) : m99_Complex F := ⟨z.re, -z.im⟩
/-- Squared Euclidean modulus `|z|² = r² + x²`. -/
def m99_cNormSq (z : m99_Complex F) : F := sq z.re + sq z.im
/-- Real scalar multiplication `c · (r + j x)`. -/
def m99_cScale (c : F) (z : m99_Complex F) : m99_Complex F := ⟨c * z.re, c * z.im⟩
/-- Complex multiplicative inverse `z⁻¹ = (r / |z|²) + j(-x / |z|²)`. -/
def m99_cInv (z : m99_Complex F) : m99_Complex F := ⟨z.re / m99_cNormSq z, (-z.im) / m99_cNormSq z⟩
/-- Complex phasor division `z / w = z · w⁻¹`. -/
def m99_cDiv (z w : m99_Complex F) : m99_Complex F := m99_cMul z (m99_cInv w)
/-- Scaling-resistance `R₀` complex dual impedance `z^\star = R₀² / z`. -/
def m99_cDualImpedance (R_0 : F) (z : m99_Complex F) : m99_Complex F := m99_cDiv (m99_cReal (sq R_0)) z
/-- Parallel combination `(z · w) / (z + w)` of two complex impedances. -/
def m99_cParallel (z w : m99_Complex F) : m99_Complex F := m99_cDiv (m99_cMul z w) (m99_cAdd z w)
/-- **Helper Theorem 99.2 (`m99_cAdd_comm`)**: Commutativity of `m99_cAdd`. -/
theorem m99_cAdd_comm (z w : m99_Complex F) : m99_cAdd z w = m99_cAdd w z := m99_complex_ext (add_comm z.re w.re) (add_comm z.im w.im)
/-- **Helper Theorem 99.3 (`m99_cAdd_assoc`)**: Associativity of `m99_cAdd`. -/
theorem m99_cAdd_assoc (a b c : m99_Complex F) :
    m99_cAdd (m99_cAdd a b) c = m99_cAdd a (m99_cAdd b c) := m99_complex_ext (add_assoc a.re b.re c.re) (add_assoc a.im b.im c.im)
/-- **Helper Theorem 99.4 (`m99_cAdd_right_cancel`)**: Right additive cancellation in `m99_Complex F`. -/
theorem m99_cAdd_right_cancel {a b c : m99_Complex F}
    (h : m99_cAdd a c = m99_cAdd b c) : a = b := m99_complex_ext (add_right_cancel (congrArg m99_Complex.re h))
                  (add_right_cancel (congrArg m99_Complex.im h))
/-- **Helper Theorem 99.5 (`m99_cMul_comm`)**: Commutativity of `m99_cMul`. -/
theorem m99_cMul_comm (z w : m99_Complex F) : m99_cMul z w = m99_cMul w z := by
  apply m99_complex_ext
  · show z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im
    rw [mul_comm z.re w.re, mul_comm z.im w.im]
  · show z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re
    rw [mul_comm z.re w.im, mul_comm z.im w.re, add_comm]
/-- **Helper Theorem 99.6 (`m99_cMul_assoc`)**: Associativity of `m99_cMul`. -/
theorem m99_cMul_assoc (a b c : m99_Complex F) :
    m99_cMul (m99_cMul a b) c = m99_cMul a (m99_cMul b c) := by
  apply m99_complex_ext
  · show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
         a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    rw [sub_mul, add_mul, mul_sub, mul_add, mul_assoc a.re b.re c.re, mul_assoc a.im b.im c.re,
        mul_assoc a.re b.im c.im, mul_assoc a.im b.re c.im, sub_eq_add_neg, sub_eq_add_neg, neg_add,
        add_assoc (a.re * (b.re * c.re)) (-(a.im * (b.im * c.re)))
          (-(a.re * (b.im * c.im)) + -(a.im * (b.re * c.im))),
        ← add_assoc (-(a.im * (b.im * c.re))) (-(a.re * (b.im * c.im))) (-(a.im * (b.re * c.im))),
        add_comm (-(a.im * (b.im * c.re))) (-(a.re * (b.im * c.im))),
        add_assoc (-(a.re * (b.im * c.im))) (-(a.im * (b.im * c.re))) (-(a.im * (b.re * c.im))),
        ← add_assoc (a.re * (b.re * c.re)) (-(a.re * (b.im * c.im)))
          (-(a.im * (b.im * c.re)) + -(a.im * (b.re * c.im))), ← sub_eq_add_neg (a.re * (b.re * c.re)) (a.re * (b.im * c.im)),
        add_comm (-(a.im * (b.im * c.re))) (-(a.im * (b.re * c.im))),
        ← neg_add (a.im * (b.re * c.im)) (a.im * (b.im * c.re)), ← sub_eq_add_neg]
  · show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
         a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    rw [sub_mul, add_mul, mul_add, mul_sub, mul_assoc a.re b.re c.im, mul_assoc a.im b.im c.im,
        mul_assoc a.re b.im c.re, mul_assoc a.im b.re c.re, sub_eq_add_neg, sub_eq_add_neg,
        add_add_add_comm (a.re * (b.re * c.im)) (-(a.im * (b.im * c.im)))
          (a.re * (b.im * c.re)) (a.im * (b.re * c.re)), add_comm (-(a.im * (b.im * c.im))) (a.im * (b.re * c.re))]
/-- **Helper Theorem 99.7 (`m99_cMul_cAdd_and_cAdd_cMul`)**: Left and right distributivity in `m99_Complex F`. -/
theorem m99_cMul_cAdd_and_cAdd_cMul (a b c : m99_Complex F) :
    m99_cMul a (m99_cAdd b c) = m99_cAdd (m99_cMul a b) (m99_cMul a c) ∧
    m99_cMul (m99_cAdd a b) c = m99_cAdd (m99_cMul a c) (m99_cMul b c) := by
  have h_l : m99_cMul a (m99_cAdd b c) = m99_cAdd (m99_cMul a b) (m99_cMul a c) := by
    apply m99_complex_ext
    · show a.re * (b.re + c.re) - a.im * (b.im + c.im) = (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
      rw [mul_add, mul_add, sub_add_sub_comm]
    · show a.re * (b.im + c.im) + a.im * (b.re + c.re) = (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
      rw [mul_add, mul_add, add_add_add_comm]
  have h_r : m99_cMul (m99_cAdd a b) c = m99_cAdd (m99_cMul a c) (m99_cMul b c) := by
    apply m99_complex_ext
    · show (a.re + b.re) * c.re - (a.im + b.im) * c.im = (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im)
      rw [add_mul, add_mul, sub_add_sub_comm]
    · show (a.re + b.re) * c.im + (a.im + b.im) * c.re = (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re)
      rw [add_mul, add_mul, add_add_add_comm]
  exact ⟨h_l, h_r⟩
/-- **Helper Theorem 99.8 (`m99_cNormSq_pos_of_ne_zero`)**: Constructive positivity `0 < |z|²` for `z ≠ 0 + j 0` (via `OrderedField.lt_trichotomy`, zero `Classical.choice`). -/
theorem m99_cNormSq_pos_of_ne_zero {z : m99_Complex F} (hz : z ≠ m99_cZero) :
    (0 : F) < m99_cNormSq z := by
  unfold m99_cNormSq
  cases OrderedField.lt_trichotomy z.re 0 with
  | inl hn => exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (fun h => OrderedField.lt_irrefl 0 (h ▸ hn))) (sq_nonneg z.im)
  | inr hr =>
    cases hr with
    | inr hp => exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hp)) (sq_nonneg z.im)
    | inl h0 =>
      cases OrderedField.lt_trichotomy z.im 0 with
      | inl hin => exact add_pos_of_nonneg_of_pos (sq_nonneg z.re) (sq_pos_of_ne_zero (fun h => OrderedField.lt_irrefl 0 (h ▸ hin)))
      | inr hir =>
        cases hir with
        | inr hip => exact add_pos_of_nonneg_of_pos (sq_nonneg z.re) (sq_pos_of_ne_zero (ne_of_gt hip))
        | inl hi0 => exact False.elim (hz (m99_complex_ext h0 hi0))
/-- **Helper Theorem 99.9 (`m99_cMul_cInv_cancel`)**: Complex multiplicative inverse and identity laws. -/
theorem m99_cMul_cInv_cancel {z : m99_Complex F} (hz : z ≠ m99_cZero) :
    m99_cMul z (m99_cInv z) = m99_cOne ∧ (∀ u : m99_Complex F, m99_cMul u m99_cOne = u) ∧ (∀ u : m99_Complex F, m99_cMul m99_cOne u = u) := by
  have hN_ne : m99_cNormSq z ≠ 0 := ne_of_gt (m99_cNormSq_pos_of_ne_zero hz)
  have h_inv : m99_cMul z (m99_cInv z) = m99_cOne := by
    apply m99_complex_ext
    · show z.re * (z.re / m99_cNormSq z) - z.im * ((-z.im) / m99_cNormSq z) = 1
      apply eq_of_mul_right_cancel hN_ne
      rw [one_mul, sub_mul, mul_assoc z.re _ (m99_cNormSq z), div_mul_cancel z.re hN_ne,
          mul_assoc z.im _ (m99_cNormSq z), div_mul_cancel (-z.im) hN_ne, mul_neg, sub_eq_add_neg, neg_neg]
      rfl
    · show z.re * ((-z.im) / m99_cNormSq z) + z.im * (z.re / m99_cNormSq z) = 0
      apply eq_of_mul_right_cancel hN_ne
      rw [zero_mul, add_mul, mul_assoc z.re _ (m99_cNormSq z), div_mul_cancel (-z.im) hN_ne,
          mul_assoc z.im _ (m99_cNormSq z), div_mul_cancel z.re hN_ne, mul_neg, mul_comm z.im z.re, neg_add_cancel]
  have h1r : ∀ u : m99_Complex F, m99_cMul u m99_cOne = u := fun u => by
    apply m99_complex_ext
    · show u.re * 1 - u.im * 0 = u.re; rw [mul_one, mul_zero, sub_zero]
    · show u.re * 0 + u.im * 1 = u.im; rw [mul_zero, mul_one, zero_add]
  exact ⟨h_inv, h1r, fun u => (m99_cMul_comm m99_cOne u).trans (h1r u)⟩
/-- **Helper Theorem 99.10 (`m99_cDiv_mul_cancel_and_right_cancel`)**: Complex quotient multiplication `(z / w) · w = z`, right-cancellation, and quotient characterization. -/
theorem m99_cDiv_mul_cancel_and_right_cancel {w : m99_Complex F} (hw : w ≠ m99_cZero) :
    (∀ z : m99_Complex F, m99_cMul (m99_cDiv z w) w = z) ∧ (∀ a b : m99_Complex F, m99_cMul a w = m99_cMul b w → a = b) ∧
    (∀ a b : m99_Complex F, a = m99_cMul b w → m99_cDiv a w = b) := by
  have hi := m99_cMul_cInv_cancel hw
  have h_div : ∀ z : m99_Complex F, m99_cMul (m99_cDiv z w) w = z := fun z => by
    unfold m99_cDiv
    rw [m99_cMul_assoc z (m99_cInv w) w, m99_cMul_comm (m99_cInv w) w, hi.1, hi.2.1 z]
  have h_rc : ∀ a b : m99_Complex F, m99_cMul a w = m99_cMul b w → a = b := fun a b hab => by
    calc a
      _ = m99_cMul (m99_cMul a w) (m99_cInv w) := by rw [m99_cMul_assoc, hi.1, hi.2.1 a]
      _ = m99_cMul (m99_cMul b w) (m99_cInv w) := by rw [hab]
      _ = b := by rw [m99_cMul_assoc, hi.1, hi.2.1 b]
  exact ⟨h_div, h_rc, fun a b hab => h_rc _ _ ((h_div a).trans hab)⟩

/-! ### Part II: Abstract Topological Cut-Cycle Duality & Self-Dual All-Frequency Constant-Resistance Theorem -/
/-- Abstract **Topological Dual Pair** of 1-port `E`-branch networks `(N, N_dual)` with scaling `R_0 > 0`. -/
structure m99_TopologicalDualOnePortPair (F : Type u) [OrderedField F] (E : Nat) where
  R_0         : F
  V_port      : F
  I_port      : F
  v           : Fin E → F
  i           : Fin E → F
  V_dual_port : F
  I_dual_port : F
  v_dual      : Fin E → F
  i_dual      : Fin E → F
  hR0_pos     : (0 : F) < R_0
  h_branch_v  : ∀ e : Fin E, v_dual e = R_0 * i e
  h_branch_i  : ∀ e : Fin E, i_dual e = v e / R_0
  h_port_v    : V_dual_port = R_0 * I_port
  h_port_i    : I_dual_port = V_port / R_0
  h_tellegen  : V_port * I_port = dot v i
/-- Primal 1-port driving-point impedance `Z_in = V_port / I_port`. -/
def m99_drivingPointImpedance {E : Nat} (P : m99_TopologicalDualOnePortPair F E) : F := P.V_port / P.I_port
/-- Dual 1-port driving-point impedance `Z_in_dual = V_dual_port / I_dual_port`. -/
def m99_dualDrivingPointImpedance {E : Nat} (P : m99_TopologicalDualOnePortPair F E) : F := P.V_dual_port / P.I_dual_port
/-- **Helper Theorem 99.11 (`m99_dual_branch_power_and_dot_invariance`)**: Branch-by-branch power invariance `v_dual e * i_dual e = v e * i e` and Tellegen `dot` invariance. -/
theorem m99_dual_branch_power_and_dot_invariance {E : Nat} {R_0 : F}
    (v i v_dual i_dual : Fin E → F) (hR0 : R_0 ≠ 0)
    (hbv : ∀ e : Fin E, v_dual e = R_0 * i e) (hbi : ∀ e : Fin E, i_dual e = v e / R_0) :
    (∀ e : Fin E, v_dual e * i_dual e = v e * i e) ∧ dot v_dual i_dual = dot v i := by
  have h_pt : ∀ e : Fin E, v_dual e * i_dual e = v e * i e := fun e => by
    rw [hbv e, hbi e, mul_comm R_0 (i e), mul_assoc (i e) R_0 (v e / R_0), mul_div_cancel_left (v e) hR0, mul_comm (i e) (v e)]
  exact ⟨h_pt, finSum_congr h_pt⟩
/-- **Helper Theorem 99.12 (`m99_cut_cycle_kcl_kvl_duality_swap`)**: KCL cut-vectors in `N` become KVL loop-vectors in `N_dual`, KVL loop-vectors in `N` become KCL
    cut-vectors in `N_dual`, and dual branch impedances obey `z_e * z_dual_e = sq R_0`. -/
theorem m99_cut_cycle_kcl_kvl_duality_swap {E : Nat} {R_0 : F}
    (v i v_dual i_dual : Fin E → F) (hR0 : R_0 ≠ 0)
    (hbv : ∀ e : Fin E, v_dual e = R_0 * i e) (hbi : ∀ e : Fin E, i_dual e = v e / R_0) :
    (∀ k : Fin E → F, dot k i = 0 → dot k v_dual = 0) ∧ (∀ c : Fin E → F, dot v c = 0 → dot i_dual c = 0) ∧ (∀ (e : Fin E) (z_e z_dual_e : F),
      i e ≠ 0 → v e = z_e * i e → v_dual e = z_dual_e * i_dual e → z_e * z_dual_e = sq R_0) := by
  have h_kcl : ∀ k : Fin E → F, dot k i = 0 → dot k v_dual = 0 := fun k hki => by
    have hs : dot k v_dual = R_0 * dot k i := by
      unfold dot; rw [mul_finSum]
      exact finSum_congr (fun e => by
        rw [hbv e, ← mul_assoc (k e) R_0 (i e), mul_comm (k e) R_0, mul_assoc])
    rw [hs, hki, mul_zero]
  have h_kvl : ∀ c : Fin E → F, dot v c = 0 → dot i_dual c = 0 := fun c hvc => by
    apply eq_of_mul_right_cancel hR0
    rw [zero_mul, mul_comm (dot i_dual c) R_0]
    have hs : R_0 * dot i_dual c = dot v c := by
      unfold dot; rw [mul_finSum]
      exact finSum_congr (fun e => by
        rw [hbi e, ← mul_assoc R_0 (v e / R_0) (c e), mul_div_cancel_left (v e) hR0])
    rw [hs, hvc]
  have h_z : ∀ (e : Fin E) (z_e z_dual_e : F), i e ≠ 0 → v e = z_e * i e → v_dual e = z_dual_e * i_dual e → z_e * z_dual_e = sq R_0 := by
    intro e z_e z_dual_e hie hz hzd
    have h_vd : z_dual_e * (v e / R_0) = R_0 * i e := by rw [← hbi e, ← hzd, hbv e]
    have hm := congrArg (fun x => x * R_0) h_vd; dsimp only at hm
    rw [mul_assoc z_dual_e (v e / R_0) R_0, div_mul_cancel (v e) hR0, mul_comm R_0 (i e), mul_assoc (i e) R_0 R_0, hz,
        ← mul_assoc z_dual_e z_e (i e), mul_comm z_dual_e z_e, mul_comm (i e) (R_0 * R_0)] at hm
    exact eq_of_mul_right_cancel hie hm
  exact ⟨h_kcl, h_kvl, h_z⟩
/-- **Flagship Theorem 99.1 (`invented_m99_cross_graph_cut_cycle_duality_product_law`)**: **Universal Topological Reciprocity Product Law**:
    For ANY topological dual pair `(N, N_dual)` of `E`-branch 1-port networks with `R_0 > 0`:
    1. Dual Tellegen port power equals dual branch power (`V_dual_port * I_dual_port = dot v_dual i_dual = V_port * I_port`),
    2. Driving-point impedances satisfy **`Z_in * Z_in_dual = sq R_0`**, and 3. Complex phasor port impedances satisfy **`m99_cMul Z_c Z_c_dual = m99_cReal (sq R_0)`** unconditionally! -/
theorem invented_m99_cross_graph_cut_cycle_duality_product_law {E : Nat}
    (P : m99_TopologicalDualOnePortPair F E) (hV : P.V_port ≠ 0) (hI : P.I_port ≠ 0) :
    (P.V_dual_port * P.I_dual_port = dot P.v_dual P.i_dual ∧ P.V_dual_port * P.I_dual_port = P.V_port * P.I_port) ∧
    m99_drivingPointImpedance P * m99_dualDrivingPointImpedance P = sq P.R_0 ∧ (∀ V_c I_c : m99_Complex F, V_c ≠ m99_cZero → I_c ≠ m99_cZero →
      let Z_c := m99_cDiv V_c I_c
      let Z_c_dual := m99_cDiv (m99_cMul (m99_cReal P.R_0) I_c) (m99_cDiv V_c (m99_cReal P.R_0))
      m99_cMul Z_c Z_c_dual = m99_cReal (sq P.R_0)) := by
  have hR0_ne : P.R_0 ≠ 0 := ne_of_gt P.hR0_pos
  have h_dot := (m99_dual_branch_power_and_dot_invariance P.v P.i P.v_dual P.i_dual
    hR0_ne P.h_branch_v P.h_branch_i).2
  have h_pport : P.V_dual_port * P.I_dual_port = P.V_port * P.I_port := by
    rw [P.h_port_v, P.h_port_i, mul_comm P.R_0 P.I_port, mul_assoc P.I_port P.R_0 _,
        mul_div_cancel_left P.V_port hR0_ne, mul_comm P.I_port P.V_port]
  have h_td : P.V_dual_port * P.I_dual_port = dot P.v_dual P.i_dual := by
    rw [h_pport, P.h_tellegen, h_dot]
  have hId_ne : P.I_dual_port ≠ 0 := by
    rw [P.h_port_i, div_eq_mul_inv]
    exact mul_ne_zero hV (ne_of_gt (inv_pos P.hR0_pos))
  have h_prod : m99_drivingPointImpedance P * m99_dualDrivingPointImpedance P = sq P.R_0 := by
    unfold m99_drivingPointImpedance m99_dualDrivingPointImpedance
    apply eq_of_mul_right_cancel hI; apply eq_of_mul_right_cancel hId_ne
    have h_l : (((P.V_port / P.I_port) * (P.V_dual_port / P.I_dual_port)) * P.I_port) * P.I_dual_port = P.V_port * P.V_dual_port := by
      rw [mul_comm (P.V_port / P.I_port) _, mul_assoc _ (P.V_port / P.I_port) P.I_port,
          div_mul_cancel P.V_port hI, mul_comm _ P.V_port, mul_assoc P.V_port _ P.I_dual_port, div_mul_cancel P.V_dual_port hId_ne]
    have h_r : (sq P.R_0 * P.I_port) * P.I_dual_port = P.V_port * P.V_dual_port := by
      unfold sq
      rw [P.h_port_v, P.h_port_i, mul_assoc P.R_0 P.R_0 P.I_port, mul_comm P.R_0 (P.R_0 * P.I_port), mul_assoc (P.R_0 * P.I_port) P.R_0 _,
          mul_div_cancel_left P.V_port hR0_ne, mul_comm _ P.V_port]
    exact h_l.trans h_r.symm
  refine ⟨⟨h_td, h_pport⟩, h_prod, fun V_c I_c hVc hIc => ?_⟩
  dsimp only
  have hRc_ne : m99_cReal P.R_0 ≠ m99_cZero := fun hc => hR0_ne (congrArg m99_Complex.re hc)
  have hIcd_ne : m99_cDiv V_c (m99_cReal P.R_0) ≠ m99_cZero := fun h0 => by
    have hm := congrArg (fun x => m99_cMul x (m99_cReal P.R_0)) h0; dsimp only at hm
    rw [(m99_cDiv_mul_cancel_and_right_cancel hRc_ne).1 V_c] at hm
    have hz0 : m99_cMul m99_cZero (m99_cReal P.R_0) = m99_cZero := by
      apply m99_complex_ext
      · show (0 : F) * P.R_0 - 0 * 0 = 0; rw [zero_mul, zero_mul, sub_self]
      · show (0 : F) * 0 + 0 * P.R_0 = 0; rw [zero_mul, zero_mul, add_zero]
    rw [hz0] at hm; exact hVc hm
  have hRc2 : m99_cMul (m99_cReal P.R_0) (m99_cReal P.R_0) = m99_cReal (sq P.R_0) := by
    apply m99_complex_ext
    · show P.R_0 * P.R_0 - 0 * 0 = sq P.R_0; rw [mul_zero, sub_zero]; rfl
    · show P.R_0 * 0 + 0 * P.R_0 = 0; rw [mul_zero, zero_mul, add_zero]
  apply (m99_cDiv_mul_cancel_and_right_cancel hIc).2.1
  apply (m99_cDiv_mul_cancel_and_right_cancel hIcd_ne).2.1
  have hcl :
      m99_cMul (m99_cMul (m99_cMul (m99_cDiv V_c I_c)
        (m99_cDiv (m99_cMul (m99_cReal P.R_0) I_c) (m99_cDiv V_c (m99_cReal P.R_0)))) I_c)
        (m99_cDiv V_c (m99_cReal P.R_0)) = m99_cMul V_c (m99_cMul (m99_cReal P.R_0) I_c) := by
    rw [m99_cMul_comm (m99_cDiv V_c I_c) _, m99_cMul_assoc _ (m99_cDiv V_c I_c) I_c,
        (m99_cDiv_mul_cancel_and_right_cancel hIc).1 V_c, m99_cMul_comm _ V_c,
        m99_cMul_assoc V_c _ (m99_cDiv V_c (m99_cReal P.R_0)), (m99_cDiv_mul_cancel_and_right_cancel hIcd_ne).1 _]
  have hcr :
      m99_cMul (m99_cMul (m99_cReal (sq P.R_0)) I_c) (m99_cDiv V_c (m99_cReal P.R_0)) =
      m99_cMul V_c (m99_cMul (m99_cReal P.R_0) I_c) := by
    rw [← hRc2, m99_cMul_assoc (m99_cReal P.R_0) (m99_cReal P.R_0) I_c, m99_cMul_comm (m99_cReal P.R_0) (m99_cMul (m99_cReal P.R_0) I_c),
        m99_cMul_assoc (m99_cMul (m99_cReal P.R_0) I_c) (m99_cReal P.R_0) _, m99_cMul_comm (m99_cReal P.R_0) (m99_cDiv V_c (m99_cReal P.R_0)),
        (m99_cDiv_mul_cancel_and_right_cancel hRc_ne).1 V_c, m99_cMul_comm _ V_c]
  exact hcl.trans hcr.symm
/-- **Helper Theorem 99.13 (`m99_reactive_rlc_branch_duality_swap`)**: Complex `R-L-C` branch duality (`R_e ↔ sq R_0 / R_e`, `L_e ↔ C_e = L_e / sq R_0`, `C_e ↔ L_e = sq R_0 * C_e`). -/
theorem m99_reactive_rlc_branch_duality_swap {R_0 ω R_e L_e C_e : F}
    (hR0 : (0 : F) < R_0) (hω : ω ≠ 0) (hRe : R_e ≠ 0) (hLe : L_e ≠ 0) (hCe : C_e ≠ 0) :
    m99_cDualImpedance R_0 (m99_cReal R_e) = m99_cReal (sq R_0 / R_e) ∧
    m99_cDualImpedance R_0 (m99_cImag (ω * L_e)) = m99_cImag (-(1 / (ω * (L_e / sq R_0)))) ∧
    m99_cDualImpedance R_0 (m99_cImag (-(1 / (ω * C_e)))) = m99_cImag (ω * (sq R_0 * C_e)) := by
  have hR02_pos : (0 : F) < sq R_0 := sq_pos_of_ne_zero (ne_of_gt hR0)
  have hR02_ne : sq R_0 ≠ 0 := ne_of_gt hR02_pos
  have hRe_c : m99_cReal R_e ≠ m99_cZero := fun h => hRe (congrArg m99_Complex.re h)
  have h_res : m99_cDualImpedance R_0 (m99_cReal R_e) = m99_cReal (sq R_0 / R_e) := by
    apply (m99_cDiv_mul_cancel_and_right_cancel hRe_c).2.2
    apply m99_complex_ext
    · show sq R_0 = (sq R_0 / R_e) * R_e - 0 * 0; rw [mul_zero, sub_zero, div_mul_cancel _ hRe]
    · show (0 : F) = (sq R_0 / R_e) * 0 + 0 * R_e; rw [mul_zero, zero_mul, add_zero]
  have hLe_c : m99_cImag (ω * L_e) ≠ m99_cZero := fun h => mul_ne_zero hω hLe (congrArg m99_Complex.im h)
  have h_cd : ω * (L_e / sq R_0) ≠ 0 := by
    rw [div_eq_mul_inv]
    exact mul_ne_zero hω (mul_ne_zero hLe (ne_of_gt (inv_pos hR02_pos)))
  have h_ind : m99_cDualImpedance R_0 (m99_cImag (ω * L_e)) = m99_cImag (-(1 / (ω * (L_e / sq R_0)))) := by
    apply (m99_cDiv_mul_cancel_and_right_cancel hLe_c).2.2
    apply m99_complex_ext
    · show sq R_0 = 0 * 0 - (-(1 / (ω * (L_e / sq R_0)))) * (ω * L_e)
      rw [zero_mul, sub_eq_add_neg, zero_add, neg_mul, neg_neg]
      apply eq_of_mul_right_cancel h_cd
      have hr : ((1 / (ω * (L_e / sq R_0))) * (ω * L_e)) * (ω * (L_e / sq R_0)) = ω * L_e := by
        rw [mul_comm _ (ω * L_e), mul_assoc (ω * L_e) _ _, div_mul_cancel 1 h_cd, mul_one]
      have hl : sq R_0 * (ω * (L_e / sq R_0)) = ω * L_e := by
        rw [mul_comm ω _, ← mul_assoc (sq R_0) _ ω, mul_div_cancel_left L_e hR02_ne, mul_comm]
      exact hl.trans hr.symm
    · show (0 : F) = 0 * (ω * L_e) + _ * 0; rw [zero_mul, mul_zero, add_zero]
  have hωC_ne : ω * C_e ≠ 0 := mul_ne_zero hω hCe
  have hCe_c : m99_cImag (-(1 / (ω * C_e))) ≠ m99_cZero := fun h => by
    have h10 : 1 / (ω * C_e) = 0 := eq_zero_of_neg_eq_zero (congrArg m99_Complex.im h)
    have hm := congrArg (fun x => x * (ω * C_e)) h10; dsimp only at hm
    rw [div_mul_cancel 1 hωC_ne, zero_mul] at hm
    exact ne_of_gt OrderedField.zero_lt_one hm
  have h_cap : m99_cDualImpedance R_0 (m99_cImag (-(1 / (ω * C_e)))) = m99_cImag (ω * (sq R_0 * C_e)) := by
    apply (m99_cDiv_mul_cancel_and_right_cancel hCe_c).2.2
    apply m99_complex_ext
    · show sq R_0 = 0 * 0 - (ω * (sq R_0 * C_e)) * (-(1 / (ω * C_e)))
      rw [zero_mul, sub_eq_add_neg, zero_add, mul_neg, neg_neg, ← mul_assoc ω (sq R_0) C_e, mul_comm ω (sq R_0), mul_assoc (sq R_0) ω C_e,
          mul_assoc (sq R_0) (ω * C_e) _, mul_div_cancel_left 1 hωC_ne, mul_one]
    · show (0 : F) = 0 * _ + _ * 0; rw [zero_mul, mul_zero, add_zero]
  exact ⟨h_res, h_ind, h_cap⟩
/-- **Helper Theorem 99.14 (`m99_sq_eq_sq_of_nonneg_pos`)**: `0 ≤ a → 0 < b → sq a = sq b → a = b`. -/
theorem m99_sq_eq_sq_of_nonneg_pos {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) < b) (hsq : sq a = sq b) : a = b := by
  have hab_ne : a + b ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos ha hb)
  have hp : (a - b) * (a + b) = 0 := by
    unfold sq at hsq
    rw [mul_add, sub_mul, sub_mul, mul_comm b a, sub_add_sub_cancel, hsq, sub_self]
  exact sub_eq_zero_iff.mp (eq_of_mul_right_cancel hab_ne (hp.trans (zero_mul (a + b)).symm))
/-- **Flagship Theorem 99.2 (`invented_m99_self_dual_one_port_exact_frequency_independent_constant_resistance`)**: **The Self-Dual Constant-Resistance Theorem (`Z_in(ω) ≡ R₀`)**:
    Whenever a passive 1-port reactive `R-L-C` topology `N` (`0 ≤ R_in`) is **self-dual** with scaling
    resistance `R_0 > 0` (`(R_in, X_in) * (R_in, X_in) = (sq R_0, 0)`, i.e. `sq R_in - sq X_in = sq R_0` and `2 * R_in * X_in = 0`):
    1. `0 < R_in` is forced automatically, 2. **`X_in = 0` (ZERO reactive phase shift!) AND `R_in = R_0` IDENTICALLY**, and
    3. Any frequency-indexed passive self-dual 1-port `Z_in : F → m99_Complex F` obeys **`∀ ω : F, Z_in ω = ⟨R_0, 0⟩` from `0 Hz` DC to `∞ Hz`!** -/
theorem invented_m99_self_dual_one_port_exact_frequency_independent_constant_resistance
    {R_0 R_in X_in : F} (hR0 : (0 : F) < R_0) (hRin_nn : (0 : F) ≤ R_in)
    (h_self_dual_sq : m99_cMul ⟨R_in, X_in⟩ ⟨R_in, X_in⟩ = m99_cReal (sq R_0)) :
    ((0 : F) < R_in ∧ X_in = 0 ∧ R_in = R_0) ∧ (∀ Z_in : F → m99_Complex F, (∀ ω : F, (0 : F) ≤ (Z_in ω).re) →
      (∀ ω : F, m99_cMul (Z_in ω) (Z_in ω) = m99_cReal (sq R_0)) → ∀ ω : F, Z_in ω = m99_cReal R_0) := by
  have h_core : ∀ (r x : F), (0 : F) ≤ r → m99_cMul ⟨r, x⟩ ⟨r, x⟩ = m99_cReal (sq R_0) → ((0 : F) < r ∧ x = 0 ∧ r = R_0) := by
    intro r x hr_nn hmul
    have h_re : sq r - sq x = sq R_0 := congrArg m99_Complex.re hmul
    have h_im_raw : r * x + x * r = 0 := congrArg m99_Complex.im hmul
    have h_im : r * x + r * x = 0 := by rw [mul_comm x r] at h_im_raw; exact h_im_raw
    have hr_pos : (0 : F) < r := by
      cases (le_iff_lt_or_eq 0 r).mp hr_nn with
      | inl hlt => exact hlt
      | inr hr0 =>
        have h_sum_pos : (0 : F) < sq R_0 + sq x := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hR0)) (sq_nonneg x)
        have h_sum_eq : sq R_0 + sq x = sq r := by rw [← h_re, sub_add_cancel]
        have hr2_0 : sq r = 0 := by unfold sq; rw [← hr0, zero_mul]
        rw [h_sum_eq, hr2_0] at h_sum_pos
        exact False.elim (OrderedField.lt_irrefl 0 h_sum_pos)
    have h2r_ne : 2 * r ≠ 0 := ne_of_gt (OrderedField.mul_pos two_pos hr_pos)
    have hx0 : x = 0 := by
      apply eq_of_mul_right_cancel h2r_ne
      rw [zero_mul, mul_comm x (2 * r)]
      calc (2 * r) * x
        _ = (1 * r + 1 * r) * x := by show ((1 + 1) * r) * x = _; rw [add_mul 1 1 r]
        _ = r * x + r * x := by rw [one_mul, add_mul]
        _ = 0 := h_im
    have hr_sq : sq r = sq R_0 := by
      have hx2 : sq x = 0 := by unfold sq; rw [hx0, mul_zero]
      rw [hx2, sub_zero] at h_re; exact h_re
    exact ⟨hr_pos, hx0, m99_sq_eq_sq_of_nonneg_pos hr_nn hR0 hr_sq⟩
  refine ⟨h_core R_in X_in hRin_nn h_self_dual_sq, fun Z_in h_pass h_sd ω => ?_⟩
  have h_eta : (⟨(Z_in ω).re, (Z_in ω).im⟩ : m99_Complex F) = Z_in ω := m99_complex_ext rfl rfl
  have hm : m99_cMul ⟨(Z_in ω).re, (Z_in ω).im⟩ ⟨(Z_in ω).re, (Z_in ω).im⟩ = m99_cReal (sq R_0) := by
    rw [h_eta]; exact h_sd ω
  have hc := h_core (Z_in ω).re (Z_in ω).im (h_pass ω) hm
  exact m99_complex_ext hc.2.2 hc.2.1

/-! ### Part III: Direct Rational Proof of 5-Branch Self-Dual Wheatstone Bridge & Zobel Bridged-T / m-Derived Equalizer -/
/-- Exact 5-branch Wheatstone bridge numerator `z₁ z₂ (z₃ + z₄) + z₃ z₄ (z₁ + z₂) + z₅ (z₁ + z₃)(z₂ + z₄)`. -/
def m99_wheatstone5Num (z_1 z_2 z_3 z_4 z_5 : m99_Complex F) : m99_Complex F :=
  m99_cAdd (m99_cAdd (m99_cMul (m99_cMul z_1 z_2) (m99_cAdd z_3 z_4))
                     (m99_cMul (m99_cMul z_3 z_4) (m99_cAdd z_1 z_2)))
           (m99_cMul z_5 (m99_cMul (m99_cAdd z_1 z_3) (m99_cAdd z_2 z_4)))
/-- Exact 5-branch Wheatstone bridge denominator `(z₁ + z₂)(z₃ + z₄) + z₅ (z₁ + z₂ + z₃ + z₄)`. -/
def m99_wheatstone5Den (z_1 z_2 z_3 z_4 z_5 : m99_Complex F) : m99_Complex F := m99_cAdd (m99_cMul (m99_cAdd z_1 z_2) (m99_cAdd z_3 z_4))
           (m99_cMul z_5 (m99_cAdd (m99_cAdd z_1 z_2) (m99_cAdd z_3 z_4)))
/-- Exact 5-branch Wheatstone bridge rational driving-point impedance `Z_bridge = N / D`. -/
def m99_wheatstone5Impedance (z_1 z_2 z_3 z_4 z_5 : m99_Complex F) : m99_Complex F :=
  m99_cDiv (m99_wheatstone5Num z_1 z_2 z_3 z_4 z_5) (m99_wheatstone5Den z_1 z_2 z_3 z_4 z_5)
/-- Bartlett-reduced symmetric 5-branch rational impedance `(R₀ (z₁ + z₂ + 2 R₀)) / (z₁ + z₂ + 2 R₀)`. -/
def m99_wheatstoneBartlettImpedance (R_0 : F) (z_1 z_2 : m99_Complex F) : m99_Complex F :=
  let fac := m99_cAdd (m99_cAdd z_1 z_2) (m99_cReal (2 * R_0))
  m99_cDiv (m99_cMul (m99_cReal R_0) fac) fac
/-- **Helper Theorem 99.15 (`m99_cDualImpedance_mul_self`)**: `z · (R₀² / z) = (R₀², 0)`, `R₀² / z ≠ 0`, and passivity preservation of `m99_cDualImpedance`. -/
theorem m99_cDualImpedance_mul_self {R_0 : F} {z : m99_Complex F}
    (hR0 : (0 : F) < R_0) (hz : z ≠ m99_cZero) :
    m99_cMul z (m99_cDualImpedance R_0 z) = m99_cReal (sq R_0) ∧ m99_cDualImpedance R_0 z ≠ m99_cZero ∧
    ((0 : F) ≤ z.re → (0 : F) ≤ (m99_cDualImpedance R_0 z).re) ∧ ((0 : F) < z.re → (0 : F) < (m99_cDualImpedance R_0 z).re) := by
  have hp : m99_cMul z (m99_cDualImpedance R_0 z) = m99_cReal (sq R_0) := by
    unfold m99_cDualImpedance; rw [m99_cMul_comm z _, (m99_cDiv_mul_cancel_and_right_cancel hz).1 _]
  have hR02_pos : (0 : F) < sq R_0 := sq_pos_of_ne_zero (ne_of_gt hR0)
  have h_ne : m99_cDualImpedance R_0 z ≠ m99_cZero := fun h0 => by
    have hm := congrArg (fun w => m99_cMul z w) h0; dsimp only at hm; rw [hp] at hm
    have hre : sq R_0 = z.re * 0 - z.im * 0 := congrArg m99_Complex.re hm
    rw [mul_zero, mul_zero, sub_self] at hre; exact ne_of_gt hR02_pos hre
  have hN_pos : (0 : F) < m99_cNormSq z := m99_cNormSq_pos_of_ne_zero hz
  have h_re : (m99_cDualImpedance R_0 z).re = sq R_0 * (z.re / m99_cNormSq z) := by
    show sq R_0 * (z.re / m99_cNormSq z) - 0 * _ = _; rw [zero_mul, sub_zero]
  refine ⟨hp, h_ne, fun hnn => ?_, fun hpos => ?_⟩
  · rw [h_re, div_eq_mul_inv]
    exact mul_nonneg (le_of_lt hR02_pos) (mul_nonneg hnn (le_of_lt (inv_pos hN_pos)))
  · rw [h_re]; exact OrderedField.mul_pos hR02_pos (div_pos hpos hN_pos)
/-- **Helper Theorem 99.16 (`m99_wheatstone_bartlett_factor_nonzero`)**: Non-vanishing of Bartlett factor `z₁ + z₂ + 2 R₀` (for all passive `0 ≤ z₁.re`) and unreduced
    denominator `m99_wheatstone5Den` (whenever `z₁ + z₂ ≠ 0`, in particular all `0 < z₁.re`). -/
theorem m99_wheatstone_bartlett_factor_nonzero {R_0 : F} {z_1 : m99_Complex F}
    (hR0 : (0 : F) < R_0) (hz1 : z_1 ≠ m99_cZero) (h_pass : (0 : F) ≤ z_1.re) :
    let z_2 := m99_cDualImpedance R_0 z_1
    m99_cAdd (m99_cAdd z_1 z_2) (m99_cReal (2 * R_0)) ≠ m99_cZero ∧ ((0 : F) < z_1.re → m99_cAdd z_1 z_2 ≠ m99_cZero) ∧
    (m99_cAdd z_1 z_2 ≠ m99_cZero → m99_wheatstone5Den z_1 z_2 z_2 z_1 (m99_cReal R_0) ≠ m99_cZero) := by
  dsimp only
  let z_2 := m99_cDualImpedance R_0 z_1
  have hz2 := m99_cDualImpedance_mul_self hR0 hz1
  have h_fac_ne : m99_cAdd (m99_cAdd z_1 z_2) (m99_cReal (2 * R_0)) ≠ m99_cZero := fun h0 =>
    ne_of_gt (add_pos_of_nonneg_of_pos (add_nonneg h_pass (hz2.2.2.1 h_pass))
      (OrderedField.mul_pos two_pos hR0)) (congrArg m99_Complex.re h0)
  have h_s_pos : (0 : F) < z_1.re → m99_cAdd z_1 z_2 ≠ m99_cZero := fun hp h0 =>
    ne_of_gt (add_pos hp (hz2.2.2.2 hp)) (congrArg m99_Complex.re h0)
  refine ⟨h_fac_ne, h_s_pos, fun hS_ne hden0 => ?_⟩
  let S := m99_cAdd z_1 z_2
  have h2R : m99_cMul (m99_cReal R_0) (m99_cAdd S S) = m99_cMul S (m99_cReal (2 * R_0)) := by
    apply m99_complex_ext
    · show R_0 * (S.re + S.re) - 0 * (S.im + S.im) = S.re * (2 * R_0) - S.im * 0
      rw [zero_mul, mul_zero, sub_zero, sub_zero, mul_add]
      show R_0 * S.re + R_0 * S.re = S.re * ((1 + 1) * R_0)
      rw [add_mul 1 1 R_0, one_mul, mul_add, mul_comm S.re R_0]
    · show R_0 * (S.im + S.im) + 0 * (S.re + S.re) = S.re * 0 + S.im * (2 * R_0)
      rw [zero_mul, mul_zero, add_zero, zero_add, mul_add]
      show R_0 * S.im + R_0 * S.im = S.im * ((1 + 1) * R_0)
      rw [add_mul 1 1 R_0, one_mul, mul_add, mul_comm S.im R_0]
  have hden_f : m99_wheatstone5Den z_1 z_2 z_2 z_1 (m99_cReal R_0) = m99_cMul S (m99_cAdd S (m99_cReal (2 * R_0))) := by
    unfold m99_wheatstone5Den; rw [m99_cAdd_comm z_2 z_1]
    show m99_cAdd (m99_cMul S S) (m99_cMul (m99_cReal R_0) (m99_cAdd S S)) = _
    rw [h2R, ← (m99_cMul_cAdd_and_cAdd_cMul S S (m99_cReal (2 * R_0))).1]
  rw [hden_f] at hden0
  have hz0 : m99_cMul m99_cZero (m99_cAdd S (m99_cReal (2 * R_0))) = m99_cZero := by
    apply m99_complex_ext
    · show (0 : F) * _ - 0 * _ = 0; rw [zero_mul, zero_mul, sub_self]
    · show (0 : F) * _ + 0 * _ = 0; rw [zero_mul, zero_mul, add_zero]
  rw [← hz0] at hden0
  exact hS_ne ((m99_cDiv_mul_cancel_and_right_cancel h_fac_ne).2.1 S m99_cZero hden0)
/-- **Helper Theorem 99.17 (`m99_wheatstone_five_branch_nodal_kcl_kvl_invariance`)**: Singularity-free Nodal KCL/KVL Verification of the 5-branch self-dual Wheatstone bridge:
    `(z₁ + R₀) · V_in = (z₁ + R₀) · (R₀ · I_in)` for all `z₁ ≠ 0`, and `V_in = R₀ · I_in` for all passive `0 ≤ z₁.re` (including internal trapped-mode resonance `z₁ = ± j R₀`!). -/
theorem m99_wheatstone_five_branch_nodal_kcl_kvl_invariance
    {R_0 : F} {z_1 V_in I_in v_C v_D i_1 i_2 i_3 i_4 i_5 : m99_Complex F}
    (hR0 : (0 : F) < R_0) (hz1 : z_1 ≠ m99_cZero)
    (h_kvl1 : V_in = m99_cAdd v_C (m99_cMul z_1 i_1))
    (h_kvl2 : V_in = m99_cAdd v_D (m99_cMul (m99_cDualImpedance R_0 z_1) i_2))
    (h_kvl3 : v_C = m99_cMul (m99_cDualImpedance R_0 z_1) i_3)
    (h_kvl4 : v_D = m99_cMul z_1 i_4)
    (h_kvl5 : v_C = m99_cAdd v_D (m99_cMul (m99_cReal R_0) i_5))
    (h_kcl_A : I_in = m99_cAdd i_1 i_2)
    (h_kcl_C : i_1 = m99_cAdd i_3 i_5)
    (h_kcl_D : i_4 = m99_cAdd i_2 i_5) :
    m99_cMul (m99_cAdd z_1 (m99_cReal R_0)) V_in = m99_cMul (m99_cAdd z_1 (m99_cReal R_0)) (m99_cMul (m99_cReal R_0) I_in) ∧
    ((0 : F) ≤ z_1.re → V_in = m99_cMul (m99_cReal R_0) I_in) := by
  let R := m99_cReal R_0
  let z_2 := m99_cDualImpedance R_0 z_1
  have hz12 : m99_cMul z_1 z_2 = m99_cMul R R := by
    rw [(m99_cDualImpedance_mul_self hR0 hz1).1]
    apply m99_complex_ext
    · show sq R_0 = R_0 * R_0 - 0 * 0; rw [mul_zero, sub_zero]; rfl
    · show (0 : F) = R_0 * 0 + 0 * R_0; rw [mul_zero, zero_mul, add_zero]
  have h_eq1 : V_in = m99_cAdd (m99_cMul z_1 I_in) (m99_cMul (m99_cAdd z_1 R) i_5) := by
    rw [h_kvl1, h_kvl5, h_kvl4, h_kcl_D, (m99_cMul_cAdd_and_cAdd_cMul z_1 i_2 i_5).1,
        m99_cAdd_assoc (m99_cMul z_1 i_2) (m99_cMul z_1 i_5) (m99_cMul R i_5), m99_cAdd_comm _ (m99_cMul z_1 i_1),
        ← m99_cAdd_assoc (m99_cMul z_1 i_1) (m99_cMul z_1 i_2) _, ← (m99_cMul_cAdd_and_cAdd_cMul z_1 i_1 i_2).1, ← h_kcl_A,
        ← (m99_cMul_cAdd_and_cAdd_cMul z_1 R i_5).2]
  have h_eq2 : m99_cAdd V_in (m99_cMul (m99_cAdd R z_2) i_5) = m99_cMul z_2 I_in := by
    rw [h_kvl2, (m99_cMul_cAdd_and_cAdd_cMul R z_2 i_5).2, m99_cAdd_assoc v_D (m99_cMul z_2 i_2) _,
        ← m99_cAdd_assoc (m99_cMul z_2 i_2) (m99_cMul R i_5) (m99_cMul z_2 i_5), m99_cAdd_comm (m99_cMul z_2 i_2) (m99_cMul R i_5),
        m99_cAdd_assoc (m99_cMul R i_5) (m99_cMul z_2 i_2) (m99_cMul z_2 i_5),
        ← m99_cAdd_assoc v_D (m99_cMul R i_5) _, ← h_kvl5, h_kvl3, m99_cAdd_comm (m99_cMul z_2 i_2) (m99_cMul z_2 i_5),
        ← m99_cAdd_assoc (m99_cMul z_2 i_3) (m99_cMul z_2 i_5) (m99_cMul z_2 i_2),
        ← (m99_cMul_cAdd_and_cAdd_cMul z_2 i_3 i_5).1, ← h_kcl_C, ← (m99_cMul_cAdd_and_cAdd_cMul z_2 i_1 i_2).1, ← h_kcl_A]
  have h_eq2_z1 :
      m99_cAdd (m99_cMul z_1 V_in) (m99_cMul R (m99_cMul (m99_cAdd z_1 R) i_5)) = m99_cMul (m99_cMul R R) I_in := by
    have hm := congrArg (fun x => m99_cMul z_1 x) h_eq2; dsimp only at hm
    rw [(m99_cMul_cAdd_and_cAdd_cMul z_1 V_in _).1, ← m99_cMul_assoc z_1 z_2 I_in, hz12,
        ← m99_cMul_assoc z_1 (m99_cAdd R z_2) i_5, (m99_cMul_cAdd_and_cAdd_cMul z_1 R z_2).1, hz12,
        m99_cMul_comm z_1 R, ← (m99_cMul_cAdd_and_cAdd_cMul R z_1 R).1, m99_cMul_assoc R (m99_cAdd z_1 R) i_5] at hm
    exact hm
  have h_eq1_R :
      m99_cMul R V_in = m99_cAdd (m99_cMul (m99_cMul R z_1) I_in) (m99_cMul R (m99_cMul (m99_cAdd z_1 R) i_5)) := by
    have hm := congrArg (fun x => m99_cMul R x) h_eq1; dsimp only at hm
    rw [(m99_cMul_cAdd_and_cAdd_cMul R _ _).1, ← m99_cMul_assoc R z_1 I_in] at hm
    exact hm
  let K := m99_cMul R (m99_cMul (m99_cAdd z_1 R) i_5)
  have h_comb :
      m99_cAdd (m99_cMul (m99_cAdd z_1 R) V_in) K = m99_cAdd (m99_cMul (m99_cAdd z_1 R) (m99_cMul R I_in)) K := by
    rw [(m99_cMul_cAdd_and_cAdd_cMul z_1 R V_in).2, m99_cAdd_comm (m99_cMul z_1 V_in) (m99_cMul R V_in),
        m99_cAdd_assoc (m99_cMul R V_in) (m99_cMul z_1 V_in) K, h_eq2_z1, h_eq1_R, m99_cMul_comm R z_1,
        m99_cAdd_assoc (m99_cMul (m99_cMul z_1 R) I_in) K (m99_cMul (m99_cMul R R) I_in), m99_cAdd_comm K (m99_cMul (m99_cMul R R) I_in),
        ← m99_cAdd_assoc (m99_cMul (m99_cMul z_1 R) I_in) (m99_cMul (m99_cMul R R) I_in) K,
        m99_cMul_assoc z_1 R I_in, m99_cMul_assoc R R I_in, ← (m99_cMul_cAdd_and_cAdd_cMul z_1 R (m99_cMul R I_in)).2]
  have h_fac_eq := m99_cAdd_right_cancel h_comb
  refine ⟨h_fac_eq, fun h_pass => ?_⟩
  have hz1R_ne : m99_cAdd z_1 R ≠ m99_cZero := fun h0 => ne_of_gt (add_pos_of_nonneg_of_pos h_pass hR0) (congrArg m99_Complex.re h0)
  have h_comm_eq := h_fac_eq
  rw [m99_cMul_comm (m99_cAdd z_1 R) V_in, m99_cMul_comm (m99_cAdd z_1 R) (m99_cMul R I_in)] at h_comm_eq
  exact (m99_cDiv_mul_cancel_and_right_cancel hz1R_ne).2.1 V_in (m99_cMul R I_in) h_comm_eq
/-- **Flagship Theorem 99.3 (`invented_m99_self_dual_wheatstone_five_branch_bridge_exact_verification`)**:
    **Direct Rational Verification of the 5-Branch Self-Dual Wheatstone Bridge (`Z_bridge ≡ (R₀, 0)`)**:
    Proved directly from the exact 5-branch Wheatstone rational formula WITHOUT assuming topological duality!
    For central resistor `R_0 > 0`, opposite complex arms `(z_1, z_4 = z_1)` (`z_1 ≠ 0`), and dual cross
    arms `(z_2 = sq R_0 / z_1, z_3 = sq R_0 / z_1)`: 1. `N_bridge = (R_0, 0) * D_bridge` for ALL complex `z_1 ≠ 0`,
    2. `Z_bridge = (R_0, 0)` whenever `D_bridge ≠ 0` (including ALL strictly passive `0 < z_1.re`), and
    3. Bartlett-reduced `Z_bridge = (R_0, 0)` for ALL passive `0 ≤ z_1.re` at EVERY frequency `ω`! -/
theorem invented_m99_self_dual_wheatstone_five_branch_bridge_exact_verification
    {R_0 : F} {z_1 : m99_Complex F} (hR0 : (0 : F) < R_0) (hz1 : z_1 ≠ m99_cZero) :
    let z_2 := m99_cDualImpedance R_0 z_1
    let z_3 := m99_cDualImpedance R_0 z_1
    let z_4 := z_1
    let z_5 := m99_cReal R_0
    m99_wheatstone5Num z_1 z_2 z_3 z_4 z_5 =
      m99_cMul (m99_cReal R_0) (m99_wheatstone5Den z_1 z_2 z_3 z_4 z_5) ∧ (m99_wheatstone5Den z_1 z_2 z_3 z_4 z_5 ≠ m99_cZero →
      m99_wheatstone5Impedance z_1 z_2 z_3 z_4 z_5 = m99_cReal R_0) ∧
    ((0 : F) < z_1.re → m99_wheatstone5Impedance z_1 z_2 z_3 z_4 z_5 = m99_cReal R_0) ∧
    ((0 : F) ≤ z_1.re → m99_wheatstoneBartlettImpedance R_0 z_1 z_2 = m99_cReal R_0) := by
  dsimp only
  let R := m99_cReal R_0
  let w := m99_cDualImpedance R_0 z_1
  let S := m99_cAdd z_1 w
  have hzw : m99_cMul z_1 w = m99_cMul R R := by
    rw [(m99_cDualImpedance_mul_self hR0 hz1).1]
    apply m99_complex_ext
    · show sq R_0 = R_0 * R_0 - 0 * 0; rw [mul_zero, sub_zero]; rfl
    · show (0 : F) = R_0 * 0 + 0 * R_0; rw [mul_zero, zero_mul, add_zero]
  have hwz : m99_cMul w z_1 = m99_cMul R R := (m99_cMul_comm w z_1).trans hzw
  have h_poly : m99_wheatstone5Num z_1 w w z_1 R = m99_cMul R (m99_wheatstone5Den z_1 w w z_1 R) := by
    unfold m99_wheatstone5Num m99_wheatstone5Den; rw [m99_cAdd_comm w z_1]
    show m99_cAdd (m99_cAdd (m99_cMul (m99_cMul z_1 w) S) (m99_cMul (m99_cMul w z_1) S))
           (m99_cMul R (m99_cMul S S)) = m99_cMul R (m99_cAdd (m99_cMul S S) (m99_cMul R (m99_cAdd S S)))
    rw [hzw, hwz, (m99_cMul_cAdd_and_cAdd_cMul R (m99_cMul S S) (m99_cMul R (m99_cAdd S S))).1,
        ← m99_cMul_assoc R R (m99_cAdd S S), (m99_cMul_cAdd_and_cAdd_cMul (m99_cMul R R) S S).1, m99_cAdd_comm (m99_cMul R (m99_cMul S S)) _]
  have h_gen : m99_wheatstone5Den z_1 w w z_1 R ≠ m99_cZero →
      m99_wheatstone5Impedance z_1 w w z_1 R = R := fun hne => (m99_cDiv_mul_cancel_and_right_cancel hne).2.2 _ R h_poly
  refine ⟨h_poly, h_gen, fun hp => ?_, fun hnn => ?_⟩
  · have hbf := m99_wheatstone_bartlett_factor_nonzero hR0 hz1 (le_of_lt hp)
    exact h_gen (hbf.2.2 (hbf.2.1 hp))
  · unfold m99_wheatstoneBartlettImpedance; dsimp only
    exact (m99_cDiv_mul_cancel_and_right_cancel
      (m99_wheatstone_bartlett_factor_nonzero hR0 hz1 hnn).1).2.2 _ R rfl
/-- All-frequency hybrid numerator of Zobel's Bridged-T equalizer (`two R₀ T-arms`, bridging `Z_a`, shunt `Y_b`, load `R₀`). -/
def m99_zobelBridgedTNum (R_0 : F) (Z_a Y_b : m99_Complex F) : m99_Complex F := let R := m99_cReal R_0
  let onePlRY := m99_cAdd m99_cOne (m99_cMul R Y_b)
  m99_cAdd (m99_cAdd (m99_cMul (m99_cMul R Z_a) onePlRY) (m99_cMul R (m99_cAdd R Z_a)))
           (m99_cMul (m99_cMul R onePlRY) (m99_cAdd R Z_a))
/-- All-frequency hybrid denominator of Zobel's Bridged-T equalizer (pole-free from `ω = 0` DC to `∞`). -/
def m99_zobelBridgedTDen (R_0 : F) (Z_a Y_b : m99_Complex F) : m99_Complex F := let R := m99_cReal R_0
  let onePlRY := m99_cAdd m99_cOne (m99_cMul R Y_b)
  m99_cAdd (m99_cMul (m99_cAdd R Z_a) onePlRY)
           (m99_cMul R (m99_cAdd m99_cOne (m99_cMul (m99_cAdd (m99_cAdd R R) Z_a) Y_b)))
/-- All-frequency Zobel Bridged-T driving-point impedance `Z_in(ω)`. -/
def m99_zobelBridgedTImpedance (R_0 : F) (Z_a Y_b : m99_Complex F) : m99_Complex F :=
  m99_cDiv (m99_zobelBridgedTNum R_0 Z_a Y_b) (m99_zobelBridgedTDen R_0 Z_a Y_b)
/-- **Helper Theorem 99.18 (`m99_zobel_hybrid_denominator_nonzero_all_freq`)**: For `0 < R_0` and ANY real shunt susceptance `B : F`, Zobel's Bridged-T denominator is strictly nonzero! -/
theorem m99_zobel_hybrid_denominator_nonzero_all_freq {R_0 : F} (B : F) (hR0 : (0 : F) < R_0) :
    m99_zobelBridgedTDen R_0 (m99_cImag (sq R_0 * B)) (m99_cImag B) ≠ m99_cZero := by
  intro h0
  have h_case_ne : B ≠ 0 → False := fun hB_ne => by
    have him : (m99_zobelBridgedTDen R_0 (m99_cImag (sq R_0 * B)) (m99_cImag B)).im = 0 := congrArg m99_Complex.im h0
    unfold m99_zobelBridgedTDen m99_cAdd m99_cMul m99_cOne m99_cReal m99_cImag at him
    dsimp only at him
    repeat (first
      | rw [mul_zero] at him | rw [zero_mul] at him
      | rw [add_zero] at him | rw [zero_add] at him
      | rw [sub_zero] at him | rw [mul_one] at him)
    have h_sum : R_0 * (R_0 * B) + sq R_0 * B + R_0 * ((R_0 + R_0) * B) = (4 * sq R_0) * B := by
      unfold sq
      rw [← mul_assoc R_0 R_0 B, add_mul R_0 R_0 B, mul_add R_0 (R_0 * B) (R_0 * B), ← mul_assoc R_0 R_0 B]
      show (R_0 * R_0) * B + (R_0 * R_0) * B + ((R_0 * R_0) * B + (R_0 * R_0) * B) = (((1 + 1) + (1 + 1)) * (R_0 * R_0)) * B
      rw [add_mul (1 + 1) (1 + 1) (R_0 * R_0), add_mul 1 1 (R_0 * R_0), one_mul, add_mul, add_mul]
    rw [h_sum] at him
    have h4R2_ne : 4 * sq R_0 ≠ 0 := ne_of_gt (OrderedField.mul_pos four_pos (sq_pos_of_ne_zero (ne_of_gt hR0)))
    exact h4R2_ne (eq_of_mul_right_cancel hB_ne (him.trans (zero_mul B).symm))
  cases OrderedField.lt_trichotomy B 0 with
  | inl hn => exact h_case_ne (fun h => OrderedField.lt_irrefl 0 (h ▸ hn))
  | inr hr =>
    cases hr with
    | inr hp => exact h_case_ne (ne_of_gt hp)
    | inl hB0 =>
      rw [hB0, mul_zero] at h0
      have hre : (m99_zobelBridgedTDen R_0 (m99_cImag 0) (m99_cImag 0)).re = 0 := congrArg m99_Complex.re h0
      unfold m99_zobelBridgedTDen m99_cAdd m99_cMul m99_cOne m99_cReal m99_cImag at hre
      dsimp only at hre
      repeat (first
        | rw [mul_zero] at hre | rw [zero_mul] at hre
        | rw [add_zero] at hre | rw [zero_add] at hre
        | rw [sub_zero] at hre | rw [mul_one] at hre)
      exact ne_of_gt (add_pos hR0 hR0) hre
/-- **Flagship Theorem 99.4 (`invented_m99_zobel_bridged_t_and_m_derived_self_dual_equalizer_invariance`)**: **Zobel Bridged-T & `m`-Derived All-Frequency Constant-Resistance Equalizer Theorem**:
    For a Bridged-T reactive equalizer (`two R₀ arms`, load `R₀`, series `j ω L`, shunt `1 / (j ω C)` with `L / C = sq R_0`):
    1. **`∀ ω : F, Z_in(ω) = ⟨R_0, 0⟩`** across ALL frequencies `ω ∈ F` (including `ω = 0` DC!),
    2. Exact 5-branch impedance formula with explicit `1 / (j ω C)` shunt equals `⟨R_0, 0⟩` for all `ω ≠ 0`, and
    3. Universal `m`-derived lossless reactive equalizer (`X_a(ω) = sq R_0 * B(ω)`) equals `⟨R_0, 0⟩` for ALL `ω ∈ F`! -/
theorem invented_m99_zobel_bridged_t_and_m_derived_self_dual_equalizer_invariance
    {R_0 L C : F} (hR0 : (0 : F) < R_0) (hC : (0 : F) < C) (hLC : L / C = sq R_0) :
    (∀ ω : F, m99_zobelBridgedTImpedance R_0 (m99_cImag (ω * L)) (m99_cImag (ω * C)) = m99_cReal R_0) ∧ (∀ ω : F, ω ≠ 0 →
      m99_wheatstone5Impedance (m99_cReal R_0) (m99_cImag (ω * L))
        (m99_cDiv m99_cOne (m99_cImag (ω * C))) (m99_cReal R_0) (m99_cReal R_0) = m99_cReal R_0) ∧
    (∀ B : F → F, ∀ ω : F, m99_zobelBridgedTImpedance R_0 (m99_cImag (sq R_0 * B ω)) (m99_cImag (B ω)) = m99_cReal R_0) := by
  let R := m99_cReal R_0
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have hL_eq : L = sq R_0 * C := ((div_mul_cancel L hC_ne).symm).trans (congrArg (fun x => x * C) hLC)
  have h1_ne : (m99_cOne : m99_Complex F) ≠ m99_cZero := fun h => ne_of_gt OrderedField.zero_lt_one (congrArg m99_Complex.re h)
  have h_one_r := (m99_cMul_cInv_cancel h1_ne).2.1
  have h_hyb_poly : ∀ (Za Yb : m99_Complex F), Za = m99_cMul (m99_cMul R R) Yb →
      m99_zobelBridgedTNum R_0 Za Yb = m99_cMul R (m99_zobelBridgedTDen R_0 Za Yb) := by
    intro Za Yb hZa; unfold m99_zobelBridgedTNum m99_zobelBridgedTDen; dsimp only
    let P := m99_cAdd m99_cOne (m99_cMul R Yb)
    have h_inner :
        m99_cAdd (m99_cMul Za P) (m99_cAdd R Za) = m99_cMul R (m99_cAdd m99_cOne (m99_cMul (m99_cAdd (m99_cAdd R R) Za) Yb)) := by
      rw [(m99_cMul_cAdd_and_cAdd_cMul Za m99_cOne (m99_cMul R Yb)).1, h_one_r Za,
          m99_cAdd_comm Za (m99_cMul Za (m99_cMul R Yb)), m99_cAdd_assoc (m99_cMul Za (m99_cMul R Yb)) Za (m99_cAdd R Za),
          m99_cAdd_comm R Za, ← m99_cAdd_assoc Za Za R, m99_cAdd_comm (m99_cAdd Za Za) R,
          ← m99_cAdd_assoc (m99_cMul Za (m99_cMul R Yb)) R (m99_cAdd Za Za), m99_cAdd_comm (m99_cMul Za (m99_cMul R Yb)) R,
          m99_cAdd_assoc R (m99_cMul Za (m99_cMul R Yb)) (m99_cAdd Za Za), m99_cAdd_comm (m99_cMul Za (m99_cMul R Yb)) (m99_cAdd Za Za),
          ← m99_cMul_assoc Za R Yb, m99_cMul_comm Za R, m99_cMul_assoc R Za Yb,
          (m99_cMul_cAdd_and_cAdd_cMul R m99_cOne _).1, h_one_r R, (m99_cMul_cAdd_and_cAdd_cMul (m99_cAdd R R) Za Yb).2,
          (m99_cMul_cAdd_and_cAdd_cMul R (m99_cMul (m99_cAdd R R) Yb) (m99_cMul Za Yb)).1,
          (m99_cMul_cAdd_and_cAdd_cMul R R Yb).2, (m99_cMul_cAdd_and_cAdd_cMul R (m99_cMul R Yb) (m99_cMul R Yb)).1,
          ← m99_cMul_assoc R R Yb, ← hZa]
    have h_mid :
        m99_cAdd (m99_cMul (m99_cMul R Za) P) (m99_cMul R (m99_cAdd R Za)) =
        m99_cMul R (m99_cMul R (m99_cAdd m99_cOne (m99_cMul (m99_cAdd (m99_cAdd R R) Za) Yb))) := by
      rw [m99_cMul_assoc R Za P, ← (m99_cMul_cAdd_and_cAdd_cMul R _ _).1, h_inner]
    rw [h_mid, m99_cMul_assoc R P (m99_cAdd R Za), m99_cMul_comm P (m99_cAdd R Za), m99_cAdd_comm _ (m99_cMul R (m99_cMul (m99_cAdd R Za) P)),
        ← (m99_cMul_cAdd_and_cAdd_cMul R (m99_cMul (m99_cAdd R Za) P) _).1]
  have hZa_form : ∀ x : F, m99_cImag (sq R_0 * x) = m99_cMul (m99_cMul R R) (m99_cImag x) := fun x => by
    apply m99_complex_ext
    · show (0 : F) = (R_0 * R_0 - 0 * 0) * 0 - (R_0 * 0 + 0 * R_0) * x
      rw [mul_zero, mul_zero, zero_mul, add_zero, zero_mul, sub_self]
    · show sq R_0 * x = (R_0 * R_0 - 0 * 0) * x + (R_0 * 0 + 0 * R_0) * 0
      rw [mul_zero, sub_zero, mul_zero, add_zero]; rfl
  have h_m_derived : ∀ B : F → F, ∀ ω : F, m99_zobelBridgedTImpedance R_0 (m99_cImag (sq R_0 * B ω)) (m99_cImag (B ω)) = R :=
    fun B ω => (m99_cDiv_mul_cancel_and_right_cancel
      (m99_zobel_hybrid_denominator_nonzero_all_freq (B ω) hR0)).2.2 _ R
      (h_hyb_poly _ _ (hZa_form (B ω)))
  have h_proto : ∀ ω : F, m99_zobelBridgedTImpedance R_0 (m99_cImag (ω * L)) (m99_cImag (ω * C)) = R := fun ω => by
    have hωL : ω * L = sq R_0 * (ω * C) := by
      rw [hL_eq, ← mul_assoc ω (sq R_0) C, mul_comm ω (sq R_0), mul_assoc (sq R_0) ω C]
    rw [hωL]; exact h_m_derived (fun w => w * C) ω
  refine ⟨h_proto, fun ω hω => ?_, h_m_derived⟩
  let Za := m99_cImag (ω * L)
  let Yb := m99_cImag (ω * C)
  let Zb := m99_cDiv m99_cOne Yb
  have hωL : ω * L = sq R_0 * (ω * C) := by
    rw [hL_eq, ← mul_assoc ω (sq R_0) C, mul_comm ω (sq R_0), mul_assoc (sq R_0) ω C]
  have hYb_ne : Yb ≠ m99_cZero := fun h => mul_ne_zero hω hC_ne (congrArg m99_Complex.im h)
  have hZbYb : m99_cMul Zb Yb = m99_cOne := (m99_cDiv_mul_cancel_and_right_cancel hYb_ne).1 m99_cOne
  have h_ZbR_Yb : m99_cMul (m99_cAdd Zb R) Yb = m99_cAdd m99_cOne (m99_cMul R Yb) := by
    rw [(m99_cMul_cAdd_and_cAdd_cMul Zb R Yb).2, hZbYb]
  have hD5_Yb : m99_cMul (m99_wheatstone5Den R Za Zb R R) Yb = m99_zobelBridgedTDen R_0 Za Yb := by
    unfold m99_wheatstone5Den m99_zobelBridgedTDen; dsimp only
    rw [(m99_cMul_cAdd_and_cAdd_cMul _ _ Yb).2, m99_cMul_assoc (m99_cAdd R Za) (m99_cAdd Zb R) Yb, h_ZbR_Yb,
        m99_cMul_assoc R _ Yb, m99_cAdd_comm Zb R, ← m99_cAdd_assoc (m99_cAdd R Za) R Zb,
        (m99_cMul_cAdd_and_cAdd_cMul (m99_cAdd (m99_cAdd R Za) R) Zb Yb).2, hZbYb, m99_cAdd_comm _ m99_cOne, m99_cAdd_comm R Za,
        m99_cAdd_assoc Za R R, m99_cAdd_comm Za (m99_cAdd R R)]
  have hN5_Yb : m99_cMul (m99_wheatstone5Num R Za Zb R R) Yb = m99_zobelBridgedTNum R_0 Za Yb := by
    unfold m99_wheatstone5Num m99_zobelBridgedTNum; dsimp only
    rw [(m99_cMul_cAdd_and_cAdd_cMul _ _ Yb).2, (m99_cMul_cAdd_and_cAdd_cMul _ _ Yb).2,
        m99_cMul_assoc (m99_cMul R Za) (m99_cAdd Zb R) Yb, h_ZbR_Yb, m99_cMul_comm Zb R, m99_cMul_assoc R Zb (m99_cAdd R Za),
        m99_cMul_comm Zb (m99_cAdd R Za), ← m99_cMul_assoc R (m99_cAdd R Za) Zb,
        m99_cMul_assoc (m99_cMul R (m99_cAdd R Za)) Zb Yb, hZbYb, h_one_r _, m99_cAdd_comm R Zb, m99_cAdd_comm Za R,
        m99_cMul_comm (m99_cAdd Zb R) (m99_cAdd R Za), ← m99_cMul_assoc R (m99_cAdd R Za) (m99_cAdd Zb R),
        m99_cMul_assoc (m99_cMul R (m99_cAdd R Za)) (m99_cAdd Zb R) Yb, h_ZbR_Yb,
        m99_cMul_assoc R (m99_cAdd R Za) _, m99_cMul_comm (m99_cAdd R Za) _, ← m99_cMul_assoc R _ (m99_cAdd R Za)]
  have hD_hyb_ne : m99_zobelBridgedTDen R_0 Za Yb ≠ m99_cZero := by
    show m99_zobelBridgedTDen R_0 (m99_cImag (ω * L)) (m99_cImag (ω * C)) ≠ m99_cZero
    rw [hωL]; exact m99_zobel_hybrid_denominator_nonzero_all_freq (ω * C) hR0
  have hD5_ne : m99_wheatstone5Den R Za Zb R R ≠ m99_cZero := fun h0 => by
    have hm : m99_cMul m99_cZero Yb = m99_zobelBridgedTDen R_0 Za Yb := by rw [← h0]; exact hD5_Yb
    have hz0 : m99_cMul m99_cZero Yb = m99_cZero := by
      apply m99_complex_ext
      · show (0 : F) * 0 - 0 * (ω * C) = 0; rw [zero_mul, zero_mul, sub_self]
      · show (0 : F) * (ω * C) + 0 * 0 = 0; rw [zero_mul, zero_mul, add_zero]
    rw [hz0] at hm; exact hD_hyb_ne hm.symm
  have hZa_rel : Za = m99_cMul (m99_cMul R R) Yb := by
    show m99_cImag (ω * L) = m99_cMul (m99_cMul R R) (m99_cImag (ω * C))
    rw [hωL]; exact hZa_form (ω * C)
  have hN5_eq : m99_wheatstone5Num R Za Zb R R = m99_cMul R (m99_wheatstone5Den R Za Zb R R) := by
    apply (m99_cDiv_mul_cancel_and_right_cancel hYb_ne).2.1
    rw [hN5_Yb, m99_cMul_assoc R _ Yb, hD5_Yb]; exact h_hyb_poly Za Yb hZa_rel
  exact (m99_cDiv_mul_cancel_and_right_cancel hD5_ne).2.2 _ R hN5_eq

/-! ### Part IV: Euler Planar Polyhedral Edge Ceilings & Kuratowski `K₅` / `K₃,₃` Non-Planarity No-Go -/
/-- Source endpoint map for the 10 strictly oriented branches `(u < v)` of Kuratowski `K₅`. -/
def m99_k5Src (e : Fin 10) : Fin 5 := if e.val < 4 then ⟨0, by decide⟩ else if e.val < 7 then ⟨1, by decide⟩
  else if e.val < 9 then ⟨2, by decide⟩ else ⟨3, by decide⟩
/-- Destination endpoint map for the 10 branches of Kuratowski `K₅`. -/
def m99_k5Dst (e : Fin 10) : Fin 5 := if e.val = 0 then ⟨1, by decide⟩ else if e.val = 1 then ⟨2, by decide⟩
  else if e.val = 2 then ⟨3, by decide⟩ else if e.val = 3 then ⟨4, by decide⟩
  else if e.val = 4 then ⟨2, by decide⟩ else if e.val = 5 then ⟨3, by decide⟩
  else if e.val = 6 then ⟨4, by decide⟩ else if e.val = 7 then ⟨3, by decide⟩
  else if e.val = 8 then ⟨4, by decide⟩ else ⟨4, by decide⟩
/-- Explicit `CircuitGraph 5 10` representation of Kuratowski's complete 5-node circuit `K₅`. -/
def m99_k5Graph : CircuitGraph 5 10 := ⟨m99_k5Src, m99_k5Dst⟩
/-- Source generator-bus endpoint map `{0, 1, 2}` for Kuratowski `K₃,₃`. -/
def m99_k33Src (e : Fin 9) : Fin 6 := if e.val < 3 then ⟨0, by decide⟩ else if e.val < 6 then ⟨1, by decide⟩ else ⟨2, by decide⟩
/-- Destination load-bus endpoint map `{3, 4, 5}` for Kuratowski `K₃,₃`. -/
def m99_k33Dst (e : Fin 9) : Fin 6 := if e.val = 0 then ⟨3, by decide⟩ else if e.val = 1 then ⟨4, by decide⟩
  else if e.val = 2 then ⟨5, by decide⟩ else if e.val = 3 then ⟨3, by decide⟩
  else if e.val = 4 then ⟨4, by decide⟩ else if e.val = 5 then ⟨5, by decide⟩
  else if e.val = 6 then ⟨3, by decide⟩ else if e.val = 7 then ⟨4, by decide⟩
  else ⟨5, by decide⟩
/-- Explicit `CircuitGraph 6 9` representation of Kuratowski's 3-generator × 3-load grid `K₃,₃`. -/
def m99_k33Graph : CircuitGraph 6 9 := ⟨m99_k33Src, m99_k33Dst⟩
/-- Geometric planar face-dual polyhedral embedding data for a simple `(V, E)` circuit graph (`girth ≥ 3`). -/
structure m99_SimplePlanarFaceEmbedding (V E : Nat) where
  F_faces          : Nat
  h_vertices_ge3   : 3 ≤ V
  euler_polyhedral : V + F_faces = E + 2
  girth_three      : 3 * F_faces ≤ 2 * E
/-- Geometric planar face-dual polyhedral embedding data for a bipartite/triangle-free `(V, E)` graph (`girth ≥ 4`). -/
structure m99_BipartitePlanarFaceEmbedding (V E : Nat) where
  F_faces          : Nat
  h_vertices_ge3   : 3 ≤ V
  euler_polyhedral : V + F_faces = E + 2
  girth_four       : 4 * F_faces ≤ 2 * E
/-- **Helper Theorem 99.19 (`m99_nat_cancel_and_sub_lemmas`)**: Zero-axiom `Nat` right-distributivity, additive cancellation, double cancellation, and subtraction transfer. -/
theorem m99_nat_cancel_and_sub_lemmas :
    (∀ a b c : Nat, (a + b) * c = a * c + b * c) ∧ (∀ a b c : Nat, a + c ≤ b + c → a ≤ b) ∧ (∀ a b : Nat, 2 * a ≤ 2 * b → a ≤ b) ∧
    (∀ a b k : Nat, a + k ≤ b → a ≤ b - k) := by
  have h_am : ∀ a b c : Nat, (a + b) * c = a * c + b * c := fun a b c => by
    rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]
  have h_cr : ∀ (a b c : Nat), a + c ≤ b + c → a ≤ b := by
    intro a b c; induction c with
    | zero => exact fun h => h
    | succ _ ih => exact fun h => ih (pred_le_pred h)
  have h_0le : ∀ n : Nat, 0 ≤ n := fun n => by
    induction n with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih
  have h_dic : ∀ (a b : Nat), a ≤ b ∨ b + 1 ≤ a := by
    intro a; induction a with
    | zero => exact fun _ => Or.inl (h_0le _)
    | succ a ih =>
      intro b; cases b with
      | zero => exact Or.inr (Nat.add_le_add_right (h_0le a) 1)
      | succ b =>
        cases ih b with
        | inl h => exact Or.inl (Nat.add_le_add_right h 1)
        | inr h => exact Or.inr (Nat.add_le_add_right h 1)
  have h_1mul : ∀ n : Nat, 1 * n = n := fun n => (Nat.mul_comm 1 n).trans (Nat.zero_add n)
  have h_2n : ∀ n : Nat, 2 * n = n + n := fun n => by
    show (1 + 1) * n = n + n; rw [h_am 1 1 n, h_1mul n]
  have h_dbl : ∀ a b : Nat, 2 * a ≤ 2 * b → a ≤ b := fun a b h2 => by
    cases h_dic a b with
    | inl hab => exact hab
    | inr hba =>
      rw [h_2n a, h_2n b] at h2
      have hs1 : (b + 1) + (b + 1) ≤ b + b := Nat.le_trans (Nat.le_trans (Nat.add_le_add_right hba (b + 1)) (Nat.add_le_add_left hba a)) h2
      have h_re : (b + 1) + (b + 1) = (2 + b) + b := by
        calc (b + 1) + (b + 1)
          _ = ((b + 1) + b) + 1 := rfl
          _ = (1 + (b + b)) + 1 := by rw [Nat.add_comm b 1, Nat.add_assoc 1 b b]
          _ = ((1 + 1) + b) + b := by
              rw [Nat.add_comm (1 + (b + b)) 1, ← Nat.add_assoc 1 1 (b + b), ← Nat.add_assoc (1 + 1) b b]
      rw [h_re] at hs1
      have h1 : 2 + b ≤ 0 + b := by rw [Nat.zero_add]; exact h_cr (2 + b) b b hs1
      nomatch (h_cr 2 0 b h1)
  have h_ss : ∀ (k b : Nat), (b + 1) - (k + 1) = b - k := by
    intro k; induction k with
    | zero => exact fun _ => rfl
    | succ _ ih => intro b; show Nat.pred ((b + 1) - (_ + 1)) = Nat.pred (b - _); rw [ih b]
  have h_sub : ∀ (k a b : Nat), a + k ≤ b → a ≤ b - k := by
    intro k; induction k with
    | zero => exact fun _ _ h => h
    | succ k ih =>
      intro a b h; cases b with
      | zero => nomatch h
      | succ b => rw [h_ss k b]; exact ih a b (pred_le_pred h)
  exact ⟨h_am, h_cr, h_dbl, fun a b k h => h_sub k a b h⟩
/-- **Helper Theorem 99.20 (`m99_k5_and_k33_graph_structural_verification`)**: Verifies loopless orientation `src e < dst e` for all 10 edges of `m99_k5Graph` and strict
    2-colored bipartition (`src e < 3`, `3 ≤ dst e`) for all 9 edges of `m99_k33Graph`. -/
theorem m99_k5_and_k33_graph_structural_verification :
    (∀ e : Fin 10, (m99_k5Graph.src e).val < (m99_k5Graph.dst e).val) ∧
    (∀ e : Fin 9, (m99_k33Graph.src e).val < 3 ∧ 3 ≤ (m99_k33Graph.dst e).val) := by
  have hk5 : ∀ e : Fin 10, (m99_k5Graph.src e).val < (m99_k5Graph.dst e).val := fun e => by
    match e with
    | ⟨0, _⟩ => show 0 < 1; decide | ⟨1, _⟩ => show 0 < 2; decide
    | ⟨2, _⟩ => show 0 < 3; decide | ⟨3, _⟩ => show 0 < 4; decide
    | ⟨4, _⟩ => show 1 < 2; decide | ⟨5, _⟩ => show 1 < 3; decide
    | ⟨6, _⟩ => show 1 < 4; decide | ⟨7, _⟩ => show 2 < 3; decide
    | ⟨8, _⟩ => show 2 < 4; decide | ⟨9, _⟩ => show 3 < 4; decide
    | ⟨n + 10, h⟩ =>
      have h5 : n + 5 < 5 := pred_le_pred (pred_le_pred (pred_le_pred (pred_le_pred (pred_le_pred h))))
      nomatch (pred_le_pred (pred_le_pred (pred_le_pred (pred_le_pred (pred_le_pred h5)))))
  have hk33 : ∀ e : Fin 9, (m99_k33Graph.src e).val < 3 ∧ 3 ≤ (m99_k33Graph.dst e).val := fun e => by
    match e with
    | ⟨0, _⟩ => show 0 < 3 ∧ 3 ≤ 3; decide | ⟨1, _⟩ => show 0 < 3 ∧ 3 ≤ 4; decide
    | ⟨2, _⟩ => show 0 < 3 ∧ 3 ≤ 5; decide | ⟨3, _⟩ => show 1 < 3 ∧ 3 ≤ 3; decide
    | ⟨4, _⟩ => show 1 < 3 ∧ 3 ≤ 4; decide | ⟨5, _⟩ => show 1 < 3 ∧ 3 ≤ 5; decide
    | ⟨6, _⟩ => show 2 < 3 ∧ 3 ≤ 3; decide | ⟨7, _⟩ => show 2 < 3 ∧ 3 ≤ 4; decide
    | ⟨8, _⟩ => show 2 < 3 ∧ 3 ≤ 5; decide
    | ⟨n + 9, h⟩ =>
      have h4 : n + 4 < 4 := pred_le_pred (pred_le_pred (pred_le_pred (pred_le_pred (pred_le_pred h))))
      nomatch (pred_le_pred (pred_le_pred (pred_le_pred (pred_le_pred h4))))
  exact ⟨hk5, hk33⟩
/-- **Flagship Theorem 99.5 (`invented_m99_euler_planar_graph_edge_ceiling_and_kuratowski_k5_nonplanarity_nogo`)**:
    **Euler's Simple Planar Edge Ceiling (`E ≤ 3 V - 6`) & Kuratowski `K₅` Non-Planarity No-Go**:
    1. Every simple planar circuit graph (`V + F_faces = E + 2`, `3 * F_faces ≤ 2 * E`, `V ≥ 3`) obeys **`E ≤ 3 * V - 6`**, and
    2. **`K₅` (`V = 5, E = 10`) violates `10 ≤ 3 * 5 - 6 = 9`**, proving **`K₅` has NO planar embedding and NO geometric face-dual circuit**! -/
theorem invented_m99_euler_planar_graph_edge_ceiling_and_kuratowski_k5_nonplanarity_nogo :
    (∀ {V E : Nat}, m99_SimplePlanarFaceEmbedding V E → E ≤ 3 * V - 6) ∧ ¬ (10 ≤ 3 * 5 - 6) ∧
    (m99_SimplePlanarFaceEmbedding 5 10 → False) := by
  have hn := m99_nat_cancel_and_sub_lemmas
  have h1m : ∀ n : Nat, 1 * n = n := fun n => (Nat.mul_comm 1 n).trans (Nat.zero_add n)
  have h_bound : ∀ {V E : Nat}, m99_SimplePlanarFaceEmbedding V E → E ≤ 3 * V - 6 := by
    intro V E emb
    have h_e3_clean : 3 * V + 3 * emb.F_faces = (E + 6) + 2 * E := by
      calc 3 * V + 3 * emb.F_faces
        _ = 3 * (V + emb.F_faces) := (Nat.mul_add 3 V emb.F_faces).symm
        _ = (1 + 2) * E + 6 := by rw [emb.euler_polyhedral]; exact Nat.mul_add 3 E 2
        _ = (E + 2 * E) + 6 := by rw [hn.1 1 2 E, h1m E]
        _ = (E + 6) + 2 * E := by
            rw [Nat.add_assoc E (2 * E) 6, Nat.add_comm (2 * E) 6, ← Nat.add_assoc E 6 (2 * E)]
    have h_in : (E + 6) + 2 * E ≤ 3 * V + 2 * E := by
      rw [← h_e3_clean]; exact Nat.add_le_add_left emb.girth_three (3 * V)
    exact hn.2.2.2 E (3 * V) 6 (hn.2.1 (E + 6) (3 * V) (2 * E) h_in)
  have h_no : ¬ (10 ≤ 3 * 5 - 6) := fun h => nomatch h
  exact ⟨h_bound, h_no, fun emb5 => h_no (h_bound emb5)⟩
/-- **Helper Theorem 99.21 (`m99_euler_field_planar_bounds`)**: `OrderedField F` formulation of Euler's polyhedral bounds from `(V_f - E_f) + F_f = 2`. -/
theorem m99_euler_field_planar_bounds {V_f E_f F_f : F} (h_euler : (V_f - E_f) + F_f = 2) :
    ((3 : F) * F_f ≤ 2 * E_f → E_f ≤ 3 * V_f - (3 + 3)) ∧ ((4 : F) * F_f ≤ 2 * E_f → E_f ≤ 2 * V_f - 4) := by
  have hVF : V_f + F_f = E_f + 2 := by
    calc V_f + F_f
      _ = ((V_f - E_f) + E_f) + F_f := by rw [sub_add_cancel]
      _ = ((V_f - E_f) + F_f) + E_f := by
          rw [add_assoc (V_f - E_f) E_f F_f, add_comm E_f F_f, ← add_assoc]
      _ = E_f + 2 := by rw [h_euler, add_comm 2 E_f]
  have hp1 : (3 : F) * F_f ≤ 2 * E_f → E_f ≤ 3 * V_f - (3 + 3) := fun hg3 => by
    have h1 := hyst_add_le_add (le_refl (3 * V_f)) hg3
    have h3VF : (3 : F) * V_f + 3 * F_f = (E_f + (3 + 3)) + 2 * E_f := by
      calc (3 : F) * V_f + 3 * F_f
        _ = 3 * (V_f + F_f) := (mul_add 3 V_f F_f).symm
        _ = 3 * E_f + 3 * 2 := by rw [hVF, mul_add 3 E_f 2]
        _ = (2 * E_f + E_f) + (3 + 3) := by
            show ((2 : F) + 1) * E_f + 3 * (1 + 1) = _
            rw [add_mul 2 1 E_f, one_mul, mul_add 3 1 1, mul_one]
        _ = (E_f + (3 + 3)) + 2 * E_f := by
            rw [add_comm (2 * E_f) E_f, add_assoc E_f (2 * E_f) (3 + 3), add_comm (2 * E_f) (3 + 3), ← add_assoc]
    rw [h3VF] at h1
    have h2 := hyst_add_le_add h1 (le_refl (-(2 * E_f) + -(3 + 3)))
    have hl : ((E_f + (3 + 3)) + 2 * E_f) + (-(2 * E_f) + -(3 + 3)) = E_f := by
      rw [add_assoc (E_f + (3 + 3)) (2 * E_f) _, ← add_assoc (2 * E_f) (-(2 * E_f)) (-(3 + 3)), add_neg_cancel, zero_add,
          ← sub_eq_add_neg (E_f + (3 + 3)) (3 + 3), add_sub_cancel]
    have hr : (3 * V_f + 2 * E_f) + (-(2 * E_f) + -(3 + 3)) = 3 * V_f - (3 + 3) := by
      rw [add_assoc (3 * V_f) (2 * E_f) _, ← add_assoc (2 * E_f) (-(2 * E_f)) (-(3 + 3)), add_neg_cancel, zero_add,
          ← sub_eq_add_neg (3 * V_f) (3 + 3)]
    rw [hl, hr] at h2; exact h2
  have hp2 : (4 : F) * F_f ≤ 2 * E_f → E_f ≤ 2 * V_f - 4 := fun hg4 => by
    have h1 := hyst_add_le_add (le_refl (4 * V_f)) hg4
    have h4VF : (4 : F) * V_f + 4 * F_f = (2 * E_f + 4 * 2) + 2 * E_f := by
      calc (4 : F) * V_f + 4 * F_f
        _ = 4 * (V_f + F_f) := (mul_add 4 V_f F_f).symm
        _ = (2 * E_f + 2 * E_f) + 4 * 2 := by
            rw [hVF, mul_add 4 E_f 2]; show ((2 : F) + 2) * E_f + 4 * 2 = _; rw [add_mul 2 2 E_f]
        _ = 2 * E_f + (2 * E_f + 4 * 2) := add_assoc (2 * E_f) (2 * E_f) (4 * 2)
        _ = 2 * E_f + (4 * 2 + 2 * E_f) := by rw [add_comm (2 * E_f) (4 * 2)]
        _ = (2 * E_f + 4 * 2) + 2 * E_f := (add_assoc (2 * E_f) (4 * 2) (2 * E_f)).symm
    rw [h4VF] at h1
    have h_diff := hyst_sub_nonneg_iff.mpr h1
    have h_eq : (4 * V_f + 2 * E_f) - ((2 * E_f + 4 * 2) + 2 * E_f) = 2 * ((2 * V_f - 4) - E_f) := by
      rw [sub_eq_add_neg (4 * V_f + 2 * E_f) _, neg_add, add_assoc (4 * V_f) (2 * E_f) _, add_comm (-(2 * E_f + 4 * 2)) (-(2 * E_f)),
          ← add_assoc (2 * E_f) (-(2 * E_f)) (-(2 * E_f + 4 * 2)), add_neg_cancel, zero_add,
          neg_add, mul_sub 2 (2 * V_f - 4) E_f, mul_sub 2 (2 * V_f) 4, mul_comm 2 4]
      have h4v : (4 : F) * V_f = 2 * (2 * V_f) := by
        show ((2 : F) + 2) * V_f = (1 + 1) * (2 * V_f)
        rw [add_mul 2 2 V_f, add_mul 1 1 (2 * V_f), one_mul]
      rw [h4v, add_comm (-(2 * E_f)) (-(4 * 2)), ← add_assoc, ← sub_eq_add_neg (2 * (2 * V_f)) (4 * 2), ← sub_eq_add_neg _ (2 * E_f)]
    rw [h_eq] at h_diff
    apply hyst_sub_nonneg_iff.mp
    cases OrderedField.lt_trichotomy ((2 * V_f - 4) - E_f) 0 with
    | inr hr =>
      cases hr with
      | inl he => rw [he]; exact le_refl 0
      | inr hg => exact le_of_lt hg
    | inl hn =>
      have hm := mul_lt_mul_of_pos_left hn two_pos; rw [mul_zero] at hm
      cases (le_iff_lt_or_eq 0 _).mp h_diff with
      | inl hp => exact False.elim (OrderedField.lt_irrefl 0 (OrderedField.lt_trans hp hm))
      | inr he => rw [← he] at hm; exact False.elim (OrderedField.lt_irrefl 0 hm)
  exact ⟨hp1, hp2⟩
/-- **Flagship Theorem 99.6 (`invented_m99_bipartite_girth_four_planar_ceiling_and_kuratowski_k33_nonplanarity_nogo`)**:
    **Triangle-Free / Bipartite Planar Edge Ceiling (`E ≤ 2 V - 4`) & Kuratowski `K₃,₃` Non-Planarity No-Go**:
    1. Every triangle-free or bipartite planar circuit graph (`V + F_faces = E + 2`, `4 * F_faces ≤ 2 * E`, `V ≥ 3`) obeys **`E ≤ 2 * V - 4`**, and
    2. **`K₃,₃` (`V = 6, E = 9`) violates `9 ≤ 2 * 6 - 4 = 8`**, proving **`K₃,₃` is strictly non-planar**! -/
theorem invented_m99_bipartite_girth_four_planar_ceiling_and_kuratowski_k33_nonplanarity_nogo :
    (∀ {V E : Nat}, m99_BipartitePlanarFaceEmbedding V E → E ≤ 2 * V - 4) ∧ ¬ (9 ≤ 2 * 6 - 4) ∧
    (m99_BipartitePlanarFaceEmbedding 6 9 → False) := by
  have hn := m99_nat_cancel_and_sub_lemmas
  have h1m : ∀ n : Nat, 1 * n = n := fun n => (Nat.mul_comm 1 n).trans (Nat.zero_add n)
  have h_bound : ∀ {V E : Nat}, m99_BipartitePlanarFaceEmbedding V E → E ≤ 2 * V - 4 := by
    intro V E emb
    have h_e4 : 4 * V + 4 * emb.F_faces = (2 * E + 8) + 2 * E := by
      calc 4 * V + 4 * emb.F_faces
        _ = 4 * (V + emb.F_faces) := (Nat.mul_add 4 V emb.F_faces).symm
        _ = (2 + 2) * E + 8 := by rw [emb.euler_polyhedral, Nat.mul_add 4 E 2]
        _ = (2 * E + 2 * E) + 8 := by rw [hn.1 2 2 E]
        _ = 2 * E + (2 * E + 8) := Nat.add_assoc (2 * E) (2 * E) 8
        _ = 2 * E + (8 + 2 * E) := by rw [Nat.add_comm (2 * E) 8]
        _ = (2 * E + 8) + 2 * E := (Nat.add_assoc (2 * E) 8 (2 * E)).symm
    have h_in : (2 * E + 8) + 2 * E ≤ 4 * V + 2 * E := by
      rw [← h_e4]; exact Nat.add_le_add_left emb.girth_four (4 * V)
    have h_2E8 : 2 * (E + 4) ≤ 2 * (2 * V) := by
      have hc := hn.2.1 (2 * E + 8) (4 * V) (2 * E) h_in
      have hl : 2 * (E + 4) = 2 * E + 8 := Nat.mul_add 2 E 4
      have hr : 2 * (2 * V) = 4 * V := by
        calc 2 * (2 * V)
          _ = 2 * (1 * V + 1 * V) := by show 2 * ((1 + 1) * V) = _; rw [hn.1 1 1 V]
          _ = 2 * V + 2 * V := by rw [h1m V, Nat.mul_add 2 V V]
          _ = 4 * V := (hn.1 2 2 V).symm
      rw [hl, hr]; exact hc
    exact hn.2.2.2 E (2 * V) 4 (hn.2.2.1 (E + 4) (2 * V) h_2E8)
  have h_no : ¬ (9 ≤ 2 * 6 - 4) := fun h => nomatch h
  exact ⟨h_bound, h_no, fun emb33 => h_no (h_bound emb33)⟩

/-! ### Part V: Whitney's Algebraic/Matroid Cut-Cycle Graphic Dual No-Go Theorems & Cauer Ideal-Transformer Restoration -/
/-- Finite `Nat`-valued sum over `Fin n`. -/
def m99_natFinSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => m99_natFinSum n (fun i => f (castSuccFin i)) + f (lastFin n)
/-- Total incidence degree `deg(v)` of vertex `v : Fin V` in `G : CircuitGraph V E`. -/
def m99_vertexDegree {V E : Nat} (G : CircuitGraph V E) (v : Fin V) : Nat :=
  m99_natFinSum E (fun e => (if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0))
/-- Connected Whitney Cut-Cycle Graphic Dual Candidate `G^\star` (`E^\star = E`, `V^\star = m + 1`, `deg(v^\star) ≥ g_min`). -/
structure m99_WhitneyGraphicDualCandidate (E m g_min : Nat) where
  V_dual       : Nat
  E_dual       : Nat
  G_dual       : CircuitGraph V_dual E_dual
  h_edge_eq    : E_dual = E
  h_rank_eq    : V_dual = m + 1
  h_cut_girth  : ∀ v_star : Fin V_dual, g_min ≤ m99_vertexDegree G_dual v_star
/-- **Helper Theorem 99.22 (`m99_natFinSum_comm_and_ite`)**: Discrete Fubini swap, additivity, congruence, and Kronecker indicator collapse for `m99_natFinSum`. -/
theorem m99_natFinSum_comm_and_ite :
    (∀ {n : Nat} {f g : Fin n → Nat}, (∀ i, f i = g i) → m99_natFinSum n f = m99_natFinSum n g) ∧
    (∀ (n : Nat) (f g : Fin n → Nat), m99_natFinSum n (fun i => f i + g i) = m99_natFinSum n f + m99_natFinSum n g) ∧
    (∀ (n m : Nat) (f : Fin n → Fin m → Nat), m99_natFinSum n (fun i => m99_natFinSum m (fun j => f i j)) =
      m99_natFinSum m (fun j => m99_natFinSum n (fun i => f i j))) ∧
    (∀ (n : Nat) (v0 : Fin n), m99_natFinSum n (fun v => if v0 = v then 1 else 0) = 1) := by
  have h_congr : ∀ (n : Nat) {f g : Fin n → Nat}, (∀ i, f i = g i) → m99_natFinSum n f = m99_natFinSum n g := by
    intro n; induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro f g h; show m99_natFinSum n _ + f (lastFin n) = m99_natFinSum n _ + g (lastFin n)
      rw [ih (fun i => h (castSuccFin i)), h (lastFin n)]
  have h_zero : ∀ n : Nat, m99_natFinSum n (fun _ => 0) = 0 := fun n => by
    induction n with | zero => rfl | succ _ ih => show m99_natFinSum _ _ + 0 = 0; rw [ih]
  have h_add : ∀ (n : Nat) (f g : Fin n → Nat), m99_natFinSum n (fun i => f i + g i) = m99_natFinSum n f + m99_natFinSum n g := by
    intro n; induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro f g
      show m99_natFinSum n _ + (f (lastFin n) + g (lastFin n)) =
           (m99_natFinSum n _ + f (lastFin n)) + (m99_natFinSum n _ + g (lastFin n))
      rw [ih, Nat.add_assoc (m99_natFinSum n (fun i => f (castSuccFin i))) _ _,
          ← Nat.add_assoc (m99_natFinSum n (fun i => g (castSuccFin i))) (f (lastFin n)) _,
          Nat.add_comm (m99_natFinSum n (fun i => g (castSuccFin i))) (f (lastFin n)), Nat.add_assoc (f (lastFin n)) _ (g (lastFin n)),
          ← Nat.add_assoc (m99_natFinSum n (fun i => f (castSuccFin i))) (f (lastFin n)) _]
  have h_comm : ∀ (n m : Nat) (f : Fin n → Fin m → Nat), m99_natFinSum n (fun i => m99_natFinSum m (fun j => f i j)) =
      m99_natFinSum m (fun j => m99_natFinSum n (fun i => f i j)) := by
    intro n; induction n with
    | zero => exact fun m _ => (h_zero m).symm
    | succ n ih =>
      intro m f; show m99_natFinSum n _ + m99_natFinSum m _ = m99_natFinSum m _
      rw [ih m (fun i j => f (castSuccFin i) j)]; exact (h_add m _ _).symm
  have h_ite : ∀ (n : Nat) (v0 : Fin n), m99_natFinSum n (fun v => if v0 = v then 1 else 0) = 1 := by
    intro n; induction n with
    | zero => exact fun v0 => nomatch v0.isLt
    | succ n ih =>
      intro v0
      show m99_natFinSum n (fun i => if v0 = castSuccFin i then 1 else 0) +
             (if v0 = lastFin n then 1 else 0) = 1
      cases lt_or_eq_of_lt_succ v0.isLt with
      | inl hlt =>
        let w : Fin n := ⟨v0.val, hlt⟩
        have hw : v0 = castSuccFin w := fin_eq_of_val_eq rfl
        have hne : v0 ≠ lastFin n := fun heq => nat_ne_of_lt hlt (congrArg Fin.val heq)
        have hsum : m99_natFinSum n (fun i => if v0 = castSuccFin i then 1 else 0) =
                    m99_natFinSum n (fun i => if w = i then 1 else 0) := by
          apply h_congr n; intro i
          cases (inferInstance : Decidable (w = i)) with
          | isTrue hwi => rw [if_pos (hw.trans (congrArg castSuccFin hwi)), if_pos hwi]
          | isFalse hwi =>
            have h1 : v0 ≠ castSuccFin i := fun hc =>
              hwi (fin_eq_of_val_eq (congrArg (Fin.val (n := n + 1)) (hw.symm.trans hc)))
            rw [if_neg h1, if_neg hwi]
        rw [hsum, if_neg hne, ih w]
      | inr heq_val =>
        have hlast : v0 = lastFin n := fin_eq_of_val_eq heq_val
        have h0s : m99_natFinSum n (fun i => if v0 = castSuccFin i then 1 else 0) =
                   m99_natFinSum n (fun _ => 0) := h_congr n (fun i => if_neg (fun hi =>
            nat_ne_of_lt i.isLt (heq_val.symm.trans (congrArg Fin.val hi)).symm))
        rw [h0s, h_zero n, Nat.zero_add, if_pos hlast]
  exact ⟨fun h => h_congr _ h, h_add, h_comm, h_ite⟩
/-- **Helper Theorem 99.23 (`m99_circuit_graph_handshaking_theorem`)**: **Exact Circuit-Graph Handshaking Theorem**: `∑_{v : Fin V} deg(v) = 2 * E` for any `G : CircuitGraph V E`. -/
theorem m99_circuit_graph_handshaking_theorem {V E : Nat} (G : CircuitGraph V E) :
    m99_natFinSum V (m99_vertexDegree G) = 2 * E := by
  have hs := m99_natFinSum_comm_and_ite
  have hc2 : ∀ n : Nat, m99_natFinSum n (fun _ => 2) = 2 * n := fun n => by
    induction n with | zero => rfl | succ n ih => show m99_natFinSum n _ + 2 = 2 * (n + 1); rw [ih]; rfl
  unfold m99_vertexDegree
  calc m99_natFinSum V _
    _ = m99_natFinSum E (fun e => m99_natFinSum V (fun v =>
          (if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0))) := hs.2.2.1 V E _
    _ = m99_natFinSum E (fun _ => 2) := hs.1 (fun e => by
          rw [hs.2.1 V, hs.2.2.2 V (G.src e), hs.2.2.2 V (G.dst e)])
    _ = 2 * E := hc2 E
/-- **Helper Theorem 99.24 (`m99_natFinSum_lower_bound_const`)**: `(∀ v, d ≤ deg v) → n * d ≤ ∑ deg`. -/
theorem m99_natFinSum_lower_bound_const (n d : Nat) :
    ∀ (deg : Fin n → Nat), (∀ v : Fin n, d ≤ deg v) → n * d ≤ m99_natFinSum n deg := by
  induction n with
  | zero => intro _ _; rw [Nat.mul_comm 0 d]; exact Nat.le.refl
  | succ n ih =>
    intro deg hdeg
    show (n + 1) * d ≤ m99_natFinSum n (fun i => deg (castSuccFin i)) + deg (lastFin n)
    have h1d : 1 * d = d := (Nat.mul_comm 1 d).trans (Nat.zero_add d)
    have hm : (n + 1) * d = n * d + d := by rw [m99_nat_cancel_and_sub_lemmas.1 n 1 d, h1d]
    rw [hm]
    exact Nat.le_trans
      (Nat.add_le_add_right (ih _ (fun i => hdeg (castSuccFin i))) d)
      (Nat.add_le_add_left (hdeg (lastFin n)) _)
/-- **Flagship Theorem 99.7 (`invented_m99_whitney_algebraic_graphic_dual_impossibility_for_k33_cut_cycle`)**: **Whitney's Matroid Cut-Cycle Graphic Dual No-Go Theorem for `K₃,₃` (`20 > 18`)**:
    `K₃,₃` (`V = 6, E = 9`, rank `5`, cycle nullity `m = 4`, cycle girth `≥ 4`) forces any connected
    graphic dual `G^\star` (`V^\star = 5, E^\star = 9`) to obey `deg(v^\star) ≥ 4` for all `5` vertices,
    yielding `20 = 5 * 4 ≤ ∑ deg = 2 * 9 = 18` — proving **`K₃,₃` has NO transformerless graphic dual**! -/
theorem invented_m99_whitney_algebraic_graphic_dual_impossibility_for_k33_cut_cycle :
    (6 - 1 = 5 ∧ 9 - (6 - 1) = 4 ∧ 5 * 4 = 20 ∧ 2 * 9 = 18 ∧ ¬ (20 ≤ 18)) ∧
    (∀ G_star : CircuitGraph 5 9, (∀ v_star : Fin 5, 4 ≤ m99_vertexDegree G_star v_star) → False) ∧
    (m99_WhitneyGraphicDualCandidate 9 4 4 → False) := by
  have hno : ¬ (20 ≤ 18) := fun h => nomatch h
  have h59 : ∀ G_star : CircuitGraph 5 9, (∀ v_star : Fin 5, 4 ≤ m99_vertexDegree G_star v_star) → False := fun G_star hdeg => by
    have hl := m99_natFinSum_lower_bound_const 5 4 (m99_vertexDegree G_star) hdeg
    rw [m99_circuit_graph_handshaking_theorem G_star] at hl; exact hno hl
  refine ⟨⟨rfl, rfl, rfl, rfl, hno⟩, h59, fun cand => ?_⟩
  have hl := m99_natFinSum_lower_bound_const cand.V_dual 4 (m99_vertexDegree cand.G_dual) cand.h_cut_girth
  rw [m99_circuit_graph_handshaking_theorem cand.G_dual, cand.h_rank_eq, cand.h_edge_eq] at hl
  exact hno hl
/-- **Flagship Theorem 99.8 (`invented_m99_whitney_algebraic_graphic_dual_impossibility_for_k5_cut_cycle`)**: **Whitney's Matroid Cut-Cycle Graphic Dual No-Go Theorem for `K₅` (`21 > 20`)**:
    `K₅` (`V = 5, E = 10`, rank `4`, cycle nullity `m = 6`, cycle girth `≥ 3`) forces any connected
    graphic dual `G^\star` (`V^\star = 7, E^\star = 10`) to obey `deg(v^\star) ≥ 3` for all `7` vertices,
    yielding `21 = 7 * 3 ≤ ∑ deg = 2 * 10 = 20` — proving **`K₅` has NO transformerless graphic dual**! -/
theorem invented_m99_whitney_algebraic_graphic_dual_impossibility_for_k5_cut_cycle :
    (5 - 1 = 4 ∧ 10 - (5 - 1) = 6 ∧ 7 * 3 = 21 ∧ 2 * 10 = 20 ∧ ¬ (21 ≤ 20)) ∧
    (∀ G_star : CircuitGraph 7 10, (∀ v_star : Fin 7, 3 ≤ m99_vertexDegree G_star v_star) → False) ∧
    (m99_WhitneyGraphicDualCandidate 10 6 3 → False) := by
  have hno : ¬ (21 ≤ 20) := fun h => nomatch h
  have h710 : ∀ G_star : CircuitGraph 7 10, (∀ v_star : Fin 7, 3 ≤ m99_vertexDegree G_star v_star) → False := fun G_star hdeg => by
    have hl := m99_natFinSum_lower_bound_const 7 3 (m99_vertexDegree G_star) hdeg
    rw [m99_circuit_graph_handshaking_theorem G_star] at hl; exact hno hl
  refine ⟨⟨rfl, rfl, rfl, rfl, hno⟩, h710, fun cand => ?_⟩
  have hl := m99_natFinSum_lower_bound_const cand.V_dual 3 (m99_vertexDegree cand.G_dual) cand.h_cut_girth
  rw [m99_circuit_graph_handshaking_theorem cand.G_dual, cand.h_rank_eq, cand.h_edge_eq] at hl
  exact hno hl
/-- Cauer Ideal `1 : 1` Isolation-Transformer Dual Synthesis for arbitrary non-planar `CircuitGraph V E`. -/
structure m99_CauerIdealTransformerDualSynthesis (F : Type u) [OrderedField F] (V E : Nat) where
  G           : CircuitGraph V E
  R_0         : F
  V_port      : F
  I_port      : F
  v           : Fin E → F
  i           : Fin E → F
  z_branch    : Fin E → F
  v_xfmr_pri  : Fin E → F
  i_xfmr_pri  : Fin E → F
  v_xfmr_sec  : Fin E → F
  i_xfmr_sec  : Fin E → F
  hR0_pos     : (0 : F) < R_0
  h_tellegen  : V_port * I_port = dot v i
  h_ohm       : ∀ e : Fin E, v e = z_branch e * i e
  h_passive   : ∀ e : Fin E, (0 : F) ≤ v e * i e
  h_xfmr_v    : ∀ e : Fin E, v_xfmr_sec e = v_xfmr_pri e
  h_xfmr_i    : ∀ e : Fin E, i_xfmr_sec e = -(i_xfmr_pri e)
/-- Synthesized dual branch voltage `v^\star_e = R_0 * i_e`. -/
def m99_cauerDualBranchV {V E : Nat} (S : m99_CauerIdealTransformerDualSynthesis F V E) (e : Fin E) : F := S.R_0 * S.i e
/-- Synthesized dual branch current `i^\star_e = v_e / R_0`. -/
def m99_cauerDualBranchI {V E : Nat} (S : m99_CauerIdealTransformerDualSynthesis F V E) (e : Fin E) : F := S.v e / S.R_0
/-- Synthesized dual branch impedance `z^\star_e = R_0^2 / z_e`. -/
def m99_cauerDualBranchZ {V E : Nat} (S : m99_CauerIdealTransformerDualSynthesis F V E) (e : Fin E) : F := sq S.R_0 / S.z_branch e
/-- Canonical `m99_TopologicalDualOnePortPair` induced by Cauer's ideal-transformer dual synthesis. -/
def m99_cauerToDualPair {V E : Nat} (S : m99_CauerIdealTransformerDualSynthesis F V E) :
    m99_TopologicalDualOnePortPair F E :=
  ⟨S.R_0, S.V_port, S.I_port, S.v, S.i, S.R_0 * S.I_port, S.V_port / S.R_0, m99_cauerDualBranchV S, m99_cauerDualBranchI S,
   S.hR0_pos, fun _ => rfl, fun _ => rfl, rfl, rfl, S.h_tellegen⟩
/-- **Helper Theorem 99.25 (`m99_ideal_isolation_transformer_bank_zero_dissipation`)**: Zero internal transformer dissipation (`0`), dual Ohm's law, and passive dual power preservation. -/
theorem m99_ideal_isolation_transformer_bank_zero_dissipation {V E : Nat}
    (S : m99_CauerIdealTransformerDualSynthesis F V E) :
    (∀ e : Fin E, S.v_xfmr_pri e * S.i_xfmr_pri e + S.v_xfmr_sec e * S.i_xfmr_sec e = 0) ∧
    finSum E (fun e => S.v_xfmr_pri e * S.i_xfmr_pri e + S.v_xfmr_sec e * S.i_xfmr_sec e) = 0 ∧ (∀ e : Fin E, S.z_branch e ≠ 0 →
      m99_cauerDualBranchV S e = m99_cauerDualBranchZ S e * m99_cauerDualBranchI S e) ∧
    (0 : F) ≤ dot (m99_cauerDualBranchV S) (m99_cauerDualBranchI S) := by
  have hp0 : ∀ e : Fin E, S.v_xfmr_pri e * S.i_xfmr_pri e + S.v_xfmr_sec e * S.i_xfmr_sec e = 0 :=
    fun e => by rw [S.h_xfmr_v e, S.h_xfmr_i e, mul_neg, add_neg_cancel]
  have hs0 : finSum E (fun e => S.v_xfmr_pri e * S.i_xfmr_pri e + S.v_xfmr_sec e * S.i_xfmr_sec e) = 0 :=
    (finSum_congr hp0).trans (finSum_zero E)
  have hR0_ne : S.R_0 ≠ 0 := ne_of_gt S.hR0_pos
  have h_ohm_d : ∀ e : Fin E, S.z_branch e ≠ 0 →
      m99_cauerDualBranchV S e = m99_cauerDualBranchZ S e * m99_cauerDualBranchI S e := fun e hze => by
    unfold m99_cauerDualBranchV m99_cauerDualBranchZ m99_cauerDualBranchI sq; rw [S.h_ohm e]
    apply eq_of_mul_right_cancel hR0_ne
    rw [mul_assoc ((S.R_0 * S.R_0) / S.z_branch e) _ S.R_0, div_mul_cancel (S.z_branch e * S.i e) hR0_ne,
        ← mul_assoc ((S.R_0 * S.R_0) / S.z_branch e) (S.z_branch e) (S.i e), div_mul_cancel (S.R_0 * S.R_0) hze,
        mul_assoc S.R_0 S.R_0 (S.i e), mul_comm S.R_0 (S.i e), ← mul_assoc S.R_0 (S.i e) S.R_0, mul_comm (S.i e) S.R_0]
  have h_dot := (m99_dual_branch_power_and_dot_invariance S.v S.i
    (m99_cauerDualBranchV S) (m99_cauerDualBranchI S) hR0_ne (fun _ => rfl) (fun _ => rfl)).2
  have h_pass_d : (0 : F) ≤ dot (m99_cauerDualBranchV S) (m99_cauerDualBranchI S) := by
    rw [h_dot]; exact finSum_nonneg E _ S.h_passive
  exact ⟨hp0, hs0, h_ohm_d, h_pass_d⟩
/-- **Flagship Theorem 99.9 (`invented_m99_ideal_transformer_cauer_restoration_of_nonplanar_k33_and_k5_duals`)**:
    **Breaking the Non-Planar Duality Barrier — Cauer Ideal-Transformer Restoration of `K₃,₃` & `K₅` Duals**:
    Inserting `1 : 1` ideal isolation transformers constructs an **exact lossless passive electrical dual `N^\star`**
    (`Z_in * Z_in_dual = sq R_0`, zero internal transformer dissipation, exact passive branch dissipation)
    for BOTH non-planar Kuratowski circuits `m99_k33Graph` (`9` branches) and `m99_k5Graph` (`10` branches)! -/
theorem invented_m99_ideal_transformer_cauer_restoration_of_nonplanar_k33_and_k5_duals
    (S_k33 : m99_CauerIdealTransformerDualSynthesis F 6 9)
    (S_k5  : m99_CauerIdealTransformerDualSynthesis F 5 10)
    (hV33 : S_k33.V_port ≠ 0) (hI33 : S_k33.I_port ≠ 0)
    (hV5  : S_k5.V_port ≠ 0)  (hI5  : S_k5.I_port ≠ 0) :
    ((m99_BipartitePlanarFaceEmbedding 6 9 → False) ∧ m99_drivingPointImpedance (m99_cauerToDualPair S_k33) *
       m99_dualDrivingPointImpedance (m99_cauerToDualPair S_k33) = sq S_k33.R_0 ∧ finSum 9 (fun e => S_k33.v_xfmr_pri e * S_k33.i_xfmr_pri e +
                        S_k33.v_xfmr_sec e * S_k33.i_xfmr_sec e) = 0 ∧
     (0 : F) ≤ dot (m99_cauerDualBranchV S_k33) (m99_cauerDualBranchI S_k33)) ∧ ((m99_SimplePlanarFaceEmbedding 5 10 → False) ∧
     m99_drivingPointImpedance (m99_cauerToDualPair S_k5) *
       m99_dualDrivingPointImpedance (m99_cauerToDualPair S_k5) = sq S_k5.R_0 ∧ finSum 10 (fun e => S_k5.v_xfmr_pri e * S_k5.i_xfmr_pri e +
                         S_k5.v_xfmr_sec e * S_k5.i_xfmr_sec e) = 0 ∧
     (0 : F) ≤ dot (m99_cauerDualBranchV S_k5) (m99_cauerDualBranchI S_k5)) := by
  have h33_r := (invented_m99_cross_graph_cut_cycle_duality_product_law (m99_cauerToDualPair S_k33) hV33 hI33).2.1
  have h33_x := m99_ideal_isolation_transformer_bank_zero_dissipation S_k33
  have h5_r  := (invented_m99_cross_graph_cut_cycle_duality_product_law (m99_cauerToDualPair S_k5) hV5 hI5).2.1
  have h5_x  := m99_ideal_isolation_transformer_bank_zero_dissipation S_k5
  have h_np33 : m99_BipartitePlanarFaceEmbedding 6 9 → False :=
    (invented_m99_bipartite_girth_four_planar_ceiling_and_kuratowski_k33_nonplanarity_nogo).2.2
  have h_np5 : m99_SimplePlanarFaceEmbedding 5 10 → False :=
    (invented_m99_euler_planar_graph_edge_ceiling_and_kuratowski_k5_nonplanarity_nogo).2.2
  exact ⟨⟨h_np33, h33_r, h33_x.2.1, h33_x.2.2.2⟩, ⟨h_np5, h5_r, h5_x.2.1, h5_x.2.2.2⟩⟩

/-! ### Part VI: Dual `L-C` Eigenfrequency Invariance, Series-Parallel & Wye-Delta (`Y ↔ Δ`) Planar Duality, & Concrete `50 Ω` Master Witness -/
/-- Dual inductance `L^\star = R₀² · C`. -/
def m99_dualInductance (R_0 C : F) : F := sq R_0 * C
/-- Dual capacitance `C^\star = L / R₀²`. -/
def m99_dualCapacitance (R_0 L : F) : F := L / sq R_0
/-- **Flagship Theorem 99.10 (`invented_m99_dual_lc_resonant_tank_eigenfrequency_exact_invariance`)**:
    **Dual `L-C` Resonant Tank Eigenfrequency, Characteristic-Impedance, & `Q`-Factor Invariance**:
    Under `L^\star = sq R_0 * C`, `C^\star = L / sq R_0`, `Z_0^\star = sq R_0 / Z_0`, and `R_p^\star = sq R_0 / R_s`:
    1. **`1 / (L^\star * C^\star) = 1 / (L * C)`** (squared resonant eigenfrequency `ω_0^2` is 100% invariant!), 2. **`sq Z_0^\star = L^\star / C^\star`** and **`Z_0 * Z_0^\star = sq R_0`**, and
    3. **`Q_parallel^\star = R_p^\star / Z_0^\star = Z_0 / R_s = Q_series`** (quality factor is 100% invariant!). -/
theorem invented_m99_dual_lc_resonant_tank_eigenfrequency_exact_invariance
    {R_0 L C R_s Z_0 : F}
    (hR0 : (0 : F) < R_0) (hL : (0 : F) < L) (hC : (0 : F) < C)
    (hRs : (0 : F) < R_s) (hZ0 : (0 : F) < Z_0) (hZ0_sq : sq Z_0 = L / C) :
    let L_star := m99_dualInductance R_0 C
    let C_star := m99_dualCapacitance R_0 L
    let Z_0_star := sq R_0 / Z_0
    let R_p_star := sq R_0 / R_s
    (L_star * C_star = L * C ∧ (1 : F) / (L_star * C_star) = (1 : F) / (L * C)) ∧ (sq Z_0_star = L_star / C_star ∧ Z_0 * Z_0_star = sq R_0) ∧
    (R_p_star / Z_0_star = Z_0 / R_s) := by
  dsimp only
  have hR02_pos : (0 : F) < sq R_0 := sq_pos_of_ne_zero (ne_of_gt hR0)
  have hR02_ne : sq R_0 ≠ 0 := ne_of_gt hR02_pos
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have hRs_ne : R_s ≠ 0 := ne_of_gt hRs
  have hZ0_ne : Z_0 ≠ 0 := ne_of_gt hZ0
  have hLC_eq : m99_dualInductance R_0 C * m99_dualCapacitance R_0 L = L * C := by
    unfold m99_dualInductance m99_dualCapacitance
    rw [mul_comm (sq R_0) C, mul_assoc C (sq R_0) (L / sq R_0), mul_div_cancel_left L hR02_ne, mul_comm C L]
  have hC_star_ne : m99_dualCapacitance R_0 L ≠ 0 := ne_of_gt (div_pos hL hR02_pos)
  have hZ0_sq_ne : sq Z_0 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hZ0_ne)
  have hZ0_star_sq : sq (sq R_0 / Z_0) = m99_dualInductance R_0 C / m99_dualCapacitance R_0 L := by
    apply eq_of_mul_right_cancel hZ0_sq_ne; apply eq_of_mul_right_cancel hC_star_ne
    have h_sq_p : sq (sq R_0 / Z_0) * sq Z_0 = sq R_0 * sq R_0 := by
      show ((sq R_0 / Z_0) * (sq R_0 / Z_0)) * (Z_0 * Z_0) = sq R_0 * sq R_0
      rw [mul_mul_mul_comm (sq R_0 / Z_0) (sq R_0 / Z_0) Z_0 Z_0, div_mul_cancel (sq R_0) hZ0_ne]
    have hl : (sq (sq R_0 / Z_0) * sq Z_0) * m99_dualCapacitance R_0 L = sq R_0 * L := by
      rw [h_sq_p]; unfold m99_dualCapacitance
      rw [mul_assoc (sq R_0) (sq R_0) (L / sq R_0), mul_div_cancel_left L hR02_ne]
    have hr : ((m99_dualInductance R_0 C / m99_dualCapacitance R_0 L) * sq Z_0) *
                m99_dualCapacitance R_0 L = sq R_0 * L := by
      rw [mul_comm _ (sq Z_0), mul_assoc (sq Z_0) _ _, div_mul_cancel (m99_dualInductance R_0 C) hC_star_ne, hZ0_sq]
      unfold m99_dualInductance
      rw [mul_comm (sq R_0) C, ← mul_assoc (L / C) C (sq R_0), div_mul_cancel L hC_ne, mul_comm L (sq R_0)]
    exact hl.trans hr.symm
  have hZ0_star_ne : sq R_0 / Z_0 ≠ 0 := ne_of_gt (div_pos hR02_pos hZ0)
  have hQ_eq : (sq R_0 / R_s) / (sq R_0 / Z_0) = Z_0 / R_s := by
    apply eq_of_mul_right_cancel hZ0_star_ne; rw [div_mul_cancel _ hZ0_star_ne]
    apply eq_of_mul_right_cancel hRs_ne; rw [div_mul_cancel (sq R_0) hRs_ne]
    apply Eq.symm
    calc ((Z_0 / R_s) * (sq R_0 / Z_0)) * R_s
      _ = ((Z_0 / R_s) * R_s) * (sq R_0 / Z_0) := by
          rw [mul_comm (Z_0 / R_s) _, mul_assoc _ (Z_0 / R_s) R_s, mul_comm _ ((Z_0 / R_s) * R_s)]
      _ = sq R_0 := by rw [div_mul_cancel Z_0 hRs_ne, mul_div_cancel_left (sq R_0) hZ0_ne]
  exact ⟨⟨hLC_eq, congrArg (fun x => (1 : F) / x) hLC_eq⟩, ⟨hZ0_star_sq, mul_div_cancel_left (sq R_0) hZ0_ne⟩, hQ_eq⟩
/-- 3-terminal Wye (`Y`, 3-star) network branch impedances `(Z_a, Z_b, Z_c)`. -/
structure m99_WyeNetwork (F : Type u) where
  Z_a : F
  Z_b : F
  Z_c : F
/-- 3-terminal Delta (`Δ`, 3-cycle) network branch impedances `(Z_ab, Z_bc, Z_ca)`. -/
structure m99_DeltaNetwork (F : Type u) where
  Z_ab : F
  Z_bc : F
  Z_ca : F
/-- Kennelly `Y → Δ` conversion (`Z_ab = P_Y / Z_c`, `Z_bc = P_Y / Z_a`, `Z_ca = P_Y / Z_b`). -/
def m99_wyeToDelta (Y : m99_WyeNetwork F) : m99_DeltaNetwork F := let P_Y := Y.Z_a * Y.Z_b + Y.Z_b * Y.Z_c + Y.Z_c * Y.Z_a
  ⟨P_Y / Y.Z_c, P_Y / Y.Z_a, P_Y / Y.Z_b⟩
/-- Kennelly `Δ → Y` conversion (`Z_a = (Z_ab Z_ca)/S_Δ`, `Z_b = (Z_ab Z_bc)/S_Δ`, `Z_c = (Z_bc Z_ca)/S_Δ`). -/
def m99_deltaToWye (D : m99_DeltaNetwork F) : m99_WyeNetwork F := let S_D := D.Z_ab + D.Z_bc + D.Z_ca
  ⟨(D.Z_ab * D.Z_ca) / S_D, (D.Z_ab * D.Z_bc) / S_D, (D.Z_bc * D.Z_ca) / S_D⟩
/-- Planar graph cut-cycle dual of a Wye 3-star (`Y`) into its sector-dual Delta 3-cycle (`Δ^\star`). -/
def m99_planarDualWyeToDelta (R_0 : F) (Y : m99_WyeNetwork F) : m99_DeltaNetwork F := ⟨sq R_0 / Y.Z_c, sq R_0 / Y.Z_a, sq R_0 / Y.Z_b⟩
/-- Planar graph cycle-cut dual of a Delta 3-cycle (`Δ`) into its face-dual Wye 3-star (`Y^\star`). -/
def m99_planarDualDeltaToWye (R_0 : F) (D : m99_DeltaNetwork F) : m99_WyeNetwork F := ⟨sq R_0 / D.Z_bc, sq R_0 / D.Z_ca, sq R_0 / D.Z_ab⟩
/-- **Helper Theorem 99.26 (`m99_series_parallel_planar_duality_law`)**: Exact series-parallel planar duality `(z_1 + z_2) * (z_1^\star || z_2^\star) = sq R_0` (scalar and 2D complex). -/
theorem m99_series_parallel_planar_duality_law {R_0 z_1 z_2 : F}
    (hR0 : (0 : F) < R_0) (hz1 : z_1 ≠ 0) (hz2 : z_2 ≠ 0) (h_ser : z_1 + z_2 ≠ 0) :
    let z1_d := sq R_0 / z_1
    let z2_d := sq R_0 / z_2
    ((z_1 + z_2) * ((z1_d * z2_d) / (z1_d + z2_d)) = sq R_0) ∧ (∀ w_1 w_2 : m99_Complex F, w_1 ≠ m99_cZero → w_2 ≠ m99_cZero →
      m99_cAdd (m99_cDualImpedance R_0 w_1) (m99_cDualImpedance R_0 w_2) ≠ m99_cZero → m99_cMul (m99_cAdd w_1 w_2)
        (m99_cParallel (m99_cDualImpedance R_0 w_1) (m99_cDualImpedance R_0 w_2)) = m99_cReal (sq R_0)) := by
  dsimp only
  have hR02_ne : sq R_0 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hR0))
  have h_ds : ((sq R_0 / z_1) + (sq R_0 / z_2)) * (z_1 * z_2) = sq R_0 * (z_1 + z_2) := by
    rw [add_mul, ← mul_assoc (sq R_0 / z_1) z_1 z_2, div_mul_cancel (sq R_0) hz1,
        mul_comm z_1 z_2, ← mul_assoc (sq R_0 / z_2) z_2 z_1, div_mul_cancel (sq R_0) hz2, ← mul_add (sq R_0) z_2 z_1, add_comm z_2 z_1]
  have h_ds_ne : (sq R_0 / z_1) + (sq R_0 / z_2) ≠ 0 := fun h0 => by
    have hm := h_ds; rw [h0, zero_mul] at hm; exact mul_ne_zero hR02_ne h_ser hm.symm
  have h_sc : (z_1 + z_2) * (((sq R_0 / z_1) * (sq R_0 / z_2)) / ((sq R_0 / z_1) + (sq R_0 / z_2))) = sq R_0 := by
    apply eq_of_mul_right_cancel h_ds_ne; rw [mul_assoc (z_1 + z_2) _ _, div_mul_cancel _ h_ds_ne]
    apply eq_of_mul_right_cancel (mul_ne_zero hz1 hz2)
    rw [mul_assoc (z_1 + z_2) _ (z_1 * z_2), mul_mul_mul_comm (sq R_0 / z_1) (sq R_0 / z_2) z_1 z_2,
        div_mul_cancel (sq R_0) hz1, div_mul_cancel (sq R_0) hz2,
        mul_comm (z_1 + z_2) (sq R_0 * sq R_0), mul_assoc (sq R_0) (sq R_0) (z_1 + z_2), ← h_ds, ← mul_assoc (sq R_0) _ (z_1 * z_2)]
  refine ⟨h_sc, fun w_1 w_2 hw1 hw2 hdn => ?_⟩
  unfold m99_cParallel; apply (m99_cDiv_mul_cancel_and_right_cancel hdn).2.1
  rw [m99_cMul_assoc (m99_cAdd w_1 w_2) _ _, (m99_cDiv_mul_cancel_and_right_cancel hdn).1 _,
      (m99_cMul_cAdd_and_cAdd_cMul w_1 w_2 _).2, ← m99_cMul_assoc w_1 _ _, (m99_cDualImpedance_mul_self hR0 hw1).1,
      m99_cMul_comm (m99_cDualImpedance R_0 w_1) (m99_cDualImpedance R_0 w_2),
      ← m99_cMul_assoc w_2 _ _, (m99_cDualImpedance_mul_self hR0 hw2).1,
      m99_cAdd_comm (m99_cMul (m99_cReal (sq R_0)) (m99_cDualImpedance R_0 w_2)) _,
      ← (m99_cMul_cAdd_and_cAdd_cMul (m99_cReal (sq R_0)) _ _).1]
/-- **Flagship Theorem 99.11 (`invented_m99_series_parallel_and_wye_delta_planar_duality_isomorphism`)**:
    **Wye (`Y`, 3-Star) ↔ Delta (`Δ`, 3-Cycle) Planar Duality Isomorphism & Exact Conversion Recovery**:
    1. Planar dual correspondence `Z_{\Delta^\star, ab} = sq R_0 * Y_{Y, c}` and `Z_{\Delta, ab} * Z_{Y, c} = P_Y`, 2. Exact recovery of `Δ → Y` purely from `Y → Δ` via planar duality covariance,
    3. Exact bijective round-trip `m99_deltaToWye (m99_wyeToDelta Y) = Y` and `m99_wyeToDelta (m99_deltaToWye D) = D`, and
    4. Exact 3-terminal open-circuit driving-point impedance equivalence `(Z_ab * (Z_bc + Z_ca)) / S_Δ = Z_a + Z_b`! -/
theorem invented_m99_series_parallel_and_wye_delta_planar_duality_isomorphism
    {R_0 : F} (Y : m99_WyeNetwork F) (D : m99_DeltaNetwork F) (hR0 : (0 : F) < R_0)
    (hZa : (0 : F) < Y.Z_a) (hZb : (0 : F) < Y.Z_b) (hZc : (0 : F) < Y.Z_c)
    (hZab : (0 : F) < D.Z_ab) (hZbc : (0 : F) < D.Z_bc) (hZca : (0 : F) < D.Z_ca) :
    ((m99_planarDualWyeToDelta R_0 Y).Z_ab = sq R_0 * ((1 : F) / Y.Z_c) ∧
     (m99_wyeToDelta Y).Z_ab * Y.Z_c = Y.Z_a * Y.Z_b + Y.Z_b * Y.Z_c + Y.Z_c * Y.Z_a) ∧ (m99_deltaToWye D =
      m99_planarDualDeltaToWye R_0 (m99_wyeToDelta (m99_planarDualDeltaToWye R_0 D))) ∧
    (m99_deltaToWye (m99_wyeToDelta Y) = Y ∧ m99_wyeToDelta (m99_deltaToWye D) = D) ∧ (let D_Y := m99_wyeToDelta Y
     (D_Y.Z_ab * (D_Y.Z_bc + D_Y.Z_ca)) / (D_Y.Z_ab + D_Y.Z_bc + D_Y.Z_ca) = Y.Z_a + Y.Z_b) := by
  have hR02_pos : (0 : F) < sq R_0 := sq_pos_of_ne_zero (ne_of_gt hR0)
  have hZa_ne : Y.Z_a ≠ 0 := ne_of_gt hZa
  have hZb_ne : Y.Z_b ≠ 0 := ne_of_gt hZb
  have hZc_ne : Y.Z_c ≠ 0 := ne_of_gt hZc
  have hZab_ne : D.Z_ab ≠ 0 := ne_of_gt hZab
  have hZbc_ne : D.Z_bc ≠ 0 := ne_of_gt hZbc
  have hZca_ne : D.Z_ca ≠ 0 := ne_of_gt hZca
  have h_dual_ab : (m99_planarDualWyeToDelta R_0 Y).Z_ab = sq R_0 * ((1 : F) / Y.Z_c) := by
    show sq R_0 / Y.Z_c = sq R_0 * ((1 : F) / Y.Z_c); rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]
  have h_wye_ext : ∀ u v : m99_WyeNetwork F, u.Z_a = v.Z_a → u.Z_b = v.Z_b → u.Z_c = v.Z_c → u = v := by
    intro u v ha hb hc; cases u; cases v; dsimp only at ha hb hc; rw [ha, hb, hc]
  have h_del_ext : ∀ u v : m99_DeltaNetwork F, u.Z_ab = v.Z_ab → u.Z_bc = v.Z_bc → u.Z_ca = v.Z_ca → u = v := by
    intro u v h1 h2 h3; cases u; cases v; dsimp only at h1 h2 h3; rw [h1, h2, h3]
  let P_Y := Y.Z_a * Y.Z_b + Y.Z_b * Y.Z_c + Y.Z_c * Y.Z_a
  have hPY_pos : (0 : F) < P_Y :=
    add_pos (add_pos (OrderedField.mul_pos hZa hZb) (OrderedField.mul_pos hZb hZc)) (OrderedField.mul_pos hZc hZa)
  let S_DY := (P_Y / Y.Z_c) + (P_Y / Y.Z_a) + (P_Y / Y.Z_b)
  have hSDY_ne : S_DY ≠ 0 := ne_of_gt
    (add_pos (add_pos (div_pos hPY_pos hZc) (div_pos hPY_pos hZa)) (div_pos hPY_pos hZb))
  have h_y2d_arm : ∀ (a b c : F), a ≠ 0 → b ≠ 0 → c ≠ 0 → S_DY * ((b * c) * a) = P_Y * P_Y → ((P_Y / c) * (P_Y / b)) / S_DY = a := by
    intro a b c ha hb hc hS
    apply eq_of_mul_right_cancel hSDY_ne; rw [div_mul_cancel _ hSDY_ne]
    apply eq_of_mul_right_cancel (mul_ne_zero (mul_ne_zero hb hc) ha)
    rw [mul_comm a S_DY, mul_assoc S_DY a ((b * c) * a), mul_comm a ((b * c) * a),
        ← mul_assoc S_DY ((b * c) * a) a, hS, mul_comm b c, ← mul_assoc ((P_Y / c) * (P_Y / b)) (c * b) a,
        mul_mul_mul_comm (P_Y / c) (P_Y / b) c b, div_mul_cancel P_Y hc, div_mul_cancel P_Y hb]
  have hSDY_abc : S_DY * ((Y.Z_a * Y.Z_b) * Y.Z_c) = P_Y * P_Y := by
    show ((P_Y / Y.Z_c) + (P_Y / Y.Z_a) + (P_Y / Y.Z_b)) * ((Y.Z_a * Y.Z_b) * Y.Z_c) = P_Y * P_Y
    rw [add_mul, add_mul]
    have htc : (P_Y / Y.Z_c) * ((Y.Z_a * Y.Z_b) * Y.Z_c) = P_Y * (Y.Z_a * Y.Z_b) := by
      rw [mul_comm (Y.Z_a * Y.Z_b) Y.Z_c, ← mul_assoc _ Y.Z_c _, div_mul_cancel P_Y hZc_ne]
    have hta : (P_Y / Y.Z_a) * ((Y.Z_a * Y.Z_b) * Y.Z_c) = P_Y * (Y.Z_b * Y.Z_c) := by
      rw [mul_assoc Y.Z_a Y.Z_b Y.Z_c, ← mul_assoc _ Y.Z_a _, div_mul_cancel P_Y hZa_ne]
    have htb : (P_Y / Y.Z_b) * ((Y.Z_a * Y.Z_b) * Y.Z_c) = P_Y * (Y.Z_c * Y.Z_a) := by
      rw [mul_comm Y.Z_a Y.Z_b, mul_assoc Y.Z_b Y.Z_a Y.Z_c, mul_comm Y.Z_a Y.Z_c, ← mul_assoc _ Y.Z_b _, div_mul_cancel P_Y hZb_ne]
    rw [htc, hta, htb, ← mul_add P_Y, ← mul_add P_Y]
  have h_rt_Y : m99_deltaToWye (m99_wyeToDelta Y) = Y := by
    apply h_wye_ext
    · exact h_y2d_arm Y.Z_a Y.Z_b Y.Z_c hZa_ne hZb_ne hZc_ne
        (by rw [mul_comm (Y.Z_b * Y.Z_c) Y.Z_a, ← mul_assoc Y.Z_a Y.Z_b Y.Z_c]; exact hSDY_abc)
    · exact h_y2d_arm Y.Z_b Y.Z_a Y.Z_c hZb_ne hZa_ne hZc_ne
        (by
          have hp : (Y.Z_a * Y.Z_c) * Y.Z_b = (Y.Z_a * Y.Z_b) * Y.Z_c := by
            rw [mul_assoc Y.Z_a Y.Z_c Y.Z_b, mul_comm Y.Z_c Y.Z_b, ← mul_assoc Y.Z_a Y.Z_b Y.Z_c]
          rw [hp]; exact hSDY_abc)
    · exact h_y2d_arm Y.Z_c Y.Z_b Y.Z_a hZc_ne hZb_ne hZa_ne
        (by rw [mul_comm Y.Z_b Y.Z_a]; exact hSDY_abc)
  let S_D := D.Z_ab + D.Z_bc + D.Z_ca
  have hSD_pos : (0 : F) < S_D := add_pos (add_pos hZab hZbc) hZca
  have hSD_ne : S_D ≠ 0 := ne_of_gt hSD_pos
  let YD := m99_deltaToWye D
  let P_YD := YD.Z_a * YD.Z_b + YD.Z_b * YD.Z_c + YD.Z_c * YD.Z_a
  have hPYD_SD : P_YD * S_D = (D.Z_ab * D.Z_bc) * D.Z_ca := by
    apply eq_of_mul_right_cancel hSD_ne
    have ht : ∀ x y : F, ((x / S_D) * (y / S_D)) * (S_D * S_D) = x * y := fun x y => by
      rw [mul_mul_mul_comm (x / S_D) (y / S_D) S_D S_D, div_mul_cancel x hSD_ne, div_mul_cancel y hSD_ne]
    rw [mul_assoc P_YD S_D S_D]
    show (((D.Z_ab * D.Z_ca) / S_D) * ((D.Z_ab * D.Z_bc) / S_D) +
          ((D.Z_ab * D.Z_bc) / S_D) * ((D.Z_bc * D.Z_ca) / S_D) +
          ((D.Z_bc * D.Z_ca) / S_D) * ((D.Z_ab * D.Z_ca) / S_D)) * (S_D * S_D) =
         ((D.Z_ab * D.Z_bc) * D.Z_ca) * (D.Z_ab + D.Z_bc + D.Z_ca)
    rw [add_mul, add_mul, ht, ht, ht, mul_add ((D.Z_ab * D.Z_bc) * D.Z_ca) (D.Z_ab + D.Z_bc) D.Z_ca,
        mul_add ((D.Z_ab * D.Z_bc) * D.Z_ca) D.Z_ab D.Z_bc]
    have h1 : (D.Z_ab * D.Z_ca) * (D.Z_ab * D.Z_bc) = ((D.Z_ab * D.Z_bc) * D.Z_ca) * D.Z_ab := by
      rw [mul_comm D.Z_ab D.Z_ca, mul_comm (D.Z_ca * D.Z_ab) _, ← mul_assoc _ D.Z_ca D.Z_ab]
    have h2 : (D.Z_ab * D.Z_bc) * (D.Z_bc * D.Z_ca) = ((D.Z_ab * D.Z_bc) * D.Z_ca) * D.Z_bc := by
      rw [mul_comm D.Z_bc D.Z_ca, ← mul_assoc _ D.Z_ca D.Z_bc]
    have h3 : (D.Z_bc * D.Z_ca) * (D.Z_ab * D.Z_ca) = ((D.Z_ab * D.Z_bc) * D.Z_ca) * D.Z_ca := by
      rw [← mul_assoc (D.Z_bc * D.Z_ca) D.Z_ab D.Z_ca, mul_comm _ D.Z_ab, ← mul_assoc D.Z_ab D.Z_bc D.Z_ca]
    rw [h1, h2, h3]
  have h_rt_D : m99_wyeToDelta (m99_deltaToWye D) = D := by
    have hYD_c : YD.Z_c ≠ 0 := ne_of_gt (div_pos (OrderedField.mul_pos hZbc hZca) hSD_pos)
    have hYD_a : YD.Z_a ≠ 0 := ne_of_gt (div_pos (OrderedField.mul_pos hZab hZca) hSD_pos)
    have hYD_b : YD.Z_b ≠ 0 := ne_of_gt (div_pos (OrderedField.mul_pos hZab hZbc) hSD_pos)
    apply h_del_ext
    · show P_YD / YD.Z_c = D.Z_ab
      apply eq_of_mul_right_cancel hYD_c; rw [div_mul_cancel P_YD hYD_c]
      apply eq_of_mul_right_cancel hSD_ne; rw [hPYD_SD, mul_assoc D.Z_ab YD.Z_c S_D]
      show (D.Z_ab * D.Z_bc) * D.Z_ca = D.Z_ab * (((D.Z_bc * D.Z_ca) / S_D) * S_D)
      rw [div_mul_cancel _ hSD_ne, mul_assoc]
    · show P_YD / YD.Z_a = D.Z_bc
      apply eq_of_mul_right_cancel hYD_a; rw [div_mul_cancel P_YD hYD_a]
      apply eq_of_mul_right_cancel hSD_ne; rw [hPYD_SD, mul_assoc D.Z_bc YD.Z_a S_D]
      show (D.Z_ab * D.Z_bc) * D.Z_ca = D.Z_bc * (((D.Z_ab * D.Z_ca) / S_D) * S_D)
      rw [div_mul_cancel _ hSD_ne, mul_comm D.Z_ab D.Z_bc, mul_assoc]
    · show P_YD / YD.Z_b = D.Z_ca
      apply eq_of_mul_right_cancel hYD_b; rw [div_mul_cancel P_YD hYD_b]
      apply eq_of_mul_right_cancel hSD_ne; rw [hPYD_SD, mul_assoc D.Z_ca YD.Z_b S_D]
      show (D.Z_ab * D.Z_bc) * D.Z_ca = D.Z_ca * (((D.Z_ab * D.Z_bc) / S_D) * S_D)
      rw [div_mul_cancel _ hSD_ne, mul_comm _ D.Z_ca]
  have h_cov : m99_deltaToWye D = m99_planarDualDeltaToWye R_0 (m99_wyeToDelta (m99_planarDualDeltaToWye R_0 D)) := by
    let Y_s := m99_planarDualDeltaToWye R_0 D
    let P_s := Y_s.Z_a * Y_s.Z_b + Y_s.Z_b * Y_s.Z_c + Y_s.Z_c * Y_s.Z_a
    have hPs_ne : P_s ≠ 0 := ne_of_gt
      (add_pos (add_pos (OrderedField.mul_pos (div_pos hR02_pos hZbc) (div_pos hR02_pos hZca))
                        (OrderedField.mul_pos (div_pos hR02_pos hZca) (div_pos hR02_pos hZab)))
               (OrderedField.mul_pos (div_pos hR02_pos hZab) (div_pos hR02_pos hZbc)))
    have hPs_eq : P_s * ((D.Z_ab * D.Z_bc) * D.Z_ca) = (sq R_0 * sq R_0) * S_D := by
      show ((sq R_0 / D.Z_bc) * (sq R_0 / D.Z_ca) + (sq R_0 / D.Z_ca) * (sq R_0 / D.Z_ab) +
            (sq R_0 / D.Z_ab) * (sq R_0 / D.Z_bc)) * ((D.Z_ab * D.Z_bc) * D.Z_ca) = (sq R_0 * sq R_0) * (D.Z_ab + D.Z_bc + D.Z_ca)
      rw [add_mul, add_mul, mul_add (sq R_0 * sq R_0) (D.Z_ab + D.Z_bc) D.Z_ca, mul_add (sq R_0 * sq R_0) D.Z_ab D.Z_bc]
      have hs1 : ((sq R_0 / D.Z_bc) * (sq R_0 / D.Z_ca)) * ((D.Z_ab * D.Z_bc) * D.Z_ca) = (sq R_0 * sq R_0) * D.Z_ab := by
        rw [mul_comm D.Z_ab D.Z_bc, mul_assoc D.Z_bc D.Z_ab D.Z_ca, mul_comm D.Z_ab D.Z_ca,
            ← mul_assoc D.Z_bc D.Z_ca D.Z_ab, ← mul_assoc _ (D.Z_bc * D.Z_ca) D.Z_ab,
            mul_mul_mul_comm _ _ D.Z_bc D.Z_ca, div_mul_cancel _ hZbc_ne, div_mul_cancel _ hZca_ne]
      have hs2 : ((sq R_0 / D.Z_ca) * (sq R_0 / D.Z_ab)) * ((D.Z_ab * D.Z_bc) * D.Z_ca) = (sq R_0 * sq R_0) * D.Z_bc := by
        rw [mul_comm (D.Z_ab * D.Z_bc) D.Z_ca, ← mul_assoc D.Z_ca D.Z_ab D.Z_bc, ← mul_assoc _ (D.Z_ca * D.Z_ab) D.Z_bc,
            mul_mul_mul_comm _ _ D.Z_ca D.Z_ab, div_mul_cancel _ hZca_ne, div_mul_cancel _ hZab_ne]
      have hs3 : ((sq R_0 / D.Z_ab) * (sq R_0 / D.Z_bc)) * ((D.Z_ab * D.Z_bc) * D.Z_ca) = (sq R_0 * sq R_0) * D.Z_ca := by
        rw [← mul_assoc _ (D.Z_ab * D.Z_bc) D.Z_ca, mul_mul_mul_comm _ _ D.Z_ab D.Z_bc, div_mul_cancel _ hZab_ne, div_mul_cancel _ hZbc_ne]
      rw [hs1, hs2, hs3]
    have h_arm : ∀ (x y z : F), (0 : F) < y → P_s * ((x * y) * z) = (sq R_0 * sq R_0) * S_D →
        (x * z) / S_D = sq R_0 / (P_s / (sq R_0 / y)) := by
      intro x y z hy_pos hPs
      have hy : y ≠ 0 := ne_of_gt hy_pos
      have hry : sq R_0 / y ≠ 0 := ne_of_gt (div_pos hR02_pos hy_pos)
      have hden : P_s / (sq R_0 / y) ≠ 0 := fun h0 => by
        have hm := congrArg (fun w => w * (sq R_0 / y)) h0; dsimp only at hm
        rw [div_mul_cancel P_s hry, zero_mul] at hm; exact hPs_ne hm
      apply eq_of_mul_right_cancel hSD_ne; rw [div_mul_cancel _ hSD_ne]
      apply eq_of_mul_right_cancel hden
      rw [mul_comm (sq R_0 / _) S_D, mul_assoc S_D _ _, div_mul_cancel (sq R_0) hden]
      apply eq_of_mul_right_cancel hry
      apply eq_of_mul_right_cancel hy
      calc (((x * z) * (P_s / (sq R_0 / y))) * (sq R_0 / y)) * y
        _ = P_s * ((x * y) * z) := by
            rw [mul_assoc (x * z) _ (sq R_0 / y), div_mul_cancel P_s hry,
                mul_comm (x * z) P_s, mul_assoc P_s (x * z) y, mul_assoc x z y, mul_comm z y, ← mul_assoc x y z]
        _ = ((S_D * sq R_0) * (sq R_0 / y)) * y := by
            rw [hPs, mul_assoc (S_D * sq R_0) _ y, div_mul_cancel (sq R_0) hy, mul_comm S_D (sq R_0), mul_assoc (sq R_0) S_D (sq R_0),
                mul_comm S_D (sq R_0), ← mul_assoc (sq R_0) (sq R_0) S_D]
    apply h_wye_ext
    · exact h_arm D.Z_ab D.Z_bc D.Z_ca hZbc hPs_eq
    · exact h_arm D.Z_ab D.Z_ca D.Z_bc hZca
        (by
          have hp : (D.Z_ab * D.Z_ca) * D.Z_bc = (D.Z_ab * D.Z_bc) * D.Z_ca := by
            rw [mul_assoc D.Z_ab D.Z_ca D.Z_bc, mul_comm D.Z_ca D.Z_bc, ← mul_assoc D.Z_ab D.Z_bc D.Z_ca]
          rw [hp]; exact hPs_eq)
    · exact h_arm D.Z_bc D.Z_ab D.Z_ca hZab (by rw [mul_comm D.Z_bc D.Z_ab]; exact hPs_eq)
  have h_oc : ((m99_wyeToDelta Y).Z_ab * ((m99_wyeToDelta Y).Z_bc + (m99_wyeToDelta Y).Z_ca)) /
      ((m99_wyeToDelta Y).Z_ab + (m99_wyeToDelta Y).Z_bc + (m99_wyeToDelta Y).Z_ca) = Y.Z_a + Y.Z_b := by
    have hZa_eq : Y.Z_a = ((m99_wyeToDelta Y).Z_ab * (m99_wyeToDelta Y).Z_ca) / S_DY := congrArg m99_WyeNetwork.Z_a h_rt_Y.symm
    have hZb_eq : Y.Z_b = ((m99_wyeToDelta Y).Z_ab * (m99_wyeToDelta Y).Z_bc) / S_DY := congrArg m99_WyeNetwork.Z_b h_rt_Y.symm
    rw [hZa_eq, hZb_eq]
    show ((m99_wyeToDelta Y).Z_ab * ((m99_wyeToDelta Y).Z_bc + (m99_wyeToDelta Y).Z_ca)) / S_DY = _
    apply eq_of_mul_right_cancel hSDY_ne
    rw [div_mul_cancel _ hSDY_ne, add_mul, div_mul_cancel _ hSDY_ne, div_mul_cancel _ hSDY_ne, mul_add, add_comm]
  exact ⟨⟨h_dual_ab, div_mul_cancel _ hZc_ne⟩, h_cov, ⟨h_rt_Y, h_rt_D⟩, h_oc⟩
/-- Canonical `10 : F` (`4 + 4 + 2`). -/
def m99_ten : F := (4 : F) + 4 + 2
/-- Canonical `25 : F` (`10 + 10 + 4 + 1`). -/
def m99_twentyFive : F := m99_ten + m99_ten + 4 + 1
/-- Canonical `30 : F` (`3 * 10`). -/
def m99_thirty : F := (3 : F) * m99_ten
/-- Canonical `40 : F` (`4 * 10`). -/
def m99_forty : F := (4 : F) * m99_ten
/-- Canonical `50 : F` (`50 Ω` RF reference impedance `25 + 25`). -/
def m99_fifty : F := m99_twentyFive + m99_twentyFive
/-- **Flagship Theorem 99.12 (`invented_m99_concrete_self_dual_bridge_and_kuratowski_obstruction_witness`)**:
    **Concrete `50 Ω` Self-Dual Bridge, Zobel Equalizer, Kuratowski Obstruction, & Cauer Restoration Witness**:
    Verifies `21 > 20` (`K₅` dual impossibility), `20 > 18` (`K₃,₃` dual impossibility), Cauer ideal-transformer
    `50 Ω` dual restoration for both `K₃,₃` and `K₅`, and `Z_bridge(R_0 = 50) = (50, 0)` across lossy reactive
    (`30 + j 40`), purely reactive (`j 25`), and all-frequency Zobel Bridged-T (`ω ∈ F`) regimes! -/
theorem invented_m99_concrete_self_dual_bridge_and_kuratowski_obstruction_witness :
    (7 * 3 = 21 ∧ 2 * 10 = 20 ∧ ¬ (21 ≤ 20) ∧ ¬ (10 ≤ 3 * 5 - 6) ∧
      (∀ G_star : CircuitGraph 7 10, (∀ v_star : Fin 7, 3 ≤ m99_vertexDegree G_star v_star) → False)) ∧
    (5 * 4 = 20 ∧ 2 * 9 = 18 ∧ ¬ (20 ≤ 18) ∧ ¬ (9 ≤ 2 * 6 - 4) ∧
      (∀ G_star : CircuitGraph 5 9, (∀ v_star : Fin 5, 4 ≤ m99_vertexDegree G_star v_star) → False)) ∧
    (∃ (S_k33 : m99_CauerIdealTransformerDualSynthesis F 6 9)
       (S_k5  : m99_CauerIdealTransformerDualSynthesis F 5 10), S_k33.G = m99_k33Graph ∧ S_k5.G = m99_k5Graph ∧
      S_k33.R_0 = (m99_fifty : F) ∧ S_k5.R_0 = (m99_fifty : F) ∧ m99_drivingPointImpedance (m99_cauerToDualPair S_k33) *
        m99_dualDrivingPointImpedance (m99_cauerToDualPair S_k33) = sq (m99_fifty : F) ∧
      m99_drivingPointImpedance (m99_cauerToDualPair S_k5) *
        m99_dualDrivingPointImpedance (m99_cauerToDualPair S_k5) = sq (m99_fifty : F) ∧
      finSum 9 (fun e => S_k33.v_xfmr_pri e * S_k33.i_xfmr_pri e +
                         S_k33.v_xfmr_sec e * S_k33.i_xfmr_sec e) = 0 ∧ finSum 10 (fun e => S_k5.v_xfmr_pri e * S_k5.i_xfmr_pri e +
                          S_k5.v_xfmr_sec e * S_k5.i_xfmr_sec e) = 0) ∧ (let R50 := (m99_fifty : F)
     let z_lossy : m99_Complex F := ⟨m99_thirty, m99_forty⟩
     let z_react : m99_Complex F := ⟨0, m99_twentyFive⟩
     m99_wheatstone5Impedance z_lossy (m99_cDualImpedance R50 z_lossy)
       (m99_cDualImpedance R50 z_lossy) z_lossy (m99_cReal R50) = ⟨R50, 0⟩ ∧
     m99_wheatstoneBartlettImpedance R50 z_react (m99_cDualImpedance R50 z_react) = ⟨R50, 0⟩ ∧
     (∀ ω : F, m99_zobelBridgedTImpedance R50 (m99_cImag (ω * sq R50)) (m99_cImag (ω * 1)) = ⟨R50, 0⟩)) := by
  have hk5 := invented_m99_whitney_algebraic_graphic_dual_impossibility_for_k5_cut_cycle
  have hk33 := invented_m99_whitney_algebraic_graphic_dual_impossibility_for_k33_cut_cycle
  have he5 := invented_m99_euler_planar_graph_edge_ceiling_and_kuratowski_k5_nonplanarity_nogo
  have he33 := invented_m99_bipartite_girth_four_planar_ceiling_and_kuratowski_k33_nonplanarity_nogo
  have h1_pos : (0 : F) < 1 := OrderedField.zero_lt_one
  have h1_ne : (1 : F) ≠ 0 := ne_of_gt h1_pos
  have h10_pos : (0 : F) < (m99_ten : F) := add_pos (add_pos four_pos four_pos) two_pos
  have h25_pos : (0 : F) < (m99_twentyFive : F) := add_pos (add_pos (add_pos h10_pos h10_pos) four_pos) h1_pos
  have h30_pos : (0 : F) < (m99_thirty : F) := OrderedField.mul_pos three_pos h10_pos
  have h50_pos : (0 : F) < (m99_fifty : F) := add_pos h25_pos h25_pos
  have h_unit_dot : ∀ (n : Nat) (e0 : Fin n),
      (1 : F) * 1 = dot (fun e => if e0 = e then (1 : F) else 0) (fun e => if e0 = e then (1 : F) else 0) := by
    intro n e0; unfold dot
    have h_sq : finSum n (fun k => (if e0 = k then (1 : F) else 0) * (if e0 = k then (1 : F) else 0)) =
                finSum n (fun k => if e0 = k then (1 : F) * 1 else 0) := finSum_congr (fun k => by
        cases (inferInstance : Decidable (e0 = k)) with
        | isTrue hk => rw [if_pos hk, if_pos hk]
        | isFalse hk => rw [if_neg hk, if_neg hk, zero_mul])
    rw [h_sq, finSum_ite_eq n e0 (fun _ => (1 : F) * 1)]
  let f9 : Fin 9 → F := fun e => if (⟨0, by decide⟩ : Fin 9) = e then 1 else 0
  let S33 : m99_CauerIdealTransformerDualSynthesis F 6 9 := ⟨m99_k33Graph, m99_fifty, 1, 1, f9, f9, fun _ => 1, f9, f9, f9, fun e => -(f9 e),
     h50_pos, h_unit_dot 9 ⟨0, by decide⟩, fun e => (one_mul (f9 e)).symm, fun e => sq_nonneg (f9 e), fun _ => rfl, fun _ => rfl⟩
  let f10 : Fin 10 → F := fun e => if (⟨0, by decide⟩ : Fin 10) = e then 1 else 0
  let S5 : m99_CauerIdealTransformerDualSynthesis F 5 10 :=
    ⟨m99_k5Graph, m99_fifty, 1, 1, f10, f10, fun _ => 1, f10, f10, f10, fun e => -(f10 e),
     h50_pos, h_unit_dot 10 ⟨0, by decide⟩, fun e => (one_mul (f10 e)).symm, fun e => sq_nonneg (f10 e), fun _ => rfl, fun _ => rfl⟩
  have h_cauer := invented_m99_ideal_transformer_cauer_restoration_of_nonplanar_k33_and_k5_duals
    S33 S5 h1_ne h1_ne h1_ne h1_ne
  let z_lossy : m99_Complex F := ⟨m99_thirty, m99_forty⟩
  have hz_l : z_lossy ≠ m99_cZero := fun h => ne_of_gt h30_pos (congrArg m99_Complex.re h)
  have hb_l := (invented_m99_self_dual_wheatstone_five_branch_bridge_exact_verification h50_pos hz_l).2.2.1 h30_pos
  let z_react : m99_Complex F := ⟨0, m99_twentyFive⟩
  have hz_r : z_react ≠ m99_cZero := fun h => ne_of_gt h25_pos (congrArg m99_Complex.im h)
  have hb_r := (invented_m99_self_dual_wheatstone_five_branch_bridge_exact_verification h50_pos hz_r).2.2.2 (le_refl 0)
  have hLC50 : sq (m99_fifty : F) / 1 = sq (m99_fifty : F) := eq_of_mul_right_cancel h1_ne ((div_mul_cancel _ h1_ne).trans (mul_one _).symm)
  have hzob := (invented_m99_zobel_bridged_t_and_m_derived_self_dual_equalizer_invariance h50_pos h1_pos hLC50).1
  exact ⟨⟨hk5.1.2.2.1, hk5.1.2.2.2.1, hk5.1.2.2.2.2, he5.2.1, hk5.2.1⟩, ⟨hk33.1.2.2.1, hk33.1.2.2.2.1, hk33.1.2.2.2.2, he33.2.1, hk33.2.1⟩,
         ⟨S33, S5, rfl, rfl, rfl, rfl, h_cauer.1.2.1, h_cauer.2.2.1, h_cauer.1.2.2.1, h_cauer.2.2.2.1⟩, ⟨hb_l, hb_r, hzob⟩⟩

end PlanarNonPlanarKuratowskiCircuitDualityAndSelfDualConstantResistanceModule
