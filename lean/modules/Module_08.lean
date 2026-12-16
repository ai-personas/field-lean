/-! ## Module 8: Nernst-Planck / Shockley Drift-Diffusion Diodes (Zero Energy Postulate) -/

section ShockleyDiodeModule

variable {F : Type u} [OrderedField F]

instance : OfNat F (nat_lit 3) where
  ofNat := (OrderedField.one + OrderedField.one) + OrderedField.one

theorem three_pos : (0 : F) < 3 :=
  add_pos two_pos OrderedField.zero_lt_one

theorem four_ne_zero : (4 : F) ≠ 0 :=
  ne_of_gt four_pos

theorem lt_of_sub_pos {a b : F} (h : (0 : F) < b - a) : a < b := by
  have h1 := OrderedField.add_lt_add_left h a
  rw [add_zero, add_comm a (b - a), sub_add_cancel] at h1
  exact h1

theorem sub_pos_of_lt {a b : F} (h : a < b) : (0 : F) < b - a := by
  have h1 := OrderedField.add_lt_add_left h (-a)
  rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h1
  exact h1

theorem mul_lt_mul_of_pos_left {a b c : F} (hab : a < b) (hc : (0 : F) < c) :
    c * a < c * b := by
  have hdiff : (0 : F) < c * (b - a) := OrderedField.mul_pos hc (sub_pos_of_lt hab)
  rw [mul_sub] at hdiff
  exact lt_of_sub_pos hdiff

theorem mul_lt_mul_of_pos_right {a b c : F} (hab : a < b) (hc : (0 : F) < c) :
    a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_lt_mul_of_pos_left hab hc

/-- Operational experimental definition of a p-n junction drift-diffusion diode:
    1. Thermal equilibrium detailed balance: zero net current at zero voltage (`i_D 0 = 0`),
    2. Strict monotonicity of carrier injection with forward bias (`v1 < v2 → i_D v1 < i_D v2`). -/
structure IsDriftDiffusionDiode (i_D : F → F) : Prop where
  zero_bias   : i_D 0 = 0
  strict_mono : ∀ v1 v2 : F, v1 < v2 → i_D v1 < i_D v2

/-- **Theorem 8.1 (`diode_strict_pos_power`)**:
    Any drift-diffusion diode strictly dissipates positive electrical power (`0 < v * i_D v`)
    for every non-zero forward OR reverse bias `v ≠ 0`! -/
theorem diode_strict_pos_power {i_D : F → F} (hd : IsDriftDiffusionDiode i_D)
    {v : F} (hv : v ≠ 0) :
    (0 : F) < v * i_D v := by
  cases OrderedField.lt_trichotomy 0 v with
  | inl hpos =>
    have hi : (0 : F) < i_D v := by
      rw [← hd.zero_bias]
      exact hd.strict_mono 0 v hpos
    exact OrderedField.mul_pos hpos hi
  | inr hrest =>
    cases hrest with
    | inl heq => exact False.elim (hv heq.symm)
    | inr hneg =>
      have hi_neg : i_D v < 0 := by
        rw [← hd.zero_bias]
        exact hd.strict_mono v 0 hneg
      have h1 : (0 : F) < -v := neg_pos_of_neg hneg
      have h2 : (0 : F) < -(i_D v) := neg_pos_of_neg hi_neg
      have hm : (0 : F) < (-v) * (-(i_D v)) := OrderedField.mul_pos h1 h2
      rw [neg_mul_neg] at hm
      exact hm

/-- **Theorem 8.2 (`diode_nonneg_power`)**:
    For all biases `v : F`, `0 ≤ v * i_D v`. -/
theorem diode_nonneg_power {i_D : F → F} (hd : IsDriftDiffusionDiode i_D) (v : F) :
    (0 : F) ≤ v * i_D v := by
  cases OrderedField.lt_trichotomy v 0 with
  | inl hlt =>
    have hne : v ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
    exact le_of_lt (diode_strict_pos_power hd hne)
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq, zero_mul]
      exact le_refl 0
    | inr hgt =>
      exact le_of_lt (diode_strict_pos_power hd (ne_of_gt hgt))

/-- Operational Boltzmann exponential axioms (`exp 0 = 1` and strict monotonicity). -/
structure BoltzmannExpLaw (exp : F → F) : Prop where
  exp_zero    : exp 0 = 1
  strict_mono : ∀ x y : F, x < y → exp x < exp y

def shockleyCurrent (Is vt_inv : F) (exp : F → F) (v : F) : F :=
  Is * (exp (v * vt_inv) - 1)

/-- **Theorem 8.3 (`shockley_is_drift_diffusion_diode`)**:
    Shockley's p-n junction law `i_D(v) = Is * (exp(v / (η V_T)) - 1)` with `Is > 0` and
    `(η V_T)⁻¹ > 0` satisfies `IsDriftDiffusionDiode` and hence strictly dissipates for `v ≠ 0`. -/
theorem shockley_is_drift_diffusion_diode {Is vt_inv : F} {exp : F → F}
    (hIs : (0 : F) < Is) (hvt : (0 : F) < vt_inv) (hexp : BoltzmannExpLaw exp) :
    IsDriftDiffusionDiode (shockleyCurrent Is vt_inv exp) := by
  refine ⟨?_, ?_⟩
  · unfold shockleyCurrent
    rw [zero_mul, hexp.exp_zero, sub_self, mul_zero]
  · intro v1 v2 hlt
    unfold shockleyCurrent
    have hx : v1 * vt_inv < v2 * vt_inv := mul_lt_mul_of_pos_right hlt hvt
    have he : exp (v1 * vt_inv) < exp (v2 * vt_inv) := hexp.strict_mono _ _ hx
    have hsub : exp (v1 * vt_inv) - 1 < exp (v2 * vt_inv) - 1 := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_comm (exp (v1 * vt_inv)) (-1),
          add_comm (exp (v2 * vt_inv)) (-1)]
      exact OrderedField.add_lt_add_left he (-1)
    exact mul_lt_mul_of_pos_left hsub hIs

end ShockleyDiodeModule
