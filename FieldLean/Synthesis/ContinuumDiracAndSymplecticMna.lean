import FieldLean.Analysis.ThermodynamicBounds
import FieldLean.Analysis.NonlinearMnaOde
import FieldLean.Synthesis.UniversalCoreBridge

set_option autoImplicit false

/-!
# Weil-Jet Divider Drift, Continuum `CauchyReal` RC Decay, Symplectic MNA & Courant–Dirac Two-Ports

Zero-axiom (`0` axioms) cross-domain synthesis uniting second-order Weil-jet homographic thermal
drift cancellation, constructive `CauchyReal` RC relaxation, symmetric-matrix implicit-midpoint MNA
Dahlquist G-stability, and symplectic two-port Courant–Dirac power conservation:

1. **Second-Order Weil-Jet Homographic Divider Sensitivity & Common-Mode Thermal-Drift Invariance**:
   - `weil_jet2_reciprocal_quotient_sensitivity`
   - `homographic_divider_jet2_differential_sensitivity`
   - `homographic_divider_jet2_common_drift_invariance`
2. **Constructive `CauchyReal` Reciprocal Exponential-Logarithm & Continuum RC Comparator Window**:
   - `realExp_neg_lnPos_inv`
   - `realExp_neg_lnPos_two_half`
   - `rc_normalized_decay_at_ln_ratio`
3. **Symmetric-Matrix MNA Implicit-Midpoint Symplectic Balance, A-Stability & Dahlquist G-Stability**:
   - `mnaSymMat_quadForm_midpoint_polarization`
   - `linearMnaMidpoint_symplectic_energy_balance`
   - `linearMnaMidpoint_unconditional_passivity_and_g_stability`
4. **Symplectic Two-Port Courant–Dirac Structures, Tellegen Gyrator Duality & Continuum Balance**:
   - `uDirac_transformer_and_gyrator_isotropic`
   - `uDirac_cascade_and_parallel_preserve_isotropy`
   - `uDirac_symplectic_twoport_interconnection_conservation`
   - `uDirac_nonOrderedField_and_continuum_twoport_balance`
-/

namespace AxiomaticCircuits

open FieldLean.Core

/-! ## Part 1: Second-Order Weil-Jet Homographic Divider Sensitivity & Common-Mode Drift Invariance -/

section WeilJetHomographicDividerTheory

universe u

/-- Constant scalar embedding `c ↦ ⟨c, 0, 0⟩` into `FieldLean.Core.UJet2 F`. -/
def weil_jet2_const {F : Type u} [NonOrderedField F] (c : F) : FieldLean.Core.UJet2 F :=
  ⟨c, 0, 0⟩

/-- Multiplicative identity `1 = ⟨1, 0, 0⟩` in `FieldLean.Core.UJet2 F`. -/
def weil_jet2_one {F : Type u} [NonOrderedField F] : FieldLean.Core.UJet2 F :=
  ⟨1, 0, 0⟩

/-- Componentwise addition in `FieldLean.Core.UJet2 F` (`F[ε]/(ε³)`). -/
def weil_jet2_add {F : Type u} [NonOrderedField F]
    (x y : FieldLean.Core.UJet2 F) : FieldLean.Core.UJet2 F :=
  ⟨x.val + y.val, x.d1 + y.d1, x.d2 + y.d2⟩

/-- Truncated Cauchy product `(x₀ + x₁ε + x₂ε²)(y₀ + y₁ε + y₂ε²) mod ε³` in `FieldLean.Core.UJet2 F`. -/
def weil_jet2_mul {F : Type u} [NonOrderedField F]
    (x y : FieldLean.Core.UJet2 F) : FieldLean.Core.UJet2 F :=
  ⟨x.val * y.val,
   x.val * y.d1 + x.d1 * y.val,
   (x.val * y.d2 + x.d1 * y.d1) + x.d2 * y.val⟩

/-- Local-ring unit reciprocal `(y₀ + y₁ε + y₂ε²)⁻¹` for `y.val ≠ 0` in `FieldLean.Core.UJet2 F`. -/
def weil_jet2_inv {F : Type u} [NonOrderedField F]
    (y : FieldLean.Core.UJet2 F) : FieldLean.Core.UJet2 F :=
  ⟨(1 : F) / y.val,
   (-y.d1) / sq y.val,
   (sq y.d1 - y.val * y.d2) / (y.val * sq y.val)⟩

/-- Second-order Weil-jet quotient `x / y = x * y⁻¹` in `FieldLean.Core.UJet2 F`. -/
def weil_jet2_div {F : Type u} [NonOrderedField F]
    (x y : FieldLean.Core.UJet2 F) : FieldLean.Core.UJet2 F :=
  weil_jet2_mul x (weil_jet2_inv y)

/-- Second-order Weil-jet prolongation of the homographic regulator feedback divider
    `V_out(V_ref, R_t, R_b) = V_ref * (1 + R_t / R_b)` on `FieldLean.Core.UJet2 F`. -/
def homographic_divider_jet2 {F : Type u} [NonOrderedField F]
    (v_ref r_top r_bot : FieldLean.Core.UJet2 F) : FieldLean.Core.UJet2 F :=
  weil_jet2_mul v_ref (weil_jet2_add weil_jet2_one (weil_jet2_div r_top r_bot))

private theorem weil_jet2_mul_comm {F : Type u} [NonOrderedField F]
    (x y : FieldLean.Core.UJet2 F) :
    weil_jet2_mul x y = weil_jet2_mul y x := by
  let R := nonOrderedFieldToUCommRing F
  cases x with | mk x0 x1 x2 =>
  cases y with | mk y0 y1 y2 =>
  apply FieldLean.Core.UJet2.ext
  · change x0 * y0 = y0 * x0; u_ring R [x0, y0] x0 * y0 = y0 * x0
  · change x0 * y1 + x1 * y0 = y0 * x1 + y1 * x0
    u_ring R [x0, x1, y0, y1] x0 * y1 + x1 * y0 = y0 * x1 + y1 * x0
  · change (x0 * y2 + x1 * y1) + x2 * y0 = (y0 * x2 + y1 * x1) + y2 * x0
    u_ring R [x0, x1, x2, y0, y1, y2]
      (x0 * y2 + x1 * y1) + x2 * y0 = (y0 * x2 + y1 * x1) + y2 * x0

private theorem weil_jet2_mul_assoc {F : Type u} [NonOrderedField F]
    (x y z : FieldLean.Core.UJet2 F) :
    weil_jet2_mul (weil_jet2_mul x y) z = weil_jet2_mul x (weil_jet2_mul y z) := by
  let R := nonOrderedFieldToUCommRing F
  cases x with | mk x0 x1 x2 =>
  cases y with | mk y0 y1 y2 =>
  cases z with | mk z0 z1 z2 =>
  apply FieldLean.Core.UJet2.ext
  · change (x0 * y0) * z0 = x0 * (y0 * z0)
    u_ring R [x0, y0, z0] (x0 * y0) * z0 = x0 * (y0 * z0)
  · change (x0 * y0) * z1 + (x0 * y1 + x1 * y0) * z0 =
      x0 * (y0 * z1 + y1 * z0) + x1 * (y0 * z0)
    u_ring R [x0, x1, y0, y1, z0, z1]
      (x0 * y0) * z1 + (x0 * y1 + x1 * y0) * z0 =
      x0 * (y0 * z1 + y1 * z0) + x1 * (y0 * z0)
  · change ((x0 * y0) * z2 + (x0 * y1 + x1 * y0) * z1) + ((x0 * y2 + x1 * y1) + x2 * y0) * z0 =
      (x0 * ((y0 * z2 + y1 * z1) + y2 * z0) + x1 * (y0 * z1 + y1 * z0)) + x2 * (y0 * z0)
    u_ring R [x0, x1, x2, y0, y1, y2, z0, z1, z2]
      ((x0 * y0) * z2 + (x0 * y1 + x1 * y0) * z1) + ((x0 * y2 + x1 * y1) + x2 * y0) * z0 =
      (x0 * ((y0 * z2 + y1 * z1) + y2 * z0) + x1 * (y0 * z1 + y1 * z0)) + x2 * (y0 * z0)

private theorem weil_jet2_mul_one {F : Type u} [NonOrderedField F]
    (x : FieldLean.Core.UJet2 F) :
    weil_jet2_mul x weil_jet2_one = x := by
  let R := nonOrderedFieldToUCommRing F
  cases x with | mk x0 x1 x2 =>
  apply FieldLean.Core.UJet2.ext
  · change x0 * 1 = x0; u_ring R [x0] x0 * 1 = x0
  · change x0 * 0 + x1 * 1 = x1; u_ring R [x0, x1] x0 * 0 + x1 * 1 = x1
  · change (x0 * 0 + x1 * 0) + x2 * 1 = x2
    u_ring R [x0, x1, x2] (x0 * 0 + x1 * 0) + x2 * 1 = x2

/-- Exact second-order Weil-jet local-ring reciprocal law, Wronskian quotient sensitivity expansion,
    and common-unit factor cancellation in `FieldLean.Core.UJet2 F`. -/
theorem weil_jet2_reciprocal_quotient_sensitivity
    {F : Type u} [NonOrderedField F]
    (x y : FieldLean.Core.UJet2 F) (hy : y.val ≠ 0) :
    weil_jet2_mul y (weil_jet2_inv y) = weil_jet2_one ∧
    weil_jet2_mul (weil_jet2_inv y) y = weil_jet2_one ∧
    (weil_jet2_div x y).val = x.val / y.val ∧
    (weil_jet2_div x y).d1 = (x.d1 * y.val - x.val * y.d1) / sq y.val ∧
    (weil_jet2_div x y).d2 =
      (y.val * (x.d2 * y.val - x.val * y.d2) - y.d1 * (x.d1 * y.val - x.val * y.d1)) /
        (y.val * sq y.val) ∧
    (∀ u : FieldLean.Core.UJet2 F, u.val ≠ 0 →
      weil_jet2_div (weil_jet2_mul x u) (weil_jet2_mul y u) = weil_jet2_div x y) := by
  let R := nonOrderedFieldToUCommRing F
  have hsq : sq y.val ≠ 0 := NonOrderedField.mul_ne_zero hy hy
  have hcube : y.val * sq y.val ≠ 0 := NonOrderedField.mul_ne_zero hy hsq
  have h_inv_r : ∀ (w : FieldLean.Core.UJet2 F), w.val ≠ 0 →
      weil_jet2_mul w (weil_jet2_inv w) = weil_jet2_one := by
    intro w hw
    let w0 := w.val; let w1 := w.d1; let w2 := w.d2
    have hw_sq : sq w0 ≠ 0 := NonOrderedField.mul_ne_zero hw hw
    have hw_cube : w0 * sq w0 ≠ 0 := NonOrderedField.mul_ne_zero hw hw_sq
    let z0 : F := (1 : F) / w0
    let z1 : F := (-w1) / sq w0
    let z2 : F := (sq w1 - w0 * w2) / (w0 * sq w0)
    have hz0 : w0 * z0 = 1 := NonOrderedField.mul_div_cancel_left 1 hw
    have hz1 : (w0 * w0) * z1 = -w1 := NonOrderedField.mul_div_cancel_left (-w1) hw_sq
    have hz2 : (w0 * (w0 * w0)) * z2 = w1 * w1 - w0 * w2 :=
      NonOrderedField.mul_div_cancel_left (sq w1 - w0 * w2) hw_cube
    apply FieldLean.Core.UJet2.ext
    · exact hz0
    · change w0 * z1 + w1 * z0 = 0
      apply NonOrderedField.eq_of_mul_left_cancel hw_sq
      change (w0 * w0) * (w0 * z1 + w1 * z0) = (w0 * w0) * 0
      have h1 : (w0 * w0) * (w0 * z1 + w1 * z0) =
          w0 * ((w0 * w0) * z1) + (w0 * w1) * (w0 * z0) := by
        u_ring R [w0, w1, z0, z1]
          (w0 * w0) * (w0 * z1 + w1 * z0) = w0 * ((w0 * w0) * z1) + (w0 * w1) * (w0 * z0)
      rw [h1, hz1, hz0]
      u_ring R [w0, w1] w0 * (-w1) + (w0 * w1) * 1 = (w0 * w0) * 0
    · change (w0 * z2 + w1 * z1) + w2 * z0 = 0
      apply NonOrderedField.eq_of_mul_left_cancel hw_cube
      change (w0 * (w0 * w0)) * ((w0 * z2 + w1 * z1) + w2 * z0) = (w0 * (w0 * w0)) * 0
      have h2 : (w0 * (w0 * w0)) * ((w0 * z2 + w1 * z1) + w2 * z0) =
          w0 * ((w0 * (w0 * w0)) * z2) + (w0 * w1) * ((w0 * w0) * z1) +
          ((w0 * w0) * w2) * (w0 * z0) := by
        u_ring R [w0, w1, w2, z0, z1, z2]
          (w0 * (w0 * w0)) * ((w0 * z2 + w1 * z1) + w2 * z0) =
          w0 * ((w0 * (w0 * w0)) * z2) + (w0 * w1) * ((w0 * w0) * z1) +
          ((w0 * w0) * w2) * (w0 * z0)
      rw [h2, hz2, hz1, hz0]
      u_ring R [w0, w1, w2]
        w0 * (w1 * w1 - w0 * w2) + (w0 * w1) * (-w1) + ((w0 * w0) * w2) * 1 =
        (w0 * (w0 * w0)) * 0
  have hy_r : weil_jet2_mul y (weil_jet2_inv y) = weil_jet2_one := h_inv_r y hy
  have hy_l : weil_jet2_mul (weil_jet2_inv y) y = weil_jet2_one := by
    rw [weil_jet2_mul_comm]; exact hy_r
  let x0 := x.val; let x1 := x.d1; let x2 := x.d2
  let y0 := y.val; let y1 := y.d1; let y2 := y.d2
  let z0 : F := (1 : F) / y0
  let z1 : F := (-y1) / sq y0
  let z2 : F := (sq y1 - y0 * y2) / (y0 * sq y0)
  have hz0 : y0 * z0 = 1 := NonOrderedField.mul_div_cancel_left 1 hy
  have hz1 : (y0 * y0) * z1 = -y1 := NonOrderedField.mul_div_cancel_left (-y1) hsq
  have hz2 : (y0 * (y0 * y0)) * z2 = y1 * y1 - y0 * y2 :=
    NonOrderedField.mul_div_cancel_left (sq y1 - y0 * y2) hcube
  have h_q0 : (weil_jet2_div x y).val = x0 / y0 := by
    change x0 * z0 = x0 / y0
    apply (NonOrderedField.eq_div_iff_mul_eq hy).mpr
    have h : y0 * (x0 * z0) = x0 * (y0 * z0) := by u_ring R [x0, y0, z0] y0 * (x0 * z0) = x0 * (y0 * z0)
    rw [h, hz0]; u_ring R [x0] x0 * 1 = x0
  have h_q1 : (weil_jet2_div x y).d1 = (x1 * y0 - x0 * y1) / sq y0 := by
    change x0 * z1 + x1 * z0 = (x1 * y0 - x0 * y1) / sq y0
    apply (NonOrderedField.eq_div_iff_mul_eq hsq).mpr
    change (y0 * y0) * (x0 * z1 + x1 * z0) = x1 * y0 - x0 * y1
    have h : (y0 * y0) * (x0 * z1 + x1 * z0) =
        x0 * ((y0 * y0) * z1) + (x1 * y0) * (y0 * z0) := by
      u_ring R [x0, x1, y0, z0, z1]
        (y0 * y0) * (x0 * z1 + x1 * z0) = x0 * ((y0 * y0) * z1) + (x1 * y0) * (y0 * z0)
    rw [h, hz1, hz0]; u_ring R [x0, x1, y0, y1] x0 * (-y1) + (x1 * y0) * 1 = x1 * y0 - x0 * y1
  have h_q2 : (weil_jet2_div x y).d2 =
      (y0 * (x2 * y0 - x0 * y2) - y1 * (x1 * y0 - x0 * y1)) / (y0 * sq y0) := by
    change (x0 * z2 + x1 * z1) + x2 * z0 =
      (y0 * (x2 * y0 - x0 * y2) - y1 * (x1 * y0 - x0 * y1)) / (y0 * sq y0)
    apply (NonOrderedField.eq_div_iff_mul_eq hcube).mpr
    change (y0 * (y0 * y0)) * ((x0 * z2 + x1 * z1) + x2 * z0) =
      y0 * (x2 * y0 - x0 * y2) - y1 * (x1 * y0 - x0 * y1)
    have h : (y0 * (y0 * y0)) * ((x0 * z2 + x1 * z1) + x2 * z0) =
        x0 * ((y0 * (y0 * y0)) * z2) + (x1 * y0) * ((y0 * y0) * z1) +
        (x2 * (y0 * y0)) * (y0 * z0) := by
      u_ring R [x0, x1, x2, y0, z0, z1, z2]
        (y0 * (y0 * y0)) * ((x0 * z2 + x1 * z1) + x2 * z0) =
        x0 * ((y0 * (y0 * y0)) * z2) + (x1 * y0) * ((y0 * y0) * z1) +
        (x2 * (y0 * y0)) * (y0 * z0)
    rw [h, hz2, hz1, hz0]
    u_ring R [x0, x1, x2, y0, y1, y2]
      x0 * (y1 * y1 - y0 * y2) + (x1 * y0) * (-y1) + (x2 * (y0 * y0)) * 1 =
      y0 * (x2 * y0 - x0 * y2) - y1 * (x1 * y0 - x0 * y1)
  refine ⟨hy_r, hy_l, h_q0, h_q1, h_q2, ?_⟩
  intro u hu
  have hyu : (weil_jet2_mul y u).val ≠ 0 := NonOrderedField.mul_ne_zero hy hu
  have hyu_r : weil_jet2_mul (weil_jet2_mul y u) (weil_jet2_inv (weil_jet2_mul y u)) = weil_jet2_one :=
    h_inv_r (weil_jet2_mul y u) hyu
  have hyu_l : weil_jet2_mul (weil_jet2_inv (weil_jet2_mul y u)) (weil_jet2_mul y u) = weil_jet2_one := by
    rw [weil_jet2_mul_comm]; exact hyu_r
  have h_prod :
      weil_jet2_mul (weil_jet2_div (weil_jet2_mul x u) (weil_jet2_mul y u)) (weil_jet2_mul y u) =
      weil_jet2_mul (weil_jet2_div x y) (weil_jet2_mul y u) := by
    calc weil_jet2_mul (weil_jet2_div (weil_jet2_mul x u) (weil_jet2_mul y u)) (weil_jet2_mul y u)
      _ = weil_jet2_mul (weil_jet2_mul x u)
            (weil_jet2_mul (weil_jet2_inv (weil_jet2_mul y u)) (weil_jet2_mul y u)) :=
        weil_jet2_mul_assoc _ _ _
      _ = weil_jet2_mul (weil_jet2_mul x u) weil_jet2_one := by rw [hyu_l]
      _ = weil_jet2_mul x u := weil_jet2_mul_one _
      _ = weil_jet2_mul (weil_jet2_mul x weil_jet2_one) u := by rw [weil_jet2_mul_one]
      _ = weil_jet2_mul (weil_jet2_mul x (weil_jet2_mul (weil_jet2_inv y) y)) u := by rw [hy_l]
      _ = weil_jet2_mul (weil_jet2_mul (weil_jet2_div x y) y) u := by
        rw [← weil_jet2_mul_assoc x (weil_jet2_inv y) y]; rfl
      _ = weil_jet2_mul (weil_jet2_div x y) (weil_jet2_mul y u) :=
        weil_jet2_mul_assoc _ _ _
  calc weil_jet2_div (weil_jet2_mul x u) (weil_jet2_mul y u)
    _ = weil_jet2_mul (weil_jet2_div (weil_jet2_mul x u) (weil_jet2_mul y u)) weil_jet2_one :=
      (weil_jet2_mul_one _).symm
    _ = weil_jet2_mul (weil_jet2_div (weil_jet2_mul x u) (weil_jet2_mul y u))
          (weil_jet2_mul (weil_jet2_mul y u) (weil_jet2_inv (weil_jet2_mul y u))) := by rw [hyu_r]
    _ = weil_jet2_mul
          (weil_jet2_mul (weil_jet2_div (weil_jet2_mul x u) (weil_jet2_mul y u)) (weil_jet2_mul y u))
          (weil_jet2_inv (weil_jet2_mul y u)) := (weil_jet2_mul_assoc _ _ _).symm
    _ = weil_jet2_mul
          (weil_jet2_mul (weil_jet2_div x y) (weil_jet2_mul y u))
          (weil_jet2_inv (weil_jet2_mul y u)) := by rw [h_prod]
    _ = weil_jet2_mul (weil_jet2_div x y)
          (weil_jet2_mul (weil_jet2_mul y u) (weil_jet2_inv (weil_jet2_mul y u))) :=
      weil_jet2_mul_assoc _ _ _
    _ = weil_jet2_mul (weil_jet2_div x y) weil_jet2_one := by rw [hyu_r]
    _ = weil_jet2_div x y := weil_jet2_mul_one _

/-- Exact zeroth-, first-, and second-order differential sensitivity of the homographic
    regulator feedback divider `V_out(R_t, R_b) = V_ref * (1 + R_t / R_b)` on `FieldLean.Core.UJet2 F`. -/
theorem homographic_divider_jet2_differential_sensitivity
    {F : Type u} [NonOrderedField F]
    (v_ref : F) (r_top r_bot : FieldLean.Core.UJet2 F) (hr_bot : r_bot.val ≠ 0) :
    let v_out := homographic_divider_jet2 (weil_jet2_const v_ref) r_top r_bot
    v_out.val = v_ref * (1 + r_top.val / r_bot.val) ∧
    v_out.val = (v_ref * (r_top.val + r_bot.val)) / r_bot.val ∧
    v_out.d1 = (v_ref * (r_top.d1 * r_bot.val - r_top.val * r_bot.d1)) / sq r_bot.val ∧
    v_out.d2 =
      (v_ref * (r_bot.val * (r_top.d2 * r_bot.val - r_top.val * r_bot.d2) -
        r_bot.d1 * (r_top.d1 * r_bot.val - r_top.val * r_bot.d1))) /
        (r_bot.val * sq r_bot.val) := by
  let R := nonOrderedFieldToUCommRing F
  have hq := weil_jet2_reciprocal_quotient_sensitivity r_top r_bot hr_bot
  let q := weil_jet2_div r_top r_bot
  have hsq : sq r_bot.val ≠ 0 := NonOrderedField.mul_ne_zero hr_bot hr_bot
  have hcube : r_bot.val * sq r_bot.val ≠ 0 := NonOrderedField.mul_ne_zero hr_bot hsq
  have h_val1 : (homographic_divider_jet2 (weil_jet2_const v_ref) r_top r_bot).val =
      v_ref * (1 + r_top.val / r_bot.val) := by
    change v_ref * (1 + q.val) = v_ref * (1 + r_top.val / r_bot.val)
    rw [hq.2.2.1]
  have h_val2 : (homographic_divider_jet2 (weil_jet2_const v_ref) r_top r_bot).val =
      (v_ref * (r_top.val + r_bot.val)) / r_bot.val := by
    rw [h_val1]
    apply (NonOrderedField.eq_div_iff_mul_eq hr_bot).mpr
    let rt0 := r_top.val; let rb0 := r_bot.val; let ratio := rt0 / rb0
    have h_ratio : rb0 * ratio = rt0 := NonOrderedField.mul_div_cancel_left rt0 hr_bot
    have h_alg : rb0 * (v_ref * (1 + ratio)) = v_ref * ((rb0 * ratio) + rb0) := by
      u_ring R [rb0, v_ref, ratio] rb0 * (v_ref * (1 + ratio)) = v_ref * ((rb0 * ratio) + rb0)
    rw [h_alg, h_ratio]
  have h_d1 : (homographic_divider_jet2 (weil_jet2_const v_ref) r_top r_bot).d1 =
      (v_ref * (r_top.d1 * r_bot.val - r_top.val * r_bot.d1)) / sq r_bot.val := by
    change v_ref * (0 + q.d1) + 0 * (1 + q.val) =
      (v_ref * (r_top.d1 * r_bot.val - r_top.val * r_bot.d1)) / sq r_bot.val
    apply (NonOrderedField.eq_div_iff_mul_eq hsq).mpr
    let rb0 := r_bot.val; let q0 := q.val; let q1 := q.d1
    have hq1_mul : (rb0 * rb0) * q1 = r_top.d1 * r_bot.val - r_top.val * r_bot.d1 := by
      change sq r_bot.val * q.d1 = _
      rw [hq.2.2.2.1]; exact NonOrderedField.mul_div_cancel_left _ hsq
    have h_alg : (rb0 * rb0) * (v_ref * (0 + q1) + 0 * (1 + q0)) = v_ref * ((rb0 * rb0) * q1) := by
      u_ring R [rb0, v_ref, q0, q1]
        (rb0 * rb0) * (v_ref * (0 + q1) + 0 * (1 + q0)) = v_ref * ((rb0 * rb0) * q1)
    change (rb0 * rb0) * (v_ref * (0 + q1) + 0 * (1 + q0)) = _
    rw [h_alg, hq1_mul]
  have h_d2 : (homographic_divider_jet2 (weil_jet2_const v_ref) r_top r_bot).d2 =
      (v_ref * (r_bot.val * (r_top.d2 * r_bot.val - r_top.val * r_bot.d2) -
        r_bot.d1 * (r_top.d1 * r_bot.val - r_top.val * r_bot.d1))) /
        (r_bot.val * sq r_bot.val) := by
    change (v_ref * (0 + q.d2) + 0 * (0 + q.d1)) + 0 * (1 + q.val) = _
    apply (NonOrderedField.eq_div_iff_mul_eq hcube).mpr
    let rb0 := r_bot.val; let q0 := q.val; let q1 := q.d1; let q2 := q.d2
    have hq2_mul : (rb0 * (rb0 * rb0)) * q2 =
        r_bot.val * (r_top.d2 * r_bot.val - r_top.val * r_bot.d2) -
        r_bot.d1 * (r_top.d1 * r_bot.val - r_top.val * r_bot.d1) := by
      change (r_bot.val * sq r_bot.val) * q.d2 = _
      rw [hq.2.2.2.2.1]; exact NonOrderedField.mul_div_cancel_left _ hcube
    have h_alg : (rb0 * (rb0 * rb0)) * ((v_ref * (0 + q2) + 0 * (0 + q1)) + 0 * (1 + q0)) =
        v_ref * ((rb0 * (rb0 * rb0)) * q2) := by
      u_ring R [rb0, v_ref, q0, q1, q2]
        (rb0 * (rb0 * rb0)) * ((v_ref * (0 + q2) + 0 * (0 + q1)) + 0 * (1 + q0)) =
        v_ref * ((rb0 * (rb0 * rb0)) * q2)
    change (rb0 * (rb0 * rb0)) * ((v_ref * (0 + q2) + 0 * (0 + q1)) + 0 * (1 + q0)) = _
    rw [h_alg, hq2_mul]
  exact ⟨h_val1, h_val2, h_d1, h_d2⟩

/-- Exact second-order common-mode thermal-drift cancellation (`d1 = 0 ∧ d2 = 0`) for the
    homographic regulator feedback divider `V_out(R_t, R_b) = V_ref * (1 + R_t / R_b)`. -/
theorem homographic_divider_jet2_common_drift_invariance
    {F : Type u} [NonOrderedField F]
    (v_ref r_top r_bot d1 d2 : F) (hr_bot : r_bot ≠ 0) :
    let drift : FieldLean.Core.UJet2 F := ⟨1, d1, d2⟩
    let r_top_drifted := weil_jet2_mul (weil_jet2_const r_top) drift
    let r_bot_drifted := weil_jet2_mul (weil_jet2_const r_bot) drift
    let v_out_drifted := homographic_divider_jet2 (weil_jet2_const v_ref) r_top_drifted r_bot_drifted
    v_out_drifted = weil_jet2_const (v_ref * (1 + r_top / r_bot)) ∧
    v_out_drifted.val = (v_ref * (r_top + r_bot)) / r_bot ∧
    v_out_drifted.d1 = 0 ∧
    v_out_drifted.d2 = 0 ∧
    (∀ (v_ref_jet r_top_jet r_bot_jet : FieldLean.Core.UJet2 F), r_bot_jet.val ≠ 0 →
      homographic_divider_jet2 v_ref_jet
        (weil_jet2_mul r_top_jet drift) (weil_jet2_mul r_bot_jet drift) =
      homographic_divider_jet2 v_ref_jet r_top_jet r_bot_jet) := by
  let drift : FieldLean.Core.UJet2 F := ⟨1, d1, d2⟩
  have h_drift_unit : drift.val ≠ 0 := NonOrderedField.one_ne_zero
  have h_gen : ∀ (v_ref_jet r_top_jet r_bot_jet : FieldLean.Core.UJet2 F), r_bot_jet.val ≠ 0 →
      homographic_divider_jet2 v_ref_jet
        (weil_jet2_mul r_top_jet drift) (weil_jet2_mul r_bot_jet drift) =
      homographic_divider_jet2 v_ref_jet r_top_jet r_bot_jet := by
    intro v_ref_jet r_top_jet r_bot_jet hr_jet
    have h_cancel :=
      (weil_jet2_reciprocal_quotient_sensitivity r_top_jet r_bot_jet hr_jet).2.2.2.2.2
        drift h_drift_unit
    unfold homographic_divider_jet2; rw [h_cancel]
  have h_step :
      homographic_divider_jet2 (weil_jet2_const v_ref)
        (weil_jet2_mul (weil_jet2_const r_top) drift)
        (weil_jet2_mul (weil_jet2_const r_bot) drift) =
      homographic_divider_jet2 (weil_jet2_const v_ref)
        (weil_jet2_const r_top) (weil_jet2_const r_bot) :=
    h_gen (weil_jet2_const v_ref) (weil_jet2_const r_top) (weil_jet2_const r_bot) hr_bot
  have h_sens :=
    homographic_divider_jet2_differential_sensitivity v_ref
      (weil_jet2_const r_top) (weil_jet2_const r_bot) hr_bot
  have h_nom_d1 :
      (homographic_divider_jet2 (weil_jet2_const v_ref)
        (weil_jet2_const r_top) (weil_jet2_const r_bot)).d1 = 0 := by
    rw [h_sens.2.2.1]
    change (v_ref * ((0 : F) * r_bot - r_top * 0)) / sq r_bot = 0
    let R := nonOrderedFieldToUCommRing F
    have h_num0 : v_ref * ((0 : F) * r_bot - r_top * 0) = 0 := by
      u_ring R [v_ref, r_top, r_bot] v_ref * (0 * r_bot - r_top * 0) = 0
    rw [h_num0, NonOrderedField.zero_div]
  have h_nom_d2 :
      (homographic_divider_jet2 (weil_jet2_const v_ref)
        (weil_jet2_const r_top) (weil_jet2_const r_bot)).d2 = 0 := by
    rw [h_sens.2.2.2]
    change (v_ref * (r_bot * ((0 : F) * r_bot - r_top * 0) -
      (0 : F) * ((0 : F) * r_bot - r_top * 0))) / (r_bot * sq r_bot) = 0
    let R := nonOrderedFieldToUCommRing F
    have h_num0 : v_ref * (r_bot * ((0 : F) * r_bot - r_top * 0) -
        (0 : F) * ((0 : F) * r_bot - r_top * 0)) = 0 := by
      u_ring R [v_ref, r_top, r_bot]
        v_ref * (r_bot * (0 * r_bot - r_top * 0) - 0 * (0 * r_bot - r_top * 0)) = 0
    rw [h_num0, NonOrderedField.zero_div]
  have h_const_eq :
      homographic_divider_jet2 (weil_jet2_const v_ref)
        (weil_jet2_mul (weil_jet2_const r_top) drift)
        (weil_jet2_mul (weil_jet2_const r_bot) drift) =
      weil_jet2_const (v_ref * (1 + r_top / r_bot)) := by
    rw [h_step]
    apply FieldLean.Core.UJet2.ext
    · exact h_sens.1
    · exact h_nom_d1
    · exact h_nom_d2
  refine ⟨h_const_eq, ?_, ?_, ?_, h_gen⟩
  · rw [h_step]; exact h_sens.2.1
  · rw [h_const_eq]; rfl
  · rw [h_const_eq]; rfl

end WeilJetHomographicDividerTheory

/-! ## Part 2: Constructive `CauchyReal` Reciprocal Exponential-Logarithm & RC Comparator Window -/

/-- Constructive real constant `2 : CauchyReal`. -/
def continuumRealTwo : CauchyReal := realOfRat (ratNatCast 2)

/-- Constructive real constant `1/2 : CauchyReal`. -/
def continuumRealHalf : CauchyReal := realOfRat (inv (ratNatCast 2))

/-- Strict positivity witness for `continuumRealTwo`. -/
def continuumRealTwo_pos : RealPos continuumRealTwo :=
  realPos_of_rat_pos (ratNatCast_pos 1)

/-- Strict positivity witness for `continuumRealHalf`. -/
def continuumRealHalf_pos : RealPos continuumRealHalf :=
  realPos_of_rat_pos (inv_pos (ratNatCast_pos 1))

/-- Reciprocal exponential-logarithm decay identity `exp(-ln q) ≈ᵣ 1 / q` on `(0, ∞)`. -/
theorem realExp_neg_lnPos_inv (q : CauchyReal) (hq : RealPos q) :
    realExp (realNeg (realLnPos q hq)) ≈ᵣ realInvPos q hq :=
  realEquiv_trans
    (realExp_congr (realEquiv_symm (realLnPos_inv q hq)))
    (realExp_realLnPos (realInvPos q hq) (realInvPos_pos q hq))

/-- Half-decay (`exp(-ln 2) ≈ᵣ 1/2`) and complementary half-charge (`1 - exp(-ln 2) ≈ᵣ 1/2`) at `ln 2`. -/
theorem realExp_neg_lnPos_two_half (h2 : RealPos continuumRealTwo) :
    (realExp (realNeg (realLnPos continuumRealTwo h2)) ≈ᵣ continuumRealHalf) ∧
    (realSub realOne (realExp (realNeg (realLnPos continuumRealTwo h2))) ≈ᵣ continuumRealHalf) := by
  have h_inv_two : realInvPos continuumRealTwo h2 ≈ᵣ continuumRealHalf :=
    fun k => ⟨0, fun _ _ => by
      change ratAbs (inv (ratNatCast 2) - inv (ratNatCast 2)) ≤ invSucc k
      rw [sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h_decay : realExp (realNeg (realLnPos continuumRealTwo h2)) ≈ᵣ continuumRealHalf :=
    realEquiv_trans (realExp_neg_lnPos_inv continuumRealTwo h2) h_inv_two
  have h_half_add : inv (ratNatCast 2) + inv (ratNatCast 2) = (1 : FieldLeanRat) := by
    have hs := invSucc_add_invSucc_eq 0
    have h0 : invSucc 0 = 1 := by
      rw [invSucc_eq_inv, ratNatCast_one, _root_.AxiomaticCircuits.cdi_rat_inv_one]
    rw [h0, invSucc_eq_inv] at hs; exact hs
  have h_one_sub_half : realSub realOne continuumRealHalf ≈ᵣ continuumRealHalf :=
    fun k => ⟨0, fun _ _ => by
      change ratAbs ((1 + -(inv (ratNatCast 2))) - inv (ratNatCast 2)) ≤ invSucc k
      rw [← h_half_add, add_assoc, add_neg_cancel, add_zero, sub_self, ratAbs_zero]
      exact invSucc_nonneg k⟩
  have h_charge : realSub realOne (realExp (realNeg (realLnPos continuumRealTwo h2))) ≈ᵣ continuumRealHalf :=
    realEquiv_trans (realSub_congr (realEquiv_refl realOne) h_decay) h_one_sub_half
  exact ⟨h_decay, h_charge⟩

/-- Constructive continuum RC relaxation timing, rational-threshold capacitive droop, and
    CMOS 555 `(1/3 V_dd, 2/3 V_dd)` comparator window law over `CauchyReal`. -/
theorem rc_normalized_decay_at_ln_ratio
    (R C : CauchyReal) (hR : RealPos R) (hC : RealPos C)
    (q : CauchyReal) (hq : RealPos q)
    (t : CauchyReal) (ht : t ≈ᵣ realMul (realMul R C) (realLnPos q hq))
    (r : FieldLeanRat) (hr : (0 : FieldLeanRat) < r)
    (V_init V_rail V_dd : CauchyReal)
    (h2 : RealPos continuumRealTwo) :
    let τ := realMul R C
    let hτ : RealPos τ := realMul_pos hR hC
    let u := realMul t (realInvPos τ hτ)
    let V_c := realAdd V_rail (realMul (realSub V_init V_rail) (realExp (realNeg u)))
    let rPos : RealPos (realOfRat r) := realPos_of_rat_pos hr
    let realThird := realOfRat (inv (ratNatCast 3))
    let realTwoThirds := realOfRat (ratNatCast 2 * inv (ratNatCast 3))
    (u ≈ᵣ realLnPos q hq) ∧
    ((realExp (realNeg u) ≈ᵣ realInv q (Sum.inl hq)) ∧
     (realSub realOne (realExp (realNeg u)) ≈ᵣ realSub realOne (realInvPos q hq))) ∧
    (realExp (realNeg (realLnPos (realOfRat r) rPos)) ≈ᵣ realOfRat (inv r)) ∧
    (realSub V_c V_rail ≈ᵣ realMul (realSub V_init V_rail) (realInvPos q hq)) ∧
    ((realExp (realNeg (realLnPos continuumRealTwo h2)) ≈ᵣ continuumRealHalf) ∧
     (realSub realOne (realExp (realNeg (realLnPos continuumRealTwo h2))) ≈ᵣ continuumRealHalf)) ∧
    ((realMul (realMul realTwoThirds V_dd)
        (realExp (realNeg (realLnPos continuumRealTwo h2))) ≈ᵣ
        realMul realThird V_dd) ∧
     (realSub V_dd
        (realMul (realSub V_dd (realMul realThird V_dd))
          (realExp (realNeg (realLnPos continuumRealTwo h2)))) ≈ᵣ
        realMul realTwoThirds V_dd)) := by
  intro τ hτ u V_c rPos realThird realTwoThirds
  let iτ := realInvPos τ hτ
  let L := realLnPos q hq
  have hu : u ≈ᵣ L :=
    realEquiv_trans
      (realMul_congr ht (realEquiv_refl iτ))
      (realEquiv_trans
        (realMul_assoc τ L iτ)
        (realEquiv_trans
          (realMul_congr (realEquiv_refl τ) (realMul_comm L iτ))
          (realEquiv_trans
            (realEquiv_symm (realMul_assoc τ iτ L))
            (realEquiv_trans
              (realMul_congr (realMul_invPos_cancel τ hτ) (realEquiv_refl L))
              (realOne_mul L)))))
  have h_decay_u : realExp (realNeg u) ≈ᵣ realInvPos q hq :=
    realEquiv_trans (realExp_congr (realNeg_congr hu)) (realExp_neg_lnPos_inv q hq)
  have h_charge_u :
      realSub realOne (realExp (realNeg u)) ≈ᵣ realSub realOne (realInvPos q hq) :=
    realSub_congr (realEquiv_refl realOne) h_decay_u
  have h_inv_rat : realInvPos (realOfRat r) rPos ≈ᵣ realOfRat (inv r) :=
    fun k => ⟨0, fun _ _ => by
      change ratAbs (inv r - inv r) ≤ invSucc k
      rw [sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h_decay_rat :
      realExp (realNeg (realLnPos (realOfRat r) rPos)) ≈ᵣ realOfRat (inv r) :=
    realEquiv_trans (realExp_neg_lnPos_inv (realOfRat r) rPos) h_inv_rat
  let d := realMul (realSub V_init V_rail) (realExp (realNeg u))
  have h_vc_droop :
      realSub V_c V_rail ≈ᵣ
      realMul (realSub V_init V_rail) (realInvPos q hq) :=
    realEquiv_trans
      (realAdd_congr (realAdd_comm V_rail d) (realEquiv_refl (realNeg V_rail)))
      (realEquiv_trans
        (realAdd_assoc d V_rail (realNeg V_rail))
        (realEquiv_trans
          (realAdd_congr (realEquiv_refl d) (realAdd_neg_cancel V_rail))
          (realEquiv_trans
            (realAdd_zero d)
            (realMul_congr (realEquiv_refl (realSub V_init V_rail)) h_decay_u))))
  have h_two := realExp_neg_lnPos_two_half h2
  have h_23_half :
      (ratNatCast 2 * inv (ratNatCast 3)) * inv (ratNatCast 2) = inv (ratNatCast 3) := by
    rw [mul_comm (ratNatCast 2) (inv (ratNatCast 3)), mul_assoc,
        mul_inv_cancel (ratNatCast_ne_zero 1), mul_one]
  have h_twothirds_half : realMul realTwoThirds continuumRealHalf ≈ᵣ realThird :=
    fun k => ⟨0, fun _ _ => by
      change ratAbs (((ratNatCast 2 * inv (ratNatCast 3)) * inv (ratNatCast 2)) -
        inv (ratNatCast 3)) ≤ invSucc k
      rw [h_23_half, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h_dis_555 :
      realMul (realMul realTwoThirds V_dd)
        (realExp (realNeg (realLnPos continuumRealTwo h2))) ≈ᵣ
      realMul realThird V_dd :=
    realEquiv_trans
      (realMul_congr (realEquiv_refl (realMul realTwoThirds V_dd)) h_two.1)
      (realEquiv_trans
        (realMul_assoc realTwoThirds V_dd continuumRealHalf)
        (realEquiv_trans
          (realMul_congr (realEquiv_refl realTwoThirds) (realMul_comm V_dd continuumRealHalf))
          (realEquiv_trans
            (realEquiv_symm (realMul_assoc realTwoThirds continuumRealHalf V_dd))
            (realMul_congr h_twothirds_half (realEquiv_refl V_dd)))))
  have h3_sum :
      ratNatCast 2 * inv (ratNatCast 3) + inv (ratNatCast 3) = (1 : FieldLeanRat) := by
    have h3 := mul_inv_cancel (ratNatCast_ne_zero 2)
    rw [ratNatCast_succ 2, add_mul, one_mul] at h3; exact h3
  have h_one_sub_third : realSub realOne realThird ≈ᵣ realTwoThirds :=
    fun k => ⟨0, fun _ _ => by
      change ratAbs ((1 + -(inv (ratNatCast 3))) -
        (ratNatCast 2 * inv (ratNatCast 3))) ≤ invSucc k
      rw [← h3_sum, add_assoc, add_neg_cancel, add_zero, sub_self, ratAbs_zero]
      exact invSucc_nonneg k⟩
  have h_vdd_sub_third :
      realSub V_dd (realMul realThird V_dd) ≈ᵣ realMul realTwoThirds V_dd :=
    realEquiv_trans
      (realSub_congr (realEquiv_symm (realOne_mul V_dd))
        (realEquiv_refl (realMul realThird V_dd)))
      (realEquiv_trans
        (realEquiv_symm
          (_root_.AxiomaticCircuits.shared_909_bud_realRight_distrib_sub
            realOne realThird V_dd))
        (realMul_congr h_one_sub_third (realEquiv_refl V_dd)))
  have h_chg_555 :
      realSub V_dd
        (realMul (realSub V_dd (realMul realThird V_dd))
          (realExp (realNeg (realLnPos continuumRealTwo h2)))) ≈ᵣ
      realMul realTwoThirds V_dd :=
    realEquiv_trans
      (realSub_congr (realEquiv_refl V_dd)
        (realEquiv_trans
          (realMul_congr h_vdd_sub_third (realEquiv_refl _))
          h_dis_555))
      h_vdd_sub_third
  exact ⟨hu, ⟨h_decay_u, h_charge_u⟩, h_decay_rat, h_vc_droop, h_two,
    ⟨h_dis_555, h_chg_555⟩⟩

/-! ## Part 3: Symmetric-Matrix MNA Implicit-Midpoint Symplectic Balance & Dahlquist G-Stability -/

/-- Symmetry predicate for linear reactive MNA matrices (`C^T ≈ᵣ C`) over `CauchyReal`. -/
def IsSymRealMat (V : Nat) (C : Fin V → Fin V → CauchyReal) : Prop :=
  ∀ i k : Fin V, C i k ≈ᵣ C k i

/-- Positive-semidefiniteness predicate `<x, M x>_V ≥ᵣ 0` over `CauchyReal`. -/
def IsPosSemidefRealMat (V : Nat) (M : Fin V → Fin V → CauchyReal) : Prop :=
  ∀ x : Fin V → CauchyReal, realZero ≤ᵣ cmoDot V x (mnaMatVec V M x)

/-- Matrix quadratic form `<x, M x>_V` over `CauchyReal`. -/
def mnaQuadForm (V : Nat) (M : Fin V → Fin V → CauchyReal)
    (x : Fin V → CauchyReal) : CauchyReal :=
  cmoDot V x (mnaMatVec V M x)

/-- Single implicit-midpoint step for a linear-capacitance MNA system `C dx/dt + (J + G) x = u(t)`. -/
structure IsLinearMnaMidpointStep {V : Nat}
    (C J G : Fin V → Fin V → CauchyReal)
    (h : CauchyReal)
    (srcMid xPrev xNext xMid : Fin V → CauchyReal) : Prop where
  midpointRel : ∀ i : Fin V, realAdd (xMid i) (xMid i) ≈ᵣ realAdd (xNext i) (xPrev i)
  stepMna : ∀ i : Fin V,
    mnaMatVec V C (fun k => realSub (xNext k) (xPrev k)) i ≈ᵣ
      realMul h
        (realSub (srcMid i)
          (realAdd (mnaMatVec V J xMid i) (mnaMatVec V G xMid i)))

/-- Symmetric-matrix bilinear self-adjointness and quadratic-form midpoint polarization. -/
theorem mnaSymMat_quadForm_midpoint_polarization {V : Nat}
    {C : Fin V → Fin V → CauchyReal}
    (hSymC : IsSymRealMat V C)
    (xPrev xNext xMid : Fin V → CauchyReal) :
    (cmoDot V xNext (mnaMatVec V C xPrev) ≈ᵣ cmoDot V xPrev (mnaMatVec V C xNext)) ∧
    (realSub (mnaQuadForm V C xNext) (mnaQuadForm V C xPrev) ≈ᵣ
      cmoDot V (fun i => realAdd (xNext i) (xPrev i))
        (mnaMatVec V C (fun k => realSub (xNext k) (xPrev k)))) ∧
    ((∀ i : Fin V, realAdd (xMid i) (xMid i) ≈ᵣ realAdd (xNext i) (xPrev i)) →
      realSub (mnaQuadForm V C xNext) (mnaQuadForm V C xPrev) ≈ᵣ
        realMul cmoTwo
          (cmoDot V xMid (mnaMatVec V C (fun k => realSub (xNext k) (xPrev k))))) := by
  have hAdj :
      cmoDot V xNext (mnaMatVec V C xPrev) ≈ᵣ cmoDot V xPrev (mnaMatVec V C xNext) := by
    have hL :
        cmoDot V xNext (mnaMatVec V C xPrev) ≈ᵣ
          cmoFinSum V (fun i =>
            cmoFinSum V (fun k => realMul (xNext i) (realMul (C i k) (xPrev k)))) :=
      cmoFinSum_congr V (fun i =>
        realEquiv_symm (cmoFinSum_scale V (xNext i) (fun k => realMul (C i k) (xPrev k))))
    have hCell : ∀ (i k : Fin V),
        realMul (xNext i) (realMul (C i k) (xPrev k)) ≈ᵣ
          realMul (xPrev k) (realMul (C k i) (xNext i)) := by
      intro i k
      exact realEquiv_trans
        (realMul_congr (realEquiv_refl (xNext i))
          (realMul_congr (hSymC i k) (realEquiv_refl (xPrev k))))
        (realEquiv_trans
          (realEquiv_symm (realMul_assoc (xNext i) (C k i) (xPrev k)))
          (realEquiv_trans
            (realMul_comm (realMul (xNext i) (C k i)) (xPrev k))
            (realMul_congr (realEquiv_refl (xPrev k)) (realMul_comm (xNext i) (C k i)))))
    have hSwap :
        cmoFinSum V (fun i =>
          cmoFinSum V (fun k => realMul (xNext i) (realMul (C i k) (xPrev k)))) ≈ᵣ
        cmoFinSum V (fun k =>
          cmoFinSum V (fun i => realMul (xPrev k) (realMul (C k i) (xNext i)))) :=
      realEquiv_trans
        (cmoFinSum_congr V (fun i => cmoFinSum_congr V (fun k => hCell i k)))
        (cmoFinSum_swap V V (fun i k => realMul (xPrev k) (realMul (C k i) (xNext i))))
    have hR :
        cmoFinSum V (fun k =>
          cmoFinSum V (fun i => realMul (xPrev k) (realMul (C k i) (xNext i)))) ≈ᵣ
        cmoDot V xPrev (mnaMatVec V C xNext) :=
      cmoFinSum_congr V (fun k =>
        cmoFinSum_scale V (xPrev k) (fun i => realMul (C k i) (xNext i)))
    exact realEquiv_trans hL (realEquiv_trans hSwap hR)
  have hMatSub : ∀ i : Fin V,
      mnaMatVec V C (fun k => realSub (xNext k) (xPrev k)) i ≈ᵣ
        realSub (mnaMatVec V C xNext i) (mnaMatVec V C xPrev i) := by
    intro i
    exact realEquiv_trans
      (cmoFinSum_congr V (fun k =>
        _root_.AxiomaticCircuits.cdi_realLeft_distrib_sub (C i k) (xNext k) (xPrev k)))
      (cmoFinSum_sub V
        (fun k => realMul (C i k) (xNext k))
        (fun k => realMul (C i k) (xPrev k)))
  have hExpandRhs :
      cmoDot V (fun i => realAdd (xNext i) (xPrev i))
        (mnaMatVec V C (fun k => realSub (xNext k) (xPrev k))) ≈ᵣ
      realAdd
        (realSub (mnaQuadForm V C xNext) (cmoDot V xNext (mnaMatVec V C xPrev)))
        (realSub (cmoDot V xPrev (mnaMatVec V C xNext)) (mnaQuadForm V C xPrev)) := by
    have hTerm : ∀ i : Fin V,
        realMul (realAdd (xNext i) (xPrev i))
          (mnaMatVec V C (fun k => realSub (xNext k) (xPrev k)) i) ≈ᵣ
        realAdd
          (realSub
            (realMul (xNext i) (mnaMatVec V C xNext i))
            (realMul (xNext i) (mnaMatVec V C xPrev i)))
          (realSub
            (realMul (xPrev i) (mnaMatVec V C xNext i))
            (realMul (xPrev i) (mnaMatVec V C xPrev i))) := by
      intro i
      exact realEquiv_trans
        (realMul_congr (realEquiv_refl _) (hMatSub i))
        (realEquiv_trans
          (realRight_distrib (xNext i) (xPrev i)
            (realSub (mnaMatVec V C xNext i) (mnaMatVec V C xPrev i)))
          (realAdd_congr
            (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub
              (xNext i) (mnaMatVec V C xNext i) (mnaMatVec V C xPrev i))
            (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub
              (xPrev i) (mnaMatVec V C xNext i) (mnaMatVec V C xPrev i))))
    exact realEquiv_trans
      (cmoFinSum_congr V hTerm)
      (realEquiv_trans
        (cmoFinSum_add V _ _)
        (realAdd_congr (cmoFinSum_sub V _ _) (cmoFinSum_sub V _ _)))
  have hCancelCross :
      realAdd
        (realSub (mnaQuadForm V C xNext) (cmoDot V xNext (mnaMatVec V C xPrev)))
        (realSub (cmoDot V xPrev (mnaMatVec V C xNext)) (mnaQuadForm V C xPrev)) ≈ᵣ
      realSub (mnaQuadForm V C xNext) (mnaQuadForm V C xPrev) := by
    let qNext := mnaQuadForm V C xNext
    let qPrev := mnaQuadForm V C xPrev
    let cross := cmoDot V xPrev (mnaMatVec V C xNext)
    have hReplace :
        realAdd
          (realSub qNext (cmoDot V xNext (mnaMatVec V C xPrev)))
          (realSub cross qPrev) ≈ᵣ
        realAdd (realSub qNext cross) (realSub cross qPrev) :=
      realAdd_congr (realSub_congr (realEquiv_refl qNext) hAdj) (realEquiv_refl _)
    have hTelescope :
        realAdd (realSub qNext cross) (realSub cross qPrev) ≈ᵣ realSub qNext qPrev :=
      realEquiv_trans
        (realAdd_assoc qNext (realNeg cross) (realAdd cross (realNeg qPrev)))
        (realEquiv_trans
          (realAdd_congr (realEquiv_refl qNext)
            (realEquiv_trans
              (realEquiv_symm (realAdd_assoc (realNeg cross) cross (realNeg qPrev)))
              (realEquiv_trans
                (realAdd_congr (realNeg_add_cancel cross) (realEquiv_refl _))
                (realZero_add (realNeg qPrev)))))
          (realEquiv_refl (realSub qNext qPrev)))
    exact realEquiv_trans hReplace hTelescope
  have hPol :
      realSub (mnaQuadForm V C xNext) (mnaQuadForm V C xPrev) ≈ᵣ
        cmoDot V (fun i => realAdd (xNext i) (xPrev i))
          (mnaMatVec V C (fun k => realSub (xNext k) (xPrev k))) :=
    realEquiv_symm (realEquiv_trans hExpandRhs hCancelCross)
  refine ⟨hAdj, hPol, ?_⟩
  intro hMid
  have hMidFactor :
      cmoDot V (fun i => realAdd (xNext i) (xPrev i))
        (mnaMatVec V C (fun k => realSub (xNext k) (xPrev k))) ≈ᵣ
      realMul cmoTwo
        (cmoDot V xMid (mnaMatVec V C (fun k => realSub (xNext k) (xPrev k)))) := by
    have hTerm : ∀ i : Fin V,
        realMul (realAdd (xNext i) (xPrev i))
          (mnaMatVec V C (fun k => realSub (xNext k) (xPrev k)) i) ≈ᵣ
        realMul cmoTwo
          (realMul (xMid i)
            (mnaMatVec V C (fun k => realSub (xNext k) (xPrev k)) i)) := by
      intro i
      have hDouble : realAdd (xMid i) (xMid i) ≈ᵣ realMul cmoTwo (xMid i) :=
        realEquiv_symm
          (realEquiv_trans
            (realRight_distrib realOne realOne (xMid i))
            (realAdd_congr (realOne_mul (xMid i)) (realOne_mul (xMid i))))
      exact realEquiv_trans
        (realMul_congr
          (realEquiv_trans (realEquiv_symm (hMid i)) hDouble)
          (realEquiv_refl _))
        (realMul_assoc cmoTwo (xMid i) _)
    exact realEquiv_trans (cmoFinSum_congr V hTerm) (cmoFinSum_scale V cmoTwo _)
  exact realEquiv_trans hPol hMidFactor

/-- Exact algebraic and symplectic discrete energy balance for the implicit midpoint rule
    on linear-capacitance MNA systems `C dx/dt + (J + G) x = u`. -/
theorem linearMnaMidpoint_symplectic_energy_balance {V : Nat}
    {C J G : Fin V → Fin V → CauchyReal}
    (hSymC : IsSymRealMat V C)
    (hSkewJ : IsSkewSymRealMat V J)
    {h : CauchyReal}
    {srcMid xPrev xNext xMid : Fin V → CauchyReal}
    (hStep : IsLinearMnaMidpointStep C J G h srcMid xPrev xNext xMid) :
    (cmoDot V xMid (fun i => realAdd (mnaMatVec V J xMid i) (mnaMatVec V G xMid i)) ≈ᵣ
      mnaQuadForm V G xMid) ∧
    (realSub (mnaQuadForm V C xNext) (mnaQuadForm V C xPrev) ≈ᵣ
      realMul (realMul cmoTwo h)
        (realSub (cmoDot V xMid srcMid) (mnaQuadForm V G xMid))) ∧
    ((∀ i : Fin V, mnaMatVec V G xMid i ≈ᵣ realZero) →
      (∀ i : Fin V, srcMid i ≈ᵣ realZero) →
      mnaQuadForm V C xNext ≈ᵣ mnaQuadForm V C xPrev) := by
  have hOpSplit :
      cmoDot V xMid (fun i => realAdd (mnaMatVec V J xMid i) (mnaMatVec V G xMid i)) ≈ᵣ
        mnaQuadForm V G xMid :=
    realEquiv_trans
      (cmoFinSum_congr V (fun i =>
        realLeft_distrib (xMid i) (mnaMatVec V J xMid i) (mnaMatVec V G xMid i)))
      (realEquiv_trans
        (cmoFinSum_add V
          (fun i => realMul (xMid i) (mnaMatVec V J xMid i))
          (fun i => realMul (xMid i) (mnaMatVec V G xMid i)))
        (realEquiv_trans
          (realAdd_congr (mnaReal_skew_gyrator_quadForm_zero hSkewJ xMid) (realEquiv_refl _))
          (realZero_add (mnaQuadForm V G xMid))))
  have hMidPol :=
    (mnaSymMat_quadForm_midpoint_polarization hSymC xPrev xNext xMid).2.2 hStep.midpointRel
  have hInnerStep :
      cmoDot V xMid (mnaMatVec V C (fun k => realSub (xNext k) (xPrev k))) ≈ᵣ
        realMul h (realSub (cmoDot V xMid srcMid) (mnaQuadForm V G xMid)) := by
    let jg : Fin V → CauchyReal :=
      fun i => realAdd (mnaMatVec V J xMid i) (mnaMatVec V G xMid i)
    have hNode : ∀ i : Fin V,
        realMul (xMid i) (mnaMatVec V C (fun k => realSub (xNext k) (xPrev k)) i) ≈ᵣ
          realMul h
            (realSub (realMul (xMid i) (srcMid i)) (realMul (xMid i) (jg i))) := by
      intro i
      exact realEquiv_trans
        (realMul_congr (realEquiv_refl (xMid i)) (hStep.stepMna i))
        (realEquiv_trans
          (realEquiv_symm (realMul_assoc (xMid i) h (realSub (srcMid i) (jg i))))
          (realEquiv_trans
            (realMul_congr (realMul_comm (xMid i) h) (realEquiv_refl _))
            (realEquiv_trans
              (realMul_assoc h (xMid i) (realSub (srcMid i) (jg i)))
              (realMul_congr (realEquiv_refl h)
                (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub
                  (xMid i) (srcMid i) (jg i))))))
    exact realEquiv_trans
      (cmoFinSum_congr V hNode)
      (realEquiv_trans
        (cmoFinSum_scale V h _)
        (realMul_congr (realEquiv_refl h)
          (realEquiv_trans
            (cmoFinSum_sub V
              (fun i => realMul (xMid i) (srcMid i))
              (fun i => realMul (xMid i) (jg i)))
            (realSub_congr (realEquiv_refl _) hOpSplit))))
  have hBalance :
      realSub (mnaQuadForm V C xNext) (mnaQuadForm V C xPrev) ≈ᵣ
        realMul (realMul cmoTwo h)
          (realSub (cmoDot V xMid srcMid) (mnaQuadForm V G xMid)) :=
    realEquiv_trans hMidPol
      (realEquiv_trans
        (realMul_congr (realEquiv_refl cmoTwo) hInnerStep)
        (realEquiv_symm (realMul_assoc cmoTwo h _)))
  refine ⟨hOpSplit, hBalance, ?_⟩
  intro hGZero hSrcZero
  have hSrcDot0 : cmoDot V xMid srcMid ≈ᵣ realZero :=
    realEquiv_trans
      (cmoFinSum_congr V (fun i =>
        realEquiv_trans (realMul_congr (realEquiv_refl _) (hSrcZero i))
          (realMul_zero_right (xMid i))))
      (cmoFinSum_zero V)
  have hGDot0 : mnaQuadForm V G xMid ≈ᵣ realZero :=
    realEquiv_trans
      (cmoFinSum_congr V (fun i =>
        realEquiv_trans (realMul_congr (realEquiv_refl _) (hGZero i))
          (realMul_zero_right (xMid i))))
      (cmoFinSum_zero V)
  have hDiff0 : realSub (mnaQuadForm V C xNext) (mnaQuadForm V C xPrev) ≈ᵣ realZero :=
    realEquiv_trans hBalance
      (realEquiv_trans
        (realMul_congr (realEquiv_refl (realMul cmoTwo h))
          (realEquiv_trans (realSub_congr hSrcDot0 hGDot0) (realSub_self realZero)))
        (realMul_zero_right (realMul cmoTwo h)))
  exact _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv hDiff0

/-- Unconditional discrete passivity, A-stability, and Dahlquist G-stability of the implicit
    midpoint rule on passive linear-capacitance MNA systems for arbitrary step size `h > 0`. -/
theorem linearMnaMidpoint_unconditional_passivity_and_g_stability {V : Nat}
    {C J G : Fin V → Fin V → CauchyReal}
    (hSymC : IsSymRealMat V C)
    (hSkewJ : IsSkewSymRealMat V J)
    (hPsdG : IsPosSemidefRealMat V G)
    {h : CauchyReal}
    (hh : RealPos h)
    {srcMid xPrev xNext xMid : Fin V → CauchyReal}
    (hStep : IsLinearMnaMidpointStep C J G h srcMid xPrev xNext xMid) :
    (realZero ≤ᵣ realMul (realMul cmoTwo h) (mnaQuadForm V G xMid) ∧
      realSub (mnaQuadForm V C xNext) (mnaQuadForm V C xPrev) ≤ᵣ
        realMul (realMul cmoTwo h) (cmoDot V xMid srcMid)) ∧
    ((∀ i : Fin V, srcMid i ≈ᵣ realZero) →
      mnaQuadForm V C xNext ≤ᵣ mnaQuadForm V C xPrev ∧
      (IsPosSemidefRealMat V C →
        realZero ≤ᵣ mnaQuadForm V C xNext ∧
        (mnaQuadForm V C xPrev ≈ᵣ realZero → mnaQuadForm V C xNext ≈ᵣ realZero))) ∧
    (∀ {yPrev yNext yMid : Fin V → CauchyReal},
      IsLinearMnaMidpointStep C J G h srcMid yPrev yNext yMid →
      realSub
        (mnaQuadForm V C (fun i => realSub (xNext i) (yNext i)))
        (mnaQuadForm V C (fun i => realSub (xPrev i) (yPrev i))) ≈ᵣ
        realNeg
          (realMul (realMul cmoTwo h)
            (mnaQuadForm V G (fun i => realSub (xMid i) (yMid i)))) ∧
      mnaQuadForm V C (fun i => realSub (xNext i) (yNext i)) ≤ᵣ
        mnaQuadForm V C (fun i => realSub (xPrev i) (yPrev i))) := by
  have hhNn : realZero ≤ᵣ h := fun k =>
    ⟨hh.start, fun n hn => by
      have h0 : (0 : FieldLeanRat) ≤ h.seq n :=
        _root_.AxiomaticCircuits.cdi_rat_le_trans (invSucc_nonneg hh.idx) (hh.bound n hn)
      have h1 := ord_add_le_add_right (invSucc_nonneg k) (h.seq n)
      rw [zero_add, add_comm] at h1
      exact _root_.AxiomaticCircuits.cdi_rat_le_trans h0 h1⟩
  have hTwoNn : realZero ≤ᵣ cmoTwo :=
    realLe_congr (realZero_add realZero) (realEquiv_refl cmoTwo)
      (realAdd_le_add
        _root_.AxiomaticCircuits.shared_754_realZero_le_one
        _root_.AxiomaticCircuits.shared_754_realZero_le_one)
  have hTwoHNn : realZero ≤ᵣ realMul cmoTwo h := realMul_nonneg hTwoNn hhNn
  have hBal := (linearMnaMidpoint_symplectic_energy_balance hSymC hSkewJ hStep).2.1
  let twoH := realMul cmoTwo h
  let work := realMul twoH (cmoDot V xMid srcMid)
  let diss := realMul twoH (mnaQuadForm V G xMid)
  let dE := realSub (mnaQuadForm V C xNext) (mnaQuadForm V C xPrev)
  have hDissNn : realZero ≤ᵣ diss := realMul_nonneg hTwoHNn (hPsdG xMid)
  have hSupplySlack : realSub work dE ≈ᵣ diss := by
    have hdE : dE ≈ᵣ realSub work diss :=
      realEquiv_trans hBal
        (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub
          twoH (cmoDot V xMid srcMid) (mnaQuadForm V G xMid))
    have hCancelW : realSub work (realSub work diss) ≈ᵣ diss :=
      realEquiv_trans
        (realAdd_congr (realEquiv_refl work)
          (realEquiv_trans
            (realNeg_add work (realNeg diss))
            (realAdd_congr (realEquiv_refl (realNeg work)) (realNeg_neg diss))))
        (realEquiv_trans
          (realEquiv_symm (realAdd_assoc work (realNeg work) diss))
          (realEquiv_trans
            (realAdd_congr (realAdd_neg_cancel work) (realEquiv_refl diss))
            (realZero_add diss)))
    exact realEquiv_trans (realSub_congr (realEquiv_refl work) hdE) hCancelW
  have hPassSupply : dE ≤ᵣ work :=
    realLe_of_realSub_nonneg
      (realLe_congr (realEquiv_refl realZero) (realEquiv_symm hSupplySlack) hDissNn)
  have hAStable :
      (∀ i : Fin V, srcMid i ≈ᵣ realZero) →
        mnaQuadForm V C xNext ≤ᵣ mnaQuadForm V C xPrev ∧
        (IsPosSemidefRealMat V C →
          realZero ≤ᵣ mnaQuadForm V C xNext ∧
          (mnaQuadForm V C xPrev ≈ᵣ realZero → mnaQuadForm V C xNext ≈ᵣ realZero)) := by
    intro hSrc0
    have hWork0 : work ≈ᵣ realZero :=
      realEquiv_trans
        (realMul_congr (realEquiv_refl twoH)
          (realEquiv_trans
            (cmoFinSum_congr V (fun i =>
              realEquiv_trans (realMul_congr (realEquiv_refl _) (hSrc0 i))
                (realMul_zero_right (xMid i))))
            (cmoFinSum_zero V)))
        (realMul_zero_right twoH)
    have hdELe0 : dE ≤ᵣ realZero := realLe_congr (realEquiv_refl dE) hWork0 hPassSupply
    have hAddPrev := realAdd_le_add hdELe0 (realLe_refl (mnaQuadForm V C xPrev))
    have hRecoverNext :
        realAdd dE (mnaQuadForm V C xPrev) ≈ᵣ mnaQuadForm V C xNext :=
      realEquiv_trans
        (realAdd_assoc (mnaQuadForm V C xNext)
          (realNeg (mnaQuadForm V C xPrev)) (mnaQuadForm V C xPrev))
        (realEquiv_trans
          (realAdd_congr (realEquiv_refl _) (realNeg_add_cancel (mnaQuadForm V C xPrev)))
          (realAdd_zero (mnaQuadForm V C xNext)))
    have hDecay : mnaQuadForm V C xNext ≤ᵣ mnaQuadForm V C xPrev :=
      realLe_congr hRecoverNext (realZero_add (mnaQuadForm V C xPrev)) hAddPrev
    refine ⟨hDecay, fun hPsdC => ?_⟩
    have hNextNn : realZero ≤ᵣ mnaQuadForm V C xNext := hPsdC xNext
    exact ⟨hNextNn, fun hPrev0 =>
      realLe_antisymm (realLe_congr (realEquiv_refl _) hPrev0 hDecay) hNextNn⟩
  refine ⟨⟨hDissNn, hPassSupply⟩, hAStable, ?_⟩
  intro yPrev yNext yMid hStepY
  let dPrev : Fin V → CauchyReal := fun i => realSub (xPrev i) (yPrev i)
  let dNext : Fin V → CauchyReal := fun i => realSub (xNext i) (yNext i)
  let dMid : Fin V → CauchyReal := fun i => realSub (xMid i) (yMid i)
  let zeroSrc : Fin V → CauchyReal := fun _ => realZero
  have hSubAddRearr : ∀ (a1 b1 a2 b2 : CauchyReal),
      realSub (realAdd a1 b1) (realAdd a2 b2) ≈ᵣ
        realAdd (realSub a1 a2) (realSub b1 b2) := by
    intro a1 b1 a2 b2
    exact realEquiv_trans
      (realAdd_congr (realEquiv_refl (realAdd a1 b1)) (realNeg_add a2 b2))
      (realEquiv_trans
        (realAdd_assoc a1 b1 (realAdd (realNeg a2) (realNeg b2)))
        (realEquiv_trans
          (realAdd_congr (realEquiv_refl a1)
            (realEquiv_trans
              (realEquiv_symm (realAdd_assoc b1 (realNeg a2) (realNeg b2)))
              (realEquiv_trans
                (realAdd_congr (realAdd_comm b1 (realNeg a2)) (realEquiv_refl _))
                (realAdd_assoc (realNeg a2) b1 (realNeg b2)))))
          (realEquiv_symm (realAdd_assoc a1 (realNeg a2) (realSub b1 b2)))))
  have hMatLinearSub : ∀ (M : Fin V → Fin V → CauchyReal)
      (u w : Fin V → CauchyReal) (i : Fin V),
      realSub (mnaMatVec V M u i) (mnaMatVec V M w i) ≈ᵣ
        mnaMatVec V M (fun k => realSub (u k) (w k)) i := by
    intro M u w i
    exact realEquiv_trans
      (realEquiv_symm (cmoFinSum_sub V
        (fun k => realMul (M i k) (u k))
        (fun k => realMul (M i k) (w k))))
      (cmoFinSum_congr V (fun k =>
        realEquiv_symm
          (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub (M i k) (u k) (w k))))
  have hDiffStep : IsLinearMnaMidpointStep C J G h zeroSrc dPrev dNext dMid := by
    refine ⟨?_, ?_⟩
    · intro i
      exact realEquiv_trans
        (realEquiv_symm (hSubAddRearr (xMid i) (xMid i) (yMid i) (yMid i)))
        (realEquiv_trans
          (realSub_congr (hStep.midpointRel i) (hStepY.midpointRel i))
          (hSubAddRearr (xNext i) (xPrev i) (yNext i) (yPrev i)))
    · intro i
      have hSubSubSwap : ∀ k : Fin V,
          realSub (dNext k) (dPrev k) ≈ᵣ
            realSub (realSub (xNext k) (xPrev k)) (realSub (yNext k) (yPrev k)) := by
        intro k
        have hNegFlip : ∀ (p q : CauchyReal),
            realNeg (realSub p q) ≈ᵣ realAdd (realNeg p) q :=
          fun p q =>
            realEquiv_trans (realNeg_add p (realNeg q))
              (realAdd_congr (realEquiv_refl (realNeg p)) (realNeg_neg q))
        have hL :
            realSub (dNext k) (dPrev k) ≈ᵣ
              realAdd (xNext k)
                (realAdd (realNeg (yNext k)) (realAdd (realNeg (xPrev k)) (yPrev k))) :=
          realEquiv_trans
            (realAdd_congr (realEquiv_refl (dNext k)) (hNegFlip (xPrev k) (yPrev k)))
            (realAdd_assoc (xNext k) (realNeg (yNext k)) _)
        have hR :
            realSub (realSub (xNext k) (xPrev k)) (realSub (yNext k) (yPrev k)) ≈ᵣ
              realAdd (xNext k)
                (realAdd (realNeg (xPrev k)) (realAdd (realNeg (yNext k)) (yPrev k))) :=
          realEquiv_trans
            (realAdd_congr (realEquiv_refl _) (hNegFlip (yNext k) (yPrev k)))
            (realAdd_assoc (xNext k) (realNeg (xPrev k)) _)
        have hMidComm :
            realAdd (realNeg (yNext k)) (realAdd (realNeg (xPrev k)) (yPrev k)) ≈ᵣ
              realAdd (realNeg (xPrev k)) (realAdd (realNeg (yNext k)) (yPrev k)) :=
          realEquiv_trans
            (realEquiv_symm (realAdd_assoc (realNeg (yNext k)) (realNeg (xPrev k)) (yPrev k)))
            (realEquiv_trans
              (realAdd_congr (realAdd_comm (realNeg (yNext k)) (realNeg (xPrev k)))
                (realEquiv_refl _))
              (realAdd_assoc (realNeg (xPrev k)) (realNeg (yNext k)) (yPrev k)))
        exact realEquiv_trans hL
          (realEquiv_trans
            (realAdd_congr (realEquiv_refl (xNext k)) hMidComm)
            (realEquiv_symm hR))
      have hLhsDiff :
          mnaMatVec V C (fun k => realSub (dNext k) (dPrev k)) i ≈ᵣ
            realSub
              (mnaMatVec V C (fun k => realSub (xNext k) (xPrev k)) i)
              (mnaMatVec V C (fun k => realSub (yNext k) (yPrev k)) i) :=
        realEquiv_trans
          (cmoFinSum_congr V (fun k =>
            realMul_congr (realEquiv_refl (C i k)) (hSubSubSwap k)))
          (realEquiv_symm
            (hMatLinearSub C
              (fun k => realSub (xNext k) (xPrev k))
              (fun k => realSub (yNext k) (yPrev k)) i))
      let jgX := realAdd (mnaMatVec V J xMid i) (mnaMatVec V G xMid i)
      let jgY := realAdd (mnaMatVec V J yMid i) (mnaMatVec V G yMid i)
      let jgD := realAdd (mnaMatVec V J dMid i) (mnaMatVec V G dMid i)
      have hJgDiff : realSub jgX jgY ≈ᵣ jgD :=
        realEquiv_trans
          (hSubAddRearr (mnaMatVec V J xMid i) (mnaMatVec V G xMid i)
            (mnaMatVec V J yMid i) (mnaMatVec V G yMid i))
          (realAdd_congr (hMatLinearSub J xMid yMid i) (hMatLinearSub G xMid yMid i))
      have hCancelSrc :
          realSub (realSub (srcMid i) jgX) (realSub (srcMid i) jgY) ≈ᵣ
            realSub (zeroSrc i) jgD := by
        have h1 :
            realSub (realSub (srcMid i) jgX) (realSub (srcMid i) jgY) ≈ᵣ
              realAdd (realAdd (srcMid i) (realNeg (srcMid i)))
                (realAdd (realNeg jgX) jgY) :=
          realEquiv_trans
            (realAdd_congr (realEquiv_refl _)
              (realEquiv_trans (realNeg_add (srcMid i) (realNeg jgY))
                (realAdd_congr (realEquiv_refl _) (realNeg_neg jgY))))
            (realEquiv_trans
              (realAdd_assoc (srcMid i) (realNeg jgX) (realAdd (realNeg (srcMid i)) jgY))
              (realEquiv_trans
                (realAdd_congr (realEquiv_refl (srcMid i))
                  (realEquiv_trans
                    (realEquiv_symm (realAdd_assoc (realNeg jgX) (realNeg (srcMid i)) jgY))
                    (realEquiv_trans
                      (realAdd_congr (realAdd_comm (realNeg jgX) (realNeg (srcMid i)))
                        (realEquiv_refl jgY))
                      (realAdd_assoc (realNeg (srcMid i)) (realNeg jgX) jgY))))
                (realEquiv_symm
                  (realAdd_assoc (srcMid i) (realNeg (srcMid i))
                    (realAdd (realNeg jgX) jgY)))))
        have h2 : realAdd (realNeg jgX) jgY ≈ᵣ realSub realZero (realSub jgX jgY) :=
          realEquiv_trans
            (realAdd_congr (realEquiv_refl (realNeg jgX)) (realEquiv_symm (realNeg_neg jgY)))
            (realEquiv_trans
              (realEquiv_symm (realNeg_add jgX (realNeg jgY)))
              (realEquiv_symm (realZero_add (realNeg (realSub jgX jgY)))))
        exact realEquiv_trans h1
          (realEquiv_trans
            (realAdd_congr (realAdd_neg_cancel (srcMid i))
              (realEquiv_trans h2 (realSub_congr (realEquiv_refl realZero) hJgDiff)))
            (realZero_add (realSub (zeroSrc i) jgD)))
      exact realEquiv_trans hLhsDiff
        (realEquiv_trans
          (realSub_congr (hStep.stepMna i) (hStepY.stepMna i))
          (realEquiv_trans
            (realEquiv_symm
              (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub
                h (realSub (srcMid i) jgX) (realSub (srcMid i) jgY)))
            (realMul_congr (realEquiv_refl h) hCancelSrc)))
  have hDiffBal := (linearMnaMidpoint_symplectic_energy_balance hSymC hSkewJ hDiffStep).2.1
  have hZeroDot : cmoDot V dMid zeroSrc ≈ᵣ realZero :=
    realEquiv_trans
      (cmoFinSum_congr V (fun i => realMul_zero_right (dMid i)))
      (cmoFinSum_zero V)
  have hDiffDissEq :
      realSub (mnaQuadForm V C dNext) (mnaQuadForm V C dPrev) ≈ᵣ
        realNeg (realMul twoH (mnaQuadForm V G dMid)) :=
    realEquiv_trans hDiffBal
      (realEquiv_trans
        (realMul_congr (realEquiv_refl twoH)
          (realEquiv_trans
            (realSub_congr hZeroDot (realEquiv_refl _))
            (realZero_sub (mnaQuadForm V G dMid))))
        (realMul_neg_right twoH (mnaQuadForm V G dMid)))
  have hDiffDissNn : realZero ≤ᵣ realMul twoH (mnaQuadForm V G dMid) :=
    realMul_nonneg hTwoHNn (hPsdG dMid)
  have hDiffSubNn :
      realZero ≤ᵣ realSub (mnaQuadForm V C dPrev) (mnaQuadForm V C dNext) := by
    have hFlip :
        realSub (mnaQuadForm V C dPrev) (mnaQuadForm V C dNext) ≈ᵣ
          realNeg (realSub (mnaQuadForm V C dNext) (mnaQuadForm V C dPrev)) :=
      realEquiv_symm
        (realEquiv_trans
          (realNeg_add (mnaQuadForm V C dNext) (realNeg (mnaQuadForm V C dPrev)))
          (realEquiv_trans
            (realAdd_congr (realEquiv_refl _) (realNeg_neg (mnaQuadForm V C dPrev)))
            (realAdd_comm (realNeg (mnaQuadForm V C dNext)) (mnaQuadForm V C dPrev))))
    have hEqDiss :
        realSub (mnaQuadForm V C dPrev) (mnaQuadForm V C dNext) ≈ᵣ
          realMul twoH (mnaQuadForm V G dMid) :=
      realEquiv_trans hFlip
        (realEquiv_trans (realNeg_congr hDiffDissEq) (realNeg_neg _))
    exact realLe_congr (realEquiv_refl realZero) (realEquiv_symm hEqDiss) hDiffDissNn
  exact ⟨hDiffDissEq, realLe_of_realSub_nonneg hDiffSubNn⟩

/-! ## Part 4: Symplectic Two-Port Courant–Dirac Structures & Continuum Power Conservation -/

section CourantDiracTwoPortTheory

universe u u2

/-- Setoid-congruent 2-port Courant–Dirac effort-flow relation over any `USetoidCommRing R`. -/
structure UDiracTwoPort {S : SetoidCarrier.{u}} (_R : USetoidCommRing S) : Type u where
  rel : S.Carrier → S.Carrier → S.Carrier → S.Carrier → Prop
  rel_congr : ∀ {e1 e1' f1 f1' e2 e2' f2 f2' : S.Carrier},
    S.equiv e1 e1' → S.equiv f1 f1' → S.equiv e2 e2' → S.equiv f2 f2' →
    rel e1 f1 e2 f2 → rel e1' f1' e2' f2'

/-- Total inward Tellegen bilinear power pairing `e1 * f1 + e2 * f2` of a 2-port state. -/
def uDiracTwoPortPower {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (e1 f1 e2 f2 : S.Carrier) : S.Carrier :=
  R.add (R.mul e1 f1) (R.mul e2 f2)

/-- Isotropic (power-conserving) 2-port Courant–Dirac relation `e1 * f1 + e2 * f2 ≈ 0`. -/
def IsUDiracIsotropicTwoPort {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (D : UDiracTwoPort R) : Prop :=
  ∀ e1 f1 e2 f2 : S.Carrier,
    D.rel e1 f1 e2 f2 → S.equiv (uDiracTwoPortPower R e1 f1 e2 f2) R.zero

/-- Ideal 2-port transformer of ratio `n` (`e2 ≈ n * e1`, `f1 ≈ -(n * f2)`). -/
def uIdealTransformerTwoPort {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (n : S.Carrier) : UDiracTwoPort R where
  rel := fun e1 f1 e2 f2 =>
    S.equiv e2 (R.mul n e1) ∧ S.equiv f1 (R.neg (R.mul n f2))
  rel_congr := fun he1 hf1 he2 hf2 ⟨he, hf⟩ =>
    ⟨S.trans (S.symm he2) (S.trans he (R.mul_congr (S.refl n) he1)),
     S.trans (S.symm hf1) (S.trans hf (R.neg_congr (R.mul_congr (S.refl n) hf2)))⟩

/-- Ideal 2-port symplectic Tellegen gyrator of modulus `g` (`e1 ≈ -(g * f2)`, `e2 ≈ g * f1`). -/
def uSymplecticGyratorTwoPort {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (g : S.Carrier) : UDiracTwoPort R where
  rel := fun e1 f1 e2 f2 =>
    S.equiv e1 (R.neg (R.mul g f2)) ∧ S.equiv e2 (R.mul g f1)
  rel_congr := fun he1 hf1 he2 hf2 ⟨he1_eq, he2_eq⟩ =>
    ⟨S.trans (S.symm he1) (S.trans he1_eq (R.neg_congr (R.mul_congr (S.refl g) hf2))),
     S.trans (S.symm he2) (S.trans he2_eq (R.mul_congr (S.refl g) hf1))⟩

/-- Cascade interconnection of two 2-port Courant–Dirac relations `D1` and `D2`. -/
def uDiracCascadeTwoPort {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (D1 D2 : UDiracTwoPort R) : UDiracTwoPort R where
  rel := fun e1 f1 e2 f2 =>
    ∃ em fm : S.Carrier, D1.rel e1 f1 em fm ∧ D2.rel em (R.neg fm) e2 f2
  rel_congr := fun he1 hf1 he2 hf2 ⟨em, fm, h1, h2⟩ =>
    ⟨em, fm,
     D1.rel_congr he1 hf1 (S.refl em) (S.refl fm) h1,
     D2.rel_congr (S.refl em) (S.refl (R.neg fm)) he2 hf2 h2⟩

/-- Parallel interconnection of two 2-port Courant–Dirac relations `D1` and `D2`. -/
def uDiracParallelTwoPort {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (D1 D2 : UDiracTwoPort R) : UDiracTwoPort R where
  rel := fun e1 f1 e2 f2 =>
    ∃ f1a f2a f1b f2b : S.Carrier,
      S.equiv f1 (R.add f1a f1b) ∧
      S.equiv f2 (R.add f2a f2b) ∧
      D1.rel e1 f1a e2 f2a ∧
      D2.rel e1 f1b e2 f2b
  rel_congr := fun he1 hf1 he2 hf2 ⟨f1a, f2a, f1b, f2b, hf1_eq, hf2_eq, h1, h2⟩ =>
    ⟨f1a, f2a, f1b, f2b,
     S.trans (S.symm hf1) hf1_eq,
     S.trans (S.symm hf2) hf2_eq,
     D1.rel_congr he1 (S.refl f1a) he2 (S.refl f2a) h1,
     D2.rel_congr he1 (S.refl f1b) he2 (S.refl f2b) h2⟩

/-- Ideal transformer and symplectic gyrator isotropic power-orthogonality over any `USetoidCommRing R`. -/
theorem uDirac_transformer_and_gyrator_isotropic {S : SetoidCarrier.{u}}
    (R : USetoidCommRing S) (n g : S.Carrier) :
    IsUDiracIsotropicTwoPort R (uIdealTransformerTwoPort R n) ∧
    IsUDiracIsotropicTwoPort R (uSymplecticGyratorTwoPort R g) := by
  refine ⟨fun e1 f1 e2 f2 ⟨he2, hf1⟩ => ?_, fun e1 f1 e2 f2 ⟨he1, he2⟩ => ?_⟩
  · have hsub : S.equiv (uDiracTwoPortPower R e1 f1 e2 f2)
        (R.add (R.mul e1 (R.neg (R.mul n f2))) (R.mul (R.mul n e1) f2)) :=
      R.add_congr (R.mul_congr (S.refl e1) hf1) (R.mul_congr he2 (S.refl f2))
    have hcancel : S.equiv
        (R.add (R.mul e1 (R.neg (R.mul n f2))) (R.mul (R.mul n e1) f2)) R.zero := by
      u_ring R [n, e1, f2] (e1 * -(n * f2) + (n * e1) * f2) = 0
    exact S.trans hsub hcancel
  · have hsub : S.equiv (uDiracTwoPortPower R e1 f1 e2 f2)
        (R.add (R.mul (R.neg (R.mul g f2)) f1) (R.mul (R.mul g f1) f2)) :=
      R.add_congr (R.mul_congr he1 (S.refl f1)) (R.mul_congr he2 (S.refl f2))
    have hcancel : S.equiv
        (R.add (R.mul (R.neg (R.mul g f2)) f1) (R.mul (R.mul g f1) f2)) R.zero := by
      u_ring R [g, f1, f2] (-(g * f2) * f1 + (g * f1) * f2) = 0
    exact S.trans hsub hcancel

/-- Cascade and parallel closure of isotropic Courant–Dirac two-ports over any `USetoidCommRing R`. -/
theorem uDirac_cascade_and_parallel_preserve_isotropy {S : SetoidCarrier.{u}}
    (R : USetoidCommRing S) {D1 D2 : UDiracTwoPort R}
    (hD1 : IsUDiracIsotropicTwoPort R D1)
    (hD2 : IsUDiracIsotropicTwoPort R D2) :
    IsUDiracIsotropicTwoPort R (uDiracCascadeTwoPort R D1 D2) ∧
    IsUDiracIsotropicTwoPort R (uDiracParallelTwoPort R D1 D2) := by
  refine ⟨fun e1 f1 e2 f2 ⟨em, fm, h1, h2⟩ => ?_,
          fun e1 f1 e2 f2 ⟨f1a, f2a, f1b, f2b, hf1, hf2, h1, h2⟩ => ?_⟩
  · have hsplit : S.equiv (uDiracTwoPortPower R e1 f1 e2 f2)
        (R.add (uDiracTwoPortPower R e1 f1 em fm)
               (uDiracTwoPortPower R em (R.neg fm) e2 f2)) := by
      u_ring R [e1, f1, e2, f2, em, fm]
        (e1 * f1 + e2 * f2) = ((e1 * f1 + em * fm) + (em * (-fm) + e2 * f2))
    exact S.trans hsplit
      (S.trans (R.add_congr (hD1 e1 f1 em fm h1) (hD2 em (R.neg fm) e2 f2 h2))
               (R.add_zero R.zero))
  · have hsub : S.equiv (uDiracTwoPortPower R e1 f1 e2 f2)
        (R.add (R.mul e1 (R.add f1a f1b)) (R.mul e2 (R.add f2a f2b))) :=
      R.add_congr (R.mul_congr (S.refl e1) hf1) (R.mul_congr (S.refl e2) hf2)
    have hdist : S.equiv
        (R.add (R.mul e1 (R.add f1a f1b)) (R.mul e2 (R.add f2a f2b)))
        (R.add (uDiracTwoPortPower R e1 f1a e2 f2a)
               (uDiracTwoPortPower R e1 f1b e2 f2b)) := by
      u_ring R [e1, e2, f1a, f1b, f2a, f2b]
        (e1 * (f1a + f1b) + e2 * (f2a + f2b)) = ((e1 * f1a + e2 * f2a) + (e1 * f1b + e2 * f2b))
    exact S.trans hsub
      (S.trans hdist
        (S.trans (R.add_congr (hD1 e1 f1a e2 f2a h1) (hD2 e1 f1b e2 f2b h2))
                 (R.add_zero R.zero)))

/-- Symplectic two-port interconnection algebra, Tellegen double-gyrator transformer duality,
    and functorial `URingHom` power conservation. -/
theorem uDirac_symplectic_twoport_interconnection_conservation
    {S : SetoidCarrier.{u}} {S2 : SetoidCarrier.{u2}}
    (R : USetoidCommRing S) {R2 : USetoidCommRing S2}
    (φ : URingHom R R2)
    (n1 n2 g1 g1Inv g2 : S.Carrier)
    (hg1 : S.equiv (R.mul g1 g1Inv) R.one) :
    (∀ e1 f1 e2 f2 : S.Carrier,
      (uDiracCascadeTwoPort R (uIdealTransformerTwoPort R n1)
                              (uIdealTransformerTwoPort R n2)).rel e1 f1 e2 f2 ↔
      (uIdealTransformerTwoPort R (R.mul n1 n2)).rel e1 f1 e2 f2) ∧
    (∀ e1 f1 e2 f2 : S.Carrier,
      (uDiracCascadeTwoPort R (uSymplecticGyratorTwoPort R g1)
                              (uIdealTransformerTwoPort R n1)).rel e1 f1 e2 f2 ↔
      (uSymplecticGyratorTwoPort R (R.mul n1 g1)).rel e1 f1 e2 f2) ∧
    (∀ e1 f1 e2 f2 : S.Carrier,
      (uDiracCascadeTwoPort R (uSymplecticGyratorTwoPort R g1)
                              (uSymplecticGyratorTwoPort R g2)).rel e1 f1 e2 f2 ↔
      (uIdealTransformerTwoPort R (R.mul g2 g1Inv)).rel e1 f1 e2 f2) ∧
    IsUDiracIsotropicTwoPort R
      (uDiracParallelTwoPort R
        (uDiracCascadeTwoPort R (uIdealTransformerTwoPort R n1) (uSymplecticGyratorTwoPort R g1))
        (uDiracCascadeTwoPort R (uSymplecticGyratorTwoPort R g2) (uIdealTransformerTwoPort R n2))) ∧
    (∀ (D : UDiracTwoPort R), IsUDiracIsotropicTwoPort R D →
      ∀ e1 f1 e2 f2 : S.Carrier, D.rel e1 f1 e2 f2 →
        S2.equiv (uDiracTwoPortPower R2 (φ.map.toFun e1) (φ.map.toFun f1)
                                        (φ.map.toFun e2) (φ.map.toFun f2)) R2.zero) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e1 f1 e2 f2
    constructor
    · intro ⟨em, fm, ⟨hem, hf1⟩, ⟨he2, hneg_fm⟩⟩
      have hfm : S.equiv fm (R.mul n2 f2) :=
        S.trans (S.symm (uRing_neg_neg R.toUSetoidRing fm))
          (S.trans (R.neg_congr hneg_fm) (uRing_neg_neg R.toUSetoidRing (R.mul n2 f2)))
      have he2_tot : S.equiv e2 (R.mul (R.mul n1 n2) e1) :=
        S.trans he2
          (S.trans (R.mul_congr (S.refl n2) hem)
            (by u_ring R [n1, n2, e1] (n2 * (n1 * e1)) = ((n1 * n2) * e1)))
      have hf1_tot : S.equiv f1 (R.neg (R.mul (R.mul n1 n2) f2)) :=
        S.trans hf1
          (S.trans (R.neg_congr (R.mul_congr (S.refl n1) hfm))
            (by u_ring R [n1, n2, f2] (-(n1 * (n2 * f2))) = (-((n1 * n2) * f2))))
      exact ⟨he2_tot, hf1_tot⟩
    · intro ⟨he2, hf1⟩
      refine ⟨R.mul n1 e1, R.mul n2 f2, ⟨S.refl _, ?_⟩, ⟨?_, S.refl _⟩⟩
      · exact S.trans hf1 (by u_ring R [n1, n2, f2] (-((n1 * n2) * f2)) = (-(n1 * (n2 * f2))))
      · exact S.trans he2 (by u_ring R [n1, n2, e1] ((n1 * n2) * e1) = (n2 * (n1 * e1)))
  · intro e1 f1 e2 f2
    constructor
    · intro ⟨em, fm, ⟨he1, hem⟩, ⟨he2, hneg_fm⟩⟩
      have hfm : S.equiv fm (R.mul n1 f2) :=
        S.trans (S.symm (uRing_neg_neg R.toUSetoidRing fm))
          (S.trans (R.neg_congr hneg_fm) (uRing_neg_neg R.toUSetoidRing (R.mul n1 f2)))
      have he1_tot : S.equiv e1 (R.neg (R.mul (R.mul n1 g1) f2)) :=
        S.trans he1
          (S.trans (R.neg_congr (R.mul_congr (S.refl g1) hfm))
            (by u_ring R [n1, g1, f2] (-(g1 * (n1 * f2))) = (-((n1 * g1) * f2))))
      have he2_tot : S.equiv e2 (R.mul (R.mul n1 g1) f1) :=
        S.trans he2
          (S.trans (R.mul_congr (S.refl n1) hem)
            (by u_ring R [n1, g1, f1] (n1 * (g1 * f1)) = ((n1 * g1) * f1)))
      exact ⟨he1_tot, he2_tot⟩
    · intro ⟨he1, he2⟩
      refine ⟨R.mul g1 f1, R.mul n1 f2, ⟨?_, S.refl _⟩, ⟨?_, S.refl _⟩⟩
      · exact S.trans he1 (by u_ring R [n1, g1, f2] (-((n1 * g1) * f2)) = (-(g1 * (n1 * f2))))
      · exact S.trans he2 (by u_ring R [n1, g1, f1] ((n1 * g1) * f1) = (n1 * (g1 * f1)))
  · intro e1 f1 e2 f2
    constructor
    · intro ⟨em, fm, ⟨he1, hem1⟩, ⟨hem2, he2⟩⟩
      have he2_tot : S.equiv e2 (R.mul (R.mul g2 g1Inv) e1) :=
        have hs1 : S.equiv (R.mul (R.mul g2 g1Inv) e1)
                           (R.mul (R.mul g2 g1Inv) (R.neg (R.mul g1 fm))) :=
          R.mul_congr (S.refl _) he1
        have hs2 : S.equiv (R.mul (R.mul g2 g1Inv) (R.neg (R.mul g1 fm)))
                           (R.mul (R.mul g1 g1Inv) (R.mul g2 (R.neg fm))) := by
          u_ring R [g1, g1Inv, g2, fm]
            ((g2 * g1Inv) * -(g1 * fm)) = ((g1 * g1Inv) * (g2 * (-fm)))
        have hs3 : S.equiv (R.mul (R.mul g1 g1Inv) (R.mul g2 (R.neg fm)))
                           (R.mul g2 (R.neg fm)) :=
          S.trans (R.mul_congr hg1 (S.refl _)) (R.one_mul _)
        S.trans he2 (S.symm (S.trans hs1 (S.trans hs2 hs3)))
      have hf1_tot : S.equiv f1 (R.neg (R.mul (R.mul g2 g1Inv) f2)) :=
        have h_em_eq : S.equiv (R.mul g1 f1) (R.neg (R.mul g2 f2)) :=
          S.trans (S.symm hem1) hem2
        have hs1 : S.equiv f1 (R.mul (R.mul g1 g1Inv) f1) :=
          S.trans (S.symm (R.one_mul f1)) (R.mul_congr (S.symm hg1) (S.refl f1))
        have hs2 : S.equiv (R.mul (R.mul g1 g1Inv) f1) (R.mul g1Inv (R.mul g1 f1)) := by
          u_ring R [g1, g1Inv, f1] ((g1 * g1Inv) * f1) = (g1Inv * (g1 * f1))
        have hs3 : S.equiv (R.mul g1Inv (R.mul g1 f1)) (R.mul g1Inv (R.neg (R.mul g2 f2))) :=
          R.mul_congr (S.refl g1Inv) h_em_eq
        have hs4 : S.equiv (R.mul g1Inv (R.neg (R.mul g2 f2)))
                           (R.neg (R.mul (R.mul g2 g1Inv) f2)) := by
          u_ring R [g1Inv, g2, f2] (g1Inv * -(g2 * f2)) = (-((g2 * g1Inv) * f2))
        S.trans hs1 (S.trans hs2 (S.trans hs3 hs4))
      exact ⟨he2_tot, hf1_tot⟩
    · intro ⟨he2, hf1⟩
      refine ⟨R.neg (R.mul g2 f2), R.neg (R.mul g1Inv e1), ⟨?_, ?_⟩, ⟨S.refl _, ?_⟩⟩
      · have hs1 : S.equiv (R.neg (R.mul g1 (R.neg (R.mul g1Inv e1))))
                           (R.mul (R.mul g1 g1Inv) e1) := by
          u_ring R [g1, g1Inv, e1] (-(g1 * -(g1Inv * e1))) = ((g1 * g1Inv) * e1)
        exact S.symm (S.trans hs1 (S.trans (R.mul_congr hg1 (S.refl e1)) (R.one_mul e1)))
      · have hs1 : S.equiv (R.mul g1 f1)
                           (R.mul g1 (R.neg (R.mul (R.mul g2 g1Inv) f2))) :=
          R.mul_congr (S.refl g1) hf1
        have hs2 : S.equiv (R.mul g1 (R.neg (R.mul (R.mul g2 g1Inv) f2)))
                           (R.mul (R.mul g1 g1Inv) (R.neg (R.mul g2 f2))) := by
          u_ring R [g1, g1Inv, g2, f2]
            (g1 * -((g2 * g1Inv) * f2)) = ((g1 * g1Inv) * -(g2 * f2))
        exact S.symm
          (S.trans hs1 (S.trans hs2 (S.trans (R.mul_congr hg1 (S.refl _)) (R.one_mul _))))
      · exact S.trans he2
          (by u_ring R [g2, g1Inv, e1] ((g2 * g1Inv) * e1) = (g2 * -(-(g1Inv * e1))))
  · have hT1G1 := (uDirac_cascade_and_parallel_preserve_isotropy R
      (uDirac_transformer_and_gyrator_isotropic R n1 g1).1
      (uDirac_transformer_and_gyrator_isotropic R n1 g1).2).1
    have hG2T2 := (uDirac_cascade_and_parallel_preserve_isotropy R
      (uDirac_transformer_and_gyrator_isotropic R n2 g2).2
      (uDirac_transformer_and_gyrator_isotropic R n2 g2).1).1
    exact (uDirac_cascade_and_parallel_preserve_isotropy R hT1G1 hG2T2).2
  · intro D hD e1 f1 e2 f2 hrel
    have hmap : S2.equiv
        (φ.map.toFun (uDiracTwoPortPower R e1 f1 e2 f2))
        (uDiracTwoPortPower R2 (φ.map.toFun e1) (φ.map.toFun f1)
                               (φ.map.toFun e2) (φ.map.toFun f2)) :=
      S2.trans (φ.map_add (R.mul e1 f1) (R.mul e2 f2))
        (R2.add_congr (φ.map_mul e1 f1) (φ.map_mul e2 f2))
    exact S2.trans (S2.symm hmap) (S2.trans (φ.map.congr (hD e1 f1 e2 f2 hrel)) φ.map_zero)

/-- Simultaneous specialization of 2-port Courant–Dirac power conservation to discrete
    `[NonOrderedField F]` (`e1 * f1 + e2 * f2 = 0`) and continuum `CauchyReal`. -/
theorem uDirac_nonOrderedField_and_continuum_twoport_balance
    {F : Type u} [NonOrderedField F] (nF gF e1 f1 e2 f2 : F)
    (nR gR : CauchyReal) :
    let RF := nonOrderedFieldToUCommRing F
    ((uDiracCascadeTwoPort RF (uIdealTransformerTwoPort RF nF)
                              (uSymplecticGyratorTwoPort RF gF)).rel e1 f1 e2 f2 →
      e1 * f1 + e2 * f2 = 0) ∧
    IsUDiracIsotropicTwoPort uCauchyRealCommRing
      (uDiracCascadeTwoPort uCauchyRealCommRing
        (uIdealTransformerTwoPort uCauchyRealCommRing nR)
        (uSymplecticGyratorTwoPort uCauchyRealCommRing gR)) := by
  let RF := nonOrderedFieldToUCommRing F
  refine ⟨fun h => ?_, ?_⟩
  · exact (uDirac_cascade_and_parallel_preserve_isotropy RF
      (uDirac_transformer_and_gyrator_isotropic RF nF gF).1
      (uDirac_transformer_and_gyrator_isotropic RF nF gF).2).1 e1 f1 e2 f2 h
  · exact (uDirac_cascade_and_parallel_preserve_isotropy uCauchyRealCommRing
      (uDirac_transformer_and_gyrator_isotropic uCauchyRealCommRing nR gR).1
      (uDirac_transformer_and_gyrator_isotropic uCauchyRealCommRing nR gR).2).1

end CourantDiracTwoPortTheory


end AxiomaticCircuits
