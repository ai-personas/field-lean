/-! ## Module 11: Saturating Ferromagnetic Inductors `Φ_L(i_L)` & Division-Free Hopkinson Reluctance -/

section FerromagneticInductorModule

variable {F : Type u} [OrderedField F]

/-- Flux-weighted path-average current law for a general nonlinear inductor `Phi_L(i)` and its
    emergent Legendre magnetic integral `U_L(i) = i Phi_L(i) - ∫₀ⁱ Phi_L(s) ds`:
    1. Equilibrium consistency: `i_bar i i = i`,
    2. Exact secant integral identity: `i_bar i0 i1 * (Phi_L i1 - Phi_L i0) = U_L i1 - U_L i0`. -/
structure NonlinearIndLaw (Phi_L U_L : F → F) (i_bar : F → F → F) : Prop where
  diag_eq   : ∀ i : F, i_bar i i = i
  secant_eq : ∀ i0 i1 : F, i_bar i0 i1 * (Phi_L i1 - Phi_L i0) = U_L i1 - U_L i0

/-- **Theorem 11.1 (`linear_satisfies_nonlinear_ind_law`)**:
    Every linear Faraday inductor `Phi_L(i) = L * i`, `U_L(i) = (L * i²) / 2` with Implicit Midpoint
    average current `i_bar(i0, i1) = (i1 + i0) / 2` satisfies `NonlinearIndLaw`. -/
theorem linear_satisfies_nonlinear_ind_law (L : F) :
    NonlinearIndLaw (fun i => L * i) (fun i => (L * sq i) / 2) (fun i0 i1 => (i1 + i0) / 2) := by
  refine ⟨?_, ?_⟩
  · intro i
    have h2i : i + i = 2 * i := by
      have h2 : (2 : F) = 1 + 1 := rfl
      rw [h2, add_mul, one_mul]
    rw [h2i, mul_comm 2 i, mul_div_cancel_right i two_ne_zero]
  · intro i0 i1
    rw [midpoint_quadratic_diff L i1 i0, ← mul_sub L i1 i0, mul_comm ((i1 + i0) / 2) (L * (i1 - i0))]

/-- Operational spin-1/2 paramagnetic / Brillouin-Weiss anhysteretic dipole alignment law `tanh`
    derived from Curie-Weiss magnetization experiments (`tanh 0 = 0`, strict monotonicity, and
    saturation bounds `-1 < tanh x < 1`). -/
structure BrillouinTanhLaw (tanh : F → F) : Prop where
  tanh_zero   : tanh 0 = 0
  strict_mono : ∀ x y : F, x < y → tanh x < tanh y
  lower_bound : ∀ x : F, -(1 : F) < tanh x
  upper_bound : ∀ x : F, tanh x < 1

/-- Saturating ferromagnetic coil flux linkage `Phi_L(i) = L_inf * i + Phi_sat * tanh(i / I_sat)`,
    where `L_inf = μ₀ N² A_c / ℓ_c > 0` is the irreducible vacuum Biot-Savart slope and `Phi_sat ≥ 0`
    is the saturated ferromagnetic domain contribution. -/
def phiTanh (L_inf Phi_sat i_sat_inv : F) (tanh : F → F) (i : F) : F :=
  L_inf * i + Phi_sat * tanh (i * i_sat_inv)

/-- **Theorem 11.2 (`phiTanh_strict_mono`)**:
    Because vacuum permeability satisfies `0 < L_inf` and paramagnetic alignment is monotone
    (`0 ≤ Phi_sat`), `phiTanh` is strictly increasing for all currents `i ∈ F`—even deep in core
    saturation! -/
theorem phiTanh_strict_mono {L_inf Phi_sat i_sat_inv : F} {tanh : F → F}
    (hL : (0 : F) < L_inf) (hPsat : (0 : F) ≤ Phi_sat) (hIsat : (0 : F) < i_sat_inv)
    (htanh : BrillouinTanhLaw tanh) :
    ∀ i0 i1 : F, i0 < i1 →
      phiTanh L_inf Phi_sat i_sat_inv tanh i0 < phiTanh L_inf Phi_sat i_sat_inv tanh i1 := by
  intro i0 i1 hlt
  apply lt_of_sub_pos
  unfold phiTanh
  have h_split :
      (L_inf * i1 + Phi_sat * tanh (i1 * i_sat_inv)) -
      (L_inf * i0 + Phi_sat * tanh (i0 * i_sat_inv)) =
      L_inf * (i1 - i0) + Phi_sat * (tanh (i1 * i_sat_inv) - tanh (i0 * i_sat_inv)) := by
    rw [← sub_add_sub_comm, ← mul_sub, ← mul_sub]
  rw [h_split]
  have h_air : (0 : F) < L_inf * (i1 - i0) := OrderedField.mul_pos hL (sub_pos_of_lt hlt)
  have hx : i0 * i_sat_inv < i1 * i_sat_inv := mul_lt_mul_of_pos_right hlt hIsat
  have h_dt : (0 : F) ≤ tanh (i1 * i_sat_inv) - tanh (i0 * i_sat_inv) :=
    le_of_lt (sub_pos_of_lt (htanh.strict_mono _ _ hx))
  exact add_pos_of_pos_of_nonneg h_air (mul_nonneg hPsat h_dt)

/-- Closed-form Legendre magnetic energy `U_L(i) = (1/2) L_inf i² + Phi_sat * I_sat * (x tanh x - logcosh x)`
    for a Brillouin-Weiss `tanh` ferromagnetic core (`x = i * i_sat_inv`). -/
def uTanh (L_inf Phi_sat I_sat i_sat_inv : F) (tanh logcosh : F → F) (i : F) : F :=
  (L_inf * sq i) / 2 + (Phi_sat * I_sat) * ((i * i_sat_inv) * tanh (i * i_sat_inv) - logcosh (i * i_sat_inv))

/-- Flux-weighted path-average current `i_bar(i0, i1)` for a Brillouin-Weiss `tanh` saturating core
    over any decidable `OrderedField F`. -/
def iBarTanh [DecidableEq F] (L_inf Phi_sat I_sat i_sat_inv : F) (tanh logcosh : F → F) (i0 i1 : F) : F :=
  if i1 = i0 then i0
  else
    (uTanh L_inf Phi_sat I_sat i_sat_inv tanh logcosh i1 -
     uTanh L_inf Phi_sat I_sat i_sat_inv tanh logcosh i0) /
    (phiTanh L_inf Phi_sat i_sat_inv tanh i1 -
     phiTanh L_inf Phi_sat i_sat_inv tanh i0)

/-- **Theorem 11.2b (`tanh_satisfies_nonlinear_ind_law`)**:
    Because `phiTanh` is strictly monotone (`L_inf > 0`), `phiTanh i1 - phiTanh i0 ≠ 0` for all
    `i1 ≠ i0`, so `phiTanh`, `uTanh`, and `iBarTanh` satisfy `NonlinearIndLaw` globally! -/
theorem tanh_satisfies_nonlinear_ind_law [DecidableEq F]
    {L_inf Phi_sat I_sat i_sat_inv : F} {tanh logcosh : F → F}
    (hL : (0 : F) < L_inf) (hPsat : (0 : F) ≤ Phi_sat) (hIsat : (0 : F) < i_sat_inv)
    (htanh : BrillouinTanhLaw tanh) :
    NonlinearIndLaw
      (phiTanh L_inf Phi_sat i_sat_inv tanh)
      (uTanh L_inf Phi_sat I_sat i_sat_inv tanh logcosh)
      (iBarTanh L_inf Phi_sat I_sat i_sat_inv tanh logcosh) := by
  refine ⟨?_, ?_⟩
  · intro i
    unfold iBarTanh
    rw [if_pos rfl]
  · intro i0 i1
    unfold iBarTanh
    by_cases h_eq : i1 = i0
    · rw [if_pos h_eq, h_eq, sub_self, sub_self, mul_zero]
    · rw [if_neg h_eq]
      have h_phi_ne :
          phiTanh L_inf Phi_sat i_sat_inv tanh i1 -
          phiTanh L_inf Phi_sat i_sat_inv tanh i0 ≠ 0 := by
        cases OrderedField.lt_trichotomy i0 i1 with
        | inl hlt =>
          exact ne_of_gt (sub_pos_of_lt (phiTanh_strict_mono hL hPsat hIsat htanh i0 i1 hlt))
        | inr hrest =>
          cases hrest with
          | inl heq => exact False.elim (h_eq heq.symm)
          | inr hgt =>
            intro hzero
            have hlt_phi := phiTanh_strict_mono hL hPsat hIsat htanh i1 i0 hgt
            have heq_phi := sub_eq_zero_iff.mp hzero
            rw [heq_phi] at hlt_phi
            exact OrderedField.lt_irrefl _ hlt_phi
      exact div_mul_cancel _ h_phi_ne

/-- **Theorem 11.3 (`phiTanh_core_saturation_bounds`)**:
    For `0 < Phi_sat`, the ferromagnetic core flux contribution `phiTanh i - L_inf * i` is strictly
    bounded inside `(-Phi_sat, +Phi_sat)` for all currents `i : F`. -/
theorem phiTanh_core_saturation_bounds {L_inf Phi_sat i_sat_inv : F} {tanh : F → F}
    (hPsat : (0 : F) < Phi_sat) (htanh : BrillouinTanhLaw tanh) (i : F) :
    -Phi_sat < phiTanh L_inf Phi_sat i_sat_inv tanh i - L_inf * i ∧
    phiTanh L_inf Phi_sat i_sat_inv tanh i - L_inf * i < Phi_sat := by
  have h_diff : phiTanh L_inf Phi_sat i_sat_inv tanh i - L_inf * i =
      Phi_sat * tanh (i * i_sat_inv) := by
    unfold phiTanh
    rw [add_comm (L_inf * i) _, add_sub_cancel]
  rw [h_diff]
  refine ⟨?_, ?_⟩
  · have h_low := mul_lt_mul_of_pos_left (htanh.lower_bound (i * i_sat_inv)) hPsat
    have h_m1 : Phi_sat * (-(1 : F)) = -Phi_sat := by
      rw [mul_neg, mul_one]
    rw [h_m1] at h_low
    exact h_low
  · have h_up := mul_lt_mul_of_pos_left (htanh.upper_bound (i * i_sat_inv)) hPsat
    rw [mul_one] at h_up
    exact h_up

/-- Flux-parameterized Hopkinson saturating reluctance law `i_L(Φ) = Γ₀ Φ + β Φ³` (`0 < Γ₀ = L₀⁻¹`,
    `0 ≤ β`), modeling superlinear magnetomotive force `N i_L` as core flux `Φ` saturates. -/
def iHopkinson (Gamma0 beta phi : F) : F :=
  Gamma0 * phi + beta * (phi * sq phi)

/-- Emergent magnetic stored integral `W_L(Φ) = ∫₀^Φ i_L(ξ) dξ = (1/2) Γ₀ Φ² + (1/4) β Φ⁴`. -/
def wHopkinson (Gamma0 beta phi : F) : F :=
  (Gamma0 * sq phi) / 2 + (beta * sq (sq phi)) / 4

/-- Pure polynomial (ZERO-division!) flux-weighted path-average current `i_bar(Φ₀, Φ₁)`. -/
def iBarHopkinson (Gamma0 beta phi0 phi1 : F) : F :=
  (Gamma0 * (phi1 + phi0)) / 2 + ((beta * (phi1 + phi0)) * (sq phi1 + sq phi0)) / 4

/-- **Theorem 11.4 (`iHopkinson_strict_mono`)**:
    The Hopkinson saturating reluctance curve `i_L(Φ) = Γ₀ Φ + β Φ³` is strictly monotone
    for all `0 < Γ₀` and `0 ≤ β`. -/
theorem iHopkinson_strict_mono {Gamma0 beta : F} (hG : (0 : F) < Gamma0) (hb : (0 : F) ≤ beta) :
    ∀ phi0 phi1 : F, phi0 < phi1 → iHopkinson Gamma0 beta phi0 < iHopkinson Gamma0 beta phi1 :=
  qCubic_strict_mono hG hb

/-- **Theorem 11.5 (`hopkinson_flux_discrete_gradient`)**:
    `iBarHopkinson` requires ZERO division by `Φ₁ - Φ₀`, reduces identically to `iHopkinson Φ`
    at `Φ₁ = Φ₀ = Φ`, and satisfies `iBarHopkinson Φ₀ Φ₁ * (Φ₁ - Φ₀) = W_L(Φ₁) - W_L(Φ₀)`! -/
theorem hopkinson_flux_discrete_gradient (Gamma0 beta : F) :
    (∀ phi : F, iBarHopkinson Gamma0 beta phi phi = iHopkinson Gamma0 beta phi) ∧
    (∀ phi0 phi1 : F,
      iBarHopkinson Gamma0 beta phi0 phi1 * (phi1 - phi0) =
        wHopkinson Gamma0 beta phi1 - wHopkinson Gamma0 beta phi0) := by
  refine ⟨?_, ?_⟩
  · intro phi
    unfold iBarHopkinson iHopkinson
    have h2p : phi + phi = 2 * phi := by
      have h2 : (2 : F) = 1 + 1 := rfl
      rw [h2, add_mul, one_mul]
    have h2sq : sq phi + sq phi = 2 * sq phi := by
      have h2 : (2 : F) = 1 + 1 := rfl
      rw [h2, add_mul, one_mul]
    have t1 : (Gamma0 * (phi + phi)) / 2 = Gamma0 * phi := by
      rw [h2p, ← mul_assoc Gamma0 2 phi, mul_comm Gamma0 2, mul_assoc 2 Gamma0 phi,
          mul_comm 2 (Gamma0 * phi), mul_div_cancel_right _ two_ne_zero]
    have t2 : ((beta * (phi + phi)) * (sq phi + sq phi)) / 4 = beta * (phi * sq phi) := by
      apply eq_of_mul_right_cancel four_ne_zero
      rw [div_mul_cancel _ four_ne_zero, h2p, h2sq]
      have h22 : (2 : F) * 2 = 4 := by
        show ((1 : F) + 1) * (1 + 1) = (1 + 1) + (1 + 1)
        rw [mul_add, add_mul, one_mul]
      calc (beta * (2 * phi)) * (2 * sq phi)
        _ = (beta * phi) * ((2 * 2) * sq phi) := by
            rw [mul_comm 2 phi, ← mul_assoc beta phi 2,
                mul_assoc (beta * phi) 2 (2 * sq phi), ← mul_assoc 2 2 (sq phi)]
        _ = (beta * (phi * sq phi)) * 4 := by
            rw [h22, mul_comm 4 (sq phi), ← mul_assoc (beta * phi) (sq phi) 4,
                mul_assoc beta phi (sq phi)]
    rw [t1, t2]
  · intro phi0 phi1
    unfold iBarHopkinson wHopkinson
    apply eq_of_mul_right_cancel four_ne_zero
    have h4_2 : (4 : F) = 2 * 2 := by
      show (1 + 1) + (1 + 1) = (1 + 1) * (1 + 1)
      rw [mul_add, add_mul, one_mul]
    have h_half4 : ∀ X : F, (X / 2) * 4 = X * 2 := by
      intro X
      rw [h4_2, ← mul_assoc (X / 2) 2 2, div_mul_cancel X two_ne_zero]
    have h_diff2 : (phi1 + phi0) * (phi1 - phi0) = sq phi1 - sq phi0 := by
      unfold sq
      calc (phi1 + phi0) * (phi1 - phi0)
        _ = (phi1 + phi0) * phi1 - (phi1 + phi0) * phi0 := mul_sub _ _ _
        _ = (phi1 * phi1 - phi1 * phi0) + (phi0 * phi1 - phi0 * phi0) := by
            rw [add_mul, add_mul, ← sub_add_sub_comm]
        _ = phi1 * phi1 - phi0 * phi0 := by rw [mul_comm phi0 phi1, sub_add_sub_cancel]
    have h_diff4 : ((phi1 + phi0) * (sq phi1 + sq phi0)) * (phi1 - phi0) =
        sq (sq phi1) - sq (sq phi0) := by
      calc ((phi1 + phi0) * (sq phi1 + sq phi0)) * (phi1 - phi0)
        _ = (sq phi1 + sq phi0) * ((phi1 + phi0) * (phi1 - phi0)) := by
            rw [mul_comm (phi1 + phi0) (sq phi1 + sq phi0), mul_assoc]
        _ = (sq phi1 + sq phi0) * (sq phi1 - sq phi0) := by rw [h_diff2]
        _ = sq (sq phi1) - sq (sq phi0) := by
            unfold sq
            calc (phi1 * phi1 + phi0 * phi0) * (phi1 * phi1 - phi0 * phi0)
              _ = (phi1 * phi1 + phi0 * phi0) * (phi1 * phi1) -
                  (phi1 * phi1 + phi0 * phi0) * (phi0 * phi0) := mul_sub _ _ _
              _ = ((phi1 * phi1) * (phi1 * phi1) - (phi1 * phi1) * (phi0 * phi0)) +
                  ((phi0 * phi0) * (phi1 * phi1) - (phi0 * phi0) * (phi0 * phi0)) := by
                  rw [add_mul, add_mul, ← sub_add_sub_comm]
              _ = (phi1 * phi1) * (phi1 * phi1) - (phi0 * phi0) * (phi0 * phi0) := by
                  rw [mul_comm (phi0 * phi0) (phi1 * phi1), sub_add_sub_cancel]
    calc ((((Gamma0 * (phi1 + phi0)) / 2) +
           (((beta * (phi1 + phi0)) * (sq phi1 + sq phi0)) / 4)) * (phi1 - phi0)) * 4
      _ = (((Gamma0 * (phi1 + phi0)) / 2) * 4 +
           (((beta * (phi1 + phi0)) * (sq phi1 + sq phi0)) / 4) * 4) * (phi1 - phi0) := by
          rw [mul_assoc, mul_comm (phi1 - phi0) 4, ← mul_assoc, add_mul]
      _ = ((Gamma0 * (phi1 + phi0)) * 2 +
           (beta * (phi1 + phi0)) * (sq phi1 + sq phi0)) * (phi1 - phi0) := by
          rw [h_half4, div_mul_cancel _ four_ne_zero]
      _ = (Gamma0 * (sq phi1 - sq phi0)) * 2 + beta * (sq (sq phi1) - sq (sq phi0)) := by
          have g1 : ((Gamma0 * (phi1 + phi0)) * 2) * (phi1 - phi0) =
              (Gamma0 * (sq phi1 - sq phi0)) * 2 := by
            calc ((Gamma0 * (phi1 + phi0)) * 2) * (phi1 - phi0)
              _ = (Gamma0 * (phi1 + phi0)) * (2 * (phi1 - phi0)) := mul_assoc _ 2 (phi1 - phi0)
              _ = (Gamma0 * (phi1 + phi0)) * ((phi1 - phi0) * 2) := by rw [mul_comm 2 (phi1 - phi0)]
              _ = ((Gamma0 * (phi1 + phi0)) * (phi1 - phi0)) * 2 := (mul_assoc _ (phi1 - phi0) 2).symm
              _ = (Gamma0 * ((phi1 + phi0) * (phi1 - phi0))) * 2 := by
                  rw [mul_assoc Gamma0 (phi1 + phi0) (phi1 - phi0)]
              _ = (Gamma0 * (sq phi1 - sq phi0)) * 2 := by rw [h_diff2]
          have g2 : ((beta * (phi1 + phi0)) * (sq phi1 + sq phi0)) * (phi1 - phi0) =
              beta * (sq (sq phi1) - sq (sq phi0)) := by
            calc ((beta * (phi1 + phi0)) * (sq phi1 + sq phi0)) * (phi1 - phi0)
              _ = (beta * ((phi1 + phi0) * (sq phi1 + sq phi0))) * (phi1 - phi0) := by
                  rw [mul_assoc beta (phi1 + phi0) (sq phi1 + sq phi0)]
              _ = beta * (((phi1 + phi0) * (sq phi1 + sq phi0)) * (phi1 - phi0)) :=
                  mul_assoc beta _ (phi1 - phi0)
              _ = beta * (sq (sq phi1) - sq (sq phi0)) := by rw [h_diff4]
          rw [add_mul, g1, g2]
      _ = (((Gamma0 * sq phi1) / 2 + (beta * sq (sq phi1)) / 4) -
           ((Gamma0 * sq phi0) / 2 + (beta * sq (sq phi0)) / 4)) * 4 := by
          rw [sub_mul, add_mul, add_mul, h_half4, h_half4,
              div_mul_cancel _ four_ne_zero, div_mul_cancel _ four_ne_zero,
              ← sub_add_sub_comm, ← sub_mul, ← mul_sub Gamma0, ← mul_sub beta]

end FerromagneticInductorModule
