/-! ## Module 14: Coupled Two-Winding Saturating Ferromagnetic Transformer & Coupled Discrete Gradient -/

section SaturatingTransformerModule

variable {F : Type u} [OrderedField F]

/-- Ampère's total shared-core magnetomotive force `ℱ(i₁, i₂) = N₁ i₁ + N₂ i₂`. -/
def txMMF (N1 N2 i1 i2 : F) : F :=
  N1 * i1 + N2 * i2

/-- Primary winding total flux linkage `Φ₁(i₁, i₂) = L_{ℓ1} i₁ + N₁ φ_c(N₁ i₁ + N₂ i₂)`,
    combining irreducible primary leakage inductance `L_{ℓ1} > 0` with `N₁` turns linking the
    shared saturating ferromagnetic core flux `φ_c(ℱ)`. -/
def txPhi1 (Ll1 N1 N2 : F) (phi_c : F → F) (i1 i2 : F) : F :=
  Ll1 * i1 + N1 * phi_c (txMMF N1 N2 i1 i2)

/-- Secondary winding total flux linkage `Φ₂(i₁, i₂) = L_{ℓ2} i₂ + N₂ φ_c(N₁ i₁ + N₂ i₂)`. -/
def txPhi2 (Ll2 N1 N2 : F) (phi_c : F → F) (i1 i2 : F) : F :=
  Ll2 * i2 + N2 * phi_c (txMMF N1 N2 i1 i2)

/-- Total magnetic stored energy of the two-winding saturating transformer:
    `U_tx(i₁, i₂) = ((1/2) L_{ℓ1} i₁² + (1/2) L_{ℓ2} i₂²) + U_c(N₁ i₁ + N₂ i₂)`. -/
def txStoredEnergy (Ll1 Ll2 N1 N2 : F) (U_c : F → F) (i1 i2 : F) : F :=
  ((Ll1 * sq i1) / 2 + (Ll2 * sq i2) / 2) + U_c (txMMF N1 N2 i1 i2)

/-- **Theorem 14.1 (`transformer_emergent_reciprocity`)**:
    Incremental cross-winding mutual inductance symmetry `M₁₂(ℱ) = N₁ (N₂ φ_c'(ℱ)) = N₂ (N₁ φ_c'(ℱ)) = M₂₁(ℱ)`
    emerges purely from Ampère MMF superposition `ℱ = N₁ i₁ + N₂ i₂` and field multiplication
    commutativity/associativity—requiring ZERO energy, Lagrangian, or Hamiltonian postulates! -/
theorem transformer_emergent_reciprocity (N1 N2 dphi_c : F) :
    N1 * (N2 * dphi_c) = N2 * (N1 * dphi_c) := by
  rw [← mul_assoc N1 N2 dphi_c, mul_comm N1 N2, mul_assoc N2 N1 dphi_c]

/-- **Theorem 14.2 (`transformer_inductance_pos_def`)**:
    Whenever primary and secondary leakage inductances satisfy `0 < Ll1`, `0 < Ll2` and the
    ferromagnetic core differential permeance is non-negative (`0 ≤ dphi_c`, including deep core
    saturation `dphi_c → 0`), the incremental inductance quadratic form
    `(Ll1 * ξ₁² + Ll2 * ξ₂²) + dphi_c * (N₁ ξ₁ + N₂ ξ₂)²` is STRICTLY POSITIVE for every non-zero
    perturbation `(ξ₁, ξ₂) ≠ (0, 0)`! -/
theorem transformer_inductance_pos_def {Ll1 Ll2 dphi_c : F} (N1 N2 : F) {xi1 xi2 : F}
    (hLl1 : (0 : F) < Ll1) (hLl2 : (0 : F) < Ll2) (hdphi : (0 : F) ≤ dphi_c)
    (hxi : xi1 ≠ 0 ∨ xi2 ≠ 0) :
    (0 : F) < (Ll1 * sq xi1 + Ll2 * sq xi2) + dphi_c * sq (N1 * xi1 + N2 * xi2) := by
  have h_core : (0 : F) ≤ dphi_c * sq (N1 * xi1 + N2 * xi2) :=
    mul_nonneg hdphi (sq_nonneg (N1 * xi1 + N2 * xi2))
  have h_leak : (0 : F) < Ll1 * sq xi1 + Ll2 * sq xi2 := by
    cases hxi with
    | inl h1 =>
      exact add_pos_of_pos_of_nonneg
        (OrderedField.mul_pos hLl1 (sq_pos_of_ne_zero h1))
        (mul_nonneg (le_of_lt hLl2) (sq_nonneg xi2))
    | inr h2 =>
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (le_of_lt hLl1) (sq_nonneg xi1))
        (OrderedField.mul_pos hLl2 (sq_pos_of_ne_zero h2))
  exact add_pos_of_pos_of_nonneg h_leak h_core

/-- Exact `2 × 2` determinant expansion for the incremental inductance matrix
    `L₁₁ = Ll1 + N₁² dphi_c`, `L₂₂ = Ll2 + N₂² dphi_c`, `L₁₂ = N₁ (N₂ dphi_c)`:
    the nonlinear `dphi_c²` terms cancel identically, leaving `Ll1 * Ll2 + (Ll1 * N₂² + Ll2 * N₁²) * dphi_c`. -/
theorem transformer_det_expand (Ll1 Ll2 N1 N2 dphi_c : F) :
    (Ll1 + sq N1 * dphi_c) * (Ll2 + sq N2 * dphi_c) - sq (N1 * (N2 * dphi_c)) =
      Ll1 * Ll2 + (Ll1 * sq N2 + Ll2 * sq N1) * dphi_c := by
  have h_cancel : (sq N1 * dphi_c) * (sq N2 * dphi_c) = sq (N1 * (N2 * dphi_c)) := by
    unfold sq
    calc ((N1 * N1) * dphi_c) * ((N2 * N2) * dphi_c)
      _ = ((N1 * N1) * (N2 * N2)) * (dphi_c * dphi_c) := mul_mul_mul_comm _ dphi_c _ dphi_c
      _ = ((N1 * N2) * (N1 * N2)) * (dphi_c * dphi_c) := by rw [mul_mul_mul_comm N1 N1 N2 N2]
      _ = ((N1 * N2) * dphi_c) * ((N1 * N2) * dphi_c) :=
          mul_mul_mul_comm (N1 * N2) (N1 * N2) dphi_c dphi_c
      _ = (N1 * (N2 * dphi_c)) * (N1 * (N2 * dphi_c)) := by
          rw [mul_assoc N1 N2 dphi_c]
  calc (Ll1 + sq N1 * dphi_c) * (Ll2 + sq N2 * dphi_c) - sq (N1 * (N2 * dphi_c))
    _ = ((Ll1 * Ll2 + Ll1 * (sq N2 * dphi_c)) +
         ((sq N1 * dphi_c) * Ll2 + (sq N1 * dphi_c) * (sq N2 * dphi_c))) -
        sq (N1 * (N2 * dphi_c)) := by
        rw [add_mul, mul_add, mul_add]
    _ = ((Ll1 * Ll2 + (Ll1 * (sq N2 * dphi_c) + (sq N1 * dphi_c) * Ll2)) +
         sq (N1 * (N2 * dphi_c))) - sq (N1 * (N2 * dphi_c)) := by
        rw [h_cancel, ← add_assoc (Ll1 * Ll2 + Ll1 * (sq N2 * dphi_c)) ((sq N1 * dphi_c) * Ll2) _,
            add_assoc (Ll1 * Ll2) (Ll1 * (sq N2 * dphi_c)) ((sq N1 * dphi_c) * Ll2)]
    _ = Ll1 * Ll2 + (Ll1 * (sq N2 * dphi_c) + (sq N1 * dphi_c) * Ll2) :=
        add_sub_cancel _ _
    _ = Ll1 * Ll2 + (Ll1 * sq N2 + Ll2 * sq N1) * dphi_c := by
        have h1 : Ll1 * (sq N2 * dphi_c) = (Ll1 * sq N2) * dphi_c :=
          (mul_assoc Ll1 (sq N2) dphi_c).symm
        have h2 : (sq N1 * dphi_c) * Ll2 = (Ll2 * sq N1) * dphi_c := by
          rw [mul_comm (sq N1 * dphi_c) Ll2, ← mul_assoc Ll2 (sq N1) dphi_c]
        rw [h1, h2, ← add_mul]

/-- **Theorem 14.3 (`transformer_det_pos`)**:
    For `0 < Ll1`, `0 < Ll2`, and `0 ≤ dphi_c`, the incremental inductance determinant
    `Ll1 * Ll2 + (Ll1 * N₂² + Ll2 * N₁²) * dphi_c` is STRICTLY POSITIVE (`0 < det L_inc`) globally—even
    along zero-MMF modes (`N₁ ξ₁ + N₂ ξ₂ = 0`) or deep in ferromagnetic core saturation (`dphi_c ≥ 0`),
    guaranteeing unconditional ODE & implicit-step invertibility! -/
theorem transformer_det_pos {Ll1 Ll2 dphi_c : F} (N1 N2 : F)
    (hLl1 : (0 : F) < Ll1) (hLl2 : (0 : F) < Ll2) (hdphi : (0 : F) ≤ dphi_c) :
    (0 : F) < Ll1 * Ll2 + (Ll1 * sq N2 + Ll2 * sq N1) * dphi_c := by
  have h_ll : (0 : F) < Ll1 * Ll2 := OrderedField.mul_pos hLl1 hLl2
  have h_coeff : (0 : F) ≤ Ll1 * sq N2 + Ll2 * sq N1 :=
    add_nonneg
      (mul_nonneg (le_of_lt hLl1) (sq_nonneg N2))
      (mul_nonneg (le_of_lt hLl2) (sq_nonneg N1))
  exact add_pos_of_pos_of_nonneg h_ll (mul_nonneg h_coeff hdphi)

/-- Coupled secant denominator `Δℱ + (N₁² / Ll1 + N₂² / Ll2) Δφ_c` governing leakage-weighted MMF
    projection across a discrete state transition `(i₁_0, i₂_0) → (i₁_1, i₂_1)`. -/
def txSecantDenom (Ll1 Ll2 N1 N2 : F) (phi_c : F → F) (i1_0 i2_0 i1_1 i2_1 : F) : F :=
  (txMMF N1 N2 i1_1 i2_1 - txMMF N1 N2 i1_0 i2_0) +
    (sq N1 / Ll1 + sq N2 / Ll2) *
      (phi_c (txMMF N1 N2 i1_1 i2_1) - phi_c (txMMF N1 N2 i1_0 i2_0))

/-- Strict non-vanishing of `txSecantDenom` whenever `ℱ₁ ≠ ℱ₀`: because `phi_c` is strictly monotone,
    `Δℱ` and `Δφ_c` share the exact same strict sign while `0 ≤ N₁² / Ll1 + N₂² / Ll2`. -/
theorem txSecantDenom_ne_zero {Ll1 Ll2 : F} (N1 N2 : F) {phi_c : F → F}
    {i1_0 i2_0 i1_1 i2_1 : F}
    (hLl1 : (0 : F) < Ll1) (hLl2 : (0 : F) < Ll2)
    (hMono : ∀ f0 f1 : F, f0 < f1 → phi_c f0 < phi_c f1)
    (hNe : txMMF N1 N2 i1_1 i2_1 ≠ txMMF N1 N2 i1_0 i2_0) :
    txSecantDenom Ll1 Ll2 N1 N2 phi_c i1_0 i2_0 i1_1 i2_1 ≠ 0 := by
  unfold txSecantDenom
  have hK : (0 : F) ≤ sq N1 / Ll1 + sq N2 / Ll2 := by
    rw [div_eq_mul_inv (sq N1) Ll1, div_eq_mul_inv (sq N2) Ll2]
    exact add_nonneg
      (mul_nonneg (sq_nonneg N1) (le_of_lt (inv_pos hLl1)))
      (mul_nonneg (sq_nonneg N2) (le_of_lt (inv_pos hLl2)))
  cases OrderedField.lt_trichotomy (txMMF N1 N2 i1_0 i2_0) (txMMF N1 N2 i1_1 i2_1) with
  | inl hlt =>
    have hdF : (0 : F) < txMMF N1 N2 i1_1 i2_1 - txMMF N1 N2 i1_0 i2_0 :=
      sub_pos_of_lt hlt
    have hdP : (0 : F) ≤ phi_c (txMMF N1 N2 i1_1 i2_1) - phi_c (txMMF N1 N2 i1_0 i2_0) :=
      le_of_lt (sub_pos_of_lt (hMono _ _ hlt))
    exact ne_of_gt (add_pos_of_pos_of_nonneg hdF (mul_nonneg hK hdP))
  | inr hrest =>
    cases hrest with
    | inl heq => exact False.elim (hNe heq.symm)
    | inr hgt =>
      intro hzero
      have hdF : (0 : F) < txMMF N1 N2 i1_0 i2_0 - txMMF N1 N2 i1_1 i2_1 :=
        sub_pos_of_lt hgt
      have hdP : (0 : F) ≤ phi_c (txMMF N1 N2 i1_0 i2_0) - phi_c (txMMF N1 N2 i1_1 i2_1) :=
        le_of_lt (sub_pos_of_lt (hMono _ _ hgt))
      have hpos_neg : (0 : F) <
          (txMMF N1 N2 i1_0 i2_0 - txMMF N1 N2 i1_1 i2_1) +
            (sq N1 / Ll1 + sq N2 / Ll2) *
              (phi_c (txMMF N1 N2 i1_0 i2_0) - phi_c (txMMF N1 N2 i1_1 i2_1)) :=
        add_pos_of_pos_of_nonneg hdF (mul_nonneg hK hdP)
      have hneg_eq :
          -((txMMF N1 N2 i1_1 i2_1 - txMMF N1 N2 i1_0 i2_0) +
              (sq N1 / Ll1 + sq N2 / Ll2) *
                (phi_c (txMMF N1 N2 i1_1 i2_1) - phi_c (txMMF N1 N2 i1_0 i2_0))) =
          (txMMF N1 N2 i1_0 i2_0 - txMMF N1 N2 i1_1 i2_1) +
            (sq N1 / Ll1 + sq N2 / Ll2) *
              (phi_c (txMMF N1 N2 i1_0 i2_0) - phi_c (txMMF N1 N2 i1_1 i2_1)) := by
        rw [neg_add, neg_sub, ← mul_neg, neg_sub]
      rw [← hneg_eq, hzero, neg_zero] at hpos_neg
      exact OrderedField.lt_irrefl 0 hpos_neg

/-- Coupled nonlinear MMF secant correction factor `γ(i₁_0, i₂_0, i₁_1, i₂_1)` reconciling
    implicit-midpoint leakage energy with the exact core secant `F_bar(ℱ₀, ℱ₁)`. -/
def txGamma [DecidableEq F] (Ll1 Ll2 N1 N2 : F) (phi_c : F → F) (F_bar : F → F → F)
    (i1_0 i2_0 i1_1 i2_1 : F) : F :=
  if txMMF N1 N2 i1_1 i2_1 = txMMF N1 N2 i1_0 i2_0 then 0
  else
    ((F_bar (txMMF N1 N2 i1_0 i2_0) (txMMF N1 N2 i1_1 i2_1) -
        (txMMF N1 N2 i1_1 i2_1 + txMMF N1 N2 i1_0 i2_0) / 2) *
      (phi_c (txMMF N1 N2 i1_1 i2_1) - phi_c (txMMF N1 N2 i1_0 i2_0))) /
    txSecantDenom Ll1 Ll2 N1 N2 phi_c i1_0 i2_0 i1_1 i2_1

/-- Coupled path-average primary winding current `ī₁ = (i₁_1 + i₁_0)/2 + γ * (N₁ / Ll1)`. -/
def txIBar1 [DecidableEq F] (Ll1 Ll2 N1 N2 : F) (phi_c : F → F) (F_bar : F → F → F)
    (i1_0 i2_0 i1_1 i2_1 : F) : F :=
  (i1_1 + i1_0) / 2 + txGamma Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 * (N1 / Ll1)

/-- Coupled path-average secondary winding current `ī₂ = (i₂_1 + i₂_0)/2 + γ * (N₂ / Ll2)`. -/
def txIBar2 [DecidableEq F] (Ll1 Ll2 N1 N2 : F) (phi_c : F → F) (F_bar : F → F → F)
    (i1_0 i2_0 i1_1 i2_1 : F) : F :=
  (i2_1 + i2_0) / 2 + txGamma Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 * (N2 / Ll2)

/-- Whenever total MMF is invariant across the step (`ℱ₁ = ℱ₀`, including pure counter-current
    leakage steps `N₁ Δi₁ + N₂ Δi₂ = 0`), `txGamma = 0` and `(txIBar1, txIBar2)` reduce identically
    to the standard Implicit Midpoint winding currents. -/
theorem txIBar_eq_midpoint_of_mmf_eq [DecidableEq F]
    (Ll1 Ll2 N1 N2 : F) (phi_c : F → F) (F_bar : F → F → F)
    {i1_0 i2_0 i1_1 i2_1 : F}
    (hEq : txMMF N1 N2 i1_1 i2_1 = txMMF N1 N2 i1_0 i2_0) :
    txGamma Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 = 0 ∧
    txIBar1 Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 = (i1_1 + i1_0) / 2 ∧
    txIBar2 Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 = (i2_1 + i2_0) / 2 := by
  have hg : txGamma Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 = 0 := by
    unfold txGamma
    rw [if_pos hEq]
  refine ⟨hg, ?_, ?_⟩
  · unfold txIBar1
    rw [hg, zero_mul, add_zero]
  · unfold txIBar2
    rw [hg, zero_mul, add_zero]

/-- Single-winding algebraic work decomposition for `((i₁ + i₀)/2 + γ (N / Ll)) * (Ll (i₁ - i₀) + N Δφ_c)`. -/
theorem tx_single_winding_work_decomp {Ll : F} (N i0 i1 gamma dPhi_c : F) (hLl : Ll ≠ 0) :
    ((i1 + i0) / 2 + gamma * (N / Ll)) * (Ll * (i1 - i0) + N * dPhi_c) =
      ((Ll * sq i1) / 2 - (Ll * sq i0) / 2) +
        ((N * ((i1 + i0) / 2)) * dPhi_c + gamma * (N * (i1 - i0) + (sq N / Ll) * dPhi_c)) := by
  have t_ac : ((i1 + i0) / 2) * (Ll * (i1 - i0)) = (Ll * sq i1) / 2 - (Ll * sq i0) / 2 := by
    rw [mul_comm ((i1 + i0) / 2) (Ll * (i1 - i0)), ← midpoint_quadratic_diff Ll i1 i0]
  have t_ad : ((i1 + i0) / 2) * (N * dPhi_c) = (N * ((i1 + i0) / 2)) * dPhi_c := by
    rw [← mul_assoc ((i1 + i0) / 2) N dPhi_c, mul_comm ((i1 + i0) / 2) N]
  have t_bc : (gamma * (N / Ll)) * (Ll * (i1 - i0)) = gamma * (N * (i1 - i0)) := by
    calc (gamma * (N / Ll)) * (Ll * (i1 - i0))
      _ = gamma * ((N / Ll) * (Ll * (i1 - i0))) := mul_assoc gamma (N / Ll) _
      _ = gamma * (((N / Ll) * Ll) * (i1 - i0)) := by rw [← mul_assoc (N / Ll) Ll (i1 - i0)]
      _ = gamma * (N * (i1 - i0)) := by rw [div_mul_cancel N hLl]
  have h_sq_div : (N / Ll) * N = sq N / Ll := by
    unfold sq
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc N (inv Ll) N,
        mul_comm (inv Ll) N, ← mul_assoc N N (inv Ll)]
  have t_bd : (gamma * (N / Ll)) * (N * dPhi_c) = gamma * ((sq N / Ll) * dPhi_c) := by
    calc (gamma * (N / Ll)) * (N * dPhi_c)
      _ = gamma * ((N / Ll) * (N * dPhi_c)) := mul_assoc gamma (N / Ll) _
      _ = gamma * (((N / Ll) * N) * dPhi_c) := by rw [← mul_assoc (N / Ll) N dPhi_c]
      _ = gamma * ((sq N / Ll) * dPhi_c) := by rw [h_sq_div]
  calc ((i1 + i0) / 2 + gamma * (N / Ll)) * (Ll * (i1 - i0) + N * dPhi_c)
    _ = (((i1 + i0) / 2) * (Ll * (i1 - i0)) + ((i1 + i0) / 2) * (N * dPhi_c)) +
        ((gamma * (N / Ll)) * (Ll * (i1 - i0)) + (gamma * (N / Ll)) * (N * dPhi_c)) := by
        rw [add_mul, mul_add, mul_add]
    _ = (((Ll * sq i1) / 2 - (Ll * sq i0) / 2) + (N * ((i1 + i0) / 2)) * dPhi_c) +
        gamma * (N * (i1 - i0) + (sq N / Ll) * dPhi_c) := by
        rw [t_ac, t_ad, t_bc, t_bd, ← mul_add]
    _ = ((Ll * sq i1) / 2 - (Ll * sq i0) / 2) +
        ((N * ((i1 + i0) / 2)) * dPhi_c + gamma * (N * (i1 - i0) + (sq N / Ll) * dPhi_c)) :=
        add_assoc _ _ _

/-- **Theorem 14.4 (`transformer_coupled_discrete_gradient`)**:
    For any 2-winding saturating transformer with `0 < Ll1`, `0 < Ll2`, and any strictly monotone
    ferromagnetic core `(phi_c, U_c, F_bar)` satisfying `NonlinearIndLaw phi_c U_c F_bar`:
    1. Equilibrium consistency: `txIBar1 ... i₁ i₂ i₁ i₂ = i₁` and `txIBar2 ... i₁ i₂ i₁ i₂ = i₂`,
    2. Exact 2-winding discrete-gradient work identity:
       `ī₁ * (Φ₁(i₁_1, i₂_1) - Φ₁(i₁_0, i₂_0)) + ī₂ * (Φ₂(i₁_1, i₂_1) - Φ₂(i₁_0, i₂_0))`
       `= U_tx(i₁_1, i₂_1) - U_tx(i₁_0, i₂_0)` identically across ALL large-signal saturation transitions! -/
theorem transformer_coupled_discrete_gradient [DecidableEq F]
    {Ll1 Ll2 : F} (N1 N2 : F) {phi_c U_c : F → F} {F_bar : F → F → F}
    (hLl1 : (0 : F) < Ll1) (hLl2 : (0 : F) < Ll2)
    (hCore : NonlinearIndLaw phi_c U_c F_bar)
    (hMono : ∀ f0 f1 : F, f0 < f1 → phi_c f0 < phi_c f1) :
    (∀ i1 i2 : F,
      txIBar1 Ll1 Ll2 N1 N2 phi_c F_bar i1 i2 i1 i2 = i1 ∧
      txIBar2 Ll1 Ll2 N1 N2 phi_c F_bar i1 i2 i1 i2 = i2) ∧
    (∀ i1_0 i2_0 i1_1 i2_1 : F,
      txIBar1 Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 *
        (txPhi1 Ll1 N1 N2 phi_c i1_1 i2_1 - txPhi1 Ll1 N1 N2 phi_c i1_0 i2_0) +
      txIBar2 Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 *
        (txPhi2 Ll2 N1 N2 phi_c i1_1 i2_1 - txPhi2 Ll2 N1 N2 phi_c i1_0 i2_0) =
      txStoredEnergy Ll1 Ll2 N1 N2 U_c i1_1 i2_1 -
        txStoredEnergy Ll1 Ll2 N1 N2 U_c i1_0 i2_0) := by
  have h_half_diag : ∀ x : F, (x + x) / 2 = x := by
    intro x
    have h2x : x + x = x * 2 := by
      have h2 : (2 : F) = 1 + 1 := rfl
      rw [h2, mul_add, mul_one]
    rw [h2x, mul_div_cancel_right x two_ne_zero]
  refine ⟨?_, ?_⟩
  · intro i1 i2
    have hmid := txIBar_eq_midpoint_of_mmf_eq Ll1 Ll2 N1 N2 phi_c F_bar (rfl : txMMF N1 N2 i1 i2 = txMMF N1 N2 i1 i2)
    refine ⟨?_, ?_⟩
    · rw [hmid.2.1, h_half_diag i1]
    · rw [hmid.2.2, h_half_diag i2]
  · intro i1_0 i2_0 i1_1 i2_1
    have hLl1_ne : Ll1 ≠ 0 := ne_of_gt hLl1
    have hLl2_ne : Ll2 ≠ 0 := ne_of_gt hLl2
    have h_dphi1 :
        txPhi1 Ll1 N1 N2 phi_c i1_1 i2_1 - txPhi1 Ll1 N1 N2 phi_c i1_0 i2_0 =
          Ll1 * (i1_1 - i1_0) +
            N1 * (phi_c (txMMF N1 N2 i1_1 i2_1) - phi_c (txMMF N1 N2 i1_0 i2_0)) := by
      unfold txPhi1
      rw [← sub_add_sub_comm, ← mul_sub, ← mul_sub]
    have h_dphi2 :
        txPhi2 Ll2 N1 N2 phi_c i1_1 i2_1 - txPhi2 Ll2 N1 N2 phi_c i1_0 i2_0 =
          Ll2 * (i2_1 - i2_0) +
            N2 * (phi_c (txMMF N1 N2 i1_1 i2_1) - phi_c (txMMF N1 N2 i1_0 i2_0)) := by
      unfold txPhi2
      rw [← sub_add_sub_comm, ← mul_sub, ← mul_sub]
    rw [h_dphi1, h_dphi2]
    unfold txIBar1 txIBar2
    rw [tx_single_winding_work_decomp N1 i1_0 i1_1 _ _ hLl1_ne,
        tx_single_winding_work_decomp N2 i2_0 i2_1 _ _ hLl2_ne,
        add_add_add_comm]
    have h_leak_sum :
        ((Ll1 * sq i1_1) / 2 - (Ll1 * sq i1_0) / 2) +
          ((Ll2 * sq i2_1) / 2 - (Ll2 * sq i2_0) / 2) =
        ((Ll1 * sq i1_1) / 2 + (Ll2 * sq i2_1) / 2) -
          ((Ll1 * sq i1_0) / 2 + (Ll2 * sq i2_0) / 2) :=
      sub_add_sub_comm _ _ _ _
    have h_mmf_mid :
        N1 * ((i1_1 + i1_0) / 2) + N2 * ((i2_1 + i2_0) / 2) =
          (txMMF N1 N2 i1_1 i2_1 + txMMF N1 N2 i1_0 i2_0) / 2 := by
      unfold txMMF
      apply eq_of_mul_right_cancel two_ne_zero
      calc (N1 * ((i1_1 + i1_0) / 2) + N2 * ((i2_1 + i2_0) / 2)) * 2
        _ = (N1 * ((i1_1 + i1_0) / 2)) * 2 + (N2 * ((i2_1 + i2_0) / 2)) * 2 := add_mul _ _ 2
        _ = N1 * (((i1_1 + i1_0) / 2) * 2) + N2 * (((i2_1 + i2_0) / 2) * 2) := by
            rw [mul_assoc N1 _ 2, mul_assoc N2 _ 2]
        _ = N1 * (i1_1 + i1_0) + N2 * (i2_1 + i2_0) := by
            rw [div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
        _ = (N1 * i1_1 + N1 * i1_0) + (N2 * i2_1 + N2 * i2_0) := by rw [mul_add, mul_add]
        _ = (N1 * i1_1 + N2 * i2_1) + (N1 * i1_0 + N2 * i2_0) := add_add_add_comm _ _ _ _
        _ = (((N1 * i1_1 + N2 * i2_1) + (N1 * i1_0 + N2 * i2_0)) / 2) * 2 :=
            (div_mul_cancel _ two_ne_zero).symm
    have h_mmf_sub :
        N1 * (i1_1 - i1_0) + N2 * (i2_1 - i2_0) =
          txMMF N1 N2 i1_1 i2_1 - txMMF N1 N2 i1_0 i2_0 := by
      unfold txMMF
      rw [mul_sub, mul_sub, sub_add_sub_comm]
    have h_core_combine :
        ((N1 * ((i1_1 + i1_0) / 2)) *
            (phi_c (txMMF N1 N2 i1_1 i2_1) - phi_c (txMMF N1 N2 i1_0 i2_0)) +
          txGamma Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 *
            (N1 * (i1_1 - i1_0) +
              (sq N1 / Ll1) * (phi_c (txMMF N1 N2 i1_1 i2_1) - phi_c (txMMF N1 N2 i1_0 i2_0)))) +
        ((N2 * ((i2_1 + i2_0) / 2)) *
            (phi_c (txMMF N1 N2 i1_1 i2_1) - phi_c (txMMF N1 N2 i1_0 i2_0)) +
          txGamma Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 *
            (N2 * (i2_1 - i2_0) +
              (sq N2 / Ll2) * (phi_c (txMMF N1 N2 i1_1 i2_1) - phi_c (txMMF N1 N2 i1_0 i2_0)))) =
        ((txMMF N1 N2 i1_1 i2_1 + txMMF N1 N2 i1_0 i2_0) / 2) *
            (phi_c (txMMF N1 N2 i1_1 i2_1) - phi_c (txMMF N1 N2 i1_0 i2_0)) +
          txGamma Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 *
            txSecantDenom Ll1 Ll2 N1 N2 phi_c i1_0 i2_0 i1_1 i2_1 := by
      rw [add_add_add_comm, ← add_mul, h_mmf_mid, ← mul_add, add_add_add_comm,
          h_mmf_sub, ← add_mul]
      rfl
    have h_core_work :
        ((txMMF N1 N2 i1_1 i2_1 + txMMF N1 N2 i1_0 i2_0) / 2) *
            (phi_c (txMMF N1 N2 i1_1 i2_1) - phi_c (txMMF N1 N2 i1_0 i2_0)) +
          txGamma Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 *
            txSecantDenom Ll1 Ll2 N1 N2 phi_c i1_0 i2_0 i1_1 i2_1 =
        U_c (txMMF N1 N2 i1_1 i2_1) - U_c (txMMF N1 N2 i1_0 i2_0) := by
      unfold txGamma
      by_cases hEq : txMMF N1 N2 i1_1 i2_1 = txMMF N1 N2 i1_0 i2_0
      · rw [if_pos hEq, hEq, sub_self, mul_zero, zero_mul, add_zero, sub_self]
      · rw [if_neg hEq]
        have h_den_ne : txSecantDenom Ll1 Ll2 N1 N2 phi_c i1_0 i2_0 i1_1 i2_1 ≠ 0 :=
          txSecantDenom_ne_zero N1 N2 hLl1 hLl2 hMono hEq
        rw [div_mul_cancel _ h_den_ne, ← add_mul,
            add_comm ((txMMF N1 N2 i1_1 i2_1 + txMMF N1 N2 i1_0 i2_0) / 2) _,
            sub_add_cancel]
        exact hCore.secant_eq (txMMF N1 N2 i1_0 i2_0) (txMMF N1 N2 i1_1 i2_1)
    rw [h_leak_sum, h_core_combine, h_core_work, sub_add_sub_comm]
    rfl

end SaturatingTransformerModule
