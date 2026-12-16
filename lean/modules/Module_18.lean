/-! ## Module 18: Bertotti Three-Channel Ferromagnetic Core Loss Decomposition
    (Barkhausen Dry-Friction Hysteresis + Foucault Lamination Eddy Currents + Excess Domain-Wall Micro-Eddies) -/

section BertottiCoreLossModule

variable {F : Type u} [OrderedField F]

/-- Dimensionless geometric integration factor `12 = 4 + 4 + 4` arising from the transverse parabolic
    eddy-current integral `∫_{-d/2}^{d/2} x² dx = d³ / 12` across a conducting lamination sheet. -/
def twelveF : F := (4 : F) + (4 : F) + (4 : F)

/-- Strict positivity `(0 : F) < twelveF` derived directly from `OrderedField.zero_lt_one` and `add_pos`. -/
theorem twelveF_pos : (0 : F) < twelveF := by
  unfold twelveF
  have h1 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h2 : (0 : F) < 1 + 1 := add_pos h1 h1
  have h4 : (0 : F) < (4 : F) := add_pos h2 h2
  exact add_pos (add_pos h4 h4) h4

/-- Classical Foucault lamination eddy-current equivalent core conductance referred to an `N`-turn winding:
    `G_eddy = (σ d² ℓ_c) / (12 N² A_c)` [S] (giving geometry-invariant `τ_eddy = L_m G_eddy = μ σ d² / 12`). -/
def foucaultEddyCond (sigma d Ac N lc : F) : F :=
  ((sigma * sq d) * lc) / ((twelveF * sq N) * Ac)

/-- **Theorem 18.1 (`foucault_lamination_conductance_pos`)**:
    For conducting lamination electrical conductivity `0 < sigma`, sheet thickness `0 < d`,
    magnetic cross-sectional area `0 < Ac`, non-zero winding turns `N ≠ 0`, and magnetic path
    length `0 < lc`, the classical Foucault eddy-current conductance is strictly positive:
    `0 < foucaultEddyCond sigma d Ac N lc`. -/
theorem foucault_lamination_conductance_pos
    {sigma d Ac N lc : F}
    (h_sigma : (0 : F) < sigma)
    (hd : (0 : F) < d)
    (h_Ac : (0 : F) < Ac)
    (hN : N ≠ 0)
    (h_lc : (0 : F) < lc) :
    (0 : F) < foucaultEddyCond sigma d Ac N lc := by
  unfold foucaultEddyCond
  have h_sq_d : (0 : F) < sq d := sq_pos_of_ne_zero (ne_of_gt hd)
  have h_sq_N : (0 : F) < sq N := sq_pos_of_ne_zero hN
  have h_num : (0 : F) < (sigma * sq d) * lc :=
    OrderedField.mul_pos (OrderedField.mul_pos h_sigma h_sq_d) h_lc
  have h_den : (0 : F) < (twelveF * sq N) * Ac :=
    OrderedField.mul_pos (OrderedField.mul_pos twelveF_pos h_sq_N) h_Ac
  exact div_pos h_num h_den

/-- Operational constitutive axioms for Bertotti excess (anomalous) domain-wall micro-eddy current `i_exc(v)`
    (such as `G_exc * |v|^{-1/2} v` smoothed or `G_exc * asinh/sqrt` regularized):
    1. Equilibrium detailed balance: zero induced excess current at zero EMF (`i_exc 0 = 0`),
    2. Strict monotonicity with induced core EMF (`v1 < v2 → i_exc v1 < i_exc v2`). -/
structure IsBertottiExcessLaw (i_exc : F → F) : Prop where
  zero_at_zero : i_exc 0 = 0
  strict_mono  : ∀ v1 v2 : F, v1 < v2 → i_exc v1 < i_exc v2

/-- **Theorem 18.2a (`bertotti_excess_strict_pos_power`)**:
    Every Bertotti excess domain-wall micro-eddy law strictly dissipates positive power
    (`0 < v * i_exc v`) for every non-zero induced core voltage `v ≠ 0`! -/
theorem bertotti_excess_strict_pos_power
    {i_exc : F → F} (h_exc : IsBertottiExcessLaw i_exc)
    {v : F} (hv : v ≠ 0) :
    (0 : F) < v * i_exc v := by
  cases OrderedField.lt_trichotomy 0 v with
  | inl hpos =>
    have hi_pos : (0 : F) < i_exc v := by
      rw [← h_exc.zero_at_zero]
      exact h_exc.strict_mono 0 v hpos
    exact OrderedField.mul_pos hpos hi_pos
  | inr hrest =>
    cases hrest with
    | inl heq => exact False.elim (hv heq.symm)
    | inr hneg =>
      have hi_neg : i_exc v < 0 := by
        rw [← h_exc.zero_at_zero]
        exact h_exc.strict_mono v 0 hneg
      have hv_pos : (0 : F) < -v := neg_pos_of_neg hneg
      have hi_npos : (0 : F) < -(i_exc v) := neg_pos_of_neg hi_neg
      have hm : (0 : F) < (-v) * (-(i_exc v)) := OrderedField.mul_pos hv_pos hi_npos
      rw [neg_mul_neg] at hm
      exact hm

/-- **Theorem 18.2b (`bertotti_excess_nonneg_power`)**:
    For every induced core voltage `v : F`, Bertotti excess domain-wall power satisfies
    `0 ≤ v * i_exc v`. -/
theorem bertotti_excess_nonneg_power
    {i_exc : F → F} (h_exc : IsBertottiExcessLaw i_exc) (v : F) :
    (0 : F) ≤ v * i_exc v := by
  cases OrderedField.lt_trichotomy v 0 with
  | inl hlt =>
    have hne : v ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
    exact le_of_lt (bertotti_excess_strict_pos_power h_exc hne)
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq, zero_mul]
      exact le_refl 0
    | inr hgt =>
      exact le_of_lt (bertotti_excess_strict_pos_power h_exc (ne_of_gt hgt))

/-- **Theorem 18.3 (`bertotti_triad_step_work_identity`)**:
    For a complete ferromagnetic core combining:
    - Reversible anhysteretic magnetization `(Phi_rev, U_rev, i_rev_bar)` (`NonlinearIndLaw`, strictly monotone `Phi_rev`),
    - Barkhausen dry-friction play pinning `(Lp, Ic, z0)` (`0 ≤ Lp`, `0 ≤ Ic`, `-Ic ≤ i0 - z0 ∧ i0 - z0 ≤ Ic`, `z1 = playStep Ic i1 z0`),
    - Classical Foucault lamination eddy current `G_eddy * v_bar` (`0 ≤ G_eddy`),
    - Bertotti excess domain-wall micro-eddy current `i_exc v_bar` (`IsBertottiExcessLaw i_exc`),
    - Faraday step law `(Phi_rev i1 + Lp * z1) - (Phi_rev i0 + Lp * z0) = dt * v_bar`,
    - Total core branch current `i_core_bar = (iBarHyst Phi_rev U_rev Lp Ic z0 i0 i1 + G_eddy * v_bar) + i_exc v_bar`,
    total step electromagnetic work decomposes identically into stored magnetic energy change plus the
    **three physical Bertotti core-loss channels** (Barkhausen hysteresis + Foucault classical eddy + excess domain-wall eddy):
    `dt * (v_bar * i_core_bar) = (((uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0) + qBarkhausen Lp Ic z0 z1) + dt * (G_eddy * sq v_bar)) + dt * (v_bar * i_exc v_bar)`. -/
theorem bertotti_triad_step_work_identity
    [DecidableRel (fun a b : F => a < b)] [DecidableEq F]
    {Phi_rev U_rev : F → F} {i_rev_bar : F → F → F}
    {Lp Ic G_eddy : F} {i_exc : F → F}
    {dt v_bar i0 i1 z0 z1 i_core_bar : F}
    (h_rev : NonlinearIndLaw Phi_rev U_rev i_rev_bar)
    (h_mono : ∀ a b : F, a < b → Phi_rev a < Phi_rev b)
    (hLp : (0 : F) ≤ Lp)
    (hIc : (0 : F) ≤ Ic)
    (h_pin0 : -Ic ≤ i0 - z0 ∧ i0 - z0 ≤ Ic)
    (hz1 : z1 = playStep Ic i1 z0)
    (hG_eddy : (0 : F) ≤ G_eddy)
    (h_exc : IsBertottiExcessLaw i_exc)
    (h_faraday : (Phi_rev i1 + Lp * z1) - (Phi_rev i0 + Lp * z0) = dt * v_bar)
    (h_core : i_core_bar =
      (iBarHyst Phi_rev U_rev Lp Ic z0 i0 i1 + G_eddy * v_bar) + i_exc v_bar) :
    dt * (v_bar * i_core_bar) =
      (((uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0) + qBarkhausen Lp Ic z0 z1) +
        dt * (G_eddy * sq v_bar)) +
      dt * (v_bar * i_exc v_bar) := by
  have _ : (0 : F) ≤ G_eddy := hG_eddy
  have _ : IsBertottiExcessLaw i_exc := h_exc
  let i_hyst := iBarHyst Phi_rev U_rev Lp Ic z0 i0 i1
  have h_hyst_work :
      dt * (v_bar * i_hyst) =
        (uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0) + qBarkhausen Lp Ic z0 z1 := by
    calc dt * (v_bar * i_hyst)
      _ = (dt * v_bar) * i_hyst := (mul_assoc dt v_bar i_hyst).symm
      _ = i_hyst * (dt * v_bar) := mul_comm (dt * v_bar) i_hyst
      _ = i_hyst * ((Phi_rev i1 + Lp * z1) - (Phi_rev i0 + Lp * z0)) := by rw [← h_faraday]
      _ = i_hyst * ((Phi_rev i1 + Lp * playStep Ic i1 z0) - (Phi_rev i0 + Lp * z0)) := by rw [hz1]
      _ = (uHyst U_rev Lp i1 (playStep Ic i1 z0) - uHyst U_rev Lp i0 z0) +
            qBarkhausen Lp Ic z0 (playStep Ic i1 z0) :=
          hysteretic_inductor_step_work_identity h_rev h_mono hLp hIc h_pin0 i1
      _ = (uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0) + qBarkhausen Lp Ic z0 z1 := by rw [← hz1]
  have h_eddy_power :
      v_bar * (G_eddy * v_bar) = G_eddy * sq v_bar := by
    unfold sq
    calc v_bar * (G_eddy * v_bar)
      _ = (v_bar * G_eddy) * v_bar := (mul_assoc v_bar G_eddy v_bar).symm
      _ = (G_eddy * v_bar) * v_bar := by rw [mul_comm v_bar G_eddy]
      _ = G_eddy * (v_bar * v_bar) := mul_assoc G_eddy v_bar v_bar
  calc dt * (v_bar * i_core_bar)
    _ = dt * (v_bar * ((i_hyst + G_eddy * v_bar) + i_exc v_bar)) := by rw [h_core]
    _ = dt * ((v_bar * i_hyst + v_bar * (G_eddy * v_bar)) + v_bar * i_exc v_bar) := by
        rw [mul_add v_bar (i_hyst + G_eddy * v_bar) (i_exc v_bar),
            mul_add v_bar i_hyst (G_eddy * v_bar)]
    _ = (dt * (v_bar * i_hyst) + dt * (v_bar * (G_eddy * v_bar))) + dt * (v_bar * i_exc v_bar) := by
        rw [mul_add dt (v_bar * i_hyst + v_bar * (G_eddy * v_bar)) (v_bar * i_exc v_bar),
            mul_add dt (v_bar * i_hyst) (v_bar * (G_eddy * v_bar))]
    _ = (((uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0) + qBarkhausen Lp Ic z0 z1) +
          dt * (G_eddy * sq v_bar)) +
        dt * (v_bar * i_exc v_bar) := by
        rw [h_hyst_work, h_eddy_power]

/-- **Theorem 18.4 (`bertotti_total_core_loss_nonneg`)**:
    For `0 ≤ dt`, `0 ≤ Lp`, `0 ≤ Ic`, `0 ≤ G_eddy`, and `IsBertottiExcessLaw i_exc`,
    total step Bertotti core dissipation
    `(qBarkhausen Lp Ic z0 z1 + dt * (G_eddy * sq v_bar)) + dt * (v_bar * i_exc v_bar)`
    is unconditionally non-negative (`≥ 0`), and strictly positive (`> 0`) whenever
    `0 < dt`, `0 < G_eddy`, and `v_bar ≠ 0` (see `bertotti_total_core_loss_pos`). -/
theorem bertotti_total_core_loss_nonneg [DecidableRel (fun a b : F => a < b)]
    {dt Lp Ic G_eddy : F} {i_exc : F → F}
    (hdt : (0 : F) ≤ dt)
    (hLp : (0 : F) ≤ Lp)
    (hIc : (0 : F) ≤ Ic)
    (hG_eddy : (0 : F) ≤ G_eddy)
    (h_exc : IsBertottiExcessLaw i_exc)
    (z0 z1 v_bar : F) :
    (0 : F) ≤
      (qBarkhausen Lp Ic z0 z1 + dt * (G_eddy * sq v_bar)) +
        dt * (v_bar * i_exc v_bar) := by
  have h_bark : (0 : F) ≤ qBarkhausen Lp Ic z0 z1 := by
    unfold qBarkhausen
    exact barkhausen_dissipation_nonneg hLp hIc z0 z1
  have h_eddy : (0 : F) ≤ dt * (G_eddy * sq v_bar) :=
    mul_nonneg hdt (mul_nonneg hG_eddy (sq_nonneg v_bar))
  have h_excess : (0 : F) ≤ dt * (v_bar * i_exc v_bar) :=
    mul_nonneg hdt (bertotti_excess_nonneg_power h_exc v_bar)
  exact add_nonneg (add_nonneg h_bark h_eddy) h_excess

/-- **Theorem 18.4b (`bertotti_total_core_loss_pos`)**:
    Whenever `0 < dt`, `0 ≤ Lp`, `0 ≤ Ic`, `0 < G_eddy`, `IsBertottiExcessLaw i_exc`, and `v_bar ≠ 0`,
    total step Bertotti core dissipation is strictly positive:
    `0 < (qBarkhausen Lp Ic z0 z1 + dt * (G_eddy * sq v_bar)) + dt * (v_bar * i_exc v_bar)`. -/
theorem bertotti_total_core_loss_pos [DecidableRel (fun a b : F => a < b)]
    {dt Lp Ic G_eddy : F} {i_exc : F → F}
    (hdt : (0 : F) < dt)
    (hLp : (0 : F) ≤ Lp)
    (hIc : (0 : F) ≤ Ic)
    (hG_eddy : (0 : F) < G_eddy)
    (h_exc : IsBertottiExcessLaw i_exc)
    (z0 z1 : F) {v_bar : F} (hv : v_bar ≠ 0) :
    (0 : F) <
      (qBarkhausen Lp Ic z0 z1 + dt * (G_eddy * sq v_bar)) +
        dt * (v_bar * i_exc v_bar) := by
  have h_bark : (0 : F) ≤ qBarkhausen Lp Ic z0 z1 := by
    unfold qBarkhausen
    exact barkhausen_dissipation_nonneg hLp hIc z0 z1
  have h_eddy_pos : (0 : F) < dt * (G_eddy * sq v_bar) :=
    OrderedField.mul_pos hdt (OrderedField.mul_pos hG_eddy (sq_pos_of_ne_zero hv))
  have h_exc_pos : (0 : F) < dt * (v_bar * i_exc v_bar) :=
    OrderedField.mul_pos hdt (bertotti_excess_strict_pos_power h_exc hv)
  exact add_pos (add_pos_of_nonneg_of_pos h_bark h_eddy_pos) h_exc_pos

/-- Bundled non-negativity and strict-positivity corollary for Theorem 18.4. -/
theorem bertotti_total_core_loss_nonneg_and_pos [DecidableRel (fun a b : F => a < b)] :
    (∀ {dt Lp Ic G_eddy : F} {i_exc : F → F},
      (0 : F) ≤ dt → (0 : F) ≤ Lp → (0 : F) ≤ Ic → (0 : F) ≤ G_eddy →
      IsBertottiExcessLaw i_exc → ∀ z0 z1 v_bar : F,
        (0 : F) ≤
          (qBarkhausen Lp Ic z0 z1 + dt * (G_eddy * sq v_bar)) +
            dt * (v_bar * i_exc v_bar)) ∧
    (∀ {dt Lp Ic G_eddy : F} {i_exc : F → F},
      (0 : F) < dt → (0 : F) ≤ Lp → (0 : F) ≤ Ic → (0 : F) < G_eddy →
      IsBertottiExcessLaw i_exc → ∀ (z0 z1 : F) {v_bar : F}, v_bar ≠ 0 →
        (0 : F) <
          (qBarkhausen Lp Ic z0 z1 + dt * (G_eddy * sq v_bar)) +
            dt * (v_bar * i_exc v_bar)) :=
by
  refine ⟨?_, ?_⟩
  · intro dt Lp Ic G_eddy i_exc hdt hLp hIc hG h_exc z0 z1 v_bar
    exact bertotti_total_core_loss_nonneg hdt hLp hIc hG h_exc z0 z1 v_bar
  · intro dt Lp Ic G_eddy i_exc hdt hLp hIc hG h_exc z0 z1 v_bar hv
    exact bertotti_total_core_loss_pos hdt hLp hIc hG h_exc z0 z1 hv

end BertottiCoreLossModule
