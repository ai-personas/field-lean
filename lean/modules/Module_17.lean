/-! ## Module 17: Distributed Telegrapher Transmission Lines, Coaxial Weber-Kohlrausch Invariance, & Discrete Poynting Wave Conservation -/

section TelegrapherTransmissionLineModule

variable {F : Type u} [OrderedField F]

/-- **Theorem 17.1 (`coaxial_weber_kohlrausch_invariance`)**:
    Given magnetic permeability `0 < mu0`, dielectric permittivity `0 < eps`, and coaxial cross-section
    geometry logarithm `0 < geom_log` (`ln(b/a) / (2π)`), define per-unit-length inductance
    `l_pul := mu0 * geom_log` and per-unit-length capacitance `c_pul := eps / geom_log`. Then:
    - `0 < l_pul` and `0 < c_pul`,
    - Exact Weber-Kohlrausch geometry-independent wave-speed reciprocal product `l_pul * c_pul = mu0 * eps`
      (proving `v_wave² = (l_pul * c_pul)⁻¹ = (mu0 * eps)⁻¹` is independent of wire/coax radius ratio!),
    - Strictly positive squared surge impedance `0 < l_pul / c_pul`. -/
theorem coaxial_weber_kohlrausch_invariance {mu0 eps geom_log : F}
    (h_mu0 : (0 : F) < mu0) (h_eps : (0 : F) < eps) (h_geom : (0 : F) < geom_log) :
    let l_pul := mu0 * geom_log
    let c_pul := eps / geom_log
    (0 : F) < l_pul ∧
    (0 : F) < c_pul ∧
    l_pul * c_pul = mu0 * eps ∧
    (0 : F) < l_pul / c_pul := by
  intro l_pul c_pul
  have hl : (0 : F) < l_pul := OrderedField.mul_pos h_mu0 h_geom
  have hc : (0 : F) < c_pul := div_pos h_eps h_geom
  have h_geom_ne : geom_log ≠ 0 := ne_of_gt h_geom
  have h_wk : l_pul * c_pul = mu0 * eps := by
    show (mu0 * geom_log) * (eps / geom_log) = mu0 * eps
    calc (mu0 * geom_log) * (eps / geom_log)
      _ = mu0 * (geom_log * (eps / geom_log)) := mul_assoc mu0 geom_log (eps / geom_log)
      _ = mu0 * eps := by rw [mul_div_cancel_left eps h_geom_ne]
  have h_z0_sq : (0 : F) < l_pul / c_pul := div_pos hl hc
  exact ⟨hl, hc, h_wk, h_z0_sq⟩

/-- **Theorem 17.2 (`telegrapher_cell_poynting_step`)**:
    For a single discrete T/L-section Maxwell waveguide cell `(dL, dC, dR, dG, dt)` obeying ONLY
    the Implicit Midpoint Faraday induction law
      `dL * (iL_1 - iL_0) = dt * ((v_in - v_C_bar) - dR * iL_bar)` (`iL_bar = (iL_1 + iL_0) / 2`)
    and Gauss dielectric displacement-current continuity law
      `dC * (vC_1 - vC_0) = dt * ((iL_bar - i_out) - dG * v_C_bar)` (`v_C_bar = (vC_1 + vC_0) / 2`),
    the discrete cell electromagnetic stored energy step plus conductor/dielectric Joule loss equals
    the net boundary Poynting energy flux `dt * (v_in * iL_bar - v_C_bar * i_out)` identically! -/
theorem telegrapher_cell_poynting_step
    (dL dC dR dG dt iL_0 iL_1 vC_0 vC_1 iL_bar v_C_bar v_in i_out : F)
    (h_iL_bar : iL_bar = (iL_1 + iL_0) / 2)
    (h_vC_bar : v_C_bar = (vC_1 + vC_0) / 2)
    (h_faraday : dL * (iL_1 - iL_0) = dt * ((v_in - v_C_bar) - dR * iL_bar))
    (h_gauss : dC * (vC_1 - vC_0) = dt * ((iL_bar - i_out) - dG * v_C_bar)) :
    (((dL * sq iL_1) / 2 + (dC * sq vC_1) / 2) -
     ((dL * sq iL_0) / 2 + (dC * sq vC_0) / 2)) +
      dt * (dR * sq iL_bar + dG * sq v_C_bar) =
    dt * (v_in * iL_bar - v_C_bar * i_out) := by
  have h_mag :
      (dL * sq iL_1) / 2 - (dL * sq iL_0) / 2 =
        dt * ((v_in * iL_bar - v_C_bar * iL_bar) - dR * sq iL_bar) := by
    rw [midpoint_quadratic_diff dL iL_1 iL_0, ← h_iL_bar, h_faraday,
        mul_assoc dt ((v_in - v_C_bar) - dR * iL_bar) iL_bar,
        sub_mul, sub_mul, mul_assoc dR iL_bar iL_bar]
    rfl
  have h_elec :
      (dC * sq vC_1) / 2 - (dC * sq vC_0) / 2 =
        dt * ((v_C_bar * iL_bar - v_C_bar * i_out) - dG * sq v_C_bar) := by
    rw [midpoint_quadratic_diff dC vC_1 vC_0, ← h_vC_bar, h_gauss,
        mul_assoc dt ((iL_bar - i_out) - dG * v_C_bar) v_C_bar,
        sub_mul, sub_mul, mul_assoc dG v_C_bar v_C_bar,
        mul_comm iL_bar v_C_bar, mul_comm i_out v_C_bar]
    rfl
  have h_split :
      ((dL * sq iL_1) / 2 + (dC * sq vC_1) / 2) -
      ((dL * sq iL_0) / 2 + (dC * sq vC_0) / 2) =
        ((dL * sq iL_1) / 2 - (dL * sq iL_0) / 2) +
        ((dC * sq vC_1) / 2 - (dC * sq vC_0) / 2) :=
    (sub_add_sub_comm _ _ _ _).symm
  rw [h_split, h_mag, h_elec, ← mul_add,
      sub_add_sub_comm (v_in * iL_bar - v_C_bar * iL_bar) (dR * sq iL_bar)
        (v_C_bar * iL_bar - v_C_bar * i_out) (dG * sq v_C_bar),
      sub_add_sub_cancel (v_in * iL_bar) (v_C_bar * iL_bar) (v_C_bar * i_out),
      mul_sub, sub_add_cancel]

/-- Distributed electromagnetic stored energy across an `M`-cell Telegrapher transmission line:
    `E_chain(M) = ∑_{s < M} ((dL_s * i_{L,s}^2) / 2 + (dC_s * v_{C,s}^2) / 2)`. -/
def telegrapherChainEnergy (dL dC iL vC : Nat → F) (M : Nat) : F :=
  finSum M (fun s => (dL s.val * sq (iL s.val)) / 2 + (dC s.val * sq (vC s.val)) / 2)

/-- Cumulative step series-conductor Ohmic + shunt-dielectric leakage dissipation across `M` cells:
    `Q_chain_loss(M) = ∑_{s < M} dt * (dR_s * ī_{L,s}^2 + dG_s * v̄_{C,s}^2)`. -/
def telegrapherChainLoss (dt : F) (dR dG iL_bar v_C_bar : Nat → F) (M : Nat) : F :=
  finSum M (fun s => dt * (dR s.val * sq (iL_bar s.val) + dG s.val * sq (v_C_bar s.val)))

/-- **Theorem 17.3 (`telegrapher_chain_poynting_balance`)**:
    For a telescoping chain of `M : Nat` connected Maxwell cells where each cell `s < M` has output
    potential `v_port (s + 1) = v_C_bar s` and input current `i_port s = iL_bar s`, with terminal
    boundary values `v_port 0 = v_left`, `v_port M = v_right`, `i_port 0 = i_left`, and
    `i_port M = i_right`, **exact discrete waveguide Poynting telescoping conservation** emerges
    for ANY cell count `M : Nat` and ANY step size `dt`:
      `(E_chain_1 M - E_chain_0 M) + Q_chain_loss M = dt * (v_left * i_left - v_right * i_right)`! -/
theorem telegrapher_chain_poynting_balance
    (M : Nat) (dt v_left v_right i_left i_right : F)
    (dL dC dR dG iL_0 iL_1 vC_0 vC_1 iL_bar v_C_bar v_port i_port : Nat → F)
    (h_iL_bar : ∀ s : Nat, s < M → iL_bar s = (iL_1 s + iL_0 s) / 2)
    (h_vC_bar : ∀ s : Nat, s < M → v_C_bar s = (vC_1 s + vC_0 s) / 2)
    (h_faraday : ∀ s : Nat, s < M →
      dL s * (iL_1 s - iL_0 s) = dt * ((v_port s - v_C_bar s) - dR s * iL_bar s))
    (h_gauss : ∀ s : Nat, s < M →
      dC s * (vC_1 s - vC_0 s) = dt * ((iL_bar s - i_port (s + 1)) - dG s * v_C_bar s))
    (h_v_link : ∀ s : Nat, s < M → v_port (s + 1) = v_C_bar s)
    (h_i_link : ∀ s : Nat, s < M → i_port s = iL_bar s)
    (h_v_left : v_port 0 = v_left)
    (h_v_right : v_port M = v_right)
    (h_i_left : i_port 0 = i_left)
    (h_i_right : i_port M = i_right) :
    let E_chain_0 := telegrapherChainEnergy dL dC iL_0 vC_0
    let E_chain_1 := telegrapherChainEnergy dL dC iL_1 vC_1
    let Q_chain_loss := telegrapherChainLoss dt dR dG iL_bar v_C_bar
    (E_chain_1 M - E_chain_0 M) + Q_chain_loss M =
      dt * (v_left * i_left - v_right * i_right) := by
  intro E_chain_0 E_chain_1 Q_chain_loss
  have h_telescope :
      ∀ m : Nat,
        (∀ s : Nat, s < m → iL_bar s = (iL_1 s + iL_0 s) / 2) →
        (∀ s : Nat, s < m → v_C_bar s = (vC_1 s + vC_0 s) / 2) →
        (∀ s : Nat, s < m →
          dL s * (iL_1 s - iL_0 s) = dt * ((v_port s - v_C_bar s) - dR s * iL_bar s)) →
        (∀ s : Nat, s < m →
          dC s * (vC_1 s - vC_0 s) = dt * ((iL_bar s - i_port (s + 1)) - dG s * v_C_bar s)) →
        (∀ s : Nat, s < m → v_port (s + 1) = v_C_bar s) →
        (∀ s : Nat, s < m → i_port s = iL_bar s) →
        (E_chain_1 m - E_chain_0 m) + Q_chain_loss m =
          dt * (v_port 0 * i_port 0 - v_port m * i_port m) := by
    intro m
    induction m with
    | zero =>
      intro _ _ _ _ _ _
      show ((0 : F) - 0) + 0 = dt * (v_port 0 * i_port 0 - v_port 0 * i_port 0)
      rw [sub_self, add_zero, sub_self, mul_zero]
    | succ m ih =>
      intro hiL hvC hF hG hvL hiP
      have h_prev :
          (E_chain_1 m - E_chain_0 m) + Q_chain_loss m =
            dt * (v_port 0 * i_port 0 - v_port m * i_port m) :=
        ih (fun s hs => hiL s (Nat.le.step hs))
           (fun s hs => hvC s (Nat.le.step hs))
           (fun s hs => hF s (Nat.le.step hs))
           (fun s hs => hG s (Nat.le.step hs))
           (fun s hs => hvL s (Nat.le.step hs))
           (fun s hs => hiP s (Nat.le.step hs))
      have hm_lt : m < m + 1 := Nat.le.refl
      have h_cell :
          (((dL m * sq (iL_1 m)) / 2 + (dC m * sq (vC_1 m)) / 2) -
           ((dL m * sq (iL_0 m)) / 2 + (dC m * sq (vC_0 m)) / 2)) +
            dt * (dR m * sq (iL_bar m) + dG m * sq (v_C_bar m)) =
          dt * (v_port m * i_port m - v_port (m + 1) * i_port (m + 1)) := by
        have h_step :=
          telegrapher_cell_poynting_step
            (dL m) (dC m) (dR m) (dG m) dt
            (iL_0 m) (iL_1 m) (vC_0 m) (vC_1 m) (iL_bar m) (v_C_bar m)
            (v_port m) (i_port (m + 1))
            (hiL m hm_lt) (hvC m hm_lt) (hF m hm_lt) (hG m hm_lt)
        exact h_step.trans (by rw [← hiP m hm_lt, ← hvL m hm_lt])
      let e1_m := (dL m * sq (iL_1 m)) / 2 + (dC m * sq (vC_1 m)) / 2
      let e0_m := (dL m * sq (iL_0 m)) / 2 + (dC m * sq (vC_0 m)) / 2
      let ql_m := dt * (dR m * sq (iL_bar m) + dG m * sq (v_C_bar m))
      show ((E_chain_1 m + e1_m) - (E_chain_0 m + e0_m)) + (Q_chain_loss m + ql_m) =
             dt * (v_port 0 * i_port 0 - v_port (m + 1) * i_port (m + 1))
      calc ((E_chain_1 m + e1_m) - (E_chain_0 m + e0_m)) + (Q_chain_loss m + ql_m)
        _ = ((E_chain_1 m - E_chain_0 m) + (e1_m - e0_m)) + (Q_chain_loss m + ql_m) := by
            rw [← sub_add_sub_comm (E_chain_1 m) (E_chain_0 m) e1_m e0_m]
        _ = ((E_chain_1 m - E_chain_0 m) + Q_chain_loss m) + ((e1_m - e0_m) + ql_m) :=
            add_add_add_comm _ _ _ _
        _ = dt * (v_port 0 * i_port 0 - v_port m * i_port m) +
            dt * (v_port m * i_port m - v_port (m + 1) * i_port (m + 1)) := by
            rw [h_prev, h_cell]
        _ = dt * ((v_port 0 * i_port 0 - v_port m * i_port m) +
                  (v_port m * i_port m - v_port (m + 1) * i_port (m + 1))) :=
            (mul_add dt _ _).symm
        _ = dt * (v_port 0 * i_port 0 - v_port (m + 1) * i_port (m + 1)) := by
            rw [sub_add_sub_cancel]
  have hM := h_telescope M h_iL_bar h_vC_bar h_faraday h_gauss h_v_link h_i_link
  rw [h_v_left, h_i_left, h_v_right, h_i_right] at hM
  exact hM

/-- **Theorem 17.4 (`telegrapher_lossless_two_cap_wave_invariance`)**:
    When a lossless `M`-cell transmission line (`∀ s, dR s = 0 ∧ dG s = 0`) connects left capacitor
    `C1` (`C1 * (vLeft_1 - vLeft_0) = -dt * i_left`, `v_left = (vLeft_1 + vLeft_0) / 2`) to right
    capacitor `C2` (`C2 * (vRight_1 - vRight_0) = dt * i_right`, `v_right = (vRight_1 + vRight_0) / 2`),
    the total boundary-capacitor electrostatic energy plus distributed waveguide electromagnetic wave
    energy is **EXACTLY conserved** (`ΔE_total = 0`) at EVERY discrete step size `dt`! -/
theorem telegrapher_lossless_two_cap_wave_invariance
    (M : Nat) (dt C1 C2 vLeft_0 vLeft_1 vRight_0 vRight_1 v_left v_right i_left i_right : F)
    (dL dC dR dG iL_0 iL_1 vC_0 vC_1 iL_bar v_C_bar v_port i_port : Nat → F)
    (h_lossless : ∀ s : Nat, dR s = 0 ∧ dG s = 0)
    (h_iL_bar : ∀ s : Nat, s < M → iL_bar s = (iL_1 s + iL_0 s) / 2)
    (h_vC_bar : ∀ s : Nat, s < M → v_C_bar s = (vC_1 s + vC_0 s) / 2)
    (h_faraday : ∀ s : Nat, s < M →
      dL s * (iL_1 s - iL_0 s) = dt * ((v_port s - v_C_bar s) - dR s * iL_bar s))
    (h_gauss : ∀ s : Nat, s < M →
      dC s * (vC_1 s - vC_0 s) = dt * ((iL_bar s - i_port (s + 1)) - dG s * v_C_bar s))
    (h_v_link : ∀ s : Nat, s < M → v_port (s + 1) = v_C_bar s)
    (h_i_link : ∀ s : Nat, s < M → i_port s = iL_bar s)
    (h_v_left : v_port 0 = v_left)
    (h_v_right : v_port M = v_right)
    (h_i_left : i_port 0 = i_left)
    (h_i_right : i_port M = i_right)
    (h_cap_left : C1 * (vLeft_1 - vLeft_0) = -dt * i_left)
    (h_mid_left : v_left = (vLeft_1 + vLeft_0) / 2)
    (h_cap_right : C2 * (vRight_1 - vRight_0) = dt * i_right)
    (h_mid_right : v_right = (vRight_1 + vRight_0) / 2) :
    let E_chain_0 := telegrapherChainEnergy dL dC iL_0 vC_0
    let E_chain_1 := telegrapherChainEnergy dL dC iL_1 vC_1
    (((C1 * sq vLeft_1) / 2 + E_chain_1 M + (C2 * sq vRight_1) / 2) -
     ((C1 * sq vLeft_0) / 2 + E_chain_0 M + (C2 * sq vRight_0) / 2)) = 0 := by
  intro E_chain_0 E_chain_1
  have h_chain_bal :=
    telegrapher_chain_poynting_balance M dt v_left v_right i_left i_right
      dL dC dR dG iL_0 iL_1 vC_0 vC_1 iL_bar v_C_bar v_port i_port
      h_iL_bar h_vC_bar h_faraday h_gauss h_v_link h_i_link
      h_v_left h_v_right h_i_left h_i_right
  have h_loss_zero : telegrapherChainLoss dt dR dG iL_bar v_C_bar M = 0 := by
    unfold telegrapherChainLoss
    calc finSum M (fun s => dt * (dR s.val * sq (iL_bar s.val) + dG s.val * sq (v_C_bar s.val)))
      _ = finSum M (fun _ => (0 : F)) := by
          apply finSum_congr
          intro s
          rw [(h_lossless s.val).1, (h_lossless s.val).2,
              zero_mul, zero_mul, add_zero, mul_zero]
      _ = 0 := finSum_zero M
  have h_chain_diff :
      E_chain_1 M - E_chain_0 M = dt * (v_left * i_left) - dt * (v_right * i_right) := by
    have h1 : (E_chain_1 M - E_chain_0 M) + telegrapherChainLoss dt dR dG iL_bar v_C_bar M =
                dt * (v_left * i_left - v_right * i_right) := h_chain_bal
    rw [h_loss_zero, add_zero, mul_sub] at h1
    exact h1
  have h_left_diff :
      (C1 * sq vLeft_1) / 2 - (C1 * sq vLeft_0) / 2 = -(dt * (v_left * i_left)) := by
    rw [midpoint_quadratic_diff C1 vLeft_1 vLeft_0, ← h_mid_left, h_cap_left,
        neg_mul dt i_left, neg_mul (dt * i_left) v_left,
        mul_assoc dt i_left v_left, mul_comm i_left v_left]
  have h_right_diff :
      (C2 * sq vRight_1) / 2 - (C2 * sq vRight_0) / 2 = dt * (v_right * i_right) := by
    rw [midpoint_quadratic_diff C2 vRight_1 vRight_0, ← h_mid_right, h_cap_right,
        mul_assoc dt i_right v_right, mul_comm i_right v_right]
  let A1 := (C1 * sq vLeft_1) / 2
  let A0 := (C1 * sq vLeft_0) / 2
  let B1 := E_chain_1 M
  let B0 := E_chain_0 M
  let D1 := (C2 * sq vRight_1) / 2
  let D0 := (C2 * sq vRight_0) / 2
  let PL := dt * (v_left * i_left)
  let PR := dt * (v_right * i_right)
  calc ((A1 + B1 + D1) - (A0 + B0 + D0))
    _ = ((A1 + B1) - (A0 + B0)) + (D1 - D0) :=
        (sub_add_sub_comm (A1 + B1) (A0 + B0) D1 D0).symm
    _ = ((A1 - A0) + (B1 - B0)) + (D1 - D0) := by
        rw [← sub_add_sub_comm A1 A0 B1 B0]
    _ = ((-PL) + (PL - PR)) + PR := by
        rw [h_left_diff, h_chain_diff, h_right_diff]
    _ = (((-PL) + PL) + (-PR)) + PR := by
        rw [sub_eq_add_neg PL PR, ← add_assoc (-PL) PL (-PR)]
    _ = (-PR) + PR := by
        rw [neg_add_cancel PL, zero_add]
    _ = 0 := neg_add_cancel PR

end TelegrapherTransmissionLineModule
