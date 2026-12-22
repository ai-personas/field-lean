/-! ## Module 75: Shattering Discrete Time-Translation Symmetry (`T → 2T`) & Linear Parametric Runaway via Rigid Period-Doubled Discrete Time-Crystal (`DTC`) Nonlinear Varactor-`LC` Circuits (`Init`-Only, Zero `Classical.choice`) -/

section DiscreteTimeCrystalSubharmonicPeriodDoublingCircuitModule

/-- Decidable helper branch for cyclic index advance `(i + 1) mod M` on `Fin M`. -/
def m75_cyclic_next_aux {M : Nat} (hM : 0 < M) (i : Fin M) : Decidable (i.val + 1 < M) → Fin M
  | isTrue h => ⟨i.val + 1, h⟩
  | isFalse _ => ⟨0, hM⟩

/-- Cyclic index advance `(i + 1) mod M` on an `M`-phase commutated capacitor ring (`0 < M`). -/
def m75_cyclic_next_index {M : Nat} (hM : 0 < M) (i : Fin M) : Fin M :=
  m75_cyclic_next_aux hM i (Nat.decLt (i.val + 1) M)

/-- `k`-step iterated cyclic index advance on `Fin M`. -/
def m75_cyclic_iter_index {M : Nat} (hM : 0 < M) : Nat → Fin M → Fin M
  | 0, i => i
  | k + 1, i => m75_cyclic_next_index hM (m75_cyclic_iter_index hM k i)

/-- Single `T`-period commutation step of an `M`-phase `Z_M` clock Discrete Time-Crystal capacitor ring. -/
def m75_zn_clock_step {α : Type u} {M : Nat} (hM : 0 < M) (v : Fin M → α) : Fin M → α :=
  fun i => v (m75_cyclic_next_index hM i)

/-- `k`-period stroboscopic iteration of the `M`-phase `Z_M` clock Discrete Time Crystal. -/
def m75_zn_clock_iter {α : Type u} {M : Nat} (hM : 0 < M) : Nat → (Fin M → α) → (Fin M → α)
  | 0, v => v
  | k + 1, v => m75_zn_clock_step hM (m75_zn_clock_iter hM k v)

/-- Constructive evaluation of `m75_cyclic_next_index` below wrap-around (`i.val + 1 < M`). -/
theorem m75_cyclic_next_lt {M : Nat} (hM : 0 < M) (i : Fin M) (h : i.val + 1 < M) :
    m75_cyclic_next_index hM i = ⟨i.val + 1, h⟩ := by
  unfold m75_cyclic_next_index
  cases Nat.decLt (i.val + 1) M with
  | isTrue _ => exact fin_eq_of_val_eq rfl
  | isFalse hnot => exact False.elim (hnot h)

/-- Constructive evaluation of `m75_cyclic_next_index` at wrap-around (`¬ (i.val + 1 < M)`). -/
theorem m75_cyclic_next_not_lt {M : Nat} (hM : 0 < M) (i : Fin M) (hnot : ¬ (i.val + 1 < M)) :
    m75_cyclic_next_index hM i = ⟨0, hM⟩ := by
  unfold m75_cyclic_next_index
  cases Nat.decLt (i.val + 1) M with
  | isTrue h => exact False.elim (hnot h)
  | isFalse _ => rfl

/-- `k` iterations of the `M`-phase `Z_M` clock capacitor-ring operator evaluate to `k`-fold cyclic index shift. -/
theorem m75_zn_iter_eq_index_shift {α : Type u} {M : Nat} (hM : 0 < M)
    (k : Nat) (v : Fin M → α) (i : Fin M) :
    m75_zn_clock_iter hM k v i = v (m75_cyclic_iter_index hM k i) := by
  induction k generalizing i with
  | zero => rfl
  | succ n ih =>
    show (m75_zn_clock_iter hM n v) (m75_cyclic_next_index hM i) =
         v (m75_cyclic_next_index hM (m75_cyclic_iter_index hM n i))
    rw [ih (m75_cyclic_next_index hM i)]
    have h_comm : ∀ (m : Nat) (j : Fin M),
        m75_cyclic_iter_index hM m (m75_cyclic_next_index hM j) =
        m75_cyclic_next_index hM (m75_cyclic_iter_index hM m j) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ r ihr =>
        intro j
        show m75_cyclic_next_index hM (m75_cyclic_iter_index hM r (m75_cyclic_next_index hM j)) =
             m75_cyclic_next_index hM (m75_cyclic_next_index hM (m75_cyclic_iter_index hM r j))
        rw [ihr j]
    rw [h_comm n i]

/-- Whenever `i.val + k < M`, `k` cyclic shifts advance `i.val` strictly without wrap-around to `i.val + k`. -/
theorem m75_cyclic_iter_add_lt {M : Nat} (hM : 0 < M) :
    ∀ (k : Nat) (i : Fin M), i.val + k < M → (m75_cyclic_iter_index hM k i).val = i.val + k
  | 0, _, _ => rfl
  | k + 1, i, hlt => by
    have h_prev : i.val + k < M := le_of_succ_le hlt
    have ih := m75_cyclic_iter_add_lt hM k i h_prev
    let j := m75_cyclic_iter_index hM k i
    have hj : j.val = i.val + k := ih
    have hj1 : j.val + 1 < M := by
      rw [hj]
      exact hlt
    show (m75_cyclic_next_index hM j).val = i.val + (k + 1)
    rw [m75_cyclic_next_lt hM j hj1]
    show j.val + 1 = i.val + (k + 1)
    rw [hj, Nat.add_assoc]

/-- Exact wrap-around and full `M`-period return identity: `m75_cyclic_iter_index hM M i = i` for every `i : Fin M`. -/
theorem m75_cyclic_iter_to_zero_and_full_period {M : Nat} (hM : 0 < M) (i : Fin M) :
    m75_cyclic_iter_index hM M i = i := by
  have h_comp : ∀ (a b : Nat) (j : Fin M),
      m75_cyclic_iter_index hM (a + b) j =
      m75_cyclic_iter_index hM b (m75_cyclic_iter_index hM a j) := by
    intro a b
    induction b with
    | zero => intro _; rfl
    | succ c ihc =>
      intro j
      have h_add : a + (c + 1) = (a + c) + 1 := (Nat.add_assoc a c 1).symm
      rw [h_add]
      show m75_cyclic_next_index hM (m75_cyclic_iter_index hM (a + c) j) =
           m75_cyclic_next_index hM (m75_cyclic_iter_index hM c (m75_cyclic_iter_index hM a j))
      rw [ihc j]
  have h_shift_comm : ∀ (m : Nat) (j : Fin M),
      m75_cyclic_iter_index hM (m + 1) j =
      m75_cyclic_iter_index hM m (m75_cyclic_next_index hM j) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ r ihr =>
      intro j
      show m75_cyclic_next_index hM (m75_cyclic_iter_index hM (r + 1) j) =
           m75_cyclic_next_index hM (m75_cyclic_iter_index hM r (m75_cyclic_next_index hM j))
      rw [ihr j]
  have h_to_zero : ∀ (d : Nat) (j : Fin M), 0 < d → j.val + d = M →
      m75_cyclic_iter_index hM d j = ⟨0, hM⟩ := by
    intro d
    induction d with
    | zero => intro _ hd; cases hd
    | succ r ihr =>
      intro j _ hsum
      cases r with
      | zero =>
        show m75_cyclic_next_index hM j = ⟨0, hM⟩
        have h_not : ¬ (j.val + 1 < M) := by
          intro hlt
          rw [hsum] at hlt
          exact not_lt_self M hlt
        exact m75_cyclic_next_not_lt hM j h_not
      | succ s =>
        rw [h_shift_comm (s + 1) j]
        have hs_eq : (j.val + 1) + (s + 1) = M := by
          calc (j.val + 1) + (s + 1)
            _ = j.val + (1 + (s + 1)) := Nat.add_assoc j.val 1 (s + 1)
            _ = j.val + ((s + 1) + 1) := by rw [Nat.add_comm 1 (s + 1)]
            _ = M := hsum
        have hj1_lt : j.val + 1 < M :=
          Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.zero_lt_succ s)) hs_eq
        exact (congrArg (m75_cyclic_iter_index hM (s + 1)) (m75_cyclic_next_lt hM j hj1_lt)).trans
          (ihr ⟨j.val + 1, hj1_lt⟩ (Nat.zero_lt_succ s) hs_eq)
  have h_diff_exists : ∀ (b a : Nat), a < b → ∃ d : Nat, 0 < d ∧ a + d = b := by
    intro b
    induction b with
    | zero => intro _ hlt; cases hlt
    | succ m ih =>
      intro a hlt
      cases lt_or_eq_of_lt_succ hlt with
      | inr heq =>
        refine ⟨1, Nat.zero_lt_succ 0, ?_⟩
        rw [heq]
      | inl hlt_m =>
        cases ih a hlt_m with
        | intro d hd =>
          refine ⟨d + 1, Nat.zero_lt_succ d, ?_⟩
          rw [← Nat.add_assoc, hd.2]
  cases h_diff_exists M i.val i.isLt with
  | intro d hd =>
    have hM_split : M = d + i.val := by
      rw [Nat.add_comm d i.val]
      exact hd.2.symm
    have h_eval : ∀ k : Nat, k = d + i.val → m75_cyclic_iter_index hM k i = i := by
      intro k hk
      rw [hk, h_comp d i.val i]
      apply Eq.trans (congrArg (m75_cyclic_iter_index hM i.val) (h_to_zero d i hd.1 hd.2))
      apply fin_eq_of_val_eq
      have h0_lt : (⟨0, hM⟩ : Fin M).val + i.val < M := by
        show 0 + i.val < M
        rw [Nat.zero_add]
        exact i.isLt
      rw [m75_cyclic_iter_add_lt hM i.val ⟨0, hM⟩ h0_lt]
      exact Nat.zero_add i.val
    exact h_eval M hM_split

variable {F : Type u} [OrderedField F]

/-- Nonlinear varactor-`LC` Discrete Time-Crystal (`DTC`) circuit parameters:
    effective resonator storage capacitance `C_0`, dimensionless `2 ω_0` parametric pump depth `eps_pump`,
    nonlinear Kerr/varactor cubic saturation coefficient `alpha`, and ambient bath temperature `T_amb`. -/
structure m75_dtc_varactor_circuit (F : Type u) where
  C_0      : F
  eps_pump : F
  alpha    : F
  T_amb    : F

/-- Diffusively coupled two-cell `2T` Discrete Time-Crystal dimer parameters:
    parametric pump depth `eps_pump`, Kerr/varactor saturation `alpha`, and inter-cell synchronizing
    coupling weight `g_sync`. -/
structure m75_coupled_dtc_dimer (F : Type u) where
  eps_pump : F
  alpha    : F
  g_sync   : F

/-- Embedding of `Nat` into any `OrderedField F` for multi-cycle growth and drift bounds. -/
def m75_nat_cast (F : Type u) [OrderedField F] : Nat → F
  | 0 => 0
  | n + 1 => m75_nat_cast F n + 1

/-- Stroboscopic `T`-driven Linear Time-Invariant (`LTI`) step map `x_{n+1} = rho * x_n + u_drive`. -/
def m75_lti_stroboscopic_step (rho u_drive x : F) : F :=
  rho * x + u_drive

/-- Unique `T`-periodic steady-state fixed point `x_fp = u_drive / (1 - rho)` of a contractive LTI circuit. -/
def m75_lti_fixed_point (rho u_drive : F) : F :=
  u_drive / ((1 : F) - rho)

/-- Purely linear parametrically pumped Mathieu subharmonic step map `x_{n+1} = - ((1 + eps_pump) * x_n)`. -/
def m75_linear_mathieu_step (eps_pump x : F) : F :=
  - (((1 : F) + eps_pump) * x)

/-- `k`-period stroboscopic iteration of the linear parametric Mathieu map. -/
def m75_linear_mathieu_iter (eps_pump : F) : Nat → F → F
  | 0, x => x
  | k + 1, x => m75_linear_mathieu_step eps_pump (m75_linear_mathieu_iter eps_pump k x)

/-- Stroboscopic `T`-driven Kerr/varactor nonlinear Discrete Time-Crystal (`DTC`) step map:
    `x_{n+1} = - ((1 + eps_pump - alpha * sq x_n) * x_n)`. -/
def m75_dtc_step (eps_pump alpha x : F) : F :=
  - (((1 : F) + eps_pump - alpha * sq x) * x)

/-- Two-period (`2T`) stroboscopic return map of the Kerr/varactor Discrete Time Crystal. -/
def m75_dtc_2t_step (eps_pump alpha x : F) : F :=
  m75_dtc_step eps_pump alpha (m75_dtc_step eps_pump alpha x)

/-- `k`-period stroboscopic trajectory iteration of the Kerr/varactor Discrete Time Crystal. -/
def m75_dtc_iter (eps_pump alpha : F) : Nat → F → F
  | 0, x => x
  | k + 1, x => m75_dtc_step eps_pump alpha (m75_dtc_iter eps_pump alpha k x)

/-- Exact single-period (`T`) linearized Jacobian multiplier `J_1 = - (1 - 2 * eps_pump)` at `± x_star`. -/
def m75_dtc_j1_multiplier (eps_pump : F) : F :=
  - ((1 : F) - 2 * eps_pump)

/-- Exact two-period (`2T`) Floquet stability multiplier `J_2 = sq (1 - 2 * eps_pump)` of the `2T` orbit. -/
def m75_dtc_j2_multiplier (eps_pump : F) : F :=
  sq ((1 : F) - 2 * eps_pump)

/-- Quartic double-well time-crystal Lyapunov deviation function `V(x) = (sq x - eps_pump / alpha)^2`. -/
def m75_dtc_double_well_lyapunov (eps_pump alpha x : F) : F :=
  sq (sq x - eps_pump / alpha)

/-- Exact dimensionless nonlinear Lyapunov contraction multiplier `M(u) = 1 - (2 - u) * (eps_pump + u)`
    governing `u_{n+1} = M(u_n) * u_n` for `u = alpha * sq x - eps_pump`. -/
def m75_dtc_lyapunov_gain (eps_pump u : F) : F :=
  (1 : F) - ((2 : F) - u) * (eps_pump + u)

/-- Uncoupled single-oscillator imperfect flip-pulse phase evolution (`2 * theta_err` beat-note drift per `2T`). -/
def m75_uncoupled_pulse_beat_phase (theta_err : F) (k : Nat) (phi_0 : F) : F :=
  phi_0 + m75_nat_cast F k * (2 * theta_err)

/-- Constructive bipolar varactor-latch saturation rail mapping positive field to `+V_s` and negative field to `-V_s`. -/
def m75_bipolar_spin_rail [DecidableRel (fun a b : F => a < b)] (V_s h : F) : F :=
  if (0 : F) < h then V_s else if h < 0 then -V_s else 0

/-- Coupled `2`-spin capacitive-Ising DTC stroboscopic step under systematic flip-pulse error `theta_err`:
    after an imperfect `π + θ_err` flip pulse, mutual spin-spin coupling `J_couple` and residual tilt `theta_err`
    drive local latching fields `h_1 = - J_couple * s_2 + theta_err` and `h_2 = - J_couple * s_1 + theta_err`. -/
def m75_coupled_imperfect_pulse_step [DecidableRel (fun a b : F => a < b)]
    (V_s J_couple theta_err : F) (s : F × F) : F × F :=
  (m75_bipolar_spin_rail V_s (-(J_couple * s.2) + theta_err),
   m75_bipolar_spin_rail V_s (-(J_couple * s.1) + theta_err))

/-- `k`-period iteration of the coupled `2`-spin imperfect-pulse DTC latch map. -/
def m75_coupled_imperfect_pulse_iter [DecidableRel (fun a b : F => a < b)]
    (V_s J_couple theta_err : F) : Nat → (F × F) → (F × F)
  | 0, s => s
  | k + 1, s => m75_coupled_imperfect_pulse_step V_s J_couple theta_err
      (m75_coupled_imperfect_pulse_iter V_s J_couple theta_err k s)

/-- Total electrostatic energy stored across the `M`-phase capacitor ring (`E = (C_ring / 2) * ∑_i v_i^2`). -/
def m75_zn_ring_energy {M : Nat} (C_ring : F) (v : Fin M → F) : F :=
  (C_ring / 2) * finSum M (fun i => sq (v i))

/-- Stroboscopic stored resonator energy `U(x) = (C_0 * x^2) / 2`. -/
def m75_dtc_stored_energy (C_0 x : F) : F :=
  (C_0 * sq x) / 2

/-- External parametric varactor pump work injected over one drive period `T`:
    `W_pump = ((C_0 * x^2) / 2) * (eps_pump * (2 + eps_pump - 2 * alpha * x^2))`. -/
def m75_dtc_pump_work_cycle (C_0 eps_pump alpha x : F) : F :=
  ((C_0 * sq x) / 2) * (eps_pump * ((2 : F) + eps_pump - 2 * (alpha * sq x)))

/-- Passive resistive and nonlinear varactor-damping Joule heat dissipated over one drive period `T`:
    `Q_Joule = ((C_0 * x^2) / 2) * ((alpha * x^2) * (2 - alpha * x^2))`. -/
def m75_dtc_joule_dissipation_cycle (C_0 alpha x : F) : F :=
  ((C_0 * sq x) / 2) * ((alpha * sq x) * ((2 : F) - alpha * sq x))

/-- Per-cycle universe entropy production `ΔS_univ = Q_Joule_cycle / T_amb` exported to the ambient bath. -/
def m75_dtc_cycle_entropy_production (Q_Joule_cycle T_amb : F) : F :=
  Q_Joule_cycle / T_amb

/-- Cell 1 update of a diffusively coupled two-cell `2T` Discrete Time-Crystal array (`g_sync > 0`). -/
def m75_coupled_dtc_cell1 (eps_pump alpha g_sync x_1 x_2 : F) : F :=
  m75_dtc_step eps_pump alpha x_1 -
    g_sync * (m75_dtc_step eps_pump alpha x_1 - m75_dtc_step eps_pump alpha x_2)

/-- Cell 2 update of a diffusively coupled two-cell `2T` Discrete Time-Crystal array (`g_sync > 0`). -/
def m75_coupled_dtc_cell2 (eps_pump alpha g_sync x_1 x_2 : F) : F :=
  m75_dtc_step eps_pump alpha x_2 +
    g_sync * (m75_dtc_step eps_pump alpha x_1 - m75_dtc_step eps_pump alpha x_2)


/-! ### Section 75.1: Foundational `OrderedField` Algebraic & Polynomial Helpers -/

private theorem m75_two_mul (x : F) : (2 : F) * x = x + x := by
  calc (2 : F) * x
    _ = ((1 : F) + 1) * x := rfl
    _ = (1 : F) * x + (1 : F) * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]

private theorem m75_one_lt_two : (1 : F) < 2 := by
  have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h := OrderedField.add_lt_add_left h01 (1 : F)
  rw [add_zero] at h
  exact h

private theorem m75_ne_of_lt {a b : F} (h : a < b) : a ≠ b :=
  fun heq => OrderedField.lt_irrefl a (heq ▸ h)

private theorem m75_eq_zero_or_eq_zero_of_mul_eq_zero {a b : F} (h : a * b = 0) :
    a = 0 ∨ b = 0 := by
  cases OrderedField.lt_trichotomy a 0 with
  | inl hlt =>
    have ha : a ≠ 0 := m75_ne_of_lt hlt
    apply Or.inr
    calc b
      _ = (inv a * a) * b := by rw [inv_mul_cancel ha, one_mul]
      _ = inv a * (a * b) := mul_assoc (inv a) a b
      _ = 0 := by rw [h, mul_zero]
  | inr hrest =>
    cases hrest with
    | inl heq => exact Or.inl heq
    | inr hgt =>
      have ha : a ≠ 0 := ne_of_gt hgt
      apply Or.inr
      calc b
        _ = (inv a * a) * b := by rw [inv_mul_cancel ha, one_mul]
        _ = inv a * (a * b) := mul_assoc (inv a) a b
        _ = 0 := by rw [h, mul_zero]

private theorem m75_self_ne_neg_self {x : F} (hx : x ≠ 0) : -x ≠ x := by
  intro heq
  have h2x : (2 : F) * x = 0 := by
    rw [m75_two_mul]
    exact (congrArg (fun y => y + x) heq.symm).trans (neg_add_cancel x)
  cases m75_eq_zero_or_eq_zero_of_mul_eq_zero h2x with
  | inl h2 => exact two_ne_zero h2
  | inr hx0 => exact hx hx0

private theorem m75_sq_neg (x : F) : sq (-x) = sq x := by
  unfold sq
  exact neg_mul_neg x x

private theorem m75_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m75_diff_of_squares (a b : F) : sq a - sq b = (a - b) * (a + b) := by
  unfold sq
  calc a * a - b * b
    _ = (a * a - a * b) + (a * b - b * b) :=
        (sub_add_sub_cancel (a * a) (a * b) (b * b)).symm
    _ = (a * a - b * a) + (a * b - b * b) := by rw [mul_comm a b]
    _ = (a - b) * a + (a - b) * b := by rw [← sub_mul, ← sub_mul]
    _ = (a - b) * (a + b) := (mul_add (a - b) a b).symm

theorem m75_sq_add_shift (a d : F) : sq (a + d) = sq a + (2 * a + d) * d := by
  unfold sq
  calc (a + d) * (a + d)
    _ = (a + d) * a + (a + d) * d := mul_add (a + d) a d
    _ = (a * a + d * a) + (a * d + d * d) := by rw [add_mul, add_mul]
    _ = a * a + (d * a + (a * d + d * d)) := add_assoc (a * a) (d * a) _
    _ = a * a + ((a * d + a * d) + d * d) := by
        rw [mul_comm d a, ← add_assoc (a * d) (a * d) (d * d)]
    _ = a * a + (((a + a) * d) + d * d) := by rw [← add_mul a a d]
    _ = a * a + ((2 * a) * d + d * d) := by rw [← m75_two_mul a]
    _ = a * a + (2 * a + d) * d := by rw [← add_mul (2 * a) d d]

theorem m75_sq_one_sub (u : F) : sq ((1 : F) - u) = (1 : F) + u * (u - 2) := by
  unfold sq
  calc ((1 : F) - u) * ((1 : F) - u)
    _ = ((1 : F) - u) * 1 - ((1 : F) - u) * u := mul_sub (1 - u) 1 u
    _ = ((1 : F) - u) - (u - u * u) := by rw [mul_one, sub_mul, one_mul]
    _ = (1 : F) + ((-u) + (-(u - u * u))) := by
        rw [sub_eq_add_neg (1 - u) _, sub_eq_add_neg 1 u, add_assoc]
    _ = (1 : F) + ((-u) + (u * u - u)) := by rw [neg_sub]
    _ = (1 : F) + (u * u - (u + u)) := by
        rw [sub_eq_add_neg (u * u) u, ← add_assoc (-u) (u * u) (-u),
            add_comm (-u) (u * u), add_assoc (u * u) (-u) (-u),
            ← neg_add u u, ← sub_eq_add_neg]
    _ = (1 : F) + (u * u - u * 2) := by
        rw [← m75_two_mul u, mul_comm 2 u]
    _ = (1 : F) + u * (u - 2) := by rw [← mul_sub u u 2]

private theorem m75_sub_sub_sub_comm (a b c d : F) : (a - b) - (c - d) = (a - c) - (b - d) := by
  calc (a - b) - (c - d)
    _ = (a + (-b)) + ((-c) + d) := by
        rw [sub_eq_add_neg (a - b) (c - d), sub_eq_add_neg a b,
            neg_sub, sub_eq_add_neg d c, add_comm d (-c)]
    _ = (a + (-c)) + (d + (-b)) := by
        rw [add_add_add_comm a (-b) (-c) d, add_comm (-b) d]
    _ = (a - c) - (b - d) := by
        rw [← sub_eq_add_neg d b, ← neg_sub b d, ← sub_eq_add_neg a c, ← sub_eq_add_neg]

private theorem m75_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b := by
  cases (le_iff_lt_or_eq 0 c).mp hc with
  | inl hc_pos =>
    cases (le_iff_lt_or_eq a b).mp hab with
    | inl hlt => exact le_of_lt (mul_lt_mul_of_pos_left hlt hc_pos)
    | inr heq =>
      rw [heq]
      exact le_refl _
  | inr hc_zero =>
    rw [← hc_zero, zero_mul, zero_mul]
    exact le_refl 0

private theorem m75_mul_le_mul_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact m75_mul_le_mul_of_nonneg_left hab hc


/-! ### Section 75.2: Contractive LTI No-Go & Linear Parametric Mathieu Runaway No-Go -/

/-- Any contractive LTI eigenvalue (`sq rho < 1`) strictly excludes both `+1` (`T`-resonance)
    and `-1` (`2T`-subharmonic flip), ensuring `1 - rho ≠ 0` and `1 + rho ≠ 0`. -/
theorem m75_contractive_rho_excludes_unit_eigenvalues {rho : F} (h_sq : sq rho < 1) :
    rho ≠ 1 ∧ rho ≠ -1 ∧ (1 : F) - rho ≠ 0 ∧ (1 : F) + rho ≠ 0 := by
  have h_ne_one : rho ≠ 1 := by
    intro h1
    have hsq1 : sq rho = 1 := by
      unfold sq
      rw [h1, mul_one]
    rw [hsq1] at h_sq
    exact OrderedField.lt_irrefl 1 h_sq
  have h_ne_neg_one : rho ≠ -1 := by
    intro hn1
    have hsq1 : sq rho = 1 := by
      rw [hn1, m75_sq_neg]
      unfold sq
      exact mul_one 1
    rw [hsq1] at h_sq
    exact OrderedField.lt_irrefl 1 h_sq
  have h_sub_ne : (1 : F) - rho ≠ 0 := by
    intro h0
    exact h_ne_one (sub_eq_zero_iff.mp h0).symm
  have h_add_ne : (1 : F) + rho ≠ 0 := by
    intro h0
    exact h_ne_neg_one (eq_neg_of_add_eq_zero h0)
  exact ⟨h_ne_one, h_ne_neg_one, h_sub_ne, h_add_ne⟩

/-- **Flagship Theorem 75.1 (`invented_m75_lti_contractive_drive_unique_t_periodic_response_nogo`)**:
    In any stable LTI step map `x_{n+1} = rho * x_n + u_drive` driven by a `T`-periodic stroboscopic
    input (`sq rho < 1`, automatically forcing `rho ≠ -1` and `1 - rho ≠ 0`):
    1. There exists a **unique** `T`-periodic fixed point `x_fp = u_drive / (1 - rho)`, AND
    2. **Every period-`2T` orbit (`x_2 = x_0`) satisfies `(1 + rho) * (x_1 - x_0) = 0` and collapses
       identically to `x_1 = x_0 = u_drive / (1 - rho)`** — proving stable LTI circuits can NEVER
       spontaneously break discrete `T → 2T` time-translation symmetry! -/
theorem invented_m75_lti_contractive_drive_unique_t_periodic_response_nogo
    {rho u_drive : F} (h_sq : sq rho < 1) :
    (rho ≠ -1 ∧ (1 : F) - rho ≠ 0) ∧
    m75_lti_stroboscopic_step rho u_drive (u_drive / ((1 : F) - rho)) =
      u_drive / ((1 : F) - rho) ∧
    (∀ x : F, m75_lti_stroboscopic_step rho u_drive x = x →
      x = u_drive / ((1 : F) - rho)) ∧
    (∀ x_0 : F,
      let x_1 := m75_lti_stroboscopic_step rho u_drive x_0
      let x_2 := m75_lti_stroboscopic_step rho u_drive x_1
      x_2 = x_0 →
        ((1 : F) + rho) * (x_1 - x_0) = 0 ∧
        x_1 = x_0 ∧
        x_0 = u_drive / ((1 : F) - rho)) := by
  have h_eigs := m75_contractive_rho_excludes_unit_eigenvalues h_sq
  have h_sub_ne : (1 : F) - rho ≠ 0 := h_eigs.2.2.1
  have h_add_ne : (1 : F) + rho ≠ 0 := h_eigs.2.2.2
  have h_fp_fixed :
      m75_lti_stroboscopic_step rho u_drive (u_drive / ((1 : F) - rho)) =
      u_drive / ((1 : F) - rho) := by
    unfold m75_lti_stroboscopic_step
    apply eq_of_mul_right_cancel h_sub_ne
    calc (rho * (u_drive / ((1 : F) - rho)) + u_drive) * ((1 : F) - rho)
      _ = rho * ((u_drive / ((1 : F) - rho)) * ((1 : F) - rho)) + u_drive * ((1 : F) - rho) := by
          rw [add_mul, mul_assoc]
      _ = rho * u_drive + (u_drive - rho * u_drive) := by
          rw [div_mul_cancel _ h_sub_ne, mul_sub u_drive 1 rho, mul_one, mul_comm u_drive rho]
      _ = u_drive := by
          rw [add_comm (rho * u_drive) _, sub_add_cancel]
      _ = (u_drive / ((1 : F) - rho)) * ((1 : F) - rho) :=
          (div_mul_cancel u_drive h_sub_ne).symm
  have h_fp_unique : ∀ x : F, m75_lti_stroboscopic_step rho u_drive x = x →
      x = u_drive / ((1 : F) - rho) := by
    intro x hx
    unfold m75_lti_stroboscopic_step at hx
    apply (eq_div_iff_mul_eq h_sub_ne).mpr
    calc ((1 : F) - rho) * x
      _ = x - rho * x := by rw [sub_mul, one_mul]
      _ = (rho * x + u_drive) - rho * x := congrArg (fun y => y - rho * x) hx.symm
      _ = u_drive := by rw [add_comm (rho * x) u_drive, add_sub_cancel]
  refine ⟨⟨h_eigs.2.1, h_sub_ne⟩, h_fp_fixed, h_fp_unique, ?_⟩
  intro x_0
  dsimp only
  intro hx2
  have h_step_diff :
      m75_lti_stroboscopic_step rho u_drive (m75_lti_stroboscopic_step rho u_drive x_0) -
        m75_lti_stroboscopic_step rho u_drive x_0 =
      rho * (m75_lti_stroboscopic_step rho u_drive x_0 - x_0) := by
    unfold m75_lti_stroboscopic_step
    rw [sub_eq_add_neg (rho * (rho * x_0 + u_drive) + u_drive) _,
        neg_add, add_add_add_comm, add_neg_cancel u_drive, add_zero,
        ← sub_eq_add_neg, ← mul_sub]
  have h_factor :
      ((1 : F) + rho) * (m75_lti_stroboscopic_step rho u_drive x_0 - x_0) = 0 := by
    calc ((1 : F) + rho) * (m75_lti_stroboscopic_step rho u_drive x_0 - x_0)
      _ = (m75_lti_stroboscopic_step rho u_drive x_0 - x_0) +
            rho * (m75_lti_stroboscopic_step rho u_drive x_0 - x_0) := by
          rw [add_mul, one_mul]
      _ = (m75_lti_stroboscopic_step rho u_drive x_0 - x_0) +
            (x_0 - m75_lti_stroboscopic_step rho u_drive x_0) := by
          rw [← h_step_diff, hx2]
      _ = m75_lti_stroboscopic_step rho u_drive x_0 -
            m75_lti_stroboscopic_step rho u_drive x_0 :=
          sub_add_sub_cancel _ x_0 _
      _ = 0 := sub_self _
  have h_collapse : m75_lti_stroboscopic_step rho u_drive x_0 = x_0 := by
    cases m75_eq_zero_or_eq_zero_of_mul_eq_zero h_factor with
    | inl h1 => exact False.elim (h_add_ne h1)
    | inr h2 => exact sub_eq_zero_iff.mp h2
  exact ⟨h_factor, h_collapse, h_fp_unique x_0 h_collapse⟩

/-- Contractive LTI stroboscopic error shrinkage around `x_fp = u_drive / (1 - rho)`:
    `sq (step x - x_fp) = sq rho * sq (x - x_fp) < sq (x - x_fp)` whenever `x ≠ x_fp`. -/
theorem m75_lti_error_contraction_sq {rho u_drive x : F}
    (h_sq : sq rho < 1) (hne : x ≠ m75_lti_fixed_point rho u_drive) :
    sq (m75_lti_stroboscopic_step rho u_drive x - m75_lti_fixed_point rho u_drive) =
      sq rho * sq (x - m75_lti_fixed_point rho u_drive) ∧
    sq (m75_lti_stroboscopic_step rho u_drive x - m75_lti_fixed_point rho u_drive) <
      sq (x - m75_lti_fixed_point rho u_drive) := by
  have h_fp : m75_lti_stroboscopic_step rho u_drive (m75_lti_fixed_point rho u_drive) =
      m75_lti_fixed_point rho u_drive :=
    (invented_m75_lti_contractive_drive_unique_t_periodic_response_nogo h_sq).2.1
  have h_diff :
      m75_lti_stroboscopic_step rho u_drive x - m75_lti_fixed_point rho u_drive =
      rho * (x - m75_lti_fixed_point rho u_drive) := by
    calc m75_lti_stroboscopic_step rho u_drive x - m75_lti_fixed_point rho u_drive
      _ = m75_lti_stroboscopic_step rho u_drive x -
            m75_lti_stroboscopic_step rho u_drive (m75_lti_fixed_point rho u_drive) :=
          congrArg (fun y => m75_lti_stroboscopic_step rho u_drive x - y) h_fp.symm
      _ = rho * (x - m75_lti_fixed_point rho u_drive) := by
          unfold m75_lti_stroboscopic_step
          rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel u_drive,
              add_zero, ← sub_eq_add_neg, ← mul_sub]
  have h_eq :
      sq (m75_lti_stroboscopic_step rho u_drive x - m75_lti_fixed_point rho u_drive) =
      sq rho * sq (x - m75_lti_fixed_point rho u_drive) := by
    rw [h_diff]
    exact m75_sq_mul rho _
  have h_err_ne : x - m75_lti_fixed_point rho u_drive ≠ 0 :=
    fun h0 => hne (sub_eq_zero_iff.mp h0)
  have h_lt : sq rho * sq (x - m75_lti_fixed_point rho u_drive) <
      sq (x - m75_lti_fixed_point rho u_drive) := by
    have hm := mul_lt_mul_of_pos_right h_sq (sq_pos_of_ne_zero h_err_ne)
    rw [one_mul] at hm
    exact hm
  rw [← h_eq] at h_lt
  exact ⟨h_eq, h_lt⟩

/-- Exact single-step energy growth identity of the linear parametrically pumped Mathieu oscillator:
    `sq (m75_linear_mathieu_step eps_pump x) - sq x = (2 * eps_pump + sq eps_pump) * sq x`. -/
theorem m75_linear_mathieu_sq_growth_identity (eps_pump x : F) :
    sq (m75_linear_mathieu_step eps_pump x) - sq x =
      (2 * eps_pump + sq eps_pump) * sq x := by
  unfold m75_linear_mathieu_step
  rw [m75_sq_neg, m75_sq_mul]
  have h1 : sq ((1 : F) + eps_pump) = (1 : F) + (2 * eps_pump + sq eps_pump) := by
    rw [m75_sq_add_shift 1 eps_pump]
    unfold sq
    rw [mul_one, mul_one, add_mul]
  rw [h1, add_mul, one_mul, add_comm (sq x) _, add_sub_cancel]

/-- Unbounded `k`-step Bernoulli growth lower bound for a linear parametrically pumped oscillator:
    `(1 + k * (2 * eps_pump)) * sq x_0 ≤ sq (m75_linear_mathieu_iter eps_pump k x_0)` for `0 < eps_pump`. -/
theorem m75_linear_mathieu_bernoulli_lower_bound {eps_pump : F} (h_eps : (0 : F) < eps_pump)
    (k : Nat) (x_0 : F) :
    ((1 : F) + m75_nat_cast F k * (2 * eps_pump)) * sq x_0 ≤
      sq (m75_linear_mathieu_iter eps_pump k x_0) := by
  have h_nat_nn : ∀ m : Nat, (0 : F) ≤ m75_nat_cast F m := by
    intro m
    induction m with
    | zero => exact le_refl 0
    | succ n ih =>
      show (0 : F) ≤ m75_nat_cast F n + 1
      exact le_of_lt (add_pos_of_nonneg_of_pos ih OrderedField.zero_lt_one)
  have h2eps_pos : (0 : F) < 2 * eps_pump := OrderedField.mul_pos two_pos h_eps
  induction k with
  | zero =>
    show ((1 : F) + 0 * (2 * eps_pump)) * sq x_0 ≤ sq x_0
    rw [zero_mul, add_zero, one_mul]
    exact le_refl _
  | succ n ih =>
    let x_n := m75_linear_mathieu_iter eps_pump n x_0
    have h_step_eq :
        sq (m75_linear_mathieu_step eps_pump x_n) =
        ((1 : F) + (2 * eps_pump + sq eps_pump)) * sq x_n := by
      have hid := m75_linear_mathieu_sq_growth_identity eps_pump x_n
      calc sq (m75_linear_mathieu_step eps_pump x_n)
        _ = (sq (m75_linear_mathieu_step eps_pump x_n) - sq x_n) + sq x_n :=
            (sub_add_cancel _ _).symm
        _ = (2 * eps_pump + sq eps_pump) * sq x_n + 1 * sq x_n := by
            rw [hid, one_mul]
        _ = ((1 : F) + (2 * eps_pump + sq eps_pump)) * sq x_n := by
            rw [add_comm _ (1 * sq x_n), ← add_mul]
    have h_drop_sq :
        ((1 : F) + 2 * eps_pump) * sq x_n ≤
        ((1 : F) + (2 * eps_pump + sq eps_pump)) * sq x_n := by
      apply m75_mul_le_mul_of_nonneg_right _ (sq_nonneg x_n)
      apply hyst_sub_nonneg_iff.mp
      have hsub : ((1 : F) + (2 * eps_pump + sq eps_pump)) - ((1 : F) + 2 * eps_pump) =
          sq eps_pump := by
        rw [← add_assoc 1 (2 * eps_pump) (sq eps_pump),
            add_comm ((1 : F) + 2 * eps_pump) (sq eps_pump), add_sub_cancel]
      rw [hsub]
      exact sq_nonneg eps_pump
    have h_use_ih :
        ((1 : F) + 2 * eps_pump) * (((1 : F) + m75_nat_cast F n * (2 * eps_pump)) * sq x_0) ≤
        ((1 : F) + 2 * eps_pump) * sq x_n :=
      m75_mul_le_mul_of_nonneg_left ih
        (le_of_lt (add_pos OrderedField.zero_lt_one h2eps_pos))
    have h_bern :
        ((1 : F) + m75_nat_cast F (n + 1) * (2 * eps_pump)) * sq x_0 ≤
        ((1 : F) + 2 * eps_pump) * (((1 : F) + m75_nat_cast F n * (2 * eps_pump)) * sq x_0) := by
      rw [← mul_assoc ((1 : F) + 2 * eps_pump) _ (sq x_0)]
      apply m75_mul_le_mul_of_nonneg_right _ (sq_nonneg x_0)
      apply hyst_sub_nonneg_iff.mp
      let A := m75_nat_cast F n * (2 * eps_pump)
      have hexp :
          ((1 : F) + 2 * eps_pump) * ((1 : F) + A) -
            ((1 : F) + (m75_nat_cast F n + 1) * (2 * eps_pump)) =
          (2 * eps_pump) * A := by
        calc ((1 : F) + 2 * eps_pump) * ((1 : F) + A) -
              ((1 : F) + (m75_nat_cast F n + 1) * (2 * eps_pump))
          _ = (((1 : F) + 2 * eps_pump) * 1 + ((1 : F) + 2 * eps_pump) * A) -
              ((1 : F) + (A + 2 * eps_pump)) := by
              rw [mul_add, add_mul (m75_nat_cast F n) 1 (2 * eps_pump), one_mul]
          _ = (((1 : F) + (A + 2 * eps_pump)) + (2 * eps_pump) * A) -
              ((1 : F) + (A + 2 * eps_pump)) := by
              rw [mul_one, add_mul 1 (2 * eps_pump) A, one_mul,
                  ← add_assoc ((1 : F) + 2 * eps_pump) A ((2 * eps_pump) * A),
                  add_assoc 1 (2 * eps_pump) A, add_comm (2 * eps_pump) A]
          _ = (2 * eps_pump) * A := by
              rw [add_comm ((1 : F) + (A + 2 * eps_pump)) _, add_sub_cancel]
      show (0 : F) ≤
        ((1 : F) + 2 * eps_pump) * ((1 : F) + A) -
          ((1 : F) + (m75_nat_cast F n + 1) * (2 * eps_pump))
      rw [hexp]
      exact mul_nonneg (le_of_lt h2eps_pos)
        (mul_nonneg (h_nat_nn n) (le_of_lt h2eps_pos))
    have h12 := hyst_le_trans h_bern h_use_ih
    have h13 := hyst_le_trans h12 h_drop_sq
    rw [← h_step_eq] at h13
    exact h13

/-- **Flagship Theorem 75.2 (`invented_m75_linear_parametric_mathieu_unbounded_runaway_nogo`)**:
    In a purely **linear** parametrically pumped oscillator inside the subharmonic Mathieu tongue
    (`x_{n+1} = - ((1 + eps_pump) * x_n)` with `eps_pump > 0`):
    1. Every non-zero state strictly amplifies every period: `sq x_n < sq (m75_linear_mathieu_step eps_pump x_n)`,
    2. Multi-step amplitude grows unboundedly at least linearly in `k` (`(1 + k * (2 * eps_pump)) * sq x_0 ≤ sq x_k`),
    3. **Zero bounded non-trivial `2T`-periodic orbit exists** (`x_2 = x_0 → x_0 = 0`) — linear parametric
       pumping suffers unbounded dielectric breakdown rather than forming a stable time crystal! -/
theorem invented_m75_linear_parametric_mathieu_unbounded_runaway_nogo
    {eps_pump : F} (h_eps : (0 : F) < eps_pump) :
    (∀ x_n : F, x_n ≠ 0 → sq x_n < sq (m75_linear_mathieu_step eps_pump x_n)) ∧
    (∀ (k : Nat) (x_0 : F),
      ((1 : F) + m75_nat_cast F k * (2 * eps_pump)) * sq x_0 ≤
        sq (m75_linear_mathieu_iter eps_pump k x_0)) ∧
    (∀ x_0 : F,
      m75_linear_mathieu_step eps_pump (m75_linear_mathieu_step eps_pump x_0) = x_0 →
      x_0 = 0) := by
  have h_grow : ∀ x_n : F, x_n ≠ 0 → sq x_n < sq (m75_linear_mathieu_step eps_pump x_n) := by
    intro x_n hne
    apply lt_of_sub_pos
    rw [m75_linear_mathieu_sq_growth_identity]
    have hg : (0 : F) < 2 * eps_pump + sq eps_pump :=
      add_pos (OrderedField.mul_pos two_pos h_eps) (sq_pos_of_ne_zero (ne_of_gt h_eps))
    exact OrderedField.mul_pos hg (sq_pos_of_ne_zero hne)
  refine ⟨h_grow, m75_linear_mathieu_bernoulli_lower_bound h_eps, ?_⟩
  intro x_0 hx2
  cases OrderedField.lt_trichotomy x_0 0 with
  | inl hlt =>
    have hne0 : x_0 ≠ 0 := m75_ne_of_lt hlt
    have hlt1 : sq x_0 < sq (m75_linear_mathieu_step eps_pump x_0) := h_grow x_0 hne0
    have hne1 : m75_linear_mathieu_step eps_pump x_0 ≠ 0 := by
      intro h0
      rw [h0] at hlt1
      unfold sq at hlt1
      rw [mul_zero] at hlt1
      exact OrderedField.lt_irrefl 0 (OrderedField.lt_trans (sq_pos_of_ne_zero hne0) hlt1)
    have hlt2 : sq (m75_linear_mathieu_step eps_pump x_0) <
        sq (m75_linear_mathieu_step eps_pump (m75_linear_mathieu_step eps_pump x_0)) :=
      h_grow _ hne1
    rw [hx2] at hlt2
    exact False.elim (OrderedField.lt_irrefl (sq x_0) (OrderedField.lt_trans hlt1 hlt2))
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hne0 : x_0 ≠ 0 := ne_of_gt hgt
      have hlt1 : sq x_0 < sq (m75_linear_mathieu_step eps_pump x_0) := h_grow x_0 hne0
      have hne1 : m75_linear_mathieu_step eps_pump x_0 ≠ 0 := by
        intro h0
        rw [h0] at hlt1
        unfold sq at hlt1
        rw [mul_zero] at hlt1
        exact OrderedField.lt_irrefl 0 (OrderedField.lt_trans (sq_pos_of_ne_zero hne0) hlt1)
      have hlt2 : sq (m75_linear_mathieu_step eps_pump x_0) <
          sq (m75_linear_mathieu_step eps_pump (m75_linear_mathieu_step eps_pump x_0)) :=
        h_grow _ hne1
      rw [hx2] at hlt2
      exact False.elim (OrderedField.lt_irrefl (sq x_0) (OrderedField.lt_trans hlt1 hlt2))


/-! ### Section 75.3: Spontaneous `T → 2T` Discrete Time-Crystal Order in Kerr/Varactor Circuits -/

/-- Exact `Z_2` Ising polarity symmetry (oddness) of the Kerr/varactor Discrete Time-Crystal step map. -/
theorem m75_dtc_step_odd_z2_symmetry (eps_pump alpha x : F) :
    m75_dtc_step eps_pump alpha (-x) = - (m75_dtc_step eps_pump alpha x) := by
  unfold m75_dtc_step
  rw [m75_sq_neg, mul_neg, neg_neg]

/-- Inside the global trapping basin `sq x < (2 + eps_pump) / alpha` (`alpha > 0`), the origin `x = 0`
    is the **only** `T`-periodic fixed point of `m75_dtc_step` — any non-zero steady state inside the
    basin MUST break discrete `T`-translation symmetry! -/
theorem m75_dtc_only_origin_t_fixed_in_basin {eps_pump alpha x : F}
    (h_alpha : (0 : F) < alpha) (h_basin : sq x < ((2 : F) + eps_pump) / alpha)
    (h_fixed : m75_dtc_step eps_pump alpha x = x) :
    x = 0 := by
  have h_prod : (((2 : F) + eps_pump) - alpha * sq x) * x = 0 := by
    calc (((2 : F) + eps_pump) - alpha * sq x) * x
      _ = (((1 : F) + ((1 : F) + eps_pump)) - alpha * sq x) * x := by
          show ((((1 : F) + 1) + eps_pump) - alpha * sq x) * x = _
          rw [add_assoc 1 1 eps_pump]
      _ = ((1 : F) + (((1 : F) + eps_pump) - alpha * sq x)) * x := by
          rw [sub_eq_add_neg, add_assoc 1 ((1 : F) + eps_pump) _, ← sub_eq_add_neg]
      _ = x + (((1 : F) + eps_pump - alpha * sq x) * x) := by
          rw [add_mul, one_mul]
      _ = (m75_dtc_step eps_pump alpha x) + (((1 : F) + eps_pump - alpha * sq x) * x) :=
          congrArg (fun y => y + (((1 : F) + eps_pump - alpha * sq x) * x)) h_fixed.symm
      _ = 0 := neg_add_cancel _
  cases m75_eq_zero_or_eq_zero_of_mul_eq_zero h_prod with
  | inr hx0 => exact hx0
  | inl h_b =>
    have h_lt : alpha * sq x < (2 : F) + eps_pump := by
      have hm := mul_lt_mul_of_pos_left h_basin h_alpha
      rw [mul_div_cancel_left _ (ne_of_gt h_alpha)] at hm
      exact hm
    have h_pos : (0 : F) < ((2 : F) + eps_pump) - alpha * sq x := sub_pos_of_lt h_lt
    exact False.elim (ne_of_gt h_pos h_b)

/-- Eternal stroboscopic `2T` subharmonic crystal alternation across all integer periods `k : Nat`:
    `step^(2k)(x_star) = x_star` and `step^(2k + 1)(x_star) = - x_star`. -/
theorem m75_dtc_crystal_stroboscopic_alternation {eps_pump alpha x_star : F}
    (h_alpha : (0 : F) < alpha) (h_star : sq x_star = eps_pump / alpha) (k : Nat) :
    m75_dtc_iter eps_pump alpha (2 * k) x_star = x_star ∧
    m75_dtc_iter eps_pump alpha (2 * k + 1) x_star = -x_star := by
  have h_one : m75_dtc_step eps_pump alpha x_star = -x_star := by
    unfold m75_dtc_step
    rw [h_star, mul_div_cancel_left _ (ne_of_gt h_alpha), add_sub_cancel, one_mul]
  have h_two : m75_dtc_step eps_pump alpha (-x_star) = x_star := by
    rw [m75_dtc_step_odd_z2_symmetry, h_one, neg_neg]
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    show m75_dtc_step eps_pump alpha x_star = -x_star
    exact h_one
  | succ n ih =>
    have heven : 2 * (n + 1) = (2 * n + 1) + 1 := rfl
    have hodd : 2 * (n + 1) + 1 = (2 * (n + 1)) + 1 := rfl
    have h_ev_val : m75_dtc_iter eps_pump alpha (2 * (n + 1)) x_star = x_star := by
      rw [heven]
      show m75_dtc_step eps_pump alpha (m75_dtc_iter eps_pump alpha (2 * n + 1) x_star) = x_star
      rw [ih.2, h_two]
    refine ⟨h_ev_val, ?_⟩
    rw [hodd]
    show m75_dtc_step eps_pump alpha (m75_dtc_iter eps_pump alpha (2 * (n + 1)) x_star) = -x_star
    rw [h_ev_val, h_one]

/-- **Flagship Theorem 75.3 (`invented_m75_nonlinear_kerr_varactor_spontaneous_2t_time_crystal_orbit`)**:
    Introducing passive nonlinear Kerr/varactor saturation `alpha > 0` into the `T`-driven stroboscopic
    oscillator `m75_dtc_step eps_pump alpha x = - ((1 + eps_pump - alpha * sq x) * x)` (`eps_pump > 0`):
    For ANY crystal amplitude `x_star` satisfying `sq x_star = eps_pump / alpha`:
    1. **`T`-Translation Symmetry Is Strictly Broken**: `x_star ≠ 0`,
       `m75_dtc_step eps_pump alpha x_star = - x_star`, and `- x_star ≠ x_star`,
    2. **Exact `2T` Subharmonic Crystal Order Emerges**:
       `m75_dtc_step eps_pump alpha (m75_dtc_step eps_pump alpha x_star) = x_star`,
    3. **Origin `x = 0` Is Repelling**: For every small fluctuation `0 < sq x < eps_pump / alpha`,
       `sq x < sq (m75_dtc_step eps_pump alpha x)` (spontaneous symmetry-breaking growth out of noise)! -/
theorem invented_m75_nonlinear_kerr_varactor_spontaneous_2t_time_crystal_orbit
    {eps_pump alpha x_star : F}
    (h_eps : (0 : F) < eps_pump) (h_alpha : (0 : F) < alpha)
    (h_star : sq x_star = eps_pump / alpha) :
    x_star ≠ 0 ∧
    m75_dtc_step eps_pump alpha x_star = -x_star ∧
    m75_dtc_step eps_pump alpha x_star ≠ x_star ∧
    m75_dtc_step eps_pump alpha (m75_dtc_step eps_pump alpha x_star) = x_star ∧
    (∀ x : F, (0 : F) < sq x → sq x < eps_pump / alpha →
      sq x < sq (m75_dtc_step eps_pump alpha x)) := by
  have h_x_ne : x_star ≠ 0 := by
    intro hx0
    have hsq0 : sq x_star = 0 := by
      unfold sq
      rw [hx0, mul_zero]
    have hpos : (0 : F) < eps_pump / alpha := div_pos h_eps h_alpha
    rw [← h_star, hsq0] at hpos
    exact OrderedField.lt_irrefl 0 hpos
  have h_step1 : m75_dtc_step eps_pump alpha x_star = -x_star := by
    unfold m75_dtc_step
    rw [h_star, mul_div_cancel_left _ (ne_of_gt h_alpha), add_sub_cancel, one_mul]
  have h_broken : m75_dtc_step eps_pump alpha x_star ≠ x_star := by
    rw [h_step1]
    exact m75_self_ne_neg_self h_x_ne
  have h_step2 :
      m75_dtc_step eps_pump alpha (m75_dtc_step eps_pump alpha x_star) = x_star := by
    rw [h_step1, m75_dtc_step_odd_z2_symmetry, h_step1, neg_neg]
  refine ⟨h_x_ne, h_step1, h_broken, h_step2, ?_⟩
  intro x hsq_pos hsq_lt
  have h_ax_lt : alpha * sq x < eps_pump := by
    have hm := mul_lt_mul_of_pos_left hsq_lt h_alpha
    rw [mul_div_cancel_left _ (ne_of_gt h_alpha)] at hm
    exact hm
  let d := eps_pump - alpha * sq x
  have hd_pos : (0 : F) < d := sub_pos_of_lt h_ax_lt
  have h_gain : (1 : F) + eps_pump - alpha * sq x = (1 : F) + d := by
    unfold d
    rw [sub_eq_add_neg ((1 : F) + eps_pump) _, add_assoc, ← sub_eq_add_neg]
  apply lt_of_sub_pos
  unfold m75_dtc_step
  rw [m75_sq_neg, m75_sq_mul, h_gain]
  have h_sq_d : sq ((1 : F) + d) * sq x - sq x = (2 * d + sq d) * sq x := by
    have h1 : sq ((1 : F) + d) = (1 : F) + (2 * d + sq d) := by
      rw [m75_sq_add_shift 1 d]
      unfold sq
      rw [mul_one, mul_one, add_mul]
    rw [h1, add_mul, one_mul, add_comm (sq x) _, add_sub_cancel]
  rw [h_sq_d]
  have h_coeff_pos : (0 : F) < 2 * d + sq d :=
    add_pos (OrderedField.mul_pos two_pos hd_pos) (sq_pos_of_ne_zero (ne_of_gt hd_pos))
  exact OrderedField.mul_pos h_coeff_pos hsq_pos


/-! ### Section 75.4: Local Exponential Rigidity & Super-Stable Deadbeat (`eps_pump = 1/2`) Locking -/

/-- Exact calculus-free Taylor/secant perturbation expansion around ANY crystal branch `x_star`
    satisfying `alpha * sq x_star = eps_pump` (covering BOTH `+x_star` and `-x_star`!):
    `m75_dtc_step eps_pump alpha (x_star + delta) - (- x_star) = J_1 * delta + (alpha * (3 * x_star + delta)) * sq delta`
    where `J_1 = - (1 - 2 * eps_pump)`. -/
theorem m75_dtc_exact_perturbation_expansion {eps_pump alpha x_star delta : F}
    (h_star_mul : alpha * sq x_star = eps_pump) :
    m75_dtc_step eps_pump alpha (x_star + delta) - (-x_star) =
      m75_dtc_j1_multiplier eps_pump * delta + (alpha * (3 * x_star + delta)) * sq delta := by
  have h_factor1 :
      (1 : F) + eps_pump - alpha * sq (x_star + delta) =
      (1 : F) - alpha * ((2 * x_star + delta) * delta) := by
    rw [m75_sq_add_shift x_star delta, mul_add, h_star_mul]
    calc ((1 : F) + eps_pump) - (eps_pump + alpha * ((2 * x_star + delta) * delta))
      _ = ((1 : F) + eps_pump) + ((-eps_pump) + (-(alpha * ((2 * x_star + delta) * delta)))) := by
          rw [sub_eq_add_neg, neg_add]
      _ = (((1 : F) + eps_pump) + (-eps_pump)) + (-(alpha * ((2 * x_star + delta) * delta))) :=
          (add_assoc _ _ _).symm
      _ = (1 : F) - alpha * ((2 * x_star + delta) * delta) := by
          rw [add_assoc 1 eps_pump (-eps_pump), add_neg_cancel, add_zero, ← sub_eq_add_neg]
  have h_quad :
      (2 * x_star + delta) * (x_star + delta) =
      2 * sq x_star + (3 * x_star + delta) * delta := by
    have h3 : (3 : F) * x_star = 2 * x_star + x_star := by
      show ((2 : F) + 1) * x_star = 2 * x_star + x_star
      rw [add_mul, one_mul]
    unfold sq
    calc (2 * x_star + delta) * (x_star + delta)
      _ = (2 * x_star + delta) * x_star + (2 * x_star + delta) * delta :=
          mul_add (2 * x_star + delta) x_star delta
      _ = ((2 * x_star) * x_star + delta * x_star) + ((2 * x_star) * delta + delta * delta) := by
          rw [add_mul, add_mul]
      _ = 2 * (x_star * x_star) + (delta * x_star + ((2 * x_star) * delta + delta * delta)) := by
          rw [mul_assoc 2 x_star x_star, add_assoc]
      _ = 2 * (x_star * x_star) + (((2 * x_star + x_star) + delta) * delta) := by
          rw [mul_comm delta x_star, ← add_assoc (x_star * delta) _ (delta * delta),
              add_comm (x_star * delta) ((2 * x_star) * delta),
              ← add_mul (2 * x_star) x_star delta, ← add_mul (2 * x_star + x_star) delta delta]
      _ = 2 * (x_star * x_star) + (3 * x_star + delta) * delta := by rw [← h3]
  unfold m75_dtc_step m75_dtc_j1_multiplier
  rw [h_factor1]
  calc (-(((1 : F) - alpha * ((2 * x_star + delta) * delta)) * (x_star + delta))) - (-x_star)
    _ = (-(x_star + delta) + (alpha * ((2 * x_star + delta) * delta)) * (x_star + delta)) + x_star := by
        rw [sub_mul, one_mul, sub_eq_add_neg (x_star + delta) _, neg_add, neg_neg,
            sub_eq_add_neg _ (-x_star), neg_neg]
    _ = (-delta) + (alpha * ((2 * x_star + delta) * (x_star + delta))) * delta := by
        have h_cancel_x : (-(x_star + delta) + x_star) = -delta := by
          rw [neg_add, add_comm (-x_star) (-delta), add_assoc (-delta) (-x_star) x_star,
              neg_add_cancel, add_zero]
        have h_reassoc :
            (alpha * ((2 * x_star + delta) * delta)) * (x_star + delta) =
            (alpha * ((2 * x_star + delta) * (x_star + delta))) * delta := by
          rw [mul_assoc alpha ((2 * x_star + delta) * delta) (x_star + delta),
              mul_assoc (2 * x_star + delta) delta (x_star + delta),
              mul_comm delta (x_star + delta),
              ← mul_assoc (2 * x_star + delta) (x_star + delta) delta,
              ← mul_assoc alpha _ delta]
        rw [h_reassoc, add_comm (-(x_star + delta)) _, add_assoc, h_cancel_x, add_comm _ (-delta)]
    _ = (-delta) + (2 * eps_pump + alpha * ((3 * x_star + delta) * delta)) * delta := by
        rw [h_quad, mul_add, ← mul_assoc alpha 2 (sq x_star), mul_comm alpha 2,
            mul_assoc 2 alpha (sq x_star), h_star_mul]
    _ = (-((1 : F) - 2 * eps_pump)) * delta + (alpha * (3 * x_star + delta)) * sq delta := by
        unfold sq
        rw [add_mul, ← add_assoc (-delta) ((2 * eps_pump) * delta) _,
            ← mul_assoc alpha (3 * x_star + delta) delta,
            mul_assoc (alpha * (3 * x_star + delta)) delta delta]
        have h_lin : (-delta) + (2 * eps_pump) * delta = (-((1 : F) - 2 * eps_pump)) * delta := by
          rw [neg_sub, sub_mul, one_mul, sub_eq_add_neg, add_comm]
        rw [h_lin]

/-- Exact finite-difference secant quotient identity at `± x_star` (`delta ≠ 0`):
    `(step(x_star + delta) - step(x_star)) / delta = J_1 + (alpha * (3 * x_star + delta)) * delta`. -/
theorem m75_dtc_secant_jacobian_decomposition {eps_pump alpha x_star delta : F}
    (h_star_mul : alpha * sq x_star = eps_pump) (h_delta : delta ≠ 0) :
    (m75_dtc_step eps_pump alpha (x_star + delta) - m75_dtc_step eps_pump alpha x_star) / delta =
      m75_dtc_j1_multiplier eps_pump + (alpha * (3 * x_star + delta)) * delta := by
  have h_at_star : m75_dtc_step eps_pump alpha x_star = -x_star := by
    unfold m75_dtc_step
    rw [h_star_mul, add_sub_cancel, one_mul]
  rw [h_at_star, m75_dtc_exact_perturbation_expansion h_star_mul]
  unfold sq
  rw [← mul_assoc (alpha * (3 * x_star + delta)) delta delta,
      ← add_mul (m75_dtc_j1_multiplier eps_pump) _ delta,
      mul_div_cancel_right _ h_delta]

/-- Universal unit-minus-square factorization `1 - sq (1 - 2 * c) = (4 * c) * (1 - c)` governing
    both Floquet `2T` stability (`0 < eps_pump < 1`) and diffusive spatial coupling (`0 < g_sync < 1`). -/
theorem m75_unit_minus_sq_linear_two_factor (c : F) :
    (1 : F) - sq ((1 : F) - 2 * c) = (4 * c) * ((1 : F) - c) := by
  rw [m75_sq_one_sub (2 * c)]
  have h22 : (2 : F) * 2 = 4 := by
    rw [m75_two_mul 2]
    rfl
  calc (1 : F) - ((1 : F) + (2 * c) * (2 * c - 2))
    _ = -((2 * c) * (2 * c - 2)) := by
        rw [sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]
    _ = (2 * c) * ((2 : F) - 2 * c) := by
        rw [← mul_neg, neg_sub]
    _ = (2 * c) * (2 * ((1 : F) - c)) := by
        rw [mul_sub 2 1 c, mul_one]
    _ = ((2 * 2) * c) * ((1 : F) - c) := by
        rw [← mul_assoc (2 * c) 2 ((1 : F) - c), mul_comm (2 * c) 2, mul_assoc 2 2 c]
    _ = (4 * c) * ((1 : F) - c) := by rw [h22]

/-- **Flagship Theorem 75.4 (`invented_m75_time_crystal_local_perturbation_exponential_rigidity`)**:
    **Time-Crystal Exponential Rigidity & Super-Stable Deadbeat Locking Theorem!**
    Perturbing the `2T` time-crystal orbit `x = x_star + delta` around `sq x_star = eps_pump / alpha`
    (`alpha > 0`):
    1. Both crystal branches `+x_star` and `-x_star` have exact linearized Jacobian multiplier
       `J_1 = - (1 - 2 * eps_pump)` (with exact quadratic remainder `(alpha * (3 * x_star + delta)) * sq delta`)
       and two-period `2T` Floquet multiplier `J_2 = J_1 * J_1 = sq (1 - 2 * eps_pump)`,
    2. Across the **ENTIRE parametric window `0 < eps_pump < 1`**, **`0 ≤ J_2 < 1`**
       (`1 - J_2 = (4 * eps_pump) * (1 - eps_pump) > 0`), guaranteeing exponential perturbation decay,
    3. At **`eps_pump = 1 / 2`**, **`J_1 = 0` and `J_2 = 0`** (super-stable deadbeat zero-linear-error
       locking where linear perturbation sensitivity vanishes identically)! -/
theorem invented_m75_time_crystal_local_perturbation_exponential_rigidity
    {eps_pump alpha x_star : F}
    (h_alpha : (0 : F) < alpha) (h_star : sq x_star = eps_pump / alpha) :
    (∀ delta : F,
      m75_dtc_step eps_pump alpha (x_star + delta) - (-x_star) =
        m75_dtc_j1_multiplier eps_pump * delta + (alpha * (3 * x_star + delta)) * sq delta ∧
      m75_dtc_step eps_pump alpha ((-x_star) + delta) - x_star =
        m75_dtc_j1_multiplier eps_pump * delta + (alpha * (3 * (-x_star) + delta)) * sq delta) ∧
    m75_dtc_j1_multiplier eps_pump * m75_dtc_j1_multiplier eps_pump =
      m75_dtc_j2_multiplier eps_pump ∧
    ((0 : F) < eps_pump → eps_pump < 1 →
      (0 : F) ≤ m75_dtc_j2_multiplier eps_pump ∧
      m75_dtc_j2_multiplier eps_pump < 1) ∧
    (m75_dtc_j1_multiplier ((1 : F) / 2) = 0 ∧
     m75_dtc_j2_multiplier ((1 : F) / 2) = 0) := by
  have h_star_pos : alpha * sq x_star = eps_pump := by
    rw [h_star, mul_div_cancel_left _ (ne_of_gt h_alpha)]
  have h_star_neg : alpha * sq (-x_star) = eps_pump := by
    rw [m75_sq_neg]
    exact h_star_pos
  have h_branches : ∀ delta : F,
      m75_dtc_step eps_pump alpha (x_star + delta) - (-x_star) =
        m75_dtc_j1_multiplier eps_pump * delta + (alpha * (3 * x_star + delta)) * sq delta ∧
      m75_dtc_step eps_pump alpha ((-x_star) + delta) - x_star =
        m75_dtc_j1_multiplier eps_pump * delta + (alpha * (3 * (-x_star) + delta)) * sq delta := by
    intro delta
    refine ⟨m75_dtc_exact_perturbation_expansion h_star_pos, ?_⟩
    have hn := m75_dtc_exact_perturbation_expansion (delta := delta) h_star_neg
    rw [neg_neg] at hn
    exact hn
  have h_j2 : m75_dtc_j1_multiplier eps_pump * m75_dtc_j1_multiplier eps_pump =
      m75_dtc_j2_multiplier eps_pump := by
    unfold m75_dtc_j1_multiplier m75_dtc_j2_multiplier
    exact m75_sq_neg _
  have h_win : (0 : F) < eps_pump → eps_pump < 1 →
      (0 : F) ≤ m75_dtc_j2_multiplier eps_pump ∧
      m75_dtc_j2_multiplier eps_pump < 1 := by
    intro he0 he1
    unfold m75_dtc_j2_multiplier
    refine ⟨sq_nonneg _, ?_⟩
    apply lt_of_sub_pos
    rw [m75_unit_minus_sq_linear_two_factor eps_pump]
    exact OrderedField.mul_pos (OrderedField.mul_pos four_pos he0) (sub_pos_of_lt he1)
  have h_half_lin : (1 : F) - 2 * ((1 : F) / 2) = 0 := by
    rw [mul_div_cancel_left 1 two_ne_zero, sub_self]
  have h_deadbeat :
      m75_dtc_j1_multiplier ((1 : F) / 2) = 0 ∧
      m75_dtc_j2_multiplier ((1 : F) / 2) = 0 := by
    unfold m75_dtc_j1_multiplier m75_dtc_j2_multiplier
    rw [h_half_lin, neg_zero]
    refine ⟨rfl, ?_⟩
    unfold sq
    exact mul_zero 0
  exact ⟨h_branches, h_j2, h_win, h_deadbeat⟩


/-! ### Section 75.5: Global Double-Well Lyapunov Descent & Trapping Basin Invariance -/

/-- Exact polynomial factorization of the upper trapping boundary `(2 + eps_pump) - alpha * sq (step x)`:
    letting `w = (2 + eps_pump) - alpha * sq x`,
    `(2 + eps_pump) - alpha * sq (m75_dtc_step eps_pump alpha x) = w * (sq (w - (eps_pump + 4) / 2) + (4 - sq eps_pump) / 4)`. -/
theorem m75_dtc_trapping_boundary_polynomial_identity (eps_pump alpha x : F) :
    let w := ((2 : F) + eps_pump) - alpha * sq x
    ((2 : F) + eps_pump) - alpha * sq (m75_dtc_step eps_pump alpha x) =
      w * (sq (w - (eps_pump + 4) / 2) + ((4 : F) - sq eps_pump) / 4) := by
  dsimp only
  let E := (2 : F) + eps_pump
  let z := alpha * sq x
  let w := E - z
  have h22 : (2 : F) * 2 = 4 := by
    rw [m75_two_mul 2]
    rfl
  have hz : z = E - w := by
    unfold w
    rw [sub_eq_add_neg E (E - z), neg_sub, add_comm E (z - E), sub_add_cancel]
  have h_1mw : (1 : F) - w = -((1 : F) + eps_pump - z) := by
    unfold w E
    have h2 : (2 : F) + eps_pump = (1 : F) + ((1 : F) + eps_pump) := by
      show ((1 : F) + 1) + eps_pump = (1 : F) + ((1 : F) + eps_pump)
      exact add_assoc 1 1 eps_pump
    rw [h2, sub_eq_add_neg ((1 : F) + ((1 : F) + eps_pump)) z, add_assoc,
        ← sub_eq_add_neg ((1 : F) + eps_pump) z, sub_eq_add_neg 1 _,
        neg_add, ← add_assoc, add_neg_cancel, zero_add]
  have h_sq_arg : sq ((1 : F) + eps_pump - z) = (1 : F) + w * (w - 2) := by
    rw [← m75_sq_neg ((1 : F) + eps_pump - z), ← h_1mw]
    exact m75_sq_one_sub w
  have h_step_z :
      alpha * sq (m75_dtc_step eps_pump alpha x) = (E - w) * ((1 : F) + w * (w - 2)) := by
    unfold m75_dtc_step
    rw [m75_sq_neg, m75_sq_mul, ← mul_assoc alpha _ (sq x),
        mul_comm alpha _, mul_assoc _ alpha (sq x)]
    show sq ((1 : F) + eps_pump - z) * z = (E - w) * ((1 : F) + w * (w - 2))
    rw [h_sq_arg, hz, mul_comm]
  have h_lhs_fac :
      E - (E - w) * ((1 : F) + w * (w - 2)) = w * ((1 : F) - (E - w) * (w - 2)) := by
    calc E - (E - w) * ((1 : F) + w * (w - 2))
      _ = E - ((E - w) + (E - w) * (w * (w - 2))) := by rw [mul_add, mul_one]
      _ = (E - (E - w)) - (E - w) * (w * (w - 2)) := by
          rw [sub_eq_add_neg E _, neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = w - w * ((E - w) * (w - 2)) := by
          have hew : E - (E - w) = w := by
            rw [sub_eq_add_neg E (E - w), neg_sub, add_comm E (w - E), sub_add_cancel]
          rw [hew, ← mul_assoc (E - w) w (w - 2), mul_comm (E - w) w, mul_assoc w (E - w) (w - 2)]
      _ = w * ((1 : F) - (E - w) * (w - 2)) := by
          rw [mul_sub w 1 ((E - w) * (w - 2)), mul_one]
  have h_quad_sq :
      (1 : F) - (E - w) * (w - 2) =
      sq (w - (eps_pump + 4) / 2) + ((4 : F) - sq eps_pump) / 4 := by
    apply eq_of_mul_right_cancel four_ne_zero
    have h_half_mul :
        sq (w - (eps_pump + 4) / 2) * 4 = sq (2 * w - (eps_pump + 4)) := by
      have h_2 : (w - (eps_pump + 4) / 2) * 2 = 2 * w - (eps_pump + 4) := by
        rw [sub_mul, div_mul_cancel _ two_ne_zero, mul_comm w 2]
      calc sq (w - (eps_pump + 4) / 2) * 4
        _ = sq (w - (eps_pump + 4) / 2) * sq 2 := by
            unfold sq
            rw [h22]
        _ = sq ((w - (eps_pump + 4) / 2) * 2) := (m75_sq_mul _ 2).symm
        _ = sq (2 * w - (eps_pump + 4)) := by rw [h_2]
    have h_rhs4 :
        (sq (w - (eps_pump + 4) / 2) + ((4 : F) - sq eps_pump) / 4) * 4 =
        sq (2 * w - (eps_pump + 4)) + ((4 : F) - sq eps_pump) := by
      rw [add_mul, h_half_mul, div_mul_cancel _ four_ne_zero]
    rw [h_rhs4]
    let A := 2 * (w - 2)
    have h_split : 2 * w - (eps_pump + 4) = A + (-eps_pump) := by
      unfold A
      have h2w4 : 2 * (w - 2) = 2 * w - 4 := by
        rw [mul_sub, h22]
      rw [h2w4, add_comm eps_pump 4, sub_eq_add_neg (2 * w) (4 + eps_pump),
          neg_add, ← add_assoc, ← sub_eq_add_neg (2 * w) 4]
    rw [h_split, m75_sq_add_shift A (-eps_pump)]
    have h_cancel_e2 :
        (sq A + (2 * A + (-eps_pump)) * (-eps_pump)) + ((4 : F) - sq eps_pump) =
        (A * (A - 2 * eps_pump)) + 4 := by
      have h_mid : (2 * A + (-eps_pump)) * (-eps_pump) = -(A * (2 * eps_pump)) + sq eps_pump := by
        rw [add_mul, mul_neg, neg_mul_neg, mul_comm 2 A, mul_assoc A 2 eps_pump]
        rfl
      rw [h_mid, ← add_assoc (sq A) _ (sq eps_pump),
          sub_eq_add_neg (4 : F) (sq eps_pump),
          add_add_add_comm (sq A + -(A * (2 * eps_pump))) (sq eps_pump) 4 (-(sq eps_pump)),
          add_neg_cancel (sq eps_pump), add_zero]
      unfold sq
      rw [← sub_eq_add_neg (A * A) _, ← mul_sub]
    rw [h_cancel_e2]
    have h_A_sub : A - 2 * eps_pump = -(2 * (E - w)) := by
      unfold A E
      calc 2 * (w - 2) - 2 * eps_pump
        _ = 2 * ((w - 2) - eps_pump) := (mul_sub 2 (w - 2) eps_pump).symm
        _ = 2 * (-(((2 : F) + eps_pump) - w)) := by
            have hid : (w - 2) - eps_pump = -(((2 : F) + eps_pump) - w) := by
              rw [neg_sub, sub_eq_add_neg w 2, sub_eq_add_neg _ eps_pump,
                  add_assoc w (-2) (-eps_pump), ← neg_add 2 eps_pump, ← sub_eq_add_neg]
            rw [hid]
        _ = -(2 * (((2 : F) + eps_pump) - w)) := mul_neg 2 _
    rw [h_A_sub]
    apply Eq.symm
    calc (A * (-(2 * (E - w)))) + 4
      _ = -((2 * (w - 2)) * (2 * (E - w))) + 4 := by rw [mul_neg]
      _ = -(((E - w) * (w - 2)) * 4) + 1 * 4 := by
          rw [mul_mul_mul_comm 2 (w - 2) 2 (E - w), h22,
              mul_comm 4 ((w - 2) * (E - w)), mul_comm (w - 2) (E - w), one_mul]
      _ = ((1 : F) - (E - w) * (w - 2)) * 4 := by
          rw [sub_mul 1 ((E - w) * (w - 2)) 4,
              sub_eq_add_neg (1 * 4) (((E - w) * (w - 2)) * 4), add_comm]
  show E - alpha * sq (m75_dtc_step eps_pump alpha x) = _
  rw [h_step_z, h_lhs_fac, h_quad_sq]

/-- Exact dimensionless nonlinear Lyapunov step recursion for `u = alpha * sq x - eps_pump`:
    `alpha * sq (m75_dtc_step eps_pump alpha x) - eps_pump = m75_dtc_lyapunov_gain eps_pump u * u`. -/
theorem m75_dtc_lyapunov_deviation_step_identity (eps_pump alpha x : F) :
    let u := alpha * sq x - eps_pump
    alpha * sq (m75_dtc_step eps_pump alpha x) - eps_pump =
      m75_dtc_lyapunov_gain eps_pump u * u := by
  dsimp only
  have h_poly : ∀ e u : F,
      sq ((1 : F) - u) * (e + u) - e = m75_dtc_lyapunov_gain e u * u := by
    intro e u
    unfold m75_dtc_lyapunov_gain
    rw [m75_sq_one_sub u]
    calc ((1 : F) + u * (u - 2)) * (e + u) - e
      _ = ((e + u) + (u * (u - 2)) * (e + u)) - e := by
          rw [add_mul, one_mul]
      _ = u + ((u - 2) * (e + u)) * u := by
          have hc : ((e + u) + (u * (u - 2)) * (e + u)) - e =
              u + (u * (u - 2)) * (e + u) := by
            rw [add_comm e u, add_assoc u e _, add_comm e _,
                ← add_assoc u _ e, add_sub_cancel]
          rw [hc, mul_comm u (u - 2), mul_assoc (u - 2) u (e + u),
              mul_comm u (e + u), ← mul_assoc (u - 2) (e + u) u]
      _ = ((1 : F) - ((2 : F) - u) * (e + u)) * u := by
          have hneg : (u - 2) * (e + u) = -(((2 : F) - u) * (e + u)) := by
            rw [← neg_mul, neg_sub]
          rw [hneg, sub_mul 1 (((2 : F) - u) * (e + u)) u, one_mul, neg_mul, ← sub_eq_add_neg]
  let u := alpha * sq x - eps_pump
  have h_ax : alpha * sq x = eps_pump + u := by
    unfold u
    rw [add_comm eps_pump _, sub_add_cancel]
  have h_1mu : (1 : F) + eps_pump - alpha * sq x = (1 : F) - u := by
    rw [h_ax]
    calc ((1 : F) + eps_pump) - (eps_pump + u)
      _ = ((1 : F) + eps_pump) + ((-eps_pump) + (-u)) := by rw [sub_eq_add_neg, neg_add]
      _ = (1 : F) - u := by
          rw [← add_assoc, add_assoc 1 eps_pump (-eps_pump),
              add_neg_cancel, add_zero, ← sub_eq_add_neg]
  have h_lhs :
      alpha * sq (m75_dtc_step eps_pump alpha x) = sq ((1 : F) - u) * (eps_pump + u) := by
    unfold m75_dtc_step
    rw [m75_sq_neg, m75_sq_mul, h_1mu, ← mul_assoc alpha _ (sq x),
        mul_comm alpha (sq ((1 : F) - u)), mul_assoc _ alpha (sq x), h_ax]
  show alpha * sq (m75_dtc_step eps_pump alpha x) - eps_pump = m75_dtc_lyapunov_gain eps_pump u * u
  rw [h_lhs]
  exact h_poly eps_pump u

/-- Strict unit bound `-1 < M(u) < 1` (`sq (M(u)) < 1`, and `0 < M(u) < 1` on the sub-crystal branch `sq x < eps_pump / alpha`)
    across the ENTIRE open global basin `0 < sq x < (2 + eps_pump) / alpha` when `0 < eps_pump ≤ 1 / 2`. -/
theorem m75_dtc_lyapunov_gain_strict_unit_bound {eps_pump alpha x : F}
    (h_eps_pos : (0 : F) < eps_pump) (h_eps_half : eps_pump ≤ (1 : F) / 2)
    (h_alpha : (0 : F) < alpha) (h_sq_pos : (0 : F) < sq x)
    (h_basin : sq x < ((2 : F) + eps_pump) / alpha) :
    let u := alpha * sq x - eps_pump
    m75_dtc_lyapunov_gain eps_pump u < 1 ∧
    -(1 : F) < m75_dtc_lyapunov_gain eps_pump u ∧
    sq (m75_dtc_lyapunov_gain eps_pump u) < 1 ∧
    (sq x < eps_pump / alpha → (0 : F) < m75_dtc_lyapunov_gain eps_pump u) := by
  dsimp only
  let u := alpha * sq x - eps_pump
  have h22 : (2 : F) * 2 = 4 := by
    rw [m75_two_mul 2]
    rfl
  let a := (2 : F) - u
  let b := eps_pump + u
  have hb_pos : (0 : F) < b := by
    have heq : b = alpha * sq x := by
      unfold b u
      rw [add_comm eps_pump _, sub_add_cancel]
    rw [heq]
    exact OrderedField.mul_pos h_alpha h_sq_pos
  have ha_pos : (0 : F) < a := by
    have heq : a = ((2 : F) + eps_pump) - alpha * sq x := by
      unfold a u
      rw [sub_eq_add_neg (2 : F) _, neg_sub, sub_eq_add_neg eps_pump _,
          ← add_assoc 2 eps_pump _, ← sub_eq_add_neg]
    rw [heq]
    have h_lt : alpha * sq x < (2 : F) + eps_pump := by
      have hm := mul_lt_mul_of_pos_left h_basin h_alpha
      rw [mul_div_cancel_left _ (ne_of_gt h_alpha)] at hm
      exact hm
    exact sub_pos_of_lt h_lt
  have h_lt_one : m75_dtc_lyapunov_gain eps_pump u < 1 := by
    apply lt_of_sub_pos
    show (0 : F) < (1 : F) - ((1 : F) - a * b)
    have h1 : (1 : F) - ((1 : F) - a * b) = a * b := by
      rw [sub_eq_add_neg 1 _, neg_sub, add_comm 1 _, sub_add_cancel]
    rw [h1]
    exact OrderedField.mul_pos ha_pos hb_pos
  have h_ab_sum : a + b = (2 : F) + eps_pump := by
    unfold a b
    rw [sub_eq_add_neg (2 : F) u,
        add_add_add_comm 2 (-u) eps_pump u, neg_add_cancel, add_zero]
  have h_amgm : 4 * (a * b) ≤ sq (a + b) := by
    apply hyst_sub_nonneg_iff.mp
    have hid : sq (a + b) - 4 * (a * b) = sq (a - b) := by
      rw [m75_sq_add_shift a b, sub_eq_add_neg a b, m75_sq_add_shift a (-b)]
      have h_sub_term :
          (2 * a + b) * b - 4 * (a * b) = (2 * a + (-b)) * (-b) := by
        calc (2 * a + b) * b - 4 * (a * b)
          _ = ((2 * (a * b)) + sq b) - ((2 * (a * b)) + (2 * (a * b))) := by
              rw [add_mul, mul_assoc 2 a b]
              have h4 : (4 : F) * (a * b) = 2 * (a * b) + 2 * (a * b) := by
                show ((2 : F) + 2) * (a * b) = _
                exact add_mul 2 2 (a * b)
              rw [h4]
              rfl
          _ = -(2 * (a * b)) + sq b := by
              rw [sub_eq_add_neg, neg_add, add_comm (2 * (a * b)) (sq b),
                  add_add_add_comm (sq b) (2 * (a * b)) (-(2 * (a * b))) (-(2 * (a * b))),
                  add_neg_cancel, add_zero, add_comm]
          _ = (2 * a + (-b)) * (-b) := by
              rw [add_mul, mul_neg, neg_mul_neg, mul_assoc 2 a b]
              rfl
      rw [← h_sub_term, sub_eq_add_neg (sq a + (2 * a + b) * b) _,
          add_assoc (sq a) ((2 * a + b) * b) _, ← sub_eq_add_neg]
    rw [hid]
    exact sq_nonneg (a - b)
  have h_half_lt_one : (1 : F) / 2 < 1 := by
    have hm := mul_lt_mul_of_pos_right (m75_one_lt_two (F := F)) (inv_pos two_pos)
    rw [← div_eq_mul_inv, mul_inv_cancel two_ne_zero] at hm
    exact hm
  have h_eps_lt_one : eps_pump < 1 := by
    cases (le_iff_lt_or_eq eps_pump ((1 : F) / 2)).mp h_eps_half with
    | inl hlt => exact OrderedField.lt_trans hlt h_half_lt_one
    | inr heq =>
      rw [heq]
      exact h_half_lt_one
  have h_sq_sum_lt_8 : sq ((2 : F) + eps_pump) < (4 : F) * 2 := by
    have h_exp : sq ((2 : F) + eps_pump) = (4 + 4 * eps_pump) + sq eps_pump := by
      rw [m75_sq_add_shift 2 eps_pump]
      unfold sq
      rw [h22, add_mul, ← add_assoc (4 : F) (4 * eps_pump) (eps_pump * eps_pump)]
    have h_4e_le_2 : 4 * eps_pump ≤ 2 := by
      have hm := m75_mul_le_mul_of_nonneg_left h_eps_half (le_of_lt four_pos)
      have h4h : (4 : F) * ((1 : F) / 2) = 2 := by
        calc (4 : F) * ((1 : F) / 2)
          _ = ((2 : F) * 2) * ((1 : F) / 2) := congrArg (fun y => y * ((1 : F) / 2)) h22.symm
          _ = 2 := by rw [mul_assoc 2 2 ((1 : F) / 2), mul_div_cancel_left 1 two_ne_zero, mul_one]
      rw [h4h] at hm
      exact hm
    have h_sqe_lt_2 : sq eps_pump < 2 := by
      unfold sq
      have h1 : eps_pump * eps_pump < 1 * eps_pump :=
        mul_lt_mul_of_pos_right h_eps_lt_one h_eps_pos
      rw [one_mul] at h1
      exact OrderedField.lt_trans (OrderedField.lt_trans h1 h_eps_lt_one) (m75_one_lt_two (F := F))
    have h_part1 : (4 : F) + 4 * eps_pump ≤ 4 + 2 :=
      hyst_add_le_add (le_refl 4) h_4e_le_2
    have h_part2 : ((4 : F) + 4 * eps_pump) + sq eps_pump < (4 + 2) + 2 := by
      have h_a : ((4 : F) + 4 * eps_pump) + sq eps_pump ≤ (4 + 2) + sq eps_pump :=
        hyst_add_le_add h_part1 (le_refl _)
      have h_b : ((4 : F) + 2) + sq eps_pump < (4 + 2) + 2 :=
        OrderedField.add_lt_add_left h_sqe_lt_2 (4 + 2)
      cases (le_iff_lt_or_eq _ _).mp h_a with
      | inl hlt => exact OrderedField.lt_trans hlt h_b
      | inr heq =>
        rw [heq]
        exact h_b
    have h_8 : ((4 : F) + 2) + 2 = (4 : F) * 2 := by
      rw [add_assoc (4 : F) 2 2, mul_comm (4 : F) 2, m75_two_mul (4 : F)]
      rfl
    rw [h_exp, ← h_8]
    exact h_part2
  have h_4ab_lt : 4 * (a * b) < (4 : F) * 2 := by
    rw [h_ab_sum] at h_amgm
    cases (le_iff_lt_or_eq _ _).mp h_amgm with
    | inl hlt => exact OrderedField.lt_trans hlt h_sq_sum_lt_8
    | inr heq =>
      rw [heq]
      exact h_sq_sum_lt_8
  have h_ab_lt_2 : a * b < 2 := by
    have hm := mul_lt_mul_of_pos_left h_4ab_lt (inv_pos four_pos)
    rw [← mul_assoc (inv 4) 4 (a * b), ← mul_assoc (inv 4) 4 2,
        inv_mul_cancel four_ne_zero, one_mul, one_mul] at hm
    exact hm
  have h_gt_neg_one : -(1 : F) < m75_dtc_lyapunov_gain eps_pump u := by
    apply lt_of_sub_pos
    show (0 : F) < ((1 : F) - a * b) - (-(1 : F))
    have hid : ((1 : F) - a * b) - (-(1 : F)) = (2 : F) - a * b := by
      rw [sub_eq_add_neg _ (-(1 : F)), neg_neg, sub_eq_add_neg (1 : F) (a * b),
          add_assoc (1 : F) (-(a * b)) 1, add_comm (-(a * b)) 1,
          ← add_assoc (1 : F) 1 _, ← sub_eq_add_neg]
      rfl
    rw [hid]
    exact sub_pos_of_lt h_ab_lt_2
  have h_sq_lt_1 : sq (m75_dtc_lyapunov_gain eps_pump u) < 1 := by
    apply lt_of_sub_pos
    have h11 : (1 : F) = sq 1 := by
      unfold sq
      exact (mul_one 1).symm
    rw [h11, m75_diff_of_squares 1 (m75_dtc_lyapunov_gain eps_pump u)]
    have hp1 : (0 : F) < (1 : F) - m75_dtc_lyapunov_gain eps_pump u := sub_pos_of_lt h_lt_one
    have hp2 : (0 : F) < (1 : F) + m75_dtc_lyapunov_gain eps_pump u := by
      have hs := sub_pos_of_lt h_gt_neg_one
      rw [sub_eq_add_neg, neg_neg, add_comm] at hs
      exact hs
    exact OrderedField.mul_pos hp1 hp2
  refine ⟨h_lt_one, h_gt_neg_one, h_sq_lt_1, ?_⟩
  intro h_sub_cryst
  have h_nu_pos : (0 : F) < -u := by
    have hm := mul_lt_mul_of_pos_left h_sub_cryst h_alpha
    rw [mul_div_cancel_left _ (ne_of_gt h_alpha)] at hm
    have h_pos : (0 : F) < eps_pump - alpha * sq x := sub_pos_of_lt hm
    have hn : -u = eps_pump - alpha * sq x := neg_sub (alpha * sq x) eps_pump
    rw [hn]
    exact h_pos
  have h_ab_lt_2e : a * b < 2 * eps_pump := by
    apply lt_of_sub_pos
    let w := -u
    have hu_w : u = -w := (neg_neg u).symm
    have hexp : 2 * eps_pump - a * b = (((2 : F) - eps_pump) + w) * w := by
      unfold a b
      rw [hu_w, sub_eq_add_neg (2 : F) (-w), neg_neg]
      calc 2 * eps_pump - ((2 : F) + w) * (eps_pump + (-w))
        _ = 2 * eps_pump - ((2 * eps_pump + w * eps_pump) - (2 * w + w * w)) := by
            have hm1 : ((2 : F) + w) * (eps_pump - w) =
                (2 * eps_pump + w * eps_pump) - (2 * w + w * w) := by
              rw [mul_sub ((2 : F) + w) eps_pump w, add_mul, add_mul]
            rw [← sub_eq_add_neg eps_pump w, hm1]
        _ = (2 * w + w * w) - w * eps_pump := by
            calc 2 * eps_pump - ((2 * eps_pump + w * eps_pump) - (2 * w + w * w))
              _ = (2 * eps_pump + (2 * w + w * w)) - (2 * eps_pump + w * eps_pump) := by
                  let P1 := 2 * eps_pump + w * eps_pump
                  let P2 := 2 * w + w * w
                  show 2 * eps_pump - (P1 - P2) = (2 * eps_pump + P2) - P1
                  rw [sub_eq_add_neg (2 * eps_pump) (P1 - P2), neg_sub P1 P2,
                      sub_eq_add_neg P2 P1, ← add_assoc (2 * eps_pump) P2 (-P1),
                      ← sub_eq_add_neg (2 * eps_pump + P2) P1]
              _ = (2 * w + w * w) - w * eps_pump := by
                  rw [sub_eq_add_neg, neg_add,
                      add_add_add_comm (2 * eps_pump) (2 * w + w * w) (-(2 * eps_pump)) (-(w * eps_pump)),
                      add_neg_cancel, zero_add, ← sub_eq_add_neg]
        _ = (((2 : F) - eps_pump) + w) * w := by
            rw [add_mul, sub_mul, mul_comm (2 : F) w, mul_comm eps_pump w,
                sub_eq_add_neg (w * 2) (w * eps_pump),
                add_assoc (w * 2) (-(w * eps_pump)) (w * w),
                add_comm (-(w * eps_pump)) (w * w), ← add_assoc,
                ← sub_eq_add_neg, mul_comm w 2]
    rw [hexp]
    have h2e_pos : (0 : F) < (2 : F) - eps_pump :=
      sub_pos_of_lt (OrderedField.lt_trans h_eps_lt_one (m75_one_lt_two (F := F)))
    exact OrderedField.mul_pos (add_pos h2e_pos h_nu_pos) h_nu_pos
  have h_2e_le_1 : 2 * eps_pump ≤ 1 := by
    have hm := m75_mul_le_mul_of_nonneg_left h_eps_half (le_of_lt two_pos)
    rw [mul_div_cancel_left 1 two_ne_zero] at hm
    exact hm
  have h_ab_lt_1 : a * b < 1 := by
    cases (le_iff_lt_or_eq (2 * eps_pump) 1).mp h_2e_le_1 with
    | inl hlt => exact OrderedField.lt_trans h_ab_lt_2e hlt
    | inr heq =>
      rw [← heq]
      exact h_ab_lt_2e
  unfold m75_dtc_lyapunov_gain
  exact sub_pos_of_lt h_ab_lt_1

/-- **Flagship Theorem 75.5 (`invented_m75_nonlinear_global_lyapunov_double_well_2t_invariance`)**:
    **Global Double-Well Lyapunov Contraction & Trapping Basin Invariance Theorem**:
    For the nonlinear Kerr/varactor DTC (`0 < alpha`):
    1. **Exact Lyapunov Deviation Identity**: For any `x_star` with `sq x_star = eps_pump / alpha`,
       `sq (m75_dtc_step eps_pump alpha x) - sq x_star = m75_dtc_lyapunov_gain eps_pump (alpha * sq x - eps_pump) * (sq x - sq x_star)`,
    2. **Global Trapping Interval Invariance**: Whenever `sq eps_pump ≤ 4` (covering `0 < eps_pump ≤ 2`)
       and `sq x ≤ (2 + eps_pump) / alpha`, both `m75_dtc_step eps_pump alpha x` and `m75_dtc_2t_step eps_pump alpha x`
       remain strictly trapped inside `sq y ≤ (2 + eps_pump) / alpha`,
    3. **Strict Monotonic Convergence when `0 < eps_pump ≤ 1 / 2`**:
       - Across the entire open basin `0 < sq x < (2 + eps_pump) / alpha` (`sq x ≠ eps_pump / alpha`),
         the double-well Lyapunov potential strictly decreases:
         `m75_dtc_double_well_lyapunov eps_pump alpha (m75_dtc_step eps_pump alpha x) < m75_dtc_double_well_lyapunov eps_pump alpha x`,
       - On the sub-crystal side `0 < sq x < eps_pump / alpha`, `sq x` converges monotonically upward
         without overshoot: `sq x < sq (m75_dtc_step eps_pump alpha x) < eps_pump / alpha`! -/
theorem invented_m75_nonlinear_global_lyapunov_double_well_2t_invariance
    {eps_pump alpha x_star : F}
    (h_alpha : (0 : F) < alpha) (h_star : sq x_star = eps_pump / alpha) :
    (∀ x : F,
      sq (m75_dtc_step eps_pump alpha x) - sq x_star =
        m75_dtc_lyapunov_gain eps_pump (alpha * sq x - eps_pump) * (sq x - sq x_star)) ∧
    (sq eps_pump ≤ 4 → ∀ x : F,
      sq x ≤ ((2 : F) + eps_pump) / alpha →
        sq (m75_dtc_step eps_pump alpha x) ≤ ((2 : F) + eps_pump) / alpha ∧
        sq (m75_dtc_2t_step eps_pump alpha x) ≤ ((2 : F) + eps_pump) / alpha) ∧
    ((0 : F) < eps_pump → eps_pump ≤ (1 : F) / 2 →
      (∀ x : F, (0 : F) < sq x → sq x < ((2 : F) + eps_pump) / alpha →
        sq x ≠ eps_pump / alpha →
          m75_dtc_double_well_lyapunov eps_pump alpha (m75_dtc_step eps_pump alpha x) <
            m75_dtc_double_well_lyapunov eps_pump alpha x) ∧
      (∀ x : F, (0 : F) < sq x → sq x < eps_pump / alpha →
        sq x < sq (m75_dtc_step eps_pump alpha x) ∧
        sq (m75_dtc_step eps_pump alpha x) < eps_pump / alpha)) := by
  have h_alpha_ne : alpha ≠ 0 := ne_of_gt h_alpha
  have h_inv_alpha_pos : (0 : F) < inv alpha := inv_pos h_alpha
  have h_dev : ∀ x : F,
      sq (m75_dtc_step eps_pump alpha x) - sq x_star =
        m75_dtc_lyapunov_gain eps_pump (alpha * sq x - eps_pump) * (sq x - sq x_star) := by
    intro x
    apply eq_of_mul_right_cancel h_alpha_ne
    have h_lhs : (sq (m75_dtc_step eps_pump alpha x) - sq x_star) * alpha =
        alpha * sq (m75_dtc_step eps_pump alpha x) - eps_pump := by
      rw [sub_mul, mul_comm _ alpha, h_star, div_mul_cancel _ h_alpha_ne]
    have h_rhs :
        (m75_dtc_lyapunov_gain eps_pump (alpha * sq x - eps_pump) * (sq x - sq x_star)) * alpha =
        m75_dtc_lyapunov_gain eps_pump (alpha * sq x - eps_pump) * (alpha * sq x - eps_pump) := by
      rw [mul_assoc, sub_mul, mul_comm (sq x) alpha, h_star, div_mul_cancel _ h_alpha_ne]
    rw [h_lhs, h_rhs]
    exact m75_dtc_lyapunov_deviation_step_identity eps_pump alpha x
  have h_trap_one : sq eps_pump ≤ 4 → ∀ x : F,
      sq x ≤ ((2 : F) + eps_pump) / alpha →
      sq (m75_dtc_step eps_pump alpha x) ≤ ((2 : F) + eps_pump) / alpha := by
    intro h_e4 x hx
    have h_ax : alpha * sq x ≤ (2 : F) + eps_pump := by
      have hm := m75_mul_le_mul_of_nonneg_left hx (le_of_lt h_alpha)
      rw [mul_div_cancel_left _ h_alpha_ne] at hm
      exact hm
    have hw_nn : (0 : F) ≤ ((2 : F) + eps_pump) - alpha * sq x :=
      hyst_sub_nonneg_iff.mpr h_ax
    have h_rem_nn : (0 : F) ≤ ((4 : F) - sq eps_pump) / 4 := by
      rw [div_eq_mul_inv]
      exact mul_nonneg (hyst_sub_nonneg_iff.mpr h_e4) (le_of_lt (inv_pos four_pos))
    have h_next_nn :
        (0 : F) ≤ ((2 : F) + eps_pump) - alpha * sq (m75_dtc_step eps_pump alpha x) := by
      rw [m75_dtc_trapping_boundary_polynomial_identity eps_pump alpha x]
      exact mul_nonneg hw_nn (add_nonneg (sq_nonneg _) h_rem_nn)
    have h_next_le : alpha * sq (m75_dtc_step eps_pump alpha x) ≤ (2 : F) + eps_pump :=
      hyst_sub_nonneg_iff.mp h_next_nn
    have hm := m75_mul_le_mul_of_nonneg_right h_next_le (le_of_lt h_inv_alpha_pos)
    rw [mul_comm alpha _, mul_assoc, mul_inv_cancel h_alpha_ne, mul_one,
        ← div_eq_mul_inv] at hm
    exact hm
  have h_trap : sq eps_pump ≤ 4 → ∀ x : F,
      sq x ≤ ((2 : F) + eps_pump) / alpha →
        sq (m75_dtc_step eps_pump alpha x) ≤ ((2 : F) + eps_pump) / alpha ∧
        sq (m75_dtc_2t_step eps_pump alpha x) ≤ ((2 : F) + eps_pump) / alpha := by
    intro h_e4 x hx
    have h1 := h_trap_one h_e4 x hx
    exact ⟨h1, h_trap_one h_e4 _ h1⟩
  refine ⟨h_dev, h_trap, ?_⟩
  intro h_epos h_ehalf
  refine ⟨?_, ?_⟩
  · intro x hsq_pos h_basin h_ne
    have h_bounds := m75_dtc_lyapunov_gain_strict_unit_bound h_epos h_ehalf h_alpha hsq_pos h_basin
    unfold m75_dtc_double_well_lyapunov
    rw [← h_star, h_dev x, m75_sq_mul]
    have h_diff_ne : sq x - sq x_star ≠ 0 := by
      rw [h_star]
      exact fun h0 => h_ne (sub_eq_zero_iff.mp h0)
    have hm := mul_lt_mul_of_pos_right h_bounds.2.2.1 (sq_pos_of_ne_zero h_diff_ne)
    rw [one_mul] at hm
    exact hm
  · intro x hsq_pos h_lt_star
    have h_cryst := invented_m75_nonlinear_kerr_varactor_spontaneous_2t_time_crystal_orbit
      h_epos h_alpha h_star
    have h_up : sq x < sq (m75_dtc_step eps_pump alpha x) :=
      h_cryst.2.2.2.2 x hsq_pos h_lt_star
    have h_basin : sq x < ((2 : F) + eps_pump) / alpha := by
      have h_e_lt_2e : eps_pump < (2 : F) + eps_pump := by
        have h0 := OrderedField.add_lt_add_left two_pos eps_pump
        rw [add_zero, add_comm eps_pump 2] at h0
        exact h0
      have h_div_lt : eps_pump / alpha < ((2 : F) + eps_pump) / alpha := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_lt_mul_of_pos_right h_e_lt_2e h_inv_alpha_pos
      exact OrderedField.lt_trans h_lt_star h_div_lt
    have h_bounds := m75_dtc_lyapunov_gain_strict_unit_bound h_epos h_ehalf h_alpha hsq_pos h_basin
    have hM_pos : (0 : F) < m75_dtc_lyapunov_gain eps_pump (alpha * sq x - eps_pump) :=
      h_bounds.2.2.2 h_lt_star
    have h_no_over : sq (m75_dtc_step eps_pump alpha x) < eps_pump / alpha := by
      rw [← h_star]
      apply lt_of_sub_pos
      have h_neg_dev :
          sq x_star - sq (m75_dtc_step eps_pump alpha x) =
          m75_dtc_lyapunov_gain eps_pump (alpha * sq x - eps_pump) * (sq x_star - sq x) := by
        rw [← neg_sub (sq (m75_dtc_step eps_pump alpha x)) (sq x_star),
            h_dev x, ← mul_neg, neg_sub]
      rw [h_neg_dev, h_star]
      exact OrderedField.mul_pos hM_pos (sub_pos_of_lt h_lt_star)
    exact ⟨h_up, h_no_over⟩


/-! ### Section 75.6: Imperfect Flip-Pulse (`π + θ_err`) Beat-Note Suppression & Rigid `2T` Locking -/

/-- Without spin-spin interaction (`J_couple = 0`), any non-zero flip-pulse angle error `theta_err ≠ 0`
    both causes unbounded beat-note phase drift (`Δφ_1 = 2 * theta_err ≠ 0`) and collapses the uncoupled
    bipolar latch into a trivial `1T` pinned state (`step(step(s)) = step(s)`), destroying `2T` order! -/
theorem m75_uncoupled_imperfect_pulse_beat_drift_and_collapse
    [DecidableRel (fun a b : F => a < b)]
    {V_s theta_err : F} (h_err : theta_err ≠ 0) (phi_0 : F) (s : F × F) :
    m75_uncoupled_pulse_beat_phase theta_err 1 phi_0 ≠ phi_0 ∧
    m75_coupled_imperfect_pulse_step V_s 0 theta_err
      (m75_coupled_imperfect_pulse_step V_s 0 theta_err s) =
    m75_coupled_imperfect_pulse_step V_s 0 theta_err s := by
  have h_drift : m75_uncoupled_pulse_beat_phase theta_err 1 phi_0 ≠ phi_0 := by
    show phi_0 + ((0 : F) + 1) * (2 * theta_err) ≠ phi_0
    rw [zero_add, one_mul]
    intro heq
    have h2t : 2 * theta_err = 0 := by
      apply add_left_cancel (a := phi_0)
      rw [heq, add_zero]
    exact mul_ne_zero two_ne_zero h_err h2t
  refine ⟨h_drift, ?_⟩
  unfold m75_coupled_imperfect_pulse_step
  rw [zero_mul, zero_mul, zero_mul, zero_mul, neg_zero, zero_add]

/-- Multi-cycle `2T` subharmonic rigidity of the coupled `2`-spin capacitive-Ising latch under ANY
    systematic pulse error inside the open locking plateau `absF theta_err < J_couple * V_s`:
    even steps return identically to `(V_s, V_s)` and odd steps flip identically to `(-V_s, -V_s)`
    with **zero** cumulative beat-note drift across all `k : Nat`! -/
theorem m75_coupled_imperfect_pulse_multi_cycle_lock
    [DecidableRel (fun a b : F => a < b)]
    {V_s J_couple theta_err : F}
    (h_lock : absF theta_err < J_couple * V_s) (k : Nat) :
    m75_coupled_imperfect_pulse_iter V_s J_couple theta_err (2 * k) (V_s, V_s) =
      (V_s, V_s) ∧
    m75_coupled_imperfect_pulse_iter V_s J_couple theta_err (2 * k + 1) (V_s, V_s) =
      (-V_s, -V_s) := by
  have h_bounds : -(J_couple * V_s) < theta_err ∧ theta_err < J_couple * V_s := by
    unfold absF at h_lock
    cases (inferInstance : Decidable (theta_err < 0)) with
    | isTrue hlt =>
      rw [if_pos hlt] at h_lock
      have h_low : -(J_couple * V_s) < theta_err := by
        have h1 := OrderedField.add_lt_add_left h_lock (theta_err + (-(J_couple * V_s)))
        have h_l : (theta_err + (-(J_couple * V_s))) + (-theta_err) = -(J_couple * V_s) := by
          rw [add_comm theta_err _, add_assoc, add_neg_cancel, add_zero]
        have h_r : (theta_err + (-(J_couple * V_s))) + (J_couple * V_s) = theta_err := by
          rw [add_assoc, neg_add_cancel, add_zero]
        rw [h_l, h_r] at h1
        exact h1
      have h_jv_pos : (0 : F) < J_couple * V_s :=
        OrderedField.lt_trans (neg_pos_of_neg hlt) h_lock
      exact ⟨h_low, OrderedField.lt_trans hlt h_jv_pos⟩
    | isFalse hnot =>
      rw [if_neg hnot] at h_lock
      have ht_nn : (0 : F) ≤ theta_err := hyst_not_lt_iff_le.mp hnot
      have h_jv_pos : (0 : F) < J_couple * V_s := by
        cases (le_iff_lt_or_eq 0 theta_err).mp ht_nn with
        | inl hpos => exact OrderedField.lt_trans hpos h_lock
        | inr h0 =>
          rw [h0]
          exact h_lock
      have h_neg_lt_0 : -(J_couple * V_s) < 0 := by
        have h1 := OrderedField.add_lt_add_left h_jv_pos (-(J_couple * V_s))
        rw [add_zero, neg_add_cancel] at h1
        exact h1
      have h_low : -(J_couple * V_s) < theta_err := by
        cases (le_iff_lt_or_eq 0 theta_err).mp ht_nn with
        | inl hpos => exact OrderedField.lt_trans h_neg_lt_0 hpos
        | inr h0 =>
          rw [← h0]
          exact h_neg_lt_0
      exact ⟨h_low, h_lock⟩
  have h_field_neg : -(J_couple * V_s) + theta_err < 0 := by
    have h1 := OrderedField.add_lt_add_left h_bounds.2 (-(J_couple * V_s))
    rw [neg_add_cancel] at h1
    exact h1
  have h_field_pos : (0 : F) < -(J_couple * (-V_s)) + theta_err := by
    rw [mul_neg, neg_neg]
    have h1 := OrderedField.add_lt_add_left h_bounds.1 (J_couple * V_s)
    rw [add_neg_cancel] at h1
    exact h1
  have h_rail_neg : m75_bipolar_spin_rail V_s (-(J_couple * V_s) + theta_err) = -V_s := by
    unfold m75_bipolar_spin_rail
    have h_not_pos : ¬ ((0 : F) < -(J_couple * V_s) + theta_err) :=
      hyst_not_lt_iff_le.mpr (le_of_lt h_field_neg)
    rw [if_neg h_not_pos, if_pos h_field_neg]
  have h_rail_pos : m75_bipolar_spin_rail V_s (-(J_couple * (-V_s)) + theta_err) = V_s := by
    unfold m75_bipolar_spin_rail
    rw [if_pos h_field_pos]
  have h_step_pos :
      m75_coupled_imperfect_pulse_step V_s J_couple theta_err (V_s, V_s) = (-V_s, -V_s) := by
    unfold m75_coupled_imperfect_pulse_step
    dsimp only
    rw [h_rail_neg]
  have h_step_neg :
      m75_coupled_imperfect_pulse_step V_s J_couple theta_err (-V_s, -V_s) = (V_s, V_s) := by
    unfold m75_coupled_imperfect_pulse_step
    dsimp only
    rw [h_rail_pos]
  induction k with
  | zero =>
    exact ⟨rfl, h_step_pos⟩
  | succ n ih =>
    have heven : 2 * (n + 1) = (2 * n + 1) + 1 := rfl
    have hodd : 2 * (n + 1) + 1 = (2 * (n + 1)) + 1 := rfl
    have h_ev :
        m75_coupled_imperfect_pulse_iter V_s J_couple theta_err (2 * (n + 1)) (V_s, V_s) =
        (V_s, V_s) := by
      rw [heven]
      show m75_coupled_imperfect_pulse_step V_s J_couple theta_err
        (m75_coupled_imperfect_pulse_iter V_s J_couple theta_err (2 * n + 1) (V_s, V_s)) =
        (V_s, V_s)
      rw [ih.2, h_step_neg]
    refine ⟨h_ev, ?_⟩
    rw [hodd]
    show m75_coupled_imperfect_pulse_step V_s J_couple theta_err
      (m75_coupled_imperfect_pulse_iter V_s J_couple theta_err (2 * (n + 1)) (V_s, V_s)) =
      (-V_s, -V_s)
    rw [h_ev, h_step_pos]

/-- **Flagship Theorem 75.6 (`invented_m75_imperfect_pulse_flip_angle_robust_subharmonic_locking`)**:
    **Imperfect Flip-Pulse (`π + θ_err`) Subharmonic Rigidity Plateau Theorem**:
    For spin rail `V_s > 0` (including normalized `V_s = 1` where `J_couple > absF theta_err`):
    1. **Uncoupled Single-Oscillator Failure (`J_couple = 0`)**: Any pulse error `theta_err ≠ 0`
       produces beat-note phase drift (`phi_1 ≠ phi_0`) and collapses the uncoupled latch (`step^2 = step`),
    2. **Coupled `2`-Spin Subharmonic Plateau Locking (`absF theta_err < J_couple * V_s`)**:
       Capacitive spin-spin interaction rigidly locks the `2T` subharmonic crystal orbit:
       `step (V_s, V_s) = (-V_s, -V_s) ≠ (V_s, V_s)`, `step (-V_s, -V_s) = (V_s, V_s)`, and
       `iter (2 * k) (V_s, V_s) = (V_s, V_s)` across ALL cycles `k : Nat` with zero frequency drift! -/
theorem invented_m75_imperfect_pulse_flip_angle_robust_subharmonic_locking
    [DecidableRel (fun a b : F => a < b)]
    {V_s J_couple theta_err : F}
    (h_Vs : (0 : F) < V_s) :
    (theta_err ≠ 0 → ∀ phi_0 : F,
      m75_uncoupled_pulse_beat_phase theta_err 1 phi_0 ≠ phi_0 ∧
      m75_coupled_imperfect_pulse_step V_s 0 theta_err
        (m75_coupled_imperfect_pulse_step V_s 0 theta_err (V_s, V_s)) =
      m75_coupled_imperfect_pulse_step V_s 0 theta_err (V_s, V_s)) ∧
    (absF theta_err < J_couple * V_s →
      m75_coupled_imperfect_pulse_step V_s J_couple theta_err (V_s, V_s) = (-V_s, -V_s) ∧
      m75_coupled_imperfect_pulse_step V_s J_couple theta_err (V_s, V_s) ≠ (V_s, V_s) ∧
      m75_coupled_imperfect_pulse_step V_s J_couple theta_err
        (m75_coupled_imperfect_pulse_step V_s J_couple theta_err (V_s, V_s)) = (V_s, V_s) ∧
      (∀ k : Nat,
        m75_coupled_imperfect_pulse_iter V_s J_couple theta_err (2 * k) (V_s, V_s) = (V_s, V_s) ∧
        m75_coupled_imperfect_pulse_iter V_s J_couple theta_err (2 * k + 1) (V_s, V_s) = (-V_s, -V_s))) := by
  refine ⟨fun herr phi_0 =>
    m75_uncoupled_imperfect_pulse_beat_drift_and_collapse herr phi_0 (V_s, V_s), ?_⟩
  intro h_lock
  have h0 := m75_coupled_imperfect_pulse_multi_cycle_lock h_lock 0
  have h1 := m75_coupled_imperfect_pulse_multi_cycle_lock h_lock 1
  have h_step1 :
      m75_coupled_imperfect_pulse_step V_s J_couple theta_err (V_s, V_s) = (-V_s, -V_s) := h0.2
  have h_ne :
      m75_coupled_imperfect_pulse_step V_s J_couple theta_err (V_s, V_s) ≠ (V_s, V_s) := by
    rw [h_step1]
    intro heq
    exact m75_self_ne_neg_self (ne_of_gt h_Vs) (congrArg Prod.fst heq)
  have h_step2 :
      m75_coupled_imperfect_pulse_step V_s J_couple theta_err
        (m75_coupled_imperfect_pulse_step V_s J_couple theta_err (V_s, V_s)) = (V_s, V_s) := h1.1
  exact ⟨h_step1, h_ne, h_step2, m75_coupled_imperfect_pulse_multi_cycle_lock h_lock⟩


/-! ### Section 75.7: Period-Tripling (`3T`) & Arbitrary `M`-Tupling (`Z_M`) Clock Time Crystals -/

/-- Head-tail decomposition of `finSum (m + 1) g = g 0 + ∑_{j < m} g (j + 1)`. -/
theorem m75_finSum_head_tail : ∀ (m : Nat) (g : Fin (m + 1) → F),
    finSum (m + 1) g =
      g ⟨0, Nat.zero_lt_succ m⟩ +
      finSum m (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
  | 0, g => by
    show (0 : F) + g (lastFin 0) = g ⟨0, Nat.zero_lt_succ 0⟩ + 0
    rw [zero_add, add_zero]
    rfl
  | n + 1, g => by
    show finSum (n + 1) (fun i => g (castSuccFin i)) + g (lastFin (n + 1)) =
         g ⟨0, Nat.zero_lt_succ (n + 1)⟩ +
         (finSum n (fun j => g ⟨(castSuccFin j).val + 1, Nat.succ_lt_succ (castSuccFin j).isLt⟩) +
          g ⟨(lastFin n).val + 1, Nat.succ_lt_succ (lastFin n).isLt⟩)
    rw [m75_finSum_head_tail n (fun i => g (castSuccFin i)), add_assoc]
    rfl

/-- Exact single-step and `k`-step total electrostatic energy conservation across the `M`-phase
    `Z_M` clock capacitor ring (`m75_zn_ring_energy C_ring (iter k v) = m75_zn_ring_energy C_ring v`). -/
theorem m75_zn_ring_step_energy_conservation {M : Nat} (hM : 0 < M)
    (C_ring : F) (v : Fin M → F) (k : Nat) :
    m75_zn_ring_energy C_ring (m75_zn_clock_step hM v) = m75_zn_ring_energy C_ring v ∧
    m75_zn_ring_energy C_ring (m75_zn_clock_iter hM k v) = m75_zn_ring_energy C_ring v := by
  have h_one_gen : ∀ (N : Nat) (hN : 0 < N) (w : Fin N → F),
      m75_zn_ring_energy C_ring (m75_zn_clock_step hN w) = m75_zn_ring_energy C_ring w
    | 0, hN, _ => False.elim (by cases hN)
    | m + 1, hM, w => by
      unfold m75_zn_ring_energy m75_zn_clock_step
      let g : Fin (m + 1) → F := fun i => sq (w i)
      have h_sum_eq :
          finSum (m + 1) (fun i => g (m75_cyclic_next_index hM i)) = finSum (m + 1) g := by
        show finSum m (fun j => g (m75_cyclic_next_index hM (castSuccFin j))) +
               g (m75_cyclic_next_index hM (lastFin m)) = finSum (m + 1) g
        have h_head :
            finSum m (fun j => g (m75_cyclic_next_index hM (castSuccFin j))) =
            finSum m (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
          apply finSum_congr
          intro j
          have hj_lt : (castSuccFin j).val + 1 < m + 1 := Nat.succ_lt_succ j.isLt
          exact congrArg g (m75_cyclic_next_lt hM (castSuccFin j) hj_lt)
        have h_last : g (m75_cyclic_next_index hM (lastFin m)) = g ⟨0, Nat.zero_lt_succ m⟩ := by
          have h_not : ¬ ((lastFin m).val + 1 < m + 1) := not_lt_self (m + 1)
          exact congrArg g (m75_cyclic_next_not_lt hM (lastFin m) h_not)
        rw [h_head, h_last, add_comm, ← m75_finSum_head_tail m g]
      show (C_ring / 2) * finSum (m + 1) (fun i => g (m75_cyclic_next_index hM i)) =
           (C_ring / 2) * finSum (m + 1) g
      rw [h_sum_eq]
  have h_one : ∀ w : Fin M → F, m75_zn_ring_energy C_ring (m75_zn_clock_step hM w) = m75_zn_ring_energy C_ring w := h_one_gen M hM
  refine ⟨h_one v, ?_⟩
  induction k with
  | zero => rfl
  | succ n ih =>
    show m75_zn_ring_energy C_ring (m75_zn_clock_step hM (m75_zn_clock_iter hM n v)) =
         m75_zn_ring_energy C_ring v
    rw [h_one _, ih]

/-- **Flagship Theorem 75.7 (`invented_m75_period_tripling_and_n_tupling_zn_clock_time_crystal`)**:
    **`M`-Phase `Z_M` Clock Discrete Time Crystal (`M ≥ 2`, Period-Tripling `3T` & Arbitrary `M`-Tupling `M T`)**:
    For every integer `M ≥ 2` (`hM2 : 2 ≤ M`, with `hM : 0 < M`):
    1. **Strict `k T`-Translation Symmetry Breaking for ALL `1 ≤ k < M`**:
       `(fun v : Fin M → F => m75_zn_clock_iter hM k v) ≠ id` (witnessed constructively by a
       single-capacitor charge packet where node `0` is `0` at `t = 0` and `1 ≠ 0` at `t = k T`),
    2. **Exact `M T` Subharmonic Crystal Order (`step^M = id` pointwise)**:
       `∀ (v : Fin M → F) (i : Fin M), m75_zn_clock_iter hM M v i = v i`,
    3. **Exact Stroboscopic Energy Conservation Across Every `T`-Step**:
       `∀ (C_ring : F) (v : Fin M → F) (k : Nat), m75_zn_ring_energy C_ring (m75_zn_clock_iter hM k v) = m75_zn_ring_energy C_ring v`! -/
theorem invented_m75_period_tripling_and_n_tupling_zn_clock_time_crystal
    {M : Nat} (hM : 0 < M) (hM2 : 2 ≤ M) :
    (∀ k : Nat, 1 ≤ k → k < M →
      (∃ (v : Fin M → F) (i : Fin M), m75_zn_clock_iter hM k v i ≠ v i) ∧
      (fun v : Fin M → F => m75_zn_clock_iter hM k v) ≠ (fun v : Fin M → F => v)) ∧
    (∀ (v : Fin M → F) (i : Fin M), m75_zn_clock_iter hM M v i = v i) ∧
    (∀ (C_ring : F) (v : Fin M → F) (k : Nat),
      m75_zn_ring_energy C_ring (m75_zn_clock_step hM v) = m75_zn_ring_energy C_ring v ∧
      m75_zn_ring_energy C_ring (m75_zn_clock_iter hM k v) = m75_zn_ring_energy C_ring v) ∧
    (∃ k : Nat, 1 ≤ k ∧ k < M) := by
  have h_sub_broken : ∀ k : Nat, 1 ≤ k → k < M →
      (∃ (v : Fin M → F) (i : Fin M), m75_zn_clock_iter hM k v i ≠ v i) ∧
      (fun v : Fin M → F => m75_zn_clock_iter hM k v) ≠ (fun v : Fin M → F => v) := by
    intro k hk1 hkM
    let i0 : Fin M := ⟨0, hM⟩
    let v_pkt : Fin M → F := fun j => if j.val = k then 1 else 0
    have h0_ne_k : (0 : Nat) ≠ k := fun h0k => by
      rw [← h0k] at hk1
      cases hk1
    have h_v0 : v_pkt i0 = 0 := by
      unfold v_pkt
      rw [if_neg h0_ne_k]
    have h_vk : m75_zn_clock_iter hM k v_pkt i0 = 1 := by
      rw [m75_zn_iter_eq_index_shift hM k v_pkt i0]
      have h_add_lt : i0.val + k < M := by
        show 0 + k < M
        rw [Nat.zero_add]
        exact hkM
      have h_idx : (m75_cyclic_iter_index hM k i0).val = k := by
        rw [m75_cyclic_iter_add_lt hM k i0 h_add_lt]
        exact Nat.zero_add k
      unfold v_pkt
      rw [if_pos h_idx]
    have h_pt_ne : m75_zn_clock_iter hM k v_pkt i0 ≠ v_pkt i0 := by
      rw [h_vk, h_v0]
      exact ne_of_gt OrderedField.zero_lt_one
    have h_fn_ne : (fun v : Fin M → F => m75_zn_clock_iter hM k v) ≠ (fun v : Fin M → F => v) := by
      intro hfg
      exact h_pt_ne (congrFun (congrFun hfg v_pkt) i0)
    exact ⟨⟨v_pkt, i0, h_pt_ne⟩, h_fn_ne⟩
  have h_period_M : ∀ (v : Fin M → F) (i : Fin M), m75_zn_clock_iter hM M v i = v i := by
    intro v i
    rw [m75_zn_iter_eq_index_shift hM M v i, m75_cyclic_iter_to_zero_and_full_period hM i]
  exact ⟨h_sub_broken, h_period_M,
    fun C_ring v k => m75_zn_ring_step_energy_conservation hM C_ring v k,
    ⟨1, Nat.le.refl, hM2⟩⟩

/-- Explicit Period-Tripling (`3T`, `Z_3`) capacitor-ring witness instantiating Flagship 75.7 at `M = 3`:
    `step^1 ≠ id`, `step^2 ≠ id`, `step^3 = id` pointwise, and total 3-capacitor energy is invariant! -/
theorem m75_period_tripling_z3_explicit_witness (C_ring : F) :
    let h3 : 0 < 3 := Nat.zero_lt_succ 2
    (fun v : Fin 3 → F => m75_zn_clock_iter h3 1 v) ≠ (fun v : Fin 3 → F => v) ∧
    (fun v : Fin 3 → F => m75_zn_clock_iter h3 2 v) ≠ (fun v : Fin 3 → F => v) ∧
    (∀ (v : Fin 3 → F) (i : Fin 3), m75_zn_clock_iter h3 3 v i = v i) ∧
    (∀ (v : Fin 3 → F) (k : Nat),
      m75_zn_ring_energy C_ring (m75_zn_clock_iter h3 k v) = m75_zn_ring_energy C_ring v) := by
  let h3 : 0 < 3 := Nat.zero_lt_succ 2
  have h23 : 2 ≤ 3 := Nat.le.step Nat.le.refl
  have h_main := invented_m75_period_tripling_and_n_tupling_zn_clock_time_crystal (F := F) h3 h23
  have h1_lt : 1 < 3 := Nat.le.step Nat.le.refl
  have h2_lt : 2 < 3 := Nat.le.refl
  have h1_ge : 1 ≤ 1 := Nat.le.refl
  have h2_ge : 1 ≤ 2 := Nat.le.step Nat.le.refl
  exact ⟨(h_main.1 1 h1_ge h1_lt).2,
    (h_main.1 2 h2_ge h2_lt).2,
    h_main.2.1,
    fun v k => (h_main.2.2.1 C_ring v k).2⟩


/-! ### Section 75.8: Non-Equilibrium First Law, Circuit Bruno–Watanabe–Oshikawa No-Go, & Clausius Second Law -/

/-- Universal exact single-cycle First-Law energy balance for the driven resistive-varactor DTC circuit:
    `ΔU_stored + Q_Joule_cycle = W_pump_cycle` for ALL `(C_0, eps_pump, alpha, x)`! -/
theorem m75_dtc_step_first_law_energy_identity (C_0 eps_pump alpha x : F) :
    (m75_dtc_stored_energy C_0 (m75_dtc_step eps_pump alpha x) - m75_dtc_stored_energy C_0 x) +
      m75_dtc_joule_dissipation_cycle C_0 alpha x =
    m75_dtc_pump_work_cycle C_0 eps_pump alpha x := by
  let E0 := (C_0 * sq x) / 2
  let A := alpha * sq x
  have h_u1 : m75_dtc_stored_energy C_0 (m75_dtc_step eps_pump alpha x) =
      E0 * sq ((1 : F) + eps_pump - A) := by
    unfold m75_dtc_stored_energy m75_dtc_step
    rw [m75_sq_neg, m75_sq_mul, mul_comm (sq _) (sq x), ← mul_assoc C_0 (sq x) _]
    show ((C_0 * sq x) * sq ((1 : F) + eps_pump - A)) / 2 =
         ((C_0 * sq x) / 2) * sq ((1 : F) + eps_pump - A)
    rw [div_eq_mul_inv, div_eq_mul_inv,
        mul_assoc (C_0 * sq x) _ (inv 2), mul_comm _ (inv 2), ← mul_assoc]
  have h_u0 : m75_dtc_stored_energy C_0 x = E0 * 1 := (mul_one E0).symm
  have h_poly :
      (sq ((1 : F) + eps_pump - A) - 1) + A * ((2 : F) - A) =
      eps_pump * ((2 : F) + eps_pump - 2 * A) := by
    have h_rew : (1 : F) + eps_pump - A = ((1 : F) - A) + eps_pump := by
      rw [sub_eq_add_neg ((1 : F) + eps_pump) A, add_assoc 1 eps_pump (-A),
          add_comm eps_pump (-A), ← add_assoc, ← sub_eq_add_neg]
    rw [h_rew, m75_sq_add_shift ((1 : F) - A) eps_pump, m75_sq_one_sub A]
    let P := (2 * ((1 : F) - A) + eps_pump) * eps_pump
    let D := A * ((2 : F) - A)
    have h_cancel_A : (((1 : F) + A * (A - 2)) + P - 1) + D = P := by
      have h_opp : A * (A - 2) = -D := by
        unfold D
        rw [← mul_neg, neg_sub]
      rw [h_opp]
      calc (((1 : F) + (-D)) + P - 1) + D
        _ = (P + (-D)) + D := by
            have h_sub1 : ((1 : F) + (-D) + P) - 1 = (-D) + P := by
              rw [add_assoc (1 : F) (-D) P, add_comm (1 : F) ((-D) + P), add_sub_cancel]
            rw [h_sub1, add_comm (-D) P]
        _ = P := by rw [add_assoc, neg_add_cancel, add_zero]
    show (((1 : F) + A * (A - 2)) + P - 1) + D = eps_pump * ((2 : F) + eps_pump - 2 * A)
    rw [h_cancel_A]
    unfold P
    rw [mul_comm _ eps_pump, mul_sub 2 1 A, mul_one]
    have h_in : (2 - 2 * A) + eps_pump = (2 : F) + eps_pump - 2 * A := by
      rw [sub_eq_add_neg 2 (2 * A), add_assoc 2 (-(2 * A)) eps_pump,
          add_comm (-(2 * A)) eps_pump, ← add_assoc, ← sub_eq_add_neg]
    rw [h_in]
  unfold m75_dtc_joule_dissipation_cycle m75_dtc_pump_work_cycle
  show (m75_dtc_stored_energy C_0 (m75_dtc_step eps_pump alpha x) - m75_dtc_stored_energy C_0 x) +
         E0 * (A * ((2 : F) - A)) =
       E0 * (eps_pump * ((2 : F) + eps_pump - 2 * A))
  rw [h_u1, h_u0, ← mul_sub, ← mul_add, h_poly]

/-- Multi-cycle telescoping First-Law conservation over any `K`-period DTC trajectory `x_k = iter k x_0`:
    `(U(x_K) - U(x_0)) + ∑_{k < K} Q_Joule(x_k) = ∑_{k < K} W_pump(x_k)`. -/
theorem m75_dtc_multi_cycle_trajectory_energy_conservation
    (C_0 eps_pump alpha x_0 : F) (K : Nat) :
    let x_traj := fun k => m75_dtc_iter eps_pump alpha k x_0
    let U_traj := fun k => m75_dtc_stored_energy C_0 (x_traj k)
    let dJ_traj := fun k => m75_dtc_joule_dissipation_cycle C_0 alpha (x_traj k)
    let dW_traj := fun k => m75_dtc_pump_work_cycle C_0 eps_pump alpha (x_traj k)
    (U_traj K - U_traj 0) + cumTrajectorySum dJ_traj K = cumTrajectorySum dW_traj K := by
  dsimp only
  exact simulator_trajectory_conservation (F := F) K
    (fun k => m75_dtc_stored_energy C_0 (m75_dtc_iter eps_pump alpha k x_0))
    (fun k => m75_dtc_joule_dissipation_cycle C_0 alpha (m75_dtc_iter eps_pump alpha k x_0))
    (fun k => m75_dtc_pump_work_cycle C_0 eps_pump alpha (m75_dtc_iter eps_pump alpha k x_0))
    (fun k => m75_dtc_step_first_law_energy_identity C_0 eps_pump alpha
      (m75_dtc_iter eps_pump alpha k x_0))

/-- **Flagship Theorem 75.8 (`invented_m75_dtc_first_law_parametric_pump_equals_joule_dissipation`)**:
    **Non-Equilibrium Time-Crystal First-Law Energy Balance (Not Perpetual Motion!)**:
    For any resistive-varactor DTC (`C_0 > 0`, `0 < eps_pump < 2`, `0 < alpha`) at the `2T` time-crystal
    orbit `sq x_star = eps_pump / alpha`:
    1. Stored resonator energy is period-`T` invariant (`U(step x_star) = U(-x_star) = U(x_star)`),
    2. Parametric varactor pump work per period equals resistive Joule heat dissipation identically
       and is **strictly positive**: `W_pump_cycle = Q_Joule_cycle > 0`,
    3. Conversely, when external parametric pump work is turned off (`eps_pump = 0`), `W_pump_cycle = 0`
       and every non-zero state in `0 < alpha * sq x < 2` suffers strict energy & amplitude decay
       `sq (m75_dtc_step 0 alpha x) < sq x`! -/
theorem invented_m75_dtc_first_law_parametric_pump_equals_joule_dissipation
    {C_0 eps_pump alpha x_star : F}
    (h_C0 : (0 : F) < C_0) (h_eps_pos : (0 : F) < eps_pump) (h_eps_lt2 : eps_pump < 2)
    (h_alpha : (0 : F) < alpha) (h_star : sq x_star = eps_pump / alpha) :
    m75_dtc_stored_energy C_0 (m75_dtc_step eps_pump alpha x_star) =
      m75_dtc_stored_energy C_0 x_star ∧
    m75_dtc_pump_work_cycle C_0 eps_pump alpha x_star =
      m75_dtc_joule_dissipation_cycle C_0 alpha x_star ∧
    (0 : F) < m75_dtc_joule_dissipation_cycle C_0 alpha x_star ∧
    (∀ x : F, m75_dtc_pump_work_cycle C_0 0 alpha x = 0) ∧
    (∀ x : F, x ≠ 0 → alpha * sq x < 2 →
      sq (m75_dtc_step 0 alpha x) < sq x) := by
  have h_step1 : m75_dtc_step eps_pump alpha x_star = -x_star := by
    unfold m75_dtc_step
    rw [h_star, mul_div_cancel_left _ (ne_of_gt h_alpha), add_sub_cancel, one_mul]
  have h_U_inv :
      m75_dtc_stored_energy C_0 (m75_dtc_step eps_pump alpha x_star) =
      m75_dtc_stored_energy C_0 x_star := by
    rw [h_step1]
    unfold m75_dtc_stored_energy
    rw [m75_sq_neg]
  have h_Wq_eq :
      m75_dtc_pump_work_cycle C_0 eps_pump alpha x_star =
      m75_dtc_joule_dissipation_cycle C_0 alpha x_star := by
    have h_fl := m75_dtc_step_first_law_energy_identity C_0 eps_pump alpha x_star
    rw [h_U_inv, sub_self, zero_add] at h_fl
    exact h_fl.symm
  have h_Q_pos : (0 : F) < m75_dtc_joule_dissipation_cycle C_0 alpha x_star := by
    unfold m75_dtc_joule_dissipation_cycle
    have h_sq_pos : (0 : F) < sq x_star := by
      rw [h_star]
      exact div_pos h_eps_pos h_alpha
    have h_E0_pos : (0 : F) < (C_0 * sq x_star) / 2 :=
      div_pos (OrderedField.mul_pos h_C0 h_sq_pos) two_pos
    have h_ax : alpha * sq x_star = eps_pump := by
      rw [h_star, mul_div_cancel_left _ (ne_of_gt h_alpha)]
    rw [h_ax]
    exact OrderedField.mul_pos h_E0_pos
      (OrderedField.mul_pos h_eps_pos (sub_pos_of_lt h_eps_lt2))
  have h_W0 : ∀ x : F, m75_dtc_pump_work_cycle C_0 0 alpha x = 0 := by
    intro x
    unfold m75_dtc_pump_work_cycle
    rw [zero_mul, mul_zero]
  refine ⟨h_U_inv, h_Wq_eq, h_Q_pos, h_W0, ?_⟩
  intro x hx_ne h_ax_lt2
  let A := alpha * sq x
  have hA_pos : (0 : F) < A := OrderedField.mul_pos h_alpha (sq_pos_of_ne_zero hx_ne)
  apply lt_of_sub_pos
  unfold m75_dtc_step
  rw [add_zero, m75_sq_neg, m75_sq_mul]
  have h_diff : sq x - sq ((1 : F) - A) * sq x = (A * ((2 : F) - A)) * sq x := by
    rw [m75_sq_one_sub A]
    have h1 : (1 : F) - ((1 : F) + A * (A - 2)) = A * ((2 : F) - A) := by
      rw [sub_eq_add_neg 1 _, neg_add, ← add_assoc, add_neg_cancel, zero_add,
          ← mul_neg, neg_sub]
    calc sq x - ((1 : F) + A * (A - 2)) * sq x
      _ = ((1 : F) - ((1 : F) + A * (A - 2))) * sq x := by
          rw [sub_mul 1 _ (sq x), one_mul]
      _ = (A * ((2 : F) - A)) * sq x := by rw [h1]
  rw [h_diff]
  exact OrderedField.mul_pos
    (OrderedField.mul_pos hA_pos (sub_pos_of_lt h_ax_lt2))
    (sq_pos_of_ne_zero hx_ne)

/-- Generalized passive-damping (`eps_pump ≤ 0`) strict amplitude decay lemma:
    whenever `eps_pump ≤ 0`, `0 < alpha`, `x ≠ 0`, and `alpha * sq x - eps_pump < 2`,
    `sq (m75_dtc_step eps_pump alpha x) < sq x`. -/
theorem m75_equilibrium_nonpositive_pump_strict_decay
    {eps_pump alpha x : F}
    (h_eps_np : eps_pump ≤ 0) (h_alpha : (0 : F) < alpha)
    (hx_ne : x ≠ 0) (h_bound : alpha * sq x - eps_pump < 2) :
    sq (m75_dtc_step eps_pump alpha x) < sq x := by
  let D := alpha * sq x - eps_pump
  have h_neps_nn : (0 : F) ≤ -eps_pump := by
    have hn := hyst_neg_le_neg h_eps_np
    rw [neg_zero] at hn
    exact hn
  have hD_pos : (0 : F) < D := by
    unfold D
    rw [sub_eq_add_neg]
    exact add_pos_of_pos_of_nonneg
      (OrderedField.mul_pos h_alpha (sq_pos_of_ne_zero hx_ne))
      h_neps_nn
  have h_rew : (1 : F) + eps_pump - alpha * sq x = (1 : F) - D := by
    unfold D
    rw [sub_eq_add_neg (1 : F) (alpha * sq x - eps_pump), neg_sub,
        sub_eq_add_neg eps_pump _, ← add_assoc 1 eps_pump _, ← sub_eq_add_neg]
  apply lt_of_sub_pos
  unfold m75_dtc_step
  rw [m75_sq_neg, m75_sq_mul, h_rew, m75_sq_one_sub D]
  have h_fac : sq x - ((1 : F) + D * (D - 2)) * sq x = (D * ((2 : F) - D)) * sq x := by
    have h1 : (1 : F) - ((1 : F) + D * (D - 2)) = D * ((2 : F) - D) := by
      rw [sub_eq_add_neg 1 _, neg_add, ← add_assoc, add_neg_cancel, zero_add,
          ← mul_neg, neg_sub]
    calc sq x - ((1 : F) + D * (D - 2)) * sq x
      _ = ((1 : F) - ((1 : F) + D * (D - 2))) * sq x := by
          rw [sub_mul 1 _ (sq x), one_mul]
      _ = (D * ((2 : F) - D)) * sq x := by rw [h1]
  rw [h_fac]
  exact OrderedField.mul_pos
    (OrderedField.mul_pos hD_pos (sub_pos_of_lt h_bound))
    (sq_pos_of_ne_zero hx_ne)

/-- **Flagship Theorem 75.9 (`invented_m75_equilibrium_zero_pump_time_crystal_impossibility_bwo_theorem`)**:
    **Circuit Bruno–Watanabe–Oshikawa (`BWO`) Equilibrium Time-Crystal No-Go Theorem**:
    In any undriven equilibrium or passively damped nonlinear varactor circuit (`eps_pump ≤ 0`, `alpha > 0`):
    1. At zero external pump (`eps_pump = 0`), `sq (m75_dtc_step 0 alpha x) < sq x` for every non-zero
       bounded state (`x ≠ 0`, `alpha * sq x < 2`), and **every candidate `2T` orbit (`x_2 = x_0`) collapses
       to rest (`x_0 = 0`)**,
    2. For **any** non-positive pump `eps_pump ≤ 0` and any state in `alpha * sq x - eps_pump < 2`,
       every `2T`-periodic point `m75_dtc_2t_step eps_pump alpha x = x` forces **`x = 0`** —
       **no equilibrium undriven circuit can sustain a non-trivial `2T` oscillation**! -/
theorem invented_m75_equilibrium_zero_pump_time_crystal_impossibility_bwo_theorem
    {alpha : F} (h_alpha : (0 : F) < alpha) :
    (∀ x : F, x ≠ 0 → alpha * sq x < 2 →
      sq (m75_dtc_step 0 alpha x) < sq x) ∧
    (∀ x : F, alpha * sq x < 2 →
      m75_dtc_2t_step 0 alpha x = x → x = 0) ∧
    (∀ eps_pump x : F, eps_pump ≤ 0 → alpha * sq x - eps_pump < 2 →
      m75_dtc_2t_step eps_pump alpha x = x → x = 0) := by
  have h_zero_decay : ∀ x : F, x ≠ 0 → alpha * sq x < 2 →
      sq (m75_dtc_step 0 alpha x) < sq x := by
    intro x hx hbound
    apply m75_equilibrium_nonpositive_pump_strict_decay (le_refl 0) h_alpha hx
    rw [sub_zero]
    exact hbound
  have h_gen_nogo : ∀ eps_pump x : F, eps_pump ≤ 0 → alpha * sq x - eps_pump < 2 →
      m75_dtc_2t_step eps_pump alpha x = x → x = 0 := by
    intro eps_pump x h_ep h_bd hx2
    cases OrderedField.lt_trichotomy x 0 with
    | inr hrest =>
      cases hrest with
      | inl hx0 => exact hx0
      | inr hgt =>
        have hx_ne : x ≠ 0 := ne_of_gt hgt
        have h_lt1 : sq (m75_dtc_step eps_pump alpha x) < sq x :=
          m75_equilibrium_nonpositive_pump_strict_decay h_ep h_alpha hx_ne h_bd
        let x_1 := m75_dtc_step eps_pump alpha x
        cases OrderedField.lt_trichotomy x_1 0 with
        | inr hr1 =>
          cases hr1 with
          | inl hx1_0 =>
            have hx2_0 : m75_dtc_2t_step eps_pump alpha x = 0 := by
              unfold m75_dtc_2t_step
              show m75_dtc_step eps_pump alpha x_1 = 0
              rw [hx1_0]
              unfold m75_dtc_step
              rw [mul_zero, neg_zero]
            rw [hx2] at hx2_0
            exact hx2_0
          | inr hx1_gt =>
            have hx1_ne : x_1 ≠ 0 := ne_of_gt hx1_gt
            have h_bd1 : alpha * sq x_1 - eps_pump < 2 := by
              have hm := mul_lt_mul_of_pos_left h_lt1 h_alpha
              have hs := OrderedField.add_lt_add_left hm (-eps_pump)
              rw [add_comm (-eps_pump) _, add_comm (-eps_pump) _,
                  ← sub_eq_add_neg, ← sub_eq_add_neg] at hs
              exact OrderedField.lt_trans hs h_bd
            have h_lt2 : sq (m75_dtc_step eps_pump alpha x_1) < sq x_1 :=
              m75_equilibrium_nonpositive_pump_strict_decay h_ep h_alpha hx1_ne h_bd1
            unfold m75_dtc_2t_step at hx2
            change m75_dtc_step eps_pump alpha x_1 = x at hx2
            rw [hx2] at h_lt2
            exact False.elim (OrderedField.lt_irrefl (sq x) (OrderedField.lt_trans h_lt2 h_lt1))
        | inl hx1_lt =>
          have hx1_ne : x_1 ≠ 0 := m75_ne_of_lt hx1_lt
          have h_bd1 : alpha * sq x_1 - eps_pump < 2 := by
            have hm := mul_lt_mul_of_pos_left h_lt1 h_alpha
            have hs := OrderedField.add_lt_add_left hm (-eps_pump)
            rw [add_comm (-eps_pump) _, add_comm (-eps_pump) _,
                ← sub_eq_add_neg, ← sub_eq_add_neg] at hs
            exact OrderedField.lt_trans hs h_bd
          have h_lt2 : sq (m75_dtc_step eps_pump alpha x_1) < sq x_1 :=
            m75_equilibrium_nonpositive_pump_strict_decay h_ep h_alpha hx1_ne h_bd1
          unfold m75_dtc_2t_step at hx2
          change m75_dtc_step eps_pump alpha x_1 = x at hx2
          rw [hx2] at h_lt2
          exact False.elim (OrderedField.lt_irrefl (sq x) (OrderedField.lt_trans h_lt2 h_lt1))
    | inl hlt =>
      have hx_ne : x ≠ 0 := m75_ne_of_lt hlt
      have h_lt1 : sq (m75_dtc_step eps_pump alpha x) < sq x :=
        m75_equilibrium_nonpositive_pump_strict_decay h_ep h_alpha hx_ne h_bd
      let x_1 := m75_dtc_step eps_pump alpha x
      cases OrderedField.lt_trichotomy x_1 0 with
      | inr hr1 =>
        cases hr1 with
        | inl hx1_0 =>
          have hx2_0 : m75_dtc_2t_step eps_pump alpha x = 0 := by
            unfold m75_dtc_2t_step
            show m75_dtc_step eps_pump alpha x_1 = 0
            rw [hx1_0]
            unfold m75_dtc_step
            rw [mul_zero, neg_zero]
          rw [hx2] at hx2_0
          exact hx2_0
        | inr hx1_gt =>
          have hx1_ne : x_1 ≠ 0 := ne_of_gt hx1_gt
          have h_bd1 : alpha * sq x_1 - eps_pump < 2 := by
            have hm := mul_lt_mul_of_pos_left h_lt1 h_alpha
            have hs := OrderedField.add_lt_add_left hm (-eps_pump)
            rw [add_comm (-eps_pump) _, add_comm (-eps_pump) _,
                ← sub_eq_add_neg, ← sub_eq_add_neg] at hs
            exact OrderedField.lt_trans hs h_bd
          have h_lt2 : sq (m75_dtc_step eps_pump alpha x_1) < sq x_1 :=
            m75_equilibrium_nonpositive_pump_strict_decay h_ep h_alpha hx1_ne h_bd1
          unfold m75_dtc_2t_step at hx2
          change m75_dtc_step eps_pump alpha x_1 = x at hx2
          rw [hx2] at h_lt2
          exact False.elim (OrderedField.lt_irrefl (sq x) (OrderedField.lt_trans h_lt2 h_lt1))
      | inl hx1_lt =>
        have hx1_ne : x_1 ≠ 0 := m75_ne_of_lt hx1_lt
        have h_bd1 : alpha * sq x_1 - eps_pump < 2 := by
          have hm := mul_lt_mul_of_pos_left h_lt1 h_alpha
          have hs := OrderedField.add_lt_add_left hm (-eps_pump)
          rw [add_comm (-eps_pump) _, add_comm (-eps_pump) _,
              ← sub_eq_add_neg, ← sub_eq_add_neg] at hs
          exact OrderedField.lt_trans hs h_bd
        have h_lt2 : sq (m75_dtc_step eps_pump alpha x_1) < sq x_1 :=
          m75_equilibrium_nonpositive_pump_strict_decay h_ep h_alpha hx1_ne h_bd1
        unfold m75_dtc_2t_step at hx2
        change m75_dtc_step eps_pump alpha x_1 = x at hx2
        rw [hx2] at h_lt2
        exact False.elim (OrderedField.lt_irrefl (sq x) (OrderedField.lt_trans h_lt2 h_lt1))
  refine ⟨h_zero_decay, ?_, h_gen_nogo⟩
  intro x hbd hx2
  apply h_gen_nogo 0 x (le_refl 0)
  · rw [sub_zero]
    exact hbd
  · exact hx2

/-- Non-isothermal transient electro-thermal Clausius entropy positivity (`dSUniverseStep > 0`)
    when DTC Joule heat `Q_diss > 0` warms or maintains device temperature `T_amb ≤ T_ln`. -/
theorem m75_dtc_transient_clausius_entropy_positivity
    {C_th T0 T1 T_ln dt G_th T_amb Q_diss : F}
    (h_Tamb : (0 : F) < T_amb) (h_warm : T_amb ≤ T_ln)
    (h_dt : (0 : F) ≤ dt) (h_Gth : (0 : F) ≤ G_th) (h_Q : (0 : F) < Q_diss)
    (h_evol : C_th * (T1 - T0) = Q_diss - dt * (G_th * (T_ln - T_amb))) :
    (0 : F) < dSUniverseStep C_th T0 T1 T_ln dt G_th T_amb := by
  have h_Tln_pos : (0 : F) < T_ln := by
    cases (le_iff_lt_or_eq T_amb T_ln).mp h_warm with
    | inl hlt => exact OrderedField.lt_trans h_Tamb hlt
    | inr heq =>
      rw [← heq]
      exact h_Tamb
  let Q_sink := dt * (G_th * (T_ln - T_amb))
  have h_Qsink_nn : (0 : F) ≤ Q_sink :=
    mul_nonneg h_dt (mul_nonneg h_Gth (hyst_sub_nonneg_iff.mpr h_warm))
  have h_inv_le : inv T_ln ≤ inv T_amb := by
    have h_diff_nn : (0 : F) ≤ T_ln - T_amb := hyst_sub_nonneg_iff.mpr h_warm
    have h_prod_pos : (0 : F) < inv T_ln * inv T_amb :=
      OrderedField.mul_pos (inv_pos h_Tln_pos) (inv_pos h_Tamb)
    apply hyst_sub_nonneg_iff.mp
    have hid : inv T_amb - inv T_ln = (T_ln - T_amb) * (inv T_ln * inv T_amb) := by
      calc inv T_amb - inv T_ln
        _ = (T_ln * inv T_ln) * inv T_amb - (T_amb * inv T_amb) * inv T_ln := by
            rw [mul_inv_cancel (ne_of_gt h_Tln_pos), mul_inv_cancel (ne_of_gt h_Tamb),
                one_mul, one_mul]
        _ = T_ln * (inv T_ln * inv T_amb) - T_amb * (inv T_ln * inv T_amb) := by
            rw [mul_assoc, mul_assoc, mul_comm (inv T_amb) (inv T_ln)]
        _ = (T_ln - T_amb) * (inv T_ln * inv T_amb) := (sub_mul _ _ _).symm
    rw [hid]
    exact mul_nonneg h_diff_nn (le_of_lt h_prod_pos)
  unfold dSUniverseStep dSDeviceStep
  rw [h_evol, div_eq_mul_inv, div_eq_mul_inv, sub_mul]
  have h_decomp :
      (Q_diss * inv T_ln - Q_sink * inv T_ln) + Q_sink * inv T_amb =
      Q_diss * inv T_ln + Q_sink * (inv T_amb - inv T_ln) := by
    rw [sub_eq_add_neg, add_assoc, add_comm (-(Q_sink * inv T_ln)) _,
        ← sub_eq_add_neg (Q_sink * inv T_amb) _, ← mul_sub]
  rw [h_decomp]
  exact add_pos_of_pos_of_nonneg
    (OrderedField.mul_pos h_Q (inv_pos h_Tln_pos))
    (mul_nonneg h_Qsink_nn (hyst_sub_nonneg_iff.mpr h_inv_le))

/-- **Flagship Theorem 75.10 (`invented_m75_dtc_clausius_second_law_positive_entropy_production`)**:
    **Clausius Second-Law Strict Universe Entropy Production in the Driven `2T` Time Crystal**:
    In the isothermal `2T` time-crystal steady state (`sq x_star = eps_pump / alpha`, `C_0 > 0`,
    `0 < eps_pump < 2`, `0 < alpha`, `0 < T_amb`):
    1. Device internal entropy increment over each period vanishes (`dSDeviceStep C_th T_amb T_amb T_amb = 0`),
    2. Single-period universe entropy production `ΔS_univ = Q_Joule_cycle / T_amb` equals
       `W_pump_cycle / T_amb` and is **strictly positive** (`0 < ΔS_univ`),
    3. Full `2T` crystal-period (`x_star → -x_star → x_star`) universe entropy production equals
       `2 * (Q_Joule_cycle / T_amb) > 0`! -/
theorem invented_m75_dtc_clausius_second_law_positive_entropy_production
    {C_0 C_th eps_pump alpha x_star T_amb : F}
    (h_C0 : (0 : F) < C_0) (h_eps_pos : (0 : F) < eps_pump) (h_eps_lt2 : eps_pump < 2)
    (h_alpha : (0 : F) < alpha) (h_Tamb : (0 : F) < T_amb)
    (h_star : sq x_star = eps_pump / alpha) :
    let Q_Joule_cycle := m75_dtc_joule_dissipation_cycle C_0 alpha x_star
    let W_pump_cycle := m75_dtc_pump_work_cycle C_0 eps_pump alpha x_star
    let dS_univ := m75_dtc_cycle_entropy_production Q_Joule_cycle T_amb
    dSDeviceStep C_th T_amb T_amb T_amb = 0 ∧
    dS_univ = Q_Joule_cycle / T_amb ∧
    dS_univ = W_pump_cycle / T_amb ∧
    (0 : F) < dS_univ ∧
    (0 : F) < 2 * dS_univ := by
  have h_fl := invented_m75_dtc_first_law_parametric_pump_equals_joule_dissipation
    h_C0 h_eps_pos h_eps_lt2 h_alpha h_star
  dsimp only
  have h_dev0 : dSDeviceStep C_th T_amb T_amb T_amb = 0 := by
    unfold dSDeviceStep
    rw [sub_self, mul_zero, div_eq_mul_inv, zero_mul]
  have h_dS_pos : (0 : F) <
      m75_dtc_cycle_entropy_production (m75_dtc_joule_dissipation_cycle C_0 alpha x_star) T_amb :=
    div_pos h_fl.2.2.1 h_Tamb
  refine ⟨h_dev0, rfl, ?_, h_dS_pos, OrderedField.mul_pos two_pos h_dS_pos⟩
  unfold m75_dtc_cycle_entropy_production
  rw [h_fl.2.1]


/-! ### Section 75.9: Spatial Ferromagnetic Synchronization of Coupled `2T` Time-Crystal Arrays -/

/-- Exact cubic difference factorization for two diffusively coupled Kerr/varactor DTC cells:
    `y_1 - y_2 = - ((1 - 2 * g_sync) * ((1 + eps_pump - alpha * (sq x_1 + x_1 * x_2 + sq x_2)) * (x_1 - x_2)))`. -/
theorem m75_coupled_dtc_cubic_difference_factorization
    (eps_pump alpha g_sync x_1 x_2 : F) :
    m75_coupled_dtc_cell1 eps_pump alpha g_sync x_1 x_2 -
      m75_coupled_dtc_cell2 eps_pump alpha g_sync x_1 x_2 =
    -(((1 : F) - 2 * g_sync) *
      (((1 : F) + eps_pump - alpha * (sq x_1 + x_1 * x_2 + sq x_2)) * (x_1 - x_2))) := by
  let f1 := m75_dtc_step eps_pump alpha x_1
  let f2 := m75_dtc_step eps_pump alpha x_2
  have h_diff_coup :
      m75_coupled_dtc_cell1 eps_pump alpha g_sync x_1 x_2 -
        m75_coupled_dtc_cell2 eps_pump alpha g_sync x_1 x_2 =
      ((1 : F) - 2 * g_sync) * (f1 - f2) := by
    unfold m75_coupled_dtc_cell1 m75_coupled_dtc_cell2
    show (f1 - g_sync * (f1 - f2)) - (f2 + g_sync * (f1 - f2)) =
         ((1 : F) - 2 * g_sync) * (f1 - f2)
    calc (f1 - g_sync * (f1 - f2)) - (f2 + g_sync * (f1 - f2))
      _ = (f1 - f2) - (g_sync * (f1 - f2) + g_sync * (f1 - f2)) := by
          rw [sub_eq_add_neg (f1 - g_sync * (f1 - f2)) _,
              sub_eq_add_neg f1 _, neg_add,
              add_add_add_comm f1 (-(g_sync * (f1 - f2))) (-f2) (-(g_sync * (f1 - f2))),
              ← neg_add (g_sync * (f1 - f2)) _, ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = 1 * (f1 - f2) - (2 * g_sync) * (f1 - f2) := by
          rw [one_mul, ← add_mul g_sync g_sync (f1 - f2), ← m75_two_mul g_sync]
      _ = ((1 : F) - 2 * g_sync) * (f1 - f2) := (sub_mul 1 (2 * g_sync) (f1 - f2)).symm
  have h_cubes :
      x_1 * sq x_1 - x_2 * sq x_2 = (sq x_1 + x_1 * x_2 + sq x_2) * (x_1 - x_2) := by
    apply Eq.symm
    unfold sq
    calc (x_1 * x_1 + x_1 * x_2 + x_2 * x_2) * (x_1 - x_2)
      _ = ((x_1 * x_1) * x_1 + ((x_1 * x_2) * x_1 + (x_2 * x_2) * x_1)) -
            (((x_1 * x_1) * x_2 + (x_1 * x_2) * x_2) + (x_2 * x_2) * x_2) := by
          rw [mul_sub, add_mul, add_mul, add_mul, add_mul,
              add_assoc ((x_1 * x_1) * x_1) ((x_1 * x_2) * x_1) ((x_2 * x_2) * x_1)]
      _ = ((x_1 * x_1) * x_1 - (x_2 * x_2) * x_2) -
            (((x_1 * x_1) * x_2 + (x_2 * x_2) * x_1) - ((x_1 * x_1) * x_2 + (x_2 * x_2) * x_1)) := by
          have hm1 : (x_1 * x_2) * x_1 = (x_1 * x_1) * x_2 := by
            rw [mul_assoc x_1 x_2 x_1, mul_comm x_2 x_1, ← mul_assoc]
          have hm2 : (x_1 * x_2) * x_2 = (x_2 * x_2) * x_1 := by
            rw [mul_assoc x_1 x_2 x_2, mul_comm x_1 (x_2 * x_2)]
          rw [hm1, hm2]
          let M := (x_1 * x_1) * x_2 + (x_2 * x_2) * x_1
          show ((x_1 * x_1) * x_1 + M) - (M + (x_2 * x_2) * x_2) =
               ((x_1 * x_1) * x_1 - (x_2 * x_2) * x_2) - (M - M)
          rw [sub_eq_add_neg ((x_1 * x_1) * x_1 + M) _, neg_add,
              add_comm (-M) (-((x_2 * x_2) * x_2)),
              add_add_add_comm ((x_1 * x_1) * x_1) M (-((x_2 * x_2) * x_2)) (-M),
              ← sub_eq_add_neg ((x_1 * x_1) * x_1) _, ← sub_eq_add_neg M M, sub_self, add_zero, sub_zero]
      _ = x_1 * (x_1 * x_1) - x_2 * (x_2 * x_2) := by
          rw [sub_self, sub_zero, mul_comm (x_1 * x_1) x_1, mul_comm (x_2 * x_2) x_2]
  have h_f_diff :
      f1 - f2 = -(((1 : F) + eps_pump - alpha * (sq x_1 + x_1 * x_2 + sq x_2)) * (x_1 - x_2)) := by
    unfold f1 f2 m75_dtc_step
    let g1 := ((1 : F) + eps_pump - alpha * sq x_1) * x_1
    let g2 := ((1 : F) + eps_pump - alpha * sq x_2) * x_2
    have h_neg_diff : (-g1) - (-g2) = -(g1 - g2) := by
      rw [sub_eq_add_neg (-g1) (-g2), neg_neg, neg_sub, sub_eq_add_neg, add_comm]
    show (-g1) - (-g2) = _
    rw [h_neg_diff]
    apply congrArg Neg.neg
    unfold g1 g2
    have hexp1 : ((1 : F) + eps_pump - alpha * sq x_1) * x_1 =
        ((1 : F) + eps_pump) * x_1 - alpha * (x_1 * sq x_1) := by
      rw [sub_mul, mul_assoc alpha (sq x_1) x_1, mul_comm (sq x_1) x_1]
    have hexp2 : ((1 : F) + eps_pump - alpha * sq x_2) * x_2 =
        ((1 : F) + eps_pump) * x_2 - alpha * (x_2 * sq x_2) := by
      rw [sub_mul, mul_assoc alpha (sq x_2) x_2, mul_comm (sq x_2) x_2]
    rw [hexp1, hexp2,
        m75_sub_sub_sub_comm (((1 : F) + eps_pump) * x_1) (alpha * (x_1 * sq x_1))
          (((1 : F) + eps_pump) * x_2) (alpha * (x_2 * sq x_2)),
        ← mul_sub ((1 : F) + eps_pump) x_1 x_2,
        ← mul_sub alpha (x_1 * sq x_1) (x_2 * sq x_2),
        h_cubes, ← mul_assoc alpha _ (x_1 - x_2), ← sub_mul]
  rw [h_diff_coup, h_f_diff, mul_neg]

/-- **Flagship Theorem 75.11 (`invented_m75_coupled_dtc_array_spatial_ferromagnetic_synchronization`)**:
    **Spatial Ferromagnetic Synchronization of Coupled `2T` Time-Crystal Arrays**:
    Coupling two nonlinear varactor `2T` DTC cells with synchronizing admittance `0 < g_sync < 1`
    (`0 < eps_pump < 1`, `0 < alpha`, `sq x_star = eps_pump / alpha`):
    1. **Collective `2T` Crystal Oscillation Is Preserved Identically**:
       On the synchronized manifold `x_1 = x_2`, `(x_star, x_star) ↦ (-x_star, -x_star) ≠ (x_star, x_star)`
       and `(-x_star, -x_star) ↦ (x_star, x_star)` (with deadbeat 1-step spatial synchronization at `g_sync = 1 / 2`),
    2. **Anti-Phase Domain-Wall Defect Contraction**:
       At the anti-phase crystal defect `(x_1, x_2) = (x_star, -x_star)`, spatial mismatch strictly
       contracts: `sq (y_1 - y_2) = sq (1 - 2 * g_sync) * sq (x_star - (-x_star)) < sq (x_star - (-x_star))`,
    3. **Transverse Perturbation Contraction Around `(x_star, x_star)`**:
       For every transverse mismatch `(x_1, x_2) = (x_star + eta, x_star - eta)` (`eta ≠ 0`,
       `alpha * sq eta ≤ 2 * (1 - eps_pump)`), **`sq (y_1 - y_2) < sq (x_1 - x_2)`**! -/
theorem invented_m75_coupled_dtc_array_spatial_ferromagnetic_synchronization
    {eps_pump alpha g_sync x_star : F}
    (h_eps_pos : (0 : F) < eps_pump) (h_eps_lt1 : eps_pump < 1)
    (h_alpha : (0 : F) < alpha)
    (h_g_pos : (0 : F) < g_sync) (h_g_lt1 : g_sync < 1)
    (h_star : sq x_star = eps_pump / alpha) :
    (m75_coupled_dtc_cell1 eps_pump alpha g_sync x_star x_star = -x_star ∧
     m75_coupled_dtc_cell2 eps_pump alpha g_sync x_star x_star = -x_star ∧
     -x_star ≠ x_star ∧
     m75_coupled_dtc_cell1 eps_pump alpha g_sync (-x_star) (-x_star) = x_star ∧
     m75_coupled_dtc_cell2 eps_pump alpha g_sync (-x_star) (-x_star) = x_star) ∧
    (∀ x_1 x_2 : F,
      m75_coupled_dtc_cell1 eps_pump alpha ((1 : F) / 2) x_1 x_2 =
      m75_coupled_dtc_cell2 eps_pump alpha ((1 : F) / 2) x_1 x_2) ∧
    (let y_1 := m75_coupled_dtc_cell1 eps_pump alpha g_sync x_star (-x_star)
     let y_2 := m75_coupled_dtc_cell2 eps_pump alpha g_sync x_star (-x_star)
     sq (y_1 - y_2) = sq ((1 : F) - 2 * g_sync) * sq (x_star - (-x_star)) ∧
     sq (y_1 - y_2) < sq (x_star - (-x_star))) ∧
    (∀ eta : F, eta ≠ 0 → alpha * sq eta ≤ 2 * ((1 : F) - eps_pump) →
      let x_1 := x_star + eta
      let x_2 := x_star - eta
      let y_1 := m75_coupled_dtc_cell1 eps_pump alpha g_sync x_1 x_2
      let y_2 := m75_coupled_dtc_cell2 eps_pump alpha g_sync x_1 x_2
      sq (y_1 - y_2) < sq (x_1 - x_2)) ∧
    (0 : F) < 1 - eps_pump := by
  have h_orb := invented_m75_nonlinear_kerr_varactor_spontaneous_2t_time_crystal_orbit
    h_eps_pos h_alpha h_star
  have h_step_pos : m75_dtc_step eps_pump alpha x_star = -x_star := h_orb.2.1
  have h_step_neg : m75_dtc_step eps_pump alpha (-x_star) = x_star := by
    rw [m75_dtc_step_odd_z2_symmetry, h_step_pos, neg_neg]
  have h_sync_diag : ∀ g x : F,
      m75_coupled_dtc_cell1 eps_pump alpha g x x = m75_dtc_step eps_pump alpha x ∧
      m75_coupled_dtc_cell2 eps_pump alpha g x x = m75_dtc_step eps_pump alpha x := by
    intro g x
    unfold m75_coupled_dtc_cell1 m75_coupled_dtc_cell2
    rw [sub_self, mul_zero, sub_zero, add_zero]
    exact ⟨rfl, rfl⟩
  have h_part1 :
      m75_coupled_dtc_cell1 eps_pump alpha g_sync x_star x_star = -x_star ∧
      m75_coupled_dtc_cell2 eps_pump alpha g_sync x_star x_star = -x_star ∧
      -x_star ≠ x_star ∧
      m75_coupled_dtc_cell1 eps_pump alpha g_sync (-x_star) (-x_star) = x_star ∧
      m75_coupled_dtc_cell2 eps_pump alpha g_sync (-x_star) (-x_star) = x_star := by
    rw [(h_sync_diag g_sync x_star).1, (h_sync_diag g_sync x_star).2,
        (h_sync_diag g_sync (-x_star)).1, (h_sync_diag g_sync (-x_star)).2,
        h_step_pos, h_step_neg]
    exact ⟨rfl, rfl, m75_self_ne_neg_self h_orb.1, rfl, rfl⟩
  have h_deadbeat_sync : ∀ x_1 x_2 : F,
      m75_coupled_dtc_cell1 eps_pump alpha ((1 : F) / 2) x_1 x_2 =
      m75_coupled_dtc_cell2 eps_pump alpha ((1 : F) / 2) x_1 x_2 := by
    intro x_1 x_2
    apply sub_eq_zero_iff.mp
    rw [m75_coupled_dtc_cubic_difference_factorization,
        mul_div_cancel_left 1 two_ne_zero, sub_self, zero_mul, neg_zero]
  have h_sq_g_lt1 : sq ((1 : F) - 2 * g_sync) < 1 := by
    apply lt_of_sub_pos
    rw [m75_unit_minus_sq_linear_two_factor g_sync]
    exact OrderedField.mul_pos (OrderedField.mul_pos four_pos h_g_pos) (sub_pos_of_lt h_g_lt1)
  have h_star_mul : alpha * sq x_star = eps_pump := by
    rw [h_star, mul_div_cancel_left _ (ne_of_gt h_alpha)]
  have h_antiphase :
      let y_1 := m75_coupled_dtc_cell1 eps_pump alpha g_sync x_star (-x_star)
      let y_2 := m75_coupled_dtc_cell2 eps_pump alpha g_sync x_star (-x_star)
      sq (y_1 - y_2) = sq ((1 : F) - 2 * g_sync) * sq (x_star - (-x_star)) ∧
      sq (y_1 - y_2) < sq (x_star - (-x_star)) := by
    dsimp only
    have h_sum_sq : sq x_star + x_star * (-x_star) + sq (-x_star) = sq x_star := by
      rw [m75_sq_neg, mul_neg]
      unfold sq
      rw [add_neg_cancel, zero_add]
    have h_diff_eq :
        m75_coupled_dtc_cell1 eps_pump alpha g_sync x_star (-x_star) -
          m75_coupled_dtc_cell2 eps_pump alpha g_sync x_star (-x_star) =
        -(((1 : F) - 2 * g_sync) * (x_star - (-x_star))) := by
      rw [m75_coupled_dtc_cubic_difference_factorization, h_sum_sq,
          h_star_mul, add_sub_cancel, one_mul]
    have h_sq_eq :
        sq (m75_coupled_dtc_cell1 eps_pump alpha g_sync x_star (-x_star) -
              m75_coupled_dtc_cell2 eps_pump alpha g_sync x_star (-x_star)) =
        sq ((1 : F) - 2 * g_sync) * sq (x_star - (-x_star)) := by
      rw [h_diff_eq, m75_sq_neg, m75_sq_mul]
    have h_dx_ne : x_star - (-x_star) ≠ 0 := by
      intro h0
      exact m75_self_ne_neg_self h_orb.1 (sub_eq_zero_iff.mp h0).symm
    have h_lt :
        sq ((1 : F) - 2 * g_sync) * sq (x_star - (-x_star)) < sq (x_star - (-x_star)) := by
      have hm := mul_lt_mul_of_pos_right h_sq_g_lt1 (sq_pos_of_ne_zero h_dx_ne)
      rw [one_mul] at hm
      exact hm
    rw [← h_sq_eq] at h_lt
    exact ⟨h_sq_eq, h_lt⟩
  refine ⟨h_part1, h_deadbeat_sync, h_antiphase, ?_, sub_pos_of_lt h_eps_lt1⟩
  intro eta heta_ne h_eta_bd
  dsimp only
  let x_1 := x_star + eta
  let x_2 := x_star - eta
  have h_quad3 : sq x_1 + x_1 * x_2 + sq x_2 = 3 * sq x_star + sq eta := by
    unfold x_1 x_2
    have h_p : (x_star + eta) * (x_star - eta) = sq x_star - sq eta := by
      rw [mul_comm (x_star + eta) (x_star - eta), ← m75_diff_of_squares x_star eta]
    have h_sum_pm : sq (x_star + eta) + sq (x_star - eta) = 2 * sq x_star + 2 * sq eta := by
      rw [m75_sq_add_shift x_star eta, sub_eq_add_neg x_star eta,
          m75_sq_add_shift x_star (-eta)]
      have h_e1 : (2 * x_star + eta) * eta = (2 * x_star) * eta + sq eta := add_mul _ _ _
      have h_e2 : (2 * x_star + (-eta)) * (-eta) = -((2 * x_star) * eta) + sq eta := by
        rw [add_mul, mul_neg, neg_mul_neg]
        rfl
      rw [h_e1, h_e2,
          add_add_add_comm (sq x_star) ((2 * x_star) * eta + sq eta)
            (sq x_star) (-((2 * x_star) * eta) + sq eta),
          add_add_add_comm ((2 * x_star) * eta) (sq eta) (-((2 * x_star) * eta)) (sq eta),
          add_neg_cancel, zero_add, ← m75_two_mul (sq x_star), ← m75_two_mul (sq eta)]
    calc (sq (x_star + eta) + (x_star + eta) * (x_star - eta)) + sq (x_star - eta)
      _ = (sq (x_star + eta) + sq (x_star - eta)) + (x_star + eta) * (x_star - eta) := by
          rw [add_assoc (sq (x_star + eta)) _ (sq (x_star - eta)),
              add_comm ((x_star + eta) * (x_star - eta)) (sq (x_star - eta)),
              ← add_assoc]
      _ = (2 * sq x_star + 2 * sq eta) + (sq x_star - sq eta) := by rw [h_sum_pm, h_p]
      _ = 3 * sq x_star + sq eta := by
          have h3 : (2 : F) * sq x_star + sq x_star = 3 * sq x_star := by
            calc (2 : F) * sq x_star + sq x_star
              _ = (2 : F) * sq x_star + (1 : F) * sq x_star := by rw [one_mul]
              _ = ((2 : F) + 1) * sq x_star := (add_mul (2 : F) 1 (sq x_star)).symm
              _ = 3 * sq x_star := rfl
          have h21 : (2 : F) * sq eta - sq eta = sq eta := by
            rw [m75_two_mul, add_sub_cancel]
          rw [sub_eq_add_neg (sq x_star) (sq eta),
              add_add_add_comm (2 * sq x_star) (2 * sq eta) (sq x_star) (-(sq eta)),
              ← sub_eq_add_neg (2 * sq eta) (sq eta), h3, h21]
  have h_gain_rew :
      (1 : F) + eps_pump - alpha * (sq x_1 + x_1 * x_2 + sq x_2) =
      (1 : F) - (2 * eps_pump + alpha * sq eta) := by
    rw [h_quad3, mul_add, ← mul_assoc alpha 3 (sq x_star), mul_comm alpha 3,
        mul_assoc 3 alpha (sq x_star), h_star_mul]
    have h3e : (3 : F) * eps_pump = eps_pump + 2 * eps_pump := by
      show ((2 : F) + 1) * eps_pump = _
      rw [add_mul, one_mul, add_comm]
    rw [h3e, add_assoc eps_pump (2 * eps_pump) (alpha * sq eta),
        sub_eq_add_neg ((1 : F) + eps_pump) _, neg_add,
        ← add_assoc ((1 : F) + eps_pump) (-eps_pump) _,
        add_assoc 1 eps_pump (-eps_pump), add_neg_cancel, add_zero, ← sub_eq_add_neg]
  let K := 2 * eps_pump + alpha * sq eta
  have hK_pos : (0 : F) < K :=
    add_pos_of_pos_of_nonneg (OrderedField.mul_pos two_pos h_eps_pos)
      (mul_nonneg (le_of_lt h_alpha) (sq_nonneg eta))
  have hK_le_2 : K ≤ 2 := by
    unfold K
    have hm := hyst_add_le_add (le_refl (2 * eps_pump)) h_eta_bd
    have h_rhs2 : 2 * eps_pump + 2 * ((1 : F) - eps_pump) = 2 := by
      rw [mul_sub, mul_one, add_comm (2 * eps_pump) _, sub_add_cancel]
    rw [h_rhs2] at hm
    exact hm
  have h_sq_trans_le1 : sq ((1 : F) - K) ≤ 1 := by
    apply hyst_sub_nonneg_iff.mp
    rw [m75_sq_one_sub K]
    have h1 : (1 : F) - ((1 : F) + K * (K - 2)) = K * ((2 : F) - K) := by
      rw [sub_eq_add_neg 1 _, neg_add, ← add_assoc, add_neg_cancel, zero_add,
          ← mul_neg, neg_sub]
    rw [h1]
    exact mul_nonneg (le_of_lt hK_pos) (hyst_sub_nonneg_iff.mpr hK_le_2)
  have h_prod_lt1 : sq ((1 : F) - 2 * g_sync) * sq ((1 : F) - K) < 1 := by
    have h1 := m75_mul_le_mul_of_nonneg_left h_sq_trans_le1 (sq_nonneg ((1 : F) - 2 * g_sync))
    rw [mul_one] at h1
    cases (le_iff_lt_or_eq _ _).mp h1 with
    | inl hlt => exact OrderedField.lt_trans hlt h_sq_g_lt1
    | inr heq =>
      rw [heq]
      exact h_sq_g_lt1
  have h_dx_ne : x_1 - x_2 ≠ 0 := by
    unfold x_1 x_2
    have h_dx : (x_star + eta) - (x_star - eta) = 2 * eta := by
      have h1 : x_star + eta = x_star - (-eta) := by
        rw [sub_eq_add_neg, neg_neg]
      rw [h1, m75_sub_sub_sub_comm x_star (-eta) x_star eta, sub_self]
      calc (0 : F) - ((-eta) - eta)
        _ = eta - (-eta) := by rw [sub_eq_add_neg 0 _, zero_add, neg_sub]
        _ = 2 * eta := by rw [sub_eq_add_neg, neg_neg, ← m75_two_mul eta]
    rw [h_dx]
    exact mul_ne_zero two_ne_zero heta_ne
  rw [m75_coupled_dtc_cubic_difference_factorization, h_gain_rew,
      m75_sq_neg, m75_sq_mul, m75_sq_mul, ← mul_assoc]
  have hm := mul_lt_mul_of_pos_right h_prod_lt1 (sq_pos_of_ne_zero h_dx_ne)
  rw [one_mul] at hm
  exact hm


/-! ### Section 75.10: Concrete Rational Deadbeat Half-Pump (`eps_pump = 1/2`) Time-Crystal Witness -/

/-- **Flagship Theorem 75.12 (`invented_m75_concrete_deadbeat_half_pump_rational_time_crystal_witness`)**:
    **Concrete Rational Super-Stable Deadbeat Time-Crystal Witness (`eps_pump = 1/2, alpha = 1/2, x_star = 1`)**:
    Over ANY `OrderedField F` (with `C_0 = 2` and ambient temperature `T_amb > 0`):
    1. **Exact `T → 2T` Subharmonic Crystal Orbit**: `sq 1 = (1/2)/(1/2)`,
       `m75_dtc_step (1/2) (1/2) 1 = -1 ≠ 1`, and `m75_dtc_step (1/2) (1/2) (-1) = 1`,
    2. **Super-Stable Deadbeat Zero-Linear-Sensitivity Rigidity**:
       `J_1(1/2) = 0`, `J_2(1/2) = 0`, and perturbations contract purely quadratically:
       `m75_dtc_step (1/2) (1/2) (1 + delta) - (-1) = ((1/2) * (3 + delta)) * sq delta`,
    3. **Exact First-Law & Clausius Second-Law Thermodynamic Compliance**:
       `U(1) = U(-1) = 1`, `W_pump_cycle = Q_Joule_cycle = 3 / 4 > 0`, and
       `ΔS_univ = (3 / 4) / T_amb > 0`! -/
theorem invented_m75_concrete_deadbeat_half_pump_rational_time_crystal_witness
    {T_amb : F} (h_Tamb : (0 : F) < T_amb) :
    let eps_pump : F := (1 : F) / 2
    let alpha : F := (1 : F) / 2
    let x_star : F := 1
    let C_0 : F := 2
    sq x_star = eps_pump / alpha ∧
    m75_dtc_step eps_pump alpha 1 = -1 ∧
    (-1 : F) ≠ 1 ∧
    m75_dtc_step eps_pump alpha (-1) = 1 ∧
    m75_dtc_j1_multiplier eps_pump = 0 ∧
    m75_dtc_j2_multiplier eps_pump = 0 ∧
    (∀ delta : F,
      m75_dtc_step eps_pump alpha (1 + delta) - (-1) =
        (((1 : F) / 2) * (3 + delta)) * sq delta) ∧
    m75_dtc_stored_energy C_0 1 = 1 ∧
    m75_dtc_stored_energy C_0 (-1) = 1 ∧
    m75_dtc_pump_work_cycle C_0 eps_pump alpha 1 = (3 : F) / 4 ∧
    m75_dtc_joule_dissipation_cycle C_0 alpha 1 = (3 : F) / 4 ∧
    (0 : F) < (3 : F) / 4 ∧
    m75_dtc_cycle_entropy_production
      (m75_dtc_joule_dissipation_cycle C_0 alpha 1) T_amb = ((3 : F) / 4) / T_amb ∧
    (0 : F) < m75_dtc_cycle_entropy_production
      (m75_dtc_joule_dissipation_cycle C_0 alpha 1) T_amb := by
  dsimp only
  have h_half_pos : (0 : F) < (1 : F) / 2 := div_pos OrderedField.zero_lt_one two_pos
  have h_half_ne : (1 : F) / 2 ≠ 0 := ne_of_gt h_half_pos
  have h_sq1 : sq (1 : F) = 1 := by
    unfold sq
    exact mul_one 1
  have h_star : sq (1 : F) = ((1 : F) / 2) / ((1 : F) / 2) := by
    rw [h_sq1, div_eq_mul_inv ((1 : F) / 2) ((1 : F) / 2), mul_inv_cancel h_half_ne]
  have h_orb := invented_m75_nonlinear_kerr_varactor_spontaneous_2t_time_crystal_orbit
    h_half_pos h_half_pos h_star
  have h_rig := invented_m75_time_crystal_local_perturbation_exponential_rigidity
    h_half_pos h_star
  have h_step_pos : m75_dtc_step ((1 : F) / 2) ((1 : F) / 2) 1 = -1 := h_orb.2.1
  have h_step_neg : m75_dtc_step ((1 : F) / 2) ((1 : F) / 2) (-1) = 1 := by
    have h2 := h_orb.2.2.2.1
    rw [h_step_pos] at h2
    exact h2
  have h_quad_lock : ∀ delta : F,
      m75_dtc_step ((1 : F) / 2) ((1 : F) / 2) (1 + delta) - (-1) =
        (((1 : F) / 2) * (3 + delta)) * sq delta := by
    intro delta
    have hd := (h_rig.1 delta).1
    rw [h_rig.2.2.2.1, zero_mul, zero_add, mul_one] at hd
    exact hd
  have h_U1 : m75_dtc_stored_energy 2 (1 : F) = 1 := by
    unfold m75_dtc_stored_energy
    rw [h_sq1, mul_one, div_eq_mul_inv, mul_inv_cancel two_ne_zero]
  have h_Un1 : m75_dtc_stored_energy 2 (-1 : F) = 1 := by
    unfold m75_dtc_stored_energy
    rw [m75_sq_neg, h_sq1, mul_one, div_eq_mul_inv, mul_inv_cancel two_ne_zero]
  have h2_sub_half : (2 : F) - (1 : F) / 2 = (3 : F) / 2 := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
    have h22 : (2 : F) * 2 = 4 := by
      rw [m75_two_mul 2]
      rfl
    have h43 : (4 : F) = 3 + 1 := (add_assoc (2 : F) 1 1).symm
    rw [h22, h43, add_sub_cancel]
  have h_half_mul_32 : ((1 : F) / 2) * ((3 : F) / 2) = (3 : F) / 4 := by
    apply eq_of_mul_right_cancel four_ne_zero
    rw [div_mul_cancel _ four_ne_zero]
    have h4 : (4 : F) = 2 * 2 := by
      rw [m75_two_mul 2]
      rfl
    rw [h4, mul_mul_mul_comm ((1 : F) / 2) ((3 : F) / 2) 2 2,
        div_mul_cancel 1 two_ne_zero, div_mul_cancel 3 two_ne_zero, one_mul]
  have h_Q : m75_dtc_joule_dissipation_cycle 2 ((1 : F) / 2) 1 = (3 : F) / 4 := by
    unfold m75_dtc_joule_dissipation_cycle
    rw [h_sq1, mul_one, mul_one, div_eq_mul_inv 2 2, mul_inv_cancel two_ne_zero,
        one_mul, h2_sub_half, h_half_mul_32]
  have h_W : m75_dtc_pump_work_cycle 2 ((1 : F) / 2) ((1 : F) / 2) 1 = (3 : F) / 4 := by
    have h_half_lt2 : (1 : F) / 2 < 2 := by
      have hm := mul_lt_mul_of_pos_right (m75_one_lt_two (F := F)) (inv_pos two_pos)
      rw [← div_eq_mul_inv, mul_inv_cancel two_ne_zero] at hm
      exact OrderedField.lt_trans hm (m75_one_lt_two (F := F))
    have h_fl := invented_m75_dtc_first_law_parametric_pump_equals_joule_dissipation
      two_pos h_half_pos h_half_lt2 h_half_pos h_star
    rw [h_fl.2.1, h_Q]
  have h34_pos : (0 : F) < (3 : F) / 4 := div_pos three_pos four_pos
  refine ⟨h_star, h_step_pos, m75_self_ne_neg_self (ne_of_gt OrderedField.zero_lt_one),
    h_step_neg, h_rig.2.2.2.1, h_rig.2.2.2.2, h_quad_lock,
    h_U1, h_Un1, h_W, h_Q, h34_pos, ?_, ?_⟩
  · unfold m75_dtc_cycle_entropy_production
    rw [h_Q]
  · unfold m75_dtc_cycle_entropy_production
    rw [h_Q]
    exact div_pos h34_pos h_Tamb

end DiscreteTimeCrystalSubharmonicPeriodDoublingCircuitModule
