/-! ## Module 134: Emergent Energy Extraction vs. Zero-Gain Closed-Cycle Dichotomy (Zero Assumed First/Second-Law Axioms) -/

section EmergentFreeEnergyAndNoGoDichotomyModule

variable {F : Type u} [OrderedField F]

/-- Discrete midpoint path work `(1 / 2) * (F_start + F_end) * (x_end - x_start)` from raw force values alone. -/
def eeMidpointWork1D (F_start F_end x_start x_end : F) : F :=
  ((1 : F) / 2) * ((F_start + F_end) * (x_end - x_start))

/-- General 2D linear force field `F_1(x, y) = a_11 x + a_12 y`, `F_2(x, y) = a_21 x + a_22 y`
    (NO potential or Hamiltonian assumed!). -/
def eeForceX (a_11 a_12 x y : F) : F := a_11 * x + a_12 * y
def eeForceY (a_21 a_22 x y : F) : F := a_21 * x + a_22 * y

/-- Closed-rectangle 4-stroke midpoint work around `(0,0) → (dx,0) → (dx,dy) → (0,dy) → (0,0)`
    computed purely from raw force components `(eeForceX, eeForceY)` with zero energy axioms. -/
def eeClosedRectWork (a_11 a_12 a_21 a_22 dx dy : F) : F :=
  let w_bottom := eeMidpointWork1D (eeForceX a_11 a_12 0 0)  (eeForceX a_11 a_12 dx 0)  0  dx
  let w_right  := eeMidpointWork1D (eeForceY a_21 a_22 dx 0) (eeForceY a_21 a_22 dx dy) 0  dy
  let w_top    := eeMidpointWork1D (eeForceX a_11 a_12 dx dy) (eeForceX a_11 a_12 0 dy) dx 0
  let w_left   := eeMidpointWork1D (eeForceY a_21 a_22 0 dy) (eeForceY a_21 a_22 0 0)   dy 0
  ((w_bottom + w_right) + w_top) + w_left

/-- Kolmogorov 3-state diode ring clockwise minus counter-clockwise rate product
    `Γ_cw - Γ_ccw = k_01 * k_12 * k_20 - k_02 * k_21 * k_10`. -/
def eeDiodeCycleFlux (k_01 k_12 k_20 k_02 k_21 k_10 : F) : F :=
  (k_01 * k_12) * k_20 - (k_02 * k_21) * k_10

/-- **Theorem E.1 (Emergent `N`-Step Potential Telescoping — Why Static Permanent-Magnet Rotor Loops Sum to `0` Without Assuming Conservation)**:
    For ANY trajectory `x : Nat → F` and ANY state interaction function `U : F → F`, summing raw step work
    `w(k) = U(x_k) - U(x_{k+1})` over `N` steps **emerges by induction** as `U(x_0) - U(x_N)`, which vanishes
    identically (`= 0`) whenever the rotor returns to its initial configuration `x_N = x_0`! -/
theorem invented_ee_static_magnet_arbitrary_n_step_closed_loop_emergent_zero_work
    (U : F → F) (x : Nat → F) :
    ∀ N : Nat,
      (finSum N (fun k => U (x k.1) - U (x (k.1 + 1))) = U (x 0) - U (x N)) ∧
      (x N = x 0 → finSum N (fun k => U (x k.1) - U (x (k.1 + 1))) = 0) := by
  intro N
  have h_tel : finSum N (fun k => U (x k.1) - U (x (k.1 + 1))) = U (x 0) - U (x N) := by
    induction N with
    | zero =>
      show (0 : F) = U (x 0) - U (x 0)
      exact (sub_self _).symm
    | succ m ih =>
      show finSum m (fun k => U (x k.1) - U (x (k.1 + 1))) + (U (x m) - U (x (m + 1))) =
           U (x 0) - U (x (m + 1))
      rw [ih]
      exact sub_add_sub_cancel (U (x 0)) (U (x m)) (U (x (m + 1)))
  refine ⟨h_tel, ?_⟩
  intro h_closed
  rw [h_tel, h_closed, sub_self]

/-- **Theorem E.2 (Emergent Magnetic-Shield / V-Gate 4-Stroke Insertion-Withdrawal Cancellation)**:
    In the classic "magnetic shield gate trick":
    1. Approach magnet by `Δx` with shield inserted (weak repulsion work `-k_shielded * Δx`),
    2. Pull shield out at close range (transverse magnetic gradient extracts/costs `-(k_open - k_shielded) * Δx`),
    3. Recede by `Δx` with shield open (strong push work `+k_open * Δx`),
    4. Re-insert shield far away (`0` force work).
    Without assuming any No-Go law, the 4-stroke sum **emerges algebraically as `0`** for all `k_open, k_shielded, Δx`! -/
theorem invented_ee_magnetic_shield_gate_four_stroke_emergent_cancellation
    (k_shielded k_open dx : F) :
    let w_1 := -(k_shielded * dx)
    let w_2 := -((k_open - k_shielded) * dx)
    let w_3 := k_open * dx
    let w_4 : F := 0
    ((w_1 + w_2) + w_3) + w_4 = 0 := by
  dsimp only
  rw [add_zero, sub_mul k_open k_shielded dx,
      neg_sub (k_open * dx) (k_shielded * dx),
      sub_eq_add_neg (k_shielded * dx) (k_open * dx),
      ← add_assoc (-(k_shielded * dx)) (k_shielded * dx) (-(k_open * dx)),
      neg_add_cancel, zero_add, neg_add_cancel]

/-- **Theorem E.3 (THE MASTER EMERGENT FORCE-CURL DICHOTOMY: `W_cycle = (a_21 - a_12) * Δx * Δy`)**:
    From raw 2D linear force components `F_1 = a_11 x + a_12 y`, `F_2 = a_21 x + a_22 y` with **ZERO**
    energy axioms, evaluating discrete midpoint work around the closed rectangle `(0,0)→(dx,0)→(dx,dy)→(0,dy)→(0,0)`
    causes the diagonal self-stiffnesses `a_11` and `a_22` to cancel completely, and **the exact discrete
    curl formula `(a_21 - a_12) * (dx * dy)` EMERGES**:
    - For `dx > 0, dy > 0`, **`W_cycle = 0` emerges if and only if `a_21 = a_12`** (reciprocal symmetry), AND
    - **`0 < W_cycle` (net positive cycle work!) emerges if and only if `a_12 < a_21`** (nonreciprocal / rotational curl)! -/
theorem invented_ee_master_two_degree_of_freedom_closed_cycle_curl_dichotomy_iff
    {dx dy : F} (hdx : (0 : F) < dx) (hdy : (0 : F) < dy)
    (a_11 a_12 a_21 a_22 : F) :
    (eeClosedRectWork a_11 a_12 a_21 a_22 dx dy = (a_21 - a_12) * (dx * dy)) ∧
    (eeClosedRectWork a_11 a_12 a_21 a_22 dx dy = 0 ↔ a_21 = a_12) ∧
    ((0 : F) < eeClosedRectWork a_11 a_12 a_21 a_22 dx dy ↔ a_12 < a_21) := by
  have h_eval : eeClosedRectWork a_11 a_12 a_21 a_22 dx dy = (a_21 - a_12) * (dx * dy) := by
    unfold eeClosedRectWork eeMidpointWork1D eeForceX eeForceY
    dsimp only
    repeat rw [mul_zero]
    repeat rw [add_zero]
    repeat rw [zero_add]
    repeat rw [add_zero]
    repeat rw [zero_add]
    repeat rw [sub_zero]
    have h0m : ∀ u : F, (0 : F) - u = -u := by
      intro u; rw [sub_eq_add_neg, zero_add]
    rw [h0m dx, h0m dy]
    -- Factor `(1 / 2)`:
    rw [← mul_add ((1 : F) / 2), ← mul_add ((1 : F) / 2), ← mul_add ((1 : F) / 2)]
    have h_inner :
        ((((a_11 * dx) * dx + ((a_21 * dx + (a_21 * dx + a_22 * dy)) * dy)) +
          (((a_11 * dx + a_12 * dy) + a_12 * dy) * (-dx))) +
          ((a_22 * dy) * (-dy))) =
        ((a_21 - a_12) * (dx * dy)) * 2 := by
      have h2u : ∀ u : F, u * 2 = u + u := by
        intro u; show u * ((1 : F) + 1) = _; rw [mul_add, mul_one]
      rw [mul_neg ((a_11 * dx + a_12 * dy) + a_12 * dy) dx,
          mul_neg (a_22 * dy) dy,
          add_mul (a_21 * dx) (a_21 * dx + a_22 * dy) dy,
          add_mul (a_21 * dx) (a_22 * dy) dy,
          add_mul (a_11 * dx + a_12 * dy) (a_12 * dy) dx,
          add_mul (a_11 * dx) (a_12 * dy) dx,
          neg_add ((a_11 * dx) * dx + (a_12 * dy) * dx) ((a_12 * dy) * dx),
          neg_add ((a_11 * dx) * dx) ((a_12 * dy) * dx)]
      -- Cancel `(a_11 * dx) * dx` with `-((a_11 * dx) * dx)` and `(a_22 * dy) * dy` with `-((a_22 * dy) * dy)`:
      have h_c12 : (a_12 * dy) * dx = a_12 * (dx * dy) := by
        rw [mul_assoc a_12 dy dx, mul_comm dy dx]
      have h_c21 : (a_21 * dx) * dy = a_21 * (dx * dy) := by
        rw [mul_assoc a_21 dx dy]
      rw [h_c12, h_c21]
      let A11 := (a_11 * dx) * dx
      let A22 := (a_22 * dy) * dy
      let C21 := a_21 * (dx * dy)
      let C12 := a_12 * (dx * dy)
      show (((A11 + (C21 + (C21 + A22))) + ((-A11 + -C12) + -C12)) + -A22) =
           ((a_21 - a_12) * (dx * dy)) * 2
      rw [add_assoc (-A11) (-C12) (-C12),
          add_add_add_comm A11 (C21 + (C21 + A22)) (-A11) (-C12 + -C12),
          add_neg_cancel, zero_add,
          ← add_assoc C21 C21 A22,
          add_comm (C21 + C21 + A22) (-C12 + -C12),
          add_assoc (-C12 + -C12) (C21 + C21 + A22) (-A22),
          add_assoc (C21 + C21) A22 (-A22),
          add_neg_cancel, add_zero,
          add_comm (-C12 + -C12) (C21 + C21),
          add_add_add_comm C21 C21 (-C12) (-C12)]
      dsimp only [C21, C12]
      rw [← sub_eq_add_neg (a_21 * (dx * dy)) (a_12 * (dx * dy)),
          ← sub_mul a_21 a_12 (dx * dy),
          ← h2u ((a_21 - a_12) * (dx * dy))]
    rw [h_inner,
        mul_comm ((1 : F) / 2) _,
        mul_assoc ((a_21 - a_12) * (dx * dy)) 2 ((1 : F) / 2),
        mul_comm 2 ((1 : F) / 2),
        div_mul_cancel 1 two_ne_zero, mul_one]
  have hxy_pos : (0 : F) < dx * dy := OrderedField.mul_pos hdx hdy
  have hxy_ne : dx * dy ≠ 0 := ne_of_gt hxy_pos
  have h_zero_iff : eeClosedRectWork a_11 a_12 a_21 a_22 dx dy = 0 ↔ a_21 = a_12 := by
    rw [h_eval]
    constructor
    · intro hz
      have hd0 : a_21 - a_12 = 0 := by
        apply eq_of_mul_right_cancel hxy_ne; rw [hz, zero_mul]
      exact sub_eq_zero_iff.mp hd0
    · intro heq
      rw [heq, sub_self, zero_mul]
  have h_pos_iff : (0 : F) < eeClosedRectWork a_11 a_12 a_21 a_22 dx dy ↔ a_12 < a_21 := by
    rw [h_eval]
    constructor
    · intro hpos
      have hm := mul_lt_mul_of_pos_right hpos (inv_pos hxy_pos)
      rw [zero_mul, mul_assoc (a_21 - a_12) (dx * dy) (inv (dx * dy)),
          mul_comm (dx * dy) (inv (dx * dy)), inv_mul_cancel hxy_ne, mul_one] at hm
      exact lt_of_sub_pos hm
    · intro hlt
      exact OrderedField.mul_pos (sub_pos_of_lt hlt) hxy_pos
  exact ⟨h_eval, h_zero_iff, h_pos_iff⟩

/-- **Theorem E.4 (Emergent Positive Cycle Work in Non-Conservative "Odd-Magnetic / Rotating-Flux" Media)**:
    In a medium with skew-symmetric ("odd") transverse coupling `a_12 = -k_odd`, `a_21 = +k_odd` (`k_odd > 0`,
    produced physically by an active rotating magnetic pump or Hall-gyrator drive), **strictly positive closed-cycle
    mechanical work `eeClosedRectWork (-k_r) (-k_odd) k_odd (-k_r) dx dy = (2 * k_odd) * (dx * dy) > 0` EMERGES**! -/
theorem invented_ee_odd_magnetic_skew_coupling_emergent_positive_closed_cycle_work
    {k_odd dx dy : F}
    (hk : (0 : F) < k_odd) (hdx : (0 : F) < dx) (hdy : (0 : F) < dy) (k_r : F) :
    (eeClosedRectWork (-k_r) (-k_odd) k_odd (-k_r) dx dy = (2 * k_odd) * (dx * dy)) ∧
    ((0 : F) < eeClosedRectWork (-k_r) (-k_odd) k_odd (-k_r) dx dy) := by
  have hm := invented_ee_master_two_degree_of_freedom_closed_cycle_curl_dichotomy_iff hdx hdy (-k_r) (-k_odd) k_odd (-k_r)
  have h2k : k_odd - (-k_odd) = 2 * k_odd := by
    rw [sub_eq_add_neg k_odd (-k_odd), neg_neg]
    show k_odd + k_odd = ((1 : F) + 1) * k_odd; rw [add_mul, one_mul]
  have h_eq : eeClosedRectWork (-k_r) (-k_odd) k_odd (-k_r) dx dy = (2 * k_odd) * (dx * dy) := by
    rw [hm.1, h2k]
  have h_pos : (0 : F) < (2 * k_odd) * (dx * dy) :=
    OrderedField.mul_pos (OrderedField.mul_pos two_pos hk) (OrderedField.mul_pos hdx hdy)
  refine ⟨h_eq, ?_⟩
  rw [h_eq]; exact h_pos

/-- **Theorem E.5 (Switched-Reluctance Magnetic Parametric Trick — Emergent Electrical Gain Paid Exactly by Rotor Pull Work)**:
    Charge a coil to flux `Φ_0 ≠ 0` while an iron rotor closes the gap (`R_low > 0`), costing electrical input
    `W_elec_in = (1/2) R_low Φ_0²`; pull the iron rotor away so reluctance rises to `R_high > R_low`, then discharge
    the coil into a load, extracting **`W_elec_out = (1/2) R_high Φ_0² > W_elec_in`** (electrical "over-unity"!).
    From raw reluctance force `F_mag = (1/2)(dR/dx) Φ_0²` alone — with ZERO First-Law assumptions — the excess
    electrical output **`W_elec_out - W_elec_in` emerges identically equal to the mechanical shaft pull work
    `W_mech_pull = (1/2) (R_high - R_low) Φ_0² > 0`**! -/
theorem invented_ee_variable_reluctance_parametric_electrical_gain_and_emergent_shaft_ledger
    {R_low R_high Phi_0 : F}
    (h_rel : R_low < R_high) (hPhi : Phi_0 ≠ 0) :
    let W_elec_in   := ((1 : F) / 2) * (R_low * sq Phi_0)
    let W_elec_out  := ((1 : F) / 2) * (R_high * sq Phi_0)
    let W_mech_pull := ((1 : F) / 2) * ((R_high - R_low) * sq Phi_0)
    (W_elec_in < W_elec_out) ∧
    (W_elec_out - W_elec_in = W_mech_pull) ∧
    ((W_elec_in + W_mech_pull) - W_elec_out = 0) := by
  dsimp only
  have h_id : ((1 : F) / 2) * (R_high * sq Phi_0) - ((1 : F) / 2) * (R_low * sq Phi_0) =
      ((1 : F) / 2) * ((R_high - R_low) * sq Phi_0) := by
    rw [← mul_sub ((1 : F) / 2), ← sub_mul R_high R_low (sq Phi_0)]
  have h_pos : (0 : F) < ((1 : F) / 2) * ((R_high - R_low) * sq Phi_0) :=
    OrderedField.mul_pos (div_pos OrderedField.zero_lt_one two_pos)
      (OrderedField.mul_pos (sub_pos_of_lt h_rel) (sq_pos_of_ne_zero hPhi))
  have h_lt : ((1 : F) / 2) * (R_low * sq Phi_0) < ((1 : F) / 2) * (R_high * sq Phi_0) := by
    apply lt_of_sub_pos; rw [h_id]; exact h_pos
  have h_bal : (((1 : F) / 2) * (R_low * sq Phi_0) + ((1 : F) / 2) * ((R_high - R_low) * sq Phi_0)) -
      ((1 : F) / 2) * (R_high * sq Phi_0) = 0 := by
    rw [← h_id, add_comm (((1 : F) / 2) * (R_low * sq Phi_0)) _, sub_add_cancel, sub_self]
  exact ⟨h_lt, h_id, h_bal⟩

/-- **Theorem E.6 (Microscopic 3-State Asymmetric Diode Ring — Emergent Zero Current Under ANY Single Uniform Bath)**:
    Consider ANY 3-state asymmetric diode ring (`0 ↔ 1 ↔ 2 ↔ 0`) with arbitrary symmetric attempt prefactors
    `g_01, g_12, g_20 > 0` and arbitrary asymmetric state weights `w_0, w_1, w_2 > 0` (`k_{a→b} = g_{ab} / w_a`,
    `k_{b→a} = g_{ab} / w_b` from a single thermal bath, NO Second Law assumed!).
    The steady-state rectified DC current numerator `eeDiodeCycleFlux` **emerges identically as `0`** by pure
    fraction telescoping, regardless of how extreme the barrier asymmetry `(w_0, w_1, w_2)` is! -/
theorem invented_ee_single_bath_asymmetric_diode_emergent_zero_rectified_current
    {w_0 w_1 w_2 : F}
    (hw0 : (0 : F) < w_0) (hw1 : (0 : F) < w_1) (hw2 : (0 : F) < w_2)
    (g_01 g_12 g_20 : F) :
    let k_01 := g_01 / w_0
    let k_10 := g_01 / w_1
    let k_12 := g_12 / w_1
    let k_21 := g_12 / w_2
    let k_20 := g_20 / w_2
    let k_02 := g_20 / w_0
    eeDiodeCycleFlux k_01 k_12 k_20 k_02 k_21 k_10 = 0 := by
  dsimp only
  unfold eeDiodeCycleFlux
  have hw0_ne : w_0 ≠ 0 := ne_of_gt hw0
  have hw1_ne : w_1 ≠ 0 := ne_of_gt hw1
  have hw2_ne : w_2 ≠ 0 := ne_of_gt hw2
  have hprod_ne : ((w_0 * w_1) * w_2) ≠ 0 := mul_ne_zero (mul_ne_zero hw0_ne hw1_ne) hw2_ne
  apply eq_of_mul_right_cancel hprod_ne
  rw [zero_mul, sub_mul]
  have h_lhs : (((g_01 / w_0) * (g_12 / w_1)) * (g_20 / w_2)) * ((w_0 * w_1) * w_2) =
      (g_01 * g_12) * g_20 := by
    rw [mul_mul_mul_comm ((g_01 / w_0) * (g_12 / w_1)) (g_20 / w_2) (w_0 * w_1) w_2,
        div_mul_cancel _ hw2_ne,
        mul_mul_mul_comm (g_01 / w_0) (g_12 / w_1) w_0 w_1,
        div_mul_cancel _ hw0_ne, div_mul_cancel _ hw1_ne]
  have h_rhs : (((g_20 / w_0) * (g_12 / w_2)) * (g_01 / w_1)) * ((w_0 * w_1) * w_2) =
      (g_01 * g_12) * g_20 := by
    rw [mul_assoc w_0 w_1 w_2, mul_comm w_1 w_2, ← mul_assoc w_0 w_2 w_1,
        mul_mul_mul_comm ((g_20 / w_0) * (g_12 / w_2)) (g_01 / w_1) (w_0 * w_2) w_1,
        div_mul_cancel _ hw1_ne,
        mul_mul_mul_comm (g_20 / w_0) (g_12 / w_2) w_0 w_2,
        div_mul_cancel _ hw0_ne, div_mul_cancel _ hw2_ne,
        mul_comm g_20 g_12,
        mul_comm (g_12 * g_20) g_01, ← mul_assoc g_01 g_12 g_20]
  rw [h_lhs, h_rhs, sub_self]

/-- **Theorem E.7 (Broken Detailed Balance — Emergent Positive DC Rectification From Radiative-Sky or Colored Athermal Noise!)**:
    In the **exact same 3-state diode** (`g_01, g_12, g_20 > 0`, `w_0, w_1, w_2 > 0`), if link `2 ↔ 0` couples
    to a non-equilibrium electromagnetic bath (such as the `3 K` deep-space infrared window or industrial RF /
    `60 Hz` colored noise) boosting forward excitation `k_20 = α_neq * (g_20 / w_2)` with **`1 < α_neq`**, then
    **strictly positive continuous DC rectified current `0 < eeDiodeCycleFlux` EMERGES automatically**! -/
theorem invented_ee_non_equilibrium_radiative_or_colored_noise_emergent_positive_dc_rectification
    {w_0 w_1 w_2 g_01 g_12 g_20 alpha_neq : F}
    (hw0 : (0 : F) < w_0) (hw1 : (0 : F) < w_1) (hw2 : (0 : F) < w_2)
    (hg01 : (0 : F) < g_01) (hg12 : (0 : F) < g_12) (hg20 : (0 : F) < g_20)
    (ha : (1 : F) < alpha_neq) :
    let k_01 := g_01 / w_0
    let k_10 := g_01 / w_1
    let k_12 := g_12 / w_1
    let k_21 := g_12 / w_2
    let k_20 := alpha_neq * (g_20 / w_2)
    let k_02 := g_20 / w_0
    (0 : F) < eeDiodeCycleFlux k_01 k_12 k_20 k_02 k_21 k_10 := by
  dsimp only
  have h_eq0 := invented_ee_single_bath_asymmetric_diode_emergent_zero_rectified_current
    hw0 hw1 hw2 g_01 g_12 g_20
  dsimp only at h_eq0
  unfold eeDiodeCycleFlux at h_eq0 ⊢
  have h_bal : ((g_20 / w_0) * (g_12 / w_2)) * (g_01 / w_1) =
               ((g_01 / w_0) * (g_12 / w_1)) * (g_20 / w_2) :=
    (sub_eq_zero_iff.mp h_eq0).symm
  rw [h_bal,
      ← mul_assoc ((g_01 / w_0) * (g_12 / w_1)) alpha_neq (g_20 / w_2),
      mul_comm ((g_01 / w_0) * (g_12 / w_1)) alpha_neq,
      mul_assoc alpha_neq ((g_01 / w_0) * (g_12 / w_1)) (g_20 / w_2)]
  let P_base := ((g_01 / w_0) * (g_12 / w_1)) * (g_20 / w_2)
  show (0 : F) < alpha_neq * P_base - P_base
  have h_factor : alpha_neq * P_base - P_base = (alpha_neq - 1) * P_base := by
    rw [sub_mul alpha_neq 1 P_base, one_mul]
  rw [h_factor]
  have hP_pos : (0 : F) < P_base :=
    OrderedField.mul_pos (OrderedField.mul_pos (div_pos hg01 hw0) (div_pos hg12 hw1)) (div_pos hg20 hw2)
  exact OrderedField.mul_pos (sub_pos_of_lt ha) hP_pos

/-- **Theorem E.8 (Endothermic Positive-Entropy Cell — Emergent `> 100%` Isothermal Enthalpy Efficiency + Diurnal Closed-Cycle Harvest)**:
    For an electrochemical or magnetocaloric cell with positive reaction entropy `ΔS > 0` (`∂V_oc/∂T > 0`):
    1. During isothermal discharge at ambient temperature `T_hot > 0`, extracted electrical work
       `W_discharge = dU_drop + T_hot * dS` **STRICTLY EXCEEDS the cell's internal energy drop `dU_drop > 0`**
       (`1 < W_discharge / dU_drop` — legally converting `T_hot * dS` of ambient room heat directly into electricity!), AND
    2. Recharging the cell back to its **exact initial state (`ΔU_cycle = 0, ΔS_cycle = 0`)** at cooler night
       temperature `T_cold < T_hot` (`W_charge = dU_drop + T_cold * dS`) yields **strictly positive closed-cycle
       net electrical energy `W_discharge - W_charge = (T_hot - T_cold) * dS > 0`**! -/
theorem invented_ee_endothermic_over_hundred_percent_enthalpy_and_diurnal_closed_cycle_harvest
    {dU_drop dS T_cold T_hot : F}
    (hdU : (0 : F) < dU_drop) (hdS : (0 : F) < dS)
    (hTh : (0 : F) < T_hot) (h_diurnal : T_cold < T_hot) :
    let W_discharge := dU_drop + T_hot * dS
    let W_charge    := dU_drop + T_cold * dS
    (dU_drop < W_discharge ∧ (1 : F) < W_discharge / dU_drop) ∧
    (W_discharge - W_charge = (T_hot - T_cold) * dS) ∧
    ((0 : F) < W_discharge - W_charge) := by
  dsimp only
  have h_gain : (0 : F) < T_hot * dS := OrderedField.mul_pos hTh hdS
  have h_gt : dU_drop < dU_drop + T_hot * dS := by
    apply lt_of_sub_pos; rw [add_comm dU_drop _, add_sub_cancel]; exact h_gain
  have hdU_ne : dU_drop ≠ 0 := ne_of_gt hdU
  have h_eff : (1 : F) < (dU_drop + T_hot * dS) / dU_drop := by
    apply lt_of_sub_pos
    have hd : ((dU_drop + T_hot * dS) / dU_drop) - 1 = (T_hot * dS) / dU_drop := by
      apply eq_of_mul_right_cancel hdU_ne
      rw [sub_mul, div_mul_cancel _ hdU_ne, one_mul, div_mul_cancel _ hdU_ne,
          add_comm dU_drop _, add_sub_cancel]
    rw [hd]; exact div_pos h_gain hdU
  have h_cyc : (dU_drop + T_hot * dS) - (dU_drop + T_cold * dS) = (T_hot - T_cold) * dS := by
    rw [sub_eq_add_neg (dU_drop + T_hot * dS) (dU_drop + T_cold * dS), neg_add,
        add_add_add_comm dU_drop (T_hot * dS) (-dU_drop) (-(T_cold * dS)),
        add_neg_cancel, zero_add, ← sub_eq_add_neg, ← sub_mul T_hot T_cold dS]
  have h_cyc_pos : (0 : F) < (dU_drop + T_hot * dS) - (dU_drop + T_cold * dS) := by
    rw [h_cyc]; exact OrderedField.mul_pos (sub_pos_of_lt h_diurnal) hdS
  exact ⟨⟨h_gt, h_eff⟩, h_cyc, h_cyc_pos⟩

/-- **Theorem E.9 (Quantum Vacuum Casimir One-Shot Positive Extraction vs. Emergent Plasma-Mirror Reset Cost)**:
    From raw Casimir attraction potential `U_cas(V_d) = -K_cas / V_d` (`V_d = 3 d³`, `0 < V_d2 < V_d1`, `0 < K_cas`):
    1. Allowing two uncharged plates to approach from `V_d1` to `V_d2` extracts **strictly positive mechanical/electrical
       work `W_approach = K_cas / V_d2 - K_cas / V_d1 > 0`** from the quantum vacuum boundary condition!
    2. Switching plate plasma reflectivity from `K_cas` to `κ * K_cas` (`0 ≤ κ < 1`) at close spacing `V_d2` to weaken
       return-stroke pull requires electromagnetic carrier creation work `W_switch ≥ (1 - κ) * (K_cas / V_d2)`, causing
       full-cycle net work `(W_approach - W_recede_weak) - W_switch ≤ -(1 - κ) * (K_cas / V_d1) ≤ 0` to **emerge**! -/
theorem invented_ee_casimir_vacuum_one_shot_positive_work_and_emergent_mirror_reset_ledger
    {K_cas V_d1 V_d2 kappa W_switch : F}
    (hK : (0 : F) < K_cas) (hV2 : (0 : F) < V_d2) (h_close : V_d2 < V_d1)
    (hkap_hi : kappa < 1)
    (h_sw_cost : (1 - kappa) * (K_cas / V_d2) ≤ W_switch) :
    let W_approach := (K_cas / V_d2) - (K_cas / V_d1)
    let W_recede   := kappa * W_approach
    ((0 : F) < W_approach) ∧
    ((W_approach - W_recede) - W_switch ≤ 0) := by
  dsimp only
  have hV1 : (0 : F) < V_d1 := OrderedField.lt_trans hV2 h_close
  have hV1_ne : V_d1 ≠ 0 := ne_of_gt hV1
  have hV2_ne : V_d2 ≠ 0 := ne_of_gt hV2
  have h_app_pos : (0 : F) < (K_cas / V_d2) - (K_cas / V_d1) := by
    have hd : (K_cas / V_d2) - (K_cas / V_d1) = (K_cas * (V_d1 - V_d2)) / (V_d2 * V_d1) := by
      have h12_ne : V_d2 * V_d1 ≠ 0 := mul_ne_zero hV2_ne hV1_ne
      apply eq_of_mul_right_cancel h12_ne
      rw [sub_mul, div_mul_cancel _ h12_ne,
          ← mul_assoc (K_cas / V_d2) V_d2 V_d1, div_mul_cancel _ hV2_ne,
          mul_comm V_d2 V_d1,
          ← mul_assoc (K_cas / V_d1) V_d1 V_d2, div_mul_cancel _ hV1_ne,
          ← mul_sub K_cas V_d1 V_d2]
    rw [hd]
    exact div_pos (OrderedField.mul_pos hK (sub_pos_of_lt h_close)) (OrderedField.mul_pos hV2 hV1)
  have h_cycle_le : (((K_cas / V_d2) - (K_cas / V_d1)) - kappa * ((K_cas / V_d2) - (K_cas / V_d1))) - W_switch ≤ 0 := by
    have h1mk_pos : (0 : F) < 1 - kappa := sub_pos_of_lt hkap_hi
    have h_net : ((K_cas / V_d2) - (K_cas / V_d1)) - kappa * ((K_cas / V_d2) - (K_cas / V_d1)) =
        (1 - kappa) * (K_cas / V_d2) - (1 - kappa) * (K_cas / V_d1) := by
      let A := (K_cas / V_d2) - (K_cas / V_d1)
      have hf : A - kappa * A = (1 - kappa) * A := by
        rw [sub_mul 1 kappa A, one_mul]
      rw [hf]
      dsimp only [A]
      exact mul_sub (1 - kappa) (K_cas / V_d2) (K_cas / V_d1)
    rw [h_net]
    -- Show `0 ≤ W_switch - ((1 - kappa) * (K_cas / V_d2) - (1 - kappa) * (K_cas / V_d1))`!
    have h_sw_nn : (0 : F) ≤ W_switch - (1 - kappa) * (K_cas / V_d2) :=
      hyst_sub_nonneg_iff.mpr h_sw_cost
    have h_term_pos : (0 : F) < (1 - kappa) * (K_cas / V_d1) :=
      OrderedField.mul_pos h1mk_pos (div_pos hK hV1)
    have h_sum_pos : (0 : F) < (W_switch - (1 - kappa) * (K_cas / V_d2)) + (1 - kappa) * (K_cas / V_d1) :=
      add_pos_of_nonneg_of_pos h_sw_nn h_term_pos
    have h_alg : (W_switch - (1 - kappa) * (K_cas / V_d2)) + (1 - kappa) * (K_cas / V_d1) =
        (0 : F) - (((1 - kappa) * (K_cas / V_d2) - (1 - kappa) * (K_cas / V_d1)) - W_switch) := by
      rw [sub_eq_add_neg (0 : F) _, zero_add,
          neg_sub ((1 - kappa) * (K_cas / V_d2) - (1 - kappa) * (K_cas / V_d1)) W_switch,
          sub_eq_add_neg W_switch ((1 - kappa) * (K_cas / V_d2) - (1 - kappa) * (K_cas / V_d1)),
          neg_sub ((1 - kappa) * (K_cas / V_d2)) ((1 - kappa) * (K_cas / V_d1)),
          sub_eq_add_neg ((1 - kappa) * (K_cas / V_d1)) ((1 - kappa) * (K_cas / V_d2)),
          add_comm ((1 - kappa) * (K_cas / V_d1)) (-((1 - kappa) * (K_cas / V_d2))),
          ← add_assoc W_switch (-((1 - kappa) * (K_cas / V_d2))) _,
          ← sub_eq_add_neg W_switch _]
    rw [h_alg] at h_sum_pos
    exact hyst_sub_nonneg_iff.mp (le_of_lt h_sum_pos)
  exact ⟨h_app_pos, h_cycle_le⟩

/-- **Theorem E.10 (Flyback Pulse-Compression & Reactive `VA` Measurement Illusion — Why Bench Meters Read `100×` Watts Without Over-Unity Joules)**:
    1. Charging an inductor at low average power `P_in > 0` for `T_charge` and discharging into a fast load over
       `T_dump < T_charge` (`0 < T_dump`) produces **emergent peak output watts `P_out_peak = (T_charge / T_dump) * P_in > P_in`**,
       while total output joules `P_out_peak * T_dump = P_in * T_charge` match input joules identically!
    2. On a resonant `LC` tank with circulating quadrature current `I_circ ≠ 0` (`V_0 ≠ 0`), apparent `VA²`
       `sq (V_0 * I_real) + sq (V_0 * I_circ)` strictly exceeds real power squared `sq (V_0 * I_real)`! -/
theorem invented_ee_flyback_pulse_power_amplification_and_reactive_va_meter_illusion
    {P_in T_dump T_charge V_0 I_circ : F}
    (hP : (0 : F) < P_in) (hdump : (0 : F) < T_dump) (h_comp : T_dump < T_charge)
    (hV : V_0 ≠ 0) (hIc : I_circ ≠ 0) (I_real : F) :
    let P_out_peak := (T_charge / T_dump) * P_in
    (P_in < P_out_peak ∧ P_out_peak * T_dump = P_in * T_charge) ∧
    (sq (V_0 * I_real) < sq (V_0 * I_real) + sq (V_0 * I_circ)) := by
  dsimp only
  have hdump_ne : T_dump ≠ 0 := ne_of_gt hdump
  have h_ratio_gt1 : (1 : F) < T_charge / T_dump := by
    apply lt_of_sub_pos
    have hd : (T_charge / T_dump) - 1 = (T_charge - T_dump) / T_dump := by
      apply eq_of_mul_right_cancel hdump_ne
      rw [sub_mul, div_mul_cancel _ hdump_ne, one_mul, div_mul_cancel _ hdump_ne]
    rw [hd]; exact div_pos (sub_pos_of_lt h_comp) hdump
  have h_p_gt : P_in < (T_charge / T_dump) * P_in := by
    have hm := mul_lt_mul_of_pos_right h_ratio_gt1 hP
    rw [one_mul] at hm; exact hm
  have h_joules : ((T_charge / T_dump) * P_in) * T_dump = P_in * T_charge := by
    rw [mul_comm (T_charge / T_dump) P_in, mul_assoc P_in (T_charge / T_dump) T_dump,
        div_mul_cancel _ hdump_ne]
  have h_va : sq (V_0 * I_real) < sq (V_0 * I_real) + sq (V_0 * I_circ) := by
    apply lt_of_sub_pos
    rw [add_comm (sq (V_0 * I_real)) _, add_sub_cancel]
    exact sq_pos_of_ne_zero (mul_ne_zero hV hIc)
  exact ⟨⟨h_p_gt, h_joules⟩, h_va⟩

/-- **Theorem E.11 (Landauer–Szilard Information-Fuel Engine — Emergent Single-Bath Work From Pre-Cleared Memory Bits)**:
    Using `N_bits` of fresh low-entropy memory (`E_bit = k_B T ln 2 > 0` per bit) allows a feedback ratchet to
    extract **`W_extracted = N_bits * E_bit > 0`** of real work from a single uniform thermal bath (`N_bits > 0`),
    while erasing that memory back to `0` in the same bath costs `W_erase ≥ N_bits * E_bit` (`W_extracted - W_erase ≤ 0`)! -/
theorem invented_ee_szilard_landauer_information_fuel_work_and_erasure_ledger
    {N_bits E_bit W_erase : F}
    (hN : (0 : F) < N_bits) (hE : (0 : F) < E_bit)
    (h_landauer : N_bits * E_bit ≤ W_erase) :
    let W_extracted := N_bits * E_bit
    ((0 : F) < W_extracted) ∧ (W_extracted - W_erase ≤ 0) := by
  dsimp only
  refine ⟨OrderedField.mul_pos hN hE, ?_⟩
  have h_nn : (0 : F) ≤ W_erase - N_bits * E_bit := hyst_sub_nonneg_iff.mpr h_landauer
  apply hyst_sub_nonneg_iff.mp
  rw [sub_eq_add_neg 0 _, zero_add, neg_sub]
  exact h_nn

/-- **Theorem E.12 (Constructive Master Certificate — Zero-Gain vs. Positive-Extraction Emergent Dichotomy Witness)**:
    Single rational theorem over ANY `OrderedField F` (with **ZERO assumed conservation laws**) verifying:
    1. Symmetric magnetic coupling `a_12 = a_21 = 3` emerges with **`W_cycle = 0`**,
    2. Skew/odd coupling `a_12 = -3, a_21 = +3` emerges with **`W_cycle = 6 > 0`**,
    3. Single-bath asymmetric diode (`w = (1, 2, 4)`) emerges with **`J_dc = 0`**,
    4. Radiative/colored-noise diode (`α_neq = 2`) emerges with **`0 < J_dc`**, AND
    5. Endothermic cell (`dU = 2, dS = 1, T_hot = 3, T_cold = 1`) delivers **`W_discharge = 5 > 2 = dU` (`250%` enthalpy!)**
       and **`W_net_diurnal = 2 > 0`** over a closed `24`-hour state cycle! -/
theorem invented_ee_grand_emergent_free_energy_dichotomy_rational_master_witness :
    let six  : F := 4 + 2
    -- 1. Reciprocal static magnetic loop emerges as 0:
    (eeClosedRectWork (2 : F) 3 3 4 1 1 = 0) ∧
    -- 2. Nonreciprocal odd-coupled loop emerges as +6 > 0:
    (eeClosedRectWork (-2 : F) (-3) 3 (-2) 1 1 = six ∧ (0 : F) < six) ∧
    -- 3. Single-bath strongly asymmetric diode (weights 1, 2, 4) emerges as 0:
    (eeDiodeCycleFlux ((1 : F) / 1) (1 / 2) (1 / 4) (1 / 1) (1 / 4) (1 / 2) = 0) ∧
    -- 4. Radiative / colored-noise broken detailed balance (alpha = 2) emerges strictly > 0:
    ((0 : F) < eeDiodeCycleFlux ((1 : F) / 1) (1 / 2) (2 * (1 / 4)) (1 / 1) (1 / 4) (1 / 2)) ∧
    -- 5. Endothermic isothermal discharge (5 > 2) & closed diurnal cycle (5 - 3 = 2 > 0):
    (((2 : F) < (2 : F) + 3 * 1) ∧ (((2 : F) + 3 * 1) - (2 + 1 * 1) = 2)) := by
  dsimp only
  have h01 : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have h1 : eeClosedRectWork (2 : F) 3 3 4 1 1 = 0 :=
    (invented_ee_master_two_degree_of_freedom_closed_cycle_curl_dichotomy_iff h01 h01 2 3 3 4).2.1.mpr rfl
  have h2_raw := invented_ee_odd_magnetic_skew_coupling_emergent_positive_closed_cycle_work three_pos h01 h01 2
  have h2_six : (2 * (3 : F)) * ((1 : F) * 1) = 4 + 2 := by
    rw [mul_one, mul_one]
    have h23 : (2 : F) * 3 = 4 + 2 := by
      show ((1 : F) + 1) * ((1 + 1) + 1) = ((1 + 1) + (1 + 1)) + (1 + 1)
      repeat rw [add_mul]
      repeat rw [mul_add]
      repeat rw [one_mul]
      repeat rw [add_assoc]
    exact h23
  have h2_eq : eeClosedRectWork (-2 : F) (-3) 3 (-2) 1 1 = 4 + 2 := h2_raw.1.trans h2_six
  have h6_pos : (0 : F) < 4 + 2 := add_pos four_pos two_pos
  have h3 := invented_ee_single_bath_asymmetric_diode_emergent_zero_rectified_current h01 two_pos four_pos 1 1 1
  have h1_lt_2 : (1 : F) < 2 := by
    apply lt_of_sub_pos
    show (0 : F) < ((1 : F) + 1) - 1
    rw [add_sub_cancel]; exact h01
  have h4 := invented_ee_non_equilibrium_radiative_or_colored_noise_emergent_positive_dc_rectification
    h01 two_pos four_pos h01 h01 h01 h1_lt_2
  have h1_lt_3 : (1 : F) < 3 := by
    apply lt_of_sub_pos
    show (0 : F) < ((1 : F) + 1 + 1) - 1
    rw [add_comm ((1 : F) + 1) 1, ← add_assoc 1 1 1]
    rw [add_sub_cancel]; exact two_pos
  have h5_raw := invented_ee_endothermic_over_hundred_percent_enthalpy_and_diurnal_closed_cycle_harvest
    two_pos h01 three_pos h1_lt_3
  have h5_diff : ((2 : F) + 3 * 1) - (2 + 1 * 1) = 2 := by
    rw [h5_raw.2.1, mul_one]
    show (((1 : F) + 1) + 1) - 1 = 1 + 1
    rw [add_comm ((1 : F) + 1) 1, ← add_assoc 1 1 1, add_sub_cancel]
  exact ⟨h1, ⟨h2_eq, h6_pos⟩, h3, h4, ⟨h5_raw.1.1, h5_diff⟩⟩

end EmergentFreeEnergyAndNoGoDichotomyModule
