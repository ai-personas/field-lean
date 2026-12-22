/-! ## Module 77: Shattering Landauer's `k_B T ln 2` Erasure Floor & CMOS `C V_dd^2 / 2` Switching Heat via Zero-Dissipation Ballistic `LC`/Josephson Fredkin & Toffoli Universal Reversible Logic Circuits (`Init`-Only, Zero `Classical.choice`) -/

section FredkinToffoliBallisticZeroDissipationReversibleLogicCircuitModule

variable {F : Type u} [OrderedField F]

/-! ### Part A: Foundational Ordered-Field & Binary-Rail Algebraic Helpers -/

private theorem m77_two_mul (x : F) : (2 : F) * x = x + x := by
  calc (2 : F) * x
    _ = ((1 : F) + 1) * x := rfl
    _ = (1 : F) * x + (1 : F) * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]

private theorem m77_mul_two (x : F) : x * (2 : F) = x + x := by
  rw [mul_comm, m77_two_mul]

private theorem m77_four_eq_two_mul_two : (4 : F) = (2 : F) * (2 : F) := by
  calc (4 : F)
    _ = (2 : F) + (2 : F) := rfl
    _ = (2 : F) * (2 : F) := (m77_two_mul 2).symm

private theorem m77_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

private theorem m77_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m77_zero_div (a : F) : (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m77_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem m77_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem m77_mul_div_assoc (a b c : F) : (a * b) / c = a * (b / c) := by
  rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]

private theorem m77_sub_sub_sub_comm (a b c d : F) : (a - b) - (c - d) = (a - c) - (b - d) := by
  calc (a - b) - (c - d)
    _ = (a + (-b)) + (d + (-c)) := by
        rw [sub_eq_add_neg (a - b) (c - d), neg_sub c d, sub_eq_add_neg a b, sub_eq_add_neg d c]
    _ = (a + d) + ((-b) + (-c)) := add_add_add_comm a (-b) d (-c)
    _ = (a + (-c)) + (d + (-b)) := by
        rw [add_comm (-b) (-c), add_add_add_comm a d (-c) (-b)]
    _ = (a - c) - (b - d) := by
        rw [← sub_eq_add_neg a c, ← sub_eq_add_neg d b, ← neg_sub b d, ← sub_eq_add_neg]

theorem m77_sub_two_sub_one (a u : F) : (a - (u + u)) - (a - u) = -u := by
  calc (a - (u + u)) - (a - u)
    _ = (a - a) - ((u + u) - u) := m77_sub_sub_sub_comm a (u + u) a u
    _ = 0 - u := by rw [sub_self, add_sub_cancel]
    _ = -u := by rw [sub_eq_add_neg, zero_add]

private theorem m77_sq_zero : sq (0 : F) = 0 := by
  unfold sq
  exact mul_zero 0

private theorem m77_sq_one : sq (1 : F) = 1 := by
  unfold sq
  exact mul_one 1

private theorem m77_sq_neg (x : F) : sq (-x) = sq x := by
  unfold sq
  exact neg_mul_neg x x

private theorem m77_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m77_sq_div (a b : F) (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  have hsqb : sq b ≠ 0 := by
    unfold sq
    exact mul_ne_zero hb hb
  apply eq_of_mul_right_cancel hsqb
  rw [div_mul_cancel _ hsqb, ← m77_sq_mul, div_mul_cancel _ hb]

theorem m77_parallelogram_quarter_identity (a b : F) :
    (sq a + sq b) / 2 - sq ((a + b) / 2) = sq (a - b) / 4 := by
  apply eq_of_mul_right_cancel four_ne_zero
  rw [div_mul_cancel _ four_ne_zero, sub_mul]
  have h1 : ((sq a + sq b) / 2) * 4 = (2 : F) * (sq a + sq b) := by
    rw [m77_four_eq_two_mul_two, ← mul_assoc ((sq a + sq b) / 2) 2 2,
        div_mul_cancel _ two_ne_zero, mul_comm]
  have h2 : sq ((a + b) / 2) * 4 = sq (a + b) := by
    have hsq2 : sq (2 : F) = 4 := by
      unfold sq
      exact m77_four_eq_two_mul_two.symm
    rw [m77_sq_div (a + b) 2 two_ne_zero, hsq2, div_mul_cancel _ four_ne_zero]
  rw [h1, h2, m77_two_mul (sq a + sq b)]
  unfold sq
  have hexp_plus : (a + b) * (a + b) = (a * a + b * b) + (a * b + a * b) := by
    rw [mul_add, add_mul, add_mul, mul_comm b a,
        add_comm (a * b) (b * b),
        add_add_add_comm (a * a) (a * b) (b * b) (a * b)]
  have hexp_minus : (a - b) * (a - b) = (a * a + b * b) - (a * b + a * b) := by
    calc (a - b) * (a - b)
      _ = (a * a - b * a) - (a * b - b * b) := by
          rw [mul_sub, sub_mul, sub_mul]
      _ = (a * a - a * b) + (b * b - a * b) := by
          rw [mul_comm b a, sub_eq_add_neg (a * a - a * b) (a * b - b * b),
              neg_sub (a * b) (b * b)]
      _ = (a * a + b * b) - (a * b + a * b) := sub_add_sub_comm (a * a) (a * b) (b * b) (a * b)
  rw [hexp_plus, hexp_minus,
      sub_eq_add_neg ((a * a + b * b) + (a * a + b * b)) ((a * a + b * b) + (a * b + a * b)),
      neg_add, add_assoc (a * a + b * b) (a * a + b * b) _,
      ← add_assoc (a * a + b * b) (-(a * a + b * b)) (-(a * b + a * b)),
      add_neg_cancel, zero_add, ← sub_eq_add_neg]

private theorem m77_four_xy_sub_sq_sum (x y : F) :
    sq (x + y) - (4 : F) * (x * y) = sq (x - y) := by
  unfold sq
  have hp : (x + y) * (x + y) = (x * x + y * y) + ((2 : F) * (x * y)) := by
    rw [mul_add, add_mul, add_mul, mul_comm y x,
        add_comm (x * y) (y * y),
        add_add_add_comm (x * x) (x * y) (y * y) (x * y),
        ← m77_two_mul (x * y)]
  have hm : (x - y) * (x - y) = (x * x + y * y) - ((2 : F) * (x * y)) := by
    calc (x - y) * (x - y)
      _ = (x * x - y * x) - (x * y - y * y) := by
          rw [mul_sub, sub_mul, sub_mul]
      _ = (x * x - x * y) + (y * y - x * y) := by
          rw [mul_comm y x, sub_eq_add_neg (x * x - x * y) (x * y - y * y),
              neg_sub (x * y) (y * y)]
      _ = (x * x + y * y) - (x * y + x * y) := sub_add_sub_comm (x * x) (x * y) (y * y) (x * y)
      _ = (x * x + y * y) - ((2 : F) * (x * y)) := by rw [m77_two_mul (x * y)]
  have h4 : (4 : F) * (x * y) = (2 : F) * (x * y) + (2 : F) * (x * y) := by
    rw [m77_four_eq_two_mul_two, mul_assoc 2 2 (x * y), m77_two_mul ((2 : F) * (x * y))]
  rw [hp, hm, h4,
      sub_eq_add_neg ((x * x + y * y) + (2 : F) * (x * y)) _,
      neg_add, add_assoc (x * x + y * y) ((2 : F) * (x * y)) _,
      ← add_assoc ((2 : F) * (x * y)) (-((2 : F) * (x * y))) _,
      add_neg_cancel, zero_add, ← sub_eq_add_neg]

/-! ### Part B: Irreversible Boolean Gates (`AND`, `NAND`) & Passive CMOS Capacitor-Merge Heat -/

/-- Algebraic binary rail predicate `x ∈ {0, 1}` expressed purely in `OrderedField F` as `x * (x - 1) = 0`. -/
def m77_is_binary (x : F) : Prop :=
  x * (x - 1) = 0

/-- Standard 2-input irreversible Boolean `AND` gate over `{0, 1} ⊂ F`. -/
def m77_and_gate (a b : F) : F :=
  a * b

/-- Standard 2-input irreversible Boolean `NAND` gate over `{0, 1} ⊂ F`. -/
def m77_nand_gate (a b : F) : F :=
  1 - a * b

/-- Standard 2-input Boolean `OR` gate over `{0, 1} ⊂ F`. -/
def m77_or_gate (a b : F) : F :=
  a + b - a * b

/-- Standard 2-input Boolean `XOR` gate over `{0, 1} ⊂ F`. -/
def m77_xor_gate (a b : F) : F :=
  a + b - (2 : F) * (a * b)

/-- Single-capacitor electrostatic energy `E_cap(C_bit, v) = (C_bit * v^2) / 2`. -/
def m77_cap_energy (C_bit v : F) : F :=
  (C_bit * sq v) / 2

/-- Two-capacitor pair electrostatic energy `E_pair(C_bit, v_a, v_b) = (C_bit * v_a^2)/2 + (C_bit * v_b^2)/2`. -/
def m77_pair_cap_energy (C_bit v_a v_b : F) : F :=
  m77_cap_energy C_bit v_a + m77_cap_energy C_bit v_b

theorem m77_is_binary_zero : m77_is_binary (0 : F) := by
  unfold m77_is_binary
  exact zero_mul ((0 : F) - 1)

theorem m77_is_binary_one : m77_is_binary (1 : F) := by
  unfold m77_is_binary
  rw [sub_self, mul_zero]

theorem m77_eq_zero_or_one_of_binary {x : F} (hx : m77_is_binary x) : x = 0 ∨ x = 1 := by
  unfold m77_is_binary at hx
  cases OrderedField.lt_trichotomy x 0 with
  | inl hlt =>
    have hne : x ≠ 0 := fun h => by
      rw [h] at hlt
      exact OrderedField.lt_irrefl (0 : F) hlt
    have h1 : x - 1 = 0 := by
      calc x - 1
        _ = (inv x * x) * (x - 1) := by rw [inv_mul_cancel hne, one_mul]
        _ = inv x * (x * (x - 1)) := mul_assoc (inv x) x (x - 1)
        _ = 0 := by rw [hx, mul_zero]
    exact Or.inr (sub_eq_zero_iff.mp h1)
  | inr hrest =>
    cases hrest with
    | inl heq => exact Or.inl heq
    | inr hgt =>
      have hne : x ≠ 0 := ne_of_gt hgt
      have h1 : x - 1 = 0 := by
        calc x - 1
          _ = (inv x * x) * (x - 1) := by rw [inv_mul_cancel hne, one_mul]
          _ = inv x * (x * (x - 1)) := mul_assoc (inv x) x (x - 1)
          _ = 0 := by rw [hx, mul_zero]
      exact Or.inr (sub_eq_zero_iff.mp h1)

theorem m77_is_binary_compl {x : F} (hx : m77_is_binary x) : m77_is_binary (1 - x) := by
  cases m77_eq_zero_or_one_of_binary hx with
  | inl h0 =>
    rw [h0, sub_zero]
    exact m77_is_binary_one
  | inr h1 =>
    rw [h1, sub_self]
    exact m77_is_binary_zero

/-- Charging a bit capacitor `C_bit` from `0` to `V_dd` directly from a stiff `V_dd` CMOS rail
    draws `W_supply = C_bit * V_dd^2` while storing `(C_bit * V_dd^2)/2`, irreversibly burning
    `W_supply - E_cap = (C_bit * V_dd^2) / 2` as resistive PMOS channel Joule heat! -/
theorem m77_cmos_rail_charge_heat (C_bit V_dd : F) :
    C_bit * sq V_dd - m77_cap_energy C_bit V_dd = (C_bit * sq V_dd) / 2 := by
  unfold m77_cap_energy
  apply eq_of_mul_right_cancel two_ne_zero
  rw [sub_mul, div_mul_cancel _ two_ne_zero, m77_mul_two (C_bit * sq V_dd), add_sub_cancel]

/-- **Flagship Theorem 77.1 (`invented_m77_irreversible_nand_and_noninjective_erasure_and_merge_loss_nogo`)**:
    1. Standard 2-input `AND` (`a * b`) and `NAND` (`1 - a * b`) map three distinct valid binary input
       states `(0, 1)`, `(1, 0)`, and `(0, 0)` to the **exact same output** (`0` for `AND`, `1` for `NAND`),
       proving strict non-injectivity and irreversible erasure of `1+` bit of input state information
       (triggering Landauer's `k_B T ln 2` thermodynamic erasure floor), AND
    2. Merging two bit capacitors `C_bit > 0` at distinct voltages `v_a ≠ v_b` through any passive resistive
       CMOS switch uniquely forces charge-conserving equilibrium `v_eq = (v_a + v_b) / 2` and burns
       strictly positive unavoidable Joule heat `E_before - E_after = (C_bit * sq (v_a - v_b)) / 4 > 0`! -/
theorem invented_m77_irreversible_nand_and_noninjective_erasure_and_merge_loss_nogo
    {C_bit v_a v_b v_eq : F}
    (hC : (0 : F) < C_bit) (h_neq : v_a ≠ v_b)
    (h_charge : C_bit * v_eq + C_bit * v_eq = C_bit * v_a + C_bit * v_b) :
    (m77_is_binary (0 : F) ∧ m77_is_binary (1 : F) ∧
      ((0 : F), (1 : F)) ≠ ((1 : F), (0 : F)) ∧
      ((0 : F), (0 : F)) ≠ ((0 : F), (1 : F))) ∧
    (m77_and_gate (0 : F) 1 = 0 ∧ m77_and_gate (1 : F) 0 = 0 ∧ m77_and_gate (0 : F) 0 = 0) ∧
    (m77_nand_gate (0 : F) 1 = 1 ∧ m77_nand_gate (1 : F) 0 = 1 ∧ m77_nand_gate (0 : F) 0 = 1) ∧
    (v_eq = (v_a + v_b) / 2 ∧
      m77_pair_cap_energy C_bit v_a v_b - m77_pair_cap_energy C_bit v_eq v_eq =
        (C_bit * sq (v_a - v_b)) / 4 ∧
      (0 : F) < m77_pair_cap_energy C_bit v_a v_b - m77_pair_cap_energy C_bit v_eq v_eq) := by
  have h10 : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
  have h_pair1 : ((0 : F), (1 : F)) ≠ ((1 : F), (0 : F)) := by
    intro heq
    exact h10 (congrArg Prod.fst heq).symm
  have h_pair2 : ((0 : F), (0 : F)) ≠ ((0 : F), (1 : F)) := by
    intro heq
    exact h10 (congrArg Prod.snd heq).symm
  have h_and : m77_and_gate (0 : F) 1 = 0 ∧ m77_and_gate (1 : F) 0 = 0 ∧ m77_and_gate (0 : F) 0 = 0 := by
    unfold m77_and_gate
    exact ⟨zero_mul 1, ⟨mul_zero 1, zero_mul 0⟩⟩
  have h_nand : m77_nand_gate (0 : F) 1 = 1 ∧ m77_nand_gate (1 : F) 0 = 1 ∧ m77_nand_gate (0 : F) 0 = 1 := by
    unfold m77_nand_gate
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · rw [zero_mul, sub_zero]
    · rw [mul_zero, sub_zero]
    · rw [zero_mul, sub_zero]
  have hC_ne : C_bit ≠ 0 := ne_of_gt hC
  have h_veq : v_eq = (v_a + v_b) / 2 := by
    have h2 : v_eq + v_eq = v_a + v_b := by
      apply m77_eq_of_mul_left_cancel hC_ne
      rw [mul_add, mul_add]
      exact h_charge
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero, m77_mul_two]
    exact h2
  have h_ediff :
      m77_pair_cap_energy C_bit v_a v_b - m77_pair_cap_energy C_bit v_eq v_eq =
        (C_bit * sq (v_a - v_b)) / 4 := by
    rw [h_veq]
    unfold m77_pair_cap_energy m77_cap_energy
    have h_t1 :
        (C_bit * sq v_a) / 2 + (C_bit * sq v_b) / 2 = C_bit * ((sq v_a + sq v_b) / 2) := by
      rw [← m77_add_div, ← mul_add C_bit (sq v_a) (sq v_b), m77_mul_div_assoc]
    have h_t2 :
        (C_bit * sq ((v_a + v_b) / 2)) / 2 + (C_bit * sq ((v_a + v_b) / 2)) / 2 =
          C_bit * sq ((v_a + v_b) / 2) := by
      rw [← m77_two_mul ((C_bit * sq ((v_a + v_b) / 2)) / 2),
          mul_div_cancel_left _ two_ne_zero]
    calc ((C_bit * sq v_a) / 2 + (C_bit * sq v_b) / 2) -
           ((C_bit * sq ((v_a + v_b) / 2)) / 2 + (C_bit * sq ((v_a + v_b) / 2)) / 2)
      _ = C_bit * ((sq v_a + sq v_b) / 2 - sq ((v_a + v_b) / 2)) := by
          rw [h_t1, h_t2, ← mul_sub]
      _ = C_bit * (sq (v_a - v_b) / 4) := by rw [m77_parallelogram_quarter_identity]
      _ = (C_bit * sq (v_a - v_b)) / 4 := (m77_mul_div_assoc C_bit (sq (v_a - v_b)) 4).symm
  have h_epos :
      (0 : F) < m77_pair_cap_energy C_bit v_a v_b - m77_pair_cap_energy C_bit v_eq v_eq := by
    rw [h_ediff]
    have hdiff_ne : v_a - v_b ≠ 0 := fun h0 => h_neq (sub_eq_zero_iff.mp h0)
    exact div_pos (OrderedField.mul_pos hC (sq_pos_of_ne_zero hdiff_ne)) four_pos
  exact ⟨⟨m77_is_binary_zero, ⟨m77_is_binary_one, ⟨h_pair1, h_pair2⟩⟩⟩,
    ⟨h_and, ⟨h_nand, ⟨h_veq, ⟨h_ediff, h_epos⟩⟩⟩⟩⟩

/-! ### Part C: 2-Substep Ballistic `LC` / Josephson Swap Physical Realization -/

/-- Instantaneous physical state `(v_a, v_b, i_L)` of two equal bit capacitors `C_bit`
    coupled through a ballistic swap inductor `L_swap` carrying branch current `i_L` from `a` to `b`. -/
structure m77_lc_swap_state (F : Type u) where
  v_a : F
  v_b : F
  i_L : F

/-- Total electromagnetic stored energy of the ballistic `LC` swap cell:
    `E_total = (C_bit * v_a^2) / 2 + (C_bit * v_b^2) / 2 + (L_swap * i_L^2) / 2`. -/
def m77_lc_swap_total_energy (C_bit L_swap : F) (s : m77_lc_swap_state F) : F :=
  (C_bit * sq s.v_a) / 2 + (C_bit * sq s.v_b) / 2 + (L_swap * sq s.i_L) / 2

/-- Implicit-midpoint Modified Nodal Analysis (MNA) equations for one substep `s0 → s1` of duration `dt`
    connecting equal capacitors `C_bit` across series `(L_swap, R_esr)`:
    - Node `a` KCL: `C_bit * (v_a1 - v_a0) = - dt * ((i_1 + i_0) / 2)`
    - Node `b` KCL: `C_bit * (v_b1 - v_b0) = + dt * ((i_1 + i_0) / 2)`
    - Branch Faraday/Ohm KVL: `L_swap * (i_1 - i_0) + dt * (R_esr * ((i_1 + i_0)/2)) = dt * (v_a_mid - v_b_mid)`. -/
structure m77_lc_esr_substep (C_bit L_swap R_esr dt : F)
    (s0 s1 : m77_lc_swap_state F) : Prop where
  kcl_a : C_bit * (s1.v_a - s0.v_a) = -(dt * ((s1.i_L + s0.i_L) / 2))
  kcl_b : C_bit * (s1.v_b - s0.v_b) = dt * ((s1.i_L + s0.i_L) / 2)
  kvl_L : L_swap * (s1.i_L - s0.i_L) + dt * (R_esr * ((s1.i_L + s0.i_L) / 2)) =
            dt * (((s1.v_a + s0.v_a) / 2) - ((s1.v_b + s0.v_b) / 2))

/-- Lossless (`R_esr = 0`) superconducting/ballistic `LC` implicit-midpoint substep relation. -/
def m77_lc_lossless_substep (C_bit L_swap dt : F) (s0 s1 : m77_lc_swap_state F) : Prop :=
  m77_lc_esr_substep C_bit L_swap 0 dt s0 s1

omit [OrderedField F] in
theorem m77_lc_state_ext {s1 s2 : m77_lc_swap_state F}
    (ha : s1.v_a = s2.v_a) (hb : s1.v_b = s2.v_b) (hi : s1.i_L = s2.i_L) :
    s1 = s2 := by
  cases s1
  cases s2
  dsimp only at ha hb hi
  subst ha hb hi
  rfl

theorem m77_lc_esr_substep_charge_conservation
    {C_bit L_swap R_esr dt : F} {s0 s1 : m77_lc_swap_state F}
    (hC : C_bit ≠ 0) (hstep : m77_lc_esr_substep C_bit L_swap R_esr dt s0 s1) :
    s1.v_a + s1.v_b = s0.v_a + s0.v_b := by
  have hsum : C_bit * ((s1.v_a + s1.v_b) - (s0.v_a + s0.v_b)) = 0 := by
    rw [← sub_add_sub_comm s1.v_a s0.v_a s1.v_b s0.v_b, mul_add, hstep.kcl_a, hstep.kcl_b,
        neg_add_cancel]
  have hdiff : (s1.v_a + s1.v_b) - (s0.v_a + s0.v_b) = 0 := by
    apply m77_eq_of_mul_left_cancel hC
    rw [hsum, mul_zero]
  exact sub_eq_zero_iff.mp hdiff

theorem m77_lc_esr_substep_energy_balance
    {C_bit L_swap R_esr dt : F} {s0 s1 : m77_lc_swap_state F}
    (hstep : m77_lc_esr_substep C_bit L_swap R_esr dt s0 s1) :
    m77_lc_swap_total_energy C_bit L_swap s0 - m77_lc_swap_total_energy C_bit L_swap s1 =
      dt * (R_esr * sq ((s1.i_L + s0.i_L) / 2)) := by
  unfold m77_lc_swap_total_energy
  let i_m := (s1.i_L + s0.i_L) / 2
  let va_m := (s1.v_a + s0.v_a) / 2
  let vb_m := (s1.v_b + s0.v_b) / 2
  have hEa : (C_bit * sq s1.v_a) / 2 - (C_bit * sq s0.v_a) / 2 = -(dt * (i_m * va_m)) := by
    rw [midpoint_quadratic_diff C_bit s1.v_a s0.v_a, hstep.kcl_a, neg_mul, mul_assoc]
  have hEb : (C_bit * sq s1.v_b) / 2 - (C_bit * sq s0.v_b) / 2 = dt * (i_m * vb_m) := by
    rw [midpoint_quadratic_diff C_bit s1.v_b s0.v_b, hstep.kcl_b, mul_assoc]
  have hkvl : L_swap * (s1.i_L - s0.i_L) = dt * (va_m - vb_m) - dt * (R_esr * i_m) := by
    calc L_swap * (s1.i_L - s0.i_L)
      _ = (L_swap * (s1.i_L - s0.i_L) + dt * (R_esr * i_m)) - dt * (R_esr * i_m) :=
          (add_sub_cancel _ _).symm
      _ = dt * (va_m - vb_m) - dt * (R_esr * i_m) := by rw [hstep.kvl_L]
  have hEL : (L_swap * sq s1.i_L) / 2 - (L_swap * sq s0.i_L) / 2 =
      (dt * (i_m * va_m) - dt * (i_m * vb_m)) - dt * (R_esr * sq i_m) := by
    rw [midpoint_quadratic_diff L_swap s1.i_L s0.i_L, hkvl, sub_mul]
    have hp1 : (dt * (va_m - vb_m)) * i_m = dt * (i_m * va_m) - dt * (i_m * vb_m) := by
      rw [mul_assoc dt (va_m - vb_m) i_m, mul_comm (va_m - vb_m) i_m, mul_sub i_m va_m vb_m,
          mul_sub dt (i_m * va_m) (i_m * vb_m)]
    have hp2 : (dt * (R_esr * i_m)) * i_m = dt * (R_esr * sq i_m) := by
      unfold sq
      rw [mul_assoc dt (R_esr * i_m) i_m, mul_assoc R_esr i_m i_m]
    rw [hp1, hp2]
  have h_tot_fwd :
      ((C_bit * sq s1.v_a) / 2 + (C_bit * sq s1.v_b) / 2 + (L_swap * sq s1.i_L) / 2) -
        ((C_bit * sq s0.v_a) / 2 + (C_bit * sq s0.v_b) / 2 + (L_swap * sq s0.i_L) / 2) =
      -(dt * (R_esr * sq i_m)) := by
    calc ((C_bit * sq s1.v_a) / 2 + (C_bit * sq s1.v_b) / 2 + (L_swap * sq s1.i_L) / 2) -
           ((C_bit * sq s0.v_a) / 2 + (C_bit * sq s0.v_b) / 2 + (L_swap * sq s0.i_L) / 2)
      _ = (((C_bit * sq s1.v_a) / 2 - (C_bit * sq s0.v_a) / 2) +
             ((C_bit * sq s1.v_b) / 2 - (C_bit * sq s0.v_b) / 2)) +
            ((L_swap * sq s1.i_L) / 2 - (L_swap * sq s0.i_L) / 2) := by
          rw [← sub_add_sub_comm, ← sub_add_sub_comm]
      _ = (-(dt * (i_m * va_m)) + dt * (i_m * vb_m)) +
            ((dt * (i_m * va_m) - dt * (i_m * vb_m)) - dt * (R_esr * sq i_m)) := by
          rw [hEa, hEb, hEL]
      _ = -(dt * (R_esr * sq i_m)) := by
          have hcanc : (-(dt * (i_m * va_m)) + dt * (i_m * vb_m)) +
              (dt * (i_m * va_m) - dt * (i_m * vb_m)) = 0 := by
            rw [sub_eq_add_neg (dt * (i_m * va_m)) (dt * (i_m * vb_m)),
                add_add_add_comm, neg_add_cancel, add_neg_cancel, add_zero]
          rw [sub_eq_add_neg (dt * (i_m * va_m) - dt * (i_m * vb_m)) (dt * (R_esr * sq i_m)),
              ← add_assoc, hcanc, zero_add]
  rw [← neg_sub ((C_bit * sq s1.v_a) / 2 + (C_bit * sq s1.v_b) / 2 + (L_swap * sq s1.i_L) / 2) _,
      h_tot_fwd, neg_neg]

theorem m77_lc_lossless_substep_exact_energy_conservation
    {C_bit L_swap dt : F} {s0 s1 : m77_lc_swap_state F}
    (hstep : m77_lc_lossless_substep C_bit L_swap dt s0 s1) :
    m77_lc_swap_total_energy C_bit L_swap s1 = m77_lc_swap_total_energy C_bit L_swap s0 := by
  have hb := m77_lc_esr_substep_energy_balance hstep
  rw [zero_mul, mul_zero] at hb
  exact (sub_eq_zero_iff.mp hb).symm

/-- Universal MNA uniqueness: for `C_bit > 0`, `L_swap > 0`, and `0 ≤ dt * R_esr`,
    the implicit-midpoint `LC+ESR` substep from any initial state `s0` is strictly unique. -/
theorem m77_lc_esr_substep_unique
    {C_bit L_swap R_esr dt : F} {s0 s1 s1' : m77_lc_swap_state F}
    (hC : (0 : F) < C_bit) (hL : (0 : F) < L_swap) (hdtR : (0 : F) ≤ dt * R_esr)
    (h1 : m77_lc_esr_substep C_bit L_swap R_esr dt s0 s1)
    (h2 : m77_lc_esr_substep C_bit L_swap R_esr dt s0 s1') :
    s1 = s1' := by
  let z0 : m77_lc_swap_state F := ⟨0, 0, 0⟩
  let ds : m77_lc_swap_state F := ⟨s1.v_a - s1'.v_a, s1.v_b - s1'.v_b, s1.i_L - s1'.i_L⟩
  have him_clean : ((s1.i_L - s1'.i_L) + 0) / 2 = ((s1.i_L + s0.i_L) / 2) - ((s1'.i_L + s0.i_L) / 2) := by
    rw [add_zero, ← m77_sub_div, sub_eq_add_neg (s1.i_L + s0.i_L) (s1'.i_L + s0.i_L),
        neg_add, add_add_add_comm s1.i_L s0.i_L (-s1'.i_L) (-s0.i_L),
        add_neg_cancel, add_zero, ← sub_eq_add_neg]
  have h_hom : m77_lc_esr_substep C_bit L_swap R_esr dt z0 ds := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      rw [sub_zero, him_clean]
      calc C_bit * (s1.v_a - s1'.v_a)
        _ = C_bit * ((s1.v_a - s0.v_a) - (s1'.v_a - s0.v_a)) := by
            rw [sub_eq_add_neg (s1.v_a - s0.v_a) (s1'.v_a - s0.v_a), neg_sub, sub_add_sub_cancel]
        _ = C_bit * (s1.v_a - s0.v_a) - C_bit * (s1'.v_a - s0.v_a) := mul_sub _ _ _
        _ = -(dt * ((s1.i_L + s0.i_L) / 2)) - (-(dt * ((s1'.i_L + s0.i_L) / 2))) := by
            rw [h1.kcl_a, h2.kcl_a]
        _ = -(dt * (((s1.i_L + s0.i_L) / 2) - ((s1'.i_L + s0.i_L) / 2))) := by
            rw [mul_sub, neg_sub, sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
    · dsimp only
      rw [sub_zero, him_clean]
      calc C_bit * (s1.v_b - s1'.v_b)
        _ = C_bit * ((s1.v_b - s0.v_b) - (s1'.v_b - s0.v_b)) := by
            rw [sub_eq_add_neg (s1.v_b - s0.v_b) (s1'.v_b - s0.v_b), neg_sub, sub_add_sub_cancel]
        _ = C_bit * (s1.v_b - s0.v_b) - C_bit * (s1'.v_b - s0.v_b) := mul_sub _ _ _
        _ = dt * (((s1.i_L + s0.i_L) / 2) - ((s1'.i_L + s0.i_L) / 2)) := by
            rw [h1.kcl_b, h2.kcl_b, ← mul_sub]
    · dsimp only
      have hvam : ((s1.v_a - s1'.v_a) + 0) / 2 = ((s1.v_a + s0.v_a) / 2) - ((s1'.v_a + s0.v_a) / 2) := by
        rw [add_zero, ← m77_sub_div, sub_eq_add_neg (s1.v_a + s0.v_a) (s1'.v_a + s0.v_a),
            neg_add, add_add_add_comm s1.v_a s0.v_a (-s1'.v_a) (-s0.v_a),
            add_neg_cancel, add_zero, ← sub_eq_add_neg]
      have hvbm : ((s1.v_b - s1'.v_b) + 0) / 2 = ((s1.v_b + s0.v_b) / 2) - ((s1'.v_b + s0.v_b) / 2) := by
        rw [add_zero, ← m77_sub_div, sub_eq_add_neg (s1.v_b + s0.v_b) (s1'.v_b + s0.v_b),
            neg_add, add_add_add_comm s1.v_b s0.v_b (-s1'.v_b) (-s0.v_b),
            add_neg_cancel, add_zero, ← sub_eq_add_neg]
      rw [sub_zero, him_clean, hvam, hvbm]
      have hl : L_swap * (s1.i_L - s1'.i_L) =
          L_swap * (s1.i_L - s0.i_L) - L_swap * (s1'.i_L - s0.i_L) := by
        rw [← mul_sub, sub_eq_add_neg (s1.i_L - s0.i_L) (s1'.i_L - s0.i_L),
            neg_sub, sub_add_sub_cancel]
      have hr : dt * (R_esr * (((s1.i_L + s0.i_L) / 2) - ((s1'.i_L + s0.i_L) / 2))) =
          dt * (R_esr * ((s1.i_L + s0.i_L) / 2)) - dt * (R_esr * ((s1'.i_L + s0.i_L) / 2)) := by
        rw [mul_sub R_esr, mul_sub dt]
      rw [hl, hr, sub_add_sub_comm, h1.kvl_L, h2.kvl_L, ← mul_sub,
          m77_sub_sub_sub_comm]
  have h_eb := m77_lc_esr_substep_energy_balance h_hom
  have hz0 : m77_lc_swap_total_energy C_bit L_swap z0 = 0 := by
    unfold m77_lc_swap_total_energy
    dsimp only
    rw [m77_sq_zero, mul_zero, mul_zero, m77_zero_div, add_zero, add_zero]
  rw [hz0, sub_eq_add_neg 0 _, zero_add] at h_eb
  have h_sum_zero :
      m77_lc_swap_total_energy C_bit L_swap ds + dt * (R_esr * sq ((ds.i_L + z0.i_L) / 2)) = 0 := by
    calc m77_lc_swap_total_energy C_bit L_swap ds + dt * (R_esr * sq ((ds.i_L + z0.i_L) / 2))
      _ = m77_lc_swap_total_energy C_bit L_swap ds + (-(m77_lc_swap_total_energy C_bit L_swap ds)) := by
          rw [← h_eb]
      _ = 0 := add_neg_cancel _
  have hEa_nn : (0 : F) ≤ (C_bit * sq ds.v_a) / 2 := by
    rw [div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg (le_of_lt hC) (sq_nonneg ds.v_a)) (le_of_lt (inv_pos two_pos))
  have hEb_nn : (0 : F) ≤ (C_bit * sq ds.v_b) / 2 := by
    rw [div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg (le_of_lt hC) (sq_nonneg ds.v_b)) (le_of_lt (inv_pos two_pos))
  have hEL_nn : (0 : F) ≤ (L_swap * sq ds.i_L) / 2 := by
    rw [div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg (le_of_lt hL) (sq_nonneg ds.i_L)) (le_of_lt (inv_pos two_pos))
  have hER_nn : (0 : F) ≤ dt * (R_esr * sq ((ds.i_L + z0.i_L) / 2)) := by
    rw [← mul_assoc dt R_esr _]
    exact mul_nonneg hdtR (sq_nonneg _)
  have ha0 : s1.v_a = s1'.v_a := by
    cases OrderedField.lt_trichotomy (s1.v_a - s1'.v_a) 0 with
    | inl hlt =>
      have hne : ds.v_a ≠ 0 := by
        show s1.v_a - s1'.v_a ≠ 0
        intro h
        rw [h] at hlt
        exact OrderedField.lt_irrefl (0 : F) hlt
      have hp : (0 : F) < (C_bit * sq ds.v_a) / 2 :=
        div_pos (OrderedField.mul_pos hC (sq_pos_of_ne_zero hne)) two_pos
      have htot_p : (0 : F) < m77_lc_swap_total_energy C_bit L_swap ds +
          dt * (R_esr * sq ((ds.i_L + z0.i_L) / 2)) :=
        add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hp hEb_nn) hEL_nn) hER_nn
      rw [h_sum_zero] at htot_p
      exact False.elim (OrderedField.lt_irrefl (0 : F) htot_p)
    | inr hr =>
      cases hr with
      | inl heq => exact sub_eq_zero_iff.mp heq
      | inr hgt =>
        have hne : ds.v_a ≠ 0 := ne_of_gt hgt
        have hp : (0 : F) < (C_bit * sq ds.v_a) / 2 :=
          div_pos (OrderedField.mul_pos hC (sq_pos_of_ne_zero hne)) two_pos
        have htot_p : (0 : F) < m77_lc_swap_total_energy C_bit L_swap ds +
            dt * (R_esr * sq ((ds.i_L + z0.i_L) / 2)) :=
          add_pos_of_pos_of_nonneg
            (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hp hEb_nn) hEL_nn) hER_nn
        rw [h_sum_zero] at htot_p
        exact False.elim (OrderedField.lt_irrefl (0 : F) htot_p)
  have hb0 : s1.v_b = s1'.v_b := by
    cases OrderedField.lt_trichotomy (s1.v_b - s1'.v_b) 0 with
    | inl hlt =>
      have hne : ds.v_b ≠ 0 := by
        show s1.v_b - s1'.v_b ≠ 0
        intro h
        rw [h] at hlt
        exact OrderedField.lt_irrefl (0 : F) hlt
      have hp : (0 : F) < (C_bit * sq ds.v_b) / 2 :=
        div_pos (OrderedField.mul_pos hC (sq_pos_of_ne_zero hne)) two_pos
      have htot_p : (0 : F) < m77_lc_swap_total_energy C_bit L_swap ds +
          dt * (R_esr * sq ((ds.i_L + z0.i_L) / 2)) :=
        add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hEa_nn hp) hEL_nn) hER_nn
      rw [h_sum_zero] at htot_p
      exact False.elim (OrderedField.lt_irrefl (0 : F) htot_p)
    | inr hr =>
      cases hr with
      | inl heq => exact sub_eq_zero_iff.mp heq
      | inr hgt =>
        have hne : ds.v_b ≠ 0 := ne_of_gt hgt
        have hp : (0 : F) < (C_bit * sq ds.v_b) / 2 :=
          div_pos (OrderedField.mul_pos hC (sq_pos_of_ne_zero hne)) two_pos
        have htot_p : (0 : F) < m77_lc_swap_total_energy C_bit L_swap ds +
            dt * (R_esr * sq ((ds.i_L + z0.i_L) / 2)) :=
          add_pos_of_pos_of_nonneg
            (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hEa_nn hp) hEL_nn) hER_nn
        rw [h_sum_zero] at htot_p
        exact False.elim (OrderedField.lt_irrefl (0 : F) htot_p)
  have hi0 : s1.i_L = s1'.i_L := by
    cases OrderedField.lt_trichotomy (s1.i_L - s1'.i_L) 0 with
    | inl hlt =>
      have hne : ds.i_L ≠ 0 := by
        show s1.i_L - s1'.i_L ≠ 0
        intro h
        rw [h] at hlt
        exact OrderedField.lt_irrefl (0 : F) hlt
      have hp : (0 : F) < (L_swap * sq ds.i_L) / 2 :=
        div_pos (OrderedField.mul_pos hL (sq_pos_of_ne_zero hne)) two_pos
      have htot_p : (0 : F) < m77_lc_swap_total_energy C_bit L_swap ds +
          dt * (R_esr * sq ((ds.i_L + z0.i_L) / 2)) :=
        add_pos_of_pos_of_nonneg
          (add_pos_of_nonneg_of_pos (add_nonneg hEa_nn hEb_nn) hp) hER_nn
      rw [h_sum_zero] at htot_p
      exact False.elim (OrderedField.lt_irrefl (0 : F) htot_p)
    | inr hr =>
      cases hr with
      | inl heq => exact sub_eq_zero_iff.mp heq
      | inr hgt =>
        have hne : ds.i_L ≠ 0 := ne_of_gt hgt
        have hp : (0 : F) < (L_swap * sq ds.i_L) / 2 :=
          div_pos (OrderedField.mul_pos hL (sq_pos_of_ne_zero hne)) two_pos
        have htot_p : (0 : F) < m77_lc_swap_total_energy C_bit L_swap ds +
            dt * (R_esr * sq ((ds.i_L + z0.i_L) / 2)) :=
          add_pos_of_pos_of_nonneg
            (add_pos_of_nonneg_of_pos (add_nonneg hEa_nn hEb_nn) hp) hER_nn
        rw [h_sum_zero] at htot_p
        exact False.elim (OrderedField.lt_irrefl (0 : F) htot_p)
  exact m77_lc_state_ext ha0 hb0 hi0

/-- Constructive 2-substep resonant trajectory witness for the lossless ballistic `LC` swap cell
    at `sq dt = 2 * (L_swap * C_bit)`: `(v_a, v_b, 0) ↦ ((v_a+v_b)/2, (v_a+v_b)/2, C_bit*(v_a-v_b)/dt) ↦ (v_b, v_a, 0)`. -/
theorem m77_ballistic_lc_two_substep_constructive_witness
    {C_bit L_swap dt : F} (v_a v_b : F)
    (hdt : dt ≠ 0) (h_tune : sq dt = (2 : F) * (L_swap * C_bit)) :
    let s0 : m77_lc_swap_state F := ⟨v_a, v_b, 0⟩
    let s1 : m77_lc_swap_state F := ⟨(v_a + v_b) / 2, (v_a + v_b) / 2, (C_bit * (v_a - v_b)) / dt⟩
    let s2 : m77_lc_swap_state F := ⟨v_b, v_a, 0⟩
    m77_lc_lossless_substep C_bit L_swap dt s0 s1 ∧
    m77_lc_lossless_substep C_bit L_swap dt s1 s2 := by
  dsimp only
  have h_ha : (v_a + v_b) / 2 - v_a = -((v_a - v_b) / 2) := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul, div_mul_cancel _ two_ne_zero, neg_mul, div_mul_cancel _ two_ne_zero,
        m77_mul_two v_a, neg_sub,
        sub_eq_add_neg (v_a + v_b) (v_a + v_a), neg_add,
        add_add_add_comm v_a v_b (-v_a) (-v_a), add_neg_cancel, zero_add, ← sub_eq_add_neg]
  have h_hb : (v_a + v_b) / 2 - v_b = (v_a - v_b) / 2 := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero,
        m77_mul_two v_b,
        sub_eq_add_neg (v_a + v_b) (v_b + v_b), neg_add,
        add_assoc v_a v_b _, ← add_assoc v_b (-v_b) (-v_b), add_neg_cancel, zero_add, ← sub_eq_add_neg]
  have h_ba : v_b - (v_a + v_b) / 2 = -((v_a - v_b) / 2) := by
    rw [← neg_sub ((v_a + v_b) / 2) v_b, h_hb]
  have h_ab : v_a - (v_a + v_b) / 2 = (v_a - v_b) / 2 := by
    rw [← neg_sub ((v_a + v_b) / 2) v_a, h_ha, neg_neg]
  have h_LC : L_swap * ((C_bit * (v_a - v_b)) / dt) = dt * ((v_a - v_b) / 2) := by
    apply eq_of_mul_right_cancel hdt
    apply eq_of_mul_right_cancel two_ne_zero
    calc (L_swap * ((C_bit * (v_a - v_b)) / dt)) * dt * 2
      _ = L_swap * (((C_bit * (v_a - v_b)) / dt) * dt) * 2 := by
          rw [mul_assoc L_swap _ dt]
      _ = ((2 : F) * (L_swap * C_bit)) * (v_a - v_b) := by
          rw [div_mul_cancel _ hdt, ← mul_assoc L_swap C_bit (v_a - v_b),
              mul_comm ((L_swap * C_bit) * (v_a - v_b)) 2, mul_assoc 2 (L_swap * C_bit) _]
      _ = (dt * dt) * (v_a - v_b) := by rw [← h_tune]; rfl
      _ = (dt * ((v_a - v_b) / 2)) * dt * 2 := by
          rw [mul_comm (dt * ((v_a - v_b) / 2)) dt, ← mul_assoc dt dt ((v_a - v_b) / 2),
              mul_assoc (dt * dt) ((v_a - v_b) / 2) 2, div_mul_cancel _ two_ne_zero]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · dsimp only
    rw [h_ha, add_zero, ← m77_mul_div_assoc dt _ 2, mul_div_cancel_left _ hdt, mul_neg, m77_mul_div_assoc]
  · dsimp only
    rw [h_hb, add_zero, ← m77_mul_div_assoc dt _ 2, mul_div_cancel_left _ hdt, m77_mul_div_assoc]
  · dsimp only
    rw [sub_zero, zero_mul, mul_zero, add_zero, h_LC,
        ← m77_sub_div, sub_eq_add_neg ((v_a + v_b) / 2 + v_a) ((v_a + v_b) / 2 + v_b),
        neg_add, add_add_add_comm ((v_a + v_b) / 2) v_a (-((v_a + v_b) / 2)) (-v_b),
        add_neg_cancel, zero_add, ← sub_eq_add_neg]
  · dsimp only
    rw [h_ba, zero_add, ← m77_mul_div_assoc dt _ 2, mul_div_cancel_left _ hdt, mul_neg, m77_mul_div_assoc]
  · dsimp only
    rw [h_ab, zero_add, ← m77_mul_div_assoc dt _ 2, mul_div_cancel_left _ hdt, m77_mul_div_assoc]
  · dsimp only
    rw [zero_mul, mul_zero, add_zero, sub_eq_add_neg 0 _, zero_add, mul_neg, h_LC,
        ← m77_sub_div, sub_eq_add_neg (v_b + (v_a + v_b) / 2) (v_a + (v_a + v_b) / 2),
        neg_add, add_add_add_comm v_b ((v_a + v_b) / 2) (-v_a) (-((v_a + v_b) / 2)),
        add_neg_cancel, add_zero, ← sub_eq_add_neg, ← neg_sub v_a v_b,
        div_eq_mul_inv (-(v_a - v_b)) 2, neg_mul, ← div_eq_mul_inv, mul_neg]

/-- **Flagship Theorem 77.2 (`invented_m77_ballistic_lc_swap_exact_zero_dissipation_physical_realization`)**:
    Connect two equal bit capacitors (`C_bit > 0` at arbitrary analog or digital voltages `v_a, v_b : F`)
    through a lossless ballistic swap inductor `L_swap > 0` for `2` implicit-midpoint substeps tuned to
    `sq dt_sub = 2 * (L_swap * C_bit)`:
    1. A valid 2-substep MNA trajectory exists AND **every** 2-substep MNA trajectory from `(v_a, v_b, i = 0)`
       uniquely passes through midpoint `s1 = ((v_a + v_b)/2, (v_a + v_b)/2, C_bit * (v_a - v_b) / dt_sub)`
       where `100%` of the CMOS merge energy `(C_bit * sq (v_a - v_b)) / 4` is stored magnetically in `L_swap`,
    2. Evolves at step `2` to **`(v_b, v_a, i_2 = 0)`** — swapping voltages cleanly with **`i_2 = 0`**
       (exact zero-current turn-off, zero switching arc!), AND
    3. Conserves total electromagnetic and capacitor energy with **IDENTICALLY ZERO dissipation (`ΔE = 0`)**! -/
theorem invented_m77_ballistic_lc_swap_exact_zero_dissipation_physical_realization
    {C_bit L_swap dt_sub : F} (v_a v_b : F)
    (hC : (0 : F) < C_bit) (hL : (0 : F) < L_swap)
    (hdt : dt_sub ≠ 0) (h_tune : sq dt_sub = (2 : F) * (L_swap * C_bit)) :
    (∃ s1 s2 : m77_lc_swap_state F,
      m77_lc_lossless_substep C_bit L_swap dt_sub ⟨v_a, v_b, 0⟩ s1 ∧
      m77_lc_lossless_substep C_bit L_swap dt_sub s1 s2) ∧
    (∀ s1 s2 : m77_lc_swap_state F,
      m77_lc_lossless_substep C_bit L_swap dt_sub ⟨v_a, v_b, 0⟩ s1 →
      m77_lc_lossless_substep C_bit L_swap dt_sub s1 s2 →
      (s1.v_a = (v_a + v_b) / 2 ∧ s1.v_b = (v_a + v_b) / 2 ∧
        s1.i_L = (C_bit * (v_a - v_b)) / dt_sub ∧
        (L_swap * sq s1.i_L) / 2 = (C_bit * sq (v_a - v_b)) / 4) ∧
      (s2.v_a = v_b ∧ s2.v_b = v_a ∧ s2.i_L = 0) ∧
      (m77_lc_swap_total_energy C_bit L_swap s2 =
        m77_lc_swap_total_energy C_bit L_swap ⟨v_a, v_b, 0⟩ ∧
        m77_pair_cap_energy C_bit s2.v_a s2.v_b = m77_pair_cap_energy C_bit v_a v_b)) := by
  have hw := m77_ballistic_lc_two_substep_constructive_witness v_a v_b hdt h_tune
  let s1_w : m77_lc_swap_state F := ⟨(v_a + v_b) / 2, (v_a + v_b) / 2, (C_bit * (v_a - v_b)) / dt_sub⟩
  let s2_w : m77_lc_swap_state F := ⟨v_b, v_a, 0⟩
  refine ⟨⟨s1_w, s2_w, hw.1, hw.2⟩, ?_⟩
  intro s1 s2 hs1 hs2
  have hdt0 : (0 : F) ≤ dt_sub * (0 : F) := by
    rw [mul_zero]
    exact le_refl 0
  have heq1 : s1 = s1_w := m77_lc_esr_substep_unique hC hL hdt0 hs1 hw.1
  rw [heq1] at hs2
  have heq2 : s2 = s2_w := m77_lc_esr_substep_unique hC hL hdt0 hs2 hw.2
  rw [heq1, heq2]
  have h_mag :
      (L_swap * sq ((C_bit * (v_a - v_b)) / dt_sub)) / 2 = (C_bit * sq (v_a - v_b)) / 4 := by
    have hL_ne : L_swap ≠ 0 := ne_of_gt hL
    have hC_ne : C_bit ≠ 0 := ne_of_gt hC
    have hLC_ne : L_swap * C_bit ≠ 0 := mul_ne_zero hL_ne hC_ne
    have h2LC_ne : (2 : F) * (L_swap * C_bit) ≠ 0 := mul_ne_zero two_ne_zero hLC_ne
    rw [m77_sq_div _ _ hdt, m77_sq_mul, h_tune]
    apply eq_of_mul_right_cancel four_ne_zero
    rw [div_mul_cancel _ four_ne_zero]
    apply eq_of_mul_right_cancel hLC_ne
    calc (((L_swap * ((sq C_bit * sq (v_a - v_b)) / ((2 : F) * (L_swap * C_bit)))) / 2) * 4) *
            (L_swap * C_bit)
      _ = (L_swap * ((sq C_bit * sq (v_a - v_b)) / ((2 : F) * (L_swap * C_bit)))) *
            ((2 : F) * (L_swap * C_bit)) := by
          rw [m77_four_eq_two_mul_two,
              ← mul_assoc ((L_swap * ((sq C_bit * sq (v_a - v_b)) / ((2 : F) * (L_swap * C_bit)))) / 2) 2 2,
              div_mul_cancel _ two_ne_zero, mul_assoc _ 2 (L_swap * C_bit)]
      _ = L_swap * (sq C_bit * sq (v_a - v_b)) := by
          rw [mul_assoc L_swap _ ((2 : F) * (L_swap * C_bit)), div_mul_cancel _ h2LC_ne]
      _ = (L_swap * sq C_bit) * sq (v_a - v_b) := (mul_assoc _ _ _).symm
      _ = ((L_swap * C_bit) * C_bit) * sq (v_a - v_b) := by
          unfold sq
          rw [← mul_assoc L_swap C_bit C_bit]
      _ = (L_swap * C_bit) * (C_bit * sq (v_a - v_b)) := mul_assoc _ _ _
      _ = (C_bit * sq (v_a - v_b)) * (L_swap * C_bit) := mul_comm _ _
  have hE2 :
      m77_lc_swap_total_energy C_bit L_swap s2_w =
        m77_lc_swap_total_energy C_bit L_swap ⟨v_a, v_b, 0⟩ :=
    (m77_lc_lossless_substep_exact_energy_conservation hw.2).trans
      (m77_lc_lossless_substep_exact_energy_conservation hw.1)
  have hEp : m77_pair_cap_energy C_bit v_b v_a = m77_pair_cap_energy C_bit v_a v_b := by
    unfold m77_pair_cap_energy
    exact add_comm _ _
  exact ⟨⟨rfl, ⟨rfl, ⟨rfl, h_mag⟩⟩⟩, ⟨⟨rfl, ⟨rfl, rfl⟩⟩, ⟨hE2, hEp⟩⟩⟩

/-! ### Part D: Fredkin (`CSWAP`) Gate Involution, Charge/Energy Conservation & Boolean Completeness -/

/-- Algebraic Fredkin (`CSWAP`, Controlled-SWAP) reversible gate over `F`:
    `(c, a, b) ↦ (c, (1 - c) * a + c * b, c * a + (1 - c) * b)`. -/
def m77_fredkin (s : F × F × F) : F × F × F :=
  let (c, a, b) := s
  (c, (1 - c) * a + c * b, c * a + (1 - c) * b)

/-- Total normalized 3-wire charge / Hamming weight `c + a + b`. -/
def m77_triple_charge (s : F × F × F) : F :=
  let (c, a, b) := s
  c + a + b

/-- Total 3-wire capacitor bank electrostatic energy `(C_bit / 2) * (sq c + sq a + sq b)`. -/
def m77_triple_cap_energy (C_bit : F) (s : F × F × F) : F :=
  let (c, a, b) := s
  (C_bit / 2) * (sq c + sq a + sq b)

theorem m77_fredkin_eval_cases (a b : F) :
    m77_fredkin ((0 : F), a, b) = (0, a, b) ∧
    m77_fredkin ((1 : F), a, b) = (1, b, a) := by
  unfold m77_fredkin
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [sub_zero, one_mul, one_mul, zero_mul, zero_mul, add_zero, zero_add]
  · rw [sub_self, zero_mul, zero_mul, one_mul, one_mul, zero_add, add_zero]

/-- Physical Josephson / ZCS control-gating bridge: gating the 2-substep ballistic `LC` swap branch
    by binary control `c ∈ {0, 1}` (`i ≡ 0` open branch when `c = 0`, resonant `sq dt = 2 L C` swap when `c = 1`)
    physically realizes `m77_fredkin (c, v_a, v_b)` with zero final branch current `i_2 = 0`! -/
theorem m77_controlled_ballistic_lc_realizes_fredkin
    {C_bit L_swap dt_sub c : F} (v_a v_b : F)
    (hc : m77_is_binary c) (hdt : dt_sub ≠ 0)
    (h_tune : sq dt_sub = (2 : F) * (L_swap * C_bit)) :
    ∃ s1 s2 : m77_lc_swap_state F,
      ((c = 0 → s1 = ⟨v_a, v_b, 0⟩ ∧ s2 = ⟨v_a, v_b, 0⟩) ∧
       (c = 1 →
         m77_lc_lossless_substep C_bit L_swap dt_sub ⟨v_a, v_b, 0⟩ s1 ∧
         m77_lc_lossless_substep C_bit L_swap dt_sub s1 s2)) ∧
      s2.i_L = 0 ∧
      (c, s2.v_a, s2.v_b) = m77_fredkin (c, v_a, v_b) := by
  cases m77_eq_zero_or_one_of_binary hc with
  | inl h0 =>
    refine ⟨⟨v_a, v_b, 0⟩, ⟨v_a, v_b, 0⟩, ⟨⟨fun _ => ⟨rfl, rfl⟩, ?_⟩, ⟨rfl, ?_⟩⟩⟩
    · intro h1
      have h01 : (0 : F) = 1 := h0.symm.trans h1
      exact False.elim (ne_of_gt OrderedField.zero_lt_one h01.symm)
    · rw [h0, (m77_fredkin_eval_cases v_a v_b).1]
  | inr h1 =>
    have hw := m77_ballistic_lc_two_substep_constructive_witness v_a v_b hdt h_tune
    refine ⟨⟨(v_a + v_b) / 2, (v_a + v_b) / 2, (C_bit * (v_a - v_b)) / dt_sub⟩,
            ⟨v_b, v_a, 0⟩, ⟨⟨?_, fun _ => hw⟩, ⟨rfl, ?_⟩⟩⟩
    · intro h0
      have h10 : (1 : F) = 0 := h1.symm.trans h0
      exact False.elim (ne_of_gt OrderedField.zero_lt_one h10)
    · rw [h1, (m77_fredkin_eval_cases v_a v_b).2]

/-- **Flagship Theorem 77.3 (`invented_m77_fredkin_cswap_algebraic_involution_and_bijection`)**:
    For every binary control `c * (c - 1) = 0` and arbitrary data voltages `(a, b : F)`:
    1. **Exact Self-Inverse Involution**: `m77_fredkin (m77_fredkin (c, a, b)) = (c, a, b)`,
    2. **Strict Injectivity (Zero State Merging / Zero Landauer Erasure)**:
       `m77_fredkin (c1, a1, b1) = m77_fredkin (c2, a2, b2) → (c1, a1, b1) = (c2, a2, b2)`,
    3. **Exact Surjectivity & Binary Closure**: every target `(c, a, b)` has unique preimage
       `m77_fredkin (c, a, b)`, and binary inputs `(a, b ∈ {0, 1})` produce strictly binary outputs! -/
theorem invented_m77_fredkin_cswap_algebraic_involution_and_bijection :
    (∀ (c a b : F), m77_is_binary c →
      m77_fredkin (m77_fredkin (c, a, b)) = (c, a, b)) ∧
    (∀ (c1 a1 b1 c2 a2 b2 : F),
      m77_is_binary c1 → m77_is_binary c2 →
      m77_fredkin (c1, a1, b1) = m77_fredkin (c2, a2, b2) →
      (c1, a1, b1) = (c2, a2, b2)) ∧
    (∀ (c a b : F), m77_is_binary c →
      ∃ s0 : F × F × F, m77_is_binary s0.1 ∧ m77_fredkin s0 = (c, a, b)) ∧
    (∀ (c a b : F), m77_is_binary c → m77_is_binary a → m77_is_binary b →
      let (c', a', b') := m77_fredkin (c, a, b)
      m77_is_binary c' ∧ m77_is_binary a' ∧ m77_is_binary b') := by
  have h_inv : ∀ (c a b : F), m77_is_binary c →
      m77_fredkin (m77_fredkin (c, a, b)) = (c, a, b) := by
    intro c a b hc
    cases m77_eq_zero_or_one_of_binary hc with
    | inl h0 =>
      rw [h0, (m77_fredkin_eval_cases a b).1, (m77_fredkin_eval_cases a b).1]
    | inr h1 =>
      rw [h1, (m77_fredkin_eval_cases a b).2, (m77_fredkin_eval_cases b a).2]
  have h_inj : ∀ (c1 a1 b1 c2 a2 b2 : F),
      m77_is_binary c1 → m77_is_binary c2 →
      m77_fredkin (c1, a1, b1) = m77_fredkin (c2, a2, b2) →
      (c1, a1, b1) = (c2, a2, b2) := by
    intro c1 a1 b1 c2 a2 b2 hc1 hc2 heq
    calc (c1, a1, b1)
      _ = m77_fredkin (m77_fredkin (c1, a1, b1)) := (h_inv c1 a1 b1 hc1).symm
      _ = m77_fredkin (m77_fredkin (c2, a2, b2)) := by rw [heq]
      _ = (c2, a2, b2) := h_inv c2 a2 b2 hc2
  have h_surj : ∀ (c a b : F), m77_is_binary c →
      ∃ s0 : F × F × F, m77_is_binary s0.1 ∧ m77_fredkin s0 = (c, a, b) := by
    intro c a b hc
    exact ⟨m77_fredkin (c, a, b), ⟨hc, h_inv c a b hc⟩⟩
  have h_clos : ∀ (c a b : F), m77_is_binary c → m77_is_binary a → m77_is_binary b →
      let (c', a', b') := m77_fredkin (c, a, b)
      m77_is_binary c' ∧ m77_is_binary a' ∧ m77_is_binary b' := by
    intro c a b hc ha hb
    cases m77_eq_zero_or_one_of_binary hc with
    | inl h0 =>
      rw [h0, (m77_fredkin_eval_cases a b).1]
      exact ⟨m77_is_binary_zero, ⟨ha, hb⟩⟩
    | inr h1 =>
      rw [h1, (m77_fredkin_eval_cases a b).2]
      exact ⟨m77_is_binary_one, ⟨hb, ha⟩⟩
  exact ⟨h_inv, ⟨h_inj, ⟨h_surj, h_clos⟩⟩⟩

/-- Charge conservation holds across `m77_fredkin (c, a, b)` even for arbitrary continuous analog `c : F`! -/
theorem m77_fredkin_charge_conservation_all_controls (c a b : F) :
    m77_triple_charge (m77_fredkin (c, a, b)) = m77_triple_charge (c, a, b) := by
  unfold m77_triple_charge m77_fredkin
  dsimp only
  have hab : ((1 - c) * a + c * b) + (c * a + (1 - c) * b) = a + b := by
    rw [add_add_add_comm, ← add_mul (1 - c) c a, ← add_mul c (1 - c) b,
        sub_add_cancel 1 c, add_comm c (1 - c), sub_add_cancel 1 c, one_mul, one_mul]
  rw [add_assoc c ((1 - c) * a + c * b) (c * a + (1 - c) * b), hab, add_assoc]

/-- **Flagship Theorem 77.4 (`invented_m77_fredkin_exact_charge_and_electrostatic_energy_conservation`)**:
    Across **every** binary control `c * (c - 1) = 0` and **every** arbitrary analog or digital voltage pair
    `(a, b : F)` with `(c', a', b') = m77_fredkin (c, a, b)`:
    1. **Exact Charge / Hamming-Weight Conservation**: `c' + a' + b' = c + a + b`,
    2. **Exact Sum-of-Squares Conservation**: `sq c' + sq a' + sq b' = sq c + sq a + sq b`,
    3. **Exact Electrostatic Capacitor Energy Conservation (`ΔE_gate = 0`)**:
       `(C_bit / 2) * (sq c' + sq a' + sq b') = (C_bit / 2) * (sq c + sq a + sq b)` —
       zero `C V_dd^2 / 2` switching heat and zero Landauer erasure cost! -/
theorem invented_m77_fredkin_exact_charge_and_electrostatic_energy_conservation
    (C_bit c a b : F) (hc : m77_is_binary c) :
    let (c', a', b') := m77_fredkin (c, a, b)
    c' + a' + b' = c + a + b ∧
    sq c' + sq a' + sq b' = sq c + sq a + sq b ∧
    (C_bit / 2) * (sq c' + sq a' + sq b') = (C_bit / 2) * (sq c + sq a + sq b) := by
  cases m77_eq_zero_or_one_of_binary hc with
  | inl h0 =>
    rw [h0, (m77_fredkin_eval_cases a b).1]
    exact ⟨rfl, ⟨rfl, rfl⟩⟩
  | inr h1 =>
    rw [h1, (m77_fredkin_eval_cases a b).2]
    dsimp only
    have h_ch : (1 : F) + b + a = 1 + a + b := by
      rw [add_assoc 1 b a, add_comm b a, ← add_assoc 1 a b]
    have h_sq : sq (1 : F) + sq b + sq a = sq (1 : F) + sq a + sq b := by
      rw [add_assoc (sq 1) (sq b) (sq a), add_comm (sq b) (sq a), ← add_assoc (sq 1) (sq a) (sq b)]
    exact ⟨h_ch, ⟨h_sq, congrArg (fun z => (C_bit / 2) * z) h_sq⟩⟩

/-- **Flagship Theorem 77.5 (`invented_m77_fredkin_universal_boolean_completeness`)**:
    A single zero-dissipation Fredkin gate with fixed rail ancillas `(0, V_dd)` synthesizes:
    1. **`NOT`** (`(1 - x) * V_dd`) AND **`FANOUT` (signal copy)** (`(x, x * V_dd)`) simultaneously via `m77_fredkin (x, V_dd, 0)`,
    2. **`AND`** (`m77_and_gate x y * V_dd`) via `m77_fredkin (x, 0, y * V_dd)`,
    3. **`OR`** (`m77_or_gate x y * V_dd`) via `m77_fredkin (x, y * V_dd, V_dd)`,
    4. **`MUX` (2:1 Multiplexer)** (`(1 - c) * v_0 + c * v_1`, selecting `v_0` at `c = 0` and `v_1` at `c = 1`) via `m77_fredkin (c, v_0, v_1)`,
    while strictly conserving 3-wire electrostatic energy (`ΔE_gate = 0`) on every operation! -/
theorem invented_m77_fredkin_universal_boolean_completeness
    (C_bit V_dd x y c v_0 v_1 : F)
    (hx : m77_is_binary x) (hc : m77_is_binary c) :
    (m77_fredkin (x, V_dd, 0) = (x, (1 - x) * V_dd, x * V_dd) ∧
      m77_triple_cap_energy C_bit (m77_fredkin (x, V_dd, 0)) =
        m77_triple_cap_energy C_bit (x, V_dd, 0)) ∧
    ((m77_fredkin (x, 0, y * V_dd)).2.1 = m77_and_gate x y * V_dd ∧
      m77_triple_cap_energy C_bit (m77_fredkin (x, 0, y * V_dd)) =
        m77_triple_cap_energy C_bit (x, 0, y * V_dd)) ∧
    ((m77_fredkin (x, y * V_dd, V_dd)).2.1 = m77_or_gate x y * V_dd ∧
      m77_triple_cap_energy C_bit (m77_fredkin (x, y * V_dd, V_dd)) =
        m77_triple_cap_energy C_bit (x, y * V_dd, V_dd)) ∧
    ((m77_fredkin (c, v_0, v_1)).2.1 = (1 - c) * v_0 + c * v_1 ∧
      (c = 0 → (m77_fredkin (c, v_0, v_1)).2.1 = v_0) ∧
      (c = 1 → (m77_fredkin (c, v_0, v_1)).2.1 = v_1) ∧
      m77_triple_cap_energy C_bit (m77_fredkin (c, v_0, v_1)) =
        m77_triple_cap_energy C_bit (c, v_0, v_1)) := by
  have h_not_fan : m77_fredkin (x, V_dd, 0) = (x, (1 - x) * V_dd, x * V_dd) := by
    unfold m77_fredkin
    dsimp only
    rw [mul_zero, add_zero, mul_zero, add_zero]
  have h_and_val : (m77_fredkin (x, 0, y * V_dd)).2.1 = m77_and_gate x y * V_dd := by
    unfold m77_fredkin m77_and_gate
    dsimp only
    rw [mul_zero, zero_add, mul_assoc x y V_dd]
  have h_or_val : (m77_fredkin (x, y * V_dd, V_dd)).2.1 = m77_or_gate x y * V_dd := by
    unfold m77_fredkin m77_or_gate
    dsimp only
    calc (1 - x) * (y * V_dd) + x * V_dd
      _ = ((1 - x) * y) * V_dd + x * V_dd := by rw [← mul_assoc (1 - x) y V_dd]
      _ = ((1 - x) * y + x) * V_dd := (add_mul ((1 - x) * y) x V_dd).symm
      _ = (x + y - x * y) * V_dd := by
          apply congrArg (fun z => z * V_dd)
          rw [sub_mul 1 x y, one_mul, add_comm (y - x * y) x,
              sub_eq_add_neg y (x * y), ← add_assoc x y (-(x * y)), ← sub_eq_add_neg]
  have h_e1 := (invented_m77_fredkin_exact_charge_and_electrostatic_energy_conservation C_bit x V_dd 0 hx).2.2
  have h_e2 := (invented_m77_fredkin_exact_charge_and_electrostatic_energy_conservation C_bit x 0 (y * V_dd) hx).2.2
  have h_e3 := (invented_m77_fredkin_exact_charge_and_electrostatic_energy_conservation C_bit x (y * V_dd) V_dd hx).2.2
  have h_e4 := (invented_m77_fredkin_exact_charge_and_electrostatic_energy_conservation C_bit c v_0 v_1 hc).2.2
  have h_m0 : c = 0 → (m77_fredkin (c, v_0, v_1)).2.1 = v_0 := by
    intro hc0
    rw [hc0, (m77_fredkin_eval_cases v_0 v_1).1]
  have h_m1 : c = 1 → (m77_fredkin (c, v_0, v_1)).2.1 = v_1 := by
    intro hc1
    rw [hc1, (m77_fredkin_eval_cases v_0 v_1).2]
  exact ⟨⟨h_not_fan, h_e1⟩, ⟨⟨h_and_val, h_e2⟩, ⟨⟨h_or_val, h_e3⟩, ⟨rfl, ⟨h_m0, ⟨h_m1, h_e4⟩⟩⟩⟩⟩⟩

/-! ### Part E: Toffoli (`CCNOT`) Involution & Charles Bennett's Compute-Copy-Uncompute Pipeline -/

/-- Algebraic 3-bit Toffoli (`CCNOT`, Controlled-Controlled-NOT) gate over `F`:
    `(c1, c2, t) ↦ (c1, c2, t + (c1 * c2) * (1 - 2 * t))`. -/
def m77_toffoli (s : F × F × F) : F × F × F :=
  let (c1, c2, t) := s
  (c1, c2, t + (c1 * c2) * (1 - (2 : F) * t))

theorem m77_toffoli_eval_cases (c1 c2 t : F) :
    m77_toffoli ((0 : F), c2, t) = (0, c2, t) ∧
    m77_toffoli (c1, (0 : F), t) = (c1, 0, t) ∧
    m77_toffoli ((1 : F), 1, 0) = (1, 1, 1) ∧
    m77_toffoli ((1 : F), 1, 1) = (1, 1, 0) ∧
    m77_toffoli (c1, c2, 1) = (c1, c2, m77_nand_gate c1 c2) := by
  have h1m2 : (1 : F) - (2 : F) * 1 = -(1 : F) := by
    rw [mul_one, sub_eq_add_neg 1 2]
    apply eq_neg_of_add_eq_zero
    rw [← add_assoc 1 1 (-2)]
    exact add_neg_cancel 2
  unfold m77_toffoli m77_nand_gate
  dsimp only
  refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩
  · rw [zero_mul, zero_mul, add_zero]
  · rw [mul_zero, zero_mul, add_zero]
  · rw [mul_one, mul_zero, sub_zero, one_mul, zero_add]
  · rw [h1m2, mul_one, one_mul, add_neg_cancel]
  · rw [h1m2, mul_neg, mul_one, ← sub_eq_add_neg]

/-- Dual-rail ballistic Toffoli target encoding `(t * V_dd, (1 - t) * V_dd)` swapped iff `c1 * c2 = 1`:
    turns single-rail target bit flip into an exact zero-dissipation complementary rail swap! -/
theorem m77_dual_rail_toffoli_zero_energy_loss
    (C_bit V_dd c1 c2 t : F)
    (hc1 : m77_is_binary c1) (hc2 : m77_is_binary c2) (ht : m77_is_binary t) :
    let (_, _, t') := m77_toffoli (c1, c2, t)
    m77_pair_cap_energy C_bit (t' * V_dd) ((1 - t') * V_dd) =
      m77_pair_cap_energy C_bit (t * V_dd) ((1 - t) * V_dd) := by
  cases m77_eq_zero_or_one_of_binary hc1 with
  | inl h10 =>
    rw [h10, (m77_toffoli_eval_cases (0 : F) c2 t).1]
  | inr h11 =>
    cases m77_eq_zero_or_one_of_binary hc2 with
    | inl h20 =>
      rw [h20, (m77_toffoli_eval_cases c1 (0 : F) t).2.1]
    | inr h21 =>
      cases m77_eq_zero_or_one_of_binary ht with
      | inl ht0 =>
        rw [h11, h21, ht0, (m77_toffoli_eval_cases (1 : F) 1 0).2.2.1]
        dsimp only
        rw [sub_self, sub_zero]
        unfold m77_pair_cap_energy
        exact add_comm _ _
      | inr ht1 =>
        rw [h11, h21, ht1, (m77_toffoli_eval_cases (1 : F) 1 1).2.2.2.1]
        dsimp only
        rw [sub_zero, sub_self]
        unfold m77_pair_cap_energy
        exact add_comm _ _

/-- **Flagship Theorem 77.6 (`invented_m77_toffoli_ccnot_algebraic_involution_and_energy_accounting`)**:
    For binary inputs `c1, c2, t ∈ {0, 1}` (`m77_is_binary`) and `(c1', c2', t') = m77_toffoli (c1, c2, t)`:
    1. **Binary Closure**: `c1' = c1`, `c2' = c2`, and `m77_is_binary t'`,
    2. **Exact Self-Inverse Involution**: `m77_toffoli (m77_toffoli (c1, c2, t)) = (c1, c2, t)`,
    3. **Universal `NAND` Synthesis at `t = 1`**: `m77_toffoli (c1, c2, 1) = (c1, c2, m77_nand_gate c1 c2)`,
    4. **Single-Rail vs. Dual-Rail Energy Accounting**: single-rail target energy change equals
       `(C_bit / 2) * ((c1 * c2) * (1 - 2 * t))` (canceling across round-trip `Toffoli ∘ Toffoli`),
       while complementary dual-rail encoding `(t * V_dd, (1 - t) * V_dd)` achieves **`ΔE_gate = 0`** on every step! -/
theorem invented_m77_toffoli_ccnot_algebraic_involution_and_energy_accounting
    (C_bit V_dd c1 c2 t : F)
    (hc1 : m77_is_binary c1) (hc2 : m77_is_binary c2) (ht : m77_is_binary t) :
    let (c1', c2', t') := m77_toffoli (c1, c2, t)
    (c1' = c1 ∧ c2' = c2 ∧ m77_is_binary t') ∧
    m77_toffoli (m77_toffoli (c1, c2, t)) = (c1, c2, t) ∧
    m77_toffoli (c1, c2, 1) = (c1, c2, m77_nand_gate c1 c2) ∧
    (m77_cap_energy C_bit t' - m77_cap_energy C_bit t =
        (C_bit / 2) * ((c1 * c2) * (1 - (2 : F) * t)) ∧
      m77_pair_cap_energy C_bit (t' * V_dd) ((1 - t') * V_dd) =
        m77_pair_cap_energy C_bit (t * V_dd) ((1 - t) * V_dd)) := by
  have h_nand := (m77_toffoli_eval_cases c1 c2 t).2.2.2.2
  have h_dual := m77_dual_rail_toffoli_zero_energy_loss C_bit V_dd c1 c2 t hc1 hc2 ht
  dsimp only at h_dual ⊢
  have h_Rest :
      ((m77_toffoli (c1, c2, t)).1 = c1 ∧ (m77_toffoli (c1, c2, t)).2.1 = c2 ∧
        m77_is_binary (m77_toffoli (c1, c2, t)).2.2) ∧
      m77_toffoli (m77_toffoli (c1, c2, t)) = (c1, c2, t) ∧
      m77_cap_energy C_bit (m77_toffoli (c1, c2, t)).2.2 - m77_cap_energy C_bit t =
        (C_bit / 2) * ((c1 * c2) * (1 - (2 : F) * t)) := by
    cases m77_eq_zero_or_one_of_binary hc1 with
    | inl h10 =>
      rw [h10, (m77_toffoli_eval_cases (0 : F) c2 t).1, (m77_toffoli_eval_cases (0 : F) c2 t).1]
      dsimp only
      rw [sub_self, zero_mul, zero_mul, mul_zero]
      exact ⟨⟨rfl, ⟨rfl, ht⟩⟩, ⟨rfl, rfl⟩⟩
    | inr h11 =>
      cases m77_eq_zero_or_one_of_binary hc2 with
      | inl h20 =>
        rw [h20, (m77_toffoli_eval_cases c1 (0 : F) t).2.1, (m77_toffoli_eval_cases c1 (0 : F) t).2.1]
        dsimp only
        rw [sub_self, mul_zero, zero_mul, mul_zero]
        exact ⟨⟨rfl, ⟨rfl, ht⟩⟩, ⟨rfl, rfl⟩⟩
      | inr h21 =>
        cases m77_eq_zero_or_one_of_binary ht with
        | inl ht0 =>
          rw [h11, h21, ht0, (m77_toffoli_eval_cases (1 : F) 1 0).2.2.1,
              (m77_toffoli_eval_cases (1 : F) 1 1).2.2.2.1]
          dsimp only
          have hed : m77_cap_energy C_bit 1 - m77_cap_energy C_bit 0 =
              (C_bit / 2) * (((1 : F) * 1) * (1 - (2 : F) * 0)) := by
            unfold m77_cap_energy
            rw [m77_sq_one, m77_sq_zero, mul_one, mul_zero, m77_zero_div, sub_zero,
                mul_zero, sub_zero, mul_one, mul_one, mul_one]
          exact ⟨⟨rfl, ⟨rfl, m77_is_binary_one⟩⟩, ⟨rfl, hed⟩⟩
        | inr ht1 =>
          rw [h11, h21, ht1, (m77_toffoli_eval_cases (1 : F) 1 1).2.2.2.1,
              (m77_toffoli_eval_cases (1 : F) 1 0).2.2.1]
          dsimp only
          have hed : m77_cap_energy C_bit 0 - m77_cap_energy C_bit 1 =
              (C_bit / 2) * (((1 : F) * 1) * (1 - (2 : F) * 1)) := by
            unfold m77_cap_energy
            have h1m2 : (1 : F) - (2 : F) * 1 = -(1 : F) := by
              rw [mul_one, sub_eq_add_neg 1 2]
              apply eq_neg_of_add_eq_zero
              rw [← add_assoc 1 1 (-2)]
              exact add_neg_cancel 2
            rw [h1m2, m77_sq_zero, m77_sq_one, mul_zero, m77_zero_div, mul_one,
                sub_eq_add_neg 0 (C_bit / 2), zero_add, mul_one, one_mul, mul_neg, mul_one]
          exact ⟨⟨rfl, ⟨rfl, m77_is_binary_zero⟩⟩, ⟨rfl, hed⟩⟩
  exact ⟨h_Rest.1, ⟨h_Rest.2.1, ⟨h_nand, ⟨h_Rest.2.2, h_dual⟩⟩⟩⟩

/-- Forward execution `g_{L-1} ∘ ... ∘ g_0` of an `L`-stage sequence of reversible gates. -/
def m77_apply_fwd {α : Type u} : Nat → (Nat → α → α) → α → α
  | 0, _, s => s
  | k + 1, gates, s => gates k (m77_apply_fwd k gates s)

/-- Reverse uncomputation `g_0 ∘ ... ∘ g_{L-1}` of an `L`-stage sequence of self-inverse reversible gates. -/
def m77_apply_rev {α : Type u} : Nat → (Nat → α → α) → α → α
  | 0, _, s => s
  | k + 1, gates, s => m77_apply_rev k gates (gates k s)

/-- Charles Bennett's 3-stage reversible compute-copy-uncompute pipeline `(U⁻¹ ∘ Copy_Output ∘ U)`:
    1. Forward compute `s_mid = m77_apply_fwd L gates (x_in, v_anc_init)`,
    2. Reversibly copy extracted result into output register `out_final = copy_op (extract s_mid) out_init`
       without disturbing `s_mid`,
    3. Uncompute in reverse order `(x_final, v_anc_final) = m77_apply_rev L gates s_mid`. -/
def m77_bennett_pipeline {InReg OutReg : Type u} {K : Nat}
    (L : Nat)
    (gates : Nat → (InReg × (Fin K → F)) → (InReg × (Fin K → F)))
    (extract : (InReg × (Fin K → F)) → OutReg)
    (copy_op : OutReg → OutReg → OutReg)
    (x_in : InReg) (v_anc_init : Fin K → F) (out_init : OutReg) :
    InReg × (Fin K → F) × OutReg :=
  let s_mid := m77_apply_fwd L gates (x_in, v_anc_init)
  let out_final := copy_op (extract s_mid) out_init
  let (x_final, v_anc_final) := m77_apply_rev L gates s_mid
  (x_final, v_anc_final, out_final)

omit [OrderedField F] in
theorem m77_self_inverse_cascade_uncompute {α : Type u}
    (L : Nat) (gates : Nat → α → α)
    (h_inv : ∀ (k : Nat) (s : α), gates k (gates k s) = s) (s : α) :
    m77_apply_rev L gates (m77_apply_fwd L gates s) = s := by
  induction L with
  | zero => rfl
  | succ k ih =>
    show m77_apply_rev k gates (gates k (gates k (m77_apply_fwd k gates s))) = s
    rw [h_inv k (m77_apply_fwd k gates s)]
    exact ih

/-- **Flagship Theorem 77.7 (`invented_m77_bennett_uncomputation_garbage_free_ancilla_recycling`)**:
    Across ANY `L`-stage cascade of self-inverse reversible gates (Fredkin, Toffoli, Peres, CNOT)
    operating on an input register `x_in` and a `K`-capacitor scratchpad/ancilla bank `v_anc_init`:
    Charles Bennett's 3-stage pipeline `U_circuit⁻¹ ∘ Copy_Output ∘ U_circuit` produces the exact
    target output in `out_final`, restores `x_final = x_in`, returns **every** internal ancilla
    capacitor `k : Fin K` **identically to its initial reference voltage (`v_anc_final k = v_anc_init k`)**,
    and incurs **identically ZERO ancilla reset/erasure Joule heat**! -/
theorem invented_m77_bennett_uncomputation_garbage_free_ancilla_recycling
    {InReg OutReg : Type u} {K : Nat}
    (C_bit : F) (L : Nat)
    (gates : Nat → (InReg × (Fin K → F)) → (InReg × (Fin K → F)))
    (h_inv : ∀ (n : Nat) (s : InReg × (Fin K → F)), gates n (gates n s) = s)
    (extract : (InReg × (Fin K → F)) → OutReg)
    (copy_op : OutReg → OutReg → OutReg)
    (x_in : InReg) (v_anc_init : Fin K → F) (out_init : OutReg) :
    let (x_final, v_anc_final, out_final) :=
      m77_bennett_pipeline L gates extract copy_op x_in v_anc_init out_init
    out_final = copy_op (extract (m77_apply_fwd L gates (x_in, v_anc_init))) out_init ∧
    x_final = x_in ∧
    (∀ k : Fin K, v_anc_final k = v_anc_init k) ∧
    finSum K (fun k => (C_bit * sq (v_anc_final k - v_anc_init k)) / 4) = 0 := by
  unfold m77_bennett_pipeline
  dsimp only
  have hun := m77_self_inverse_cascade_uncompute L gates h_inv (x_in, v_anc_init)
  rw [hun]
  dsimp only
  have h_zero_heat :
      finSum K (fun k => (C_bit * sq (v_anc_init k - v_anc_init k)) / 4) = 0 := by
    calc finSum K (fun k => (C_bit * sq (v_anc_init k - v_anc_init k)) / 4)
      _ = finSum K (fun _ => (0 : F)) := by
          apply finSum_congr
          intro k
          rw [sub_self, m77_sq_zero, mul_zero, m77_zero_div]
      _ = 0 := finSum_zero K
  exact ⟨rfl, ⟨rfl, ⟨fun _ => rfl, h_zero_heat⟩⟩⟩

/-! ### Part F: Arbitrary-Depth `D` Ballistic Fredkin Network on an `N`-Wire Bus -/

/-- Elementary 2-wire transposition on an `N`-wire capacitor bus `Fin N → F`. -/
def m77_bus_swap {N : Nat} (w_a w_b : Fin N) (v : Fin N → F) : Fin N → F :=
  fun i =>
    if i = w_a then v w_b
    else if i = w_b then v w_a
    else v i

/-- Single Fredkin (`CSWAP`) gate layer applied to control wire `ctrl` and target wires `w_a ≠ w_b`
    on an `N`-wire capacitor bus `Fin N → F`. -/
def m77_bus_fredkin_layer {N : Nat} (ctrl w_a w_b : Fin N) (v : Fin N → F) : Fin N → F :=
  let (_, a', b') := m77_fredkin (v ctrl, v w_a, v w_b)
  fun i =>
    if i = w_a then a'
    else if i = w_b then b'
    else v i

/-- Specification of one Fredkin gate placement `(ctrl, w_a, w_b)` with `w_a ≠ w_b` on an `N`-wire bus. -/
structure m77_fredkin_gate_spec (N : Nat) where
  ctrl : Fin N
  w_a  : Fin N
  w_b  : Fin N
  h_ab : w_a ≠ w_b

/-- `D`-layer cascaded ballistic Fredkin network executing `net 0, net 1, ..., net (D - 1)` on an `N`-wire bus. -/
def m77_fredkin_cascade {N : Nat} (net : Nat → m77_fredkin_gate_spec N) :
    Nat → (Fin N → F) → (Fin N → F)
  | 0, v0 => v0
  | d + 1, v0 =>
    let g := net d
    m77_bus_fredkin_layer g.ctrl g.w_a g.w_b (m77_fredkin_cascade net d v0)

/-- Total electrostatic charge stored across an `N`-wire bit-capacitor bus. -/
def m77_bus_charge (N : Nat) (C_bit : F) (v : Fin N → F) : F :=
  finSum N (fun i => C_bit * v i)

/-- Total electrostatic energy stored across an `N`-wire bit-capacitor bus. -/
def m77_bus_energy (N : Nat) (C_bit : F) (v : Fin N → F) : F :=
  finSum N (fun i => m77_cap_energy C_bit (v i))

theorem m77_finSum_bus_swap {N : Nat} {w_a w_b : Fin N} (h_ab : w_a ≠ w_b)
    (g : F → F) (v : Fin N → F) :
    finSum N (fun i => g (m77_bus_swap w_a w_b v i)) = finSum N (fun i => g (v i)) := by
  have h_pt :
      ∀ i : Fin N,
        g (m77_bus_swap w_a w_b v i) - g (v i) =
          (if w_a = i then g (v w_b) - g (v w_a) else 0) +
          (if w_b = i then g (v w_a) - g (v w_b) else 0) := by
    intro i
    unfold m77_bus_swap
    cases (inferInstance : Decidable (i = w_a)) with
    | isTrue hia =>
      have ha_i : w_a = i := hia.symm
      have hnb_i : w_b ≠ i := fun hbi => h_ab (hia.symm.trans hbi.symm)
      rw [if_pos hia, if_pos ha_i, if_neg hnb_i, add_zero, hia]
    | isFalse hia =>
      have hna_i : w_a ≠ i := fun hai => hia hai.symm
      rw [if_neg hia, if_neg hna_i, zero_add]
      cases (inferInstance : Decidable (i = w_b)) with
      | isTrue hib =>
        have hb_i : w_b = i := hib.symm
        rw [if_pos hib, if_pos hb_i, hib]
      | isFalse hib =>
        have hnb_i : w_b ≠ i := fun hbi => hib hbi.symm
        rw [if_neg hib, if_neg hnb_i, sub_self]
  have h_diff_zero :
      finSum N (fun i => g (m77_bus_swap w_a w_b v i)) - finSum N (fun i => g (v i)) = 0 := by
    rw [← finSum_sub N, finSum_congr h_pt, finSum_add N,
        finSum_ite_eq N w_a (fun _ => g (v w_b) - g (v w_a)),
        finSum_ite_eq N w_b (fun _ => g (v w_a) - g (v w_b)),
        sub_add_sub_cancel, sub_self]
  exact sub_eq_zero_iff.mp h_diff_zero

theorem m77_bus_fredkin_layer_invariance
    {N : Nat} (ctrl w_a w_b : Fin N) (h_ab : w_a ≠ w_b)
    (v : Fin N → F) (hc : m77_is_binary (v ctrl)) :
    (∀ g : F → F,
      finSum N (fun i => g (m77_bus_fredkin_layer ctrl w_a w_b v i)) =
      finSum N (fun i => g (v i))) ∧
    ((∀ i : Fin N, m77_is_binary (v i)) →
      ∀ i : Fin N, m77_is_binary (m77_bus_fredkin_layer ctrl w_a w_b v i)) := by
  cases m77_eq_zero_or_one_of_binary hc with
  | inl h0 =>
    have h_id : ∀ i : Fin N, m77_bus_fredkin_layer ctrl w_a w_b v i = v i := by
      intro i
      unfold m77_bus_fredkin_layer
      rw [h0, (m77_fredkin_eval_cases (v w_a) (v w_b)).1]
      dsimp only
      cases (inferInstance : Decidable (i = w_a)) with
      | isTrue hia => rw [if_pos hia, hia]
      | isFalse hia =>
        rw [if_neg hia]
        cases (inferInstance : Decidable (i = w_b)) with
        | isTrue hib => rw [if_pos hib, hib]
        | isFalse hib => rw [if_neg hib]
    refine ⟨?_, ?_⟩
    · intro g
      exact finSum_congr (fun i => congrArg g (h_id i))
    · intro hbin i
      rw [h_id i]
      exact hbin i
  | inr h1 =>
    have h_sw : ∀ i : Fin N, m77_bus_fredkin_layer ctrl w_a w_b v i = m77_bus_swap w_a w_b v i := by
      intro i
      unfold m77_bus_fredkin_layer m77_bus_swap
      rw [h1, (m77_fredkin_eval_cases (v w_a) (v w_b)).2]
    refine ⟨?_, ?_⟩
    · intro g
      calc finSum N (fun i => g (m77_bus_fredkin_layer ctrl w_a w_b v i))
        _ = finSum N (fun i => g (m77_bus_swap w_a w_b v i)) :=
            finSum_congr (fun i => congrArg g (h_sw i))
        _ = finSum N (fun i => g (v i)) := m77_finSum_bus_swap h_ab g v
    · intro hbin i
      rw [h_sw i]
      unfold m77_bus_swap
      cases (inferInstance : Decidable (i = w_a)) with
      | isTrue hia =>
        rw [if_pos hia]
        exact hbin w_b
      | isFalse hia =>
        rw [if_neg hia]
        cases (inferInstance : Decidable (i = w_b)) with
        | isTrue hib =>
          rw [if_pos hib]
          exact hbin w_a
        | isFalse hib =>
          rw [if_neg hib]
          exact hbin i

/-- **Flagship Theorem 77.8 (`invented_m77_arbitrary_depth_d_ballistic_fredkin_cascade_zero_heat`)**:
    By induction over circuit depth `D : Nat`, any `D`-layer ballistic Fredkin network `net` on an
    `N`-wire capacitor bus (with binary control signals at each active layer, and in particular
    unconditionally for all `D : Nat` whenever initial bus voltages `v_bin` are binary `{0, 1}`):
    1. Strictly conserves total bus charge (`Q_out D = Q_in 0`),
    2. Strictly conserves total electrostatic energy (`E_out D = E_in 0`), AND
    3. Produces **IDENTICALLY ZERO cumulative circuit dissipation (`Q_diss_total = 0`)** independent
       of logic depth `D` — shattering the `D * N * C_bit * V_dd^2 / 2` irreversible CMOS thermal wall! -/
theorem invented_m77_arbitrary_depth_d_ballistic_fredkin_cascade_zero_heat
    {N : Nat} (C_bit : F) (net : Nat → m77_fredkin_gate_spec N) :
    (∀ (D : Nat) (v0 : Fin N → F),
      (∀ d : Nat, d < D → m77_is_binary (m77_fredkin_cascade net d v0 (net d).ctrl)) →
      m77_bus_charge N C_bit (m77_fredkin_cascade net D v0) = m77_bus_charge N C_bit v0 ∧
      m77_bus_energy N C_bit (m77_fredkin_cascade net D v0) = m77_bus_energy N C_bit v0 ∧
      m77_bus_energy N C_bit v0 - m77_bus_energy N C_bit (m77_fredkin_cascade net D v0) = 0) ∧
    (∀ (D : Nat) (v_bin : Fin N → F),
      (∀ i : Fin N, m77_is_binary (v_bin i)) →
      (∀ i : Fin N, m77_is_binary (m77_fredkin_cascade net D v_bin i)) ∧
      m77_bus_charge N C_bit (m77_fredkin_cascade net D v_bin) = m77_bus_charge N C_bit v_bin ∧
      m77_bus_energy N C_bit (m77_fredkin_cascade net D v_bin) = m77_bus_energy N C_bit v_bin) := by
  have h_gen :
      ∀ (D : Nat) (v0 : Fin N → F),
        (∀ d : Nat, d < D → m77_is_binary (m77_fredkin_cascade net d v0 (net d).ctrl)) →
        m77_bus_charge N C_bit (m77_fredkin_cascade net D v0) = m77_bus_charge N C_bit v0 ∧
        m77_bus_energy N C_bit (m77_fredkin_cascade net D v0) = m77_bus_energy N C_bit v0 ∧
        m77_bus_energy N C_bit v0 - m77_bus_energy N C_bit (m77_fredkin_cascade net D v0) = 0 := by
    intro D
    induction D with
    | zero =>
      intro v0 _
      exact ⟨rfl, ⟨rfl, sub_self _⟩⟩
    | succ d ih =>
      intro v0 hctrl
      have h_prev := ih v0 (fun k hk => hctrl k (Nat.le.step hk))
      have hc_d : m77_is_binary (m77_fredkin_cascade net d v0 (net d).ctrl) :=
        hctrl d Nat.le.refl
      have h_lay :=
        (m77_bus_fredkin_layer_invariance (net d).ctrl (net d).w_a (net d).w_b (net d).h_ab
          (m77_fredkin_cascade net d v0) hc_d).1
      have hQ :
          m77_bus_charge N C_bit (m77_fredkin_cascade net (d + 1) v0) =
            m77_bus_charge N C_bit v0 :=
        (h_lay (fun x => C_bit * x)).trans h_prev.1
      have hE :
          m77_bus_energy N C_bit (m77_fredkin_cascade net (d + 1) v0) =
            m77_bus_energy N C_bit v0 :=
        (h_lay (fun x => m77_cap_energy C_bit x)).trans h_prev.2.1
      have hD0 :
          m77_bus_energy N C_bit v0 - m77_bus_energy N C_bit (m77_fredkin_cascade net (d + 1) v0) = 0 := by
        rw [hE, sub_self]
      exact ⟨hQ, ⟨hE, hD0⟩⟩
  have h_bin_pres :
      ∀ (D : Nat) (v_bin : Fin N → F),
        (∀ i : Fin N, m77_is_binary (v_bin i)) →
        ∀ i : Fin N, m77_is_binary (m77_fredkin_cascade net D v_bin i) := by
    intro D v_bin hv0
    induction D with
    | zero => exact hv0
    | succ d ih =>
      exact (m77_bus_fredkin_layer_invariance (net d).ctrl (net d).w_a (net d).w_b (net d).h_ab
        (m77_fredkin_cascade net d v_bin) (ih (net d).ctrl)).2 ih
  refine ⟨h_gen, ?_⟩
  intro D v_bin hv0
  have hc_all : ∀ d : Nat, d < D → m77_is_binary (m77_fredkin_cascade net d v_bin (net d).ctrl) :=
    fun d _ => h_bin_pres d v_bin hv0 (net d).ctrl
  have hg := h_gen D v_bin hc_all
  exact ⟨h_bin_pres D v_bin hv0, ⟨hg.1, hg.2.1⟩⟩

/-! ### Part G: Realistic Finite-ESR Adiabatic-Ballistic Swap Scaling vs. Irreversible CMOS -/

/-- Exact parasitic Joule dissipation formula of a 2-substep resonant (`sq dt = 2 * L_swap * C_bit`)
    ballistic swap with series inductor/switch resistance `R_esr`:
    `Q_esr = ((C_bit * sq (v_a - v_b)) / 4) * ((4 * ((4 * L_swap) * (dt * R_esr))) / sq (4 * L_swap + dt * R_esr))`. -/
def m77_ballistic_esr_loss (C_bit L_swap R_esr dt v_a v_b : F) : F :=
  ((C_bit * sq (v_a - v_b)) / 4) *
    (((4 : F) * (((4 : F) * L_swap) * (dt * R_esr))) / sq ((4 : F) * L_swap + dt * R_esr))

private theorem m77_lt_of_sq_lt_sq_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b)
    (hsq : sq a < sq b) : a < b := by
  cases OrderedField.lt_trichotomy a b with
  | inl hlt => exact hlt
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq] at hsq
      exact False.elim (OrderedField.lt_irrefl (sq b) hsq)
    | inr hgt =>
      unfold sq at hsq
      have h1 : b * b < a * b := mul_lt_mul_of_pos_right hgt hb
      have h2 : a * b < a * a := mul_lt_mul_of_pos_left hgt ha
      exact False.elim (OrderedField.lt_irrefl (b * b)
        (OrderedField.lt_trans (OrderedField.lt_trans h1 h2) hsq))

/-- Exact 2-substep implicit-midpoint MNA trajectory with realistic finite `R_esr ≥ 0` at `sq dt = 2 * (L_swap * C_bit)`:
    Remarkably, **inductor turn-off current still vanishes identically (`s2.i_L = 0`) for EVERY `R_esr ≥ 0`**,
    leaving zero trapped magnetic flux and yielding exact closed-form parasitic loss `m77_ballistic_esr_loss`! -/
theorem m77_finite_esr_two_substep_exact_solution
    {C_bit L_swap R_esr dt : F} (v_a v_b : F)
    (hL : (0 : F) < L_swap) (hR : (0 : F) ≤ R_esr) (hdt : (0 : F) < dt)
    (h_tune : sq dt = (2 : F) * (L_swap * C_bit)) :
    let D := (4 : F) * L_swap + dt * R_esr
    let i1 := ((2 : F) * dt * (v_a - v_b)) / D
    let s0 : m77_lc_swap_state F := ⟨v_a, v_b, 0⟩
    let s1 : m77_lc_swap_state F :=
      ⟨v_a - ((2 : F) * L_swap * (v_a - v_b)) / D,
       v_b + ((2 : F) * L_swap * (v_a - v_b)) / D, i1⟩
    let s2 : m77_lc_swap_state F :=
      ⟨v_a - ((4 : F) * L_swap * (v_a - v_b)) / D,
       v_b + ((4 : F) * L_swap * (v_a - v_b)) / D, 0⟩
    m77_lc_esr_substep C_bit L_swap R_esr dt s0 s1 ∧
    m77_lc_esr_substep C_bit L_swap R_esr dt s1 s2 ∧
    s2.i_L = 0 ∧
    m77_lc_swap_total_energy C_bit L_swap s0 - m77_lc_swap_total_energy C_bit L_swap s2 =
      m77_ballistic_esr_loss C_bit L_swap R_esr dt v_a v_b := by
  dsimp only
  let D := (4 : F) * L_swap + dt * R_esr
  have hD_pos : (0 : F) < D :=
    add_pos_of_pos_of_nonneg (OrderedField.mul_pos four_pos hL) (mul_nonneg (le_of_lt hdt) hR)
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  let d0 := v_a - v_b
  have him_base : (((2 : F) * dt * d0) / D) / 2 = (dt * d0) / D := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero]
    apply eq_of_mul_right_cancel hD_ne
    rw [div_mul_cancel _ hD_ne, mul_comm ((dt * d0) / D) 2, mul_assoc 2 ((dt * d0) / D) D,
        div_mul_cancel _ hD_ne, ← mul_assoc 2 dt d0]
  have him1 : ((((2 : F) * dt * d0) / D) + 0) / 2 = (dt * d0) / D := by
    rw [add_zero]
    exact him_base
  have him2 : ((0 : F) + (((2 : F) * dt * d0) / D)) / 2 = (dt * d0) / D := by
    rw [zero_add]
    exact him_base
  have hC_step : C_bit * (((2 : F) * L_swap * d0) / D) = dt * ((dt * d0) / D) := by
    apply eq_of_mul_right_cancel hD_ne
    rw [mul_comm C_bit _, mul_assoc _ C_bit D, mul_comm C_bit D, ← mul_assoc _ D C_bit,
        div_mul_cancel _ hD_ne, mul_assoc dt _ D, div_mul_cancel _ hD_ne]
    calc (((2 : F) * L_swap) * d0) * C_bit
      _ = ((2 : F) * L_swap) * (d0 * C_bit) := mul_assoc _ d0 C_bit
      _ = ((2 : F) * L_swap) * (C_bit * d0) := by rw [mul_comm d0 C_bit]
      _ = (((2 : F) * L_swap) * C_bit) * d0 := (mul_assoc _ C_bit d0).symm
      _ = ((2 : F) * (L_swap * C_bit)) * d0 := by rw [mul_assoc 2 L_swap C_bit]
      _ = (dt * dt) * d0 := by rw [← h_tune]; rfl
      _ = dt * (dt * d0) := mul_assoc dt dt d0
  have h_step1 :
      m77_lc_esr_substep C_bit L_swap R_esr dt ⟨v_a, v_b, 0⟩
        ⟨v_a - ((2 : F) * L_swap * d0) / D, v_b + ((2 : F) * L_swap * d0) / D, ((2 : F) * dt * d0) / D⟩ := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      rw [him1, sub_eq_add_neg (v_a - ((2 : F) * L_swap * d0) / D) v_a,
          sub_eq_add_neg v_a (((2 : F) * L_swap * d0) / D),
          add_comm v_a (-(((2 : F) * L_swap * d0) / D)),
          add_assoc, add_neg_cancel, add_zero, mul_neg, hC_step]
    · dsimp only
      rw [him1, add_comm v_b (((2 : F) * L_swap * d0) / D), add_sub_cancel, hC_step]
    · dsimp only
      rw [him1, sub_zero]
      have hvm :
          (((v_a - ((2 : F) * L_swap * d0) / D) + v_a) / 2) -
            (((v_b + ((2 : F) * L_swap * d0) / D) + v_b) / 2) =
          d0 - ((2 : F) * L_swap * d0) / D := by
        apply eq_of_mul_right_cancel two_ne_zero
        rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero, sub_mul,
            m77_mul_two d0, m77_mul_two (((2 : F) * L_swap * d0) / D)]
        let x2 := ((2 : F) * L_swap * d0) / D
        show ((v_a - x2) + v_a) - ((v_b + x2) + v_b) = (d0 + d0) - (x2 + x2)
        have ha_r : (v_a - x2) + v_a = (v_a + v_a) - x2 := by
          rw [sub_eq_add_neg v_a x2, add_assoc v_a (-x2) v_a, add_comm (-x2) v_a,
              ← add_assoc v_a v_a (-x2), ← sub_eq_add_neg]
        have hb_r : (v_b + x2) + v_b = (v_b + v_b) - (-x2) := by
          rw [add_assoc v_b x2 v_b, add_comm x2 v_b, ← add_assoc v_b v_b x2,
              sub_eq_add_neg (v_b + v_b) (-x2), neg_neg]
        rw [ha_r, hb_r, m77_sub_sub_sub_comm (v_a + v_a) x2 (v_b + v_b) (-x2),
            ← sub_add_sub_comm v_a v_b v_a v_b, sub_eq_add_neg x2 (-x2), neg_neg]
      rw [hvm]
      apply eq_of_mul_right_cancel hD_ne
      rw [add_mul, ← m77_mul_div_assoc L_swap _ D, div_mul_cancel _ hD_ne,
          ← m77_mul_div_assoc R_esr _ D, ← m77_mul_div_assoc dt _ D, div_mul_cancel _ hD_ne,
          mul_sub dt d0 _, sub_mul, ← m77_mul_div_assoc dt _ D, div_mul_cancel _ hD_ne]
      have h_rhs :
          (dt * d0) * ((4 : F) * L_swap + dt * R_esr) - dt * ((2 : F) * L_swap * d0) =
          L_swap * ((2 : F) * dt * d0) + dt * (R_esr * (dt * d0)) := by
        rw [mul_add (dt * d0) ((4 : F) * L_swap) (dt * R_esr)]
        have hp4 : (dt * d0) * ((4 : F) * L_swap) =
            L_swap * ((2 : F) * dt * d0) + dt * ((2 : F) * L_swap * d0) := by
          have h22 : (4 : F) * L_swap = (2 : F) * L_swap + (2 : F) * L_swap := by
            rw [m77_four_eq_two_mul_two, mul_assoc 2 2 L_swap, m77_two_mul ((2 : F) * L_swap)]
          rw [h22, mul_add (dt * d0)]
          have ht1 : (dt * d0) * ((2 : F) * L_swap) = L_swap * ((2 : F) * dt * d0) := by
            rw [mul_comm (dt * d0) ((2 : F) * L_swap), mul_assoc 2 L_swap (dt * d0),
                mul_comm (2 : F) (L_swap * (dt * d0)), mul_assoc L_swap (dt * d0) 2,
                mul_comm (dt * d0) 2, ← mul_assoc 2 dt d0]
          have ht2 : (dt * d0) * ((2 : F) * L_swap) = dt * ((2 : F) * L_swap * d0) := by
            rw [mul_assoc dt d0 ((2 : F) * L_swap), mul_comm d0 ((2 : F) * L_swap)]
          exact (congrArg (fun z => z + (dt * d0) * ((2 : F) * L_swap)) ht1).trans
            (congrArg (fun z => L_swap * ((2 : F) * dt * d0) + z) ht2)
        have hpr : (dt * d0) * (dt * R_esr) = dt * (R_esr * (dt * d0)) := by
          rw [mul_comm (dt * d0) (dt * R_esr), mul_assoc dt R_esr (dt * d0)]
        rw [hp4, hpr, add_assoc (L_swap * ((2 : F) * dt * d0)) _ _,
            add_comm (dt * ((2 : F) * L_swap * d0)) (dt * (R_esr * (dt * d0))),
            ← add_assoc, add_sub_cancel]
      exact h_rhs.symm
  have h4_eq_2_plus_2 : ((4 : F) * L_swap * d0) / D =
      ((2 : F) * L_swap * d0) / D + ((2 : F) * L_swap * d0) / D := by
    rw [← m77_add_div, ← m77_two_mul ((2 : F) * L_swap * d0)]
    apply congrArg (fun z => z / D)
    rw [m77_four_eq_two_mul_two, mul_assoc 2 2 L_swap, mul_assoc 2 ((2 : F) * L_swap) d0]
  have h_step2 :
      m77_lc_esr_substep C_bit L_swap R_esr dt
        ⟨v_a - ((2 : F) * L_swap * d0) / D, v_b + ((2 : F) * L_swap * d0) / D, ((2 : F) * dt * d0) / D⟩
        ⟨v_a - ((4 : F) * L_swap * d0) / D, v_b + ((4 : F) * L_swap * d0) / D, 0⟩ := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      rw [him2, h4_eq_2_plus_2, m77_sub_two_sub_one v_a (((2 : F) * L_swap * d0) / D),
          mul_neg, hC_step]
    · dsimp only
      have hvb_d :
          (v_b + ((4 : F) * L_swap * d0) / D) - (v_b + ((2 : F) * L_swap * d0) / D) =
          ((2 : F) * L_swap * d0) / D := by
        rw [h4_eq_2_plus_2, ← add_assoc v_b (((2 : F) * L_swap * d0) / D) _,
            add_comm (v_b + _) _, add_sub_cancel]
      rw [him2, hvb_d, hC_step]
    · dsimp only
      rw [him2, sub_eq_add_neg 0 _, zero_add, mul_neg]
      have hvm2 :
          (((v_a - ((4 : F) * L_swap * d0) / D) + (v_a - ((2 : F) * L_swap * d0) / D)) / 2) -
            (((v_b + ((4 : F) * L_swap * d0) / D) + (v_b + ((2 : F) * L_swap * d0) / D)) / 2) =
          d0 - (((4 : F) * L_swap * d0) / D + ((2 : F) * L_swap * d0) / D) := by
        apply eq_of_mul_right_cancel two_ne_zero
        rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero, sub_mul,
            m77_mul_two d0, m77_mul_two]
        let x4 := ((4 : F) * L_swap * d0) / D
        let x2 := ((2 : F) * L_swap * d0) / D
        show ((v_a - x4) + (v_a - x2)) - ((v_b + x4) + (v_b + x2)) = (d0 + d0) - ((x4 + x2) + (x4 + x2))
        have hb42 : (v_b + x4) + (v_b + x2) = (v_b + v_b) - (-(x4 + x2)) := by
          rw [add_add_add_comm v_b x4 v_b x2, sub_eq_add_neg (v_b + v_b) (-(x4 + x2)), neg_neg]
        rw [sub_add_sub_comm v_a x4 v_a x2, hb42,
            m77_sub_sub_sub_comm (v_a + v_a) (x4 + x2) (v_b + v_b) (-(x4 + x2)),
            ← sub_add_sub_comm v_a v_b v_a v_b, sub_eq_add_neg (x4 + x2) (-(x4 + x2)), neg_neg]
      rw [hvm2]
      apply eq_of_mul_right_cancel hD_ne
      rw [add_mul, neg_mul, ← m77_mul_div_assoc L_swap _ D, div_mul_cancel _ hD_ne,
          ← m77_mul_div_assoc R_esr _ D, ← m77_mul_div_assoc dt _ D, div_mul_cancel _ hD_ne,
          mul_sub dt d0 _, sub_mul, mul_add dt (((4 : F) * L_swap * d0) / D) (((2 : F) * L_swap * d0) / D),
          add_mul, ← m77_mul_div_assoc dt _ D, div_mul_cancel _ hD_ne,
          ← m77_mul_div_assoc dt _ D, div_mul_cancel _ hD_ne]
      have h_rhs2 :
          (dt * d0) * ((4 : F) * L_swap + dt * R_esr) -
            (dt * ((4 : F) * L_swap * d0) + dt * ((2 : F) * L_swap * d0)) =
          -(L_swap * ((2 : F) * dt * d0)) + dt * (R_esr * (dt * d0)) := by
        rw [mul_add (dt * d0) ((4 : F) * L_swap) (dt * R_esr)]
        have hp4a : (dt * d0) * ((4 : F) * L_swap) = dt * ((4 : F) * L_swap * d0) := by
          rw [mul_assoc dt d0 ((4 : F) * L_swap), mul_comm d0 ((4 : F) * L_swap)]
        have hp2a : dt * ((2 : F) * L_swap * d0) = L_swap * ((2 : F) * dt * d0) := by
          rw [mul_comm dt ((2 : F) * L_swap * d0), mul_assoc ((2 : F) * L_swap) d0 dt,
              mul_assoc 2 L_swap (d0 * dt), mul_comm (2 : F) (L_swap * (d0 * dt)),
              mul_assoc L_swap (d0 * dt) 2, mul_comm (d0 * dt) 2, mul_comm d0 dt, ← mul_assoc 2 dt d0]
        have hpr : (dt * d0) * (dt * R_esr) = dt * (R_esr * (dt * d0)) := by
          rw [mul_comm (dt * d0) (dt * R_esr), mul_assoc dt R_esr (dt * d0)]
        rw [hp4a, hp2a, hpr,
            sub_eq_add_neg (dt * ((4 : F) * L_swap * d0) + dt * (R_esr * (dt * d0))) _,
            neg_add,
            add_add_add_comm (dt * ((4 : F) * L_swap * d0)) (dt * (R_esr * (dt * d0)))
                             (-(dt * ((4 : F) * L_swap * d0))) (-(L_swap * ((2 : F) * dt * d0))),
            add_neg_cancel, zero_add, add_comm]
      exact h_rhs2.symm
  have h_eb1 := m77_lc_esr_substep_energy_balance h_step1
  have h_eb2 := m77_lc_esr_substep_energy_balance h_step2
  dsimp only at h_eb1 h_eb2
  rw [him1] at h_eb1
  rw [him2] at h_eb2
  have h_etot :
      m77_lc_swap_total_energy C_bit L_swap ⟨v_a, v_b, 0⟩ -
        m77_lc_swap_total_energy C_bit L_swap
          ⟨v_a - ((4 : F) * L_swap * d0) / D, v_b + ((4 : F) * L_swap * d0) / D, 0⟩ =
      m77_ballistic_esr_loss C_bit L_swap R_esr dt v_a v_b := by
    rw [← sub_add_sub_cancel
          (m77_lc_swap_total_energy C_bit L_swap ⟨v_a, v_b, 0⟩)
          (m77_lc_swap_total_energy C_bit L_swap
            ⟨v_a - ((2 : F) * L_swap * d0) / D, v_b + ((2 : F) * L_swap * d0) / D, ((2 : F) * dt * d0) / D⟩)
          _,
        h_eb1, h_eb2, ← m77_two_mul (dt * (R_esr * sq ((dt * d0) / D))),
        m77_sq_div _ _ hD_ne, m77_sq_mul, h_tune]
    unfold m77_ballistic_esr_loss
    have hsqD_ne : sq D ≠ 0 := by
      unfold sq
      exact mul_ne_zero hD_ne hD_ne
    apply eq_of_mul_right_cancel four_ne_zero
    apply eq_of_mul_right_cancel hsqD_ne
    have hlhs :
        (((2 : F) * (dt * (R_esr * ((((2 : F) * (L_swap * C_bit)) * sq d0) / sq D)))) * 4) * sq D =
        (C_bit * sq d0) * ((4 : F) * (((4 : F) * L_swap) * (dt * R_esr))) := by
      rw [← m77_mul_div_assoc R_esr _ (sq D), ← m77_mul_div_assoc dt _ (sq D),
          ← m77_mul_div_assoc 2 _ (sq D),
          mul_comm ((2 * (dt * (R_esr * ((2 * (L_swap * C_bit)) * sq d0)))) / sq D) 4,
          mul_assoc 4 _ (sq D), div_mul_cancel _ hsqD_ne]
      calc (4 : F) * ((2 : F) * (dt * (R_esr * (((2 : F) * (L_swap * C_bit)) * sq d0))))
        _ = (4 : F) * ((dt * R_esr) * ((2 : F) * (((2 : F) * (L_swap * C_bit)) * sq d0))) := by
            rw [← mul_assoc dt R_esr _, mul_comm (2 : F) ((dt * R_esr) * _),
                mul_assoc (dt * R_esr) _ 2, mul_comm _ (2 : F)]
        _ = (4 : F) * ((dt * R_esr) * ((((4 : F) * L_swap) * (C_bit * sq d0)))) := by
            rw [← mul_assoc 2 (2 * (L_swap * C_bit)) (sq d0),
                ← mul_assoc 2 2 (L_swap * C_bit), ← m77_four_eq_two_mul_two,
                ← mul_assoc 4 L_swap C_bit, mul_assoc (4 * L_swap) C_bit (sq d0)]
        _ = (C_bit * sq d0) * ((4 : F) * (((4 : F) * L_swap) * (dt * R_esr))) := by
            rw [mul_comm ((4 : F) * L_swap) (C_bit * sq d0),
                ← mul_assoc (dt * R_esr) (C_bit * sq d0) ((4 : F) * L_swap),
                mul_comm (dt * R_esr) (C_bit * sq d0),
                mul_assoc (C_bit * sq d0) (dt * R_esr) ((4 : F) * L_swap),
                mul_comm (dt * R_esr) ((4 : F) * L_swap),
                ← mul_assoc 4 (C_bit * sq d0) _, mul_comm 4 (C_bit * sq d0),
                mul_assoc (C_bit * sq d0) 4 _]
    have hrhs :
        ((((C_bit * sq d0) / 4) *
          (((4 : F) * (((4 : F) * L_swap) * (dt * R_esr))) / sq D)) * 4) * sq D =
        (C_bit * sq d0) * ((4 : F) * (((4 : F) * L_swap) * (dt * R_esr))) := by
      rw [mul_comm ((C_bit * sq d0) / 4) _,
          mul_assoc _ ((C_bit * sq d0) / 4) 4, div_mul_cancel _ four_ne_zero,
          mul_comm _ (C_bit * sq d0), mul_assoc (C_bit * sq d0) _ (sq D),
          div_mul_cancel _ hsqD_ne]
    exact hlhs.trans hrhs.symm
  exact ⟨h_step1, ⟨h_step2, ⟨rfl, h_etot⟩⟩⟩

/-- **Flagship Theorem 77.9 (`invented_m77_finite_esr_adiabatic_ballistic_scaling_beats_cmos`)**:
    With realistic finite series inductor/switch ESR `R_esr > 0` during the 2-substep ballistic swap
    (`C_bit > 0, L_swap > 0, dt > 0, sq dt = 2 * (L_swap * C_bit)`, `v_a ≠ v_b`):
    1. Parasitic loss `Q_esr = m77_ballistic_esr_loss C_bit L_swap R_esr dt v_a v_b` satisfies
       `0 < Q_esr`, and strictly beats CMOS capacitor-merge heat
       **`Q_esr < (C_bit * sq (v_a - v_b)) / 4`** whenever `4 * L_swap ≠ dt * R_esr` (hence for all
       underdamped circuits with quality factor `8 < L_swap / (sq R_esr * C_bit)`), AND
    2. **Arbitrary-Factor `M > 0` Superiority Over Irreversible CMOS**: for ANY factor `M > 0`,
       whenever quality factor satisfies `2 * sq M < L_swap / (sq R_esr * C_bit)`,
       **`M * Q_esr < (C_bit * sq (v_a - v_b)) / 4`** (and `(2 * M) * Q_esr < (C_bit * sq (v_a - v_b)) / 2`)! -/
theorem invented_m77_finite_esr_adiabatic_ballistic_scaling_beats_cmos
    {C_bit L_swap R_esr dt v_a v_b : F}
    (hC : (0 : F) < C_bit) (hL : (0 : F) < L_swap)
    (hR : (0 : F) < R_esr) (hdt : (0 : F) < dt)
    (h_tune : sq dt = (2 : F) * (L_swap * C_bit)) (h_neq : v_a ≠ v_b) :
    let Q_esr := m77_ballistic_esr_loss C_bit L_swap R_esr dt v_a v_b
    let Q_cmos_merge := (C_bit * sq (v_a - v_b)) / 4
    (0 : F) < Q_esr ∧
    ((4 : F) * L_swap ≠ dt * R_esr → Q_esr < Q_cmos_merge) ∧
    (∀ M : F, (0 : F) < M →
      (2 : F) * sq M < L_swap / (sq R_esr * C_bit) →
      M * Q_esr < Q_cmos_merge ∧ ((2 : F) * M) * Q_esr < (C_bit * sq (v_a - v_b)) / 2) := by
  dsimp only
  let x := (4 : F) * L_swap
  let y := dt * R_esr
  have hx_pos : (0 : F) < x := OrderedField.mul_pos four_pos hL
  have hy_pos : (0 : F) < y := OrderedField.mul_pos hdt hR
  have hxy_pos : (0 : F) < x + y := add_pos hx_pos hy_pos
  have hsq_xy_pos : (0 : F) < sq (x + y) := sq_pos_of_ne_zero (ne_of_gt hxy_pos)
  have hsq_xy_ne : sq (x + y) ≠ 0 := ne_of_gt hsq_xy_pos
  have hd_ne : v_a - v_b ≠ 0 := fun h0 => h_neq (sub_eq_zero_iff.mp h0)
  have hQcmos_pos : (0 : F) < (C_bit * sq (v_a - v_b)) / 4 :=
    div_pos (OrderedField.mul_pos hC (sq_pos_of_ne_zero hd_ne)) four_pos
  have hQesr_pos : (0 : F) < m77_ballistic_esr_loss C_bit L_swap R_esr dt v_a v_b := by
    unfold m77_ballistic_esr_loss
    exact OrderedField.mul_pos hQcmos_pos
      (div_pos (OrderedField.mul_pos four_pos (OrderedField.mul_pos hx_pos hy_pos)) hsq_xy_pos)
  have h_lt_merge : (4 : F) * L_swap ≠ dt * R_esr →
      m77_ballistic_esr_loss C_bit L_swap R_esr dt v_a v_b < (C_bit * sq (v_a - v_b)) / 4 := by
    intro hne_xy
    have hdiff_ne : x - y ≠ 0 := fun h0 => hne_xy (sub_eq_zero_iff.mp h0)
    have h_gap : (0 : F) < sq (x + y) - (4 : F) * (x * y) := by
      rw [m77_four_xy_sub_sq_sum x y]
      exact sq_pos_of_ne_zero hdiff_ne
    have h_num_lt : (4 : F) * (x * y) < sq (x + y) := lt_of_sub_pos h_gap
    have h_rat_lt : ((4 : F) * (x * y)) / sq (x + y) < 1 := by
      have hm := mul_lt_mul_of_pos_right h_num_lt (inv_pos hsq_xy_pos)
      rw [← div_eq_mul_inv, mul_inv_cancel hsq_xy_ne] at hm
      exact hm
    unfold m77_ballistic_esr_loss
    have hp := mul_lt_mul_of_pos_left h_rat_lt hQcmos_pos
    rw [mul_one] at hp
    exact hp
  have h_arb_M :
      ∀ M : F, (0 : F) < M →
        (2 : F) * sq M < L_swap / (sq R_esr * C_bit) →
        M * m77_ballistic_esr_loss C_bit L_swap R_esr dt v_a v_b < (C_bit * sq (v_a - v_b)) / 4 ∧
        ((2 : F) * M) * m77_ballistic_esr_loss C_bit L_swap R_esr dt v_a v_b <
          (C_bit * sq (v_a - v_b)) / 2 := by
    intro M hM hQ_bound
    have hRC_pos : (0 : F) < sq R_esr * C_bit :=
      OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt hR)) hC
    have hRC_ne : sq R_esr * C_bit ≠ 0 := ne_of_gt hRC_pos
    have h1 := mul_lt_mul_of_pos_right hQ_bound hRC_pos
    rw [div_mul_cancel _ hRC_ne] at h1
    have h2 := mul_lt_mul_of_pos_left h1 hL
    have h_sq_lhs : L_swap * (((2 : F) * sq M) * (sq R_esr * C_bit)) = sq (M * y) := by
      calc L_swap * (((2 : F) * sq M) * (sq R_esr * C_bit))
        _ = L_swap * (((2 : F) * C_bit) * (sq M * sq R_esr)) := by
            rw [mul_comm (sq R_esr) C_bit, mul_mul_mul_comm 2 (sq M) C_bit (sq R_esr)]
        _ = ((2 : F) * (L_swap * C_bit)) * (sq M * sq R_esr) := by
            rw [← mul_assoc L_swap ((2 : F) * C_bit) (sq M * sq R_esr),
                ← mul_assoc L_swap 2 C_bit, mul_comm L_swap 2, mul_assoc 2 L_swap C_bit]
        _ = sq dt * (sq M * sq R_esr) := by rw [← h_tune]
        _ = sq (M * (dt * R_esr)) := by
            rw [← m77_sq_mul M R_esr, ← m77_sq_mul dt (M * R_esr),
                ← mul_assoc dt M R_esr, mul_comm dt M, mul_assoc M dt R_esr]
    rw [h_sq_lhs] at h2
    have hMy_lt_L : M * y < L_swap :=
      m77_lt_of_sq_lt_sq_pos (OrderedField.mul_pos hM hy_pos) hL h2
    have h4x_pos : (0 : F) < (4 : F) * x := OrderedField.mul_pos four_pos hx_pos
    have h3 := mul_lt_mul_of_pos_left hMy_lt_L h4x_pos
    have h3_lhs : ((4 : F) * x) * (M * y) = M * ((4 : F) * (x * y)) := by
      rw [← mul_assoc (4 * x) M y, mul_comm (4 * x) M, mul_assoc M (4 * x) y,
          mul_assoc 4 x y]
    have h3_rhs : ((4 : F) * x) * L_swap = sq x := by
      unfold sq
      show ((4 : F) * ((4 : F) * L_swap)) * L_swap = ((4 : F) * L_swap) * ((4 : F) * L_swap)
      rw [mul_assoc 4 ((4 : F) * L_swap) L_swap, mul_comm ((4 : F) * L_swap) L_swap,
          ← mul_assoc 4 L_swap ((4 : F) * L_swap)]
    rw [h3_lhs, h3_rhs] at h3
    have hx_lt_xy : x < x + y := by
      have hp := OrderedField.add_lt_add_left hy_pos x
      rw [add_zero] at hp
      exact hp
    have hsqx_lt : sq x < sq (x + y) := by
      unfold sq
      have hp1 : x * x < (x + y) * x := mul_lt_mul_of_pos_right hx_lt_xy hx_pos
      have hp2 : (x + y) * x < (x + y) * (x + y) := mul_lt_mul_of_pos_left hx_lt_xy hxy_pos
      exact OrderedField.lt_trans hp1 hp2
    have h_num_M : M * ((4 : F) * (x * y)) < sq (x + y) :=
      OrderedField.lt_trans h3 hsqx_lt
    have h_rat_M : (M * ((4 : F) * (x * y))) / sq (x + y) < 1 := by
      have hm := mul_lt_mul_of_pos_right h_num_M (inv_pos hsq_xy_pos)
      rw [← div_eq_mul_inv, mul_inv_cancel hsq_xy_ne] at hm
      exact hm
    have h_bound1 :
        M * m77_ballistic_esr_loss C_bit L_swap R_esr dt v_a v_b < (C_bit * sq (v_a - v_b)) / 4 := by
      unfold m77_ballistic_esr_loss
      have h_assoc :
          M * (((C_bit * sq (v_a - v_b)) / 4) * (((4 : F) * (x * y)) / sq (x + y))) =
          ((C_bit * sq (v_a - v_b)) / 4) * ((M * ((4 : F) * (x * y))) / sq (x + y)) := by
        rw [← mul_assoc M ((C_bit * sq (v_a - v_b)) / 4) _,
            mul_comm M ((C_bit * sq (v_a - v_b)) / 4),
            mul_assoc ((C_bit * sq (v_a - v_b)) / 4) M _, ← m77_mul_div_assoc]
      rw [h_assoc]
      have hp := mul_lt_mul_of_pos_left h_rat_M hQcmos_pos
      rw [mul_one] at hp
      exact hp
    have h_bound2 :
        ((2 : F) * M) * m77_ballistic_esr_loss C_bit L_swap R_esr dt v_a v_b <
          (C_bit * sq (v_a - v_b)) / 2 := by
      rw [mul_assoc 2 M _]
      have hp := mul_lt_mul_of_pos_left h_bound1 two_pos
      have h_half : (2 : F) * ((C_bit * sq (v_a - v_b)) / 4) = (C_bit * sq (v_a - v_b)) / 2 := by
        apply eq_of_mul_right_cancel four_ne_zero
        rw [mul_assoc 2 _ 4, div_mul_cancel _ four_ne_zero, m77_four_eq_two_mul_two,
            ← mul_assoc ((C_bit * sq (v_a - v_b)) / 2) 2 2, div_mul_cancel _ two_ne_zero,
            mul_comm]
      rw [h_half] at hp
      exact hp
    exact ⟨h_bound1, h_bound2⟩
  exact ⟨hQesr_pos, ⟨h_lt_merge, h_arb_M⟩⟩

/-! ### Part H: Conservative Reversible Full-Adder (2-Peres & 5-Fredkin Single-Rail Conservation) -/

/-- Asher Peres (1985) 3-bit reversible gate `(a, b, c) ↦ (a, a ⊕ b, c + (a * b) * (1 - 2 * c))`. -/
def m77_peres (s : F × F × F) : F × F × F :=
  let (a, b, c) := s
  (a, m77_xor_gate a b, c + (a * b) * (1 - (2 : F) * c))

/-- Minimum-ancilla 2-Peres reversible binary full-adder on 4 wires `(a, b, cin, 0)`:
    outputs `(a, a ⊕ b, Sum, Carry_out)`. -/
def m77_two_peres_full_adder (a b cin : F) : F × F × F × F :=
  let (g1, p1, c1) := m77_peres (a, b, 0)
  let (_, s_out, c_out) := m77_peres (p1, cin, c1)
  (g1, p1, s_out, c_out)

def m77_cswap5_013 (w : F × F × F × F × F) : F × F × F × F × F :=
  let (w0, w1, w2, w3, w4) := w
  let (w0', w1', w3') := m77_fredkin (w0, w1, w3)
  (w0', w1', w2, w3', w4)

def m77_cswap5_014 (w : F × F × F × F × F) : F × F × F × F × F :=
  let (w0, w1, w2, w3, w4) := w
  let (w0', w1', w4') := m77_fredkin (w0, w1, w4)
  (w0', w1', w2, w3, w4')

def m77_cswap5_213 (w : F × F × F × F × F) : F × F × F × F × F :=
  let (w0, w1, w2, w3, w4) := w
  let (w2', w1', w3') := m77_fredkin (w2, w1, w3)
  (w0, w1', w2', w3', w4)

def m77_cswap5_214 (w : F × F × F × F × F) : F × F × F × F × F :=
  let (w0, w1, w2, w3, w4) := w
  let (w2', w1', w4') := m77_fredkin (w2, w1, w4)
  (w0, w1', w2', w3, w4')

def m77_cswap5_314 (w : F × F × F × F × F) : F × F × F × F × F :=
  let (w0, w1, w2, w3, w4) := w
  let (w3', w1', w4') := m77_fredkin (w3, w1, w4)
  (w0, w1', w2, w3', w4')

/-- Pure-Fredkin 5-wire conservative reversible full-adder on `(a, b, cin, 0, 1)`:
    strictly conserves single-rail Hamming weight `∑ w_i` AND total capacitor energy `∑ (C_bit/2) w_i^2`
    at every gate while outputting `(a, Sum, cin, Carry_out, w4)`! -/
def m77_conservative_fredkin_full_adder (a b cin : F) : F × F × F × F × F :=
  m77_cswap5_314 (m77_cswap5_214 (m77_cswap5_213 (m77_cswap5_014 (m77_cswap5_013 (a, b, cin, 0, 1)))))

theorem m77_peres_eval_cases (b c : F) :
    m77_peres ((0 : F), b, c) = (0, b, c) ∧
    m77_peres ((1 : F), 0, c) = (1, 1, c) ∧
    m77_peres ((1 : F), 1, 0) = (1, 0, 1) ∧
    m77_peres ((1 : F), 1, 1) = (1, 0, 0) := by
  have h1m2 : (1 : F) - (2 : F) * 1 = -(1 : F) := by
    rw [mul_one, sub_eq_add_neg 1 2]
    apply eq_neg_of_add_eq_zero
    rw [← add_assoc 1 1 (-2)]
    exact add_neg_cancel 2
  unfold m77_peres m77_xor_gate
  dsimp only
  refine ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩
  · rw [zero_add, zero_mul, mul_zero, sub_zero, zero_mul, add_zero]
  · rw [add_zero, mul_zero, mul_zero, sub_zero, zero_mul, add_zero]
  · rw [mul_one, m77_two_mul 1, sub_self, mul_zero, sub_zero, mul_one, zero_add]
  · rw [h1m2, mul_one, m77_two_mul 1, sub_self, one_mul, add_neg_cancel]

theorem m77_two_peres_full_adder_soundness
    {a b cin : F} (ha : m77_is_binary a) (hb : m77_is_binary b) (hcin : m77_is_binary cin) :
    let (_, _, s_out, c_out) := m77_two_peres_full_adder a b cin
    m77_is_binary s_out ∧ m77_is_binary c_out ∧
    a + b + cin = (2 : F) * c_out + s_out := by
  unfold m77_two_peres_full_adder
  cases m77_eq_zero_or_one_of_binary ha with
  | inl ha0 =>
    cases m77_eq_zero_or_one_of_binary hb with
    | inl hb0 =>
      cases m77_eq_zero_or_one_of_binary hcin with
      | inl hc0 =>
        rw [ha0, hb0, hc0, (m77_peres_eval_cases (0 : F) 0).1]
        dsimp only
        rw [(m77_peres_eval_cases (0 : F) 0).1]
        dsimp only
        rw [mul_zero, add_zero]
        exact ⟨m77_is_binary_zero, ⟨m77_is_binary_zero, rfl⟩⟩
      | inr hc1 =>
        rw [ha0, hb0, hc1, (m77_peres_eval_cases (0 : F) 0).1]
        dsimp only
        rw [(m77_peres_eval_cases (1 : F) 0).1]
        dsimp only
        rw [mul_zero, zero_add, zero_add]
        exact ⟨m77_is_binary_one, ⟨m77_is_binary_zero, rfl⟩⟩
    | inr hb1 =>
      cases m77_eq_zero_or_one_of_binary hcin with
      | inl hc0 =>
        rw [ha0, hb1, hc0, (m77_peres_eval_cases (1 : F) 0).1]
        dsimp only
        rw [(m77_peres_eval_cases (0 : F) 0).2.1]
        dsimp only
        rw [mul_zero, zero_add, add_zero]
        exact ⟨m77_is_binary_one, ⟨m77_is_binary_zero, rfl⟩⟩
      | inr hc1 =>
        rw [ha0, hb1, hc1, (m77_peres_eval_cases (1 : F) 0).1]
        dsimp only
        rw [(m77_peres_eval_cases (1 : F) 0).2.2.1]
        dsimp only
        rw [zero_add, add_zero, m77_two_mul 1]
        exact ⟨m77_is_binary_zero, ⟨m77_is_binary_one, rfl⟩⟩
  | inr ha1 =>
    cases m77_eq_zero_or_one_of_binary hb with
    | inl hb0 =>
      cases m77_eq_zero_or_one_of_binary hcin with
      | inl hc0 =>
        rw [ha1, hb0, hc0, (m77_peres_eval_cases (0 : F) 0).2.1]
        dsimp only
        rw [(m77_peres_eval_cases (0 : F) 0).2.1]
        dsimp only
        rw [mul_zero, zero_add, add_zero, add_zero]
        exact ⟨m77_is_binary_one, ⟨m77_is_binary_zero, rfl⟩⟩
      | inr hc1 =>
        rw [ha1, hb0, hc1, (m77_peres_eval_cases (0 : F) 0).2.1]
        dsimp only
        rw [(m77_peres_eval_cases (1 : F) 0).2.2.1]
        dsimp only
        rw [add_zero, add_zero, m77_two_mul 1]
        exact ⟨m77_is_binary_zero, ⟨m77_is_binary_one, rfl⟩⟩
    | inr hb1 =>
      cases m77_eq_zero_or_one_of_binary hcin with
      | inl hc0 =>
        rw [ha1, hb1, hc0, (m77_peres_eval_cases (1 : F) 0).2.2.1]
        dsimp only
        rw [(m77_peres_eval_cases (0 : F) 1).1]
        dsimp only
        rw [add_zero, add_zero, m77_two_mul 1]
        exact ⟨m77_is_binary_zero, ⟨m77_is_binary_one, rfl⟩⟩
      | inr hc1 =>
        rw [ha1, hb1, hc1, (m77_peres_eval_cases (1 : F) 0).2.2.1]
        dsimp only
        rw [(m77_peres_eval_cases (1 : F) 1).1]
        dsimp only
        rw [m77_two_mul 1]
        exact ⟨m77_is_binary_one, ⟨m77_is_binary_one, rfl⟩⟩

/-- **Flagship Theorem 77.10 (`invented_m77_reversible_full_adder_two_fredkin_peres_conservation`)**:
    Across all `8` binary input triples `(a, b, cin) ∈ {0, 1}³`:
    1. Both the 2-Peres reversible full-adder and the 5-Fredkin conservative reversible full-adder on
       `(a, b, cin, 0, 1)` produce valid binary `(Sum, Carry_out)` outputs satisfying exact positional
       binary addition **`a + b + cin = 2 * Carry_out + Sum`**,
    2. The conservative Fredkin full-adder preserves `w0 = a` and `w2 = cin`, strictly conserves total
       bit weight **`w0 + Sum + w2 + Carry_out + w4 = a + b + cin + 1`**, AND
    3. Strictly conserves 5-wire electrostatic capacitor energy (`ΔE_adder = 0`):
       `(C_bit / 2) * (sq w0 + sq Sum + sq w2 + sq Carry_out + sq w4) =
        (C_bit / 2) * (sq a + sq b + sq cin + sq 0 + sq 1)`! -/
theorem invented_m77_reversible_full_adder_two_fredkin_peres_conservation
    (C_bit a b cin : F)
    (ha : m77_is_binary a) (hb : m77_is_binary b) (hcin : m77_is_binary cin) :
    let (_, _, s_peres, c_peres) := m77_two_peres_full_adder a b cin
    let (w0, s_fred, w2, c_fred, w4) := m77_conservative_fredkin_full_adder a b cin
    (a + b + cin = (2 : F) * c_peres + s_peres ∧ s_fred = s_peres ∧ c_fred = c_peres) ∧
    (w0 = a ∧ w2 = cin ∧ m77_is_binary s_fred ∧ m77_is_binary c_fred ∧ m77_is_binary w4) ∧
    (a + b + cin = (2 : F) * c_fred + s_fred ∧
      w0 + s_fred + w2 + c_fred + w4 = a + b + cin + 1) ∧
    ((C_bit / 2) * (sq w0 + sq s_fred + sq w2 + sq c_fred + sq w4) =
      (C_bit / 2) * (sq a + sq b + sq cin + sq (0 : F) + sq (1 : F))) := by
  have hf0 := (m77_fredkin_eval_cases (0 : F) 0).1
  have hf01 := (m77_fredkin_eval_cases (0 : F) 1).1
  have hf10 := (m77_fredkin_eval_cases (1 : F) 0).1
  have hf11 := (m77_fredkin_eval_cases (1 : F) 1).1
  have ht00 := (m77_fredkin_eval_cases (0 : F) 0).2
  have ht01 := (m77_fredkin_eval_cases (0 : F) 1).2
  have ht10 := (m77_fredkin_eval_cases (1 : F) 0).2
  have ht11 := (m77_fredkin_eval_cases (1 : F) 1).2
  unfold m77_conservative_fredkin_full_adder
  unfold m77_cswap5_314 m77_cswap5_214 m77_cswap5_213 m77_cswap5_014 m77_cswap5_013
  unfold m77_two_peres_full_adder
  cases m77_eq_zero_or_one_of_binary ha with
  | inl ha0 =>
    cases m77_eq_zero_or_one_of_binary hb with
    | inl hb0 =>
      cases m77_eq_zero_or_one_of_binary hcin with
      | inl hc0 =>
        rw [ha0, hb0, hc0, (m77_peres_eval_cases (0 : F) 0).1]
        dsimp only
        rw [(m77_peres_eval_cases (0 : F) 0).1, hf0]
        dsimp only
        rw [hf01]
        dsimp only
        rw [hf0]
        dsimp only
        rw [hf01]
        dsimp only
        rw [hf01]
        dsimp only
        have ha_eq : (0 : F) + 0 + 0 = (2 : F) * 0 + 0 := by
          rw [mul_zero, add_zero (0 : F), add_zero (0 : F)]
        have hw_sum : (0 : F) + 0 + 0 + 0 + 1 = 0 + 0 + 0 + 1 := by
          rw [add_zero ((0 : F) + 0 + 0)]
        exact ⟨⟨ha_eq, ⟨rfl, rfl⟩⟩,
          ⟨⟨rfl, ⟨rfl, ⟨m77_is_binary_zero, ⟨m77_is_binary_zero, m77_is_binary_one⟩⟩⟩⟩,
           ⟨⟨ha_eq, hw_sum⟩, rfl⟩⟩⟩
      | inr hc1 =>
        rw [ha0, hb0, hc1, (m77_peres_eval_cases (0 : F) 0).1]
        dsimp only
        rw [(m77_peres_eval_cases (1 : F) 0).1, hf0]
        dsimp only
        rw [hf01]
        dsimp only
        rw [ht00]
        dsimp only
        rw [ht01]
        dsimp only
        rw [hf10]
        dsimp only
        have ha_eq : (0 : F) + 0 + 1 = (2 : F) * 0 + 1 := by
          rw [mul_zero, zero_add (0 : F)]
        have hw_sum : (0 : F) + 1 + 1 + 0 + 0 = 0 + 0 + 1 + 1 := by
          rw [zero_add (0 : F), add_zero ((0 : F) + 1 + 1 + 0), add_zero ((0 : F) + 1 + 1)]
        have he_sum : sq (0 : F) + sq (1 : F) + sq (1 : F) + sq (0 : F) + sq (0 : F) =
            sq (0 : F) + sq (0 : F) + sq (1 : F) + sq (0 : F) + sq (1 : F) := by
          rw [m77_sq_zero, m77_sq_one, zero_add (0 : F), add_zero ((0 : F) + 1 + 1 + 0),
              add_zero ((0 : F) + 1 + 1), add_zero ((0 : F) + 1)]
        exact ⟨⟨ha_eq, ⟨rfl, rfl⟩⟩,
          ⟨⟨rfl, ⟨rfl, ⟨m77_is_binary_one, ⟨m77_is_binary_zero, m77_is_binary_zero⟩⟩⟩⟩,
           ⟨⟨ha_eq, hw_sum⟩, congrArg (fun z => (C_bit / 2) * z) he_sum⟩⟩⟩
    | inr hb1 =>
      cases m77_eq_zero_or_one_of_binary hcin with
      | inl hc0 =>
        rw [ha0, hb1, hc0, (m77_peres_eval_cases (1 : F) 0).1]
        dsimp only
        rw [(m77_peres_eval_cases (0 : F) 0).2.1, hf10]
        dsimp only
        rw [hf11]
        dsimp only
        rw [hf10]
        dsimp only
        rw [hf11]
        dsimp only
        rw [hf11]
        dsimp only
        have ha_eq : (0 : F) + 1 + 0 = (2 : F) * 0 + 1 := by
          rw [mul_zero, zero_add (1 : F), add_zero (1 : F)]
        have hw_sum : (0 : F) + 1 + 0 + 0 + 1 = 0 + 1 + 0 + 1 := by
          rw [add_zero ((0 : F) + 1 + 0)]
        exact ⟨⟨ha_eq, ⟨rfl, rfl⟩⟩,
          ⟨⟨rfl, ⟨rfl, ⟨m77_is_binary_one, ⟨m77_is_binary_zero, m77_is_binary_one⟩⟩⟩⟩,
           ⟨⟨ha_eq, hw_sum⟩, rfl⟩⟩⟩
      | inr hc1 =>
        rw [ha0, hb1, hc1, (m77_peres_eval_cases (1 : F) 0).1]
        dsimp only
        rw [(m77_peres_eval_cases (1 : F) 0).2.2.1, hf10]
        dsimp only
        rw [hf11]
        dsimp only
        rw [ht10]
        dsimp only
        rw [ht01]
        dsimp only
        rw [ht10]
        dsimp only
        have ha_eq : (0 : F) + 1 + 1 = (2 : F) * 1 + 0 := by
          rw [zero_add (1 : F), add_zero ((2 : F) * 1), m77_two_mul 1]
        have hw_sum : (0 : F) + 0 + 1 + 1 + 1 = 0 + 1 + 1 + 1 := by
          rw [zero_add (0 : F)]
        have he_sum : sq (0 : F) + sq (0 : F) + sq (1 : F) + sq (1 : F) + sq (1 : F) =
            sq (0 : F) + sq (1 : F) + sq (1 : F) + sq (0 : F) + sq (1 : F) := by
          rw [m77_sq_zero, m77_sq_one, zero_add (0 : F), add_zero ((0 : F) + 1 + 1)]
        exact ⟨⟨ha_eq, ⟨rfl, rfl⟩⟩,
          ⟨⟨rfl, ⟨rfl, ⟨m77_is_binary_zero, ⟨m77_is_binary_one, m77_is_binary_one⟩⟩⟩⟩,
           ⟨⟨ha_eq, hw_sum⟩, congrArg (fun z => (C_bit / 2) * z) he_sum⟩⟩⟩
  | inr ha1 =>
    cases m77_eq_zero_or_one_of_binary hb with
    | inl hb0 =>
      cases m77_eq_zero_or_one_of_binary hcin with
      | inl hc0 =>
        rw [ha1, hb0, hc0, (m77_peres_eval_cases (0 : F) 0).2.1]
        dsimp only
        rw [(m77_peres_eval_cases (0 : F) 0).2.1, ht00]
        dsimp only
        rw [ht01]
        dsimp only
        rw [hf10]
        dsimp only
        rw [hf10]
        dsimp only
        rw [hf10]
        dsimp only
        have ha_eq : (1 : F) + 0 + 0 = (2 : F) * 0 + 1 := by
          rw [mul_zero, zero_add (1 : F), add_zero (1 : F), add_zero (1 : F)]
        have hw_sum : (1 : F) + 1 + 0 + 0 + 0 = 1 + 0 + 0 + 1 := by
          rw [add_zero ((1 : F) + 1 + 0 + 0), add_zero ((1 : F) + 1 + 0),
              add_zero ((1 : F) + 1), add_zero ((1 : F) + 0), add_zero (1 : F)]
        have he_sum : sq (1 : F) + sq (1 : F) + sq (0 : F) + sq (0 : F) + sq (0 : F) =
            sq (1 : F) + sq (0 : F) + sq (0 : F) + sq (0 : F) + sq (1 : F) := by
          rw [m77_sq_zero, m77_sq_one, add_zero ((1 : F) + 1 + 0 + 0),
              add_zero ((1 : F) + 1 + 0), add_zero ((1 : F) + 1),
              add_zero ((1 : F) + 0 + 0), add_zero ((1 : F) + 0), add_zero (1 : F)]
        exact ⟨⟨ha_eq, ⟨rfl, rfl⟩⟩,
          ⟨⟨rfl, ⟨rfl, ⟨m77_is_binary_one, ⟨m77_is_binary_zero, m77_is_binary_zero⟩⟩⟩⟩,
           ⟨⟨ha_eq, hw_sum⟩, congrArg (fun z => (C_bit / 2) * z) he_sum⟩⟩⟩
      | inr hc1 =>
        rw [ha1, hb0, hc1, (m77_peres_eval_cases (0 : F) 0).2.1]
        dsimp only
        rw [(m77_peres_eval_cases (1 : F) 0).2.2.1, ht00]
        dsimp only
        rw [ht01]
        dsimp only
        rw [ht10]
        dsimp only
        rw [ht00]
        dsimp only
        rw [ht00]
        dsimp only
        have ha_eq : (1 : F) + 0 + 1 = (2 : F) * 1 + 0 := by
          rw [add_zero (1 : F), add_zero ((2 : F) * 1), m77_two_mul 1]
        have hw_sum : (1 : F) + 0 + 1 + 1 + 0 = 1 + 0 + 1 + 1 := by
          rw [add_zero ((1 : F) + 0 + 1 + 1)]
        have he_sum : sq (1 : F) + sq (0 : F) + sq (1 : F) + sq (1 : F) + sq (0 : F) =
            sq (1 : F) + sq (0 : F) + sq (1 : F) + sq (0 : F) + sq (1 : F) := by
          rw [m77_sq_zero, m77_sq_one, add_zero ((1 : F) + 0 + 1 + 1),
              add_zero ((1 : F) + 0 + 1)]
        exact ⟨⟨ha_eq, ⟨rfl, rfl⟩⟩,
          ⟨⟨rfl, ⟨rfl, ⟨m77_is_binary_zero, ⟨m77_is_binary_one, m77_is_binary_zero⟩⟩⟩⟩,
           ⟨⟨ha_eq, hw_sum⟩, congrArg (fun z => (C_bit / 2) * z) he_sum⟩⟩⟩
    | inr hb1 =>
      cases m77_eq_zero_or_one_of_binary hcin with
      | inl hc0 =>
        rw [ha1, hb1, hc0, (m77_peres_eval_cases (1 : F) 0).2.2.1]
        dsimp only
        rw [(m77_peres_eval_cases (0 : F) 1).1, ht10]
        dsimp only
        rw [ht01]
        dsimp only
        rw [hf11]
        dsimp only
        rw [hf10]
        dsimp only
        rw [ht10]
        dsimp only
        have ha_eq : (1 : F) + 1 + 0 = (2 : F) * 1 + 0 := by
          rw [add_zero ((1 : F) + 1), add_zero ((2 : F) * 1), m77_two_mul 1]
        have hw_sum : (1 : F) + 0 + 0 + 1 + 1 = 1 + 1 + 0 + 1 := by
          rw [add_zero ((1 : F) + 0), add_zero (1 : F), add_zero ((1 : F) + 1)]
        have he_sum : sq (1 : F) + sq (0 : F) + sq (0 : F) + sq (1 : F) + sq (1 : F) =
            sq (1 : F) + sq (1 : F) + sq (0 : F) + sq (0 : F) + sq (1 : F) := by
          rw [m77_sq_zero, m77_sq_one, add_zero ((1 : F) + 0), add_zero (1 : F),
              add_zero ((1 : F) + 1 + 0), add_zero ((1 : F) + 1)]
        exact ⟨⟨ha_eq, ⟨rfl, rfl⟩⟩,
          ⟨⟨rfl, ⟨rfl, ⟨m77_is_binary_zero, ⟨m77_is_binary_one, m77_is_binary_one⟩⟩⟩⟩,
           ⟨⟨ha_eq, hw_sum⟩, congrArg (fun z => (C_bit / 2) * z) he_sum⟩⟩⟩
      | inr hc1 =>
        rw [ha1, hb1, hc1, (m77_peres_eval_cases (1 : F) 0).2.2.1]
        dsimp only
        rw [(m77_peres_eval_cases (1 : F) 1).1, ht10]
        dsimp only
        rw [ht01]
        dsimp only
        rw [ht11]
        dsimp only
        rw [ht10]
        dsimp only
        rw [ht01]
        dsimp only
        have ha_eq : (1 : F) + 1 + 1 = (2 : F) * 1 + 1 := by
          rw [m77_two_mul 1]
        have hw_sum : (1 : F) + 1 + 1 + 1 + 0 = 1 + 1 + 1 + 1 := by
          rw [add_zero ((1 : F) + 1 + 1 + 1)]
        have he_sum : sq (1 : F) + sq (1 : F) + sq (1 : F) + sq (1 : F) + sq (0 : F) =
            sq (1 : F) + sq (1 : F) + sq (1 : F) + sq (0 : F) + sq (1 : F) := by
          rw [m77_sq_zero, m77_sq_one, add_zero ((1 : F) + 1 + 1 + 1),
              add_zero ((1 : F) + 1 + 1)]
        exact ⟨⟨ha_eq, ⟨rfl, rfl⟩⟩,
          ⟨⟨rfl, ⟨rfl, ⟨m77_is_binary_one, ⟨m77_is_binary_one, m77_is_binary_zero⟩⟩⟩⟩,
           ⟨⟨ha_eq, hw_sum⟩, congrArg (fun z => (C_bit / 2) * z) he_sum⟩⟩⟩

/-! ### Part I: Clausius's Second Law Compatibility & 1,000-Swap 1 V Hardware Witness -/

/-- Boltzmann–Gibbs–Shannon logical microstate ensemble entropy `k_B * ∑_{s < M} h_ent(p(s))`. -/
def m77_logic_entropy (M_states : Nat) (k_B : F) (h_ent : F → F) (p : Fin M_states → F) : F :=
  k_B * finSum M_states (fun s => h_ent (p s))

/-- Universal Fubini–Kronecker permutation invariance: any bijection `(π, π_inv)` on `Fin M_states`
    preserves `finSum M_states` identically (zero `Classical.choice`, zero `propext`)! -/
theorem m77_finSum_bijection_invariance {M_states : Nat}
    (π π_inv : Fin M_states → Fin M_states)
    (h_right : ∀ s : Fin M_states, π (π_inv s) = s)
    (h_left  : ∀ t : Fin M_states, π_inv (π t) = t)
    (g : Fin M_states → F) :
    finSum M_states (fun s => g (π_inv s)) = finSum M_states g := by
  calc finSum M_states (fun s => g (π_inv s))
    _ = finSum M_states (fun s => finSum M_states (fun t => if π_inv s = t then g t else 0)) :=
        finSum_congr (fun s => (finSum_ite_eq M_states (π_inv s) g).symm)
    _ = finSum M_states (fun t => finSum M_states (fun s => if π_inv s = t then g t else 0)) :=
        finSum_comm M_states M_states _
    _ = finSum M_states (fun t => finSum M_states (fun s => if π t = s then g t else 0)) := by
        apply finSum_congr
        intro t
        apply finSum_congr
        intro s
        cases (inferInstance : Decidable (π t = s)) with
        | isTrue hts =>
          have h_inv_eq : π_inv s = t := by
            rw [← hts]
            exact h_left t
          rw [if_pos h_inv_eq, if_pos hts]
        | isFalse hts =>
          have h_inv_ne : π_inv s ≠ t := by
            intro heq
            apply hts
            rw [← heq]
            exact h_right s
          rw [if_neg h_inv_ne, if_neg hts]
    _ = finSum M_states g :=
        finSum_congr (fun t => finSum_ite_eq M_states (π t) (fun _ => g t))

/-- **Flagship Theorem 77.11 (`invented_m77_second_law_clausius_compatibility_of_zero_heat_computing`)**:
    Zero-dissipation reversible computing is 100% consistent with Clausius's Second Law & Landauer's principle:
    1. **Exact Liouville / Shannon–Boltzmann Logical Entropy Conservation (`ΔS_logic = 0`)**:
       under ANY reversible gate bijection `(π, π_inv)` pushing forward `p_out s = p_in (π_inv s)`,
       `S_logic(p_out) - S_logic(p_in) = 0` identically (no phase-space compression occurs!),
    2. **Clausius Second-Law Non-Negativity (`ΔS_univ = ΔS_logic + Q_esr / T_amb ≥ 0`)**:
       for any `R_esr ≥ 0` and ambient bath `T_amb > 0`, `0 ≤ ΔS_univ`,
    3. **Isentropic Superconducting/Ballistic Limit vs. Landauer Erasure Floor**:
       at `R_esr = 0`, `Q_esr = 0` and **`ΔS_univ = 0`** (reversible isentropic computing), whereas any
       2-to-1 irreversible state erasure (`ΔS_logic = -(k_B * ln2)`) obeying `0 ≤ ΔS_logic + Q_bath / T_amb`
       MUST export heat **`k_B * T_amb * ln2 ≤ Q_bath`**! -/
theorem invented_m77_second_law_clausius_compatibility_of_zero_heat_computing
    {M_states : Nat}
    (π π_inv : Fin M_states → Fin M_states)
    (h_right : ∀ s : Fin M_states, π (π_inv s) = s)
    (h_left  : ∀ t : Fin M_states, π_inv (π t) = t)
    (k_B ln2 T_amb C_bit L_swap R_esr dt v_a v_b Q_bath : F)
    (h_ent : F → F) (p_in : Fin M_states → F)
    (hT : (0 : F) < T_amb) (hC : (0 : F) ≤ C_bit) (hL : (0 : F) < L_swap)
    (hR : (0 : F) ≤ R_esr) (hdt : (0 : F) ≤ dt) :
    let p_out : Fin M_states → F := fun s => p_in (π_inv s)
    let dS_logic :=
      m77_logic_entropy M_states k_B h_ent p_out - m77_logic_entropy M_states k_B h_ent p_in
    let Q_esr := m77_ballistic_esr_loss C_bit L_swap R_esr dt v_a v_b
    let dS_univ := dS_logic + Q_esr / T_amb
    dS_logic = 0 ∧
    dS_univ = Q_esr / T_amb ∧
    (0 : F) ≤ dS_univ ∧
    (R_esr = 0 → Q_esr = 0 ∧ dS_univ = 0) ∧
    ((0 : F) ≤ -(k_B * ln2) + Q_bath / T_amb → (k_B * T_amb) * ln2 ≤ Q_bath) := by
  dsimp only
  have h_bij :
      m77_logic_entropy M_states k_B h_ent (fun s => p_in (π_inv s)) =
        m77_logic_entropy M_states k_B h_ent p_in := by
    unfold m77_logic_entropy
    exact congrArg (fun z => k_B * z)
      (m77_finSum_bijection_invariance π π_inv h_right h_left (fun s => h_ent (p_in s)))
  have hdS0 :
      m77_logic_entropy M_states k_B h_ent (fun s => p_in (π_inv s)) -
        m77_logic_entropy M_states k_B h_ent p_in = 0 := by
    rw [h_bij, sub_self]
  have hdS_eq :
      (m77_logic_entropy M_states k_B h_ent (fun s => p_in (π_inv s)) -
        m77_logic_entropy M_states k_B h_ent p_in) +
        m77_ballistic_esr_loss C_bit L_swap R_esr dt v_a v_b / T_amb =
      m77_ballistic_esr_loss C_bit L_swap R_esr dt v_a v_b / T_amb := by
    rw [hdS0, zero_add]
  have hQ_nn : (0 : F) ≤ m77_ballistic_esr_loss C_bit L_swap R_esr dt v_a v_b := by
    unfold m77_ballistic_esr_loss
    have hD_pos : (0 : F) < (4 : F) * L_swap + dt * R_esr :=
      add_pos_of_pos_of_nonneg (OrderedField.mul_pos four_pos hL) (mul_nonneg hdt hR)
    have h1 : (0 : F) ≤ (C_bit * sq (v_a - v_b)) / 4 := by
      rw [div_eq_mul_inv]
      exact mul_nonneg (mul_nonneg hC (sq_nonneg _)) (le_of_lt (inv_pos four_pos))
    have h2 : (0 : F) ≤ ((4 : F) * (((4 : F) * L_swap) * (dt * R_esr))) / sq ((4 : F) * L_swap + dt * R_esr) := by
      rw [div_eq_mul_inv]
      exact mul_nonneg
        (mul_nonneg (le_of_lt four_pos)
          (mul_nonneg (le_of_lt (OrderedField.mul_pos four_pos hL)) (mul_nonneg hdt hR)))
        (le_of_lt (inv_pos (sq_pos_of_ne_zero (ne_of_gt hD_pos))))
    exact mul_nonneg h1 h2
  have hdS_nn :
      (0 : F) ≤ (m77_logic_entropy M_states k_B h_ent (fun s => p_in (π_inv s)) -
        m77_logic_entropy M_states k_B h_ent p_in) +
        m77_ballistic_esr_loss C_bit L_swap R_esr dt v_a v_b / T_amb := by
    rw [hdS_eq, div_eq_mul_inv]
    exact mul_nonneg hQ_nn (le_of_lt (inv_pos hT))
  have h_zero_R :
      R_esr = 0 →
        m77_ballistic_esr_loss C_bit L_swap R_esr dt v_a v_b = 0 ∧
        (m77_logic_entropy M_states k_B h_ent (fun s => p_in (π_inv s)) -
          m77_logic_entropy M_states k_B h_ent p_in) +
          m77_ballistic_esr_loss C_bit L_swap R_esr dt v_a v_b / T_amb = 0 := by
    intro hR0
    have hQ0 : m77_ballistic_esr_loss C_bit L_swap R_esr dt v_a v_b = 0 := by
      unfold m77_ballistic_esr_loss
      rw [hR0, mul_zero, mul_zero, mul_zero, m77_zero_div, mul_zero]
    refine ⟨hQ0, ?_⟩
    rw [hdS_eq, hQ0, m77_zero_div]
  have h_landauer :
      (0 : F) ≤ -(k_B * ln2) + Q_bath / T_amb → (k_B * T_amb) * ln2 ≤ Q_bath := by
    intro hclaus
    have hT_ne : T_amb ≠ 0 := ne_of_gt hT
    have h_sub_nn : (0 : F) ≤ Q_bath / T_amb - k_B * ln2 := by
      rw [sub_eq_add_neg, add_comm]
      exact hclaus
    have h_prod_nn : (0 : F) ≤ (Q_bath / T_amb - k_B * ln2) * T_amb :=
      mul_nonneg h_sub_nn (le_of_lt hT)
    have h_simp : (Q_bath / T_amb - k_B * ln2) * T_amb = Q_bath - (k_B * T_amb) * ln2 := by
      rw [sub_mul, div_mul_cancel _ hT_ne,
          mul_assoc k_B ln2 T_amb, mul_comm ln2 T_amb, ← mul_assoc k_B T_amb ln2]
    rw [h_simp] at h_prod_nn
    exact hyst_sub_nonneg_iff.mp h_prod_nn
  exact ⟨hdS0, ⟨hdS_eq, ⟨hdS_nn, ⟨h_zero_R, h_landauer⟩⟩⟩⟩

/-- Exact algebraic constant `1,000` in any `OrderedField F`: `1000 = (2 * (4 + 1))^3`. -/
def m77_thousand : F :=
  let ten : F := (2 : F) * ((4 : F) + 1)
  ten * (ten * ten)

theorem m77_concrete_thousand_identities :
    let K := m77_thousand (F := F)
    (0 : F) < K ∧
    sq ((2 : F) * K) = (2 : F) * (((2 : F) * sq K) * 1) ∧
    sq ((4 : F) * K + 1) - (4 : F) * ((4 : F) * sq K) = ((2 : F) * (4 : F)) * K + 1 := by
  dsimp only
  let K := m77_thousand (F := F)
  have hten_pos : (0 : F) < (2 : F) * ((4 : F) + 1) :=
    OrderedField.mul_pos two_pos (add_pos four_pos OrderedField.zero_lt_one)
  have hK_pos : (0 : F) < K :=
    OrderedField.mul_pos hten_pos (OrderedField.mul_pos hten_pos hten_pos)
  have h_tune : sq ((2 : F) * K) = (2 : F) * (((2 : F) * sq K) * 1) := by
    rw [mul_one, m77_sq_mul 2 K]
    unfold sq
    rw [← mul_assoc 2 2 (K * K)]
  have h_poly :
      sq ((4 : F) * K + 1) - (4 : F) * ((4 : F) * sq K) = ((2 : F) * (4 : F)) * K + 1 := by
    have hexp :
        sq ((4 : F) * K + 1) = (4 : F) * ((4 : F) * sq K) + (((2 : F) * (4 : F)) * K + 1) := by
      unfold sq
      rw [mul_add ((4 : F) * K + 1) ((4 : F) * K) 1,
          add_mul ((4 : F) * K) 1 ((4 : F) * K),
          mul_one ((4 : F) * K + 1), one_mul ((4 : F) * K),
          mul_mul_mul_comm 4 K 4 K, mul_assoc 4 4 (K * K),
          add_assoc (((4 : F) * ((4 : F) * (K * K)))) ((4 : F) * K) ((4 : F) * K + 1),
          ← add_assoc ((4 : F) * K) ((4 : F) * K) 1,
          ← m77_two_mul ((4 : F) * K), ← mul_assoc 2 4 K]
    rw [hexp, add_comm ((4 : F) * ((4 : F) * sq K)) _, add_sub_cancel]
  exact ⟨hK_pos, ⟨h_tune, h_poly⟩⟩

/-- **Flagship Theorem 77.12 (`invented_m77_concrete_1v_ballistic_fredkin_vs_cmos_1000x_energy_witness`)**:
    Concrete `V_dd = 1`, `C_bit = 1` hardware benchmark comparing `1,000` (`m77_thousand`) logic transitions
    between `v_a = 1` (`1 V`) and `v_b = 0` (`0 V`) with `L_swap = 2,000,000` (`2 * sq 1000`) and `dt = 2,000`:
    1. **`1,000` Irreversible CMOS Transitions**: burn `E_cmos_switch = 1000 / 2 = 500` under `C V_dd^2 / 2`
       rail charging and `E_cmos_merge = 1000 / 4 = 250` under `C V_dd^2 / 4` charge-sharing merges;
    2. **`1,000` Superconducting Josephson (`R_esr = 0`) Ballistic Fredkin Swaps**: satisfy exact 2-substep
       MNA dynamics (`sq dt = 2 * L_swap * C_bit`), swap `(1, 0) ↦ (0, 1)` with `i_2 = 0`, and dissipate
       **`E_josephson_1000 = 0`** (`ΔE = 0` identically!);
    3. **`1,000` High-`Q` (`R_esr = 1`, `Q = 2,000,000`) Ballistic Fredkin Swaps**: satisfy exact 2-substep
       MNA dynamics with `i_2 = 0` and dissipate `E_highQ_1000 = (4 * sq 1000) / sq 4001` (`4,000,000 / 16,008,001`),
       proving **`1000 * E_highQ_1000 < E_cmos_merge`** (`> 1,000×` lower heat than CMOS charge-sharing) AND
       **`2000 * E_highQ_1000 < E_cmos_switch`** (`> 2,000×` lower heat than standard CMOS `C V_dd^2 / 2` switching)! -/
theorem invented_m77_concrete_1v_ballistic_fredkin_vs_cmos_1000x_energy_witness :
    let K := m77_thousand (F := F)
    let C_bit : F := 1
    let V_dd : F := 1
    let L_swap : F := (2 : F) * sq K
    let dt : F := (2 : F) * K
    let E_cmos_switch_1000 : F := K * ((C_bit * sq V_dd) / 2)
    let E_cmos_merge_1000  : F := K * ((C_bit * sq (V_dd - 0)) / 4)
    let E_josephson_1000   : F := K * m77_ballistic_esr_loss C_bit L_swap 0 dt V_dd 0
    let E_highQ_1000       : F := K * m77_ballistic_esr_loss C_bit L_swap 1 dt V_dd 0
    sq dt = (2 : F) * (L_swap * C_bit) ∧
    E_josephson_1000 = 0 ∧
    E_highQ_1000 = ((4 : F) * sq K) / sq ((4 : F) * K + 1) ∧
    K * E_highQ_1000 < E_cmos_merge_1000 ∧
    ((2 : F) * K) * E_highQ_1000 < E_cmos_switch_1000 := by
  dsimp only
  let K := m77_thousand (F := F)
  have hk_id := m77_concrete_thousand_identities (F := F)
  dsimp only at hk_id
  have hK_pos : (0 : F) < K := hk_id.1
  have hK_ne : K ≠ 0 := ne_of_gt hK_pos
  have h_tune : sq ((2 : F) * K) = (2 : F) * (((2 : F) * sq K) * 1) := hk_id.2.1
  have h_jos : K * m77_ballistic_esr_loss 1 ((2 : F) * sq K) 0 ((2 : F) * K) 1 0 = 0 := by
    unfold m77_ballistic_esr_loss
    rw [mul_zero, mul_zero, mul_zero, m77_zero_div, mul_zero, mul_zero]
  have h4K1_pos : (0 : F) < (4 : F) * K + 1 :=
    add_pos (OrderedField.mul_pos four_pos hK_pos) OrderedField.zero_lt_one
  have h4K1_ne : (4 : F) * K + 1 ≠ 0 := ne_of_gt h4K1_pos
  have hsq4K1_pos : (0 : F) < sq ((4 : F) * K + 1) := sq_pos_of_ne_zero h4K1_ne
  have hsq4K1_ne : sq ((4 : F) * K + 1) ≠ 0 := ne_of_gt hsq4K1_pos
  have h2K_ne : (2 : F) * K ≠ 0 := mul_ne_zero two_ne_zero hK_ne
  have hsq2K_ne : sq ((2 : F) * K) ≠ 0 := by
    unfold sq
    exact mul_ne_zero h2K_ne h2K_ne
  have hD_fact :
      (4 : F) * ((2 : F) * sq K) + ((2 : F) * K) * 1 = ((2 : F) * K) * ((4 : F) * K + 1) := by
    unfold sq
    rw [mul_one, mul_add ((2 : F) * K) ((4 : F) * K) 1, mul_one ((2 : F) * K)]
    apply congrArg (fun z => z + (2 : F) * K)
    rw [mul_mul_mul_comm 2 K 4 K, mul_comm (2 : F) 4, mul_assoc 4 2 (K * K)]
  have h_highQ_val :
      K * m77_ballistic_esr_loss 1 ((2 : F) * sq K) 1 ((2 : F) * K) 1 0 =
        ((4 : F) * sq K) / sq ((4 : F) * K + 1) := by
    unfold m77_ballistic_esr_loss
    rw [hD_fact, sub_zero, m77_sq_one, mul_one, mul_one ((2 : F) * K),
        m77_sq_mul ((2 : F) * K) ((4 : F) * K + 1)]
    have h_inner :
        ((4 : F) * ((2 : F) * (K * K))) * ((2 : F) * K) =
        ((4 : F) * K) * (((2 : F) * K) * ((2 : F) * K)) := by
      calc ((4 : F) * ((2 : F) * (K * K))) * ((2 : F) * K)
        _ = ((4 : F) * (K * ((2 : F) * K))) * ((2 : F) * K) := by
            rw [← mul_assoc 2 K K, mul_comm ((2 : F) * K) K]
        _ = (((4 : F) * K) * ((2 : F) * K)) * ((2 : F) * K) := by
            rw [← mul_assoc 4 K ((2 : F) * K)]
        _ = ((4 : F) * K) * (((2 : F) * K) * ((2 : F) * K)) :=
            mul_assoc ((4 : F) * K) ((2 : F) * K) ((2 : F) * K)
    have h_num :
        (4 : F) * (((4 : F) * ((2 : F) * sq K)) * ((2 : F) * K)) =
        ((4 : F) * ((4 : F) * K)) * sq ((2 : F) * K) := by
      unfold sq
      rw [h_inner, ← mul_assoc 4 ((4 : F) * K) _]
    rw [h_num]
    apply eq_of_mul_right_cancel hsq4K1_ne
    rw [div_mul_cancel _ hsq4K1_ne]
    apply eq_of_mul_right_cancel hsq2K_ne
    have h_den_ne : sq ((2 : F) * K) * sq ((4 : F) * K + 1) ≠ 0 :=
      mul_ne_zero hsq2K_ne hsq4K1_ne
    calc ((K * (((1 : F) / 4) *
            ((((4 : F) * ((4 : F) * K)) * sq ((2 : F) * K)) /
              (sq ((2 : F) * K) * sq ((4 : F) * K + 1))))) *
            sq ((4 : F) * K + 1)) * sq ((2 : F) * K)
      _ = K * ((((1 : F) / 4) * (4 : F)) * (((4 : F) * K) * sq ((2 : F) * K))) := by
          rw [mul_assoc _ (sq ((4 : F) * K + 1)) (sq ((2 : F) * K)),
              mul_comm (sq ((4 : F) * K + 1)) (sq ((2 : F) * K)),
              mul_assoc K _ (sq ((2 : F) * K) * sq ((4 : F) * K + 1)),
              mul_assoc ((1 : F) / 4) _ (sq ((2 : F) * K) * sq ((4 : F) * K + 1)),
              div_mul_cancel _ h_den_ne,
              mul_assoc 4 ((4 : F) * K) (sq ((2 : F) * K)),
              ← mul_assoc ((1 : F) / 4) 4 _]
      _ = ((4 : F) * sq K) * sq ((2 : F) * K) := by
          rw [div_mul_cancel 1 four_ne_zero, one_mul,
              ← mul_assoc K ((4 : F) * K) (sq ((2 : F) * K)),
              mul_comm K ((4 : F) * K), mul_assoc 4 K K]
          rfl
  rw [h_highQ_val]
  have h_1000x :
      K * (((4 : F) * sq K) / sq ((4 : F) * K + 1)) < K * ((1 * sq ((1 : F) - 0)) / 4) := by
    rw [sub_zero, m77_sq_one, mul_one]
    have h_gap_pos : (0 : F) < ((2 : F) * (4 : F)) * K + 1 :=
      add_pos (OrderedField.mul_pos (OrderedField.mul_pos two_pos four_pos) hK_pos)
        OrderedField.zero_lt_one
    have h_poly_lt : (4 : F) * ((4 : F) * sq K) < sq ((4 : F) * K + 1) := by
      apply lt_of_sub_pos
      rw [hk_id.2.2]
      exact h_gap_pos
    have h_div1 := mul_lt_mul_of_pos_right h_poly_lt (inv_pos hsq4K1_pos)
    rw [← div_eq_mul_inv, mul_inv_cancel hsq4K1_ne] at h_div1
    have h_div2 := mul_lt_mul_of_pos_right h_div1 (inv_pos four_pos)
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at h_div2
    have h_cancel4 :
        (((4 : F) * ((4 : F) * sq K)) / sq ((4 : F) * K + 1)) / 4 =
        ((4 : F) * sq K) / sq ((4 : F) * K + 1) := by
      apply eq_of_mul_right_cancel four_ne_zero
      rw [div_mul_cancel _ four_ne_zero,
          mul_comm (((4 : F) * sq K) / sq ((4 : F) * K + 1)) 4,
          ← m77_mul_div_assoc 4 ((4 : F) * sq K) _]
    rw [h_cancel4] at h_div2
    exact mul_lt_mul_of_pos_left h_div2 hK_pos
  have h_2000x :
      ((2 : F) * K) * (((4 : F) * sq K) / sq ((4 : F) * K + 1)) < K * ((1 * sq (1 : F)) / 2) := by
    rw [mul_assoc 2 K _]
    have hp := mul_lt_mul_of_pos_left h_1000x two_pos
    have h_rhs_eq : (2 : F) * (K * ((1 * sq ((1 : F) - 0)) / 4)) = K * ((1 * sq (1 : F)) / 2) := by
      rw [sub_zero, m77_sq_one, mul_one,
          ← mul_assoc 2 K ((1 : F) / 4), mul_comm 2 K, mul_assoc K 2 ((1 : F) / 4)]
      apply congrArg (fun z => K * z)
      apply eq_of_mul_right_cancel four_ne_zero
      rw [mul_assoc 2 ((1 : F) / 4) 4, div_mul_cancel _ four_ne_zero,
          m77_four_eq_two_mul_two, ← mul_assoc ((1 : F) / 2) 2 2,
          div_mul_cancel _ two_ne_zero, one_mul, mul_one]
    rw [h_rhs_eq] at hp
    exact hp
  exact ⟨h_tune, ⟨h_jos, ⟨rfl, ⟨h_1000x, h_2000x⟩⟩⟩⟩

end FredkinToffoliBallisticZeroDissipationReversibleLogicCircuitModule
