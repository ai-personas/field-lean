/-! ## Module 109: Superinductance-Shunted Fluxonium Graph Topology, `N`-Junction Array `1/N^2` Kerr Dilution, Topological Offset-Charge Gauge Elimination, & Half-Flux Parity Sweet-Spot Theorems (`Init`-Only, Zero `Classical.choice`) -/

section FluxoniumSuperinductanceArrayAndHalfFluxParityTopologyModule

variable {F : Type u} [OrderedField F]

/-! ### Section 109.1: Constructive Natural-Embedding & Fraction-Order Algebra over `OrderedField F` -/

/-- Canonical constructive embedding `ℕ → F` into any `OrderedField F` (`0 ↦ 0`, `n + 1 ↦ n_F + 1`),
    parameterizing `N`-junction Josephson superinductor series arrays without `Classical.choice`. -/
def m109_natToF : Nat → F
  | 0 => 0
  | n + 1 => m109_natToF n + 1

/-- Additive homomorphism of `m109_natToF`: `m109_natToF (a + b) = m109_natToF a + m109_natToF b`. -/
theorem m109_natToF_add (a : Nat) : ∀ b : Nat,
    (m109_natToF (a + b) : F) = m109_natToF a + m109_natToF b
  | 0 => (add_zero (m109_natToF a : F)).symm
  | b + 1 => by
    show (m109_natToF (a + b) : F) + 1 = m109_natToF a + (m109_natToF b + 1)
    calc (m109_natToF (a + b) : F) + 1
      _ = ((m109_natToF a : F) + m109_natToF b) + 1 := by rw [m109_natToF_add a b]
      _ = (m109_natToF a : F) + (m109_natToF b + 1) := add_assoc _ _ 1

/-- Multiplicative homomorphism of `m109_natToF`: `m109_natToF (a * b) = m109_natToF a * m109_natToF b`. -/
theorem m109_natToF_mul (a : Nat) : ∀ b : Nat,
    (m109_natToF (a * b) : F) = m109_natToF a * m109_natToF b
  | 0 => (mul_zero (m109_natToF a : F)).symm
  | b + 1 => by
    show (m109_natToF (a * b + a) : F) = m109_natToF a * (m109_natToF b + 1)
    calc (m109_natToF (a * b + a) : F)
      _ = (m109_natToF (a * b) : F) + m109_natToF a := m109_natToF_add (a * b) a
      _ = (m109_natToF a : F) * m109_natToF b + (m109_natToF a : F) * 1 := by
          rw [m109_natToF_mul a b, mul_one]
      _ = (m109_natToF a : F) * (m109_natToF b + 1) := (mul_add _ _ 1).symm

/-- Every positive integer array count `n + 1` embeds to a strictly positive element of `F`. -/
theorem m109_natToF_pos_succ : ∀ n : Nat, (0 : F) < m109_natToF (n + 1)
  | 0 => by
    show (0 : F) < (0 : F) + 1
    rw [zero_add]
    exact OrderedField.zero_lt_one
  | n + 1 => by
    show (0 : F) < (m109_natToF (n + 1) : F) + 1
    exact add_pos (m109_natToF_pos_succ n) OrderedField.zero_lt_one

/-- Every positive integer array count `n + 1` embeds to a nonzero element of `F`. -/
theorem m109_natToF_ne_zero_succ (n : Nat) : (m109_natToF (n + 1) : F) ≠ 0 :=
  ne_of_gt (m109_natToF_pos_succ n)

/-- Every multi-junction array with `N = n + 2 ≥ 2` satisfies `1 < N_F` strictly. -/
theorem m109_natToF_one_lt_succ_succ (n : Nat) : (1 : F) < m109_natToF (n + 2) := by
  show (1 : F) < (m109_natToF (n + 1) : F) + 1
  have h1 : (1 : F) + 0 < (1 : F) + m109_natToF (n + 1) :=
    OrderedField.add_lt_add_left (m109_natToF_pos_succ (F := F) n) (1 : F)
  rw [add_zero, add_comm (1 : F) (m109_natToF (n + 1) : F)] at h1
  exact h1

/-- Constant finite sum over `N` identical series branches equals `m109_natToF N * c`. -/
theorem m109_finSum_const : ∀ (N : Nat) (c : F),
    finSum N (fun _ => c) = m109_natToF N * c
  | 0, c => (zero_mul c).symm
  | n + 1, c => by
    show finSum n (fun _ => c) + c = ((m109_natToF n : F) + 1) * c
    calc finSum n (fun _ => c) + c
      _ = (m109_natToF n : F) * c + (1 : F) * c := by rw [m109_finSum_const n c, one_mul]
      _ = ((m109_natToF n : F) + 1) * c := (add_mul (m109_natToF n : F) 1 c).symm

/-- Cancellation of a common right subtrahend: `(a - c) - (b - c) = a - b`. -/
private theorem m109_sub_sub_sub_cancel_right (a b c : F) : (a - c) - (b - c) = a - b := by
  rw [sub_eq_add_neg (a - c) (b - c), neg_sub, sub_add_sub_cancel]

/-- Evenness of `sq`: `sq (-x) = sq x`. -/
private theorem m109_sq_neg (x : F) : sq (-x) = sq x :=
  neg_mul_neg x x

/-- Exchange symmetry of squared difference: `sq (a - b) = sq (b - a)`. -/
private theorem m109_sq_sub_comm (a b : F) : sq (a - b) = sq (b - a) := by
  rw [← neg_sub b a, m109_sq_neg]

/-- Multiplicative inverse of a product of nonzero elements: `inv (a * b) = inv a * inv b`. -/
private theorem m109_inv_mul_distrib {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  apply eq_of_mul_right_cancel hab
  calc inv (a * b) * (a * b)
    _ = 1 := inv_mul_cancel hab
    _ = 1 * 1 := (mul_one 1).symm
    _ = (inv a * a) * (inv b * b) := by rw [inv_mul_cancel ha, inv_mul_cancel hb]
    _ = (inv a * inv b) * (a * b) := mul_mul_mul_comm (inv a) a (inv b) b

/-- Product of fractions over `OrderedField F`: `(a / b) * (c / d) = (a * c) / (b * d)`. -/
private theorem m109_div_mul_div (a c : F) {b d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  calc (a / b) * (c / d)
    _ = (a * inv b) * (c * inv d) := by rw [div_eq_mul_inv, div_eq_mul_inv]
    _ = (a * c) * (inv b * inv d) := mul_mul_mul_comm a (inv b) c (inv d)
    _ = (a * c) * inv (b * d) := by rw [← m109_inv_mul_distrib hb hd]
    _ = (a * c) / (b * d) := (div_eq_mul_inv (a * c) (b * d)).symm

/-- Cancellation of a common nonzero left factor in numerator and denominator. -/
theorem m109_mul_div_mul_left (a : F) {k b : F} (hk : k ≠ 0) (hb : b ≠ 0) :
    (k * a) / (k * b) = a / b := by
  rw [← m109_div_mul_div k a hk hb, div_eq_mul_inv k k, mul_inv_cancel hk, one_mul]

/-- Iterated division collapses to division by the product: `(a / b) / c = a / (b * c)`. -/
private theorem m109_div_div_eq_div_mul (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  calc (a / b) / c
    _ = (a * inv b) * inv c := by rw [div_eq_mul_inv, div_eq_mul_inv]
    _ = a * (inv b * inv c) := mul_assoc a (inv b) (inv c)
    _ = a * inv (b * c) := by rw [← m109_inv_mul_distrib hb hc]
    _ = a / (b * c) := (div_eq_mul_inv a (b * c)).symm

/-- Square of a quotient: `sq (a / b) = sq a / sq b`. -/
private theorem m109_sq_div (a : F) {b : F} (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b :=
  m109_div_mul_div a a hb hb

/-- Array linear phase-division scaling identity: `N_F * sq (phi / N_F) = sq phi / N_F`. -/
theorem m109_mul_sq_div_self (phi : F) {N_F : F} (hN : N_F ≠ 0) :
    N_F * sq (phi / N_F) = sq phi / N_F := by
  apply eq_of_mul_right_cancel hN
  have hN2 : sq N_F ≠ 0 := mul_ne_zero hN hN
  calc (N_F * sq (phi / N_F)) * N_F
    _ = (N_F * N_F) * sq (phi / N_F) := by
        rw [mul_assoc, mul_comm (sq (phi / N_F)) N_F, ← mul_assoc]
    _ = sq N_F * (sq phi / sq N_F) := by rw [m109_sq_div phi hN]; rfl
    _ = sq phi := mul_div_cancel_left (sq phi) hN2
    _ = (sq phi / N_F) * N_F := (div_mul_cancel (sq phi) hN).symm

/-- Array quartic phase-division scaling identity:
    `N_F * sq (sq (phi / N_F)) = sq (sq phi) / (N_F * sq N_F)`. -/
theorem m109_mul_quartic_div_self (phi : F) {N_F : F} (hN : N_F ≠ 0) :
    N_F * sq (sq (phi / N_F)) = sq (sq phi) / (N_F * sq N_F) := by
  have hN2 : sq N_F ≠ 0 := mul_ne_zero hN hN
  have hN3 : N_F * sq N_F ≠ 0 := mul_ne_zero hN hN2
  have hN4 : sq (sq N_F) ≠ 0 := mul_ne_zero hN2 hN2
  apply eq_of_mul_right_cancel hN3
  calc (N_F * sq (sq (phi / N_F))) * (N_F * sq N_F)
    _ = ((N_F * N_F) * sq N_F) * sq (sq (phi / N_F)) := by
        rw [mul_comm N_F (sq (sq (phi / N_F))), mul_assoc, ← mul_assoc N_F N_F (sq N_F),
            mul_comm (sq (sq (phi / N_F))) ((N_F * N_F) * sq N_F)]
    _ = sq (sq N_F) * (sq (sq phi) / sq (sq N_F)) := by
        rw [m109_sq_div phi hN, m109_sq_div (sq phi) hN2]
        rfl
    _ = sq (sq phi) := mul_div_cancel_left (sq (sq phi)) hN4
    _ = (sq (sq phi) / (N_F * sq N_F)) * (N_F * sq N_F) :=
        (div_mul_cancel (sq (sq phi)) hN3).symm

/-- Strict monotonicity of `sq` on nonnegative inputs: `0 ≤ a → a < b → sq a < sq b`. -/
private theorem m109_sq_strict_mono_pos {a b : F} (ha : (0 : F) ≤ a) (hab : a < b) :
    sq a < sq b := by
  have h_diff : (b - a) * (b + a) = sq b - sq a := by
    unfold sq
    calc (b - a) * (b + a)
      _ = (b - a) * b + (b - a) * a := mul_add (b - a) b a
      _ = (b * b - a * b) + (b * a - a * a) := by rw [sub_mul, sub_mul]
      _ = (b * b - b * a) + (b * a - a * a) := by rw [mul_comm a b]
      _ = b * b - a * a := sub_add_sub_cancel (b * b) (b * a) (a * a)
  have hb : (0 : F) < b := by
    cases (le_iff_lt_or_eq 0 a).mp ha with
    | inl hal => exact OrderedField.lt_trans hal hab
    | inr ha0 =>
      rw [← ha0] at hab
      exact hab
  have h_pos : (0 : F) < (b - a) * (b + a) :=
    OrderedField.mul_pos (sub_pos_of_lt hab) (add_pos_of_pos_of_nonneg hb ha)
  rw [h_diff] at h_pos
  exact lt_of_sub_pos h_pos

/-- Constructive square-root comparison (`Zero Classical.choice`):
    `0 ≤ b → sq a < sq b → a < b`. -/
private theorem m109_lt_of_sq_lt_sq_nonneg {a b : F} (hb : (0 : F) ≤ b) (hsq : sq a < sq b) :
    a < b := by
  cases OrderedField.lt_trichotomy a b with
  | inl hlt => exact hlt
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq] at hsq
      exact False.elim (OrderedField.lt_irrefl (sq b) hsq)
    | inr hgt =>
      have hcontra : sq b < sq a := m109_sq_strict_mono_pos hb hgt
      exact False.elim (OrderedField.lt_irrefl (sq a) (OrderedField.lt_trans hsq hcontra))

/-- Strict antitone reciprocal scaling for positive denominators:
    `0 < c → 0 < a → a < b → c / b < c / a`. -/
private theorem m109_div_lt_div_of_pos_left {c a b : F}
    (hc : (0 : F) < c) (ha : (0 : F) < a) (hab : a < b) :
    c / b < c / a := by
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  have hna : a ≠ 0 := ne_of_gt ha
  have hnb : b ≠ 0 := ne_of_gt hb
  have h_inv_prod : (0 : F) < inv a * inv b := OrderedField.mul_pos (inv_pos ha) (inv_pos hb)
  have hm : a * (inv a * inv b) < b * (inv a * inv b) :=
    mul_lt_mul_of_pos_right hab h_inv_prod
  have hlhs : a * (inv a * inv b) = inv b := by
    rw [← mul_assoc, mul_inv_cancel hna, one_mul]
  have hrhs : b * (inv a * inv b) = inv a := by
    rw [mul_comm (inv a) (inv b), ← mul_assoc, mul_inv_cancel hnb, one_mul]
  rw [hlhs, hrhs] at hm
  have hcm : c * inv b < c * inv a := mul_lt_mul_of_pos_left hm hc
  rw [← div_eq_mul_inv c b, ← div_eq_mul_inv c a] at hcm
  exact hcm


/-! ### Section 109.2: Fluxonium Shunt Graph Topology, Unshunted Offset-Charge No-Go, & Total-Derivative Gauge Elimination -/

/-- Canonical 2-node, 3-branch shunted fluxonium circuit graph (`V = 2`, `E = 3`):
    island node `0` and ground node `1` connected in parallel by
    branch `0` (capacitance `C`), branch `1` (small Josephson junction `E_J`),
    and branch `2` (superinductor array shunt `E_L`). -/
def m109_fluxoniumGraph : CircuitGraph 2 3 where
  src := fun _ => ⟨0, Nat.le.step Nat.le.refl⟩
  dst := fun _ => ⟨1, Nat.le.refl⟩

/-- All three parallel branches of `m109_fluxoniumGraph` share the single non-compact fluxoid
    coboundary `phi 0 - phi 1` and obey exact global node-divergence charge conservation. -/
theorem m109_fluxonium_graph_parallel_branch_coboundary
    (phi : Fin 2 → F) (i : Fin 3 → F) :
    (∀ e : Fin 3, coboundary m109_fluxoniumGraph phi e =
      phi ⟨0, Nat.le.step Nat.le.refl⟩ - phi ⟨1, Nat.le.refl⟩) ∧
    finSum 2 (divergence m109_fluxoniumGraph i) = 0 :=
  ⟨fun _ => rfl, finSum_divergence_zero m109_fluxoniumGraph i⟩

/-- Electrostatic Cooper-pair-box charging energy `4 * E_C * (n - n_g)^2`. -/
def m109_cpbChargingEnergy (E_C n n_g : F) : F :=
  4 * E_C * sq (n - n_g)

/-- Combined island charging plus inductive shunt static energy
    `4 * E_C * (n - n_g)^2 + (E_L / 2) * phi^2`. -/
def m109_islandShuntedStaticEnergy (E_C E_L n n_g phi : F) : F :=
  m109_cpbChargingEnergy E_C n n_g + (E_L / 2) * sq phi

/-- **Theorem 109.1 (`invented_m109_unshunted_island_offset_charge_sensitivity_nogo`)**:
    On an unshunted capacitive Cooper-pair box (`E_L = 0`), electrostatic charging energy
    `4 * E_C * sq (n - n_g)` varies strictly with gate offset `n_g`
    (`4 * E_C * sq (n - n_g1) ≠ 4 * E_C * sq (n - n_g2)` whenever `E_C > 0` and `n_g1 ≠ n_g2`
    lie on the same side of `n`), exposing unshunted islands to `1/f` offset-charge drift. -/
theorem invented_m109_unshunted_island_offset_charge_sensitivity_nogo
    {E_C E_L n n_g1 n_g2 : F} (phi : F)
    (h_unshunted : E_L = 0)
    (hEC : (0 : F) < E_C)
    (h_ne : n_g1 ≠ n_g2)
    (h_same_side : (n_g1 ≤ n ∧ n_g2 ≤ n) ∨ (n ≤ n_g1 ∧ n ≤ n_g2)) :
    4 * E_C * sq (n - n_g1) ≠ 4 * E_C * sq (n - n_g2) ∧
    m109_islandShuntedStaticEnergy E_C E_L n n_g1 phi ≠
      m109_islandShuntedStaticEnergy E_C E_L n n_g2 phi := by
  have h4EC : (0 : F) < 4 * E_C := OrderedField.mul_pos four_pos hEC
  have h_core : 4 * E_C * sq (n - n_g1) ≠ 4 * E_C * sq (n - n_g2) := by
    cases OrderedField.lt_trichotomy n_g1 n_g2 with
    | inl hlt12 =>
      cases h_same_side with
      | inl h_below =>
        have h_nn : (0 : F) ≤ n - n_g2 := hyst_sub_nonneg_iff.mpr h_below.2
        have h_sub_lt : n - n_g2 < n - n_g1 := by
          have h_pos_diff : (0 : F) < (n - n_g1) - (n - n_g2) := by
            have hid : (n - n_g1) - (n - n_g2) = n_g2 - n_g1 := by
              rw [sub_eq_add_neg (n - n_g1) (n - n_g2), neg_sub, add_comm (n - n_g1) (n_g2 - n),
                  sub_add_sub_cancel]
            rw [hid]
            exact sub_pos_of_lt hlt12
          exact lt_of_sub_pos h_pos_diff
        have h_sq_lt : sq (n - n_g2) < sq (n - n_g1) := m109_sq_strict_mono_pos h_nn h_sub_lt
        exact ne_of_gt (mul_lt_mul_of_pos_left h_sq_lt h4EC)
      | inr h_above =>
        have h_nn : (0 : F) ≤ n_g1 - n := hyst_sub_nonneg_iff.mpr h_above.1
        have h_sub_lt : n_g1 - n < n_g2 - n := by
          have h_pos_diff : (0 : F) < (n_g2 - n) - (n_g1 - n) := by
            rw [m109_sub_sub_sub_cancel_right]
            exact sub_pos_of_lt hlt12
          exact lt_of_sub_pos h_pos_diff
        have h_sq_lt : sq (n - n_g1) < sq (n - n_g2) := by
          rw [m109_sq_sub_comm n n_g1, m109_sq_sub_comm n n_g2]
          exact m109_sq_strict_mono_pos h_nn h_sub_lt
        exact fun heq => ne_of_gt (mul_lt_mul_of_pos_left h_sq_lt h4EC) heq.symm
    | inr hrest =>
      cases hrest with
      | inl heq => exact False.elim (h_ne heq)
      | inr hlt21 =>
        cases h_same_side with
        | inl h_below =>
          have h_nn : (0 : F) ≤ n - n_g1 := hyst_sub_nonneg_iff.mpr h_below.1
          have h_sub_lt : n - n_g1 < n - n_g2 := by
            have h_pos_diff : (0 : F) < (n - n_g2) - (n - n_g1) := by
              have hid : (n - n_g2) - (n - n_g1) = n_g1 - n_g2 := by
                rw [sub_eq_add_neg (n - n_g2) (n - n_g1), neg_sub, add_comm (n - n_g2) (n_g1 - n),
                    sub_add_sub_cancel]
              rw [hid]
              exact sub_pos_of_lt hlt21
            exact lt_of_sub_pos h_pos_diff
          have h_sq_lt : sq (n - n_g1) < sq (n - n_g2) := m109_sq_strict_mono_pos h_nn h_sub_lt
          exact fun heq => ne_of_gt (mul_lt_mul_of_pos_left h_sq_lt h4EC) heq.symm
        | inr h_above =>
          have h_nn : (0 : F) ≤ n_g2 - n := hyst_sub_nonneg_iff.mpr h_above.2
          have h_sub_lt : n_g2 - n < n_g1 - n := by
            have h_pos_diff : (0 : F) < (n_g1 - n) - (n_g2 - n) := by
              rw [m109_sub_sub_sub_cancel_right]
              exact sub_pos_of_lt hlt21
            exact lt_of_sub_pos h_pos_diff
          have h_sq_lt : sq (n - n_g2) < sq (n - n_g1) := by
            rw [m109_sq_sub_comm n n_g2, m109_sq_sub_comm n n_g1]
            exact m109_sq_strict_mono_pos h_nn h_sub_lt
          exact ne_of_gt (mul_lt_mul_of_pos_left h_sq_lt h4EC)
  refine ⟨h_core, ?_⟩
  unfold m109_islandShuntedStaticEnergy m109_cpbChargingEnergy
  have hz : (E_L / 2) * sq phi = 0 := by
    rw [h_unshunted, div_eq_mul_inv, zero_mul, zero_mul]
  rw [hz, add_zero, add_zero]
  exact h_core

/-- Fluxonium circuit Lagrangian `L(phi, dphi) = (C / 2) * dphi^2 - q_g * dphi - U(phi)`
    with gate offset-charge coupling `q_g = 2e * n_g` and shunted potential `U(phi)`. -/
def m109_fluxoniumLagrangian (C q_g : F) (U : F → F) (phi dphi : F) : F :=
  (C / 2) * sq dphi - q_g * dphi - U phi

/-- Fluxonium potential `U(phi) = (E_L / 2) * phi^2 + U_J(phi)` combining superinductive shunt
    energy `E_L > 0` with periodic Josephson junction potential `U_J`. -/
def m109_fluxoniumShuntedPotential (E_L : F) (U_J : F → F) (phi : F) : F :=
  (E_L / 2) * sq phi + U_J phi

/-- Exact discrete action telescoping of the pure linear-velocity total-derivative gauge term:
    `∑_{k < K} (- delta_q * (phi (k + 1) - phi k)) = delta_q * (phi 0 - phi K)`. -/
theorem m109_gauge_total_derivative_action_telescope
    (K : Nat) (delta_q : F) (phi : Nat → F) :
    finSum K (fun k => - delta_q * (phi (k.val + 1) - phi k.val)) =
      delta_q * (phi 0 - phi K) := by
  calc finSum K (fun k => - delta_q * (phi (k.val + 1) - phi k.val))
    _ = finSum K (fun k => delta_q * (phi k.val - phi (k.val + 1))) := by
        apply finSum_congr
        intro k
        rw [neg_mul, ← mul_neg, neg_sub]
    _ = delta_q * finSum K (fun k => phi k.val - phi (k.val + 1)) :=
        (mul_finSum K delta_q _).symm
    _ = delta_q * (phi 0 - phi K) := by rw [yee2d_finSum_telescope K phi]

/-- **Theorem 109.2 (`invented_m109_inductive_shunt_offset_charge_lagrangian_total_derivative_gauge_elimination`)**:
    In a fluxonium topology where the Josephson island is shunted by superinductance `E_L > 0`:
    1. Nonzero `E_L > 0` decompactifies the rotor phase (`U_flux(phi_period) > U_flux(0)` for any
       nonzero period shift `phi_period ≠ 0` with `U_J(phi_period) = U_J(0)`), eliminating compact
       `2π` winding degeneracy;
    2. Shifting gate offset charge `q_g ↦ q_g + delta_q` changes the circuit Lagrangian strictly by
       the pure linear velocity total time derivative `- delta_q * dphi`; and
    3. Its discrete closed-loop action `∑_{k < K} (- delta_q * (phi (k + 1) - phi k))` vanishes
       identically whenever `phi K = phi 0`, proving topological immunity of static fluxonium
       spectra to DC offset-charge drift. -/
theorem invented_m109_inductive_shunt_offset_charge_lagrangian_total_derivative_gauge_elimination
    {E_L : F} (C q_g delta_q : F) (U_J : F → F)
    (hEL : (0 : F) < E_L) :
    (∀ phi_period : F, phi_period ≠ 0 → U_J phi_period = U_J 0 →
      m109_fluxoniumShuntedPotential E_L U_J 0 <
        m109_fluxoniumShuntedPotential E_L U_J phi_period) ∧
    (∀ phi dphi : F,
      m109_fluxoniumLagrangian C (q_g + delta_q) (m109_fluxoniumShuntedPotential E_L U_J) phi dphi -
        m109_fluxoniumLagrangian C q_g (m109_fluxoniumShuntedPotential E_L U_J) phi dphi =
      - delta_q * dphi) ∧
    (∀ (K : Nat) (phi : Nat → F), phi K = phi 0 →
      finSum K (fun k => - delta_q * (phi (k.val + 1) - phi k.val)) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro phi_period hne hper
    unfold m109_fluxoniumShuntedPotential
    have h0 : (E_L / 2) * sq (0 : F) = 0 := by
      unfold sq
      rw [mul_zero, mul_zero]
    rw [h0, zero_add, hper]
    have h_ind_pos : (0 : F) < (E_L / 2) * sq phi_period :=
      OrderedField.mul_pos (div_pos hEL two_pos) (sq_pos_of_ne_zero hne)
    have h_lt := OrderedField.add_lt_add_left h_ind_pos (U_J 0)
    rw [add_zero, add_comm (U_J 0) _] at h_lt
    exact h_lt
  · intro phi dphi
    unfold m109_fluxoniumLagrangian
    rw [m109_sub_sub_sub_cancel_right]
    calc ((C / 2) * sq dphi - (q_g + delta_q) * dphi) - ((C / 2) * sq dphi - q_g * dphi)
      _ = ((C / 2) * sq dphi - (q_g + delta_q) * dphi) +
            (q_g * dphi - (C / 2) * sq dphi) := by
          rw [sub_eq_add_neg, neg_sub]
      _ = q_g * dphi - (q_g + delta_q) * dphi := by
          rw [add_comm ((C / 2) * sq dphi - (q_g + delta_q) * dphi) _,
              sub_add_sub_cancel]
      _ = q_g * dphi - (q_g * dphi + delta_q * dphi) := by rw [add_mul]
      _ = (q_g * dphi - q_g * dphi) + (-(delta_q * dphi)) := by
          rw [sub_eq_add_neg (q_g * dphi) (q_g * dphi + delta_q * dphi), neg_add,
              ← add_assoc, ← sub_eq_add_neg (q_g * dphi) (q_g * dphi)]
      _ = - delta_q * dphi := by
          rw [sub_self, zero_add, neg_mul]
  · intro K phi hclosed
    rw [m109_gauge_total_derivative_action_telescope, hclosed, sub_self, mul_zero]


/-! ### Section 109.3: `N`-Junction Superinductor Series Array `1/N^2` Kerr Dilution & Resistance-Quantum Criterion -/

/-- Total linear inductive energy of an `N`-junction array (`N = n + 1`) splitting total phase `phi`
    uniformly as `phi / N_F` across identical array junctions of Josephson energy `E_Ja`. -/
def m109_arrayLinearInductiveEnergy (n : Nat) (E_Ja phi : F) : F :=
  let N_F : F := m109_natToF (n + 1)
  finSum (n + 1) (fun _ => (E_Ja / 2) * sq (phi / N_F))

/-- Total quartic Kerr anharmonicity energy of an `N`-junction array (`N = n + 1`) splitting total
    phase `phi` uniformly as `phi / N_F` across identical array junctions of Josephson energy `E_Ja`. -/
def m109_arrayQuarticKerrEnergy (n : Nat) (E_Ja phi : F) : F :=
  let N_F : F := m109_natToF (n + 1)
  finSum (n + 1) (fun _ => (E_Ja / m109_natToF 24) * sq (sq (phi / N_F)))

/-- Quartic Kerr anharmonicity energy `(E_L / 24) * phi^4` of a single junction having equal
    effective inductive energy `E_L`. -/
def m109_singleJunctionEqualInductanceKerrEnergy (E_L phi : F) : F :=
  (E_L / m109_natToF 24) * sq (sq phi)

/-- **Theorem 109.3 (`invented_m109_n_junction_superinductor_array_linear_inductance_and_inverse_square_kerr_dilution`)**:
    For a series array of `N = n + 1` (`N_F = m109_natToF (n + 1)`) identical large-`E_Ja` junctions
    splitting total phase `phi` evenly (`phi_k = phi / N_F`):
    1. Total linear inductive energy `N_F * ((E_Ja / 2) * sq (phi / N_F)) = (E_Ja / (2 * N_F)) * sq phi = ((E_Ja / N_F) / 2) * sq phi`,
       realizing effective inductive energy `E_L = E_Ja / N_F`;
    2. Total quartic Kerr energy `N_F * ((E_Ja / 24) * sq (sq (phi / N_F))) = ((E_Ja / N_F) / (24 * sq N_F)) * sq (sq phi)`,
       diluting Kerr nonlinearity by **`1 / N^2`**; and
    3. For every multi-junction array `N = m + 2 ≥ 2` with `E_Ja > 0` and `phi ≠ 0`, the array
       quartic Kerr energy is strictly smaller than that of a single junction of equal inductance
       `E_L = E_Ja / N_F`. -/
theorem invented_m109_n_junction_superinductor_array_linear_inductance_and_inverse_square_kerr_dilution
    (n : Nat) (E_Ja phi : F) :
    let N_F : F := m109_natToF (n + 1)
    let E_L : F := E_Ja / N_F
    (m109_arrayLinearInductiveEnergy n E_Ja phi = (E_Ja / (2 * N_F)) * sq phi ∧
     (E_Ja / (2 * N_F)) * sq phi = (E_L / 2) * sq phi) ∧
    m109_arrayQuarticKerrEnergy n E_Ja phi =
      (E_L / (m109_natToF 24 * sq N_F)) * sq (sq phi) ∧
    (∀ m : Nat, n = m + 1 → (0 : F) < E_Ja → phi ≠ 0 →
      m109_arrayQuarticKerrEnergy n E_Ja phi <
        m109_singleJunctionEqualInductanceKerrEnergy E_L phi) := by
  let N_F : F := m109_natToF (n + 1)
  have hN : N_F ≠ 0 := m109_natToF_ne_zero_succ n
  have h24_pos : (0 : F) < m109_natToF 24 := m109_natToF_pos_succ 23
  have h24 : (m109_natToF 24 : F) ≠ 0 := ne_of_gt h24_pos
  have hN2 : sq N_F ≠ 0 := mul_ne_zero hN hN
  have h_lin1 :
      m109_arrayLinearInductiveEnergy n E_Ja phi =
        (E_Ja / (2 * N_F)) * sq phi := by
    unfold m109_arrayLinearInductiveEnergy
    rw [m109_finSum_const]
    change N_F * ((E_Ja / 2) * sq (phi / N_F)) = (E_Ja / (2 * N_F)) * sq phi
    calc N_F * ((E_Ja / 2) * sq (phi / N_F))
      _ = (E_Ja / 2) * (N_F * sq (phi / N_F)) := by
          rw [← mul_assoc, mul_comm N_F (E_Ja / 2), mul_assoc]
      _ = (E_Ja / 2) * (sq phi / N_F) := by
          rw [m109_mul_sq_div_self phi hN]
      _ = (E_Ja * sq phi) / (2 * N_F) :=
          m109_div_mul_div E_Ja (sq phi) two_ne_zero hN
      _ = (E_Ja / (2 * N_F)) * sq phi := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (sq phi) (inv _), ← mul_assoc]
  have h_lin2 :
      (E_Ja / (2 * N_F)) * sq phi = ((E_Ja / N_F) / 2) * sq phi := by
    rw [m109_div_div_eq_div_mul E_Ja hN two_ne_zero, mul_comm N_F 2]
  have h_kerr :
      m109_arrayQuarticKerrEnergy n E_Ja phi =
        ((E_Ja / N_F) / ((m109_natToF 24 : F) * sq N_F)) * sq (sq phi) := by
    unfold m109_arrayQuarticKerrEnergy
    rw [m109_finSum_const]
    have hN3 : N_F * sq N_F ≠ 0 := mul_ne_zero hN hN2
    have h24N2 : (m109_natToF 24 : F) * sq N_F ≠ 0 := mul_ne_zero h24 hN2
    change N_F * ((E_Ja / (m109_natToF 24 : F)) * sq (sq (phi / N_F))) =
      ((E_Ja / N_F) / ((m109_natToF 24 : F) * sq N_F)) * sq (sq phi)
    calc N_F * ((E_Ja / (m109_natToF 24 : F)) * sq (sq (phi / N_F)))
      _ = (E_Ja / (m109_natToF 24 : F)) * (N_F * sq (sq (phi / N_F))) := by
          rw [← mul_assoc, mul_comm N_F (E_Ja / (m109_natToF 24 : F)), mul_assoc]
      _ = (E_Ja / (m109_natToF 24 : F)) * (sq (sq phi) / (N_F * sq N_F)) := by
          rw [m109_mul_quartic_div_self phi hN]
      _ = (E_Ja * sq (sq phi)) / ((m109_natToF 24 : F) * (N_F * sq N_F)) :=
          m109_div_mul_div E_Ja (sq (sq phi)) h24 hN3
      _ = (E_Ja / (N_F * ((m109_natToF 24 : F) * sq N_F))) * sq (sq phi) := by
          rw [← mul_assoc (m109_natToF 24 : F) N_F (sq N_F),
              mul_comm (m109_natToF 24 : F) N_F, mul_assoc,
              div_eq_mul_inv, div_eq_mul_inv, mul_assoc E_Ja (sq (sq phi)) _,
              mul_comm (sq (sq phi)) _, ← mul_assoc]
      _ = ((E_Ja / N_F) / ((m109_natToF 24 : F) * sq N_F)) * sq (sq phi) := by
          rw [m109_div_div_eq_div_mul E_Ja hN h24N2]
  refine ⟨⟨h_lin1, h_lin2⟩, h_kerr, ?_⟩
  intro m hm hEJa hphi
  rw [h_kerr]
  unfold m109_singleJunctionEqualInductanceKerrEnergy
  have hEL_pos : (0 : F) < E_Ja / N_F :=
    div_pos hEJa (m109_natToF_pos_succ n)
  have h1_lt_N : (1 : F) < N_F := by
    unfold N_F
    rw [hm]
    exact m109_natToF_one_lt_succ_succ m
  have h1_lt_N2 : (1 : F) < sq N_F := by
    have hsq1 : sq (1 : F) = 1 := mul_one 1
    rw [← hsq1]
    exact m109_sq_strict_mono_pos (le_of_lt OrderedField.zero_lt_one) h1_lt_N
  have h24_lt : (m109_natToF 24 : F) < (m109_natToF 24 : F) * sq N_F := by
    have hm24 := mul_lt_mul_of_pos_left h1_lt_N2 h24_pos
    rw [mul_one] at hm24
    exact hm24
  have h_coeff_lt :
      (E_Ja / N_F) / ((m109_natToF 24 : F) * sq N_F) <
        (E_Ja / N_F) / (m109_natToF 24 : F) :=
    m109_div_lt_div_of_pos_left hEL_pos h24_pos h24_lt
  have h_phi4_pos : (0 : F) < sq (sq phi) :=
    sq_pos_of_ne_zero (ne_of_gt (sq_pos_of_ne_zero hphi))
  exact mul_lt_mul_of_pos_right h_coeff_lt h_phi4_pos

/-- Characteristic impedance squared `Z_char^2 = (N_F * L_J0) / C_shunt` of an `N`-junction
    superinductor shunted by capacitance `C_shunt`. -/
def m109_superinductorImpedanceSq (N_F L_J0 C_shunt : F) : F :=
  (N_F * L_J0) / C_shunt

/-- **Theorem 109.4 (`invented_m109_superinductance_impedance_exceeds_resistance_quantum_criterion`)**:
    Characteristic impedance squared `Z_char_sq = (N_F * L_J0) / C_shunt` strictly exceeds `sq R_Q`
    if and only if `N_F > (C_shunt * sq R_Q) / L_J0`, and whenever `Z_char ≥ 0` satisfies
    `sq Z_char = Z_char_sq` above this array-length threshold, `Z_char > R_Q` strictly enters the
    superinductance regime. -/
theorem invented_m109_superinductance_impedance_exceeds_resistance_quantum_criterion
    {N_F L_J0 C_shunt R_Q : F}
    (hLJ : (0 : F) < L_J0)
    (hC : (0 : F) < C_shunt) :
    ((C_shunt * sq R_Q) / L_J0 < N_F ↔
      sq R_Q < m109_superinductorImpedanceSq N_F L_J0 C_shunt) ∧
    ((C_shunt * sq R_Q) / L_J0 < N_F →
      ∀ Z_char : F, (0 : F) ≤ Z_char →
        sq Z_char = m109_superinductorImpedanceSq N_F L_J0 C_shunt → R_Q < Z_char) := by
  unfold m109_superinductorImpedanceSq
  have hnLJ : L_J0 ≠ 0 := ne_of_gt hLJ
  have hnC : C_shunt ≠ 0 := ne_of_gt hC
  have h_iff : (C_shunt * sq R_Q) / L_J0 < N_F ↔ sq R_Q < (N_F * L_J0) / C_shunt := by
    constructor
    · intro hN
      have hm1 : ((C_shunt * sq R_Q) / L_J0) * L_J0 < N_F * L_J0 :=
        mul_lt_mul_of_pos_right hN hLJ
      rw [div_mul_cancel _ hnLJ] at hm1
      have hm2 : (C_shunt * sq R_Q) * inv C_shunt < (N_F * L_J0) * inv C_shunt :=
        mul_lt_mul_of_pos_right hm1 (inv_pos hC)
      have hl : (C_shunt * sq R_Q) * inv C_shunt = sq R_Q := by
        rw [mul_comm C_shunt (sq R_Q), mul_assoc, mul_inv_cancel hnC, mul_one]
      rw [hl, ← div_eq_mul_inv (N_F * L_J0) C_shunt] at hm2
      exact hm2
    · intro hZ
      have hm1 : sq R_Q * C_shunt < ((N_F * L_J0) / C_shunt) * C_shunt :=
        mul_lt_mul_of_pos_right hZ hC
      rw [div_mul_cancel _ hnC, mul_comm (sq R_Q) C_shunt] at hm1
      have hm2 : (C_shunt * sq R_Q) * inv L_J0 < (N_F * L_J0) * inv L_J0 :=
        mul_lt_mul_of_pos_right hm1 (inv_pos hLJ)
      have hr : (N_F * L_J0) * inv L_J0 = N_F := by
        rw [mul_assoc, mul_inv_cancel hnLJ, mul_one]
      rw [hr, ← div_eq_mul_inv (C_shunt * sq R_Q) L_J0] at hm2
      exact hm2
  refine ⟨h_iff, ?_⟩
  intro hN Z_char hZ_nn hZ_sq
  have h_sq_lt : sq R_Q < sq Z_char := by
    rw [hZ_sq]
    exact h_iff.mp hN
  exact m109_lt_of_sq_lt_sq_nonneg hZ_nn h_sq_lt


/-! ### Section 109.4: Half-Flux-Quantum Frustrated Double-Well Inversion Symmetry & Parity Sweet Spot -/

/-- General half-flux-frustrated (`phi_ext = π`, `cos(phi - π) = -cos phi`) fluxonium potential
    `U_half(phi) = (E_L / 2) * phi^2 + E_J * c(phi)` for any even cosine profile `c`. -/
def m109_halfFluxPotential (E_L E_J : F) (c : F → F) (phi : F) : F :=
  (E_L / 2) * sq phi + E_J * c phi

/-- Quartic Taylor cosine profile `1 - phi^2 / 2 + phi^4 / 24` around `phi = 0`. -/
def m109_quarticCos (phi : F) : F :=
  1 - sq phi / 2 + sq (sq phi) / m109_natToF 24

/-- Quartic half-flux-frustrated fluxonium double-well potential
    `U_q(phi) = (E_L / 2) * phi^2 + E_J * (1 - phi^2 / 2 + phi^4 / 24)`. -/
def m109_quarticHalfFluxPotential (E_L E_J phi : F) : F :=
  m109_halfFluxPotential E_L E_J m109_quarticCos phi

/-- Exact completed-square double-well decomposition of `m109_quarticHalfFluxPotential`:
    `U_q(phi) - U_q(0) = (E_J / 24) * (phi^2 - 6*(E_J - E_L)/E_J)^2 - 3*(E_J - E_L)^2 / (2 * E_J)`. -/
theorem m109_quartic_half_flux_completed_square
    (E_L : F) {E_J : F} (hEJ : E_J ≠ 0) (phi : F) :
    m109_quarticHalfFluxPotential E_L E_J phi - m109_quarticHalfFluxPotential E_L E_J 0 =
      (E_J / m109_natToF 24) * sq (sq phi - (m109_natToF 6 * (E_J - E_L)) / E_J) -
        (3 * sq (E_J - E_L)) / (2 * E_J) := by
  have h12 : (m109_natToF 12 : F) ≠ 0 := m109_natToF_ne_zero_succ 11
  have h24 : (m109_natToF 24 : F) ≠ 0 := m109_natToF_ne_zero_succ 23
  have h_n2 : (m109_natToF 2 : F) = 2 := by
    show ((0 : F) + 1) + 1 = 1 + 1
    rw [zero_add]
  have h_n3 : (m109_natToF 3 : F) = 3 := by
    show (((0 : F) + 1) + 1) + 1 = (1 + 1) + 1
    rw [zero_add]
  have h_sq0 : sq (0 : F) = 0 := mul_zero 0
  have h_u0 : m109_quarticHalfFluxPotential E_L E_J 0 = E_J := by
    unfold m109_quarticHalfFluxPotential m109_halfFluxPotential m109_quarticCos
    rw [h_sq0, h_sq0, mul_zero, zero_add,
        div_eq_mul_inv (0 : F) (2 : F), zero_mul, sub_zero,
        div_eq_mul_inv (0 : F) (m109_natToF 24 : F), zero_mul, add_zero, mul_one]
  have h_lhs :
      m109_quarticHalfFluxPotential E_L E_J phi - m109_quarticHalfFluxPotential E_L E_J 0 =
        (E_J / m109_natToF 24) * sq (sq phi) - ((E_J - E_L) / 2) * sq phi := by
    rw [h_u0]
    unfold m109_quarticHalfFluxPotential m109_halfFluxPotential m109_quarticCos
    have h_dist :
        E_J * (1 - sq phi / 2 + sq (sq phi) / m109_natToF 24) =
          (E_J - (E_J / 2) * sq phi) + (E_J / m109_natToF 24) * sq (sq phi) := by
      rw [mul_add, mul_sub, mul_one]
      have p1 : E_J * (sq phi / 2) = (E_J / 2) * sq phi := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm (sq phi) (inv 2), ← mul_assoc]
      have p2 : E_J * (sq (sq phi) / (m109_natToF 24 : F)) =
          (E_J / (m109_natToF 24 : F)) * sq (sq phi) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm (sq (sq phi)) (inv (m109_natToF 24 : F)),
            ← mul_assoc]
      rw [p1, p2]
    rw [h_dist]
    calc ((E_L / 2) * sq phi + ((E_J - (E_J / 2) * sq phi) +
            (E_J / m109_natToF 24) * sq (sq phi))) - E_J
      _ = (((E_L / 2) * sq phi + (E_J / m109_natToF 24) * sq (sq phi)) +
            (E_J - (E_J / 2) * sq phi)) - E_J := by
          rw [add_comm (E_J - (E_J / 2) * sq phi) _, ← add_assoc]
      _ = ((E_L / 2) * sq phi + (E_J / m109_natToF 24) * sq (sq phi)) - (E_J / 2) * sq phi := by
          rw [sub_eq_add_neg _ E_J, add_assoc, sub_eq_add_neg E_J ((E_J / 2) * sq phi),
              add_comm E_J (-((E_J / 2) * sq phi)), add_assoc (-((E_J / 2) * sq phi)) E_J (-E_J),
              add_neg_cancel, add_zero, ← sub_eq_add_neg]
      _ = (E_J / m109_natToF 24) * sq (sq phi) + ((E_L / 2) * sq phi - (E_J / 2) * sq phi) := by
          rw [add_comm ((E_L / 2) * sq phi) _, sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
      _ = (E_J / m109_natToF 24) * sq (sq phi) - ((E_J - E_L) / 2) * sq phi := by
          have hd : (E_L / 2) * sq phi - (E_J / 2) * sq phi = -(((E_J - E_L) / 2) * sq phi) := by
            rw [← neg_sub ((E_J / 2) * sq phi) ((E_L / 2) * sq phi), ← sub_mul,
                div_eq_mul_inv E_J 2, div_eq_mul_inv E_L 2, ← sub_mul, ← div_eq_mul_inv]
          rw [hd, ← sub_eq_add_neg]
  rw [h_lhs]
  let u : F := sq phi
  let d : F := E_J - E_L
  let u0 : F := ((m109_natToF 6 : F) * d) / E_J
  have h_sq_expand : sq (u - u0) = (sq u - 2 * u * u0) + sq u0 := by
    unfold sq
    have h2u : 2 * u * u0 = u * u0 + u * u0 := by
      show ((1 : F) + 1) * u * u0 = u * u0 + u * u0
      rw [add_mul, one_mul, add_mul]
    calc (u - u0) * (u - u0)
      _ = (u - u0) * u - (u - u0) * u0 := mul_sub (u - u0) u u0
      _ = (u * u - u0 * u) - (u * u0 - u0 * u0) := by rw [sub_mul, sub_mul]
      _ = (u * u - u * u0) + (u0 * u0 - u * u0) := by
          rw [mul_comm u0 u, sub_eq_add_neg (u * u - u * u0) (u * u0 - u0 * u0), neg_sub]
      _ = ((u * u - u * u0) + (-(u * u0))) + u0 * u0 := by
          rw [sub_eq_add_neg (u0 * u0) (u * u0), add_comm (u0 * u0) (-(u * u0)), ← add_assoc]
      _ = (u * u - (u * u0 + u * u0)) + u0 * u0 := by
          rw [sub_eq_add_neg (u * u) (u * u0), add_assoc (u * u) (-(u * u0)) (-(u * u0)),
              ← neg_add, ← sub_eq_add_neg]
      _ = (u * u - 2 * u * u0) + u0 * u0 := by rw [h2u]
  have h_mid :
      (E_J / (m109_natToF 24 : F)) * (2 * u * u0) = (d / 2) * u := by
    have h12_2 : (m109_natToF 24 : F) = (m109_natToF 12 : F) * 2 := by
      have hm := m109_natToF_mul (F := F) 12 2
      rw [h_n2] at hm
      exact hm
    have h2_6 : (2 : F) * m109_natToF 6 = m109_natToF 12 := by
      have hm := (m109_natToF_mul (F := F) 2 6).symm
      rw [h_n2] at hm
      exact hm
    have h2u_eq : 2 * u * u0 = (((m109_natToF 12 : F) * d) * u) / E_J := by
      unfold u0
      calc (2 * u) * (((m109_natToF 6 : F) * d) / E_J)
        _ = (2 * u) * (((m109_natToF 6 : F) * d) * inv E_J) := by rw [div_eq_mul_inv]
        _ = ((2 * ((m109_natToF 6 : F) * d)) * (u * inv E_J)) :=
            mul_mul_mul_comm 2 u ((m109_natToF 6 : F) * d) (inv E_J)
        _ = (((2 * (m109_natToF 6 : F)) * d) * u) * inv E_J := by
            rw [← mul_assoc 2 (m109_natToF 6 : F) d, ← mul_assoc]
        _ = (((m109_natToF 12 : F) * d) * u) / E_J := by
            rw [h2_6, ← div_eq_mul_inv]
    rw [h2u_eq, m109_div_mul_div E_J (((m109_natToF 12 : F) * d) * u) h24 hEJ]
    have h_num : E_J * (((m109_natToF 12 : F) * d) * u) =
        (E_J * (m109_natToF 12 : F)) * (d * u) := by
      rw [← mul_assoc E_J ((m109_natToF 12 : F) * d) u,
          ← mul_assoc E_J (m109_natToF 12 : F) d,
          mul_assoc (E_J * (m109_natToF 12 : F)) d u]
    have h_den : (m109_natToF 24 : F) * E_J = (E_J * (m109_natToF 12 : F)) * 2 := by
      rw [h12_2, mul_comm ((m109_natToF 12 : F) * 2) E_J,
          ← mul_assoc E_J (m109_natToF 12 : F) 2]
    rw [h_num, h_den, m109_mul_div_mul_left (d * u) (mul_ne_zero hEJ h12) two_ne_zero,
        div_eq_mul_inv (d * u) 2, mul_assoc d u (inv 2), mul_comm u (inv 2),
        ← mul_assoc d (inv 2) u, ← div_eq_mul_inv]
  have h_tail :
      (E_J / (m109_natToF 24 : F)) * sq u0 = (3 * sq d) / (2 * E_J) := by
    have h12_2 : (m109_natToF 24 : F) = (m109_natToF 12 : F) * 2 := by
      have hm := m109_natToF_mul (F := F) 12 2
      rw [h_n2] at hm
      exact hm
    have h6_6 : sq (m109_natToF 6 : F) = (m109_natToF 12 : F) * 3 := by
      unfold sq
      calc (m109_natToF 6 : F) * m109_natToF 6
        _ = m109_natToF 36 := (m109_natToF_mul (F := F) 6 6).symm
        _ = m109_natToF (12 * 3) := rfl
        _ = (m109_natToF 12 : F) * m109_natToF 3 := m109_natToF_mul 12 3
        _ = (m109_natToF 12 : F) * 3 := by rw [h_n3]
    have h_squ0 : sq u0 = (((m109_natToF 12 : F) * 3) * sq d) / (E_J * E_J) := by
      unfold u0
      rw [m109_sq_div _ hEJ]
      have hsq_prod : sq ((m109_natToF 6 : F) * d) = sq (m109_natToF 6 : F) * sq d :=
        mul_mul_mul_comm (m109_natToF 6 : F) d (m109_natToF 6 : F) d
      rw [hsq_prod, h6_6]
      rfl
    rw [h_squ0, m109_div_mul_div E_J (((m109_natToF 12 : F) * 3) * sq d) h24 (mul_ne_zero hEJ hEJ)]
    have h_num : E_J * (((m109_natToF 12 : F) * 3) * sq d) =
        (E_J * (m109_natToF 12 : F)) * (3 * sq d) := by
      rw [← mul_assoc E_J ((m109_natToF 12 : F) * 3) (sq d),
          ← mul_assoc E_J (m109_natToF 12 : F) 3,
          mul_assoc (E_J * (m109_natToF 12 : F)) 3 (sq d)]
    have h_den : (m109_natToF 24 : F) * (E_J * E_J) =
        (E_J * (m109_natToF 12 : F)) * (2 * E_J) := by
      rw [h12_2, mul_mul_mul_comm (m109_natToF 12 : F) 2 E_J E_J,
          mul_comm (m109_natToF 12 : F) E_J]
    rw [h_num, h_den,
        m109_mul_div_mul_left (3 * sq d) (mul_ne_zero hEJ h12) (mul_ne_zero two_ne_zero hEJ)]
  apply Eq.symm
  calc (E_J / (m109_natToF 24 : F)) * sq (u - u0) - (3 * sq d) / (2 * E_J)
    _ = ((E_J / (m109_natToF 24 : F)) * (sq u - 2 * u * u0) +
          (E_J / (m109_natToF 24 : F)) * sq u0) - (3 * sq d) / (2 * E_J) := by
        rw [h_sq_expand, mul_add]
    _ = (E_J / (m109_natToF 24 : F)) * (sq u - 2 * u * u0) := by
        rw [h_tail, add_sub_cancel]
    _ = (E_J / (m109_natToF 24 : F)) * sq u -
          (E_J / (m109_natToF 24 : F)) * (2 * u * u0) := mul_sub _ _ _
    _ = (E_J / (m109_natToF 24 : F)) * sq u - (d / 2) * u := by rw [h_mid]

/-- **Theorem 109.5 (`invented_m109_half_flux_quantum_frustrated_double_well_inversion_symmetry`)**:
    At external half-flux frustration (`phi_ext = π`, `U_half(phi) = (E_L / 2) * phi^2 + E_J * c(phi)`):
    1. For any even cosine profile `c(-phi) = c(phi)`, `U_half(-phi) = U_half(phi)` holds identically;
    2. For `0 < E_J` and `E_L < E_J` in the quartic Taylor double-well potential `U_q`, `phi = 0` is
       always a strict local barrier maximum (`∃ phi_star > 0`, `U_q(phi_star) = U_q(-phi_star) < U_q(0)`
       constructively over ANY `OrderedField F`); and
    3. Any twin fluxon coordinates `±phi_min` satisfying `sq phi_min = 6 * (E_J - E_L) / E_J` are
       symmetric global minima strictly below the `phi = 0` barrier (`U_q(±phi_min) < U_q(0)` and
       `∀ phi, U_q(phi_min) ≤ U_q(phi)`). -/
theorem invented_m109_half_flux_quantum_frustrated_double_well_inversion_symmetry
    {E_L E_J : F} (c : F → F)
    (hc_even : ∀ phi : F, c (-phi) = c phi)
    (hEJ : (0 : F) < E_J)
    (h_frust : E_L < E_J) :
    (∀ phi : F, m109_halfFluxPotential E_L E_J c (-phi) = m109_halfFluxPotential E_L E_J c phi) ∧
    (∃ phi_star : F, (0 : F) < phi_star ∧
      m109_quarticHalfFluxPotential E_L E_J (-phi_star) =
        m109_quarticHalfFluxPotential E_L E_J phi_star ∧
      m109_quarticHalfFluxPotential E_L E_J phi_star <
        m109_quarticHalfFluxPotential E_L E_J 0) ∧
    (∀ phi_min : F, sq phi_min = (m109_natToF 6 * (E_J - E_L)) / E_J →
      m109_quarticHalfFluxPotential E_L E_J (-phi_min) =
        m109_quarticHalfFluxPotential E_L E_J phi_min ∧
      m109_quarticHalfFluxPotential E_L E_J phi_min <
        m109_quarticHalfFluxPotential E_L E_J 0 ∧
      (∀ phi : F, m109_quarticHalfFluxPotential E_L E_J phi_min ≤
        m109_quarticHalfFluxPotential E_L E_J phi)) := by
  have h01 : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have h_even_general :
      ∀ (g : F → F), (∀ phi : F, g (-phi) = g phi) →
        ∀ phi : F, m109_halfFluxPotential E_L E_J g (-phi) =
          m109_halfFluxPotential E_L E_J g phi := by
    intro g hg phi
    unfold m109_halfFluxPotential
    rw [m109_sq_neg, hg phi]
  have h_qcos_even : ∀ phi : F, m109_quarticCos (-phi) = m109_quarticCos phi := by
    intro phi
    unfold m109_quarticCos
    rw [m109_sq_neg]
  have hnEJ : E_J ≠ 0 := ne_of_gt hEJ
  have hd_pos : (0 : F) < E_J - E_L := sub_pos_of_lt h_frust
  have h24_pos : (0 : F) < m109_natToF 24 := m109_natToF_pos_succ 23
  refine ⟨h_even_general c hc_even, ?_, ?_⟩
  · let X : F := ((m109_natToF 12 : F) * (E_J - E_L)) / E_J
    have hX_pos : (0 : F) < X :=
      div_pos (OrderedField.mul_pos (m109_natToF_pos_succ 11) hd_pos) hEJ
    let phi_star : F := X / (1 + X)
    have h1X_pos : (0 : F) < 1 + X := add_pos h01 hX_pos
    have h_star_pos : (0 : F) < phi_star := div_pos hX_pos h1X_pos
    have h_star_lt_one : phi_star < 1 := by
      have hX_lt : X < 1 + X := by
        have h := OrderedField.add_lt_add_left h01 X
        rw [add_zero, add_comm X (1 : F)] at h
        exact h
      have hm := mul_lt_mul_of_pos_right hX_lt (inv_pos h1X_pos)
      rw [mul_inv_cancel (ne_of_gt h1X_pos), ← div_eq_mul_inv] at hm
      exact hm
    have h_star_lt_X : phi_star < X := by
      have h1_lt : (1 : F) < 1 + X := by
        have h := OrderedField.add_lt_add_left hX_pos (1 : F)
        rw [add_zero] at h
        exact h
      have hd : X / (1 + X) < X / (1 : F) :=
        m109_div_lt_div_of_pos_left hX_pos h01 h1_lt
      have hX1 : X / (1 : F) = X := by
        calc X / (1 : F)
          _ = (X * 1) / (1 : F) := by rw [mul_one]
          _ = X := mul_div_cancel_right X (ne_of_gt h01)
      rw [hX1] at hd
      exact hd
    have h_sq_lt_X : sq phi_star < X := by
      have hm : phi_star * phi_star < (1 : F) * phi_star :=
        mul_lt_mul_of_pos_right h_star_lt_one h_star_pos
      rw [one_mul] at hm
      exact OrderedField.lt_trans hm h_star_lt_X
    refine ⟨phi_star, h_star_pos, h_even_general m109_quarticCos h_qcos_even phi_star, ?_⟩
    have h_diff_eq :
        m109_quarticHalfFluxPotential E_L E_J phi_star -
          m109_quarticHalfFluxPotential E_L E_J 0 =
        sq phi_star * ((E_J / (m109_natToF 24 : F)) * sq phi_star - (E_J - E_L) / 2) := by
      have hcs := m109_quartic_half_flux_completed_square E_L hnEJ phi_star
      have h0 := m109_quartic_half_flux_completed_square E_L hnEJ 0
      have hu0_zero : sq (0 : F) = 0 := mul_zero 0
      let a : F := sq phi_star
      let b : F := ((m109_natToF 6 : F) * (E_J - E_L)) / E_J
      have h0b : sq ((0 : F) - b) = sq b := by
        rw [sub_eq_add_neg, zero_add, m109_sq_neg]
      have h0_clean :
          m109_quarticHalfFluxPotential E_L E_J 0 -
            m109_quarticHalfFluxPotential E_L E_J 0 =
          (E_J / (m109_natToF 24 : F)) * sq b - (3 * sq (E_J - E_L)) / (2 * E_J) := by
        rw [h0, hu0_zero]
        change (E_J / (m109_natToF 24 : F)) * sq ((0 : F) - b) -
            (3 * sq (E_J - E_L)) / (2 * E_J) =
          (E_J / (m109_natToF 24 : F)) * sq b - (3 * sq (E_J - E_L)) / (2 * E_J)
        rw [h0b]
      have h_sub_0 :
          m109_quarticHalfFluxPotential E_L E_J phi_star -
            m109_quarticHalfFluxPotential E_L E_J 0 =
          (E_J / (m109_natToF 24 : F)) * (sq (a - b) - sq b) := by
        calc m109_quarticHalfFluxPotential E_L E_J phi_star -
              m109_quarticHalfFluxPotential E_L E_J 0
          _ = (m109_quarticHalfFluxPotential E_L E_J phi_star -
                m109_quarticHalfFluxPotential E_L E_J 0) -
              (m109_quarticHalfFluxPotential E_L E_J 0 -
                m109_quarticHalfFluxPotential E_L E_J 0) := by
              rw [sub_self (m109_quarticHalfFluxPotential E_L E_J 0), sub_zero]
          _ = ((E_J / (m109_natToF 24 : F)) * sq (a - b) - (3 * sq (E_J - E_L)) / (2 * E_J)) -
              ((E_J / (m109_natToF 24 : F)) * sq b - (3 * sq (E_J - E_L)) / (2 * E_J)) := by
              rw [hcs, h0_clean]
          _ = (E_J / (m109_natToF 24 : F)) * (sq (a - b) - sq b) := by
              rw [m109_sub_sub_sub_cancel_right, ← mul_sub]
      rw [h_sub_0]
      have h_ab : sq (a - b) - sq b = a * (a - 2 * b) := by
        unfold sq
        calc (a - b) * (a - b) - b * b
          _ = ((a - b) * a - (a - b) * b) - b * b := by rw [mul_sub]
          _ = ((a * a - b * a) - (a * b - b * b)) - b * b := by rw [sub_mul, sub_mul]
          _ = ((a * a - a * b) + (b * b - a * b)) - b * b := by
              rw [mul_comm b a, sub_eq_add_neg (a * a - a * b) (a * b - b * b), neg_sub]
          _ = (a * a - a * b) - a * b := by
              rw [sub_eq_add_neg (b * b) (a * b), add_comm (b * b) (-(a * b)),
                  ← add_assoc (a * a - a * b) (-(a * b)) (b * b), add_sub_cancel,
                  ← sub_eq_add_neg]
          _ = a * a - (a * b + a * b) := by
              rw [sub_eq_add_neg (a * a - a * b) (a * b), sub_eq_add_neg (a * a) (a * b),
                  add_assoc, ← neg_add, ← sub_eq_add_neg]
          _ = a * (a - 2 * b) := by
              have h2ab : a * b + a * b = a * (2 * b) := by
                show a * b + a * b = a * ((1 + 1) * b)
                rw [add_mul, one_mul, mul_add]
              rw [h2ab, ← mul_sub]
      have h_2b :
          (E_J / (m109_natToF 24 : F)) * (2 * b) = (E_J - E_L) / 2 := by
        unfold b
        have h_n2 : (m109_natToF 2 : F) = 2 := by
          show ((0 : F) + 1) + 1 = 1 + 1
          rw [zero_add]
        have h12_2 : (m109_natToF 24 : F) = (m109_natToF 12 : F) * 2 := by
          have hm := m109_natToF_mul (F := F) 12 2
          rw [h_n2] at hm
          exact hm
        have h2_6 : (2 : F) * m109_natToF 6 = m109_natToF 12 := by
          have hm := (m109_natToF_mul (F := F) 2 6).symm
          rw [h_n2] at hm
          exact hm
        have h12 : (m109_natToF 12 : F) ≠ 0 := m109_natToF_ne_zero_succ 11
        have h2b_eq : 2 * (((m109_natToF 6 : F) * (E_J - E_L)) / E_J) =
            ((m109_natToF 12 : F) * (E_J - E_L)) / E_J := by
          rw [div_eq_mul_inv, ← mul_assoc,
              ← mul_assoc 2 (m109_natToF 6 : F) (E_J - E_L), h2_6, ← div_eq_mul_inv]
        rw [h2b_eq, m109_div_mul_div E_J ((m109_natToF 12 : F) * (E_J - E_L)) (ne_of_gt h24_pos) hnEJ]
        have h_num : E_J * ((m109_natToF 12 : F) * (E_J - E_L)) =
            (E_J * (m109_natToF 12 : F)) * (E_J - E_L) :=
          (mul_assoc E_J (m109_natToF 12 : F) (E_J - E_L)).symm
        have h_den : (m109_natToF 24 : F) * E_J = (E_J * (m109_natToF 12 : F)) * 2 := by
          rw [h12_2, mul_comm ((m109_natToF 12 : F) * 2) E_J, ← mul_assoc]
        rw [h_num, h_den, m109_mul_div_mul_left (E_J - E_L) (mul_ne_zero hnEJ h12) two_ne_zero]
      rw [h_ab]
      calc (E_J / (m109_natToF 24 : F)) * (a * (a - 2 * b))
        _ = ((E_J / (m109_natToF 24 : F)) * a) * (a - 2 * b) := (mul_assoc _ _ _).symm
        _ = (a * (E_J / (m109_natToF 24 : F))) * (a - 2 * b) := by
            rw [mul_comm (E_J / (m109_natToF 24 : F)) a]
        _ = a * ((E_J / (m109_natToF 24 : F)) * (a - 2 * b)) := mul_assoc _ _ _
        _ = a * ((E_J / (m109_natToF 24 : F)) * a - (E_J - E_L) / 2) := by
            rw [mul_sub, h_2b]
    have h_factor_neg : (E_J / (m109_natToF 24 : F)) * sq phi_star < (E_J - E_L) / 2 := by
      have hm := mul_lt_mul_of_pos_left h_sq_lt_X (div_pos hEJ h24_pos)
      have h_rhs_X : (E_J / (m109_natToF 24 : F)) * X = (E_J - E_L) / 2 := by
        unfold X
        have h_n2 : (m109_natToF 2 : F) = 2 := by
          show ((0 : F) + 1) + 1 = 1 + 1
          rw [zero_add]
        have h12_2 : (m109_natToF 24 : F) = (m109_natToF 12 : F) * 2 := by
          have hm2 := m109_natToF_mul (F := F) 12 2
          rw [h_n2] at hm2
          exact hm2
        have h12 : (m109_natToF 12 : F) ≠ 0 := m109_natToF_ne_zero_succ 11
        rw [m109_div_mul_div E_J ((m109_natToF 12 : F) * (E_J - E_L)) (ne_of_gt h24_pos) hnEJ]
        have h_num : E_J * ((m109_natToF 12 : F) * (E_J - E_L)) =
            (E_J * (m109_natToF 12 : F)) * (E_J - E_L) :=
          (mul_assoc E_J (m109_natToF 12 : F) (E_J - E_L)).symm
        have h_den : (m109_natToF 24 : F) * E_J = (E_J * (m109_natToF 12 : F)) * 2 := by
          rw [h12_2, mul_comm ((m109_natToF 12 : F) * 2) E_J, ← mul_assoc]
        rw [h_num, h_den, m109_mul_div_mul_left (E_J - E_L) (mul_ne_zero hnEJ h12) two_ne_zero]
      rw [h_rhs_X] at hm
      exact hm
    have h_neg_diff :
        (0 : F) < m109_quarticHalfFluxPotential E_L E_J 0 -
          m109_quarticHalfFluxPotential E_L E_J phi_star := by
      rw [← neg_sub (m109_quarticHalfFluxPotential E_L E_J phi_star) _, h_diff_eq,
          ← mul_neg, neg_sub]
      exact OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt h_star_pos))
        (sub_pos_of_lt h_factor_neg)
    exact lt_of_sub_pos h_neg_diff
  · intro phi_min h_min_sq
    refine ⟨h_even_general m109_quarticCos h_qcos_even phi_min, ?_, ?_⟩
    · have hcs := m109_quartic_half_flux_completed_square E_L hnEJ phi_min
      rw [h_min_sq, sub_self] at hcs
      have hsq0 : (E_J / (m109_natToF 24 : F)) * sq (0 : F) = 0 := by
        unfold sq
        rw [mul_zero, mul_zero]
      rw [hsq0] at hcs
      have h_barrier_pos : (0 : F) < (3 * sq (E_J - E_L)) / (2 * E_J) :=
        div_pos (OrderedField.mul_pos three_pos (sq_pos_of_ne_zero (ne_of_gt hd_pos)))
          (OrderedField.mul_pos two_pos hEJ)
      have h_pos_drop :
          (0 : F) < m109_quarticHalfFluxPotential E_L E_J 0 -
            m109_quarticHalfFluxPotential E_L E_J phi_min := by
        rw [← neg_sub (m109_quarticHalfFluxPotential E_L E_J phi_min) _, hcs, neg_sub, sub_zero]
        exact h_barrier_pos
      exact lt_of_sub_pos h_pos_drop
    · intro phi
      apply hyst_sub_nonneg_iff.mp
      have hcs_phi := m109_quartic_half_flux_completed_square E_L hnEJ phi
      have hcs_min := m109_quartic_half_flux_completed_square E_L hnEJ phi_min
      rw [h_min_sq, sub_self] at hcs_min
      have hsq0 : (E_J / (m109_natToF 24 : F)) * sq (0 : F) = 0 := by
        unfold sq
        rw [mul_zero, mul_zero]
      rw [hsq0] at hcs_min
      have h_diff_min :
          m109_quarticHalfFluxPotential E_L E_J phi -
            m109_quarticHalfFluxPotential E_L E_J phi_min =
          (m109_quarticHalfFluxPotential E_L E_J phi -
            m109_quarticHalfFluxPotential E_L E_J 0) -
          (m109_quarticHalfFluxPotential E_L E_J phi_min -
            m109_quarticHalfFluxPotential E_L E_J 0) :=
        (m109_sub_sub_sub_cancel_right _ _ _).symm
      rw [h_diff_min, hcs_phi, hcs_min, m109_sub_sub_sub_cancel_right, sub_zero]
      exact mul_nonneg (le_of_lt (div_pos hEJ h24_pos)) (sq_nonneg _)


/-! ### Section 109.5: Parity Selection Rules, Constructive Dipole Gate Coupling, & Quasiparticle Suppression -/

/-- Definite spatial inversion parity (`psi(-x) = psi(x)` even OR `psi(-x) = -psi(x)` odd). -/
def m109_IsDefiniteParity (psi : F → F) : Prop :=
  (∀ x : F, psi (-x) = psi x) ∨ (∀ x : F, psi (-x) = -(psi x))

/-- Probability density `sq (psi x)` of any definite-parity wavefunction is strictly even. -/
theorem m109_definite_parity_prob_even {psi : F → F} (h_par : m109_IsDefiniteParity psi) (x : F) :
    sq (psi (-x)) = sq (psi x) := by
  cases h_par with
  | inl heven => rw [heven x]
  | inr hodd => rw [hodd x, m109_sq_neg]

/-- Diagonal expectation value of operator `O_op` on a reflection-symmetric `2M`-grid
    `{(x_k, -x_k) : k < M}`. -/
def m109_pairedGridDiagonalExpectation
    (M : Nat) (x : Fin M → F) (psi O_op : F → F) : F :=
  finSum M (fun k =>
    sq (psi (x k)) * O_op (x k) + sq (psi (-(x k))) * O_op (-(x k)))

/-- Off-diagonal transition matrix element `<psi_a | O_op | psi_b>` on a reflection-symmetric
    `2M`-grid `{(x_k, -x_k) : k < M}`. -/
def m109_pairedGridTransitionMatrixElement
    (M : Nat) (x : Fin M → F) (psi_a O_op psi_b : F → F) : F :=
  finSum M (fun k =>
    psi_a (x k) * O_op (x k) * psi_b (x k) +
    psi_a (-(x k)) * O_op (-(x k)) * psi_b (-(x k)))

/-- **Theorem 109.6 (`invented_m109_half_flux_parity_selection_rule_zero_first_order_flux_noise`)**:
    For any definite-parity eigenstate `psi` (`psi(-x) = ±psi(x)`) on a symmetric `2M`-grid,
    the diagonal expectation of any odd flux-noise operator `O_op(-x) = -O_op(x)` vanishes
    identically (`∑_k (sq(psi(x_k)) * O_op(x_k) + sq(psi(-x_k)) * O_op(-x_k)) = 0`), establishing
    zero first-order flux dispersion `∂E / ∂Φ_ext = 0` at the half-flux sweet spot. -/
theorem invented_m109_half_flux_parity_selection_rule_zero_first_order_flux_noise
    (M : Nat) (x : Fin M → F) (psi O_op : F → F)
    (h_par : m109_IsDefiniteParity psi)
    (h_odd : ∀ u : F, O_op (-u) = -(O_op u)) :
    m109_pairedGridDiagonalExpectation M x psi O_op = 0 := by
  unfold m109_pairedGridDiagonalExpectation
  calc finSum M (fun k =>
          sq (psi (x k)) * O_op (x k) + sq (psi (-(x k))) * O_op (-(x k)))
    _ = finSum M (fun _ => (0 : F)) := by
        apply finSum_congr
        intro k
        rw [m109_definite_parity_prob_even h_par (x k), h_odd (x k), mul_neg, add_neg_cancel]
    _ = 0 := finSum_zero M

/-- **Theorem 109.7 (`invented_m109_opposite_parity_plasmon_fluxon_nonzero_dipole_gate_coupling`)**:
    At the half-flux sweet spot, while diagonal phase-dipole moments `<0|φ|0> = 0` and `<1|φ|1> = 0`
    vanish identically for an even ground state `psi_0(-x) = psi_0(x)` and an odd excited state
    `psi_1(-x) = -psi_1(x)`, the off-diagonal dipole transition integrand doubles constructively
    across every symmetric pair (`psi_0(x)*x*psi_1(x) + psi_0(-x)*(-x)*psi_1(-x) = 2 * x * psi_0(x) * psi_1(x)`)
    and produces a strictly nonzero transition dipole `<0|φ|1> ≠ 0` whenever half-grid overlap is
    nonnegative and strictly positive at at least one node `k0`. -/
theorem invented_m109_opposite_parity_plasmon_fluxon_nonzero_dipole_gate_coupling
    (M : Nat) (x : Fin M → F) (psi_0 psi_1 : F → F)
    (h_even0 : ∀ u : F, psi_0 (-u) = psi_0 u)
    (h_odd1 : ∀ u : F, psi_1 (-u) = -(psi_1 u)) :
    m109_pairedGridDiagonalExpectation M x psi_0 (fun u => u) = 0 ∧
    m109_pairedGridDiagonalExpectation M x psi_1 (fun u => u) = 0 ∧
    (∀ u : F,
      psi_0 u * u * psi_1 u + psi_0 (-u) * (-u) * psi_1 (-u) =
        2 * u * psi_0 u * psi_1 u) ∧
    ((∀ k : Fin M, (0 : F) ≤ x k * psi_0 (x k) * psi_1 (x k)) →
     (∃ k0 : Fin M, (0 : F) < x k0 * psi_0 (x k0) * psi_1 (x k0)) →
     m109_pairedGridTransitionMatrixElement M x psi_0 (fun u => u) psi_1 ≠ 0) := by
  have h_pair :
      ∀ u : F,
        psi_0 u * u * psi_1 u + psi_0 (-u) * (-u) * psi_1 (-u) =
          2 * u * psi_0 u * psi_1 u := by
    intro u
    rw [h_even0 u, h_odd1 u, mul_neg (psi_0 u) u, neg_mul_neg (psi_0 u * u) (psi_1 u)]
    have h_comm : psi_0 u * u = u * psi_0 u := mul_comm (psi_0 u) u
    rw [h_comm]
    show (u * psi_0 u) * psi_1 u + (u * psi_0 u) * psi_1 u = ((1 + 1) * u) * psi_0 u * psi_1 u
    rw [← add_mul (u * psi_0 u) (u * psi_0 u) (psi_1 u)]
    have h_dbl : u * psi_0 u + u * psi_0 u = ((1 + 1) * u) * psi_0 u := by
      calc u * psi_0 u + u * psi_0 u
        _ = 1 * (u * psi_0 u) + 1 * (u * psi_0 u) := by rw [one_mul]
        _ = (1 + 1) * (u * psi_0 u) := (add_mul 1 1 (u * psi_0 u)).symm
        _ = ((1 + 1) * u) * psi_0 u := (mul_assoc (1 + 1) u (psi_0 u)).symm
    rw [h_dbl]
  refine ⟨
    invented_m109_half_flux_parity_selection_rule_zero_first_order_flux_noise
      M x psi_0 (fun u => u) (Or.inl h_even0) (fun _ => rfl),
    invented_m109_half_flux_parity_selection_rule_zero_first_order_flux_noise
      M x psi_1 (fun u => u) (Or.inr h_odd1) (fun _ => rfl),
    h_pair,
    ?_⟩
  intro h_nn h_pos
  cases h_pos with
  | intro k0 hk0 =>
    unfold m109_pairedGridTransitionMatrixElement
    have h_sum_eq :
        finSum M (fun k =>
          psi_0 (x k) * x k * psi_1 (x k) + psi_0 (-(x k)) * (-(x k)) * psi_1 (-(x k))) =
        finSum M (fun k => 2 * (x k * psi_0 (x k) * psi_1 (x k))) := by
      apply finSum_congr
      intro k
      rw [h_pair (x k), mul_assoc 2 (x k) (psi_0 (x k)),
          mul_assoc 2 (x k * psi_0 (x k)) (psi_1 (x k))]
    rw [h_sum_eq]
    have h_term_nn : ∀ k : Fin M, (0 : F) ≤ 2 * (x k * psi_0 (x k) * psi_1 (x k)) :=
      fun k => mul_nonneg (le_of_lt two_pos) (h_nn k)
    have h_term_pos : (0 : F) < 2 * (x k0 * psi_0 (x k0) * psi_1 (x k0)) :=
      OrderedField.mul_pos two_pos hk0
    exact ne_of_gt (finSum_pos_of_pos_at M _ h_term_nn k0 h_term_pos)


/-! ### Section 109.6: Low-Frequency Dielectric `T_1` Enhancement, Giant Anharmonicity, Quasiparticle Node, & Array Cutoff -/

/-- Ohmic capacitive dielectric Fermi-Golden-Rule relaxation rate
    `Γ_1(ω) = (ω^2 / Q_cap) * M_phi_sq`. -/
def m109_dielectricRelaxationRate (Q_cap omega M_phi_sq : F) : F :=
  (sq omega / Q_cap) * M_phi_sq

/-- Dielectric energy-relaxation lifetime `T_1(ω) = 1 / Γ_1(ω)`. -/
def m109_dielectricRelaxationLifetime (Q_cap omega M_phi_sq : F) : F :=
  1 / m109_dielectricRelaxationRate Q_cap omega M_phi_sq

/-- **Theorem 109.8 (`invented_m109_dielectric_loss_fermi_golden_rule_low_frequency_t1_enhancement`)**:
    Under ohmic capacitive dielectric loss `Γ_1(ω) = (ω^2 / Q_cap) * M_phi_sq` (`Q_cap > 0`),
    lowering the heavy-fluxonium transition frequency `0 < ω_flux < ω_trans` at bounded matrix
    element `0 < M_flux_sq ≤ M_trans_sq` strictly suppresses the relaxation rate
    `Γ_1(ω_flux) < Γ_1(ω_trans)` and strictly enhances lifetime `T_1(ω_trans) < T_1(ω_flux)`. -/
theorem invented_m109_dielectric_loss_fermi_golden_rule_low_frequency_t1_enhancement
    {Q_cap omega_flux omega_trans M_flux_sq M_trans_sq : F}
    (hQ : (0 : F) < Q_cap)
    (hw_flux : (0 : F) < omega_flux)
    (hw_lt : omega_flux < omega_trans)
    (hM_pos : (0 : F) < M_flux_sq)
    (hM_le : M_flux_sq ≤ M_trans_sq) :
    m109_dielectricRelaxationRate Q_cap omega_flux M_flux_sq <
      m109_dielectricRelaxationRate Q_cap omega_trans M_trans_sq ∧
    m109_dielectricRelaxationLifetime Q_cap omega_trans M_trans_sq <
      m109_dielectricRelaxationLifetime Q_cap omega_flux M_flux_sq := by
  have h_sq_lt : sq omega_flux < sq omega_trans :=
    m109_sq_strict_mono_pos (le_of_lt hw_flux) hw_lt
  have h_div_lt : sq omega_flux / Q_cap < sq omega_trans / Q_cap := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right h_sq_lt (inv_pos hQ)
  have h_step1 :
      (sq omega_flux / Q_cap) * M_flux_sq < (sq omega_trans / Q_cap) * M_flux_sq :=
    mul_lt_mul_of_pos_right h_div_lt hM_pos
  have hw_trans : (0 : F) < omega_trans := OrderedField.lt_trans hw_flux hw_lt
  have h_wt_div_pos : (0 : F) < sq omega_trans / Q_cap :=
    div_pos (sq_pos_of_ne_zero (ne_of_gt hw_trans)) hQ
  have h_gamma_lt :
      m109_dielectricRelaxationRate Q_cap omega_flux M_flux_sq <
        m109_dielectricRelaxationRate Q_cap omega_trans M_trans_sq := by
    unfold m109_dielectricRelaxationRate
    cases (le_iff_lt_or_eq M_flux_sq M_trans_sq).mp hM_le with
    | inl hM_lt =>
      have h_step2 :
          (sq omega_trans / Q_cap) * M_flux_sq < (sq omega_trans / Q_cap) * M_trans_sq :=
        mul_lt_mul_of_pos_left hM_lt h_wt_div_pos
      exact OrderedField.lt_trans h_step1 h_step2
    | inr hM_eq =>
      rw [← hM_eq]
      exact h_step1
  refine ⟨h_gamma_lt, ?_⟩
  unfold m109_dielectricRelaxationLifetime
  have h_gf_pos : (0 : F) < m109_dielectricRelaxationRate Q_cap omega_flux M_flux_sq :=
    OrderedField.mul_pos (div_pos (sq_pos_of_ne_zero (ne_of_gt hw_flux)) hQ) hM_pos
  exact m109_div_lt_div_of_pos_left OrderedField.zero_lt_one h_gf_pos h_gamma_lt

/-- Relative anharmonicity `α_rel = (ω_12 - 2 * ω_01) / ω_01` of a three-level qubit spectrum. -/
def m109_relativeAnharmonicity (omega_01 omega_12 : F) : F :=
  (omega_12 - 2 * omega_01) / omega_01

/-- **Theorem 109.9 (`invented_m109_giant_relative_anharmonicity_breaks_transmon_weak_anharmonicity_ceiling`)**:
    In contrast to a weakly anharmonic transmon (`0 < E_C < ω_01_trans`, where relative
    anharmonicity magnitude satisfies `E_C / ω_01_trans < 1`), any fluxonium spectrum satisfying
    `0 < ω_01 < ω_12 - ω_01` achieves strictly positive relative anharmonicity
    `(ω_12 - 2 * ω_01) / ω_01 > 0`, and whenever `3 * ω_01 < ω_12`, relative anharmonicity strictly
    exceeds unity (`1 < (ω_12 - 2 * ω_01) / ω_01`), breaking the transmon weak-anharmonicity ceiling. -/
theorem invented_m109_giant_relative_anharmonicity_breaks_transmon_weak_anharmonicity_ceiling
    {omega_01 omega_12 E_C omega_01_trans : F}
    (hw01 : (0 : F) < omega_01)
    (h_anh : omega_01 < omega_12 - omega_01)
    (hEC : (0 : F) < E_C)
    (h_trans : E_C < omega_01_trans) :
    (0 : F) < m109_relativeAnharmonicity omega_01 omega_12 ∧
    E_C / omega_01_trans < 1 ∧
    (3 * omega_01 < omega_12 →
      (1 : F) < m109_relativeAnharmonicity omega_01 omega_12 ∧
      E_C / omega_01_trans < m109_relativeAnharmonicity omega_01 omega_12) := by
  unfold m109_relativeAnharmonicity
  have h_2w : 2 * omega_01 = omega_01 + omega_01 := by
    show (1 + 1) * omega_01 = omega_01 + omega_01
    rw [add_mul, one_mul]
  have h_num_pos : (0 : F) < omega_12 - 2 * omega_01 := by
    have hp : (0 : F) < (omega_12 - omega_01) - omega_01 := sub_pos_of_lt h_anh
    have hid : (omega_12 - omega_01) - omega_01 = omega_12 - 2 * omega_01 := by
      rw [h_2w, sub_eq_add_neg omega_12 (omega_01 + omega_01), neg_add, ← add_assoc,
          ← sub_eq_add_neg, ← sub_eq_add_neg]
    rw [← hid]
    exact hp
  have h_trans_pos : (0 : F) < omega_01_trans := OrderedField.lt_trans hEC h_trans
  have h_trans_lt1 : E_C / omega_01_trans < 1 := by
    have hm := mul_lt_mul_of_pos_right h_trans (inv_pos h_trans_pos)
    rw [mul_inv_cancel (ne_of_gt h_trans_pos), ← div_eq_mul_inv] at hm
    exact hm
  refine ⟨div_pos h_num_pos hw01, h_trans_lt1, ?_⟩
  intro h3
  have h_3w : 3 * omega_01 = omega_01 + 2 * omega_01 := by
    show ((1 + 1) + 1) * omega_01 = omega_01 + (1 + 1) * omega_01
    rw [add_mul (1 + 1) 1 omega_01, one_mul, add_comm]
  have h_gt_w01 : omega_01 < omega_12 - 2 * omega_01 := by
    rw [h_3w] at h3
    have hp : (0 : F) < omega_12 - (omega_01 + 2 * omega_01) := sub_pos_of_lt h3
    have hid : omega_12 - (omega_01 + 2 * omega_01) = (omega_12 - 2 * omega_01) - omega_01 := by
      rw [add_comm omega_01 (2 * omega_01), sub_eq_add_neg, neg_add, ← add_assoc,
          ← sub_eq_add_neg, ← sub_eq_add_neg]
    rw [hid] at hp
    exact lt_of_sub_pos hp
  have h_gt1 : (1 : F) < (omega_12 - 2 * omega_01) / omega_01 := by
    have hm := mul_lt_mul_of_pos_right h_gt_w01 (inv_pos hw01)
    rw [mul_inv_cancel (ne_of_gt hw01), ← div_eq_mul_inv] at hm
    exact hm
  exact ⟨h_gt1, OrderedField.lt_trans h_trans_lt1 h_gt1⟩

/-- Quasiparticle-induced dissipative relaxation rate `Γ_{1,qp} = g_qp * |M_qp|^2`. -/
def m109_quasiparticleRelaxationRate (g_qp M_qp : F) : F :=
  g_qp * sq M_qp

/-- **Theorem 109.10 (`invented_m109_quasiparticle_sin_half_phi_dissipative_suppression_at_half_flux`)**:
    At the half-flux sweet spot (`phi_ext = π`), the shifted half-phase quasiparticle tunneling
    operator `S_half(phi) = sin((phi - π)/2) = -cos(phi/2)` is even (`S_half(-x) = S_half(x)`), so
    its transition amplitude between an even ground state `psi_0(-x) = psi_0(x)` and an odd first
    excited state `psi_1(-x) = -psi_1(x)` interferes destructively (`A_qp + (-A_qp) = 0`) on every
    symmetric pair `(x_k, -x_k)`, forcing both `<0|S_half|1> = 0` and `Γ_{1,qp} = 0` identically. -/
theorem invented_m109_quasiparticle_sin_half_phi_dissipative_suppression_at_half_flux
    (M : Nat) (x : Fin M → F) (g_qp : F) (psi_0 S_half psi_1 : F → F)
    (h_even0 : ∀ u : F, psi_0 (-u) = psi_0 u)
    (h_even_qp : ∀ u : F, S_half (-u) = S_half u)
    (h_odd1 : ∀ u : F, psi_1 (-u) = -(psi_1 u)) :
    (∀ A_qp : F, A_qp + (-A_qp) = 0) ∧
    (∀ u : F,
      psi_0 u * S_half u * psi_1 u + psi_0 (-u) * S_half (-u) * psi_1 (-u) = 0) ∧
    m109_pairedGridTransitionMatrixElement M x psi_0 S_half psi_1 = 0 ∧
    m109_quasiparticleRelaxationRate g_qp
      (m109_pairedGridTransitionMatrixElement M x psi_0 S_half psi_1) = 0 := by
  have h_pair_zero :
      ∀ u : F,
        psi_0 u * S_half u * psi_1 u + psi_0 (-u) * S_half (-u) * psi_1 (-u) = 0 := by
    intro u
    rw [h_even0 u, h_even_qp u, h_odd1 u, mul_neg (psi_0 u * S_half u) (psi_1 u),
        add_neg_cancel]
  have h_mat_zero :
      m109_pairedGridTransitionMatrixElement M x psi_0 S_half psi_1 = 0 := by
    unfold m109_pairedGridTransitionMatrixElement
    calc finSum M (fun k =>
            psi_0 (x k) * S_half (x k) * psi_1 (x k) +
            psi_0 (-(x k)) * S_half (-(x k)) * psi_1 (-(x k)))
      _ = finSum M (fun _ => (0 : F)) := finSum_congr (fun k => h_pair_zero (x k))
      _ = 0 := finSum_zero M
  refine ⟨add_neg_cancel, h_pair_zero, h_mat_zero, ?_⟩
  unfold m109_quasiparticleRelaxationRate sq
  rw [h_mat_zero, mul_zero, mul_zero]

/-- Mode-`1` effective array capacitance `C_J + alpha_N * C_g` combining junction self-capacitance
    `C_J` with parasitic ground capacitance `C_g`. -/
def m109_arrayModeEffectiveCapacitance (C_J alpha_N C_g : F) : F :=
  C_J + alpha_N * C_g

/-- Collective array internal self-resonance frequency squared
    `ω_array^2 = 1 / (L_J0 * (C_J + alpha_N * C_g))`. -/
def m109_arraySelfResonanceSq (L_J0 C_J alpha_N C_g : F) : F :=
  1 / (L_J0 * m109_arrayModeEffectiveCapacitance C_J alpha_N C_g)

/-- Bare single-junction Josephson plasma frequency squared `ω_p0^2 = 1 / (L_J0 * C_J)`. -/
def m109_barePlasmaFreqSq (L_J0 C_J : F) : F :=
  1 / (L_J0 * C_J)

/-- Maximum superinductor array-length bound `sq N_F < ((1 / (L_J0 * ω_min^2)) - C_J) / (kappa * C_g)`
    required to keep the lowest collective array mode strictly above `ω_min^2`. -/
theorem m109_array_max_length_sq_bound
    {L_J0 C_J kappa C_g N_F omega_min_sq : F}
    (hLJ : (0 : F) < L_J0)
    (hCJ : (0 : F) < C_J)
    (hkappa : (0 : F) < kappa)
    (hCg : (0 : F) < C_g)
    (hw_min : (0 : F) < omega_min_sq)
    (h_above_floor : omega_min_sq < m109_arraySelfResonanceSq L_J0 C_J (kappa * sq N_F) C_g) :
    sq N_F < ((1 / (L_J0 * omega_min_sq)) - C_J) / (kappa * C_g) := by
  unfold m109_arraySelfResonanceSq m109_arrayModeEffectiveCapacitance at h_above_floor
  have h_ceff_pos : (0 : F) < C_J + (kappa * sq N_F) * C_g :=
    add_pos_of_pos_of_nonneg hCJ
      (mul_nonneg (mul_nonneg (le_of_lt hkappa) (sq_nonneg N_F)) (le_of_lt hCg))
  have h_den_pos : (0 : F) < L_J0 * (C_J + (kappa * sq N_F) * C_g) :=
    OrderedField.mul_pos hLJ h_ceff_pos
  have hm1 := mul_lt_mul_of_pos_right h_above_floor h_den_pos
  rw [div_mul_cancel 1 (ne_of_gt h_den_pos)] at hm1
  have h_lw_pos : (0 : F) < L_J0 * omega_min_sq := OrderedField.mul_pos hLJ hw_min
  have hm2 := mul_lt_mul_of_pos_right hm1 (inv_pos h_lw_pos)
  have hlhs :
      (omega_min_sq * (L_J0 * (C_J + (kappa * sq N_F) * C_g))) * inv (L_J0 * omega_min_sq) =
        C_J + (kappa * C_g) * sq N_F := by
    have h_re :
        omega_min_sq * (L_J0 * (C_J + (kappa * sq N_F) * C_g)) =
          (C_J + (kappa * sq N_F) * C_g) * (L_J0 * omega_min_sq) := by
      rw [← mul_assoc omega_min_sq L_J0 _, mul_comm omega_min_sq L_J0, mul_comm (L_J0 * omega_min_sq) _]
    rw [h_re, mul_assoc _ (L_J0 * omega_min_sq) _, mul_inv_cancel (ne_of_gt h_lw_pos), mul_one,
        mul_assoc kappa (sq N_F) C_g, mul_comm (sq N_F) C_g, ← mul_assoc kappa C_g (sq N_F)]
  rw [hlhs, ← div_eq_mul_inv 1 (L_J0 * omega_min_sq)] at hm2
  have h_sub : (kappa * C_g) * sq N_F < (1 / (L_J0 * omega_min_sq)) - C_J := by
    have hp := OrderedField.add_lt_add_left hm2 (-C_J)
    rw [← add_assoc (-C_J) C_J _, neg_add_cancel, zero_add,
        add_comm (-C_J) _, ← sub_eq_add_neg] at hp
    exact hp
  have h_kCg_pos : (0 : F) < kappa * C_g := OrderedField.mul_pos hkappa hCg
  have hm3 := mul_lt_mul_of_pos_right h_sub (inv_pos h_kCg_pos)
  have hl3 : ((kappa * C_g) * sq N_F) * inv (kappa * C_g) = sq N_F := by
    rw [mul_comm (kappa * C_g) (sq N_F), mul_assoc, mul_inv_cancel (ne_of_gt h_kCg_pos), mul_one]
  rw [hl3, ← div_eq_mul_inv] at hm3
  exact hm3

/-- **Theorem 109.11 (`invented_m109_array_parasitic_ground_capacitance_plasma_cutoff_bound`)**:
    For an `N`-junction superinductor with junction inductance `L_J0 > 0`, junction capacitance
    `C_J > 0`, and parasitic ground capacitance `C_g > 0` (`alpha_N > 0`), the mode-`1` effective
    capacitance strictly exceeds `C_J` (`C_J < C_J + alpha_N * C_g`), strictly lowering the array
    self-resonance cutoff below the bare plasma frequency
    (`1 / (L_J0 * (C_J + alpha_N * C_g)) < 1 / (L_J0 * C_J)`) and bounding maximum array length. -/
theorem invented_m109_array_parasitic_ground_capacitance_plasma_cutoff_bound
    {L_J0 C_J alpha_N C_g : F}
    (hLJ : (0 : F) < L_J0)
    (hCJ : (0 : F) < C_J)
    (halpha : (0 : F) < alpha_N)
    (hCg : (0 : F) < C_g) :
    C_J < m109_arrayModeEffectiveCapacitance C_J alpha_N C_g ∧
    m109_arraySelfResonanceSq L_J0 C_J alpha_N C_g < m109_barePlasmaFreqSq L_J0 C_J ∧
    (∀ kappa N_F omega_min_sq : F,
      (0 : F) < kappa → (0 : F) < omega_min_sq →
      omega_min_sq < m109_arraySelfResonanceSq L_J0 C_J (kappa * sq N_F) C_g →
      sq N_F < ((1 / (L_J0 * omega_min_sq)) - C_J) / (kappa * C_g)) := by
  have h_prod_pos : (0 : F) < alpha_N * C_g := OrderedField.mul_pos halpha hCg
  have h_cap_lt : C_J < m109_arrayModeEffectiveCapacitance C_J alpha_N C_g := by
    unfold m109_arrayModeEffectiveCapacitance
    have hp : C_J + (0 : F) < C_J + alpha_N * C_g :=
      OrderedField.add_lt_add_left h_prod_pos C_J
    rw [add_zero] at hp
    exact hp
  have h_lc_lt :
      L_J0 * C_J < L_J0 * m109_arrayModeEffectiveCapacitance C_J alpha_N C_g :=
    mul_lt_mul_of_pos_left h_cap_lt hLJ
  have h_freq_lt :
      m109_arraySelfResonanceSq L_J0 C_J alpha_N C_g < m109_barePlasmaFreqSq L_J0 C_J :=
    m109_div_lt_div_of_pos_left OrderedField.zero_lt_one (OrderedField.mul_pos hLJ hCJ) h_lc_lt
  exact ⟨h_cap_lt, h_freq_lt,
    fun _ _ _ hkappa hw_min h_floor =>
      m109_array_max_length_sq_bound hLJ hCJ hkappa hCg hw_min h_floor⟩


/-! ### Section 109.7: Constructive Rational Fluxonium Array & Sweet-Spot Witness over Any `OrderedField F` -/

/-- Explicit 4-step closed phase trajectory `0 → 1 → 2 → 1 → 0` (`phi 4 = phi 0 = 0`)
    for witnessing discrete offset-charge gauge action cancellation. -/
def m109_closedPhaseLoop : Nat → F
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | _ + 4 => 0

/-- **Theorem 109.12 (`invented_m109_concrete_fluxonium_array_and_sweet_spot_rational_witness`)**:
    Constructive rational witness valid over ANY `OrderedField F` certifying simultaneously:
    1. **`N = 10` (`1 / 100` Kerr Dilution)**: A `10`-junction array (`n = 9`, `N_F = m109_natToF 10`)
       with `E_Ja = m109_natToF 10` (`E_L = 1`) and `phi = 2` satisfies `sq N_F = m109_natToF 100`,
       diluting quartic Kerr energy by an exact factor of `1 / 100` strictly below the equal-inductance
       single-junction Kerr energy;
    2. **Closed-Loop Offset-Charge Gauge Elimination**: Along `m109_closedPhaseLoop` (`K = 4`),
       the discrete offset-charge gauge variation action vanishes identically for every `delta_q : F`;
    3. **Half-Flux Twin-Well Barrier (`E_L = 1, E_J = 3`)**: Twin fluxon minima at `phi_min = ±2`
       satisfy `U_q(-2) = U_q(2) < U_q(0)` and `∀ phi, U_q(2) ≤ U_q(phi)`; and
    4. **Dielectric `T_1` Enhancement**: Lowering transition frequency from `ω_trans = 4` to
       `ω_flux = 1 / 2` strictly suppresses dielectric relaxation rate and enhances `T_1`. -/
theorem invented_m109_concrete_fluxonium_array_and_sweet_spot_rational_witness
    (delta_q : F) :
    sq (m109_natToF 10 : F) = m109_natToF 100 ∧
    m109_arrayQuarticKerrEnergy 9 (m109_natToF 10 : F) (2 : F) =
      ((1 : F) / m109_natToF 100) *
        m109_singleJunctionEqualInductanceKerrEnergy (1 : F) (2 : F) ∧
    m109_arrayQuarticKerrEnergy 9 (m109_natToF 10 : F) (2 : F) <
      m109_singleJunctionEqualInductanceKerrEnergy (1 : F) (2 : F) ∧
    finSum 4 (fun k =>
      - delta_q * (m109_closedPhaseLoop (k.val + 1) - m109_closedPhaseLoop k.val)) = 0 ∧
    (m109_quarticHalfFluxPotential (1 : F) (3 : F) (-(2 : F)) =
       m109_quarticHalfFluxPotential (1 : F) (3 : F) (2 : F) ∧
     m109_quarticHalfFluxPotential (1 : F) (3 : F) (2 : F) <
       m109_quarticHalfFluxPotential (1 : F) (3 : F) (0 : F) ∧
     (∀ phi : F,
       m109_quarticHalfFluxPotential (1 : F) (3 : F) (2 : F) ≤
         m109_quarticHalfFluxPotential (1 : F) (3 : F) phi)) ∧
    (m109_dielectricRelaxationRate (m109_natToF 100 : F) ((1 : F) / 2) (1 : F) <
       m109_dielectricRelaxationRate (m109_natToF 100 : F) (4 : F) (1 : F) ∧
     m109_dielectricRelaxationLifetime (m109_natToF 100 : F) (4 : F) (1 : F) <
       m109_dielectricRelaxationLifetime (m109_natToF 100 : F) ((1 : F) / 2) (1 : F)) := by
  have h01 : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have h_sq10 : sq (m109_natToF 10 : F) = m109_natToF 100 :=
    (m109_natToF_mul (F := F) 10 10).symm
  have h10_pos : (0 : F) < m109_natToF 10 := m109_natToF_pos_succ 9
  have h10_ne : (m109_natToF 10 : F) ≠ 0 := ne_of_gt h10_pos
  have h100_ne : (m109_natToF 100 : F) ≠ 0 := m109_natToF_ne_zero_succ 99
  have h24_ne : (m109_natToF 24 : F) ≠ 0 := m109_natToF_ne_zero_succ 23
  have h_el1 : (m109_natToF 10 : F) / m109_natToF 10 = 1 := by
    rw [div_eq_mul_inv, mul_inv_cancel h10_ne]
  have h_arr :=
    invented_m109_n_junction_superinductor_array_linear_inductance_and_inverse_square_kerr_dilution
      9 (m109_natToF 10 : F) (2 : F)
  have h_kerr_100 :
      m109_arrayQuarticKerrEnergy 9 (m109_natToF 10 : F) (2 : F) =
        ((1 : F) / m109_natToF 100) *
          m109_singleJunctionEqualInductanceKerrEnergy (1 : F) (2 : F) := by
    have hk :
        m109_arrayQuarticKerrEnergy 9 (m109_natToF 10 : F) (2 : F) =
          (((m109_natToF 10 : F) / m109_natToF 10) /
            ((m109_natToF 24 : F) * sq (m109_natToF 10 : F))) * sq (sq (2 : F)) :=
      h_arr.2.1
    rw [h_el1, h_sq10] at hk
    rw [hk]
    unfold m109_singleJunctionEqualInductanceKerrEnergy
    rw [← mul_assoc ((1 : F) / m109_natToF 100) ((1 : F) / m109_natToF 24) _,
        m109_div_mul_div (1 : F) (1 : F) h100_ne h24_ne, mul_one,
        mul_comm (m109_natToF 100 : F) (m109_natToF 24 : F)]
  have h_kerr_lt :
      m109_arrayQuarticKerrEnergy 9 (m109_natToF 10 : F) (2 : F) <
        m109_singleJunctionEqualInductanceKerrEnergy (1 : F) (2 : F) := by
    have hlt :
        m109_arrayQuarticKerrEnergy 9 (m109_natToF 10 : F) (2 : F) <
          m109_singleJunctionEqualInductanceKerrEnergy
            ((m109_natToF 10 : F) / m109_natToF 10) (2 : F) :=
      h_arr.2.2 8 rfl h10_pos two_ne_zero
    rw [h_el1] at hlt
    exact hlt
  have h_gauge :
      finSum 4 (fun k =>
        - delta_q * (m109_closedPhaseLoop (k.val + 1) - m109_closedPhaseLoop k.val)) = 0 := by
    have hg :=
      (invented_m109_inductive_shunt_offset_charge_lagrangian_total_derivative_gauge_elimination
        (E_L := (1 : F)) (1 : F) (0 : F) delta_q (fun _ => 0) h01).2.2
    exact hg 4 m109_closedPhaseLoop rfl
  have h_1_lt_3 : (1 : F) < 3 := by
    have h : (1 : F) + 0 < (1 : F) + 2 := OrderedField.add_lt_add_left two_pos (1 : F)
    rw [add_zero, add_comm (1 : F) (2 : F)] at h
    exact h
  have h_dw_all :=
    (invented_m109_half_flux_quantum_frustrated_double_well_inversion_symmetry
      (E_L := (1 : F)) (E_J := (3 : F)) m109_quarticCos
      (fun phi => by unfold m109_quarticCos; rw [m109_sq_neg])
      three_pos h_1_lt_3).2.2 (2 : F)
  have h_min_2 : sq (2 : F) = ((m109_natToF 6 : F) * ((3 : F) - 1)) / (3 : F) := by
    have h_3_sub_1 : (3 : F) - 1 = 2 := by
      show ((1 + 1) + 1) - 1 = 1 + 1
      rw [add_sub_cancel]
    have h_n2 : (m109_natToF 2 : F) = 2 := by
      show ((0 : F) + 1) + 1 = 1 + 1
      rw [zero_add]
    have h_n3 : (m109_natToF 3 : F) = 3 := by
      show (((0 : F) + 1) + 1) + 1 = (1 + 1) + 1
      rw [zero_add]
    have h_n4 : (m109_natToF 4 : F) = sq (2 : F) := by
      have hm := m109_natToF_mul (F := F) 2 2
      rw [h_n2] at hm
      exact hm
    have h_6_2 : (m109_natToF 6 : F) * 2 = (3 : F) * sq (2 : F) := by
      calc (m109_natToF 6 : F) * 2
        _ = (m109_natToF 6 : F) * m109_natToF 2 := by rw [h_n2]
        _ = m109_natToF 12 := (m109_natToF_mul (F := F) 6 2).symm
        _ = m109_natToF (3 * 4) := rfl
        _ = (m109_natToF 3 : F) * m109_natToF 4 := m109_natToF_mul 3 4
        _ = (3 : F) * sq (2 : F) := by rw [h_n3, h_n4]
    rw [h_3_sub_1, h_6_2, mul_comm (3 : F) (sq (2 : F)),
        mul_div_cancel_right (sq (2 : F)) (ne_of_gt three_pos)]
  have h_half_lt_4 : (1 : F) / 2 < 4 := by
    have h_half_lt_1 : (1 : F) / 2 < 1 := by
      have h12 : (1 : F) < 2 := by
        have h : (1 : F) + 0 < (1 : F) + 1 := OrderedField.add_lt_add_left h01 (1 : F)
        rw [add_zero] at h
        exact h
      have hm := mul_lt_mul_of_pos_right h12 (inv_pos two_pos)
      rw [mul_inv_cancel two_ne_zero, ← div_eq_mul_inv] at hm
      exact hm
    have h14 : (1 : F) < 4 := by
      have h13_add : (1 : F) + 0 < (1 : F) + 3 :=
        OrderedField.add_lt_add_left three_pos (1 : F)
      rw [add_zero] at h13_add
      have h13_eq4 : (1 : F) + 3 = 4 := by
        show (1 : F) + ((1 + 1) + 1) = (1 + 1) + (1 + 1)
        rw [add_comm (1 : F) ((1 + 1) + 1), add_assoc (1 + 1) 1 1]
      rw [h13_eq4] at h13_add
      exact h13_add
    exact OrderedField.lt_trans h_half_lt_1 h14
  have h_t1 :=
    invented_m109_dielectric_loss_fermi_golden_rule_low_frequency_t1_enhancement
      (m109_natToF_pos_succ (F := F) 99)
      (div_pos h01 two_pos)
      h_half_lt_4
      h01
      (le_refl (1 : F))
  exact ⟨h_sq10, h_kerr_100, h_kerr_lt, h_gauge, h_dw_all h_min_2, h_t1⟩

end FluxoniumSuperinductanceArrayAndHalfFluxParityTopologyModule
