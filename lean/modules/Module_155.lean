/-!
================================================================================
MODULE M155: BREAKING DISCRETE NOETHER ENERGY CONSERVATION IN TIME-MODULATED
`C(t), L(t)` REACTANCES & BREAKING MANLEY-ROWE PHOTON-NUMBER CONSERVATION IN
NON-HERMITIAN PARAMETRIC MIXERS
================================================================================
Constructed strictly bottom-up from raw constitutive branch laws (`q = C_n * v`,
`ψ = L_n * i`), discrete node-charge / loop-flux continuity, and raw 2-port
signal-idler coupled-mode equations over an arbitrary `OrderedField F`
(`Init`-only, zero external dependencies, 100% constructive `rw`/`calc`/`exact`
kernel proofs, zero unproved assumptions, and zero postulated energy or
photon-number conservation decrees).
================================================================================
-/

section M155ParametricNoetherAndManleyRoweBreakingModule

-- ============================================================================
-- CORE DEFINITIONS: NATURAL SCALARS, POWERS, CONSTITUTIVE ENERGIES & MIXERS
-- ============================================================================

def m155_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m155_natF k + 1

def m155_powF {F : Type u} [OrderedField F] (x : F) : Nat → F
  | 0 => 1
  | Nat.succ n => x * m155_powF x n

/-- Electrostatic energy of a linear capacitor expressed in state variable charge `q`:
    `E_cap(q, C) = q² / (2 C)`. -/
def m155_capEnergyFromCharge {F : Type u} [OrderedField F] (q C : F) : F :=
  sq q / (2 * C)

/-- Electrostatic energy of a linear capacitor expressed in branch voltage `v`:
    `E_cap_v(C, v) = (C v²) / 2`. -/
def m155_capEnergyFromVoltage {F : Type u} [OrderedField F] (C v : F) : F :=
  (C * sq v) / 2

/-- Magnetic energy of a linear inductor expressed in state variable flux linkage `ψ`:
    `E_ind(ψ, L) = ψ² / (2 L)`. -/
def m155_indEnergyFromFlux {F : Type u} [OrderedField F] (psi L : F) : F :=
  sq psi / (2 * L)

/-- Magnetic energy of a linear inductor expressed in branch current `i`:
    `E_ind_i(L, i) = (L i²) / 2`. -/
def m155_indEnergyFromCurrent {F : Type u} [OrderedField F] (L i : F) : F :=
  (L * sq i) / 2

/-- Total stored electromagnetic energy of a lumped `(q, ψ)` LC resonator:
    `E_LC(q, C, ψ, L) = q² / (2 C) + ψ² / (2 L)`. -/
def m155_lcTotalEnergy {F : Type u} [OrderedField F] (q C psi L : F) : F :=
  m155_capEnergyFromCharge q C + m155_indEnergyFromFlux psi L

/-- Per-half-cycle elastance amplification ratio `ρ = C_high / C_low` of a 4-stroke
    parametric LC varactor resonator. -/
def m155_elastancePumpRatio {F : Type u} [OrderedField F] (C_high C_low : F) : F :=
  C_high / C_low

/-- Closed-form resonator energy after `K` 4-stroke lossless parametric pump cycles:
    `E_K = (C_high / C_low)^K * E_0`. -/
def m155_pumpCycleEnergy {F : Type u} [OrderedField F] (C_high C_low E0 : F) (K : Nat) : F :=
  m155_powF (m155_elastancePumpRatio C_high C_low) K * E0

/-- Raw 2-port signal-idler coupled-mode parametric mixer with angular frequencies
    `(w1, w2)`, port damping conductances `(G1, G2)`, and general (not assumed Hermitian!)
    forward/reverse action-coupling coefficients `(kappa12, kappa21)`. -/
structure m155_ParametricMixer2Port (F : Type u) where
  w1      : F
  w2      : F
  G1      : F
  G2      : F
  kappa12 : F
  kappa21 : F

/-- External RF power entering signal port 1 (`w1`) at steady-state mode amplitudes `(a1, a2)`:
    `P_1 = w1 * (G1 * a1² + κ_12 * (a1 * a2))`. -/
def m155_mixerPortPower1 {F : Type u} [OrderedField F]
    (M : m155_ParametricMixer2Port F) (a1 a2 : F) : F :=
  M.w1 * (M.G1 * sq a1 + M.kappa12 * (a1 * a2))

/-- External RF power entering upconverted idler port 2 (`w2`) at mode amplitudes `(a1, a2)`:
    `P_2 = w2 * (G2 * a2² - κ_21 * (a1 * a2))`. -/
def m155_mixerPortPower2 {F : Type u} [OrderedField F]
    (M : m155_ParametricMixer2Port F) (a1 a2 : F) : F :=
  M.w2 * (M.G2 * sq a2 - M.kappa21 * (a1 * a2))

/-- External RF power entering phase-conjugating / difference-frequency idler port 2 (`w2`)
    in a parametric downconverter / JPA (`ω_p = ω_1 + ω_2`):
    `P_2_jpa = w2 * (G2 * a2² + κ_21 * (a1 * a2))`. -/
def m155_jpaIdlerPortPower2 {F : Type u} [OrderedField F]
    (M : m155_ParametricMixer2Port F) (a1 a2 : F) : F :=
  M.w2 * (M.G2 * sq a2 + M.kappa21 * (a1 * a2))

/-- Net 2-port Manley-Rowe photon-number (wave-action) creation/annihilation flux sum:
    `N_dot_sum = P_1 / w1 + P_2 / w2`. -/
def m155_manleyRoweFluxSum {F : Type u} [OrderedField F]
    (M : m155_ParametricMixer2Port F) (a1 a2 : F) : F :=
  m155_mixerPortPower1 M a1 a2 / M.w1 + m155_mixerPortPower2 M a1 a2 / M.w2

/-- Microscopic COTS combined varactor + modulated-conductance 2-port mixer:
    reactive capacitance modulation `kappa_react` contributes symmetrically (`+κ_react, +κ_react`),
    while quadrature resistive conductance modulation `gamma_diss` breaks Hermitian reciprocity
    (`κ_12 = κ_react + γ_diss`, `κ_21 = κ_react - γ_diss`). -/
def m155_varactorConductanceMixer {F : Type u} [OrderedField F]
    (w1 w2 G1 G2 kappa_react gamma_diss : F) : m155_ParametricMixer2Port F :=
  { w1 := w1
    w2 := w2
    G1 := G1
    G2 := G2
    kappa12 := kappa_react + gamma_diss
    kappa21 := kappa_react - gamma_diss }

/-- General 2D quadrature `(X, Y)` signal-port power for complex phasors `(a1X, a1Y)`, `(a2X, a2Y)`
    and complex coupling `k12 = (k12X, k12Y)`:
    `P1_2d = w1 * (G1 * (a1X² + a1Y²) + (k12X * (a1X a2X + a1Y a2Y) - k12Y * (a1X a2Y - a1Y a2X)))`. -/
def m155_quadMixerPower1 {F : Type u} [OrderedField F]
    (w1 G1 k12X k12Y a1X a1Y a2X a2Y : F) : F :=
  w1 * (G1 * (sq a1X + sq a1Y) +
    (k12X * (a1X * a2X + a1Y * a2Y) - k12Y * (a1X * a2Y - a1Y * a2X)))

/-- General 2D quadrature `(X, Y)` idler-port power for complex phasors `(a1X, a1Y)`, `(a2X, a2Y)`
    and complex reverse coupling `k21 = (k21X, k21Y)`:
    `P2_2d = w2 * (G2 * (a2X² + a2Y²) - (k21X * (a1X a2X + a1Y a2Y) + k21Y * (a1X a2Y - a1Y a2X)))`. -/
def m155_quadMixerPower2 {F : Type u} [OrderedField F]
    (w2 G2 k21X k21Y a1X a1Y a2X a2Y : F) : F :=
  w2 * (G2 * (sq a2X + sq a2Y) -
    (k21X * (a1X * a2X + a1Y * a2Y) + k21Y * (a1X * a2Y - a1Y * a2X)))

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC & ORDER HELPERS (100% ZERO-AXIOM)
-- ============================================================================

private theorem m155_zero_lt_one {F : Type u} [OrderedField F] : (0 : F) < (1 : F) :=
  OrderedField.zero_lt_one

private theorem m155_eq_zero_of_mul_right {F : Type u} [OrderedField F]
    {a k : F} (hk : k ≠ 0) (h : a * k = 0) : a = 0 :=
  eq_of_mul_right_cancel hk (h.trans (zero_mul k).symm)

private theorem m155_eq_zero_of_mul_left {F : Type u} [OrderedField F]
    {k a : F} (hk : k ≠ 0) (h : k * a = 0) : a = 0 := by
  apply m155_eq_zero_of_mul_right hk
  rw [mul_comm a k]
  exact h

private theorem m155_div_self {F : Type u} [OrderedField F]
    {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m155_zero_div {F : Type u} [OrderedField F] (b : F) :
    (0 : F) / b = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m155_sub_div {F : Type u} [OrderedField F] (a b c : F) :
    (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem m155_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    (a * b) / c = a * (b / c) := by
  rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]

private theorem m155_div_mul_eq_mul_div {F : Type u} [OrderedField F] (a b c : F) :
    (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_inv, mul_assoc, mul_comm (inv b) c, ← mul_assoc, ← div_eq_mul_inv]

private theorem m155_cancel_left_mul_div {F : Type u} [OrderedField F]
    (a : F) {b : F} (hb : b ≠ 0) : (b * a) / b = a := by
  rw [mul_comm b a, mul_div_cancel_right a hb]

private theorem m155_div_ne_zero {F : Type u} [OrderedField F]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  intro h0
  apply ha
  calc a
    _ = (a / b) * b := (div_mul_cancel a hb).symm
    _ = 0 := by rw [h0, zero_mul]

private theorem m155_div_eq_zero_iff {F : Type u} [OrderedField F]
    {a b : F} (hb : b ≠ 0) : a / b = 0 ↔ a = 0 := by
  constructor
  · intro h0
    calc a
      _ = (a / b) * b := (div_mul_cancel a hb).symm
      _ = 0 := by rw [h0, zero_mul]
  · intro ha0
    rw [ha0, m155_zero_div]

private theorem m155_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc (b * d) * ((a / b) * (c / d))
    _ = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m155_div_eq_div_iff {F : Type u} [OrderedField F]
    {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  have hL : (a / b) * (b * d) = a * d := by
    calc (a / b) * (b * d)
      _ = ((a / b) * b) * d := (mul_assoc (a / b) b d).symm
      _ = a * d := by rw [div_mul_cancel a hb]
  have hR : (c / d) * (b * d) = c * b := by
    calc (c / d) * (b * d)
      _ = (c / d) * (d * b) := by rw [mul_comm b d]
      _ = ((c / d) * d) * b := (mul_assoc (c / d) d b).symm
      _ = c * b := by rw [div_mul_cancel c hd]
  constructor
  · intro h
    rw [← hL, ← hR, h]
  · intro h
    apply eq_of_mul_right_cancel (mul_ne_zero hb hd)
    rw [hL, hR]
    exact h

private theorem m155_div_div_eq_div_mul {F : Type u} [OrderedField F]
    {b c : F} (a : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hc)).mpr
  calc (b * c) * ((a / b) / c)
    _ = b * (c * ((a / b) / c)) := mul_assoc b c ((a / b) / c)
    _ = b * (a / b) := by rw [mul_div_cancel_left (a / b) hc]
    _ = a := mul_div_cancel_left a hb

private theorem m155_div_div_eq_mul_div {F : Type u} [OrderedField F]
    {b c : F} (a : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    a / (b / c) = (a * c) / b := by
  have hbc : b / c ≠ 0 := m155_div_ne_zero hb hc
  apply Eq.symm
  apply (eq_div_iff_mul_eq hbc).mpr
  calc (b / c) * ((a * c) / b)
    _ = (b * (a * c)) / (c * b) := m155_div_mul_div b (a * c) hc hb
    _ = (a * (c * b)) / (c * b) := by
        rw [← mul_assoc b a c, mul_comm b a, mul_assoc a b c, mul_comm b c]
    _ = a := mul_div_cancel_right a (mul_ne_zero hc hb)

private theorem m155_one_lt_div_of_lt {F : Type u} [OrderedField F]
    {a b : F} (hb : (0 : F) < b) (h : b < a) :
    (1 : F) < a / b := by
  rw [← m155_div_self (ne_of_gt hb)]
  have hm := mul_lt_mul_of_pos_right h (inv_pos hb)
  rw [← div_eq_mul_inv b b, ← div_eq_mul_inv a b] at hm
  exact hm

private theorem m155_energy_step_diff {F : Type u} [OrderedField F]
    (x M0 M1 : F) (hM0 : M0 ≠ 0) (hM1 : M1 ≠ 0) :
    sq x / (2 * M1) - sq x / (2 * M0) = (sq x * (M0 - M1)) / (2 * (M0 * M1)) := by
  have h1 : sq x / (2 * M1) = (sq x * M0) / (2 * (M0 * M1)) := by
    calc sq x / (2 * M1)
      _ = (sq x / (2 * M1)) * 1 := (mul_one _).symm
      _ = (sq x / (2 * M1)) * (M0 / M0) := by rw [m155_div_self hM0]
      _ = (sq x * M0) / ((2 * M1) * M0) :=
          m155_div_mul_div (sq x) M0 (mul_ne_zero two_ne_zero hM1) hM0
      _ = (sq x * M0) / (2 * (M0 * M1)) := by rw [mul_assoc 2 M1 M0, mul_comm M1 M0]
  have h2 : sq x / (2 * M0) = (sq x * M1) / (2 * (M0 * M1)) := by
    calc sq x / (2 * M0)
      _ = (sq x / (2 * M0)) * 1 := (mul_one _).symm
      _ = (sq x / (2 * M0)) * (M1 / M1) := by rw [m155_div_self hM1]
      _ = (sq x * M1) / ((2 * M0) * M1) :=
          m155_div_mul_div (sq x) M1 (mul_ne_zero two_ne_zero hM0) hM1
      _ = (sq x * M1) / (2 * (M0 * M1)) := by rw [mul_assoc 2 M0 M1]
  rw [h1, h2, ← m155_sub_div, ← mul_sub]

private theorem m155_energy_step_ratio {F : Type u} [OrderedField F]
    {x M0 M1 : F} (hx : x ≠ 0) (hM0 : M0 ≠ 0) (hM1 : M1 ≠ 0) :
    (sq x / (2 * M1)) / (sq x / (2 * M0)) = M0 / M1 := by
  have hSq : sq x ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hx)
  have hE0 : sq x / (2 * M0) ≠ 0 := m155_div_ne_zero hSq (mul_ne_zero two_ne_zero hM0)
  apply Eq.symm
  apply (eq_div_iff_mul_eq hE0).mpr
  calc (sq x / (2 * M0)) * (M0 / M1)
    _ = (sq x * M0) / ((2 * M0) * M1) :=
        m155_div_mul_div (sq x) M0 (mul_ne_zero two_ne_zero hM0) hM1
    _ = (sq x * M0) / ((2 * M1) * M0) := by
        rw [mul_assoc 2 M0 M1, mul_comm M0 M1, ← mul_assoc 2 M1 M0]
    _ = (sq x / (2 * M1)) * (M0 / M0) :=
        (m155_div_mul_div (sq x) M0 (mul_ne_zero two_ne_zero hM1) hM0).symm
    _ = (sq x / (2 * M1)) * 1 := by rw [m155_div_self hM0]
    _ = sq x / (2 * M1) := mul_one _

private theorem m155_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m155_natF (a + b) : F) = m155_natF a + m155_natF b
  | 0 => by
      have h0 : (m155_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m155_natF (a + Nat.succ b) : F) = m155_natF (a + b) + 1 := rfl
      have hsb : (m155_natF (Nat.succ b) : F) = m155_natF b + 1 := rfl
      rw [hs, hsb, m155_natF_add a b, add_assoc]

private theorem m155_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m155_natF (a * b) : F) = m155_natF a * m155_natF b
  | 0 => by
      have h0 : (m155_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m155_natF (a * Nat.succ b) : F) = m155_natF (a * b + a) := rfl
      have hsb : (m155_natF (Nat.succ b) : F) = m155_natF b + 1 := rfl
      rw [hm, m155_natF_add (a * b) a, m155_natF_mul a b, hsb, mul_add, mul_one]

private theorem m155_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m155_natF (Nat.succ k)
  | 0 => by
      have h1 : (m155_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact m155_zero_lt_one
  | Nat.succ k =>
      add_pos (m155_natF_succ_pos k) m155_zero_lt_one

private theorem m155_powF_pos {F : Type u} [OrderedField F]
    {x : F} (hx : (0 : F) < x) : ∀ (n : Nat), (0 : F) < m155_powF x n
  | 0 => m155_zero_lt_one
  | Nat.succ n => OrderedField.mul_pos hx (m155_powF_pos hx n)

private theorem m155_powF_gt_one {F : Type u} [OrderedField F]
    {x : F} (hx : (1 : F) < x) : ∀ (k : Nat), (1 : F) < m155_powF x (Nat.succ k)
  | 0 => by
      show (1 : F) < x * 1
      rw [mul_one]
      exact hx
  | Nat.succ k => by
      show (1 : F) < x * m155_powF x (Nat.succ k)
      have hx0 : (0 : F) < x := OrderedField.lt_trans m155_zero_lt_one hx
      have hih : (1 : F) < m155_powF x (Nat.succ k) := m155_powF_gt_one hx k
      have hm : x * 1 < x * m155_powF x (Nat.succ k) := mul_lt_mul_of_pos_left hih hx0
      rw [mul_one] at hm
      exact OrderedField.lt_trans hx hm

private theorem m155_constitutive_quad_eq {F : Type u} [OrderedField F]
    {y M z : F} (hM : M ≠ 0) (h_const : y = M * z) :
    (y * z) / 2 = sq y / (2 * M) ∧ (M * sq z) / 2 = sq y / (2 * M) := by
  have h2M : 2 * M ≠ 0 := mul_ne_zero two_ne_zero hM
  have hSqEq : sq y = (M * sq z) * M := by
    apply Eq.symm
    unfold sq
    calc (M * (z * z)) * M
      _ = ((M * z) * z) * M := by rw [← mul_assoc M z z]
      _ = (M * z) * (z * M) := mul_assoc (M * z) z M
      _ = (M * z) * (M * z) := by rw [mul_comm z M]
      _ = y * y := by rw [h_const]
  have hR : sq y / (2 * M) = (M * sq z) / 2 := by
    apply (eq_div_iff_mul_eq two_ne_zero).mpr
    apply eq_of_mul_right_cancel hM
    calc (2 * (sq y / (2 * M))) * M
      _ = (2 * M) * (sq y / (2 * M)) := by
          rw [mul_comm (2 * (sq y / (2 * M))) M, ← mul_assoc M 2 _, mul_comm M 2]
      _ = sq y := mul_div_cancel_left (sq y) h2M
      _ = (M * sq z) * M := hSqEq
  have hL : (y * z) / 2 = (M * sq z) / 2 := by
    unfold sq
    rw [h_const, mul_assoc M z z]
  exact ⟨hL.trans hR.symm, hR.symm⟩

-- ============================================================================
-- PUBLIC THEOREM 1: CONSTITUTIVE ENERGY EQUIVALENCE & TIME-INVARIANT DISCRETE
-- NOETHER LC ENERGY CONSERVATION (`C_1 = C_0`, `L_1 = L_0`)
-- ============================================================================

/-- **Theorem M155.1 (`m155_constitutive_electrostatic_magnetic_energy_equivalence`)**:
    From raw constitutive laws `q = C * v` (`C > 0`) and `ψ = L * i` (`L > 0`) alone:
    1. `(q * v) / 2 = q² / (2 C)` and `(C * v²) / 2 = q² / (2 C)`,
    2. `(ψ * i) / 2 = ψ² / (2 L)` and `(L * i²) / 2 = ψ² / (2 L)`,
    3. **Time-Invariant Discrete Noether Conservation Baseline**: when `C` and `L` are
       time-invariant across a lossless midpoint LC step (`(v_1 + v_0)/2 + (ψ_1 - ψ_0)/dt = 0`,
       `(i_1 + i_0)/2 - (q_1 - q_0)/dt = 0`, `dt ≠ 0`), total electromagnetic energy is
       strictly conserved (`E_LC(q_1, C, ψ_1, L) = E_LC(q_0, C, ψ_0, L)`). -/
theorem m155_constitutive_electrostatic_magnetic_energy_equivalence {F : Type u} [OrderedField F]
    {q0 q1 v0 v1 C psi0 psi1 i0 i1 L dt : F}
    (hC : (0 : F) < C) (hL : (0 : F) < L) (hdt : dt ≠ 0)
    (hq0 : q0 = C * v0) (hq1 : q1 = C * v1)
    (hpsi0 : psi0 = L * i0) (hpsi1 : psi1 = L * i1)
    (h_kvl : (v1 + v0) / 2 + (psi1 - psi0) / dt = 0)
    (h_kcl : (i1 + i0) / 2 - (q1 - q0) / dt = 0) :
    ((q0 * v0) / 2 = m155_capEnergyFromCharge q0 C ∧
     m155_capEnergyFromVoltage C v0 = m155_capEnergyFromCharge q0 C) ∧
    ((psi0 * i0) / 2 = m155_indEnergyFromFlux psi0 L ∧
     m155_indEnergyFromCurrent L i0 = m155_indEnergyFromFlux psi0 L) ∧
    m155_lcTotalEnergy q1 C psi1 L = m155_lcTotalEnergy q0 C psi0 L := by
  have hCne : C ≠ 0 := ne_of_gt hC
  have hLne : L ≠ 0 := ne_of_gt hL
  have hc0 := m155_constitutive_quad_eq hCne hq0
  have hc1 := m155_constitutive_quad_eq hCne hq1
  have hl0 := m155_constitutive_quad_eq hLne hpsi0
  have hl1 := m155_constitutive_quad_eq hLne hpsi1
  have h_dq : q1 - q0 = dt * ((i1 + i0) / 2) := by
    have h_eq : (i1 + i0) / 2 = (q1 - q0) / dt := sub_eq_zero_iff.mp h_kcl
    exact ((eq_div_iff_mul_eq hdt).mp h_eq).symm
  have h_dpsi : psi1 - psi0 = -(dt * ((v1 + v0) / 2)) := by
    have h_eq : (psi1 - psi0) / dt = -((v1 + v0) / 2) := eq_neg_of_add_eq_zero h_kvl
    have h_mul : dt * (-((v1 + v0) / 2)) = psi1 - psi0 :=
      (eq_div_iff_mul_eq hdt).mp h_eq.symm
    rw [mul_neg] at h_mul
    exact h_mul.symm
  have h_cap_diff :
      m155_capEnergyFromCharge q1 C - m155_capEnergyFromCharge q0 C =
        (q1 - q0) * ((v1 + v0) / 2) := by
    unfold m155_capEnergyFromCharge
    rw [← hc1.2, ← hc0.2, midpoint_quadratic_diff C v1 v0, mul_sub C v1 v0, ← hq1, ← hq0]
  have h_ind_diff :
      m155_indEnergyFromFlux psi1 L - m155_indEnergyFromFlux psi0 L =
        (psi1 - psi0) * ((i1 + i0) / 2) := by
    unfold m155_indEnergyFromFlux
    rw [← hl1.2, ← hl0.2, midpoint_quadratic_diff L i1 i0, mul_sub L i1 i0, ← hpsi1, ← hpsi0]
  have h_tot_diff :
      m155_lcTotalEnergy q1 C psi1 L - m155_lcTotalEnergy q0 C psi0 L = 0 := by
    unfold m155_lcTotalEnergy
    rw [← sub_add_sub_comm, h_cap_diff, h_ind_diff, h_dq, h_dpsi,
        neg_mul, mul_assoc dt ((i1 + i0) / 2) ((v1 + v0) / 2),
        mul_assoc dt ((v1 + v0) / 2) ((i1 + i0) / 2),
        mul_comm ((i1 + i0) / 2) ((v1 + v0) / 2), add_neg_cancel]
  exact ⟨hc0, hl0, sub_eq_zero_iff.mp h_tot_diff⟩

-- ============================================================================
-- PUBLIC THEOREM 2: DISCRETE NOETHER TIME-TRANSLATION ENERGY ANOMALY (`C_0 → C_1`)
-- AT ISOLATED NODE CHARGE `q`
-- ============================================================================

/-- **Theorem M155.2 (`m155_isolated_capacitor_discrete_noether_energy_anomaly`)**:
    For an isolated lossless capacitor (`i_ext = 0` so `q_1 - q_0 = dt * 0 → q_1 = q_0 = q`)
    whose capacitance jumps `C_0 → C_1` (`C_0 > 0, C_1 > 0`), with `q = C_0 * v_0 = C_1 * v_1`:
    1. Terminal voltage scales inversely with capacitance: `v_1 = (C_0 / C_1) * v_0`,
    2. **Exact Broken Energy Conservation Identity**:
       `E(q, C_1) - E(q, C_0) = (sq q * (C_0 - C_1)) / (2 * (C_0 * C_1))`,
    3. **Discrete Noether Time-Translation Symmetry Iff**: for `q ≠ 0`,
       `E(q, C_1) - E(q, C_0) = 0 ↔ C_1 = C_0`,
    4. **Strict Parametric Energy Amplification on Plate Pull / Depletion Widening**:
       for `q ≠ 0` and `C_1 < C_0`, `0 < E(q, C_1) - E(q, C_0)`! -/
theorem m155_isolated_capacitor_discrete_noether_energy_anomaly {F : Type u} [OrderedField F]
    {q0 q1 q v0 v1 C0 C1 dt : F}
    (hC0 : (0 : F) < C0) (hC1 : (0 : F) < C1)
    (h_iso : q1 - q0 = dt * 0) (hq_def : q0 = q)
    (hv0 : q0 = C0 * v0) (hv1 : q1 = C1 * v1) :
    (q1 = q ∧ v1 = (C0 / C1) * v0) ∧
    (m155_capEnergyFromCharge q1 C1 - m155_capEnergyFromCharge q0 C0 =
      (sq q * (C0 - C1)) / (2 * (C0 * C1))) ∧
    (q ≠ 0 →
      (m155_capEnergyFromCharge q1 C1 - m155_capEnergyFromCharge q0 C0 = 0 ↔ C1 = C0)) ∧
    (q ≠ 0 → C1 < C0 →
      (0 : F) < m155_capEnergyFromCharge q1 C1 - m155_capEnergyFromCharge q0 C0) := by
  have hq1_eq_q0 : q1 = q0 := by
    rw [mul_zero] at h_iso
    exact sub_eq_zero_iff.mp h_iso
  have hq1_eq_q : q1 = q := hq1_eq_q0.trans hq_def
  have hC0ne : C0 ≠ 0 := ne_of_gt hC0
  have hC1ne : C1 ≠ 0 := ne_of_gt hC1
  have hv1_scale : v1 = (C0 / C1) * v0 := by
    have hC1v1 : C1 * v1 = C0 * v0 := hv1.symm.trans (hq1_eq_q0.trans hv0)
    have hv1_div : v1 = (C0 * v0) / C1 := (eq_div_iff_mul_eq hC1ne).mpr hC1v1
    rw [hv1_div, ← m155_div_mul_eq_mul_div]
  have h_anom :
      m155_capEnergyFromCharge q1 C1 - m155_capEnergyFromCharge q0 C0 =
        (sq q * (C0 - C1)) / (2 * (C0 * C1)) := by
    unfold m155_capEnergyFromCharge
    rw [hq1_eq_q, hq_def]
    exact m155_energy_step_diff q C0 C1 hC0ne hC1ne
  have hDenPos : (0 : F) < 2 * (C0 * C1) :=
    OrderedField.mul_pos two_pos (OrderedField.mul_pos hC0 hC1)
  have hDenNe : 2 * (C0 * C1) ≠ 0 := ne_of_gt hDenPos
  constructor
  · exact ⟨hq1_eq_q, hv1_scale⟩
  · constructor
    · exact h_anom
    · constructor
      · intro hq_ne
        have hSqNe : sq q ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hq_ne)
        rw [h_anom]
        constructor
        · intro hdiv0
          have hmul0 : sq q * (C0 - C1) = 0 := (m155_div_eq_zero_iff hDenNe).mp hdiv0
          have hsub0 : C0 - C1 = 0 := m155_eq_zero_of_mul_left hSqNe hmul0
          exact (sub_eq_zero_iff.mp hsub0).symm
        · intro hCeq
          apply (m155_div_eq_zero_iff hDenNe).mpr
          rw [hCeq, sub_self, mul_zero]
      · intro hq_ne hlt
        rw [h_anom]
        exact div_pos (OrderedField.mul_pos (sq_pos_of_ne_zero hq_ne) (sub_pos_of_lt hlt)) hDenPos

-- ============================================================================
-- PUBLIC THEOREM 3: DUAL CONSTANT-CHARGE VS. CONSTANT-VOLTAGE ASYMMETRY
-- ============================================================================

/-- **Theorem M155.3 (`m155_constant_charge_vs_constant_voltage_duality_asymmetry`)**:
    Modulating capacitance downward `C_0 → C_1` (`0 < C_1 < C_0`) from initial bias `v ≠ 0`
    (`q_0 = C_0 * v`) has opposite stored-energy signs depending on boundary topology:
    1. **Open-Circuit Isolated Node (`q` fixed)**: stored energy strictly **increases**
       (`0 < E(q_0, C_1) - E(q_0, C_0)`), with gain ratio `E(q_0, C_1) / E(q_0, C_0) = C_0 / C_1 > 1`;
    2. **Voltage-Clamped Bus (`v` fixed, `q_1 = C_1 * v`)**: stored energy strictly **decreases**:
       `E_v(C_1, v) - E_v(C_0, v) = -(((C_0 - C_1) * sq v) / 2) < 0`, while charge ejection
       into the voltage bus (`W_bus = v * (q_1 - q_0) = -((C_0 - C_1) * sq v)`) plus mechanical
       pull work `W_mech = ((C_0 - C_1) * sq v) / 2 > 0` obeys `(E_v_1 - E_v_0) = W_bus + W_mech`! -/
theorem m155_constant_charge_vs_constant_voltage_duality_asymmetry {F : Type u} [OrderedField F]
    {C0 C1 v q0 q1 : F}
    (hC1 : (0 : F) < C1) (hlt : C1 < C0) (hv : v ≠ 0)
    (hq0 : q0 = C0 * v) (hq1 : q1 = C1 * v) :
    (0 : F) < m155_capEnergyFromCharge q0 C1 - m155_capEnergyFromCharge q0 C0 ∧
    m155_capEnergyFromCharge q0 C1 / m155_capEnergyFromCharge q0 C0 = C0 / C1 ∧
    (1 : F) < m155_capEnergyFromCharge q0 C1 / m155_capEnergyFromCharge q0 C0 ∧
    m155_capEnergyFromVoltage C1 v - m155_capEnergyFromVoltage C0 v =
      -(((C0 - C1) * sq v) / 2) ∧
    m155_capEnergyFromVoltage C1 v < m155_capEnergyFromVoltage C0 v ∧
    m155_capEnergyFromVoltage C1 v - m155_capEnergyFromVoltage C0 v =
      v * (q1 - q0) + ((C0 - C1) * sq v) / 2 := by
  have hC0 : (0 : F) < C0 := OrderedField.lt_trans hC1 hlt
  have hC0ne : C0 ≠ 0 := ne_of_gt hC0
  have hC1ne : C1 ≠ 0 := ne_of_gt hC1
  have hq0ne : q0 ≠ 0 := by
    rw [hq0]
    exact mul_ne_zero hC0ne hv
  have hOpenAnom :
      m155_capEnergyFromCharge q0 C1 - m155_capEnergyFromCharge q0 C0 =
        (sq q0 * (C0 - C1)) / (2 * (C0 * C1)) :=
    m155_energy_step_diff q0 C0 C1 hC0ne hC1ne
  have hOpenPos :
      (0 : F) < m155_capEnergyFromCharge q0 C1 - m155_capEnergyFromCharge q0 C0 := by
    rw [hOpenAnom]
    exact div_pos
      (OrderedField.mul_pos (sq_pos_of_ne_zero hq0ne) (sub_pos_of_lt hlt))
      (OrderedField.mul_pos two_pos (OrderedField.mul_pos hC0 hC1))
  have hOpenRat :
      m155_capEnergyFromCharge q0 C1 / m155_capEnergyFromCharge q0 C0 = C0 / C1 :=
    m155_energy_step_ratio hq0ne hC0ne hC1ne
  have hOpenGt1 :
      (1 : F) < m155_capEnergyFromCharge q0 C1 / m155_capEnergyFromCharge q0 C0 := by
    rw [hOpenRat]
    exact m155_one_lt_div_of_lt hC1 hlt
  have hClampDiff :
      m155_capEnergyFromVoltage C1 v - m155_capEnergyFromVoltage C0 v =
        -(((C0 - C1) * sq v) / 2) := by
    unfold m155_capEnergyFromVoltage
    calc (C1 * sq v) / 2 - (C0 * sq v) / 2
      _ = ((C1 - C0) * sq v) / 2 := by rw [← m155_sub_div, ← sub_mul]
      _ = (-((C0 - C1) * sq v)) / 2 := by rw [← neg_sub C0 C1, neg_mul]
      _ = -(((C0 - C1) * sq v) / 2) := by
          rw [div_eq_mul_inv (-((C0 - C1) * sq v)) 2, neg_mul, ← div_eq_mul_inv]
  have hMechPos : (0 : F) < ((C0 - C1) * sq v) / 2 :=
    div_pos (OrderedField.mul_pos (sub_pos_of_lt hlt) (sq_pos_of_ne_zero hv)) two_pos
  have hClampLt : m155_capEnergyFromVoltage C1 v < m155_capEnergyFromVoltage C0 v := by
    have hRev :
        m155_capEnergyFromVoltage C0 v - m155_capEnergyFromVoltage C1 v =
          ((C0 - C1) * sq v) / 2 := by
      rw [← neg_sub (m155_capEnergyFromVoltage C1 v) (m155_capEnergyFromVoltage C0 v),
          hClampDiff, neg_neg]
    have hSubPos : (0 : F) < m155_capEnergyFromVoltage C0 v - m155_capEnergyFromVoltage C1 v := by
      rw [hRev]
      exact hMechPos
    exact lt_of_sub_pos hSubPos
  have hBusLedger :
      m155_capEnergyFromVoltage C1 v - m155_capEnergyFromVoltage C0 v =
        v * (q1 - q0) + ((C0 - C1) * sq v) / 2 := by
    let W : F := ((C0 - C1) * sq v) / 2
    have hBusEq : v * (q1 - q0) = -(W + W) := by
      have hTwoW : W + W = (C0 - C1) * sq v := by
        show ((C0 - C1) * sq v) / 2 + ((C0 - C1) * sq v) / 2 = (C0 - C1) * sq v
        calc ((C0 - C1) * sq v) / 2 + ((C0 - C1) * sq v) / 2
          _ = (((C0 - C1) * sq v) / 2) * (1 + 1) := by rw [mul_add, mul_one]
          _ = (((C0 - C1) * sq v) / 2) * 2 := rfl
          _ = (C0 - C1) * sq v := div_mul_cancel ((C0 - C1) * sq v) two_ne_zero
      rw [hTwoW, hq1, hq0, ← sub_mul C1 C0 v, mul_comm v ((C1 - C0) * v),
          mul_assoc (C1 - C0) v v]
      unfold sq
      rw [← neg_sub C0 C1, neg_mul]
    rw [hClampDiff]
    show -W = v * (q1 - q0) + W
    rw [hBusEq, neg_add, add_assoc (-W) (-W) W, neg_add_cancel W, add_zero]
  exact ⟨hOpenPos, hOpenRat, hOpenGt1, hClampDiff, hClampLt, hBusLedger⟩

-- ============================================================================
-- PUBLIC THEOREM 4: ZERO-CHARGE CAPACITANCE RESET (`C_low → C_high` AT `q = 0`)
-- ============================================================================

/-- **Theorem M155.4 (`m155_zero_charge_capacitance_reset_zero_energy_cost`)**:
    Resetting capacitance `C_low → C_high` at the instant of zero capacitor charge (`q = 0`,
    when 100% of LC resonator energy resides in inductor flux `ψ`) requires **strictly zero
    electrostatic or total LC energy jump** (`ΔE_reset = 0`) for any `C_low, C_high`:
    `E_LC(0, C_high, ψ, L) = E_LC(0, C_low, ψ, L) = E_ind(ψ, L)`. -/
theorem m155_zero_charge_capacitance_reset_zero_energy_cost {F : Type u} [OrderedField F]
    (C_low C_high psi L : F) :
    m155_capEnergyFromCharge 0 C_high = 0 ∧
    m155_capEnergyFromCharge 0 C_low = 0 ∧
    m155_capEnergyFromCharge 0 C_high - m155_capEnergyFromCharge 0 C_low = 0 ∧
    m155_lcTotalEnergy 0 C_high psi L = m155_indEnergyFromFlux psi L ∧
    m155_lcTotalEnergy 0 C_high psi L = m155_lcTotalEnergy 0 C_low psi L := by
  have h0high : m155_capEnergyFromCharge 0 C_high = 0 := by
    unfold m155_capEnergyFromCharge sq
    rw [mul_zero, m155_zero_div]
  have h0low : m155_capEnergyFromCharge 0 C_low = 0 := by
    unfold m155_capEnergyFromCharge sq
    rw [mul_zero, m155_zero_div]
  have hDiff : m155_capEnergyFromCharge 0 C_high - m155_capEnergyFromCharge 0 C_low = 0 := by
    rw [h0high, h0low, sub_self]
  have hTotHigh : m155_lcTotalEnergy 0 C_high psi L = m155_indEnergyFromFlux psi L := by
    unfold m155_lcTotalEnergy
    rw [h0high, zero_add]
  have hTotLow : m155_lcTotalEnergy 0 C_low psi L = m155_indEnergyFromFlux psi L := by
    unfold m155_lcTotalEnergy
    rw [h0low, zero_add]
  exact ⟨h0high, h0low, hDiff, hTotHigh, hTotHigh.trans hTotLow.symm⟩

-- ============================================================================
-- PUBLIC THEOREM 5: 4-STROKE PARAMETRIC LC PUMP HALF-CYCLE AMPLIFICATION
-- ============================================================================

/-- **Theorem M155.5 (`m155_four_stroke_parametric_lc_pump_half_cycle_gain`)**:
    In a lossless autonomous LC resonator (`R = 0`, zero external V/I sources, `0 < C_low < C_high`,
    `0 < L`, `q_0 ≠ 0`) executing the 4-stroke degenerate parametric pump half-cycle:
    - Stroke 1: Snap `C_high → C_low` at peak charge `(q_0, ψ = 0)`,
    - Stroke 2: Quarter-wave LC exchange `(q_0, 0) → (0, ψ_1)` conserving `E_LC` at `(C_low, L)`,
    - Stroke 3: Reset `C_low → C_high` at `q = 0` (`ΔE_reset = 0`),
    - Stroke 4: Quarter-wave LC exchange `(0, ψ_1) → (q_1, 0)` conserving `E_LC` at `(C_high, L)`,
    we prove:
    1. Intermediate magnetic flux squared: `sq ψ_1 = (L / C_low) * sq q_0`,
    2. Charge-squared amplification: `sq q_1 = (C_high / C_low) * sq q_0`,
    3. Exact half-cycle energy multiplication:
       `E_LC(q_1, C_high, 0, L) = (C_high / C_low) * E_LC(q_0, C_high, 0, L)`,
    4. Exact **Per-Half-Cycle Energy Amplification Ratio**:
       `E_after / E_before = C_high / C_low` and `1 < E_after / E_before`! -/
theorem m155_four_stroke_parametric_lc_pump_half_cycle_gain {F : Type u} [OrderedField F]
    {C_high C_low L q0 psi1 q1 : F}
    (hC_low : (0 : F) < C_low) (hlt : C_low < C_high) (hL : (0 : F) < L) (hq0 : q0 ≠ 0)
    (h_qw1 : m155_lcTotalEnergy 0 C_low psi1 L = m155_lcTotalEnergy q0 C_low 0 L)
    (h_qw2 : m155_lcTotalEnergy q1 C_high 0 L = m155_lcTotalEnergy 0 C_high psi1 L) :
    sq psi1 = (L / C_low) * sq q0 ∧
    sq q1 = (C_high / C_low) * sq q0 ∧
    m155_lcTotalEnergy q1 C_high 0 L =
      (C_high / C_low) * m155_lcTotalEnergy q0 C_high 0 L ∧
    m155_lcTotalEnergy q1 C_high 0 L / m155_lcTotalEnergy q0 C_high 0 L =
      C_high / C_low ∧
    (1 : F) < m155_lcTotalEnergy q1 C_high 0 L / m155_lcTotalEnergy q0 C_high 0 L := by
  have hC_high : (0 : F) < C_high := OrderedField.lt_trans hC_low hlt
  have hC_low_ne : C_low ≠ 0 := ne_of_gt hC_low
  have hC_high_ne : C_high ≠ 0 := ne_of_gt hC_high
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have hInd0 : m155_indEnergyFromFlux 0 L = 0 := by
    unfold m155_indEnergyFromFlux sq
    rw [mul_zero, m155_zero_div]
  have hReset := m155_zero_charge_capacitance_reset_zero_energy_cost C_low C_high psi1 L
  have hE_before : m155_lcTotalEnergy q0 C_high 0 L = sq q0 / (2 * C_high) := by
    unfold m155_lcTotalEnergy m155_capEnergyFromCharge
    rw [hInd0, add_zero]
  have hE_snap : m155_lcTotalEnergy q0 C_low 0 L = sq q0 / (2 * C_low) := by
    unfold m155_lcTotalEnergy m155_capEnergyFromCharge
    rw [hInd0, add_zero]
  have hE_after : m155_lcTotalEnergy q1 C_high 0 L = sq q1 / (2 * C_high) := by
    unfold m155_lcTotalEnergy m155_capEnergyFromCharge
    rw [hInd0, add_zero]
  have hChain : m155_lcTotalEnergy q1 C_high 0 L = sq q0 / (2 * C_low) := by
    rw [h_qw2, hReset.2.2.2.2, h_qw1, hE_snap]
  have hPsiEq : sq psi1 / (2 * L) = sq q0 / (2 * C_low) := by
    have hMid : m155_lcTotalEnergy 0 C_low psi1 L = sq psi1 / (2 * L) := by
      unfold m155_lcTotalEnergy m155_indEnergyFromFlux
      rw [hReset.2.1, zero_add]
    exact hMid.symm.trans (h_qw1.trans hE_snap)
  have hPsiSq : sq psi1 = (L / C_low) * sq q0 := by
    have hCross :=
      (m155_div_eq_div_iff (mul_ne_zero two_ne_zero hL_ne)
        (mul_ne_zero two_ne_zero hC_low_ne)).mp hPsiEq
    apply eq_of_mul_right_cancel (mul_ne_zero two_ne_zero hC_low_ne)
    rw [hCross]
    calc sq q0 * (2 * L)
      _ = (L * sq q0) * 2 := by
          rw [mul_comm 2 L, ← mul_assoc (sq q0) L 2, mul_comm (sq q0) L]
      _ = (((L * sq q0) / C_low) * C_low) * 2 := by
          rw [div_mul_cancel (L * sq q0) hC_low_ne]
      _ = ((L / C_low) * sq q0) * (2 * C_low) := by
          rw [← m155_div_mul_eq_mul_div L C_low (sq q0),
              mul_assoc ((L / C_low) * sq q0) C_low 2, mul_comm C_low 2]
  have hQ1Eq : sq q1 / (2 * C_high) = sq q0 / (2 * C_low) := hE_after.symm.trans hChain
  have hQ1Sq : sq q1 = (C_high / C_low) * sq q0 := by
    have hCross :=
      (m155_div_eq_div_iff (mul_ne_zero two_ne_zero hC_high_ne)
        (mul_ne_zero two_ne_zero hC_low_ne)).mp hQ1Eq
    apply eq_of_mul_right_cancel (mul_ne_zero two_ne_zero hC_low_ne)
    rw [hCross]
    calc sq q0 * (2 * C_high)
      _ = (C_high * sq q0) * 2 := by
          rw [mul_comm 2 C_high, ← mul_assoc (sq q0) C_high 2, mul_comm (sq q0) C_high]
      _ = (((C_high * sq q0) / C_low) * C_low) * 2 := by
          rw [div_mul_cancel (C_high * sq q0) hC_low_ne]
      _ = ((C_high / C_low) * sq q0) * (2 * C_low) := by
          rw [← m155_div_mul_eq_mul_div C_high C_low (sq q0),
              mul_assoc ((C_high / C_low) * sq q0) C_low 2, mul_comm C_low 2]
  have hRatio :
      m155_lcTotalEnergy q1 C_high 0 L / m155_lcTotalEnergy q0 C_high 0 L =
        C_high / C_low := by
    rw [hChain, hE_before]
    exact m155_energy_step_ratio hq0 hC_high_ne hC_low_ne
  have hEbeforePos : (0 : F) < m155_lcTotalEnergy q0 C_high 0 L := by
    rw [hE_before]
    exact div_pos (sq_pos_of_ne_zero hq0) (OrderedField.mul_pos two_pos hC_high)
  have hMult :
      m155_lcTotalEnergy q1 C_high 0 L =
        (C_high / C_low) * m155_lcTotalEnergy q0 C_high 0 L := by
    calc m155_lcTotalEnergy q1 C_high 0 L
      _ = (m155_lcTotalEnergy q1 C_high 0 L / m155_lcTotalEnergy q0 C_high 0 L) *
            m155_lcTotalEnergy q0 C_high 0 L :=
          (div_mul_cancel _ (ne_of_gt hEbeforePos)).symm
      _ = (C_high / C_low) * m155_lcTotalEnergy q0 C_high 0 L := by rw [hRatio]
  have hGt1 :
      (1 : F) < m155_lcTotalEnergy q1 C_high 0 L / m155_lcTotalEnergy q0 C_high 0 L := by
    rw [hRatio]
    exact m155_one_lt_div_of_lt hC_low hlt
  exact ⟨hPsiSq, hQ1Sq, hMult, hRatio, hGt1⟩

-- ============================================================================
-- PUBLIC THEOREM 6: ARBITRARY `K`-CYCLE EXPONENTIAL PARAMETRIC ENERGY GROWTH
-- ============================================================================

/-- **Theorem M155.6 (`m155_k_cycle_exponential_parametric_energy_growth`)**:
    Over `K : Nat` repeated lossless parametric pump cycles with `0 < C_low < C_high`,
    `0 < E 0`, and per-cycle transition `E (k + 1) = (C_high / C_low) * E k`:
    1. Exact closed-form exponential energy growth:
       `∀ K : Nat, E K = m155_powF (C_high / C_low) K * E 0` (`= m155_pumpCycleEnergy C_high C_low (E 0) K`),
    2. Strict positivity at every cycle: `∀ K : Nat, 0 < E K`,
    3. Strict cycle-to-cycle exponential growth: `∀ K : Nat, E K < E (K + 1)`,
    4. Strict amplification above initial energy for every `K ≥ 1`:
       `∀ k : Nat, E 0 < E (Nat.succ k)`! -/
theorem m155_k_cycle_exponential_parametric_energy_growth {F : Type u} [OrderedField F]
    {C_high C_low : F} (E : Nat → F)
    (hC_low : (0 : F) < C_low) (hlt : C_low < C_high) (hE0 : (0 : F) < E 0)
    (h_step : ∀ k : Nat, E (k + 1) = (C_high / C_low) * E k) :
    (∀ K : Nat, E K = m155_powF (C_high / C_low) K * E 0) ∧
    (∀ K : Nat, (0 : F) < E K) ∧
    (∀ K : Nat, E K < E (K + 1)) ∧
    (∀ k : Nat, E 0 < E (Nat.succ k)) := by
  let rho : F := C_high / C_low
  have hRhoGt1 : (1 : F) < rho := m155_one_lt_div_of_lt hC_low hlt
  have hRhoPos : (0 : F) < rho := OrderedField.lt_trans m155_zero_lt_one hRhoGt1
  have hFormula : ∀ K : Nat, E K = m155_powF rho K * E 0 := by
    intro K
    induction K with
    | zero =>
      show E 0 = 1 * E 0
      exact (one_mul (E 0)).symm
    | succ k ih =>
      show E (k + 1) = (rho * m155_powF rho k) * E 0
      rw [h_step k, ih, mul_assoc rho (m155_powF rho k) (E 0)]
  have hPos : ∀ K : Nat, (0 : F) < E K := by
    intro K
    rw [hFormula K]
    exact OrderedField.mul_pos (m155_powF_pos hRhoPos K) hE0
  have hMono : ∀ K : Nat, E K < E (K + 1) := by
    intro K
    rw [h_step K]
    have hm := mul_lt_mul_of_pos_right hRhoGt1 (hPos K)
    rw [one_mul] at hm
    exact hm
  have hAbove0 : ∀ k : Nat, E 0 < E (Nat.succ k) := by
    intro k
    rw [hFormula (Nat.succ k)]
    have hPowGt1 : (1 : F) < m155_powF rho (Nat.succ k) := m155_powF_gt_one hRhoGt1 k
    have hm := mul_lt_mul_of_pos_right hPowGt1 hE0
    rw [one_mul] at hm
    exact hm
  exact ⟨hFormula, hPos, hMono, hAbove0⟩

-- ============================================================================
-- PUBLIC THEOREM 7: MECHANICAL / PUMP ELASTANCE WORK LEDGER (`W_pump = E_K - E_0`)
-- ============================================================================

/-- **Theorem M155.7 (`m155_parametric_elastance_pump_work_ledger`)**:
    Across `K` lossless parametric pump cycles (`0 < C_low < C_high`, `0 < E 0`,
    `E (k + 1) = (C_high / C_low) * E k`), the mechanical / bias-pump elastance work
    `dW_pump k = ((C_high - C_low) / C_low) * E k` injected during the peak-charge pull stroke
    accounts identically for the broken autonomous LC energy conservation:
    1. Single-cycle work balance: `∀ k, E (k + 1) - E k = ((C_high - C_low) / C_low) * E k`
       with `0 < E (k + 1) - E k`,
    2. Global `K`-cycle telescoping pump ledger:
       `∀ K, cumTrajectorySum (fun k => ((C_high - C_low) / C_low) * E k) K = E K - E 0`,
    3. Exact closed-form cumulative pump work:
       `∀ K, cumTrajectorySum (fun k => ((C_high - C_low) / C_low) * E k) K = (m155_powF (C_high / C_low) K - 1) * E 0`! -/
theorem m155_parametric_elastance_pump_work_ledger {F : Type u} [OrderedField F]
    {C_high C_low : F} (E : Nat → F)
    (hC_low : (0 : F) < C_low) (hlt : C_low < C_high) (hE0 : (0 : F) < E 0)
    (h_step : ∀ k : Nat, E (k + 1) = (C_high / C_low) * E k) :
    (∀ k : Nat, E (k + 1) - E k = ((C_high - C_low) / C_low) * E k ∧
                (0 : F) < E (k + 1) - E k) ∧
    (∀ K : Nat,
      cumTrajectorySum (fun k => ((C_high - C_low) / C_low) * E k) K = E K - E 0) ∧
    (∀ K : Nat,
      cumTrajectorySum (fun k => ((C_high - C_low) / C_low) * E k) K =
        (m155_powF (C_high / C_low) K - 1) * E 0) := by
  have hGrowth := m155_k_cycle_exponential_parametric_energy_growth E hC_low hlt hE0 h_step
  have hC_low_ne : C_low ≠ 0 := ne_of_gt hC_low
  have hStepWork : ∀ k : Nat, E (k + 1) - E k = ((C_high - C_low) / C_low) * E k := by
    intro k
    calc E (k + 1) - E k
      _ = (C_high / C_low) * E k - 1 * E k := by rw [h_step k, one_mul]
      _ = (C_high / C_low - C_low / C_low) * E k := by
          rw [m155_div_self hC_low_ne, sub_mul]
      _ = ((C_high - C_low) / C_low) * E k := by rw [← m155_sub_div]
  have hStepPair : ∀ k : Nat,
      E (k + 1) - E k = ((C_high - C_low) / C_low) * E k ∧ (0 : F) < E (k + 1) - E k := by
    intro k
    exact ⟨hStepWork k, sub_pos_of_lt (hGrowth.2.2.1 k)⟩
  have hTelescope : ∀ K : Nat,
      cumTrajectorySum (fun k => ((C_high - C_low) / C_low) * E k) K = E K - E 0 := by
    intro K
    induction K with
    | zero =>
      show (0 : F) = E 0 - E 0
      exact (sub_self (E 0)).symm
    | succ k ih =>
      show cumTrajectorySum (fun j => ((C_high - C_low) / C_low) * E j) k +
            ((C_high - C_low) / C_low) * E k = E (k + 1) - E 0
      rw [ih, ← hStepWork k, add_comm (E k - E 0) (E (k + 1) - E k),
          sub_add_sub_cancel (E (k + 1)) (E k) (E 0)]
  have hClosed : ∀ K : Nat,
      cumTrajectorySum (fun k => ((C_high - C_low) / C_low) * E k) K =
        (m155_powF (C_high / C_low) K - 1) * E 0 := by
    intro K
    rw [hTelescope K, hGrowth.1 K, sub_mul, one_mul]
  exact ⟨hStepPair, hTelescope, hClosed⟩

-- ============================================================================
-- PUBLIC THEOREM 8: DUAL TIME-MODULATED INDUCTANCE (`L_0 → L_1` AT FIXED FLUX `ψ`)
-- ============================================================================

/-- **Theorem M155.8 (`m155_isolated_inductor_flux_compression_energy_anomaly`)**:
    For a lossless shorted superconducting / conducting loop (`v_ext = 0` so Faraday gives
    `ψ_1 - ψ_0 = dt * 0 → ψ_1 = ψ_0 = ψ`) whose inductance changes `L_0 → L_1`
    (`L_0 > 0, L_1 > 0`, e.g., flux-compression generator or dc-SQUID parametric pump):
    1. Loop current magnifies inversely with inductance: `i_1 = (L_0 / L_1) * i_0`,
    2. **Exact Magnetic Broken Energy Conservation Identity**:
       `E_mag(ψ, L_1) - E_mag(ψ, L_0) = (sq ψ * (L_0 - L_1)) / (2 * (L_0 * L_1))`,
    3. **Discrete Magnetic Noether Symmetry Iff**: for `ψ ≠ 0`,
       `E_mag(ψ, L_1) - E_mag(ψ, L_0) = 0 ↔ L_1 = L_0`,
    4. **Strict Flux-Compression Energy Amplification (`L_1 < L_0`)**: for `ψ ≠ 0` and `L_1 < L_0`,
       `0 < E_mag(ψ, L_1) - E_mag(ψ, L_0)` and `E_mag(ψ, L_1) / E_mag(ψ, L_0) = L_0 / L_1 > 1`! -/
theorem m155_isolated_inductor_flux_compression_energy_anomaly {F : Type u} [OrderedField F]
    {psi0 psi1 psi i0 i1 L0 L1 dt : F}
    (hL0 : (0 : F) < L0) (hL1 : (0 : F) < L1)
    (h_faraday_short : psi1 - psi0 = dt * 0) (hpsi_def : psi0 = psi)
    (hi0 : psi0 = L0 * i0) (hi1 : psi1 = L1 * i1) :
    (psi1 = psi ∧ i1 = (L0 / L1) * i0) ∧
    (m155_indEnergyFromFlux psi1 L1 - m155_indEnergyFromFlux psi0 L0 =
      (sq psi * (L0 - L1)) / (2 * (L0 * L1))) ∧
    (psi ≠ 0 →
      (m155_indEnergyFromFlux psi1 L1 - m155_indEnergyFromFlux psi0 L0 = 0 ↔ L1 = L0)) ∧
    (psi ≠ 0 → L1 < L0 →
      (0 : F) < m155_indEnergyFromFlux psi1 L1 - m155_indEnergyFromFlux psi0 L0 ∧
      m155_indEnergyFromFlux psi1 L1 / m155_indEnergyFromFlux psi0 L0 = L0 / L1 ∧
      (1 : F) < m155_indEnergyFromFlux psi1 L1 / m155_indEnergyFromFlux psi0 L0) := by
  have hpsi1_eq_psi0 : psi1 = psi0 := by
    rw [mul_zero] at h_faraday_short
    exact sub_eq_zero_iff.mp h_faraday_short
  have hpsi1_eq_psi : psi1 = psi := hpsi1_eq_psi0.trans hpsi_def
  have hL0ne : L0 ≠ 0 := ne_of_gt hL0
  have hL1ne : L1 ≠ 0 := ne_of_gt hL1
  have hi1_scale : i1 = (L0 / L1) * i0 := by
    have hL1i1 : L1 * i1 = L0 * i0 := hi1.symm.trans (hpsi1_eq_psi0.trans hi0)
    have hi1_div : i1 = (L0 * i0) / L1 := (eq_div_iff_mul_eq hL1ne).mpr hL1i1
    rw [hi1_div, ← m155_div_mul_eq_mul_div]
  have h_anom :
      m155_indEnergyFromFlux psi1 L1 - m155_indEnergyFromFlux psi0 L0 =
        (sq psi * (L0 - L1)) / (2 * (L0 * L1)) := by
    unfold m155_indEnergyFromFlux
    rw [hpsi1_eq_psi, hpsi_def]
    exact m155_energy_step_diff psi L0 L1 hL0ne hL1ne
  have hDenPos : (0 : F) < 2 * (L0 * L1) :=
    OrderedField.mul_pos two_pos (OrderedField.mul_pos hL0 hL1)
  have hDenNe : 2 * (L0 * L1) ≠ 0 := ne_of_gt hDenPos
  constructor
  · exact ⟨hpsi1_eq_psi, hi1_scale⟩
  · constructor
    · exact h_anom
    · constructor
      · intro hpsi_ne
        have hSqNe : sq psi ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hpsi_ne)
        rw [h_anom]
        constructor
        · intro hdiv0
          have hmul0 : sq psi * (L0 - L1) = 0 := (m155_div_eq_zero_iff hDenNe).mp hdiv0
          have hsub0 : L0 - L1 = 0 := m155_eq_zero_of_mul_left hSqNe hmul0
          exact (sub_eq_zero_iff.mp hsub0).symm
        · intro hLeq
          apply (m155_div_eq_zero_iff hDenNe).mpr
          rw [hLeq, sub_self, mul_zero]
      · intro hpsi_ne hlt
        have hGainPos :
            (0 : F) < m155_indEnergyFromFlux psi1 L1 - m155_indEnergyFromFlux psi0 L0 := by
          rw [h_anom]
          exact div_pos
            (OrderedField.mul_pos (sq_pos_of_ne_zero hpsi_ne) (sub_pos_of_lt hlt)) hDenPos
        have hRat :
            m155_indEnergyFromFlux psi1 L1 / m155_indEnergyFromFlux psi0 L0 = L0 / L1 := by
          unfold m155_indEnergyFromFlux
          rw [hpsi1_eq_psi, hpsi_def]
          exact m155_energy_step_ratio hpsi_ne hL0ne hL1ne
        have hGt1 :
            (1 : F) < m155_indEnergyFromFlux psi1 L1 / m155_indEnergyFromFlux psi0 L0 := by
          rw [hRat]
          exact m155_one_lt_div_of_lt hL1 hlt
        exact ⟨hGainPos, hRat, hGt1⟩

-- ============================================================================
-- PUBLIC THEOREM 9: JOINT `(C(t), L(t))` PARAMETRIC STEP NOETHER ANOMALY LEDGER
-- ============================================================================

/-- **Theorem M155.9 (`m155_dual_modulated_lc_simultaneous_step_noether_ledger`)**:
    Under a simultaneous parameter step `(C_0, L_0) → (C_1, L_1)` (`C_0, C_1, L_0, L_1 > 0`)
    at continuous state `(q, ψ)`:
    1. Exact additive Electro-Magnetic Noether Anomaly Decomposition:
       `E_LC(q, C_1, ψ, L_1) - E_LC(q, C_0, ψ, L_0) = (sq q * (C_0 - C_1)) / (2 * (C_0 * C_1)) + (sq ψ * (L_0 - L_1)) / (2 * (L_0 * L_1))`,
    2. Joint monotone compression (`C_1 < C_0`, `L_1 ≤ L_0`, `q ≠ 0`) guarantees strict total
       electromagnetic energy gain `0 < E_LC(q, C_1, ψ, L_1) - E_LC(q, C_0, ψ, L_0)`. -/
theorem m155_dual_modulated_lc_simultaneous_step_noether_ledger {F : Type u} [OrderedField F]
    {q psi C0 C1 L0 L1 : F}
    (hC0 : (0 : F) < C0) (hC1 : (0 : F) < C1)
    (hL0 : (0 : F) < L0) (hL1 : (0 : F) < L1) :
    m155_lcTotalEnergy q C1 psi L1 - m155_lcTotalEnergy q C0 psi L0 =
      (sq q * (C0 - C1)) / (2 * (C0 * C1)) + (sq psi * (L0 - L1)) / (2 * (L0 * L1)) ∧
    (q ≠ 0 → C1 < C0 → L1 ≤ L0 →
      (0 : F) < m155_lcTotalEnergy q C1 psi L1 - m155_lcTotalEnergy q C0 psi L0) := by
  have hSplit :
      m155_lcTotalEnergy q C1 psi L1 - m155_lcTotalEnergy q C0 psi L0 =
        (sq q * (C0 - C1)) / (2 * (C0 * C1)) + (sq psi * (L0 - L1)) / (2 * (L0 * L1)) := by
    unfold m155_lcTotalEnergy m155_capEnergyFromCharge m155_indEnergyFromFlux
    rw [← sub_add_sub_comm,
        m155_energy_step_diff q C0 C1 (ne_of_gt hC0) (ne_of_gt hC1),
        m155_energy_step_diff psi L0 L1 (ne_of_gt hL0) (ne_of_gt hL1)]
  constructor
  · exact hSplit
  · intro hq hClt hLle
    rw [hSplit]
    have hCapPos : (0 : F) < (sq q * (C0 - C1)) / (2 * (C0 * C1)) :=
      div_pos (OrderedField.mul_pos (sq_pos_of_ne_zero hq) (sub_pos_of_lt hClt))
        (OrderedField.mul_pos two_pos (OrderedField.mul_pos hC0 hC1))
    have hIndNN : (0 : F) ≤ (sq psi * (L0 - L1)) / (2 * (L0 * L1)) := by
      rw [div_eq_mul_inv]
      exact mul_nonneg
        (mul_nonneg (sq_nonneg psi) (hyst_sub_nonneg_iff.mpr hLle))
        (le_of_lt (inv_pos (OrderedField.mul_pos two_pos (OrderedField.mul_pos hL0 hL1))))
    exact add_pos_of_pos_of_nonneg hCapPos hIndNN

-- ============================================================================
-- PUBLIC THEOREM 10: HERMITIAN LOSSLESS PARAMETRIC MIXER — EXACT MANLEY-ROWE
-- ============================================================================

/-- **Theorem M155.10 (`m155_hermitian_lossless_parametric_mixer_manley_rowe_conservation`)**:
    For any 2-port signal-idler parametric mixer `M` (`0 < M.w1`, `0 < M.w2`) at amplitudes `(a1, a2)`:
    1. **Universal 2-Port Photon-Flux Identity** (with arbitrary losses `G1, G2` & couplings `κ_12, κ_21`):
       `P_1 / w_1 + P_2 / w_2 = (G_1 * a1² + G_2 * a2²) + (κ_12 - κ_21) * (a1 * a2)`,
    2. **Hermitian Lossless Upconverter Manley-Rowe Conservation** (`κ_21 = κ_12`, `G_1 = G_2 = 0`):
       `P_1 / w_1 + P_2 / w_2 = 0` holds identically, and net RF power `P_1 + P_2 = (w_1 - w_2) * (κ_12 * (a1 * a2))`
       equals exact pump frequency-shift work,
    3. **Hermitian Lossless JPA / Downconverter Dual** (`κ_21 = κ_12`, `G_1 = G_2 = 0`):
       `P_1 / w_1 - P_2_jpa / w_2 = 0` holds identically! -/
theorem m155_hermitian_lossless_parametric_mixer_manley_rowe_conservation
    {F : Type u} [OrderedField F]
    (M : m155_ParametricMixer2Port F) (a1 a2 : F)
    (hw1 : (0 : F) < M.w1) (hw2 : (0 : F) < M.w2) :
    m155_manleyRoweFluxSum M a1 a2 =
      (M.G1 * sq a1 + M.G2 * sq a2) + (M.kappa12 - M.kappa21) * (a1 * a2) ∧
    (M.kappa21 = M.kappa12 → M.G1 = 0 → M.G2 = 0 →
      m155_manleyRoweFluxSum M a1 a2 = 0 ∧
      m155_mixerPortPower1 M a1 a2 + m155_mixerPortPower2 M a1 a2 =
        (M.w1 - M.w2) * (M.kappa12 * (a1 * a2)) ∧
      m155_mixerPortPower1 M a1 a2 / M.w1 - m155_jpaIdlerPortPower2 M a1 a2 / M.w2 = 0) := by
  have hw1ne : M.w1 ≠ 0 := ne_of_gt hw1
  have hw2ne : M.w2 ≠ 0 := ne_of_gt hw2
  have hP1div :
      m155_mixerPortPower1 M a1 a2 / M.w1 = M.G1 * sq a1 + M.kappa12 * (a1 * a2) := by
    unfold m155_mixerPortPower1
    exact m155_cancel_left_mul_div _ hw1ne
  have hP2div :
      m155_mixerPortPower2 M a1 a2 / M.w2 = M.G2 * sq a2 - M.kappa21 * (a1 * a2) := by
    unfold m155_mixerPortPower2
    exact m155_cancel_left_mul_div _ hw2ne
  have hGen :
      m155_manleyRoweFluxSum M a1 a2 =
        (M.G1 * sq a1 + M.G2 * sq a2) + (M.kappa12 - M.kappa21) * (a1 * a2) := by
    unfold m155_manleyRoweFluxSum
    rw [hP1div, hP2div, sub_eq_add_neg (M.G2 * sq a2) (M.kappa21 * (a1 * a2)),
        add_add_add_comm, ← neg_mul M.kappa21 (a1 * a2), ← add_mul, ← sub_eq_add_neg]
  constructor
  · exact hGen
  · intro hHerm hG1 hG2
    have hMR0 : m155_manleyRoweFluxSum M a1 a2 = 0 := by
      rw [hGen, hG1, hG2, hHerm, zero_mul, zero_mul, add_zero, sub_self, zero_mul, add_zero]
    have hPowSum :
        m155_mixerPortPower1 M a1 a2 + m155_mixerPortPower2 M a1 a2 =
          (M.w1 - M.w2) * (M.kappa12 * (a1 * a2)) := by
      unfold m155_mixerPortPower1 m155_mixerPortPower2
      rw [hG1, hG2, hHerm, zero_mul, zero_mul, zero_add, sub_eq_add_neg 0 _, zero_add,
          mul_neg, ← sub_eq_add_neg, ← sub_mul]
    have hJpa0 :
        m155_mixerPortPower1 M a1 a2 / M.w1 - m155_jpaIdlerPortPower2 M a1 a2 / M.w2 = 0 := by
      have hJpaDiv :
          m155_jpaIdlerPortPower2 M a1 a2 / M.w2 = M.G2 * sq a2 + M.kappa21 * (a1 * a2) := by
        unfold m155_jpaIdlerPortPower2
        exact m155_cancel_left_mul_div _ hw2ne
      rw [hP1div, hJpaDiv, hG1, hG2, hHerm, zero_mul, zero_mul, zero_add, sub_self]
    exact ⟨hMR0, hPowSum, hJpa0⟩

-- ============================================================================
-- PUBLIC THEOREM 11: BREAKING MANLEY-ROWE IN NON-HERMITIAN PARAMETRIC MIXERS
-- ============================================================================

/-- **Theorem M155.11 (`m155_non_hermitian_parametric_mixer_manley_rowe_breaking`)**:
    In a 2-port signal-idler parametric mixer `M` (`0 < M.w1`, `0 < M.w2`):
    1. With lossless terminations (`M.G1 = 0`, `M.G2 = 0`), the Manley-Rowe photon-flux sum
       equals the exact closed-form non-Hermitian anomaly:
       `P_1 / w_1 + P_2 / w_2 = (κ_12 - κ_21) * (a_1 * a_2)`,
    2. For any active signal-idler product (`a_1 ≠ 0`, `a_2 ≠ 0`) with `G_1 = G_2 = 0`,
       Manley-Rowe conservation `P_1 / w_1 + P_2 / w_2 = 0` holds **if and only if** `κ_12 = κ_21`,
       and **strictly BREAKS (`P_1 / w_1 + P_2 / w_2 ≠ 0`)** whenever `κ_12 ≠ κ_21`!
    3. Even with dissipative ports (`0 ≤ G_1, G_2`), whenever asymmetric forward gain exceeds
       port damping (`G_1 * a_1² + G_2 * a_2² < (κ_21 - κ_12) * (a_1 * a_2)`), net photon flux
       turns **strictly negative (`P_1 / w_1 + P_2 / w_2 < 0`)**, emitting net quanta out of the ports! -/
theorem m155_non_hermitian_parametric_mixer_manley_rowe_breaking
    {F : Type u} [OrderedField F]
    (M : m155_ParametricMixer2Port F) (a1 a2 : F)
    (hw1 : (0 : F) < M.w1) (hw2 : (0 : F) < M.w2) :
    (M.G1 = 0 → M.G2 = 0 →
      m155_manleyRoweFluxSum M a1 a2 = (M.kappa12 - M.kappa21) * (a1 * a2)) ∧
    (M.G1 = 0 → M.G2 = 0 → a1 ≠ 0 → a2 ≠ 0 →
      (m155_manleyRoweFluxSum M a1 a2 = 0 ↔ M.kappa12 = M.kappa21)) ∧
    (M.G1 = 0 → M.G2 = 0 → a1 ≠ 0 → a2 ≠ 0 → M.kappa12 ≠ M.kappa21 →
      m155_manleyRoweFluxSum M a1 a2 ≠ 0) ∧
    (M.G1 * sq a1 + M.G2 * sq a2 < (M.kappa21 - M.kappa12) * (a1 * a2) →
      m155_manleyRoweFluxSum M a1 a2 < 0) := by
  have hBase := (m155_hermitian_lossless_parametric_mixer_manley_rowe_conservation M a1 a2 hw1 hw2).1
  have hLossless : M.G1 = 0 → M.G2 = 0 →
      m155_manleyRoweFluxSum M a1 a2 = (M.kappa12 - M.kappa21) * (a1 * a2) := by
    intro hG1 hG2
    rw [hBase, hG1, hG2, zero_mul, zero_mul, add_zero, zero_add]
  have hIff : M.G1 = 0 → M.G2 = 0 → a1 ≠ 0 → a2 ≠ 0 →
      (m155_manleyRoweFluxSum M a1 a2 = 0 ↔ M.kappa12 = M.kappa21) := by
    intro hG1 hG2 ha1 ha2
    rw [hLossless hG1 hG2]
    have ha12 : a1 * a2 ≠ 0 := mul_ne_zero ha1 ha2
    constructor
    · intro h0
      exact sub_eq_zero_iff.mp (m155_eq_zero_of_mul_right ha12 h0)
    · intro hEq
      rw [hEq, sub_self, zero_mul]
  have hBreak : M.G1 = 0 → M.G2 = 0 → a1 ≠ 0 → a2 ≠ 0 → M.kappa12 ≠ M.kappa21 →
      m155_manleyRoweFluxSum M a1 a2 ≠ 0 := by
    intro hG1 hG2 ha1 ha2 hNe hZero
    exact hNe ((hIff hG1 hG2 ha1 ha2).mp hZero)
  have hNetEmit :
      M.G1 * sq a1 + M.G2 * sq a2 < (M.kappa21 - M.kappa12) * (a1 * a2) →
        m155_manleyRoweFluxSum M a1 a2 < 0 := by
    intro hGain
    rw [hBase]
    have hPos :
        (0 : F) < (M.kappa21 - M.kappa12) * (a1 * a2) - (M.G1 * sq a1 + M.G2 * sq a2) :=
      sub_pos_of_lt hGain
    have hNegEq :
        -((M.G1 * sq a1 + M.G2 * sq a2) + (M.kappa12 - M.kappa21) * (a1 * a2)) =
          (M.kappa21 - M.kappa12) * (a1 * a2) - (M.G1 * sq a1 + M.G2 * sq a2) := by
      calc -((M.G1 * sq a1 + M.G2 * sq a2) + (M.kappa12 - M.kappa21) * (a1 * a2))
        _ = (-((M.kappa12 - M.kappa21) * (a1 * a2))) + (-(M.G1 * sq a1 + M.G2 * sq a2)) := by
            rw [neg_add, add_comm]
        _ = (M.kappa21 - M.kappa12) * (a1 * a2) - (M.G1 * sq a1 + M.G2 * sq a2) := by
            rw [← neg_mul (M.kappa12 - M.kappa21) (a1 * a2), neg_sub, ← sub_eq_add_neg]
    rw [← hNegEq] at hPos
    have hm := OrderedField.add_lt_add_left hPos
      ((M.G1 * sq a1 + M.G2 * sq a2) + (M.kappa12 - M.kappa21) * (a1 * a2))
    rw [add_zero, add_neg_cancel] at hm
    exact hm
  exact ⟨hLossless, hIff, hBreak, hNetEmit⟩

-- ============================================================================
-- PUBLIC THEOREM 12: MICROSCOPIC COMBINED REACTIVE + CONDUCTANCE MODULATION &
-- NON-RECIPROCAL UNIDIRECTIONAL FREQUENCY CONVERSION (`κ_12 = 0`, `κ_21 ≠ 0`)
-- ============================================================================

/-- **Theorem M155.12 (`m155_combined_reactive_conductance_modulation_unidirectional_isolator`)**:
    In the COTS combined reactive-varactor (`κ_react`) + quadrature-conductance (`γ_diss`)
    parametric mixer `M = m155_varactorConductanceMixer w1 w2 G1 G2 κ_react γ_diss` (`0 < w1, w2`):
    1. **Exact Resistive-Modulation Manley-Rowe Anomaly** (for `G1 = G2 = 0`):
       `P_1 / w_1 + P_2 / w_2 = (2 * γ_diss) * (a_1 * a_2)`,
    2. **Non-Reciprocal Unidirectional Balance Point (`γ_diss = -κ_react`, `κ_react ≠ 0`)**:
       - `M.kappa12 = 0` and `M.kappa21 = 2 * κ_react ≠ 0`,
       - **Zero Reverse Pump Back-Action on Signal Port 1**:
         `P_1 = w_1 * (G_1 * a_1²)`, strictly invariant under arbitrary idler variations `a_2 → a_2'`,
       - **Unidirectional Forward Upconversion Gain**: under unloaded idler steady state
         (`G_2 > 0`, `a_2 ≠ 0`, `P_2 = 0`), idler amplitude locks to
         `a_2 = ((2 * κ_react) / G_2) * a_1` (`≠ 0` whenever `a_1 ≠ 0`)! -/
theorem m155_combined_reactive_conductance_modulation_unidirectional_isolator
    {F : Type u} [OrderedField F]
    {w1 w2 G1 G2 kappa_react gamma_diss a1 a2 a2_alt : F}
    (hw1 : (0 : F) < w1) (hw2 : (0 : F) < w2) :
    let M : m155_ParametricMixer2Port F :=
      m155_varactorConductanceMixer w1 w2 G1 G2 kappa_react gamma_diss
    let M_uni : m155_ParametricMixer2Port F :=
      m155_varactorConductanceMixer w1 w2 G1 G2 kappa_react (-kappa_react)
    (G1 = 0 → G2 = 0 →
      m155_manleyRoweFluxSum M a1 a2 = (2 * gamma_diss) * (a1 * a2)) ∧
    (kappa_react ≠ 0 →
      M_uni.kappa12 = 0 ∧
      M_uni.kappa21 = 2 * kappa_react ∧
      M_uni.kappa21 ≠ 0 ∧
      m155_mixerPortPower1 M_uni a1 a2 = w1 * (G1 * sq a1) ∧
      m155_mixerPortPower1 M_uni a1 a2 = m155_mixerPortPower1 M_uni a1 a2_alt) ∧
    (kappa_react ≠ 0 → (0 : F) < G2 → a2 ≠ 0 →
      m155_mixerPortPower2 M_uni a1 a2 = 0 →
      a2 = ((2 * kappa_react) / G2) * a1) := by
  intro M M_uni
  have hDiff2 : (kappa_react + gamma_diss) - (kappa_react - gamma_diss) = 2 * gamma_diss := by
    calc (kappa_react + gamma_diss) - (kappa_react - gamma_diss)
      _ = (kappa_react - kappa_react) + (gamma_diss - (-gamma_diss)) := by
          rw [sub_eq_add_neg kappa_react gamma_diss,
              ← sub_add_sub_comm kappa_react kappa_react gamma_diss (-gamma_diss)]
      _ = gamma_diss + gamma_diss := by
          rw [sub_self, zero_add, sub_eq_add_neg gamma_diss (-gamma_diss), neg_neg]
      _ = 2 * gamma_diss := by
          show gamma_diss + gamma_diss = (1 + 1) * gamma_diss
          rw [add_mul, one_mul]
  have hAnom : G1 = 0 → G2 = 0 →
      m155_manleyRoweFluxSum M a1 a2 = (2 * gamma_diss) * (a1 * a2) := by
    intro hG1 hG2
    have hLossless :=
      (m155_non_hermitian_parametric_mixer_manley_rowe_breaking M a1 a2 hw1 hw2).1 hG1 hG2
    unfold M m155_varactorConductanceMixer at hLossless
    rw [hDiff2] at hLossless
    exact hLossless
  have hUniK12 : M_uni.kappa12 = 0 := by
    show kappa_react + (-kappa_react) = 0
    exact add_neg_cancel kappa_react
  have hUniK21 : M_uni.kappa21 = 2 * kappa_react := by
    show kappa_react - (-kappa_react) = 2 * kappa_react
    rw [sub_eq_add_neg, neg_neg]
    show kappa_react + kappa_react = (1 + 1) * kappa_react
    rw [add_mul, one_mul]
  have hUniProps : kappa_react ≠ 0 →
      M_uni.kappa12 = 0 ∧
      M_uni.kappa21 = 2 * kappa_react ∧
      M_uni.kappa21 ≠ 0 ∧
      m155_mixerPortPower1 M_uni a1 a2 = w1 * (G1 * sq a1) ∧
      m155_mixerPortPower1 M_uni a1 a2 = m155_mixerPortPower1 M_uni a1 a2_alt := by
    intro hKne
    have hK21ne : M_uni.kappa21 ≠ 0 := by
      rw [hUniK21]
      exact mul_ne_zero two_ne_zero hKne
    have hP1 : m155_mixerPortPower1 M_uni a1 a2 = w1 * (G1 * sq a1) := by
      unfold M_uni m155_varactorConductanceMixer m155_mixerPortPower1
      rw [add_neg_cancel, zero_mul, add_zero]
    have hP1alt : m155_mixerPortPower1 M_uni a1 a2_alt = w1 * (G1 * sq a1) := by
      unfold M_uni m155_varactorConductanceMixer m155_mixerPortPower1
      rw [add_neg_cancel, zero_mul, add_zero]
    exact ⟨hUniK12, hUniK21, hK21ne, hP1, hP1.trans hP1alt.symm⟩
  have hUniGain : kappa_react ≠ 0 → (0 : F) < G2 → a2 ≠ 0 →
      m155_mixerPortPower2 M_uni a1 a2 = 0 →
      a2 = ((2 * kappa_react) / G2) * a1 := by
    intro _ hG2 ha2 hP2_0
    unfold m155_mixerPortPower2 at hP2_0
    have hInner : M_uni.G2 * sq a2 - M_uni.kappa21 * (a1 * a2) = 0 :=
      m155_eq_zero_of_mul_left (ne_of_gt hw2) hP2_0
    have hEqProd : G2 * sq a2 = (2 * kappa_react) * (a1 * a2) := by
      have h1 : M_uni.G2 * sq a2 = M_uni.kappa21 * (a1 * a2) := sub_eq_zero_iff.mp hInner
      rw [hUniK21] at h1
      exact h1
    have hCancelA2 : G2 * a2 = (2 * kappa_react) * a1 := by
      apply eq_of_mul_right_cancel ha2
      unfold sq at hEqProd
      rw [mul_assoc G2 a2 a2, mul_assoc (2 * kappa_react) a1 a2]
      exact hEqProd
    have hDiv : a2 = ((2 * kappa_react) * a1) / G2 :=
      (eq_div_iff_mul_eq (ne_of_gt hG2)).mpr hCancelA2
    rw [hDiv, ← m155_div_mul_eq_mul_div]
  exact ⟨hAnom, hUniProps, hUniGain⟩

-- ============================================================================
-- PUBLIC THEOREM 13: 2D QUADRATURE / SYNTHETIC-GAUGE PUMP-PHASE MANLEY-ROWE
-- BREAKING (`|k_12| = |k_21|` WITH BROKEN CONJUGATE PHASE `k_12Y + k_21Y ≠ 0`)
-- ============================================================================

/-- **Theorem M155.13 (`m155_quadrature_2d_non_hermitian_manley_rowe_anomaly`)**:
    For general 2D quadrature phasors `(a1X, a1Y)`, `(a2X, a2Y)` and complex couplings
    `k12 = (k12X, k12Y)`, `k21 = (k21X, k21Y)` (`0 < w1, w2`):
    1. **Exact 2D Quadrature Manley-Rowe Anomaly**:
       `P1_2d / w1 + P2_2d / w2 = (G1 * (a1X² + a1Y²) + G2 * (a2X² + a2Y²)) + ((k12X - k21X) * (a1X * a2X + a1Y * a2Y) - (k12Y + k21Y) * (a1X * a2Y - a1Y * a2X))`,
    2. **Complex Conjugate Hermitian Conservation**: when `G1 = G2 = 0`, `k21X = k12X`, and
       `k21Y = -k12Y` (`k21 = conj(k12)`), `P1_2d / w1 + P2_2d / w2 = 0` for ALL 2D phasors,
    3. **Pure Synthetic-Gauge / Peierls Phase Manley-Rowe Breaking**: when `G1 = G2 = 0` and
       `k12 = (0, κ)`, `k21 = (0, κ)` (`κ ≠ 0` — equal coupling magnitudes `|k12|² = |k21|² = κ²`
       but non-conjugate pump phase!), Manley-Rowe **strictly breaks** on 90°-quadrature modes
       `(a1, 0)` and `(0, a2)` (`a1 ≠ 0, a2 ≠ 0`) with `P1_2d / w1 + P2_2d / w2 = -(2 * κ * (a1 * a2)) ≠ 0`! -/
theorem m155_quadrature_2d_non_hermitian_manley_rowe_anomaly
    {F : Type u} [OrderedField F]
    {w1 w2 G1 G2 k12X k12Y k21X k21Y a1X a1Y a2X a2Y kappa a1 a2 : F}
    (hw1 : (0 : F) < w1) (hw2 : (0 : F) < w2) :
    (m155_quadMixerPower1 w1 G1 k12X k12Y a1X a1Y a2X a2Y / w1 +
     m155_quadMixerPower2 w2 G2 k21X k21Y a1X a1Y a2X a2Y / w2 =
      (G1 * (sq a1X + sq a1Y) + G2 * (sq a2X + sq a2Y)) +
      ((k12X - k21X) * (a1X * a2X + a1Y * a2Y) -
       (k12Y + k21Y) * (a1X * a2Y - a1Y * a2X))) ∧
    (G1 = 0 → G2 = 0 → k21X = k12X → k21Y = -k12Y →
      m155_quadMixerPower1 w1 G1 k12X k12Y a1X a1Y a2X a2Y / w1 +
      m155_quadMixerPower2 w2 G2 k21X k21Y a1X a1Y a2X a2Y / w2 = 0) ∧
    (kappa ≠ 0 → a1 ≠ 0 → a2 ≠ 0 →
      (sq (0 : F) + sq kappa = sq (0 : F) + sq kappa) ∧
      m155_quadMixerPower1 w1 0 0 kappa a1 0 0 a2 / w1 +
      m155_quadMixerPower2 w2 0 0 kappa a1 0 0 a2 / w2 =
        -((2 * kappa) * (a1 * a2)) ∧
      m155_quadMixerPower1 w1 0 0 kappa a1 0 0 a2 / w1 +
      m155_quadMixerPower2 w2 0 0 kappa a1 0 0 a2 / w2 ≠ 0) := by
  have hw1ne : w1 ≠ 0 := ne_of_gt hw1
  have hw2ne : w2 ≠ 0 := ne_of_gt hw2
  have hGen :
      ∀ (g1 g2 x12 y12 x21 y21 u1 v1 u2 v2 : F),
        m155_quadMixerPower1 w1 g1 x12 y12 u1 v1 u2 v2 / w1 +
        m155_quadMixerPower2 w2 g2 x21 y21 u1 v1 u2 v2 / w2 =
          (g1 * (sq u1 + sq v1) + g2 * (sq u2 + sq v2)) +
          ((x12 - x21) * (u1 * u2 + v1 * v2) -
           (y12 + y21) * (u1 * v2 - v1 * u2)) := by
    intro g1 g2 x12 y12 x21 y21 u1 v1 u2 v2
    unfold m155_quadMixerPower1 m155_quadMixerPower2
    rw [m155_cancel_left_mul_div _ hw1ne, m155_cancel_left_mul_div _ hw2ne]
    let D1 : F := g1 * (sq u1 + sq v1)
    let D2 : F := g2 * (sq u2 + sq v2)
    let Rz : F := u1 * u2 + v1 * v2
    let Iz : F := u1 * v2 - v1 * u2
    show (D1 + (x12 * Rz - y12 * Iz)) + (D2 - (x21 * Rz + y21 * Iz)) =
         (D1 + D2) + ((x12 - x21) * Rz - (y12 + y21) * Iz)
    calc (D1 + (x12 * Rz - y12 * Iz)) + (D2 - (x21 * Rz + y21 * Iz))
      _ = (D1 + D2) + ((x12 * Rz - y12 * Iz) + (-(x21 * Rz + y21 * Iz))) := by
          rw [sub_eq_add_neg D2 (x21 * Rz + y21 * Iz), add_add_add_comm]
      _ = (D1 + D2) + ((x12 * Rz + (-(x21 * Rz))) + ((-(y12 * Iz)) + (-(y21 * Iz)))) := by
          rw [sub_eq_add_neg (x12 * Rz) (y12 * Iz), neg_add (x21 * Rz) (y21 * Iz),
              add_add_add_comm (x12 * Rz) (-(y12 * Iz)) (-(x21 * Rz)) (-(y21 * Iz))]
      _ = (D1 + D2) + ((x12 - x21) * Rz - (y12 + y21) * Iz) := by
          rw [← sub_eq_add_neg (x12 * Rz) (x21 * Rz), ← sub_mul x12 x21 Rz,
              ← neg_add (y12 * Iz) (y21 * Iz), ← add_mul y12 y21 Iz,
              ← sub_eq_add_neg ((x12 - x21) * Rz) ((y12 + y21) * Iz)]
  have hMain := hGen G1 G2 k12X k12Y k21X k21Y a1X a1Y a2X a2Y
  have hConj : G1 = 0 → G2 = 0 → k21X = k12X → k21Y = -k12Y →
      m155_quadMixerPower1 w1 G1 k12X k12Y a1X a1Y a2X a2Y / w1 +
      m155_quadMixerPower2 w2 G2 k21X k21Y a1X a1Y a2X a2Y / w2 = 0 := by
    intro hG1 hG2 hx hy
    rw [hMain, hG1, hG2, hx, hy, zero_mul, zero_mul, add_zero, zero_add,
        sub_self, zero_mul, add_neg_cancel, zero_mul, sub_self]
  have hPeierls : kappa ≠ 0 → a1 ≠ 0 → a2 ≠ 0 →
      (sq (0 : F) + sq kappa = sq (0 : F) + sq kappa) ∧
      m155_quadMixerPower1 w1 0 0 kappa a1 0 0 a2 / w1 +
      m155_quadMixerPower2 w2 0 0 kappa a1 0 0 a2 / w2 =
        -((2 * kappa) * (a1 * a2)) ∧
      m155_quadMixerPower1 w1 0 0 kappa a1 0 0 a2 / w1 +
      m155_quadMixerPower2 w2 0 0 kappa a1 0 0 a2 / w2 ≠ 0 := by
    intro hKne ha1 ha2
    have h2k : kappa + kappa = 2 * kappa := by
      show kappa + kappa = (1 + 1) * kappa
      rw [add_mul, one_mul]
    have hVal :
        m155_quadMixerPower1 w1 0 0 kappa a1 0 0 a2 / w1 +
        m155_quadMixerPower2 w2 0 0 kappa a1 0 0 a2 / w2 =
          -((2 * kappa) * (a1 * a2)) := by
      rw [hGen 0 0 0 kappa 0 kappa a1 0 0 a2,
          zero_mul, zero_mul, add_zero, zero_add,
          sub_self, zero_mul, zero_mul, sub_zero, h2k,
          sub_eq_add_neg 0 ((2 * kappa) * (a1 * a2)), zero_add]
    have hProdNe : (2 * kappa) * (a1 * a2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hKne) (mul_ne_zero ha1 ha2)
    have hNe0 :
        m155_quadMixerPower1 w1 0 0 kappa a1 0 0 a2 / w1 +
        m155_quadMixerPower2 w2 0 0 kappa a1 0 0 a2 / w2 ≠ 0 := by
      rw [hVal]
      intro hNeg0
      exact hProdNe (eq_zero_of_neg_eq_zero hNeg0)
    exact ⟨rfl, hVal, hNe0⟩
  exact ⟨hMain, hConj, hPeierls⟩

-- ============================================================================
-- PUBLIC THEOREM 14: SPACETIME-MODULATED TRANSMISSION-LINE TEMPORAL JUMP —
-- MATCHED ACTION INVARIANCE VS. UNMATCHED TEMPORAL-REFLECTION PAIR CREATION
-- ============================================================================

/-- **Theorem M155.14 (`m155_spacetime_transmission_line_temporal_jump_energy_and_action`)**:
    Consider a travelling-wave LC transmission-line cell `(C_0, L_0)` (`0 < C_0, L_0, α, ω_0`)
    at continuous state `(q, ψ)` with initial cell energy `E_0 = E_LC(q, C_0, ψ, L_0)`:
    1. **Impedance-Matched Dual `C & L` Temporal Jump** (`C_1 = C_0 / α`, `L_1 = L_0 / α`, `ω_1 = α * ω_0`):
       - Wave impedance squared is invariant (`L_1 / C_1 = L_0 / C_0`),
       - Energy scales linearly with frequency (`E_1 = α * E_0`, strictly breaking Noether energy
         conservation for `1 < α` and `0 < E_0`),
       - **Wave-Action (Photon Number) is Conserved**: `E_1 / ω_1 = E_0 / ω_0`!
    2. **Unmatched Varactor-Only Temporal Jump** (`C_1 = C_0 / sq α`, `L_1 = L_0`, `ω_1 = α * ω_0`)
       on an equipartitioned travelling-wave cell (`E_cap(q, C_0) = E_ind(ψ, L_0)`, `0 < E_0`):
       - Post-jump energy: `E_1 = ((sq α + 1) / 2) * E_0`,
       - **Temporal-Reflection Wave-Action (Dynamical Casimir) Creation Identity**:
         `E_1 / ω_1 - E_0 / ω_0 = (sq (α - 1) / (2 * α)) * (E_0 / ω_0)`,
         which is **strictly positive (`> 0`) for EVERY `α ≠ 1`** (both compression & expansion)! -/
theorem m155_spacetime_transmission_line_temporal_jump_energy_and_action
    {F : Type u} [OrderedField F]
    {q psi C0 L0 alpha w0 : F}
    (hC0 : (0 : F) < C0) (hL0 : (0 : F) < L0)
    (hAlpha : (0 : F) < alpha) (hw0 : (0 : F) < w0) :
    let E0 : F := m155_lcTotalEnergy q C0 psi L0
    let E_matched : F := m155_lcTotalEnergy q (C0 / alpha) psi (L0 / alpha)
    let E_unmatched : F := m155_lcTotalEnergy q (C0 / sq alpha) psi L0
    let w1 : F := alpha * w0
    ((L0 / alpha) / (C0 / alpha) = L0 / C0 ∧
     E_matched = alpha * E0 ∧
     E_matched / w1 = E0 / w0 ∧
     ((1 : F) < alpha → (0 : F) < E0 → E0 < E_matched)) ∧
    (m155_capEnergyFromCharge q C0 = m155_indEnergyFromFlux psi L0 →
      E_unmatched = ((sq alpha + 1) / 2) * E0 ∧
      E_unmatched / w1 - E0 / w0 = (sq (alpha - 1) / (2 * alpha)) * (E0 / w0) ∧
      (alpha ≠ 1 → (0 : F) < E0 → (0 : F) < E_unmatched / w1 - E0 / w0)) := by
  intro E0 E_matched E_unmatched w1
  have hC0ne : C0 ≠ 0 := ne_of_gt hC0
  have hL0ne : L0 ≠ 0 := ne_of_gt hL0
  have hAne : alpha ≠ 0 := ne_of_gt hAlpha
  have hw0ne : w0 ≠ 0 := ne_of_gt hw0
  have hSqAne : sq alpha ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hAne)
  have hScaleDiv : ∀ (x M s : F), M ≠ 0 → s ≠ 0 →
      sq x / (2 * (M / s)) = s * (sq x / (2 * M)) := by
    intro x M s hM hs
    calc sq x / (2 * (M / s))
      _ = sq x / ((2 * M) / s) := by rw [m155_mul_div_assoc 2 M s]
      _ = (sq x * s) / (2 * M) := m155_div_div_eq_mul_div (sq x) (mul_ne_zero two_ne_zero hM) hs
      _ = (s * sq x) / (2 * M) := by rw [mul_comm (sq x) s]
      _ = s * (sq x / (2 * M)) := m155_mul_div_assoc s (sq x) (2 * M)
  have hZinv : (L0 / alpha) / (C0 / alpha) = L0 / C0 := by
    have hCdivNe : C0 / alpha ≠ 0 := m155_div_ne_zero hC0ne hAne
    apply Eq.symm
    apply (eq_div_iff_mul_eq hCdivNe).mpr
    rw [m155_div_mul_div C0 L0 hAne hC0ne, mul_comm C0 L0,
        ← m155_div_mul_div L0 C0 hAne hC0ne, m155_div_self hC0ne, mul_one]
  have hEmatch : E_matched = alpha * E0 := by
    unfold E_matched E0 m155_lcTotalEnergy m155_capEnergyFromCharge m155_indEnergyFromFlux
    rw [hScaleDiv q C0 alpha hC0ne hAne, hScaleDiv psi L0 alpha hL0ne hAne, ← mul_add]
  have hActMatch : E_matched / w1 = E0 / w0 := by
    unfold w1
    rw [hEmatch, ← m155_div_mul_div alpha E0 hAne hw0ne, m155_div_self hAne, one_mul]
  have hEmatchGt : (1 : F) < alpha → (0 : F) < E0 → E0 < E_matched := by
    intro hAgt1 hE0pos
    rw [hEmatch]
    have hm := mul_lt_mul_of_pos_right hAgt1 hE0pos
    rw [one_mul] at hm
    exact hm
  constructor
  · exact ⟨hZinv, hEmatch, hActMatch, hEmatchGt⟩
  · intro hEquip
    have hE0_twice : E0 = 2 * m155_capEnergyFromCharge q C0 := by
      unfold E0 m155_lcTotalEnergy
      rw [← hEquip]
      show m155_capEnergyFromCharge q C0 + m155_capEnergyFromCharge q C0 =
           (1 + 1) * m155_capEnergyFromCharge q C0
      rw [add_mul, one_mul]
    have hCapHalf : m155_capEnergyFromCharge q C0 = E0 / 2 := by
      apply (eq_div_iff_mul_eq two_ne_zero).mpr
      exact hE0_twice.symm
    have hEunmatch : E_unmatched = ((sq alpha + 1) / 2) * E0 := by
      unfold E_unmatched m155_lcTotalEnergy
      have hCap1 : m155_capEnergyFromCharge q (C0 / sq alpha) =
          sq alpha * m155_capEnergyFromCharge q C0 := by
        unfold m155_capEnergyFromCharge
        exact hScaleDiv q C0 (sq alpha) hC0ne hSqAne
      have hFactor :
          sq alpha * m155_capEnergyFromCharge q C0 + m155_capEnergyFromCharge q C0 =
            (sq alpha + 1) * m155_capEnergyFromCharge q C0 := by
        apply Eq.symm
        rw [add_mul, one_mul]
      rw [hCap1, ← hEquip, hFactor, hCapHalf,
          ← m155_mul_div_assoc (sq alpha + 1) E0 2,
          ← m155_div_mul_eq_mul_div (sq alpha + 1) 2 E0]
    have hSqMinus1 : sq (alpha - 1) = (sq alpha + 1) - 2 * alpha := by
      unfold sq
      have h2a : (2 : F) * alpha = alpha + alpha := by
        show (1 + 1) * alpha = alpha + alpha
        rw [add_mul, one_mul]
      calc (alpha - 1) * (alpha - 1)
        _ = (alpha - 1) * alpha - (alpha - 1) * 1 := mul_sub (alpha - 1) alpha 1
        _ = (alpha * alpha - 1 * alpha) - (alpha - 1) := by rw [sub_mul, mul_one]
        _ = (alpha * alpha - alpha) + (1 - alpha) := by
            rw [one_mul, sub_eq_add_neg (alpha * alpha - alpha) (alpha - 1), neg_sub]
        _ = (alpha * alpha + 1) - (alpha + alpha) :=
            sub_add_sub_comm (alpha * alpha) alpha 1 alpha
        _ = (alpha * alpha + 1) - 2 * alpha := by rw [h2a]
    have hActUnmatch :
        E_unmatched / w1 - E0 / w0 = (sq (alpha - 1) / (2 * alpha)) * (E0 / w0) := by
      unfold w1
      rw [hEunmatch, ← m155_div_mul_div ((sq alpha + 1) / 2) E0 hAne hw0ne,
          m155_div_div_eq_div_mul (sq alpha + 1) two_ne_zero hAne]
      calc ((sq alpha + 1) / (2 * alpha)) * (E0 / w0) - E0 / w0
        _ = ((sq alpha + 1) / (2 * alpha)) * (E0 / w0) - 1 * (E0 / w0) := by
            rw [one_mul]
        _ = ((sq alpha + 1) / (2 * alpha) - (2 * alpha) / (2 * alpha)) * (E0 / w0) := by
            rw [m155_div_self (mul_ne_zero two_ne_zero hAne), sub_mul]
        _ = (((sq alpha + 1) - 2 * alpha) / (2 * alpha)) * (E0 / w0) := by
            rw [← m155_sub_div]
        _ = (sq (alpha - 1) / (2 * alpha)) * (E0 / w0) := by rw [hSqMinus1]
    have hActPos : alpha ≠ 1 → (0 : F) < E0 → (0 : F) < E_unmatched / w1 - E0 / w0 := by
      intro hAne1 hE0pos
      rw [hActUnmatch]
      have hSubNe : alpha - 1 ≠ 0 := fun h0 => hAne1 (sub_eq_zero_iff.mp h0)
      exact OrderedField.mul_pos
        (div_pos (sq_pos_of_ne_zero hSubNe) (OrderedField.mul_pos two_pos hAlpha))
        (div_pos hE0pos hw0)
    exact ⟨hEunmatch, hActUnmatch, hActPos⟩

-- ============================================================================
-- PUBLIC THEOREM 15: RATIONAL MASTER WITNESS (`16x` 4-CYCLE VARACTOR GAIN,
-- `5x` FLUX COMPRESSION, UNIDIRECTIONAL MANLEY-ROWE BREAKING & CASIMIR JUMP)
-- ============================================================================

/-- **Theorem M155.15 (`m155_varactor_jpa_manley_rowe_breaking_master_witness`)**:
    End-to-end constructive rational witness over any `OrderedField F` verifying:
    1. **Varactor Elastance Pull**: `C_high = 4 → C_low = 2` at isolated charge `q_0 = 4` jumps
       energy `E_0 = 2 → E_1 = 4` (`ΔE = 2 > 0`, ratio `ρ = 2`),
    2. **4-Cycle Exponential Parametric LC Gain (`16x`)**: after `K = 4` lossless pump cycles,
       `E_4 = m155_pumpCycleEnergy 4 2 2 4 = 32` (`E_4 / E_0 = 16`) with exact cumulative
       mechanical/elastance pump work `W_pump_4 = E_4 - E_0 = 30`,
    3. **Flux-Compression / SQUID `5x` Magnetic Gain**: `L_0 = 5 → L_1 = 1` at trapped flux
       `ψ = 10` jumps magnetic energy `10 → 50` (`50 / 10 = 5`, `ΔE_mag = 40 > 0`),
    4. **Non-Hermitian Varactor-Conductance Mixer Breaking Manley-Rowe**: at `w_1 = 2, w_2 = 6`
       with `κ_react = 3, γ_diss = -3` (`κ_12 = 0, κ_21 = 6`):
       - Lossless-port Manley-Rowe anomaly at `(a_1 = 2, a_2 = 5)` is `P_1 / w_1 + P_2 / w_2 = -60 ≠ 0`
         with `P_1 = 0` (zero reverse pump back-action!),
       - Loaded isolator (`G_1 = 1, G_2 = 4`, `a_1 = 2`, `P_2 = 0`) achieves unidirectional
         upconverted idler `a_2 = 3` while `P_1 = 8` regardless of `a_2`,
    5. **Spacetime Transmission-Line Temporal Jump (`α = 3`)**: for `E_0 = 4, ω_0 = 2`,
       matched jump gives `E_1 = 12, E_1 / ω_1 = 2 = E_0 / ω_0`, while unmatched varactor jump
       gives `E_1 = 20` and strictly positive wave-action creation `E_1 / ω_1 - E_0 / ω_0 = 4 / 3 > 0`! -/
theorem m155_varactor_jpa_manley_rowe_breaking_master_witness {F : Type u} [OrderedField F] :
    let C_high : F := m155_natF 4
    let C_low  : F := m155_natF 2
    let q0     : F := m155_natF 4
    let L0     : F := m155_natF 5
    let L1     : F := m155_natF 1
    let psi0   : F := m155_natF 10
    let M_lossless : m155_ParametricMixer2Port F :=
      m155_varactorConductanceMixer
        (m155_natF 2) (m155_natF 6) (0 : F) (0 : F) (m155_natF 3) (-(m155_natF 3 : F))
    let M_loaded : m155_ParametricMixer2Port F :=
      m155_varactorConductanceMixer
        (m155_natF 2) (m155_natF 6) (m155_natF 1) (m155_natF 4) (m155_natF 3) (-(m155_natF 3 : F))
    m155_capEnergyFromCharge q0 C_high = m155_natF 2 ∧
    m155_capEnergyFromCharge q0 C_low = m155_natF 4 ∧
    m155_elastancePumpRatio C_high C_low = m155_natF 2 ∧
    m155_pumpCycleEnergy C_high C_low (m155_natF 2) 4 = m155_natF 32 ∧
    m155_pumpCycleEnergy C_high C_low (m155_natF 2) 4 / m155_natF 2 = m155_natF 16 ∧
    m155_pumpCycleEnergy C_high C_low (m155_natF 2) 4 - m155_natF 2 = m155_natF 30 ∧
    m155_indEnergyFromFlux psi0 L0 = m155_natF 10 ∧
    m155_indEnergyFromFlux psi0 L1 = m155_natF 50 ∧
    m155_indEnergyFromFlux psi0 L1 / m155_indEnergyFromFlux psi0 L0 = m155_natF 5 ∧
    M_lossless.kappa12 = 0 ∧
    M_lossless.kappa21 = m155_natF 6 ∧
    m155_mixerPortPower1 M_lossless (m155_natF 2) (m155_natF 5) = 0 ∧
    m155_manleyRoweFluxSum M_lossless (m155_natF 2) (m155_natF 5) = -(m155_natF 60) ∧
    m155_manleyRoweFluxSum M_lossless (m155_natF 2) (m155_natF 5) ≠ 0 ∧
    m155_mixerPortPower2 M_loaded (m155_natF 2) (m155_natF 3) = 0 ∧
    m155_mixerPortPower1 M_loaded (m155_natF 2) (m155_natF 3) = m155_natF 8 ∧
    m155_mixerPortPower1 M_loaded (m155_natF 2) (m155_natF 100) = m155_natF 8 ∧
    (((sq (m155_natF 3 : F) + 1) / 2) * m155_natF 4 = m155_natF 20 ∧
     (sq ((m155_natF 3 : F) - 1) / (2 * m155_natF 3)) * (m155_natF 4 / m155_natF 2) =
       m155_natF 4 / m155_natF 3 ∧
     (0 : F) < m155_natF 4 / m155_natF 3) := by
  intro C_high C_low q0 L0 L1 psi0 M_lossless M_loaded
  have h1_eq : (m155_natF 1 : F) = 1 := by
    have h : (m155_natF 1 : F) = 0 + 1 := rfl
    rw [h, zero_add]
  have h2_eq : (2 : F) = m155_natF 2 := by
    have h : (m155_natF 2 : F) = (0 + 1) + 1 := rfl
    rw [h, zero_add]
    exact rfl
  have hPos : ∀ (k : Nat), (0 : F) < m155_natF (Nat.succ k) := m155_natF_succ_pos
  have hNe : ∀ (k : Nat), (m155_natF (Nat.succ k) : F) ≠ 0 :=
    fun k => ne_of_gt (hPos k)
  have hDivNat : ∀ (a b c : Nat), a = c * Nat.succ b →
      (m155_natF a : F) / m155_natF (Nat.succ b) = m155_natF c := by
    intro a b c habc
    apply Eq.symm
    apply (eq_div_iff_mul_eq (hNe b)).mpr
    rw [mul_comm, ← m155_natF_mul c (Nat.succ b), ← habc]
  have hCapHigh : m155_capEnergyFromCharge q0 C_high = m155_natF 2 := by
    unfold m155_capEnergyFromCharge sq q0 C_high
    rw [h2_eq, ← m155_natF_mul 4 4, ← m155_natF_mul 2 4]
    exact hDivNat 16 7 2 rfl
  have hCapLow : m155_capEnergyFromCharge q0 C_low = m155_natF 4 := by
    unfold m155_capEnergyFromCharge sq q0 C_low
    rw [h2_eq, ← m155_natF_mul 4 4, ← m155_natF_mul 2 2]
    exact hDivNat 16 3 4 rfl
  have hRho : m155_elastancePumpRatio C_high C_low = m155_natF 2 := by
    unfold m155_elastancePumpRatio C_high C_low
    exact hDivNat 4 1 2 rfl
  have hPow2_4 : m155_powF (m155_natF 2 : F) 4 = m155_natF 16 := by
    show (m155_natF 2 : F) * (m155_natF 2 * (m155_natF 2 * (m155_natF 2 * 1))) = m155_natF 16
    rw [mul_one, ← m155_natF_mul 2 2, ← m155_natF_mul 2 4, ← m155_natF_mul 2 8]
  have hPump4 : m155_pumpCycleEnergy C_high C_low (m155_natF 2) 4 = m155_natF 32 := by
    unfold m155_pumpCycleEnergy
    rw [hRho, hPow2_4, ← m155_natF_mul 16 2]
  have hGain16 :
      m155_pumpCycleEnergy C_high C_low (m155_natF 2) 4 / m155_natF 2 = m155_natF 16 := by
    rw [hPump4]
    exact hDivNat 32 1 16 rfl
  have hWork30 :
      m155_pumpCycleEnergy C_high C_low (m155_natF 2) 4 - m155_natF 2 = m155_natF 30 := by
    rw [hPump4]
    have h32 : (m155_natF 32 : F) = m155_natF 30 + m155_natF 2 := m155_natF_add 30 2
    rw [h32, add_sub_cancel]
  have hInd0 : m155_indEnergyFromFlux psi0 L0 = m155_natF 10 := by
    unfold m155_indEnergyFromFlux sq psi0 L0
    rw [h2_eq, ← m155_natF_mul 10 10, ← m155_natF_mul 2 5]
    exact hDivNat 100 9 10 rfl
  have hInd1 : m155_indEnergyFromFlux psi0 L1 = m155_natF 50 := by
    unfold m155_indEnergyFromFlux sq psi0 L1
    rw [h2_eq, ← m155_natF_mul 10 10, ← m155_natF_mul 2 1]
    exact hDivNat 100 1 50 rfl
  have hIndGain5 :
      m155_indEnergyFromFlux psi0 L1 / m155_indEnergyFromFlux psi0 L0 = m155_natF 5 := by
    rw [hInd1, hInd0]
    exact hDivNat 50 9 5 rfl
  have hK12_0 : M_lossless.kappa12 = 0 := by
    show (m155_natF 3 : F) + (-(m155_natF 3 : F)) = 0
    exact add_neg_cancel (m155_natF 3)
  have hK21_6 : M_lossless.kappa21 = m155_natF 6 := by
    show (m155_natF 3 : F) - (-(m155_natF 3 : F)) = m155_natF 6
    rw [sub_eq_add_neg, neg_neg, ← m155_natF_add 3 3]
  have hP1_0 : m155_mixerPortPower1 M_lossless (m155_natF 2) (m155_natF 5) = 0 := by
    unfold M_lossless m155_varactorConductanceMixer m155_mixerPortPower1
    rw [add_neg_cancel, zero_mul, zero_mul, add_zero, mul_zero]
  have hMR_neg60 :
      m155_manleyRoweFluxSum M_lossless (m155_natF 2) (m155_natF 5) = -(m155_natF 60) := by
    have hAnom :=
      (m155_non_hermitian_parametric_mixer_manley_rowe_breaking M_lossless
        (m155_natF 2) (m155_natF 5) (hPos 1) (hPos 5)).1 rfl rfl
    rw [hAnom, hK12_0, hK21_6, sub_eq_add_neg 0 (m155_natF 6), zero_add,
        neg_mul, ← m155_natF_mul 2 5, ← m155_natF_mul 6 10]
  have hMR_ne0 : m155_manleyRoweFluxSum M_lossless (m155_natF 2) (m155_natF 5) ≠ 0 := by
    rw [hMR_neg60]
    intro h0
    exact hNe 59 (eq_zero_of_neg_eq_zero h0)
  have hLoadP2_0 : m155_mixerPortPower2 M_loaded (m155_natF 2) (m155_natF 3) = 0 := by
    unfold M_loaded m155_varactorConductanceMixer m155_mixerPortPower2 sq
    rw [sub_eq_add_neg (m155_natF 3) (-(m155_natF 3 : F)), neg_neg,
        ← m155_natF_add 3 3, ← m155_natF_mul 3 3, ← m155_natF_mul 4 9,
        ← m155_natF_mul 2 3, ← m155_natF_mul 6 6, sub_self, mul_zero]
  have hLoadP1_3 : m155_mixerPortPower1 M_loaded (m155_natF 2) (m155_natF 3) = m155_natF 8 := by
    unfold M_loaded m155_varactorConductanceMixer m155_mixerPortPower1 sq
    rw [add_neg_cancel, zero_mul, add_zero,
        ← m155_natF_mul 2 2, ← m155_natF_mul 1 4, ← m155_natF_mul 2 4]
  have hLoadP1_100 :
      m155_mixerPortPower1 M_loaded (m155_natF 2) (m155_natF 100) = m155_natF 8 := by
    unfold M_loaded m155_varactorConductanceMixer m155_mixerPortPower1 sq
    rw [add_neg_cancel, zero_mul, add_zero,
        ← m155_natF_mul 2 2, ← m155_natF_mul 1 4, ← m155_natF_mul 2 4]
  have hTL_E20 : ((sq (m155_natF 3 : F) + 1) / 2) * m155_natF 4 = m155_natF 20 := by
    unfold sq
    rw [← m155_natF_mul 3 3, ← h1_eq, ← m155_natF_add 9 1, h2_eq,
        hDivNat 10 1 5 rfl, ← m155_natF_mul 5 4]
  have h3m1 : (m155_natF 3 : F) - 1 = m155_natF 2 := by
    have h3 : (m155_natF 3 : F) = m155_natF 2 + 1 := rfl
    rw [h3, add_sub_cancel]
  have hTL_Act :
      (sq ((m155_natF 3 : F) - 1) / (2 * m155_natF 3)) * (m155_natF 4 / m155_natF 2) =
        m155_natF 4 / m155_natF 3 := by
    rw [h3m1, hDivNat 4 1 2 rfl]
    unfold sq
    rw [← m155_natF_mul 2 2, h2_eq, ← m155_natF_mul 2 3,
        m155_div_mul_eq_mul_div (m155_natF 4) (m155_natF 6) (m155_natF 2),
        ← m155_natF_mul 4 2]
    apply (m155_div_eq_div_iff (hNe 5) (hNe 2)).mpr
    rw [← m155_natF_mul 8 3, ← m155_natF_mul 4 6]
  have hTL_Pos : (0 : F) < m155_natF 4 / m155_natF 3 := div_pos (hPos 3) (hPos 2)
  exact ⟨hCapHigh, hCapLow, hRho, hPump4, hGain16, hWork30, hInd0, hInd1, hIndGain5,
    hK12_0, hK21_6, hP1_0, hMR_neg60, hMR_ne0, hLoadP2_0, hLoadP1_3, hLoadP1_100,
    ⟨hTL_E20, hTL_Act, hTL_Pos⟩⟩

end M155ParametricNoetherAndManleyRoweBreakingModule
