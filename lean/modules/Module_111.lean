/-! ## Module 111: Cooper-Pair Quartet `cos(2φ)` Rhombus & `KITE` Topologies, Bifluxon `4e / 2Φ₀` Charge-Flux Duality, & Kerr-Cat Two-Photon Driven-Dissipative Parity Protection (`Init`-Only, Zero `Classical.choice`) -/

section CosTwoPhiQuartetRhombusKiteAndKerrCatParityProtectionModule

variable {F : Type u} [OrderedField F]

/-! ### Section 111.1: Foundational Algebraic, Parity, & Complex Coherent-Amplitude Primitives -/

/-- Standard single-branch SIS Josephson junction first-harmonic potential
    `U_1(cos φ) = -E_{J1} cos φ`, modeling coherent `2e` single-Cooper-pair tunneling. -/
def m111_sisFirstHarmonicPotential (E_J1 cos_phi : F) : F :=
  -E_J1 * cos_phi

/-- Single-arm potential of a two-harmonic Josephson / kinetic-inductance branch carrying
    first-harmonic (`2e`) coupling `E_J1` and elastic co-tunneling second-harmonic (`4e`)
    coupling `E_J2`: `U_arm = -E_{J1} cos(φ_arm) + E_{J2} cos(2 φ_arm)`. -/
def m111_rhombusArmPotential (E_J1 E_J2 cos_arm cos_2arm : F) : F :=
  -E_J1 * cos_arm + E_J2 * cos_2arm

/-- Total potential of a balanced two-arm Josephson rhombus / `KITE` element frustrated at exact
    half-flux quantum `Φ_ext = Φ_0 / 2`, where arm `A` carries phase `φ + π/2`
    (`cos(φ + π/2) = -sin φ`, `cos(2φ + π) = -cos(2φ)`) and arm `B` carries phase `φ - π/2`
    (`cos(φ - π/2) = +sin φ`, `cos(2φ - π) = -cos(2φ)`). -/
def m111_balancedRhombusHalfFluxPotential (E_J1 E_J2 sin_phi cos_2phi : F) : F :=
  m111_rhombusArmPotential E_J1 E_J2 (-sin_phi) (-cos_2phi) +
    m111_rhombusArmPotential E_J1 E_J2 sin_phi (-cos_2phi)

/-- Pure `π`-periodic Cooper-pair quartet potential `U_quartet(cos 2φ) = -2 E_{J2} cos(2φ)`. -/
def m111_pureQuartetPotential (E_J2 cos_2phi : F) : F :=
  -2 * E_J2 * cos_2phi

/-- Internal screening-phase variational energy of a balanced `2`-arm `KITE` loop with series
    arm kinetic inductance `L_arm > 0` and purely `1st`-harmonic SIS critical current `I_c` at
    half-flux frustration: `U_KITE(sin φ, δ) = (1 / (2 L_arm)) δ^2 - 2 I_c sin(φ) δ`. -/
def m111_kiteScreeningObjective (L_arm I_c sin_phi delta : F) : F :=
  (1 / (2 * L_arm)) * sq delta - 2 * I_c * sin_phi * delta

/-- Unique relaxed internal screening phase `δ_opt = 2 L_arm I_c sin φ` minimizing
    `m111_kiteScreeningObjective` at fixed external phase `φ`. -/
def m111_kiteOptimalScreeningPhase (L_arm I_c sin_phi : F) : F :=
  2 * L_arm * I_c * sin_phi

/-- Effective relaxed `KITE` potential `U_eff(sin φ) = -2 L_arm I_c^2 sin^2(φ)` obtained after
    adiabatic elimination of the internal screening phase `δ`. -/
def m111_kiteEffectivePotential (L_arm I_c sin_phi : F) : F :=
  -2 * L_arm * sq I_c * sq sin_phi

/-- Emergent `4e` Cooper-pair quartet Josephson energy `E_{J2,eff} = L_arm I_c^2` synthesized
    purely from series linear kinetic inductance `L_arm` and `1st`-harmonic SIS junctions `I_c`. -/
def m111_kiteEmergentQuartetEnergy (L_arm I_c : F) : F :=
  L_arm * sq I_c

/-- Structural parameters of an imperfect Josephson rhombus / `KITE` element with arm energies
    `(E_JA, E_JB)` and flux detuning `dPhi` from the half-flux sweet spot `Φ_0 / 2`. -/
structure m111_ImperfectRhombusParams (F : Type u) [OrderedField F] where
  E_JA : F
  E_JB : F
  dPhi : F

/-- Linearized residual `2π`-periodic first-harmonic potential of an asymmetric rhombus / `KITE`
    slightly detuned by `dPhi` around `Φ_0 / 2`, using `cos(φ + π/2 + dPhi/2) ≈ -sin φ - (dPhi/2) cos φ`
    and `cos(φ - π/2 - dPhi/2) ≈ +sin φ - (dPhi/2) cos φ`. -/
def m111_imperfectRhombusResidualFirstHarmonic
    (p : m111_ImperfectRhombusParams F) (sin_phi cos_phi : F) : F :=
  -p.E_JA * (-sin_phi - (p.dPhi / 2) * cos_phi) +
    (-p.E_JB * (sin_phi - (p.dPhi / 2) * cos_phi))

/-- Natural-number Fock/charge odd-parity indicator (`false` = even, `true` = odd). -/
def m111_natOddParity : Nat → Bool
  | 0 => false
  | n + 1 => Bool.not (m111_natOddParity n)

/-- Integer Cooper-pair number odd-parity indicator on a superconducting island (`n ∈ ℤ`). -/
def m111_intOddParity : Int → Bool
  | Int.ofNat n => m111_natOddParity n
  | Int.negSucc n => Bool.not (m111_natOddParity n)

/-- Constructive `+1` Cooper-pair shift (`n ↦ n + 1`, `2e` tunneling) on `ℤ`. -/
def m111_intStepPlusOne : Int → Int
  | Int.ofNat n => Int.ofNat (n + 1)
  | Int.negSucc 0 => Int.ofNat 0
  | Int.negSucc (n + 1) => Int.negSucc n

/-- Constructive `-1` Cooper-pair shift (`n ↦ n - 1`, `-2e` tunneling) on `ℤ`. -/
def m111_intStepMinusOne : Int → Int
  | Int.ofNat 0 => Int.negSucc 0
  | Int.ofNat (n + 1) => Int.ofNat n
  | Int.negSucc n => Int.negSucc (n + 1)

/-- Forward `4e` Cooper-pair quartet tunneling operator (`n ↦ n + 2`, driven by `e^{+i 2φ}`). -/
def m111_quartetTunnelPlus (n : Int) : Int :=
  m111_intStepPlusOne (m111_intStepPlusOne n)

/-- Backward `4e` Cooper-pair quartet tunneling operator (`n ↦ n - 2`, driven by `e^{-i 2φ}`). -/
def m111_quartetTunnelMinus (n : Int) : Int :=
  m111_intStepMinusOne (m111_intStepMinusOne n)

/-- Parity eigenvalue `(-1)^n ∈ {+1, -1} ⊂ F` associated with boolean oddness indicator `b`. -/
def m111_parityEigenvalue : Bool → F
  | true => -1
  | false => 1

/-- Island Cooper-pair parity observable `(-1)^n ∈ {+1, -1} ⊂ F` (`+1` on `|0_L⟩`, `-1` on `|1_L⟩`). -/
def m111_cooperPairParitySign (n : Int) : F :=
  m111_parityEigenvalue (m111_intOddParity n)

/-- Even-parity superselection sector projector weight `P_even(s) = (1 + s) / 2`. -/
def m111_evenParityProjector (s : F) : F :=
  (1 + s) / 2

/-- Odd-parity superselection sector projector weight `P_odd(s) = (1 - s) / 2`. -/
def m111_oddParityProjector (s : F) : F :=
  (1 - s) / 2

/-- Electrostatic Cooper-pair island charging energy `U_C(n, n_g) = 4 E_C (n - n_g)^2`. -/
def m111_islandChargingEnergy (E_C n n_g : F) : F :=
  4 * E_C * sq (n - n_g)

/-- Complex addition over `F × F` representing coherent phase-space amplitudes `(re, im)`. -/
def m111_cAdd (z1 z2 : F × F) : F × F :=
  (z1.1 + z2.1, z1.2 + z2.2)

/-- Complex negation `-z = (-re, -im)` over `F × F` (phase-space `π`-rotation / parity inversion). -/
def m111_cNeg (z : F × F) : F × F :=
  (-z.1, -z.2)

/-- Complex subtraction `z1 - z2` over `F × F`. -/
def m111_cSub (z1 z2 : F × F) : F × F :=
  (z1.1 - z2.1, z1.2 - z2.2)

/-- Real scalar multiplication `c · z = (c · re, c · im)` on `F × F`. -/
def m111_cScale (c : F) (z : F × F) : F × F :=
  (c * z.1, c * z.2)

/-- Complex multiplication `(x1 x2 - y1 y2, x1 y2 + y1 x2)` over `F × F`. -/
def m111_cMul (z1 z2 : F × F) : F × F :=
  (z1.1 * z2.1 - z1.2 * z2.2, z1.1 * z2.2 + z1.2 * z2.1)

/-- Complex square `z^2 = z * z` over `F × F`. -/
def m111_cSq (z : F × F) : F × F :=
  m111_cMul z z

/-- Squared complex modulus `|z|^2 = x^2 + y^2` over `F × F` (mean coherent photon number). -/
def m111_cNormSq (z : F × F) : F :=
  sq z.1 + sq z.2

/-- Rotating-frame factored Kerr-cat coherent expectation Hamiltonian
    `H_KC(z, α) = K |z^2 - α^2|^2` under Kerr nonlinearity `K` and two-photon pump `ϵ_2 = K α^2`. -/
def m111_kerrCatHamiltonian (K : F) (z alpha : F × F) : F :=
  K * m111_cNormSq (m111_cSub (m111_cSq z) (m111_cSq alpha))

/-- Protective autonomous Kerr-cat excitation energy gap `Δ_gap(K, a_0) = 4 K a_0^2`. -/
def m111_kerrCatGap (K a_0 : F) : F :=
  4 * K * sq a_0

/-- Engineered two-photon Lindblad jump amplitude `L_2(z) = κ_2 (z^2 - α^2)` over `F × F`. -/
def m111_twoPhotonJumpAmplitude (kappa_2 : F) (z alpha : F × F) : F × F :=
  m111_cScale kappa_2 (m111_cSub (m111_cSq z) (m111_cSq alpha))

/-- Distance-`3` concatenated linear repetition code logical error proxy
    `p_{L,biased} = 3 p_X + 3 p_Z^2` for a noise-biased cat qubit (`p_X ≪ p_Z`). -/
def m111_biasedRepetitionLogicalErrorD3 (p_X p_Z : F) : F :=
  3 * p_X + 3 * sq p_Z

/-- Unbiased `3`-mode two-channel physical error baseline `3 (p_Z + p_Z)` when bit-flip noise is
    unsuppressed (`p_X = p_Z`). -/
def m111_unbiasedPhysicalErrorD3 (p_Z : F) : F :=
  3 * (p_Z + p_Z)

/-- Net magnetic flux threading a counter-wound figure-eight gradiometric `KITE` / rhombus loop
    exposed to uniform ambient flux `Phi_env` and local differential bias `Phi_diff`. -/
def m111_gradiometricNetFlux (Phi_env Phi_diff : F) : F :=
  (Phi_env + Phi_diff / 2) + (-Phi_env + Phi_diff / 2)

/-! ### Section 111.2: Helper Lemmas (`m111_*`) -/

/-- Doubling identity `2 * x = x + x` in any `OrderedField F`. -/
private theorem m111_two_mul (x : F) : 2 * x = x + x := by
  show (1 + 1) * x = x + x
  rw [add_mul, one_mul]

/-- Tripling identity `3 * x = (x + x) + x` in any `OrderedField F`. -/
private theorem m111_three_mul (x : F) : 3 * x = (x + x) + x := by
  show ((1 + 1) + 1) * x = (x + x) + x
  rw [add_mul, add_mul, one_mul]

/-- Quadrupling identity `4 * x = 2 * x + 2 * x` in any `OrderedField F`. -/
theorem m111_four_mul (x : F) : 4 * x = 2 * x + 2 * x := by
  show (2 + 2) * x = 2 * x + 2 * x
  rw [add_mul]

/-- Exact numeral product `(2 : F) * 2 = 4`. -/
private theorem m111_two_mul_two : (2 : F) * 2 = 4 :=
  m111_two_mul 2

/-- Square invariance under negation: `sq (-x) = sq x`. -/
private theorem m111_sq_neg (x : F) : sq (-x) = sq x := by
  unfold sq
  exact neg_mul_neg x x

/-- Square multiplicativity: `sq (a * b) = sq a * sq b`. -/
private theorem m111_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

/-- Binomial expansion of `sq (a - b) = (sq a + sq b) - 2 * (a * b)`. -/
private theorem m111_sq_sub (a b : F) : sq (a - b) = (sq a + sq b) - 2 * (a * b) := by
  unfold sq
  calc (a - b) * (a - b)
    _ = (a - b) * a - (a - b) * b := mul_sub (a - b) a b
    _ = (a * a - b * a) - (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (b * b - a * b) := by
        rw [mul_comm b a, sub_eq_add_neg (a * a - a * b) (a * b - b * b), neg_sub]
    _ = (a * a + b * b) - (a * b + a * b) := sub_add_sub_comm (a * a) (a * b) (b * b) (a * b)
    _ = (a * a + b * b) - 2 * (a * b) := by rw [← m111_two_mul (a * b)]

/-- Binomial expansion of `sq (a + b) = (sq a + sq b) + 2 * (a * b)`. -/
private theorem m111_sq_add (a b : F) : sq (a + b) = (sq a + sq b) + 2 * (a * b) := by
  unfold sq
  calc (a + b) * (a + b)
    _ = (a + b) * a + (a + b) * b := mul_add (a + b) a b
    _ = (a * a + b * a) + (a * b + b * b) := by rw [add_mul, add_mul]
    _ = (a * a + a * b) + (b * b + a * b) := by rw [mul_comm b a, add_comm (a * b) (b * b)]
    _ = (a * a + b * b) + (a * b + a * b) := add_add_add_comm (a * a) (a * b) (b * b) (a * b)
    _ = (a * a + b * b) + 2 * (a * b) := by rw [← m111_two_mul (a * b)]

/-- Cancellation identity `(a - c) + (b + c) = a + b`. -/
private theorem m111_sub_add_add_cancel (a b c : F) : (a - c) + (b + c) = a + b := by
  calc (a - c) + (b + c)
    _ = ((a - c) + c) + b := by rw [add_comm b c, ← add_assoc]
    _ = a + b := by rw [sub_add_cancel]

/-- Constructive zero-divisor freedom over `OrderedField F` via `lt_trichotomy`. -/
private theorem m111_mul_eq_zero_iff {a b : F} : a * b = 0 ↔ (a = 0 ∨ b = 0) := by
  constructor
  · intro hab
    cases OrderedField.lt_trichotomy a 0 with
    | inl hlt =>
      have ha : a ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hlt)
      have hb : b = 0 := by
        calc b
          _ = (inv a * a) * b := by rw [inv_mul_cancel ha, one_mul]
          _ = inv a * (a * b) := mul_assoc (inv a) a b
          _ = 0 := by rw [hab, mul_zero]
      exact Or.inr hb
    | inr hrest =>
      cases hrest with
      | inl heq => exact Or.inl heq
      | inr hgt =>
        have ha : a ≠ 0 := ne_of_gt hgt
        have hb : b = 0 := by
          calc b
            _ = (inv a * a) * b := by rw [inv_mul_cancel ha, one_mul]
            _ = inv a * (a * b) := mul_assoc (inv a) a b
            _ = 0 := by rw [hab, mul_zero]
        exact Or.inr hb
  · intro hor
    cases hor with
    | inl ha => rw [ha, zero_mul]
    | inr hb => rw [hb, mul_zero]

/-- Constructive square-zero characterization `sq x = 0 ↔ x = 0`. -/
private theorem m111_sq_eq_zero_iff {x : F} : sq x = 0 ↔ x = 0 := by
  unfold sq
  constructor
  · intro h
    cases m111_mul_eq_zero_iff.mp h with
    | inl hx => exact hx
    | inr hx => exact hx
  · intro hx
    rw [hx, mul_zero]

/-- Strict monotonicity of squares on positive amplitudes: `0 < a → a < b → sq a < sq b`. -/
private theorem m111_sq_lt_sq_of_pos {a b : F} (ha : (0 : F) < a) (hab : a < b) : sq a < sq b := by
  unfold sq
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  have h1 : a * a < a * b := mul_lt_mul_of_pos_left hab ha
  have h2 : a * b < b * b := mul_lt_mul_of_pos_right hab hb
  exact OrderedField.lt_trans h1 h2

/-- Midpoint-half identity `(x / 2) + (x / 2) = x`. -/
private theorem m111_half_add_half (x : F) : x / 2 + x / 2 = x := by
  apply eq_of_mul_right_cancel two_ne_zero
  calc (x / 2 + x / 2) * 2
    _ = (x / 2) * 2 + (x / 2) * 2 := add_mul (x / 2) (x / 2) 2
    _ = x + x := by rw [div_mul_cancel x two_ne_zero]
    _ = 2 * x := (m111_two_mul x).symm
    _ = x * 2 := mul_comm 2 x

/-- Exact rational arithmetic identity `1 - 1 / 2 = (1 : F) / 2`. -/
theorem m111_one_sub_half : (1 : F) - 1 / 2 = 1 / 2 := by
  apply eq_of_mul_right_cancel two_ne_zero
  calc ((1 : F) - 1 / 2) * 2
    _ = 1 * 2 - (1 / 2) * 2 := sub_mul 1 (1 / 2) 2
    _ = (1 + 1) - 1 := by rw [one_mul, div_mul_cancel 1 two_ne_zero]; rfl
    _ = 1 := add_sub_cancel 1 1
    _ = (1 / 2) * 2 := (div_mul_cancel 1 two_ne_zero).symm

/-- Exact quarter-square scaling `4 * sq ((1 : F) / 2) = 1`. -/
theorem m111_four_mul_sq_half : (4 : F) * sq ((1 : F) / 2) = 1 := by
  unfold sq
  calc (4 : F) * ((1 / 2) * (1 / 2))
    _ = (2 * 2) * ((1 / 2) * (1 / 2)) := by rw [m111_two_mul_two]
    _ = (2 * (1 / 2)) * (2 * (1 / 2)) := mul_mul_mul_comm 2 2 (1 / 2) (1 / 2)
    _ = 1 * 1 := by rw [mul_div_cancel_left 1 two_ne_zero]
    _ = 1 := mul_one 1

/-- Completing the square for the balanced `KITE` internal screening-phase objective:
    `U_KITE(sin φ, δ) = U_eff(sin φ) + (1 / (2 L_arm)) (δ - δ_opt)^2`. -/
theorem m111_kite_completing_the_square {L_arm : F} (hL : (0 : F) < L_arm)
    (I_c sin_phi delta : F) :
    m111_kiteScreeningObjective L_arm I_c sin_phi delta =
      m111_kiteEffectivePotential L_arm I_c sin_phi +
        (1 / (2 * L_arm)) * sq (delta - m111_kiteOptimalScreeningPhase L_arm I_c sin_phi) := by
  have h2L_pos : (0 : F) < 2 * L_arm := OrderedField.mul_pos two_pos hL
  have h2L_ne : 2 * L_arm ≠ 0 := ne_of_gt h2L_pos
  apply eq_of_mul_right_cancel h2L_ne
  unfold m111_kiteScreeningObjective m111_kiteEffectivePotential m111_kiteOptimalScreeningPhase
  have h_inv_cancel : ∀ X : F, ((1 / (2 * L_arm)) * X) * (2 * L_arm) = X := fun X => by
    calc ((1 / (2 * L_arm)) * X) * (2 * L_arm)
      _ = (X * (1 / (2 * L_arm))) * (2 * L_arm) := by rw [mul_comm (1 / (2 * L_arm)) X]
      _ = X * ((1 / (2 * L_arm)) * (2 * L_arm)) := mul_assoc X (1 / (2 * L_arm)) (2 * L_arm)
      _ = X * 1 := by rw [div_mul_cancel 1 h2L_ne]
      _ = X := mul_one X
  have h_lhs :
      ((1 / (2 * L_arm)) * sq delta - 2 * I_c * sin_phi * delta) * (2 * L_arm) =
        sq delta - 2 * (delta * (2 * L_arm * I_c * sin_phi)) := by
    rw [sub_mul, h_inv_cancel (sq delta)]
    have h_mid : (2 * I_c * sin_phi * delta) * (2 * L_arm) =
        2 * (delta * (2 * L_arm * I_c * sin_phi)) := by
      calc (2 * I_c * sin_phi * delta) * (2 * L_arm)
        _ = (2 * (I_c * sin_phi) * delta) * (2 * L_arm) := by rw [mul_assoc 2 I_c sin_phi]
        _ = (2 * ((I_c * sin_phi) * delta)) * (2 * L_arm) := by
            rw [mul_assoc 2 (I_c * sin_phi) delta]
        _ = 2 * (((I_c * sin_phi) * delta) * (2 * L_arm)) :=
            mul_assoc 2 ((I_c * sin_phi) * delta) (2 * L_arm)
        _ = 2 * ((delta * (I_c * sin_phi)) * (2 * L_arm)) := by
            rw [mul_comm (I_c * sin_phi) delta]
        _ = 2 * (delta * ((I_c * sin_phi) * (2 * L_arm))) := by
            rw [mul_assoc delta (I_c * sin_phi) (2 * L_arm)]
        _ = 2 * (delta * ((2 * L_arm) * (I_c * sin_phi))) := by
            rw [mul_comm (I_c * sin_phi) (2 * L_arm)]
        _ = 2 * (delta * (2 * L_arm * I_c * sin_phi)) := by
            rw [← mul_assoc (2 * L_arm) I_c sin_phi]
    rw [h_mid]
  have h_opt_sq :
      (-2 * L_arm * sq I_c * sq sin_phi) * (2 * L_arm) =
        -(sq (2 * L_arm * I_c * sin_phi)) := by
    have h1 : sq (2 * L_arm * I_c * sin_phi) =
        ((2 * L_arm) * (2 * L_arm)) * (sq I_c * sq sin_phi) := by
      calc sq (2 * L_arm * I_c * sin_phi)
        _ = sq ((2 * L_arm) * (I_c * sin_phi)) := by rw [mul_assoc (2 * L_arm) I_c sin_phi]
        _ = sq (2 * L_arm) * sq (I_c * sin_phi) := m111_sq_mul (2 * L_arm) (I_c * sin_phi)
        _ = ((2 * L_arm) * (2 * L_arm)) * (sq I_c * sq sin_phi) := by
            rw [m111_sq_mul I_c sin_phi]; rfl
    have h2 : (-2 * L_arm * sq I_c * sq sin_phi) * (2 * L_arm) =
        -(((2 * L_arm) * (2 * L_arm)) * (sq I_c * sq sin_phi)) := by
      calc (-2 * L_arm * sq I_c * sq sin_phi) * (2 * L_arm)
        _ = ((-(2 * L_arm)) * (sq I_c * sq sin_phi)) * (2 * L_arm) := by
            rw [neg_mul 2 L_arm, mul_assoc (-(2 * L_arm)) (sq I_c) (sq sin_phi)]
        _ = (-( (2 * L_arm) * (sq I_c * sq sin_phi) )) * (2 * L_arm) := by
            rw [neg_mul (2 * L_arm) (sq I_c * sq sin_phi)]
        _ = -( ((2 * L_arm) * (sq I_c * sq sin_phi)) * (2 * L_arm) ) :=
            neg_mul _ (2 * L_arm)
        _ = -( (2 * L_arm) * ((sq I_c * sq sin_phi) * (2 * L_arm)) ) := by
            rw [mul_assoc (2 * L_arm) (sq I_c * sq sin_phi) (2 * L_arm)]
        _ = -( (2 * L_arm) * ((2 * L_arm) * (sq I_c * sq sin_phi)) ) := by
            rw [mul_comm (sq I_c * sq sin_phi) (2 * L_arm)]
        _ = -(((2 * L_arm) * (2 * L_arm)) * (sq I_c * sq sin_phi)) := by
            rw [← mul_assoc (2 * L_arm) (2 * L_arm) (sq I_c * sq sin_phi)]
    rw [h2, h1]
  have h_rhs :
      (-2 * L_arm * sq I_c * sq sin_phi +
        (1 / (2 * L_arm)) * sq (delta - 2 * L_arm * I_c * sin_phi)) * (2 * L_arm) =
        sq delta - 2 * (delta * (2 * L_arm * I_c * sin_phi)) := by
    rw [add_mul, h_inv_cancel (sq (delta - 2 * L_arm * I_c * sin_phi)), h_opt_sq,
        m111_sq_sub delta (2 * L_arm * I_c * sin_phi)]
    let S := sq (2 * L_arm * I_c * sin_phi)
    let C := 2 * (delta * (2 * L_arm * I_c * sin_phi))
    calc (-S) + ((sq delta + S) - C)
      _ = (-S) + ((S + sq delta) - C) := by rw [add_comm (sq delta) S]
      _ = ((-S) + (S + sq delta)) + (-C) := by
          rw [sub_eq_add_neg (S + sq delta) C, ← add_assoc (-S) (S + sq delta) (-C)]
      _ = (((-S) + S) + sq delta) + (-C) := by rw [← add_assoc (-S) S (sq delta)]
      _ = sq delta - C := by rw [neg_add_cancel S, zero_add, ← sub_eq_add_neg]
  exact h_lhs.trans h_rhs.symm

/-- Single-Cooper-pair shift `m111_intStepPlusOne` flips boolean island oddness, while
    `m111_intStepMinusOne` also flips boolean island oddness. -/
theorem m111_intOddParity_step_flips (n : Int) :
    m111_intOddParity (m111_intStepPlusOne n) = Bool.not (m111_intOddParity n) ∧
    m111_intOddParity (m111_intStepMinusOne n) = Bool.not (m111_intOddParity n) := by
  have h_not_not : ∀ b : Bool, Bool.not (Bool.not b) = b := fun b => by cases b <;> rfl
  constructor
  · cases n with
    | ofNat k => rfl
    | negSucc k =>
      cases k with
      | zero => rfl
      | succ m =>
        show Bool.not (m111_natOddParity m) =
          Bool.not (Bool.not (Bool.not (m111_natOddParity m)))
        rw [h_not_not (m111_natOddParity m)]
  · cases n with
    | ofNat k =>
      cases k with
      | zero => rfl
      | succ m =>
        show m111_natOddParity m = Bool.not (Bool.not (m111_natOddParity m))
        exact (h_not_not (m111_natOddParity m)).symm
    | negSucc k => rfl

/-- Complex multiplication is commutative and distributes over complex addition and subtraction. -/
theorem m111_cMul_ring_identities (w1 w2 w3 : F × F) :
    m111_cMul w1 w2 = m111_cMul w2 w1 ∧
    m111_cMul w1 (m111_cAdd w2 w3) = m111_cAdd (m111_cMul w1 w2) (m111_cMul w1 w3) ∧
    m111_cMul (m111_cSub w1 w2) w3 = m111_cSub (m111_cMul w1 w3) (m111_cMul w2 w3) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold m111_cMul
    have h1 : w1.1 * w2.1 - w1.2 * w2.2 = w2.1 * w1.1 - w2.2 * w1.2 := by
      rw [mul_comm w1.1 w2.1, mul_comm w1.2 w2.2]
    have h2 : w1.1 * w2.2 + w1.2 * w2.1 = w2.1 * w1.2 + w2.2 * w1.1 := by
      rw [mul_comm w1.1 w2.2, mul_comm w1.2 w2.1, add_comm]
    exact Prod.ext h1 h2
  · unfold m111_cMul m111_cAdd
    have h1 : w1.1 * (w2.1 + w3.1) - w1.2 * (w2.2 + w3.2) =
        (w1.1 * w2.1 - w1.2 * w2.2) + (w1.1 * w3.1 - w1.2 * w3.2) := by
      rw [mul_add, mul_add, sub_add_sub_comm]
    have h2 : w1.1 * (w2.2 + w3.2) + w1.2 * (w2.1 + w3.1) =
        (w1.1 * w2.2 + w1.2 * w2.1) + (w1.1 * w3.2 + w1.2 * w3.1) := by
      rw [mul_add, mul_add, add_add_add_comm]
    exact Prod.ext h1 h2
  · unfold m111_cMul m111_cSub
    have h1 : (w1.1 - w2.1) * w3.1 - (w1.2 - w2.2) * w3.2 =
        (w1.1 * w3.1 - w1.2 * w3.2) - (w2.1 * w3.1 - w2.2 * w3.2) := by
      calc (w1.1 - w2.1) * w3.1 - (w1.2 - w2.2) * w3.2
        _ = (w1.1 * w3.1 - w2.1 * w3.1) - (w1.2 * w3.2 - w2.2 * w3.2) := by
            rw [sub_mul, sub_mul]
        _ = (w1.1 * w3.1 - w2.1 * w3.1) + (w2.2 * w3.2 - w1.2 * w3.2) := by
            rw [sub_eq_add_neg (w1.1 * w3.1 - w2.1 * w3.1), neg_sub]
        _ = (w1.1 * w3.1 + w2.2 * w3.2) - (w2.1 * w3.1 + w1.2 * w3.2) :=
            sub_add_sub_comm _ _ _ _
        _ = (w1.1 * w3.1 + w2.2 * w3.2) - (w1.2 * w3.2 + w2.1 * w3.1) := by
            rw [add_comm (w2.1 * w3.1) (w1.2 * w3.2)]
        _ = (w1.1 * w3.1 - w1.2 * w3.2) + (w2.2 * w3.2 - w2.1 * w3.1) :=
            (sub_add_sub_comm (w1.1 * w3.1) (w1.2 * w3.2) (w2.2 * w3.2) (w2.1 * w3.1)).symm
        _ = (w1.1 * w3.1 - w1.2 * w3.2) - (w2.1 * w3.1 - w2.2 * w3.2) := by
            rw [← neg_sub (w2.1 * w3.1) (w2.2 * w3.2), ← sub_eq_add_neg]
    have h2 : (w1.1 - w2.1) * w3.2 + (w1.2 - w2.2) * w3.1 =
        (w1.1 * w3.2 + w1.2 * w3.1) - (w2.1 * w3.2 + w2.2 * w3.1) := by
      rw [sub_mul, sub_mul, sub_add_sub_comm]
    exact Prod.ext h1 h2

/-- Exact complex difference-of-squares factorization
    `z^2 - α^2 = (z - α) * (z + α)` over `F × F`. -/
theorem m111_cSq_sub_cSq_factor (z alpha : F × F) :
    m111_cSub (m111_cSq z) (m111_cSq alpha) =
      m111_cMul (m111_cSub z alpha) (m111_cAdd z alpha) := by
  unfold m111_cSq
  have h_dist := (m111_cMul_ring_identities (m111_cSub z alpha) z alpha).2.1
  have h_sub1 := (m111_cMul_ring_identities z alpha z).2.2
  have h_sub2 := (m111_cMul_ring_identities z alpha alpha).2.2
  have h_comm := (m111_cMul_ring_identities alpha z alpha).1
  rw [h_dist, h_sub1, h_sub2, h_comm]
  unfold m111_cAdd m111_cSub
  exact Prod.ext
    (sub_add_sub_cancel (m111_cMul z z).1 (m111_cMul z alpha).1 (m111_cMul alpha alpha).1).symm
    (sub_add_sub_cancel (m111_cMul z z).2 (m111_cMul z alpha).2 (m111_cMul alpha alpha).2).symm

/-- Brahmagupta-Fibonacci complex norm multiplicativity:
    `|w_1 * w_2|^2 = |w_1|^2 * |w_2|^2` over any `OrderedField F`. -/
theorem m111_cNormSq_mul (w1 w2 : F × F) :
    m111_cNormSq (m111_cMul w1 w2) = m111_cNormSq w1 * m111_cNormSq w2 := by
  unfold m111_cNormSq m111_cMul
  rw [m111_sq_sub (w1.1 * w2.1) (w1.2 * w2.2),
      m111_sq_add (w1.1 * w2.2) (w1.2 * w2.1)]
  have h_cross : (w1.1 * w2.1) * (w1.2 * w2.2) = (w1.1 * w2.2) * (w1.2 * w2.1) := by
    calc (w1.1 * w2.1) * (w1.2 * w2.2)
      _ = (w1.1 * w1.2) * (w2.1 * w2.2) := mul_mul_mul_comm w1.1 w2.1 w1.2 w2.2
      _ = (w1.1 * w1.2) * (w2.2 * w2.1) := by rw [mul_comm w2.1 w2.2]
      _ = (w1.1 * w2.2) * (w1.2 * w2.1) := mul_mul_mul_comm w1.1 w1.2 w2.2 w2.1
  rw [h_cross, m111_sub_add_add_cancel,
      m111_sq_mul w1.1 w2.1, m111_sq_mul w1.2 w2.2,
      m111_sq_mul w1.1 w2.2, m111_sq_mul w1.2 w2.1,
      add_add_add_comm, add_comm (sq w1.2 * sq w2.2) (sq w1.2 * sq w2.1),
      ← mul_add (sq w1.1) (sq w2.1) (sq w2.2),
      ← mul_add (sq w1.2) (sq w2.1) (sq w2.2),
      ← add_mul (sq w1.1) (sq w1.2) (sq w2.1 + sq w2.2)]

/-- Positive-definiteness of complex squared norm `|z|^2 = x^2 + y^2` over any `OrderedField F`
    proved constructively via `lt_trichotomy`. -/
theorem m111_cNormSq_nonneg_and_eq_zero_iff (z : F × F) :
    (0 : F) ≤ m111_cNormSq z ∧ (m111_cNormSq z = 0 ↔ z = (0, 0)) := by
  refine ⟨add_nonneg (sq_nonneg z.1) (sq_nonneg z.2), ?_⟩
  constructor
  · intro h0
    unfold m111_cNormSq at h0
    have hz1 : z.1 = 0 := by
      cases OrderedField.lt_trichotomy z.1 0 with
      | inl hlt =>
        have hne : z.1 ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
        have hpos : (0 : F) < sq z.1 + sq z.2 :=
          add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne) (sq_nonneg z.2)
        rw [h0] at hpos
        exact False.elim (OrderedField.lt_irrefl 0 hpos)
      | inr hrest =>
        cases hrest with
        | inl heq => exact heq
        | inr hgt =>
          have hpos : (0 : F) < sq z.1 + sq z.2 :=
            add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hgt)) (sq_nonneg z.2)
          rw [h0] at hpos
          exact False.elim (OrderedField.lt_irrefl 0 hpos)
    have hz2 : z.2 = 0 := by
      have hsq1 : sq z.1 = 0 := m111_sq_eq_zero_iff.mpr hz1
      rw [hsq1, zero_add] at h0
      exact m111_sq_eq_zero_iff.mp h0
    exact Prod.ext hz1 hz2
  · intro hz
    rw [hz]
    unfold m111_cNormSq sq
    rw [mul_zero, add_zero]

/-- Complex vector vanishing equivalences: `z - α = 0 ↔ z = α` and `z + α = 0 ↔ z = -α`, plus
    distinctness `α ≠ 0 → α ≠ -α` in characteristic zero (`OrderedField F`). -/
theorem m111_cSub_cAdd_eq_zero_iff (z alpha : F × F) :
    (m111_cSub z alpha = (0, 0) ↔ z = alpha) ∧
    (m111_cAdd z alpha = (0, 0) ↔ z = m111_cNeg alpha) ∧
    (alpha ≠ (0, 0) → alpha ≠ m111_cNeg alpha) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have h1 : z.1 = alpha.1 := sub_eq_zero_iff.mp (congrArg Prod.fst h)
      have h2 : z.2 = alpha.2 := sub_eq_zero_iff.mp (congrArg Prod.snd h)
      exact Prod.ext h1 h2
    · intro h
      rw [h]
      unfold m111_cSub
      rw [sub_self, sub_self]
  · constructor
    · intro h
      have h1 : z.1 = -alpha.1 := by
        have hf : alpha.1 + z.1 = 0 := by
          rw [add_comm]
          exact congrArg Prod.fst h
        exact eq_neg_of_add_eq_zero hf
      have h2 : z.2 = -alpha.2 := by
        have hs : alpha.2 + z.2 = 0 := by
          rw [add_comm]
          exact congrArg Prod.snd h
        exact eq_neg_of_add_eq_zero hs
      exact Prod.ext h1 h2
    · intro h
      rw [h]
      unfold m111_cAdd m111_cNeg
      rw [neg_add_cancel, neg_add_cancel]
  · intro h_ne h_eq
    apply h_ne
    have h1 : alpha.1 = 0 := by
      have hf : alpha.1 + alpha.1 = 0 := by
        calc alpha.1 + alpha.1
          _ = (-alpha.1) + alpha.1 := by
              have hfst : alpha.1 = -alpha.1 := congrArg Prod.fst h_eq
              exact congrArg (fun t => t + alpha.1) hfst
          _ = 0 := neg_add_cancel alpha.1
      rw [← m111_two_mul] at hf
      cases m111_mul_eq_zero_iff.mp hf with
      | inl h20 => exact False.elim (two_ne_zero h20)
      | inr ha0 => exact ha0
    have h2 : alpha.2 = 0 := by
      have hs : alpha.2 + alpha.2 = 0 := by
        calc alpha.2 + alpha.2
          _ = (-alpha.2) + alpha.2 := by
              have hsnd : alpha.2 = -alpha.2 := congrArg Prod.snd h_eq
              exact congrArg (fun t => t + alpha.2) hsnd
          _ = 0 := neg_add_cancel alpha.2
      rw [← m111_two_mul] at hs
      cases m111_mul_eq_zero_iff.mp hs with
      | inl h20 => exact False.elim (two_ne_zero h20)
      | inr ha0 => exact ha0
    exact Prod.ext h1 h2

/-- Scalar norm scaling: `|c · z|^2 = c^2 |z|^2` over `F × F`. -/
theorem m111_cNormSq_scale (c : F) (z : F × F) :
    m111_cNormSq (m111_cScale c z) = sq c * m111_cNormSq z := by
  unfold m111_cNormSq m111_cScale
  rw [m111_sq_mul c z.1, m111_sq_mul c z.2, ← mul_add]

/-! ### Section 111.3: Twelve Flagship Theorems (`invented_m111_*`) -/

/-- **Theorem 111.1 (`invented_m111_single_sis_junction_first_harmonic_lifts_pi_degeneracy_nogo`)**:
    A standard single-branch sinusoidal SIS Josephson potential `U_1(cos φ) = -E_{J1} cos φ`
    with `E_{J1} > 0` takes energy `-E_{J1}` at `φ = 0` (`cos φ = +1`) and `+E_{J1}` at
    `φ = π` (`cos φ = -1`), creating a strictly positive splitting `U_1(-1) - U_1(1) = 2 E_{J1} > 0`
    that forbids degenerate `0` and `π` phase wells without multi-path interference or two-photon drive. -/
theorem invented_m111_single_sis_junction_first_harmonic_lifts_pi_degeneracy_nogo
    {E_J1 : F} (hEJ1 : (0 : F) < E_J1) :
    m111_sisFirstHarmonicPotential E_J1 1 = -E_J1 ∧
    m111_sisFirstHarmonicPotential E_J1 (-1) = E_J1 ∧
    m111_sisFirstHarmonicPotential E_J1 (-1) - m111_sisFirstHarmonicPotential E_J1 1 = 2 * E_J1 ∧
    (0 : F) < m111_sisFirstHarmonicPotential E_J1 (-1) - m111_sisFirstHarmonicPotential E_J1 1 ∧
    m111_sisFirstHarmonicPotential E_J1 (-1) ≠ m111_sisFirstHarmonicPotential E_J1 1 := by
  have h_zero : m111_sisFirstHarmonicPotential E_J1 1 = -E_J1 := by
    unfold m111_sisFirstHarmonicPotential
    exact mul_one (-E_J1)
  have h_pi : m111_sisFirstHarmonicPotential E_J1 (-1) = E_J1 := by
    unfold m111_sisFirstHarmonicPotential
    rw [neg_mul_neg, mul_one]
  have h_split :
      m111_sisFirstHarmonicPotential E_J1 (-1) - m111_sisFirstHarmonicPotential E_J1 1 =
        2 * E_J1 := by
    rw [h_pi, h_zero, sub_eq_add_neg, neg_neg, ← m111_two_mul]
  have h_pos :
      (0 : F) < m111_sisFirstHarmonicPotential E_J1 (-1) - m111_sisFirstHarmonicPotential E_J1 1 := by
    rw [h_split]
    exact OrderedField.mul_pos two_pos hEJ1
  exact ⟨h_zero, h_pi, h_split, h_pos, ne_of_gt (lt_of_sub_pos h_pos)⟩

/-- **Theorem 111.2 (`invented_m111_balanced_rhombus_half_flux_first_harmonic_cancellation_pure_quartet`)**:
    In a balanced `2`-arm Josephson rhombus / `KITE` frustrated at half-flux `Φ_ext = Φ_0 / 2`,
    single-Cooper-pair (`2e`) first harmonics cancel identically for all `sin φ`, while
    double-Cooper-pair (`4e` quartet) second harmonics interfere constructively to yield pure
    `-2 E_{J2} cos(2φ)` with exact degeneracy `U_tot(0) = U_tot(π) = -2 E_{J2}` separated by
    barrier `+2 E_{J2}` at `φ = ±π/2` (barrier height `4 E_{J2} > 0`). -/
theorem invented_m111_balanced_rhombus_half_flux_first_harmonic_cancellation_pure_quartet
    (E_J1 : F) {E_J2 : F} (hEJ2 : (0 : F) < E_J2) (sin_phi cos_2phi : F) :
    (-E_J1 * (-sin_phi) + (-E_J1 * sin_phi) = 0) ∧
    (E_J2 * (-cos_2phi) + E_J2 * (-cos_2phi) = m111_pureQuartetPotential E_J2 cos_2phi) ∧
    (m111_balancedRhombusHalfFluxPotential E_J1 E_J2 sin_phi cos_2phi =
      m111_pureQuartetPotential E_J2 cos_2phi) ∧
    (m111_balancedRhombusHalfFluxPotential E_J1 E_J2 0 1 = -2 * E_J2) ∧
    (m111_balancedRhombusHalfFluxPotential E_J1 E_J2 1 (-1) -
      m111_balancedRhombusHalfFluxPotential E_J1 E_J2 0 1 = 4 * E_J2 ∧ (0 : F) < 4 * E_J2) := by
  have h_cancel1 : -E_J1 * (-sin_phi) + (-E_J1 * sin_phi) = 0 := by
    rw [neg_mul_neg, neg_mul, add_neg_cancel]
  have h_add2 : E_J2 * (-cos_2phi) + E_J2 * (-cos_2phi) =
      m111_pureQuartetPotential E_J2 cos_2phi := by
    unfold m111_pureQuartetPotential
    calc E_J2 * (-cos_2phi) + E_J2 * (-cos_2phi)
      _ = 2 * (E_J2 * (-cos_2phi)) := (m111_two_mul (E_J2 * (-cos_2phi))).symm
      _ = 2 * (-(E_J2 * cos_2phi)) := by rw [mul_neg]
      _ = -((2 * E_J2) * cos_2phi) := by rw [mul_neg 2 (E_J2 * cos_2phi), ← mul_assoc 2 E_J2 cos_2phi]
      _ = -2 * E_J2 * cos_2phi := by rw [← neg_mul (2 * E_J2) cos_2phi, ← neg_mul 2 E_J2]
  have h_tot :
      m111_balancedRhombusHalfFluxPotential E_J1 E_J2 sin_phi cos_2phi =
        m111_pureQuartetPotential E_J2 cos_2phi := by
    unfold m111_balancedRhombusHalfFluxPotential m111_rhombusArmPotential
    rw [add_add_add_comm, h_cancel1, zero_add, h_add2]
  have h_tot_general : ∀ s c : F,
      m111_balancedRhombusHalfFluxPotential E_J1 E_J2 s c = -2 * E_J2 * c := fun s c => by
    unfold m111_balancedRhombusHalfFluxPotential m111_rhombusArmPotential
    have hc1 : -E_J1 * (-s) + (-E_J1 * s) = 0 := by rw [neg_mul_neg, neg_mul, add_neg_cancel]
    have hc2 : E_J2 * (-c) + E_J2 * (-c) = -2 * E_J2 * c := by
      calc E_J2 * (-c) + E_J2 * (-c)
        _ = 2 * (E_J2 * (-c)) := (m111_two_mul (E_J2 * (-c))).symm
        _ = 2 * (-(E_J2 * c)) := by rw [mul_neg]
        _ = -((2 * E_J2) * c) := by rw [mul_neg 2 (E_J2 * c), ← mul_assoc 2 E_J2 c]
        _ = -2 * E_J2 * c := by rw [← neg_mul (2 * E_J2) c, ← neg_mul 2 E_J2]
    rw [add_add_add_comm, hc1, zero_add, hc2]
  have h_min : m111_balancedRhombusHalfFluxPotential E_J1 E_J2 0 1 = -2 * E_J2 := by
    rw [h_tot_general 0 1, mul_one]
  have h_max : m111_balancedRhombusHalfFluxPotential E_J1 E_J2 1 (-1) = 2 * E_J2 := by
    rw [h_tot_general 1 (-1), mul_neg, mul_one, neg_mul, neg_neg]
  have h_barrier :
      m111_balancedRhombusHalfFluxPotential E_J1 E_J2 1 (-1) -
        m111_balancedRhombusHalfFluxPotential E_J1 E_J2 0 1 = 4 * E_J2 := by
    rw [h_max, h_min, sub_eq_add_neg, neg_mul, neg_neg, ← m111_four_mul]
  exact ⟨h_cancel1, h_add2, h_tot, h_min, ⟨h_barrier, OrderedField.mul_pos four_pos hEJ2⟩⟩

/-- **Theorem 111.3 (`invented_m111_kite_series_inductance_emergent_second_harmonic_quartet_amplitude`)**:
    In a balanced `2`-arm `KITE` loop built solely from `1st`-harmonic SIS junctions (`I_c ≠ 0`)
    and linear series kinetic inductance (`L_arm > 0`) at half-flux, internal screening phase
    relaxation attains its unique global minimum at `δ_opt = 2 L_arm I_c sin φ`, producing
    effective potential `U_eff = -(L_arm I_c^2) + (L_arm I_c^2) cos(2φ)` with strictly positive
    emergent `4e` quartet coupling `E_{J2,eff} = L_arm I_c^2 > 0`. -/
theorem invented_m111_kite_series_inductance_emergent_second_harmonic_quartet_amplitude
    {L_arm I_c : F} (hL : (0 : F) < L_arm) (hIc : I_c ≠ 0)
    (sin_phi cos_2phi delta : F) (h_trig : cos_2phi = 1 - 2 * sq sin_phi) :
    (m111_kiteScreeningObjective L_arm I_c sin_phi
        (m111_kiteOptimalScreeningPhase L_arm I_c sin_phi) =
      m111_kiteEffectivePotential L_arm I_c sin_phi) ∧
    (m111_kiteEffectivePotential L_arm I_c sin_phi ≤
      m111_kiteScreeningObjective L_arm I_c sin_phi delta) ∧
    (m111_kiteScreeningObjective L_arm I_c sin_phi delta =
      m111_kiteEffectivePotential L_arm I_c sin_phi ↔
        delta = m111_kiteOptimalScreeningPhase L_arm I_c sin_phi) ∧
    (m111_kiteEffectivePotential L_arm I_c sin_phi =
      -(m111_kiteEmergentQuartetEnergy L_arm I_c) +
        m111_kiteEmergentQuartetEnergy L_arm I_c * cos_2phi) ∧
    ((0 : F) < m111_kiteEmergentQuartetEnergy L_arm I_c) := by
  let d_opt := m111_kiteOptimalScreeningPhase L_arm I_c sin_phi
  have h2L_pos : (0 : F) < 2 * L_arm := OrderedField.mul_pos two_pos hL
  have h_coeff_pos : (0 : F) < 1 / (2 * L_arm) := div_pos OrderedField.zero_lt_one h2L_pos
  have h_coeff_ne : 1 / (2 * L_arm) ≠ 0 := ne_of_gt h_coeff_pos
  have h_at_opt :
      m111_kiteScreeningObjective L_arm I_c sin_phi d_opt =
        m111_kiteEffectivePotential L_arm I_c sin_phi := by
    rw [m111_kite_completing_the_square hL I_c sin_phi d_opt]
    change m111_kiteEffectivePotential L_arm I_c sin_phi +
        (1 / (2 * L_arm)) * sq (d_opt - d_opt) =
      m111_kiteEffectivePotential L_arm I_c sin_phi
    unfold sq
    rw [sub_self, mul_zero, mul_zero, add_zero]
  have h_min_le :
      m111_kiteEffectivePotential L_arm I_c sin_phi ≤
        m111_kiteScreeningObjective L_arm I_c sin_phi delta := by
    apply hyst_sub_nonneg_iff.mp
    rw [m111_kite_completing_the_square hL I_c sin_phi delta,
        add_comm (m111_kiteEffectivePotential L_arm I_c sin_phi), add_sub_cancel]
    exact mul_nonneg (le_of_lt h_coeff_pos) (sq_nonneg _)
  have h_unique :
      m111_kiteScreeningObjective L_arm I_c sin_phi delta =
        m111_kiteEffectivePotential L_arm I_c sin_phi ↔ delta = d_opt := by
    constructor
    · intro heq
      have h_rem : (1 / (2 * L_arm)) * sq (delta - d_opt) = 0 := by
        apply add_left_cancel (a := m111_kiteEffectivePotential L_arm I_c sin_phi)
        rw [add_zero, ← m111_kite_completing_the_square hL I_c sin_phi delta, heq]
      cases m111_mul_eq_zero_iff.mp h_rem with
      | inl hc0 => exact False.elim (h_coeff_ne hc0)
      | inr hsq0 => exact sub_eq_zero_iff.mp (m111_sq_eq_zero_iff.mp hsq0)
    · intro hd
      rw [hd]
      exact h_at_opt
  have h_quartet_form :
      m111_kiteEffectivePotential L_arm I_c sin_phi =
        -(m111_kiteEmergentQuartetEnergy L_arm I_c) +
          m111_kiteEmergentQuartetEnergy L_arm I_c * cos_2phi := by
    unfold m111_kiteEffectivePotential m111_kiteEmergentQuartetEnergy
    rw [h_trig, mul_sub, mul_one, sub_eq_add_neg (L_arm * sq I_c),
        ← add_assoc (-(L_arm * sq I_c)) (L_arm * sq I_c), neg_add_cancel, zero_add]
    calc -2 * L_arm * sq I_c * sq sin_phi
      _ = -(2 * L_arm * sq I_c * sq sin_phi) := by
          rw [neg_mul 2 L_arm, neg_mul (2 * L_arm) (sq I_c),
              neg_mul (2 * L_arm * sq I_c) (sq sin_phi)]
      _ = -((L_arm * sq I_c) * (2 * sq sin_phi)) := by
          apply congrArg Neg.neg
          calc 2 * L_arm * sq I_c * sq sin_phi
            _ = (2 * (L_arm * sq I_c)) * sq sin_phi := by rw [mul_assoc 2 L_arm (sq I_c)]
            _ = ((L_arm * sq I_c) * 2) * sq sin_phi := by rw [mul_comm 2 (L_arm * sq I_c)]
            _ = (L_arm * sq I_c) * (2 * sq sin_phi) := mul_assoc (L_arm * sq I_c) 2 (sq sin_phi)
  have h_ej2_pos : (0 : F) < m111_kiteEmergentQuartetEnergy L_arm I_c :=
    OrderedField.mul_pos hL (sq_pos_of_ne_zero hIc)
  exact ⟨h_at_opt, h_min_le, h_unique, h_quartet_form, h_ej2_pos⟩

/-- **Theorem 111.4 (`invented_m111_rhombus_asymmetry_flux_offset_residual_first_harmonic_bound`)**:
    With junction asymmetry `dE_J = E_JA - E_JB` and small flux detuning `dPhi` from `Φ_0 / 2`,
    the residual linearized `1st`-harmonic leakage decomposes orthogonally into
    `(E_JA - E_JB) sin φ + ((E_JA + E_JB) / 2) dPhi cos φ`; in a symmetric `KITE` (`E_JA - E_JB = 0`)
    at exact half-flux (`dPhi = 0`), both parity-breaking harmonics and the total residual vanish. -/
theorem invented_m111_rhombus_asymmetry_flux_offset_residual_first_harmonic_bound
    (p : m111_ImperfectRhombusParams F) (sin_phi cos_phi : F) :
    (m111_imperfectRhombusResidualFirstHarmonic p sin_phi cos_phi =
      (p.E_JA - p.E_JB) * sin_phi + ((p.E_JA + p.E_JB) / 2) * p.dPhi * cos_phi) ∧
    (p.E_JA - p.E_JB = 0 → p.dPhi = 0 →
      (p.E_JA - p.E_JB) * sin_phi = 0 ∧
      ((p.E_JA + p.E_JB) / 2) * p.dPhi * cos_phi = 0 ∧
      m111_imperfectRhombusResidualFirstHarmonic p sin_phi cos_phi = 0) := by
  have h_decomp :
      m111_imperfectRhombusResidualFirstHarmonic p sin_phi cos_phi =
        (p.E_JA - p.E_JB) * sin_phi + ((p.E_JA + p.E_JB) / 2) * p.dPhi * cos_phi := by
    unfold m111_imperfectRhombusResidualFirstHarmonic
    have hA : -p.E_JA * (-sin_phi - (p.dPhi / 2) * cos_phi) =
        p.E_JA * sin_phi + p.E_JA * ((p.dPhi / 2) * cos_phi) := by
      rw [sub_eq_add_neg (-sin_phi), mul_add, neg_mul_neg, neg_mul_neg]
    have hB : -p.E_JB * (sin_phi - (p.dPhi / 2) * cos_phi) =
        -(p.E_JB * sin_phi) + p.E_JB * ((p.dPhi / 2) * cos_phi) := by
      rw [sub_eq_add_neg sin_phi, mul_add, neg_mul, neg_mul_neg]
    have h_cos :
        p.E_JA * ((p.dPhi / 2) * cos_phi) + p.E_JB * ((p.dPhi / 2) * cos_phi) =
          ((p.E_JA + p.E_JB) / 2) * p.dPhi * cos_phi := by
      rw [← add_mul p.E_JA p.E_JB ((p.dPhi / 2) * cos_phi),
          ← mul_assoc (p.E_JA + p.E_JB) (p.dPhi / 2) cos_phi]
      apply congrArg (fun t => t * cos_phi)
      rw [div_eq_mul_inv p.dPhi 2, div_eq_mul_inv (p.E_JA + p.E_JB) 2,
          ← mul_assoc (p.E_JA + p.E_JB) p.dPhi (inv 2),
          mul_assoc (p.E_JA + p.E_JB) (inv 2) p.dPhi,
          mul_comm (inv 2) p.dPhi,
          ← mul_assoc (p.E_JA + p.E_JB) p.dPhi (inv 2)]
    rw [hA, hB, add_add_add_comm, ← sub_eq_add_neg (p.E_JA * sin_phi) (p.E_JB * sin_phi),
        ← sub_mul p.E_JA p.E_JB sin_phi, h_cos]
  refine ⟨h_decomp, ?_⟩
  intro hdEJ hdPhi
  have hs : (p.E_JA - p.E_JB) * sin_phi = 0 := by rw [hdEJ, zero_mul]
  have hc : ((p.E_JA + p.E_JB) / 2) * p.dPhi * cos_phi = 0 := by
    rw [hdPhi, mul_zero, zero_mul]
  have htot : m111_imperfectRhombusResidualFirstHarmonic p sin_phi cos_phi = 0 := by
    rw [h_decomp, hs, hc, add_zero]
  exact ⟨hs, hc, htot⟩

/-- **Theorem 111.5 (`invented_m111_cooper_pair_parity_conservation_under_four_electron_quartet_tunneling`)**:
    Because `cos(2φ) = (e^{i 2φ} + e^{-i 2φ}) / 2` shifts island Cooper-pair number `n ∈ ℤ`
    exclusively by `±2` (`n ↦ n + 2` or `n ↦ n - 2`), parity `(-1)^n ∈ {+1, -1}` is an exact
    conserved superselection invariant (`even ↦ even`, `odd ↦ odd`) with orthogonal sector
    projectors `P_even * P_odd = 0`, whereas `2e` tunneling `n ↦ n + 1` inverts parity. -/
theorem invented_m111_cooper_pair_parity_conservation_under_four_electron_quartet_tunneling
    (n : Int) :
    (m111_intOddParity (m111_quartetTunnelPlus n) = m111_intOddParity n) ∧
    (m111_intOddParity (m111_quartetTunnelMinus n) = m111_intOddParity n) ∧
    (m111_cooperPairParitySign (F := F) (m111_quartetTunnelPlus n) =
        m111_cooperPairParitySign (F := F) n ∧
      m111_cooperPairParitySign (F := F) (m111_quartetTunnelMinus n) =
        m111_cooperPairParitySign (F := F) n) ∧
    (m111_cooperPairParitySign (F := F) (m111_intStepPlusOne n) =
        -(m111_cooperPairParitySign (F := F) n) ∧
      m111_cooperPairParitySign (F := F) (m111_intStepPlusOne n) ≠
        m111_cooperPairParitySign (F := F) n) ∧
    (m111_evenParityProjector (m111_cooperPairParitySign (F := F) n) +
        m111_oddParityProjector (m111_cooperPairParitySign (F := F) n) = 1 ∧
      m111_evenParityProjector (m111_cooperPairParitySign (F := F) n) *
        m111_oddParityProjector (m111_cooperPairParitySign (F := F) n) = 0) := by
  have h_not_not : ∀ b : Bool, Bool.not (Bool.not b) = b := fun b => by cases b <;> rfl
  have hp1 := (m111_intOddParity_step_flips n).1
  have hp2 := (m111_intOddParity_step_flips (m111_intStepPlusOne n)).1
  have hm1 := (m111_intOddParity_step_flips n).2
  have hm2 := (m111_intOddParity_step_flips (m111_intStepMinusOne n)).2
  have h_plus_bool : m111_intOddParity (m111_quartetTunnelPlus n) = m111_intOddParity n := by
    unfold m111_quartetTunnelPlus
    rw [hp2, hp1, h_not_not]
  have h_minus_bool : m111_intOddParity (m111_quartetTunnelMinus n) = m111_intOddParity n := by
    unfold m111_quartetTunnelMinus
    rw [hm2, hm1, h_not_not]
  have h_plus_sign :
      m111_cooperPairParitySign (F := F) (m111_quartetTunnelPlus n) =
        m111_cooperPairParitySign (F := F) n := by
    unfold m111_cooperPairParitySign
    rw [h_plus_bool]
  have h_minus_sign :
      m111_cooperPairParitySign (F := F) (m111_quartetTunnelMinus n) =
        m111_cooperPairParitySign (F := F) n := by
    unfold m111_cooperPairParitySign
    rw [h_minus_bool]
  have h_flip_sign :
      m111_cooperPairParitySign (F := F) (m111_intStepPlusOne n) =
        -(m111_cooperPairParitySign (F := F) n) := by
    unfold m111_cooperPairParitySign
    rw [hp1]
    cases m111_intOddParity n with
    | false => rfl
    | true => exact (neg_neg (1 : F)).symm
  have h_flip_ne :
      m111_cooperPairParitySign (F := F) (m111_intStepPlusOne n) ≠
        m111_cooperPairParitySign (F := F) n := by
    rw [h_flip_sign]
    intro heq
    have h2s : 2 * m111_cooperPairParitySign (F := F) n = 0 := by
      rw [m111_two_mul]
      calc m111_cooperPairParitySign (F := F) n + m111_cooperPairParitySign (F := F) n
        _ = -(m111_cooperPairParitySign (F := F) n) + m111_cooperPairParitySign (F := F) n :=
            congrArg (fun t => t + m111_cooperPairParitySign (F := F) n) heq.symm
        _ = 0 := neg_add_cancel _
    cases m111_mul_eq_zero_iff.mp h2s with
    | inl h20 => exact two_ne_zero h20
    | inr hs0 =>
      unfold m111_cooperPairParitySign at hs0
      cases hpar : m111_intOddParity n with
      | false =>
        rw [hpar] at hs0
        exact ne_of_gt OrderedField.zero_lt_one hs0
      | true =>
        rw [hpar] at hs0
        have h10 : (1 : F) = 0 := eq_zero_of_neg_eq_zero hs0
        exact ne_of_gt OrderedField.zero_lt_one h10
  have h_proj_sum :
      m111_evenParityProjector (m111_cooperPairParitySign (F := F) n) +
        m111_oddParityProjector (m111_cooperPairParitySign (F := F) n) = 1 := by
    unfold m111_evenParityProjector m111_oddParityProjector m111_cooperPairParitySign
    cases m111_intOddParity n with
    | false =>
      change ((1 : F) + 1) / 2 + ((1 : F) - 1) / 2 = 1
      have h0 : ((1 : F) - 1) / 2 = 0 := by rw [sub_self, div_eq_mul_inv, zero_mul]
      have h1 : ((1 : F) + 1) / 2 = 1 := by
        show (2 : F) / 2 = 1
        rw [div_eq_mul_inv, mul_inv_cancel two_ne_zero]
      rw [h0, h1, add_zero]
    | true =>
      change ((1 : F) + (-1)) / 2 + ((1 : F) - (-1)) / 2 = 1
      have h0 : ((1 : F) + (-1)) / 2 = 0 := by rw [add_neg_cancel, div_eq_mul_inv, zero_mul]
      have h1 : ((1 : F) - (-1)) / 2 = 1 := by
        rw [sub_eq_add_neg, neg_neg]
        show (2 : F) / 2 = 1
        rw [div_eq_mul_inv, mul_inv_cancel two_ne_zero]
      rw [h0, h1, zero_add]
  have h_proj_orth :
      m111_evenParityProjector (m111_cooperPairParitySign (F := F) n) *
        m111_oddParityProjector (m111_cooperPairParitySign (F := F) n) = 0 := by
    unfold m111_evenParityProjector m111_oddParityProjector m111_cooperPairParitySign
    cases m111_intOddParity n with
    | false =>
      change (((1 : F) + 1) / 2) * (((1 : F) - 1) / 2) = 0
      have h0 : ((1 : F) - 1) / 2 = 0 := by rw [sub_self, div_eq_mul_inv, zero_mul]
      rw [h0, mul_zero]
    | true =>
      change (((1 : F) + (-1)) / 2) * (((1 : F) - (-1)) / 2) = 0
      have h0 : ((1 : F) + (-1)) / 2 = 0 := by rw [add_neg_cancel, div_eq_mul_inv, zero_mul]
      rw [h0, zero_mul]
  exact ⟨h_plus_bool, h_minus_bool, ⟨h_plus_sign, h_minus_sign⟩, ⟨h_flip_sign, h_flip_ne⟩,
    ⟨h_proj_sum, h_proj_orth⟩⟩

/-- **Theorem 111.6 (`invented_m111_bifluxon_half_offset_charge_and_fluxon_parity_duality`)**:
    On a Bifluxon superconducting island biased at half-offset Cooper-pair gate charge `n_g = 1 / 2`,
    electrostatic charging energy `4 E_C (n - 1/2)^2` is invariant under charge reflection `n ↦ 1 - n`
    and strictly degenerate between `n = 0` (`0e`) and `n = 1` (`2e`) at energy `E_C`, mirroring
    the dual `0 / π` flux-parity degeneracy `-2 E_{J2}` of `m111_pureQuartetPotential`. -/
theorem invented_m111_bifluxon_half_offset_charge_and_fluxon_parity_duality
    (E_C E_J2 n : F) :
    (sq ((0 : F) - 1 / 2) = 1 / 4 ∧ sq ((1 : F) - 1 / 2) = 1 / 4) ∧
    (m111_islandChargingEnergy E_C (1 - n) (1 / 2) = m111_islandChargingEnergy E_C n (1 / 2)) ∧
    (m111_islandChargingEnergy E_C 0 (1 / 2) = E_C ∧
      m111_islandChargingEnergy E_C 1 (1 / 2) = E_C) ∧
    (m111_islandChargingEnergy E_C 0 (1 / 2) = m111_islandChargingEnergy E_C 1 (1 / 2)) ∧
    (m111_pureQuartetPotential E_J2 1 = -2 * E_J2) := by
  have h_quarter : sq ((1 : F) / 2) = 1 / 4 := by
    apply eq_of_mul_right_cancel four_ne_zero
    rw [mul_comm (sq ((1 : F) / 2)) 4, m111_four_mul_sq_half,
        div_mul_cancel 1 four_ne_zero]
  have h_sq0 : sq ((0 : F) - 1 / 2) = 1 / 4 := by
    rw [sub_eq_add_neg, zero_add, m111_sq_neg, h_quarter]
  have h_sq1 : sq ((1 : F) - 1 / 2) = 1 / 4 := by
    rw [m111_one_sub_half, h_quarter]
  have h_refl :
      m111_islandChargingEnergy E_C (1 - n) (1 / 2) =
        m111_islandChargingEnergy E_C n (1 / 2) := by
    unfold m111_islandChargingEnergy
    have h_arg : (1 - n) - 1 / 2 = -(n - 1 / 2) := by
      calc (1 - n) - 1 / 2
        _ = (1 + (-n)) + (-(1 / 2)) := by rw [sub_eq_add_neg, sub_eq_add_neg]
        _ = (1 + (-(1 / 2))) + (-n) := by
            rw [add_assoc 1 (-n) (-(1 / 2)), add_comm (-n) (-(1 / 2)),
                ← add_assoc 1 (-(1 / 2)) (-n)]
        _ = (1 - 1 / 2) - n := by rw [← sub_eq_add_neg, ← sub_eq_add_neg]
        _ = 1 / 2 - n := by rw [m111_one_sub_half]
        _ = -(n - 1 / 2) := (neg_sub n (1 / 2)).symm
    rw [h_arg, m111_sq_neg]
  have h_u0 : m111_islandChargingEnergy E_C 0 (1 / 2) = E_C := by
    unfold m111_islandChargingEnergy
    rw [h_sq0, mul_comm 4 E_C, mul_assoc E_C 4 (1 / 4),
        mul_div_cancel_left 1 four_ne_zero, mul_one]
  have h_u1 : m111_islandChargingEnergy E_C 1 (1 / 2) = E_C := by
    unfold m111_islandChargingEnergy
    rw [h_sq1, mul_comm 4 E_C, mul_assoc E_C 4 (1 / 4),
        mul_div_cancel_left 1 four_ne_zero, mul_one]
  have h_flux : m111_pureQuartetPotential E_J2 1 = -2 * E_J2 := by
    unfold m111_pureQuartetPotential
    exact mul_one (-2 * E_J2)
  exact ⟨⟨h_sq0, h_sq1⟩, h_refl, ⟨h_u0, h_u1⟩, h_u0.trans h_u1.symm, h_flux⟩

/-- **Theorem 111.7 (`invented_m111_kerr_cat_factored_hamiltonian_exact_zero_energy_coherent_ground_manifold`)**:
    For the rotating-frame Kerr-cat Hamiltonian `H_KC(z, α) = K |z^2 - α^2|^2` over `F × F` with
    `K > 0`, `0 ≤ H_KC(z, α)` holds for all coherent amplitudes `z`, and `H_KC(z, α) = 0` holds
    **if and only if** `z = +α` or `z = -α`, establishing an exact two-fold degenerate coherent
    ground-state manifold `{|+α⟩, |-α⟩}` for every `α ≠ (0, 0)`. -/
theorem invented_m111_kerr_cat_factored_hamiltonian_exact_zero_energy_coherent_ground_manifold
    {K : F} (hK : (0 : F) < K) (z alpha : F × F) :
    ((0 : F) ≤ m111_kerrCatHamiltonian K z alpha) ∧
    (m111_kerrCatHamiltonian K z alpha = 0 ↔ (z = alpha ∨ z = m111_cNeg alpha)) ∧
    (alpha ≠ (0, 0) → alpha ≠ m111_cNeg alpha) := by
  have h_nn : (0 : F) ≤ m111_kerrCatHamiltonian K z alpha := by
    unfold m111_kerrCatHamiltonian
    exact mul_nonneg (le_of_lt hK)
      (m111_cNormSq_nonneg_and_eq_zero_iff (m111_cSub (m111_cSq z) (m111_cSq alpha))).1
  have hK_ne : K ≠ 0 := ne_of_gt hK
  have h_iff :
      m111_kerrCatHamiltonian K z alpha = 0 ↔ (z = alpha ∨ z = m111_cNeg alpha) := by
    unfold m111_kerrCatHamiltonian
    rw [m111_cSq_sub_cSq_factor z alpha, m111_cNormSq_mul]
    constructor
    · intro h0
      cases m111_mul_eq_zero_iff.mp h0 with
      | inl hK0 => exact False.elim (hK_ne hK0)
      | inr hprod0 =>
        cases m111_mul_eq_zero_iff.mp hprod0 with
        | inl h_sub0 =>
          have hc := (m111_cNormSq_nonneg_and_eq_zero_iff (m111_cSub z alpha)).2.mp h_sub0
          exact Or.inl ((m111_cSub_cAdd_eq_zero_iff z alpha).1.mp hc)
        | inr h_add0 =>
          have hc := (m111_cNormSq_nonneg_and_eq_zero_iff (m111_cAdd z alpha)).2.mp h_add0
          exact Or.inr ((m111_cSub_cAdd_eq_zero_iff z alpha).2.1.mp hc)
    · intro hor
      cases hor with
      | inl h_pos =>
        have hc : m111_cSub z alpha = (0, 0) := (m111_cSub_cAdd_eq_zero_iff z alpha).1.mpr h_pos
        have hn : m111_cNormSq (m111_cSub z alpha) = 0 :=
          (m111_cNormSq_nonneg_and_eq_zero_iff (m111_cSub z alpha)).2.mpr hc
        rw [hn, zero_mul, mul_zero]
      | inr h_neg =>
        have hc : m111_cAdd z alpha = (0, 0) :=
          (m111_cSub_cAdd_eq_zero_iff z alpha).2.1.mpr h_neg
        have hn : m111_cNormSq (m111_cAdd z alpha) = 0 :=
          (m111_cNormSq_nonneg_and_eq_zero_iff (m111_cAdd z alpha)).2.mpr hc
        rw [hn, mul_zero, mul_zero]
  exact ⟨h_nn, h_iff, (m111_cSub_cAdd_eq_zero_iff z alpha).2.2⟩

/-- **Theorem 111.8 (`invented_m111_kerr_cat_autonomous_energy_gap_quadratically_grows_with_photon_number`)**:
    Around either Kerr-cat coherent well `α = (a_0, 0)` (`a_0 > 0`), shifting `z = α + dz` yields
    exact fluctuation factorization `(α + dz)^2 - α^2 = dz * (2 α + dz)` whose linearized restoring
    Hamiltonian `K |dz * (2 α)|^2 = (4 K a_0^2) |dz|^2` defines protective autonomous energy gap
    `Δ_gap = 4 K a_0^2 = 4 K n_bar`, growing quadratically with amplitude `a_0` and linearly with
    mean photon number `n_bar = a_0^2`. -/
theorem invented_m111_kerr_cat_autonomous_energy_gap_quadratically_grows_with_photon_number
    {K a_0 a_1 a_2 : F} (hK : (0 : F) < K) (ha0 : (0 : F) < a_0)
    (ha1 : (0 : F) < a_1) (ha12 : a_1 < a_2) (dz : F × F) :
    (m111_cSub (m111_cSq (m111_cAdd (a_0, (0 : F)) dz)) (m111_cSq (a_0, (0 : F))) =
      m111_cMul dz (m111_cAdd (m111_cScale 2 (a_0, (0 : F))) dz)) ∧
    (K * m111_cNormSq (m111_cMul dz (m111_cScale 2 (a_0, (0 : F)))) =
      m111_kerrCatGap K a_0 * m111_cNormSq dz) ∧
    ((0 : F) < m111_kerrCatGap K a_0) ∧
    (m111_kerrCatGap K a_1 < m111_kerrCatGap K a_2) := by
  let alpha : F × F := (a_0, 0)
  have h_sub_cancel : m111_cSub (m111_cAdd alpha dz) alpha = dz := by
    unfold m111_cSub m111_cAdd
    have h1 : (a_0 + dz.1) - a_0 = dz.1 := by rw [add_comm a_0 dz.1, add_sub_cancel]
    have h2 : ((0 : F) + dz.2) - 0 = dz.2 := by rw [zero_add, sub_zero]
    exact Prod.ext h1 h2
  have h_add_two : m111_cAdd (m111_cAdd alpha dz) alpha =
      m111_cAdd (m111_cScale 2 alpha) dz := by
    unfold m111_cAdd m111_cScale
    have h1 : (a_0 + dz.1) + a_0 = 2 * a_0 + dz.1 := by
      rw [add_comm a_0 dz.1, add_assoc dz.1 a_0 a_0, ← m111_two_mul a_0, add_comm dz.1 (2 * a_0)]
    have h2 : ((0 : F) + dz.2) + 0 = 2 * (0 : F) + dz.2 := by
      rw [zero_add, add_zero, mul_zero, zero_add]
    exact Prod.ext h1 h2
  have h_factor :
      m111_cSub (m111_cSq (m111_cAdd alpha dz)) (m111_cSq alpha) =
        m111_cMul dz (m111_cAdd (m111_cScale 2 alpha) dz) := by
    rw [m111_cSq_sub_cSq_factor (m111_cAdd alpha dz) alpha, h_sub_cancel, h_add_two]
  have h_stiff :
      K * m111_cNormSq (m111_cMul dz (m111_cScale 2 alpha)) =
        m111_kerrCatGap K a_0 * m111_cNormSq dz := by
    unfold m111_kerrCatGap
    rw [m111_cNormSq_mul, m111_cNormSq_scale]
    have h_norm_alpha : m111_cNormSq alpha = sq a_0 := by
      unfold m111_cNormSq sq
      rw [mul_zero, add_zero]
    have h_sq2 : sq (2 : F) = 4 := m111_two_mul_two
    rw [h_norm_alpha, h_sq2]
    calc K * (m111_cNormSq dz * (4 * sq a_0))
      _ = K * ((4 * sq a_0) * m111_cNormSq dz) := by rw [mul_comm (m111_cNormSq dz)]
      _ = (K * (4 * sq a_0)) * m111_cNormSq dz := (mul_assoc K (4 * sq a_0) _).symm
      _ = ((K * 4) * sq a_0) * m111_cNormSq dz := by rw [← mul_assoc K 4 (sq a_0)]
      _ = (4 * K * sq a_0) * m111_cNormSq dz := by rw [mul_comm K 4]
  have h_gap_pos : (0 : F) < m111_kerrCatGap K a_0 := by
    unfold m111_kerrCatGap
    exact OrderedField.mul_pos (OrderedField.mul_pos four_pos hK)
      (sq_pos_of_ne_zero (ne_of_gt ha0))
  have h_gap_mono : m111_kerrCatGap K a_1 < m111_kerrCatGap K a_2 := by
    unfold m111_kerrCatGap
    exact mul_lt_mul_of_pos_left (m111_sq_lt_sq_of_pos ha1 ha12)
      (OrderedField.mul_pos four_pos hK)
  exact ⟨h_factor, h_stiff, h_gap_pos, h_gap_mono⟩

/-- **Theorem 111.9 (`invented_m111_two_photon_engineered_dissipation_preserves_photon_number_parity`)**:
    Under engineered two-photon dissipation `L_2 = κ_2 (a^2 - α^2)` (`κ_2 ≠ 0`), coherent jumps
    annihilate both cat states `z = +α` and `z = -α` (`L_2(±α) = (0, 0)`, zero steady-state heating
    of the cat manifold) while two-photon Fock emission `m + 2 ↦ m` strictly preserves photon-number
    parity `(-1)^n` (unlike single-photon loss `m + 1 ↦ m`, which inverts parity). -/
theorem invented_m111_two_photon_engineered_dissipation_preserves_photon_number_parity
    {kappa_2 : F} (hkappa : kappa_2 ≠ 0) (z alpha : F × F) (m : Nat) :
    (m111_twoPhotonJumpAmplitude kappa_2 alpha alpha = (0, 0) ∧
      m111_twoPhotonJumpAmplitude kappa_2 (m111_cNeg alpha) alpha = (0, 0)) ∧
    (m111_twoPhotonJumpAmplitude kappa_2 z alpha = (0, 0) ↔
      (z = alpha ∨ z = m111_cNeg alpha)) ∧
    (m111_natOddParity (m + 2) = m111_natOddParity m ∧
      m111_parityEigenvalue (F := F) (m111_natOddParity (m + 2)) =
        m111_parityEigenvalue (F := F) (m111_natOddParity m)) ∧
    (m111_parityEigenvalue (F := F) (m111_natOddParity (m + 1)) =
      -(m111_parityEigenvalue (F := F) (m111_natOddParity m))) := by
  have h_sub_self_c : m111_cSub (m111_cSq alpha) (m111_cSq alpha) = (0, 0) :=
    (m111_cSub_cAdd_eq_zero_iff (m111_cSq alpha) (m111_cSq alpha)).1.mpr rfl
  have h_scale_zero : m111_cScale kappa_2 (0, 0) = (0, 0) := by
    unfold m111_cScale
    change (kappa_2 * 0, kappa_2 * 0) = (0, 0)
    rw [mul_zero]
  have h_pos_ann : m111_twoPhotonJumpAmplitude kappa_2 alpha alpha = (0, 0) := by
    unfold m111_twoPhotonJumpAmplitude
    rw [h_sub_self_c, h_scale_zero]
  have h_neg_sq : m111_cSq (m111_cNeg alpha) = m111_cSq alpha := by
    unfold m111_cSq m111_cMul m111_cNeg
    change ((-alpha.1) * (-alpha.1) - (-alpha.2) * (-alpha.2),
            (-alpha.1) * (-alpha.2) + (-alpha.2) * (-alpha.1)) =
           (alpha.1 * alpha.1 - alpha.2 * alpha.2,
            alpha.1 * alpha.2 + alpha.2 * alpha.1)
    rw [neg_mul_neg, neg_mul_neg, neg_mul_neg, neg_mul_neg]
  have h_neg_ann : m111_twoPhotonJumpAmplitude kappa_2 (m111_cNeg alpha) alpha = (0, 0) := by
    unfold m111_twoPhotonJumpAmplitude
    rw [h_neg_sq, h_sub_self_c, h_scale_zero]
  have h_kernel :
      m111_twoPhotonJumpAmplitude kappa_2 z alpha = (0, 0) ↔
        (z = alpha ∨ z = m111_cNeg alpha) := by
    constructor
    · intro hL0
      unfold m111_twoPhotonJumpAmplitude m111_cScale at hL0
      let w := m111_cSub (m111_cSq z) (m111_cSq alpha)
      have hw1 : w.1 = 0 := by
        cases m111_mul_eq_zero_iff.mp (congrArg Prod.fst hL0) with
        | inl hk => exact False.elim (hkappa hk)
        | inr hw => exact hw
      have hw2 : w.2 = 0 := by
        cases m111_mul_eq_zero_iff.mp (congrArg Prod.snd hL0) with
        | inl hk => exact False.elim (hkappa hk)
        | inr hw => exact hw
      have hw0 : w = (0, 0) := Prod.ext hw1 hw2
      have hnorm0 : m111_cNormSq (m111_cSub (m111_cSq z) (m111_cSq alpha)) = 0 :=
        (m111_cNormSq_nonneg_and_eq_zero_iff w).2.mpr hw0
      rw [m111_cSq_sub_cSq_factor, m111_cNormSq_mul] at hnorm0
      cases m111_mul_eq_zero_iff.mp hnorm0 with
      | inl h1 =>
        have hc := (m111_cNormSq_nonneg_and_eq_zero_iff (m111_cSub z alpha)).2.mp h1
        exact Or.inl ((m111_cSub_cAdd_eq_zero_iff z alpha).1.mp hc)
      | inr h2 =>
        have hc := (m111_cNormSq_nonneg_and_eq_zero_iff (m111_cAdd z alpha)).2.mp h2
        exact Or.inr ((m111_cSub_cAdd_eq_zero_iff z alpha).2.1.mp hc)
    · intro hor
      cases hor with
      | inl hp =>
        rw [hp]
        exact h_pos_ann
      | inr hn =>
        rw [hn]
        exact h_neg_ann
  have h_fock2 : m111_natOddParity (m + 2) = m111_natOddParity m := by
    show Bool.not (Bool.not (m111_natOddParity m)) = m111_natOddParity m
    cases m111_natOddParity m <;> rfl
  have h_fock2_eig :
      m111_parityEigenvalue (F := F) (m111_natOddParity (m + 2)) =
        m111_parityEigenvalue (F := F) (m111_natOddParity m) := by
    rw [h_fock2]
  have h_fock1_flip :
      m111_parityEigenvalue (F := F) (m111_natOddParity (m + 1)) =
        -(m111_parityEigenvalue (F := F) (m111_natOddParity m)) := by
    show m111_parityEigenvalue (F := F) (Bool.not (m111_natOddParity m)) =
      -(m111_parityEigenvalue (F := F) (m111_natOddParity m))
    cases m111_natOddParity m with
    | false => rfl
    | true => exact (neg_neg 1).symm
  exact ⟨⟨h_pos_ann, h_neg_ann⟩, h_kernel, ⟨h_fock2, h_fock2_eig⟩, h_fock1_flip⟩

/-- **Theorem 111.10 (`invented_m111_noise_biased_cat_qubit_concatenated_repetition_code_threshold_advantage`)**:
    At repetition-code distance `d = 3`, the noise-biased cat-qubit logical error proxy
    `p_{L,biased} = 3 p_X + 3 p_Z^2` satisfies exact advantage decomposition
    `3 (p_Z + p_Z) - (3 p_X + 3 p_Z^2) = 3 (p_Z - p_X) + 3 (p_Z (1 - p_Z))` and is strictly smaller
    than the unbiased rate `3 (p_Z + p_Z)` whenever `p_X ≤ p_Z` and `0 < p_Z < 1 / 2`. -/
theorem invented_m111_noise_biased_cat_qubit_concatenated_repetition_code_threshold_advantage
    {p_X p_Z : F} (hpX_nn : (0 : F) ≤ p_X) (hpXZ : p_X ≤ p_Z)
    (hpZ_pos : (0 : F) < p_Z) (hpZ_half : p_Z < 1 / 2) :
    ((0 : F) ≤ m111_biasedRepetitionLogicalErrorD3 p_X p_Z) ∧
    (m111_unbiasedPhysicalErrorD3 p_Z - m111_biasedRepetitionLogicalErrorD3 p_X p_Z =
      3 * (p_Z - p_X) + 3 * (p_Z * (1 - p_Z))) ∧
    (m111_biasedRepetitionLogicalErrorD3 p_X p_Z < m111_unbiasedPhysicalErrorD3 p_Z) := by
  have h_nn : (0 : F) ≤ m111_biasedRepetitionLogicalErrorD3 p_X p_Z := by
    unfold m111_biasedRepetitionLogicalErrorD3
    exact add_nonneg (mul_nonneg (le_of_lt three_pos) hpX_nn)
      (mul_nonneg (le_of_lt three_pos) (sq_nonneg p_Z))
  have h_diff :
      m111_unbiasedPhysicalErrorD3 p_Z - m111_biasedRepetitionLogicalErrorD3 p_X p_Z =
        3 * (p_Z - p_X) + 3 * (p_Z * (1 - p_Z)) := by
    unfold m111_unbiasedPhysicalErrorD3 m111_biasedRepetitionLogicalErrorD3 sq
    rw [mul_add 3 p_Z p_Z, ← sub_add_sub_comm (3 * p_Z) (3 * p_X) (3 * p_Z) (3 * (p_Z * p_Z)),
        ← mul_sub 3 p_Z p_X, ← mul_sub 3 p_Z (p_Z * p_Z),
        mul_sub p_Z 1 p_Z, mul_one]
  have h_half_lt_one : (1 : F) / 2 < 1 := by
    apply lt_of_sub_pos
    rw [m111_one_sub_half]
    exact div_pos OrderedField.zero_lt_one two_pos
  have hpZ_lt_one : p_Z < 1 := OrderedField.lt_trans hpZ_half h_half_lt_one
  have h_term1_nn : (0 : F) ≤ 3 * (p_Z - p_X) :=
    mul_nonneg (le_of_lt three_pos) (hyst_sub_nonneg_iff.mpr hpXZ)
  have h_term2_pos : (0 : F) < 3 * (p_Z * (1 - p_Z)) :=
    OrderedField.mul_pos three_pos (OrderedField.mul_pos hpZ_pos (sub_pos_of_lt hpZ_lt_one))
  have h_adv : (0 : F) < m111_unbiasedPhysicalErrorD3 p_Z -
      m111_biasedRepetitionLogicalErrorD3 p_X p_Z := by
    rw [h_diff]
    exact add_pos_of_nonneg_of_pos h_term1_nn h_term2_pos
  exact ⟨h_nn, h_diff, lt_of_sub_pos h_adv⟩

/-- **Theorem 111.11 (`invented_m111_multi_loop_n_plaquette_dc_flux_bias_cancellation_sweet_spot`)**:
    In a symmetric figure-eight gradiometric `KITE` / rhombus topology (and across any `N`-cell
    counter-wound plaquette array), common-mode environmental magnetic flux `+Φ_env + (-Φ_env) = 0`
    cancels identically while a local differential bias line `Φ_diff = Φ_0 / 2` locks the device
    strictly to the half-flux quartet sweet spot independently of ambient field drift. -/
theorem invented_m111_multi_loop_n_plaquette_dc_flux_bias_cancellation_sweet_spot
    (N : Nat) (Phi_env Phi_diff Phi_0 : F) :
    (Phi_env + (-Phi_env) = 0) ∧
    (m111_gradiometricNetFlux Phi_env Phi_diff = Phi_diff) ∧
    (m111_gradiometricNetFlux Phi_env (Phi_0 / 2) = Phi_0 / 2) ∧
    (finSum N (fun _ => Phi_env + (-Phi_env)) = 0) := by
  have h_pair : Phi_env + (-Phi_env) = 0 := add_neg_cancel Phi_env
  have h_grad_all : ∀ d : F, m111_gradiometricNetFlux Phi_env d = d := fun d => by
    unfold m111_gradiometricNetFlux
    rw [add_add_add_comm, h_pair, zero_add, m111_half_add_half]
  have h_array : finSum N (fun _ => Phi_env + (-Phi_env)) = 0 := by
    calc finSum N (fun _ => Phi_env + (-Phi_env))
      _ = finSum N (fun _ => (0 : F)) := finSum_congr (fun _ => h_pair)
      _ = 0 := finSum_zero N
  exact ⟨h_pair, h_grad_all Phi_diff, h_grad_all (Phi_0 / 2), h_array⟩

/-- **Theorem 111.12 (`invented_m111_concrete_kite_quartet_bifluxon_and_kerr_cat_rational_witness`)**:
    Constructive rational witness over any `OrderedField F` simultaneously certifying:
    (1) `KITE` emergent `4e` quartet energy `E_{J2,eff} = 2 · 3^2 > 0` at `L_arm = 2, I_c = 3`,
    (2) Bifluxon `n = 0 / n = 1` exact charging degeneracy `U_C(0) = U_C(1) = 1` at `E_C = 1, n_g = 1/2`,
    (3) Kerr-cat degenerate ground manifold `H_KC(±3, 3) = 0` and protective gap
        `Δ_gap(K = 1, a_0 = 3) = 4 · (3 · 3) > 0` (`gap = 36`), and
    (4) Noise-biased `d = 3` cat-qubit logical error advantage at `p_X = 0, p_Z = 1/4`. -/
theorem invented_m111_concrete_kite_quartet_bifluxon_and_kerr_cat_rational_witness :
    (m111_kiteEmergentQuartetEnergy (2 : F) (3 : F) = 2 * (3 * 3) ∧
      (0 : F) < m111_kiteEmergentQuartetEnergy (2 : F) (3 : F)) ∧
    (m111_islandChargingEnergy (1 : F) 0 (1 / 2) = 1 ∧
      m111_islandChargingEnergy (1 : F) 1 (1 / 2) = 1) ∧
    (m111_kerrCatHamiltonian (1 : F) ((3 : F), 0) ((3 : F), 0) = 0 ∧
      m111_kerrCatHamiltonian (1 : F) (-(3 : F), 0) ((3 : F), 0) = 0 ∧
      m111_kerrCatGap (1 : F) (3 : F) = 4 * (3 * 3) ∧
      (0 : F) < m111_kerrCatGap (1 : F) (3 : F)) ∧
    (m111_biasedRepetitionLogicalErrorD3 (0 : F) (1 / 4) <
      m111_unbiasedPhysicalErrorD3 (1 / 4)) := by
  have h_kite_val : m111_kiteEmergentQuartetEnergy (2 : F) (3 : F) = 2 * (3 * 3) := rfl
  have h_kite_pos : (0 : F) < m111_kiteEmergentQuartetEnergy (2 : F) (3 : F) :=
    OrderedField.mul_pos two_pos (OrderedField.mul_pos three_pos three_pos)
  have h_bifl := invented_m111_bifluxon_half_offset_charge_and_fluxon_parity_duality
    (1 : F) (1 : F) 0
  have h_kc := invented_m111_kerr_cat_factored_hamiltonian_exact_zero_energy_coherent_ground_manifold
    OrderedField.zero_lt_one ((3 : F), (0 : F)) ((3 : F), (0 : F))
  have h_kc_pos : m111_kerrCatHamiltonian (1 : F) ((3 : F), 0) ((3 : F), 0) = 0 :=
    h_kc.2.1.mpr (Or.inl rfl)
  have h_kc_neg : m111_kerrCatHamiltonian (1 : F) (-(3 : F), 0) ((3 : F), 0) = 0 := by
    have h_neg_eq : (-(3 : F), (0 : F)) = m111_cNeg ((3 : F), 0) := by
      unfold m111_cNeg
      rw [neg_zero]
    rw [h_neg_eq]
    exact (invented_m111_kerr_cat_factored_hamiltonian_exact_zero_energy_coherent_ground_manifold
      OrderedField.zero_lt_one (m111_cNeg ((3 : F), 0)) ((3 : F), 0)).2.1.mpr (Or.inr rfl)
  have h_gap_val : m111_kerrCatGap (1 : F) (3 : F) = 4 * (3 * 3) := by
    unfold m111_kerrCatGap sq
    rw [mul_one]
  have h_gap_pos : (0 : F) < m111_kerrCatGap (1 : F) (3 : F) := by
    rw [h_gap_val]
    exact OrderedField.mul_pos four_pos (OrderedField.mul_pos three_pos three_pos)
  have h_q_pos : (0 : F) < (1 : F) / 4 := div_pos OrderedField.zero_lt_one four_pos
  have h_q_lt_half : (1 : F) / 4 < 1 / 2 := by
    apply lt_of_sub_pos
    have h_diff_q : (1 : F) / 2 - 1 / 4 = 1 / 4 := by
      apply eq_of_mul_right_cancel four_ne_zero
      rw [sub_mul, div_mul_cancel 1 four_ne_zero]
      have h_half_four : ((1 : F) / 2) * 4 = 2 := by
        rw [← m111_two_mul_two, ← mul_assoc (1 / 2) 2 2,
            div_mul_cancel 1 two_ne_zero, one_mul]
      rw [h_half_four]
      exact add_sub_cancel 1 1
    rw [h_diff_q]
    exact h_q_pos
  have h_code :=
    (invented_m111_noise_biased_cat_qubit_concatenated_repetition_code_threshold_advantage
      (le_refl (0 : F)) (le_of_lt h_q_pos) h_q_pos h_q_lt_half).2.2
  exact ⟨⟨h_kite_val, h_kite_pos⟩, h_bifl.2.2.1,
    ⟨h_kc_pos, h_kc_neg, h_gap_val, h_gap_pos⟩, h_code⟩

end CosTwoPhiQuartetRhombusKiteAndKerrCatParityProtectionModule
