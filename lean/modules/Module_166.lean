/-!
================================================================================
MODULE M166: DUAL-LYAPUNOV ALGEBRAIC BREACH OF THE OVERDAMPED THERMODYNAMIC
UNCERTAINTY RELATION IN GYRATOR-LOCALIZED RLC QUADRATURE CLOCKS
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks
(coupled series/parallel RLC Ohm-Faraday branch equations, lossless passive
Tellegen gyration, quadrature rotational torque drive, and primal/dual 4x4
Sylvester-Lyapunov covariance & Green-Kubo matrix equations) over an arbitrary
`OrderedField F` (`Init`-only, zero external imports, zero custom axioms, zero
`propext`, zero `Quot.sound`, zero `Classical.choice`, zero `sorryAx`).
================================================================================
-/

section M166DualLyapunovGyratorRLCTURBreachModule

/-- Parameters of a 2-loop underdamped RLC quadrature clock coupled by a passive
    lossless Tellegen gyrator `Rg` and non-conservative rotational drive `alpha`:
    state vector `x = (q1, q2, i1, i2)` with `dq1/dt = i1, dq2/dt = i2`,
    `L di1/dt = -R i1 + Rg i2 - q1/C + (alpha/C) q2 + e_n1`,
    `L di2/dt = -R i2 - Rg i1 - q2/C - (alpha/C) q1 + e_n2`. -/
structure m166_GyratorRLCClock (F : Type u) where
  L     : F
  R     : F
  C     : F
  Rg    : F
  alpha : F

/-- Quartic Routh-Hurwitz & Lyapunov stability discriminant
    `Delta = C * R^2 + C * R * Rg * alpha - L * alpha^2`. -/
def m166_delta {F : Type u} [OrderedField F] (P : m166_GyratorRLCClock F) : F :=
  (P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) - P.L * sq P.alpha

/-- Passive lossless Tellegen gyrator port-1 voltage `v_g1 = Rg * i2`. -/
def m166_gyratorV1 {F : Type u} [OrderedField F] (P : m166_GyratorRLCClock F) (i2 : F) : F :=
  P.Rg * i2

/-- Passive lossless Tellegen gyrator port-2 voltage `v_g2 = -(Rg * i1)`. -/
def m166_gyratorV2 {F : Type u} [OrderedField F] (P : m166_GyratorRLCClock F) (i1 : F) : F :=
  -(P.Rg * i1)

/-- Non-conservative rotational quadrature drive voltage on loop 1: `(alpha / C) * q2`. -/
def m166_rotDriveV1 {F : Type u} [OrderedField F] (P : m166_GyratorRLCClock F) (q2 : F) : F :=
  (P.alpha / P.C) * q2

/-- Non-conservative rotational quadrature drive voltage on loop 2: `-((alpha / C) * q1)`. -/
def m166_rotDriveV2 {F : Type u} [OrderedField F] (P : m166_GyratorRLCClock F) (q1 : F) : F :=
  -((P.alpha / P.C) * q1)

/-- Doubled stored electromagnetic energy `2 * E_EM = (q1^2 + q2^2) / C + L * (i1^2 + i2^2)`. -/
def m166_twoStoredEnergy {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (q1 q2 i1 i2 : F) : F :=
  (sq q1 + sq q2) / P.C + P.L * (sq i1 + sq i2)

/-- Constructive natural-number embedding into `OrderedField F`. -/
def m166_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m166_natF k + 1

/-- Explicit `Fin 4` state indices `0: q1, 1: q2, 2: i1, 3: i2`. -/
def m166_idx0 : Fin 4 := ⟨0, Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl))⟩
def m166_idx1 : Fin 4 := ⟨1, Nat.le.step (Nat.le.step Nat.le.refl)⟩
def m166_idx2 : Fin 4 := ⟨2, Nat.le.step Nat.le.refl⟩
def m166_idx3 : Fin 4 := ⟨3, Nat.le.refl⟩

/-- 4D state vector constructor `(q1, q2, i1, i2) : Fin 4 → F`. -/
def m166_vec4 {F : Type u} (x0 x1 x2 x3 : F) (k : Fin 4) : F :=
  match k.val with
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | _ => x3

/-- 4x4 matrix multiplication `(M * N)_{r,c} = ∑_{k < 4} M_{r,k} * N_{k,c}` via `finSum 4`. -/
def m166_matMul {F : Type u} [OrderedField F]
    (M N : Fin 4 → Fin 4 → F) (r c : Fin 4) : F :=
  finSum 4 (fun k => M r k * N k c)

/-- 4x4 matrix transpose `(M^\top)_{r,c} = M_{c,r}`. -/
def m166_matTranspose {F : Type u} (M : Fin 4 → Fin 4 → F) (r c : Fin 4) : F :=
  M c r

/-- 4x4 matrix trace `Tr(M) = ∑_{k < 4} M_{k,k}` via `finSum 4`. -/
def m166_matTrace {F : Type u} [OrderedField F] (M : Fin 4 → Fin 4 → F) : F :=
  finSum 4 (fun k => M k k)

/-- 4x4 quadratic / bilinear form `x^\top M x = ∑_{r < 4} x_r * (∑_{c < 4} M_{r,c} * x_c)`. -/
def m166_quadForm4 {F : Type u} [OrderedField F]
    (M : Fin 4 → Fin 4 → F) (x : Fin 4 → F) : F :=
  finSum 4 (fun r => x r * finSum 4 (fun c => M r c * x c))

/-- 4x4 state drift matrix `A` of the 2-loop gyrator-coupled RLC quadrature clock. -/
def m166_driftA {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (r c : Fin 4) : F :=
  match r.val, c.val with
  | 0, 2 => 1
  | 1, 3 => 1
  | 2, 0 => -(1 / (P.L * P.C))
  | 2, 1 => P.alpha / (P.L * P.C)
  | 2, 2 => -(P.R / P.L)
  | 2, 3 => P.Rg / P.L
  | 3, 0 => -(P.alpha / (P.L * P.C))
  | 3, 1 => -(1 / (P.L * P.C))
  | 3, 2 => -(P.Rg / P.L)
  | 3, 3 => -(P.R / P.L)
  | _, _ => 0

/-- 4x4 two-bath Johnson-Nyquist diffusion matrix `D(theta1, theta2) = diag(0, 0, R*theta1/L^2, R*theta2/L^2)`. -/
def m166_diffusionDTwoBath {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (theta1 theta2 : F) (r c : Fin 4) : F :=
  match r.val, c.val with
  | 2, 2 => (P.R * theta1) / sq P.L
  | 3, 3 => (P.R * theta2) / sq P.L
  | _, _ => 0

/-- 4x4 isothermal equal-bath Johnson-Nyquist diffusion matrix `D(theta) = D(theta, theta)`. -/
def m166_diffusionD {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (theta : F) (r c : Fin 4) : F :=
  m166_diffusionDTwoBath P theta theta r c

/-- 4x4 symmetric rotational work-rate matrix `Ms` such that `W_dot = x^\top Ms x = (alpha/C)*(q2*i1 - q1*i2)`. -/
def m166_workMatrixMs {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (r c : Fin 4) : F :=
  let m0 := P.alpha / (2 * P.C)
  match r.val, c.val with
  | 0, 3 => -m0
  | 3, 0 => -m0
  | 1, 2 => m0
  | 2, 1 => m0
  | _, _ => 0

/-- Primal Sylvester-Lyapunov residual `(A * S + S * A^\top + 2 * D)_{r,c}`. -/
def m166_primalLyapunovRes {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (S D : Fin 4 → Fin 4 → F) (r c : Fin 4) : F :=
  (m166_matMul (m166_driftA P) S r c +
   m166_matMul S (m166_matTranspose (m166_driftA P)) r c) +
  2 * D r c

/-- Dual Green-Kubo Sylvester-Lyapunov residual `(A^\top * J + J * A + Ms)_{r,c}`. -/
def m166_dualLyapunovRes {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (J : Fin 4 → Fin 4 → F) (r c : Fin 4) : F :=
  (m166_matMul (m166_matTranspose (m166_driftA P)) J r c +
   m166_matMul J (m166_driftA P) r c) +
  m166_workMatrixMs P r c

/-- Exact 4x4 stationary Primal Lyapunov covariance matrix `Sigma(theta)` at equal bath temperature `theta`. -/
def m166_primalSigma {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (theta : F) (r c : Fin 4) : F :=
  let d := m166_delta P
  let sqq := (sq P.C * sq P.R * theta) / d
  let sperp := (P.C * P.R * P.alpha * theta) / d
  let sii := (P.C * P.R * (P.R + P.Rg * P.alpha) * theta) / (P.L * d)
  match r.val, c.val with
  | 0, 0 => sqq
  | 1, 1 => sqq
  | 0, 3 => -sperp
  | 3, 0 => -sperp
  | 1, 2 => sperp
  | 2, 1 => sperp
  | 2, 2 => sii
  | 3, 3 => sii
  | _, _ => 0

/-- Exact 4x4 anti-symmetric differential-bath covariance matrix `Sigma_diff(dth)`
    solving `A * Sigma_diff + Sigma_diff * A^\top + 2 * diag(0, 0, R*dth/L^2, -R*dth/L^2) = 0`. -/
def m166_primalSigmaDiff {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (dth : F) (r c : Fin 4) : F :=
  let denomQ := (sq P.R + sq P.Rg) * (1 + sq P.alpha)
  let denomI := P.L * (sq P.R + sq P.Rg)
  let dqq := (P.C * P.R * (P.R - P.Rg * P.alpha) * dth) / denomQ
  let dq12 := -((P.C * P.R * (P.R * P.alpha + P.Rg) * dth) / denomQ)
  let dii := (sq P.R * dth) / denomI
  let di23 := -((P.R * P.Rg * dth) / denomI)
  match r.val, c.val with
  | 0, 0 => dqq
  | 1, 1 => -dqq
  | 0, 1 => dq12
  | 1, 0 => dq12
  | 2, 2 => dii
  | 3, 3 => -dii
  | 2, 3 => di23
  | 3, 2 => di23
  | _, _ => 0

/-- Exact 4x4 general two-bath stationary covariance `Sigma_12(theta1, theta2)`
    constructed via common/differential bath superposition. -/
def m166_primalSigmaTwoBath {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (theta1 theta2 : F) (r c : Fin 4) : F :=
  m166_primalSigma P ((theta1 + theta2) / 2) r c +
  m166_primalSigmaDiff P ((theta1 - theta2) / 2) r c

/-- Exact 4x4 Dual Green-Kubo Lyapunov matrix `J` solving `A^\top * J + J * A + Ms = 0`. -/
def m166_dualJ {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (r c : Fin 4) : F :=
  let d := m166_delta P
  let jqq := (P.alpha * ((P.C * sq P.R * P.alpha - P.C * P.R * P.Rg) + P.L * P.alpha)) / (2 * P.C * d)
  let jpar := (P.L * P.R * sq P.alpha) / (2 * d)
  let jperp := (P.L * P.R * P.alpha) / (2 * d)
  let jii := (sq P.L * sq P.alpha) / (2 * d)
  match r.val, c.val with
  | 0, 0 => jqq
  | 1, 1 => jqq
  | 0, 2 => jpar
  | 2, 0 => jpar
  | 1, 3 => jpar
  | 3, 1 => jpar
  | 0, 3 => -jperp
  | 3, 0 => -jperp
  | 1, 2 => jperp
  | 2, 1 => jperp
  | 2, 2 => jii
  | 3, 3 => jii
  | _, _ => 0

/-- Monic quartic characteristic polynomial coefficients `a3, a2, a1, a0` of `det(sI - A)`
    from the complex-pair block factorization `(s^2 + (R/L)s + 1/(LC))^2 + ((Rg/L)s + alpha/(LC))^2`. -/
def m166_charA3 {F : Type u} [OrderedField F] (P : m166_GyratorRLCClock F) : F :=
  (2 * P.R) / P.L

def m166_charA2 {F : Type u} [OrderedField F] (P : m166_GyratorRLCClock F) : F :=
  (P.C * (sq P.R + sq P.Rg) + 2 * P.L) / (P.C * sq P.L)

def m166_charA1 {F : Type u} [OrderedField F] (P : m166_GyratorRLCClock F) : F :=
  (2 * (P.R + P.Rg * P.alpha)) / (P.C * sq P.L)

def m166_charA0 {F : Type u} [OrderedField F] (P : m166_GyratorRLCClock F) : F :=
  (1 + sq P.alpha) / (sq P.C * sq P.L)

/-- Quartic Routh-Hurwitz principal determinants `H1, H2, H3, H4`. -/
def m166_hurwitzH1 {F : Type u} [OrderedField F] (P : m166_GyratorRLCClock F) : F :=
  m166_charA3 P

def m166_hurwitzH2 {F : Type u} [OrderedField F] (P : m166_GyratorRLCClock F) : F :=
  m166_charA3 P * m166_charA2 P - m166_charA1 P

def m166_hurwitzH3 {F : Type u} [OrderedField F] (P : m166_GyratorRLCClock F) : F :=
  m166_charA1 P * m166_hurwitzH2 P - sq (m166_charA3 P) * m166_charA0 P

def m166_hurwitzH4 {F : Type u} [OrderedField F] (P : m166_GyratorRLCClock F) : F :=
  m166_charA0 P * m166_hurwitzH3 P

/-- Leading Sylvester principal minors `det_1, det_2, det_3, det_4` of `m166_primalSigma P theta`. -/
def m166_sylvesterMinor1 {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (theta : F) : F :=
  m166_primalSigma P theta m166_idx0 m166_idx0

def m166_sylvesterMinor2 {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (theta : F) : F :=
  let S := m166_primalSigma P theta
  S m166_idx0 m166_idx0 * S m166_idx1 m166_idx1 - sq (S m166_idx0 m166_idx1)

def m166_sylvesterMinor3 {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (theta : F) : F :=
  let S := m166_primalSigma P theta
  S m166_idx0 m166_idx0 * (S m166_idx1 m166_idx1 * S m166_idx2 m166_idx2 - sq (S m166_idx1 m166_idx2))

def m166_sylvesterMinor4 {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (theta : F) : F :=
  let S := m166_primalSigma P theta
  sq (S m166_idx0 m166_idx0 * S m166_idx2 m166_idx2 - sq (S m166_idx1 m166_idx2))

/-- Mean rotational work power `<W_dot> = Tr(Ms * Sigma)`. -/
def m166_meanWorkRate {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (theta : F) : F :=
  m166_matTrace (m166_matMul (m166_workMatrixMs P) (m166_primalSigma P theta))

/-- Mean net heat dissipation rate `<Q_dot>` delivered into the two Johnson-Nyquist resistor baths:
    `(R * Sigma_{22} - R * theta / L) + (R * Sigma_{33} - R * theta / L)`. -/
def m166_meanHeatRate {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (theta : F) : F :=
  let S := m166_primalSigma P theta
  (P.R * S m166_idx2 m166_idx2 - (P.R * theta) / P.L) +
  (P.R * S m166_idx3 m166_idx3 - (P.R * theta) / P.L)

/-- Steady-state dimensionless entropy production rate `sigma_dot = <Q_dot> / theta`. -/
def m166_entropyProdRate {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (theta : F) : F :=
  m166_meanHeatRate P theta / theta

/-- Asymptotic work diffusion rate `2 * D_W = 4 * Tr((Sigma * Ms * Sigma) * J)` via Wick-Isserlis
    and the Dual Green-Kubo Lyapunov matrix `J`. -/
def m166_twoWorkDiffusion {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (theta : F) : F :=
  let S := m166_primalSigma P theta
  let SMS := m166_matMul (m166_matMul S (m166_workMatrixMs P)) S
  4 * m166_matTrace (m166_matMul SMS (m166_dualJ P))

/-- Operational Thermodynamic Uncertainty Product `Q_TUR = ((2 * D_W) * sigma_dot) / <W_dot>^2`. -/
def m166_turOperational {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (theta : F) : F :=
  (m166_twoWorkDiffusion P theta * m166_entropyProdRate P theta) /
    sq (m166_meanWorkRate P theta)

/-- Closed-form temperature-independent rational TUR formula:
    `2 * C * R * (C * R^3 * (1 + alpha^2) + 3 * L * R * alpha^2 + L * Rg * alpha^3) / Delta^2`. -/
def m166_turClosedForm {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) : F :=
  (2 * P.C * P.R *
    ((P.C * (P.R * sq P.R) * (1 + sq P.alpha) + 3 * (P.L * P.R * sq P.alpha)) +
     P.L * P.Rg * (P.alpha * sq P.alpha))) /
    sq (m166_delta P)

/-- Universal Lorentz-gyrator TUR lower envelope `2 * R^2 / (R^2 + Rg^2)`. -/
def m166_lorentzTurEnvelope {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) : F :=
  (2 * sq P.R) / (sq P.R + sq P.Rg)

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC, FIN-4 & MATRIX HELPERS (ZERO AXIOMS)
-- ============================================================================

private theorem m166_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m166_natF (a + b) : F) = m166_natF a + m166_natF b
  | 0 => by
      have h0 : (m166_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m166_natF (a + Nat.succ b) : F) = m166_natF (a + b) + 1 := rfl
      have hsb : (m166_natF (Nat.succ b) : F) = m166_natF b + 1 := rfl
      rw [hs, hsb, m166_natF_add a b, add_assoc]

private theorem m166_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m166_natF (a * b) : F) = m166_natF a * m166_natF b
  | 0 => by
      have h0 : (m166_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m166_natF (a * Nat.succ b) : F) = m166_natF (a * b + a) := rfl
      have hsb : (m166_natF (Nat.succ b) : F) = m166_natF b + 1 := rfl
      rw [hm, m166_natF_add (a * b) a, m166_natF_mul a b, hsb, mul_add, mul_one]

private theorem m166_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m166_natF (Nat.succ k)
  | 0 => by
      have h1 : (m166_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m166_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m166_eq_zero_of_mul_left {F : Type u} [OrderedField F]
    {k x : F} (hk : k ≠ 0) (h : k * x = 0) : x = 0 := by
  calc
    x = (inv k * k) * x := by rw [inv_mul_cancel hk, one_mul]
    _ = inv k * (k * x) := mul_assoc (inv k) k x
    _ = 0 := by rw [h, mul_zero]

private theorem m166_div_eq_of_mul_eq {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) (h : b * c = a) : a / b = c :=
  ((eq_div_iff_mul_eq hb).mpr h).symm

private theorem m166_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m166_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m166_div_add_div_same {F : Type u} [OrderedField F]
    (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]

private theorem m166_div_sub_div_same {F : Type u} [OrderedField F]
    (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]

private theorem m166_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b :=
  m166_div_mul_div a a hb hb

private theorem m166_sq_mul {F : Type u} [OrderedField F] (a b : F) :
    sq (a * b) = sq a * sq b :=
  mul_mul_mul_comm a b a b

private theorem m166_two_mul {F : Type u} [OrderedField F] (x : F) :
    (2 : F) * x = x + x := by
  have h2 : (2 : F) = 1 + 1 := rfl
  rw [h2, add_mul, one_mul]

private theorem m166_four_eq_two_mul_two {F : Type u} [OrderedField F] :
    (4 : F) = 2 * 2 := by
  have h4 : (4 : F) = 2 + 2 := rfl
  rw [h4, ← m166_two_mul 2]

private theorem m166_scale_div {F : Type u} [OrderedField F]
    {k b : F} (a : F) (hk : k ≠ 0) (hb : b ≠ 0) :
    a / b = (k * a) / (k * b) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hk hb)).mpr
  calc
    (k * b) * (a / b) = k * (b * (a / b)) := mul_assoc k b (a / b)
    _ = k * a := by rw [mul_div_cancel_left a hb]

private theorem m166_finSum4 {F : Type u} [OrderedField F] (f : Fin 4 → F) :
    finSum 4 f = ((f m166_idx0 + f m166_idx1) + f m166_idx2) + f m166_idx3 := by
  show (((0 + f m166_idx0) + f m166_idx1) + f m166_idx2) + f m166_idx3 =
       ((f m166_idx0 + f m166_idx1) + f m166_idx2) + f m166_idx3
  rw [zero_add]

private theorem m166_fin4_cases {Q : Fin 4 → Prop}
    (h0 : Q m166_idx0) (h1 : Q m166_idx1) (h2 : Q m166_idx2) (h3 : Q m166_idx3) :
    ∀ r : Fin 4, Q r := by
  intro r
  cases lt_or_eq_of_lt_succ r.isLt with
  | inr heq3 =>
      have hr : r = m166_idx3 := fin_eq_of_val_eq heq3
      rw [hr]
      exact h3
  | inl hlt3 =>
      cases lt_or_eq_of_lt_succ hlt3 with
      | inr heq2 =>
          have hr : r = m166_idx2 := fin_eq_of_val_eq heq2
          rw [hr]
          exact h2
      | inl hlt2 =>
          cases lt_or_eq_of_lt_succ hlt2 with
          | inr heq1 =>
              have hr : r = m166_idx1 := fin_eq_of_val_eq heq1
              rw [hr]
              exact h1
          | inl hlt1 =>
              cases lt_or_eq_of_lt_succ hlt1 with
              | inr heq0 =>
                  have hr : r = m166_idx0 := fin_eq_of_val_eq heq0
                  rw [hr]
                  exact h0
              | inl hlt0 =>
                  exact False.elim (not_lt_zero hlt0)

private theorem m166_matMul_transpose_sym {F : Type u} [OrderedField F]
    (A S : Fin 4 → Fin 4 → F)
    (hS : ∀ r c : Fin 4, S r c = S c r)
    (r c : Fin 4) :
    m166_matMul S (m166_matTranspose A) r c = m166_matMul A S c r := by
  unfold m166_matMul m166_matTranspose
  apply finSum_congr
  intro k
  rw [hS r k, mul_comm]

private theorem m166_primalRes_sym {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (S D : Fin 4 → Fin 4 → F)
    (hS : ∀ r c : Fin 4, S r c = S c r)
    (hD : ∀ r c : Fin 4, D r c = D c r)
    (r c : Fin 4) :
    m166_primalLyapunovRes P S D c r = m166_primalLyapunovRes P S D r c := by
  unfold m166_primalLyapunovRes
  rw [m166_matMul_transpose_sym (m166_driftA P) S hS c r]
  rw [m166_matMul_transpose_sym (m166_driftA P) S hS r c]
  rw [add_comm (m166_matMul (m166_driftA P) S c r) (m166_matMul (m166_driftA P) S r c), hD c r]

-- ============================================================================
-- THEOREM 1: PASSIVE TELLEGEN GYRATOR ZERO POWER & QUADRATURE WORK BILINEARITY
-- ============================================================================
/-- **Theorem 1 (`m166_tellegen_gyrator_zero_power_and_quadrature_work_bilinear`)**:
    From raw branch equations alone:
    1. The passive 2-port Tellegen gyrator (`v_g1 = Rg * i2, v_g2 = -Rg * i1`) dissipates
       identically ZERO instantaneous electrical power (`v_g1 * i1 + v_g2 * i2 = 0`) for all `(i1, i2)`.
    2. The symmetric work matrix `Ms` satisfies `Ms^\top = Ms` and evaluates the exact quadrature
       rotational drive power `x^\top Ms x = v_rot1 * i1 + v_rot2 * i2 = (alpha / C) * (q2 * i1 - q1 * i2)`.
    3. Doubled stored electromagnetic energy `2 * E_EM` is non-negative when `L, C > 0`. -/
theorem m166_tellegen_gyrator_zero_power_and_quadrature_work_bilinear
    {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F)
    (hL : (0 : F) < P.L)
    (hC : (0 : F) < P.C) :
    (∀ i1 i2 : F, m166_gyratorV1 P i2 * i1 + m166_gyratorV2 P i1 * i2 = 0) ∧
    (∀ r c : Fin 4, m166_workMatrixMs P r c = m166_workMatrixMs P c r) ∧
    (∀ q1 q2 i1 i2 : F,
      m166_quadForm4 (m166_workMatrixMs P) (m166_vec4 q1 q2 i1 i2) =
        m166_rotDriveV1 P q2 * i1 + m166_rotDriveV2 P q1 * i2 ∧
      m166_rotDriveV1 P q2 * i1 + m166_rotDriveV2 P q1 * i2 =
        (P.alpha / P.C) * (q2 * i1 - q1 * i2)) ∧
    (∀ q1 q2 i1 i2 : F, (0 : F) ≤ m166_twoStoredEnergy P q1 q2 i1 i2) := by
  have hGyrZero : ∀ i1 i2 : F, m166_gyratorV1 P i2 * i1 + m166_gyratorV2 P i1 * i2 = 0 := by
    intro i1 i2
    unfold m166_gyratorV1 m166_gyratorV2
    rw [neg_mul, mul_assoc P.Rg i2 i1, mul_comm i2 i1, ← mul_assoc P.Rg i1 i2, add_neg_cancel]

  have hMsSym : ∀ r c : Fin 4, m166_workMatrixMs P r c = m166_workMatrixMs P c r := by
    apply m166_fin4_cases <;> (apply m166_fin4_cases <;> rfl)

  have hCNe : P.C ≠ 0 := ne_of_gt hC

  have hWorkId : ∀ q1 q2 i1 i2 : F,
      m166_quadForm4 (m166_workMatrixMs P) (m166_vec4 q1 q2 i1 i2) =
        m166_rotDriveV1 P q2 * i1 + m166_rotDriveV2 P q1 * i2 ∧
      m166_rotDriveV1 P q2 * i1 + m166_rotDriveV2 P q1 * i2 =
        (P.alpha / P.C) * (q2 * i1 - q1 * i2) := by
    intro q1 q2 i1 i2
    have hDrv : m166_rotDriveV1 P q2 * i1 + m166_rotDriveV2 P q1 * i2 =
        (P.alpha / P.C) * (q2 * i1 - q1 * i2) := by
      unfold m166_rotDriveV1 m166_rotDriveV2
      rw [neg_mul, mul_assoc (P.alpha / P.C) q2 i1, mul_assoc (P.alpha / P.C) q1 i2]
      rw [← sub_eq_add_neg, ← mul_sub]
    refine ⟨?_, hDrv⟩
    rw [hDrv]
    unfold m166_quadForm4
    rw [m166_finSum4, m166_finSum4, m166_finSum4, m166_finSum4, m166_finSum4]
    let m0 := P.alpha / (2 * P.C)
    show ((q1 * (((0 * q1 + 0 * q2) + 0 * i1) + (-m0) * i2) +
           q2 * (((0 * q1 + 0 * q2) + m0 * i1) + 0 * i2)) +
          i1 * (((0 * q1 + m0 * q2) + 0 * i1) + 0 * i2)) +
         i2 * ((((-m0) * q1 + 0 * q2) + 0 * i1) + 0 * i2) =
         (P.alpha / P.C) * (q2 * i1 - q1 * i2)
    repeat rw [zero_mul]
    repeat rw [add_zero]
    repeat rw [zero_add]
    have hm2 : 2 * m0 = P.alpha / P.C := by
      show 2 * (P.alpha / (2 * P.C)) = P.alpha / P.C
      rw [m166_mul_div_assoc 2 P.alpha (2 * P.C)]
      apply m166_div_eq_of_mul_eq (mul_ne_zero two_ne_zero hCNe)
      calc
        (2 * P.C) * (P.alpha / P.C) = 2 * (P.C * (P.alpha / P.C)) := mul_assoc 2 P.C _
        _ = 2 * P.alpha := by rw [mul_div_cancel_left P.alpha hCNe]
    have hTerm0 : q1 * ((-m0) * i2) = -(m0 * (q1 * i2)) := by
      rw [neg_mul, mul_neg, ← mul_assoc q1 m0 i2, mul_comm q1 m0, mul_assoc]
    have hTerm1 : q2 * (m0 * i1) = m0 * (q2 * i1) := by
      rw [← mul_assoc q2 m0 i1, mul_comm q2 m0, mul_assoc]
    have hTerm2 : i1 * (m0 * q2) = m0 * (q2 * i1) := by
      rw [← mul_assoc i1 m0 q2, mul_comm i1 m0, mul_assoc, mul_comm i1 q2]
    have hTerm3 : i2 * ((-m0) * q1) = -(m0 * (q1 * i2)) := by
      rw [neg_mul, mul_neg, ← mul_assoc i2 m0 q1, mul_comm i2 m0, mul_assoc, mul_comm i2 q1]
    rw [hTerm0, hTerm1, hTerm2, hTerm3]
    calc
      ((-(m0 * (q1 * i2)) + m0 * (q2 * i1)) + m0 * (q2 * i1)) + (-(m0 * (q1 * i2)))
        = (m0 * (q2 * i1) + m0 * (q2 * i1)) + (-(m0 * (q1 * i2)) + (-(m0 * (q1 * i2)))) := by
            have hSwap4 : ∀ (u v : F), ((u + v) + v) + u = (v + v) + (u + u) := by
              intro u v
              rw [add_comm u v, add_assoc v u v, add_comm u v, ← add_assoc v v u, add_assoc (v + v) u u]
            exact hSwap4 (-(m0 * (q1 * i2))) (m0 * (q2 * i1))
      _ = (2 * m0) * (q2 * i1) - (2 * m0) * (q1 * i2) := by
            rw [← neg_add, ← m166_two_mul (m0 * (q2 * i1)), ← m166_two_mul (m0 * (q1 * i2))]
            rw [← mul_assoc 2 m0 (q2 * i1), ← mul_assoc 2 m0 (q1 * i2), ← sub_eq_add_neg]
      _ = (P.alpha / P.C) * (q2 * i1 - q1 * i2) := by
            rw [hm2, ← mul_sub]

  have hEnergyNN : ∀ q1 q2 i1 i2 : F, (0 : F) ≤ m166_twoStoredEnergy P q1 q2 i1 i2 := by
    intro q1 q2 i1 i2
    unfold m166_twoStoredEnergy
    rw [div_eq_mul_inv]
    exact add_nonneg
      (mul_nonneg (add_nonneg (sq_nonneg q1) (sq_nonneg q2)) (le_of_lt (inv_pos hC)))
      (mul_nonneg (le_of_lt hL) (add_nonneg (sq_nonneg i1) (sq_nonneg i2)))

  exact ⟨hGyrZero, hMsSym, hWorkId, hEnergyNN⟩

-- ============================================================================
-- THEOREM 2: QUARTIC ROUTH-HURWITZ STABILITY EQUIVALENCE (H1..H4 > 0 <-> Delta > 0)
-- ============================================================================
/-- **Theorem 2 (`m166_quartic_routh_hurwitz_stability_iff_delta_pos`)**:
    For the 4x4 RLC-gyrator clock drift dynamics (`L, R, C > 0` and `R + Rg * alpha > 0`):
    1. The third Hurwitz determinant satisfies the exact factored identity
       `H3 = (4 * (R^2 + Rg^2) * Delta) / (C^2 * L^5)`.
    2. All four Routh-Hurwitz determinants are strictly positive (`H1, H2, H3, H4 > 0`)
       if and only if `0 < Delta = C * R^2 + C * R * Rg * alpha - L * alpha^2`! -/
theorem m166_quartic_routh_hurwitz_stability_iff_delta_pos
    {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F)
    (hL : (0 : F) < P.L)
    (hR : (0 : F) < P.R)
    (hC : (0 : F) < P.C)
    (hA1 : (0 : F) < P.R + P.Rg * P.alpha) :
    m166_hurwitzH3 P =
      (4 * (sq P.R + sq P.Rg) * m166_delta P) / (sq P.C * (P.L * (sq P.L * sq P.L))) ∧
    (((0 : F) < m166_hurwitzH1 P ∧ (0 : F) < m166_hurwitzH2 P ∧
      (0 : F) < m166_hurwitzH3 P ∧ (0 : F) < m166_hurwitzH4 P) ↔
     (0 : F) < m166_delta P) := by
  have hLNe : P.L ≠ 0 := ne_of_gt hL
  have hCNe : P.C ≠ 0 := ne_of_gt hC
  have hL2Pos : (0 : F) < sq P.L := sq_pos_of_ne_zero hLNe
  have hL2Ne : sq P.L ≠ 0 := ne_of_gt hL2Pos
  have hC2Pos : (0 : F) < sq P.C := sq_pos_of_ne_zero hCNe
  have hC2Ne : sq P.C ≠ 0 := ne_of_gt hC2Pos
  have hCL2Ne : P.C * sq P.L ≠ 0 := mul_ne_zero hCNe hL2Ne
  have hL3Ne : P.L * sq P.L ≠ 0 := mul_ne_zero hLNe hL2Ne
  have hCL3Ne : P.C * (P.L * sq P.L) ≠ 0 := mul_ne_zero hCNe hL3Ne
  have hL4Pos : (0 : F) < sq P.L * sq P.L := OrderedField.mul_pos hL2Pos hL2Pos
  have hL4Ne : sq P.L * sq P.L ≠ 0 := ne_of_gt hL4Pos
  have hL5Pos : (0 : F) < P.L * (sq P.L * sq P.L) := OrderedField.mul_pos hL hL4Pos
  have hDen5Pos : (0 : F) < sq P.C * (P.L * (sq P.L * sq P.L)) :=
    OrderedField.mul_pos hC2Pos hL5Pos
  have hDen5Ne : sq P.C * (P.L * (sq P.L * sq P.L)) ≠ 0 := ne_of_gt hDen5Pos

  have hH2Id : m166_hurwitzH2 P =
      (2 * (P.C * P.R * (sq P.R + sq P.Rg) + P.L * (P.R - P.Rg * P.alpha))) /
        (P.C * (P.L * sq P.L)) := by
    unfold m166_hurwitzH2 m166_charA3 m166_charA2 m166_charA1
    have hProd : ((2 * P.R) / P.L) * ((P.C * (sq P.R + sq P.Rg) + 2 * P.L) / (P.C * sq P.L)) =
        ((2 * P.R) * (P.C * (sq P.R + sq P.Rg) + 2 * P.L)) / (P.C * (P.L * sq P.L)) := by
      rw [m166_div_mul_div _ _ hLNe hCL2Ne]
      have hDenSwap : P.L * (P.C * sq P.L) = P.C * (P.L * sq P.L) := by
        rw [← mul_assoc P.L P.C (sq P.L), mul_comm P.L P.C, mul_assoc]
      rw [hDenSwap]
    have hScaleA1 : (2 * (P.R + P.Rg * P.alpha)) / (P.C * sq P.L) =
        (P.L * (2 * (P.R + P.Rg * P.alpha))) / (P.C * (P.L * sq P.L)) := by
      rw [m166_scale_div (k := P.L) (2 * (P.R + P.Rg * P.alpha)) hLNe hCL2Ne]
      have hDenSwap : P.L * (P.C * sq P.L) = P.C * (P.L * sq P.L) := by
        rw [← mul_assoc P.L P.C (sq P.L), mul_comm P.L P.C, mul_assoc]
      rw [hDenSwap]
    rw [hProd, hScaleA1, m166_div_sub_div_same]
    have hNum : (2 * P.R) * (P.C * (sq P.R + sq P.Rg) + 2 * P.L) - P.L * (2 * (P.R + P.Rg * P.alpha)) =
        2 * (P.C * P.R * (sq P.R + sq P.Rg) + P.L * (P.R - P.Rg * P.alpha)) := by
      have hL1 : (2 * P.R) * (P.C * (sq P.R + sq P.Rg) + 2 * P.L) =
          2 * (P.C * P.R * (sq P.R + sq P.Rg) + P.L * (2 * P.R)) := by
        rw [mul_assoc 2 P.R _, mul_add P.R (P.C * (sq P.R + sq P.Rg)) (2 * P.L)]
        rw [← mul_assoc P.R P.C _, mul_comm P.R P.C]
        have h2LR : P.R * (2 * P.L) = P.L * (2 * P.R) := by
          rw [← mul_assoc P.R 2 P.L, mul_comm (P.R * 2) P.L, mul_comm P.R 2]
        rw [h2LR]
      have hL2a : P.L * (2 * (P.R + P.Rg * P.alpha)) = 2 * (P.L * (P.R + P.Rg * P.alpha)) := by
        rw [← mul_assoc P.L 2 _, mul_comm P.L 2, mul_assoc]
      rw [hL1, hL2a, ← mul_sub 2 _ _]
      have hInner : (P.C * P.R * (sq P.R + sq P.Rg) + P.L * (2 * P.R)) - P.L * (P.R + P.Rg * P.alpha) =
          P.C * P.R * (sq P.R + sq P.Rg) + P.L * (P.R - P.Rg * P.alpha) := by
        rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg (P.L * (2 * P.R)) _, ← mul_sub P.L _ _]
        have hSubR : 2 * P.R - (P.R + P.Rg * P.alpha) = P.R - P.Rg * P.alpha := by
          rw [m166_two_mul P.R, sub_eq_add_neg (P.R + P.R) _, neg_add]
          rw [add_assoc P.R P.R _, ← add_assoc P.R (-P.R) _, add_neg_cancel, zero_add, ← sub_eq_add_neg]
        rw [hSubR]
      rw [hInner]
    rw [hNum]

  have hH3Id : m166_hurwitzH3 P =
      (4 * (sq P.R + sq P.Rg) * m166_delta P) / (sq P.C * (P.L * (sq P.L * sq P.L))) := by
    unfold m166_hurwitzH3
    rw [hH2Id]
    unfold m166_charA1 m166_charA3 m166_charA0
    have hDenProd : (P.C * sq P.L) * (P.C * (P.L * sq P.L)) =
        sq P.C * (P.L * (sq P.L * sq P.L)) := by
      unfold sq
      rw [mul_mul_mul_comm P.C (P.L * P.L) P.C (P.L * (P.L * P.L))]
      rw [← mul_assoc (P.L * P.L) P.L (P.L * P.L), mul_comm (P.L * P.L) P.L, mul_assoc P.L (P.L * P.L) _]
    have hTermA : ((2 * (P.R + P.Rg * P.alpha)) / (P.C * sq P.L)) *
        ((2 * (P.C * P.R * (sq P.R + sq P.Rg) + P.L * (P.R - P.Rg * P.alpha))) / (P.C * (P.L * sq P.L))) =
        (4 * ((P.R + P.Rg * P.alpha) * (P.C * P.R * (sq P.R + sq P.Rg) + P.L * (P.R - P.Rg * P.alpha)))) /
          (sq P.C * (P.L * (sq P.L * sq P.L))) := by
      rw [m166_div_mul_div _ _ hCL2Ne hCL3Ne, hDenProd]
      rw [mul_mul_mul_comm 2 (P.R + P.Rg * P.alpha) 2 _, ← m166_four_eq_two_mul_two]
    have hTermB : sq ((2 * P.R) / P.L) * ((1 + sq P.alpha) / (sq P.C * sq P.L)) =
        (4 * (P.L * (sq P.R * (1 + sq P.alpha)))) / (sq P.C * (P.L * (sq P.L * sq P.L))) := by
      rw [m166_sq_div (2 * P.R) hLNe, m166_sq_mul 2 P.R]
      have hSq2 : sq (2 : F) = 4 := m166_four_eq_two_mul_two.symm
      rw [hSq2, m166_div_mul_div _ _ hL2Ne (mul_ne_zero hC2Ne hL2Ne)]
      have hDen4 : sq P.L * (sq P.C * sq P.L) = sq P.C * (sq P.L * sq P.L) := by
        rw [← mul_assoc (sq P.L) (sq P.C) (sq P.L), mul_comm (sq P.L) (sq P.C), mul_assoc]
      rw [hDen4]
      rw [m166_scale_div (k := P.L) ((4 * sq P.R) * (1 + sq P.alpha)) hLNe (mul_ne_zero hC2Ne hL4Ne)]
      have hDen5 : P.L * (sq P.C * (sq P.L * sq P.L)) = sq P.C * (P.L * (sq P.L * sq P.L)) := by
        rw [← mul_assoc P.L (sq P.C) _, mul_comm P.L (sq P.C), mul_assoc]
      have hNumB : P.L * ((4 * sq P.R) * (1 + sq P.alpha)) = 4 * (P.L * (sq P.R * (1 + sq P.alpha))) := by
        rw [mul_assoc 4 (sq P.R) _, ← mul_assoc P.L 4 _, mul_comm P.L 4, mul_assoc]
      rw [hDen5, hNumB]
    rw [hTermA, hTermB, m166_div_sub_div_same, ← mul_sub 4 _ _, mul_assoc 4 (sq P.R + sq P.Rg) (m166_delta P)]
    have hCore : (P.R + P.Rg * P.alpha) * (P.C * P.R * (sq P.R + sq P.Rg) + P.L * (P.R - P.Rg * P.alpha)) -
        P.L * (sq P.R * (1 + sq P.alpha)) =
        (sq P.R + sq P.Rg) * m166_delta P := by
      rw [mul_add (P.R + P.Rg * P.alpha) _ _]
      have hFirst : (P.R + P.Rg * P.alpha) * (P.C * P.R * (sq P.R + sq P.Rg)) =
          (sq P.R + sq P.Rg) * (P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) := by
        rw [mul_comm (P.C * P.R) (sq P.R + sq P.Rg), ← mul_assoc (P.R + P.Rg * P.alpha) (sq P.R + sq P.Rg) _]
        rw [mul_comm (P.R + P.Rg * P.alpha) (sq P.R + sq P.Rg), mul_assoc (sq P.R + sq P.Rg) _ (P.C * P.R)]
        have hDist : (P.R + P.Rg * P.alpha) * (P.C * P.R) =
            P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha)) := by
          unfold sq
          rw [mul_comm (P.R + P.Rg * P.alpha) (P.C * P.R), mul_add (P.C * P.R) P.R (P.Rg * P.alpha)]
          rw [mul_assoc P.C P.R P.R, mul_assoc P.C P.R (P.Rg * P.alpha)]
        rw [hDist]
      have hDiffSq : (P.R + P.Rg * P.alpha) * (P.R - P.Rg * P.alpha) - sq P.R * (1 + sq P.alpha) =
          -((sq P.R + sq P.Rg) * sq P.alpha) := by
        have h1 : (P.R + P.Rg * P.alpha) * (P.R - P.Rg * P.alpha) = sq P.R - sq P.Rg * sq P.alpha := by
          unfold sq
          calc
            (P.R + P.Rg * P.alpha) * (P.R - P.Rg * P.alpha)
              = (P.R + P.Rg * P.alpha) * P.R - (P.R + P.Rg * P.alpha) * (P.Rg * P.alpha) := mul_sub _ _ _
            _ = (P.R * P.R + (P.Rg * P.alpha) * P.R) -
                (P.R * (P.Rg * P.alpha) + (P.Rg * P.alpha) * (P.Rg * P.alpha)) := by rw [add_mul, add_mul]
            _ = P.R * P.R - (P.Rg * P.Rg) * (P.alpha * P.alpha) := by
                rw [mul_comm (P.Rg * P.alpha) P.R, mul_mul_mul_comm P.Rg P.alpha P.Rg P.alpha]
                rw [sub_eq_add_neg, neg_add, add_assoc (P.R * P.R) _ _, ← add_assoc (P.R * (P.Rg * P.alpha)) _ _]
                rw [add_neg_cancel, zero_add, ← sub_eq_add_neg]
        rw [h1, mul_add (sq P.R) 1 (sq P.alpha), mul_one, add_mul (sq P.R) (sq P.Rg) (sq P.alpha)]
        rw [sub_eq_add_neg (sq P.R - _) _, sub_eq_add_neg (sq P.R) _, neg_add]
        rw [add_add_add_comm (sq P.R) (-(sq P.Rg * sq P.alpha)) (-(sq P.R)) (-(sq P.R * sq P.alpha))]
        rw [add_neg_cancel, zero_add, add_comm (-(sq P.Rg * sq P.alpha)) _, ← neg_add]
      have hSecond : (P.R + P.Rg * P.alpha) * (P.L * (P.R - P.Rg * P.alpha)) -
          P.L * (sq P.R * (1 + sq P.alpha)) =
          -((sq P.R + sq P.Rg) * (P.L * sq P.alpha)) := by
        rw [← mul_assoc (P.R + P.Rg * P.alpha) P.L _, mul_comm (P.R + P.Rg * P.alpha) P.L, mul_assoc P.L _ _]
        rw [← mul_sub P.L _ _, hDiffSq, mul_neg]
        rw [← mul_assoc P.L (sq P.R + sq P.Rg) (sq P.alpha), mul_comm P.L (sq P.R + sq P.Rg), mul_assoc]
      rw [hFirst, sub_eq_add_neg (_ + _) _, add_assoc, ← sub_eq_add_neg (_ * (P.L * _)) _, hSecond]
      rw [← sub_eq_add_neg, ← mul_sub (sq P.R + sq P.Rg) _ _]
      rfl
    rw [hCore]

  have hR2Rg2Pos : (0 : F) < sq P.R + sq P.Rg :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hR)) (sq_nonneg P.Rg)
  have h4R2Rg2Pos : (0 : F) < 4 * (sq P.R + sq P.Rg) :=
    OrderedField.mul_pos four_pos hR2Rg2Pos
  have hH1Pos : (0 : F) < m166_hurwitzH1 P :=
    div_pos (OrderedField.mul_pos two_pos hR) hL
  have hCharA1Pos : (0 : F) < m166_charA1 P :=
    div_pos (OrderedField.mul_pos two_pos hA1) (OrderedField.mul_pos hC hL2Pos)
  have hCharA0Pos : (0 : F) < m166_charA0 P :=
    div_pos (add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg P.alpha))
      (OrderedField.mul_pos hC2Pos hL2Pos)

  refine ⟨hH3Id, ?_⟩
  constructor
  · intro hAll
    have hH3Pos : (0 : F) < m166_hurwitzH3 P := hAll.2.2.1
    rw [hH3Id] at hH3Pos
    have hNumPos : (0 : F) < (4 * (sq P.R + sq P.Rg)) * m166_delta P := by
      have hm := OrderedField.mul_pos hDen5Pos hH3Pos
      rw [mul_div_cancel_left _ hDen5Ne] at hm
      exact hm
    have hInvPos : (0 : F) < inv (4 * (sq P.R + sq P.Rg)) := inv_pos h4R2Rg2Pos
    have hD := OrderedField.mul_pos hInvPos hNumPos
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt h4R2Rg2Pos), one_mul] at hD
    exact hD
  · intro hDeltaPos
    have hH3Pos : (0 : F) < m166_hurwitzH3 P := by
      rw [hH3Id]
      exact div_pos (OrderedField.mul_pos h4R2Rg2Pos hDeltaPos) hDen5Pos
    have hH4Pos : (0 : F) < m166_hurwitzH4 P :=
      OrderedField.mul_pos hCharA0Pos hH3Pos
    have hA1H2Pos : (0 : F) < m166_charA1 P * m166_hurwitzH2 P := by
      have hSplit : m166_charA1 P * m166_hurwitzH2 P =
          m166_hurwitzH3 P + sq (m166_charA3 P) * m166_charA0 P := by
        unfold m166_hurwitzH3
        rw [sub_add_cancel]
      rw [hSplit]
      exact add_pos hH3Pos (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt hH1Pos)) hCharA0Pos)
    have hH2Pos : (0 : F) < m166_hurwitzH2 P := by
      have hm := OrderedField.mul_pos (inv_pos hCharA1Pos) hA1H2Pos
      rw [← mul_assoc, inv_mul_cancel (ne_of_gt hCharA1Pos), one_mul] at hm
      exact hm
    exact ⟨hH1Pos, hH2Pos, hH3Pos, hH4Pos⟩

-- ============================================================================
-- THEOREM 3: LOSSLESS GYRATOR DYNAMIC STABILIZATION OF UNSTABLE ROTATIONAL RLC
-- ============================================================================
/-- **Theorem 3 (`m166_gyrator_dynamic_stabilization_of_unstable_rotational_rlc`)**:
    When rotational torque and LC inertia satisfy `C * R^2 ≤ L * alpha^2` (`L, R, C, alpha > 0`),
    the reciprocal RLC clock (`Rg = 0`) fails Hurwitz stability (`Delta|_{Rg=0} ≤ 0`, `H3|_{Rg=0} ≤ 0`).
    Yet adding purely lossless Tellegen gyration `Rg > (L * alpha^2 - C * R^2) / (C * R * alpha)`
    strictly restores full quartic Routh-Hurwitz stability (`Delta > 0` and `H1, H2, H3, H4 > 0`)! -/
theorem m166_gyrator_dynamic_stabilization_of_unstable_rotational_rlc
    {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F)
    (hL : (0 : F) < P.L)
    (hR : (0 : F) < P.R)
    (hC : (0 : F) < P.C)
    (ha : (0 : F) < P.alpha)
    (hUnstable0 : P.C * sq P.R ≤ P.L * sq P.alpha)
    (hRg : (P.L * sq P.alpha - P.C * sq P.R) / (P.C * P.R * P.alpha) < P.Rg) :
    let P0 : m166_GyratorRLCClock F := { P with Rg := 0 }
    m166_delta P0 ≤ 0 ∧
    (0 : F) < m166_delta P ∧
    (0 : F) < m166_hurwitzH1 P ∧
    (0 : F) < m166_hurwitzH2 P ∧
    (0 : F) < m166_hurwitzH3 P ∧
    (0 : F) < m166_hurwitzH4 P := by
  intro P0
  have hD0 : m166_delta P0 ≤ 0 := by
    show (P.C * sq P.R + P.C * (P.R * ((0 : F) * P.alpha))) - P.L * sq P.alpha ≤ 0
    rw [zero_mul, mul_zero, mul_zero, add_zero]
    apply nonpos_of_neg_nonneg
    rw [neg_sub]
    exact hyst_sub_nonneg_iff.mpr hUnstable0

  have hCRaPos : (0 : F) < P.C * P.R * P.alpha :=
    OrderedField.mul_pos (OrderedField.mul_pos hC hR) ha
  have hCRaNe : P.C * P.R * P.alpha ≠ 0 := ne_of_gt hCRaPos

  have hRgNN : (0 : F) ≤ P.Rg := by
    have hNumNN : (0 : F) ≤ P.L * sq P.alpha - P.C * sq P.R :=
      hyst_sub_nonneg_iff.mpr hUnstable0
    have hThreshNN : (0 : F) ≤ (P.L * sq P.alpha - P.C * sq P.R) / (P.C * P.R * P.alpha) := by
      rw [div_eq_mul_inv]
      exact mul_nonneg hNumNN (le_of_lt (inv_pos hCRaPos))
    exact hyst_le_trans hThreshNN (le_of_lt hRg)

  have hDeltaPos : (0 : F) < m166_delta P := by
    have hm := mul_lt_mul_of_pos_left hRg hCRaPos
    rw [mul_div_cancel_left _ hCRaNe] at hm
    have hProdEq : (P.C * P.R * P.alpha) * P.Rg = P.C * (P.R * (P.Rg * P.alpha)) := by
      rw [mul_assoc P.C P.R P.alpha, mul_assoc P.C (P.R * P.alpha) P.Rg]
      rw [mul_assoc P.R P.alpha P.Rg, mul_comm P.alpha P.Rg]
    rw [hProdEq] at hm
    have hSubPos := sub_pos_of_lt hm
    have hId : P.C * (P.R * (P.Rg * P.alpha)) - (P.L * sq P.alpha - P.C * sq P.R) = m166_delta P := by
      unfold m166_delta
      rw [sub_eq_add_neg (P.C * _) (P.L * _ - _), sub_eq_add_neg (P.L * sq P.alpha) (P.C * sq P.R)]
      rw [neg_add, neg_neg, add_comm (-(P.L * sq P.alpha)) (P.C * sq P.R)]
      rw [← add_assoc, add_comm (P.C * (P.R * (P.Rg * P.alpha))) (P.C * sq P.R), ← sub_eq_add_neg]
    rw [hId] at hSubPos
    exact hSubPos

  have hA1Pos : (0 : F) < P.R + P.Rg * P.alpha :=
    add_pos_of_pos_of_nonneg hR (mul_nonneg hRgNN (le_of_lt ha))
  have hRH := (m166_quartic_routh_hurwitz_stability_iff_delta_pos P hL hR hC hA1Pos).2.mpr hDeltaPos
  exact ⟨hD0, hDeltaPos, hRH.1, hRH.2.1, hRH.2.2.1, hRH.2.2.2⟩

-- ============================================================================
-- THEOREM 4: EXACT 4x4 PRIMAL SYLVESTER-LYAPUNOV RESIDUAL VERIFICATION
-- ============================================================================
/-- **Theorem 4 (`m166_primal_lyapunov_residual_zero_equal_bath`)**:
    Whenever `L ≠ 0`, `C ≠ 0`, and `Delta ≠ 0`, the explicit 4x4 covariance matrix
    `Sigma = m166_primalSigma P theta` is symmetric and satisfies the exact 4x4 continuous-time
    Primal Sylvester-Lyapunov matrix equation `(A * Sigma + Sigma * A^\top + 2 * D)_{r,c} = 0`
    across all 16 components `(r, c) ∈ Fin 4 × Fin 4`! -/
theorem m166_primal_lyapunov_residual_zero_equal_bath
    {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F)
    (theta : F)
    (hLNe : P.L ≠ 0)
    (hCNe : P.C ≠ 0)
    (hDNe : m166_delta P ≠ 0) :
    (∀ r c : Fin 4, m166_primalSigma P theta r c = m166_primalSigma P theta c r) ∧
    (∀ r c : Fin 4,
      m166_primalLyapunovRes P (m166_primalSigma P theta) (m166_diffusionD P theta) r c = 0) := by
  have hSym : ∀ r c : Fin 4, m166_primalSigma P theta r c = m166_primalSigma P theta c r := by
    apply m166_fin4_cases <;> (apply m166_fin4_cases <;> rfl)
  have hDSym : ∀ r c : Fin 4, m166_diffusionD P theta r c = m166_diffusionD P theta c r := by
    apply m166_fin4_cases <;> (apply m166_fin4_cases <;> rfl)

  let d := m166_delta P
  let sqq := (sq P.C * sq P.R * theta) / d
  let sperp := (P.C * P.R * P.alpha * theta) / d
  let sii := (P.C * P.R * (P.R + P.Rg * P.alpha) * theta) / (P.L * d)
  have hLCNe : P.L * P.C ≠ 0 := mul_ne_zero hLNe hCNe
  have hLDNe : P.L * d ≠ 0 := mul_ne_zero hLNe hDNe
  have hLCDNe : (P.L * P.C) * d ≠ 0 := mul_ne_zero hLCNe hDNe
  have hL2Ne : sq P.L ≠ 0 := mul_ne_zero hLNe hLNe
  have hL2CLDNe : (sq P.L * P.C) * d ≠ 0 := mul_ne_zero (mul_ne_zero hL2Ne hCNe) hDNe

  have hRelA : sii + ((-(1 / (P.L * P.C))) * sqq + (P.Rg / P.L) * (-sperp)) = 0 := by
    apply m166_eq_zero_of_mul_left hLCDNe
    rw [mul_add, mul_add]
    have hT1 : ((P.L * P.C) * d) * sii = sq P.C * (P.R * (P.R + P.Rg * P.alpha) * theta) := by
      show ((P.L * P.C) * d) * ((P.C * P.R * (P.R + P.Rg * P.alpha) * theta) / (P.L * d)) = _
      have hSwap : (P.L * P.C) * d = P.C * (P.L * d) := by
        rw [mul_comm P.L P.C, mul_assoc]
      rw [hSwap, mul_assoc P.C (P.L * d) _, mul_div_cancel_left _ hLDNe]
      unfold sq
      rw [← mul_assoc P.C (P.C * P.R * (P.R + P.Rg * P.alpha)) theta]
      rw [← mul_assoc P.C (P.C * P.R) _, ← mul_assoc P.C P.C P.R, mul_assoc (P.C * P.C) P.R _]
      rw [mul_assoc (P.C * P.C) _ theta]
    have hT2 : ((P.L * P.C) * d) * ((-(1 / (P.L * P.C))) * sqq) = -(sq P.C * (sq P.R * theta)) := by
      show ((P.L * P.C) * d) * ((-(1 / (P.L * P.C))) * ((sq P.C * sq P.R * theta) / d)) = _
      rw [neg_mul, mul_neg, m166_div_mul_div _ _ hLCNe hDNe, mul_div_cancel_left _ hLCDNe, one_mul, mul_assoc]
    have hT3 : ((P.L * P.C) * d) * ((P.Rg / P.L) * (-sperp)) =
        -(sq P.C * (P.R * (P.Rg * P.alpha) * theta)) := by
      show ((P.L * P.C) * d) * ((P.Rg / P.L) * (-((P.C * P.R * P.alpha * theta) / d))) = _
      rw [mul_neg, mul_neg, m166_div_mul_div _ _ hLNe hDNe]
      have hSwap : (P.L * P.C) * d = P.C * (P.L * d) := by rw [mul_comm P.L P.C, mul_assoc]
      rw [hSwap, mul_assoc P.C (P.L * d) _, mul_div_cancel_left _ hLDNe]
      unfold sq
      rw [← mul_assoc P.Rg (P.C * P.R * P.alpha) theta, ← mul_assoc P.Rg (P.C * P.R) P.alpha]
      rw [mul_comm P.Rg (P.C * P.R), mul_assoc (P.C * P.R) P.Rg P.alpha]
      rw [← mul_assoc P.C (P.C * P.R * (P.Rg * P.alpha)) theta, ← mul_assoc P.C (P.C * P.R) _]
      rw [← mul_assoc P.C P.C P.R, mul_assoc (P.C * P.C) P.R _, mul_assoc (P.C * P.C) _ theta]
    rw [hT1, hT2, hT3, ← neg_add, ← mul_add (sq P.C) _ _]
    have hSumR : sq P.R * theta + P.R * (P.Rg * P.alpha) * theta =
        P.R * (P.R + P.Rg * P.alpha) * theta := by
      unfold sq
      rw [← add_mul, ← mul_add P.R P.R (P.Rg * P.alpha)]
    rw [hSumR, add_neg_cancel]

  have hRelB : (-(P.alpha / (P.L * P.C))) * sqq + (-(P.R / P.L)) * (-sperp) = 0 := by
    apply m166_eq_zero_of_mul_left hLCDNe
    rw [mul_add]
    have hT1 : ((P.L * P.C) * d) * ((-(P.alpha / (P.L * P.C))) * sqq) =
        -(P.alpha * (sq P.C * sq P.R * theta)) := by
      show ((P.L * P.C) * d) * ((-(P.alpha / (P.L * P.C))) * ((sq P.C * sq P.R * theta) / d)) = _
      rw [neg_mul, mul_neg, m166_div_mul_div _ _ hLCNe hDNe, mul_div_cancel_left _ hLCDNe]
    have hT2 : ((P.L * P.C) * d) * ((-(P.R / P.L)) * (-sperp)) =
        P.alpha * (sq P.C * sq P.R * theta) := by
      show ((P.L * P.C) * d) * ((-(P.R / P.L)) * (-((P.C * P.R * P.alpha * theta) / d))) = _
      rw [neg_mul_neg, m166_div_mul_div _ _ hLNe hDNe]
      have hSwap : (P.L * P.C) * d = P.C * (P.L * d) := by rw [mul_comm P.L P.C, mul_assoc]
      rw [hSwap, mul_assoc P.C (P.L * d) _, mul_div_cancel_left _ hLDNe]
      unfold sq
      rw [← mul_assoc P.R (P.C * P.R * P.alpha) theta, ← mul_assoc P.R (P.C * P.R) P.alpha]
      rw [← mul_assoc P.R P.C P.R, mul_comm P.R P.C, mul_assoc P.C P.R P.R]
      rw [← mul_assoc P.C ((P.C * (P.R * P.R)) * P.alpha) theta]
      rw [← mul_assoc P.C (P.C * (P.R * P.R)) P.alpha, ← mul_assoc P.C P.C (P.R * P.R)]
      rw [mul_comm ((P.C * P.C) * (P.R * P.R)) P.alpha, mul_assoc P.alpha _ theta]
    rw [hT1, hT2, neg_add_cancel]

  have hRelC : ((P.alpha / (P.L * P.C)) * sperp + (-(P.R / P.L)) * sii) + (P.R * theta) / sq P.L = 0 := by
    apply m166_eq_zero_of_mul_left hL2CLDNe
    rw [mul_add, mul_add]
    have hT1 : ((sq P.L * P.C) * d) * ((P.alpha / (P.L * P.C)) * sperp) =
        P.C * (P.L * sq P.alpha) * (P.R * theta) := by
      show ((sq P.L * P.C) * d) * ((P.alpha / (P.L * P.C)) * ((P.C * P.R * P.alpha * theta) / d)) = _
      rw [m166_div_mul_div _ _ hLCNe hDNe]
      have hSwap : (sq P.L * P.C) * d = P.L * ((P.L * P.C) * d) := by
        unfold sq
        rw [mul_assoc P.L P.L P.C, mul_assoc P.L (P.L * P.C) d]
      rw [hSwap, mul_assoc P.L ((P.L * P.C) * d) _, mul_div_cancel_left _ hLCDNe]
      unfold sq
      rw [← mul_assoc P.alpha (P.C * P.R * P.alpha) theta, ← mul_assoc P.alpha (P.C * P.R) P.alpha]
      rw [mul_comm P.alpha (P.C * P.R), mul_assoc (P.C * P.R) P.alpha P.alpha]
      rw [mul_assoc P.C P.R (P.alpha * P.alpha), mul_comm P.R (P.alpha * P.alpha), ← mul_assoc P.C (P.alpha * P.alpha) P.R]
      rw [← mul_assoc P.L (P.C * (P.alpha * P.alpha) * P.R) theta, ← mul_assoc P.L (P.C * (P.alpha * P.alpha)) P.R]
      rw [← mul_assoc P.L P.C (P.alpha * P.alpha), mul_comm P.L P.C, mul_assoc P.C P.L (P.alpha * P.alpha)]
      rw [mul_assoc (P.C * (P.L * (P.alpha * P.alpha))) P.R theta]
    have hT2 : ((sq P.L * P.C) * d) * ((-(P.R / P.L)) * sii) =
        -(P.C * (P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) * (P.R * theta)) := by
      show ((sq P.L * P.C) * d) * ((-(P.R / P.L)) * ((P.C * P.R * (P.R + P.Rg * P.alpha) * theta) / (P.L * d))) = _
      rw [neg_mul, mul_neg, m166_div_mul_div _ _ hLNe hLDNe]
      have hDen : P.L * (P.L * d) = sq P.L * d := by
        unfold sq
        rw [← mul_assoc P.L P.L d]
      have hSwap : (sq P.L * P.C) * d = P.C * (sq P.L * d) := by
        rw [mul_comm (sq P.L) P.C, mul_assoc]
      rw [hDen, hSwap, mul_assoc P.C (sq P.L * d) _, mul_div_cancel_left _ (mul_ne_zero hL2Ne hDNe)]
      unfold sq
      rw [← mul_assoc P.R (P.C * P.R * (P.R + P.Rg * P.alpha)) theta]
      rw [mul_comm P.R (P.C * P.R * (P.R + P.Rg * P.alpha)), mul_assoc _ P.R theta]
      rw [← mul_assoc P.C _ (P.R * theta)]
      have hDist : P.C * P.R * (P.R + P.Rg * P.alpha) =
          P.C * (P.R * P.R) + P.C * (P.R * (P.Rg * P.alpha)) := by
        rw [mul_add (P.C * P.R) P.R (P.Rg * P.alpha), mul_assoc P.C P.R P.R, mul_assoc P.C P.R _]
      rw [hDist]
    have hT3 : ((sq P.L * P.C) * d) * ((P.R * theta) / sq P.L) = P.C * d * (P.R * theta) := by
      have hSwap : (sq P.L * P.C) * d = (P.C * d) * sq P.L := by
        rw [mul_comm (sq P.L) P.C, mul_assoc P.C (sq P.L) d, mul_comm (sq P.L) d, ← mul_assoc]
      rw [hSwap, mul_assoc (P.C * d) (sq P.L) _, mul_div_cancel_left _ hL2Ne]
    rw [hT1, hT2, hT3]
    have hFact : (P.C * (P.L * sq P.alpha) * (P.R * theta) +
        -(P.C * (P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) * (P.R * theta))) +
        P.C * d * (P.R * theta) =
        (P.C * ((P.L * sq P.alpha + -(P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha)))) + d)) *
          (P.R * theta) := by
      rw [mul_add P.C _ d, mul_add P.C (P.L * sq P.alpha) _, mul_neg P.C _]
      rw [add_mul _ (P.C * d) (P.R * theta), add_mul _ _ (P.R * theta), neg_mul _ (P.R * theta)]
    rw [hFact]
    have hD0 : (P.L * sq P.alpha + -(P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha)))) + d = 0 := by
      show (P.L * sq P.alpha + -(P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha)))) +
           ((P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) - P.L * sq P.alpha) = 0
      rw [sub_eq_add_neg, add_comm (P.L * sq P.alpha) _, add_add_add_comm]
      rw [neg_add_cancel, add_neg_cancel, add_zero]
    rw [hD0, mul_zero, zero_mul]

  have hE00 : m166_primalLyapunovRes P (m166_primalSigma P theta) (m166_diffusionD P theta)
      m166_idx0 m166_idx0 = 0 := by
    unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show (((0 * sqq + 0 * 0) + 1 * 0) + 0 * (-sperp)) +
         (((sqq * 0 + 0 * 0) + 0 * 1) + (-sperp) * 0) + 2 * 0 = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [add_zero]

  have hE01 : m166_primalLyapunovRes P (m166_primalSigma P theta) (m166_diffusionD P theta)
      m166_idx0 m166_idx1 = 0 := by
    unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show (((0 * 0 + 0 * sqq) + 1 * sperp) + 0 * 0) +
         (((sqq * 0 + 0 * 0) + 0 * 0) + (-sperp) * 1) + 2 * 0 = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [one_mul]
    repeat rw [mul_one]
    repeat rw [add_zero]
    repeat rw [zero_add]
    exact add_neg_cancel sperp

  have hE02 : m166_primalLyapunovRes P (m166_primalSigma P theta) (m166_diffusionD P theta)
      m166_idx0 m166_idx2 = 0 := by
    unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show (((0 * 0 + 0 * sperp) + 1 * sii) + 0 * 0) +
         (((sqq * (-(1 / (P.L * P.C))) + 0 * (P.alpha / (P.L * P.C))) + 0 * (-(P.R / P.L))) +
          (-sperp) * (P.Rg / P.L)) + 2 * 0 = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [one_mul]
    repeat rw [add_zero]
    repeat rw [zero_add]
    rw [mul_comm sqq _, mul_comm (-sperp) _]
    exact hRelA

  have hE03 : m166_primalLyapunovRes P (m166_primalSigma P theta) (m166_diffusionD P theta)
      m166_idx0 m166_idx3 = 0 := by
    unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show (((0 * (-sperp) + 0 * 0) + 1 * 0) + 0 * sii) +
         (((sqq * (-(P.alpha / (P.L * P.C))) + 0 * (-(1 / (P.L * P.C)))) + 0 * (-(P.Rg / P.L))) +
          (-sperp) * (-(P.R / P.L))) + 2 * 0 = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [add_zero]
    repeat rw [zero_add]
    rw [mul_comm sqq _, mul_comm (-sperp) _]
    exact hRelB

  have hE11 : m166_primalLyapunovRes P (m166_primalSigma P theta) (m166_diffusionD P theta)
      m166_idx1 m166_idx1 = 0 := by
    unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show (((0 * 0 + 0 * sqq) + 0 * sperp) + 1 * 0) +
         (((0 * 0 + sqq * 0) + sperp * 0) + 0 * 1) + 2 * 0 = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [add_zero]

  have hE12 : m166_primalLyapunovRes P (m166_primalSigma P theta) (m166_diffusionD P theta)
      m166_idx1 m166_idx2 = 0 := by
    unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show (((0 * 0 + 0 * sperp) + 0 * sii) + 1 * 0) +
         (((0 * (-(1 / (P.L * P.C))) + sqq * (P.alpha / (P.L * P.C))) + sperp * (-(P.R / P.L))) +
          0 * (P.Rg / P.L)) + 2 * 0 = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [add_zero]
    repeat rw [zero_add]
    have hNegB : sqq * (P.alpha / (P.L * P.C)) + sperp * (-(P.R / P.L)) =
        -((-(P.alpha / (P.L * P.C))) * sqq + (-(P.R / P.L)) * (-sperp)) := by
      rw [neg_mul, neg_mul_neg, neg_add, neg_neg, mul_comm (P.alpha / (P.L * P.C)) sqq]
      rw [mul_neg sperp (P.R / P.L), mul_comm sperp (P.R / P.L)]
    rw [hNegB, hRelB, neg_zero]

  have hE13 : m166_primalLyapunovRes P (m166_primalSigma P theta) (m166_diffusionD P theta)
      m166_idx1 m166_idx3 = 0 := by
    unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show (((0 * (-sperp) + 0 * 0) + 0 * 0) + 1 * sii) +
         (((0 * (-(P.alpha / (P.L * P.C))) + sqq * (-(1 / (P.L * P.C)))) + sperp * (-(P.Rg / P.L))) +
          0 * (-(P.R / P.L))) + 2 * 0 = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [one_mul]
    repeat rw [add_zero]
    repeat rw [zero_add]
    have hSwapNeg : sperp * (-(P.Rg / P.L)) = (P.Rg / P.L) * (-sperp) := by
      rw [mul_neg, mul_neg, mul_comm]
    rw [mul_comm sqq _, hSwapNeg]
    exact hRelA

  have hE22 : m166_primalLyapunovRes P (m166_primalSigma P theta) (m166_diffusionD P theta)
      m166_idx2 m166_idx2 = 0 := by
    unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show ((((-(1 / (P.L * P.C))) * 0 + (P.alpha / (P.L * P.C)) * sperp) + (-(P.R / P.L)) * sii) +
           (P.Rg / P.L) * 0) +
         (((0 * (-(1 / (P.L * P.C))) + sperp * (P.alpha / (P.L * P.C))) + sii * (-(P.R / P.L))) +
          0 * (P.Rg / P.L)) +
         2 * ((P.R * theta) / sq P.L) = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [add_zero]
    repeat rw [zero_add]
    rw [mul_comm sperp _, mul_comm sii _, ← m166_two_mul ((P.alpha / (P.L * P.C)) * sperp + (-(P.R / P.L)) * sii)]
    rw [← mul_add 2 _ _, hRelC, mul_zero]

  have hE23 : m166_primalLyapunovRes P (m166_primalSigma P theta) (m166_diffusionD P theta)
      m166_idx2 m166_idx3 = 0 := by
    unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show ((((-(1 / (P.L * P.C))) * (-sperp) + (P.alpha / (P.L * P.C)) * 0) + (-(P.R / P.L)) * 0) +
           (P.Rg / P.L) * sii) +
         (((0 * (-(P.alpha / (P.L * P.C))) + sperp * (-(1 / (P.L * P.C)))) + sii * (-(P.Rg / P.L))) +
          0 * (-(P.R / P.L))) + 2 * 0 = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [add_zero]
    repeat rw [zero_add]
    rw [neg_mul_neg, mul_neg sperp _, mul_neg sii _, mul_comm sperp _, mul_comm sii _]
    rw [← neg_add, add_neg_cancel]

  have hE33 : m166_primalLyapunovRes P (m166_primalSigma P theta) (m166_diffusionD P theta)
      m166_idx3 m166_idx3 = 0 := by
    unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show ((((-(P.alpha / (P.L * P.C))) * (-sperp) + (-(1 / (P.L * P.C))) * 0) + (-(P.Rg / P.L)) * 0) +
           (-(P.R / P.L)) * sii) +
         ((((-sperp) * (-(P.alpha / (P.L * P.C))) + 0 * (-(1 / (P.L * P.C)))) + 0 * (-(P.Rg / P.L))) +
          sii * (-(P.R / P.L))) +
         2 * ((P.R * theta) / sq P.L) = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [add_zero]
    repeat rw [zero_add]
    rw [neg_mul_neg, neg_mul_neg, mul_comm sperp _, mul_comm sii _]
    rw [← m166_two_mul ((P.alpha / (P.L * P.C)) * sperp + (-(P.R / P.L)) * sii)]
    rw [← mul_add 2 _ _, hRelC, mul_zero]

  refine ⟨hSym, ?_⟩
  apply m166_fin4_cases
  · apply m166_fin4_cases
    · exact hE00
    · exact hE01
    · exact hE02
    · exact hE03
  · apply m166_fin4_cases
    · rw [m166_primalRes_sym P _ _ hSym hDSym m166_idx0 m166_idx1]
      exact hE01
    · exact hE11
    · exact hE12
    · exact hE13
  · apply m166_fin4_cases
    · rw [m166_primalRes_sym P _ _ hSym hDSym m166_idx0 m166_idx2]
      exact hE02
    · rw [m166_primalRes_sym P _ _ hSym hDSym m166_idx1 m166_idx2]
      exact hE12
    · exact hE22
    · exact hE23
  · apply m166_fin4_cases
    · rw [m166_primalRes_sym P _ _ hSym hDSym m166_idx0 m166_idx3]
      exact hE03
    · rw [m166_primalRes_sym P _ _ hSym hDSym m166_idx1 m166_idx3]
      exact hE13
    · rw [m166_primalRes_sym P _ _ hSym hDSym m166_idx2 m166_idx3]
      exact hE23
    · exact hE33

-- ============================================================================
-- THEOREM 5: PRIMAL COVARIANCE SYLVESTER POSITIVITY & GYRATOR LOCALIZATION
-- ============================================================================
/-- **Theorem 5 (`m166_primal_covariance_sylvester_minors_strict_pos`)**:
    Under `L, R, C, theta, Delta > 0`, all four leading Sylvester principal minors of
    `Sigma = m166_primalSigma P theta` evaluate to strictly positive closed forms:
    `det_1 = C^2 R^2 theta / Delta > 0`, `det_2 = C^4 R^4 theta^2 / Delta^2 > 0`,
    `det_3 = C^4 R^4 theta^3 / (L * Delta^2) > 0`, `det_4 = C^4 R^4 theta^4 / (L^2 * Delta^2) > 0`.
    Furthermore, whenever `alpha > 0` and `L * alpha < C * R * Rg`, passive gyration
    strictly compresses capacitor charge variance below equilibrium equipartition
    (`Sigma_{00} < C * theta`, i.e. `<v_C^2> < k_B * T / C`)! -/
theorem m166_primal_covariance_sylvester_minors_strict_pos
    {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F)
    (theta : F)
    (hL : (0 : F) < P.L)
    (hR : (0 : F) < P.R)
    (hC : (0 : F) < P.C)
    (hth : (0 : F) < theta)
    (hDelta : (0 : F) < m166_delta P) :
    let d := m166_delta P
    m166_sylvesterMinor1 P theta = (sq P.C * sq P.R * theta) / d ∧
    m166_sylvesterMinor2 P theta = (sq (sq P.C * sq P.R) * sq theta) / sq d ∧
    m166_sylvesterMinor3 P theta =
      (sq (sq P.C * sq P.R) * (theta * sq theta)) / (P.L * sq d) ∧
    m166_sylvesterMinor4 P theta =
      (sq (sq P.C * sq P.R) * sq (sq theta)) / (sq P.L * sq d) ∧
    (0 : F) < m166_sylvesterMinor1 P theta ∧
    (0 : F) < m166_sylvesterMinor2 P theta ∧
    (0 : F) < m166_sylvesterMinor3 P theta ∧
    (0 : F) < m166_sylvesterMinor4 P theta ∧
    ((0 : F) < P.alpha → P.L * P.alpha < P.C * P.R * P.Rg →
      m166_primalSigma P theta m166_idx0 m166_idx0 < P.C * theta) := by
  intro d
  have hLNe : P.L ≠ 0 := ne_of_gt hL
  have hRNe : P.R ≠ 0 := ne_of_gt hR
  have hCNe : P.C ≠ 0 := ne_of_gt hC
  have hthNe : theta ≠ 0 := ne_of_gt hth
  have hdNe : d ≠ 0 := ne_of_gt hDelta
  have hLDNe : P.L * d ≠ 0 := mul_ne_zero hLNe hdNe
  have hd2Ne : sq d ≠ 0 := mul_ne_zero hdNe hdNe

  have hM1 : m166_sylvesterMinor1 P theta = (sq P.C * sq P.R * theta) / d := rfl

  have hM2 : m166_sylvesterMinor2 P theta = (sq (sq P.C * sq P.R) * sq theta) / sq d := by
    unfold m166_sylvesterMinor2
    show ((sq P.C * sq P.R * theta) / d) * ((sq P.C * sq P.R * theta) / d) - sq 0 =
         (sq (sq P.C * sq P.R) * sq theta) / sq d
    unfold sq
    rw [mul_zero, sub_zero, m166_div_mul_div _ _ hdNe hdNe]
    rw [mul_mul_mul_comm (P.C * P.C * (P.R * P.R)) theta (P.C * P.C * (P.R * P.R)) theta]

  have hSubDet : ((sq P.C * sq P.R * theta) / d) *
      ((P.C * P.R * (P.R + P.Rg * P.alpha) * theta) / (P.L * d)) -
      sq ((P.C * P.R * P.alpha * theta) / d) =
      ((sq P.C * sq P.R) * sq theta) / (P.L * d) := by
    rw [m166_div_mul_div _ _ hdNe hLDNe, m166_sq_div _ hdNe]
    have hDenSwap : d * (P.L * d) = P.L * sq d := by
      unfold sq
      rw [← mul_assoc d P.L d, mul_comm d P.L, mul_assoc]
    rw [hDenSwap]
    rw [m166_scale_div (k := P.L) (sq (P.C * P.R * P.alpha * theta)) hLNe hd2Ne]
    rw [m166_div_sub_div_same]
    apply m166_div_eq_of_mul_eq (mul_ne_zero hLNe hd2Ne)
    calc
      (P.L * sq d) * (((sq P.C * sq P.R) * sq theta) / (P.L * d))
        = d * ((P.L * d) * (((sq P.C * sq P.R) * sq theta) / (P.L * d))) := by
            unfold sq
            rw [← mul_assoc P.L d d, mul_comm (P.L * d) d, mul_assoc]
      _ = d * ((sq P.C * sq P.R) * sq theta) := by rw [mul_div_cancel_left _ hLDNe]
      _ = (sq P.C * sq P.R * theta) * (P.C * P.R * (P.R + P.Rg * P.alpha) * theta) -
          P.L * sq (P.C * P.R * P.alpha * theta) := by
            show ((P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) - P.L * sq P.alpha) *
                   ((sq P.C * sq P.R) * sq theta) = _
            rw [sub_mul]
            have hPart1 : (P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) * ((sq P.C * sq P.R) * sq theta) =
                (sq P.C * sq P.R * theta) * (P.C * P.R * (P.R + P.Rg * P.alpha) * theta) := by
              unfold sq
              have hF1 : P.C * (P.R * P.R) + P.C * (P.R * (P.Rg * P.alpha)) =
                  (P.C * P.R) * (P.R + P.Rg * P.alpha) := by
                rw [mul_add (P.C * P.R) P.R (P.Rg * P.alpha), mul_assoc P.C P.R P.R, mul_assoc P.C P.R _]
              rw [hF1]
              rw [mul_mul_mul_comm (P.C * P.C * (P.R * P.R)) theta (P.C * P.R * (P.R + P.Rg * P.alpha)) theta]
              rw [mul_comm (P.C * P.C * (P.R * P.R)) (P.C * P.R * (P.R + P.Rg * P.alpha))]
              rw [← mul_assoc (P.C * P.R * (P.R + P.Rg * P.alpha)) (P.C * P.C * (P.R * P.R)) (theta * theta)]
            have hPart2 : (P.L * sq P.alpha) * ((sq P.C * sq P.R) * sq theta) =
                P.L * sq (P.C * P.R * P.alpha * theta) := by
              rw [mul_assoc P.L (sq P.alpha) _]
              rw [m166_sq_mul (P.C * P.R * P.alpha) theta, m166_sq_mul (P.C * P.R) P.alpha, m166_sq_mul P.C P.R]
              rw [← mul_assoc (sq P.alpha) (sq P.C * sq P.R) (sq theta), mul_comm (sq P.alpha) (sq P.C * sq P.R)]
            rw [hPart1, hPart2]

  have hM3 : m166_sylvesterMinor3 P theta =
      (sq (sq P.C * sq P.R) * (theta * sq theta)) / (P.L * sq d) := by
    unfold m166_sylvesterMinor3
    show ((sq P.C * sq P.R * theta) / d) *
         (((sq P.C * sq P.R * theta) / d) * ((P.C * P.R * (P.R + P.Rg * P.alpha) * theta) / (P.L * d)) -
          sq ((P.C * P.R * P.alpha * theta) / d)) = _
    rw [hSubDet, m166_div_mul_div _ _ hdNe hLDNe]
    have hDen : d * (P.L * d) = P.L * sq d := by
      unfold sq
      rw [← mul_assoc d P.L d, mul_comm d P.L, mul_assoc]
    have hNum : (sq P.C * sq P.R * theta) * ((sq P.C * sq P.R) * sq theta) =
        sq (sq P.C * sq P.R) * (theta * sq theta) :=
      mul_mul_mul_comm (sq P.C * sq P.R) theta (sq P.C * sq P.R) (sq theta)
    rw [hDen, hNum]

  have hM4 : m166_sylvesterMinor4 P theta =
      (sq (sq P.C * sq P.R) * sq (sq theta)) / (sq P.L * sq d) := by
    unfold m166_sylvesterMinor4
    show sq (((sq P.C * sq P.R * theta) / d) * ((P.C * P.R * (P.R + P.Rg * P.alpha) * theta) / (P.L * d)) -
             sq ((P.C * P.R * P.alpha * theta) / d)) = _
    rw [hSubDet, m166_sq_div _ hLDNe, m166_sq_mul (sq P.C * sq P.R) (sq theta), m166_sq_mul P.L d]

  have hCR2Pos : (0 : F) < sq P.C * sq P.R :=
    OrderedField.mul_pos (sq_pos_of_ne_zero hCNe) (sq_pos_of_ne_zero hRNe)
  have hCR4Pos : (0 : F) < sq (sq P.C * sq P.R) :=
    sq_pos_of_ne_zero (ne_of_gt hCR2Pos)
  have hth2Pos : (0 : F) < sq theta := sq_pos_of_ne_zero hthNe
  have hd2Pos : (0 : F) < sq d := sq_pos_of_ne_zero hdNe

  have hM1Pos : (0 : F) < m166_sylvesterMinor1 P theta := by
    rw [hM1]
    exact div_pos (OrderedField.mul_pos hCR2Pos hth) hDelta
  have hM2Pos : (0 : F) < m166_sylvesterMinor2 P theta := by
    rw [hM2]
    exact div_pos (OrderedField.mul_pos hCR4Pos hth2Pos) hd2Pos
  have hM3Pos : (0 : F) < m166_sylvesterMinor3 P theta := by
    rw [hM3]
    exact div_pos (OrderedField.mul_pos hCR4Pos (OrderedField.mul_pos hth hth2Pos))
      (OrderedField.mul_pos hL hd2Pos)
  have hM4Pos : (0 : F) < m166_sylvesterMinor4 P theta := by
    rw [hM4]
    exact div_pos (OrderedField.mul_pos hCR4Pos (sq_pos_of_ne_zero (ne_of_gt hth2Pos)))
      (OrderedField.mul_pos (sq_pos_of_ne_zero hLNe) hd2Pos)

  have hLoc : (0 : F) < P.alpha → P.L * P.alpha < P.C * P.R * P.Rg →
      m166_primalSigma P theta m166_idx0 m166_idx0 < P.C * theta := by
    intro ha hLaLt
    show (sq P.C * sq P.R * theta) / d < P.C * theta
    have hDiffD : (0 : F) < d - P.C * sq P.R := by
      have hm := mul_lt_mul_of_pos_right hLaLt ha
      have hSub := sub_pos_of_lt hm
      have hId : (P.C * P.R * P.Rg) * P.alpha - (P.L * P.alpha) * P.alpha = d - P.C * sq P.R := by
        show (P.C * P.R * P.Rg) * P.alpha - (P.L * P.alpha) * P.alpha =
             ((P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) - P.L * sq P.alpha) - P.C * sq P.R
        unfold sq
        rw [mul_assoc P.C P.R P.Rg, mul_assoc P.C (P.R * P.Rg) P.alpha, mul_assoc P.R P.Rg P.alpha]
        rw [mul_assoc P.L P.alpha P.alpha]
        rw [sub_eq_add_neg (_ - _) (P.C * (P.R * P.R)), sub_eq_add_neg (_ + _) (P.L * (P.alpha * P.alpha))]
        have hClean : ∀ (A B U : F), ((A + B) + (-U)) + (-A) = B - U := by
          intro A B U
          rw [add_assoc (A + B) (-U) (-A), add_comm (-U) (-A)]
          rw [← add_assoc (A + B) (-A) (-U), add_comm A B, add_assoc B A (-A)]
          rw [add_neg_cancel, add_zero, ← sub_eq_add_neg]
        rw [hClean]
      rw [hId] at hSub
      exact hSub
    have hCR2LtD : P.C * sq P.R < d := lt_of_sub_pos hDiffD
    have hScaled := mul_lt_mul_of_pos_left hCR2LtD (OrderedField.mul_pos hC hth)
    have hLHS : (P.C * theta) * (P.C * sq P.R) = sq P.C * sq P.R * theta := by
      unfold sq
      rw [mul_mul_mul_comm P.C theta P.C (P.R * P.R), mul_comm theta (P.R * P.R), ← mul_assoc (P.C * P.C) (P.R * P.R) theta]
    rw [hLHS] at hScaled
    have hDiv := mul_lt_mul_of_pos_right hScaled (inv_pos hDelta)
    rw [← div_eq_mul_inv, mul_assoc (P.C * theta) d (inv d), mul_inv_cancel hdNe, mul_one] at hDiv
    exact hDiv

  exact ⟨hM1, hM2, hM3, hM4, hM1Pos, hM2Pos, hM3Pos, hM4Pos, hLoc⟩

-- ============================================================================
-- THEOREM 6: EMERGENT FIRST-LAW WORK-HEAT EQUALITY & POSITIVE ENTROPY RATE
-- ============================================================================
/-- **Theorem 6 (`m166_emergent_first_law_work_heat_and_entropy_pos`)**:
    Without postulating energy conservation or the Second Law, the Primal Lyapunov
    covariance `Sigma` constructively implies:
    1. Steady-state mean quadrature work rate `<W_dot> = (2 * R * alpha^2 * theta) / Delta`.
    2. Steady-state net bath heat rate `<Q_dot> = <W_dot>` identically (First Law!).
    3. Steady-state entropy production rate `sigma_dot = (2 * R * alpha^2) / Delta > 0`
       whenever `R, theta, Delta > 0` and `alpha ≠ 0` (Second Law!). -/
theorem m166_emergent_first_law_work_heat_and_entropy_pos
    {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F)
    (theta : F)
    (hL : (0 : F) < P.L)
    (hR : (0 : F) < P.R)
    (hC : (0 : F) < P.C)
    (hth : (0 : F) < theta)
    (hDelta : (0 : F) < m166_delta P)
    (haNe : P.alpha ≠ 0) :
    let d := m166_delta P
    m166_meanWorkRate P theta = (2 * P.R * sq P.alpha * theta) / d ∧
    m166_meanHeatRate P theta = (2 * P.R * sq P.alpha * theta) / d ∧
    m166_meanWorkRate P theta = m166_meanHeatRate P theta ∧
    m166_entropyProdRate P theta = (2 * P.R * sq P.alpha) / d ∧
    (0 : F) < m166_entropyProdRate P theta := by
  intro d
  have hLNe : P.L ≠ 0 := ne_of_gt hL
  have hCNe : P.C ≠ 0 := ne_of_gt hC
  have hthNe : theta ≠ 0 := ne_of_gt hth
  have hdNe : d ≠ 0 := ne_of_gt hDelta
  have hLDNe : P.L * d ≠ 0 := mul_ne_zero hLNe hdNe
  have h2CNe : 2 * P.C ≠ 0 := mul_ne_zero two_ne_zero hCNe

  have hWork : m166_meanWorkRate P theta = (2 * P.R * sq P.alpha * theta) / d := by
    unfold m166_meanWorkRate m166_matTrace m166_matMul
    rw [m166_finSum4, m166_finSum4, m166_finSum4, m166_finSum4, m166_finSum4]
    let m0 := P.alpha / (2 * P.C)
    let sqq := (sq P.C * sq P.R * theta) / d
    let sperp := (P.C * P.R * P.alpha * theta) / d
    let sii := (P.C * P.R * (P.R + P.Rg * P.alpha) * theta) / (P.L * d)
    show (((((0 * sqq + 0 * 0) + 0 * 0) + (-m0) * (-sperp)) +
           (((0 * 0 + 0 * sqq) + m0 * sperp) + 0 * 0)) +
          (((0 * 0 + m0 * sperp) + 0 * sii) + 0 * 0)) +
         ((((-m0) * (-sperp) + 0 * 0) + 0 * 0) + 0 * sii) =
         (2 * P.R * sq P.alpha * theta) / d
    repeat rw [zero_mul]
    repeat rw [add_zero]
    repeat rw [zero_add]
    rw [neg_mul_neg]
    have h4m : ((m0 * sperp + m0 * sperp) + m0 * sperp) + m0 * sperp = 4 * (m0 * sperp) := by
      have h4 : (4 : F) = 2 + 2 := rfl
      rw [add_assoc (m0 * sperp + m0 * sperp) (m0 * sperp) (m0 * sperp)]
      rw [← m166_two_mul (m0 * sperp), ← add_mul 2 2 (m0 * sperp), ← h4]
    rw [h4m]
    show 4 * ((P.alpha / (2 * P.C)) * ((P.C * P.R * P.alpha * theta) / d)) = _
    rw [m166_div_mul_div _ _ h2CNe hdNe, m166_mul_div_assoc 4 _ ((2 * P.C) * d)]
    apply m166_div_eq_of_mul_eq (mul_ne_zero h2CNe hdNe)
    calc
      ((2 * P.C) * d) * ((2 * P.R * sq P.alpha * theta) / d)
        = (2 * P.C) * (d * ((2 * P.R * sq P.alpha * theta) / d)) := mul_assoc (2 * P.C) d _
      _ = (2 * P.C) * (2 * P.R * sq P.alpha * theta) := by rw [mul_div_cancel_left _ hdNe]
      _ = 4 * (P.alpha * (P.C * P.R * P.alpha * theta)) := by
            unfold sq
            rw [mul_mul_mul_comm 2 P.C (2 * P.R * (P.alpha * P.alpha)) theta]
            rw [← mul_assoc 2 (2 * P.R) (P.alpha * P.alpha), ← mul_assoc 2 2 P.R, ← m166_four_eq_two_mul_two]
            rw [mul_assoc 4 P.R (P.alpha * P.alpha), mul_assoc 4 (P.R * (P.alpha * P.alpha)) (P.C * theta)]
            rw [← mul_assoc (P.R * (P.alpha * P.alpha)) P.C theta]
            have hIn : ((P.R * (P.alpha * P.alpha)) * P.C) * theta =
                P.alpha * (P.C * P.R * P.alpha * theta) := by
              rw [mul_comm (P.R * (P.alpha * P.alpha)) P.C, ← mul_assoc P.C P.R (P.alpha * P.alpha)]
              rw [← mul_assoc (P.C * P.R) P.alpha P.alpha, mul_comm (P.C * P.R * P.alpha) P.alpha]
              rw [mul_assoc P.alpha (P.C * P.R * P.alpha) theta]
            rw [hIn]

  have hSingleBath : P.R * ((P.C * P.R * (P.R + P.Rg * P.alpha) * theta) / (P.L * d)) -
      (P.R * theta) / P.L = (P.R * sq P.alpha * theta) / d := by
    rw [m166_mul_div_assoc P.R _ (P.L * d)]
    rw [m166_scale_div (k := d) (P.R * theta) hdNe hLNe, mul_comm d P.L]
    rw [m166_div_sub_div_same]
    apply m166_div_eq_of_mul_eq hLDNe
    calc
      (P.L * d) * ((P.R * sq P.alpha * theta) / d)
        = P.L * (d * ((P.R * sq P.alpha * theta) / d)) := mul_assoc P.L d _
      _ = P.L * (P.R * sq P.alpha * theta) := by rw [mul_div_cancel_left _ hdNe]
      _ = P.R * (P.C * P.R * (P.R + P.Rg * P.alpha) * theta) - d * (P.R * theta) := by
            show P.L * (P.R * sq P.alpha * theta) =
                 P.R * (P.C * P.R * (P.R + P.Rg * P.alpha) * theta) -
                 ((P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) - P.L * sq P.alpha) * (P.R * theta)
            have hA : P.R * (P.C * P.R * (P.R + P.Rg * P.alpha) * theta) =
                (P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) * (P.R * theta) := by
              unfold sq
              have hDist : P.C * P.R * (P.R + P.Rg * P.alpha) =
                  P.C * (P.R * P.R) + P.C * (P.R * (P.Rg * P.alpha)) := by
                rw [mul_add (P.C * P.R) P.R (P.Rg * P.alpha), mul_assoc P.C P.R P.R, mul_assoc P.C P.R _]
              rw [hDist, ← mul_assoc P.R _ theta, mul_comm P.R _, mul_assoc _ P.R theta]
            rw [hA, sub_mul, sub_eq_add_neg _ (_ - _), sub_eq_add_neg, neg_add, neg_neg]
            rw [← add_assoc, add_neg_cancel, zero_add]
            rw [mul_assoc P.L (sq P.alpha) (P.R * theta), ← mul_assoc (sq P.alpha) P.R theta]
            rw [mul_comm (sq P.alpha) P.R]

  have hHeat : m166_meanHeatRate P theta = (2 * P.R * sq P.alpha * theta) / d := by
    unfold m166_meanHeatRate
    show (P.R * ((P.C * P.R * (P.R + P.Rg * P.alpha) * theta) / (P.L * d)) - (P.R * theta) / P.L) +
         (P.R * ((P.C * P.R * (P.R + P.Rg * P.alpha) * theta) / (P.L * d)) - (P.R * theta) / P.L) = _
    rw [hSingleBath, m166_div_add_div_same, ← m166_two_mul (P.R * sq P.alpha * theta)]
    rw [← mul_assoc 2 (P.R * sq P.alpha) theta, ← mul_assoc 2 P.R (sq P.alpha)]

  have hFirstLaw : m166_meanWorkRate P theta = m166_meanHeatRate P theta :=
    hWork.trans hHeat.symm

  have hEnt : m166_entropyProdRate P theta = (2 * P.R * sq P.alpha) / d := by
    unfold m166_entropyProdRate
    rw [hHeat]
    apply m166_div_eq_of_mul_eq hthNe
    calc
      theta * ((2 * P.R * sq P.alpha) / d)
        = (theta * (2 * P.R * sq P.alpha)) / d := m166_mul_div_assoc theta _ d
      _ = (2 * P.R * sq P.alpha * theta) / d := by rw [mul_comm theta _]

  have hEntPos : (0 : F) < m166_entropyProdRate P theta := by
    rw [hEnt]
    exact div_pos
      (OrderedField.mul_pos (OrderedField.mul_pos two_pos hR) (sq_pos_of_ne_zero haNe))
      hDelta

  exact ⟨hWork, hHeat, hFirstLaw, hEnt, hEntPos⟩

-- ============================================================================
-- THEOREM 7: EXACT 4x4 DUAL GREEN-KUBO LYAPUNOV RESIDUAL VERIFICATION
-- ============================================================================
private theorem m166_dual_matMul_transpose_sym {F : Type u} [OrderedField F]
    (A J : Fin 4 → Fin 4 → F)
    (hJ : ∀ r c : Fin 4, J r c = J c r)
    (r c : Fin 4) :
    m166_matMul (m166_matTranspose A) J r c = m166_matMul J A c r := by
  unfold m166_matMul m166_matTranspose
  apply finSum_congr
  intro k
  rw [hJ k c, mul_comm]

private theorem m166_dualRes_sym {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (J : Fin 4 → Fin 4 → F)
    (hJ : ∀ r c : Fin 4, J r c = J c r)
    (hMs : ∀ r c : Fin 4, m166_workMatrixMs P r c = m166_workMatrixMs P c r)
    (r c : Fin 4) :
    m166_dualLyapunovRes P J c r = m166_dualLyapunovRes P J r c := by
  unfold m166_dualLyapunovRes
  rw [m166_dual_matMul_transpose_sym (m166_driftA P) J hJ c r]
  rw [m166_dual_matMul_transpose_sym (m166_driftA P) J hJ r c]
  rw [add_comm (m166_matMul J (m166_driftA P) r c) (m166_matMul J (m166_driftA P) c r), hMs c r]

/-- **Theorem 7 (`m166_dual_green_kubo_lyapunov_residual_zero`)**:
    Whenever `L ≠ 0`, `C ≠ 0`, and `Delta ≠ 0`, the explicit 4x4 Dual Green-Kubo matrix
    `J = m166_dualJ P` is symmetric and satisfies the exact 4x4 Dual Sylvester-Lyapunov
    equation `(A^\top * J + J * A + Ms)_{r,c} = 0` across all 16 entries `(r, c) ∈ Fin 4 × Fin 4`
    (replacing the improper Green-Kubo integral `∫_0^∞ e^{A^\top t} Ms e^{A t} dt` purely algebraically)! -/
theorem m166_dual_green_kubo_lyapunov_residual_zero
    {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F)
    (hLNe : P.L ≠ 0)
    (hCNe : P.C ≠ 0)
    (hDNe : m166_delta P ≠ 0) :
    (∀ r c : Fin 4, m166_dualJ P r c = m166_dualJ P c r) ∧
    (∀ r c : Fin 4, m166_dualLyapunovRes P (m166_dualJ P) r c = 0) := by
  have hJSym : ∀ r c : Fin 4, m166_dualJ P r c = m166_dualJ P c r := by
    apply m166_fin4_cases <;> (apply m166_fin4_cases <;> rfl)
  have hMsSym : ∀ r c : Fin 4, m166_workMatrixMs P r c = m166_workMatrixMs P c r := by
    apply m166_fin4_cases <;> (apply m166_fin4_cases <;> rfl)

  let d := m166_delta P
  let jqq := (P.alpha * ((P.C * sq P.R * P.alpha - P.C * P.R * P.Rg) + P.L * P.alpha)) / (2 * P.C * d)
  let jpar := (P.L * P.R * sq P.alpha) / (2 * d)
  let jperp := (P.L * P.R * P.alpha) / (2 * d)
  let jii := (sq P.L * sq P.alpha) / (2 * d)
  let m0 := P.alpha / (2 * P.C)
  have hLCNe : P.L * P.C ≠ 0 := mul_ne_zero hLNe hCNe
  have h2DNe : 2 * d ≠ 0 := mul_ne_zero two_ne_zero hDNe
  have h2CNe : 2 * P.C ≠ 0 := mul_ne_zero two_ne_zero hCNe
  have h2CDNe : (2 * P.C) * d ≠ 0 := mul_ne_zero h2CNe hDNe
  have hLC2DNe : (P.L * P.C) * (2 * d) ≠ 0 := mul_ne_zero hLCNe h2DNe

  have hDRel1 : (-(1 / (P.L * P.C))) * jpar + (-(P.alpha / (P.L * P.C))) * (-jperp) = 0 := by
    apply m166_eq_zero_of_mul_left hLC2DNe
    rw [mul_add]
    have h1 : ((P.L * P.C) * (2 * d)) * ((-(1 / (P.L * P.C))) * jpar) = -(P.L * P.R * sq P.alpha) := by
      show ((P.L * P.C) * (2 * d)) * ((-(1 / (P.L * P.C))) * ((P.L * P.R * sq P.alpha) / (2 * d))) = _
      rw [neg_mul, mul_neg, m166_div_mul_div _ _ hLCNe h2DNe, mul_div_cancel_left _ hLC2DNe, one_mul]
    have h2 : ((P.L * P.C) * (2 * d)) * ((-(P.alpha / (P.L * P.C))) * (-jperp)) = P.L * P.R * sq P.alpha := by
      show ((P.L * P.C) * (2 * d)) * ((-(P.alpha / (P.L * P.C))) * (-((P.L * P.R * P.alpha) / (2 * d)))) = _
      rw [neg_mul_neg, m166_div_mul_div _ _ hLCNe h2DNe, mul_div_cancel_left _ hLC2DNe]
      unfold sq
      rw [mul_comm P.alpha (P.L * P.R * P.alpha), mul_assoc (P.L * P.R) P.alpha P.alpha]
    rw [h1, h2, neg_add_cancel]

  have hDRel2 : (jqq + (-(1 / (P.L * P.C))) * jii) + (jpar * (-(P.R / P.L)) + (-jperp) * (-(P.Rg / P.L))) = 0 := by
    apply m166_eq_zero_of_mul_left h2CDNe
    rw [mul_add, mul_add, mul_add]
    have h1 : ((2 * P.C) * d) * jqq =
        P.alpha * ((P.C * sq P.R * P.alpha - P.C * P.R * P.Rg) + P.L * P.alpha) := by
      show ((2 * P.C) * d) * ((P.alpha * ((P.C * sq P.R * P.alpha - P.C * P.R * P.Rg) + P.L * P.alpha)) / (2 * P.C * d)) = _
      exact mul_div_cancel_left _ h2CDNe
    have h2 : ((2 * P.C) * d) * ((-(1 / (P.L * P.C))) * jii) = -(P.L * sq P.alpha) := by
      show ((2 * P.C) * d) * ((-(1 / (P.L * P.C))) * ((sq P.L * sq P.alpha) / (2 * d))) = _
      rw [neg_mul, mul_neg, m166_div_mul_div _ _ hLCNe h2DNe, one_mul]
      have hCancel : ((2 * P.C) * d) * ((sq P.L * sq P.alpha) / ((P.L * P.C) * (2 * d))) =
          P.L * sq P.alpha := by
        apply eq_of_mul_right_cancel hLNe
        calc
          (((2 * P.C) * d) * ((sq P.L * sq P.alpha) / ((P.L * P.C) * (2 * d)))) * P.L
            = ((P.L * P.C) * (2 * d)) * ((sq P.L * sq P.alpha) / ((P.L * P.C) * (2 * d))) := by
                rw [mul_comm _ P.L, ← mul_assoc P.L ((2 * P.C) * d) _]
                have hDenEq : P.L * ((2 * P.C) * d) = (P.L * P.C) * (2 * d) := by
                  rw [mul_comm 2 P.C, mul_assoc P.C 2 d, ← mul_assoc P.L P.C (2 * d)]
                rw [hDenEq]
          _ = sq P.L * sq P.alpha := mul_div_cancel_left _ hLC2DNe
          _ = (P.L * sq P.alpha) * P.L := by
                unfold sq
                rw [mul_comm (P.L * (P.alpha * P.alpha)) P.L, ← mul_assoc P.L P.L (P.alpha * P.alpha)]
      rw [hCancel]
    have h3 : ((2 * P.C) * d) * (jpar * (-(P.R / P.L))) = -(P.C * sq P.R * sq P.alpha) := by
      show ((2 * P.C) * d) * (((P.L * P.R * sq P.alpha) / (2 * d)) * (-(P.R / P.L))) = _
      rw [mul_neg, mul_neg, m166_div_mul_div _ _ h2DNe hLNe]
      have hCancel : ((2 * P.C) * d) * (((P.L * P.R * sq P.alpha) * P.R) / ((2 * d) * P.L)) =
          P.C * sq P.R * sq P.alpha := by
        apply eq_of_mul_right_cancel hLNe
        calc
          (((2 * P.C) * d) * (((P.L * P.R * sq P.alpha) * P.R) / ((2 * d) * P.L))) * P.L
            = P.C * (((2 * d) * P.L) * (((P.L * P.R * sq P.alpha) * P.R) / ((2 * d) * P.L))) := by
                rw [mul_comm 2 P.C, mul_assoc P.C 2 d, mul_assoc (P.C * (2 * d)) _ P.L]
                rw [mul_comm (((P.L * P.R * sq P.alpha) * P.R) / ((2 * d) * P.L)) P.L]
                rw [mul_assoc P.C (2 * d) _, ← mul_assoc (2 * d) P.L _]
          _ = P.C * ((P.L * P.R * sq P.alpha) * P.R) := by
                rw [mul_div_cancel_left _ (mul_ne_zero h2DNe hLNe)]
          _ = (P.C * sq P.R * sq P.alpha) * P.L := by
                unfold sq
                rw [mul_assoc (P.L * P.R) (P.alpha * P.alpha) P.R, mul_comm (P.alpha * P.alpha) P.R]
                rw [← mul_assoc (P.L * P.R) P.R (P.alpha * P.alpha), mul_assoc P.L P.R P.R]
                rw [← mul_assoc P.C (P.L * (P.R * P.R)) (P.alpha * P.alpha)]
                rw [← mul_assoc P.C P.L (P.R * P.R), mul_comm P.C P.L, mul_assoc P.L P.C (P.R * P.R)]
                rw [mul_assoc P.L (P.C * (P.R * P.R)) (P.alpha * P.alpha), mul_comm P.L _]
      rw [hCancel]
    have h4 : ((2 * P.C) * d) * ((-jperp) * (-(P.Rg / P.L))) = P.C * P.R * P.Rg * P.alpha := by
      show ((2 * P.C) * d) * ((-((P.L * P.R * P.alpha) / (2 * d))) * (-(P.Rg / P.L))) = _
      rw [neg_mul_neg, m166_div_mul_div _ _ h2DNe hLNe]
      apply eq_of_mul_right_cancel hLNe
      calc
        (((2 * P.C) * d) * (((P.L * P.R * P.alpha) * P.Rg) / ((2 * d) * P.L))) * P.L
          = P.C * (((2 * d) * P.L) * (((P.L * P.R * P.alpha) * P.Rg) / ((2 * d) * P.L))) := by
              rw [mul_comm 2 P.C, mul_assoc P.C 2 d, mul_assoc (P.C * (2 * d)) _ P.L]
              rw [mul_comm (((P.L * P.R * P.alpha) * P.Rg) / ((2 * d) * P.L)) P.L]
              rw [mul_assoc P.C (2 * d) _, ← mul_assoc (2 * d) P.L _]
        _ = P.C * ((P.L * P.R * P.alpha) * P.Rg) := by
              rw [mul_div_cancel_left _ (mul_ne_zero h2DNe hLNe)]
        _ = (P.C * P.R * P.Rg * P.alpha) * P.L := by
              rw [mul_assoc (P.L * P.R) P.alpha P.Rg, mul_comm P.alpha P.Rg, ← mul_assoc (P.L * P.R) P.Rg P.alpha]
              rw [mul_assoc P.L P.R P.Rg, mul_assoc P.L (P.R * P.Rg) P.alpha]
              rw [← mul_assoc P.C P.L _, mul_comm P.C P.L, mul_assoc P.L P.C _, mul_comm P.L _]
              rw [← mul_assoc P.C (P.R * P.Rg) P.alpha, ← mul_assoc P.C P.R P.Rg]
    rw [h1, h2, h3, h4]
    have hExp1 : P.alpha * ((P.C * sq P.R * P.alpha - P.C * P.R * P.Rg) + P.L * P.alpha) =
        ((P.C * sq P.R * sq P.alpha) - (P.C * P.R * P.Rg * P.alpha)) + (P.L * sq P.alpha) := by
      unfold sq
      rw [mul_add P.alpha _ (P.L * P.alpha), mul_sub P.alpha _ _]
      rw [mul_comm P.alpha (P.C * (P.R * P.R) * P.alpha), mul_assoc (P.C * (P.R * P.R)) P.alpha P.alpha]
      rw [mul_comm P.alpha (P.C * P.R * P.Rg), mul_comm P.alpha (P.L * P.alpha), mul_assoc P.L P.alpha P.alpha]
    rw [hExp1]
    rw [add_assoc ((P.C * sq P.R * sq P.alpha) - (P.C * P.R * P.Rg * P.alpha)) (P.L * sq P.alpha) (-(P.L * sq P.alpha))]
    rw [add_neg_cancel, add_zero, sub_eq_add_neg]
    rw [add_add_add_comm (P.C * sq P.R * sq P.alpha) (-(P.C * P.R * P.Rg * P.alpha)) (-(P.C * sq P.R * sq P.alpha)) (P.C * P.R * P.Rg * P.alpha)]
    rw [add_neg_cancel, neg_add_cancel, add_zero]

  have hDRel3 : ((-(P.alpha / (P.L * P.C))) * jii + (jpar * (P.Rg / P.L) + (-jperp) * (-(P.R / P.L)))) + (-m0) = 0 := by
    apply m166_eq_zero_of_mul_left h2CDNe
    rw [mul_add, mul_add, mul_add]
    have h1 : ((2 * P.C) * d) * ((-(P.alpha / (P.L * P.C))) * jii) = -(P.alpha * (P.L * sq P.alpha)) := by
      show ((2 * P.C) * d) * ((-(P.alpha / (P.L * P.C))) * ((sq P.L * sq P.alpha) / (2 * d))) = _
      rw [neg_mul, mul_neg, m166_div_mul_div _ _ hLCNe h2DNe]
      have hCancel : ((2 * P.C) * d) * ((P.alpha * (sq P.L * sq P.alpha)) / ((P.L * P.C) * (2 * d))) =
          P.alpha * (P.L * sq P.alpha) := by
        apply eq_of_mul_right_cancel hLNe
        calc
          (((2 * P.C) * d) * ((P.alpha * (sq P.L * sq P.alpha)) / ((P.L * P.C) * (2 * d)))) * P.L
            = ((P.L * P.C) * (2 * d)) * ((P.alpha * (sq P.L * sq P.alpha)) / ((P.L * P.C) * (2 * d))) := by
                rw [mul_comm _ P.L, ← mul_assoc P.L ((2 * P.C) * d) _]
                have hDenEq : P.L * ((2 * P.C) * d) = (P.L * P.C) * (2 * d) := by
                  rw [mul_comm 2 P.C, mul_assoc P.C 2 d, ← mul_assoc P.L P.C (2 * d)]
                rw [hDenEq]
          _ = P.alpha * (sq P.L * sq P.alpha) := mul_div_cancel_left _ hLC2DNe
          _ = (P.alpha * (P.L * sq P.alpha)) * P.L := by
                unfold sq
                rw [mul_assoc P.alpha (P.L * (P.alpha * P.alpha)) P.L]
                rw [mul_comm (P.L * (P.alpha * P.alpha)) P.L, ← mul_assoc P.L P.L (P.alpha * P.alpha)]
      rw [hCancel]
    have h2 : ((2 * P.C) * d) * (jpar * (P.Rg / P.L)) = P.alpha * (P.C * (P.R * (P.Rg * P.alpha))) := by
      show ((2 * P.C) * d) * (((P.L * P.R * sq P.alpha) / (2 * d)) * (P.Rg / P.L)) = _
      rw [m166_div_mul_div _ _ h2DNe hLNe]
      apply eq_of_mul_right_cancel hLNe
      calc
        (((2 * P.C) * d) * (((P.L * P.R * sq P.alpha) * P.Rg) / ((2 * d) * P.L))) * P.L
          = P.C * (((2 * d) * P.L) * (((P.L * P.R * sq P.alpha) * P.Rg) / ((2 * d) * P.L))) := by
              rw [mul_comm 2 P.C, mul_assoc P.C 2 d, mul_assoc (P.C * (2 * d)) _ P.L]
              rw [mul_comm (((P.L * P.R * sq P.alpha) * P.Rg) / ((2 * d) * P.L)) P.L]
              rw [mul_assoc P.C (2 * d) _, ← mul_assoc (2 * d) P.L _]
        _ = P.C * ((P.L * P.R * sq P.alpha) * P.Rg) := by
              rw [mul_div_cancel_left _ (mul_ne_zero h2DNe hLNe)]
        _ = (P.alpha * (P.C * (P.R * (P.Rg * P.alpha)))) * P.L := by
              unfold sq
              rw [mul_assoc (P.L * P.R) (P.alpha * P.alpha) P.Rg]
              rw [mul_assoc P.alpha P.alpha P.Rg, mul_comm P.alpha P.Rg]
              rw [← mul_assoc (P.L * P.R) P.alpha (P.Rg * P.alpha), mul_assoc P.L P.R P.alpha]
              rw [mul_comm P.R P.alpha, ← mul_assoc P.L P.alpha P.R, mul_assoc (P.L * P.alpha) P.R (P.Rg * P.alpha)]
              rw [← mul_assoc P.C (P.L * P.alpha) (P.R * (P.Rg * P.alpha))]
              rw [mul_comm P.C (P.L * P.alpha), mul_assoc P.L P.alpha P.C]
              rw [mul_assoc P.L (P.alpha * P.C) (P.R * (P.Rg * P.alpha)), mul_assoc P.alpha P.C _]
              rw [mul_comm P.L _]
    have h3 : ((2 * P.C) * d) * ((-jperp) * (-(P.R / P.L))) = P.alpha * (P.C * sq P.R) := by
      show ((2 * P.C) * d) * ((-((P.L * P.R * P.alpha) / (2 * d))) * (-(P.R / P.L))) = _
      rw [neg_mul_neg, m166_div_mul_div _ _ h2DNe hLNe]
      apply eq_of_mul_right_cancel hLNe
      calc
        (((2 * P.C) * d) * (((P.L * P.R * P.alpha) * P.R) / ((2 * d) * P.L))) * P.L
          = P.C * (((2 * d) * P.L) * (((P.L * P.R * P.alpha) * P.R) / ((2 * d) * P.L))) := by
              rw [mul_comm 2 P.C, mul_assoc P.C 2 d, mul_assoc (P.C * (2 * d)) _ P.L]
              rw [mul_comm (((P.L * P.R * P.alpha) * P.R) / ((2 * d) * P.L)) P.L]
              rw [mul_assoc P.C (2 * d) _, ← mul_assoc (2 * d) P.L _]
        _ = P.C * ((P.L * P.R * P.alpha) * P.R) := by
              rw [mul_div_cancel_left _ (mul_ne_zero h2DNe hLNe)]
        _ = (P.alpha * (P.C * sq P.R)) * P.L := by
              unfold sq
              rw [mul_assoc (P.L * P.R) P.alpha P.R, mul_comm P.alpha P.R, ← mul_assoc (P.L * P.R) P.R P.alpha]
              rw [mul_assoc P.L P.R P.R, ← mul_assoc P.C (P.L * (P.R * P.R)) P.alpha]
              rw [← mul_assoc P.C P.L (P.R * P.R), mul_comm P.C P.L, mul_assoc P.L P.C (P.R * P.R)]
              rw [mul_assoc P.L (P.C * (P.R * P.R)) P.alpha, mul_comm (P.C * (P.R * P.R)) P.alpha, mul_comm P.L _]
    have h4 : ((2 * P.C) * d) * (-m0) = -(P.alpha * d) := by
      show ((2 * P.C) * d) * (-(P.alpha / (2 * P.C))) = _
      rw [mul_neg, mul_comm (2 * P.C) d, mul_assoc d (2 * P.C) _, mul_div_cancel_left _ h2CNe, mul_comm d P.alpha]
    rw [h1, h2, h3, h4]
    have hSumD : (-(P.alpha * (P.L * sq P.alpha)) +
        (P.alpha * (P.C * (P.R * (P.Rg * P.alpha))) + P.alpha * (P.C * sq P.R))) = P.alpha * d := by
      rw [add_comm (P.alpha * (P.C * (P.R * (P.Rg * P.alpha)))) (P.alpha * (P.C * sq P.R))]
      rw [← mul_add P.alpha (P.C * sq P.R) _, add_comm (-(P.alpha * (P.L * sq P.alpha))) _]
      rw [← mul_neg P.alpha (P.L * sq P.alpha), ← mul_add P.alpha _ _, ← sub_eq_add_neg]
      rfl
    rw [hSumD, add_neg_cancel]

  have hDRel4 : jpar + (-(P.R / P.L)) * jii = 0 := by
    have hProd : (-(P.R / P.L)) * jii = -jpar := by
      show (-(P.R / P.L)) * ((sq P.L * sq P.alpha) / (2 * d)) = -((P.L * P.R * sq P.alpha) / (2 * d))
      rw [neg_mul, m166_div_mul_div _ _ hLNe h2DNe]
      have hCancel : (P.R * (sq P.L * sq P.alpha)) / (P.L * (2 * d)) =
          (P.L * P.R * sq P.alpha) / (2 * d) := by
        apply m166_div_eq_of_mul_eq (mul_ne_zero hLNe h2DNe)
        calc
          (P.L * (2 * d)) * ((P.L * P.R * sq P.alpha) / (2 * d))
            = P.L * ((2 * d) * ((P.L * P.R * sq P.alpha) / (2 * d))) := mul_assoc P.L (2 * d) _
          _ = P.L * (P.L * P.R * sq P.alpha) := by rw [mul_div_cancel_left _ h2DNe]
          _ = P.R * (sq P.L * sq P.alpha) := by
                unfold sq
                rw [← mul_assoc P.L (P.L * P.R) (P.alpha * P.alpha), ← mul_assoc P.L P.L P.R]
                rw [mul_comm (P.L * P.L) P.R, mul_assoc P.R (P.L * P.L) (P.alpha * P.alpha)]
      rw [hCancel]
    rw [hProd, add_neg_cancel]

  have hD00 : m166_dualLyapunovRes P (m166_dualJ P) m166_idx0 m166_idx0 = 0 := by
    unfold m166_dualLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show (((0 * jqq + 0 * 0) + (-(1 / (P.L * P.C))) * jpar) + (-(P.alpha / (P.L * P.C))) * (-jperp)) +
         (((jqq * 0 + 0 * 0) + jpar * (-(1 / (P.L * P.C)))) + (-jperp) * (-(P.alpha / (P.L * P.C)))) + 0 = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [add_zero]
    repeat rw [zero_add]
    rw [mul_comm jpar _, mul_comm (-jperp) _, hDRel1, add_zero]

  have hD01 : m166_dualLyapunovRes P (m166_dualJ P) m166_idx0 m166_idx1 = 0 := by
    unfold m166_dualLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show (((0 * 0 + 0 * jqq) + (-(1 / (P.L * P.C))) * jperp) + (-(P.alpha / (P.L * P.C))) * jpar) +
         (((jqq * 0 + 0 * 0) + jpar * (P.alpha / (P.L * P.C))) + (-jperp) * (-(1 / (P.L * P.C)))) + 0 = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [add_zero]
    repeat rw [zero_add]
    rw [neg_mul_neg, neg_mul (1 / (P.L * P.C)) jperp, neg_mul (P.alpha / (P.L * P.C)) jpar]
    rw [mul_comm jpar _, mul_comm jperp _, add_comm (-((1 / (P.L * P.C)) * jperp)) _]
    rw [add_add_add_comm, neg_add_cancel, neg_add_cancel, add_zero]

  have hD02 : m166_dualLyapunovRes P (m166_dualJ P) m166_idx0 m166_idx2 = 0 := by
    unfold m166_dualLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show (((0 * jpar + 0 * jperp) + (-(1 / (P.L * P.C))) * jii) + (-(P.alpha / (P.L * P.C))) * 0) +
         (((jqq * 1 + 0 * 0) + jpar * (-(P.R / P.L))) + (-jperp) * (-(P.Rg / P.L))) + 0 = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [mul_one]
    repeat rw [add_zero]
    repeat rw [zero_add]
    rw [add_comm ((-(1 / (P.L * P.C))) * jii) _, add_assoc jqq (jpar * (-(P.R / P.L))) ((-jperp) * (-(P.Rg / P.L)))]
    rw [add_assoc jqq _ ((-(1 / (P.L * P.C))) * jii), add_comm (jpar * (-(P.R / P.L)) + (-jperp) * (-(P.Rg / P.L))) ((-(1 / (P.L * P.C))) * jii)]
    rw [← add_assoc jqq ((-(1 / (P.L * P.C))) * jii) _]
    exact hDRel2

  have hD03 : m166_dualLyapunovRes P (m166_dualJ P) m166_idx0 m166_idx3 = 0 := by
    unfold m166_dualLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show (((0 * (-jperp) + 0 * jpar) + (-(1 / (P.L * P.C))) * 0) + (-(P.alpha / (P.L * P.C))) * jii) +
         (((jqq * 0 + 0 * 1) + jpar * (P.Rg / P.L)) + (-jperp) * (-(P.R / P.L))) + (-m0) = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [add_zero]
    repeat rw [zero_add]
    exact hDRel3

  have hD11 : m166_dualLyapunovRes P (m166_dualJ P) m166_idx1 m166_idx1 = 0 := by
    unfold m166_dualLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show (((0 * 0 + 0 * jqq) + (P.alpha / (P.L * P.C)) * jperp) + (-(1 / (P.L * P.C))) * jpar) +
         (((0 * 0 + jqq * 0) + jperp * (P.alpha / (P.L * P.C))) + jpar * (-(1 / (P.L * P.C)))) + 0 = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [add_zero]
    repeat rw [zero_add]
    have hEq1 : (P.alpha / (P.L * P.C)) * jperp + (-(1 / (P.L * P.C))) * jpar = 0 := by
      rw [add_comm]
      have hNegNeg : (P.alpha / (P.L * P.C)) * jperp = (-(P.alpha / (P.L * P.C))) * (-jperp) :=
        (neg_mul_neg _ _).symm
      rw [hNegNeg]
      exact hDRel1
    rw [mul_comm jperp _, mul_comm jpar _, hEq1, add_zero]

  have hD12 : m166_dualLyapunovRes P (m166_dualJ P) m166_idx1 m166_idx2 = 0 := by
    unfold m166_dualLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show (((0 * jpar + 0 * jperp) + (P.alpha / (P.L * P.C)) * jii) + (-(1 / (P.L * P.C))) * 0) +
         (((0 * 1 + jqq * 0) + jperp * (-(P.R / P.L))) + jpar * (-(P.Rg / P.L))) + m0 = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [add_zero]
    repeat rw [zero_add]
    have hNeg3 : ((P.alpha / (P.L * P.C)) * jii + (jperp * (-(P.R / P.L)) + jpar * (-(P.Rg / P.L)))) + m0 =
        -(((-(P.alpha / (P.L * P.C))) * jii + (jpar * (P.Rg / P.L) + (-jperp) * (-(P.R / P.L)))) + (-m0)) := by
      rw [neg_add, neg_neg, neg_add, neg_mul, neg_neg, neg_add]
      rw [neg_mul_neg jperp (P.R / P.L), mul_neg jperp (P.R / P.L)]
      rw [mul_neg jpar (P.Rg / P.L), add_comm (-(jperp * (P.R / P.L))) (-(jpar * (P.Rg / P.L)))]
    rw [hNeg3, hDRel3, neg_zero]

  have hD13 : m166_dualLyapunovRes P (m166_dualJ P) m166_idx1 m166_idx3 = 0 := by
    unfold m166_dualLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show (((0 * (-jperp) + 0 * jpar) + (P.alpha / (P.L * P.C)) * 0) + (-(1 / (P.L * P.C))) * jii) +
         (((0 * 0 + jqq * 1) + jperp * (P.Rg / P.L)) + jpar * (-(P.R / P.L))) + 0 = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [mul_one]
    repeat rw [add_zero]
    repeat rw [zero_add]
    have hNN : jperp * (P.Rg / P.L) = (-jperp) * (-(P.Rg / P.L)) := (neg_mul_neg _ _).symm
    rw [hNN, add_comm (jqq + _) (jpar * (-(P.R / P.L)))]
    have hRearr : (-(1 / (P.L * P.C))) * jii + (jpar * (-(P.R / P.L)) + (jqq + (-jperp) * (-(P.Rg / P.L)))) =
        (jqq + (-(1 / (P.L * P.C))) * jii) + (jpar * (-(P.R / P.L)) + (-jperp) * (-(P.Rg / P.L))) := by
      rw [← add_assoc (jpar * (-(P.R / P.L))) jqq _, add_comm (jpar * (-(P.R / P.L))) jqq]
      rw [add_assoc jqq _ _, ← add_assoc ((-(1 / (P.L * P.C))) * jii) jqq _]
      rw [add_comm ((-(1 / (P.L * P.C))) * jii) jqq]
    rw [hRearr]
    exact hDRel2

  have hD22 : m166_dualLyapunovRes P (m166_dualJ P) m166_idx2 m166_idx2 = 0 := by
    unfold m166_dualLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show (((1 * jpar + 0 * jperp) + (-(P.R / P.L)) * jii) + (-(P.Rg / P.L)) * 0) +
         (((jpar * 1 + jperp * 0) + jii * (-(P.R / P.L))) + 0 * (-(P.Rg / P.L))) + 0 = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [one_mul]
    repeat rw [mul_one]
    repeat rw [add_zero]
    repeat rw [zero_add]
    rw [mul_comm jii _, hDRel4, add_zero]

  have hD23 : m166_dualLyapunovRes P (m166_dualJ P) m166_idx2 m166_idx3 = 0 := by
    unfold m166_dualLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show (((1 * (-jperp) + 0 * jpar) + (-(P.R / P.L)) * 0) + (-(P.Rg / P.L)) * jii) +
         (((jpar * 0 + jperp * 1) + jii * (P.Rg / P.L)) + 0 * (-(P.R / P.L))) + 0 = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [one_mul]
    repeat rw [mul_one]
    repeat rw [add_zero]
    repeat rw [zero_add]
    rw [neg_mul (P.Rg / P.L) jii, mul_comm jii (P.Rg / P.L), add_add_add_comm]
    rw [neg_add_cancel, neg_add_cancel, add_zero]

  have hD33 : m166_dualLyapunovRes P (m166_dualJ P) m166_idx3 m166_idx3 = 0 := by
    unfold m166_dualLyapunovRes m166_matMul m166_matTranspose
    rw [m166_finSum4, m166_finSum4]
    show (((0 * (-jperp) + 1 * jpar) + (P.Rg / P.L) * 0) + (-(P.R / P.L)) * jii) +
         ((((-jperp) * 0 + jpar * 1) + 0 * (P.Rg / P.L)) + jii * (-(P.R / P.L))) + 0 = 0
    repeat rw [zero_mul]
    repeat rw [mul_zero]
    repeat rw [one_mul]
    repeat rw [mul_one]
    repeat rw [add_zero]
    repeat rw [zero_add]
    rw [mul_comm jii _, hDRel4, add_zero]

  refine ⟨hJSym, ?_⟩
  apply m166_fin4_cases
  · apply m166_fin4_cases
    · exact hD00
    · exact hD01
    · exact hD02
    · exact hD03
  · apply m166_fin4_cases
    · rw [m166_dualRes_sym P _ hJSym hMsSym m166_idx0 m166_idx1]
      exact hD01
    · exact hD11
    · exact hD12
    · exact hD13
  · apply m166_fin4_cases
    · rw [m166_dualRes_sym P _ hJSym hMsSym m166_idx0 m166_idx2]
      exact hD02
    · rw [m166_dualRes_sym P _ hJSym hMsSym m166_idx1 m166_idx2]
      exact hD12
    · exact hD22
    · exact hD23
  · apply m166_fin4_cases
    · rw [m166_dualRes_sym P _ hJSym hMsSym m166_idx0 m166_idx3]
      exact hD03
    · rw [m166_dualRes_sym P _ hJSym hMsSym m166_idx1 m166_idx3]
      exact hD13
    · rw [m166_dualRes_sym P _ hJSym hMsSym m166_idx2 m166_idx3]
      exact hD23
    · exact hD33

-- ============================================================================
-- THEOREM 8: WICK-ISSERLIS WORK DIFFUSION & TEMPERATURE-INDEPENDENT TUR FORMULA
-- ============================================================================
/-- **Theorem 8 (`m166_wick_isserlis_work_diffusion_and_tur_closed_form`)**:
    Evaluating the 4x4 Wick-Isserlis Dual-Lyapunov trace `2 * D_W = 4 * Tr((Sigma * Ms * Sigma) * J)`
    proves:
    1. Exact closed-form work diffusion rate:
       `2 * D_W = 4 * C * R^2 * alpha^2 * theta^2 * (C * R^3 * (1 + alpha^2) + 3 * L * R * alpha^2 + L * Rg * alpha^3) / Delta^3`.
    2. Strict positivity `0 < 2 * D_W` whenever `L, R, C, alpha, theta, Delta > 0` and `0 ≤ Rg`.
    3. Exact equality `m166_turOperational P theta = m166_turClosedForm P` (bath temperature `theta`
       cancels identically out of the Thermodynamic Uncertainty Product)! -/
theorem m166_wick_isserlis_work_diffusion_and_tur_closed_form
    {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F)
    (theta : F)
    (hL : (0 : F) < P.L)
    (hR : (0 : F) < P.R)
    (hC : (0 : F) < P.C)
    (hRg : (0 : F) ≤ P.Rg)
    (ha : (0 : F) < P.alpha)
    (hth : (0 : F) < theta)
    (hDelta : (0 : F) < m166_delta P) :
    let d := m166_delta P
    let core := (P.C * (P.R * sq P.R) * (1 + sq P.alpha) + 3 * (P.L * P.R * sq P.alpha)) +
                P.L * P.Rg * (P.alpha * sq P.alpha)
    m166_twoWorkDiffusion P theta =
      (4 * P.C * sq P.R * sq P.alpha * sq theta * core) / (d * sq d) ∧
    (0 : F) < m166_twoWorkDiffusion P theta ∧
    m166_turOperational P theta = m166_turClosedForm P := by
  intro d core
  have hLNe : P.L ≠ 0 := ne_of_gt hL
  have hRNe : P.R ≠ 0 := ne_of_gt hR
  have hCNe : P.C ≠ 0 := ne_of_gt hC
  have haNe : P.alpha ≠ 0 := ne_of_gt ha
  have hthNe : theta ≠ 0 := ne_of_gt hth
  have hdNe : d ≠ 0 := ne_of_gt hDelta
  have hd2Ne : sq d ≠ 0 := mul_ne_zero hdNe hdNe
  have hd3Ne : d * sq d ≠ 0 := mul_ne_zero hdNe hd2Ne
  have hLDNe : P.L * d ≠ 0 := mul_ne_zero hLNe hdNe
  have h2DNe : 2 * d ≠ 0 := mul_ne_zero two_ne_zero hdNe
  have h2CNe : 2 * P.C ≠ 0 := mul_ne_zero two_ne_zero hCNe
  have h2CDNe : (2 * P.C) * d ≠ 0 := mul_ne_zero h2CNe hdNe

  let S := m166_primalSigma P theta
  let Ms := m166_workMatrixMs P
  let SM := m166_matMul S Ms
  let SMS := m166_matMul SM S
  let J := m166_dualJ P
  let m0 := P.alpha / (2 * P.C)
  let sqq := (sq P.C * sq P.R * theta) / d
  let sperp := (P.C * P.R * P.alpha * theta) / d
  let sii := (P.C * P.R * (P.R + P.Rg * P.alpha) * theta) / (P.L * d)
  let jqq := (P.alpha * ((P.C * sq P.R * P.alpha - P.C * P.R * P.Rg) + P.L * P.alpha)) / (2 * P.C * d)
  let jperp := (P.L * P.R * P.alpha) / (2 * d)
  let jii := (sq P.L * sq P.alpha) / (2 * d)

  have hSM00 : SM m166_idx0 m166_idx0 = sperp * m0 := by
    show finSum 4 (fun k => S m166_idx0 k * Ms k m166_idx0) = sperp * m0
    rw [m166_finSum4]
    show ((sqq * 0 + 0 * 0) + 0 * 0) + (-sperp) * (-m0) = sperp * m0
    repeat rw [mul_zero]
    repeat rw [zero_add]
    exact neg_mul_neg sperp m0
  have hSM01 : SM m166_idx0 m166_idx1 = 0 := by
    show finSum 4 (fun k => S m166_idx0 k * Ms k m166_idx1) = 0
    rw [m166_finSum4]
    show ((sqq * 0 + 0 * 0) + 0 * m0) + (-sperp) * 0 = 0
    repeat rw [mul_zero]
    repeat rw [zero_mul]
    repeat rw [add_zero]
  have hSM02 : SM m166_idx0 m166_idx2 = 0 := by
    show finSum 4 (fun k => S m166_idx0 k * Ms k m166_idx2) = 0
    rw [m166_finSum4]
    show ((sqq * 0 + 0 * m0) + 0 * 0) + (-sperp) * 0 = 0
    repeat rw [mul_zero]
    repeat rw [zero_mul]
    repeat rw [add_zero]
  have hSM03 : SM m166_idx0 m166_idx3 = -(sqq * m0) := by
    show finSum 4 (fun k => S m166_idx0 k * Ms k m166_idx3) = -(sqq * m0)
    rw [m166_finSum4]
    show ((sqq * (-m0) + 0 * 0) + 0 * 0) + (-sperp) * 0 = -(sqq * m0)
    repeat rw [mul_zero]
    repeat rw [add_zero]
    exact mul_neg sqq m0

  have hSM10 : SM m166_idx1 m166_idx0 = 0 := by
    show finSum 4 (fun k => S m166_idx1 k * Ms k m166_idx0) = 0
    rw [m166_finSum4]
    show ((0 * 0 + sqq * 0) + sperp * 0) + 0 * (-m0) = 0
    repeat rw [mul_zero]
    repeat rw [zero_mul]
    repeat rw [add_zero]
  have hSM11 : SM m166_idx1 m166_idx1 = sperp * m0 := by
    show finSum 4 (fun k => S m166_idx1 k * Ms k m166_idx1) = sperp * m0
    rw [m166_finSum4]
    show ((0 * 0 + sqq * 0) + sperp * m0) + 0 * 0 = sperp * m0
    repeat rw [mul_zero]
    repeat rw [add_zero]
    repeat rw [zero_add]
  have hSM12 : SM m166_idx1 m166_idx2 = sqq * m0 := by
    show finSum 4 (fun k => S m166_idx1 k * Ms k m166_idx2) = sqq * m0
    rw [m166_finSum4]
    show ((0 * 0 + sqq * m0) + sperp * 0) + 0 * 0 = sqq * m0
    repeat rw [mul_zero]
    repeat rw [add_zero]
    repeat rw [zero_add]
  have hSM13 : SM m166_idx1 m166_idx3 = 0 := by
    show finSum 4 (fun k => S m166_idx1 k * Ms k m166_idx3) = 0
    rw [m166_finSum4]
    show ((0 * (-m0) + sqq * 0) + sperp * 0) + 0 * 0 = 0
    repeat rw [mul_zero]
    repeat rw [zero_mul]
    repeat rw [add_zero]

  have hSM20 : SM m166_idx2 m166_idx0 = 0 := by
    show finSum 4 (fun k => S m166_idx2 k * Ms k m166_idx0) = 0
    rw [m166_finSum4]
    show ((0 * 0 + sperp * 0) + sii * 0) + 0 * (-m0) = 0
    repeat rw [mul_zero]
    repeat rw [zero_mul]
    repeat rw [add_zero]
  have hSM21 : SM m166_idx2 m166_idx1 = sii * m0 := by
    show finSum 4 (fun k => S m166_idx2 k * Ms k m166_idx1) = sii * m0
    rw [m166_finSum4]
    show ((0 * 0 + sperp * 0) + sii * m0) + 0 * 0 = sii * m0
    repeat rw [mul_zero]
    repeat rw [add_zero]
    repeat rw [zero_add]
  have hSM22 : SM m166_idx2 m166_idx2 = sperp * m0 := by
    show finSum 4 (fun k => S m166_idx2 k * Ms k m166_idx2) = sperp * m0
    rw [m166_finSum4]
    show ((0 * 0 + sperp * m0) + sii * 0) + 0 * 0 = sperp * m0
    repeat rw [mul_zero]
    repeat rw [add_zero]
    repeat rw [zero_add]
  have hSM23 : SM m166_idx2 m166_idx3 = 0 := by
    show finSum 4 (fun k => S m166_idx2 k * Ms k m166_idx3) = 0
    rw [m166_finSum4]
    show ((0 * (-m0) + sperp * 0) + sii * 0) + 0 * 0 = 0
    repeat rw [mul_zero]
    repeat rw [zero_mul]
    repeat rw [add_zero]

  have hSM30 : SM m166_idx3 m166_idx0 = -(sii * m0) := by
    show finSum 4 (fun k => S m166_idx3 k * Ms k m166_idx0) = -(sii * m0)
    rw [m166_finSum4]
    show (((-sperp) * 0 + 0 * 0) + 0 * 0) + sii * (-m0) = -(sii * m0)
    repeat rw [mul_zero]
    repeat rw [zero_add]
    exact mul_neg sii m0
  have hSM31 : SM m166_idx3 m166_idx1 = 0 := by
    show finSum 4 (fun k => S m166_idx3 k * Ms k m166_idx1) = 0
    rw [m166_finSum4]
    show (((-sperp) * 0 + 0 * 0) + 0 * m0) + sii * 0 = 0
    repeat rw [mul_zero]
    repeat rw [zero_mul]
    repeat rw [add_zero]
  have hSM32 : SM m166_idx3 m166_idx2 = 0 := by
    show finSum 4 (fun k => S m166_idx3 k * Ms k m166_idx2) = 0
    rw [m166_finSum4]
    show (((-sperp) * 0 + 0 * m0) + 0 * 0) + sii * 0 = 0
    repeat rw [mul_zero]
    repeat rw [zero_mul]
    repeat rw [add_zero]
  have hSM33 : SM m166_idx3 m166_idx3 = sperp * m0 := by
    show finSum 4 (fun k => S m166_idx3 k * Ms k m166_idx3) = sperp * m0
    rw [m166_finSum4]
    show (((-sperp) * (-m0) + 0 * 0) + 0 * 0) + sii * 0 = sperp * m0
    repeat rw [mul_zero]
    repeat rw [add_zero]
    exact neg_mul_neg sperp m0

  have hSMS00 : SMS m166_idx0 m166_idx0 = 2 * (m0 * (sperp * sqq)) := by
    show finSum 4 (fun k => SM m166_idx0 k * S k m166_idx0) = _
    rw [m166_finSum4, hSM00, hSM01, hSM02, hSM03]
    show (((sperp * m0) * sqq + 0 * 0) + 0 * 0) + (-(sqq * m0)) * (-sperp) = _
    repeat rw [zero_mul]
    repeat rw [add_zero]
    rw [neg_mul_neg, mul_comm sperp m0, mul_assoc m0 sperp sqq]
    rw [mul_comm sqq m0, mul_assoc m0 sqq sperp, mul_comm sqq sperp, ← m166_two_mul]
  have hSMS01 : SMS m166_idx0 m166_idx1 = 0 := by
    show finSum 4 (fun k => SM m166_idx0 k * S k m166_idx1) = 0
    rw [m166_finSum4, hSM00, hSM01, hSM02, hSM03]
    show (((sperp * m0) * 0 + 0 * sqq) + 0 * sperp) + (-(sqq * m0)) * 0 = 0
    repeat rw [mul_zero]
    repeat rw [zero_mul]
    repeat rw [add_zero]
  have hSMS02 : SMS m166_idx0 m166_idx2 = 0 := by
    show finSum 4 (fun k => SM m166_idx0 k * S k m166_idx2) = 0
    rw [m166_finSum4, hSM00, hSM01, hSM02, hSM03]
    show (((sperp * m0) * 0 + 0 * sperp) + 0 * sii) + (-(sqq * m0)) * 0 = 0
    repeat rw [mul_zero]
    repeat rw [zero_mul]
    repeat rw [add_zero]
  have hSMS03 : SMS m166_idx0 m166_idx3 = -(m0 * (sqq * sii + sq sperp)) := by
    show finSum 4 (fun k => SM m166_idx0 k * S k m166_idx3) = _
    rw [m166_finSum4, hSM00, hSM01, hSM02, hSM03]
    show (((sperp * m0) * (-sperp) + 0 * 0) + 0 * 0) + (-(sqq * m0)) * sii = _
    repeat rw [zero_mul]
    repeat rw [add_zero]
    unfold sq
    rw [mul_neg (sperp * m0) sperp, neg_mul (sqq * m0) sii, ← neg_add]
    rw [mul_comm sperp m0, mul_assoc m0 sperp sperp, mul_comm sqq m0, mul_assoc m0 sqq sii]
    rw [add_comm (m0 * (sperp * sperp)) (m0 * (sqq * sii)), ← mul_add m0 _ _]

  have hSMS10 : SMS m166_idx1 m166_idx0 = 0 := by
    show finSum 4 (fun k => SM m166_idx1 k * S k m166_idx0) = 0
    rw [m166_finSum4, hSM10, hSM11, hSM12, hSM13]
    show ((0 * sqq + (sperp * m0) * 0) + (sqq * m0) * 0) + 0 * (-sperp) = 0
    repeat rw [mul_zero]
    repeat rw [zero_mul]
    repeat rw [add_zero]
  have hSMS11 : SMS m166_idx1 m166_idx1 = 2 * (m0 * (sperp * sqq)) := by
    show finSum 4 (fun k => SM m166_idx1 k * S k m166_idx1) = _
    rw [m166_finSum4, hSM10, hSM11, hSM12, hSM13]
    show ((0 * 0 + (sperp * m0) * sqq) + (sqq * m0) * sperp) + 0 * 0 = _
    repeat rw [zero_mul]
    repeat rw [add_zero]
    repeat rw [zero_add]
    rw [mul_comm sperp m0, mul_assoc m0 sperp sqq, mul_comm sqq m0, mul_assoc m0 sqq sperp, mul_comm sqq sperp, ← m166_two_mul]
  have hSMS12 : SMS m166_idx1 m166_idx2 = m0 * (sqq * sii + sq sperp) := by
    show finSum 4 (fun k => SM m166_idx1 k * S k m166_idx2) = _
    rw [m166_finSum4, hSM10, hSM11, hSM12, hSM13]
    show ((0 * 0 + (sperp * m0) * sperp) + (sqq * m0) * sii) + 0 * 0 = _
    repeat rw [zero_mul]
    repeat rw [add_zero]
    repeat rw [zero_add]
    unfold sq
    rw [mul_comm sperp m0, mul_assoc m0 sperp sperp, mul_comm sqq m0, mul_assoc m0 sqq sii]
    rw [add_comm (m0 * (sperp * sperp)) (m0 * (sqq * sii)), ← mul_add m0 _ _]
  have hSMS13 : SMS m166_idx1 m166_idx3 = 0 := by
    show finSum 4 (fun k => SM m166_idx1 k * S k m166_idx3) = 0
    rw [m166_finSum4, hSM10, hSM11, hSM12, hSM13]
    show ((0 * (-sperp) + (sperp * m0) * 0) + (sqq * m0) * 0) + 0 * sii = 0
    repeat rw [mul_zero]
    repeat rw [zero_mul]
    repeat rw [add_zero]

  have hSMS20 : SMS m166_idx2 m166_idx0 = 0 := by
    show finSum 4 (fun k => SM m166_idx2 k * S k m166_idx0) = 0
    rw [m166_finSum4, hSM20, hSM21, hSM22, hSM23]
    show ((0 * sqq + (sii * m0) * 0) + (sperp * m0) * 0) + 0 * (-sperp) = 0
    repeat rw [mul_zero]
    repeat rw [zero_mul]
    repeat rw [add_zero]
  have hSMS21 : SMS m166_idx2 m166_idx1 = m0 * (sqq * sii + sq sperp) := by
    show finSum 4 (fun k => SM m166_idx2 k * S k m166_idx1) = _
    rw [m166_finSum4, hSM20, hSM21, hSM22, hSM23]
    show ((0 * 0 + (sii * m0) * sqq) + (sperp * m0) * sperp) + 0 * 0 = _
    repeat rw [zero_mul]
    repeat rw [add_zero]
    repeat rw [zero_add]
    unfold sq
    rw [mul_comm sii m0, mul_assoc m0 sii sqq, mul_comm sii sqq]
    rw [mul_comm sperp m0, mul_assoc m0 sperp sperp, ← mul_add m0 _ _]
  have hSMS22 : SMS m166_idx2 m166_idx2 = 2 * (m0 * (sii * sperp)) := by
    show finSum 4 (fun k => SM m166_idx2 k * S k m166_idx2) = _
    rw [m166_finSum4, hSM20, hSM21, hSM22, hSM23]
    show ((0 * 0 + (sii * m0) * sperp) + (sperp * m0) * sii) + 0 * 0 = _
    repeat rw [zero_mul]
    repeat rw [add_zero]
    repeat rw [zero_add]
    rw [mul_comm sii m0, mul_assoc m0 sii sperp, mul_comm sperp m0, mul_assoc m0 sperp sii, mul_comm sperp sii, ← m166_two_mul]
  have hSMS23 : SMS m166_idx2 m166_idx3 = 0 := by
    show finSum 4 (fun k => SM m166_idx2 k * S k m166_idx3) = 0
    rw [m166_finSum4, hSM20, hSM21, hSM22, hSM23]
    show ((0 * (-sperp) + (sii * m0) * 0) + (sperp * m0) * 0) + 0 * sii = 0
    repeat rw [mul_zero]
    repeat rw [zero_mul]
    repeat rw [add_zero]

  have hSMS30 : SMS m166_idx3 m166_idx0 = -(m0 * (sqq * sii + sq sperp)) := by
    show finSum 4 (fun k => SM m166_idx3 k * S k m166_idx0) = _
    rw [m166_finSum4, hSM30, hSM31, hSM32, hSM33]
    show (((-(sii * m0)) * sqq + 0 * 0) + 0 * 0) + (sperp * m0) * (-sperp) = _
    repeat rw [zero_mul]
    repeat rw [add_zero]
    unfold sq
    rw [neg_mul (sii * m0) sqq, mul_neg (sperp * m0) sperp, ← neg_add]
    rw [mul_comm sii m0, mul_assoc m0 sii sqq, mul_comm sii sqq]
    rw [mul_comm sperp m0, mul_assoc m0 sperp sperp, ← mul_add m0 _ _]
  have hSMS31 : SMS m166_idx3 m166_idx1 = 0 := by
    show finSum 4 (fun k => SM m166_idx3 k * S k m166_idx1) = 0
    rw [m166_finSum4, hSM30, hSM31, hSM32, hSM33]
    show (((-(sii * m0)) * 0 + 0 * sqq) + 0 * sperp) + (sperp * m0) * 0 = 0
    repeat rw [mul_zero]
    repeat rw [zero_mul]
    repeat rw [add_zero]
  have hSMS32 : SMS m166_idx3 m166_idx2 = 0 := by
    show finSum 4 (fun k => SM m166_idx3 k * S k m166_idx2) = 0
    rw [m166_finSum4, hSM30, hSM31, hSM32, hSM33]
    show (((-(sii * m0)) * 0 + 0 * sperp) + 0 * sii) + (sperp * m0) * 0 = 0
    repeat rw [mul_zero]
    repeat rw [zero_mul]
    repeat rw [add_zero]
  have hSMS33 : SMS m166_idx3 m166_idx3 = 2 * (m0 * (sii * sperp)) := by
    show finSum 4 (fun k => SM m166_idx3 k * S k m166_idx3) = _
    rw [m166_finSum4, hSM30, hSM31, hSM32, hSM33]
    show (((-(sii * m0)) * (-sperp) + 0 * 0) + 0 * 0) + (sperp * m0) * sii = _
    repeat rw [zero_mul]
    repeat rw [add_zero]
    rw [neg_mul_neg, mul_comm sii m0, mul_assoc m0 sii sperp]
    rw [mul_comm sperp m0, mul_assoc m0 sperp sii, mul_comm sperp sii, ← m166_two_mul]

  have hTrId : m166_twoWorkDiffusion P theta =
      (4 * (2 * m0)) * ((2 * ((sperp * sqq) * jqq) + (sqq * sii + sq sperp) * jperp) +
                        ((sqq * sii + sq sperp) * jperp + 2 * ((sii * sperp) * jii))) := by
    show 4 * finSum 4 (fun k => m166_matMul SMS J k k) = _
    rw [m166_finSum4]
    have hK0 : m166_matMul SMS J m166_idx0 m166_idx0 =
        m0 * (2 * ((sperp * sqq) * jqq) + (sqq * sii + sq sperp) * jperp) := by
      show finSum 4 (fun k => SMS m166_idx0 k * J k m166_idx0) = _
      rw [m166_finSum4, hSMS00, hSMS01, hSMS02, hSMS03]
      show (((2 * (m0 * (sperp * sqq))) * jqq + 0 * 0) + 0 * ((P.L * P.R * sq P.alpha) / (2 * d))) +
           (-(m0 * (sqq * sii + sq sperp))) * (-jperp) = _
      repeat rw [zero_mul]
      repeat rw [add_zero]
      rw [neg_mul_neg, ← mul_assoc 2 m0 (sperp * sqq), mul_comm 2 m0, mul_assoc m0 2 _, mul_assoc m0 (2 * (sperp * sqq)) jqq]
      rw [mul_assoc 2 (sperp * sqq) jqq, mul_assoc m0 (sqq * sii + sq sperp) jperp, ← mul_add m0 _ _]
    have hK1 : m166_matMul SMS J m166_idx1 m166_idx1 =
        m0 * (2 * ((sperp * sqq) * jqq) + (sqq * sii + sq sperp) * jperp) := by
      show finSum 4 (fun k => SMS m166_idx1 k * J k m166_idx1) = _
      rw [m166_finSum4, hSMS10, hSMS11, hSMS12, hSMS13]
      show ((0 * 0 + (2 * (m0 * (sperp * sqq))) * jqq) + (m0 * (sqq * sii + sq sperp)) * jperp) +
           0 * ((P.L * P.R * sq P.alpha) / (2 * d)) = _
      repeat rw [zero_mul]
      repeat rw [add_zero]
      repeat rw [zero_add]
      rw [← mul_assoc 2 m0 (sperp * sqq), mul_comm 2 m0, mul_assoc m0 2 _, mul_assoc m0 (2 * (sperp * sqq)) jqq]
      rw [mul_assoc 2 (sperp * sqq) jqq, mul_assoc m0 (sqq * sii + sq sperp) jperp, ← mul_add m0 _ _]
    have hK2 : m166_matMul SMS J m166_idx2 m166_idx2 =
        m0 * ((sqq * sii + sq sperp) * jperp + 2 * ((sii * sperp) * jii)) := by
      show finSum 4 (fun k => SMS m166_idx2 k * J k m166_idx2) = _
      rw [m166_finSum4, hSMS20, hSMS21, hSMS22, hSMS23]
      show ((0 * ((P.L * P.R * sq P.alpha) / (2 * d)) + (m0 * (sqq * sii + sq sperp)) * jperp) +
            (2 * (m0 * (sii * sperp))) * jii) + 0 * 0 = _
      repeat rw [zero_mul]
      repeat rw [add_zero]
      repeat rw [zero_add]
      rw [← mul_assoc 2 m0 (sii * sperp), mul_comm 2 m0, mul_assoc m0 2 _, mul_assoc m0 (2 * (sii * sperp)) jii]
      rw [mul_assoc 2 (sii * sperp) jii, mul_assoc m0 (sqq * sii + sq sperp) jperp, ← mul_add m0 _ _]
    have hK3 : m166_matMul SMS J m166_idx3 m166_idx3 =
        m0 * ((sqq * sii + sq sperp) * jperp + 2 * ((sii * sperp) * jii)) := by
      show finSum 4 (fun k => SMS m166_idx3 k * J k m166_idx3) = _
      rw [m166_finSum4, hSMS30, hSMS31, hSMS32, hSMS33]
      show (((-(m0 * (sqq * sii + sq sperp))) * (-jperp) + 0 * ((P.L * P.R * sq P.alpha) / (2 * d))) +
            0 * 0) + (2 * (m0 * (sii * sperp))) * jii = _
      repeat rw [zero_mul]
      repeat rw [add_zero]
      rw [neg_mul_neg, ← mul_assoc 2 m0 (sii * sperp), mul_comm 2 m0, mul_assoc m0 2 _, mul_assoc m0 (2 * (sii * sperp)) jii]
      rw [mul_assoc 2 (sii * sperp) jii, mul_assoc m0 (sqq * sii + sq sperp) jperp, ← mul_add m0 _ _]
    rw [hK0, hK1, hK2, hK3]
    rw [add_assoc (m0 * _ + m0 * _) (m0 * _) (m0 * _)]
    rw [← m166_two_mul (m0 * (2 * ((sperp * sqq) * jqq) + (sqq * sii + sq sperp) * jperp))]
    rw [← m166_two_mul (m0 * ((sqq * sii + sq sperp) * jperp + 2 * ((sii * sperp) * jii)))]
    rw [← mul_assoc 2 m0 _, ← mul_assoc 2 m0 _, ← mul_add (2 * m0) _ _, ← mul_assoc 4 (2 * m0) _]

  have h2m0 : 2 * m0 = P.alpha / P.C := by
    show 2 * (P.alpha / (2 * P.C)) = P.alpha / P.C
    rw [m166_mul_div_assoc 2 P.alpha (2 * P.C)]
    apply m166_div_eq_of_mul_eq h2CNe
    calc
      (2 * P.C) * (P.alpha / P.C) = 2 * (P.C * (P.alpha / P.C)) := mul_assoc 2 P.C _
      _ = 2 * P.alpha := by rw [mul_div_cancel_left P.alpha hCNe]

  have hPiece1 : 2 * ((sperp * sqq) * jqq) =
      (sq P.C * (P.R * sq P.R) * sq P.alpha * sq theta *
        ((P.C * sq P.R * P.alpha - P.C * P.R * P.Rg) + P.L * P.alpha)) / (d * sq d) := by
    show 2 * ((((P.C * P.R * P.alpha * theta) / d) * ((sq P.C * sq P.R * theta) / d)) *
         ((P.alpha * ((P.C * sq P.R * P.alpha - P.C * P.R * P.Rg) + P.L * P.alpha)) / (2 * P.C * d))) = _
    have hddEq : d * d = sq d := rfl
    rw [m166_div_mul_div _ _ hdNe hdNe, hddEq, m166_div_mul_div _ _ hd2Ne h2CDNe, m166_mul_div_assoc 2 _ _]
    apply m166_div_eq_of_mul_eq (mul_ne_zero hd2Ne h2CDNe)
    calc
      (sq d * (2 * P.C * d)) *
        ((sq P.C * (P.R * sq P.R) * sq P.alpha * sq theta *
          ((P.C * sq P.R * P.alpha - P.C * P.R * P.Rg) + P.L * P.alpha)) / (d * sq d))
        = (2 * P.C) * ((d * sq d) *
            ((sq P.C * (P.R * sq P.R) * sq P.alpha * sq theta *
              ((P.C * sq P.R * P.alpha - P.C * P.R * P.Rg) + P.L * P.alpha)) / (d * sq d))) := by
            rw [← mul_assoc (sq d) (2 * P.C) d, mul_comm (sq d) (2 * P.C), mul_assoc (2 * P.C) (sq d) d]
            rw [mul_comm (sq d) d, mul_assoc (2 * P.C) (d * sq d) _]
      _ = (2 * P.C) * (sq P.C * (P.R * sq P.R) * sq P.alpha * sq theta *
            ((P.C * sq P.R * P.alpha - P.C * P.R * P.Rg) + P.L * P.alpha)) := by
            rw [mul_div_cancel_left _ hd3Ne]
      _ = 2 * (((P.C * P.R * P.alpha * theta) * (sq P.C * sq P.R * theta)) *
            (P.alpha * ((P.C * sq P.R * P.alpha - P.C * P.R * P.Rg) + P.L * P.alpha))) := by
            unfold sq
            let U := (P.C * (P.R * P.R) * P.alpha - P.C * P.R * P.Rg) + P.L * P.alpha
            rw [mul_assoc 2 P.C _]
            have hIn : P.C * ((((P.C * P.C) * (P.R * (P.R * P.R)) * (P.alpha * P.alpha)) * (theta * theta)) * U) =
                (((P.C * P.R * P.alpha * theta) * ((P.C * P.C) * (P.R * P.R) * theta)) * (P.alpha * U)) := by
              rw [← mul_assoc P.C _ U]
              rw [← mul_assoc ((P.C * P.R * P.alpha * theta) * ((P.C * P.C) * (P.R * P.R) * theta)) P.alpha U]
              have hCoreP : P.C * (((P.C * P.C) * (P.R * (P.R * P.R)) * (P.alpha * P.alpha)) * (theta * theta)) =
                  ((P.C * P.R * P.alpha * theta) * ((P.C * P.C) * (P.R * P.R) * theta)) * P.alpha := by
                have hCP : P.C * ((P.C * P.C) * (P.R * (P.R * P.R)) * (P.alpha * P.alpha)) =
                    ((P.C * P.R * P.alpha) * ((P.C * P.C) * (P.R * P.R))) * P.alpha := by
                  rw [mul_assoc (P.C * P.R * P.alpha) ((P.C * P.C) * (P.R * P.R)) P.alpha]
                  rw [mul_comm ((P.C * P.C) * (P.R * P.R)) P.alpha]
                  rw [← mul_assoc (P.C * P.R * P.alpha) P.alpha _, mul_assoc (P.C * P.R) P.alpha P.alpha]
                  rw [mul_comm ((P.C * P.R) * (P.alpha * P.alpha)) ((P.C * P.C) * (P.R * P.R))]
                  rw [← mul_assoc ((P.C * P.C) * (P.R * P.R)) (P.C * P.R) (P.alpha * P.alpha)]
                  rw [mul_mul_mul_comm (P.C * P.C) (P.R * P.R) P.C P.R, mul_comm (P.C * P.C) P.C, mul_comm (P.R * P.R) P.R]
                  rw [mul_assoc P.C (P.C * P.C) (P.R * (P.R * P.R)), mul_assoc P.C _ (P.alpha * P.alpha)]
                rw [← mul_assoc P.C ((P.C * P.C) * (P.R * (P.R * P.R)) * (P.alpha * P.alpha)) (theta * theta)]
                rw [mul_mul_mul_comm (P.C * P.R * P.alpha) theta ((P.C * P.C) * (P.R * P.R)) theta]
                rw [mul_assoc ((P.C * P.R * P.alpha) * ((P.C * P.C) * (P.R * P.R))) (theta * theta) P.alpha]
                rw [mul_comm (theta * theta) P.alpha]
                rw [← mul_assoc ((P.C * P.R * P.alpha) * ((P.C * P.C) * (P.R * P.R))) P.alpha (theta * theta)]
                exact congrArg (fun z => z * (theta * theta)) hCP
              rw [hCoreP]
            exact congrArg (fun z => 2 * z) hIn

  have hPiece2 : 2 * ((sqq * sii + sq sperp) * jperp) =
      (sq P.C * (P.R * sq P.R) * P.alpha * sq theta *
        ((P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) + P.L * sq P.alpha)) / (d * sq d) := by
    have hSumS : sqq * sii + sq sperp =
        (sq P.C * sq P.R * sq theta *
          ((P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) + P.L * sq P.alpha)) / (P.L * sq d) := by
      show ((sq P.C * sq P.R * theta) / d) *
           ((P.C * P.R * (P.R + P.Rg * P.alpha) * theta) / (P.L * d)) +
           sq ((P.C * P.R * P.alpha * theta) / d) = _
      rw [m166_div_mul_div _ _ hdNe hLDNe, m166_sq_div _ hdNe]
      have hDenSwap : d * (P.L * d) = P.L * sq d := by
        unfold sq
        rw [← mul_assoc d P.L d, mul_comm d P.L, mul_assoc]
      rw [hDenSwap, m166_scale_div (k := P.L) (sq (P.C * P.R * P.alpha * theta)) hLNe hd2Ne]
      rw [m166_div_add_div_same]
      have hN1 : (sq P.C * sq P.R * theta) * (P.C * P.R * (P.R + P.Rg * P.alpha) * theta) =
          (sq P.C * sq P.R * sq theta) * (P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) := by
        unfold sq
        rw [mul_mul_mul_comm (P.C * P.C * (P.R * P.R)) theta (P.C * P.R * (P.R + P.Rg * P.alpha)) theta]
        rw [mul_comm (P.C * P.C * (P.R * P.R) * (P.C * P.R * (P.R + P.Rg * P.alpha))) (theta * theta)]
        rw [← mul_assoc (theta * theta) (P.C * P.C * (P.R * P.R)) _, mul_comm (theta * theta) (P.C * P.C * (P.R * P.R))]
        have hDist : P.C * P.R * (P.R + P.Rg * P.alpha) =
            P.C * (P.R * P.R) + P.C * (P.R * (P.Rg * P.alpha)) := by
          rw [mul_add (P.C * P.R) P.R (P.Rg * P.alpha), mul_assoc P.C P.R P.R, mul_assoc P.C P.R _]
        rw [hDist]
      have hN2 : P.L * sq (P.C * P.R * P.alpha * theta) =
          (sq P.C * sq P.R * sq theta) * (P.L * sq P.alpha) := by
        rw [m166_sq_mul (P.C * P.R * P.alpha) theta, m166_sq_mul (P.C * P.R) P.alpha, m166_sq_mul P.C P.R]
        rw [mul_assoc (sq P.C * sq P.R) (sq P.alpha) (sq theta), mul_comm (sq P.alpha) (sq theta)]
        rw [← mul_assoc (sq P.C * sq P.R) (sq theta) (sq P.alpha)]
        rw [← mul_assoc P.L (sq P.C * sq P.R * sq theta) (sq P.alpha)]
        rw [mul_comm P.L (sq P.C * sq P.R * sq theta), mul_assoc]
      rw [hN1, hN2, ← mul_add (sq P.C * sq P.R * sq theta) _ _]
    rw [hSumS]
    show 2 * (((sq P.C * sq P.R * sq theta *
          ((P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) + P.L * sq P.alpha)) / (P.L * sq d)) *
          ((P.L * P.R * P.alpha) / (2 * d))) = _
    rw [m166_div_mul_div _ _ (mul_ne_zero hLNe hd2Ne) h2DNe, m166_mul_div_assoc 2 _ _]
    apply m166_div_eq_of_mul_eq (mul_ne_zero (mul_ne_zero hLNe hd2Ne) h2DNe)
    let V := (P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) + P.L * sq P.alpha
    calc
      ((P.L * sq d) * (2 * d)) * ((sq P.C * (P.R * sq P.R) * P.alpha * sq theta * V) / (d * sq d))
        = (2 * P.L) * ((d * sq d) * ((sq P.C * (P.R * sq P.R) * P.alpha * sq theta * V) / (d * sq d))) := by
            rw [mul_mul_mul_comm P.L (sq d) 2 d, mul_comm P.L 2, mul_comm (sq d) d, mul_assoc (2 * P.L) (d * sq d) _]
      _ = (2 * P.L) * (sq P.C * (P.R * sq P.R) * P.alpha * sq theta * V) := by
            rw [mul_div_cancel_left _ hd3Ne]
      _ = 2 * ((sq P.C * sq P.R * sq theta * V) * (P.L * P.R * P.alpha)) := by
            rw [mul_assoc 2 P.L _]
            apply congrArg (fun z => 2 * z)
            rw [← mul_assoc P.L (sq P.C * (P.R * sq P.R) * P.alpha * sq theta) V]
            rw [mul_assoc (sq P.C * sq P.R * sq theta) V (P.L * P.R * P.alpha)]
            rw [mul_comm V (P.L * P.R * P.alpha), ← mul_assoc (sq P.C * sq P.R * sq theta) (P.L * P.R * P.alpha) V]
            apply congrArg (fun z => z * V)
            rw [mul_comm (sq P.C * sq P.R * sq theta) (P.L * P.R * P.alpha)]
            rw [mul_assoc P.L P.R P.alpha, mul_assoc P.L (P.R * P.alpha) (sq P.C * sq P.R * sq theta)]
            apply congrArg (fun z => P.L * z)
            rw [← mul_assoc (P.R * P.alpha) (sq P.C * sq P.R) (sq theta)]
            rw [mul_comm (P.R * P.alpha) (sq P.C * sq P.R)]
            rw [mul_assoc (sq P.C) (sq P.R) (P.R * P.alpha), ← mul_assoc (sq P.R) P.R P.alpha]
            rw [mul_comm (sq P.R) P.R, ← mul_assoc (sq P.C) (P.R * sq P.R) P.alpha]

  have hPiece3 : 2 * ((sii * sperp) * jii) =
      (sq P.C * sq P.R * (P.alpha * sq P.alpha) * sq theta * (P.L * (P.R + P.Rg * P.alpha))) / (d * sq d) := by
    show 2 * ((((P.C * P.R * (P.R + P.Rg * P.alpha) * theta) / (P.L * d)) *
               ((P.C * P.R * P.alpha * theta) / d)) *
              ((sq P.L * sq P.alpha) / (2 * d))) = _
    rw [m166_div_mul_div _ _ hLDNe hdNe, m166_div_mul_div _ _ (mul_ne_zero hLDNe hdNe) h2DNe, m166_mul_div_assoc 2 _ _]
    apply m166_div_eq_of_mul_eq (mul_ne_zero (mul_ne_zero hLDNe hdNe) h2DNe)
    let W := P.R + P.Rg * P.alpha
    calc
      (((P.L * d) * d) * (2 * d)) *
        ((sq P.C * sq P.R * (P.alpha * sq P.alpha) * sq theta * (P.L * W)) / (d * sq d))
        = (2 * P.L) * ((d * sq d) *
            ((sq P.C * sq P.R * (P.alpha * sq P.alpha) * sq theta * (P.L * W)) / (d * sq d))) := by
            unfold sq
            rw [mul_assoc P.L d d, mul_mul_mul_comm P.L (d * d) 2 d, mul_comm P.L 2, mul_comm (d * d) d]
            rw [mul_assoc (2 * P.L) (d * (d * d)) _]
      _ = (2 * P.L) * (sq P.C * sq P.R * (P.alpha * sq P.alpha) * sq theta * (P.L * W)) := by
            rw [mul_div_cancel_left _ hd3Ne]
      _ = 2 * (((P.C * P.R * W * theta) * (P.C * P.R * P.alpha * theta)) * (sq P.L * sq P.alpha)) := by
            rw [mul_assoc 2 P.L _]
            apply congrArg (fun z => 2 * z)
            unfold sq
            rw [mul_mul_mul_comm (P.C * P.R * W) theta (P.C * P.R * P.alpha) theta]
            rw [mul_mul_mul_comm ((P.C * P.R * W) * (P.C * P.R * P.alpha)) (theta * theta) (P.L * P.L) (P.alpha * P.alpha)]
            rw [mul_comm (theta * theta) (P.alpha * P.alpha)]
            rw [← mul_assoc P.L _ (P.L * W), mul_comm P.L (_ * (theta * theta)), mul_assoc _ P.L (P.L * W)]
            rw [← mul_assoc P.L P.L W]
            have hMid : ((P.C * P.C) * (P.R * P.R) * (P.alpha * (P.alpha * P.alpha)) * (theta * theta)) * ((P.L * P.L) * W) =
                (((P.C * P.R * W) * (P.C * P.R * P.alpha)) * (P.L * P.L)) * ((P.alpha * P.alpha) * (theta * theta)) := by
              rw [mul_assoc ((P.C * P.C) * (P.R * P.R) * (P.alpha * (P.alpha * P.alpha))) (theta * theta) ((P.L * P.L) * W)]
              rw [mul_comm (theta * theta) ((P.L * P.L) * W)]
              rw [← mul_assoc ((P.C * P.C) * (P.R * P.R) * (P.alpha * (P.alpha * P.alpha))) ((P.L * P.L) * W) (theta * theta)]
              rw [← mul_assoc (((P.C * P.R * W) * (P.C * P.R * P.alpha)) * (P.L * P.L)) (P.alpha * P.alpha) (theta * theta)]
              apply congrArg (fun z => z * (theta * theta))
              rw [mul_assoc ((P.C * P.C) * (P.R * P.R)) (P.alpha * (P.alpha * P.alpha)) ((P.L * P.L) * W)]
              rw [mul_assoc P.alpha (P.alpha * P.alpha) ((P.L * P.L) * W)]
              rw [mul_comm (P.alpha * P.alpha) ((P.L * P.L) * W), ← mul_assoc P.alpha ((P.L * P.L) * W) (P.alpha * P.alpha)]
              rw [← mul_assoc ((P.C * P.C) * (P.R * P.R)) _ (P.alpha * P.alpha)]
              apply congrArg (fun z => z * (P.alpha * P.alpha))
              rw [mul_comm (P.L * P.L) W, ← mul_assoc P.alpha W (P.L * P.L), ← mul_assoc ((P.C * P.C) * (P.R * P.R)) (P.alpha * W) (P.L * P.L)]
              apply congrArg (fun z => z * (P.L * P.L))
              rw [mul_mul_mul_comm (P.C * P.R) W (P.C * P.R) P.alpha, mul_mul_mul_comm P.C P.R P.C P.R, mul_comm W P.alpha]
            exact hMid

  have hTwoDW : m166_twoWorkDiffusion P theta =
      (4 * P.C * sq P.R * sq P.alpha * sq theta * core) / (d * sq d) := by
    rw [hTrId, h2m0]
    have hRearr : (2 * ((sperp * sqq) * jqq) + (sqq * sii + sq sperp) * jperp) +
        ((sqq * sii + sq sperp) * jperp + 2 * ((sii * sperp) * jii)) =
        (2 * ((sperp * sqq) * jqq) + 2 * ((sqq * sii + sq sperp) * jperp)) + 2 * ((sii * sperp) * jii) := by
      rw [add_assoc (2 * ((sperp * sqq) * jqq)) _ _, ← add_assoc ((sqq * sii + sq sperp) * jperp) _ _]
      rw [← m166_two_mul ((sqq * sii + sq sperp) * jperp), ← add_assoc]
    rw [hRearr, hPiece1, hPiece2, hPiece3, m166_div_add_div_same, m166_div_add_div_same]
    have hSumNum : (sq P.C * (P.R * sq P.R) * sq P.alpha * sq theta *
          ((P.C * sq P.R * P.alpha - P.C * P.R * P.Rg) + P.L * P.alpha) +
        sq P.C * (P.R * sq P.R) * P.alpha * sq theta *
          ((P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) + P.L * sq P.alpha)) +
        sq P.C * sq P.R * (P.alpha * sq P.alpha) * sq theta * (P.L * (P.R + P.Rg * P.alpha)) =
        (sq P.C * sq P.R * P.alpha * sq theta) * core := by
      let K := sq P.C * sq P.R * P.alpha * sq theta
      have hK1 : sq P.C * (P.R * sq P.R) * sq P.alpha * sq theta *
          ((P.C * sq P.R * P.alpha - P.C * P.R * P.Rg) + P.L * P.alpha) =
          K * ((P.R * P.alpha) * ((P.C * sq P.R * P.alpha - P.C * P.R * P.Rg) + P.L * P.alpha)) := by
        show sq P.C * (P.R * sq P.R) * sq P.alpha * sq theta * _ =
             (sq P.C * sq P.R * P.alpha * sq theta) * _
        rw [← mul_assoc (sq P.C * sq P.R * P.alpha * sq theta) (P.R * P.alpha) _]
        apply congrArg (fun z => z * _)
        unfold sq
        rw [mul_assoc ((P.C * P.C) * (P.R * P.R) * P.alpha) (theta * theta) (P.R * P.alpha)]
        rw [mul_comm (theta * theta) (P.R * P.alpha), ← mul_assoc ((P.C * P.C) * (P.R * P.R) * P.alpha) (P.R * P.alpha) (theta * theta)]
        apply congrArg (fun z => z * (theta * theta))
        rw [mul_assoc ((P.C * P.C) * (P.R * P.R)) P.alpha (P.R * P.alpha)]
        rw [← mul_assoc P.alpha P.R P.alpha, mul_comm P.alpha P.R, mul_assoc P.R P.alpha P.alpha]
        rw [← mul_assoc ((P.C * P.C) * (P.R * P.R)) P.R (P.alpha * P.alpha)]
        rw [mul_assoc (P.C * P.C) (P.R * P.R) P.R, mul_comm (P.R * P.R) P.R]
      have hK2 : sq P.C * (P.R * sq P.R) * P.alpha * sq theta *
          ((P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) + P.L * sq P.alpha) =
          K * (P.R * ((P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) + P.L * sq P.alpha)) := by
        show sq P.C * (P.R * sq P.R) * P.alpha * sq theta * _ =
             (sq P.C * sq P.R * P.alpha * sq theta) * _
        rw [← mul_assoc (sq P.C * sq P.R * P.alpha * sq theta) P.R _]
        apply congrArg (fun z => z * _)
        unfold sq
        rw [mul_assoc ((P.C * P.C) * (P.R * P.R) * P.alpha) (theta * theta) P.R]
        rw [mul_comm (theta * theta) P.R, ← mul_assoc ((P.C * P.C) * (P.R * P.R) * P.alpha) P.R (theta * theta)]
        apply congrArg (fun z => z * (theta * theta))
        rw [mul_assoc ((P.C * P.C) * (P.R * P.R)) P.alpha P.R, mul_comm P.alpha P.R]
        rw [← mul_assoc ((P.C * P.C) * (P.R * P.R)) P.R P.alpha, mul_assoc (P.C * P.C) (P.R * P.R) P.R, mul_comm (P.R * P.R) P.R]
      have hK3 : sq P.C * sq P.R * (P.alpha * sq P.alpha) * sq theta * (P.L * (P.R + P.Rg * P.alpha)) =
          K * (sq P.alpha * (P.L * (P.R + P.Rg * P.alpha))) := by
        show sq P.C * sq P.R * (P.alpha * sq P.alpha) * sq theta * _ =
             (sq P.C * sq P.R * P.alpha * sq theta) * _
        rw [← mul_assoc (sq P.C * sq P.R * P.alpha * sq theta) (sq P.alpha) _]
        apply congrArg (fun z => z * _)
        rw [mul_assoc (sq P.C * sq P.R * P.alpha) (sq theta) (sq P.alpha)]
        rw [mul_comm (sq theta) (sq P.alpha), ← mul_assoc (sq P.C * sq P.R * P.alpha) (sq P.alpha) (sq theta)]
        rw [mul_assoc (sq P.C * sq P.R) P.alpha (sq P.alpha)]
      rw [hK1, hK2, hK3, ← mul_add K _ _, ← mul_add K _ _]
      apply congrArg (fun z => K * z)
      have hB1 : (P.R * P.alpha) * ((P.C * sq P.R * P.alpha - P.C * P.R * P.Rg) + P.L * P.alpha) =
          ((P.C * (P.R * sq P.R) * sq P.alpha) - (P.C * sq P.R * (P.Rg * P.alpha))) + (P.L * P.R * sq P.alpha) := by
        unfold sq
        rw [mul_add (P.R * P.alpha) _ (P.L * P.alpha), mul_sub (P.R * P.alpha) _ _]
        have h1a : (P.R * P.alpha) * (P.C * (P.R * P.R) * P.alpha) = P.C * (P.R * (P.R * P.R)) * (P.alpha * P.alpha) := by
          rw [mul_mul_mul_comm P.R P.alpha (P.C * (P.R * P.R)) P.alpha]
          rw [← mul_assoc P.R P.C (P.R * P.R), mul_comm P.R P.C, mul_assoc P.C P.R (P.R * P.R)]
        have h1b : (P.R * P.alpha) * (P.C * P.R * P.Rg) = P.C * (P.R * P.R) * (P.Rg * P.alpha) := by
          rw [← mul_assoc (P.R * P.alpha) (P.C * P.R) P.Rg, mul_comm (P.R * P.alpha) (P.C * P.R)]
          rw [← mul_assoc (P.C * P.R) P.R P.alpha, mul_assoc P.C P.R P.R, mul_assoc (P.C * (P.R * P.R)) P.alpha P.Rg]
          rw [mul_comm P.alpha P.Rg]
        have h1c : (P.R * P.alpha) * (P.L * P.alpha) = P.L * P.R * (P.alpha * P.alpha) := by
          rw [mul_mul_mul_comm P.R P.alpha P.L P.alpha, mul_comm P.R P.L]
        rw [h1a, h1b, h1c]
      have hB2 : P.R * ((P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) + P.L * sq P.alpha) =
          ((P.C * (P.R * sq P.R)) + (P.C * sq P.R * (P.Rg * P.alpha))) + (P.L * P.R * sq P.alpha) := by
        unfold sq
        rw [mul_add P.R _ (P.L * (P.alpha * P.alpha)), mul_add P.R (P.C * (P.R * P.R)) _]
        rw [← mul_assoc P.R P.C (P.R * P.R), mul_comm P.R P.C, mul_assoc P.C P.R (P.R * P.R)]
        rw [← mul_assoc P.R P.C (P.R * (P.Rg * P.alpha)), mul_comm P.R P.C, mul_assoc P.C P.R (P.R * (P.Rg * P.alpha))]
        rw [← mul_assoc P.R P.R (P.Rg * P.alpha), ← mul_assoc P.C (P.R * P.R) (P.Rg * P.alpha)]
        rw [← mul_assoc P.R P.L (P.alpha * P.alpha), mul_comm P.R P.L]
      have hB3 : sq P.alpha * (P.L * (P.R + P.Rg * P.alpha)) =
          (P.L * P.R * sq P.alpha) + P.L * P.Rg * (P.alpha * sq P.alpha) := by
        rw [mul_comm (sq P.alpha) _, mul_add P.L P.R (P.Rg * P.alpha), add_mul]
        rw [← mul_assoc P.L P.Rg P.alpha, mul_assoc (P.L * P.Rg) P.alpha (sq P.alpha)]
      rw [hB1, hB2, hB3]
      let A1 := P.C * (P.R * sq P.R) * sq P.alpha
      let A0 := P.C * (P.R * sq P.R)
      let X := P.C * sq P.R * (P.Rg * P.alpha)
      let Y := P.L * P.R * sq P.alpha
      let Z := P.L * P.Rg * (P.alpha * sq P.alpha)
      have hCancelX : ((A1 - X) + Y) + ((A0 + X) + Y) = (A0 + A1) + 2 * Y := by
        rw [add_add_add_comm (A1 - X) Y (A0 + X) Y, ← m166_two_mul Y]
        rw [sub_eq_add_neg A1 X, add_add_add_comm A1 (-X) A0 X, neg_add_cancel, add_zero, add_comm A1 A0]
      rw [hCancelX, ← add_assoc ((A0 + A1) + 2 * Y) Y Z, add_assoc (A0 + A1) (2 * Y) Y]
      have h3Y : 2 * Y + Y = 3 * Y := by
        have h3 : (3 : F) = 2 + 1 := rfl
        rw [h3, add_mul, one_mul]
      have hA01 : A0 + A1 = P.C * (P.R * sq P.R) * (1 + sq P.alpha) := by
        show A0 + A0 * sq P.alpha = A0 * (1 + sq P.alpha)
        rw [mul_add, mul_one]
      rw [h3Y, hA01]
    rw [hSumNum, mul_assoc 4 (P.alpha / P.C) _, m166_div_mul_div _ _ hCNe hd3Ne, m166_mul_div_assoc 4 _ _]
    apply m166_div_eq_of_mul_eq (mul_ne_zero hCNe hd3Ne)
    calc
      (P.C * (d * sq d)) * ((4 * P.C * sq P.R * sq P.alpha * sq theta * core) / (d * sq d))
        = P.C * ((d * sq d) * ((4 * P.C * sq P.R * sq P.alpha * sq theta * core) / (d * sq d))) :=
            mul_assoc P.C (d * sq d) _
      _ = P.C * (4 * P.C * sq P.R * sq P.alpha * sq theta * core) := by rw [mul_div_cancel_left _ hd3Ne]
      _ = 4 * (P.alpha * ((sq P.C * sq P.R * P.alpha * sq theta) * core)) := by
            unfold sq
            rw [← mul_assoc P.C _ core, ← mul_assoc P.alpha _ core, ← mul_assoc 4 _ core]
            apply congrArg (fun z => z * core)
            rw [← mul_assoc P.C (4 * P.C * (P.R * P.R) * (P.alpha * P.alpha)) (theta * theta)]
            rw [← mul_assoc P.alpha ((P.C * P.C) * (P.R * P.R) * P.alpha) (theta * theta)]
            rw [← mul_assoc 4 _ (theta * theta)]
            apply congrArg (fun z => z * (theta * theta))
            rw [← mul_assoc P.C (4 * P.C * (P.R * P.R)) (P.alpha * P.alpha)]
            rw [← mul_assoc P.C (4 * P.C) (P.R * P.R), ← mul_assoc P.C 4 P.C, mul_comm P.C 4, mul_assoc 4 P.C P.C]
            rw [mul_assoc 4 (P.C * P.C) (P.R * P.R), mul_assoc 4 ((P.C * P.C) * (P.R * P.R)) (P.alpha * P.alpha)]
            apply congrArg (fun z => 4 * z)
            rw [mul_comm P.alpha ((P.C * P.C) * (P.R * P.R) * P.alpha)]
            rw [mul_assoc ((P.C * P.C) * (P.R * P.R)) P.alpha P.alpha]

  have hCorePos : (0 : F) < core := by
    have h1a2Pos : (0 : F) < 1 + sq P.alpha :=
      add_pos OrderedField.zero_lt_one (sq_pos_of_ne_zero haNe)
    have hR3Pos : (0 : F) < P.R * sq P.R :=
      OrderedField.mul_pos hR (sq_pos_of_ne_zero hRNe)
    have hTerm1Pos : (0 : F) < P.C * (P.R * sq P.R) * (1 + sq P.alpha) :=
      OrderedField.mul_pos (OrderedField.mul_pos hC hR3Pos) h1a2Pos
    have hTerm2Pos : (0 : F) < 3 * (P.L * P.R * sq P.alpha) :=
      OrderedField.mul_pos three_pos
        (OrderedField.mul_pos (OrderedField.mul_pos hL hR) (sq_pos_of_ne_zero haNe))
    have hTerm3NN : (0 : F) ≤ P.L * P.Rg * (P.alpha * sq P.alpha) :=
      mul_nonneg (mul_nonneg (le_of_lt hL) hRg)
        (le_of_lt (OrderedField.mul_pos ha (sq_pos_of_ne_zero haNe)))
    exact add_pos_of_pos_of_nonneg (add_pos hTerm1Pos hTerm2Pos) hTerm3NN

  have hTwoDWPos : (0 : F) < m166_twoWorkDiffusion P theta := by
    rw [hTwoDW]
    have hPrePos : (0 : F) < 4 * P.C * sq P.R * sq P.alpha * sq theta :=
      OrderedField.mul_pos
        (OrderedField.mul_pos
          (OrderedField.mul_pos (OrderedField.mul_pos four_pos hC) (sq_pos_of_ne_zero hRNe))
          (sq_pos_of_ne_zero haNe))
        (sq_pos_of_ne_zero hthNe)
    exact div_pos (OrderedField.mul_pos hPrePos hCorePos)
      (OrderedField.mul_pos hDelta (sq_pos_of_ne_zero hdNe))

  have hFL := m166_emergent_first_law_work_heat_and_entropy_pos P theta hL hR hC hth hDelta haNe
  have hTurEq : m166_turOperational P theta = m166_turClosedForm P := by
    unfold m166_turOperational m166_turClosedForm
    rw [hTwoDW, hFL.1, hFL.2.2.2.1]
    rw [m166_div_mul_div _ _ hd3Ne hdNe, m166_sq_div _ hdNe]
    have hWNe : 2 * P.R * sq P.alpha * theta ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hRNe) (ne_of_gt (sq_pos_of_ne_zero haNe))) hthNe
    have hW2D2Ne : sq (2 * P.R * sq P.alpha * theta) / sq d ≠ 0 :=
      ne_of_gt (div_pos (sq_pos_of_ne_zero hWNe) (sq_pos_of_ne_zero hdNe))
    apply m166_div_eq_of_mul_eq hW2D2Ne
    rw [m166_div_mul_div _ _ hd2Ne hd2Ne]
    have hDenEq : (d * sq d) * d = sq d * sq d := by
      rw [mul_comm d (sq d), mul_assoc (sq d) d d]
      rfl
    rw [hDenEq]
    apply congrArg (fun z => z / (sq d * sq d))
    unfold sq
    let CR := P.C
    let RR := P.R
    let AA := P.alpha * P.alpha
    let TT := theta * theta
    show (((2 * RR * AA * theta) * (2 * RR * AA * theta)) * (2 * CR * RR * core)) =
         (4 * CR * (RR * RR) * AA * TT * core) * (2 * RR * AA)
    rw [mul_mul_mul_comm (2 * RR * AA) theta (2 * RR * AA) theta]
    rw [mul_assoc ((2 * RR * AA) * (2 * RR * AA)) TT (2 * CR * RR * core)]
    rw [mul_comm TT (2 * CR * RR * core), ← mul_assoc ((2 * RR * AA) * (2 * RR * AA)) (2 * CR * RR * core) TT]
    rw [mul_assoc (4 * CR * (RR * RR) * AA) TT core, mul_comm TT core]
    rw [← mul_assoc (4 * CR * (RR * RR) * AA) core TT, mul_assoc _ TT (2 * RR * AA)]
    rw [mul_comm TT (2 * RR * AA), ← mul_assoc _ (2 * RR * AA) TT]
    apply congrArg (fun z => z * TT)
    rw [← mul_assoc ((2 * RR * AA) * (2 * RR * AA)) (2 * CR * RR) core]
    rw [mul_assoc (4 * CR * (RR * RR) * AA) core (2 * RR * AA), mul_comm core (2 * RR * AA)]
    rw [← mul_assoc (4 * CR * (RR * RR) * AA) (2 * RR * AA) core]
    apply congrArg (fun z => z * core)
    rw [mul_mul_mul_comm (2 * RR) AA (2 * RR) AA, mul_mul_mul_comm 2 RR 2 RR, ← m166_four_eq_two_mul_two]
    rw [mul_comm ((4 * (RR * RR)) * (AA * AA)) (2 * CR * RR)]
    rw [← mul_assoc (2 * CR * RR) (4 * (RR * RR)) (AA * AA)]
    rw [mul_mul_mul_comm (4 * CR * (RR * RR)) AA (2 * RR) AA]
    apply congrArg (fun z => z * (AA * AA))
    rw [mul_mul_mul_comm (2 * CR) RR 4 (RR * RR)]
    rw [mul_mul_mul_comm (4 * CR) (RR * RR) 2 RR]
    rw [← mul_assoc RR RR RR]
    apply congrArg (fun z => z * ((RR * RR) * RR))
    rw [mul_assoc 2 CR 4, mul_comm CR 4, ← mul_assoc 2 4 CR, mul_comm 2 4, mul_assoc 4 2 CR, mul_comm 2 CR, ← mul_assoc 4 CR 2]

  exact ⟨hTwoDW, hTwoDWPos, hTurEq⟩

-- ============================================================================
-- THEOREM 9: UNIVERSAL LORENTZ-GYRATOR TUR LOWER ENVELOPE (Q > 2 R^2 / (R^2 + Rg^2))
-- ============================================================================
private theorem m166_brahmagupta_two_squares {F : Type u} [OrderedField F]
    (R Rg a : F) :
    (sq R + sq Rg) * (1 + sq a) - sq (R + Rg * a) = sq (R * a - Rg) := by
  unfold sq
  have h1 : (R * R + Rg * Rg) * (1 + a * a) =
      ((R * R + (Rg * Rg) * (a * a)) + ((R * R) * (a * a) + Rg * Rg)) := by
    rw [mul_add (R * R + Rg * Rg) 1 (a * a), mul_one, add_mul]
    rw [add_comm ((R * R) * (a * a)) ((Rg * Rg) * (a * a))]
    rw [add_add_add_comm (R * R) (Rg * Rg) ((Rg * Rg) * (a * a)) ((R * R) * (a * a))]
    rw [add_comm (Rg * Rg) ((R * R) * (a * a))]
  have h2 : (R + Rg * a) * (R + Rg * a) =
      (R * R + (Rg * Rg) * (a * a)) + (2 * (R * (Rg * a))) := by
    rw [add_mul, mul_add, mul_add, mul_mul_mul_comm Rg a Rg a, mul_comm (Rg * a) R]
    rw [add_comm (R * (Rg * a)) ((Rg * Rg) * (a * a))]
    rw [add_add_add_comm (R * R) (R * (Rg * a)) ((Rg * Rg) * (a * a)) (R * (Rg * a))]
    rw [← m166_two_mul (R * (Rg * a))]
  have h3 : (R * a - Rg) * (R * a - Rg) =
      ((R * R) * (a * a) + Rg * Rg) - (2 * (R * (Rg * a))) := by
    rw [sub_mul, mul_sub, mul_sub, mul_mul_mul_comm R a R a]
    have hCross1 : (R * a) * Rg = R * (Rg * a) := by rw [mul_assoc R a Rg, mul_comm a Rg]
    have hCross2 : Rg * (R * a) = R * (Rg * a) := by
      rw [← mul_assoc Rg R a, mul_comm Rg R, mul_assoc R Rg a]
    rw [hCross1, hCross2, sub_eq_add_neg (_ - _) _, sub_eq_add_neg ((R * R) * (a * a)) _]
    rw [sub_eq_add_neg (R * (Rg * a)) (Rg * Rg), neg_add, neg_neg]
    rw [add_comm (-(R * (Rg * a))) (Rg * Rg)]
    rw [add_add_add_comm ((R * R) * (a * a)) (-(R * (Rg * a))) (Rg * Rg) (-(R * (Rg * a)))]
    rw [← neg_add, ← m166_two_mul (R * (Rg * a)), ← sub_eq_add_neg]
  rw [h1, h2, h3, sub_eq_add_neg ((R * R + _) + _) _, neg_add]
  rw [add_add_add_comm (R * R + (Rg * Rg) * (a * a)) ((R * R) * (a * a) + Rg * Rg) (-(R * R + (Rg * Rg) * (a * a))) (-(2 * (R * (Rg * a))))]
  rw [add_neg_cancel, zero_add, ← sub_eq_add_neg]

/-- **Theorem 9 (`m166_universal_lorentz_gyrator_tur_lower_envelope`)**:
    For EVERY Hurwitz-stable RLC-gyrator clock (`L, R, C, alpha, Delta > 0` and `0 ≤ Rg`),
    the Thermodynamic Uncertainty Product satisfies the exact sum-of-positives polynomial
    certificate over `OrderedField F`:
    `Q_TUR - 2 * R^2 / (R^2 + Rg^2) =
      (2 * C^2 * R^4 * (R * alpha - Rg)^2 + 2 * L * R^2 * alpha^2 * Delta +
       2 * C * L * R * alpha^2 * ((R^2 + Rg^2) * (3 * R + Rg * alpha) + R^2 * (R + Rg * alpha))) /
      ((R^2 + Rg^2) * Delta^2)`
    and hence strictly obeys the universal Lorentz-gyrator lower envelope
    `2 * R^2 / (R^2 + Rg^2) < Q_TUR`! -/
theorem m166_universal_lorentz_gyrator_tur_lower_envelope
    {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F)
    (hL : (0 : F) < P.L)
    (hR : (0 : F) < P.R)
    (hC : (0 : F) < P.C)
    (hRg : (0 : F) ≤ P.Rg)
    (ha : (0 : F) < P.alpha)
    (hDelta : (0 : F) < m166_delta P) :
    let d := m166_delta P
    let certNum :=
      (2 * sq P.C * sq (sq P.R) * sq (P.R * P.alpha - P.Rg) +
       2 * P.L * sq P.R * sq P.alpha * d) +
      2 * P.C * P.L * P.R * sq P.alpha *
        ((sq P.R + sq P.Rg) * (3 * P.R + P.Rg * P.alpha) + sq P.R * (P.R + P.Rg * P.alpha))
    m166_turClosedForm P - m166_lorentzTurEnvelope P =
      certNum / ((sq P.R + sq P.Rg) * sq d) ∧
    m166_lorentzTurEnvelope P < m166_turClosedForm P := by
  intro d certNum
  have hRNe : P.R ≠ 0 := ne_of_gt hR
  have hCNe : P.C ≠ 0 := ne_of_gt hC
  have haNe : P.alpha ≠ 0 := ne_of_gt ha
  have hdNe : d ≠ 0 := ne_of_gt hDelta
  have hd2Pos : (0 : F) < sq d := sq_pos_of_ne_zero hdNe
  have hd2Ne : sq d ≠ 0 := ne_of_gt hd2Pos
  have hR2Pos : (0 : F) < sq P.R := sq_pos_of_ne_zero hRNe
  have hRRgPos : (0 : F) < sq P.R + sq P.Rg :=
    add_pos_of_pos_of_nonneg hR2Pos (sq_nonneg P.Rg)
  have hRRgNe : sq P.R + sq P.Rg ≠ 0 := ne_of_gt hRRgPos
  have hDenPos : (0 : F) < (sq P.R + sq P.Rg) * sq d := OrderedField.mul_pos hRRgPos hd2Pos

  have hCertId : m166_turClosedForm P - m166_lorentzTurEnvelope P =
      certNum / ((sq P.R + sq P.Rg) * sq d) := by
    unfold m166_turClosedForm m166_lorentzTurEnvelope
    let N := 2 * P.C * P.R *
      ((P.C * (P.R * sq P.R) * (1 + sq P.alpha) + 3 * (P.L * P.R * sq P.alpha)) +
       P.L * P.Rg * (P.alpha * sq P.alpha))
    show N / sq d - (2 * sq P.R) / (sq P.R + sq P.Rg) = certNum / ((sq P.R + sq P.Rg) * sq d)
    rw [m166_scale_div (k := sq P.R + sq P.Rg) N hRRgNe hd2Ne]
    rw [m166_scale_div (k := sq d) (2 * sq P.R) hd2Ne hRRgNe]
    rw [mul_comm (sq d) (sq P.R + sq P.Rg), m166_div_sub_div_same]
    apply congrArg (fun z => z / ((sq P.R + sq P.Rg) * sq d))
    have hNSplit : N =
        (2 * sq P.C * sq (sq P.R)) * (1 + sq P.alpha) +
        (2 * P.C * P.L * P.R * sq P.alpha) * (3 * P.R + P.Rg * P.alpha) := by
      show 2 * P.C * P.R *
        ((P.C * (P.R * sq P.R) * (1 + sq P.alpha) + 3 * (P.L * P.R * sq P.alpha)) +
         P.L * P.Rg * (P.alpha * sq P.alpha)) = _
      have hTail : 3 * (P.L * P.R * sq P.alpha) + P.L * P.Rg * (P.alpha * sq P.alpha) =
          (P.L * sq P.alpha) * (3 * P.R + P.Rg * P.alpha) := by
        rw [mul_add (P.L * sq P.alpha) (3 * P.R) (P.Rg * P.alpha)]
        have hT1 : (P.L * sq P.alpha) * (3 * P.R) = 3 * (P.L * P.R * sq P.alpha) := by
          rw [mul_comm (P.L * sq P.alpha) (3 * P.R), mul_assoc 3 P.R (P.L * sq P.alpha)]
          rw [← mul_assoc P.R P.L (sq P.alpha), mul_comm P.R P.L]
        have hT2 : (P.L * sq P.alpha) * (P.Rg * P.alpha) = P.L * P.Rg * (P.alpha * sq P.alpha) := by
          rw [mul_mul_mul_comm P.L (sq P.alpha) P.Rg P.alpha, mul_comm (sq P.alpha) P.alpha]
        rw [hT1, hT2]
      rw [add_assoc (P.C * (P.R * sq P.R) * (1 + sq P.alpha)) _ _, hTail, mul_add (2 * P.C * P.R) _ _]
      have hHead : (2 * P.C * P.R) * (P.C * (P.R * sq P.R) * (1 + sq P.alpha)) =
          (2 * sq P.C * sq (sq P.R)) * (1 + sq P.alpha) := by
        rw [← mul_assoc (2 * P.C * P.R) (P.C * (P.R * sq P.R)) _]
        apply congrArg (fun z => z * (1 + sq P.alpha))
        unfold sq
        rw [mul_assoc 2 P.C P.R, mul_assoc 2 (P.C * P.R) (P.C * (P.R * (P.R * P.R)))]
        rw [mul_assoc 2 (P.C * P.C) _, mul_mul_mul_comm P.C P.R P.C (P.R * (P.R * P.R))]
        rw [← mul_assoc P.R P.R (P.R * P.R)]
      have hRest : (2 * P.C * P.R) * ((P.L * sq P.alpha) * (3 * P.R + P.Rg * P.alpha)) =
          (2 * P.C * P.L * P.R * sq P.alpha) * (3 * P.R + P.Rg * P.alpha) := by
        rw [← mul_assoc (2 * P.C * P.R) (P.L * sq P.alpha) _]
        apply congrArg (fun z => z * (3 * P.R + P.Rg * P.alpha))
        rw [← mul_assoc (2 * P.C * P.R) P.L (sq P.alpha)]
        rw [mul_assoc (2 * P.C) P.R P.L, mul_comm P.R P.L, ← mul_assoc (2 * P.C) P.L P.R]
      rw [hHead, hRest]

    let W := P.R + P.Rg * P.alpha
    have hDEq : d = (P.C * P.R) * W - P.L * sq P.alpha := by
      show (P.C * sq P.R + P.C * (P.R * (P.Rg * P.alpha))) - P.L * sq P.alpha = _
      unfold sq
      rw [mul_add (P.C * P.R) P.R (P.Rg * P.alpha), mul_assoc P.C P.R P.R, mul_assoc P.C P.R _]
    have hD2Split : sq d =
        (sq P.C * sq P.R) * sq W -
        ((P.C * P.L * P.R * sq P.alpha) * W + (P.L * sq P.alpha) * d) := by
      calc
        sq d = d * ((P.C * P.R) * W - P.L * sq P.alpha) := by
            change d * d = d * ((P.C * P.R) * W - P.L * sq P.alpha)
            exact congrArg (fun z => d * z) hDEq
        _ = d * ((P.C * P.R) * W) - d * (P.L * sq P.alpha) := mul_sub d _ _
        _ = (((P.C * P.R) * W - P.L * sq P.alpha) * ((P.C * P.R) * W)) - (P.L * sq P.alpha) * d := by
            rw [mul_comm d (P.L * sq P.alpha)]
            exact congrArg (fun z => (z * ((P.C * P.R) * W)) - (P.L * sq P.alpha) * d) hDEq
        _ = (sq P.C * sq P.R) * sq W -
            ((P.C * P.L * P.R * sq P.alpha) * W + (P.L * sq P.alpha) * d) := by
            rw [sub_mul]
            have hA : ((P.C * P.R) * W) * ((P.C * P.R) * W) = (sq P.C * sq P.R) * sq W := by
              change sq ((P.C * P.R) * W) = (sq P.C * sq P.R) * sq W
              rw [m166_sq_mul (P.C * P.R) W, m166_sq_mul P.C P.R]
            have hB : (P.L * sq P.alpha) * ((P.C * P.R) * W) = (P.C * P.L * P.R * sq P.alpha) * W := by
              rw [← mul_assoc (P.L * sq P.alpha) (P.C * P.R) W]
              apply congrArg (fun z => z * W)
              rw [mul_comm (P.L * sq P.alpha) (P.C * P.R), ← mul_assoc (P.C * P.R) P.L (sq P.alpha)]
              rw [mul_assoc P.C P.R P.L, mul_comm P.R P.L, ← mul_assoc P.C P.L P.R]
            rw [hA, hB, sub_eq_add_neg (_ - _) _, sub_eq_add_neg ((sq P.C * sq P.R) * sq W) _]
            rw [add_assoc, ← neg_add, ← sub_eq_add_neg]

    have h2R2_D2 : sq d * (2 * sq P.R) =
        (2 * sq P.C * sq (sq P.R)) * sq W -
        ((2 * P.C * P.L * P.R * sq P.alpha) * (sq P.R * W) + (2 * P.L * sq P.R * sq P.alpha) * d) := by
      rw [hD2Split, sub_mul _ _ (2 * sq P.R), add_mul _ _ (2 * sq P.R)]
      have h1 : ((sq P.C * sq P.R) * sq W) * (2 * sq P.R) = (2 * sq P.C * sq (sq P.R)) * sq W := by
        rw [mul_comm _ (2 * sq P.R), ← mul_assoc (2 * sq P.R) (sq P.C * sq P.R) (sq W)]
        apply congrArg (fun z => z * sq W)
        unfold sq
        rw [mul_mul_mul_comm 2 (P.R * P.R) (P.C * P.C) (P.R * P.R)]
      have h2 : ((P.C * P.L * P.R * sq P.alpha) * W) * (2 * sq P.R) =
          (2 * P.C * P.L * P.R * sq P.alpha) * (sq P.R * W) := by
        rw [mul_assoc (P.C * P.L * P.R * sq P.alpha) W (2 * sq P.R), mul_comm W (2 * sq P.R)]
        rw [mul_assoc 2 (sq P.R) W, ← mul_assoc (P.C * P.L * P.R * sq P.alpha) 2 (sq P.R * W)]
        rw [mul_comm (P.C * P.L * P.R * sq P.alpha) 2]
        rw [← mul_assoc 2 (P.C * P.L * P.R) (sq P.alpha), ← mul_assoc 2 (P.C * P.L) P.R, ← mul_assoc 2 P.C P.L]
      have h3 : ((P.L * sq P.alpha) * d) * (2 * sq P.R) = (2 * P.L * sq P.R * sq P.alpha) * d := by
        rw [mul_comm ((P.L * sq P.alpha) * d) (2 * sq P.R), ← mul_assoc (2 * sq P.R) (P.L * sq P.alpha) d]
        apply congrArg (fun z => z * d)
        rw [mul_mul_mul_comm 2 (sq P.R) P.L (sq P.alpha), ← mul_assoc (2 * P.L) (sq P.R) (sq P.alpha)]
      rw [h1, h2, h3]

    rw [hNSplit, mul_add (sq P.R + sq P.Rg) _ _, h2R2_D2]
    have hHeadDiff : (sq P.R + sq P.Rg) * ((2 * sq P.C * sq (sq P.R)) * (1 + sq P.alpha)) -
        (2 * sq P.C * sq (sq P.R)) * sq W =
        2 * sq P.C * sq (sq P.R) * sq (P.R * P.alpha - P.Rg) := by
      rw [← mul_assoc (sq P.R + sq P.Rg) (2 * sq P.C * sq (sq P.R)) _, mul_comm (sq P.R + sq P.Rg) (2 * sq P.C * sq (sq P.R))]
      rw [mul_assoc (2 * sq P.C * sq (sq P.R)) (sq P.R + sq P.Rg) _, ← mul_sub (2 * sq P.C * sq (sq P.R)) _ _]
      rw [m166_brahmagupta_two_squares P.R P.Rg P.alpha]
    have hMidSum : (sq P.R + sq P.Rg) * ((2 * P.C * P.L * P.R * sq P.alpha) * (3 * P.R + P.Rg * P.alpha)) +
        (2 * P.C * P.L * P.R * sq P.alpha) * (sq P.R * W) =
        (2 * P.C * P.L * P.R * sq P.alpha) *
          ((sq P.R + sq P.Rg) * (3 * P.R + P.Rg * P.alpha) + sq P.R * W) := by
      rw [← mul_assoc (sq P.R + sq P.Rg) (2 * P.C * P.L * P.R * sq P.alpha) _]
      rw [mul_comm (sq P.R + sq P.Rg) (2 * P.C * P.L * P.R * sq P.alpha), mul_assoc]
      rw [← mul_add (2 * P.C * P.L * P.R * sq P.alpha) _ _]
    let U1 := (sq P.R + sq P.Rg) * ((2 * sq P.C * sq (sq P.R)) * (1 + sq P.alpha))
    let U2 := (sq P.R + sq P.Rg) * ((2 * P.C * P.L * P.R * sq P.alpha) * (3 * P.R + P.Rg * P.alpha))
    let V1 := (2 * sq P.C * sq (sq P.R)) * sq W
    let V2 := (2 * P.C * P.L * P.R * sq P.alpha) * (sq P.R * W)
    let V3 := (2 * P.L * sq P.R * sq P.alpha) * d
    calc
      (U1 + U2) - (V1 - (V2 + V3))
        = ((U1 - V1) + V3) + (U2 + V2) := by
            rw [sub_eq_add_neg (U1 + U2) _, sub_eq_add_neg V1 _, neg_add, neg_neg]
            rw [add_add_add_comm U1 U2 (-V1) (V2 + V3), ← sub_eq_add_neg U1 V1]
            rw [← add_assoc U2 V2 V3, add_comm (U2 + V2) V3, ← add_assoc (U1 - V1) V3 (U2 + V2)]
      _ = certNum := by
            rw [hHeadDiff, hMidSum]

  have hCertPos : (0 : F) < certNum := by
    have hT1NN : (0 : F) ≤ 2 * sq P.C * sq (sq P.R) * sq (P.R * P.alpha - P.Rg) :=
      mul_nonneg
        (le_of_lt (OrderedField.mul_pos (OrderedField.mul_pos two_pos (sq_pos_of_ne_zero hCNe))
          (sq_pos_of_ne_zero (ne_of_gt hR2Pos))))
        (sq_nonneg _)
    have hT2Pos : (0 : F) < 2 * P.L * sq P.R * sq P.alpha * d :=
      OrderedField.mul_pos
        (OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos two_pos hL) hR2Pos)
          (sq_pos_of_ne_zero haNe))
        hDelta
    have hRgAlphaNN : (0 : F) ≤ P.Rg * P.alpha := mul_nonneg hRg (le_of_lt ha)
    have h3RPos : (0 : F) < 3 * P.R + P.Rg * P.alpha :=
      add_pos_of_pos_of_nonneg (OrderedField.mul_pos three_pos hR) hRgAlphaNN
    have h1RPos : (0 : F) < P.R + P.Rg * P.alpha :=
      add_pos_of_pos_of_nonneg hR hRgAlphaNN
    have hBrPos : (0 : F) < (sq P.R + sq P.Rg) * (3 * P.R + P.Rg * P.alpha) + sq P.R * (P.R + P.Rg * P.alpha) :=
      add_pos (OrderedField.mul_pos hRRgPos h3RPos) (OrderedField.mul_pos hR2Pos h1RPos)
    have hT3Pos : (0 : F) < 2 * P.C * P.L * P.R * sq P.alpha *
        ((sq P.R + sq P.Rg) * (3 * P.R + P.Rg * P.alpha) + sq P.R * (P.R + P.Rg * P.alpha)) :=
      OrderedField.mul_pos
        (OrderedField.mul_pos
          (OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos two_pos hC) hL) hR)
          (sq_pos_of_ne_zero haNe))
        hBrPos
    exact add_pos (add_pos_of_nonneg_of_pos hT1NN hT2Pos) hT3Pos

  have hStrict : m166_lorentzTurEnvelope P < m166_turClosedForm P := by
    apply lt_of_sub_pos
    rw [hCertId]
    exact div_pos hCertPos hDenPos

  exact ⟨hCertId, hStrict⟩

-- ============================================================================
-- THEOREM 10: RECIPROCAL UNDERDAMPED LC INERTIA TUR NO-GO (Rg = 0 => Q > 2)
-- ============================================================================
/-- **Theorem 10 (`m166_reciprocal_underdamped_lc_inertia_tur_no_go`)**:
    When time-reversal-breaking gyration is absent (`Rg = 0`), EVERY Hurwitz-stable
    reciprocal underdamped RLC quadrature clock (`L, R, C, alpha > 0` with `Delta_0 = C * R^2 - L * alpha^2 > 0`)
    satisfies `m166_lorentzTurEnvelope P = 2` and strictly obeys the overdamped Barato-Seifert
    bound `2 < Q_TUR`! Linear LC magnetic inertia alone can NEVER breach `Q_TUR ≥ 2`. -/
theorem m166_reciprocal_underdamped_lc_inertia_tur_no_go
    {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F)
    (hL : (0 : F) < P.L)
    (hR : (0 : F) < P.R)
    (hC : (0 : F) < P.C)
    (ha : (0 : F) < P.alpha)
    (hRg0 : P.Rg = 0)
    (hDelta : (0 : F) < m166_delta P) :
    m166_lorentzTurEnvelope P = 2 ∧
    m166_turClosedForm P - 2 =
      (2 * sq P.alpha * ((sq P.C * sq (sq P.R) + 4 * P.C * P.L * sq P.R) + P.L * m166_delta P)) /
        sq (m166_delta P) ∧
    (2 : F) < m166_turClosedForm P := by
  have hRNe : P.R ≠ 0 := ne_of_gt hR
  have hR2Ne : sq P.R ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hRNe)
  have hRgNN : (0 : F) ≤ P.Rg := by
    rw [hRg0]
    exact le_refl 0

  have hEnv2 : m166_lorentzTurEnvelope P = 2 := by
    unfold m166_lorentzTurEnvelope sq
    rw [hRg0, mul_zero, add_zero]
    exact mul_div_cancel_right 2 hR2Ne

  have hEnvSuite := m166_universal_lorentz_gyrator_tur_lower_envelope P hL hR hC hRgNN ha hDelta
  have hStrict2 : (2 : F) < m166_turClosedForm P := by
    rw [← hEnv2]
    exact hEnvSuite.2

  have hExcess : m166_turClosedForm P - 2 =
      (2 * sq P.alpha * ((sq P.C * sq (sq P.R) + 4 * P.C * P.L * sq P.R) + P.L * m166_delta P)) /
        sq (m166_delta P) := by
    have hSubEq : m166_turClosedForm P - 2 = m166_turClosedForm P - m166_lorentzTurEnvelope P := by
      rw [hEnv2]
    rw [hSubEq, hEnvSuite.1]
    let d := m166_delta P
    have hd2Ne : sq d ≠ 0 := ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hDelta))
    have hSqRg0 : sq P.Rg = 0 := by
      unfold sq
      rw [hRg0, mul_zero]
    rw [hSqRg0, hRg0, add_zero, sub_zero, zero_mul, add_zero, add_zero]
    apply m166_div_eq_of_mul_eq (mul_ne_zero hR2Ne hd2Ne)
    calc
      (sq P.R * sq d) * ((2 * sq P.alpha * ((sq P.C * sq (sq P.R) + 4 * P.C * P.L * sq P.R) + P.L * d)) / sq d)
        = sq P.R * (sq d * ((2 * sq P.alpha * ((sq P.C * sq (sq P.R) + 4 * P.C * P.L * sq P.R) + P.L * d)) / sq d)) :=
            mul_assoc (sq P.R) (sq d) _
      _ = sq P.R * (2 * sq P.alpha * ((sq P.C * sq (sq P.R) + 4 * P.C * P.L * sq P.R) + P.L * d)) := by
            rw [mul_div_cancel_left _ hd2Ne]
      _ = (2 * sq P.C * sq (sq P.R) * sq (P.R * P.alpha) + 2 * P.L * sq P.R * sq P.alpha * d) +
          2 * P.C * P.L * P.R * sq P.alpha * (sq P.R * (3 * P.R) + sq P.R * P.R) := by
            rw [← mul_assoc (sq P.R) (2 * sq P.alpha) _, mul_add (sq P.R * (2 * sq P.alpha)) _ (P.L * d)]
            rw [mul_add (sq P.R * (2 * sq P.alpha)) (sq P.C * sq (sq P.R)) (4 * P.C * P.L * sq P.R)]
            have hP1 : (sq P.R * (2 * sq P.alpha)) * (sq P.C * sq (sq P.R)) =
                2 * sq P.C * sq (sq P.R) * sq (P.R * P.alpha) := by
              rw [m166_sq_mul P.R P.alpha]
              rw [mul_comm (sq P.R) (2 * sq P.alpha), mul_assoc 2 (sq P.alpha) (sq P.R), mul_comm (sq P.alpha) (sq P.R)]
              rw [mul_comm (2 * (sq P.R * sq P.alpha)) (sq P.C * sq (sq P.R))]
              rw [← mul_assoc (sq P.C * sq (sq P.R)) 2 _, mul_comm (sq P.C * sq (sq P.R)) 2, ← mul_assoc 2 (sq P.C) _]
            have hP2 : (sq P.R * (2 * sq P.alpha)) * (4 * P.C * P.L * sq P.R) =
                2 * P.C * P.L * P.R * sq P.alpha * (sq P.R * (3 * P.R) + sq P.R * P.R) := by
              have h31 : sq P.R * (3 * P.R) + sq P.R * P.R = 4 * (sq P.R * P.R) := by
                have h431 : (4 : F) = 3 + 1 := by
                  show ((1 : F) + 1) + (1 + 1) = ((1 + 1) + 1) + 1
                  exact (add_assoc (1 + 1) 1 1).symm
                rw [mul_comm (sq P.R) (3 * P.R), mul_assoc 3 P.R (sq P.R), mul_comm P.R (sq P.R)]
                rw [h431, add_mul, one_mul]
              rw [h31]
              rw [← mul_assoc (sq P.R) 2 (sq P.alpha)]
              rw [mul_assoc (sq P.R * 2) (sq P.alpha) (4 * P.C * P.L * sq P.R)]
              rw [mul_comm (sq P.alpha) (4 * P.C * P.L * sq P.R)]
              rw [← mul_assoc (sq P.R * 2) (4 * P.C * P.L * sq P.R) (sq P.alpha)]
              rw [mul_assoc (2 * P.C * P.L * P.R) (sq P.alpha) (4 * (sq P.R * P.R))]
              rw [mul_comm (sq P.alpha) (4 * (sq P.R * P.R))]
              rw [← mul_assoc (2 * P.C * P.L * P.R) (4 * (sq P.R * P.R)) (sq P.alpha)]
              apply congrArg (fun z => z * sq P.alpha)
              rw [mul_comm (sq P.R) 2, mul_assoc 4 P.C P.L, mul_assoc 4 (P.C * P.L) (sq P.R)]
              rw [mul_mul_mul_comm 2 (sq P.R) 4 ((P.C * P.L) * sq P.R)]
              rw [mul_assoc 2 P.C P.L, mul_assoc 2 (P.C * P.L) P.R]
              rw [mul_mul_mul_comm 2 ((P.C * P.L) * P.R) 4 (sq P.R * P.R)]
              apply congrArg (fun z => (2 * 4) * z)
              rw [← mul_assoc (sq P.R) (P.C * P.L) (sq P.R), mul_comm (sq P.R) (P.C * P.L)]
              rw [mul_assoc (P.C * P.L) (sq P.R) (sq P.R), mul_assoc (P.C * P.L) P.R (sq P.R * P.R)]
              apply congrArg (fun z => (P.C * P.L) * z)
              unfold sq
              rw [mul_assoc P.R P.R P.R, ← mul_assoc P.R P.R (P.R * P.R)]
            have hP3 : (sq P.R * (2 * sq P.alpha)) * (P.L * d) =
                2 * P.L * sq P.R * sq P.alpha * d := by
              rw [mul_comm (sq P.R) (2 * sq P.alpha), ← mul_assoc (2 * sq P.alpha * sq P.R) P.L d]
              apply congrArg (fun z => z * d)
              rw [mul_comm (2 * sq P.alpha * sq P.R) P.L, ← mul_assoc P.L (2 * sq P.alpha) (sq P.R)]
              rw [← mul_assoc P.L 2 (sq P.alpha), mul_comm P.L 2]
              rw [mul_assoc (2 * P.L) (sq P.alpha) (sq P.R), mul_comm (sq P.alpha) (sq P.R)]
              rw [← mul_assoc (2 * P.L) (sq P.R) (sq P.alpha)]
            rw [hP1, hP2, hP3]
            rw [add_assoc (2 * sq P.C * sq (sq P.R) * sq (P.R * P.alpha)) _ (2 * P.L * sq P.R * sq P.alpha * d)]
            rw [add_comm (2 * P.C * P.L * P.R * sq P.alpha * (sq P.R * (3 * P.R) + sq P.R * P.R)) (2 * P.L * sq P.R * sq P.alpha * d)]
            rw [← add_assoc]

  exact ⟨hEnv2, hExcess, hStrict2⟩

-- ============================================================================
-- THEOREM 11: TWO-BATH PRIMAL LYAPUNOV & CHIRAL VARIANCE PARTITION
-- ============================================================================
/-- **Theorem 11 (`m166_two_bath_primal_lyapunov_and_chiral_variance_partition`)**:
    For independent Loop-1 and Loop-2 resistor bath temperatures `(theta1, theta2)`
    whenever `L ≠ 0`, `C ≠ 0`, `Delta ≠ 0`, `R^2 + Rg^2 ≠ 0`, and `1 + alpha^2 ≠ 0`:
    1. `Sigma_12 = m166_primalSigmaTwoBath P theta1 theta2` is symmetric and solves the exact
       4x4 Two-Bath Primal Sylvester-Lyapunov equation
       `(A * Sigma_12 + Sigma_12 * A^\top + 2 * D(theta1, theta2))_{r,c} = 0` for all `r, c : Fin 4`.
    2. Isothermal recovery: `Sigma_12(theta, theta) = Sigma(theta)`.
    3. Exact causal bath superposition: `Sigma_12(theta1, theta2) = Sigma_12(theta1, 0) + Sigma_12(0, theta2)`. -/
theorem m166_two_bath_primal_lyapunov_and_chiral_variance_partition
    {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F)
    (theta1 theta2 : F)
    (hLNe : P.L ≠ 0)
    (hCNe : P.C ≠ 0)
    (hDNe : m166_delta P ≠ 0)
    (hRRgNe : sq P.R + sq P.Rg ≠ 0)
    (h1a2Ne : 1 + sq P.alpha ≠ 0) :
    (∀ r c : Fin 4,
      m166_primalSigmaTwoBath P theta1 theta2 r c = m166_primalSigmaTwoBath P theta1 theta2 c r) ∧
    (∀ r c : Fin 4,
      m166_primalLyapunovRes P (m166_primalSigmaTwoBath P theta1 theta2)
        (m166_diffusionDTwoBath P theta1 theta2) r c = 0) ∧
    (∀ theta : F, ∀ r c : Fin 4,
      m166_primalSigmaTwoBath P theta theta r c = m166_primalSigma P theta r c) ∧
    (∀ r c : Fin 4,
      m166_primalSigmaTwoBath P theta1 theta2 r c =
        m166_primalSigmaTwoBath P theta1 0 r c + m166_primalSigmaTwoBath P 0 theta2 r c) := by
  have hEqSym : ∀ th : F, ∀ r c : Fin 4, m166_primalSigma P th r c = m166_primalSigma P th c r :=
    fun th => (m166_primal_lyapunov_residual_zero_equal_bath P th hLNe hCNe hDNe).1
  have hDiffSym : ∀ dth : F, ∀ r c : Fin 4, m166_primalSigmaDiff P dth r c = m166_primalSigmaDiff P dth c r := by
    intro _
    apply m166_fin4_cases <;> (apply m166_fin4_cases <;> rfl)

  have hSym12 : ∀ r c : Fin 4,
      m166_primalSigmaTwoBath P theta1 theta2 r c = m166_primalSigmaTwoBath P theta1 theta2 c r := by
    intro r c
    unfold m166_primalSigmaTwoBath
    rw [hEqSym ((theta1 + theta2) / 2) r c, hDiffSym ((theta1 - theta2) / 2) r c]

  have hDiffResZero : ∀ dth : F, ∀ r c : Fin 4,
      m166_primalLyapunovRes P (m166_primalSigmaDiff P dth)
        (m166_diffusionDTwoBath P dth (-dth)) r c = 0 := by
    intro dth
    have hDdiffSym : ∀ r c : Fin 4,
        m166_diffusionDTwoBath P dth (-dth) r c = m166_diffusionDTwoBath P dth (-dth) c r := by
      apply m166_fin4_cases <;> (apply m166_fin4_cases <;> rfl)
    let denomQ := (sq P.R + sq P.Rg) * (1 + sq P.alpha)
    let denomI := P.L * (sq P.R + sq P.Rg)
    let dqq := (P.C * P.R * (P.R - P.Rg * P.alpha) * dth) / denomQ
    let dq12 := -((P.C * P.R * (P.R * P.alpha + P.Rg) * dth) / denomQ)
    let dii := (sq P.R * dth) / denomI
    let di23 := -((P.R * P.Rg * dth) / denomI)
    have hDenQNe : denomQ ≠ 0 := mul_ne_zero hRRgNe h1a2Ne
    have hDenINe : denomI ≠ 0 := mul_ne_zero hLNe hRRgNe
    have hLCNe : P.L * P.C ≠ 0 := mul_ne_zero hLNe hCNe
    have hL2Ne : sq P.L ≠ 0 := mul_ne_zero hLNe hLNe
    have hLCDenQNe : (P.L * P.C) * denomQ ≠ 0 := mul_ne_zero hLCNe hDenQNe
    have hL2RRgNe : sq P.L * (sq P.R + sq P.Rg) ≠ 0 := mul_ne_zero hL2Ne hRRgNe

    have hDiffA : dii + (dqq * (-(1 / (P.L * P.C))) + dq12 * (P.alpha / (P.L * P.C))) = 0 := by
      apply m166_eq_zero_of_mul_left hLCDenQNe
      rw [mul_add, mul_add]
      have h1 : ((P.L * P.C) * denomQ) * dii = (P.C * sq P.R * dth) * (1 + sq P.alpha) := by
        show ((P.L * P.C) * ((sq P.R + sq P.Rg) * (1 + sq P.alpha))) *
             ((sq P.R * dth) / (P.L * (sq P.R + sq P.Rg))) = _
        have hSwap : (P.L * P.C) * ((sq P.R + sq P.Rg) * (1 + sq P.alpha)) =
            (P.C * (1 + sq P.alpha)) * denomI := by
          show (P.L * P.C) * ((sq P.R + sq P.Rg) * (1 + sq P.alpha)) =
               (P.C * (1 + sq P.alpha)) * (P.L * (sq P.R + sq P.Rg))
          rw [mul_mul_mul_comm P.L P.C (sq P.R + sq P.Rg) (1 + sq P.alpha), mul_comm (P.L * _) (P.C * _)]
        rw [hSwap, mul_assoc (P.C * (1 + sq P.alpha)) denomI _, mul_div_cancel_left _ hDenINe]
        rw [mul_comm (P.C * (1 + sq P.alpha)) (sq P.R * dth), ← mul_assoc (sq P.R * dth) P.C _]
        rw [mul_comm (sq P.R * dth) P.C, mul_assoc P.C (sq P.R) dth]
      have h2 : ((P.L * P.C) * denomQ) * (dqq * (-(1 / (P.L * P.C)))) =
          -((P.C * P.R * dth) * (P.R - P.Rg * P.alpha)) := by
        show ((P.L * P.C) * denomQ) * (((P.C * P.R * (P.R - P.Rg * P.alpha) * dth) / denomQ) * (-(1 / (P.L * P.C)))) = _
        rw [mul_neg, mul_neg, m166_div_mul_div _ _ hDenQNe hLCNe, mul_comm denomQ (P.L * P.C)]
        rw [mul_div_cancel_left _ hLCDenQNe, mul_one]
        rw [mul_assoc (P.C * P.R) (P.R - P.Rg * P.alpha) dth, mul_comm (P.R - P.Rg * P.alpha) dth, ← mul_assoc]
      have h3 : ((P.L * P.C) * denomQ) * (dq12 * (P.alpha / (P.L * P.C))) =
          -((P.C * P.R * dth) * (P.alpha * (P.R * P.alpha + P.Rg))) := by
        show ((P.L * P.C) * denomQ) * ((-((P.C * P.R * (P.R * P.alpha + P.Rg) * dth) / denomQ)) * (P.alpha / (P.L * P.C))) = _
        rw [neg_mul, mul_neg, m166_div_mul_div _ _ hDenQNe hLCNe, mul_comm denomQ (P.L * P.C)]
        rw [mul_div_cancel_left _ hLCDenQNe]
        rw [mul_assoc (P.C * P.R) (P.R * P.alpha + P.Rg) dth, mul_comm (P.R * P.alpha + P.Rg) dth]
        rw [← mul_assoc (P.C * P.R) dth _, mul_assoc (P.C * P.R * dth) _ P.alpha, mul_comm _ P.alpha]
      rw [h1, h2, h3, ← neg_add, ← mul_add (P.C * P.R * dth) _ _]
      have hSum1 : (P.R - P.Rg * P.alpha) + P.alpha * (P.R * P.alpha + P.Rg) = P.R * (1 + sq P.alpha) := by
        unfold sq
        rw [mul_add P.alpha (P.R * P.alpha) P.Rg, mul_comm P.alpha (P.R * P.alpha), mul_assoc P.R P.alpha P.alpha]
        rw [mul_comm P.alpha P.Rg, sub_eq_add_neg P.R (P.Rg * P.alpha)]
        rw [add_add_add_comm P.R (-(P.Rg * P.alpha)) (P.R * (P.alpha * P.alpha)) (P.Rg * P.alpha)]
        rw [neg_add_cancel, add_zero, mul_add P.R 1 (P.alpha * P.alpha), mul_one]
      have hLeft1 : (P.C * sq P.R * dth) * (1 + sq P.alpha) =
          (P.C * P.R * dth) * (P.R * (1 + sq P.alpha)) := by
        unfold sq
        rw [← mul_assoc (P.C * P.R * dth) P.R _, mul_assoc (P.C * P.R) dth P.R, mul_comm dth P.R]
        rw [← mul_assoc (P.C * P.R) P.R dth, mul_assoc P.C P.R P.R]
      rw [hSum1, hLeft1, add_neg_cancel]

    have hDiffB : di23 + (dqq * (-(P.alpha / (P.L * P.C))) + dq12 * (-(1 / (P.L * P.C)))) = 0 := by
      apply m166_eq_zero_of_mul_left hLCDenQNe
      rw [mul_add, mul_add]
      have h1 : ((P.L * P.C) * denomQ) * di23 = -((P.C * P.R * dth) * (P.Rg * (1 + sq P.alpha))) := by
        show ((P.L * P.C) * ((sq P.R + sq P.Rg) * (1 + sq P.alpha))) *
             (-((P.R * P.Rg * dth) / (P.L * (sq P.R + sq P.Rg)))) = _
        rw [mul_neg]
        have hSwap : (P.L * P.C) * ((sq P.R + sq P.Rg) * (1 + sq P.alpha)) =
            (P.C * (1 + sq P.alpha)) * denomI := by
          show (P.L * P.C) * ((sq P.R + sq P.Rg) * (1 + sq P.alpha)) =
               (P.C * (1 + sq P.alpha)) * (P.L * (sq P.R + sq P.Rg))
          rw [mul_mul_mul_comm P.L P.C (sq P.R + sq P.Rg) (1 + sq P.alpha), mul_comm (P.L * _) (P.C * _)]
        rw [hSwap, mul_assoc (P.C * (1 + sq P.alpha)) denomI _, mul_div_cancel_left _ hDenINe]
        rw [mul_assoc P.R P.Rg dth, mul_comm P.Rg dth, ← mul_assoc P.R dth P.Rg]
        rw [mul_mul_mul_comm P.C (1 + sq P.alpha) (P.R * dth) P.Rg, mul_comm (1 + sq P.alpha) P.Rg, ← mul_assoc P.C P.R dth]
      have h2 : ((P.L * P.C) * denomQ) * (dqq * (-(P.alpha / (P.L * P.C)))) =
          -((P.C * P.R * dth) * (P.alpha * (P.R - P.Rg * P.alpha))) := by
        show ((P.L * P.C) * denomQ) * (((P.C * P.R * (P.R - P.Rg * P.alpha) * dth) / denomQ) * (-(P.alpha / (P.L * P.C)))) = _
        rw [mul_neg, mul_neg, m166_div_mul_div _ _ hDenQNe hLCNe, mul_comm denomQ (P.L * P.C)]
        rw [mul_div_cancel_left _ hLCDenQNe]
        rw [mul_assoc (P.C * P.R) (P.R - P.Rg * P.alpha) dth, mul_comm (P.R - P.Rg * P.alpha) dth]
        rw [← mul_assoc (P.C * P.R) dth _, mul_assoc (P.C * P.R * dth) _ P.alpha, mul_comm _ P.alpha]
      have h3 : ((P.L * P.C) * denomQ) * (dq12 * (-(1 / (P.L * P.C)))) =
          (P.C * P.R * dth) * (P.R * P.alpha + P.Rg) := by
        show ((P.L * P.C) * denomQ) * ((-((P.C * P.R * (P.R * P.alpha + P.Rg) * dth) / denomQ)) * (-(1 / (P.L * P.C)))) = _
        rw [neg_mul_neg, m166_div_mul_div _ _ hDenQNe hLCNe, mul_comm denomQ (P.L * P.C)]
        rw [mul_div_cancel_left _ hLCDenQNe, mul_one]
        rw [mul_assoc (P.C * P.R) (P.R * P.alpha + P.Rg) dth, mul_comm (P.R * P.alpha + P.Rg) dth, ← mul_assoc]
      rw [h1, h2, h3, ← mul_neg (P.C * P.R * dth) (P.Rg * (1 + sq P.alpha))]
      rw [← mul_neg (P.C * P.R * dth) (P.alpha * (P.R - P.Rg * P.alpha))]
      rw [← mul_add (P.C * P.R * dth) _ _, ← mul_add (P.C * P.R * dth) _ _]
      have hSum2 : -(P.Rg * (1 + sq P.alpha)) + (-(P.alpha * (P.R - P.Rg * P.alpha)) + (P.R * P.alpha + P.Rg)) = 0 := by
        unfold sq
        rw [mul_add P.Rg 1 (P.alpha * P.alpha), mul_one, mul_sub P.alpha P.R (P.Rg * P.alpha)]
        rw [mul_comm P.alpha (P.Rg * P.alpha), mul_assoc P.Rg P.alpha P.alpha, mul_comm P.alpha P.R]
        rw [sub_eq_add_neg (P.R * P.alpha) _, neg_add, neg_add, neg_neg]
        rw [add_comm (-(P.R * P.alpha)) (P.Rg * (P.alpha * P.alpha))]
        rw [add_assoc (P.Rg * (P.alpha * P.alpha)) (-(P.R * P.alpha)) (P.R * P.alpha + P.Rg)]
        rw [← add_assoc (-(P.R * P.alpha)) (P.R * P.alpha) P.Rg, neg_add_cancel, zero_add]
        rw [add_comm (-(P.Rg)) (-(P.Rg * (P.alpha * P.alpha))), add_add_add_comm]
        rw [neg_add_cancel, neg_add_cancel, add_zero]
      rw [hSum2, mul_zero]

    have hDiffC : ((-(P.R / P.L)) * dii + (P.Rg / P.L) * di23) + (P.R * dth) / sq P.L = 0 := by
      apply m166_eq_zero_of_mul_left hL2RRgNe
      rw [mul_add, mul_add]
      have hDenL : P.L * denomI = sq P.L * (sq P.R + sq P.Rg) := by
        show P.L * (P.L * (sq P.R + sq P.Rg)) = sq P.L * (sq P.R + sq P.Rg)
        unfold sq
        rw [← mul_assoc P.L P.L _]
      have h1 : (sq P.L * (sq P.R + sq P.Rg)) * ((-(P.R / P.L)) * dii) = -(P.R * (sq P.R * dth)) := by
        show (sq P.L * (sq P.R + sq P.Rg)) * ((-(P.R / P.L)) * ((sq P.R * dth) / denomI)) = _
        rw [neg_mul, mul_neg, m166_div_mul_div _ _ hLNe hDenINe, hDenL, mul_div_cancel_left _ hL2RRgNe]
      have h2 : (sq P.L * (sq P.R + sq P.Rg)) * ((P.Rg / P.L) * di23) = -(P.R * (sq P.Rg * dth)) := by
        show (sq P.L * (sq P.R + sq P.Rg)) * ((P.Rg / P.L) * (-((P.R * P.Rg * dth) / denomI))) = _
        rw [mul_neg, mul_neg, m166_div_mul_div _ _ hLNe hDenINe, hDenL, mul_div_cancel_left _ hL2RRgNe]
        unfold sq
        rw [← mul_assoc P.Rg (P.R * P.Rg) dth, ← mul_assoc P.Rg P.R P.Rg, mul_comm P.Rg P.R]
        rw [mul_assoc P.R P.Rg P.Rg, mul_assoc P.R (P.Rg * P.Rg) dth]
      have h3 : (sq P.L * (sq P.R + sq P.Rg)) * ((P.R * dth) / sq P.L) = (sq P.R + sq P.Rg) * (P.R * dth) := by
        rw [mul_comm (sq P.L) (sq P.R + sq P.Rg), mul_assoc (sq P.R + sq P.Rg) (sq P.L) _]
        rw [mul_div_cancel_left _ hL2Ne]
      rw [h1, h2, h3, ← neg_add, ← mul_add P.R _ _, ← add_mul (sq P.R) (sq P.Rg) dth]
      rw [← mul_assoc P.R (sq P.R + sq P.Rg) dth, mul_comm P.R (sq P.R + sq P.Rg), mul_assoc (sq P.R + sq P.Rg) P.R dth]
      exact neg_add_cancel _

    have hDF00 : m166_primalLyapunovRes P (m166_primalSigmaDiff P dth)
        (m166_diffusionDTwoBath P dth (-dth)) m166_idx0 m166_idx0 = 0 := by
      unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
      rw [m166_finSum4, m166_finSum4]
      show (((0 * dqq + 0 * dq12) + 1 * 0) + 0 * 0) +
           (((dqq * 0 + dq12 * 0) + 0 * 1) + 0 * 0) + 2 * 0 = 0
      repeat rw [zero_mul]
      repeat rw [mul_zero]
      repeat rw [add_zero]

    have hDF01 : m166_primalLyapunovRes P (m166_primalSigmaDiff P dth)
        (m166_diffusionDTwoBath P dth (-dth)) m166_idx0 m166_idx1 = 0 := by
      unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
      rw [m166_finSum4, m166_finSum4]
      show (((0 * dq12 + 0 * (-dqq)) + 1 * 0) + 0 * 0) +
           (((dqq * 0 + dq12 * 0) + 0 * 0) + 0 * 1) + 2 * 0 = 0
      repeat rw [zero_mul]
      repeat rw [mul_zero]
      repeat rw [add_zero]

    have hDF02 : m166_primalLyapunovRes P (m166_primalSigmaDiff P dth)
        (m166_diffusionDTwoBath P dth (-dth)) m166_idx0 m166_idx2 = 0 := by
      unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
      rw [m166_finSum4, m166_finSum4]
      show (((0 * 0 + 0 * 0) + 1 * dii) + 0 * di23) +
           (((dqq * (-(1 / (P.L * P.C))) + dq12 * (P.alpha / (P.L * P.C))) + 0 * (-(P.R / P.L))) +
            0 * (P.Rg / P.L)) + 2 * 0 = 0
      repeat rw [zero_mul]
      repeat rw [mul_zero]
      repeat rw [one_mul]
      repeat rw [add_zero]
      repeat rw [zero_add]
      exact hDiffA

    have hDF03 : m166_primalLyapunovRes P (m166_primalSigmaDiff P dth)
        (m166_diffusionDTwoBath P dth (-dth)) m166_idx0 m166_idx3 = 0 := by
      unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
      rw [m166_finSum4, m166_finSum4]
      show (((0 * 0 + 0 * 0) + 1 * di23) + 0 * (-dii)) +
           (((dqq * (-(P.alpha / (P.L * P.C))) + dq12 * (-(1 / (P.L * P.C)))) + 0 * (-(P.Rg / P.L))) +
            0 * (-(P.R / P.L))) + 2 * 0 = 0
      repeat rw [zero_mul]
      repeat rw [mul_zero]
      repeat rw [one_mul]
      repeat rw [add_zero]
      repeat rw [zero_add]
      exact hDiffB

    have hDF11 : m166_primalLyapunovRes P (m166_primalSigmaDiff P dth)
        (m166_diffusionDTwoBath P dth (-dth)) m166_idx1 m166_idx1 = 0 := by
      unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
      rw [m166_finSum4, m166_finSum4]
      show (((0 * dq12 + 0 * (-dqq)) + 0 * 0) + 1 * 0) +
           (((dq12 * 0 + (-dqq) * 0) + 0 * 0) + 0 * 1) + 2 * 0 = 0
      repeat rw [zero_mul]
      repeat rw [mul_zero]
      repeat rw [add_zero]

    have hDF12 : m166_primalLyapunovRes P (m166_primalSigmaDiff P dth)
        (m166_diffusionDTwoBath P dth (-dth)) m166_idx1 m166_idx2 = 0 := by
      unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
      rw [m166_finSum4, m166_finSum4]
      show (((0 * 0 + 0 * 0) + 0 * dii) + 1 * di23) +
           (((dq12 * (-(1 / (P.L * P.C))) + (-dqq) * (P.alpha / (P.L * P.C))) + 0 * (-(P.R / P.L))) +
            0 * (P.Rg / P.L)) + 2 * 0 = 0
      repeat rw [zero_mul]
      repeat rw [mul_zero]
      repeat rw [one_mul]
      repeat rw [add_zero]
      repeat rw [zero_add]
      have hSwapNeg : (-dqq) * (P.alpha / (P.L * P.C)) = dqq * (-(P.alpha / (P.L * P.C))) := by
        rw [neg_mul, mul_neg]
      rw [hSwapNeg, add_comm (dq12 * _) (dqq * _)]
      exact hDiffB

    have hDF13 : m166_primalLyapunovRes P (m166_primalSigmaDiff P dth)
        (m166_diffusionDTwoBath P dth (-dth)) m166_idx1 m166_idx3 = 0 := by
      unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
      rw [m166_finSum4, m166_finSum4]
      show (((0 * 0 + 0 * 0) + 0 * di23) + 1 * (-dii)) +
           (((dq12 * (-(P.alpha / (P.L * P.C))) + (-dqq) * (-(1 / (P.L * P.C)))) + 0 * (-(P.Rg / P.L))) +
            0 * (-(P.R / P.L))) + 2 * 0 = 0
      repeat rw [zero_mul]
      repeat rw [mul_zero]
      repeat rw [one_mul]
      repeat rw [add_zero]
      repeat rw [zero_add]
      have hNegA : (-dii) + (dq12 * (-(P.alpha / (P.L * P.C))) + (-dqq) * (-(1 / (P.L * P.C)))) =
          -(dii + (dqq * (-(1 / (P.L * P.C))) + dq12 * (P.alpha / (P.L * P.C)))) := by
        rw [neg_add dii _, neg_add (dqq * (-(1 / (P.L * P.C)))) (dq12 * (P.alpha / (P.L * P.C)))]
        rw [mul_neg dqq (1 / (P.L * P.C)), neg_neg (dqq * (1 / (P.L * P.C))), neg_mul_neg dqq (1 / (P.L * P.C))]
        rw [mul_neg dq12 (P.alpha / (P.L * P.C)), add_comm (dqq * (1 / (P.L * P.C))) (-(dq12 * (P.alpha / (P.L * P.C))))]
      rw [hNegA, hDiffA, neg_zero]

    have hDF22 : m166_primalLyapunovRes P (m166_primalSigmaDiff P dth)
        (m166_diffusionDTwoBath P dth (-dth)) m166_idx2 m166_idx2 = 0 := by
      unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
      rw [m166_finSum4, m166_finSum4]
      show ((((-(1 / (P.L * P.C))) * 0 + (P.alpha / (P.L * P.C)) * 0) + (-(P.R / P.L)) * dii) + (P.Rg / P.L) * di23) +
           (((0 * (-(1 / (P.L * P.C))) + 0 * (P.alpha / (P.L * P.C))) + dii * (-(P.R / P.L))) + di23 * (P.Rg / P.L)) +
           2 * ((P.R * dth) / sq P.L) = 0
      repeat rw [zero_mul]
      repeat rw [mul_zero]
      repeat rw [add_zero]
      repeat rw [zero_add]
      rw [mul_comm dii _, mul_comm di23 _, ← m166_two_mul (((-(P.R / P.L)) * dii + (P.Rg / P.L) * di23))]
      rw [← mul_add 2 _ _, hDiffC, mul_zero]

    have hDF23 : m166_primalLyapunovRes P (m166_primalSigmaDiff P dth)
        (m166_diffusionDTwoBath P dth (-dth)) m166_idx2 m166_idx3 = 0 := by
      unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
      rw [m166_finSum4, m166_finSum4]
      show ((((-(1 / (P.L * P.C))) * 0 + (P.alpha / (P.L * P.C)) * 0) + (-(P.R / P.L)) * di23) + (P.Rg / P.L) * (-dii)) +
           (((0 * (-(P.alpha / (P.L * P.C))) + 0 * (-(1 / (P.L * P.C)))) + dii * (-(P.Rg / P.L))) + di23 * (-(P.R / P.L))) +
           2 * 0 = 0
      repeat rw [zero_mul]
      repeat rw [mul_zero]
      repeat rw [add_zero]
      repeat rw [zero_add]
      have hHalf23 : (-(P.R / P.L)) * di23 + (P.Rg / P.L) * (-dii) = 0 := by
        show (-(P.R / P.L)) * (-((P.R * P.Rg * dth) / denomI)) + (P.Rg / P.L) * (-((sq P.R * dth) / denomI)) = 0
        rw [neg_mul_neg, mul_neg, m166_div_mul_div _ _ hLNe hDenINe, m166_div_mul_div _ _ hLNe hDenINe]
        have hNumEq : P.R * (P.R * P.Rg * dth) = P.Rg * (sq P.R * dth) := by
          unfold sq
          rw [← mul_assoc P.R (P.R * P.Rg) dth, ← mul_assoc P.R P.R P.Rg]
          rw [← mul_assoc P.Rg (P.R * P.R) dth, mul_comm P.Rg (P.R * P.R)]
        rw [hNumEq, add_neg_cancel]
      have hSecond23 : dii * (-(P.Rg / P.L)) + di23 * (-(P.R / P.L)) = 0 := by
        have hA : dii * (-(P.Rg / P.L)) = (P.Rg / P.L) * (-dii) := by
          rw [mul_neg, mul_neg, mul_comm]
        have hB : di23 * (-(P.R / P.L)) = (-(P.R / P.L)) * di23 := mul_comm _ _
        rw [hA, hB, add_comm]
        exact hHalf23
      rw [hHalf23, hSecond23, add_zero]

    have hDF33 : m166_primalLyapunovRes P (m166_primalSigmaDiff P dth)
        (m166_diffusionDTwoBath P dth (-dth)) m166_idx3 m166_idx3 = 0 := by
      unfold m166_primalLyapunovRes m166_matMul m166_matTranspose
      rw [m166_finSum4, m166_finSum4]
      show ((((-(P.alpha / (P.L * P.C))) * 0 + (-(1 / (P.L * P.C))) * 0) + (-(P.Rg / P.L)) * di23) +
             (-(P.R / P.L)) * (-dii)) +
           (((0 * (-(P.alpha / (P.L * P.C))) + 0 * (-(1 / (P.L * P.C)))) + di23 * (-(P.Rg / P.L))) +
            (-dii) * (-(P.R / P.L))) +
           2 * ((P.R * (-dth)) / sq P.L) = 0
      repeat rw [zero_mul]
      repeat rw [mul_zero]
      repeat rw [add_zero]
      repeat rw [zero_add]
      have hNegD : (P.R * (-dth)) / sq P.L = -((P.R * dth) / sq P.L) := by
        rw [mul_neg P.R dth, div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]
      have hTermEq : (-(P.Rg / P.L)) * di23 + (-(P.R / P.L)) * (-dii) =
          -((-(P.R / P.L)) * dii + (P.Rg / P.L) * di23) := by
        rw [neg_add, neg_mul_neg (P.R / P.L) dii, neg_mul (P.R / P.L) dii, neg_neg]
        rw [neg_mul (P.Rg / P.L) di23, add_comm]
      rw [mul_comm di23 _, mul_comm (-dii) _, hTermEq, hNegD]
      rw [← neg_add, ← m166_two_mul (((-(P.R / P.L)) * dii + (P.Rg / P.L) * di23)), mul_neg 2 _]
      rw [← neg_add, ← mul_add 2 _ _, hDiffC, mul_zero, neg_zero]

    apply m166_fin4_cases
    · apply m166_fin4_cases
      · exact hDF00
      · exact hDF01
      · exact hDF02
      · exact hDF03
    · apply m166_fin4_cases
      · rw [m166_primalRes_sym P _ _ (hDiffSym dth) hDdiffSym m166_idx0 m166_idx1]
        exact hDF01
      · exact hDF11
      · exact hDF12
      · exact hDF13
    · apply m166_fin4_cases
      · rw [m166_primalRes_sym P _ _ (hDiffSym dth) hDdiffSym m166_idx0 m166_idx2]
        exact hDF02
      · rw [m166_primalRes_sym P _ _ (hDiffSym dth) hDdiffSym m166_idx1 m166_idx2]
        exact hDF12
      · exact hDF22
      · exact hDF23
    · apply m166_fin4_cases
      · rw [m166_primalRes_sym P _ _ (hDiffSym dth) hDdiffSym m166_idx0 m166_idx3]
        exact hDF03
      · rw [m166_primalRes_sym P _ _ (hDiffSym dth) hDdiffSym m166_idx1 m166_idx3]
        exact hDF13
      · rw [m166_primalRes_sym P _ _ (hDiffSym dth) hDdiffSym m166_idx2 m166_idx3]
        exact hDF23
      · exact hDF33

  have hRes12 : ∀ r c : Fin 4,
      m166_primalLyapunovRes P (m166_primalSigmaTwoBath P theta1 theta2)
        (m166_diffusionDTwoBath P theta1 theta2) r c = 0 := by
    let thM := (theta1 + theta2) / 2
    let dth := (theta1 - theta2) / 2
    have hD12Sum : ∀ r c : Fin 4,
        m166_diffusionDTwoBath P theta1 theta2 r c =
          m166_diffusionD P thM r c + m166_diffusionDTwoBath P dth (-dth) r c := by
      have hPlus : thM + dth = theta1 := by
        show (theta1 + theta2) / 2 + (theta1 - theta2) / 2 = theta1
        rw [m166_div_add_div_same, sub_eq_add_neg theta1 theta2]
        rw [add_add_add_comm theta1 theta2 theta1 (-theta2), add_neg_cancel, add_zero, ← m166_two_mul theta1]
        rw [mul_comm 2 theta1, mul_div_cancel_right theta1 two_ne_zero]
      have hMinus : thM + (-dth) = theta2 := by
        show (theta1 + theta2) / 2 + (-((theta1 - theta2) / 2)) = theta2
        rw [← sub_eq_add_neg, m166_div_sub_div_same]
        have hSub2 : (theta1 + theta2) - (theta1 - theta2) = 2 * theta2 := by
          rw [sub_eq_add_neg (theta1 + theta2) _, sub_eq_add_neg theta1 theta2, neg_add, neg_neg]
          rw [add_add_add_comm theta1 theta2 (-theta1) theta2, add_neg_cancel, zero_add, m166_two_mul]
        rw [hSub2, mul_comm 2 theta2, mul_div_cancel_right theta2 two_ne_zero]
      apply m166_fin4_cases <;> apply m166_fin4_cases
      · exact (add_zero 0).symm
      · exact (add_zero 0).symm
      · exact (add_zero 0).symm
      · exact (add_zero 0).symm
      · exact (add_zero 0).symm
      · exact (add_zero 0).symm
      · exact (add_zero 0).symm
      · exact (add_zero 0).symm
      · exact (add_zero 0).symm
      · exact (add_zero 0).symm
      · show (P.R * theta1) / sq P.L = (P.R * thM) / sq P.L + (P.R * dth) / sq P.L
        rw [m166_div_add_div_same, ← mul_add P.R thM dth, hPlus]
      · exact (add_zero 0).symm
      · exact (add_zero 0).symm
      · exact (add_zero 0).symm
      · exact (add_zero 0).symm
      · show (P.R * theta2) / sq P.L = (P.R * thM) / sq P.L + (P.R * (-dth)) / sq P.L
        rw [m166_div_add_div_same, ← mul_add P.R thM (-dth), hMinus]
    intro r c
    unfold m166_primalLyapunovRes m166_primalSigmaTwoBath
    have hMatAddL : m166_matMul (m166_driftA P)
        (fun i j => m166_primalSigma P thM i j + m166_primalSigmaDiff P dth i j) r c =
        m166_matMul (m166_driftA P) (m166_primalSigma P thM) r c +
        m166_matMul (m166_driftA P) (m166_primalSigmaDiff P dth) r c := by
      unfold m166_matMul
      rw [← finSum_add]
      exact finSum_congr (fun k => mul_add _ _ _)
    have hMatAddR : m166_matMul
        (fun i j => m166_primalSigma P thM i j + m166_primalSigmaDiff P dth i j)
        (m166_matTranspose (m166_driftA P)) r c =
        m166_matMul (m166_primalSigma P thM) (m166_matTranspose (m166_driftA P)) r c +
        m166_matMul (m166_primalSigmaDiff P dth) (m166_matTranspose (m166_driftA P)) r c := by
      unfold m166_matMul
      rw [← finSum_add]
      exact finSum_congr (fun k => add_mul _ _ _)
    rw [hMatAddL, hMatAddR, hD12Sum r c, mul_add 2 _ _]
    rw [add_add_add_comm
          (m166_matMul (m166_driftA P) (m166_primalSigma P thM) r c)
          (m166_matMul (m166_driftA P) (m166_primalSigmaDiff P dth) r c)
          (m166_matMul (m166_primalSigma P thM) (m166_matTranspose (m166_driftA P)) r c)
          (m166_matMul (m166_primalSigmaDiff P dth) (m166_matTranspose (m166_driftA P)) r c)]
    rw [add_add_add_comm _ _ (2 * m166_diffusionD P thM r c) (2 * m166_diffusionDTwoBath P dth (-dth) r c)]
    have hEq0 := (m166_primal_lyapunov_residual_zero_equal_bath P thM hLNe hCNe hDNe).2 r c
    have hDf0 := hDiffResZero dth r c
    unfold m166_primalLyapunovRes at hEq0 hDf0
    rw [hEq0, hDf0, add_zero]

  have hIsoRec : ∀ theta : F, ∀ r c : Fin 4,
      m166_primalSigmaTwoBath P theta theta r c = m166_primalSigma P theta r c := by
    intro theta
    have hAvg : (theta + theta) / 2 = theta := by
      rw [← m166_two_mul theta, mul_comm 2 theta, mul_div_cancel_right theta two_ne_zero]
    have hZeroD : (theta - theta) / 2 = 0 := by
      rw [sub_self, div_eq_mul_inv, zero_mul]
    have hDiff0 : ∀ r c : Fin 4, m166_primalSigmaDiff P 0 r c = 0 := by
      have hZ1 : (P.C * P.R * (P.R - P.Rg * P.alpha) * 0) / ((sq P.R + sq P.Rg) * (1 + sq P.alpha)) = 0 := by
        rw [mul_zero, div_eq_mul_inv, zero_mul]
      have hZ2 : -((P.C * P.R * (P.R * P.alpha + P.Rg) * 0) / ((sq P.R + sq P.Rg) * (1 + sq P.alpha))) = 0 := by
        rw [mul_zero, div_eq_mul_inv, zero_mul, neg_zero]
      have hZ3 : (sq P.R * 0) / (P.L * (sq P.R + sq P.Rg)) = 0 := by
        rw [mul_zero, div_eq_mul_inv, zero_mul]
      have hZ4 : -((P.R * P.Rg * 0) / (P.L * (sq P.R + sq P.Rg))) = 0 := by
        rw [mul_zero, div_eq_mul_inv, zero_mul, neg_zero]
      apply m166_fin4_cases <;> apply m166_fin4_cases
      · exact hZ1
      · exact hZ2
      · rfl
      · rfl
      · exact hZ2
      · show -((P.C * P.R * (P.R - P.Rg * P.alpha) * 0) / ((sq P.R + sq P.Rg) * (1 + sq P.alpha))) = 0
        rw [hZ1, neg_zero]
      · rfl
      · rfl
      · rfl
      · rfl
      · exact hZ3
      · exact hZ4
      · rfl
      · rfl
      · exact hZ4
      · show -((sq P.R * 0) / (P.L * (sq P.R + sq P.Rg))) = 0
        rw [hZ3, neg_zero]
    intro r c
    unfold m166_primalSigmaTwoBath
    rw [hAvg, hZeroD, hDiff0 r c, add_zero]

  have hLinEq : ∀ a b : F, ∀ r c : Fin 4,
      m166_primalSigma P (a + b) r c = m166_primalSigma P a r c + m166_primalSigma P b r c := by
    intro a b
    have hL1 : ∀ K D : F, (K * (a + b)) / D = (K * a) / D + (K * b) / D := by
      intro K D
      rw [m166_div_add_div_same, ← mul_add]
    have hL1Neg : ∀ K D : F, -((K * (a + b)) / D) = -((K * a) / D) + (-((K * b) / D)) := by
      intro K D
      rw [hL1 K D, neg_add]
    apply m166_fin4_cases <;> apply m166_fin4_cases
    · exact hL1 _ _
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · exact hL1Neg _ _
    · exact (add_zero 0).symm
    · exact hL1 _ _
    · exact hL1 _ _
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · exact hL1 _ _
    · exact hL1 _ _
    · exact (add_zero 0).symm
    · exact hL1Neg _ _
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · exact hL1 _ _

  have hLinDiff : ∀ a b : F, ∀ r c : Fin 4,
      m166_primalSigmaDiff P (a + b) r c = m166_primalSigmaDiff P a r c + m166_primalSigmaDiff P b r c := by
    intro a b
    have hL1 : ∀ K D : F, (K * (a + b)) / D = (K * a) / D + (K * b) / D := by
      intro K D
      rw [m166_div_add_div_same, ← mul_add]
    have hL1Neg : ∀ K D : F, -((K * (a + b)) / D) = -((K * a) / D) + (-((K * b) / D)) := by
      intro K D
      rw [hL1 K D, neg_add]
    apply m166_fin4_cases <;> apply m166_fin4_cases
    · exact hL1 _ _
    · exact hL1Neg _ _
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · exact hL1Neg _ _
    · exact hL1Neg _ _
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · exact hL1 _ _
    · exact hL1Neg _ _
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · exact hL1Neg _ _
    · exact hL1Neg _ _

  have hSuper : ∀ r c : Fin 4,
      m166_primalSigmaTwoBath P theta1 theta2 r c =
        m166_primalSigmaTwoBath P theta1 0 r c + m166_primalSigmaTwoBath P 0 theta2 r c := by
    intro r c
    unfold m166_primalSigmaTwoBath
    have hS1 : (theta1 + theta2) / 2 = (theta1 + 0) / 2 + (0 + theta2) / 2 := by
      rw [add_zero, zero_add, m166_div_add_div_same]
    have hS2 : (theta1 - theta2) / 2 = (theta1 - 0) / 2 + (0 - theta2) / 2 := by
      rw [sub_zero, sub_eq_add_neg 0 theta2, zero_add, m166_div_add_div_same, ← sub_eq_add_neg]
    rw [hS1, hS2, hLinEq _ _ r c, hLinDiff _ _ r c, add_add_add_comm]

  exact ⟨hSym12, hRes12, hIsoRec, hSuper⟩

-- ============================================================================
-- THEOREM 12: COTS GYRATOR-RLC CLOCK RATIONAL MASTER WITNESS (Q = 7/9 < 1 < 2)
-- ============================================================================
/-- **Theorem 12 (`m166_cots_gyrator_rlc_clock_sub_unity_tur_master_witness`)**:
    Over ANY `OrderedField F` and any bath thermal energy `theta > 0`, the Tier-1 COTS
    hardware rational witness `(R, C, L, Rg, alpha) = (1, 1, 1/4, 3, 2)`:
    1. Fails reciprocal Hurwitz stability without gyration (`Delta|_{Rg=0} = 0`), whereas
       passive lossless gyration `Rg = 3` dynamically stabilizes `Delta = 6 > 0` with
       `H1, H2, H3, H4 > 0`.
    2. Magnetically localizes capacitor charge variance `6x` below equilibrium equipartition:
       `Sigma_{00} = theta / 6 < C * theta`.
    3. Exhibits exact `1 : 4` chiral cross-bath variance inversion under two-bath excitation:
       `Sigma_12(theta1, theta2)_{00} = (theta1 + 4 * theta2) / 30`, so
       `Sigma_12(0, theta)_{00} = 4 * Sigma_12(theta, 0)_{00}`.
    4. Satisfies Emergent First Law `<W_dot> = <Q_dot> = (4 * theta) / 3`, work diffusion
       `2 * D_W = (28 * theta^2) / 27`, and `sigma_dot = 4 / 3 > 0`.
    5. Breaches BOTH the classical Barato-Seifert overdamped TUR ceiling (`Q_TUR < 2`) AND
       the ballistic unit bound (`Q_TUR < 1`) with exact rational precision-dissipation product
       `1 / 5 < Q_TUR = 7 / 9 < 1 < 2`! -/
theorem m166_cots_gyrator_rlc_clock_sub_unity_tur_master_witness
    {F : Type u} [OrderedField F]
    (theta theta1 theta2 : F)
    (hth : (0 : F) < theta) :
    let P : m166_GyratorRLCClock F :=
      { L := 1 / 4
        R := 1
        C := 1
        Rg := 3
        alpha := 2 }
    let P0 : m166_GyratorRLCClock F := { P with Rg := 0 }
    m166_delta P0 = 0 ∧
    m166_delta P = m166_natF 6 ∧
    (0 : F) < m166_hurwitzH1 P ∧
    (0 : F) < m166_hurwitzH2 P ∧
    (0 : F) < m166_hurwitzH3 P ∧
    (0 : F) < m166_hurwitzH4 P ∧
    m166_primalSigma P theta m166_idx0 m166_idx0 = theta / m166_natF 6 ∧
    m166_primalSigma P theta m166_idx0 m166_idx0 < P.C * theta ∧
    m166_primalSigmaTwoBath P theta1 theta2 m166_idx0 m166_idx0 =
      (theta1 + 4 * theta2) / m166_natF 30 ∧
    m166_primalSigmaTwoBath P 0 theta m166_idx0 m166_idx0 =
      4 * m166_primalSigmaTwoBath P theta 0 m166_idx0 m166_idx0 ∧
    m166_meanWorkRate P theta = (4 * theta) / 3 ∧
    m166_meanHeatRate P theta = (4 * theta) / 3 ∧
    m166_twoWorkDiffusion P theta = (m166_natF 28 * sq theta) / m166_natF 27 ∧
    m166_lorentzTurEnvelope P = 1 / m166_natF 5 ∧
    m166_turOperational P theta = m166_natF 7 / m166_natF 9 ∧
    1 / m166_natF 5 < m166_turOperational P theta ∧
    m166_turOperational P theta < 1 ∧
    m166_turOperational P theta < 2 := by
  let P : m166_GyratorRLCClock F :=
    { L := 1 / 4, R := 1, C := 1, Rg := 3, alpha := 2 }
  let P0 : m166_GyratorRLCClock F := { P with Rg := 0 }

  have hN1 : (m166_natF 1 : F) = 1 := zero_add 1
  have hN2 : (m166_natF 2 : F) = 2 := by
    show (m166_natF 1 : F) + 1 = 1 + 1
    rw [hN1]
  have hN3 : (m166_natF 3 : F) = 3 := by
    show (m166_natF 2 : F) + 1 = (1 + 1) + 1
    rw [hN2]
    rfl
  have hN4 : (m166_natF 4 : F) = 4 := by
    show (m166_natF 3 : F) + 1 = (1 + 1) + (1 + 1)
    rw [hN3]
    exact add_assoc (1 + 1) 1 1

  have hLPos : (0 : F) < P.L := div_pos OrderedField.zero_lt_one four_pos
  have hRPos : (0 : F) < P.R := OrderedField.zero_lt_one
  have hCPos : (0 : F) < P.C := OrderedField.zero_lt_one
  have hRgNN : (0 : F) ≤ P.Rg := le_of_lt three_pos
  have haPos : (0 : F) < P.alpha := two_pos

  have hSq1 : sq (1 : F) = 1 := one_mul 1
  have hSq2 : sq (2 : F) = 4 := m166_four_eq_two_mul_two.symm
  have hQuarter4 : ((1 : F) / 4) * 4 = 1 := div_mul_cancel 1 four_ne_zero

  have hD0 : m166_delta P0 = 0 := by
    show ((1 : F) * sq 1 + 1 * (1 * (0 * 2))) - ((1 : F) / 4) * sq 2 = 0
    rw [hSq1, hSq2, zero_mul, mul_zero, mul_zero, add_zero, one_mul, hQuarter4, sub_self]

  have hD6 : m166_delta P = m166_natF 6 := by
    show ((1 : F) * sq 1 + 1 * (1 * (3 * 2))) - ((1 : F) / 4) * sq 2 = m166_natF 6
    rw [hSq1, hSq2, one_mul, one_mul, one_mul, hQuarter4]
    rw [← hN3, ← hN2, ← m166_natF_mul 3 2, add_comm 1 (m166_natF 6), add_sub_cancel]

  have hDeltaPos : (0 : F) < m166_delta P := by
    rw [hD6]
    exact m166_natF_succ_pos 5
  have h6Ne : m166_natF 6 ≠ (0 : F) := ne_of_gt (m166_natF_succ_pos 5)

  have hA1Pos : (0 : F) < P.R + P.Rg * P.alpha :=
    add_pos hRPos (OrderedField.mul_pos three_pos two_pos)
  have hRH := (m166_quartic_routh_hurwitz_stability_iff_delta_pos P hLPos hRPos hCPos hA1Pos).2.mpr hDeltaPos

  have hS00 : m166_primalSigma P theta m166_idx0 m166_idx0 = theta / m166_natF 6 := by
    show (sq (1 : F) * sq 1 * theta) / m166_delta P = theta / m166_natF 6
    rw [hSq1, one_mul, one_mul, hD6]

  have hLoc : m166_primalSigma P theta m166_idx0 m166_idx0 < P.C * theta := by
    have hSuite5 := m166_primal_covariance_sylvester_minors_strict_pos P theta hLPos hRPos hCPos hth hDeltaPos
    apply hSuite5.2.2.2.2.2.2.2.2 haPos
    show ((1 : F) / 4) * 2 < 1 * 1 * 3
    rw [one_mul, one_mul]
    apply lt_of_sub_pos
    have hDiff : (3 : F) - ((1 : F) / 4) * 2 = m166_natF 10 / 4 := by
      apply Eq.symm
      apply m166_div_eq_of_mul_eq four_ne_zero
      rw [mul_sub 4 3 _, mul_comm 4 (((1 : F) / 4) * 2), mul_assoc ((1 : F) / 4) 2 4]
      rw [mul_comm 2 4, ← mul_assoc ((1 : F) / 4) 4 2, hQuarter4, one_mul]
      rw [← hN4, ← hN3, ← hN2, ← m166_natF_mul 4 3]
      have h12 : (m166_natF 12 : F) = m166_natF 2 + m166_natF 10 := m166_natF_add 2 10
      rw [h12, add_comm (m166_natF 2) (m166_natF 10), add_sub_cancel]
    rw [hDiff]
    exact div_pos (m166_natF_succ_pos 9) four_pos

  have h30Pos : (0 : F) < m166_natF 30 := m166_natF_succ_pos 29
  have h30Ne : m166_natF 30 ≠ (0 : F) := ne_of_gt h30Pos
  have h50Ne : m166_natF 50 ≠ (0 : F) := ne_of_gt (m166_natF_succ_pos 49)

  have hChiralGen : ∀ u v : F,
      m166_primalSigmaTwoBath P u v m166_idx0 m166_idx0 = (u + 4 * v) / m166_natF 30 := by
    intro u v
    unfold m166_primalSigmaTwoBath
    show (sq (1 : F) * sq 1 * ((u + v) / 2)) / m166_delta P +
         ((1 : F) * 1 * (1 - 3 * 2) * ((u - v) / 2)) / ((sq 1 + sq 3) * (1 + sq 2)) =
         (u + 4 * v) / m166_natF 30
    rw [hSq1, one_mul, one_mul, hD6]
    have h60Ne : m166_natF 60 ≠ (0 : F) := ne_of_gt (m166_natF_succ_pos 59)
    have hTermEq1 : ((u + v) / 2) / m166_natF 6 = (m166_natF 5 * (u + v)) / m166_natF 60 := by
      apply m166_div_eq_of_mul_eq h6Ne
      apply Eq.symm
      apply m166_div_eq_of_mul_eq two_ne_zero
      rw [← mul_assoc 2 (m166_natF 6) _, ← hN2, ← m166_natF_mul 2 6]
      apply eq_of_mul_right_cancel (ne_of_gt (m166_natF_succ_pos 4))
      calc
        (m166_natF 12 * ((m166_natF 5 * (u + v)) / m166_natF 60)) * m166_natF 5
          = m166_natF 60 * ((m166_natF 5 * (u + v)) / m166_natF 60) := by
              rw [mul_comm _ (m166_natF 5), ← mul_assoc (m166_natF 5) (m166_natF 12) _]
              rw [← m166_natF_mul 5 12]
        _ = m166_natF 5 * (u + v) := mul_div_cancel_left _ h60Ne
        _ = (u + v) * m166_natF 5 := mul_comm _ _
    have hDen50 : (1 + sq (3 : F)) * (1 + sq 2) = m166_natF 50 := by
      unfold sq
      rw [← hN1, ← hN2, ← hN3, ← m166_natF_mul 3 3, ← m166_natF_mul 2 2]
      rw [← m166_natF_add 1 9, ← m166_natF_add 1 4, ← m166_natF_mul 10 5]
    have h1sub6 : (1 : F) - 3 * 2 = -(m166_natF 5) := by
      rw [← hN1, ← hN3, ← hN2, ← m166_natF_mul 3 2]
      have h6 : (m166_natF 6 : F) = m166_natF 1 + m166_natF 5 := m166_natF_add 1 5
      rw [h6, sub_eq_add_neg (m166_natF 1) _, neg_add, ← add_assoc, add_neg_cancel, zero_add]
    rw [hDen50, h1sub6]
    repeat rw [one_mul]
    have hTermEq2 : ((-(m166_natF 5)) * ((u - v) / 2)) / m166_natF 50 =
        (-(m166_natF 3 * (u - v))) / m166_natF 60 := by
      apply m166_div_eq_of_mul_eq h50Ne
      apply Eq.symm
      rw [neg_mul (m166_natF 5) ((u - v) / 2), m166_mul_div_assoc (m166_natF 5) (u - v) 2]
      apply eq_of_mul_right_cancel two_ne_zero
      have hR : (-((m166_natF 5 * (u - v)) / 2)) * 2 = -(m166_natF 5 * (u - v)) := by
        rw [neg_mul, div_mul_cancel _ two_ne_zero]
      rw [hR, mul_assoc (m166_natF 50) _ 2, mul_comm _ (2 : F), ← mul_assoc (m166_natF 50) 2 _]
      rw [← hN2, ← m166_natF_mul 50 2]
      apply eq_of_mul_right_cancel (ne_of_gt (m166_natF_succ_pos 2))
      apply Eq.symm
      calc
        ((m166_natF 100) * ((-(m166_natF 3 * (u - v))) / m166_natF 60)) * m166_natF 3
          = m166_natF 5 * (m166_natF 60 * ((-(m166_natF 3 * (u - v))) / m166_natF 60)) := by
              rw [mul_comm _ (m166_natF 3), ← mul_assoc (m166_natF 3) (m166_natF 100) _]
              rw [← m166_natF_mul 3 100]
              have h300 : (m166_natF 300 : F) = m166_natF 5 * m166_natF 60 := m166_natF_mul 5 60
              rw [h300, mul_assoc]
        _ = m166_natF 5 * (-(m166_natF 3 * (u - v))) := by rw [mul_div_cancel_left _ h60Ne]
        _ = (-(m166_natF 5 * (u - v))) * m166_natF 3 := by
              rw [mul_neg, neg_mul, mul_comm (m166_natF 3) (u - v)]
              rw [← mul_assoc (m166_natF 5) (u - v) (m166_natF 3)]
    rw [hTermEq1, hTermEq2, m166_div_add_div_same]
    apply m166_div_eq_of_mul_eq h60Ne
    calc
      m166_natF 60 * ((u + 4 * v) / m166_natF 30)
        = 2 * (m166_natF 30 * ((u + 4 * v) / m166_natF 30)) := by
            have h60 : (m166_natF 60 : F) = 2 * m166_natF 30 := by
              rw [← hN2, ← m166_natF_mul 2 30]
            rw [h60, mul_assoc]
      _ = 2 * (u + 4 * v) := by rw [mul_div_cancel_left _ h30Ne]
      _ = m166_natF 5 * (u + v) + (-(m166_natF 3 * (u - v))) := by
            have h532 : (m166_natF 5 : F) = m166_natF 3 + 2 := by
              rw [← hN2, ← m166_natF_add 3 2]
            have h853 : (2 : F) * 4 = m166_natF 5 + m166_natF 3 := by
              rw [← hN2, ← hN4, ← m166_natF_mul 2 4, ← m166_natF_add 5 3]
            rw [mul_add (m166_natF 5) u v, mul_sub (m166_natF 3) u v, sub_eq_add_neg, neg_add, neg_neg]
            rw [add_add_add_comm (m166_natF 5 * u) (m166_natF 5 * v) (-(m166_natF 3 * u)) (m166_natF 3 * v)]
            rw [← add_mul (m166_natF 5) (m166_natF 3) v, ← h853, mul_assoc 2 4 v]
            rw [h532, add_mul (m166_natF 3) 2 u, add_comm (m166_natF 3 * u) (2 * u)]
            rw [add_assoc (2 * u) (m166_natF 3 * u) (-(m166_natF 3 * u)), add_neg_cancel, add_zero]
            rw [← mul_add 2 u (4 * v)]

  have hChiral4 : m166_primalSigmaTwoBath P 0 theta m166_idx0 m166_idx0 =
      4 * m166_primalSigmaTwoBath P theta 0 m166_idx0 m166_idx0 := by
    rw [hChiralGen 0 theta, hChiralGen theta 0, zero_add, mul_zero, add_zero]
    rw [m166_mul_div_assoc 4 theta (m166_natF 30)]

  have hFL := m166_emergent_first_law_work_heat_and_entropy_pos P theta hLPos hRPos hCPos hth hDeltaPos two_ne_zero
  have hWorkVal : m166_meanWorkRate P theta = (4 * theta) / 3 := by
    rw [hFL.1, hD6]
    show (2 * 1 * sq 2 * theta) / m166_natF 6 = (4 * theta) / 3
    rw [mul_one, hSq2]
    apply m166_div_eq_of_mul_eq h6Ne
    calc
      m166_natF 6 * ((4 * theta) / 3)
        = 2 * (3 * ((4 * theta) / 3)) := by
            have h6 : (m166_natF 6 : F) = 2 * 3 := by rw [← hN2, ← hN3, ← m166_natF_mul 2 3]
            rw [h6, mul_assoc]
      _ = 2 * (4 * theta) := by rw [mul_div_cancel_left _ (ne_of_gt three_pos)]
      _ = 2 * 4 * theta := (mul_assoc 2 4 theta).symm

  have hHeatVal : m166_meanHeatRate P theta = (4 * theta) / 3 :=
    hFL.2.2.1.symm.trans hWorkVal

  have hSuite8 := m166_wick_isserlis_work_diffusion_and_tur_closed_form
    P theta hLPos hRPos hCPos hRgNN haPos hth hDeltaPos

  have hCore14 : (P.C * (P.R * sq P.R) * (1 + sq P.alpha) + 3 * (P.L * P.R * sq P.alpha)) +
      P.L * P.Rg * (P.alpha * sq P.alpha) = m166_natF 14 := by
    show ((1 : F) * (1 * sq 1) * (1 + sq 2) + 3 * (((1 : F) / 4) * 1 * sq 2)) +
         ((1 : F) / 4) * 3 * (2 * sq 2) = m166_natF 14
    rw [hSq1, hSq2, one_mul, one_mul, one_mul, mul_one, hQuarter4, mul_one]
    have hLast : ((1 : F) / 4) * 3 * (2 * 4) = m166_natF 6 := by
      rw [mul_comm 2 4, ← mul_assoc (((1 : F) / 4) * 3) 4 2]
      rw [mul_comm ((1 : F) / 4) 3, mul_assoc 3 ((1 : F) / 4) 4, hQuarter4, mul_one]
      rw [← hN3, ← hN2, ← m166_natF_mul 3 2]
    rw [hLast, ← hN1, ← hN4, ← hN3, ← m166_natF_add 1 4, ← m166_natF_add 5 3, ← m166_natF_add 8 6]

  have hDiffVal : m166_twoWorkDiffusion P theta = (m166_natF 28 * sq theta) / m166_natF 27 := by
    rw [hSuite8.1, hCore14, hD6]
    show (4 * 1 * sq 1 * sq 2 * sq theta * m166_natF 14) / (m166_natF 6 * sq (m166_natF 6)) =
         (m166_natF 28 * sq theta) / m166_natF 27
    rw [hSq1, hSq2, mul_one, mul_one]
    have h216Ne : m166_natF 6 * sq (m166_natF 6) ≠ (0 : F) :=
      mul_ne_zero h6Ne (mul_ne_zero h6Ne h6Ne)
    have h27Ne : m166_natF 27 ≠ (0 : F) := ne_of_gt (m166_natF_succ_pos 26)
    apply m166_div_eq_of_mul_eq h216Ne
    have h216 : (m166_natF 6 : F) * sq (m166_natF 6) = m166_natF 8 * m166_natF 27 := by
      unfold sq
      rw [← m166_natF_mul 6 6, ← m166_natF_mul 6 36, ← m166_natF_mul 8 27]
    calc
      ((m166_natF 6 : F) * sq (m166_natF 6)) * ((m166_natF 28 * sq theta) / m166_natF 27)
        = (m166_natF 8 : F) * (m166_natF 27 * ((m166_natF 28 * sq theta) / m166_natF 27)) := by
            rw [h216, mul_assoc]
      _ = (m166_natF 8 : F) * (m166_natF 28 * sq theta) := by rw [mul_div_cancel_left _ h27Ne]
      _ = 4 * 4 * sq theta * m166_natF 14 := by
            rw [← mul_assoc (m166_natF 8) (m166_natF 28) (sq theta), ← m166_natF_mul 8 28]
            rw [mul_comm (4 * 4 * sq theta) (m166_natF 14), ← mul_assoc (m166_natF 14) (4 * 4) (sq theta)]
            apply congrArg (fun z => z * sq theta)
            rw [← hN4, ← m166_natF_mul 4 4, ← m166_natF_mul 14 16]

  have hEnv15 : m166_lorentzTurEnvelope P = 1 / m166_natF 5 := by
    unfold m166_lorentzTurEnvelope
    show (2 * sq (1 : F)) / (sq 1 + sq 3) = 1 / m166_natF 5
    rw [hSq1, mul_one]
    have h10 : (1 : F) + sq 3 = 2 * m166_natF 5 := by
      unfold sq
      rw [← hN1, ← hN3, ← hN2, ← m166_natF_mul 3 3, ← m166_natF_add 1 9, ← m166_natF_mul 2 5]
    rw [h10]
    have h5Ne : m166_natF 5 ≠ (0 : F) := ne_of_gt (m166_natF_succ_pos 4)
    apply m166_div_eq_of_mul_eq (mul_ne_zero two_ne_zero h5Ne)
    rw [mul_assoc 2 (m166_natF 5) _, mul_div_cancel_left 1 h5Ne, mul_one]

  have hTur79 : m166_turOperational P theta = m166_natF 7 / m166_natF 9 := by
    rw [hSuite8.2.2]
    unfold m166_turClosedForm
    rw [hCore14, hD6]
    show (2 * 1 * 1 * m166_natF 14) / sq (m166_natF 6) = m166_natF 7 / m166_natF 9
    rw [mul_one, mul_one]
    have h9Ne : m166_natF 9 ≠ (0 : F) := ne_of_gt (m166_natF_succ_pos 8)
    have h36 : sq (m166_natF 6 : F) = m166_natF 4 * m166_natF 9 := by
      unfold sq
      rw [← m166_natF_mul 6 6, ← m166_natF_mul 4 9]
    apply m166_div_eq_of_mul_eq (mul_ne_zero h6Ne h6Ne)
    calc
      sq (m166_natF 6 : F) * ((m166_natF 7 : F) / m166_natF 9)
        = (m166_natF 4 : F) * (m166_natF 9 * (m166_natF 7 / m166_natF 9)) := by rw [h36, mul_assoc]
      _ = (m166_natF 4 : F) * m166_natF 7 := by rw [mul_div_cancel_left _ h9Ne]
      _ = 2 * m166_natF 14 := by
            rw [← hN2, ← m166_natF_mul 4 7, ← m166_natF_mul 2 14]

  have hEnvLt : 1 / m166_natF 5 < m166_turOperational P theta := by
    rw [← hEnv15, hSuite8.2.2]
    exact (m166_universal_lorentz_gyrator_tur_lower_envelope P hLPos hRPos hCPos hRgNN haPos hDeltaPos).2

  have h9Pos : (0 : F) < m166_natF 9 := m166_natF_succ_pos 8
  have h9Ne : m166_natF 9 ≠ (0 : F) := ne_of_gt h9Pos

  have hLt1 : m166_turOperational P theta < 1 := by
    rw [hTur79]
    apply lt_of_sub_pos
    have hSub : (1 : F) - m166_natF 7 / m166_natF 9 = m166_natF 2 / m166_natF 9 := by
      have h1Eq : (1 : F) = m166_natF 9 / m166_natF 9 :=
        (m166_div_eq_of_mul_eq h9Ne (mul_one _)).symm
      rw [h1Eq, m166_div_sub_div_same]
      have h97 : (m166_natF 9 : F) = m166_natF 7 + m166_natF 2 := m166_natF_add 7 2
      rw [h97, add_comm (m166_natF 7) (m166_natF 2), add_sub_cancel]
    rw [hSub]
    exact div_pos (m166_natF_succ_pos 1) h9Pos

  have h1Lt2 : (1 : F) < 2 := by
    have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
    have h := OrderedField.add_lt_add_left h01 (1 : F)
    rw [add_zero] at h
    exact h

  have hLt2 : m166_turOperational P theta < 2 :=
    OrderedField.lt_trans hLt1 h1Lt2

  exact ⟨hD0, hD6, hRH.1, hRH.2.1, hRH.2.2.1, hRH.2.2.2,
    hS00, hLoc, hChiralGen theta1 theta2, hChiral4,
    hWorkVal, hHeatVal, hDiffVal, hEnv15, hTur79, hEnvLt, hLt1, hLt2⟩


/-- **Wave-2 Bridge (`m166_gyrator_zero_power_tellegen_stock_bridge`)**:
    Simultaneously certifies `M166` lossless gyrator-RLC clock zero power,
    positive-semidefinite stored energy, and exact 5%-tolerance quadratic
    power-transfer shielding `1 - (4 * r) / (1 + r)^2 = 1 / 1681` at
    `r = 1 + 1/20`. Proved with zero axioms (`0 propext`). -/
theorem m166_gyrator_zero_power_tellegen_stock_bridge
    {F : Type u} [OrderedField F]
    (P : m166_GyratorRLCClock F) (hL : (0 : F) < P.L) (hC : (0 : F) < P.C)
    (q1 q2 i1 i2 : F) :
    (m166_gyratorV1 P i2 * i1 + m166_gyratorV2 P i1 * i2 = 0) ∧
    ((0 : F) ≤ m166_twoStoredEnergy P q1 q2 i1 i2) ∧
    (let x : F := m153_natF 20
     let r : F := 1 + (1 : F) / x
     1 - ((m153_natF 4 * r) / ((1 + r) * (1 + r))) = (1 : F) / sq ((x + x) + 1)) := by
  have h166 := m166_tellegen_gyrator_zero_power_and_quadrature_work_bilinear P hL hC
  refine ⟨h166.1 i1 i2, h166.2.2.2 q1 q2 i1 i2, ?_⟩
  intro x r
  have hx_pos : (0 : F) < x := by
    have hNatPos : ∀ n : Nat, (0 : F) < m153_natF (n + 1) := by
      intro n; induction n with
      | zero => show (0 : F) < 0 + 1; rw [zero_add]; exact OrderedField.zero_lt_one
      | succ k ih =>
        show (0 : F) < m153_natF (k + 1) + 1
        have h1 := OrderedField.add_lt_add_left ih (1 : F)
        rw [add_zero, add_comm] at h1
        exact OrderedField.lt_trans OrderedField.zero_lt_one h1
    exact hNatPos 19
  have hx_ne : x ≠ 0 := ne_of_gt hx_pos
  have h41_pos : (0 : F) < (x + x) + 1 := by
    have h1 := OrderedField.add_lt_add_left hx_pos x
    rw [add_zero] at h1
    have hxx := OrderedField.lt_trans hx_pos h1
    have h2 := OrderedField.add_lt_add_left (OrderedField.zero_lt_one (F := F)) (x + x)
    rw [OrderedField.add_zero] at h2
    exact OrderedField.lt_trans hxx h2
  have h41_ne : (x + x) + 1 ≠ 0 := ne_of_gt h41_pos
  have h1r : (1 : F) + r = ((x + x) + 1) / x := by
    show (1 : F) + (1 + 1 / x) = ((x + x) + 1) / x
    apply (eq_div_iff_mul_eq hx_ne).2
    rw [mul_add, mul_add, mul_one, mul_div_cancel_left _ hx_ne, add_assoc]
  have hr : r = (x + 1) / x := by
    show (1 : F) + 1 / x = (x + 1) / x
    apply (eq_div_iff_mul_eq hx_ne).2
    rw [mul_add, mul_one, mul_div_cancel_left _ hx_ne]
  have h1r_ne : (1 : F) + r ≠ 0 := by
    have hdiv_pos : (0 : F) < (1 : F) / x := div_pos OrderedField.zero_lt_one hx_pos
    have h2_pos : (0 : F) < (1 : F) + 1 / x := by
      have h1 := OrderedField.add_lt_add_left hdiv_pos (1 : F)
      rw [add_zero] at h1
      exact OrderedField.lt_trans (OrderedField.zero_lt_one (F := F)) h1
    have h3_pos : (0 : F) < (1 : F) + (1 + 1 / x) := by
      have h1 := OrderedField.add_lt_add_left h2_pos (1 : F)
      rw [add_zero] at h1
      exact OrderedField.lt_trans (OrderedField.zero_lt_one (F := F)) h1
    exact ne_of_gt h3_pos
  have hDenNe : ((1 : F) + r) * ((1 : F) + r) ≠ 0 := mul_ne_zero h1r_ne h1r_ne
  have h41sq_ne : sq ((x + x) + 1) ≠ 0 := mul_ne_zero h41_ne h41_ne
  have hSqx_ne : x * x ≠ 0 := mul_ne_zero hx_ne hx_ne
  apply eq_of_mul_right_cancel hDenNe
  rw [sub_mul, one_mul, div_mul_cancel _ hDenNe, h1r, hr]
  apply eq_of_mul_right_cancel hSqx_ne
  have hT1 : (((x + x) + 1) / x) * (((x + x) + 1) / x) * (x * x) =
      ((x + x) + 1) * ((x + x) + 1) := by
    rw [mul_mul_mul_comm, div_mul_cancel _ hx_ne]
  have hT2 : (m153_natF 4 * ((x + 1) / x)) * (x * x) =
      (m153_natF 4 * (x + 1)) * x := by
    rw [← mul_assoc, mul_assoc (m153_natF 4), div_mul_cancel _ hx_ne]
  have hT3 : ((1 : F) / sq ((x + x) + 1)) *
      ((((x + x) + 1) / x) * (((x + x) + 1) / x)) * (x * x) = (1 : F) := by
    rw [mul_assoc, hT1]; unfold sq; exact div_mul_cancel (1 : F) h41sq_ne
  rw [sub_mul, hT3]
  have hLHS_eq : ((((x + x) + 1) / x) * (((x + x) + 1) / x)) * (x * x) -
      (m153_natF 4 * ((x + 1) / x)) * (x * x) =
      ((x + x) + 1) * ((x + x) + 1) - (m153_natF 4 * (x + 1)) * x := by rw [hT1, hT2]
  rw [hLHS_eq]
  have h4_as : (m153_natF (F := F) 4) = (((1 : F) + 1) + 1) + 1 := by
    show ((((0 : F) + 1) + 1) + 1) + 1 = (((1 : F) + 1) + 1) + 1; rw [zero_add]
  rw [h4_as]
  have h4x : ((((1 : F) + 1) + 1) + 1) * (x + 1) * x = (((x + x) + x) + x) * x + (((x + x) + x) + x) := by
    have h4d : ∀ a : F, (((1 : F) + 1) + 1 + 1) * a = ((a + a) + a) + a := by
      intro a; rw [add_mul, add_mul, add_mul, one_mul]
    have hx1 : (x + 1) * x = x * x + x := by rw [add_mul, one_mul]
    rw [h4d (x + 1), add_mul, add_mul, add_mul, hx1, add_mul, add_mul, add_mul]
    rw [add_add_add_comm (x * x) x (x * x) x,
        add_add_add_comm (x * x + x * x) (x + x) (x * x) x,
        add_add_add_comm (x * x + x * x + x * x) (x + x + x) (x * x) x]
  have hsq : ((x + x) + 1) * ((x + x) + 1) = ((((x + x) + x) + x) * x + (((x + x) + x) + x)) + 1 := by
    have h4d : (((x + x) + x) + x) * x = ((x * x + x * x) + x * x) + x * x := by
      rw [add_mul, add_mul, add_mul]
    rw [h4d, add_mul, mul_add, mul_add, one_mul, mul_one]
    rw [add_mul x x x, ← add_assoc (x * x + x * x) (x * x) (x * x),
        add_assoc (x * x + x * x + x * x + x * x) (x + x) (x + x + 1),
        ← add_assoc (x + x) (x + x) 1,
        ← add_assoc (x + x) x x,
        ← add_assoc]
  rw [hsq, h4x, add_comm, add_sub_cancel]

#print axioms m166_gyrator_zero_power_tellegen_stock_bridge

end M166DualLyapunovGyratorRLCTURBreachModule
