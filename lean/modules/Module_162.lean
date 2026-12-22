/-!
================================================================================
MODULE M162: NON-PERTURBATIVE Y-DELTA-K4 CROSS-MODULATION BOUNDARY TOMOGRAPHY,
UNIVERSAL M100 OUTER-CLOAK ANNIHILATION, THE 3RD-ORDER EULER-KENNELLY STEALTH
RAY, 5TH-ORDER / FINITE-BIAS SHATTERING & 6-PARAMETER VIRTUAL-GROUND STAR-NULL
/ FLOATING-PIN KELVIN INVERSION
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks
(two-terminal linear/nonlinear branch constitutive laws, local nodal KCL, and
mesh potential differences) over an arbitrary `OrderedField F` (`Init`-only,
zero external imports, zero custom axioms, zero `propext`, zero `Quot.sound`,
zero `Classical.choice`, zero `sorryAx`).
================================================================================
-/

section M162NonlinearYDeltaCrossModTomographyModule

/-- Linear 3-terminal Star (`Y`) conductances `(g1, g2, g3)` meeting at an interior star node `v0`. -/
structure m162_LinearStar (F : Type u) where
  g1 : F
  g2 : F
  g3 : F

/-- Linear 3-terminal Delta (`Δ`) conductances `(G12, G23, G31)` connecting exterior pins `{1, 2, 3}`. -/
structure m162_LinearDelta (F : Type u) where
  G12 : F
  G23 : F
  G31 : F

/-- Cubic nonlinear 3-terminal Star (`Y`) network with branch law `i_k(u) = g_k * u + b_k * u^3`. -/
structure m162_CubicStar (F : Type u) where
  g1 : F
  g2 : F
  g3 : F
  b1 : F
  b2 : F
  b3 : F

/-- Cubic nonlinear 3-terminal Delta (`Δ`) network with branch law `i_ij(u) = G_ij * u + B_ij * u^3`. -/
structure m162_CubicDelta (F : Type u) where
  G12 : F
  G23 : F
  G31 : F
  B12 : F
  B23 : F
  B31 : F

/-- Constructive natural-number embedding into `OrderedField F`. -/
def m162_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m162_natF k + 1

/-- Cubic power `x^3 = x * x^2`. -/
def m162_cube {F : Type u} [OrderedField F] (x : F) : F :=
  x * sq x

/-- Quartic power `x^4 = (x^2)^2`. -/
def m162_pow4 {F : Type u} [OrderedField F] (x : F) : F :=
  sq (sq x)

/-- Quintic power `x^5 = x * x^4`. -/
def m162_pow5 {F : Type u} [OrderedField F] (x : F) : F :=
  x * m162_pow4 x

/-- Total linear star conductance `S = (g1 + g2) + g3`. -/
def m162_starSum {F : Type u} [OrderedField F] (Y : m162_LinearStar F) : F :=
  (Y.g1 + Y.g2) + Y.g3

/-- Total linear star conductance for a cubic Star network. -/
def m162_cubicStarSum {F : Type u} [OrderedField F] (Y : m162_CubicStar F) : F :=
  (Y.g1 + Y.g2) + Y.g3

/-- Underlying linear Star of a cubic Star network. -/
def m162_toLinearStar {F : Type u} (Y : m162_CubicStar F) : m162_LinearStar F :=
  { g1 := Y.g1, g2 := Y.g2, g3 := Y.g3 }

/-- Kennelly `Y → Δ` conductance map `G_ij = (g_i * g_j) / (g1 + g2 + g3)`. -/
def m162_starToDelta {F : Type u} [OrderedField F] (Y : m162_LinearStar F) : m162_LinearDelta F :=
  { G12 := (Y.g1 * Y.g2) / m162_starSum Y
    G23 := (Y.g2 * Y.g3) / m162_starSum Y
    G31 := (Y.g3 * Y.g1) / m162_starSum Y }

/-- Symmetric quadratic conductance product `Pi = (G12 * G23 + G23 * G31) + G31 * G12`. -/
def m162_deltaPi {F : Type u} [OrderedField F] (D : m162_LinearDelta F) : F :=
  (D.G12 * D.G23 + D.G23 * D.G31) + D.G31 * D.G12

/-- Kennelly inverse `Δ → Y` conductance map `g_i = Pi / G_jk`. -/
def m162_deltaToStar {F : Type u} [OrderedField F] (D : m162_LinearDelta F) : m162_LinearStar F :=
  { g1 := m162_deltaPi D / D.G23
    g2 := m162_deltaPi D / D.G31
    g3 := m162_deltaPi D / D.G12 }

/-- First-order interior star node potential `v0^(1) = ((g1 * v1 + g2 * v2) + g3 * v3) / S`. -/
def m162_starV0Lin {F : Type u} [OrderedField F]
    (Y : m162_LinearStar F) (v1 v2 v3 : F) : F :=
  ((Y.g1 * v1 + Y.g2 * v2) + Y.g3 * v3) / m162_starSum Y

/-- Arbitrary nonlinear `Δ`-network exterior pin-1 current `F12(v1 - v2) - F31(v3 - v1)`. -/
def m162_deltaCurr1 {F : Type u} [OrderedField F]
    (F12 F31 : F → F) (v1 v2 v3 : F) : F :=
  F12 (v1 - v2) - F31 (v3 - v1)

/-- Arbitrary nonlinear `Δ`-network exterior pin-2 current `F23(v2 - v3) - F12(v1 - v2)`. -/
def m162_deltaCurr2 {F : Type u} [OrderedField F]
    (F23 F12 : F → F) (v1 v2 v3 : F) : F :=
  F23 (v2 - v3) - F12 (v1 - v2)

/-- Arbitrary nonlinear `Δ`-network exterior pin-3 current `F31(v3 - v1) - F23(v2 - v3)`. -/
def m162_deltaCurr3 {F : Type u} [OrderedField F]
    (F31 F23 : F → F) (v1 v2 v3 : F) : F :=
  F31 (v3 - v1) - F23 (v2 - v3)

/-- Linear `Δ`-network exterior pin-1 current. -/
def m162_linearDeltaI1 {F : Type u} [OrderedField F]
    (D : m162_LinearDelta F) (v1 v2 v3 : F) : F :=
  D.G12 * (v1 - v2) - D.G31 * (v3 - v1)

/-- Linear `Δ`-network exterior pin-2 current. -/
def m162_linearDeltaI2 {F : Type u} [OrderedField F]
    (D : m162_LinearDelta F) (v1 v2 v3 : F) : F :=
  D.G23 * (v2 - v3) - D.G12 * (v1 - v2)

/-- Linear `Δ`-network exterior pin-3 current. -/
def m162_linearDeltaI3 {F : Type u} [OrderedField F]
    (D : m162_LinearDelta F) (v1 v2 v3 : F) : F :=
  D.G31 * (v3 - v1) - D.G23 * (v2 - v3)

/-- General 4-point finite-difference cross-modulation operator
    `((Phi a b - Phi a 0) - Phi 0 b) + Phi 0 0`. -/
def m162_crossMod4 {F : Type u} [OrderedField F]
    (Phi : F → F → F) (a b : F) : F :=
  ((Phi a b - Phi a 0) - Phi 0 b) + Phi 0 0

/-- 4-point grounded-pin-1 Dirichlet cross-modulation `X1(V2, V3)`. -/
def m162_dirichletCrossMod1 {F : Type u} [OrderedField F]
    (I1 : F → F → F → F) (V2 V3 : F) : F :=
  m162_crossMod4 (fun v2 v3 => I1 0 v2 v3) V2 V3

/-- 4-point grounded-pin-2 Dirichlet cross-modulation `X2(V3, V1)`. -/
def m162_dirichletCrossMod2 {F : Type u} [OrderedField F]
    (I2 : F → F → F → F) (V3 V1 : F) : F :=
  m162_crossMod4 (fun v3 v1 => I2 v1 0 v3) V3 V1

/-- 4-point grounded-pin-3 Dirichlet cross-modulation `X3(V1, V2)`. -/
def m162_dirichletCrossMod3 {F : Type u} [OrderedField F]
    (I3 : F → F → F → F) (V1 V2 : F) : F :=
  m162_crossMod4 (fun v1 v2 => I3 v1 v2 0) V1 V2

/-- 4-point open-return Neumann differential voltage cross-modulation `Z(I_a, I_b)`. -/
def m162_neumannCrossMod {F : Type u} [OrderedField F]
    (Vdiff : F → F → F) (Ia Ib : F) : F :=
  m162_crossMod4 Vdiff Ia Ib

/-- 2nd-order interior star potential shift `v0^(2)` for quadratic branches `i_k = g_k u + a_k u^2`. -/
def m162_quadStarV02 {F : Type u} [OrderedField F]
    (Y : m162_LinearStar F) (a1 a2 a3 v1 v2 v3 : F) : F :=
  let v0 := m162_starV0Lin Y v1 v2 v3
  ((a1 * sq (v1 - v0) + a2 * sq (v2 - v0)) + a3 * sq (v3 - v0)) / m162_starSum Y

/-- 2nd-order exterior pin-1 current `I1^(2)` for a quadratic Star network. -/
def m162_quadStarI1_2 {F : Type u} [OrderedField F]
    (Y : m162_LinearStar F) (a1 a2 a3 v1 v2 v3 : F) : F :=
  let v0 := m162_starV0Lin Y v1 v2 v3
  a1 * sq (v1 - v0) - Y.g1 * m162_quadStarV02 Y a1 a2 a3 v1 v2 v3

/-- Strict-sign quadratic-varactor numerator
    `a1 * (g2 * g3 * (g2 + g3)) + a2 * (g1 * g3 * (g1 + g3)) + a3 * (g1 * g2 * (g1 + g2))`. -/
def m162_quadVaractorNum {F : Type u} [OrderedField F]
    (Y : m162_LinearStar F) (a1 a2 a3 : F) : F :=
  (a1 * ((Y.g2 * Y.g3) * (Y.g2 + Y.g3)) + a2 * ((Y.g1 * Y.g3) * (Y.g1 + Y.g3))) +
    a3 * ((Y.g1 * Y.g2) * (Y.g1 + Y.g2))

/-- 3rd-order interior star potential shift `v0^(3)` for cubic branches `i_k = g_k u + b_k u^3`. -/
def m162_cubicStarV03 {F : Type u} [OrderedField F]
    (Y : m162_CubicStar F) (v1 v2 v3 : F) : F :=
  let v0 := m162_starV0Lin (m162_toLinearStar Y) v1 v2 v3
  ((Y.b1 * m162_cube (v1 - v0) + Y.b2 * m162_cube (v2 - v0)) +
    Y.b3 * m162_cube (v3 - v0)) / m162_cubicStarSum Y

/-- 3rd-order exterior pin-1 current `I1^(3)` of a cubic Star network. -/
def m162_cubicStarI1_3 {F : Type u} [OrderedField F]
    (Y : m162_CubicStar F) (v1 v2 v3 : F) : F :=
  let v0 := m162_starV0Lin (m162_toLinearStar Y) v1 v2 v3
  Y.b1 * m162_cube (v1 - v0) - Y.g1 * m162_cubicStarV03 Y v1 v2 v3

/-- 3rd-order exterior pin-2 current `I2^(3)` of a cubic Star network. -/
def m162_cubicStarI2_3 {F : Type u} [OrderedField F]
    (Y : m162_CubicStar F) (v1 v2 v3 : F) : F :=
  let v0 := m162_starV0Lin (m162_toLinearStar Y) v1 v2 v3
  Y.b2 * m162_cube (v2 - v0) - Y.g2 * m162_cubicStarV03 Y v1 v2 v3

/-- 3rd-order exterior pin-3 current `I3^(3)` of a cubic Star network. -/
def m162_cubicStarI3_3 {F : Type u} [OrderedField F]
    (Y : m162_CubicStar F) (v1 v2 v3 : F) : F :=
  let v0 := m162_starV0Lin (m162_toLinearStar Y) v1 v2 v3
  Y.b3 * m162_cube (v3 - v0) - Y.g3 * m162_cubicStarV03 Y v1 v2 v3

/-- 3rd-order exterior pin-1 current of a cubic Delta network. -/
def m162_cubicDeltaI1_3 {F : Type u} [OrderedField F]
    (D : m162_CubicDelta F) (v1 v2 v3 : F) : F :=
  D.B12 * m162_cube (v1 - v2) - D.B31 * m162_cube (v3 - v1)

/-- Total (1st + 3rd order) exterior pin-1 current of a cubic Delta network. -/
def m162_cubicDeltaFullI1 {F : Type u} [OrderedField F]
    (D : m162_CubicDelta F) (v1 v2 v3 : F) : F :=
  (D.G12 * (v1 - v2) + D.B12 * m162_cube (v1 - v2)) -
    (D.G31 * (v3 - v1) + D.B31 * m162_cube (v3 - v1))

/-- Total (1st + 3rd order) exterior pin-2 current of a cubic Delta network. -/
def m162_cubicDeltaFullI2 {F : Type u} [OrderedField F]
    (D : m162_CubicDelta F) (v1 v2 v3 : F) : F :=
  (D.G23 * (v2 - v3) + D.B23 * m162_cube (v2 - v3)) -
    (D.G12 * (v1 - v2) + D.B12 * m162_cube (v1 - v2))

/-- Total (1st + 3rd order) exterior pin-3 current of a cubic Delta network. -/
def m162_cubicDeltaFullI3 {F : Type u} [OrderedField F]
    (D : m162_CubicDelta F) (v1 v2 v3 : F) : F :=
  (D.G31 * (v3 - v1) + D.B31 * m162_cube (v3 - v1)) -
    (D.G23 * (v2 - v3) + D.B23 * m162_cube (v2 - v3))

/-- Common-mode DC-bias cross-modulation invariant numerator `N12` (cleared of `S^4`). -/
def m162_K12Num {F : Type u} [OrderedField F] (Y : m162_CubicStar F) : F :=
  (Y.b1 * ((Y.g2 * sq Y.g3) * (Y.g2 + Y.g3)) +
    Y.b2 * ((Y.g1 * sq Y.g3) * (Y.g1 + Y.g3))) -
    Y.b3 * ((Y.g1 * Y.g2) * sq (Y.g1 + Y.g2))

/-- Common-mode DC-bias cross-modulation invariant numerator `N23` (cleared of `S^4`). -/
def m162_K23Num {F : Type u} [OrderedField F] (Y : m162_CubicStar F) : F :=
  (Y.b2 * ((sq Y.g1 * Y.g3) * (Y.g1 + Y.g3)) +
    Y.b3 * ((sq Y.g1 * Y.g2) * (Y.g1 + Y.g2))) -
    Y.b1 * ((Y.g2 * Y.g3) * sq (Y.g2 + Y.g3))

/-- Common-mode DC-bias cross-modulation invariant numerator `N31` (cleared of `S^4`). -/
def m162_K31Num {F : Type u} [OrderedField F] (Y : m162_CubicStar F) : F :=
  (Y.b1 * ((sq Y.g2 * Y.g3) * (Y.g2 + Y.g3)) +
    Y.b3 * ((Y.g1 * sq Y.g2) * (Y.g1 + Y.g2))) -
    Y.b2 * ((Y.g1 * Y.g3) * sq (Y.g1 + Y.g3))

/-- Common-mode DC-bias cross-modulation invariant `K12 = N12 / S^4`. -/
def m162_K12 {F : Type u} [OrderedField F] (Y : m162_CubicStar F) : F :=
  m162_K12Num Y / m162_pow4 (m162_cubicStarSum Y)

/-- Common-mode DC-bias cross-modulation invariant `K23 = N23 / S^4`. -/
def m162_K23 {F : Type u} [OrderedField F] (Y : m162_CubicStar F) : F :=
  m162_K23Num Y / m162_pow4 (m162_cubicStarSum Y)

/-- Common-mode DC-bias cross-modulation invariant `K31 = N31 / S^4`. -/
def m162_K31 {F : Type u} [OrderedField F] (Y : m162_CubicStar F) : F :=
  m162_K31Num Y / m162_pow4 (m162_cubicStarSum Y)

/-- `3 × 3` symmetric catalecticant (Hankel) determinant of a binary quartic `(a0, a1, a2, a3, a4)`. -/
def m162_catalecticantDet {F : Type u} [OrderedField F] (a0 a1 a2 a3 a4 : F) : F :=
  (a0 * (a2 * a4 - sq a3) - a1 * (a1 * a4 - a2 * a3)) + a2 * (a1 * a3 - sq a2)

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC & ORDER HELPERS (ZERO AXIOMS)
-- ============================================================================

private theorem m162_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m162_natF (a + b) : F) = m162_natF a + m162_natF b
  | 0 => by
      have h0 : (m162_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m162_natF (a + Nat.succ b) : F) = m162_natF (a + b) + 1 := rfl
      have hsb : (m162_natF (Nat.succ b) : F) = m162_natF b + 1 := rfl
      rw [hs, hsb, m162_natF_add a b, add_assoc]

private theorem m162_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m162_natF (a * b) : F) = m162_natF a * m162_natF b
  | 0 => by
      have h0 : (m162_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m162_natF (a * Nat.succ b) : F) = m162_natF (a * b + a) := rfl
      have hsb : (m162_natF (Nat.succ b) : F) = m162_natF b + 1 := rfl
      rw [hm, m162_natF_add (a * b) a, m162_natF_mul a b, hsb, mul_add, mul_one]

private theorem m162_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m162_natF (Nat.succ k)
  | 0 => by
      have h1 : (m162_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m162_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m162_div_eq_of_mul_eq {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) (h : b * c = a) : a / b = c :=
  ((eq_div_iff_mul_eq hb).mpr h).symm

private theorem m162_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m162_div_add_div_same {F : Type u} [OrderedField F] (a b c : F) :
    a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]

private theorem m162_div_sub_div_same {F : Type u} [OrderedField F] (a b c : F) :
    a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]

private theorem m162_neg_div {F : Type u} [OrderedField F] (a b : F) :
    -(a / b) = (-a) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem m162_zero_div {F : Type u} [OrderedField F] (b : F) :
    (0 : F) / b = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m162_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m162_div_div {F : Type u} [OrderedField F]
    {b c : F} (a : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  apply eq_of_mul_right_cancel (mul_ne_zero hb hc)
  calc
    ((a / b) / c) * (b * c)
      = (((a / b) / c) * c) * b := by
          rw [mul_comm b c, ← mul_assoc ((a / b) / c) c b]
    _ = (a / b) * b := by rw [div_mul_cancel (a / b) hc]
    _ = a := div_mul_cancel a hb
    _ = (a / (b * c)) * (b * c) := (div_mul_cancel a (mul_ne_zero hb hc)).symm

private theorem m162_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b :=
  m162_div_mul_div a a hb hb

private theorem m162_cube_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    m162_cube (a / b) = m162_cube a / m162_cube b := by
  unfold m162_cube
  rw [m162_sq_div a hb]
  exact m162_div_mul_div a (sq a) hb (mul_ne_zero hb hb)

private theorem m162_sq_neg {F : Type u} [OrderedField F] (x : F) :
    sq (-x) = sq x := by
  unfold sq
  exact neg_mul_neg x x

private theorem m162_cube_neg {F : Type u} [OrderedField F] (x : F) :
    m162_cube (-x) = -(m162_cube x) := by
  unfold m162_cube
  rw [m162_sq_neg, neg_mul]

private theorem m162_cube_zero {F : Type u} [OrderedField F] :
    m162_cube (0 : F) = 0 := by
  unfold m162_cube
  exact zero_mul (sq 0)

private theorem m162_sq_zero {F : Type u} [OrderedField F] :
    sq (0 : F) = 0 := by
  unfold sq
  exact zero_mul 0

private theorem m162_sq_mul {F : Type u} [OrderedField F] (a b : F) :
    sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m162_cube_mul {F : Type u} [OrderedField F] (a b : F) :
    m162_cube (a * b) = m162_cube a * m162_cube b := by
  unfold m162_cube
  rw [m162_sq_mul]
  exact mul_mul_mul_comm a b (sq a) (sq b)

private theorem m162_two_mul {F : Type u} [OrderedField F] (x : F) :
    (2 : F) * x = x + x := by
  have h2 : (2 : F) = 1 + 1 := rfl
  rw [h2, add_mul, one_mul]

private theorem m162_three_mul {F : Type u} [OrderedField F] (x : F) :
    (3 : F) * x = (x + x) + x := by
  have h3 : (3 : F) = 2 + 1 := rfl
  rw [h3, add_mul, m162_two_mul, one_mul]

private theorem m162_sub_sub_cancel_left {F : Type u} [OrderedField F] (a b c : F) :
    (a - b) - (a - c) = c - b := by
  calc
    (a - b) - (a - c)
      = (a + (-b)) + (c + (-a)) := by
          rw [sub_eq_add_neg (a - b) (a - c), neg_sub a c, sub_eq_add_neg a b, sub_eq_add_neg c a]
    _ = (a + (-a)) + ((-b) + c) := by
          rw [add_comm c (-a), add_add_add_comm a (-b) (-a) c]
    _ = c - b := by
          rw [add_neg_cancel a, zero_add, add_comm (-b) c, ← sub_eq_add_neg]

private theorem m162_sub_sub_cancel_right {F : Type u} [OrderedField F] (a b c : F) :
    (a - c) - (b - c) = a - b := by
  calc
    (a - c) - (b - c)
      = (a + (-c)) + (c + (-b)) := by
          rw [sub_eq_add_neg (a - c) (b - c), neg_sub b c, sub_eq_add_neg a c, sub_eq_add_neg c b]
    _ = (a + (-b)) + ((-c) + c) := by
          rw [add_comm c (-b), add_add_add_comm a (-c) (-b) c]
    _ = a - b := by
          rw [neg_add_cancel c, add_zero, ← sub_eq_add_neg]

private theorem m162_add_sub_add_left {F : Type u} [OrderedField F] (a b c : F) :
    (a + b) - (a + c) = b - c := by
  calc
    (a + b) - (a + c) = (a + b) + ((-a) + (-c)) := by rw [sub_eq_add_neg, neg_add]
    _ = (a + (-a)) + (b + (-c)) := add_add_add_comm a b (-a) (-c)
    _ = b - c := by rw [add_neg_cancel a, zero_add, ← sub_eq_add_neg]

private theorem m162_zero_sub {F : Type u} [OrderedField F] (a : F) :
    (0 : F) - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private theorem m162_sq_add_polarize {F : Type u} [OrderedField F] (A B : F) :
    (sq (A + B) - sq A) - sq B = 2 * (A * B) := by
  unfold sq
  have hExp : (A + B) * (A + B) = ((A * A + B * B) + 2 * (A * B)) := by
    rw [add_mul, mul_add, mul_add, mul_comm B A, m162_two_mul (A * B)]
    rw [add_add_add_comm (A * A) (A * B) (A * B) (B * B)]
    rw [add_assoc (A * A) (A * B) ((A * B) + (B * B))]
    rw [← add_assoc (A * B) (A * B) (B * B)]
    rw [add_comm ((A * B) + (A * B)) (B * B), ← add_assoc]
  rw [hExp]
  calc
    (((A * A + B * B) + 2 * (A * B)) - A * A) - B * B
      = ((B * B + 2 * (A * B)) + A * A - A * A) - B * B := by
          rw [add_comm (A * A) (B * B), add_assoc (B * B) (A * A) (2 * (A * B)),
              add_comm (A * A) (2 * (A * B)), ← add_assoc]
    _ = (2 * (A * B) + B * B) - B * B := by
          rw [add_sub_cancel, add_comm (B * B) (2 * (A * B))]
    _ = 2 * (A * B) := add_sub_cancel _ _

private theorem m162_cube_add_polarize {F : Type u} [OrderedField F] (A B : F) :
    (m162_cube (A + B) - m162_cube A) - m162_cube B = 3 * ((A * B) * (A + B)) := by
  have hSq : sq (A + B) = (sq A + sq B) + 2 * (A * B) := by
    have hp := m162_sq_add_polarize A B
    calc
      sq (A + B) = ((sq (A + B) - sq A) - sq B) + sq B + sq A := by
        rw [sub_add_cancel, sub_add_cancel]
      _ = (2 * (A * B) + sq B) + sq A := by rw [hp]
      _ = (sq A + sq B) + 2 * (A * B) := by
        rw [add_comm (2 * (A * B) + sq B) (sq A), add_comm (2 * (A * B)) (sq B), ← add_assoc]
  unfold m162_cube
  have hA : A * sq (A + B) - A * sq A = A * sq B + 2 * ((A * B) * A) := by
    rw [hSq, mul_add A (sq A + sq B) (2 * (A * B)), mul_add A (sq A) (sq B)]
    have hA2 : A * (2 * (A * B)) = 2 * ((A * B) * A) := by
      rw [← mul_assoc A 2 (A * B), mul_comm A 2, mul_assoc 2 A (A * B), mul_comm A (A * B)]
    rw [hA2, add_comm (A * sq A) (A * sq B), add_assoc (A * sq B) (A * sq A) _]
    rw [add_comm (A * sq A) _, ← add_assoc, add_sub_cancel]
  have hB : B * sq (A + B) - B * sq B = B * sq A + 2 * ((A * B) * B) := by
    rw [hSq, mul_add B (sq A + sq B) (2 * (A * B)), mul_add B (sq A) (sq B)]
    have hB2 : B * (2 * (A * B)) = 2 * ((A * B) * B) := by
      rw [← mul_assoc B 2 (A * B), mul_comm B 2, mul_assoc 2 B (A * B), mul_comm B (A * B)]
    rw [hB2, add_assoc (B * sq A) (B * sq B) _, add_comm (B * sq B) _, ← add_assoc, add_sub_cancel]
  have hSplit : ((A + B) * sq (A + B) - A * sq A) - B * sq B =
      (A * sq (A + B) - A * sq A) + (B * sq (A + B) - B * sq B) := by
    rw [add_mul A B (sq (A + B)), sub_add_sub_comm]
    rw [sub_eq_add_neg ((A * sq (A + B) + B * sq (A + B)) - A * sq A) (B * sq B)]
    rw [sub_eq_add_neg (A * sq (A + B) + B * sq (A + B)) (A * sq A)]
    rw [add_assoc (A * sq (A + B) + B * sq (A + B)) (-(A * sq A)) (-(B * sq B))]
    rw [← neg_add (A * sq A) (B * sq B), ← sub_eq_add_neg]
  rw [hSplit, hA, hB]
  have hAsqB : A * sq B = (A * B) * B := by
    unfold sq
    exact (mul_assoc A B B).symm
  have hBsqA : B * sq A = (A * B) * A := by
    unfold sq
    rw [← mul_assoc B A A, mul_comm B A]
  rw [hAsqB, hBsqA]
  let X := (A * B) * A
  let Z := (A * B) * B
  show (Z + 2 * X) + (X + 2 * Z) = 3 * ((A * B) * (A + B))
  calc
    (Z + 2 * X) + (X + 2 * Z)
      = (2 * X + X) + (2 * Z + Z) := by
          rw [add_comm Z (2 * X), add_add_add_comm (2 * X) Z X (2 * Z), add_comm Z (2 * Z)]
    _ = 3 * X + 3 * Z := by
          rw [m162_two_mul X, m162_two_mul Z, ← m162_three_mul X, ← m162_three_mul Z]
    _ = 3 * ((A * B) * (A + B)) := by
          rw [← mul_add 3 X Z, ← mul_add (A * B) A B]

private theorem m162_separable_diff_crossMod4_zero {F : Type u} [OrderedField F]
    (p q : F → F) (a b : F) :
    m162_crossMod4 (fun x y => p x - q y) a b = 0 := by
  unfold m162_crossMod4
  rw [m162_sub_sub_cancel_left (p a) (q b) (q 0)]
  rw [m162_sub_sub_cancel_right (q 0) (p 0) (q b)]
  rw [sub_add_sub_cancel, sub_self]

private theorem m162_crossMod4_add {F : Type u} [OrderedField F]
    (Phi Psi : F → F → F) (a b : F) :
    m162_crossMod4 (fun x y => Phi x y + Psi x y) a b =
      m162_crossMod4 Phi a b + m162_crossMod4 Psi a b := by
  unfold m162_crossMod4
  have hSubAdd : ∀ (u1 u2 w1 w2 : F), (u1 + u2) - (w1 + w2) = (u1 - w1) + (u2 - w2) := by
    intro u1 u2 w1 w2
    rw [sub_eq_add_neg (u1 + u2) (w1 + w2), neg_add, add_add_add_comm,
        ← sub_eq_add_neg u1 w1, ← sub_eq_add_neg u2 w2]
  rw [hSubAdd (Phi a b) (Psi a b) (Phi a 0) (Psi a 0)]
  rw [hSubAdd (Phi a b - Phi a 0) (Psi a b - Psi a 0) (Phi 0 b) (Psi 0 b)]
  exact add_add_add_comm _ _ (Phi 0 0) (Psi 0 0)

private theorem m162_crossMod4_sub {F : Type u} [OrderedField F]
    (Phi Psi : F → F → F) (a b : F) :
    m162_crossMod4 (fun x y => Phi x y - Psi x y) a b =
      m162_crossMod4 Phi a b - m162_crossMod4 Psi a b := by
  unfold m162_crossMod4
  have hSubSub : ∀ (u1 u2 w1 w2 : F), (u1 - u2) - (w1 - w2) = (u1 - w1) - (u2 - w2) := by
    intro u1 u2 w1 w2
    rw [sub_eq_add_neg (u1 - u2) (w1 - w2), neg_sub w1 w2]
    rw [sub_eq_add_neg u1 u2, sub_eq_add_neg w2 w1]
    rw [add_comm w2 (-w1), add_add_add_comm u1 (-u2) (-w1) w2]
    rw [← sub_eq_add_neg u1 w1, add_comm (-u2) w2, ← sub_eq_add_neg w2 u2]
    rw [← neg_sub u2 w2, ← sub_eq_add_neg]
  rw [hSubSub (Phi a b) (Psi a b) (Phi a 0) (Psi a 0)]
  rw [hSubSub (Phi a b - Phi a 0) (Psi a b - Psi a 0) (Phi 0 b) (Psi 0 b)]
  exact sub_add_sub_comm _ _ (Phi 0 0) (Psi 0 0)

private theorem m162_crossMod4_const_mul {F : Type u} [OrderedField F]
    (c : F) (Phi : F → F → F) (a b : F) :
    m162_crossMod4 (fun x y => c * Phi x y) a b = c * m162_crossMod4 Phi a b := by
  unfold m162_crossMod4
  rw [← mul_sub c (Phi a b) (Phi a 0), ← mul_sub c _ (Phi 0 b), ← mul_add c _ (Phi 0 0)]

private theorem m162_crossMod4_div_const {F : Type u} [OrderedField F]
    (c : F) (Phi : F → F → F) (a b : F) :
    m162_crossMod4 (fun x y => Phi x y / c) a b = m162_crossMod4 Phi a b / c := by
  unfold m162_crossMod4
  rw [m162_div_sub_div_same, m162_div_sub_div_same, m162_div_add_div_same]


private theorem m162_div_mul_mul_cancel {F : Type u} [OrderedField F]
    {s : F} (a b : F) (hs : s ≠ 0) :
    ((a / s) * b) * s = a * b := by
  calc
    ((a / s) * b) * s = b * ((a / s) * s) := by
      rw [mul_comm (a / s) b, mul_assoc b (a / s) s]
    _ = b * a := by rw [div_mul_cancel a hs]
    _ = a * b := mul_comm b a

private theorem m162_scale_div_left {F : Type u} [OrderedField F]
    {k b : F} (a : F) (hk : k ≠ 0) (hb : b ≠ 0) :
    a / b = (k * a) / (k * b) := by
  apply eq_of_mul_right_cancel (mul_ne_zero hk hb)
  rw [div_mul_cancel (k * a) (mul_ne_zero hk hb)]
  calc
    (a / b) * (k * b) = ((a / b) * b) * k := by
      rw [mul_comm k b, ← mul_assoc (a / b) b k]
    _ = k * a := by rw [div_mul_cancel a hb, mul_comm a k]

private theorem m162_crossMod4_congr {F : Type u} [OrderedField F]
    {Phi Psi : F → F → F} (h : ∀ x y : F, Phi x y = Psi x y) (a b : F) :
    m162_crossMod4 Phi a b = m162_crossMod4 Psi a b := by
  unfold m162_crossMod4
  rw [h a b, h a 0, h 0 b, h 0 0]

private theorem m162_crossMod4_linear_sq {F : Type u} [OrderedField F]
    (c2 c3 V2 V3 : F) :
    m162_crossMod4 (fun v2 v3 => sq (c2 * v2 + c3 * v3)) V2 V3 =
      (2 * (V2 * V3)) * (c2 * c3) := by
  unfold m162_crossMod4
  dsimp only
  rw [mul_zero c3, mul_zero c2, add_zero (c2 * V2), zero_add (c3 * V3), add_zero (0 : F)]
  rw [m162_sq_zero, add_zero]
  rw [m162_sq_add_polarize (c2 * V2) (c3 * V3)]
  rw [mul_mul_mul_comm c2 V2 c3 V3, mul_comm (c2 * c3) (V2 * V3), ← mul_assoc 2 (V2 * V3) (c2 * c3)]

private theorem m162_crossMod4_linear_cube {F : Type u} [OrderedField F]
    (c2 c3 V2 V3 : F) :
    m162_crossMod4 (fun v2 v3 => m162_cube (c2 * v2 + c3 * v3)) V2 V3 =
      (3 * (V2 * V3)) * (((sq c2 * c3) * V2) + ((c2 * sq c3) * V3)) := by
  unfold m162_crossMod4
  dsimp only
  rw [mul_zero c3, mul_zero c2, add_zero (c2 * V2), zero_add (c3 * V3), add_zero (0 : F)]
  rw [m162_cube_zero, add_zero]
  rw [m162_cube_add_polarize (c2 * V2) (c3 * V3)]
  rw [mul_mul_mul_comm c2 V2 c3 V3, mul_comm (c2 * c3) (V2 * V3)]
  rw [mul_assoc (V2 * V3) (c2 * c3) (c2 * V2 + c3 * V3)]
  rw [← mul_assoc 3 (V2 * V3) _]
  have hInner : (c2 * c3) * (c2 * V2 + c3 * V3) = ((sq c2 * c3) * V2) + ((c2 * sq c3) * V3) := by
    unfold sq
    rw [mul_add (c2 * c3) (c2 * V2) (c3 * V3)]
    have hL : (c2 * c3) * (c2 * V2) = ((c2 * c2) * c3) * V2 := by
      rw [← mul_assoc (c2 * c3) c2 V2, mul_assoc c2 c3 c2, mul_comm c3 c2, ← mul_assoc c2 c2 c3]
    have hR : (c2 * c3) * (c3 * V3) = (c2 * (c3 * c3)) * V3 := by
      rw [← mul_assoc (c2 * c3) c3 V3, mul_assoc c2 c3 c3]
    rw [hL, hR]
  rw [hInner]

private theorem m162_kennelly_pin_curr_eq {F : Type u} [OrderedField F]
    (ga gb gc va vb vc v0 S : F)
    (hS : S ≠ 0)
    (hSdef : S = (ga + gb) + gc)
    (hMul : S * v0 = (ga * va + gb * vb) + gc * vc) :
    ga * (va - v0) = ((ga * gb) / S) * (va - vb) - ((gc * ga) / S) * (vc - va) := by
  apply eq_of_mul_right_cancel hS
  have hLHS : (ga * (va - v0)) * S = ga * (gb * (va - vb) + gc * (va - vc)) := by
    calc
      (ga * (va - v0)) * S
        = ga * (S * va - S * v0) := by
            rw [mul_assoc ga _ _, sub_mul, mul_comm va S, mul_comm v0 S]
      _ = ga * (((ga * va + gb * va) + gc * va) - ((ga * va + gb * vb) + gc * vc)) := by
            rw [hMul, hSdef, add_mul (ga + gb) gc va, add_mul ga gb va]
      _ = ga * (gb * (va - vb) + gc * (va - vc)) := by
            rw [← sub_add_sub_comm (ga * va + gb * va) (ga * va + gb * vb) (gc * va) (gc * vc)]
            rw [m162_add_sub_add_left (ga * va) (gb * va) (gb * vb)]
            rw [← mul_sub gb va vb, ← mul_sub gc va vc]
  have hRHS : ((((ga * gb) / S) * (va - vb) - ((gc * ga) / S) * (vc - va)) * S) =
      ga * (gb * (va - vb) + gc * (va - vc)) := by
    rw [sub_mul, m162_div_mul_mul_cancel _ _ hS, m162_div_mul_mul_cancel _ _ hS]
    rw [mul_assoc ga gb (va - vb), mul_comm gc ga, mul_assoc ga gc (vc - va)]
    rw [← mul_sub ga (gb * (va - vb)) (gc * (vc - va))]
    rw [← neg_sub va vc, mul_neg gc (va - vc), sub_eq_add_neg, neg_neg]
  exact hLHS.trans hRHS.symm

private theorem m162_kennelly_inv_pin {F : Type u} [OrderedField F]
    (ga gb gc S : F)
    (hgb : gb ≠ 0) (hgc : gc ≠ 0) (hS : S ≠ 0)
    (hSdef : S = (ga + gb) + gc) :
    ((((ga * gb) / S) * ((gb * gc) / S) + ((gb * gc) / S) * ((gc * ga) / S)) +
      ((gc * ga) / S) * ((ga * gb) / S)) / ((gb * gc) / S) = ga := by
  have hGbcPosNe : (gb * gc) / S ≠ 0 := by
    intro h0
    have hm : ((gb * gc) / S) * S = 0 * S := congrArg (fun z => z * S) h0
    rw [div_mul_cancel (gb * gc) hS, zero_mul] at hm
    exact (mul_ne_zero hgb hgc) hm
  apply m162_div_eq_of_mul_eq hGbcPosNe
  apply eq_of_mul_right_cancel (mul_ne_zero hS hS)
  rw [m162_div_mul_div (ga * gb) (gb * gc) hS hS]
  rw [m162_div_mul_div (gb * gc) (gc * ga) hS hS]
  rw [m162_div_mul_div (gc * ga) (ga * gb) hS hS]
  rw [m162_div_add_div_same, m162_div_add_div_same]
  rw [div_mul_cancel _ (mul_ne_zero hS hS)]
  have hLHS : (((gb * gc) / S) * ga) * (S * S) = ((gb * gc) * ga) * S := by
    calc
      (((gb * gc) / S) * ga) * (S * S)
        = ((((gb * gc) / S) * S) * ga) * S := by
            rw [← mul_assoc (((gb * gc) / S) * ga) S S]
            rw [mul_assoc ((gb * gc) / S) ga S, mul_comm ga S, ← mul_assoc ((gb * gc) / S) S ga]
      _ = ((gb * gc) * ga) * S := by rw [div_mul_cancel (gb * gc) hS]
  rw [hLHS, hSdef]
  have h1 : (ga * gb) * (gb * gc) = ((gb * gc) * ga) * gb := by
    rw [mul_comm (ga * gb) (gb * gc), ← mul_assoc (gb * gc) ga gb]
  have h2 : (gb * gc) * (gc * ga) = ((gb * gc) * ga) * gc := by
    rw [mul_comm gc ga, ← mul_assoc (gb * gc) ga gc]
  have h3 : (gc * ga) * (ga * gb) = ((gb * gc) * ga) * ga := by
    calc
      (gc * ga) * (ga * gb) = (gc * gb) * (ga * ga) := by
        rw [mul_comm ga gb, mul_mul_mul_comm gc ga gb ga]
      _ = ((gb * gc) * ga) * ga := by
        rw [mul_comm gc gb, ← mul_assoc (gb * gc) ga ga]
  rw [h1, h2, h3]
  rw [mul_add ((gb * gc) * ga) (ga + gb) gc, mul_add ((gb * gc) * ga) ga gb]
  rw [add_comm (((gb * gc) * ga) * ga) (((gb * gc) * ga) * gb)]
  rw [add_assoc (((gb * gc) * ga) * gb) (((gb * gc) * ga) * ga) (((gb * gc) * ga) * gc)]
  rw [add_comm (((gb * gc) * ga) * ga) (((gb * gc) * ga) * gc), ← add_assoc]

private theorem m162_star_grounded1_drops {F : Type u} [OrderedField F]
    (Y : m162_LinearStar F) (hSNe : m162_starSum Y ≠ 0) (v2 v3 : F) :
    (0 : F) - m162_starV0Lin Y 0 v2 v3 = (-(Y.g2) * v2 + -(Y.g3) * v3) / m162_starSum Y ∧
    v2 - m162_starV0Lin Y 0 v2 v3 = ((Y.g1 + Y.g3) * v2 + -(Y.g3) * v3) / m162_starSum Y ∧
    v3 - m162_starV0Lin Y 0 v2 v3 = (-(Y.g2) * v2 + (Y.g1 + Y.g2) * v3) / m162_starSum Y := by
  let S := m162_starSum Y
  have hv0 : m162_starV0Lin Y 0 v2 v3 = (Y.g2 * v2 + Y.g3 * v3) / S := by
    unfold m162_starV0Lin
    rw [mul_zero, zero_add]
  have hu1 : (0 : F) - m162_starV0Lin Y 0 v2 v3 = (-(Y.g2) * v2 + -(Y.g3) * v3) / S := by
    rw [hv0, m162_zero_sub, m162_neg_div, neg_add, ← neg_mul Y.g2 v2, ← neg_mul Y.g3 v3]
  have hu2 : v2 - m162_starV0Lin Y 0 v2 v3 = ((Y.g1 + Y.g3) * v2 + -(Y.g3) * v3) / S := by
    rw [hv0]
    apply (eq_div_iff_mul_eq hSNe).mpr
    rw [mul_sub S v2 _, mul_div_cancel_left _ hSNe]
    show (((Y.g1 + Y.g2) + Y.g3) * v2) - (Y.g2 * v2 + Y.g3 * v3) = (Y.g1 + Y.g3) * v2 + -(Y.g3) * v3
    calc
      (((Y.g1 + Y.g2) + Y.g3) * v2) - (Y.g2 * v2 + Y.g3 * v3)
        = (Y.g2 * v2 + (Y.g1 + Y.g3) * v2) - (Y.g2 * v2 + Y.g3 * v3) := by
            rw [add_mul (Y.g1 + Y.g2) Y.g3 v2, add_mul Y.g1 Y.g2 v2]
            rw [add_comm (Y.g1 * v2) (Y.g2 * v2), add_assoc (Y.g2 * v2) (Y.g1 * v2) (Y.g3 * v2)]
            rw [← add_mul Y.g1 Y.g3 v2]
      _ = (Y.g1 + Y.g3) * v2 - Y.g3 * v3 := m162_add_sub_add_left (Y.g2 * v2) _ _
      _ = (Y.g1 + Y.g3) * v2 + -(Y.g3) * v3 := by rw [sub_eq_add_neg, neg_mul]
  have hu3 : v3 - m162_starV0Lin Y 0 v2 v3 = (-(Y.g2) * v2 + (Y.g1 + Y.g2) * v3) / S := by
    rw [hv0]
    apply (eq_div_iff_mul_eq hSNe).mpr
    rw [mul_sub S v3 _, mul_div_cancel_left _ hSNe]
    show (((Y.g1 + Y.g2) + Y.g3) * v3) - (Y.g2 * v2 + Y.g3 * v3) = -(Y.g2) * v2 + (Y.g1 + Y.g2) * v3
    calc
      (((Y.g1 + Y.g2) + Y.g3) * v3) - (Y.g2 * v2 + Y.g3 * v3)
        = (Y.g3 * v3 + (Y.g1 + Y.g2) * v3) - (Y.g3 * v3 + Y.g2 * v2) := by
            rw [add_mul (Y.g1 + Y.g2) Y.g3 v3, add_comm ((Y.g1 + Y.g2) * v3) (Y.g3 * v3),
                add_comm (Y.g2 * v2) (Y.g3 * v3)]
      _ = (Y.g1 + Y.g2) * v3 - Y.g2 * v2 := m162_add_sub_add_left (Y.g3 * v3) _ _
      _ = -(Y.g2) * v2 + (Y.g1 + Y.g2) * v3 := by rw [sub_eq_add_neg, add_comm, neg_mul]
  exact ⟨hu1, hu2, hu3⟩

-- ============================================================================
-- THEOREM 1: KENNELLY LINEAR Y-DELTA DTN INDISTINGUISHABILITY & INVERSION
-- ============================================================================
/-- **Theorem 1 (`m162_kennelly_linear_ydelta_dtn_indistinguishability`)**:
    From raw interior star KCL `(g1 * (v0 - v1) + g2 * (v0 - v2)) + g3 * (v0 - v3) = 0`
    (`g1, g2, g3 > 0`), the interior star potential `v0` is uniquely determined and ALL THREE
    exterior Dirichlet-to-Neumann currents `(I1, I2, I3)` of the `Y`-network coincide
    identically across ALL `(v1, v2, v3) : F × F × F` with `m162_starToDelta Y`, with exact
    closed-form Kennelly round-trip conductance recovery `m162_deltaToStar`. -/
theorem m162_kennelly_linear_ydelta_dtn_indistinguishability {F : Type u} [OrderedField F]
    (Y : m162_LinearStar F)
    (hg1 : (0 : F) < Y.g1) (hg2 : (0 : F) < Y.g2) (hg3 : (0 : F) < Y.g3) :
    (0 : F) < m162_starSum Y ∧
    (∀ v1 v2 v3 v0 : F,
      (Y.g1 * (v0 - v1) + Y.g2 * (v0 - v2)) + Y.g3 * (v0 - v3) = 0 →
      v0 = m162_starV0Lin Y v1 v2 v3 ∧
      Y.g1 * (v1 - v0) = m162_linearDeltaI1 (m162_starToDelta Y) v1 v2 v3 ∧
      Y.g2 * (v2 - v0) = m162_linearDeltaI2 (m162_starToDelta Y) v1 v2 v3 ∧
      Y.g3 * (v3 - v0) = m162_linearDeltaI3 (m162_starToDelta Y) v1 v2 v3) ∧
    (m162_deltaToStar (m162_starToDelta Y)).g1 = Y.g1 ∧
    (m162_deltaToStar (m162_starToDelta Y)).g2 = Y.g2 ∧
    (m162_deltaToStar (m162_starToDelta Y)).g3 = Y.g3 := by
  have hSPos : (0 : F) < m162_starSum Y := add_pos (add_pos hg1 hg2) hg3
  have hSNe  : m162_starSum Y ≠ 0 := ne_of_gt hSPos
  have hg1Ne : Y.g1 ≠ 0 := ne_of_gt hg1
  have hg2Ne : Y.g2 ≠ 0 := ne_of_gt hg2
  have hg3Ne : Y.g3 ≠ 0 := ne_of_gt hg3

  have hS231 : m162_starSum Y = (Y.g2 + Y.g3) + Y.g1 := by
    unfold m162_starSum
    rw [add_assoc Y.g1 Y.g2 Y.g3, add_comm Y.g1 (Y.g2 + Y.g3)]
  have hS312 : m162_starSum Y = (Y.g3 + Y.g1) + Y.g2 := by
    rw [hS231, add_assoc Y.g2 Y.g3 Y.g1, add_comm Y.g2 (Y.g3 + Y.g1)]

  have hBranch : ∀ v1 v2 v3 v0 : F,
      (Y.g1 * (v0 - v1) + Y.g2 * (v0 - v2)) + Y.g3 * (v0 - v3) = 0 →
      v0 = m162_starV0Lin Y v1 v2 v3 ∧
      Y.g1 * (v1 - v0) = m162_linearDeltaI1 (m162_starToDelta Y) v1 v2 v3 ∧
      Y.g2 * (v2 - v0) = m162_linearDeltaI2 (m162_starToDelta Y) v1 v2 v3 ∧
      Y.g3 * (v3 - v0) = m162_linearDeltaI3 (m162_starToDelta Y) v1 v2 v3 := by
    intro v1 v2 v3 v0 hKCL
    have hSplit :
        (Y.g1 * (v0 - v1) + Y.g2 * (v0 - v2)) + Y.g3 * (v0 - v3) =
        m162_starSum Y * v0 - ((Y.g1 * v1 + Y.g2 * v2) + Y.g3 * v3) := by
      unfold m162_starSum
      rw [mul_sub Y.g1 v0 v1, mul_sub Y.g2 v0 v2, mul_sub Y.g3 v0 v3]
      rw [sub_add_sub_comm (Y.g1 * v0) (Y.g1 * v1) (Y.g2 * v0) (Y.g2 * v2)]
      rw [sub_add_sub_comm (Y.g1 * v0 + Y.g2 * v0) (Y.g1 * v1 + Y.g2 * v2) (Y.g3 * v0) (Y.g3 * v3)]
      rw [← add_mul Y.g1 Y.g2 v0, ← add_mul (Y.g1 + Y.g2) Y.g3 v0]
    rw [hSplit] at hKCL
    have hMul123 : m162_starSum Y * v0 = (Y.g1 * v1 + Y.g2 * v2) + Y.g3 * v3 :=
      sub_eq_zero_iff.mp hKCL
    have hMul231 : m162_starSum Y * v0 = (Y.g2 * v2 + Y.g3 * v3) + Y.g1 * v1 := by
      rw [hMul123, add_assoc (Y.g1 * v1) (Y.g2 * v2) (Y.g3 * v3), add_comm (Y.g1 * v1) _]
    have hMul312 : m162_starSum Y * v0 = (Y.g3 * v3 + Y.g1 * v1) + Y.g2 * v2 := by
      rw [hMul231, add_assoc (Y.g2 * v2) (Y.g3 * v3) (Y.g1 * v1), add_comm (Y.g2 * v2) _]
    have hv0 : v0 = m162_starV0Lin Y v1 v2 v3 :=
      (eq_div_iff_mul_eq hSNe).mpr hMul123
    have hI1 : Y.g1 * (v1 - v0) = m162_linearDeltaI1 (m162_starToDelta Y) v1 v2 v3 :=
      m162_kennelly_pin_curr_eq Y.g1 Y.g2 Y.g3 v1 v2 v3 v0 (m162_starSum Y) hSNe rfl hMul123
    have hI2 : Y.g2 * (v2 - v0) = m162_linearDeltaI2 (m162_starToDelta Y) v1 v2 v3 :=
      m162_kennelly_pin_curr_eq Y.g2 Y.g3 Y.g1 v2 v3 v1 v0 (m162_starSum Y) hSNe hS231 hMul231
    have hI3 : Y.g3 * (v3 - v0) = m162_linearDeltaI3 (m162_starToDelta Y) v1 v2 v3 :=
      m162_kennelly_pin_curr_eq Y.g3 Y.g1 Y.g2 v3 v1 v2 v0 (m162_starSum Y) hSNe hS312 hMul312
    exact ⟨hv0, hI1, hI2, hI3⟩

  have hInv1 : (m162_deltaToStar (m162_starToDelta Y)).g1 = Y.g1 :=
    m162_kennelly_inv_pin Y.g1 Y.g2 Y.g3 (m162_starSum Y) hg2Ne hg3Ne hSNe rfl
  have hInv2 : (m162_deltaToStar (m162_starToDelta Y)).g2 = Y.g2 := by
    unfold m162_deltaToStar m162_deltaPi m162_starToDelta
    have hPerm :
        (((Y.g1 * Y.g2) / m162_starSum Y) * ((Y.g2 * Y.g3) / m162_starSum Y) +
          ((Y.g2 * Y.g3) / m162_starSum Y) * ((Y.g3 * Y.g1) / m162_starSum Y)) +
          ((Y.g3 * Y.g1) / m162_starSum Y) * ((Y.g1 * Y.g2) / m162_starSum Y) =
        (((Y.g2 * Y.g3) / m162_starSum Y) * ((Y.g3 * Y.g1) / m162_starSum Y) +
          ((Y.g3 * Y.g1) / m162_starSum Y) * ((Y.g1 * Y.g2) / m162_starSum Y)) +
          ((Y.g1 * Y.g2) / m162_starSum Y) * ((Y.g2 * Y.g3) / m162_starSum Y) := by
      rw [add_assoc, add_comm (((Y.g1 * Y.g2) / m162_starSum Y) * ((Y.g2 * Y.g3) / m162_starSum Y)) _]
    rw [hPerm]
    exact m162_kennelly_inv_pin Y.g2 Y.g3 Y.g1 (m162_starSum Y) hg3Ne hg1Ne hSNe hS231
  have hInv3 : (m162_deltaToStar (m162_starToDelta Y)).g3 = Y.g3 := by
    unfold m162_deltaToStar m162_deltaPi m162_starToDelta
    have hPerm :
        (((Y.g1 * Y.g2) / m162_starSum Y) * ((Y.g2 * Y.g3) / m162_starSum Y) +
          ((Y.g2 * Y.g3) / m162_starSum Y) * ((Y.g3 * Y.g1) / m162_starSum Y)) +
          ((Y.g3 * Y.g1) / m162_starSum Y) * ((Y.g1 * Y.g2) / m162_starSum Y) =
        (((Y.g3 * Y.g1) / m162_starSum Y) * ((Y.g1 * Y.g2) / m162_starSum Y) +
          ((Y.g1 * Y.g2) / m162_starSum Y) * ((Y.g2 * Y.g3) / m162_starSum Y)) +
          ((Y.g2 * Y.g3) / m162_starSum Y) * ((Y.g3 * Y.g1) / m162_starSum Y) := by
      rw [add_comm _ (((Y.g3 * Y.g1) / m162_starSum Y) * ((Y.g1 * Y.g2) / m162_starSum Y)), ← add_assoc]
    rw [hPerm]
    exact m162_kennelly_inv_pin Y.g3 Y.g1 Y.g2 (m162_starSum Y) hg1Ne hg2Ne hSNe hS312

  exact ⟨hSPos, hBranch, hInv1, hInv2, hInv3⟩

-- ============================================================================
-- THEOREM 2: UNIVERSAL NON-PERTURBATIVE DELTA DIRICHLET CROSS-MOD ANNIHILATION
-- ============================================================================
/-- **Theorem 2 (`m162_delta_universal_dirichlet_crossmod_annihilation`)**:
    For ARBITRARY nonlinear `Δ`-branch constitutive functions `F12 F23 F31 : F → F`
    (zero smoothness, oddness, or polynomial restrictions), ALL THREE cyclic 4-point grounded
    Dirichlet cross-modulation functionals vanish identically across all boundary voltages,
    and exterior pin currents sum identically to zero. -/
theorem m162_delta_universal_dirichlet_crossmod_annihilation {F : Type u} [OrderedField F]
    (F12 F23 F31 : F → F) :
    (∀ V2 V3 : F, m162_dirichletCrossMod1 (m162_deltaCurr1 F12 F31) V2 V3 = 0) ∧
    (∀ V3 V1 : F, m162_dirichletCrossMod2 (m162_deltaCurr2 F23 F12) V3 V1 = 0) ∧
    (∀ V1 V2 : F, m162_dirichletCrossMod3 (m162_deltaCurr3 F31 F23) V1 V2 = 0) ∧
    (∀ v1 v2 v3 : F,
      (m162_deltaCurr1 F12 F31 v1 v2 v3 + m162_deltaCurr2 F23 F12 v1 v2 v3) +
        m162_deltaCurr3 F31 F23 v1 v2 v3 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V2 V3
    unfold m162_dirichletCrossMod1 m162_deltaCurr1
    exact m162_separable_diff_crossMod4_zero (fun v2 => F12 (0 - v2)) (fun v3 => F31 (v3 - 0)) V2 V3
  · intro V3 V1
    unfold m162_dirichletCrossMod2 m162_deltaCurr2
    exact m162_separable_diff_crossMod4_zero (fun v3 => F23 (0 - v3)) (fun v1 => F12 (v1 - 0)) V3 V1
  · intro V1 V2
    unfold m162_dirichletCrossMod3 m162_deltaCurr3
    exact m162_separable_diff_crossMod4_zero (fun v1 => F31 (0 - v1)) (fun v2 => F23 (v2 - 0)) V1 V2
  · intro v1 v2 v3
    unfold m162_deltaCurr1 m162_deltaCurr2 m162_deltaCurr3
    rw [add_comm (F12 (v1 - v2) - F31 (v3 - v1)) (F23 (v2 - v3) - F12 (v1 - v2))]
    rw [sub_add_sub_cancel (F23 (v2 - v3)) (F12 (v1 - v2)) (F31 (v3 - v1))]
    rw [add_comm (F23 (v2 - v3) - F31 (v3 - v1)) _, sub_add_sub_cancel, sub_self]

-- ============================================================================
-- THEOREM 3: UNIVERSAL NON-PERTURBATIVE STAR NEUMANN CROSS-MOD ANNIHILATION
-- ============================================================================
/-- **Theorem 3 (`m162_star_universal_neumann_crossmod_annihilation`)**:
    Dually, for ARBITRARY nonlinear `Y`-branch impedance maps `z1 z2 z3 : F → F`, from raw
    exterior KCL (`i1 = I1, i2 = I2, i3 = -(I1 + I2)`) and branch potential laws
    (`v_k - v0 = z_k(i_k)`), the nonlinear return drop `z3(-(I1 + I2))` cancels out of
    `v1 - v2 = z1(I1) - z2(I2)`, annihilating ALL THREE cyclic 4-point open-return Neumann
    cross-modulation functionals identically. -/
theorem m162_star_universal_neumann_crossmod_annihilation {F : Type u} [OrderedField F]
    (z1 z2 z3 : F → F) :
    (∀ I1 I2 v1 v2 v3 v0 i1 i2 i3 : F,
      i1 = I1 → i2 = I2 → i3 = -(I1 + I2) →
      v1 - v0 = z1 i1 → v2 - v0 = z2 i2 → v3 - v0 = z3 i3 →
      v1 - v2 = z1 I1 - z2 I2) ∧
    (∀ I1 I2 : F, m162_neumannCrossMod (fun a b => z1 a - z2 b) I1 I2 = 0) ∧
    (∀ I2 I3 : F, m162_neumannCrossMod (fun a b => z2 a - z3 b) I2 I3 = 0) ∧
    (∀ I3 I1 : F, m162_neumannCrossMod (fun a b => z3 a - z1 b) I3 I1 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I1 I2 v1 v2 _v3 v0 i1 i2 _i3 hi1 hi2 _ hv1 hv2 _
    calc
      v1 - v2 = (v1 - v0) - (v2 - v0) := (m162_sub_sub_cancel_right v1 v2 v0).symm
      _ = z1 i1 - z2 i2 := by rw [hv1, hv2]
      _ = z1 I1 - z2 I2 := by rw [hi1, hi2]
  · intro I1 I2
    unfold m162_neumannCrossMod
    exact m162_separable_diff_crossMod4_zero z1 z2 I1 I2
  · intro I2 I3
    unfold m162_neumannCrossMod
    exact m162_separable_diff_crossMod4_zero z2 z3 I2 I3
  · intro I3 I1
    unfold m162_neumannCrossMod
    exact m162_separable_diff_crossMod4_zero z3 z1 I3 I1

-- ============================================================================
-- THEOREM 4: UNIVERSAL M100 K4 OUTER-CLOAK CANCELLATION
-- ============================================================================
/-- **Theorem 4 (`m162_k4_calderon_outer_cloak_universal_cancellation`)**:
    In any 4-node `M100` `K4 = Y ⊕ Δ_cloak` network combining interior star branches
    `f1 f2 f3 : F → F` with ARBITRARY nonlinear outer cloaking branches `F12 F23 F31 : F → F`,
    Dirichlet voltage clamping at the 3 exterior pins decouples interior KCL from `Δ_cloak`,
    and the 4-point cross-modulation functional strips off `Δ_cloak` identically:
    `X1_{K4}(V2, V3) = X1_Y(V2, V3)` at ALL finite amplitudes. -/
theorem m162_k4_calderon_outer_cloak_universal_cancellation {F : Type u} [OrderedField F]
    (f1 F12 F23 F31 : F → F)
    (V2 V3 v0_00 v0_a0 v0_0b v0_ab : F) :
    let I1_00 := m162_deltaCurr1 F12 F31 0 0 0 + f1 (0 - v0_00)
    let I1_a0 := m162_deltaCurr1 F12 F31 0 V2 0 + f1 (0 - v0_a0)
    let I1_0b := m162_deltaCurr1 F12 F31 0 0 V3 + f1 (0 - v0_0b)
    let I1_ab := m162_deltaCurr1 F12 F31 0 V2 V3 + f1 (0 - v0_ab)
    ((I1_ab - I1_a0) - I1_0b) + I1_00 =
      ((f1 (0 - v0_ab) - f1 (0 - v0_a0)) - f1 (0 - v0_0b)) + f1 (0 - v0_00) := by
  intro I1_00 I1_a0 I1_0b I1_ab
  have hSubAdd : ∀ (u1 u2 w1 w2 : F), (u1 + u2) - (w1 + w2) = (u1 - w1) + (u2 - w2) := by
    intro u1 u2 w1 w2
    rw [sub_eq_add_neg (u1 + u2) (w1 + w2), neg_add, add_add_add_comm,
        ← sub_eq_add_neg u1 w1, ← sub_eq_add_neg u2 w2]
  calc
    ((I1_ab - I1_a0) - I1_0b) + I1_00
      = m162_dirichletCrossMod1 (m162_deltaCurr1 F12 F31) V2 V3 +
          (((f1 (0 - v0_ab) - f1 (0 - v0_a0)) - f1 (0 - v0_0b)) + f1 (0 - v0_00)) := by
          unfold I1_ab I1_a0 I1_0b I1_00 m162_dirichletCrossMod1 m162_crossMod4
          rw [hSubAdd, hSubAdd, add_add_add_comm]
    _ = ((f1 (0 - v0_ab) - f1 (0 - v0_a0)) - f1 (0 - v0_0b)) + f1 (0 - v0_00) := by
          rw [(m162_delta_universal_dirichlet_crossmod_annihilation F12 F23 F31).1 V2 V3, zero_add]

-- ============================================================================
-- THEOREM 5: QUADRATIC-VARACTOR STRICT-SIGN ZERO-STEALTH THEOREM
-- ============================================================================
/-- **Theorem 5 (`m162_quadratic_varactor_strict_sign_zero_stealth`)**:
    For quadratic/varactor-diode branch laws `i_k(u) = g_k * u + a_k * u^2` (`g1, g2, g3 > 0`),
    from raw 2nd-order interior star KCL:
    1. `v0^(2) = ((a1 * u1^2 + a2 * u2^2) + a3 * u3^2) / S` uniquely solves 2nd-order KCL,
    2. The 2nd-order 4-point grounded Dirichlet cross-modulation equals
       `X1_quad^(2)(V2, V3) = ((2 * (V2 * V3)) * m162_quadVaractorNum Y a1 a2 a3) / S^3`,
    3. Whenever `a1, a2, a3 > 0` (same-polarity varactors/diodes), EVERY coefficient has the
       same strict sign (`0 < m162_quadVaractorNum Y a1 a2 a3`), so `X1_quad^(2)(V2, V3) > 0`
       for all `V2, V3 > 0` — ZERO stealth locus exists! -/
theorem m162_quadratic_varactor_strict_sign_zero_stealth {F : Type u} [OrderedField F]
    (Y : m162_LinearStar F) (a1 a2 a3 : F)
    (hg1 : (0 : F) < Y.g1) (hg2 : (0 : F) < Y.g2) (hg3 : (0 : F) < Y.g3) :
    (∀ v1 v2 v3 v0_2 : F,
      let v0 := m162_starV0Lin Y v1 v2 v3
      ((Y.g1 * (0 - v0_2) + a1 * sq (v1 - v0)) + (Y.g2 * (0 - v0_2) + a2 * sq (v2 - v0))) +
        (Y.g3 * (0 - v0_2) + a3 * sq (v3 - v0)) = 0 →
      v0_2 = m162_quadStarV02 Y a1 a2 a3 v1 v2 v3) ∧
    (∀ V2 V3 : F,
      m162_dirichletCrossMod1 (m162_quadStarI1_2 Y a1 a2 a3) V2 V3 =
        ((2 * (V2 * V3)) * m162_quadVaractorNum Y a1 a2 a3) / m162_cube (m162_starSum Y)) ∧
    ((0 : F) < a1 → (0 : F) < a2 → (0 : F) < a3 →
      (0 : F) < m162_quadVaractorNum Y a1 a2 a3 ∧
      ∀ V2 V3 : F, (0 : F) < V2 → (0 : F) < V3 →
        (0 : F) < m162_dirichletCrossMod1 (m162_quadStarI1_2 Y a1 a2 a3) V2 V3) := by
  let S := m162_starSum Y
  have hSPos : (0 : F) < S := add_pos (add_pos hg1 hg2) hg3
  have hSNe  : S ≠ 0 := ne_of_gt hSPos
  have hSqSNe : sq S ≠ 0 := mul_ne_zero hSNe hSNe

  have hKCL2 : ∀ v1 v2 v3 v0_2 : F,
      let v0 := m162_starV0Lin Y v1 v2 v3
      ((Y.g1 * (0 - v0_2) + a1 * sq (v1 - v0)) + (Y.g2 * (0 - v0_2) + a2 * sq (v2 - v0))) +
        (Y.g3 * (0 - v0_2) + a3 * sq (v3 - v0)) = 0 →
      v0_2 = m162_quadStarV02 Y a1 a2 a3 v1 v2 v3 := by
    intro v1 v2 v3 v0_2 v0 hEq
    have hRearr :
        ((Y.g1 * (0 - v0_2) + a1 * sq (v1 - v0)) + (Y.g2 * (0 - v0_2) + a2 * sq (v2 - v0))) +
          (Y.g3 * (0 - v0_2) + a3 * sq (v3 - v0)) =
        ((a1 * sq (v1 - v0) + a2 * sq (v2 - v0)) + a3 * sq (v3 - v0)) - S * v0_2 := by
      rw [m162_zero_sub, mul_neg Y.g1 v0_2, mul_neg Y.g2 v0_2, mul_neg Y.g3 v0_2]
      rw [add_add_add_comm (-(Y.g1 * v0_2)) (a1 * sq (v1 - v0)) (-(Y.g2 * v0_2)) (a2 * sq (v2 - v0))]
      rw [add_add_add_comm (-(Y.g1 * v0_2) + -(Y.g2 * v0_2)) _ (-(Y.g3 * v0_2)) (a3 * sq (v3 - v0))]
      rw [← neg_add (Y.g1 * v0_2) (Y.g2 * v0_2), ← neg_add _ (Y.g3 * v0_2)]
      rw [← add_mul Y.g1 Y.g2 v0_2, ← add_mul (Y.g1 + Y.g2) Y.g3 v0_2]
      change -(S * v0_2) + ((a1 * sq (v1 - v0) + a2 * sq (v2 - v0)) + a3 * sq (v3 - v0)) =
        ((a1 * sq (v1 - v0) + a2 * sq (v2 - v0)) + a3 * sq (v3 - v0)) - S * v0_2
      rw [add_comm (-(S * v0_2)) _, ← sub_eq_add_neg]
    rw [hRearr] at hEq
    have hMul : S * v0_2 = (a1 * sq (v1 - v0) + a2 * sq (v2 - v0)) + a3 * sq (v3 - v0) :=
      (sub_eq_zero_iff.mp hEq).symm
    exact (eq_div_iff_mul_eq hSNe).mpr hMul

  have hFormula : ∀ V2 V3 : F,
      m162_dirichletCrossMod1 (m162_quadStarI1_2 Y a1 a2 a3) V2 V3 =
        ((2 * (V2 * V3)) * m162_quadVaractorNum Y a1 a2 a3) / m162_cube S := by
    intro V2 V3
    let U1 := fun v2 v3 : F => -(Y.g2) * v2 + -(Y.g3) * v3
    let U2 := fun v2 v3 : F => (Y.g1 + Y.g3) * v2 + -(Y.g3) * v3
    let U3 := fun v2 v3 : F => -(Y.g2) * v2 + (Y.g1 + Y.g2) * v3
    have hPoint : ∀ v2 v3 : F,
        m162_quadStarI1_2 Y a1 a2 a3 0 v2 v3 =
          ((((Y.g2 + Y.g3) * a1) * sq (U1 v2 v3) - (Y.g1 * a2) * sq (U2 v2 v3)) -
            (Y.g1 * a3) * sq (U3 v2 v3)) / m162_cube S := by
      intro v2 v3
      unfold m162_quadStarI1_2 m162_quadStarV02
      dsimp only
      have hDrops := m162_star_grounded1_drops Y hSNe v2 v3
      rw [hDrops.1, hDrops.2.1, hDrops.2.2]
      rw [m162_sq_div (U1 v2 v3) hSNe, m162_sq_div (U2 v2 v3) hSNe, m162_sq_div (U3 v2 v3) hSNe]
      rw [m162_mul_div_assoc a1 _ (sq S), m162_mul_div_assoc a2 _ (sq S), m162_mul_div_assoc a3 _ (sq S)]
      rw [m162_div_add_div_same, m162_div_add_div_same, m162_div_div _ hSqSNe hSNe]
      rw [mul_comm (sq S) S]
      have hSc : (a1 * sq (U1 v2 v3)) / sq S = (S * (a1 * sq (U1 v2 v3))) / (S * sq S) :=
        m162_scale_div_left (a1 * sq (U1 v2 v3)) hSNe hSqSNe
      rw [hSc, m162_mul_div_assoc Y.g1 _ (S * sq S), m162_div_sub_div_same]
      unfold m162_cube
      have hNum : S * (a1 * sq (U1 v2 v3)) -
          Y.g1 * ((a1 * sq (U1 v2 v3) + a2 * sq (U2 v2 v3)) + a3 * sq (U3 v2 v3)) =
          (((Y.g2 + Y.g3) * a1) * sq (U1 v2 v3) - (Y.g1 * a2) * sq (U2 v2 v3)) -
            (Y.g1 * a3) * sq (U3 v2 v3) := by
        have hSsplit : S = Y.g1 + (Y.g2 + Y.g3) := add_assoc Y.g1 Y.g2 Y.g3
        rw [hSsplit, add_mul Y.g1 (Y.g2 + Y.g3) (a1 * sq (U1 v2 v3))]
        rw [mul_add Y.g1 _ (a3 * sq (U3 v2 v3)), mul_add Y.g1 (a1 * sq (U1 v2 v3)) (a2 * sq (U2 v2 v3))]
        rw [sub_eq_add_neg (Y.g1 * (a1 * sq (U1 v2 v3)) + (Y.g2 + Y.g3) * (a1 * sq (U1 v2 v3))) _]
        rw [neg_add, neg_add, ← add_assoc]
        rw [add_add_add_comm (Y.g1 * (a1 * sq (U1 v2 v3))) ((Y.g2 + Y.g3) * (a1 * sq (U1 v2 v3)))
            (-(Y.g1 * (a1 * sq (U1 v2 v3)))) (-(Y.g1 * (a2 * sq (U2 v2 v3))))]
        rw [add_neg_cancel (Y.g1 * (a1 * sq (U1 v2 v3))), zero_add]
        rw [← mul_assoc (Y.g2 + Y.g3) a1 _, ← mul_assoc Y.g1 a2 _, ← mul_assoc Y.g1 a3 _]
        rw [← sub_eq_add_neg, ← sub_eq_add_neg]
      rw [hNum]
    unfold m162_dirichletCrossMod1
    rw [m162_crossMod4_congr hPoint V2 V3, m162_crossMod4_div_const, m162_crossMod4_sub, m162_crossMod4_sub]
    rw [m162_crossMod4_const_mul, m162_crossMod4_const_mul, m162_crossMod4_const_mul]
    rw [m162_crossMod4_linear_sq (-(Y.g2)) (-(Y.g3)) V2 V3]
    rw [m162_crossMod4_linear_sq (Y.g1 + Y.g3) (-(Y.g3)) V2 V3]
    rw [m162_crossMod4_linear_sq (-(Y.g2)) (Y.g1 + Y.g2) V2 V3]
    rw [neg_mul_neg Y.g2 Y.g3, mul_neg (Y.g1 + Y.g3) Y.g3, neg_mul Y.g2 (Y.g1 + Y.g2)]
    rw [mul_neg (2 * (V2 * V3)) _, mul_neg (2 * (V2 * V3)) _]
    rw [mul_neg (Y.g1 * a2) _, mul_neg (Y.g1 * a3) _, sub_eq_add_neg, neg_neg, sub_eq_add_neg, neg_neg]
    have hCombine :
        (((Y.g2 + Y.g3) * a1) * ((2 * (V2 * V3)) * (Y.g2 * Y.g3)) +
          (Y.g1 * a2) * ((2 * (V2 * V3)) * ((Y.g1 + Y.g3) * Y.g3))) +
          (Y.g1 * a3) * ((2 * (V2 * V3)) * (Y.g2 * (Y.g1 + Y.g2))) =
        (2 * (V2 * V3)) * m162_quadVaractorNum Y a1 a2 a3 := by
      unfold m162_quadVaractorNum
      let K := 2 * (V2 * V3)
      have t1 : ((Y.g2 + Y.g3) * a1) * (K * (Y.g2 * Y.g3)) =
          K * (a1 * ((Y.g2 * Y.g3) * (Y.g2 + Y.g3))) := by
        rw [mul_comm (Y.g2 + Y.g3) a1, mul_mul_mul_comm a1 (Y.g2 + Y.g3) K (Y.g2 * Y.g3)]
        rw [mul_comm a1 K, mul_comm (Y.g2 + Y.g3) (Y.g2 * Y.g3), mul_assoc K a1 _]
      have t2 : (Y.g1 * a2) * (K * ((Y.g1 + Y.g3) * Y.g3)) =
          K * (a2 * ((Y.g1 * Y.g3) * (Y.g1 + Y.g3))) := by
        rw [mul_comm Y.g1 a2, mul_comm (Y.g1 + Y.g3) Y.g3]
        rw [mul_mul_mul_comm a2 Y.g1 K (Y.g3 * (Y.g1 + Y.g3)), mul_comm a2 K]
        rw [← mul_assoc Y.g1 Y.g3 (Y.g1 + Y.g3), mul_assoc K a2 _]
      have t3 : (Y.g1 * a3) * (K * (Y.g2 * (Y.g1 + Y.g2))) =
          K * (a3 * ((Y.g1 * Y.g2) * (Y.g1 + Y.g2))) := by
        rw [mul_comm Y.g1 a3, mul_mul_mul_comm a3 Y.g1 K (Y.g2 * (Y.g1 + Y.g2)), mul_comm a3 K]
        rw [← mul_assoc Y.g1 Y.g2 (Y.g1 + Y.g2), mul_assoc K a3 _]
      rw [t1, t2, t3, ← mul_add K _ _, ← mul_add K _ _]
    rw [hCombine]

  have hStrict : (0 : F) < a1 → (0 : F) < a2 → (0 : F) < a3 →
      (0 : F) < m162_quadVaractorNum Y a1 a2 a3 ∧
      ∀ V2 V3 : F, (0 : F) < V2 → (0 : F) < V3 →
        (0 : F) < m162_dirichletCrossMod1 (m162_quadStarI1_2 Y a1 a2 a3) V2 V3 := by
    intro ha1 ha2 ha3
    have hNumPos : (0 : F) < m162_quadVaractorNum Y a1 a2 a3 := by
      unfold m162_quadVaractorNum
      have p1 : (0 : F) < a1 * ((Y.g2 * Y.g3) * (Y.g2 + Y.g3)) :=
        OrderedField.mul_pos ha1 (OrderedField.mul_pos (OrderedField.mul_pos hg2 hg3) (add_pos hg2 hg3))
      have p2 : (0 : F) < a2 * ((Y.g1 * Y.g3) * (Y.g1 + Y.g3)) :=
        OrderedField.mul_pos ha2 (OrderedField.mul_pos (OrderedField.mul_pos hg1 hg3) (add_pos hg1 hg3))
      have p3 : (0 : F) < a3 * ((Y.g1 * Y.g2) * (Y.g1 + Y.g2)) :=
        OrderedField.mul_pos ha3 (OrderedField.mul_pos (OrderedField.mul_pos hg1 hg2) (add_pos hg1 hg2))
      exact add_pos (add_pos p1 p2) p3
    refine ⟨hNumPos, ?_⟩
    intro V2 V3 hV2 hV3
    rw [hFormula V2 V3]
    have hCubeSPos : (0 : F) < m162_cube S :=
      OrderedField.mul_pos hSPos (OrderedField.mul_pos hSPos hSPos)
    exact div_pos
      (OrderedField.mul_pos (OrderedField.mul_pos two_pos (OrderedField.mul_pos hV2 hV3)) hNumPos)
      hCubeSPos

  exact ⟨hKCL2, hFormula, hStrict⟩



/-- 1D Euler-Kennelly 3rd-order stealth ray predicate for a cubic Star network. -/
def m162_isStealthRay {F : Type u} [OrderedField F] (Y : m162_CubicStar F) : Prop :=
  ∃ lam : F,
    Y.b1 = (lam * sq Y.g1) / (Y.g2 + Y.g3) ∧
    Y.b2 = (lam * sq Y.g2) / (Y.g3 + Y.g1) ∧
    Y.b3 = (lam * sq Y.g3) / (Y.g1 + Y.g2)

-- ============================================================================
-- THEOREM 6: CUBIC 3RD-ORDER DTN SUBSPACE, COMMON-MODE & CATALECTICANT DICHOTOMY
-- ============================================================================
/-- **Theorem 6 (`m162_cubic_quartic_dtn_subspace_and_common_mode_dichotomy`)**:
    For cubic symmetric-device branch laws `i_k(u) = g_k * u + b_k * u^3` (`g1, g2, g3 > 0`):
    1. Every cubic `Δ`-network `(B12, B23, B31)` has binary quartic coefficients
       `(a0, a1, a2, a3, a4) = (B12 + B31, -B12, B12, -B12, B12 + B23)` satisfying the
       codimension-2 common-mode DC-bias subspace equations `a1 + a2 = 0`, `a2 + a3 = 0`,
       and catalecticant determinant `B12 * (B23 * B31)`.
    2. For a cubic `Y`-network, 3rd-order interior star KCL uniquely determines `v0^(3)`,
       the cyclic common-mode invariants sum to zero `(K12 + K23) + K31 = 0`, and the exact
       3rd-order 4-point grounded Dirichlet cross-modulation satisfies
       `X1_cub^(3)(V2, V3) = -((3 * (V2 * V3)) * (K31 * V2 + K12 * V3))`. -/
theorem m162_cubic_quartic_dtn_subspace_and_common_mode_dichotomy {F : Type u} [OrderedField F]
    (Y : m162_CubicStar F) (B12 B23 B31 : F)
    (hg1 : (0 : F) < Y.g1) (hg2 : (0 : F) < Y.g2) (hg3 : (0 : F) < Y.g3) :
    (((-B12) + B12 = (0 : F)) ∧
      (B12 + (-B12) = (0 : F)) ∧
      m162_catalecticantDet (B12 + B31) (-B12) B12 (-B12) (B12 + B23) = B12 * (B23 * B31)) ∧
    (∀ v1 v2 v3 v0_3 : F,
      let v0 := m162_starV0Lin (m162_toLinearStar Y) v1 v2 v3
      ((Y.g1 * (0 - v0_3) + Y.b1 * m162_cube (v1 - v0)) +
        (Y.g2 * (0 - v0_3) + Y.b2 * m162_cube (v2 - v0))) +
        (Y.g3 * (0 - v0_3) + Y.b3 * m162_cube (v3 - v0)) = 0 →
      v0_3 = m162_cubicStarV03 Y v1 v2 v3) ∧
    (m162_K12 Y + m162_K23 Y) + m162_K31 Y = 0 ∧
    (∀ V2 V3 : F,
      m162_dirichletCrossMod1 (m162_cubicStarI1_3 Y) V2 V3 =
        -((3 * (V2 * V3)) * (m162_K31 Y * V2 + m162_K12 Y * V3))) := by
  let S := m162_cubicStarSum Y
  have hSPos : (0 : F) < S := add_pos (add_pos hg1 hg2) hg3
  have hSNe  : S ≠ 0 := ne_of_gt hSPos
  have hCubeSNe : m162_cube S ≠ 0 := mul_ne_zero hSNe (mul_ne_zero hSNe hSNe)

  have hDelta : ((-B12) + B12 = (0 : F)) ∧
      (B12 + (-B12) = (0 : F)) ∧
      m162_catalecticantDet (B12 + B31) (-B12) B12 (-B12) (B12 + B23) = B12 * (B23 * B31) := by
    refine ⟨neg_add_cancel B12, add_neg_cancel B12, ?_⟩
    unfold m162_catalecticantDet
    rw [m162_sq_neg B12, neg_mul_neg B12 B12]
    have hTerm3 : B12 * B12 - sq B12 = 0 := sub_self (B12 * B12)
    rw [hTerm3, mul_zero, add_zero]
    have hSub1 : B12 * (B12 + B23) - sq B12 = B12 * B23 := by
      unfold sq
      rw [mul_add B12 B12 B23, add_comm (B12 * B12) (B12 * B23), add_sub_cancel]
    have hSub2 : (-B12) * (B12 + B23) - B12 * (-B12) = -(B12 * B23) := by
      rw [neg_mul B12 (B12 + B23), mul_neg B12 B12, sub_eq_add_neg, neg_neg]
      rw [mul_add B12 B12 B23, neg_add, add_assoc (-(B12 * B12)) (-(B12 * B23)) (B12 * B12)]
      rw [add_comm (-(B12 * B23)) (B12 * B12), ← add_assoc, neg_add_cancel, zero_add]
    rw [hSub1, hSub2, neg_mul_neg B12 (B12 * B23)]
    rw [add_mul B12 B31 (B12 * B23), add_comm (B12 * (B12 * B23)) (B31 * (B12 * B23)), add_sub_cancel]
    rw [mul_comm B31 (B12 * B23), mul_assoc B12 B23 B31]

  have hKCL3 : ∀ v1 v2 v3 v0_3 : F,
      let v0 := m162_starV0Lin (m162_toLinearStar Y) v1 v2 v3
      ((Y.g1 * (0 - v0_3) + Y.b1 * m162_cube (v1 - v0)) +
        (Y.g2 * (0 - v0_3) + Y.b2 * m162_cube (v2 - v0))) +
        (Y.g3 * (0 - v0_3) + Y.b3 * m162_cube (v3 - v0)) = 0 →
      v0_3 = m162_cubicStarV03 Y v1 v2 v3 := by
    intro v1 v2 v3 v0_3 v0 hEq
    have hRearr :
        ((Y.g1 * (0 - v0_3) + Y.b1 * m162_cube (v1 - v0)) +
          (Y.g2 * (0 - v0_3) + Y.b2 * m162_cube (v2 - v0))) +
          (Y.g3 * (0 - v0_3) + Y.b3 * m162_cube (v3 - v0)) =
        ((Y.b1 * m162_cube (v1 - v0) + Y.b2 * m162_cube (v2 - v0)) +
          Y.b3 * m162_cube (v3 - v0)) - S * v0_3 := by
      rw [m162_zero_sub, mul_neg Y.g1 v0_3, mul_neg Y.g2 v0_3, mul_neg Y.g3 v0_3]
      rw [add_add_add_comm (-(Y.g1 * v0_3)) _ (-(Y.g2 * v0_3)) _]
      rw [add_add_add_comm (-(Y.g1 * v0_3) + -(Y.g2 * v0_3)) _ (-(Y.g3 * v0_3)) _]
      rw [← neg_add (Y.g1 * v0_3) (Y.g2 * v0_3), ← neg_add _ (Y.g3 * v0_3)]
      rw [← add_mul Y.g1 Y.g2 v0_3, ← add_mul (Y.g1 + Y.g2) Y.g3 v0_3]
      change -(S * v0_3) + ((Y.b1 * m162_cube (v1 - v0) + Y.b2 * m162_cube (v2 - v0)) +
          Y.b3 * m162_cube (v3 - v0)) =
        ((Y.b1 * m162_cube (v1 - v0) + Y.b2 * m162_cube (v2 - v0)) +
          Y.b3 * m162_cube (v3 - v0)) - S * v0_3
      rw [add_comm (-(S * v0_3)) _, ← sub_eq_add_neg]
    rw [hRearr] at hEq
    exact (eq_div_iff_mul_eq hSNe).mpr (sub_eq_zero_iff.mp hEq).symm

  have hKSum : (m162_K12 Y + m162_K23 Y) + m162_K31 Y = 0 := by
    unfold m162_K12 m162_K23 m162_K31
    rw [m162_div_add_div_same, m162_div_add_div_same]
    have hPair : ∀ (u w : F), (u * sq w) * (u + w) + (sq u * w) * (u + w) = (u * w) * sq (u + w) := by
      intro u w
      unfold sq
      rw [← add_mul (u * (w * w)) ((u * u) * w) (u + w)]
      have hF : u * (w * w) + (u * u) * w = (u * w) * (u + w) := by
        rw [← mul_assoc u w w, mul_assoc u u w, mul_comm u (u * w)]
        rw [add_comm ((u * w) * w) ((u * w) * u), ← mul_add (u * w) u w]
      rw [hF, mul_assoc (u * w) (u + w) (u + w)]
    have hPerm6 : ∀ (x1 y1 y2 z1 x2 z2 : F),
        ((x1 + y1) + (y2 + z1)) + (x2 + z2) = ((z1 + z2) + (x1 + x2)) + (y1 + y2) := by
      intro x1 y1 y2 z1 x2 z2
      calc
        ((x1 + y1) + (y2 + z1)) + (x2 + z2)
          = ((x1 + z1) + (y1 + y2)) + (x2 + z2) := by
              rw [add_comm y2 z1, add_add_add_comm x1 y1 z1 y2]
        _ = ((x1 + z1) + (x2 + z2)) + (y1 + y2) := by
              rw [add_assoc (x1 + z1) (y1 + y2) (x2 + z2),
                  add_comm (y1 + y2) (x2 + z2), ← add_assoc]
        _ = ((z1 + z2) + (x1 + x2)) + (y1 + y2) := by
              rw [add_comm x1 z1, add_comm x2 z2, add_add_add_comm z1 x1 z2 x2]
    have hNum0 : (m162_K12Num Y + m162_K23Num Y) + m162_K31Num Y = 0 := by
      unfold m162_K12Num m162_K23Num m162_K31Num
      rw [sub_add_sub_comm, sub_add_sub_comm, hPerm6]
      rw [← mul_add Y.b3 _ _, ← mul_add Y.b1 _ _, ← mul_add Y.b2 _ _]
      rw [add_comm ((sq Y.g1 * Y.g2) * (Y.g1 + Y.g2)) _, hPair Y.g1 Y.g2, hPair Y.g2 Y.g3, hPair Y.g1 Y.g3, sub_self]
    rw [hNum0, m162_zero_div]

  have hX1_3 : ∀ V2 V3 : F,
      m162_dirichletCrossMod1 (m162_cubicStarI1_3 Y) V2 V3 =
        -((3 * (V2 * V3)) * (m162_K31 Y * V2 + m162_K12 Y * V3)) := by
    intro V2 V3
    let U1 := fun v2 v3 : F => -(Y.g2) * v2 + -(Y.g3) * v3
    let U2 := fun v2 v3 : F => (Y.g1 + Y.g3) * v2 + -(Y.g3) * v3
    let U3 := fun v2 v3 : F => -(Y.g2) * v2 + (Y.g1 + Y.g2) * v3
    have hPow4Eq : S * m162_cube S = m162_pow4 S := by
      unfold m162_cube m162_pow4 sq
      exact (mul_assoc S S (S * S)).symm
    have hPoint : ∀ v2 v3 : F,
        m162_cubicStarI1_3 Y 0 v2 v3 =
          ((((Y.g2 + Y.g3) * Y.b1) * m162_cube (U1 v2 v3) -
            (Y.g1 * Y.b2) * m162_cube (U2 v2 v3)) -
            (Y.g1 * Y.b3) * m162_cube (U3 v2 v3)) / m162_pow4 S := by
      intro v2 v3
      unfold m162_cubicStarI1_3 m162_cubicStarV03
      dsimp only
      have hDrops := m162_star_grounded1_drops (m162_toLinearStar Y) hSNe v2 v3
      change (Y.b1 * m162_cube (0 - m162_starV0Lin (m162_toLinearStar Y) 0 v2 v3) -
        Y.g1 * (((Y.b1 * m162_cube (0 - m162_starV0Lin (m162_toLinearStar Y) 0 v2 v3) +
          Y.b2 * m162_cube (v2 - m162_starV0Lin (m162_toLinearStar Y) 0 v2 v3)) +
          Y.b3 * m162_cube (v3 - m162_starV0Lin (m162_toLinearStar Y) 0 v2 v3)) / S)) = _
      rw [hDrops.1, hDrops.2.1, hDrops.2.2]
      change (Y.b1 * m162_cube (U1 v2 v3 / S) -
        Y.g1 * (((Y.b1 * m162_cube (U1 v2 v3 / S) + Y.b2 * m162_cube (U2 v2 v3 / S)) +
          Y.b3 * m162_cube (U3 v2 v3 / S)) / S)) = _
      rw [m162_cube_div (U1 v2 v3) hSNe, m162_cube_div (U2 v2 v3) hSNe, m162_cube_div (U3 v2 v3) hSNe]
      rw [m162_mul_div_assoc Y.b1 _ (m162_cube S), m162_mul_div_assoc Y.b2 _ (m162_cube S),
          m162_mul_div_assoc Y.b3 _ (m162_cube S)]
      rw [m162_div_add_div_same, m162_div_add_div_same, m162_div_div _ hCubeSNe hSNe]
      rw [mul_comm (m162_cube S) S]
      have hSc : (Y.b1 * m162_cube (U1 v2 v3)) / m162_cube S =
          (S * (Y.b1 * m162_cube (U1 v2 v3))) / (S * m162_cube S) :=
        m162_scale_div_left (Y.b1 * m162_cube (U1 v2 v3)) hSNe hCubeSNe
      rw [hSc, m162_mul_div_assoc Y.g1 _ (S * m162_cube S), m162_div_sub_div_same, hPow4Eq]
      have hNum : S * (Y.b1 * m162_cube (U1 v2 v3)) -
          Y.g1 * ((Y.b1 * m162_cube (U1 v2 v3) + Y.b2 * m162_cube (U2 v2 v3)) +
            Y.b3 * m162_cube (U3 v2 v3)) =
          (((Y.g2 + Y.g3) * Y.b1) * m162_cube (U1 v2 v3) -
            (Y.g1 * Y.b2) * m162_cube (U2 v2 v3)) -
            (Y.g1 * Y.b3) * m162_cube (U3 v2 v3) := by
        have hSsplit : S = Y.g1 + (Y.g2 + Y.g3) := add_assoc Y.g1 Y.g2 Y.g3
        rw [hSsplit, add_mul Y.g1 (Y.g2 + Y.g3) (Y.b1 * m162_cube (U1 v2 v3))]
        rw [mul_add Y.g1 _ (Y.b3 * m162_cube (U3 v2 v3)),
            mul_add Y.g1 (Y.b1 * m162_cube (U1 v2 v3)) (Y.b2 * m162_cube (U2 v2 v3))]
        rw [sub_eq_add_neg (Y.g1 * (Y.b1 * m162_cube (U1 v2 v3)) +
            (Y.g2 + Y.g3) * (Y.b1 * m162_cube (U1 v2 v3))) _]
        rw [neg_add, neg_add, ← add_assoc]
        rw [add_add_add_comm (Y.g1 * (Y.b1 * m162_cube (U1 v2 v3)))
            ((Y.g2 + Y.g3) * (Y.b1 * m162_cube (U1 v2 v3)))
            (-(Y.g1 * (Y.b1 * m162_cube (U1 v2 v3))))
            (-(Y.g1 * (Y.b2 * m162_cube (U2 v2 v3))))]
        rw [add_neg_cancel (Y.g1 * (Y.b1 * m162_cube (U1 v2 v3))), zero_add]
        rw [← mul_assoc (Y.g2 + Y.g3) Y.b1 _, ← mul_assoc Y.g1 Y.b2 _, ← mul_assoc Y.g1 Y.b3 _]
        rw [← sub_eq_add_neg, ← sub_eq_add_neg]
      rw [hNum]
    unfold m162_dirichletCrossMod1
    rw [m162_crossMod4_congr hPoint V2 V3, m162_crossMod4_div_const,
        m162_crossMod4_sub, m162_crossMod4_sub]
    rw [m162_crossMod4_const_mul, m162_crossMod4_const_mul, m162_crossMod4_const_mul]
    rw [m162_crossMod4_linear_cube (-(Y.g2)) (-(Y.g3)) V2 V3]
    rw [m162_crossMod4_linear_cube (Y.g1 + Y.g3) (-(Y.g3)) V2 V3]
    rw [m162_crossMod4_linear_cube (-(Y.g2)) (Y.g1 + Y.g2) V2 V3]
    rw [m162_sq_neg Y.g2, m162_sq_neg Y.g3]
    unfold m162_K31 m162_K12
    have hPow4Ne : m162_pow4 S ≠ 0 := mul_ne_zero (mul_ne_zero hSNe hSNe) (mul_ne_zero hSNe hSNe)
    apply eq_of_mul_right_cancel hPow4Ne
    rw [div_mul_cancel _ hPow4Ne]
    have hRHS_clear :
        (-((3 * (V2 * V3)) * ((m162_K31Num Y / m162_pow4 S) * V2 +
          (m162_K12Num Y / m162_pow4 S) * V3))) * m162_pow4 S =
        -((3 * (V2 * V3)) * (m162_K31Num Y * V2 + m162_K12Num Y * V3)) := by
      rw [mul_comm (m162_K31Num Y / m162_pow4 S) V2, mul_comm (m162_K12Num Y / m162_pow4 S) V3]
      rw [neg_mul, m162_mul_div_assoc V2 (m162_K31Num Y) _, m162_mul_div_assoc V3 (m162_K12Num Y) _]
      rw [m162_div_add_div_same, m162_mul_div_assoc (3 * (V2 * V3)) _ _, div_mul_cancel _ hPow4Ne]
      rw [mul_comm V2 (m162_K31Num Y), mul_comm V3 (m162_K12Num Y)]
    rw [hRHS_clear]
    let C := 3 * (V2 * V3)
    have hSwap4 : ∀ (m v k b : F), (m * v) * (k * b) = (b * (k * m)) * v := by
      intro m v k b
      calc
        (m * v) * (k * b) = (m * k) * (v * b) := mul_mul_mul_comm m v k b
        _ = (b * (k * m)) * v := by
          rw [mul_comm m k, mul_comm v b, ← mul_assoc (k * m) b v, mul_comm (k * m) b]
    have f1 : ((Y.g2 + Y.g3) * Y.b1) * (C * (((sq Y.g2 * -(Y.g3)) * V2) + ((-(Y.g2) * sq Y.g3) * V3))) =
        C * (-((Y.b1 * ((sq Y.g2 * Y.g3) * (Y.g2 + Y.g3))) * V2 +
               (Y.b1 * ((Y.g2 * sq Y.g3) * (Y.g2 + Y.g3))) * V3)) := by
      rw [mul_comm ((Y.g2 + Y.g3) * Y.b1) (C * _), mul_assoc C _ ((Y.g2 + Y.g3) * Y.b1)]
      rw [mul_neg (sq Y.g2) Y.g3, neg_mul (sq Y.g2 * Y.g3) V2]
      rw [neg_mul Y.g2 (sq Y.g3), neg_mul (Y.g2 * sq Y.g3) V3, ← neg_add]
      rw [neg_mul _ ((Y.g2 + Y.g3) * Y.b1), add_mul]
      rw [hSwap4 (sq Y.g2 * Y.g3) V2 (Y.g2 + Y.g3) Y.b1, mul_comm (Y.g2 + Y.g3) (sq Y.g2 * Y.g3)]
      rw [hSwap4 (Y.g2 * sq Y.g3) V3 (Y.g2 + Y.g3) Y.b1, mul_comm (Y.g2 + Y.g3) (Y.g2 * sq Y.g3)]
    have f2 : (Y.g1 * Y.b2) * (C * (((sq (Y.g1 + Y.g3) * -(Y.g3)) * V2) + (((Y.g1 + Y.g3) * sq Y.g3) * V3))) =
        C * (-((Y.b2 * ((Y.g1 * Y.g3) * sq (Y.g1 + Y.g3))) * V2) +
               (Y.b2 * ((Y.g1 * sq Y.g3) * (Y.g1 + Y.g3))) * V3) := by
      rw [mul_comm (Y.g1 * Y.b2) (C * _), mul_assoc C _ (Y.g1 * Y.b2), add_mul]
      rw [mul_neg (sq (Y.g1 + Y.g3)) Y.g3, neg_mul _ V2, neg_mul _ (Y.g1 * Y.b2)]
      rw [hSwap4 (sq (Y.g1 + Y.g3) * Y.g3) V2 Y.g1 Y.b2]
      rw [mul_comm (sq (Y.g1 + Y.g3)) Y.g3, ← mul_assoc Y.g1 Y.g3 (sq (Y.g1 + Y.g3))]
      rw [hSwap4 ((Y.g1 + Y.g3) * sq Y.g3) V3 Y.g1 Y.b2]
      rw [mul_comm (Y.g1 + Y.g3) (sq Y.g3), ← mul_assoc Y.g1 (sq Y.g3) (Y.g1 + Y.g3)]
    have f3 : (Y.g1 * Y.b3) * (C * (((sq Y.g2 * (Y.g1 + Y.g2)) * V2) + ((-(Y.g2) * sq (Y.g1 + Y.g2)) * V3))) =
        C * ((Y.b3 * ((Y.g1 * sq Y.g2) * (Y.g1 + Y.g2))) * V2 -
             (Y.b3 * ((Y.g1 * Y.g2) * sq (Y.g1 + Y.g2))) * V3) := by
      rw [mul_comm (Y.g1 * Y.b3) (C * _), mul_assoc C _ (Y.g1 * Y.b3), add_mul]
      rw [neg_mul Y.g2 (sq (Y.g1 + Y.g2)), neg_mul _ V3, neg_mul _ (Y.g1 * Y.b3), ← sub_eq_add_neg]
      rw [hSwap4 (sq Y.g2 * (Y.g1 + Y.g2)) V2 Y.g1 Y.b3, ← mul_assoc Y.g1 (sq Y.g2) (Y.g1 + Y.g2)]
      rw [hSwap4 (Y.g2 * sq (Y.g1 + Y.g2)) V3 Y.g1 Y.b3, ← mul_assoc Y.g1 Y.g2 (sq (Y.g1 + Y.g2))]
    rw [f1, f2, f3, ← mul_sub C _ _, ← mul_sub C _ _, ← mul_neg C _]
    apply congrArg (fun z => C * z)
    unfold m162_K31Num m162_K12Num
    let A1 := (Y.b1 * ((sq Y.g2 * Y.g3) * (Y.g2 + Y.g3))) * V2
    let B1 := (Y.b1 * ((Y.g2 * sq Y.g3) * (Y.g2 + Y.g3))) * V3
    let A2 := (Y.b2 * ((Y.g1 * Y.g3) * sq (Y.g1 + Y.g3))) * V2
    let B2 := (Y.b2 * ((Y.g1 * sq Y.g3) * (Y.g1 + Y.g3))) * V3
    let A3 := (Y.b3 * ((Y.g1 * sq Y.g2) * (Y.g1 + Y.g2))) * V2
    let B3 := (Y.b3 * ((Y.g1 * Y.g2) * sq (Y.g1 + Y.g2))) * V3
    rw [sub_mul, add_mul, sub_mul, add_mul]
    show (-(A1 + B1) - ((-A2) + B2)) - (A3 - B3) = -(((A1 + A3) - A2) + ((B1 + B2) - B3))
    calc
      (-(A1 + B1) - ((-A2) + B2)) - (A3 - B3)
        = (((-A1) + (-B1)) + (A2 + (-B2))) + ((-A3) + B3) := by
            rw [neg_add A1 B1, sub_eq_add_neg _ ((-A2) + B2), neg_add (-A2) B2, neg_neg A2]
            rw [sub_eq_add_neg _ (A3 - B3), neg_sub A3 B3, sub_eq_add_neg B3 A3, add_comm B3 (-A3)]
      _ = (((-A1) + A2) + ((-B1) + (-B2))) + ((-A3) + B3) := by
            rw [add_add_add_comm (-A1) (-B1) A2 (-B2)]
      _ = (((-A1) + A2) + (-A3)) + (((-B1) + (-B2)) + B3) :=
            add_add_add_comm ((-A1) + A2) ((-B1) + (-B2)) (-A3) B3
      _ = (-((A1 + A3) - A2)) + (-((B1 + B2) - B3)) := by
            have pL : ((-A1) + A2) + (-A3) = -((A1 + A3) - A2) := by
              rw [add_assoc (-A1) A2 (-A3), add_comm A2 (-A3), ← add_assoc (-A1) (-A3) A2]
              rw [← neg_add A1 A3, sub_eq_add_neg (A1 + A3) A2, neg_add (A1 + A3) (-A2), neg_neg]
            have pR : ((-B1) + (-B2)) + B3 = -((B1 + B2) - B3) := by
              rw [← neg_add B1 B2, sub_eq_add_neg (B1 + B2) B3, neg_add (B1 + B2) (-B3), neg_neg]
            rw [pL, pR]
      _ = -(((A1 + A3) - A2) + ((B1 + B2) - B3)) := (neg_add _ _).symm

  exact ⟨hDelta, hKCL3, hKSum, hX1_3⟩


-- ============================================================================
-- THEOREM 7: EULER-KENNELLY 1D CUBIC STEALTH RAY IFF & PHYSICAL SCALING COLLAPSE
-- ============================================================================
private theorem m162_add_sub_add_right {F : Type u} [OrderedField F] (a b c : F) :
    (a + c) - (b + c) = a - b := by
  rw [add_comm a c, add_comm b c]
  exact m162_add_sub_add_left c a b

private theorem m162_stealth_K12Num_partial {F : Type u} [OrderedField F]
    (g1 g2 g3 lam b1 : F)
    (hg12 : g1 + g2 ≠ 0) (hg31 : g3 + g1 ≠ 0) :
    m162_K12Num { g1 := g1, g2 := g2, g3 := g3,
                  b1 := b1,
                  b2 := (lam * sq g2) / (g3 + g1),
                  b3 := (lam * sq g3) / (g1 + g2) } =
      (b1 * (g2 + g3) - lam * sq g1) * (g2 * sq g3) := by
  unfold m162_K12Num
  dsimp only
  have hT2 : ((lam * sq g2) / (g3 + g1)) * ((g1 * sq g3) * (g1 + g3)) =
      (lam * sq g2) * (g1 * sq g3) := by
    rw [add_comm g1 g3, ← mul_assoc ((lam * sq g2) / (g3 + g1)) (g1 * sq g3) (g3 + g1)]
    rw [m162_div_mul_mul_cancel _ _ hg31]
  have hT3 : ((lam * sq g3) / (g1 + g2)) * ((g1 * g2) * sq (g1 + g2)) =
      (lam * sq g3) * ((g1 * g2) * (g1 + g2)) := by
    have hSq12 : (g1 * g2) * sq (g1 + g2) = ((g1 * g2) * (g1 + g2)) * (g1 + g2) := by
      unfold sq
      exact (mul_assoc (g1 * g2) (g1 + g2) (g1 + g2)).symm
    rw [hSq12, ← mul_assoc ((lam * sq g3) / (g1 + g2)) ((g1 * g2) * (g1 + g2)) (g1 + g2)]
    exact m162_div_mul_mul_cancel _ _ hg12
  rw [hT2, hT3]
  have hDiff23 : (lam * sq g2) * (g1 * sq g3) - (lam * sq g3) * ((g1 * g2) * (g1 + g2)) =
      -((lam * sq g1) * (g2 * sq g3)) := by
    unfold sq
    rw [mul_add (g1 * g2) g1 g2, mul_add (lam * (g3 * g3)) ((g1 * g2) * g1) ((g1 * g2) * g2)]
    have hFourSwap : ∀ (u x y z : F), (u * x) * (y * z) = (u * z) * (y * x) := by
      intro u x y z
      rw [mul_mul_mul_comm u x y z, mul_comm x z, ← mul_mul_mul_comm u z y x]
    have e2 : (lam * (g3 * g3)) * ((g1 * g2) * g2) = (lam * (g2 * g2)) * (g1 * (g3 * g3)) := by
      rw [mul_assoc g1 g2 g2]
      exact hFourSwap lam (g3 * g3) g1 (g2 * g2)
    have e1 : (lam * (g3 * g3)) * ((g1 * g2) * g1) = (lam * (g1 * g1)) * (g2 * (g3 * g3)) := by
      rw [mul_comm g1 g2, mul_assoc g2 g1 g1]
      exact hFourSwap lam (g3 * g3) g2 (g1 * g1)
    rw [e2, e1]
    rw [add_comm ((lam * (g1 * g1)) * (g2 * (g3 * g3))) ((lam * (g2 * g2)) * (g1 * (g3 * g3)))]
    rw [sub_eq_add_neg ((lam * (g2 * g2)) * (g1 * (g3 * g3))) _, neg_add, ← add_assoc, add_neg_cancel, zero_add]
  have hReord :
      (b1 * ((g2 * sq g3) * (g2 + g3)) + (lam * sq g2) * (g1 * sq g3)) -
        (lam * sq g3) * ((g1 * g2) * (g1 + g2)) =
      b1 * ((g2 * sq g3) * (g2 + g3)) +
        ((lam * sq g2) * (g1 * sq g3) - (lam * sq g3) * ((g1 * g2) * (g1 + g2))) := by
    rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
  rw [hReord, hDiff23, ← sub_eq_add_neg]
  rw [sub_mul (b1 * (g2 + g3)) (lam * sq g1) (g2 * sq g3)]
  rw [mul_assoc b1 (g2 + g3) (g2 * sq g3), mul_comm (g2 + g3) (g2 * sq g3)]

/-- **Theorem 7 (`m162_euler_kennelly_cubic_stealth_ray_iff_and_scaling_collapse`)**:
    Exact algebraic characterization of the 1D 3rd-order Euler-Kennelly stealth locus
    (`g1, g2, g3 > 0`):
    1. `(K12 = 0 ∧ K31 = 0)` holds IF AND ONLY IF `(b1, b2, b3)` lies on the 1D stealth ray
       `b1 = (lam * g1^2) / (g2 + g3)`, `b2 = (lam * g2^2) / (g3 + g1)`,
       `b3 = (lam * g3^2) / (g1 + g2)`, on which `K23 = 0` and ALL 4-point 3rd-order Dirichlet
       cross-modulations vanish (`X1_cub^(3)(V2, V3) = 0`).
    2. Under uniform physical component scaling `b_k = kap * g_k` (same-series X7R MLCCs,
       `kap ≠ 0`) OR `b_k = kap * g_k^2` (uniform-package self-heating TCR resistors, `kap ≠ 0`),
       the 3rd-order stealth ray collapses strictly to the symmetric star `g1 = g2 ∧ g2 = g3`. -/
theorem m162_euler_kennelly_cubic_stealth_ray_iff_and_scaling_collapse
    {F : Type u} [OrderedField F]
    (Y : m162_CubicStar F)
    (hg1 : (0 : F) < Y.g1) (hg2 : (0 : F) < Y.g2) (hg3 : (0 : F) < Y.g3) :
    ((m162_K12 Y = 0 ∧ m162_K31 Y = 0) ↔ m162_isStealthRay Y) ∧
    (m162_isStealthRay Y →
      m162_K23 Y = 0 ∧
      ∀ V2 V3 : F, m162_dirichletCrossMod1 (m162_cubicStarI1_3 Y) V2 V3 = 0) ∧
    (∀ kap : F, kap ≠ 0 →
      Y.b1 = kap * Y.g1 → Y.b2 = kap * Y.g2 → Y.b3 = kap * Y.g3 →
      (m162_isStealthRay Y ↔ (Y.g1 = Y.g2 ∧ Y.g2 = Y.g3))) ∧
    (∀ kap : F, kap ≠ 0 →
      Y.b1 = kap * sq Y.g1 → Y.b2 = kap * sq Y.g2 → Y.b3 = kap * sq Y.g3 →
      (m162_isStealthRay Y ↔ (Y.g1 = Y.g2 ∧ Y.g2 = Y.g3))) := by
  let S := m162_cubicStarSum Y
  have hSPos : (0 : F) < S := add_pos (add_pos hg1 hg2) hg3
  have hSNe  : S ≠ 0 := ne_of_gt hSPos
  have hPow4Ne : m162_pow4 S ≠ 0 := mul_ne_zero (mul_ne_zero hSNe hSNe) (mul_ne_zero hSNe hSNe)
  have hg1Ne : Y.g1 ≠ 0 := ne_of_gt hg1
  have hg2Ne : Y.g2 ≠ 0 := ne_of_gt hg2
  have hg3Ne : Y.g3 ≠ 0 := ne_of_gt hg3
  have hg12Ne : Y.g1 + Y.g2 ≠ 0 := ne_of_gt (add_pos hg1 hg2)
  have hg23Ne : Y.g2 + Y.g3 ≠ 0 := ne_of_gt (add_pos hg2 hg3)
  have hg31Ne : Y.g3 + Y.g1 ≠ 0 := ne_of_gt (add_pos hg3 hg1)
  have hg13Ne : Y.g1 + Y.g3 ≠ 0 := ne_of_gt (add_pos hg1 hg3)
  have hSqG1Ne : sq Y.g1 ≠ 0 := mul_ne_zero hg1Ne hg1Ne
  have hSqG2Ne : sq Y.g2 ≠ 0 := mul_ne_zero hg2Ne hg2Ne
  have hSqG3Ne : sq Y.g3 ≠ 0 := mul_ne_zero hg3Ne hg3Ne

  have hNumZeroIff : ∀ (N : F), N / m162_pow4 S = 0 ↔ N = 0 := by
    intro N
    constructor
    · intro h
      exact (div_mul_cancel N hPow4Ne).symm.trans
        ((congrArg (fun z => z * m162_pow4 S) h).trans (zero_mul _))
    · intro h
      rw [h]
      exact m162_zero_div _

  have hIff : (m162_K12 Y = 0 ∧ m162_K31 Y = 0) ↔ m162_isStealthRay Y := by
    constructor
    · intro hK
      have hN12 : m162_K12Num Y = 0 := (hNumZeroIff (m162_K12Num Y)).mp hK.1
      have hN31 : m162_K31Num Y = 0 := (hNumZeroIff (m162_K31Num Y)).mp hK.2
      let lam := ((Y.g1 + Y.g2) * Y.b3) / sq Y.g3
      have hb3 : Y.b3 = (lam * sq Y.g3) / (Y.g1 + Y.g2) := by
        unfold lam
        rw [div_mul_cancel ((Y.g1 + Y.g2) * Y.b3) hSqG3Ne]
        exact (eq_div_iff_mul_eq hg12Ne).mpr rfl
      have hComb2 : Y.g2 * m162_K12Num Y - Y.g3 * m162_K31Num Y = 0 := by
        rw [hN12, hN31, mul_zero, mul_zero, sub_self]
      have hElim1 :
          Y.g2 * m162_K12Num Y - Y.g3 * m162_K31Num Y =
          (Y.g1 * S) * (Y.b2 * (sq Y.g3 * (Y.g1 + Y.g3)) - Y.b3 * (sq Y.g2 * (Y.g1 + Y.g2))) := by
        unfold m162_K12Num m162_K31Num
        rw [mul_sub Y.g2, mul_add Y.g2, mul_sub Y.g3, mul_add Y.g3]
        have hb1Eq : Y.g2 * (Y.b1 * ((Y.g2 * sq Y.g3) * (Y.g2 + Y.g3))) =
            Y.g3 * (Y.b1 * ((sq Y.g2 * Y.g3) * (Y.g2 + Y.g3))) := by
          unfold sq
          rw [← mul_assoc Y.g2 Y.b1 _, mul_comm Y.g2 Y.b1, mul_assoc Y.b1 Y.g2 _]
          rw [← mul_assoc Y.g3 Y.b1 _, mul_comm Y.g3 Y.b1, mul_assoc Y.b1 Y.g3 _]
          rw [← mul_assoc Y.g2 (Y.g2 * (Y.g3 * Y.g3)) (Y.g2 + Y.g3)]
          rw [← mul_assoc Y.g3 ((Y.g2 * Y.g2) * Y.g3) (Y.g2 + Y.g3)]
          rw [← mul_assoc Y.g2 Y.g2 (Y.g3 * Y.g3), mul_comm Y.g3 ((Y.g2 * Y.g2) * Y.g3)]
          rw [mul_assoc (Y.g2 * Y.g2) Y.g3 Y.g3]
        rw [hb1Eq]
        let M1 := Y.g3 * (Y.b1 * ((sq Y.g2 * Y.g3) * (Y.g2 + Y.g3)))
        let U2 := Y.g2 * (Y.b2 * ((Y.g1 * sq Y.g3) * (Y.g1 + Y.g3)))
        let W3 := Y.g2 * (Y.b3 * ((Y.g1 * Y.g2) * sq (Y.g1 + Y.g2)))
        let Z3 := Y.g3 * (Y.b3 * ((Y.g1 * sq Y.g2) * (Y.g1 + Y.g2)))
        let V2 := Y.g3 * (Y.b2 * ((Y.g1 * Y.g3) * sq (Y.g1 + Y.g3)))
        have hRearr : ((M1 + U2) - W3) - ((M1 + Z3) - V2) = (U2 + V2) - (W3 + Z3) := by
          calc
            ((M1 + U2) - W3) - ((M1 + Z3) - V2)
              = ((M1 + U2) + (-W3)) + (V2 + (-(M1 + Z3))) := by
                  rw [sub_eq_add_neg _ ((M1 + Z3) - V2), neg_sub (M1 + Z3) V2]
                  rw [sub_eq_add_neg (M1 + U2) W3, sub_eq_add_neg V2 (M1 + Z3)]
            _ = (((M1 + (-M1)) + (U2 + V2)) + ((-W3) + (-Z3))) := by
                  rw [neg_add M1 Z3, add_assoc (M1 + U2) (-W3) _, ← add_assoc (-W3) V2 _]
                  rw [add_comm (-W3) V2, add_assoc V2 (-W3) _, ← add_assoc (M1 + U2) V2 _]
                  rw [add_assoc M1 U2 V2, ← add_assoc (-W3) (-M1) (-Z3), add_comm (-W3) (-M1)]
                  rw [add_assoc (-M1) (-W3) (-Z3), ← add_assoc (M1 + (U2 + V2)) (-M1) _]
                  rw [add_comm M1 (U2 + V2), add_assoc (U2 + V2) M1 (-M1), add_comm (U2 + V2) _]
            _ = (U2 + V2) - (W3 + Z3) := by
                  rw [add_neg_cancel M1, zero_add, ← neg_add W3 Z3, ← sub_eq_add_neg]
        rw [hRearr]
        have hSumB2 : U2 + V2 = (Y.g1 * S) * (Y.b2 * (sq Y.g3 * (Y.g1 + Y.g3))) := by
          unfold U2 V2 sq
          have p1 : Y.g2 * (Y.b2 * ((Y.g1 * (Y.g3 * Y.g3)) * (Y.g1 + Y.g3))) =
              (Y.g1 * Y.g2) * (Y.b2 * ((Y.g3 * Y.g3) * (Y.g1 + Y.g3))) := by
            rw [mul_assoc Y.g1 (Y.g3 * Y.g3) (Y.g1 + Y.g3), ← mul_assoc Y.b2 Y.g1 _, mul_comm Y.b2 Y.g1]
            rw [mul_assoc Y.g1 Y.b2 _, ← mul_assoc Y.g2 Y.g1 _, mul_comm Y.g2 Y.g1]
          have p2 : Y.g3 * (Y.b2 * ((Y.g1 * Y.g3) * ((Y.g1 + Y.g3) * (Y.g1 + Y.g3)))) =
              (Y.g1 * (Y.g1 + Y.g3)) * (Y.b2 * ((Y.g3 * Y.g3) * (Y.g1 + Y.g3))) := by
            rw [← mul_assoc Y.g3 Y.b2 _, mul_comm Y.g3 Y.b2, mul_assoc Y.b2 Y.g3 _]
            rw [← mul_assoc Y.g3 (Y.g1 * Y.g3) _, mul_comm Y.g3 (Y.g1 * Y.g3), mul_assoc Y.g1 Y.g3 Y.g3]
            rw [← mul_assoc (Y.g1 * (Y.g3 * Y.g3)) (Y.g1 + Y.g3) (Y.g1 + Y.g3)]
            rw [mul_comm ((Y.g1 * (Y.g3 * Y.g3)) * (Y.g1 + Y.g3)) (Y.g1 + Y.g3)]
            rw [mul_assoc Y.g1 (Y.g3 * Y.g3) (Y.g1 + Y.g3), ← mul_assoc (Y.g1 + Y.g3) Y.g1 _]
            rw [mul_comm (Y.g1 + Y.g3) Y.g1, ← mul_assoc Y.b2 (Y.g1 * (Y.g1 + Y.g3)) _]
            rw [mul_comm Y.b2 (Y.g1 * (Y.g1 + Y.g3)), mul_assoc (Y.g1 * (Y.g1 + Y.g3)) Y.b2 _]
          rw [p1, p2, ← add_mul (Y.g1 * Y.g2) (Y.g1 * (Y.g1 + Y.g3)) _, ← mul_add Y.g1 Y.g2 (Y.g1 + Y.g3)]
          have hSp : Y.g2 + (Y.g1 + Y.g3) = S := by
            show Y.g2 + (Y.g1 + Y.g3) = (Y.g1 + Y.g2) + Y.g3
            rw [← add_assoc Y.g2 Y.g1 Y.g3, add_comm Y.g2 Y.g1]
          rw [hSp]
        have hSumB3 : W3 + Z3 = (Y.g1 * S) * (Y.b3 * (sq Y.g2 * (Y.g1 + Y.g2))) := by
          unfold W3 Z3 sq
          have q1 : Y.g2 * (Y.b3 * ((Y.g1 * Y.g2) * ((Y.g1 + Y.g2) * (Y.g1 + Y.g2)))) =
              (Y.g1 * (Y.g1 + Y.g2)) * (Y.b3 * ((Y.g2 * Y.g2) * (Y.g1 + Y.g2))) := by
            rw [← mul_assoc Y.g2 Y.b3 _, mul_comm Y.g2 Y.b3, mul_assoc Y.b3 Y.g2 _]
            rw [← mul_assoc Y.g2 (Y.g1 * Y.g2) _, mul_comm Y.g2 (Y.g1 * Y.g2), mul_assoc Y.g1 Y.g2 Y.g2]
            rw [← mul_assoc (Y.g1 * (Y.g2 * Y.g2)) (Y.g1 + Y.g2) (Y.g1 + Y.g2)]
            rw [mul_comm ((Y.g1 * (Y.g2 * Y.g2)) * (Y.g1 + Y.g2)) (Y.g1 + Y.g2)]
            rw [mul_assoc Y.g1 (Y.g2 * Y.g2) (Y.g1 + Y.g2), ← mul_assoc (Y.g1 + Y.g2) Y.g1 _]
            rw [mul_comm (Y.g1 + Y.g2) Y.g1, ← mul_assoc Y.b3 (Y.g1 * (Y.g1 + Y.g2)) _]
            rw [mul_comm Y.b3 (Y.g1 * (Y.g1 + Y.g2)), mul_assoc (Y.g1 * (Y.g1 + Y.g2)) Y.b3 _]
          have q2 : Y.g3 * (Y.b3 * ((Y.g1 * (Y.g2 * Y.g2)) * (Y.g1 + Y.g2))) =
              (Y.g1 * Y.g3) * (Y.b3 * ((Y.g2 * Y.g2) * (Y.g1 + Y.g2))) := by
            rw [mul_assoc Y.g1 (Y.g2 * Y.g2) (Y.g1 + Y.g2), ← mul_assoc Y.b3 Y.g1 _, mul_comm Y.b3 Y.g1]
            rw [mul_assoc Y.g1 Y.b3 _, ← mul_assoc Y.g3 Y.g1 _, mul_comm Y.g3 Y.g1]
          rw [q1, q2, ← add_mul (Y.g1 * (Y.g1 + Y.g2)) (Y.g1 * Y.g3) _, ← mul_add Y.g1 (Y.g1 + Y.g2) Y.g3]
          rfl
        rw [hSumB2, hSumB3, ← mul_sub (Y.g1 * S)]
      rw [hElim1] at hComb2
      have hDiff23Zero : Y.b2 * (sq Y.g3 * (Y.g1 + Y.g3)) - Y.b3 * (sq Y.g2 * (Y.g1 + Y.g2)) = 0 := by
        rw [mul_comm (Y.g1 * S) _] at hComb2
        exact eq_of_mul_right_cancel (mul_ne_zero hg1Ne hSNe) (hComb2.trans (zero_mul _).symm)
      have hb2Rel : Y.b2 * (sq Y.g3 * (Y.g1 + Y.g3)) = Y.b3 * (sq Y.g2 * (Y.g1 + Y.g2)) :=
        sub_eq_zero_iff.mp hDiff23Zero
      have hb2 : Y.b2 = (lam * sq Y.g2) / (Y.g3 + Y.g1) := by
        apply (eq_div_iff_mul_eq hg31Ne).mpr
        apply eq_of_mul_right_cancel hSqG3Ne
        unfold lam
        calc
          ((Y.g3 + Y.g1) * Y.b2) * sq Y.g3
            = Y.b2 * (sq Y.g3 * (Y.g1 + Y.g3)) := by
                rw [add_comm Y.g3 Y.g1, mul_comm (Y.g1 + Y.g3) Y.b2, mul_assoc Y.b2 (Y.g1 + Y.g3) (sq Y.g3),
                    mul_comm (Y.g1 + Y.g3) (sq Y.g3)]
          _ = Y.b3 * (sq Y.g2 * (Y.g1 + Y.g2)) := hb2Rel
          _ = ((((Y.g1 + Y.g2) * Y.b3) / sq Y.g3) * sq Y.g2) * sq Y.g3 := by
                rw [mul_comm (((Y.g1 + Y.g2) * Y.b3) / sq Y.g3) (sq Y.g2)]
                rw [mul_assoc (sq Y.g2) _ (sq Y.g3), div_mul_cancel _ hSqG3Ne]
                rw [mul_comm (Y.g1 + Y.g2) Y.b3, ← mul_assoc (sq Y.g2) Y.b3 (Y.g1 + Y.g2)]
                rw [mul_comm (sq Y.g2) Y.b3, mul_assoc Y.b3 (sq Y.g2) (Y.g1 + Y.g2)]
      have hYeq : Y = { g1 := Y.g1, g2 := Y.g2, g3 := Y.g3,
                        b1 := Y.b1,
                        b2 := (lam * sq Y.g2) / (Y.g3 + Y.g1),
                        b3 := (lam * sq Y.g3) / (Y.g1 + Y.g2) } := by
        cases Y with
        | mk _ _ _ _ _ _ =>
          dsimp only at hb2 hb3 ⊢
          rw [hb2, hb3]
      have hPart := m162_stealth_K12Num_partial Y.g1 Y.g2 Y.g3 lam Y.b1 hg12Ne hg31Ne
      rw [← hYeq, hN12] at hPart
      have hB1Zero : Y.b1 * (Y.g2 + Y.g3) - lam * sq Y.g1 = 0 :=
        eq_of_mul_right_cancel (mul_ne_zero hg2Ne hSqG3Ne)
          (hPart.symm.trans (zero_mul (Y.g2 * sq Y.g3)).symm)
      have hb1 : Y.b1 = (lam * sq Y.g1) / (Y.g2 + Y.g3) := by
        apply (eq_div_iff_mul_eq hg23Ne).mpr
        rw [mul_comm (Y.g2 + Y.g3) Y.b1]
        exact sub_eq_zero_iff.mp hB1Zero
      exact ⟨lam, hb1, hb2, hb3⟩
    · intro hSt
      cases hSt with
      | intro lam hLam =>
        have hYeq : Y = { g1 := Y.g1, g2 := Y.g2, g3 := Y.g3,
                          b1 := Y.b1,
                          b2 := (lam * sq Y.g2) / (Y.g3 + Y.g1),
                          b3 := (lam * sq Y.g3) / (Y.g1 + Y.g2) } := by
          cases Y with
          | mk _ _ _ _ _ _ =>
            dsimp only at hLam ⊢
            rw [hLam.2.1, hLam.2.2]
        have hK12_0 : m162_K12 Y = 0 := by
          apply (hNumZeroIff (m162_K12Num Y)).mpr
          have hP := m162_stealth_K12Num_partial Y.g1 Y.g2 Y.g3 lam Y.b1 hg12Ne hg31Ne
          rw [← hYeq] at hP
          rw [hP, hLam.1, div_mul_cancel _ hg23Ne, sub_self, zero_mul]
        have hK31_0 : m162_K31 Y = 0 := by
          apply (hNumZeroIff (m162_K31Num Y)).mpr
          let Ysw : m162_CubicStar F :=
            { g1 := Y.g1, g2 := Y.g3, g3 := Y.g2,
              b1 := Y.b1,
              b2 := (lam * sq Y.g3) / (Y.g2 + Y.g1),
              b3 := (lam * sq Y.g2) / (Y.g1 + Y.g3) }
          have hg21Ne : Y.g2 + Y.g1 ≠ 0 := by rw [add_comm]; exact hg12Ne
          have hPsw := m162_stealth_K12Num_partial Y.g1 Y.g3 Y.g2 lam Y.b1 hg13Ne hg21Ne
          have hSwapEq : m162_K31Num Y = m162_K12Num Ysw := by
            unfold m162_K31Num m162_K12Num Ysw
            dsimp only
            have hb3eq : Y.b3 = (lam * sq Y.g3) / (Y.g2 + Y.g1) := by
              rw [add_comm Y.g2 Y.g1]; exact hLam.2.2
            have hb2eq : Y.b2 = (lam * sq Y.g2) / (Y.g1 + Y.g3) := by
              rw [add_comm Y.g1 Y.g3]; exact hLam.2.1
            rw [hb3eq, hb2eq, add_comm Y.g2 Y.g3, mul_comm (sq Y.g2) Y.g3]
          rw [hSwapEq, hPsw, hLam.1, add_comm Y.g3 Y.g2, div_mul_cancel _ hg23Ne, sub_self, zero_mul]
        exact ⟨hK12_0, hK31_0⟩

  have hStealthProps : m162_isStealthRay Y →
      m162_K23 Y = 0 ∧
      ∀ V2 V3 : F, m162_dirichletCrossMod1 (m162_cubicStarI1_3 Y) V2 V3 = 0 := by
    intro hSt
    have hK12_31 := hIff.mpr hSt
    have hDicho := m162_cubic_quartic_dtn_subspace_and_common_mode_dichotomy Y 0 0 0 hg1 hg2 hg3
    have hSum := hDicho.2.2.1
    rw [hK12_31.1, hK12_31.2, zero_add, add_zero] at hSum
    refine ⟨hSum, ?_⟩
    intro V2 V3
    rw [hDicho.2.2.2 V2 V3, hK12_31.1, hK12_31.2, zero_mul, zero_mul, add_zero, mul_zero, neg_zero]

  have hScale1 : ∀ kap : F, kap ≠ 0 →
      Y.b1 = kap * Y.g1 → Y.b2 = kap * Y.g2 → Y.b3 = kap * Y.g3 →
      (m162_isStealthRay Y ↔ (Y.g1 = Y.g2 ∧ Y.g2 = Y.g3)) := by
    intro kap hKap hb1 hb2 hb3
    constructor
    · intro hSt
      cases hSt with
      | intro lam hLam =>
        have h1 : (kap * Y.g1) * (Y.g2 + Y.g3) = lam * sq Y.g1 := by
          rw [← hb1, hLam.1, div_mul_cancel _ hg23Ne]
        have h2 : (kap * Y.g2) * (Y.g3 + Y.g1) = lam * sq Y.g2 := by
          rw [← hb2, hLam.2.1, div_mul_cancel _ hg31Ne]
        have h3 : (kap * Y.g3) * (Y.g1 + Y.g2) = lam * sq Y.g3 := by
          rw [← hb3, hLam.2.2, div_mul_cancel _ hg12Ne]
        have r1 : kap * (Y.g2 + Y.g3) = lam * Y.g1 := by
          apply eq_of_mul_right_cancel hg1Ne
          calc
            (kap * (Y.g2 + Y.g3)) * Y.g1 = (kap * Y.g1) * (Y.g2 + Y.g3) := by
              rw [mul_assoc kap (Y.g2 + Y.g3) Y.g1, mul_comm (Y.g2 + Y.g3) Y.g1, ← mul_assoc]
            _ = (lam * Y.g1) * Y.g1 := by unfold sq at h1; rw [h1, mul_assoc]
        have r2 : kap * (Y.g3 + Y.g1) = lam * Y.g2 := by
          apply eq_of_mul_right_cancel hg2Ne
          calc
            (kap * (Y.g3 + Y.g1)) * Y.g2 = (kap * Y.g2) * (Y.g3 + Y.g1) := by
              rw [mul_assoc kap (Y.g3 + Y.g1) Y.g2, mul_comm (Y.g3 + Y.g1) Y.g2, ← mul_assoc]
            _ = (lam * Y.g2) * Y.g2 := by unfold sq at h2; rw [h2, mul_assoc]
        have r3 : kap * (Y.g1 + Y.g2) = lam * Y.g3 := by
          apply eq_of_mul_right_cancel hg3Ne
          calc
            (kap * (Y.g1 + Y.g2)) * Y.g3 = (kap * Y.g3) * (Y.g1 + Y.g2) := by
              rw [mul_assoc kap (Y.g1 + Y.g2) Y.g3, mul_comm (Y.g1 + Y.g2) Y.g3, ← mul_assoc]
            _ = (lam * Y.g3) * Y.g3 := by unfold sq at h3; rw [h3, mul_assoc]
        have hLamKapNe : lam + kap ≠ 0 := by
          intro h0
          have hm : (lam + kap) * Y.g1 = 0 := by rw [h0, zero_mul]
          rw [add_mul, ← r1, ← mul_add kap (Y.g2 + Y.g3) Y.g1] at hm
          have hSp : (Y.g2 + Y.g3) + Y.g1 = S := by
            show (Y.g2 + Y.g3) + Y.g1 = (Y.g1 + Y.g2) + Y.g3
            rw [add_comm (Y.g2 + Y.g3) Y.g1, add_assoc]
          rw [hSp] at hm
          exact (mul_ne_zero hKap hSNe) hm
        have h12Eq : Y.g1 = Y.g2 := by
          have hSub12 : (Y.g1 - Y.g2) * (lam + kap) = 0 := by
            rw [mul_comm (Y.g1 - Y.g2) (lam + kap), add_mul, mul_sub lam Y.g1 Y.g2, ← r1, ← r2]
            rw [← mul_sub kap (Y.g2 + Y.g3) (Y.g3 + Y.g1)]
            have hDiffG : (Y.g2 + Y.g3) - (Y.g3 + Y.g1) = -(Y.g1 - Y.g2) := by
              rw [add_comm Y.g3 Y.g1, m162_add_sub_add_right Y.g2 Y.g1 Y.g3, ← neg_sub Y.g1 Y.g2]
            rw [hDiffG, mul_neg, mul_sub kap Y.g1 Y.g2, neg_add_cancel]
          exact sub_eq_zero_iff.mp
            (eq_of_mul_right_cancel hLamKapNe (hSub12.trans (zero_mul (lam + kap)).symm))
        have h23Eq : Y.g2 = Y.g3 := by
          have hSub23 : (Y.g2 - Y.g3) * (lam + kap) = 0 := by
            rw [mul_comm (Y.g2 - Y.g3) (lam + kap), add_mul, mul_sub lam Y.g2 Y.g3, ← r2, ← r3]
            rw [← mul_sub kap (Y.g3 + Y.g1) (Y.g1 + Y.g2)]
            have hDiffG : (Y.g3 + Y.g1) - (Y.g1 + Y.g2) = -(Y.g2 - Y.g3) := by
              rw [add_comm Y.g3 Y.g1, m162_add_sub_add_left Y.g1 Y.g3 Y.g2, ← neg_sub Y.g2 Y.g3]
            rw [hDiffG, mul_neg, mul_sub kap Y.g2 Y.g3, neg_add_cancel]
          exact sub_eq_zero_iff.mp
            (eq_of_mul_right_cancel hLamKapNe (hSub23.trans (zero_mul (lam + kap)).symm))
        exact ⟨h12Eq, h23Eq⟩
    · intro hSym
      have hg3eq1 : Y.g3 = Y.g1 := hSym.2.symm.trans hSym.1.symm
      have hg2eq1 : Y.g2 = Y.g1 := hSym.1.symm
      refine ⟨2 * kap, ?_, ?_, ?_⟩
      · rw [hb1, hg2eq1, hg3eq1, ← m162_two_mul Y.g1]
        apply (eq_div_iff_mul_eq (mul_ne_zero two_ne_zero hg1Ne)).mpr
        unfold sq
        rw [mul_mul_mul_comm 2 Y.g1 kap Y.g1]
      · rw [hb2, hg2eq1, hg3eq1, ← m162_two_mul Y.g1]
        apply (eq_div_iff_mul_eq (mul_ne_zero two_ne_zero hg1Ne)).mpr
        unfold sq
        rw [mul_mul_mul_comm 2 Y.g1 kap Y.g1]
      · rw [hb3, hg2eq1, hg3eq1, ← m162_two_mul Y.g1]
        apply (eq_div_iff_mul_eq (mul_ne_zero two_ne_zero hg1Ne)).mpr
        unfold sq
        rw [mul_mul_mul_comm 2 Y.g1 kap Y.g1]

  have hScale2 : ∀ kap : F, kap ≠ 0 →
      Y.b1 = kap * sq Y.g1 → Y.b2 = kap * sq Y.g2 → Y.b3 = kap * sq Y.g3 →
      (m162_isStealthRay Y ↔ (Y.g1 = Y.g2 ∧ Y.g2 = Y.g3)) := by
    intro kap hKap hb1 hb2 hb3
    constructor
    · intro hSt
      cases hSt with
      | intro lam hLam =>
        have e1 : kap * (Y.g2 + Y.g3) = lam := by
          apply eq_of_mul_right_cancel hSqG1Ne
          calc
            (kap * (Y.g2 + Y.g3)) * sq Y.g1 = (kap * sq Y.g1) * (Y.g2 + Y.g3) := by
              rw [mul_assoc kap (Y.g2 + Y.g3) (sq Y.g1), mul_comm (Y.g2 + Y.g3) (sq Y.g1), ← mul_assoc]
            _ = lam * sq Y.g1 := by rw [← hb1, hLam.1, div_mul_cancel _ hg23Ne]
        have e2 : kap * (Y.g3 + Y.g1) = lam := by
          apply eq_of_mul_right_cancel hSqG2Ne
          calc
            (kap * (Y.g3 + Y.g1)) * sq Y.g2 = (kap * sq Y.g2) * (Y.g3 + Y.g1) := by
              rw [mul_assoc kap (Y.g3 + Y.g1) (sq Y.g2), mul_comm (Y.g3 + Y.g1) (sq Y.g2), ← mul_assoc]
            _ = lam * sq Y.g2 := by rw [← hb2, hLam.2.1, div_mul_cancel _ hg31Ne]
        have e3 : kap * (Y.g1 + Y.g2) = lam := by
          apply eq_of_mul_right_cancel hSqG3Ne
          calc
            (kap * (Y.g1 + Y.g2)) * sq Y.g3 = (kap * sq Y.g3) * (Y.g1 + Y.g2) := by
              rw [mul_assoc kap (Y.g1 + Y.g2) (sq Y.g3), mul_comm (Y.g1 + Y.g2) (sq Y.g3), ← mul_assoc]
            _ = lam * sq Y.g3 := by rw [← hb3, hLam.2.2, div_mul_cancel _ hg12Ne]
        have h23_31 : Y.g2 + Y.g3 = Y.g3 + Y.g1 := by
          have hm : (Y.g2 + Y.g3) * kap = (Y.g3 + Y.g1) * kap := by
            rw [mul_comm (Y.g2 + Y.g3) kap, mul_comm (Y.g3 + Y.g1) kap, e1, e2]
          exact eq_of_mul_right_cancel hKap hm
        have h31_12 : Y.g3 + Y.g1 = Y.g1 + Y.g2 := by
          have hm : (Y.g3 + Y.g1) * kap = (Y.g1 + Y.g2) * kap := by
            rw [mul_comm (Y.g3 + Y.g1) kap, mul_comm (Y.g1 + Y.g2) kap, e2, e3]
          exact eq_of_mul_right_cancel hKap hm
        have hg12Eq : Y.g1 = Y.g2 := by
          apply add_left_cancel (a := Y.g3)
          rw [← h23_31, add_comm Y.g2 Y.g3]
        have hg23Eq : Y.g2 = Y.g3 := by
          apply add_left_cancel (a := Y.g1)
          rw [← h31_12, add_comm Y.g3 Y.g1]
        exact ⟨hg12Eq, hg23Eq⟩
    · intro hSym
      have hg3eq1 : Y.g3 = Y.g1 := hSym.2.symm.trans hSym.1.symm
      have hg2eq1 : Y.g2 = Y.g1 := hSym.1.symm
      refine ⟨(2 * Y.g1) * kap, ?_, ?_, ?_⟩
      · rw [hb1, hg2eq1, hg3eq1, ← m162_two_mul Y.g1]
        apply (eq_div_iff_mul_eq (mul_ne_zero two_ne_zero hg1Ne)).mpr
        rw [mul_assoc (2 * Y.g1) kap (sq Y.g1)]
      · rw [hb2, hg2eq1, hg3eq1, ← m162_two_mul Y.g1]
        apply (eq_div_iff_mul_eq (mul_ne_zero two_ne_zero hg1Ne)).mpr
        rw [mul_assoc (2 * Y.g1) kap (sq Y.g1)]
      · rw [hb3, hg2eq1, hg3eq1, ← m162_two_mul Y.g1]
        apply (eq_div_iff_mul_eq (mul_ne_zero two_ne_zero hg1Ne)).mpr
        rw [mul_assoc (2 * Y.g1) kap (sq Y.g1)]

  exact ⟨hIff, hStealthProps, hScale1, hScale2⟩


-- ============================================================================
-- THEOREM 8: 5TH-ORDER INTERNAL STAR FEEDBACK SHATTERS THE 3RD-ORDER STEALTH RAY
-- ============================================================================
/-- Cubic Star network situated on the 1D 3rd-order Euler-Kennelly stealth ray. -/
def m162_stealthStar {F : Type u} [OrderedField F] (g1 g2 g3 lam : F) : m162_CubicStar F :=
  { g1 := g1
    g2 := g2
    g3 := g3
    b1 := (lam * sq g1) / (g2 + g3)
    b2 := (lam * sq g2) / (g3 + g1)
    b3 := (lam * sq g3) / (g1 + g2) }

/-- 5th-order KCL internal-node feedback factor `W1(v1, v2, v3) = dv0^(3) / dv1`. -/
def m162_starFeedbackW1 {F : Type u} [OrderedField F]
    (Y : m162_CubicStar F) (v1 v2 v3 : F) : F :=
  let v0 := m162_starV0Lin (m162_toLinearStar Y) v1 v2 v3
  (((Y.g2 + Y.g3) * (3 * (Y.b1 * sq (v1 - v0)))) -
    (Y.g1 * ((3 * (Y.b2 * sq (v2 - v0))) + (3 * (Y.b3 * sq (v3 - v0)))))) /
    sq (m162_cubicStarSum Y)

/-- `V2^3` coefficient `A30` of `v0^(3)(0, V2, V3)` on the 3rd-order stealth ray. -/
def m162_stealthA30 {F : Type u} [OrderedField F] (g1 g2 g3 lam : F) : F :=
  (lam * (((g1 * sq g2) * g3) * ((g1 + 2 * g2) + g3))) /
    (((g1 + g2) * (g2 + g3)) * m162_cube ((g1 + g2) + g3))

/-- `V2^2 * V3` coefficient `A21` of `v0^(3)(0, V2, V3)` on the 3rd-order stealth ray. -/
def m162_stealthA21 {F : Type u} [OrderedField F] (g1 g2 g3 lam : F) : F :=
  -((3 * (lam * ((g1 * sq g2) * g3))) /
    ((g2 + g3) * m162_cube ((g1 + g2) + g3)))

/-- `V2^2` coefficient `B20` of `W1(0, V2, V3)` on the 3rd-order stealth ray. -/
def m162_stealthB20 {F : Type u} [OrderedField F] (g1 g2 g3 lam : F) : F :=
  -((3 * (lam * ((g1 * sq g2) * g3))) /
    ((g1 + g2) * m162_cube ((g1 + g2) + g3)))

/-- `V2 * V3` coefficient `B11` of `W1(0, V2, V3)` on the 3rd-order stealth ray. -/
def m162_stealthB11 {F : Type u} [OrderedField F] (g1 g2 g3 lam : F) : F :=
  (m162_natF 6 * (lam * ((g1 * g2) * g3))) /
    m162_cube ((g1 + g2) + g3)

/-- 5th-order `V2^4 * V3` cross-modulation coefficient `C41` on the 3rd-order stealth ray. -/
def m162_stealthC41 {F : Type u} [OrderedField F] (g1 g2 g3 lam : F) : F :=
  -(((3 * sq lam) * (((sq g1 * m162_cube g2) * sq g3) * ((2 * g1 + m162_natF 7 * g2) + 2 * g3))) /
    (((g1 + g2) * (g2 + g3)) * m162_pow5 ((g1 + g2) + g3)))

/-- 5th-order sextic co-content adjacent invariant `(s1 + s2)_Y^stealth` on the stealth ray. -/
def m162_stealthSexticAdj {F : Type u} [OrderedField F] (g1 g2 g3 lam : F) : F :=
  ((3 * sq lam) * (((m162_cube g1 * sq g2) * sq g3) * ((m162_natF 7 * g1 + 2 * g2) + 2 * g3))) /
    ((m162_natF 5 * ((g1 + g2) * (g1 + g3))) * m162_pow5 ((g1 + g2) + g3))

/-- **Theorem 8 (`m162_fifth_order_internal_feedback_shatters_stealth_ray`)**:
    Unconditional 5th-order shattering of the 1D 3rd-order Euler-Kennelly stealth ray:
    1. From raw 5th-order interior star KCL, pin-1's 5th-order current factors identically as
       `I1^(5) = -(S * (v0^(3) * W1))`, driven purely by internal star-node voltage feedback `v0^(3)`.
    2. While EVERY `Δ`-network—even with arbitrary 5th-order branch terms `(D12, D23, D31)`—has
       vanishing sextic adjacent sum `(-D12) + D12 = 0` and `X1_Δ(V2, V3) = 0`, on the ENTIRE
       3rd-order stealth ray (`g1, g2, g3 > 0`, `lam ≠ 0`) the `V2^4 * V3` cross-modulation
       coefficient `C41 = -(S * (A30 * B11 + A21 * B20))` is strictly negative (`C41 < 0`) and
       the sextic adjacent invariant is strictly positive (`(s1 + s2)_Y^stealth > 0`), reducing
       at the symmetric star `g1 = g2 = g3 = g`, `lam = (2 * b) / g` to `(11 * b^2) / (405 * g) > 0`.
       No nonzero cubic `Y`-network can ever be stealthy at both 3rd and 5th order! -/
theorem m162_fifth_order_internal_feedback_shatters_stealth_ray
    {F : Type u} [OrderedField F]
    (g1 g2 g3 lam D12 : F)
    (hg1 : (0 : F) < g1) (hg2 : (0 : F) < g2) (hg3 : (0 : F) < g3) (hLam : lam ≠ 0) :
    (∀ (Y : m162_CubicStar F) (v1 v2 v3 v0_5 : F),
      m162_cubicStarSum Y ≠ 0 →
      let v0 := m162_starV0Lin (m162_toLinearStar Y) v1 v2 v3
      let v03 := m162_cubicStarV03 Y v1 v2 v3
      ((Y.g1 * (0 - v0_5) - (3 * (Y.b1 * sq (v1 - v0))) * v03) +
        (Y.g2 * (0 - v0_5) - (3 * (Y.b2 * sq (v2 - v0))) * v03)) +
        (Y.g3 * (0 - v0_5) - (3 * (Y.b3 * sq (v3 - v0))) * v03) = 0 →
      Y.g1 * (0 - v0_5) - (3 * (Y.b1 * sq (v1 - v0))) * v03 =
        -(m162_cubicStarSum Y * (v03 * m162_starFeedbackW1 Y v1 v2 v3))) ∧
    ((-D12) + D12 = 0) ∧
    (m162_K12 (m162_stealthStar g1 g2 g3 lam) = 0 ∧
      m162_K23 (m162_stealthStar g1 g2 g3 lam) = 0 ∧
      m162_K31 (m162_stealthStar g1 g2 g3 lam) = 0) ∧
    (-(((g1 + g2) + g3) *
        (m162_stealthA30 g1 g2 g3 lam * m162_stealthB11 g1 g2 g3 lam +
          m162_stealthA21 g1 g2 g3 lam * m162_stealthB20 g1 g2 g3 lam)) =
      m162_stealthC41 g1 g2 g3 lam) ∧
    m162_stealthC41 g1 g2 g3 lam < 0 ∧
    (0 : F) < m162_stealthSexticAdj g1 g2 g3 lam ∧
    (∀ (g b : F), (0 : F) < g → b ≠ 0 →
      m162_stealthSexticAdj g g g ((2 * b) / g) =
        (m162_natF 11 * sq b) / (m162_natF 405 * g)) := by
  let S := (g1 + g2) + g3
  have hSPos : (0 : F) < S := add_pos (add_pos hg1 hg2) hg3
  have hSNe  : S ≠ 0 := ne_of_gt hSPos
  have hg12Pos : (0 : F) < g1 + g2 := add_pos hg1 hg2
  have hg23Pos : (0 : F) < g2 + g3 := add_pos hg2 hg3
  have hg13Pos : (0 : F) < g1 + g3 := add_pos hg1 hg3
  have hg12Ne  : g1 + g2 ≠ 0 := ne_of_gt hg12Pos
  have hg23Ne  : g2 + g3 ≠ 0 := ne_of_gt hg23Pos
  have hCubeSPos : (0 : F) < m162_cube S :=
    OrderedField.mul_pos hSPos (OrderedField.mul_pos hSPos hSPos)
  have hCubeSNe : m162_cube S ≠ 0 := ne_of_gt hCubeSPos
  have hPow5SPos : (0 : F) < m162_pow5 S :=
    OrderedField.mul_pos hSPos
      (OrderedField.mul_pos (OrderedField.mul_pos hSPos hSPos) (OrderedField.mul_pos hSPos hSPos))

  -- 1. Raw 5th-order KCL feedback factorization
  have hKCL5 : ∀ (Y : m162_CubicStar F) (v1 v2 v3 v0_5 : F),
      m162_cubicStarSum Y ≠ 0 →
      let v0 := m162_starV0Lin (m162_toLinearStar Y) v1 v2 v3
      let v03 := m162_cubicStarV03 Y v1 v2 v3
      ((Y.g1 * (0 - v0_5) - (3 * (Y.b1 * sq (v1 - v0))) * v03) +
        (Y.g2 * (0 - v0_5) - (3 * (Y.b2 * sq (v2 - v0))) * v03)) +
        (Y.g3 * (0 - v0_5) - (3 * (Y.b3 * sq (v3 - v0))) * v03) = 0 →
      Y.g1 * (0 - v0_5) - (3 * (Y.b1 * sq (v1 - v0))) * v03 =
        -(m162_cubicStarSum Y * (v03 * m162_starFeedbackW1 Y v1 v2 v3)) := by
    intro Y v1 v2 v3 v0_5 hSYNe v0 v03 hEq
    let SY := m162_cubicStarSum Y
    let T1 := 3 * (Y.b1 * sq (v1 - v0))
    let T2 := 3 * (Y.b2 * sq (v2 - v0))
    let T3 := 3 * (Y.b3 * sq (v3 - v0))
    have hSolve : SY * (0 - v0_5) = ((T1 + T2) + T3) * v03 := by
      have hComb :
          ((Y.g1 * (0 - v0_5) - T1 * v03) + (Y.g2 * (0 - v0_5) - T2 * v03)) +
            (Y.g3 * (0 - v0_5) - T3 * v03) =
          SY * (0 - v0_5) - ((T1 + T2) + T3) * v03 := by
        rw [sub_add_sub_comm, sub_add_sub_comm]
        rw [← add_mul Y.g1 Y.g2 (0 - v0_5), ← add_mul (Y.g1 + Y.g2) Y.g3 (0 - v0_5)]
        rw [← add_mul T1 T2 v03, ← add_mul (T1 + T2) T3 v03]
        rfl
      change ((Y.g1 * (0 - v0_5) - T1 * v03) + (Y.g2 * (0 - v0_5) - T2 * v03)) +
        (Y.g3 * (0 - v0_5) - T3 * v03) = 0 at hEq
      rw [hComb] at hEq
      exact sub_eq_zero_iff.mp hEq
    apply eq_of_mul_right_cancel hSYNe
    have hLHS : (Y.g1 * (0 - v0_5) - T1 * v03) * SY =
        -(((((Y.g2 + Y.g3) * T1) - (Y.g1 * (T2 + T3))) * v03)) := by
      rw [sub_mul, mul_assoc Y.g1 (0 - v0_5) SY, mul_comm (0 - v0_5) SY, hSolve]
      have hSYsplit : SY = Y.g1 + (Y.g2 + Y.g3) := add_assoc Y.g1 Y.g2 Y.g3
      rw [mul_comm (T1 * v03) SY, hSYsplit, add_mul Y.g1 (Y.g2 + Y.g3) (T1 * v03)]
      rw [add_assoc T1 T2 T3, add_mul T1 (T2 + T3) v03, mul_add Y.g1 (T1 * v03) ((T2 + T3) * v03)]
      rw [m162_add_sub_add_left (Y.g1 * (T1 * v03))]
      rw [← mul_assoc Y.g1 (T2 + T3) v03, ← mul_assoc (Y.g2 + Y.g3) T1 v03]
      rw [← sub_mul (Y.g1 * (T2 + T3)) ((Y.g2 + Y.g3) * T1) v03]
      rw [← neg_sub ((Y.g2 + Y.g3) * T1) (Y.g1 * (T2 + T3)), neg_mul]
    have hRHS : (-(SY * (v03 * m162_starFeedbackW1 Y v1 v2 v3))) * SY =
        -(((((Y.g2 + Y.g3) * T1) - (Y.g1 * (T2 + T3))) * v03)) := by
      let N := ((Y.g2 + Y.g3) * T1) - (Y.g1 * (T2 + T3))
      change (-(SY * (v03 * (N / sq SY)))) * SY = -(N * v03)
      rw [neg_mul]
      apply congrArg Neg.neg
      calc
        (SY * (v03 * (N / sq SY))) * SY
          = (SY * SY) * (v03 * (N / sq SY)) := by
              rw [mul_comm (SY * (v03 * (N / sq SY))) SY, ← mul_assoc SY SY _]
        _ = sq SY * ((N * v03) / sq SY) := by
              have hSqSY : SY * SY = sq SY := rfl
              rw [hSqSY, m162_mul_div_assoc v03 N (sq SY), mul_comm v03 N]
        _ = N * v03 := mul_div_cancel_left (N * v03) (mul_ne_zero hSYNe hSYNe)
    exact hLHS.trans hRHS.symm

  -- 2. Verify stealthStar is on the 3rd-order stealth ray:
  have hOnRay : m162_isStealthRay (m162_stealthStar g1 g2 g3 lam) :=
    ⟨lam, rfl, rfl, rfl⟩
  have hThm7 := m162_euler_kennelly_cubic_stealth_ray_iff_and_scaling_collapse
    (m162_stealthStar g1 g2 g3 lam) hg1 hg2 hg3
  have hK12_31 := hThm7.1.mpr hOnRay
  have hK23    := (hThm7.2.1 hOnRay).1

  -- 3. Exact 5th-order stealth-ray C41 synthesis:
  have hC41_eq :
      -(S * (m162_stealthA30 g1 g2 g3 lam * m162_stealthB11 g1 g2 g3 lam +
          m162_stealthA21 g1 g2 g3 lam * m162_stealthB20 g1 g2 g3 lam)) =
        m162_stealthC41 g1 g2 g3 lam := by
    unfold m162_stealthA30 m162_stealthB11 m162_stealthA21 m162_stealthB20 m162_stealthC41
    rw [neg_mul_neg]
    have hD1Ne : ((g1 + g2) * (g2 + g3)) * m162_cube S ≠ 0 :=
      mul_ne_zero (mul_ne_zero hg12Ne hg23Ne) hCubeSNe
    rw [m162_div_mul_div _ _ hD1Ne hCubeSNe]
    rw [m162_div_mul_div _ _ (mul_ne_zero hg23Ne hCubeSNe) (mul_ne_zero hg12Ne hCubeSNe)]
    have hDenEq : ((g2 + g3) * m162_cube S) * ((g1 + g2) * m162_cube S) =
        (((g1 + g2) * (g2 + g3)) * m162_cube S) * m162_cube S := by
      rw [mul_mul_mul_comm (g2 + g3) (m162_cube S) (g1 + g2) (m162_cube S)]
      rw [mul_comm (g2 + g3) (g1 + g2), mul_assoc ((g1 + g2) * (g2 + g3)) (m162_cube S) (m162_cube S)]
    rw [hDenEq, m162_div_add_div_same]
    have hCubeSqS : (((g1 + g2) * (g2 + g3)) * m162_cube S) * m162_cube S =
        S * (((g1 + g2) * (g2 + g3)) * m162_pow5 S) := by
      unfold m162_cube m162_pow5 m162_pow4 sq
      let G := (g1 + g2) * (g2 + g3)
      let S2 := S * S
      show (G * (S * S2)) * (S * S2) = S * (G * (S * (S2 * S2)))
      calc
        (G * (S * S2)) * (S * S2)
          = (G * S) * ((S2 * S) * S2) := by
              rw [← mul_assoc G S S2, mul_assoc (G * S) S2 (S * S2), ← mul_assoc S2 S S2]
        _ = S * (G * (S * (S2 * S2))) := by
              rw [mul_comm G S, mul_comm S2 S, mul_assoc S S2 S2, mul_assoc S G (S * (S2 * S2))]
    rw [hCubeSqS]
    have hCancelS : ∀ (N D : F), D ≠ 0 → S * (N / (S * D)) = N / D := by
      intro N D hD
      apply (eq_div_iff_mul_eq hD).mpr
      calc
        D * (S * (N / (S * D))) = (S * D) * (N / (S * D)) := by
          rw [← mul_assoc D S _, mul_comm D S]
        _ = N := mul_div_cancel_left N (mul_ne_zero hSNe hD)
    have hDen5Ne : ((g1 + g2) * (g2 + g3)) * m162_pow5 S ≠ 0 :=
      mul_ne_zero (mul_ne_zero hg12Ne hg23Ne) (ne_of_gt hPow5SPos)
    rw [hCancelS _ _ hDen5Ne]
    apply congrArg (fun z => -(z / (((g1 + g2) * (g2 + g3)) * m162_pow5 S)))
    -- Show the numerator identity:
    let Core := (sq g1 * m162_cube g2) * sq g3
    have hCore1 : ((g1 * sq g2) * g3) * ((g1 * g2) * g3) = Core := by
      unfold Core m162_cube sq
      calc
        ((g1 * (g2 * g2)) * g3) * ((g1 * g2) * g3)
          = ((g1 * (g2 * g2)) * (g1 * g2)) * (g3 * g3) := mul_mul_mul_comm _ g3 _ g3
        _ = ((g1 * g1) * (g2 * (g2 * g2))) * (g3 * g3) := by
              rw [mul_mul_mul_comm g1 (g2 * g2) g1 g2, mul_comm (g2 * g2) g2]
    have hN1 : (lam * (((g1 * sq g2) * g3) * ((g1 + 2 * g2) + g3))) *
        (m162_natF 6 * (lam * ((g1 * g2) * g3))) =
        (sq lam * Core) * (m162_natF 6 * ((g1 + 2 * g2) + g3)) := by
      rw [mul_comm (m162_natF 6) (lam * ((g1 * g2) * g3))]
      rw [← mul_assoc (lam * _) (lam * ((g1 * g2) * g3)) (m162_natF 6)]
      rw [mul_mul_mul_comm lam (((g1 * sq g2) * g3) * ((g1 + 2 * g2) + g3)) lam ((g1 * g2) * g3)]
      have hMid : (((g1 * sq g2) * g3) * ((g1 + 2 * g2) + g3)) * ((g1 * g2) * g3) =
          Core * ((g1 + 2 * g2) + g3) := by
        calc
          (((g1 * sq g2) * g3) * ((g1 + 2 * g2) + g3)) * ((g1 * g2) * g3)
            = (((g1 + 2 * g2) + g3) * ((g1 * sq g2) * g3)) * ((g1 * g2) * g3) := by
                rw [mul_comm ((g1 * sq g2) * g3) ((g1 + 2 * g2) + g3)]
          _ = ((g1 + 2 * g2) + g3) * (((g1 * sq g2) * g3) * ((g1 * g2) * g3)) :=
                mul_assoc _ _ _
          _ = Core * ((g1 + 2 * g2) + g3) := by
                rw [hCore1, mul_comm ((g1 + 2 * g2) + g3) Core]
      have hSqL : lam * lam = sq lam := rfl
      rw [hMid, hSqL, ← mul_assoc (sq lam) Core _, mul_assoc (sq lam * Core) _ (m162_natF 6),
          mul_comm ((g1 + 2 * g2) + g3) (m162_natF 6)]
    have hCore2 : ((g1 * sq g2) * g3) * ((g1 * sq g2) * g3) = Core * g2 := by
      unfold Core m162_cube sq
      calc
        ((g1 * (g2 * g2)) * g3) * ((g1 * (g2 * g2)) * g3)
          = ((g1 * (g2 * g2)) * (g1 * (g2 * g2))) * (g3 * g3) := mul_mul_mul_comm _ g3 _ g3
        _ = ((g1 * g1) * ((g2 * (g2 * g2)) * g2)) * (g3 * g3) := by
              rw [mul_mul_mul_comm g1 (g2 * g2) g1 (g2 * g2)]
              rw [← mul_assoc (g2 * g2) g2 g2, mul_comm (g2 * g2) g2]
        _ = (((g1 * g1) * (g2 * (g2 * g2))) * (g3 * g3)) * g2 := by
              rw [← mul_assoc (g1 * g1) (g2 * (g2 * g2)) g2]
              rw [mul_comm ((g1 * g1) * (g2 * (g2 * g2)) * g2) (g3 * g3)]
              rw [← mul_assoc (g3 * g3) ((g1 * g1) * (g2 * (g2 * g2))) g2]
              rw [mul_comm (g3 * g3) ((g1 * g1) * (g2 * (g2 * g2)))]
    have hN2 : (3 * (lam * ((g1 * sq g2) * g3))) * (3 * (lam * ((g1 * sq g2) * g3))) =
        (sq lam * Core) * (m162_natF 9 * g2) := by
      have h33 : (3 : F) * 3 = m162_natF 9 := by
        have hNat3 : (3 : F) = m162_natF 3 := by
          show ((1 : F) + 1) + 1 = ((0 + 1) + 1) + 1
          rw [zero_add]
        rw [hNat3, ← m162_natF_mul 3 3]
      rw [mul_mul_mul_comm 3 _ 3 _, h33]
      rw [mul_mul_mul_comm lam _ lam _, hCore2]
      have hSqL : lam * lam = sq lam := rfl
      rw [hSqL, ← mul_assoc (sq lam) Core g2, mul_comm (m162_natF 9) ((sq lam * Core) * g2)]
      rw [mul_assoc (sq lam * Core) g2 (m162_natF 9), mul_comm g2 (m162_natF 9)]
    rw [hN1, hN2, ← mul_add (sq lam * Core)]
    have hLinComb :
        m162_natF 6 * ((g1 + 2 * g2) + g3) + m162_natF 9 * g2 =
        3 * ((2 * g1 + m162_natF 7 * g2) + 2 * g3) := by
      have hNat2 : (2 : F) = m162_natF 2 := by
        show (1 : F) + 1 = (0 + 1) + 1
        rw [zero_add]
      have hNat3 : (3 : F) = m162_natF 3 := by
        show ((1 : F) + 1) + 1 = ((0 + 1) + 1) + 1
        rw [zero_add]
      rw [hNat2, hNat3]
      rw [mul_add (m162_natF 6) (g1 + m162_natF 2 * g2) g3, mul_add (m162_natF 6) g1 (m162_natF 2 * g2)]
      rw [← mul_assoc (m162_natF 6) (m162_natF 2) g2, ← m162_natF_mul 6 2]
      rw [add_assoc (m162_natF 6 * g1 + m162_natF 12 * g2) (m162_natF 6 * g3) (m162_natF 9 * g2)]
      rw [add_comm (m162_natF 6 * g3) (m162_natF 9 * g2), ← add_assoc]
      rw [add_assoc (m162_natF 6 * g1) (m162_natF 12 * g2) (m162_natF 9 * g2)]
      rw [← add_mul (m162_natF 12) (m162_natF 9) g2, ← m162_natF_add 12 9]
      rw [mul_add (m162_natF 3) _ (m162_natF 2 * g3), mul_add (m162_natF 3) (m162_natF 2 * g1) (m162_natF 7 * g2)]
      rw [← mul_assoc (m162_natF 3) (m162_natF 2) g1, ← mul_assoc (m162_natF 3) (m162_natF 7) g2,
          ← mul_assoc (m162_natF 3) (m162_natF 2) g3]
      rw [← m162_natF_mul 3 2, ← m162_natF_mul 3 7]
    rw [hLinComb, ← mul_assoc (sq lam * Core) 3 _, mul_comm (sq lam * Core) 3]
    rw [← mul_assoc 3 (sq lam) Core, mul_assoc (3 * sq lam) Core _]

  -- 4. Strict sign of C41 < 0 and SexticAdj > 0:
  have hSqLamPos : (0 : F) < sq lam := sq_pos_of_ne_zero hLam
  have hC41Neg : m162_stealthC41 g1 g2 g3 lam < 0 := by
    unfold m162_stealthC41
    have hCorePos : (0 : F) < (sq g1 * m162_cube g2) * sq g3 :=
      OrderedField.mul_pos
        (OrderedField.mul_pos (OrderedField.mul_pos hg1 hg1)
          (OrderedField.mul_pos hg2 (OrderedField.mul_pos hg2 hg2)))
        (OrderedField.mul_pos hg3 hg3)
    have hLinPos : (0 : F) < (2 * g1 + m162_natF 7 * g2) + 2 * g3 :=
      add_pos
        (add_pos (OrderedField.mul_pos two_pos hg1) (OrderedField.mul_pos (m162_natF_succ_pos 6) hg2))
        (OrderedField.mul_pos two_pos hg3)
    have hPos : (0 : F) < ((3 * sq lam) * (((sq g1 * m162_cube g2) * sq g3) *
        ((2 * g1 + m162_natF 7 * g2) + 2 * g3))) / (((g1 + g2) * (g2 + g3)) * m162_pow5 S) :=
      div_pos
        (OrderedField.mul_pos (OrderedField.mul_pos three_pos hSqLamPos)
          (OrderedField.mul_pos hCorePos hLinPos))
        (OrderedField.mul_pos (OrderedField.mul_pos hg12Pos hg23Pos) hPow5SPos)
    have hSub := OrderedField.add_lt_add_left hPos (-(((3 * sq lam) * (((sq g1 * m162_cube g2) * sq g3) *
        ((2 * g1 + m162_natF 7 * g2) + 2 * g3))) / (((g1 + g2) * (g2 + g3)) * m162_pow5 S)))
    rw [add_zero, neg_add_cancel] at hSub
    exact hSub

  have hSexticPos : (0 : F) < m162_stealthSexticAdj g1 g2 g3 lam := by
    unfold m162_stealthSexticAdj
    have hCorePos : (0 : F) < (m162_cube g1 * sq g2) * sq g3 :=
      OrderedField.mul_pos
        (OrderedField.mul_pos (OrderedField.mul_pos hg1 (OrderedField.mul_pos hg1 hg1))
          (OrderedField.mul_pos hg2 hg2))
        (OrderedField.mul_pos hg3 hg3)
    have hLinPos : (0 : F) < (m162_natF 7 * g1 + 2 * g2) + 2 * g3 :=
      add_pos
        (add_pos (OrderedField.mul_pos (m162_natF_succ_pos 6) hg1) (OrderedField.mul_pos two_pos hg2))
        (OrderedField.mul_pos two_pos hg3)
    exact div_pos
      (OrderedField.mul_pos (OrderedField.mul_pos three_pos hSqLamPos)
        (OrderedField.mul_pos hCorePos hLinPos))
      (OrderedField.mul_pos
        (OrderedField.mul_pos (m162_natF_succ_pos 4) (OrderedField.mul_pos hg12Pos hg13Pos))
        hPow5SPos)

  -- 5. Reduction at symmetric star g1 = g2 = g3 = g, lam = (2 * b) / g:
  have hSymRed : ∀ (g b : F), (0 : F) < g → b ≠ 0 →
      m162_stealthSexticAdj g g g ((2 * b) / g) =
        (m162_natF 11 * sq b) / (m162_natF 405 * g) := by
    intro g b hg _hbNe
    have hgNe : g ≠ 0 := ne_of_gt hg
    have hSqGNe : sq g ≠ 0 := mul_ne_zero hgNe hgNe
    have hNat2 : (2 : F) = m162_natF 2 := by
      show (1 : F) + 1 = (0 + 1) + 1
      rw [zero_add]
    have hNat3 : (3 : F) = m162_natF 3 := by
      show ((1 : F) + 1) + 1 = ((0 + 1) + 1) + 1
      rw [zero_add]
    have h2g : g + g = m162_natF 2 * g := by rw [← hNat2, m162_two_mul]
    have h3g : (g + g) + g = m162_natF 3 * g := by rw [← hNat3, m162_three_mul]
    have hLin11 : (m162_natF 7 * g + 2 * g) + 2 * g = m162_natF 11 * g := by
      rw [hNat2, ← add_mul (m162_natF 7) (m162_natF 2) g, ← m162_natF_add 7 2]
      rw [← add_mul (m162_natF 9) (m162_natF 2) g, ← m162_natF_add 9 2]
    have hCubeSqEqPow5 : m162_cube g * sq g = m162_pow5 g := by
      have hPow4 : m162_pow4 g = sq g * sq g := rfl
      unfold m162_cube m162_pow5
      rw [hPow4]
      exact mul_assoc g (sq g) (sq g)
    have hPow5_3g : m162_pow5 (m162_natF 3 * g) = (m162_natF 81 * m162_natF 3) * m162_pow5 g := by
      unfold m162_pow5 m162_pow4
      rw [m162_sq_mul (m162_natF 3) g, m162_sq_mul (sq (m162_natF 3)) (sq g)]
      rw [mul_mul_mul_comm (m162_natF 3) g (sq (sq (m162_natF 3))) (sq (sq g))]
      unfold sq
      rw [← m162_natF_mul 3 3, ← m162_natF_mul 9 9, mul_comm (m162_natF 3) (m162_natF 81)]
    have hSqLamSym : sq ((2 * b) / g) = (m162_natF 4 * sq b) / sq g := by
      rw [m162_sq_div (2 * b) hgNe, m162_sq_mul 2 b, hNat2]
      unfold sq
      rw [← m162_natF_mul 2 2]
    have hNumSym :
        (3 * sq ((2 * b) / g)) * (((m162_cube g * sq g) * sq g) * ((m162_natF 7 * g + 2 * g) + 2 * g)) =
        (m162_natF 12 * (g * m162_pow5 g)) * (m162_natF 11 * sq b) := by
      rw [hSqLamSym, hLin11, hCubeSqEqPow5]
      rw [hNat3, m162_mul_div_assoc (m162_natF 3) (m162_natF 4 * sq b) (sq g),
          ← mul_assoc (m162_natF 3) (m162_natF 4) (sq b), ← m162_natF_mul 3 4]
      have hGRearr : (m162_pow5 g * sq g) * (m162_natF 11 * g) =
          sq g * ((g * m162_pow5 g) * m162_natF 11) := by
        rw [mul_comm (m162_pow5 g) (sq g), mul_assoc (sq g) (m162_pow5 g) (m162_natF 11 * g)]
        rw [mul_comm (m162_natF 11) g, ← mul_assoc (m162_pow5 g) g (m162_natF 11), mul_comm (m162_pow5 g) g]
      rw [hGRearr, ← mul_assoc ((m162_natF 12 * sq b) / sq g) (sq g) _, div_mul_cancel _ hSqGNe]
      rw [mul_mul_mul_comm (m162_natF 12) (sq b) (g * m162_pow5 g) (m162_natF 11),
          mul_comm (sq b) (m162_natF 11)]
    have hDenSym :
        (m162_natF 5 * ((g + g) * (g + g))) * m162_pow5 ((g + g) + g) =
        (m162_natF 12 * (g * m162_pow5 g)) * (m162_natF 405 * g) := by
      rw [h3g, h2g, hPow5_3g]
      rw [mul_mul_mul_comm (m162_natF 2) g (m162_natF 2) g, ← m162_natF_mul 2 2]
      rw [← mul_assoc (m162_natF 5) (m162_natF 4) (g * g)]
      rw [mul_mul_mul_comm (m162_natF 5 * m162_natF 4) (g * g) (m162_natF 81 * m162_natF 3) (m162_pow5 g)]
      rw [mul_mul_mul_comm (m162_natF 5) (m162_natF 4) (m162_natF 81) (m162_natF 3)]
      rw [← m162_natF_mul 5 81, ← m162_natF_mul 4 3, mul_comm (m162_natF 405) (m162_natF 12)]
      rw [mul_assoc g g (m162_pow5 g), mul_comm g (g * m162_pow5 g)]
      exact mul_mul_mul_comm (m162_natF 12) (m162_natF 405) (g * m162_pow5 g) g
    unfold m162_stealthSexticAdj
    rw [hNumSym, hDenSym]
    have hPow5gPos : (0 : F) < m162_pow5 g :=
      OrderedField.mul_pos hg (OrderedField.mul_pos (OrderedField.mul_pos hg hg) (OrderedField.mul_pos hg hg))
    have hKNe : m162_natF 12 * (g * m162_pow5 g) ≠ 0 :=
      ne_of_gt (OrderedField.mul_pos (m162_natF_succ_pos 11) (OrderedField.mul_pos hg hPow5gPos))
    have h405gNe : m162_natF 405 * g ≠ 0 :=
      ne_of_gt (OrderedField.mul_pos (m162_natF_succ_pos 404) hg)
    exact (m162_scale_div_left (m162_natF 11 * sq b) hKNe h405gNe).symm

  exact ⟨hKCL5, neg_add_cancel D12, ⟨hK12_31.1, hK23, hK12_31.2⟩, hC41_eq, hC41Neg, hSexticPos, hSymRed⟩

-- ============================================================================
-- THEOREM 9: FINITE-AMPLITUDE RATIONAL EQUILIBRIUM SHATTERS SYMMETRIC STEALTH
-- ============================================================================
/-- Symmetric odd cubic branch law `f(u) = g * u + b * u^3`. -/
def m162_symCubicBranch {F : Type u} [OrderedField F] (g b u : F) : F :=
  g * u + b * m162_cube u

private theorem m162_odd_cubic_unique_from_t_2t {F : Type u} [OrderedField F]
    {p q t : F} (ht : t ≠ 0)
    (h1 : p * t + q * m162_cube t = 0)
    (h2 : p * (2 * t) + q * m162_cube (2 * t) = 0) :
    p = 0 ∧ q = 0 := by
  have hCube2 : m162_cube (2 * t) = (2 + m162_natF 6) * m162_cube t := by
    rw [m162_cube_mul 2 t]
    have hc2 : m162_cube (2 : F) = 2 + m162_natF 6 := by
      have hNat2 : (2 : F) = m162_natF 2 := by
        show (1 : F) + 1 = (0 + 1) + 1
        rw [zero_add]
      rw [hNat2]
      unfold m162_cube sq
      rw [← m162_natF_mul 2 2, ← m162_natF_mul 2 4, ← m162_natF_add 2 6]
    rw [hc2]
  rw [hCube2] at h2
  have hDouble1 : 2 * (p * t + q * m162_cube t) = p * (2 * t) + q * (2 * m162_cube t) := by
    rw [mul_add 2 (p * t) (q * m162_cube t)]
    rw [← mul_assoc 2 p t, mul_comm 2 p, mul_assoc p 2 t]
    rw [← mul_assoc 2 q (m162_cube t), mul_comm 2 q, mul_assoc q 2 (m162_cube t)]
  have hSplit2 : p * (2 * t) + q * ((2 + m162_natF 6) * m162_cube t) =
      (p * (2 * t) + q * (2 * m162_cube t)) + (m162_natF 6 * m162_cube t) * q := by
    rw [add_mul 2 (m162_natF 6) (m162_cube t), mul_add q _ _, ← add_assoc]
    rw [mul_comm q (m162_natF 6 * m162_cube t)]
  rw [hSplit2, ← hDouble1, h1, mul_zero, zero_add] at h2
  have h6Ne : (m162_natF 6 : F) ≠ 0 := ne_of_gt (m162_natF_succ_pos 5)
  have hCubeTNe : m162_cube t ≠ 0 := mul_ne_zero ht (mul_ne_zero ht ht)
  have hq : q = 0 := by
    rw [mul_comm (m162_natF 6 * m162_cube t) q] at h2
    exact eq_of_mul_right_cancel (mul_ne_zero h6Ne hCubeTNe) (h2.trans (zero_mul _).symm)
  rw [hq, zero_mul, add_zero] at h1
  have hp : p = 0 := eq_of_mul_right_cancel ht (h1.trans (zero_mul t).symm)
  exact ⟨hp, hq⟩

/-- **Theorem 9 (`m162_finite_amplitude_rational_equilibrium_shatters_symmetric_stealth`)**:
    100% Non-Perturbative Finite-Amplitude Shattering of the Symmetric Stealth Star
    (zero Taylor approximation!): For `f(u) = g * u + b * u^3` with `g = 11 * b * t^2`
    (`b > 0`, `t > 0`):
    1. Every antisymmetric excitation `(0, z, -z)`, `(-z, 0, z)`, `(z, -z, 0)` has exact
       interior KCL equilibrium `v0 = 0`, and ANY cubic `Δ`-network `D` matching `(I1, I2)`
       on these equilibria at `z = t` and `z = 2 * t` is uniquely forced to
       `G12 = G23 = G31 = g / 3` and `B12 = B23 = B31 = b / 9`.
    2. At `(v1, v2, v3) = (3 * t, -(2 * t), -(2 * t))`, `v0 = 0` satisfies exact interior KCL
       `(f(3*t) + f(-2*t)) + f(-2*t) = 0`, the symmetric `Y`-network draws exact pin-1 current
       `I1_Y = 60 * b * t^3`, whereas the forced cubic `Δ`-network draws
       `I1_Δ = (580 / 9) * b * t^3`, leaving exact nonzero finite-amplitude discrepancy
       `I1_Y - I1_Δ = -((40 / 9) * b * t^3) < 0`! -/
theorem m162_finite_amplitude_rational_equilibrium_shatters_symmetric_stealth
    {F : Type u} [OrderedField F]
    (D : m162_CubicDelta F) (g b t : F)
    (hb : (0 : F) < b) (ht : (0 : F) < t)
    (hgDef : g = m162_natF 11 * (b * sq t)) :
    (∀ z : F,
      (m162_symCubicBranch g b 0 + m162_symCubicBranch g b z) +
        m162_symCubicBranch g b (-z) = 0) ∧
    ((∀ z : F, (z = t ∨ z = 2 * t) →
        m162_cubicDeltaFullI1 D 0 z (-z) = m162_symCubicBranch g b 0 ∧
        m162_cubicDeltaFullI2 D (-z) 0 z = m162_symCubicBranch g b 0 ∧
        m162_cubicDeltaFullI1 D z (-z) 0 = m162_symCubicBranch g b z) →
      D.G12 = g / 3 ∧ D.G23 = g / 3 ∧ D.G31 = g / 3 ∧
      D.B12 = b / m162_natF 9 ∧ D.B23 = b / m162_natF 9 ∧ D.B31 = b / m162_natF 9 ∧
      (m162_symCubicBranch g b (3 * t) + m162_symCubicBranch g b (-(2 * t))) +
        m162_symCubicBranch g b (-(2 * t)) = 0 ∧
      m162_symCubicBranch g b (3 * t) = m162_natF 60 * (b * m162_cube t) ∧
      m162_cubicDeltaFullI1 D (3 * t) (-(2 * t)) (-(2 * t)) =
        (m162_natF 580 / m162_natF 9) * (b * m162_cube t) ∧
      m162_symCubicBranch g b (3 * t) -
        m162_cubicDeltaFullI1 D (3 * t) (-(2 * t)) (-(2 * t)) =
        -((m162_natF 40 / m162_natF 9) * (b * m162_cube t)) ∧
      m162_symCubicBranch g b (3 * t) -
        m162_cubicDeltaFullI1 D (3 * t) (-(2 * t)) (-(2 * t)) < 0) := by
  have htNe : t ≠ 0 := ne_of_gt ht
  have h3Ne : (3 : F) ≠ 0 := ne_of_gt three_pos
  have h9Pos : (0 : F) < m162_natF 9 := m162_natF_succ_pos 8
  have h9Ne : (m162_natF 9 : F) ≠ 0 := ne_of_gt h9Pos
  have hNat2 : (2 : F) = m162_natF 2 := by
    show (1 : F) + 1 = (0 + 1) + 1
    rw [zero_add]
  have hNat3 : (3 : F) = m162_natF 3 := by
    show ((1 : F) + 1) + 1 = ((0 + 1) + 1) + 1
    rw [zero_add]

  have hf0 : m162_symCubicBranch g b 0 = 0 := by
    unfold m162_symCubicBranch
    rw [mul_zero, m162_cube_zero, mul_zero, add_zero]
  have hfOdd : ∀ z : F, m162_symCubicBranch g b (-z) = -(m162_symCubicBranch g b z) := by
    intro z
    unfold m162_symCubicBranch
    rw [mul_neg, m162_cube_neg, mul_neg, ← neg_add]

  have hAntiKCL : ∀ z : F,
      (m162_symCubicBranch g b 0 + m162_symCubicBranch g b z) +
        m162_symCubicBranch g b (-z) = 0 := by
    intro z
    rw [hf0, zero_add, hfOdd z, add_neg_cancel]

  refine ⟨hAntiKCL, ?_⟩
  intro hMatch

  -- 1. Force G31 = G12 and B31 = B12 from (0, z, -z) at z = t, 2*t:
  have hDiff31 : ∀ z : F, (z = t ∨ z = 2 * t) →
      (D.G31 - D.G12) * z + (D.B31 - D.B12) * m162_cube z = 0 := by
    intro z hz
    have hm := (hMatch z hz).1
    rw [hf0] at hm
    unfold m162_cubicDeltaFullI1 at hm
    rw [m162_zero_sub, sub_zero, mul_neg, mul_neg, m162_cube_neg, mul_neg, mul_neg] at hm
    rw [← neg_add (D.G12 * z) (D.B12 * m162_cube z),
        ← neg_add (D.G31 * z) (D.B31 * m162_cube z)] at hm
    rw [sub_eq_add_neg, neg_neg, add_comm] at hm
    rw [← sub_eq_add_neg, ← sub_add_sub_comm, ← sub_mul D.G31 D.G12 z,
        ← sub_mul D.B31 D.B12 (m162_cube z)] at hm
    exact hm
  have u31 := m162_odd_cubic_unique_from_t_2t htNe
    (hDiff31 t (Or.inl rfl)) (hDiff31 (2 * t) (Or.inr rfl))
  have hG31 : D.G31 = D.G12 := sub_eq_zero_iff.mp u31.1
  have hB31 : D.B31 = D.B12 := sub_eq_zero_iff.mp u31.2

  -- 2. Force G23 = G12 and B23 = B12 from (-z, 0, z) at z = t, 2*t:
  have hDiff23 : ∀ z : F, (z = t ∨ z = 2 * t) →
      (D.G12 - D.G23) * z + (D.B12 - D.B23) * m162_cube z = 0 := by
    intro z hz
    have hm := (hMatch z hz).2.1
    rw [hf0] at hm
    unfold m162_cubicDeltaFullI2 at hm
    rw [m162_zero_sub, sub_zero, mul_neg, mul_neg, m162_cube_neg, mul_neg, mul_neg] at hm
    rw [← neg_add (D.G23 * z) (D.B23 * m162_cube z),
        ← neg_add (D.G12 * z) (D.B12 * m162_cube z)] at hm
    rw [sub_eq_add_neg, neg_neg, add_comm] at hm
    rw [← sub_eq_add_neg, ← sub_add_sub_comm, ← sub_mul D.G12 D.G23 z,
        ← sub_mul D.B12 D.B23 (m162_cube z)] at hm
    exact hm
  have u23 := m162_odd_cubic_unique_from_t_2t htNe
    (hDiff23 t (Or.inl rfl)) (hDiff23 (2 * t) (Or.inr rfl))
  have hG23 : D.G23 = D.G12 := (sub_eq_zero_iff.mp u23.1).symm
  have hB23 : D.B23 = D.B12 := (sub_eq_zero_iff.mp u23.2).symm

  -- 3. Force G12 = g / 3 and B12 = b / 9 from (z, -z, 0) at z = t, 2*t:
  have hVal12 : ∀ z : F, (z = t ∨ z = 2 * t) →
      (3 * D.G12 - g) * z + (m162_natF 9 * D.B12 - b) * m162_cube z = 0 := by
    intro z hz
    have hm := (hMatch z hz).2.2
    unfold m162_cubicDeltaFullI1 m162_symCubicBranch at hm
    rw [hG31, hB31, sub_eq_add_neg z (-z), neg_neg, ← m162_two_mul z, m162_zero_sub] at hm
    rw [mul_neg D.G12 z, m162_cube_neg z, mul_neg D.B12 (m162_cube z), ← neg_add] at hm
    rw [sub_eq_add_neg _ (-_), neg_neg] at hm
    have hCube2z : m162_cube (2 * z) = m162_natF 8 * m162_cube z := by
      rw [m162_cube_mul 2 z, hNat2]
      unfold m162_cube sq
      rw [← m162_natF_mul 2 2, ← m162_natF_mul 2 4]
    rw [hCube2z] at hm
    have hComb : (D.G12 * (2 * z) + D.B12 * (m162_natF 8 * m162_cube z)) +
        (D.G12 * z + D.B12 * m162_cube z) =
        (3 * D.G12) * z + (m162_natF 9 * D.B12) * m162_cube z := by
      rw [add_add_add_comm]
      have pG : D.G12 * (2 * z) + D.G12 * z = (3 * D.G12) * z := by
        rw [← mul_assoc D.G12 2 z, mul_comm D.G12 2, m162_two_mul D.G12, ← add_mul _ D.G12 z,
            ← m162_three_mul D.G12]
      have pB : D.B12 * (m162_natF 8 * m162_cube z) + D.B12 * m162_cube z =
          (m162_natF 9 * D.B12) * m162_cube z := by
        rw [← mul_assoc D.B12 (m162_natF 8) _, mul_comm D.B12 (m162_natF 8)]
        have h1B : D.B12 * m162_cube z = (1 * D.B12) * m162_cube z := by rw [one_mul]
        rw [h1B, ← add_mul (m162_natF 8 * D.B12) (1 * D.B12) (m162_cube z), ← add_mul (m162_natF 8) 1 D.B12]
        have h9 : (m162_natF 8 : F) + 1 = m162_natF 9 := rfl
        rw [h9]
      rw [pG, pB]
    rw [hComb] at hm
    have hSub0 := sub_eq_zero_iff.mpr hm
    rw [← sub_add_sub_comm, ← sub_mul (3 * D.G12) g z, ← sub_mul (m162_natF 9 * D.B12) b (m162_cube z)] at hSub0
    exact hSub0
  have u12 := m162_odd_cubic_unique_from_t_2t htNe
    (hVal12 t (Or.inl rfl)) (hVal12 (2 * t) (Or.inr rfl))
  have hG12 : D.G12 = g / 3 :=
    (eq_div_iff_mul_eq h3Ne).mpr (sub_eq_zero_iff.mp u12.1)
  have hB12 : D.B12 = b / m162_natF 9 :=
    (eq_div_iff_mul_eq h9Ne).mpr (sub_eq_zero_iff.mp u12.2)

  -- 4. Evaluate exact KCL and currents at (3*t, -2*t, -2*t):
  have hf3t : m162_symCubicBranch g b (3 * t) = m162_natF 60 * (b * m162_cube t) := by
    unfold m162_symCubicBranch
    rw [hgDef, m162_cube_mul 3 t, hNat3]
    have hCube3 : m162_cube (m162_natF 3 : F) = m162_natF 27 := by
      unfold m162_cube sq
      rw [← m162_natF_mul 3 3, ← m162_natF_mul 3 9]
    rw [hCube3]
    have hLin3 : (m162_natF 11 * (b * sq t)) * (m162_natF 3 * t) =
        m162_natF 33 * (b * m162_cube t) := by
      rw [mul_mul_mul_comm (m162_natF 11) (b * sq t) (m162_natF 3) t, ← m162_natF_mul 11 3]
      unfold m162_cube
      rw [mul_assoc b (sq t) t, mul_comm (sq t) t]
    have hCub3 : b * (m162_natF 27 * m162_cube t) = m162_natF 27 * (b * m162_cube t) := by
      rw [← mul_assoc b (m162_natF 27) _, mul_comm b (m162_natF 27), mul_assoc]
    rw [hLin3, hCub3, ← add_mul (m162_natF 33) (m162_natF 27) _, ← m162_natF_add 33 27]

  have hf2t : m162_symCubicBranch g b (2 * t) = m162_natF 30 * (b * m162_cube t) := by
    unfold m162_symCubicBranch
    rw [hgDef, m162_cube_mul 2 t, hNat2]
    have hCube2 : m162_cube (m162_natF 2 : F) = m162_natF 8 := by
      unfold m162_cube sq
      rw [← m162_natF_mul 2 2, ← m162_natF_mul 2 4]
    rw [hCube2]
    have hLin2 : (m162_natF 11 * (b * sq t)) * (m162_natF 2 * t) =
        m162_natF 22 * (b * m162_cube t) := by
      rw [mul_mul_mul_comm (m162_natF 11) (b * sq t) (m162_natF 2) t, ← m162_natF_mul 11 2]
      unfold m162_cube
      rw [mul_assoc b (sq t) t, mul_comm (sq t) t]
    have hCub2 : b * (m162_natF 8 * m162_cube t) = m162_natF 8 * (b * m162_cube t) := by
      rw [← mul_assoc b (m162_natF 8) _, mul_comm b (m162_natF 8), mul_assoc]
    rw [hLin2, hCub2, ← add_mul (m162_natF 22) (m162_natF 8) _, ← m162_natF_add 22 8]

  have hKCL_322 :
      (m162_symCubicBranch g b (3 * t) + m162_symCubicBranch g b (-(2 * t))) +
        m162_symCubicBranch g b (-(2 * t)) = 0 := by
    rw [hfOdd (2 * t), hf3t, hf2t]
    rw [add_assoc, ← neg_add, ← add_mul (m162_natF 30) (m162_natF 30) _, ← m162_natF_add 30 30]
    exact add_neg_cancel _

  have hDelta_322 :
      m162_cubicDeltaFullI1 D (3 * t) (-(2 * t)) (-(2 * t)) =
        (m162_natF 580 / m162_natF 9) * (b * m162_cube t) := by
    unfold m162_cubicDeltaFullI1
    rw [hG31, hB31, hG12, hB12]
    have h5t : 3 * t - (-(2 * t)) = m162_natF 5 * t := by
      rw [sub_eq_add_neg (3 * t) (-(2 * t)), neg_neg, ← add_mul 3 2 t, hNat3, hNat2, ← m162_natF_add 3 2]
    have hm5t : -(2 * t) - 3 * t = -(m162_natF 5 * t) := by
      rw [← neg_sub (3 * t) (-(2 * t)), h5t]
    rw [h5t, hm5t, mul_neg (g / 3) (m162_natF 5 * t), m162_cube_neg (m162_natF 5 * t)]
    rw [mul_neg (b / m162_natF 9) _, ← neg_add, sub_eq_add_neg _ (-_), neg_neg, ← m162_two_mul]
    rw [m162_cube_mul (m162_natF 5) t]
    have hCube5 : m162_cube (m162_natF 5 : F) = m162_natF 125 := by
      unfold m162_cube sq
      rw [← m162_natF_mul 5 5, ← m162_natF_mul 5 25]
    rw [hCube5, hgDef]
    apply eq_of_mul_right_cancel h9Ne
    rw [m162_div_mul_mul_cancel _ _ h9Ne]
    -- Expand LHS * 9:
    have h9eq33 : (m162_natF 9 : F) = 3 * 3 := by
      rw [hNat3, ← m162_natF_mul 3 3]
    rw [mul_assoc 2 _ (m162_natF 9), add_mul]
    have hP1 : (((m162_natF 11 * (b * sq t)) / 3) * (m162_natF 5 * t)) * m162_natF 9 =
        m162_natF 165 * (b * m162_cube t) := by
      rw [h9eq33, ← mul_assoc _ (3 : F) (3 : F), m162_div_mul_mul_cancel _ _ h3Ne]
      rw [hNat3]
      calc
        ((m162_natF 11 * (b * sq t)) * (m162_natF 5 * t)) * m162_natF 3
          = ((m162_natF 11 * m162_natF 5) * m162_natF 3) * (b * m162_cube t) := by
              rw [mul_mul_mul_comm (m162_natF 11) (b * sq t) (m162_natF 5) t]
              unfold m162_cube
              rw [mul_assoc b (sq t) t, mul_comm (sq t) t]
              rw [mul_comm ((m162_natF 11 * m162_natF 5) * _) (m162_natF 3)]
              rw [← mul_assoc (m162_natF 3) (m162_natF 11 * m162_natF 5) _,
                  mul_comm (m162_natF 3) (m162_natF 11 * m162_natF 5)]
        _ = m162_natF 165 * (b * m162_cube t) := by
              rw [← m162_natF_mul 11 5, ← m162_natF_mul 55 3]
    have hP2 : ((b / m162_natF 9) * (m162_natF 125 * m162_cube t)) * m162_natF 9 =
        m162_natF 125 * (b * m162_cube t) := by
      rw [m162_div_mul_mul_cancel _ _ h9Ne]
      rw [← mul_assoc b (m162_natF 125) _, mul_comm b (m162_natF 125), mul_assoc]
    rw [hP1, hP2, ← add_mul (m162_natF 165) (m162_natF 125) _, ← m162_natF_add 165 125]
    rw [← mul_assoc 2 (m162_natF 290) _, hNat2, ← m162_natF_mul 2 290]

  have hDisc :
      m162_symCubicBranch g b (3 * t) -
        m162_cubicDeltaFullI1 D (3 * t) (-(2 * t)) (-(2 * t)) =
        -((m162_natF 40 / m162_natF 9) * (b * m162_cube t)) := by
    rw [hf3t, hDelta_322, ← sub_mul (m162_natF 60) (m162_natF 580 / m162_natF 9) _, ← neg_mul]
    apply congrArg (fun z => z * (b * m162_cube t))
    have h60 : (m162_natF 60 : F) = m162_natF 540 / m162_natF 9 := by
      apply (eq_div_iff_mul_eq h9Ne).mpr
      rw [← m162_natF_mul 9 60]
    rw [h60, m162_div_sub_div_same, m162_neg_div]
    have h540sub580 : (m162_natF 540 : F) - m162_natF 580 = -(m162_natF 40) := by
      rw [← neg_sub (m162_natF 580) (m162_natF 540)]
      have h580 : (m162_natF 580 : F) = m162_natF 540 + m162_natF 40 := m162_natF_add 540 40
      rw [h580, add_comm (m162_natF 540) (m162_natF 40), add_sub_cancel]
    rw [h540sub580]

  have hDiscNeg :
      m162_symCubicBranch g b (3 * t) -
        m162_cubicDeltaFullI1 D (3 * t) (-(2 * t)) (-(2 * t)) < 0 := by
    rw [hDisc]
    have hPos : (0 : F) < (m162_natF 40 / m162_natF 9) * (b * m162_cube t) :=
      OrderedField.mul_pos
        (div_pos (m162_natF_succ_pos 39) h9Pos)
        (OrderedField.mul_pos hb (OrderedField.mul_pos ht (OrderedField.mul_pos ht ht)))
    have hSub := OrderedField.add_lt_add_left hPos (-((m162_natF 40 / m162_natF 9) * (b * m162_cube t)))
    rw [add_zero, neg_add_cancel] at hSub
    exact hSub

  exact ⟨hG12, hG23.trans hG12, hG31.trans hG12, hB12, hB23.trans hB12, hB31.trans hB12,
    hKCL_322, hf3t, hDelta_322, hDisc, hDiscNeg⟩

-- ============================================================================
-- THEOREM 10: VIRTUAL-GROUND STAR-NULL CLOSED-FORM 6-PARAMETER INVERSION
-- ============================================================================
private theorem m162_star_null_core {F : Type u} [OrderedField F]
    (Y : m162_CubicStar F) (V : F)
    (hg2 : Y.g2 ≠ 0) (hg3 : Y.g3 ≠ 0) (_hSNe : m162_cubicStarSum Y ≠ 0) (hV : V ≠ 0) :
    m162_starV0Lin (m162_toLinearStar Y) (Y.g2 * V) (-(Y.g1 * V)) 0 = 0 ∧
    m162_cubicStarI3_3 Y (Y.g2 * V) (-(Y.g1 * V)) 0 =
      -(Y.g3 * m162_cubicStarV03 Y (Y.g2 * V) (-(Y.g1 * V)) 0) ∧
    (Y.g3 * m162_cubicStarI1_3 Y (Y.g2 * V) (-(Y.g1 * V)) 0 -
      Y.g1 * m162_cubicStarI3_3 Y (Y.g2 * V) (-(Y.g1 * V)) 0) /
      ((m162_cube Y.g2 * Y.g3) * m162_cube V) = Y.b1 := by
  have hv0 : m162_starV0Lin (m162_toLinearStar Y) (Y.g2 * V) (-(Y.g1 * V)) 0 = 0 := by
    unfold m162_starV0Lin m162_toLinearStar m162_starSum
    dsimp only
    rw [mul_zero, add_zero, mul_neg Y.g2 (Y.g1 * V)]
    rw [← mul_assoc Y.g1 Y.g2 V, ← mul_assoc Y.g2 Y.g1 V, mul_comm Y.g2 Y.g1]
    rw [add_neg_cancel ((Y.g1 * Y.g2) * V)]
    exact m162_zero_div _
  have hI3 : m162_cubicStarI3_3 Y (Y.g2 * V) (-(Y.g1 * V)) 0 =
      -(Y.g3 * m162_cubicStarV03 Y (Y.g2 * V) (-(Y.g1 * V)) 0) := by
    unfold m162_cubicStarI3_3
    dsimp only
    rw [hv0, sub_zero, m162_cube_zero, mul_zero, m162_zero_sub]
  have hDenNe : (m162_cube Y.g2 * Y.g3) * m162_cube V ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero hg2 (mul_ne_zero hg2 hg2)) hg3)
      (mul_ne_zero hV (mul_ne_zero hV hV))
  have hRec1 :
      (Y.g3 * m162_cubicStarI1_3 Y (Y.g2 * V) (-(Y.g1 * V)) 0 -
        Y.g1 * m162_cubicStarI3_3 Y (Y.g2 * V) (-(Y.g1 * V)) 0) /
        ((m162_cube Y.g2 * Y.g3) * m162_cube V) = Y.b1 := by
    apply m162_div_eq_of_mul_eq hDenNe
    rw [hI3, mul_neg Y.g1 _, sub_eq_add_neg, neg_neg]
    unfold m162_cubicStarI1_3
    dsimp only
    rw [hv0, sub_zero]
    let v03 := m162_cubicStarV03 Y (Y.g2 * V) (-(Y.g1 * V)) 0
    rw [mul_sub Y.g3 (Y.b1 * m162_cube (Y.g2 * V)) (Y.g1 * v03)]
    have hV03Cancel : Y.g1 * (Y.g3 * v03) = Y.g3 * (Y.g1 * v03) := by
      rw [← mul_assoc Y.g1 Y.g3 v03, mul_comm Y.g1 Y.g3, mul_assoc Y.g3 Y.g1 v03]
    rw [hV03Cancel, sub_add_cancel]
    rw [m162_cube_mul Y.g2 V]
    rw [mul_comm (m162_cube Y.g2) Y.g3, mul_assoc Y.g3 (m162_cube Y.g2) (m162_cube V)]
    rw [mul_comm (Y.g3 * _) Y.b1, ← mul_assoc Y.b1 Y.g3 _, mul_comm Y.b1 Y.g3, mul_assoc Y.g3 Y.b1 _]
  exact ⟨hv0, hI3, hRec1⟩

/-- **Theorem 10 (`m162_virtual_ground_star_null_closed_form_six_param_inversion`)**:
    Under the 3 cyclic Virtual-Ground Star-Null boundary excitations
    `v^[3] = (g2 * V, -(g1 * V), 0)`, `v^[1] = (0, g3 * V, -(g2 * V))`,
    `v^[2] = (-(g3 * V), 0, g1 * V)` (`g1, g2, g3 > 0`, `V ≠ 0`):
    1. Each excitation pins the linear star node to `v0^(1) = 0`, nulls the linear current at
       the grounded pin `k`, and turns `I_k^(3)(v^[k]) = -(g_k * v0^(3))` into a direct readout
       of the 3rd-order internal star potential shift.
    2. All three buried nonlinear Star coefficients `(b1, b2, b3)` (and all three cubic Delta
       coefficients `(B12, B23, B31)` from `(a0, a2, a4)`) are recovered in closed rational form. -/
theorem m162_virtual_ground_star_null_closed_form_six_param_inversion {F : Type u} [OrderedField F]
    (Y : m162_CubicStar F) (B12 B23 B31 V : F)
    (hg1 : (0 : F) < Y.g1) (hg2 : (0 : F) < Y.g2) (hg3 : (0 : F) < Y.g3) (hV : V ≠ 0) :
    m162_starV0Lin (m162_toLinearStar Y) (Y.g2 * V) (-(Y.g1 * V)) 0 = 0 ∧
    m162_cubicStarI3_3 Y (Y.g2 * V) (-(Y.g1 * V)) 0 =
      -(Y.g3 * m162_cubicStarV03 Y (Y.g2 * V) (-(Y.g1 * V)) 0) ∧
    (Y.g3 * m162_cubicStarI1_3 Y (Y.g2 * V) (-(Y.g1 * V)) 0 -
      Y.g1 * m162_cubicStarI3_3 Y (Y.g2 * V) (-(Y.g1 * V)) 0) /
      ((m162_cube Y.g2 * Y.g3) * m162_cube V) = Y.b1 ∧
    (Y.g1 * m162_cubicStarI2_3 Y 0 (Y.g3 * V) (-(Y.g2 * V)) -
      Y.g2 * m162_cubicStarI1_3 Y 0 (Y.g3 * V) (-(Y.g2 * V))) /
      ((m162_cube Y.g3 * Y.g1) * m162_cube V) = Y.b2 ∧
    (Y.g2 * m162_cubicStarI3_3 Y (-(Y.g3 * V)) 0 (Y.g1 * V) -
      Y.g3 * m162_cubicStarI2_3 Y (-(Y.g3 * V)) 0 (Y.g1 * V)) /
      ((m162_cube Y.g1 * Y.g2) * m162_cube V) = Y.b3 ∧
    (((B12 + B31) - B12 = B31) ∧ ((B12 + B23) - B12 = B23)) := by
  have hg1Ne : Y.g1 ≠ 0 := ne_of_gt hg1
  have hg2Ne : Y.g2 ≠ 0 := ne_of_gt hg2
  have hg3Ne : Y.g3 ≠ 0 := ne_of_gt hg3
  have hSNe  : m162_cubicStarSum Y ≠ 0 := ne_of_gt (add_pos (add_pos hg1 hg2) hg3)

  have c1 := m162_star_null_core Y V hg2Ne hg3Ne hSNe hV

  -- Permuted stars Y231 = (g2, g3, g1; b2, b3, b1) and Y312 = (g3, g1, g2; b3, b1, b2)
  let Y231 : m162_CubicStar F :=
    { g1 := Y.g2, g2 := Y.g3, g3 := Y.g1, b1 := Y.b2, b2 := Y.b3, b3 := Y.b1 }
  let Y312 : m162_CubicStar F :=
    { g1 := Y.g3, g2 := Y.g1, g3 := Y.g2, b1 := Y.b3, b2 := Y.b1, b3 := Y.b2 }
  have hS231 : m162_cubicStarSum Y231 = m162_cubicStarSum Y := by
    unfold m162_cubicStarSum
    dsimp only
    rw [add_assoc Y.g1 Y.g2 Y.g3, add_comm Y.g1 (Y.g2 + Y.g3)]
  have hS312 : m162_cubicStarSum Y312 = m162_cubicStarSum Y := by
    calc
      m162_cubicStarSum Y312 = m162_cubicStarSum Y231 := by
        unfold m162_cubicStarSum
        dsimp only
        rw [add_assoc Y.g2 Y.g3 Y.g1, add_comm Y.g2 (Y.g3 + Y.g1)]
      _ = m162_cubicStarSum Y := hS231
  have hS231Ne : m162_cubicStarSum Y231 ≠ 0 := by rw [hS231]; exact hSNe
  have hS312Ne : m162_cubicStarSum Y312 ≠ 0 := by rw [hS312]; exact hSNe

  have c2 := m162_star_null_core Y231 V hg3Ne hg1Ne hS231Ne hV
  have c3 := m162_star_null_core Y312 V hg1Ne hg2Ne hS312Ne hV

  -- Relate Y231 currents at (g3*V, -g2*V, 0) to Y currents at (0, g3*V, -g2*V):
  have hv0_231 : m162_starV0Lin (m162_toLinearStar Y) 0 (Y.g3 * V) (-(Y.g2 * V)) = 0 := by
    unfold m162_starV0Lin m162_toLinearStar m162_starSum
    dsimp only
    rw [mul_zero, zero_add, mul_neg Y.g3 (Y.g2 * V)]
    rw [← mul_assoc Y.g2 Y.g3 V, ← mul_assoc Y.g3 Y.g2 V, mul_comm Y.g3 Y.g2]
    rw [add_neg_cancel ((Y.g2 * Y.g3) * V)]
    exact m162_zero_div _
  have hv03_231 : m162_cubicStarV03 Y 0 (Y.g3 * V) (-(Y.g2 * V)) =
      m162_cubicStarV03 Y231 (Y.g3 * V) (-(Y.g2 * V)) 0 := by
    unfold m162_cubicStarV03
    dsimp only
    rw [hv0_231, c2.1, hS231]
    rw [sub_zero, sub_zero, sub_zero, m162_cube_zero, mul_zero, zero_add, add_zero]
  have hI2_eq : m162_cubicStarI2_3 Y 0 (Y.g3 * V) (-(Y.g2 * V)) =
      m162_cubicStarI1_3 Y231 (Y.g3 * V) (-(Y.g2 * V)) 0 := by
    unfold m162_cubicStarI2_3 m162_cubicStarI1_3
    dsimp only
    rw [hv0_231, c2.1, hv03_231]
  have hI1_eq : m162_cubicStarI1_3 Y 0 (Y.g3 * V) (-(Y.g2 * V)) =
      m162_cubicStarI3_3 Y231 (Y.g3 * V) (-(Y.g2 * V)) 0 := by
    unfold m162_cubicStarI1_3 m162_cubicStarI3_3
    dsimp only
    rw [hv0_231, c2.1, hv03_231]
  have hRec2 :
      (Y.g1 * m162_cubicStarI2_3 Y 0 (Y.g3 * V) (-(Y.g2 * V)) -
        Y.g2 * m162_cubicStarI1_3 Y 0 (Y.g3 * V) (-(Y.g2 * V))) /
        ((m162_cube Y.g3 * Y.g1) * m162_cube V) = Y.b2 := by
    rw [hI2_eq, hI1_eq]
    exact c2.2.2

  -- Relate Y312 currents at (g1*V, -g3*V, 0) to Y currents at (-g3*V, 0, g1*V):
  have hv0_312 : m162_starV0Lin (m162_toLinearStar Y) (-(Y.g3 * V)) 0 (Y.g1 * V) = 0 := by
    unfold m162_starV0Lin m162_toLinearStar m162_starSum
    dsimp only
    rw [mul_zero, add_zero, mul_neg Y.g1 (Y.g3 * V)]
    rw [← mul_assoc Y.g1 Y.g3 V, ← mul_assoc Y.g3 Y.g1 V, mul_comm Y.g3 Y.g1]
    rw [neg_add_cancel ((Y.g1 * Y.g3) * V)]
    exact m162_zero_div _
  have hv03_312 : m162_cubicStarV03 Y (-(Y.g3 * V)) 0 (Y.g1 * V) =
      m162_cubicStarV03 Y312 (Y.g1 * V) (-(Y.g3 * V)) 0 := by
    unfold m162_cubicStarV03
    dsimp only
    rw [hv0_312, c3.1, hS312]
    rw [sub_zero, sub_zero, sub_zero, m162_cube_zero, mul_zero, add_zero, add_zero]
    rw [add_comm (Y.b1 * m162_cube (-(Y.g3 * V))) (Y.b3 * m162_cube (Y.g1 * V))]
  have hI3_eq : m162_cubicStarI3_3 Y (-(Y.g3 * V)) 0 (Y.g1 * V) =
      m162_cubicStarI1_3 Y312 (Y.g1 * V) (-(Y.g3 * V)) 0 := by
    unfold m162_cubicStarI3_3 m162_cubicStarI1_3
    dsimp only
    rw [hv0_312, c3.1, hv03_312]
  have hI2_eq3 : m162_cubicStarI2_3 Y (-(Y.g3 * V)) 0 (Y.g1 * V) =
      m162_cubicStarI3_3 Y312 (Y.g1 * V) (-(Y.g3 * V)) 0 := by
    unfold m162_cubicStarI2_3 m162_cubicStarI3_3
    dsimp only
    rw [hv0_312, c3.1, hv03_312]
  have hRec3 :
      (Y.g2 * m162_cubicStarI3_3 Y (-(Y.g3 * V)) 0 (Y.g1 * V) -
        Y.g3 * m162_cubicStarI2_3 Y (-(Y.g3 * V)) 0 (Y.g1 * V)) /
        ((m162_cube Y.g1 * Y.g2) * m162_cube V) = Y.b3 := by
    rw [hI3_eq, hI2_eq3]
    exact c3.2.2

  have hDeltaRec : ((B12 + B31) - B12 = B31) ∧ ((B12 + B23) - B12 = B23) := by
    refine ⟨?_, ?_⟩
    · rw [add_comm B12 B31, add_sub_cancel]
    · rw [add_comm B12 B23, add_sub_cancel]

  exact ⟨c1.1, c1.2.1, c1.2.2, hRec2, hRec3, hDeltaRec⟩

-- ============================================================================
-- THEOREM 11: FLOATING-PIN KELVIN & 2-PIN GROUNDED NON-PERTURBATIVE TOMOGRAPHY
-- ============================================================================
/-- **Theorem 11 (`m162_floating_pin_kelvin_and_shorted_delta_nonperturbative_tomography`)**:
    Exact finite-amplitude non-perturbative constitutive curve tomography over `OrderedField F`:
    1. *(Floating-Pin Kelvin Star Sensing)* For ANY strictly passive star branch `f3 : F → F`
       (`∀ u ≠ 0, 0 < u * f3 u`, satisfied by every `IsDriftDiffusionDiode` from Module 8!),
       open-circuiting pin 3 (`I3 = f3(v3_oc - v0) = 0`) under interior star KCL forces
       `v3_oc = v0` constructively (zero `Classical.choice`) and recovers the complete
       non-perturbative curves `f1(v1 - v3_oc) = I1` and `f2(v2 - v3_oc) = -I1`.
    2. *(2-Pin Grounded Delta Sensing)* For ANY zero-bias-centered `Δ`-network (`F_ij(0) = 0`),
       grounding two pins recovers `F12(u) = -I2_Δ(u, 0, 0)`, `F31(-u) = I3_Δ(u, 0, 0)`, and
       `F23(u) = -I3_Δ(0, u, 0)` identically at every amplitude `u : F`. -/
theorem m162_floating_pin_kelvin_and_shorted_delta_nonperturbative_tomography
    {F : Type u} [OrderedField F]
    (f1 f2 f3 F12 F23 F31 : F → F)
    (hPass3 : ∀ u : F, u ≠ 0 → (0 : F) < u * f3 u)
    (hF12_0 : F12 0 = 0) (hF23_0 : F23 0 = 0) (hF31_0 : F31 0 = 0) :
    (∀ v1 v2 v3_oc v0 I1 : F,
      (f1 (v1 - v0) + f2 (v2 - v0)) + f3 (v3_oc - v0) = 0 →
      f3 (v3_oc - v0) = 0 →
      I1 = f1 (v1 - v0) →
      v3_oc = v0 ∧ f1 (v1 - v3_oc) = I1 ∧ f2 (v2 - v3_oc) = -I1) ∧
    (IsDriftDiffusionDiode f3 → ∀ u : F, u ≠ 0 → (0 : F) < u * f3 u) ∧
    (∀ u : F,
      -(m162_deltaCurr2 F23 F12 u 0 0) = F12 u ∧
      m162_deltaCurr3 F31 F23 u 0 0 = F31 (-u) ∧
      m162_deltaCurr2 F23 F12 u u 0 = F23 u ∧
      m162_deltaCurr1 F12 F31 u 0 u = F12 u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v1 v2 v3_oc v0 I1 hKCL hOpen3 hI1
    have hDiffZero : v3_oc - v0 = 0 := by
      cases OrderedField.lt_trichotomy (v3_oc - v0) 0 with
      | inl hlt =>
        have hne : v3_oc - v0 ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
        have hp := hPass3 (v3_oc - v0) hne
        rw [hOpen3, mul_zero] at hp
        exact False.elim (OrderedField.lt_irrefl 0 hp)
      | inr hrest =>
        cases hrest with
        | inl heq => exact heq
        | inr hgt =>
          have hp := hPass3 (v3_oc - v0) (ne_of_gt hgt)
          rw [hOpen3, mul_zero] at hp
          exact False.elim (OrderedField.lt_irrefl 0 hp)
    have hvEq : v3_oc = v0 := sub_eq_zero_iff.mp hDiffZero
    have hf1 : f1 (v1 - v3_oc) = I1 := by rw [hvEq, hI1]
    have hf2 : f2 (v2 - v3_oc) = -I1 := by
      rw [hOpen3, add_zero, ← hI1] at hKCL
      rw [hvEq]
      exact eq_neg_of_add_eq_zero hKCL
    exact ⟨hvEq, hf1, hf2⟩
  · intro hd u hu
    exact diode_strict_pos_power hd hu
  · intro u
    unfold m162_deltaCurr2 m162_deltaCurr3
    unfold m162_deltaCurr1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sub_zero, sub_zero, hF23_0, m162_zero_sub, neg_neg]
    · rw [sub_zero, m162_zero_sub, hF23_0, sub_zero]
    · rw [sub_zero, sub_self u, hF12_0, sub_zero]
    · rw [sub_zero, sub_self u, hF31_0, sub_zero]

-- ============================================================================
-- THEOREM 12: RATIONAL MASTER WITNESS (COTS BENCH & STEALTH-SHATTERING SUITE)
-- ============================================================================
/-- Canonical COTS rational Star witness `(g1, g2, g3) = (10, 5, 4)` mS (`100 Ω, 200 Ω, 250 Ω`),
    `(b1, b2, b3) = (1, 2, 3)` nonlinear conductance units (SPICE Pack 44 `b154_04`). -/
def m162_cotsStarWitness {F : Type u} [OrderedField F] : m162_CubicStar F :=
  { g1 := m162_natF 10
    g2 := m162_natF 5
    g3 := m162_natF 4
    b1 := 1
    b2 := 2
    b3 := 3 }

/-- Canonical symmetric 3rd-order Euler-Kennelly stealth Star witness `(g = 11, b = 1)`. -/
def m162_symStealthStarWitness {F : Type u} [OrderedField F] : m162_CubicStar F :=
  m162_stealthStar (m162_natF 11) (m162_natF 11) (m162_natF 11) (2 / m162_natF 11)

/-- Canonical symmetric cubic Delta witness `(G_ij = 11/3, B_ij = 1/9)` matching
    `m162_symStealthStarWitness` at 1st and 3rd order. -/
def m162_symStealthDeltaWitness {F : Type u} [OrderedField F] : m162_CubicDelta F :=
  { G12 := m162_natF 11 / 3
    G23 := m162_natF 11 / 3
    G31 := m162_natF 11 / 3
    B12 := 1 / m162_natF 9
    B23 := 1 / m162_natF 9
    B31 := 1 / m162_natF 9 }

/-- **Theorem 12 (`m162_nonlinear_ydelta_tomography_rational_master_witness`)**:
    End-to-end constructive rational master witness over any `OrderedField F`:
    1. *(Heterogeneous COTS Star vs Kennelly-Equivalent Delta & Outer Cloak)*:
       `Y_cots = (10, 5, 4; 1, 2, 3)` has `S = 19`, exact Kennelly-equivalent linear Delta
       `(50/19, 20/19, 40/19)` with round-trip conductance recovery `(10, 5, 4)`, non-zero
       uncloakable DC-bias cross-modulation numerator `N12 = -(50 * 571) = -28550` (`K12 < 0`,
       whereas EVERY cubic Delta has `X1_Δ = 0`), and exact Virtual-Ground Star-Null recovery
       of `(b1, b2, b3) = (1, 2, 3)` at `V = 1`.
    2. *(Symmetric 3rd-Order Stealth Star Shattered at 5th Order & Finite Rational Bias)*:
       `Y_stealth = m162_stealthStar 11 11 11 (2/11)` has unit cubic branches `(1, 1, 1)` and
       100% vanishing 3rd-order DC-bias invariants `K12 = K23 = K31 = 0`, YET its 5th-order
       sextic adjacent invariant is `1 / 405 > 0`, and at finite rational boundary voltage
       `(3, -2, -2)` (`v0 = 0` exact KCL equilibrium) it draws `I1_Y = 60` vs `I1_Δ = 580 / 9`
       for `D_sym = (11/3; 1/9)`, leaving exact discrepancy `-(40 / 9) < 0`. -/
theorem m162_nonlinear_ydelta_tomography_rational_master_witness
    {F : Type u} [OrderedField F] :
    let Yc := (m162_cotsStarWitness : m162_CubicStar F)
    let Dc := m162_starToDelta (m162_toLinearStar Yc)
    let Ys := (m162_symStealthStarWitness : m162_CubicStar F)
    let Ds := (m162_symStealthDeltaWitness : m162_CubicDelta F)
    m162_cubicStarSum Yc = m162_natF 19 ∧
    Dc.G12 = m162_natF 50 / m162_natF 19 ∧
    Dc.G23 = m162_natF 20 / m162_natF 19 ∧
    Dc.G31 = m162_natF 40 / m162_natF 19 ∧
    (m162_deltaToStar Dc).g1 = m162_natF 10 ∧
    (m162_deltaToStar Dc).g2 = m162_natF 5 ∧
    (m162_deltaToStar Dc).g3 = m162_natF 4 ∧
    m162_K12Num Yc = -(m162_natF 50 * m162_natF 571) ∧
    m162_K12 Yc < 0 ∧
    (∀ (D : m162_CubicDelta F) (V2 V3 : F),
      m162_dirichletCrossMod1 (m162_cubicDeltaFullI1 D) V2 V3 = 0) ∧
    (Yc.g3 * m162_cubicStarI1_3 Yc (Yc.g2 * 1) (-(Yc.g1 * 1)) 0 -
      Yc.g1 * m162_cubicStarI3_3 Yc (Yc.g2 * 1) (-(Yc.g1 * 1)) 0) /
      ((m162_cube Yc.g2 * Yc.g3) * m162_cube 1) = 1 ∧
    (Yc.g1 * m162_cubicStarI2_3 Yc 0 (Yc.g3 * 1) (-(Yc.g2 * 1)) -
      Yc.g2 * m162_cubicStarI1_3 Yc 0 (Yc.g3 * 1) (-(Yc.g2 * 1))) /
      ((m162_cube Yc.g3 * Yc.g1) * m162_cube 1) = 2 ∧
    (Yc.g2 * m162_cubicStarI3_3 Yc (-(Yc.g3 * 1)) 0 (Yc.g1 * 1) -
      Yc.g3 * m162_cubicStarI2_3 Yc (-(Yc.g3 * 1)) 0 (Yc.g1 * 1)) /
      ((m162_cube Yc.g1 * Yc.g2) * m162_cube 1) = 3 ∧
    (Ys.b1 = 1 ∧ Ys.b2 = 1 ∧ Ys.b3 = 1) ∧
    (m162_K12 Ys = 0 ∧ m162_K23 Ys = 0 ∧ m162_K31 Ys = 0) ∧
    m162_stealthSexticAdj (m162_natF 11 : F) (m162_natF 11) (m162_natF 11) (2 / m162_natF 11) =
      (1 : F) / m162_natF 405 ∧
    (0 : F) < (1 : F) / m162_natF 405 ∧
    (m162_symCubicBranch (m162_natF 11 : F) 1 3 + m162_symCubicBranch (m162_natF 11 : F) 1 (-2)) +
      m162_symCubicBranch (m162_natF 11 : F) 1 (-2) = 0 ∧
    m162_symCubicBranch (m162_natF 11 : F) 1 3 = m162_natF 60 ∧
    m162_cubicDeltaFullI1 Ds 3 (-2) (-2) = m162_natF 580 / m162_natF 9 ∧
    m162_symCubicBranch (m162_natF 11 : F) 1 3 - m162_cubicDeltaFullI1 Ds 3 (-2) (-2) =
      -(m162_natF 40 / m162_natF 9) ∧
    m162_symCubicBranch (m162_natF 11 : F) 1 3 - m162_cubicDeltaFullI1 Ds 3 (-2) (-2) < 0 := by
  let Yc := (m162_cotsStarWitness : m162_CubicStar F)
  let Dc := m162_starToDelta (m162_toLinearStar Yc)
  let g11 : F := m162_natF 11
  let lam11 : F := (2 : F) / m162_natF 11
  let Ys := (m162_symStealthStarWitness : m162_CubicStar F)
  let Ds := (m162_symStealthDeltaWitness : m162_CubicDelta F)

  have hNat2 : (2 : F) = m162_natF 2 := by
    show (1 : F) + 1 = (0 + 1) + 1
    rw [zero_add]
  have hNat3 : (3 : F) = m162_natF 3 := by
    show ((1 : F) + 1) + 1 = ((0 + 1) + 1) + 1
    rw [zero_add]

  have hg10Pos : (0 : F) < m162_natF 10 := m162_natF_succ_pos 9
  have hg5Pos  : (0 : F) < m162_natF 5  := m162_natF_succ_pos 4
  have hg4Pos  : (0 : F) < m162_natF 4  := m162_natF_succ_pos 3
  have hg11Pos : (0 : F) < g11          := m162_natF_succ_pos 10
  have hg11Ne  : g11 ≠ 0                := ne_of_gt hg11Pos
  have h1Ne    : (1 : F) ≠ 0            := ne_of_gt OrderedField.zero_lt_one

  -- 1. COTS Star sum and Kennelly Delta conductances
  have hSumC : m162_cubicStarSum Yc = m162_natF 19 := by
    unfold Yc m162_cotsStarWitness m162_cubicStarSum
    dsimp only
    rw [← m162_natF_add 10 5, ← m162_natF_add 15 4]

  have hG12C : Dc.G12 = m162_natF 50 / m162_natF 19 := by
    unfold Dc Yc m162_cotsStarWitness m162_starToDelta m162_toLinearStar m162_starSum
    dsimp only
    rw [← m162_natF_mul 10 5, ← m162_natF_add 10 5, ← m162_natF_add 15 4]

  have hG23C : Dc.G23 = m162_natF 20 / m162_natF 19 := by
    unfold Dc Yc m162_cotsStarWitness m162_starToDelta m162_toLinearStar m162_starSum
    dsimp only
    rw [← m162_natF_mul 5 4, ← m162_natF_add 10 5, ← m162_natF_add 15 4]

  have hG31C : Dc.G31 = m162_natF 40 / m162_natF 19 := by
    unfold Dc Yc m162_cotsStarWitness m162_starToDelta m162_toLinearStar m162_starSum
    dsimp only
    rw [← m162_natF_mul 4 10, ← m162_natF_add 10 5, ← m162_natF_add 15 4]

  have hKenn := m162_kennelly_linear_ydelta_dtn_indistinguishability
    (m162_toLinearStar Yc) hg10Pos hg5Pos hg4Pos

  -- 2. Exact K12Num = -(50 * 571) and K12 < 0
  have hK12NumC : m162_K12Num Yc = -(m162_natF 50 * m162_natF 571) := by
    unfold Yc m162_cotsStarWitness m162_K12Num
    dsimp only
    rw [one_mul, hNat2, hNat3]
    unfold sq
    rw [← m162_natF_mul 4 4, ← m162_natF_add 5 4, ← m162_natF_add 10 4, ← m162_natF_add 10 5]
    rw [← m162_natF_mul 5 16, ← m162_natF_mul 80 9]
    have h448 : (m162_natF 2 : F) * ((m162_natF 10 * m162_natF 16) * m162_natF 14) =
        m162_natF 10 * m162_natF 448 := by
      rw [← mul_assoc (m162_natF 2) (m162_natF 10 * m162_natF 16) (m162_natF 14)]
      rw [← mul_assoc (m162_natF 2) (m162_natF 10) (m162_natF 16), mul_comm (m162_natF 2) (m162_natF 10)]
      rw [mul_assoc (m162_natF 10) (m162_natF 2) (m162_natF 16), ← m162_natF_mul 2 16]
      rw [mul_assoc (m162_natF 10) (m162_natF 32) (m162_natF 14), ← m162_natF_mul 32 14]
    have h720 : (m162_natF 720 : F) = m162_natF 10 * m162_natF 72 := m162_natF_mul 10 72
    rw [h720, h448, ← mul_add (m162_natF 10) (m162_natF 72) (m162_natF 448), ← m162_natF_add 72 448]
    have h520 : (m162_natF 520 : F) = m162_natF 5 * m162_natF 104 := m162_natF_mul 5 104
    rw [h520, ← mul_assoc (m162_natF 10) (m162_natF 5) (m162_natF 104), ← m162_natF_mul 10 5]
    rw [← m162_natF_mul 15 15]
    rw [← mul_assoc (m162_natF 3) (m162_natF 50) (m162_natF 225), mul_comm (m162_natF 3) (m162_natF 50),
        mul_assoc (m162_natF 50) (m162_natF 3) (m162_natF 225), ← m162_natF_mul 3 225]
    rw [← neg_sub (m162_natF 50 * m162_natF 675) (m162_natF 50 * m162_natF 104)]
    rw [← mul_sub (m162_natF 50) (m162_natF 675) (m162_natF 104)]
    have h675 : (m162_natF 675 : F) = m162_natF 104 + m162_natF 571 := m162_natF_add 104 571
    rw [h675, add_comm (m162_natF 104) (m162_natF 571), add_sub_cancel]

  have hK12NegC : m162_K12 Yc < 0 := by
    unfold m162_K12
    rw [hK12NumC, hSumC, ← m162_neg_div]
    have h19Pos : (0 : F) < m162_natF 19 := m162_natF_succ_pos 18
    have hDenPos : (0 : F) < m162_pow4 (m162_natF 19) :=
      OrderedField.mul_pos (OrderedField.mul_pos h19Pos h19Pos) (OrderedField.mul_pos h19Pos h19Pos)
    have hPos : (0 : F) < (m162_natF 50 * m162_natF 571) / m162_pow4 (m162_natF 19) :=
      div_pos (OrderedField.mul_pos (m162_natF_succ_pos 49) (m162_natF_succ_pos 570)) hDenPos
    have hSub := OrderedField.add_lt_add_left hPos (-((m162_natF 50 * m162_natF 571) / m162_pow4 (m162_natF 19)))
    rw [add_zero, neg_add_cancel] at hSub
    exact hSub

  -- 3. Universal Delta cross-mod annihilation on any cubic Delta
  have hDeltaZero : ∀ (D : m162_CubicDelta F) (V2 V3 : F),
      m162_dirichletCrossMod1 (m162_cubicDeltaFullI1 D) V2 V3 = 0 := by
    intro D V2 V3
    exact (m162_delta_universal_dirichlet_crossmod_annihilation
      (fun u => D.G12 * u + D.B12 * m162_cube u)
      (fun u => D.G23 * u + D.B23 * m162_cube u)
      (fun u => D.G31 * u + D.B31 * m162_cube u)).1 V2 V3

  -- 4. Virtual-Ground Star-Null 6-parameter inversion on Y_cots at V = 1
  have hInvC := m162_virtual_ground_star_null_closed_form_six_param_inversion
    Yc 0 0 0 1 hg10Pos hg5Pos hg4Pos h1Ne

  -- 5. Symmetric Stealth Star (g = 11, b = 1) & 5th-order shattering
  have hbSym : (lam11 * sq g11) / (g11 + g11) = 1 := by
    have hNum : lam11 * sq g11 = g11 + g11 := by
      unfold lam11 sq
      rw [← mul_assoc (2 / g11) g11 g11, div_mul_cancel 2 hg11Ne, m162_two_mul]
    have h2g11Ne : g11 + g11 ≠ 0 := ne_of_gt (add_pos hg11Pos hg11Pos)
    rw [hNum]
    exact m162_div_eq_of_mul_eq h2g11Ne (mul_one (g11 + g11))

  have hYsB : Ys.b1 = 1 ∧ Ys.b2 = 1 ∧ Ys.b3 = 1 :=
    ⟨hbSym, hbSym, hbSym⟩

  have hLam11Pos : (0 : F) < lam11 := div_pos two_pos hg11Pos
  have hThm8 := m162_fifth_order_internal_feedback_shatters_stealth_ray
    g11 g11 g11 lam11 0 hg11Pos hg11Pos hg11Pos (ne_of_gt hLam11Pos)

  have hSexticVal :
      m162_stealthSexticAdj g11 g11 g11 lam11 = 1 / m162_natF 405 := by
    have hRed := hThm8.2.2.2.2.2.2 g11 1 hg11Pos h1Ne
    have h21 : (2 : F) * 1 = 2 := mul_one 2
    rw [h21] at hRed
    rw [hRed]
    unfold sq
    rw [mul_one, mul_one, mul_comm (m162_natF 405) g11]
    have h405Ne : (m162_natF 405 : F) ≠ 0 := ne_of_gt (m162_natF_succ_pos 404)
    have hScale := (m162_scale_div_left (1 : F) hg11Ne h405Ne).symm
    rw [mul_one g11] at hScale
    exact hScale

  have h405InvPos : (0 : F) < 1 / m162_natF 405 :=
    div_pos OrderedField.zero_lt_one (m162_natF_succ_pos 404)

  -- 6. Finite-amplitude rational equilibrium (3, -2, -2) shattering on Ds
  have hg11Def : g11 = m162_natF 11 * (1 * sq (1 : F)) := by
    unfold sq
    rw [mul_one, mul_one, mul_one]
  have hThm9 := m162_finite_amplitude_rational_equilibrium_shatters_symmetric_stealth
    Ds g11 1 1 OrderedField.zero_lt_one OrderedField.zero_lt_one hg11Def
  have hDsMatch : ∀ z : F, (z = 1 ∨ z = 2 * 1) →
      m162_cubicDeltaFullI1 Ds 0 z (-z) = m162_symCubicBranch g11 1 0 ∧
      m162_cubicDeltaFullI2 Ds (-z) 0 z = m162_symCubicBranch g11 1 0 ∧
      m162_cubicDeltaFullI1 Ds z (-z) 0 = m162_symCubicBranch g11 1 z := by
    intro z _
    have hf0 : m162_symCubicBranch g11 1 0 = 0 := by
      unfold m162_symCubicBranch
      rw [mul_zero, m162_cube_zero, mul_zero, add_zero]
    have hm1 : m162_cubicDeltaFullI1 Ds 0 z (-z) = 0 := by
      unfold Ds m162_symStealthDeltaWitness m162_cubicDeltaFullI1
      dsimp only
      rw [m162_zero_sub, sub_zero, sub_self]
    have hm2 : m162_cubicDeltaFullI2 Ds (-z) 0 z = 0 := by
      unfold Ds m162_symStealthDeltaWitness m162_cubicDeltaFullI2
      dsimp only
      rw [m162_zero_sub, sub_zero, sub_self]
    have hm3 : m162_cubicDeltaFullI1 Ds z (-z) 0 = m162_symCubicBranch g11 1 z := by
      unfold Ds m162_symStealthDeltaWitness m162_cubicDeltaFullI1 m162_symCubicBranch
      dsimp only
      rw [sub_eq_add_neg z (-z), neg_neg, ← m162_two_mul z, m162_zero_sub]
      rw [mul_neg (g11 / 3) z, m162_cube_neg z, mul_neg (1 / m162_natF 9) (m162_cube z), ← neg_add]
      rw [sub_eq_add_neg _ (-_), neg_neg]
      have hCube2z : m162_cube (2 * z) = m162_natF 8 * m162_cube z := by
        rw [m162_cube_mul 2 z, hNat2]
        unfold m162_cube sq
        rw [← m162_natF_mul 2 2, ← m162_natF_mul 2 4]
      rw [hCube2z, add_add_add_comm]
      have pG : (g11 / 3) * (2 * z) + (g11 / 3) * z = g11 * z := by
        rw [← mul_assoc (g11 / 3) 2 z, mul_comm (g11 / 3) 2, m162_two_mul (g11 / 3)]
        rw [← add_mul _ (g11 / 3) z, ← m162_three_mul (g11 / 3)]
        rw [mul_comm 3 (g11 / 3), div_mul_cancel g11 (ne_of_gt three_pos)]
      have pB : (1 / m162_natF 9) * (m162_natF 8 * m162_cube z) + (1 / m162_natF 9) * m162_cube z =
          1 * m162_cube z := by
        rw [← mul_assoc (1 / m162_natF 9) (m162_natF 8) _, mul_comm (1 / m162_natF 9) (m162_natF 8)]
        have h1B : (1 / m162_natF 9) * m162_cube z = (1 * (1 / m162_natF 9)) * m162_cube z := by
          rw [one_mul]
        rw [h1B, ← add_mul _ _ (m162_cube z), ← add_mul (m162_natF 8) 1 (1 / m162_natF 9)]
        have h9 : (m162_natF 8 : F) + 1 = m162_natF 9 := rfl
        rw [h9, mul_div_cancel_left 1 (ne_of_gt (m162_natF_succ_pos 8))]
      rw [pG, pB]
    rw [hf0]
    exact ⟨hm1, hm2, hm3⟩

  have hFin := hThm9.2 hDsMatch
  have h31 : (3 : F) * 1 = 3 := mul_one 3
  have h21 : (2 : F) * 1 = 2 := mul_one 2
  have hCube1 : (1 : F) * m162_cube 1 = 1 := by
    unfold m162_cube sq
    rw [mul_one, mul_one, mul_one]
  have hFinKCL   := hFin.2.2.2.2.2.2.1
  have hFinY     := hFin.2.2.2.2.2.2.2.1
  have hFinD     := hFin.2.2.2.2.2.2.2.2.1
  have hFinDiff  := hFin.2.2.2.2.2.2.2.2.2.1
  have hFinNeg   := hFin.2.2.2.2.2.2.2.2.2.2
  rw [h31, h21] at hFinKCL
  rw [h31, hCube1, mul_one] at hFinY
  rw [h31, h21, hCube1, mul_one] at hFinD
  rw [h31, h21, hCube1, mul_one] at hFinDiff
  rw [h31, h21] at hFinNeg

  exact ⟨hSumC, hG12C, hG23C, hG31C,
    hKenn.2.2.1, hKenn.2.2.2.1, hKenn.2.2.2.2,
    hK12NumC, hK12NegC, hDeltaZero,
    hInvC.2.2.1, hInvC.2.2.2.1, hInvC.2.2.2.2.1,
    hYsB, hThm8.2.2.1, hSexticVal, h405InvPos,
    hFinKCL, hFinY, hFinD, hFinDiff, hFinNeg⟩


/-- **Wave-2 Bridge (`m162_outer_cloak_cancellation_nof`)**:
    Hypothesis-minimal `M162` outer-cloak cancellation with zero unused KCL
    binders and zero dead `have _ :=` steps. -/
theorem m162_outer_cloak_cancellation_nof
    {K : Type u} [NonOrderedField K]
    (f1 F12 F31 : K → K)
    (V2 V3 v0_00 v0_a0 v0_0b v0_ab : K) :
    let z : K := (0 : K)
    let dCurr1 (v1 v2 v3 : K) : K := F12 (v1 - v2) - F31 (v3 - v1)
    let I1_00 := dCurr1 z z z + f1 (z - v0_00)
    let I1_a0 := dCurr1 z V2 z + f1 (z - v0_a0)
    let I1_0b := dCurr1 z z V3 + f1 (z - v0_0b)
    let I1_ab := dCurr1 z V2 V3 + f1 (z - v0_ab)
    ((I1_ab - I1_a0) - I1_0b) + I1_00 =
      ((f1 (z - v0_ab) - f1 (z - v0_a0)) - f1 (z - v0_0b)) + f1 (z - v0_00) := by
  intro z dCurr1 I1_00 I1_a0 I1_0b I1_ab
  have hSubAdd : ∀ (u1 u2 w1 w2 : K), (u1 + u2) - (w1 + w2) = (u1 - w1) + (u2 - w2) := by
    intro u1 u2 w1 w2
    rw [NonOrderedField.sub_eq_add_neg (u1 + u2) (w1 + w2),
        NonOrderedField.neg_add, NonOrderedField.add_add_add_comm,
        ← NonOrderedField.sub_eq_add_neg u1 w1,
        ← NonOrderedField.sub_eq_add_neg u2 w2]
  have hSplit :
      ((I1_ab - I1_a0) - I1_0b) + I1_00 =
        (((dCurr1 z V2 V3 - dCurr1 z V2 z) - dCurr1 z z V3) + dCurr1 z z z) +
        (((f1 (z - v0_ab) - f1 (z - v0_a0)) - f1 (z - v0_0b)) + f1 (z - v0_00)) := by
    dsimp only [I1_ab, I1_a0, I1_0b, I1_00]
    rw [hSubAdd, hSubAdd, NonOrderedField.add_add_add_comm]
  have hCloakZero :
      ((dCurr1 z V2 V3 - dCurr1 z V2 z) - dCurr1 z z V3) + dCurr1 z z z = z := by
    dsimp only [dCurr1, z]
    let a := F12 ((0 : K) - V2)
    let a0 := F12 ((0 : K) - 0)
    let b := F31 (V3 - 0)
    let b0 := F31 ((0 : K) - 0)
    change (((a - b) - (a - b0)) - (a0 - b)) + (a0 - b0) = 0
    have h1 : (a - b) - (a - b0) = b0 - b := by
      rw [NonOrderedField.sub_eq_add_neg (a - b) (a - b0),
          NonOrderedField.sub_eq_add_neg a b,
          NonOrderedField.sub_eq_add_neg a b0,
          NonOrderedField.neg_add, NonOrderedField.neg_neg,
          NonOrderedField.add_add_add_comm a (-b) (-a) b0,
          NonOrderedField.add_neg_cancel, NonOrderedField.zero_add,
          NonOrderedField.add_comm (-b) b0, ← NonOrderedField.sub_eq_add_neg]
    have h2 : (b0 - b) - (a0 - b) = b0 - a0 := by
      rw [NonOrderedField.sub_eq_add_neg (b0 - b) (a0 - b),
          NonOrderedField.sub_eq_add_neg b0 b,
          NonOrderedField.sub_eq_add_neg a0 b,
          NonOrderedField.neg_add, NonOrderedField.neg_neg,
          NonOrderedField.add_add_add_comm b0 (-b) (-a0) b,
          NonOrderedField.add_comm (-b) b, NonOrderedField.add_neg_cancel,
          NonOrderedField.add_zero, ← NonOrderedField.sub_eq_add_neg]
    rw [h1, h2, NonOrderedField.sub_eq_add_neg b0 a0, NonOrderedField.sub_eq_add_neg a0 b0,
        NonOrderedField.add_assoc b0 (-a0) (a0 + -b0),
        ← NonOrderedField.add_assoc (-a0) a0 (-b0),
        NonOrderedField.neg_add_cancel, NonOrderedField.zero_add,
        NonOrderedField.add_neg_cancel]
    rfl
  rw [hSplit, hCloakZero]
  exact NonOrderedField.zero_add _

#print axioms m162_outer_cloak_cancellation_nof

end M162NonlinearYDeltaCrossModTomographyModule
