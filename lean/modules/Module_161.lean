/-!
================================================================================
MODULE M161: INDUCTORLESS MARX–FAREY RC DISSIPATIVE ZENO HOLONOMY:
CONFORMAL SO(2, F) GIVENS ROTOR, CONSTRUCTIVE O(1/M) JOULE BUDGET,
4-CAPACITOR NON-ABELIAN SO(3, F) COMMUTATOR & MARX COCHAIN COMPRESSION
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks
(capacitor charge-voltage constitutive laws, positive Ohmic equilibrium, and
local supernode KCL charge continuity) over an arbitrary `OrderedField F`
(`Init`-only, zero external imports, zero custom axioms, zero `propext`,
zero `Quot.sound`, zero `Classical.choice`, zero `sorryAx`).
================================================================================
-/

section M161InductorlessRCDissipativeZenoHolonomyModule

/-- Constructive natural-number embedding into `OrderedField F`. -/
def m161_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m161_natF k + 1

/-- Stored electrostatic energy `E(v) = (∑_i C_i v_i^2) / 2` of an `N`-capacitor bank. -/
def m161_capBankEnergy {F : Type u} [OrderedField F] {N : Nat}
    (C v : Fin N → F) : F :=
  (finSum N (fun i => C i * sq (v i))) / 2

/-- Integrated step relaxation Joule heat `(∑_i C_i (v0_i - v1_i)^2) / 2` across an RC step. -/
def m161_capStepJouleLoss {F : Type u} [OrderedField F] {N : Nat}
    (C v0 v1 : Fin N → F) : F :=
  (finSum N (fun i => C i * sq (v0 i - v1 i))) / 2

/-- Cochain voltage synthesis `v_i = ∑_a B_{i,a} phi_a` across `V` equipotential resistive supernodes. -/
def m161_cochainVoltage {F : Type u} [OrderedField F] {N V : Nat}
    (B : Fin N → Fin V → F) (phi : Fin V → F) (i : Fin N) : F :=
  finSum V (fun a => B i a * phi a)

/-- Single series-loop passive RC projection `v0 - (⟨n, v0⟩ / ⟨n, n⟩) n` on `N` equal capacitors. -/
def m161_loopProjN {F : Type u} [OrderedField F] {N : Nat}
    (n v0 : Fin N → F) (i : Fin N) : F :=
  v0 i - (dot n v0 / dot n n) * n i

/-- Concrete 3-capacitor voltage vector `(x, y, z)` (logical `(x, y)` on `D_0`, ancilla `z`). -/
structure m161_Vec3 (F : Type u) where
  x : F
  y : F
  z : F

/-- Dot product on `m161_Vec3 F`. -/
def m161_dot3 {F : Type u} [OrderedField F] (u v : m161_Vec3 F) : F :=
  (u.x * v.x + u.y * v.y) + u.z * v.z

/-- Squared Euclidean norm on `m161_Vec3 F` (proportional to `2 * E / C0` for equal capacitors). -/
def m161_normSq3 {F : Type u} [OrderedField F] (u : m161_Vec3 F) : F :=
  m161_dot3 u u

/-- Equal-capacitor stored energy `(C0 * ‖v‖^2) / 2` on 3 capacitors. -/
def m161_energy3 {F : Type u} [OrderedField F] (C0 : F) (v : m161_Vec3 F) : F :=
  (C0 * m161_normSq3 v) / 2

/-- Single KVL loop passive RC orthogonal projection `v - (⟨n, v⟩ / ⟨n, n⟩) n` on 3 capacitors. -/
def m161_proj3 {F : Type u} [OrderedField F] (n v : m161_Vec3 F) : m161_Vec3 F :=
  { x := v.x - (m161_dot3 n v / m161_normSq3 n) * n.x
    y := v.y - (m161_dot3 n v / m161_normSq3 n) * n.y
    z := v.z - (m161_dot3 n v / m161_normSq3 n) * n.z }

/-- The 6-step passive RC octant holonomy cycle on 3 equal capacitors:
    `(1,0,1) → (1,0,0) → (1,1,0) → (0,1,0) → (0,1,1) → (0,0,1)`. -/
def m161_octantCycle3 {F : Type u} [OrderedField F] (v0 : m161_Vec3 F) : m161_Vec3 F :=
  m161_proj3 ⟨0, 0, 1⟩
    (m161_proj3 ⟨0, 1, 1⟩
      (m161_proj3 ⟨0, 1, 0⟩
        (m161_proj3 ⟨1, 1, 0⟩
          (m161_proj3 ⟨1, 0, 0⟩
            (m161_proj3 ⟨1, 0, 1⟩ v0)))))

/-- Vector addition on `m161_Vec3 F`. -/
def m161_add3 {F : Type u} [OrderedField F] (u v : m161_Vec3 F) : m161_Vec3 F :=
  ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

/-- Vector subtraction on `m161_Vec3 F`. -/
def m161_sub3 {F : Type u} [OrderedField F] (u v : m161_Vec3 F) : m161_Vec3 F :=
  ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

/-- Scalar multiplication on `m161_Vec3 F`. -/
def m161_smul3 {F : Type u} [OrderedField F] (a : F) (u : m161_Vec3 F) : m161_Vec3 F :=
  ⟨a * u.x, a * u.y, a * u.z⟩

/-- Rational Weierstrass cosine `(1 - u^2) / (1 + u^2)` over `OrderedField F`. -/
def m161_weierC {F : Type u} [OrderedField F] (u : F) : F :=
  (1 - sq u) / (1 + sq u)

/-- Rational Weierstrass sine `(2 * u) / (1 + u^2)` over `OrderedField F`. -/
def m161_weierS {F : Type u} [OrderedField F] (u : F) : F :=
  (2 * u) / (1 + sq u)

/-- Rotating unit normal `n_j = s_j e1 + c_j e2` along a great-circle geodesic plane. -/
def m161_arcNormal {F : Type u} [OrderedField F]
    (e1 e2 : m161_Vec3 F) (c s : Nat → F) (j : Nat) : m161_Vec3 F :=
  m161_add3 (m161_smul3 (s j) e1) (m161_smul3 (c j) e2)

/-- Rotating unit tangent `t_j = c_j e1 - s_j e2` orthogonal to `m161_arcNormal`. -/
def m161_arcTangent {F : Type u} [OrderedField F]
    (e1 e2 : m161_Vec3 F) (c s : Nat → F) (j : Nat) : m161_Vec3 F :=
  m161_sub3 (m161_smul3 (c j) e1) (m161_smul3 (s j) e2)

/-- Cumulative geodesic step-overlap attenuation factor `∏_{j=1}^K (c_{j-1} c_j + s_{j-1} s_j)`. -/
def m161_arcOverlapProd {F : Type u} [OrderedField F] (c s : Nat → F) : Nat → F
  | 0 => 1
  | k + 1 => m161_arcOverlapProd c s k * (c k * c (k + 1) + s k * s (k + 1))

/-- `K`-step passive RC projection product `P(n_K) ⋯ P(n_1)` along a geodesic arc. -/
def m161_arcTransport {F : Type u} [OrderedField F]
    (e1 e2 : m161_Vec3 F) (c s : Nat → F) : Nat → m161_Vec3 F → m161_Vec3 F
  | 0, v => v
  | k + 1, v => m161_proj3 (m161_arcNormal e1 e2 c s (k + 1)) (m161_arcTransport e1 e2 c s k v)

/-- Rational Weierstrass arc cosine schedule `c_j = m161_weierC (tau * (j / J))`. -/
def m161_weierArcC {F : Type u} [OrderedField F] (J : Nat) (tau : F) (j : Nat) : F :=
  m161_weierC (tau * (m161_natF j / m161_natF J))

/-- Rational Weierstrass arc sine schedule `s_j = m161_weierS (tau * (j / J))`. -/
def m161_weierArcS {F : Type u} [OrderedField F] (J : Nat) (tau : F) (j : Nat) : F :=
  m161_weierS (tau * (m161_natF j / m161_natF J))

/-- Single Spherical Lune passive RC holonomy (`3 * J` projections) starting along equatorial unit
    direction `(dx, dy)` (`dx^2 + dy^2 = 1`) and sweeping rational equatorial angle `tau`. -/
def m161_luneFromDir3 {F : Type u} [OrderedField F]
    (J : Nat) (tau dx dy : F) (v0 : m161_Vec3 F) : m161_Vec3 F :=
  m161_arcTransport ⟨0, 0, 1⟩
    ⟨dx * m161_weierC tau - dy * m161_weierS tau, dy * m161_weierC tau + dx * m161_weierS tau, 0⟩
    (m161_weierArcC J (1 : F)) (m161_weierArcS J (1 : F)) J
    (m161_arcTransport ⟨-dy, dx, 0⟩ ⟨dx, dy, 0⟩
      (m161_weierArcC J tau) (m161_weierArcS J tau) J
      (m161_arcTransport ⟨dx, dy, 0⟩ ⟨0, 0, 1⟩
        (m161_weierArcC J (1 : F)) (m161_weierArcS J (1 : F)) J v0))

/-- Canonical Single Lune starting along `(1, 0)` (`3 * J` passive RC projections). -/
def m161_singleLune3 {F : Type u} [OrderedField F]
    (J : Nat) (tau : F) (v0 : m161_Vec3 F) : m161_Vec3 F :=
  m161_luneFromDir3 J tau (1 : F) (0 : F) v0

/-- Isotropic Balanced Bi-Lune (`6 * J` passive RC projections): composes `m161_singleLune3`
    with a second lune starting along the orthogonal equatorial axis `(-s_tau, c_tau)`. -/
def m161_balancedBiLune3 {F : Type u} [OrderedField F]
    (J : Nat) (tau : F) (v0 : m161_Vec3 F) : m161_Vec3 F :=
  m161_luneFromDir3 J tau (-(m161_weierS tau)) (m161_weierC tau)
    (m161_singleLune3 J tau v0)

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC & ORDER HELPERS (ZERO AXIOMS)
-- ============================================================================

private theorem m161_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m161_natF (a + b) : F) = m161_natF a + m161_natF b
  | 0 => by
      have h0 : (m161_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m161_natF (a + Nat.succ b) : F) = m161_natF (a + b) + 1 := rfl
      have hsb : (m161_natF (Nat.succ b) : F) = m161_natF b + 1 := rfl
      rw [hs, hsb, m161_natF_add a b, add_assoc]

private theorem m161_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m161_natF (a * b) : F) = m161_natF a * m161_natF b
  | 0 => by
      have h0 : (m161_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m161_natF (a * Nat.succ b) : F) = m161_natF (a * b + a) := rfl
      have hsb : (m161_natF (Nat.succ b) : F) = m161_natF b + 1 := rfl
      rw [hm, m161_natF_add (a * b) a, m161_natF_mul a b, hsb, mul_add, mul_one]

private theorem m161_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m161_natF (Nat.succ k)
  | 0 => by
      have h1 : (m161_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m161_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m161_div_eq_of_mul_eq {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) (h : b * c = a) : a / b = c :=
  ((eq_div_iff_mul_eq hb).mpr h).symm

private theorem m161_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m161_div_add_div_same {F : Type u} [OrderedField F] (a b c : F) :
    a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← add_mul]

private theorem m161_div_sub_div_same {F : Type u} [OrderedField F] (a b c : F) :
    a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul]

private theorem m161_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m161_zero_div {F : Type u} [OrderedField F] (b : F) :
    (0 : F) / b = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m161_neg_div {F : Type u} [OrderedField F] (a b : F) :
    (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem m161_two_mul {F : Type u} [OrderedField F] (x : F) :
    (2 : F) * x = x + x := by
  have h2 : (2 : F) = 1 + 1 := rfl
  rw [h2, add_mul, one_mul]

private theorem m161_zero_sub {F : Type u} [OrderedField F] (a : F) :
    (0 : F) - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private theorem m161_div_one {F : Type u} [OrderedField F] (a : F) :
    a / 1 = a := by
  apply m161_div_eq_of_mul_eq (ne_of_gt OrderedField.zero_lt_one)
  exact one_mul a

private theorem m161_div_div {F : Type u} [OrderedField F]
    {b c : F} (a : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  apply Eq.symm
  apply m161_div_eq_of_mul_eq (mul_ne_zero hb hc)
  calc
    (b * c) * ((a / b) / c)
      = b * (c * ((a / b) / c)) := mul_assoc b c _
    _ = b * (a / b) := by rw [mul_div_cancel_left (a / b) hc]
    _ = a := mul_div_cancel_left a hb

private theorem m161_sub_half {F : Type u} [OrderedField F] (a : F) :
    a - a / 2 = a / 2 := by
  apply eq_of_mul_right_cancel two_ne_zero
  rw [sub_mul, div_mul_cancel a two_ne_zero, mul_comm a 2, m161_two_mul a, add_sub_cancel]

private theorem m161_sub_sub_same_left {F : Type u} [OrderedField F] (c x y : F) :
    (c - x) - (c - y) = y - x := by
  calc
    (c - x) - (c - y)
      = (c + (-x)) + (y - c) := by rw [sub_eq_add_neg (c - x) (c - y), neg_sub, sub_eq_add_neg c x]
    _ = ((-x) + c) + (y + (-c)) := by rw [add_comm c (-x), sub_eq_add_neg y c]
    _ = ((-x) + y) + (c + (-c)) := add_add_add_comm (-x) c y (-c)
    _ = y - x := by rw [add_neg_cancel c, add_zero, add_comm (-x) y, ← sub_eq_add_neg]

private theorem m161_pythagorean_orth_sq {F : Type u} [OrderedField F] (a b : F) :
    sq a - sq b = sq (a - b) + 2 * (b * (a - b)) := by
  unfold sq
  have h1 : (a - b) * (a - b) = (a * a - a * b) - (a * b - b * b) := by
    rw [sub_mul, mul_sub, mul_sub, mul_comm b a]
  have h2 : 2 * (b * (a - b)) = (a * b - b * b) + (a * b - b * b) := by
    rw [m161_two_mul, mul_sub, mul_comm b a]
  rw [h1, h2]
  apply Eq.symm
  calc
    ((a * a - a * b) - (a * b - b * b)) + ((a * b - b * b) + (a * b - b * b))
      = (((a * a - a * b) - (a * b - b * b)) + (a * b - b * b)) + (a * b - b * b) :=
        (add_assoc _ _ _).symm
    _ = (a * a - a * b) + (a * b - b * b) := by rw [sub_add_cancel]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem m161_vec3_ext {F : Type u} {u v : m161_Vec3 F}
    (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u
  cases v
  dsimp only at hx hy hz
  rw [hx, hy, hz]

private theorem m161_dot3_comm {F : Type u} [OrderedField F] (u v : m161_Vec3 F) :
    m161_dot3 u v = m161_dot3 v u := by
  unfold m161_dot3
  rw [mul_comm u.x v.x, mul_comm u.y v.y, mul_comm u.z v.z]

private theorem m161_dot3_add_right {F : Type u} [OrderedField F] (w u v : m161_Vec3 F) :
    m161_dot3 w (m161_add3 u v) = m161_dot3 w u + m161_dot3 w v := by
  unfold m161_dot3 m161_add3
  dsimp only
  rw [mul_add, mul_add, mul_add, add_add_add_comm (w.x * u.x) (w.x * v.x) (w.y * u.y) (w.y * v.y),
      add_add_add_comm]

private theorem m161_dot3_sub_right {F : Type u} [OrderedField F] (w u v : m161_Vec3 F) :
    m161_dot3 w (m161_sub3 u v) = m161_dot3 w u - m161_dot3 w v := by
  unfold m161_dot3 m161_sub3
  dsimp only
  rw [mul_sub, mul_sub, mul_sub, sub_add_sub_comm (w.x * u.x) (w.x * v.x) (w.y * u.y) (w.y * v.y),
      sub_add_sub_comm]

private theorem m161_dot3_smul_right {F : Type u} [OrderedField F] (w : m161_Vec3 F) (a : F) (u : m161_Vec3 F) :
    m161_dot3 w (m161_smul3 a u) = a * m161_dot3 w u := by
  unfold m161_dot3 m161_smul3
  dsimp only
  have h1 : w.x * (a * u.x) = a * (w.x * u.x) := by
    rw [← mul_assoc w.x a u.x, mul_comm w.x a, mul_assoc a w.x u.x]
  have h2 : w.y * (a * u.y) = a * (w.y * u.y) := by
    rw [← mul_assoc w.y a u.y, mul_comm w.y a, mul_assoc a w.y u.y]
  have h3 : w.z * (a * u.z) = a * (w.z * u.z) := by
    rw [← mul_assoc w.z a u.z, mul_comm w.z a, mul_assoc a w.z u.z]
  rw [h1, h2, h3, ← mul_add a (w.x * u.x) (w.y * u.y), ← mul_add a]

private theorem m161_dot3_add_left {F : Type u} [OrderedField F] (u v w : m161_Vec3 F) :
    m161_dot3 (m161_add3 u v) w = m161_dot3 u w + m161_dot3 v w := by
  rw [m161_dot3_comm (m161_add3 u v) w, m161_dot3_add_right, m161_dot3_comm w u, m161_dot3_comm w v]

private theorem m161_dot3_smul_left {F : Type u} [OrderedField F] (a : F) (u w : m161_Vec3 F) :
    m161_dot3 (m161_smul3 a u) w = a * m161_dot3 u w := by
  rw [m161_dot3_comm (m161_smul3 a u) w, m161_dot3_smul_right, m161_dot3_comm w u]

-- ============================================================================
-- THEOREM 1: MICROSCOPIC KCL + COCHAIN EQUILIBRIUM ORTHOGONAL PROJECTION LAW
-- ============================================================================
/-- **Theorem 1 (`m161_rc_cochain_equilibrium_orthogonal_projection_energy_law`)**:
    From raw capacitor charge continuity `dq i = C i * (v1 i - v0 i)`, zero-current Ohmic
    supernode equilibrium `v1 i = ∑_a B_{i,a} phi_a`, and local supernode KCL charge
    conservation `∑_i B_{i,a} dq_i = 0` ALONE (zero postulated projection or energy axioms):
    1. Exact `C`-orthogonality emerges: `∑_i C_i * (v1_i * (v0_i - v1_i)) = 0`.
    2. Exact Pythagorean electrostatic-to-Joule energy balance holds:
       `E(v0) - E(v1) = Q_diss(v0, v1) ≥ 0`.
    3. Any two equilibrium states `v1, v1'` satisfying the cochain and KCL laws for the
       same initial voltage `v0` are identical (`∀ i, v1 i = v1' i`). -/
theorem m161_rc_cochain_equilibrium_orthogonal_projection_energy_law
    {F : Type u} [OrderedField F] {N V : Nat}
    (C v0 v1 dq : Fin N → F)
    (B : Fin N → Fin V → F)
    (phi : Fin V → F)
    (hC : ∀ i : Fin N, (0 : F) < C i)
    (h_cap_law : ∀ i : Fin N, dq i = C i * (v1 i - v0 i))
    (h_cochain : ∀ i : Fin N, v1 i = m161_cochainVoltage B phi i)
    (h_kcl : ∀ a : Fin V, finSum N (fun i => B i a * dq i) = 0) :
    finSum N (fun i => C i * (v1 i * (v0 i - v1 i))) = 0 ∧
    m161_capBankEnergy C v0 - m161_capBankEnergy C v1 = m161_capStepJouleLoss C v0 v1 ∧
    (0 : F) ≤ m161_capStepJouleLoss C v0 v1 ∧
    (∀ (v1' dq' : Fin N → F) (phi' : Fin V → F),
      (∀ i : Fin N, dq' i = C i * (v1' i - v0 i)) →
      (∀ i : Fin N, v1' i = m161_cochainVoltage B phi' i) →
      (∀ a : Fin V, finSum N (fun i => B i a * dq' i) = 0) →
      ∀ i : Fin N, v1 i = v1' i) := by
  have h_cochain_orth : ∀ (phi_w : Fin V → F) (q : Fin N → F),
      (∀ a : Fin V, finSum N (fun i => B i a * q i) = 0) →
      finSum N (fun i => m161_cochainVoltage B phi_w i * q i) = 0 := by
    intro phi_w q hq
    unfold m161_cochainVoltage
    calc
      finSum N (fun i => finSum V (fun a => B i a * phi_w a) * q i)
        = finSum N (fun i => finSum V (fun a => phi_w a * (B i a * q i))) := by
            apply finSum_congr
            intro i
            rw [mul_comm _ (q i), mul_finSum V (q i)]
            apply finSum_congr
            intro a
            rw [← mul_assoc (q i) (B i a) (phi_w a), mul_comm (q i * B i a) (phi_w a),
                mul_comm (q i) (B i a)]
      _ = finSum V (fun a => finSum N (fun i => phi_w a * (B i a * q i))) :=
            finSum_comm N V _
      _ = finSum V (fun a => phi_w a * finSum N (fun i => B i a * q i)) := by
            apply finSum_congr
            intro a
            exact (mul_finSum N (phi_w a) _).symm
      _ = finSum V (fun _ => (0 : F)) := by
            apply finSum_congr
            intro a
            rw [hq a, mul_zero]
      _ = 0 := finSum_zero V

  have h_vdq : finSum N (fun i => v1 i * dq i) = 0 := by
    calc
      finSum N (fun i => v1 i * dq i)
        = finSum N (fun i => m161_cochainVoltage B phi i * dq i) :=
            finSum_congr (fun i => by rw [h_cochain i])
      _ = 0 := h_cochain_orth phi dq h_kcl

  have h_orth : finSum N (fun i => C i * (v1 i * (v0 i - v1 i))) = 0 := by
    have hneg : finSum N (fun i => C i * (v1 i * (v0 i - v1 i))) =
        -(finSum N (fun i => v1 i * dq i)) := by
      rw [← finSum_neg N]
      apply finSum_congr
      intro i
      rw [h_cap_law i]
      calc
        C i * (v1 i * (v0 i - v1 i))
          = v1 i * (C i * (v0 i - v1 i)) := by
              rw [← mul_assoc (C i) (v1 i) _, mul_comm (C i) (v1 i), mul_assoc (v1 i) (C i) _]
        _ = v1 i * (C i * (-(v1 i - v0 i))) := by rw [neg_sub (v1 i) (v0 i)]
        _ = -(v1 i * (C i * (v1 i - v0 i))) := by rw [mul_neg, mul_neg]
    rw [hneg, h_vdq, neg_zero]

  have h_pyth : m161_capBankEnergy C v0 - m161_capBankEnergy C v1 =
      m161_capStepJouleLoss C v0 v1 := by
    unfold m161_capBankEnergy m161_capStepJouleLoss
    rw [m161_div_sub_div_same, ← finSum_sub N]
    have h_sum_eq :
        finSum N (fun i => C i * sq (v0 i) - C i * sq (v1 i)) =
        finSum N (fun i => C i * sq (v0 i - v1 i)) +
          2 * finSum N (fun i => C i * (v1 i * (v0 i - v1 i))) := by
      rw [mul_finSum N 2, ← finSum_add N]
      apply finSum_congr
      intro i
      rw [← mul_sub (C i) (sq (v0 i)) (sq (v1 i)),
          m161_pythagorean_orth_sq (v0 i) (v1 i),
          mul_add (C i),
          ← mul_assoc 2 (C i) _, mul_comm 2 (C i), mul_assoc (C i) 2 _]
    rw [h_sum_eq, h_orth, mul_zero, add_zero]

  have h_loss_nn : (0 : F) ≤ m161_capStepJouleLoss C v0 v1 := by
    unfold m161_capStepJouleLoss
    rw [div_eq_mul_inv]
    exact mul_nonneg
      (finSum_nonneg N _ (fun i => mul_nonneg (le_of_lt (hC i)) (sq_nonneg _)))
      (le_of_lt (inv_pos two_pos))

  have h_uniq : ∀ (v1' dq' : Fin N → F) (phi' : Fin V → F),
      (∀ i : Fin N, dq' i = C i * (v1' i - v0 i)) →
      (∀ i : Fin N, v1' i = m161_cochainVoltage B phi' i) →
      (∀ a : Fin V, finSum N (fun i => B i a * dq' i) = 0) →
      ∀ i : Fin N, v1 i = v1' i := by
    intro v1' dq' phi' h_cap' h_coch' h_kcl' i0
    let phi_diff : Fin V → F := fun a => phi a - phi' a
    let dq_diff  : Fin N → F := fun i => dq i - dq' i
    have h_kcl_diff : ∀ a : Fin V, finSum N (fun i => B i a * dq_diff i) = 0 := by
      intro a
      calc
        finSum N (fun i => B i a * (dq i - dq' i))
          = finSum N (fun i => B i a * dq i - B i a * dq' i) :=
              finSum_congr (fun i => mul_sub _ _ _)
        _ = finSum N (fun i => B i a * dq i) - finSum N (fun i => B i a * dq' i) :=
              finSum_sub N _ _
        _ = 0 := by rw [h_kcl a, h_kcl' a, sub_self]
    have h_orth_diff := h_cochain_orth phi_diff dq_diff h_kcl_diff
    have h_sum_sq_zero : finSum N (fun i => C i * sq (v1 i - v1' i)) = 0 := by
      rw [← h_orth_diff]
      apply finSum_congr
      intro i
      have hw : m161_cochainVoltage B phi_diff i = v1 i - v1' i := by
        rw [h_cochain i, h_coch' i]
        unfold m161_cochainVoltage
        rw [← finSum_sub V]
        exact finSum_congr (fun a => mul_sub (B i a) (phi a) (phi' a))
      have hqd : dq_diff i = C i * (v1 i - v1' i) := by
        show dq i - dq' i = C i * (v1 i - v1' i)
        rw [h_cap_law i, h_cap' i, ← mul_sub (C i)]
        have hsub : (v1 i - v0 i) - (v1' i - v0 i) = v1 i - v1' i := by
          rw [sub_eq_add_neg (v1 i - v0 i) (v1' i - v0 i), neg_sub (v1' i) (v0 i),
              sub_add_sub_cancel (v1 i) (v0 i) (v1' i)]
        rw [hsub]
      rw [hw, hqd]
      unfold sq
      rw [← mul_assoc (v1 i - v1' i) (C i) _, mul_comm (v1 i - v1' i) (C i),
          mul_assoc (C i) (v1 i - v1' i) _]
    cases OrderedField.lt_trichotomy (v1 i0) (v1' i0) with
    | inl hlt =>
      have h_diff_ne : v1 i0 - v1' i0 ≠ 0 :=
        fun hz => OrderedField.lt_irrefl (v1 i0) ((sub_eq_zero_iff.mp hz) ▸ hlt)
      have h_pos_at : (0 : F) < C i0 * sq (v1 i0 - v1' i0) :=
        OrderedField.mul_pos (hC i0) (sq_pos_of_ne_zero h_diff_ne)
      have h_sum_pos : (0 : F) < finSum N (fun i => C i * sq (v1 i - v1' i)) :=
        finSum_pos_of_pos_at N _ (fun i => mul_nonneg (le_of_lt (hC i)) (sq_nonneg _)) i0 h_pos_at
      rw [h_sum_sq_zero] at h_sum_pos
      exact False.elim (OrderedField.lt_irrefl 0 h_sum_pos)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have h_diff_ne : v1 i0 - v1' i0 ≠ 0 :=
          fun hz => OrderedField.lt_irrefl (v1 i0) ((sub_eq_zero_iff.mp hz).symm ▸ hgt)
        have h_pos_at : (0 : F) < C i0 * sq (v1 i0 - v1' i0) :=
          OrderedField.mul_pos (hC i0) (sq_pos_of_ne_zero h_diff_ne)
        have h_sum_pos : (0 : F) < finSum N (fun i => C i * sq (v1 i - v1' i)) :=
          finSum_pos_of_pos_at N _ (fun i => mul_nonneg (le_of_lt (hC i)) (sq_nonneg _)) i0 h_pos_at
        rw [h_sum_sq_zero] at h_sum_pos
        exact False.elim (OrderedField.lt_irrefl 0 h_sum_pos)

  exact ⟨h_orth, h_pyth, h_loss_nn, h_uniq⟩

-- ============================================================================
-- THEOREM 2: SINGLE SERIES-KVL LOOP HOUSEHOLDER ORTHOGONAL PROJECTION
-- ============================================================================
/-- **Theorem 2 (`m161_single_series_kvl_loop_householder_projection`)**:
    In an `N`-capacitor bank of equal capacitance `C0 > 0`, suppose a passive switch phase
    wires a single resistive series loop with signed winding vector `n : Fin N → F` (`⟨n, n⟩ > 0`),
    so that the same integrated loop charge `q_loop` traverses all series branches
    (`∀ i, C0 * (v1 i - v0 i) = -(n i * q_loop)`) and steady-state resistor drop vanishes
    (`dot n v1 = 0`). Then:
    1. `q_loop = (C0 * dot n v0) / dot n n` and `v1 i = m161_loopProjN n v0 i` emerge uniquely.
    2. `m161_loopProjN n` is nullspace-annihilating (`dot n (P v0) = 0`), idempotent (`P (P v0) = P v0`),
       and self-adjoint (`dot (P x) y = dot x (P y)`).
    3. Exact closed-form step Joule heat holds:
       `E(v0) - E(v1) = (C0 * (dot n v0)^2) / (2 * dot n n) ≥ 0`. -/
theorem m161_single_series_kvl_loop_householder_projection
    {F : Type u} [OrderedField F] {N : Nat}
    (C0 q_loop : F) (n v0 v1 : Fin N → F)
    (hC0 : (0 : F) < C0)
    (hnn : (0 : F) < dot n n)
    (h_series_charge : ∀ i : Fin N, C0 * (v1 i - v0 i) = -(n i * q_loop))
    (h_res_eq : dot n v1 = 0) :
    q_loop = (C0 * dot n v0) / dot n n ∧
    (∀ i : Fin N, v1 i = m161_loopProjN n v0 i) ∧
    dot n (m161_loopProjN n v0) = 0 ∧
    (∀ i : Fin N, m161_loopProjN n (m161_loopProjN n v0) i = m161_loopProjN n v0 i) ∧
    (∀ x y : Fin N → F, dot (m161_loopProjN n x) y = dot x (m161_loopProjN n y)) ∧
    m161_capBankEnergy (fun _ => C0) v0 - m161_capBankEnergy (fun _ => C0) v1 =
      (C0 * sq (dot n v0)) / (2 * dot n n) := by
  have hC0Ne : C0 ≠ 0 := ne_of_gt hC0
  have hnnNe : dot n n ≠ 0 := ne_of_gt hnn

  have hv1_from_q : ∀ i : Fin N, v1 i = v0 i - (q_loop / C0) * n i := by
    intro i
    have h1 : v1 i - v0 i = -((q_loop / C0) * n i) := by
      apply eq_of_mul_right_cancel hC0Ne
      calc
        (v1 i - v0 i) * C0
          = C0 * (v1 i - v0 i) := mul_comm _ C0
        _ = -(n i * q_loop) := h_series_charge i
        _ = -((q_loop / C0) * n i) * C0 := by
            rw [neg_mul, mul_comm (q_loop / C0) (n i), mul_assoc (n i) (q_loop / C0) C0,
                div_mul_cancel q_loop hC0Ne]
    calc
      v1 i = (v1 i - v0 i) + v0 i := (sub_add_cancel (v1 i) (v0 i)).symm
      _ = v0 i + (-((q_loop / C0) * n i)) := by rw [h1, add_comm]
      _ = v0 i - (q_loop / C0) * n i := (sub_eq_add_neg _ _).symm

  have h_dot_shift : ∀ (x : Fin N → F) (s : F),
      dot n (fun i => x i - s * n i) = dot n x - s * dot n n := by
    intro x s
    unfold dot
    calc
      finSum N (fun i => n i * (x i - s * n i))
        = finSum N (fun i => n i * x i - s * (n i * n i)) := by
            apply finSum_congr
            intro i
            rw [mul_sub, ← mul_assoc (n i) s (n i), mul_comm (n i) s, mul_assoc s (n i) (n i)]
      _ = finSum N (fun i => n i * x i) - finSum N (fun i => s * (n i * n i)) :=
            finSum_sub N _ _
      _ = finSum N (fun i => n i * x i) - s * finSum N (fun i => n i * n i) := by
            rw [← mul_finSum N s]

  have h_dot_v1 : dot n v1 = dot n v0 - (q_loop / C0) * dot n n := by
    calc
      dot n v1 = dot n (fun i => v0 i - (q_loop / C0) * n i) :=
        finSum_congr (fun i => by rw [hv1_from_q i])
      _ = dot n v0 - (q_loop / C0) * dot n n := h_dot_shift v0 (q_loop / C0)

  have h_qdiv : q_loop / C0 = dot n v0 / dot n n := by
    have hz : dot n v0 - (q_loop / C0) * dot n n = 0 := h_dot_v1.symm.trans h_res_eq
    have heq : dot n v0 = (q_loop / C0) * dot n n := sub_eq_zero_iff.mp hz
    apply (eq_div_iff_mul_eq hnnNe).mpr
    rw [mul_comm (dot n n) (q_loop / C0)]
    exact heq.symm

  have hq : q_loop = (C0 * dot n v0) / dot n n := by
    calc
      q_loop = C0 * (q_loop / C0) := (mul_div_cancel_left q_loop hC0Ne).symm
      _ = C0 * (dot n v0 / dot n n) := by rw [h_qdiv]
      _ = (C0 * dot n v0) / dot n n := m161_mul_div_assoc C0 (dot n v0) (dot n n)

  have hv1 : ∀ i : Fin N, v1 i = m161_loopProjN n v0 i := by
    intro i
    unfold m161_loopProjN
    rw [hv1_from_q i, h_qdiv]

  have h_null : dot n (m161_loopProjN n v0) = 0 := by
    unfold m161_loopProjN
    rw [h_dot_shift v0 (dot n v0 / dot n n), div_mul_cancel (dot n v0) hnnNe, sub_self]

  have h_idem : ∀ i : Fin N, m161_loopProjN n (m161_loopProjN n v0) i = m161_loopProjN n v0 i := by
    intro i
    show m161_loopProjN n v0 i - (dot n (m161_loopProjN n v0) / dot n n) * n i = m161_loopProjN n v0 i
    rw [h_null, m161_zero_div, zero_mul, sub_zero]

  have h_self_adj : ∀ x y : Fin N → F, dot (m161_loopProjN n x) y = dot x (m161_loopProjN n y) := by
    intro x y
    let nx := dot n x
    let ny := dot n y
    let nn := dot n n
    have hL : dot (m161_loopProjN n x) y = dot x y - (nx / nn) * ny := by
      unfold m161_loopProjN dot
      calc
        finSum N (fun k => (x k - (nx / nn) * n k) * y k)
          = finSum N (fun k => x k * y k - (nx / nn) * (n k * y k)) :=
              finSum_congr (fun k => by rw [sub_mul, mul_assoc])
        _ = finSum N (fun k => x k * y k) - (nx / nn) * ny := by
              rw [finSum_sub N, ← mul_finSum N (nx / nn)]
              rfl
    have hR : dot x (m161_loopProjN n y) = dot x y - (ny / nn) * nx := by
      unfold m161_loopProjN dot
      calc
        finSum N (fun k => x k * (y k - (ny / nn) * n k))
          = finSum N (fun k => x k * y k - (ny / nn) * (n k * x k)) :=
              finSum_congr (fun k => by
                rw [mul_sub, mul_comm (x k) ((ny / nn) * n k),
                    mul_assoc (ny / nn) (n k) (x k)])
        _ = finSum N (fun k => x k * y k) - (ny / nn) * nx := by
              rw [finSum_sub N, ← mul_finSum N (ny / nn)]
              rfl
    have hSymProd : (nx / nn) * ny = (ny / nn) * nx := by
      rw [mul_comm (nx / nn) ny, m161_mul_div_assoc ny nx nn,
          mul_comm (ny / nn) nx, m161_mul_div_assoc nx ny nn, mul_comm ny nx]
    rw [hL, hR, hSymProd]

  have h_energy : m161_capBankEnergy (fun _ => C0) v0 - m161_capBankEnergy (fun _ => C0) v1 =
      (C0 * sq (dot n v0)) / (2 * dot n n) := by
    let s := dot n v0 / dot n n
    have h_orth_v1 : finSum N (fun i => v1 i * (v0 i - v1 i)) = 0 := by
      have hdiff : ∀ i : Fin N, v0 i - v1 i = s * n i := by
        intro i
        rw [hv1 i]
        unfold m161_loopProjN
        show v0 i - (v0 i - s * n i) = s * n i
        rw [sub_eq_add_neg (v0 i) (v0 i - s * n i), neg_sub (v0 i) (s * n i),
            add_comm (v0 i) (s * n i - v0 i), sub_add_cancel]
      calc
        finSum N (fun i => v1 i * (v0 i - v1 i))
          = finSum N (fun i => s * (n i * v1 i)) :=
              finSum_congr (fun i => by
                rw [hdiff i, ← mul_assoc (v1 i) s (n i), mul_comm (v1 i) s,
                    mul_assoc s (v1 i) (n i), mul_comm (v1 i) (n i)])
        _ = s * dot n v1 := (mul_finSum N s _).symm
        _ = 0 := by rw [h_res_eq, mul_zero]
    unfold m161_capBankEnergy
    rw [m161_div_sub_div_same, ← mul_finSum N C0, ← mul_finSum N C0, ← mul_sub C0]
    have h_sq_diff : finSum N (fun i => sq (v0 i)) - finSum N (fun i => sq (v1 i)) =
        sq (dot n v0) / dot n n := by
      rw [← finSum_sub N]
      have h_py : finSum N (fun i => sq (v0 i) - sq (v1 i)) =
          finSum N (fun i => sq (v0 i - v1 i)) + 2 * finSum N (fun i => v1 i * (v0 i - v1 i)) := by
        rw [mul_finSum N 2, ← finSum_add N]
        exact finSum_congr (fun i => m161_pythagorean_orth_sq (v0 i) (v1 i))
      rw [h_py, h_orth_v1, mul_zero, add_zero]
      have h_norm_diff : finSum N (fun i => sq (v0 i - v1 i)) = sq s * dot n n := by
        calc
          finSum N (fun i => sq (v0 i - v1 i))
            = finSum N (fun i => sq s * (n i * n i)) := by
                apply finSum_congr
                intro i
                rw [hv1 i]
                unfold m161_loopProjN
                have hd : v0 i - (v0 i - s * n i) = s * n i := by
                  rw [sub_eq_add_neg (v0 i) (v0 i - s * n i), neg_sub (v0 i) (s * n i),
                      add_comm (v0 i) (s * n i - v0 i), sub_add_cancel]
                rw [hd]
                unfold sq
                exact mul_mul_mul_comm s (n i) s (n i)
          _ = sq s * dot n n := (mul_finSum N (sq s) _).symm
      rw [h_norm_diff]
      unfold sq
      calc
        (s * s) * dot n n = s * (s * dot n n) := mul_assoc s s (dot n n)
        _ = (dot n v0 / dot n n) * dot n v0 := by
            show (dot n v0 / dot n n) * ((dot n v0 / dot n n) * dot n n) = _
            rw [div_mul_cancel (dot n v0) hnnNe]
        _ = (dot n v0 * dot n v0) / dot n n := by
            rw [mul_comm (dot n v0 / dot n n) (dot n v0), m161_mul_div_assoc]
    rw [h_sq_diff, m161_mul_div_assoc C0 (sq (dot n v0)) (dot n n),
        m161_div_div (C0 * sq (dot n v0)) hnnNe two_ne_zero, mul_comm (dot n n) 2]

  exact ⟨hq, hv1, h_null, h_idem, h_self_adj, h_energy⟩

-- ============================================================================
-- THEOREM 3: 3-CAPACITOR 90-DEGREE OCTANT ROTOR & ISOTROPIC 180-DEGREE INVERTER
-- ============================================================================
/-- **Theorem 3 (`m161_three_cap_octant_holonomy_90deg_rotor_and_180deg_inverter`)**:
    On ONLY 3 equal capacitors initialized in `D_0 = {(vx, vy, 0)}`, the 6-step passive RC
    octant cycle `m161_octantCycle3` (using zero inductors and zero active sources):
    1. Maps `(vx, vy, 0) ↦ (-vy / 2, vx / 4, 0)` (an exact 90-degree rotation with zero
       residual ancilla charge `z = 0`), strictly inverting any `vy > 0` into `x < 0`.
    2. Repeated twice (12 passive RC steps), maps `(vx, vy, 0) ↦ (-vx / 8, -vy / 8, 0)`
       — an exact isotropic `-(1/8) I_2` full 180-degree polarity inversion of every 2D state! -/
theorem m161_three_cap_octant_holonomy_90deg_rotor_and_180deg_inverter
    {F : Type u} [OrderedField F] (vx vy : F) :
    m161_octantCycle3 ⟨vx, vy, 0⟩ = ⟨-(vy / 2), vx / 4, 0⟩ ∧
    m161_octantCycle3 (m161_octantCycle3 ⟨vx, vy, 0⟩) =
      ⟨-(vx / (2 * 4)), -(vy / (2 * 4)), 0⟩ ∧
    ((0 : F) < vy → (m161_octantCycle3 ⟨vx, vy, 0⟩).x < 0) := by
  have h2Ne : (2 : F) ≠ 0 := two_ne_zero
  have h4Eq : (2 : F) * 2 = 4 := by
    rw [m161_two_mul 2]
    rfl

  have h_cycle : ∀ (a b : F), m161_octantCycle3 ⟨a, b, 0⟩ = ⟨-(b / 2), a / 4, 0⟩ := by
    intro a b
    have h_n1 : m161_normSq3 (⟨1, 0, 1⟩ : m161_Vec3 F) = 2 := by
      show ((1 : F) * 1 + 0 * 0) + 1 * 1 = 1 + 1
      rw [mul_one, mul_zero, add_zero]
    have h_d1 : m161_dot3 ⟨1, 0, 1⟩ ⟨a, b, 0⟩ = a := by
      show ((1 : F) * a + 0 * b) + 1 * 0 = a
      rw [one_mul, zero_mul, mul_zero, add_zero, add_zero]
    have hv1 : m161_proj3 ⟨1, 0, 1⟩ ⟨a, b, 0⟩ = ⟨a / 2, b, -(a / 2)⟩ := by
      unfold m161_proj3
      dsimp only
      rw [h_d1, h_n1, mul_one, mul_zero, sub_zero, m161_zero_sub, m161_sub_half]

    have h_n2 : m161_normSq3 (⟨1, 0, 0⟩ : m161_Vec3 F) = 1 := by
      show ((1 : F) * 1 + 0 * 0) + 0 * 0 = 1
      rw [mul_one, mul_zero, add_zero, add_zero]
    have h_d2 : m161_dot3 ⟨1, 0, 0⟩ ⟨a / 2, b, -(a / 2)⟩ = a / 2 := by
      show ((1 : F) * (a / 2) + 0 * b) + 0 * (-(a / 2)) = a / 2
      rw [one_mul, zero_mul, zero_mul, add_zero, add_zero]
    have hv2 : m161_proj3 ⟨1, 0, 0⟩ ⟨a / 2, b, -(a / 2)⟩ = ⟨0, b, -(a / 2)⟩ := by
      unfold m161_proj3
      dsimp only
      rw [h_d2, h_n2, m161_div_one, mul_one, mul_zero, sub_self, sub_zero, sub_zero]

    have h_n3 : m161_normSq3 (⟨1, 1, 0⟩ : m161_Vec3 F) = 2 := by
      show ((1 : F) * 1 + 1 * 1) + 0 * 0 = 1 + 1
      rw [mul_one, mul_zero, add_zero]
    have h_d3 : m161_dot3 ⟨1, 1, 0⟩ ⟨0, b, -(a / 2)⟩ = b := by
      show ((1 : F) * 0 + 1 * b) + 0 * (-(a / 2)) = b
      rw [mul_zero, one_mul, zero_mul, zero_add, add_zero]
    have hv3 : m161_proj3 ⟨1, 1, 0⟩ ⟨0, b, -(a / 2)⟩ = ⟨-(b / 2), b / 2, -(a / 2)⟩ := by
      unfold m161_proj3
      dsimp only
      rw [h_d3, h_n3, mul_one, mul_zero, m161_zero_sub, m161_sub_half, sub_zero]

    have h_n4 : m161_normSq3 (⟨0, 1, 0⟩ : m161_Vec3 F) = 1 := by
      show ((0 : F) * 0 + 1 * 1) + 0 * 0 = 1
      rw [mul_zero, mul_one, zero_add, add_zero]
    have h_d4 : m161_dot3 ⟨0, 1, 0⟩ ⟨-(b / 2), b / 2, -(a / 2)⟩ = b / 2 := by
      show ((0 : F) * (-(b / 2)) + 1 * (b / 2)) + 0 * (-(a / 2)) = b / 2
      rw [zero_mul, one_mul, zero_mul, zero_add, add_zero]
    have hv4 : m161_proj3 ⟨0, 1, 0⟩ ⟨-(b / 2), b / 2, -(a / 2)⟩ = ⟨-(b / 2), 0, -(a / 2)⟩ := by
      unfold m161_proj3
      dsimp only
      rw [h_d4, h_n4, m161_div_one, mul_zero, mul_one, sub_zero, sub_self, sub_zero]

    have h_n5 : m161_normSq3 (⟨0, 1, 1⟩ : m161_Vec3 F) = 2 := by
      show ((0 : F) * 0 + 1 * 1) + 1 * 1 = 1 + 1
      rw [mul_zero, mul_one, zero_add]
    have h_d5 : m161_dot3 ⟨0, 1, 1⟩ ⟨-(b / 2), 0, -(a / 2)⟩ = -(a / 2) := by
      show ((0 : F) * (-(b / 2)) + 1 * 0) + 1 * (-(a / 2)) = -(a / 2)
      rw [zero_mul, mul_zero, one_mul, add_zero, zero_add]
    have h_div22 : (a / 2) / 2 = a / 4 := by
      rw [m161_div_div a h2Ne h2Ne, h4Eq]
    have hv5 : m161_proj3 ⟨0, 1, 1⟩ ⟨-(b / 2), 0, -(a / 2)⟩ = ⟨-(b / 2), a / 4, -(a / 4)⟩ := by
      unfold m161_proj3
      dsimp only
      rw [h_d5, h_n5, m161_neg_div, h_div22, mul_zero, mul_one, sub_zero, m161_zero_sub, neg_neg]
      have hz5 : -(a / 2) - (-(a / 4)) = -(a / 4) := by
        rw [sub_eq_add_neg (-(a / 2)) (-(a / 4)), neg_neg]
        have ha2 : a / 2 = a / 4 + a / 4 := by
          rw [← h_div22]
          apply eq_of_mul_right_cancel h2Ne
          rw [add_mul, div_mul_cancel (a / 2) h2Ne, ← m161_two_mul (a / 2), mul_comm 2 (a / 2)]
        rw [ha2, neg_add, add_assoc, neg_add_cancel, add_zero]
      rw [hz5]

    have h_n6 : m161_normSq3 (⟨0, 0, 1⟩ : m161_Vec3 F) = 1 := by
      show ((0 : F) * 0 + 0 * 0) + 1 * 1 = 1
      rw [mul_zero, mul_one, add_zero, zero_add]
    have h_d6 : m161_dot3 ⟨0, 0, 1⟩ ⟨-(b / 2), a / 4, -(a / 4)⟩ = -(a / 4) := by
      show ((0 : F) * (-(b / 2)) + 0 * (a / 4)) + 1 * (-(a / 4)) = -(a / 4)
      rw [zero_mul, zero_mul, one_mul, add_zero, zero_add]
    have hv6 : m161_proj3 ⟨0, 0, 1⟩ ⟨-(b / 2), a / 4, -(a / 4)⟩ = ⟨-(b / 2), a / 4, 0⟩ := by
      unfold m161_proj3
      dsimp only
      rw [h_d6, h_n6, m161_div_one, mul_zero, mul_one, sub_zero, sub_zero, sub_self]

    unfold m161_octantCycle3
    rw [hv1, hv2, hv3, hv4, hv5, hv6]

  have h_one := h_cycle vx vy
  have h_two : m161_octantCycle3 (m161_octantCycle3 ⟨vx, vy, 0⟩) =
      ⟨-(vx / (2 * 4)), -(vy / (2 * 4)), 0⟩ := by
    rw [h_one, h_cycle (-(vy / 2)) (vx / 4),
        m161_div_div vx four_ne_zero h2Ne, mul_comm 4 2,
        m161_neg_div, m161_div_div vy h2Ne four_ne_zero]

  have h_inv_sign : (0 : F) < vy → (m161_octantCycle3 ⟨vx, vy, 0⟩).x < 0 := by
    intro hvy
    rw [h_one]
    show -(vy / 2) < 0
    have hpos : (0 : F) < vy / 2 := div_pos hvy two_pos
    have h1 := OrderedField.add_lt_add_left hpos (-(vy / 2))
    rw [add_zero, neg_add_cancel] at h1
    exact h1

  exact ⟨h_one, h_two, h_inv_sign⟩

-- ============================================================================
-- THEOREM 4: TWO-STEP PASSIVE RC TRANSFER QUARTER-ENERGY CEILING (NO-GO BASELINE)
-- ============================================================================
/-- **Theorem 4 (`m161_two_step_passive_rc_transfer_quarter_energy_ceiling`)**:
    Classical passive RC baseline barriers:
    1. Direct 1-step equal-capacitor charge sharing from `(V0, 0, 0)` via `n = (1, -1, 0)`
       yields `(V0 / 2, V0 / 2, 0)` and dissipates 50% of initial energy (`‖v1‖^2 = V0^2 / 2`).
    2. ANY 2-step passive RC transfer on 3 equal capacitors starting from `(0, V0, 0)`
       (`C2` charged to `V0`, `C1` and `C3` at `0`), applying ANY intermediate passive loop
       projection `P_n` (`0 < ‖n‖^2`) followed by readout projection `P_{(0,0,1)}` onto `D_0`,
       satisfies `4 * x_out^2 ≤ V0^2` — at most 25% (`1/4`) of initial energy can EVER reach `C1`
       in a single intermediate projection. -/
theorem m161_two_step_passive_rc_transfer_quarter_energy_ceiling
    {F : Type u} [OrderedField F] (V0 : F) (n : m161_Vec3 F)
    (hn : (0 : F) < m161_normSq3 n) :
    m161_proj3 ⟨1, -1, 0⟩ ⟨V0, 0, 0⟩ = ⟨V0 / 2, V0 / 2, 0⟩ ∧
    m161_normSq3 (m161_proj3 ⟨1, -1, 0⟩ ⟨V0, 0, 0⟩) = sq V0 / 2 ∧
    4 * sq (m161_proj3 ⟨0, 0, 1⟩ (m161_proj3 n ⟨0, V0, 0⟩)).x ≤ sq V0 := by
  have h2Ne : (2 : F) ≠ 0 := two_ne_zero
  have hnNe : m161_normSq3 n ≠ 0 := ne_of_gt hn

  have h_n12 : m161_normSq3 (⟨1, -1, 0⟩ : m161_Vec3 F) = 2 := by
    show ((1 : F) * 1 + (-1) * (-1)) + 0 * 0 = 1 + 1
    rw [mul_one, neg_mul_neg, mul_one, mul_zero, add_zero]
  have h_d12 : m161_dot3 ⟨1, -1, 0⟩ ⟨V0, 0, 0⟩ = V0 := by
    show ((1 : F) * V0 + (-1) * 0) + 0 * 0 = V0
    rw [one_mul, mul_zero, mul_zero, add_zero, add_zero]
  have h_share : m161_proj3 ⟨1, -1, 0⟩ ⟨V0, 0, 0⟩ = ⟨V0 / 2, V0 / 2, 0⟩ := by
    unfold m161_proj3
    dsimp only
    rw [h_d12, h_n12, mul_one, mul_neg, mul_one, mul_zero,
        m161_sub_half, m161_zero_sub, neg_neg, sub_zero]

  have h_share_norm : m161_normSq3 (m161_proj3 ⟨1, -1, 0⟩ ⟨V0, 0, 0⟩) = sq V0 / 2 := by
    rw [h_share]
    show ((V0 / 2) * (V0 / 2) + (V0 / 2) * (V0 / 2)) + 0 * 0 = (V0 * V0) / 2
    rw [mul_zero, add_zero, m161_div_mul_div V0 V0 h2Ne h2Ne, m161_div_add_div_same]
    have h2v : V0 * V0 + V0 * V0 = (V0 * V0) * 2 := by
      rw [mul_comm (V0 * V0) 2, m161_two_mul]
    rw [h2v]
    apply m161_div_eq_of_mul_eq (mul_ne_zero h2Ne h2Ne)
    calc
      (2 * 2) * ((V0 * V0) / 2) = 2 * (2 * ((V0 * V0) / 2)) := mul_assoc 2 2 _
      _ = 2 * (V0 * V0) := by rw [mul_div_cancel_left (V0 * V0) h2Ne]
      _ = (V0 * V0) * 2 := mul_comm 2 (V0 * V0)

  have h_xout : (m161_proj3 ⟨0, 0, 1⟩ (m161_proj3 n ⟨0, V0, 0⟩)).x =
      -((n.x * n.y * V0) / m161_normSq3 n) := by
    unfold m161_proj3
    dsimp only
    rw [mul_zero, sub_zero]
    have h_dn : m161_dot3 n ⟨0, V0, 0⟩ = n.y * V0 := by
      show (n.x * 0 + n.y * V0) + n.z * 0 = n.y * V0
      rw [mul_zero, mul_zero, zero_add, add_zero]
    rw [h_dn, m161_zero_sub, mul_comm ((n.y * V0) / m161_normSq3 n) n.x,
        m161_mul_div_assoc n.x (n.y * V0) (m161_normSq3 n),
        ← mul_assoc n.x n.y V0]

  have h_quarter : 4 * sq (m161_proj3 ⟨0, 0, 1⟩ (m161_proj3 n ⟨0, V0, 0⟩)).x ≤ sq V0 := by
    rw [h_xout]
    have h_sq_neg_val : sq (-((n.x * n.y * V0) / m161_normSq3 n)) =
        (sq (n.x * n.y) * sq V0) / sq (m161_normSq3 n) := by
      unfold sq
      rw [neg_mul_neg, m161_div_mul_div _ _ hnNe hnNe,
          mul_mul_mul_comm (n.x * n.y) V0 (n.x * n.y) V0]
    rw [h_sq_neg_val]
    apply hyst_sub_nonneg_iff.mp
    let A := sq n.x
    let B := sq n.y
    let C := sq n.z
    have h_norm_abc : m161_normSq3 n = (A + B) + C := rfl
    have h_nxny : sq (n.x * n.y) = A * B := mul_mul_mul_comm n.x n.y n.x n.y
    have h_sos : sq ((A + B) + C) - 4 * (A * B) =
        sq (A - B) + C * (2 * (A + B) + C) := by
      have h_ab4 : sq (A + B) - 4 * (A * B) = sq (A - B) := by
        unfold sq
        have h4 : (4 : F) * (A * B) = (A * B + A * B) + (A * B + A * B) := by
          have h422 : (4 : F) = 2 + 2 := rfl
          rw [h422, add_mul, m161_two_mul]
        have h_plus : (A + B) * (A + B) = (A * A + B * B) + (A * B + A * B) := by
          rw [add_mul, mul_add, mul_add, mul_comm B A,
              add_comm (A * B) (B * B), add_add_add_comm]
        have h_minus : (A - B) * (A - B) = (A * A + B * B) - (A * B + A * B) := by
          rw [sub_mul, mul_sub, mul_sub, mul_comm B A,
              sub_eq_add_neg (A * A - A * B) _, neg_sub,
              sub_add_sub_comm (A * A) (A * B) (B * B) (A * B)]
        rw [h_plus, h_minus, h4,
            sub_eq_add_neg ((A * A + B * B) + (A * B + A * B)) _,
            neg_add ((A * B + A * B)) ((A * B + A * B)),
            add_assoc (A * A + B * B) _ _,
            ← add_assoc (A * B + A * B) (-(A * B + A * B)) _,
            add_neg_cancel, zero_add, ← sub_eq_add_neg]
      have h_expC : sq ((A + B) + C) = sq (A + B) + C * (2 * (A + B) + C) := by
        unfold sq
        rw [add_mul (A + B) C ((A + B) + C), mul_add (A + B) (A + B) C,
            mul_add C (A + B) C, mul_comm (A + B) C,
            add_assoc ((A + B) * (A + B)) (C * (A + B)) _,
            ← add_assoc (C * (A + B)) (C * (A + B)) (C * C),
            ← mul_add C (A + B) (A + B), ← m161_two_mul (A + B),
            ← mul_add C (2 * (A + B)) C]
      rw [h_expC]
      calc
        (sq (A + B) + C * (2 * (A + B) + C)) - 4 * (A * B)
          = (sq (A + B) - 4 * (A * B)) + C * (2 * (A + B) + C) := by
              rw [sub_eq_add_neg, add_assoc, add_comm (C * (2 * (A + B) + C)) (-(4 * (A * B))),
                  ← add_assoc, ← sub_eq_add_neg]
        _ = sq (A - B) + C * (2 * (A + B) + C) := by rw [h_ab4]
    have h_diff_eq :
        sq V0 - 4 * ((sq (n.x * n.y) * sq V0) / sq (m161_normSq3 n)) =
        ((sq (A - B) + C * (2 * (A + B) + C)) * sq V0) / sq (m161_normSq3 n) := by
      have h_v0_frac : sq V0 = (sq (m161_normSq3 n) * sq V0) / sq (m161_normSq3 n) := by
        apply Eq.symm
        rw [mul_comm (sq (m161_normSq3 n)) (sq V0)]
        exact mul_div_cancel_right (sq V0) (mul_ne_zero hnNe hnNe)
      rw [m161_mul_div_assoc 4 (sq (n.x * n.y) * sq V0) (sq (m161_normSq3 n)),
          ← mul_assoc 4 (sq (n.x * n.y)) (sq V0), h_nxny]
      calc
        sq V0 - ((4 * (A * B)) * sq V0) / sq (m161_normSq3 n)
          = (sq (m161_normSq3 n) * sq V0) / sq (m161_normSq3 n) -
              ((4 * (A * B)) * sq V0) / sq (m161_normSq3 n) := by
              exact congrArg (fun t => t - ((4 * (A * B)) * sq V0) / sq (m161_normSq3 n)) h_v0_frac
        _ = ((sq (m161_normSq3 n) - 4 * (A * B)) * sq V0) / sq (m161_normSq3 n) := by
              rw [m161_div_sub_div_same, ← sub_mul]
        _ = ((sq (A - B) + C * (2 * (A + B) + C)) * sq V0) / sq (m161_normSq3 n) := by
              rw [h_norm_abc, h_sos]
    rw [h_diff_eq, div_eq_mul_inv]
    have h_num_nn : (0 : F) ≤ (sq (A - B) + C * (2 * (A + B) + C)) * sq V0 :=
      mul_nonneg
        (add_nonneg (sq_nonneg _)
          (mul_nonneg (sq_nonneg _)
            (add_nonneg (mul_nonneg (le_of_lt two_pos) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
              (sq_nonneg _))))
        (sq_nonneg V0)
    exact mul_nonneg h_num_nn (le_of_lt (inv_pos (sq_pos_of_ne_zero hnNe)))

  exact ⟨h_share, h_share_norm, h_quarter⟩

-- ============================================================================
-- THEOREM 5: WEIERSTRASS UNIT-CIRCLE & STEP-OVERLAP POLYNOMIAL IDENTITY
-- ============================================================================
/-- **Theorem 5 (`m161_weierstrass_unit_circle_and_step_overlap_identity`)**:
    Over ANY `OrderedField F` (zero trigonometry, zero square roots):
    1. For every `u : F`, `0 < 1 + u^2` and `(m161_weierC u)^2 + (m161_weierS u)^2 = 1`.
    2. For all `a b : F`, the step inner product obeys the exact rational identity
       `c(a) c(b) + s(a) s(b) = 1 - (2 * (b - a)^2) / ((1 + a^2) * (1 + b^2))`.
    3. Hence `1 - 2 * (b - a)^2 ≤ c(a) c(b) + s(a) s(b) ≤ 1` for all `a b : F`. -/
theorem m161_weierstrass_unit_circle_and_step_overlap_identity
    {F : Type u} [OrderedField F] (a b : F) :
    (0 : F) < 1 + sq a ∧
    sq (m161_weierC a) + sq (m161_weierS a) = 1 ∧
    m161_weierC a * m161_weierC b + m161_weierS a * m161_weierS b =
      1 - (2 * sq (b - a)) / ((1 + sq a) * (1 + sq b)) ∧
    1 - 2 * sq (b - a) ≤ m161_weierC a * m161_weierC b + m161_weierS a * m161_weierS b ∧
    m161_weierC a * m161_weierC b + m161_weierS a * m161_weierS b ≤ 1 := by
  have h1_pos : ∀ u : F, (0 : F) < 1 + sq u :=
    fun u => add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg u)

  have h_overlap_gen : ∀ x y : F,
      m161_weierC x * m161_weierC y + m161_weierS x * m161_weierS y =
        1 - (2 * sq (y - x)) / ((1 + sq x) * (1 + sq y)) := by
    intro x y
    have hx_ne : 1 + sq x ≠ 0 := ne_of_gt (h1_pos x)
    have hy_ne : 1 + sq y ≠ 0 := ne_of_gt (h1_pos y)
    have hxy_ne : (1 + sq x) * (1 + sq y) ≠ 0 := mul_ne_zero hx_ne hy_ne
    have h_poly : (1 - sq x) * (1 - sq y) + (2 * x) * (2 * y) =
        (1 + sq x) * (1 + sq y) - 2 * sq (y - x) := by
      unfold sq
      have hL1 : (1 - x * x) * (1 - y * y) =
          (1 + (x * x) * (y * y)) - (x * x + y * y) := by
        rw [sub_mul, one_mul, mul_sub (x * x), mul_one,
            sub_eq_add_neg (1 - y * y) _, neg_sub,
            sub_add_sub_comm 1 (y * y) ((x * x) * (y * y)) (x * x),
            add_comm (y * y) (x * x)]
      have hL2 : (2 * x) * (2 * y) = (x * y + x * y) + (x * y + x * y) := by
        rw [mul_mul_mul_comm 2 x 2 y, m161_two_mul 2, add_mul, m161_two_mul]
      have hR1 : (1 + x * x) * (1 + y * y) =
          (1 + (x * x) * (y * y)) + (x * x + y * y) := by
        rw [add_mul, one_mul, mul_add, mul_one,
            add_assoc 1 (y * y) (x * x + (x * x) * (y * y)),
            ← add_assoc (y * y) (x * x) ((x * x) * (y * y)),
            add_comm (y * y) (x * x),
            add_comm (x * x + y * y) ((x * x) * (y * y)),
            ← add_assoc 1 ((x * x) * (y * y)) (x * x + y * y)]
      have hR2 : 2 * ((y - x) * (y - x)) =
          ((x * x + y * y) + (x * x + y * y)) - ((x * y + x * y) + (x * y + x * y)) := by
        have hyx : (y - x) * (y - x) = (x * x + y * y) - (x * y + x * y) := by
          rw [sub_mul, mul_sub, mul_sub, mul_comm y x,
              sub_eq_add_neg (y * y - x * y) _, neg_sub,
              sub_add_sub_comm (y * y) (x * y) (x * x) (x * y),
              add_comm (y * y) (x * x)]
        rw [hyx, m161_two_mul, sub_add_sub_comm]
      rw [hL1, hL2, hR1, hR2]
      let U := (1 : F) + (x * x) * (y * y)
      let V := x * x + y * y
      let W := (x * y + x * y) + (x * y + x * y)
      show (U - V) + W = (U + V) - ((V + V) - W)
      rw [sub_eq_add_neg (U + V) ((V + V) - W), neg_sub ((V + V)) W,
          sub_eq_add_neg W (V + V), neg_add V V,
          add_comm W (-V + -V),
          ← add_assoc (U + V) (-V + -V) W,
          ← add_assoc (U + V) (-V) (-V),
          add_assoc U V (-V), add_neg_cancel V, add_zero, ← sub_eq_add_neg U V]
    unfold m161_weierC m161_weierS
    rw [m161_div_mul_div _ _ hx_ne hy_ne,
        m161_div_mul_div _ _ hx_ne hy_ne,
        m161_div_add_div_same, h_poly]
    have h1_frac : (1 : F) = ((1 + sq x) * (1 + sq y)) / ((1 + sq x) * (1 + sq y)) := by
      apply Eq.symm
      apply m161_div_eq_of_mul_eq hxy_ne
      exact mul_one _
    calc
      ((1 + sq x) * (1 + sq y) - 2 * sq (y - x)) / ((1 + sq x) * (1 + sq y))
        = ((1 + sq x) * (1 + sq y)) / ((1 + sq x) * (1 + sq y)) -
            (2 * sq (y - x)) / ((1 + sq x) * (1 + sq y)) :=
            (m161_div_sub_div_same _ _ _).symm
      _ = 1 - (2 * sq (y - x)) / ((1 + sq x) * (1 + sq y)) := by rw [← h1_frac]

  have h_unit : sq (m161_weierC a) + sq (m161_weierS a) = 1 := by
    show m161_weierC a * m161_weierC a + m161_weierS a * m161_weierS a = 1
    rw [h_overlap_gen a a]
    unfold sq
    rw [sub_self a, mul_zero, mul_zero, m161_zero_div, sub_zero]

  have hden_pos : (0 : F) < (1 + sq a) * (1 + sq b) := OrderedField.mul_pos (h1_pos a) (h1_pos b)
  have hden_ne : (1 + sq a) * (1 + sq b) ≠ 0 := ne_of_gt hden_pos

  have h_lower : 1 - 2 * sq (b - a) ≤
      m161_weierC a * m161_weierC b + m161_weierS a * m161_weierS b := by
    rw [h_overlap_gen a b]
    apply hyst_sub_nonneg_iff.mp
    rw [m161_sub_sub_same_left (1 : F)]
    let X := 2 * sq (b - a)
    let E := (sq a + sq b) + sq a * sq b
    have h_den_split : (1 + sq a) * (1 + sq b) = 1 + E := by
      show (1 + sq a) * (1 + sq b) = 1 + ((sq a + sq b) + sq a * sq b)
      rw [add_mul, one_mul, mul_add, mul_one,
          add_assoc 1 (sq b) (sq a + sq a * sq b),
          ← add_assoc (sq b) (sq a) (sq a * sq b),
          add_comm (sq b) (sq a)]
    have h_X_frac : X - X / ((1 + sq a) * (1 + sq b)) = (X * E) / ((1 + sq a) * (1 + sq b)) := by
      have hX_id : X = (X * ((1 + sq a) * (1 + sq b))) / ((1 + sq a) * (1 + sq b)) :=
        (mul_div_cancel_right X hden_ne).symm
      calc
        X - X / ((1 + sq a) * (1 + sq b))
          = (X * ((1 + sq a) * (1 + sq b))) / ((1 + sq a) * (1 + sq b)) -
              X / ((1 + sq a) * (1 + sq b)) :=
              congrArg (fun t => t - X / ((1 + sq a) * (1 + sq b))) hX_id
        _ = (X * (1 + E) - X) / ((1 + sq a) * (1 + sq b)) := by
              rw [m161_div_sub_div_same, h_den_split]
        _ = (X * E) / ((1 + sq a) * (1 + sq b)) := by
              rw [mul_add X 1 E, mul_one, add_comm X (X * E), add_sub_cancel]
    rw [h_X_frac, div_eq_mul_inv]
    have hX_nn : (0 : F) ≤ X := mul_nonneg (le_of_lt two_pos) (sq_nonneg _)
    have hE_nn : (0 : F) ≤ E :=
      add_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b))
        (mul_nonneg (sq_nonneg a) (sq_nonneg b))
    exact mul_nonneg (mul_nonneg hX_nn hE_nn) (le_of_lt (inv_pos hden_pos))

  have h_upper : m161_weierC a * m161_weierC b + m161_weierS a * m161_weierS b ≤ 1 := by
    rw [h_overlap_gen a b]
    apply hyst_sub_nonneg_iff.mp
    have h_s : (1 : F) - (1 - (2 * sq (b - a)) / ((1 + sq a) * (1 + sq b))) =
        (2 * sq (b - a)) / ((1 + sq a) * (1 + sq b)) := by
      rw [sub_eq_add_neg (1 : F) (1 - _), neg_sub, add_comm (1 : F) _, sub_add_cancel]
    rw [h_s, div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg (le_of_lt two_pos) (sq_nonneg _)) (le_of_lt (inv_pos hden_pos))

  exact ⟨h1_pos a, h_unit, h_overlap_gen a b, h_lower, h_upper⟩

-- ============================================================================
-- THEOREM 6: EXACT NAT-INDUCTIVE GEODESIC ARC PROJECTION TRANSPORT
-- ============================================================================
/-- **Theorem 6 (`m161_geodesic_arc_projection_transport_exact`)**:
    Let `(e1, e2, eperp)` be ANY orthonormal basis of `F^3` (`‖ea‖^2 = 1`, `⟨ea, eb⟩ = 0`)
    and `(c_j, s_j)` ANY sequence of rational unit-circle pairs (`c_j^2 + s_j^2 = 1`).
    Then the `K`-step passive RC projection operator `P(n_K) ⋯ P(n_1)` along `n_j = s_j e1 + c_j e2`
    transports `a • t_0 + b • eperp` with **zero leakage** and **exact closed-form attenuation**:
    `m161_arcTransport e1 e2 c s K (a • t_0 + b • eperp) = (a * ∏_{j=1}^K (c_{j-1} c_j + s_{j-1} s_j)) • t_K + b • eperp`. -/
theorem m161_geodesic_arc_projection_transport_exact
    {F : Type u} [OrderedField F]
    (e1 e2 eperp : m161_Vec3 F)
    (c s : Nat → F)
    (he1 : m161_normSq3 e1 = 1)
    (he2 : m161_normSq3 e2 = 1)
    (h12 : m161_dot3 e1 e2 = 0)
    (h1p : m161_dot3 e1 eperp = 0)
    (h2p : m161_dot3 e2 eperp = 0)
    (h_unit : ∀ j : Nat, sq (c j) + sq (s j) = 1) :
    ∀ (K : Nat) (a b : F),
      m161_arcTransport e1 e2 c s K
        (m161_add3 (m161_smul3 a (m161_arcTangent e1 e2 c s 0)) (m161_smul3 b eperp)) =
      m161_add3
        (m161_smul3 (a * m161_arcOverlapProd c s K) (m161_arcTangent e1 e2 c s K))
        (m161_smul3 b eperp) := by
  have h21 : m161_dot3 e2 e1 = 0 := by rw [m161_dot3_comm, h12]

  have h_norm_n : ∀ j : Nat, m161_normSq3 (m161_arcNormal e1 e2 c s j) = 1 := by
    intro j
    unfold m161_normSq3 m161_arcNormal
    rw [m161_dot3_add_left, m161_dot3_add_right, m161_dot3_add_right,
        m161_dot3_smul_left, m161_dot3_smul_right,
        m161_dot3_smul_left, m161_dot3_smul_right,
        m161_dot3_smul_left, m161_dot3_smul_right,
        m161_dot3_smul_left, m161_dot3_smul_right]
    change (s j * (s j * m161_normSq3 e1) + s j * (c j * m161_dot3 e1 e2)) +
           (c j * (s j * m161_dot3 e2 e1) + c j * (c j * m161_normSq3 e2)) = 1
    rw [he1, he2, h12, h21, mul_one, mul_one, mul_zero, mul_zero, mul_zero, add_zero, zero_add, add_comm]
    exact h_unit j

  have h_n_perp : ∀ j : Nat, m161_dot3 (m161_arcNormal e1 e2 c s j) eperp = 0 := by
    intro j
    unfold m161_arcNormal
    rw [m161_dot3_add_left, m161_dot3_smul_left, m161_dot3_smul_left,
        h1p, h2p, mul_zero, mul_zero, add_zero]

  have h_nt_dot : ∀ k : Nat,
      m161_dot3 (m161_arcNormal e1 e2 c s (k + 1)) (m161_arcTangent e1 e2 c s k) =
        s (k + 1) * c k - c (k + 1) * s k := by
    intro k
    unfold m161_arcNormal m161_arcTangent
    rw [m161_dot3_add_left, m161_dot3_sub_right, m161_dot3_sub_right,
        m161_dot3_smul_left, m161_dot3_smul_right,
        m161_dot3_smul_left, m161_dot3_smul_right,
        m161_dot3_smul_left, m161_dot3_smul_right,
        m161_dot3_smul_left, m161_dot3_smul_right]
    change (s (k + 1) * (c k * m161_normSq3 e1) - s (k + 1) * (s k * m161_dot3 e1 e2)) +
           (c (k + 1) * (c k * m161_dot3 e2 e1) - c (k + 1) * (s k * m161_normSq3 e2)) = _
    rw [he1, he2, h12, h21, mul_one, mul_one, mul_zero, mul_zero, mul_zero, mul_zero,
        sub_zero, m161_zero_sub, ← sub_eq_add_neg]

  have h_step_e1 : ∀ k : Nat,
      c k - (s (k + 1) * c k - c (k + 1) * s k) * s (k + 1) =
        (c k * c (k + 1) + s k * s (k + 1)) * c (k + 1) := by
    intro k
    have hu : sq (c (k + 1)) + sq (s (k + 1)) = 1 := h_unit (k + 1)
    unfold sq at hu
    calc
      c k - (s (k + 1) * c k - c (k + 1) * s k) * s (k + 1)
        = c k * 1 - (c k * (s (k + 1) * s (k + 1)) - (s k * s (k + 1)) * c (k + 1)) := by
            rw [mul_one (c k), sub_mul,
                mul_comm (s (k + 1)) (c k), mul_assoc (c k) (s (k + 1)) (s (k + 1)),
                mul_comm (c (k + 1)) (s k), mul_assoc (s k) (c (k + 1)) (s (k + 1)),
                mul_comm (c (k + 1)) (s (k + 1)), ← mul_assoc (s k) (s (k + 1)) (c (k + 1))]
      _ = (c k * (c (k + 1) * c (k + 1)) + c k * (s (k + 1) * s (k + 1))) -
            (c k * (s (k + 1) * s (k + 1)) - (s k * s (k + 1)) * c (k + 1)) := by
            rw [← hu, mul_add (c k)]
      _ = (c k * c (k + 1) + s k * s (k + 1)) * c (k + 1) := by
            rw [sub_eq_add_neg (_ + _) (_ - _), neg_sub,
                sub_eq_add_neg ((s k * s (k + 1)) * c (k + 1)) _,
                add_comm ((s k * s (k + 1)) * c (k + 1)) _,
                add_assoc (c k * (c (k + 1) * c (k + 1))) _ _,
                ← add_assoc (c k * (s (k + 1) * s (k + 1))) (-(c k * (s (k + 1) * s (k + 1)))) _,
                add_neg_cancel, zero_add,
                ← mul_assoc (c k) (c (k + 1)) (c (k + 1)), ← add_mul]

  have h_step_e2 : ∀ k : Nat,
      -(s k) - (s (k + 1) * c k - c (k + 1) * s k) * c (k + 1) =
        -((c k * c (k + 1) + s k * s (k + 1)) * s (k + 1)) := by
    intro k
    have hu : sq (c (k + 1)) + sq (s (k + 1)) = 1 := h_unit (k + 1)
    unfold sq at hu
    have h_pos_ver : s k + (s (k + 1) * c k - c (k + 1) * s k) * c (k + 1) =
        (c k * c (k + 1) + s k * s (k + 1)) * s (k + 1) := by
      calc
        s k + (s (k + 1) * c k - c (k + 1) * s k) * c (k + 1)
          = s k * 1 + ((c k * c (k + 1)) * s (k + 1) - s k * (c (k + 1) * c (k + 1))) := by
              rw [mul_one (s k), sub_mul,
                  mul_comm (s (k + 1)) (c k), mul_assoc (c k) (s (k + 1)) (c (k + 1)),
                  mul_comm (s (k + 1)) (c (k + 1)), ← mul_assoc (c k) (c (k + 1)) (s (k + 1)),
                  mul_comm (c (k + 1)) (s k), mul_assoc (s k) (c (k + 1)) (c (k + 1))]
        _ = (s k * (c (k + 1) * c (k + 1)) + s k * (s (k + 1) * s (k + 1))) +
              ((c k * c (k + 1)) * s (k + 1) - s k * (c (k + 1) * c (k + 1))) := by
              rw [← hu, mul_add (s k)]
        _ = (c k * c (k + 1) + s k * s (k + 1)) * s (k + 1) := by
              rw [add_comm (s k * (c (k + 1) * c (k + 1))) (s k * (s (k + 1) * s (k + 1))),
                  add_assoc (s k * (s (k + 1) * s (k + 1))) (s k * (c (k + 1) * c (k + 1))) _,
                  add_comm (s k * (c (k + 1) * c (k + 1))) _, sub_add_cancel,
                  add_comm (s k * (s (k + 1) * s (k + 1))) _,
                  ← mul_assoc (s k) (s (k + 1)) (s (k + 1)), ← add_mul]
    rw [sub_eq_add_neg (-(s k)) _, ← neg_add, h_pos_ver]

  intro K a b
  induction K with
  | zero =>
    show m161_add3 (m161_smul3 a (m161_arcTangent e1 e2 c s 0)) (m161_smul3 b eperp) =
         m161_add3 (m161_smul3 (a * 1) (m161_arcTangent e1 e2 c s 0)) (m161_smul3 b eperp)
    rw [mul_one a]
  | succ k ih =>
    show m161_proj3 (m161_arcNormal e1 e2 c s (k + 1))
           (m161_arcTransport e1 e2 c s k
             (m161_add3 (m161_smul3 a (m161_arcTangent e1 e2 c s 0)) (m161_smul3 b eperp))) =
         m161_add3
           (m161_smul3 (a * (m161_arcOverlapProd c s k * (c k * c (k + 1) + s k * s (k + 1))))
             (m161_arcTangent e1 e2 c s (k + 1)))
           (m161_smul3 b eperp)
    rw [ih]
    let A := a * m161_arcOverlapProd c s k
    let d := s (k + 1) * c k - c (k + 1) * s k
    let ov := c k * c (k + 1) + s k * s (k + 1)
    have h_dot_step :
        m161_dot3 (m161_arcNormal e1 e2 c s (k + 1))
          (m161_add3 (m161_smul3 A (m161_arcTangent e1 e2 c s k)) (m161_smul3 b eperp)) /
        m161_normSq3 (m161_arcNormal e1 e2 c s (k + 1)) = A * d := by
      rw [m161_dot3_add_right, m161_dot3_smul_right, m161_dot3_smul_right,
          h_nt_dot k, h_n_perp (k + 1), h_norm_n (k + 1),
          mul_zero, add_zero, m161_div_one]
    unfold m161_proj3
    rw [h_dot_step]
    have h_comp : ∀ (ex ey ep : F),
        (A * (c k * ex - s k * ey) + b * ep) - (A * d) * (s (k + 1) * ex + c (k + 1) * ey) =
          (a * (m161_arcOverlapProd c s k * ov)) * (c (k + 1) * ex - s (k + 1) * ey) + b * ep := by
      intro ex ey ep
      have h_assocA : a * (m161_arcOverlapProd c s k * ov) = A * ov :=
        (mul_assoc a (m161_arcOverlapProd c s k) ov).symm
      rw [h_assocA]
      calc
        (A * (c k * ex - s k * ey) + b * ep) - (A * d) * (s (k + 1) * ex + c (k + 1) * ey)
          = (A * (c k * ex - s k * ey) - A * (d * (s (k + 1) * ex + c (k + 1) * ey))) + b * ep := by
              rw [mul_assoc A d _, sub_eq_add_neg (_ + b * ep) _,
                  add_assoc (A * (c k * ex - s k * ey)) (b * ep) _,
                  add_comm (b * ep) _, ← add_assoc, ← sub_eq_add_neg]
        _ = A * ((c k - d * s (k + 1)) * ex + (-(s k) - d * c (k + 1)) * ey) + b * ep := by
              rw [← mul_sub A]
              have h_in : (c k * ex - s k * ey) - d * (s (k + 1) * ex + c (k + 1) * ey) =
                  (c k - d * s (k + 1)) * ex + (-(s k) - d * c (k + 1)) * ey := by
                rw [mul_add d, ← mul_assoc d (s (k + 1)) ex, ← mul_assoc d (c (k + 1)) ey,
                    sub_eq_add_neg (c k * ex) (s k * ey), ← neg_mul (s k) ey,
                    sub_eq_add_neg (_ + _) (_ + _), neg_add,
                    add_add_add_comm (c k * ex) ((-(s k)) * ey)
                      (-((d * s (k + 1)) * ex)) (-((d * c (k + 1)) * ey)),
                    ← sub_eq_add_neg (c k * ex) ((d * s (k + 1)) * ex),
                    ← sub_eq_add_neg ((-(s k)) * ey) ((d * c (k + 1)) * ey),
                    ← sub_mul, ← sub_mul]
              rw [h_in]
        _ = (A * ov) * (c (k + 1) * ex - s (k + 1) * ey) + b * ep := by
              rw [h_step_e1 k, h_step_e2 k, neg_mul, ← sub_eq_add_neg,
                  mul_assoc ov (c (k + 1)) ex, mul_assoc ov (s (k + 1)) ey,
                  ← mul_sub ov, ← mul_assoc A ov]
    apply m161_vec3_ext
    · exact h_comp e1.x e2.x eperp.x
    · exact h_comp e1.y e2.y eperp.y
    · exact h_comp e1.z e2.z eperp.z


/-- Meridian overlap attenuation factor `α_J` for `J` rational Weierstrass steps on `[0, 1]`. -/
def m161_meridianAlpha {F : Type u} [OrderedField F] (J : Nat) : F :=
  m161_arcOverlapProd (m161_weierArcC J (1 : F)) (m161_weierArcS J (1 : F)) J

/-- Equatorial overlap attenuation factor `β_{J,tau}` for `J` rational Weierstrass steps on `[0, tau]`. -/
def m161_equatorBeta {F : Type u} [OrderedField F] (J : Nat) (tau : F) : F :=
  m161_arcOverlapProd (m161_weierArcC J tau) (m161_weierArcS J tau) J

/-- Isotropic conformal scale factor `λ_{J,tau} = α_J^2 * β_{J,tau}` of the Balanced Bi-Lune gate. -/
def m161_biLuneScale {F : Type u} [OrderedField F] (J : Nat) (tau : F) : F :=
  sq (m161_meridianAlpha J) * m161_equatorBeta J tau

private theorem m161_weier_zero {F : Type u} [OrderedField F] :
    m161_weierC (0 : F) = 1 ∧ m161_weierS (0 : F) = 0 := by
  have hden : (1 : F) + sq 0 = 1 := by
    unfold sq
    rw [mul_zero, add_zero]
  have hc : m161_weierC (0 : F) = 1 := by
    unfold m161_weierC
    rw [hden]
    unfold sq
    rw [mul_zero, sub_zero, m161_div_one]
  have hs : m161_weierS (0 : F) = 0 := by
    unfold m161_weierS
    rw [mul_zero, m161_zero_div]
  exact ⟨hc, hs⟩

private theorem m161_weier_one {F : Type u} [OrderedField F] :
    m161_weierC (1 : F) = 0 ∧ m161_weierS (1 : F) = 1 := by
  have hsq1 : sq (1 : F) = 1 := mul_one 1
  have hc : m161_weierC (1 : F) = 0 := by
    unfold m161_weierC
    rw [hsq1, sub_self, m161_zero_div]
  have hs : m161_weierS (1 : F) = 1 := by
    unfold m161_weierS
    rw [hsq1, mul_one]
    apply m161_div_eq_of_mul_eq two_ne_zero
    exact mul_one 2
  exact ⟨hc, hs⟩

private theorem m161_rot2_pythagoras {F : Type u} [OrderedField F] (u v c s : F) :
    sq (u * c - v * s) + sq (v * c + u * s) = (sq u + sq v) * (sq c + sq s) := by
  unfold sq
  have p1 : (u * c - v * s) * (u * c - v * s) =
      ((u * u) * (c * c) + (v * v) * (s * s)) -
        (((u * v) * (c * s)) + ((u * v) * (c * s))) := by
    rw [sub_mul, mul_sub, mul_sub,
        mul_mul_mul_comm u c u c, mul_mul_mul_comm v s v s,
        mul_mul_mul_comm u c v s, mul_mul_mul_comm v s u c,
        mul_comm v u, mul_comm s c,
        sub_eq_add_neg (_ - _) _, neg_sub,
        sub_add_sub_comm ((u * u) * (c * c)) ((u * v) * (c * s))
          ((v * v) * (s * s)) ((u * v) * (c * s))]
  have p2 : (v * c + u * s) * (v * c + u * s) =
      ((v * v) * (c * c) + (u * u) * (s * s)) +
        (((u * v) * (c * s)) + ((u * v) * (c * s))) := by
    rw [add_mul, mul_add, mul_add,
        mul_mul_mul_comm v c v c, mul_mul_mul_comm u s u s,
        mul_mul_mul_comm v c u s, mul_mul_mul_comm u s v c,
        mul_comm v u, mul_comm s c,
        add_assoc ((v * v) * (c * c)) ((u * v) * (c * s)) _,
        add_comm ((u * v) * (c * s)) ((u * v) * (c * s) + (u * u) * (s * s)),
        add_assoc ((u * v) * (c * s)) ((u * u) * (s * s)) ((u * v) * (c * s)),
        add_comm ((u * v) * (c * s)) ((u * u) * (s * s) + (u * v) * (c * s)),
        add_assoc ((u * u) * (s * s)) ((u * v) * (c * s)) ((u * v) * (c * s)),
        ← add_assoc ((v * v) * (c * c)) ((u * u) * (s * s)) _]
  rw [p1, p2]
  let X := (u * u) * (c * c) + (v * v) * (s * s)
  let Y := (v * v) * (c * c) + (u * u) * (s * s)
  let Z := ((u * v) * (c * s)) + ((u * v) * (c * s))
  have hcancel : (X - Z) + (Y + Z) = X + Y := by
    rw [add_comm Y Z, ← add_assoc (X - Z) Z Y, sub_add_cancel]
  rw [hcancel]
  show ((u * u) * (c * c) + (v * v) * (s * s)) + ((v * v) * (c * c) + (u * u) * (s * s)) =
       (u * u + v * v) * (c * c + s * s)
  rw [mul_add (u * u + v * v) (c * c) (s * s), add_mul, add_mul,
      add_add_add_comm ((u * u) * (c * c)) ((v * v) * (s * s))
        ((v * v) * (c * c)) ((u * u) * (s * s)),
      add_comm ((v * v) * (s * s)) ((u * u) * (s * s))]

private theorem m161_lune_from_dir_exact
    {F : Type u} [OrderedField F]
    (k : Nat) (tau dx dy a b : F)
    (hdir : sq dx + sq dy = 1) :
    let J := k + 1
    let ct := m161_weierC tau
    let st := m161_weierS tau
    let edir1 : m161_Vec3 F := ⟨dx, dy, 0⟩
    let eorth1 : m161_Vec3 F := ⟨-dy, dx, 0⟩
    let edir2 : m161_Vec3 F := ⟨dx * ct - dy * st, dy * ct + dx * st, 0⟩
    let eorth2 : m161_Vec3 F := ⟨-(dy * ct + dx * st), dx * ct - dy * st, 0⟩
    m161_luneFromDir3 J tau dx dy
      (m161_add3 (m161_smul3 a edir1) (m161_smul3 b eorth1)) =
    m161_add3
      (m161_smul3 (a * sq (m161_meridianAlpha J)) edir2)
      (m161_smul3 (b * m161_equatorBeta J tau) eorth2) := by
  let J := k + 1
  have hJ_ne : m161_natF J ≠ (0 : F) := ne_of_gt (m161_natF_succ_pos k)
  let ct := m161_weierC tau
  let st := m161_weierS tau
  let epole : m161_Vec3 F := ⟨0, 0, 1⟩
  let edir1 : m161_Vec3 F := ⟨dx, dy, 0⟩
  let eorth1 : m161_Vec3 F := ⟨-dy, dx, 0⟩
  let edir2 : m161_Vec3 F := ⟨dx * ct - dy * st, dy * ct + dx * st, 0⟩
  let eorth2 : m161_Vec3 F := ⟨-(dy * ct + dx * st), dx * ct - dy * st, 0⟩

  have h_unit_tau : sq ct + sq st = 1 :=
    (m161_weierstrass_unit_circle_and_step_overlap_identity tau (0 : F)).2.1

  have h_norm_pole : m161_normSq3 epole = 1 := by
    show ((0 : F) * 0 + 0 * 0) + 1 * 1 = 1
    rw [mul_zero, mul_one, add_zero, zero_add]
  have h_norm_dir1 : m161_normSq3 edir1 = 1 := by
    show (dx * dx + dy * dy) + 0 * 0 = 1
    rw [mul_zero, add_zero]
    exact hdir
  have h_norm_orth1 : m161_normSq3 eorth1 = 1 := by
    show ((-dy) * (-dy) + dx * dx) + 0 * 0 = 1
    rw [neg_mul_neg, mul_zero, add_zero, add_comm]
    exact hdir
  have h_norm_dir2 : m161_normSq3 edir2 = 1 := by
    unfold m161_normSq3 m161_dot3
    dsimp only
    rw [mul_zero, add_zero]
    change sq (dx * ct - dy * st) + sq (dy * ct + dx * st) = 1
    rw [m161_rot2_pythagoras dx dy ct st, hdir, h_unit_tau, mul_one]

  have h_d1_pole : m161_dot3 edir1 epole = 0 := by
    show (dx * 0 + dy * 0) + 0 * 1 = 0
    rw [mul_zero, mul_zero, zero_mul, add_zero, add_zero]
  have h_d1_orth1 : m161_dot3 edir1 eorth1 = 0 := by
    show (dx * (-dy) + dy * dx) + 0 * 0 = 0
    rw [mul_neg, mul_comm dy dx, neg_add_cancel, mul_zero, add_zero]
  have h_pole_orth1 : m161_dot3 epole eorth1 = 0 := by
    show (0 * (-dy) + 0 * dx) + 1 * 0 = 0
    rw [zero_mul, zero_mul, mul_zero, add_zero, add_zero]
  have h_orth1_d1 : m161_dot3 eorth1 edir1 = 0 := by
    rw [m161_dot3_comm, h_d1_orth1]
  have h_orth1_pole : m161_dot3 eorth1 epole = 0 := by
    rw [m161_dot3_comm, h_pole_orth1]
  have h_pole_d2 : m161_dot3 epole edir2 = 0 := by
    show (0 * (dx * ct - dy * st) + 0 * (dy * ct + dx * st)) + 1 * 0 = 0
    rw [zero_mul, zero_mul, mul_zero, add_zero, add_zero]
  have h_pole_orth2 : m161_dot3 epole eorth2 = 0 := by
    show (0 * (-(dy * ct + dx * st)) + 0 * (dx * ct - dy * st)) + 1 * 0 = 0
    rw [zero_mul, zero_mul, mul_zero, add_zero, add_zero]
  have h_d2_orth2 : m161_dot3 edir2 eorth2 = 0 := by
    show ((dx * ct - dy * st) * (-(dy * ct + dx * st)) +
          (dy * ct + dx * st) * (dx * ct - dy * st)) + 0 * 0 = 0
    rw [mul_neg, mul_comm (dy * ct + dx * st) (dx * ct - dy * st),
        neg_add_cancel, mul_zero, add_zero]

  have h_arc_unit : ∀ (t : F) (j : Nat),
      sq (m161_weierArcC J t j) + sq (m161_weierArcS J t j) = 1 :=
    fun t j => (m161_weierstrass_unit_circle_and_step_overlap_identity
      (t * (m161_natF j / m161_natF J)) (0 : F)).2.1

  have h_c0 : ∀ t : F, m161_weierArcC J t 0 = 1 := by
    intro t
    unfold m161_weierArcC
    have hz : m161_natF 0 = (0 : F) := rfl
    rw [hz, m161_zero_div, mul_zero, m161_weier_zero.1]
  have h_s0 : ∀ t : F, m161_weierArcS J t 0 = 0 := by
    intro t
    unfold m161_weierArcS
    have hz : m161_natF 0 = (0 : F) := rfl
    rw [hz, m161_zero_div, mul_zero, m161_weier_zero.2]
  have h_jJ : m161_natF J / m161_natF J = (1 : F) := by
    apply m161_div_eq_of_mul_eq hJ_ne
    exact mul_one _
  have h_cJ_mer : m161_weierArcC J (1 : F) J = 0 := by
    unfold m161_weierArcC
    rw [h_jJ, mul_one, m161_weier_one.1]
  have h_sJ_mer : m161_weierArcS J (1 : F) J = 1 := by
    unfold m161_weierArcS
    rw [h_jJ, mul_one, m161_weier_one.2]
  have h_cJ_eq : m161_weierArcC J tau J = ct := by
    unfold m161_weierArcC
    rw [h_jJ, mul_one]
  have h_sJ_eq : m161_weierArcS J tau J = st := by
    unfold m161_weierArcS
    rw [h_jJ, mul_one]

  have h_tan0 : ∀ (u1 u2 : m161_Vec3 F) (t : F),
      m161_arcTangent u1 u2 (m161_weierArcC J t) (m161_weierArcS J t) 0 = u1 := by
    intro u1 u2 t
    unfold m161_arcTangent m161_sub3 m161_smul3
    rw [h_c0 t, h_s0 t]
    apply m161_vec3_ext <;> (dsimp only; rw [one_mul, zero_mul, sub_zero])

  have h_tanJ_mer : ∀ (u1 u2 : m161_Vec3 F),
      m161_arcTangent u1 u2 (m161_weierArcC J (1 : F)) (m161_weierArcS J (1 : F)) J =
        m161_smul3 (-1) u2 := by
    intro u1 u2
    unfold m161_arcTangent m161_sub3 m161_smul3
    rw [h_cJ_mer, h_sJ_mer]
    apply m161_vec3_ext <;> (dsimp only; rw [zero_mul, one_mul, m161_zero_sub, neg_mul, one_mul])

  have h_tanJ_eq :
      m161_arcTangent eorth1 edir1 (m161_weierArcC J tau) (m161_weierArcS J tau) J = eorth2 := by
    unfold m161_arcTangent m161_sub3 m161_smul3
    rw [h_cJ_eq, h_sJ_eq]
    apply m161_vec3_ext
    · dsimp only
      rw [mul_neg, mul_comm ct dy, mul_comm st dx, sub_eq_add_neg, ← neg_add]
    · dsimp only
      rw [mul_comm ct dx, mul_comm st dy]
    · dsimp only
      rw [mul_zero, mul_zero, sub_zero]

  have h_seg1 := m161_geodesic_arc_projection_transport_exact
    edir1 epole eorth1 (m161_weierArcC J (1 : F)) (m161_weierArcS J (1 : F))
    h_norm_dir1 h_norm_pole h_d1_pole h_d1_orth1 h_pole_orth1 (h_arc_unit (1 : F)) J a b
  rw [h_tan0 edir1 epole (1 : F), h_tanJ_mer edir1 epole] at h_seg1

  let α : F := m161_meridianAlpha J
  let β : F := m161_equatorBeta J tau
  have h_rearrange1 :
      m161_add3 (m161_smul3 (a * α) (m161_smul3 (-1) epole)) (m161_smul3 b eorth1) =
      m161_add3 (m161_smul3 b eorth1) (m161_smul3 (-(a * α)) epole) := by
    have h_sm : ∀ z : F, (a * α) * (-1 * z) = (-(a * α)) * z := by
      intro z
      rw [neg_mul 1 z, one_mul, mul_neg, neg_mul]
    apply m161_vec3_ext <;>
      (dsimp only [m161_add3, m161_smul3]; rw [h_sm, add_comm])

  have h_seg2 := m161_geodesic_arc_projection_transport_exact
    eorth1 edir1 epole (m161_weierArcC J tau) (m161_weierArcS J tau)
    h_norm_orth1 h_norm_dir1 h_orth1_d1 h_orth1_pole h_d1_pole (h_arc_unit tau) J b (-(a * α))
  rw [h_tan0 eorth1 edir1 tau, h_tanJ_eq] at h_seg2

  have h_rearrange2 :
      m161_add3 (m161_smul3 (b * β) eorth2) (m161_smul3 (-(a * α)) epole) =
      m161_add3 (m161_smul3 (-(a * α)) epole) (m161_smul3 (b * β) eorth2) := by
    apply m161_vec3_ext <;> (dsimp only [m161_add3]; exact add_comm _ _)

  have h_seg3 := m161_geodesic_arc_projection_transport_exact
    epole edir2 eorth2 (m161_weierArcC J (1 : F)) (m161_weierArcS J (1 : F))
    h_norm_pole h_norm_dir2 h_pole_d2 h_pole_orth2 h_d2_orth2 (h_arc_unit (1 : F)) J (-(a * α)) (b * β)
  rw [h_tan0 epole edir2 (1 : F), h_tanJ_mer epole edir2] at h_seg3

  have h_rearrange3 :
      m161_add3 (m161_smul3 ((-(a * α)) * α) (m161_smul3 (-1) edir2)) (m161_smul3 (b * β) eorth2) =
      m161_add3 (m161_smul3 (a * sq α) edir2) (m161_smul3 (b * β) eorth2) := by
    have hcoeff : ((-(a * α)) * α) * (-1) = a * sq α := by
      unfold sq
      rw [neg_mul (a * α) α, neg_mul_neg ((a * α) * α) 1, mul_one, mul_assoc]
    apply m161_vec3_ext <;>
      (dsimp only [m161_add3, m161_smul3]; rw [← mul_assoc _ (-1), hcoeff])

  show m161_arcTransport epole edir2 (m161_weierArcC J (1 : F)) (m161_weierArcS J (1 : F)) J
    (m161_arcTransport eorth1 edir1 (m161_weierArcC J tau) (m161_weierArcS J tau) J
      (m161_arcTransport edir1 epole (m161_weierArcC J (1 : F)) (m161_weierArcS J (1 : F)) J
        (m161_add3 (m161_smul3 a edir1) (m161_smul3 b eorth1)))) = _
  rw [h_seg1]
  change m161_arcTransport epole edir2 (m161_weierArcC J (1 : F)) (m161_weierArcS J (1 : F)) J
    (m161_arcTransport eorth1 edir1 (m161_weierArcC J tau) (m161_weierArcS J tau) J
      (m161_add3 (m161_smul3 (a * α) (m161_smul3 (-1) epole)) (m161_smul3 b eorth1))) = _
  rw [h_rearrange1, h_seg2]
  change m161_arcTransport epole edir2 (m161_weierArcC J (1 : F)) (m161_weierArcS J (1 : F)) J
    (m161_add3 (m161_smul3 (b * β) eorth2) (m161_smul3 (-(a * α)) epole)) = _
  rw [h_rearrange2, h_seg3]
  exact h_rearrange3

-- ============================================================================
-- THEOREM 7: BALANCED BI-LUNE EXACT CONFORMAL SO(2, F) GIVENS HOLONOMY GATE
-- ============================================================================
/-- **Theorem 7 (`m161_balanced_bilune_exact_conformal_so2_givens_gate`)**:
    For ANY `J = k + 1` (`J ≥ 1`) and ANY rational Givens parameter `tau : F`:
    1. The Single Lune (`3 * J` passive RC projections) maps `(vx, vy, 0)` onto `D_0` (`z = 0`) as
       `((α_J^2 c_tau) vx - (β_{J,tau} s_tau) vy, (α_J^2 s_tau) vx + (β_{J,tau} c_tau) vy, 0)`.
    2. The Balanced Bi-Lune (`M = 6 * J` passive RC projections) maps `(vx, vy, 0)` onto `D_0`
       via an **exact isotropic conformal `SO(2, F)` Givens rotation** with **zero angle error**
       and **zero anisotropic distortion** at EVERY finite `J ≥ 1`:
       `m161_balancedBiLune3 (k + 1) tau ⟨vx, vy, 0⟩ = ⟨lam * (C2 * vx - S2 * vy), lam * (S2 * vx + C2 * vy), 0⟩`,
       where `lam = α_J^2 * β_{J,tau}`, `C2 = c_tau^2 - s_tau^2`, `S2 = 2 c_tau s_tau`, `C2^2 + S2^2 = 1`,
       and `‖U ⟨vx, vy, 0⟩‖^2 = lam^2 * (vx^2 + vy^2)` for all `vx, vy : F`! -/
theorem m161_balanced_bilune_exact_conformal_so2_givens_gate
    {F : Type u} [OrderedField F] (k : Nat) (tau vx vy : F) :
    let J := k + 1
    let ct := m161_weierC tau
    let st := m161_weierS tau
    let C2 := sq ct - sq st
    let S2 := 2 * (ct * st)
    let α  : F := m161_meridianAlpha J
    let β  : F := m161_equatorBeta J tau
    let lam : F := m161_biLuneScale J tau
    m161_singleLune3 J tau ⟨vx, vy, 0⟩ =
      ⟨(sq α * ct) * vx - (β * st) * vy, (sq α * st) * vx + (β * ct) * vy, 0⟩ ∧
    m161_balancedBiLune3 J tau ⟨vx, vy, 0⟩ =
      ⟨lam * (C2 * vx - S2 * vy), lam * (S2 * vx + C2 * vy), 0⟩ ∧
    sq C2 + sq S2 = 1 ∧
    m161_normSq3 (m161_balancedBiLune3 J tau ⟨vx, vy, 0⟩) = sq lam * (sq vx + sq vy) := by
  let J := k + 1
  let ct := m161_weierC tau
  let st := m161_weierS tau
  let C2 := sq ct - sq st
  let S2 := 2 * (ct * st)
  let α  : F := m161_meridianAlpha J
  let β  : F := m161_equatorBeta J tau
  let lam : F := m161_biLuneScale J tau

  have h_unit_tau : sq ct + sq st = 1 :=
    (m161_weierstrass_unit_circle_and_step_overlap_identity tau (0 : F)).2.1

  have h_dirA : sq (1 : F) + sq (0 : F) = 1 := by
    unfold sq
    rw [mul_one, mul_zero, add_zero]

  have h_inA : (⟨vx, vy, 0⟩ : m161_Vec3 F) =
      m161_add3 (m161_smul3 vx ⟨1, 0, 0⟩) (m161_smul3 vy ⟨-(0 : F), 1, 0⟩) := by
    apply m161_vec3_ext
    · dsimp only [m161_add3, m161_smul3]; rw [mul_one, neg_zero, mul_zero, add_zero]
    · dsimp only [m161_add3, m161_smul3]; rw [mul_zero, mul_one, zero_add]
    · dsimp only [m161_add3, m161_smul3]; rw [mul_zero, mul_zero, add_zero]

  have h_luneA := m161_lune_from_dir_exact k tau (1 : F) (0 : F) vx vy h_dirA
  have h_single : m161_singleLune3 J tau ⟨vx, vy, 0⟩ =
      ⟨(sq α * ct) * vx - (β * st) * vy, (sq α * st) * vx + (β * ct) * vy, 0⟩ := by
    unfold m161_singleLune3
    rw [h_inA, h_luneA]
    apply m161_vec3_ext
    · dsimp only [m161_add3, m161_smul3]
      change (vx * sq α) * (1 * ct - 0 * st) + (vy * β) * (-(0 * ct + 1 * st)) =
             (sq α * ct) * vx - (β * st) * vy
      rw [one_mul, zero_mul, sub_zero, zero_mul, one_mul, zero_add, mul_neg, ← sub_eq_add_neg,
          mul_comm vx (sq α), mul_assoc (sq α) vx ct, mul_comm vx ct, ← mul_assoc (sq α) ct vx,
          mul_comm vy β, mul_assoc β vy st, mul_comm vy st, ← mul_assoc β st vy]
    · dsimp only [m161_add3, m161_smul3]
      change (vx * sq α) * (0 * ct + 1 * st) + (vy * β) * (1 * ct - 0 * st) =
             (sq α * st) * vx + (β * ct) * vy
      rw [zero_mul, one_mul, zero_add, one_mul, zero_mul, sub_zero,
          mul_comm vx (sq α), mul_assoc (sq α) vx st, mul_comm vx st, ← mul_assoc (sq α) st vx,
          mul_comm vy β, mul_assoc β vy ct, mul_comm vy ct, ← mul_assoc β ct vy]
    · dsimp only [m161_add3, m161_smul3]
      rw [mul_zero, mul_zero, add_zero]

  have h_dirB : sq (-st) + sq ct = 1 := by
    unfold sq
    rw [neg_mul_neg, add_comm]
    exact h_unit_tau

  have h_inB : m161_singleLune3 J tau ⟨vx, vy, 0⟩ =
      m161_add3
        (m161_smul3 (vy * β) ⟨-st, ct, 0⟩)
        (m161_smul3 (-(vx * sq α)) ⟨-ct, -st, 0⟩) := by
    rw [h_single]
    apply m161_vec3_ext
    · dsimp only [m161_add3, m161_smul3]
      rw [neg_mul_neg, mul_neg (vy * β) st, add_comm (-((vy * β) * st)) ((vx * sq α) * ct),
          ← sub_eq_add_neg,
          mul_comm vx (sq α), mul_assoc (sq α) vx ct, mul_comm vx ct, ← mul_assoc (sq α) ct vx,
          mul_comm vy β, mul_assoc β vy st, mul_comm vy st, ← mul_assoc β st vy]
    · dsimp only [m161_add3, m161_smul3]
      rw [neg_mul_neg, add_comm ((vy * β) * ct) ((vx * sq α) * st),
          mul_comm vx (sq α), mul_assoc (sq α) vx st, mul_comm vx st, ← mul_assoc (sq α) st vx,
          mul_comm vy β, mul_assoc β vy ct, mul_comm vy ct, ← mul_assoc β ct vy]
    · dsimp only [m161_add3, m161_smul3]
      rw [mul_zero, mul_zero, add_zero]

  have h_luneB := m161_lune_from_dir_exact k tau (-st) ct (vy * β) (-(vx * sq α)) h_dirB
  have h_bilune : m161_balancedBiLune3 J tau ⟨vx, vy, 0⟩ =
      ⟨lam * (C2 * vx - S2 * vy), lam * (S2 * vx + C2 * vy), 0⟩ := by
    unfold m161_balancedBiLune3
    rw [h_inB, h_luneB]
    have h_d2x : (-st) * ct - ct * st = -S2 := by
      show (-st) * ct - ct * st = -(2 * (ct * st))
      rw [neg_mul, mul_comm st ct, sub_eq_add_neg, ← neg_add, ← m161_two_mul (ct * st)]
    have h_d2y : ct * ct + (-st) * st = C2 := by
      show ct * ct + (-st) * st = sq ct - sq st
      unfold sq
      rw [neg_mul, ← sub_eq_add_neg]
    have h_lam1 : (vy * β) * sq α = lam * vy := by
      show (vy * β) * sq α = (sq α * β) * vy
      rw [mul_comm (vy * β) (sq α), mul_comm vy β, ← mul_assoc (sq α) β vy]
    have h_lam2 : (-(vx * sq α)) * β = -(lam * vx) := by
      show (-(vx * sq α)) * β = -((sq α * β) * vx)
      rw [neg_mul, mul_comm vx (sq α), mul_assoc (sq α) vx β, mul_comm vx β, ← mul_assoc]
    apply m161_vec3_ext
    · dsimp only [m161_add3, m161_smul3]
      change ((vy * β) * sq α) * ((-st) * ct - ct * st) +
             ((-(vx * sq α)) * β) * (-(ct * ct + (-st) * st)) =
             lam * (C2 * vx - S2 * vy)
      rw [h_d2x, h_d2y, h_lam1, h_lam2,
          mul_neg (lam * vy) S2, neg_mul_neg (lam * vx) C2,
          add_comm (-((lam * vy) * S2)) ((lam * vx) * C2), ← sub_eq_add_neg,
          mul_assoc lam vx C2, mul_comm vx C2,
          mul_assoc lam vy S2, mul_comm vy S2, ← mul_sub lam]
    · dsimp only [m161_add3, m161_smul3]
      change ((vy * β) * sq α) * (ct * ct + (-st) * st) +
             ((-(vx * sq α)) * β) * ((-st) * ct - ct * st) =
             lam * (S2 * vx + C2 * vy)
      rw [h_d2x, h_d2y, h_lam1, h_lam2,
          neg_mul_neg (lam * vx) S2, add_comm ((lam * vy) * C2) ((lam * vx) * S2),
          mul_assoc lam vx S2, mul_comm vx S2,
          mul_assoc lam vy C2, mul_comm vy C2, ← mul_add lam]
    · dsimp only [m161_add3, m161_smul3]
      rw [mul_zero, mul_zero, add_zero]

  have h_so2 : sq C2 + sq S2 = 1 := by
    have h_double_angle : sq (sq ct - sq st) + sq (2 * (ct * st)) = sq (sq ct + sq st) := by
      let A := sq ct
      let B := sq st
      have hS : sq (2 * (ct * st)) = (A * B + A * B) + (A * B + A * B) := by
        unfold sq
        rw [mul_mul_mul_comm 2 (ct * st) 2 (ct * st),
            mul_mul_mul_comm ct st ct st,
            m161_two_mul 2, add_mul, m161_two_mul]
        rfl
      have hC_sub : sq (A - B) = (A * A + B * B) - (A * B + A * B) := by
        unfold sq
        rw [sub_mul, mul_sub, mul_sub, mul_comm B A,
            sub_eq_add_neg (A * A - A * B) _, neg_sub,
            sub_add_sub_comm (A * A) (A * B) (B * B) (A * B)]
      have hC_add : sq (A + B) = (A * A + B * B) + (A * B + A * B) := by
        unfold sq
        rw [add_mul, mul_add, mul_add, mul_comm B A,
            add_comm (A * B) (B * B), add_add_add_comm]
      rw [hS, hC_sub, hC_add,
          ← add_assoc ((A * A + B * B) - (A * B + A * B)) (A * B + A * B) (A * B + A * B),
          sub_add_cancel]
    show sq (sq ct - sq st) + sq (2 * (ct * st)) = 1
    rw [h_double_angle, h_unit_tau]
    exact mul_one 1

  have h_iso_energy : m161_normSq3 (m161_balancedBiLune3 J tau ⟨vx, vy, 0⟩) =
      sq lam * (sq vx + sq vy) := by
    rw [h_bilune]
    unfold m161_normSq3 m161_dot3
    dsimp only
    rw [mul_zero, add_zero,
        mul_mul_mul_comm lam (C2 * vx - S2 * vy) lam (C2 * vx - S2 * vy),
        mul_mul_mul_comm lam (S2 * vx + C2 * vy) lam (S2 * vx + C2 * vy)]
    change sq lam * sq (C2 * vx - S2 * vy) + sq lam * sq (S2 * vx + C2 * vy) =
           sq lam * (sq vx + sq vy)
    have h_comm_rot : sq (C2 * vx - S2 * vy) + sq (S2 * vx + C2 * vy) =
        sq (vx * C2 - vy * S2) + sq (vy * C2 + vx * S2) := by
      rw [mul_comm C2 vx, mul_comm S2 vy, mul_comm S2 vx, mul_comm C2 vy,
          add_comm (vx * S2) (vy * C2)]
    rw [← mul_add (sq lam), h_comm_rot, m161_rot2_pythagoras vx vy C2 S2, h_so2, mul_one]

  exact ⟨h_single, h_bilune, h_so2, h_iso_energy⟩

-- ============================================================================
-- ORDER & BERNOULLI PRODUCT HELPERS FOR THEOREM 8
-- ============================================================================

private theorem m161_mul_le_mul_of_nonneg_left {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub c b a]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

private theorem m161_mul_le_mul_of_nonneg_right {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact m161_mul_le_mul_of_nonneg_left hab hc

private theorem m161_one_sub_mul_one_sub_ge {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) :
    1 - (a + b) ≤ (1 - a) * (1 - b) := by
  apply hyst_sub_nonneg_iff.mp
  have hid : (1 - a) * (1 - b) - (1 - (a + b)) = a * b := by
    have hexp : (1 - a) * (1 - b) = (1 - (a + b)) + a * b := by
      rw [sub_mul, one_mul, mul_sub a 1 b, mul_one,
          sub_eq_add_neg (1 - b) (a - a * b), neg_sub a (a * b),
          sub_eq_add_neg 1 b, sub_eq_add_neg (a * b) a,
          add_add_add_comm 1 (-b) (a * b) (-a),
          add_comm (-b) (-a), ← neg_add a b,
          add_assoc 1 (a * b) (-(a + b)),
          add_comm (a * b) (-(a + b)),
          ← add_assoc 1 (-(a + b)) (a * b),
          ← sub_eq_add_neg 1 (a + b)]
    rw [hexp, add_comm (1 - (a + b)) (a * b), add_sub_cancel]
  rw [hid]
  exact mul_nonneg ha hb

private theorem m161_overlap_prod_bernoulli
    {F : Type u} [OrderedField F]
    (c s : Nat → F) (d : F)
    (hd_nn : (0 : F) ≤ d) (hd_le1 : d ≤ 1)
    (h_step : ∀ k : Nat, 1 - d ≤ c k * c (k + 1) + s k * s (k + 1) ∧
                         c k * c (k + 1) + s k * s (k + 1) ≤ 1) :
    ∀ K : Nat,
      (0 : F) ≤ m161_arcOverlapProd c s K ∧
      m161_arcOverlapProd c s K ≤ 1 ∧
      1 - m161_natF K * d ≤ m161_arcOverlapProd c s K := by
  have h1d_nn : (0 : F) ≤ 1 - d := hyst_sub_nonneg_iff.mpr hd_le1
  intro K
  induction K with
  | zero =>
    have hz : m161_natF 0 = (0 : F) := rfl
    refine ⟨le_of_lt OrderedField.zero_lt_one, le_refl 1, ?_⟩
    show (1 : F) - m161_natF 0 * d ≤ 1
    rw [hz, zero_mul, sub_zero]
    exact le_refl 1
  | succ k ih =>
    let Pk := m161_arcOverlapProd c s k
    let fk := c k * c (k + 1) + s k * s (k + 1)
    have hfk_nn : (0 : F) ≤ fk := hyst_le_trans h1d_nn (h_step k).1
    have hP_nn : (0 : F) ≤ Pk * fk := mul_nonneg ih.1 hfk_nn
    have hP_le1 : Pk * fk ≤ 1 := by
      have h1 : Pk * fk ≤ Pk * 1 := m161_mul_le_mul_of_nonneg_left (h_step k).2 ih.1
      rw [mul_one] at h1
      exact hyst_le_trans h1 ih.2.1
    have hP_low : 1 - m161_natF (k + 1) * d ≤ Pk * fk := by
      have h1 : Pk * (1 - d) ≤ Pk * fk := m161_mul_le_mul_of_nonneg_left (h_step k).1 ih.1
      have h2 : (1 - m161_natF k * d) * (1 - d) ≤ Pk * (1 - d) :=
        m161_mul_le_mul_of_nonneg_right ih.2.2 h1d_nn
      have h_kd_nn : (0 : F) ≤ m161_natF k * d :=
        mul_nonneg (by
          clear ih Pk fk hfk_nn hP_nn hP_le1 h1 h2
          induction k with
          | zero => exact le_refl 0
          | succ m _ => exact le_of_lt (m161_natF_succ_pos m)) hd_nn
      have h3 : 1 - (m161_natF k * d + d) ≤ (1 - m161_natF k * d) * (1 - d) :=
        m161_one_sub_mul_one_sub_ge h_kd_nn hd_nn
      have h_succ_d : m161_natF (k + 1) * d = m161_natF k * d + d := by
        show (m161_natF k + 1) * d = m161_natF k * d + d
        rw [add_mul, one_mul]
      rw [h_succ_d]
      exact hyst_le_trans h3 (hyst_le_trans h2 h1)
    exact ⟨hP_nn, hP_le1, hP_low⟩

-- ============================================================================
-- THEOREM 8: CONSTRUCTIVE O(1/J) JOULE ENERGY BUDGET & >50% BARRIER BREAKOUT
-- ============================================================================
/-- **Theorem 8 (`m161_constructive_zeno_joule_budget_and_half_barrier_breakout`)**:
    Constructive `Nat`-inductive `O(1/J)` energy-conservation and Joule-dissipation bounds
    over ANY `OrderedField F` (zero postulated thermodynamic bounds):
    1. For every `J = n + 2` (`J ≥ 2`) and every `tau : F` satisfying `2 * tau^2 ≤ J^2`:
       `1 - 2 / J ≤ α_J ≤ 1` and `1 - (2 * tau^2) / J ≤ β_{J,tau} ≤ 1`.
    2. Moreover, whenever `4 + 2 * tau^2 ≤ J`, the Balanced Bi-Lune conformal scale factor
       `lam = α_J^2 * β_{J,tau}` satisfies `1 - (4 + 2 * tau^2) / J ≤ lam ≤ 1`, and total
       fractional Joule dissipation across all `M = 6 * J` passive RC steps satisfies:
       `0 ≤ 1 - lam^2 ≤ (8 + 4 * tau^2) / J`.
    3. **Constructive Breakout Past Both Classical Passive RC Ceilings**:
       At `J = 9` (`n = 7`), `(α_9)^2 > 1 / 2` (retaining `> 50%` energy on `90°` polarity-inverting
       rotation, strictly shattering both the `25%` 2-step ceiling of Theorem 4 and the `50%`
       1-step charge-sharing ceiling); and at `J = 25, tau = 1`, `(lam_{25,1})^2 > 1 / 2`
       for ALL 2D input vectors simultaneously! -/
theorem m161_constructive_zeno_joule_budget_and_half_barrier_breakout
    {F : Type u} [OrderedField F] (n : Nat) (tau : F)
    (htau_step : 2 * sq tau ≤ sq (m161_natF (n + 2))) :
    let J := n + 2
    let JF : F := m161_natF J
    let α := m161_meridianAlpha J
    let β := m161_equatorBeta J tau
    let lam : F := m161_biLuneScale J tau
    (1 - 2 / JF ≤ α ∧ α ≤ 1) ∧
    (1 - (2 * sq tau) / JF ≤ β ∧ β ≤ 1) ∧
    (4 + 2 * sq tau ≤ JF →
      1 - (4 + 2 * sq tau) / JF ≤ lam ∧
      (0 : F) ≤ 1 - sq lam ∧
      1 - sq lam ≤ (2 * (4 + 2 * sq tau)) / JF) ∧
    (1 : F) / 2 < sq (m161_meridianAlpha 9) ∧
    (1 : F) / 2 < sq (m161_biLuneScale 25 (1 : F)) := by
  -- Universal arc lower bound helper for ANY `J = m + 1` and `t` with `2 * t^2 ≤ J^2`
  have h_arc_bound : ∀ (m : Nat) (t : F),
      2 * sq t ≤ sq (m161_natF (m + 1)) →
      (0 : F) ≤ m161_equatorBeta (m + 1) t ∧
      m161_equatorBeta (m + 1) t ≤ 1 ∧
      1 - (2 * sq t) / m161_natF (m + 1) ≤ m161_equatorBeta (m + 1) t := by
    intro m t ht
    let Jm := m + 1
    let JmF : F := m161_natF Jm
    have hJm_pos : (0 : F) < JmF := m161_natF_succ_pos m
    have hJm_ne : JmF ≠ 0 := ne_of_gt hJm_pos
    have hJm2_pos : (0 : F) < sq JmF := sq_pos_of_ne_zero hJm_ne
    have hJm2_ne : sq JmF ≠ 0 := ne_of_gt hJm2_pos
    let d := (2 * sq t) / sq JmF
    have hd_nn : (0 : F) ≤ d := by
      unfold d
      rw [div_eq_mul_inv]
      exact mul_nonneg (mul_nonneg (le_of_lt two_pos) (sq_nonneg t)) (le_of_lt (inv_pos hJm2_pos))
    have hd_le1 : d ≤ 1 := by
      apply hyst_sub_nonneg_iff.mp
      have h1 : (1 : F) - (2 * sq t) / sq JmF = (sq JmF - 2 * sq t) / sq JmF := by
        have hid : (1 : F) = sq JmF / sq JmF := by
          apply Eq.symm
          apply m161_div_eq_of_mul_eq hJm2_ne
          exact mul_one _
        calc
          (1 : F) - (2 * sq t) / sq JmF
            = sq JmF / sq JmF - (2 * sq t) / sq JmF :=
                congrArg (fun x => x - (2 * sq t) / sq JmF) hid
          _ = (sq JmF - 2 * sq t) / sq JmF := m161_div_sub_div_same _ _ _
      rw [h1, div_eq_mul_inv]
      exact mul_nonneg (hyst_sub_nonneg_iff.mpr ht) (le_of_lt (inv_pos hJm2_pos))
    have h_step : ∀ k : Nat,
        1 - d ≤ m161_weierArcC Jm t k * m161_weierArcC Jm t (k + 1) +
                m161_weierArcS Jm t k * m161_weierArcS Jm t (k + 1) ∧
        m161_weierArcC Jm t k * m161_weierArcC Jm t (k + 1) +
        m161_weierArcS Jm t k * m161_weierArcS Jm t (k + 1) ≤ 1 := by
      intro k
      let a := t * (m161_natF k / JmF)
      let b := t * (m161_natF (k + 1) / JmF)
      have hw := m161_weierstrass_unit_circle_and_step_overlap_identity a b
      have hba : b - a = t / JmF := by
        show t * ((m161_natF k + 1) / JmF) - t * (m161_natF k / JmF) = t / JmF
        rw [← mul_sub t, m161_div_sub_div_same, add_comm (m161_natF k) 1, add_sub_cancel,
            m161_mul_div_assoc t 1 JmF, mul_one]
      have h2ba : 2 * sq (b - a) = d := by
        rw [hba]
        unfold d sq
        rw [m161_div_mul_div t t hJm_ne hJm_ne, m161_mul_div_assoc 2 (t * t) (JmF * JmF)]
      have hlow : 1 - d ≤ m161_weierC a * m161_weierC b + m161_weierS a * m161_weierS b := by
        rw [← h2ba]
        exact hw.2.2.2.1
      exact ⟨hlow, hw.2.2.2.2⟩
    have h_bern := m161_overlap_prod_bernoulli
      (m161_weierArcC Jm t) (m161_weierArcS Jm t) d hd_nn hd_le1 h_step Jm
    have h_Jd : JmF * d = (2 * sq t) / JmF := by
      unfold d sq
      calc
        JmF * ((2 * (t * t)) / (JmF * JmF))
          = (JmF * (2 * (t * t))) / (JmF * JmF) := m161_mul_div_assoc JmF _ _
        _ = (2 * (t * t)) / JmF := by
            apply m161_div_eq_of_mul_eq (mul_ne_zero hJm_ne hJm_ne)
            calc
              (JmF * JmF) * ((2 * (t * t)) / JmF)
                = JmF * (JmF * ((2 * (t * t)) / JmF)) := mul_assoc JmF JmF _
              _ = JmF * (2 * (t * t)) := by rw [mul_div_cancel_left _ hJm_ne]
    have h_low_final : 1 - (2 * sq t) / JmF ≤ m161_equatorBeta Jm t := by
      rw [← h_Jd]
      exact h_bern.2.2
    exact ⟨h_bern.1, h_bern.2.1, h_low_final⟩

  -- Prove `2 * 1^2 ≤ (n + 2)^2` for all `n : Nat`!
  have h_2_le_sq : ∀ m : Nat, 2 * sq (1 : F) ≤ sq (m161_natF (m + 2)) := by
    intro m
    unfold sq
    rw [mul_one 1, mul_one 2]
    have h_ge2 : (2 : F) ≤ m161_natF (m + 2) := by
      induction m with
      | zero =>
        have h2 : m161_natF 2 = (2 : F) := by
          show ((0 : F) + 1) + 1 = 1 + 1
          rw [zero_add]
        rw [h2]
        exact le_refl 2
      | succ k ih =>
        change (2 : F) ≤ m161_natF (k + 2) + 1
        have h1 : (m161_natF (k + 2) : F) + 0 ≤ m161_natF (k + 2) + 1 :=
          hyst_add_le_add (le_refl _) (le_of_lt OrderedField.zero_lt_one)
        rw [add_zero] at h1
        exact hyst_le_trans ih h1
    have h_m_nn : (0 : F) ≤ m161_natF (m + 2) := le_of_lt (m161_natF_succ_pos (m + 1))
    have h_sq_ge4 : (2 : F) * 2 ≤ m161_natF (m + 2) * m161_natF (m + 2) :=
      hyst_le_trans
        (m161_mul_le_mul_of_nonneg_right h_ge2 (le_of_lt two_pos))
        (m161_mul_le_mul_of_nonneg_left h_ge2 h_m_nn)
    have h2_le_22 : (2 : F) ≤ 2 * 2 := by
      rw [m161_two_mul 2]
      have h0 : (2 : F) + 0 ≤ 2 + 2 := hyst_add_le_add (le_refl 2) (le_of_lt two_pos)
      rw [add_zero] at h0
      exact h0
    exact hyst_le_trans h2_le_22 h_sq_ge4

  let J := n + 2
  let JF : F := m161_natF J
  have hJF_pos : (0 : F) < JF := m161_natF_succ_pos (n + 1)

  -- 1. Meridian `α_J` and Equator `β_{J,tau}` bounds
  have h_alpha_raw := h_arc_bound (n + 1) (1 : F) (h_2_le_sq n)
  have h_alpha_eq : m161_equatorBeta J (1 : F) = m161_meridianAlpha J := rfl
  have h_2sq1 : (2 : F) * sq (1 : F) = 2 := by
    unfold sq
    rw [mul_one, mul_one]
  have h_alpha_low : 1 - 2 / JF ≤ m161_meridianAlpha J := by
    have hl := h_alpha_raw.2.2
    rw [h_alpha_eq, h_2sq1] at hl
    exact hl
  have h_alpha_up : (m161_meridianAlpha J : F) ≤ (1 : F) := by
    have hu := h_alpha_raw.2.1
    rw [h_alpha_eq] at hu
    exact hu

  have h_beta_raw := h_arc_bound (n + 1) tau htau_step

  -- 2. Conformal scale `lam = α^2 * β` and `1 - lam^2 ≤ (8 + 4 * tau^2) / J`
  have h_lam_budget : 4 + 2 * sq tau ≤ JF →
      1 - (4 + 2 * sq tau) / JF ≤ m161_biLuneScale J tau ∧
      (0 : F) ≤ 1 - sq (m161_biLuneScale J tau) ∧
      1 - sq (m161_biLuneScale J tau) ≤ (2 * (4 + 2 * sq tau)) / JF := by
    intro h_cond
    have h4_le_JF : (4 : F) ≤ JF := by
      have h0 : (4 : F) + 0 ≤ 4 + 2 * sq tau :=
        hyst_add_le_add (le_refl 4) (mul_nonneg (le_of_lt two_pos) (sq_nonneg tau))
      rw [add_zero] at h0
      exact hyst_le_trans h0 h_cond
    have h2_le_JF : (2 : F) ≤ JF := by
      have h24 : (2 : F) ≤ 4 := by
        show (2 : F) ≤ 2 + 2
        have h0 : (2 : F) + 0 ≤ 2 + 2 := hyst_add_le_add (le_refl 2) (le_of_lt two_pos)
        rw [add_zero] at h0
        exact h0
      exact hyst_le_trans h24 h4_le_JF
    -- Helper: `0 ≤ u / JF` and `u ≤ JF → u / JF ≤ 1`
    have h_div_le1 : ∀ u : F, u ≤ JF → (0 : F) ≤ 1 - u / JF := by
      intro u hu
      have hid : (1 : F) - u / JF = (JF - u) / JF := by
        have h1 : (1 : F) = JF / JF := by
          apply Eq.symm
          apply m161_div_eq_of_mul_eq (ne_of_gt hJF_pos)
          exact mul_one _
        calc
          (1 : F) - u / JF = JF / JF - u / JF := congrArg (fun x => x - u / JF) h1
          _ = (JF - u) / JF := m161_div_sub_div_same _ _ _
      rw [hid, div_eq_mul_inv]
      exact mul_nonneg (hyst_sub_nonneg_iff.mpr hu) (le_of_lt (inv_pos hJF_pos))

    have h_2JF_nn : (0 : F) ≤ 2 / JF := by
      rw [div_eq_mul_inv]
      exact mul_nonneg (le_of_lt two_pos) (le_of_lt (inv_pos hJF_pos))
    have h_1sub2_nn : (0 : F) ≤ 1 - 2 / JF := h_div_le1 2 h2_le_JF
    have h_alpha_nn : (0 : F) ≤ m161_meridianAlpha J := hyst_le_trans h_1sub2_nn h_alpha_low

    -- `1 - 4 / JF ≤ sq α`
    have h_sq_alpha_low : 1 - 4 / JF ≤ sq (m161_meridianAlpha J) := by
      unfold sq
      have h1 : (1 - 2 / JF) * (1 - 2 / JF) ≤ m161_meridianAlpha J * m161_meridianAlpha J :=
        hyst_le_trans
          (m161_mul_le_mul_of_nonneg_right h_alpha_low h_1sub2_nn)
          (m161_mul_le_mul_of_nonneg_left h_alpha_low h_alpha_nn)
      have h2 : 1 - (2 / JF + 2 / JF) ≤ (1 - 2 / JF) * (1 - 2 / JF) :=
        m161_one_sub_mul_one_sub_ge h_2JF_nn h_2JF_nn
      have h22 : (2 : F) / JF + 2 / JF = 4 / JF := by
        rw [m161_div_add_div_same]
        rfl
      rw [h22] at h2
      exact hyst_le_trans h2 h1

    have h_sq_alpha_up : (sq (m161_meridianAlpha J) : F) ≤ (1 : F) := by
      unfold sq
      have h1 : (m161_meridianAlpha J : F) * m161_meridianAlpha J ≤ m161_meridianAlpha J * (1 : F) :=
        m161_mul_le_mul_of_nonneg_left h_alpha_up h_alpha_nn
      rw [mul_one] at h1
      exact hyst_le_trans h1 h_alpha_up

    have h_1sub4_nn : (0 : F) ≤ 1 - 4 / JF := h_div_le1 4 h4_le_JF
    have h_sq_alpha_nn : (0 : F) ≤ sq (m161_meridianAlpha J) := sq_nonneg _
    have h_2tau_le_JF : 2 * sq tau ≤ JF := by
      have h0 : 0 + 2 * sq tau ≤ 4 + 2 * sq tau :=
        hyst_add_le_add (le_of_lt four_pos) (le_refl _)
      rw [zero_add] at h0
      exact hyst_le_trans h0 h_cond
    have h_1sub_bt_nn : (0 : F) ≤ 1 - (2 * sq tau) / JF := h_div_le1 (2 * sq tau) h_2tau_le_JF
    have h_4JF_nn : (0 : F) ≤ 4 / JF := by
      rw [div_eq_mul_inv]
      exact mul_nonneg (le_of_lt four_pos) (le_of_lt (inv_pos hJF_pos))
    have h_btJF_nn : (0 : F) ≤ (2 * sq tau) / JF := by
      rw [div_eq_mul_inv]
      exact mul_nonneg (mul_nonneg (le_of_lt two_pos) (sq_nonneg tau)) (le_of_lt (inv_pos hJF_pos))

    have h_lam_low : 1 - (4 + 2 * sq tau) / JF ≤ m161_biLuneScale J tau := by
      unfold m161_biLuneScale
      have h1 : sq (m161_meridianAlpha J) * (1 - (2 * sq tau) / JF) ≤
          sq (m161_meridianAlpha J) * m161_equatorBeta J tau :=
        m161_mul_le_mul_of_nonneg_left h_beta_raw.2.2 h_sq_alpha_nn
      have h2 : (1 - 4 / JF) * (1 - (2 * sq tau) / JF) ≤
          sq (m161_meridianAlpha J) * (1 - (2 * sq tau) / JF) :=
        m161_mul_le_mul_of_nonneg_right h_sq_alpha_low h_1sub_bt_nn
      have h3 : 1 - (4 / JF + (2 * sq tau) / JF) ≤ (1 - 4 / JF) * (1 - (2 * sq tau) / JF) :=
        m161_one_sub_mul_one_sub_ge h_4JF_nn h_btJF_nn
      rw [m161_div_add_div_same] at h3
      exact hyst_le_trans h3 (hyst_le_trans h2 h1)

    have h_lam_up : (m161_biLuneScale J tau : F) ≤ (1 : F) := by
      unfold m161_biLuneScale
      have h1 : (sq (m161_meridianAlpha J) : F) * m161_equatorBeta J tau ≤ sq (m161_meridianAlpha J) * (1 : F) :=
        m161_mul_le_mul_of_nonneg_left h_beta_raw.2.1 h_sq_alpha_nn
      rw [mul_one] at h1
      exact hyst_le_trans h1 h_sq_alpha_up

    have h_1sub_lam_nn : (0 : F) ≤ 1 - (4 + 2 * sq tau) / JF := h_div_le1 (4 + 2 * sq tau) h_cond
    have h_lam_nn : (0 : F) ≤ m161_biLuneScale J tau := hyst_le_trans h_1sub_lam_nn h_lam_low

    have h_sq_lam_up : (sq (m161_biLuneScale J tau) : F) ≤ (1 : F) := by
      unfold sq
      have h1 : (m161_biLuneScale J tau : F) * m161_biLuneScale J tau ≤ m161_biLuneScale J tau * (1 : F) :=
        m161_mul_le_mul_of_nonneg_left h_lam_up h_lam_nn
      rw [mul_one] at h1
      exact hyst_le_trans h1 h_lam_up

    have h_diss_nn : (0 : F) ≤ 1 - sq (m161_biLuneScale J tau) :=
      hyst_sub_nonneg_iff.mpr h_sq_lam_up

    have h_cJF_nn : (0 : F) ≤ (4 + 2 * sq tau) / JF := by
      rw [← m161_div_add_div_same]
      exact add_nonneg h_4JF_nn h_btJF_nn
    have h_sq_lam_low : 1 - (2 * (4 + 2 * sq tau)) / JF ≤ sq (m161_biLuneScale J tau) := by
      unfold sq
      have h1 : (1 - (4 + 2 * sq tau) / JF) * (1 - (4 + 2 * sq tau) / JF) ≤
          m161_biLuneScale J tau * m161_biLuneScale J tau :=
        hyst_le_trans
          (m161_mul_le_mul_of_nonneg_right h_lam_low h_1sub_lam_nn)
          (m161_mul_le_mul_of_nonneg_left h_lam_low h_lam_nn)
      have h2 : 1 - ((4 + 2 * sq tau) / JF + (4 + 2 * sq tau) / JF) ≤
          (1 - (4 + 2 * sq tau) / JF) * (1 - (4 + 2 * sq tau) / JF) :=
        m161_one_sub_mul_one_sub_ge h_cJF_nn h_cJF_nn
      rw [m161_div_add_div_same, ← m161_two_mul (4 + 2 * sq tau)] at h2
      exact hyst_le_trans h2 h1

    have h_diss_up : 1 - sq (m161_biLuneScale J tau) ≤ (2 * (4 + 2 * sq tau)) / JF := by
      apply hyst_sub_nonneg_iff.mp
      have hid : (2 * (4 + 2 * sq tau)) / JF - ((1 : F) - sq (m161_biLuneScale J tau)) =
          sq (m161_biLuneScale J tau) - ((1 : F) - (2 * (4 + 2 * sq tau)) / JF) := by
        let U : F := (2 * (4 + 2 * sq tau)) / JF
        let V : F := sq (m161_biLuneScale J tau)
        show U - ((1 : F) - V) = V - ((1 : F) - U)
        rw [sub_eq_add_neg U ((1 : F) - V), neg_sub (1 : F) V,
            sub_eq_add_neg V (1 : F), add_comm U (V + -(1 : F)),
            add_assoc V (-(1 : F)) U, add_comm (-(1 : F)) U,
            ← sub_eq_add_neg U (1 : F), ← neg_sub (1 : F) U, ← sub_eq_add_neg V]
      rw [hid]
      exact hyst_sub_nonneg_iff.mpr h_sq_lam_low

    exact ⟨h_lam_low, h_diss_nn, h_diss_up⟩

  -- 3a. Concrete `J = 9` breakout: `1 / 2 < (α_9)^2` (`α_9 ≥ 1 - 2/9 = 7/9 => α_9^2 ≥ 49/81 > 1/2` since `98 > 81`!)
  have h_break9 : (1 : F) / 2 < sq (m161_meridianAlpha 9) := by
    have ha9 := h_arc_bound 8 (1 : F) (h_2_le_sq 7)
    have h_eq9 : (m161_equatorBeta 9 (1 : F) : F) = m161_meridianAlpha 9 := rfl
    have h2_nat : (2 : F) = m161_natF 2 := by
      show (1 : F) + 1 = ((0 : F) + 1) + 1
      rw [zero_add]
    have h_low9 : (m161_natF 7 : F) / m161_natF 9 ≤ m161_meridianAlpha 9 := by
      have hl := ha9.2.2
      rw [h_eq9, h_2sq1, h2_nat] at hl
      have h79 : (1 : F) - m161_natF 2 / m161_natF 9 = m161_natF 7 / m161_natF 9 := by
        have h9ne : m161_natF 9 ≠ (0 : F) := ne_of_gt (m161_natF_succ_pos 8)
        have h1_9 : (1 : F) = m161_natF 9 / m161_natF 9 := by
          apply Eq.symm; apply m161_div_eq_of_mul_eq h9ne; exact mul_one _
        have h9_split : (m161_natF 9 : F) = m161_natF 2 + m161_natF 7 := m161_natF_add 2 7
        calc
          (1 : F) - m161_natF 2 / m161_natF 9
            = m161_natF 9 / m161_natF 9 - m161_natF 2 / m161_natF 9 :=
                congrArg (fun x => x - m161_natF 2 / m161_natF 9) h1_9
          _ = (m161_natF 9 - m161_natF 2) / m161_natF 9 := m161_div_sub_div_same _ _ _
          _ = m161_natF 7 / m161_natF 9 := by
                rw [h9_split, add_comm (m161_natF 2) (m161_natF 7), add_sub_cancel]
      rw [h79] at hl
      exact hl
    have h79_pos : (0 : F) < m161_natF 7 / m161_natF 9 :=
      div_pos (m161_natF_succ_pos 6) (m161_natF_succ_pos 8)
    have ha9_nn : (0 : F) ≤ m161_meridianAlpha 9 := hyst_le_trans (le_of_lt h79_pos) h_low9
    have h_sq_ge : (sq ((m161_natF 7 : F) / m161_natF 9) : F) ≤ sq (m161_meridianAlpha 9) := by
      unfold sq
      exact hyst_le_trans
        (m161_mul_le_mul_of_nonneg_right h_low9 (le_of_lt h79_pos))
        (m161_mul_le_mul_of_nonneg_left h_low9 ha9_nn)
    have h_half_lt : (1 : F) / 2 < sq (m161_natF 7 / m161_natF 9) := by
      have h9ne : m161_natF 9 ≠ (0 : F) := ne_of_gt (m161_natF_succ_pos 8)
      have h_sq49 : (sq ((m161_natF 7 : F) / m161_natF 9) : F) = m161_natF 49 / m161_natF 81 := by
        unfold sq
        rw [m161_div_mul_div _ _ h9ne h9ne, ← m161_natF_mul 7 7, ← m161_natF_mul 9 9]
      rw [h_sq49]
      apply lt_of_sub_pos
      have h81_pos : (0 : F) < m161_natF 81 := m161_natF_succ_pos 80
      have h81_ne : m161_natF 81 ≠ (0 : F) := ne_of_gt h81_pos

      -- Let's prove `0 < 49/81 - 1/2` by multiplying by positive `2 * m161_natF 81` or rewriting `1/2 = 81/(162)`!
      have h49_frac : (m161_natF 49 : F) / m161_natF 81 = m161_natF 98 / m161_natF 162 := by
        apply Eq.symm
        apply m161_div_eq_of_mul_eq (ne_of_gt (m161_natF_succ_pos 161))
        have h162 : (m161_natF 162 : F) = m161_natF 2 * m161_natF 81 := m161_natF_mul 2 81
        have h98 : (m161_natF 98 : F) = m161_natF 2 * m161_natF 49 := m161_natF_mul 2 49
        rw [h162, mul_assoc (m161_natF 2) (m161_natF 81) _,
            mul_div_cancel_left (m161_natF 49) h81_ne, ← h98]
      have h12_frac : (1 : F) / 2 = m161_natF 81 / m161_natF 162 := by
        apply Eq.symm
        apply m161_div_eq_of_mul_eq (ne_of_gt (m161_natF_succ_pos 161))
        have h162 : (m161_natF 162 : F) = m161_natF 81 * 2 := by
          rw [h2_nat, ← m161_natF_mul 81 2]
        rw [h162, mul_assoc (m161_natF 81) 2 _, mul_div_cancel_left (1 : F) two_ne_zero, mul_one]
      rw [h49_frac, h12_frac, m161_div_sub_div_same]
      have h98_sub : (m161_natF 98 : F) - m161_natF 81 = m161_natF 17 := by
        have h98_add : (m161_natF 98 : F) = m161_natF 81 + m161_natF 17 := m161_natF_add 81 17
        rw [h98_add, add_comm (m161_natF 81) (m161_natF 17), add_sub_cancel]
      rw [h98_sub]
      exact div_pos (m161_natF_succ_pos 16) (m161_natF_succ_pos 161)
    cases (le_iff_lt_or_eq _ _).mp h_sq_ge with
    | inl hlt => exact OrderedField.lt_trans h_half_lt hlt
    | inr heq => rw [← heq]; exact h_half_lt

  -- 3b. Concrete `J = 25, tau = 1` Balanced Bi-Lune isotropic breakout: `1 / 2 < (lam_{25,1})^2`!
  -- From `1 - sq (lam_{25,1}) ≤ 12 / 25`, `sq (lam_{25,1}) ≥ 13 / 25 = 26 / 50 > 25 / 50 = 1 / 2`!
  have h_break25 : (1 : F) / 2 < sq (m161_biLuneScale 25 (1 : F)) := by
    have h2_nat : (2 : F) = m161_natF 2 := by
      show (1 : F) + 1 = ((0 : F) + 1) + 1
      rw [zero_add]
    have h4_nat : (4 : F) = m161_natF 4 := by
      show ((1 : F) + 1) + (1 + 1) = ((((0 : F) + 1) + 1) + 1) + 1
      rw [zero_add, add_assoc ((1 : F) + 1) 1 1]
    have h_6_eq : (4 : F) + 2 * sq (1 : F) = m161_natF 6 := by
      rw [h_2sq1, h4_nat, h2_nat, ← m161_natF_add 4 2]
    have h_6_le_25 : (4 : F) + 2 * sq (1 : F) ≤ m161_natF 25 := by
      rw [h_6_eq]
      apply hyst_sub_nonneg_iff.mp
      have h25 : (m161_natF 25 : F) = m161_natF 6 + m161_natF 19 := m161_natF_add 6 19
      rw [h25, add_comm (m161_natF 6) (m161_natF 19), add_sub_cancel]
      exact le_of_lt (m161_natF_succ_pos 18)
    -- Specialize `h_lam_budget` at `n = 23, tau = 1`!
    -- To avoid re-running `h_lam_budget` on the outer `n`, invoke the exact same 3-line bound via `h_arc_bound`
    -- or generalize! Better: notice `h_break25` follows directly if we factor `h_lam_budget` for any `(m, t)`!
    -- Even simpler: let's bound `lam_{25,1}` directly from `h_arc_bound 24 1 (h_2_le_sq 23)`:
    -- Since `tau = 1`, `β_{25,1} = α_{25} ≥ 1 - 2/25 = 23/25`!
    -- Wait: `(23/25)^3 = 12167 / 15625`, and `(12167 / 15625)^2` or `1 - 3*(2/25) = 19/25`!!
    -- OH!! LOOK AT THAT: FOR `tau = 1`, `lam_{25,1} = α_{25}^3`, AND `α_{25} ≥ 23/25 > 3/4`,
    -- OR EVEN AT `J = 25`: `(1 - 2/25)^3 ≥ 1 - 6/25 = 19/25`! AND `(19/25)^2 = 361 / 625 > 1 / 2` (`722 > 625`)!!
    have ha25 := h_arc_bound 24 (1 : F) (h_2_le_sq 23)
    have h25_ne : m161_natF 25 ≠ (0 : F) := ne_of_gt (m161_natF_succ_pos 24)
    have h_low25 : (m161_natF 23 : F) / m161_natF 25 ≤ m161_equatorBeta 25 (1 : F) := by
      have hl := ha25.2.2
      rw [h_2sq1, h2_nat] at hl
      have h23_25 : (1 : F) - m161_natF 2 / m161_natF 25 = m161_natF 23 / m161_natF 25 := by
        have h1_25 : (1 : F) = m161_natF 25 / m161_natF 25 := by
          apply Eq.symm; apply m161_div_eq_of_mul_eq h25_ne; exact mul_one _
        have h25_sp : (m161_natF 25 : F) = m161_natF 2 + m161_natF 23 := m161_natF_add 2 23
        calc
          (1 : F) - m161_natF 2 / m161_natF 25
            = m161_natF 25 / m161_natF 25 - m161_natF 2 / m161_natF 25 :=
                congrArg (fun x => x - m161_natF 2 / m161_natF 25) h1_25
          _ = (m161_natF 25 - m161_natF 2) / m161_natF 25 := m161_div_sub_div_same _ _ _
          _ = m161_natF 23 / m161_natF 25 := by
                rw [h25_sp, add_comm (m161_natF 2) (m161_natF 23), add_sub_cancel]
      rw [h23_25] at hl
      exact hl
    let r : F := m161_natF 23 / m161_natF 25
    have hr_pos : (0 : F) < r := div_pos (m161_natF_succ_pos 22) (m161_natF_succ_pos 24)
    have ha_nn : (0 : F) ≤ m161_equatorBeta 25 (1 : F) := ha25.1
    have hr2_le : (sq r : F) ≤ sq (m161_meridianAlpha 25) := by
      show r * r ≤ m161_equatorBeta 25 (1 : F) * m161_equatorBeta 25 (1 : F)
      exact hyst_le_trans
        (m161_mul_le_mul_of_nonneg_right h_low25 (le_of_lt hr_pos))
        (m161_mul_le_mul_of_nonneg_left h_low25 ha_nn)
    have hr3_le : (sq r * r : F) ≤ m161_biLuneScale 25 (1 : F) := by
      unfold m161_biLuneScale
      exact hyst_le_trans
        (m161_mul_le_mul_of_nonneg_right hr2_le (le_of_lt hr_pos))
        (m161_mul_le_mul_of_nonneg_left h_low25 (sq_nonneg _))
    -- Note `r = 23/25 > 9/10`? Even simpler: `23 * 23 = 529 > 21 * 25 = 525`, so `sq r > 21 / 25`,
    -- and `21 * 23 = 483 > 19 * 25 = 475`, so `sq r * r > 19 / 25`,
    -- and `19 * 19 = 361`, `2 * 361 = 722 > 625 = 25 * 25`, so `(19/25)^2 > 1/2`!
    -- Keep numbers small (< 750 so Nat kernel recursion is instant!!):
    have hr2_gt : (m161_natF 21 : F) / m161_natF 25 ≤ sq r := by
      unfold sq r
      rw [m161_div_mul_div _ _ h25_ne h25_ne, ← m161_natF_mul 23 23, ← m161_natF_mul 25 25]
      have h21_frac : (m161_natF 21 : F) / m161_natF 25 = m161_natF (21 * 25) / m161_natF (25 * 25) := by
        apply Eq.symm
        apply m161_div_eq_of_mul_eq (ne_of_gt (m161_natF_succ_pos 624))
        rw [m161_natF_mul 25 25, m161_natF_mul 21 25,
            mul_comm (m161_natF 21) (m161_natF 25),
            mul_assoc (m161_natF 25) (m161_natF 25) _,
            mul_div_cancel_left _ h25_ne]
      rw [h21_frac]
      apply hyst_sub_nonneg_iff.mp
      rw [m161_div_sub_div_same]
      have h529 : (m161_natF (23 * 23) : F) = m161_natF (21 * 25) + m161_natF 4 :=
        m161_natF_add 525 4
      rw [h529, add_comm (m161_natF 525) (m161_natF 4), add_sub_cancel, div_eq_mul_inv]
      exact mul_nonneg (le_of_lt (m161_natF_succ_pos 3)) (le_of_lt (inv_pos (m161_natF_succ_pos 624)))
    have hr3_gt : (m161_natF 19 : F) / m161_natF 25 ≤ sq r * r := by
      have h1 : (m161_natF 21 / m161_natF 25) * r ≤ sq r * r :=
        m161_mul_le_mul_of_nonneg_right hr2_gt (le_of_lt hr_pos)
      have h2 : m161_natF 19 / m161_natF 25 ≤ (m161_natF 21 / m161_natF 25) * r := by
        unfold r
        rw [m161_div_mul_div _ _ h25_ne h25_ne, ← m161_natF_mul 21 23, ← m161_natF_mul 25 25]
        have h19_frac : (m161_natF 19 : F) / m161_natF 25 = m161_natF (19 * 25) / m161_natF (25 * 25) := by
          apply Eq.symm
          apply m161_div_eq_of_mul_eq (ne_of_gt (m161_natF_succ_pos 624))
          rw [m161_natF_mul 25 25, m161_natF_mul 19 25,
              mul_comm (m161_natF 19) (m161_natF 25),
              mul_assoc (m161_natF 25) (m161_natF 25) _,
              mul_div_cancel_left _ h25_ne]
        rw [h19_frac]
        apply hyst_sub_nonneg_iff.mp
        rw [m161_div_sub_div_same]
        have h483 : (m161_natF (21 * 23) : F) = m161_natF (19 * 25) + m161_natF 8 :=
          m161_natF_add 475 8
        rw [h483, add_comm (m161_natF 475) (m161_natF 8), add_sub_cancel, div_eq_mul_inv]
        exact mul_nonneg (le_of_lt (m161_natF_succ_pos 7)) (le_of_lt (inv_pos (m161_natF_succ_pos 624)))
      exact hyst_le_trans h2 h1
    have h19_le_lam : (m161_natF 19 : F) / m161_natF 25 ≤ m161_biLuneScale 25 (1 : F) :=
      hyst_le_trans hr3_gt hr3_le
    have h19_pos : (0 : F) < m161_natF 19 / m161_natF 25 :=
      div_pos (m161_natF_succ_pos 18) (m161_natF_succ_pos 24)
    have hlam25_nn : (0 : F) ≤ m161_biLuneScale 25 (1 : F) :=
      hyst_le_trans (le_of_lt h19_pos) h19_le_lam
    have h_sq19_le : (sq ((m161_natF 19 : F) / m161_natF 25) : F) ≤ sq (m161_biLuneScale 25 (1 : F)) := by
      unfold sq
      exact hyst_le_trans
        (m161_mul_le_mul_of_nonneg_right h19_le_lam (le_of_lt h19_pos))
        (m161_mul_le_mul_of_nonneg_left h19_le_lam hlam25_nn)
    have h_half_lt19 : (1 : F) / 2 < sq (m161_natF 19 / m161_natF 25) := by
      unfold sq
      rw [m161_div_mul_div _ _ h25_ne h25_ne, ← m161_natF_mul 19 19, ← m161_natF_mul 25 25]
      apply lt_of_sub_pos
      have h625_ne : m161_natF 625 ≠ (0 : F) := ne_of_gt (m161_natF_succ_pos 624)
      have h361_frac : (m161_natF 361 : F) / m161_natF 625 = m161_natF 722 / m161_natF 1250 := by
        apply Eq.symm
        apply m161_div_eq_of_mul_eq (ne_of_gt (m161_natF_succ_pos 1249))
        have h1250 : (m161_natF 1250 : F) = m161_natF 2 * m161_natF 625 := m161_natF_mul 2 625
        have h722 : (m161_natF 722 : F) = m161_natF 2 * m161_natF 361 := m161_natF_mul 2 361
        rw [h1250, mul_assoc (m161_natF 2) (m161_natF 625) _,
            mul_div_cancel_left (m161_natF 361) h625_ne, ← h722]
      have h12_frac : (1 : F) / 2 = m161_natF 625 / m161_natF 1250 := by
        apply Eq.symm
        apply m161_div_eq_of_mul_eq (ne_of_gt (m161_natF_succ_pos 1249))
        have h1250 : (m161_natF 1250 : F) = m161_natF 625 * 2 := by
          rw [h2_nat, ← m161_natF_mul 625 2]
        rw [h1250, mul_assoc (m161_natF 625) 2 _, mul_div_cancel_left (1 : F) two_ne_zero, mul_one]
      rw [h361_frac, h12_frac, m161_div_sub_div_same]
      have h722_sub : (m161_natF 722 : F) - m161_natF 625 = m161_natF 97 := by
        have h722_add : (m161_natF 722 : F) = m161_natF 625 + m161_natF 97 := m161_natF_add 625 97
        rw [h722_add, add_comm (m161_natF 625) (m161_natF 97), add_sub_cancel]
      rw [h722_sub]
      exact div_pos (m161_natF_succ_pos 96) (m161_natF_succ_pos 1249)
    have _ := h_6_le_25
    cases (le_iff_lt_or_eq _ _).mp h_sq19_le with
    | inl hlt => exact OrderedField.lt_trans h_half_lt19 hlt
    | inr heq => rw [← heq]; exact h_half_lt19

  exact ⟨⟨h_alpha_low, h_alpha_up⟩, ⟨h_beta_raw.2.2, h_beta_raw.2.1⟩, h_lam_budget, h_break9, h_break25⟩


-- ============================================================================
-- DEFINITIONS FOR THEOREM 9 (3K-CAPACITOR MARX SERIES-PARALLEL COCHAIN BANK)
-- ============================================================================

/-- 3-bank uniform voltage embedding `(vx, vy, vz) ↦ (Bank 0 = vx, Bank 1 = vy, Bank 2 = vz)`
    across `3 * K` identical capacitors (`3` banks of `K` unit capacitors each). -/
def m161_marxBankEmbed {F : Type u} [OrderedField F] (K : Nat) (v : m161_Vec3 F)
    (b : Fin 3) (_ : Fin K) : F :=
  if b.val = 0 then v.x else if b.val = 1 then v.y else v.z

/-- Intra-bank parallel equalization `( (∑_i V_{0,i}) / K, (∑_i V_{1,i}) / K, (∑_i V_{2,i}) / K )`. -/
def m161_marxBankAvg {F : Type u} [OrderedField F] (K : Nat)
    (V : Fin 3 → Fin K → F) : m161_Vec3 F :=
  { x := finSum K (V ⟨0, Nat.zero_lt_succ 2⟩) / m161_natF K
    y := finSum K (V ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) / m161_natF K
    z := finSum K (V ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩) / m161_natF K }

/-- Inner product across all `3 * K` unit capacitors of the Marx bank. -/
def m161_marxDot {F : Type u} [OrderedField F] (K : Nat)
    (A B : Fin 3 → Fin K → F) : F :=
  (finSum K (fun i => A ⟨0, Nat.zero_lt_succ 2⟩ i * B ⟨0, Nat.zero_lt_succ 2⟩ i) +
   finSum K (fun i => A ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ i *
                      B ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ i)) +
  finSum K (fun i => A ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ i *
                     B ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ i)

/-- Effective 3D bank winding vector `(p, q, r) = (∑_i n_{0,i}, ∑_i n_{1,i}, ∑_i n_{2,i})`. -/
def m161_marxWindingVec {F : Type u} [OrderedField F] (K : Nat)
    (n : Fin 3 → Fin K → F) : m161_Vec3 F :=
  { x := finSum K (n ⟨0, Nat.zero_lt_succ 2⟩)
    y := finSum K (n ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)
    z := finSum K (n ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩) }

/-- Single series-KVL loop passive RC relaxation across the `3 * K` Marx capacitor bank. -/
def m161_marxSeriesProj {F : Type u} [OrderedField F] (K : Nat)
    (n V : Fin 3 → Fin K → F) (b : Fin 3) (i : Fin K) : F :=
  V b i - (m161_marxDot K n V / m161_marxDot K n n) * n b i

-- ============================================================================
-- THEOREM 9: MARX 3K-BANK SERIES-PARALLEL COCHAIN COMPRESSION IDENTITY
-- ============================================================================
/-- **Theorem 9 (`m161_marx_series_parallel_cochain_compression_identity`)**:
    On `3 * K` identical capacitors (`K = k0 + 1 ≥ 1`), alternating one series-KVL loop
    projection `m161_marxSeriesProj K n` (`S = ⟨n, n⟩_{3K} > 0`) with intra-bank parallel
    equalization `m161_marxBankAvg K` compresses onto the 3D bank-voltage space via the
    **exact cochain compression law**:
    1. `⟨n, Embed(v)⟩_{3K} = ⟨w_n, v⟩_3`, where `w_n = (p, q, r)` is the bank winding vector.
    2. `Avg(SeriesProj(Embed(v))) = v - (⟨w_n, v⟩_3 / (K * S)) • w_n`.
    3. Whenever `‖w_n‖^2 > 0`, this equals the damped normal contraction
       `v - α * ((⟨w_n, v⟩_3 / ‖w_n‖^2) • w_n)` with `α = ‖w_n‖^2 / (K * S) > 0`.
    4. Every 3D state in the rational plane `⟨w_n, v⟩_3 = 0` (`p vx + q vy + r vz = 0`) is a
       **simultaneous microscopic zero-dissipation fixed point** of both the `3K`-capacitor
       series loop AND parallel equalization (`SeriesProj(Embed(v)) = Embed(v)` and `Avg = v`). -/
theorem m161_marx_series_parallel_cochain_compression_identity
    {F : Type u} [OrderedField F] (k0 : Nat)
    (n : Fin 3 → Fin (k0 + 1) → F) (v : m161_Vec3 F)
    (hS : (0 : F) < m161_marxDot (k0 + 1) n n) :
    let K := k0 + 1
    let KF : F := m161_natF K
    let S : F := m161_marxDot K n n
    let w : m161_Vec3 F := m161_marxWindingVec K n
    m161_marxDot K n (m161_marxBankEmbed K v) = m161_dot3 w v ∧
    m161_marxBankAvg K (m161_marxSeriesProj K n (m161_marxBankEmbed K v)) =
      m161_sub3 v (m161_smul3 (m161_dot3 w v / (KF * S)) w) ∧
    ((0 : F) < m161_normSq3 w →
      let α : F := m161_normSq3 w / (KF * S)
      (0 : F) < α ∧
      m161_marxBankAvg K (m161_marxSeriesProj K n (m161_marxBankEmbed K v)) =
        m161_sub3 v (m161_smul3 (α * (m161_dot3 w v / m161_normSq3 w)) w)) ∧
    (m161_dot3 w v = 0 →
      (∀ (b : Fin 3) (i : Fin K),
        m161_marxSeriesProj K n (m161_marxBankEmbed K v) b i = m161_marxBankEmbed K v b i) ∧
      m161_marxBankAvg K (m161_marxSeriesProj K n (m161_marxBankEmbed K v)) = v) := by
  let K := k0 + 1
  let KF : F := m161_natF K
  have hKF_pos : (0 : F) < KF := m161_natF_succ_pos k0
  have hKF_ne : KF ≠ 0 := ne_of_gt hKF_pos
  let S : F := m161_marxDot K n n
  have hS_ne : S ≠ 0 := ne_of_gt hS
  let w : m161_Vec3 F := m161_marxWindingVec K n

  -- Helper: `finSum m (fun _ => c) = m161_natF m * c`
  have h_sum_const : ∀ (m : Nat) (c : F), finSum m (fun _ => c) = m161_natF m * c := by
    intro m c
    induction m with
    | zero =>
      have hz : (m161_natF 0 : F) = 0 := rfl
      show (0 : F) = m161_natF 0 * c
      rw [hz, zero_mul]
    | succ m ih =>
      show finSum m (fun _ => c) + c = (m161_natF m + 1) * c
      rw [ih, add_mul, one_mul]

  -- Helper: `finSum K (fun i => f i * c) = finSum K f * c`
  have h_sum_mul_const : ∀ (f : Fin K → F) (c : F),
      finSum K (fun i => f i * c) = finSum K f * c := by
    intro f c
    calc
      finSum K (fun i => f i * c)
        = finSum K (fun i => c * f i) := finSum_congr (fun i => mul_comm (f i) c)
      _ = c * finSum K f := (mul_finSum K c f).symm
      _ = finSum K f * c := mul_comm c _

  let b0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let b1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let b2 : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

  have h_emb0 : ∀ i : Fin K, m161_marxBankEmbed K v b0 i = v.x := fun _ => rfl
  have h_emb1 : ∀ i : Fin K, m161_marxBankEmbed K v b1 i = v.y := fun _ => rfl
  have h_emb2 : ∀ i : Fin K, m161_marxBankEmbed K v b2 i = v.z := fun _ => rfl

  -- 1. `⟨n, Embed(v)⟩_{3K} = ⟨w, v⟩_3`
  have h_dot_eq : m161_marxDot K n (m161_marxBankEmbed K v) = m161_dot3 w v := by
    unfold m161_marxDot m161_dot3
    have s0 : finSum K (fun i => n b0 i * m161_marxBankEmbed K v b0 i) = w.x * v.x :=
      h_sum_mul_const (n b0) v.x
    have s1 : finSum K (fun i => n b1 i * m161_marxBankEmbed K v b1 i) = w.y * v.y :=
      h_sum_mul_const (n b1) v.y
    have s2 : finSum K (fun i => n b2 i * m161_marxBankEmbed K v b2 i) = w.z * v.z :=
      h_sum_mul_const (n b2) v.z
    exact congrArg (fun t => t + finSum K (fun i => n b2 i * m161_marxBankEmbed K v b2 i))
      (congrArg (fun t => t + finSum K (fun i => n b1 i * m161_marxBankEmbed K v b1 i)) s0
       |>.trans (congrArg (fun t => w.x * v.x + t) s1))
      |>.trans (congrArg (fun t => (w.x * v.x + w.y * v.y) + t) s2)

  -- 2. Bank-by-bank average of `SeriesProj(Embed(v))`
  have h_bank_comp : ∀ (c : F) (nb : Fin K → F),
      finSum K (fun i => c - (m161_dot3 w v / S) * nb i) / KF =
        c - (m161_dot3 w v / (KF * S)) * finSum K nb := by
    intro c nb
    rw [finSum_sub K (fun _ => c) (fun i => (m161_dot3 w v / S) * nb i),
        h_sum_const K c, ← mul_finSum K (m161_dot3 w v / S) nb,
        ← m161_div_sub_div_same,
        mul_comm KF c, mul_div_cancel_right c hKF_ne]
    have h_frac : ((m161_dot3 w v / S) * finSum K nb) / KF =
        (m161_dot3 w v / (KF * S)) * finSum K nb := by
      rw [mul_comm (m161_dot3 w v / S) (finSum K nb),
          m161_mul_div_assoc (finSum K nb) (m161_dot3 w v) S,
          m161_div_div (finSum K nb * m161_dot3 w v) hS_ne hKF_ne,
          mul_comm S KF,
          mul_comm (m161_dot3 w v / (KF * S)) (finSum K nb),
          m161_mul_div_assoc (finSum K nb) (m161_dot3 w v) (KF * S)]
    rw [h_frac]

  have h_avg : m161_marxBankAvg K (m161_marxSeriesProj K n (m161_marxBankEmbed K v)) =
      m161_sub3 v (m161_smul3 (m161_dot3 w v / (KF * S)) w) := by
    unfold m161_marxBankAvg m161_marxSeriesProj
    rw [h_dot_eq]
    apply m161_vec3_ext
    · exact h_bank_comp v.x (n b0)
    · exact h_bank_comp v.y (n b1)
    · exact h_bank_comp v.z (n b2)

  -- 3. Damped projection form when `0 < ‖w‖^2`
  have h_damped : (0 : F) < m161_normSq3 w →
      let α : F := m161_normSq3 w / (KF * S)
      (0 : F) < α ∧
      m161_marxBankAvg K (m161_marxSeriesProj K n (m161_marxBankEmbed K v)) =
        m161_sub3 v (m161_smul3 (α * (m161_dot3 w v / m161_normSq3 w)) w) := by
    intro hw_pos
    have hw_ne : m161_normSq3 w ≠ 0 := ne_of_gt hw_pos
    have hα_pos : (0 : F) < m161_normSq3 w / (KF * S) :=
      div_pos hw_pos (OrderedField.mul_pos hKF_pos hS)
    have h_scale_eq : (m161_normSq3 w / (KF * S)) * (m161_dot3 w v / m161_normSq3 w) =
        m161_dot3 w v / (KF * S) := by
      rw [m161_div_mul_div _ _ (mul_ne_zero hKF_ne hS_ne) hw_ne]
      apply m161_div_eq_of_mul_eq (mul_ne_zero (mul_ne_zero hKF_ne hS_ne) hw_ne)
      calc
        ((KF * S) * m161_normSq3 w) * (m161_dot3 w v / (KF * S))
          = m161_normSq3 w * ((KF * S) * (m161_dot3 w v / (KF * S))) := by
              rw [mul_comm (KF * S) (m161_normSq3 w), mul_assoc]
        _ = m161_normSq3 w * m161_dot3 w v := by
              rw [mul_div_cancel_left (m161_dot3 w v) (mul_ne_zero hKF_ne hS_ne)]
    refine ⟨hα_pos, ?_⟩
    rw [h_avg, h_scale_eq]

  -- 4. Simultaneous microscopic zero-dissipation fixed point when `⟨w, v⟩_3 = 0`
  have h_fixed : m161_dot3 w v = 0 →
      (∀ (b : Fin 3) (i : Fin K),
        m161_marxSeriesProj K n (m161_marxBankEmbed K v) b i = m161_marxBankEmbed K v b i) ∧
      m161_marxBankAvg K (m161_marxSeriesProj K n (m161_marxBankEmbed K v)) = v := by
    intro hw0
    have h_micro : ∀ (b : Fin 3) (i : Fin K),
        m161_marxSeriesProj K n (m161_marxBankEmbed K v) b i = m161_marxBankEmbed K v b i := by
      intro b i
      unfold m161_marxSeriesProj
      rw [h_dot_eq, hw0, m161_zero_div, zero_mul, sub_zero]
    have h_macro : m161_marxBankAvg K (m161_marxSeriesProj K n (m161_marxBankEmbed K v)) = v := by
      rw [h_avg, hw0, m161_zero_div]
      apply m161_vec3_ext <;> (dsimp only [m161_sub3, m161_smul3]; rw [zero_mul, sub_zero])
    exact ⟨h_micro, h_macro⟩

  have _ := h_emb0
  have _ := h_emb1
  have _ := h_emb2
  exact ⟨h_dot_eq, h_avg, h_damped, h_fixed⟩

-- ============================================================================
-- 4-CAPACITOR DEFINITIONS FOR THEOREMS 10 & 11 (NON-ABELIAN SO(3, F) HOLONOMY)
-- ============================================================================

/-- 4-capacitor voltage state `(v1, v2, v3, v4)` (`(v1, v2, v3)` 3D logical state on `D_0`, ancilla `v4`). -/
structure m161_Vec4 (F : Type u) where
  v1 : F
  v2 : F
  v3 : F
  v4 : F

/-- Vector subtraction on `m161_Vec4 F`. -/
def m161_sub4 {F : Type u} [OrderedField F] (a b : m161_Vec4 F) : m161_Vec4 F :=
  ⟨a.v1 - b.v1, a.v2 - b.v2, a.v3 - b.v3, a.v4 - b.v4⟩

/-- Dot product on `m161_Vec4 F`. -/
def m161_dot4 {F : Type u} [OrderedField F] (a b : m161_Vec4 F) : F :=
  ((a.v1 * b.v1 + a.v2 * b.v2) + a.v3 * b.v3) + a.v4 * b.v4

/-- Squared Euclidean norm on `m161_Vec4 F`. -/
def m161_normSq4 {F : Type u} [OrderedField F] (a : m161_Vec4 F) : F :=
  m161_dot4 a a

/-- Single series-KVL loop passive RC projection `v - (⟨n, v⟩ / ⟨n, n⟩) n` on 4 equal capacitors. -/
def m161_proj4 {F : Type u} [OrderedField F] (n v : m161_Vec4 F) : m161_Vec4 F :=
  { v1 := v.v1 - (m161_dot4 n v / m161_normSq4 n) * n.v1
    v2 := v.v2 - (m161_dot4 n v / m161_normSq4 n) * n.v2
    v3 := v.v3 - (m161_dot4 n v / m161_normSq4 n) * n.v3
    v4 := v.v4 - (m161_dot4 n v / m161_normSq4 n) * n.v4 }

/-- 6-step passive RC octant holonomy loop `Γ_{12}` in plane `(C1, C2, C4)` (`C3` uncoupled). -/
def m161_octant12_4cap {F : Type u} [OrderedField F] (v0 : m161_Vec4 F) : m161_Vec4 F :=
  m161_proj4 ⟨0, 0, 0, 1⟩
    (m161_proj4 ⟨0, 1, 0, 1⟩
      (m161_proj4 ⟨0, 1, 0, 0⟩
        (m161_proj4 ⟨1, 1, 0, 0⟩
          (m161_proj4 ⟨1, 0, 0, 0⟩
            (m161_proj4 ⟨1, 0, 0, 1⟩ v0)))))

/-- 6-step passive RC octant holonomy loop `Γ_{23}` in plane `(C2, C3, C4)` (`C1` uncoupled). -/
def m161_octant23_4cap {F : Type u} [OrderedField F] (v0 : m161_Vec4 F) : m161_Vec4 F :=
  m161_proj4 ⟨0, 0, 0, 1⟩
    (m161_proj4 ⟨0, 0, 1, 1⟩
      (m161_proj4 ⟨0, 0, 1, 0⟩
        (m161_proj4 ⟨0, 1, 1, 0⟩
          (m161_proj4 ⟨0, 1, 0, 0⟩
            (m161_proj4 ⟨0, 1, 0, 1⟩ v0)))))

/-- `K`-step 4-capacitor passive RC projection product embedding a 3D geodesic normal into `(C1, C2, C4)`. -/
def m161_arcTransport12_4cap {F : Type u} [OrderedField F]
    (e1 e2 : m161_Vec3 F) (c s : Nat → F) : Nat → m161_Vec4 F → m161_Vec4 F
  | 0, v => v
  | k + 1, v =>
      let n3 := m161_arcNormal e1 e2 c s (k + 1)
      m161_proj4 ⟨n3.x, n3.y, 0, n3.z⟩ (m161_arcTransport12_4cap e1 e2 c s k v)

/-- `K`-step 4-capacitor passive RC projection product embedding a 3D geodesic normal into `(C2, C3, C4)`. -/
def m161_arcTransport23_4cap {F : Type u} [OrderedField F]
    (e1 e2 : m161_Vec3 F) (c s : Nat → F) : Nat → m161_Vec4 F → m161_Vec4 F
  | 0, v => v
  | k + 1, v =>
      let n3 := m161_arcNormal e1 e2 c s (k + 1)
      m161_proj4 ⟨0, n3.x, n3.y, n3.z⟩ (m161_arcTransport23_4cap e1 e2 c s k v)

/-- `3 * J`-step Zeno-refined Weierstrass octant holonomy loop `Γ_{12}^{(J)}` on 4 equal capacitors. -/
def m161_zenoOctant12_4cap {F : Type u} [OrderedField F] (J : Nat) (v0 : m161_Vec4 F) : m161_Vec4 F :=
  m161_arcTransport12_4cap ⟨0, 0, 1⟩ ⟨0, 1, 0⟩ (m161_weierArcC J (1 : F)) (m161_weierArcS J (1 : F)) J
    (m161_arcTransport12_4cap ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ (m161_weierArcC J (1 : F)) (m161_weierArcS J (1 : F)) J
      (m161_arcTransport12_4cap ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ (m161_weierArcC J (1 : F)) (m161_weierArcS J (1 : F)) J v0))

/-- `3 * J`-step Zeno-refined Weierstrass octant holonomy loop `Γ_{23}^{(J)}` on 4 equal capacitors. -/
def m161_zenoOctant23_4cap {F : Type u} [OrderedField F] (J : Nat) (v0 : m161_Vec4 F) : m161_Vec4 F :=
  m161_arcTransport23_4cap ⟨0, 0, 1⟩ ⟨0, 1, 0⟩ (m161_weierArcC J (1 : F)) (m161_weierArcS J (1 : F)) J
    (m161_arcTransport23_4cap ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ (m161_weierArcC J (1 : F)) (m161_weierArcS J (1 : F)) J
      (m161_arcTransport23_4cap ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ (m161_weierArcC J (1 : F)) (m161_weierArcS J (1 : F)) J v0))

private theorem m161_vec4_ext {F : Type u} {a b : m161_Vec4 F}
    (h1 : a.v1 = b.v1) (h2 : a.v2 = b.v2) (h3 : a.v3 = b.v3) (h4 : a.v4 = b.v4) : a = b := by
  cases a
  cases b
  dsimp only at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

private theorem m161_proj4_embed12 {F : Type u} [OrderedField F]
    (n : m161_Vec3 F) (w : m161_Vec3 F) (v3 : F) :
    m161_proj4 ⟨n.x, n.y, 0, n.z⟩ ⟨w.x, w.y, v3, w.z⟩ =
      ⟨(m161_proj3 n w).x, (m161_proj3 n w).y, v3, (m161_proj3 n w).z⟩ := by
  have hd : m161_dot4 ⟨n.x, n.y, 0, n.z⟩ ⟨w.x, w.y, v3, w.z⟩ = m161_dot3 n w := by
    unfold m161_dot4 m161_dot3
    dsimp only
    rw [zero_mul, add_zero]
  have hn : m161_normSq4 ⟨n.x, n.y, 0, n.z⟩ = m161_normSq3 n := by
    unfold m161_normSq4 m161_dot4 m161_normSq3 m161_dot3
    dsimp only
    rw [zero_mul, add_zero]
  unfold m161_proj4 m161_proj3
  dsimp only
  rw [hd, hn, mul_zero, sub_zero]

private theorem m161_proj4_embed23 {F : Type u} [OrderedField F]
    (n : m161_Vec3 F) (v1 : F) (w : m161_Vec3 F) :
    m161_proj4 ⟨0, n.x, n.y, n.z⟩ ⟨v1, w.x, w.y, w.z⟩ =
      ⟨v1, (m161_proj3 n w).x, (m161_proj3 n w).y, (m161_proj3 n w).z⟩ := by
  have hd : m161_dot4 ⟨0, n.x, n.y, n.z⟩ ⟨v1, w.x, w.y, w.z⟩ = m161_dot3 n w := by
    unfold m161_dot4 m161_dot3
    dsimp only
    rw [zero_mul, zero_add]
  have hn : m161_normSq4 ⟨0, n.x, n.y, n.z⟩ = m161_normSq3 n := by
    unfold m161_normSq4 m161_dot4 m161_normSq3 m161_dot3
    dsimp only
    rw [zero_mul, zero_add]
  unfold m161_proj4 m161_proj3
  dsimp only
  rw [hd, hn, mul_zero, sub_zero]

-- ============================================================================
-- THEOREM 10: 4-CAPACITOR NON-ABELIAN SO(3, F) DISSIPATIVE HOLONOMY COMMUTATOR
-- ============================================================================
/-- **Theorem 10 (`m161_four_cap_nonabelian_so3_dissipative_holonomy_commutator`)**:
    On ONLY 4 equal capacitors (`C1, C2, C3` storing 3D logical state on `D_0 = {v4 = 0}`,
    `C4` single ancilla) with passive single-resistor KVL loops `Γ_{12}` and `Γ_{23}`:
    1. `U_{12} ⟨v1, v2, v3, 0⟩ = ⟨-v2 / 2, v1 / 4, v3, 0⟩` and
       `U_{23} ⟨v1, v2, v3, 0⟩ = ⟨v1, -v3 / 2, v2 / 4, 0⟩`.
    2. **Macroscopic Non-Abelian Path-Order Bifurcation**: Reversing the order of the SAME 12
       passive RC projections on `v0 = ⟨0, V0, 0, 0⟩` (`0 < V0`) routes all output energy to
       **orthogonal capacitors with opposite voltage polarities**:
       `U_{23}(U_{12} v0) = ⟨-V0 / 2, 0, 0, 0⟩` (`v1 < 0, v3 = 0`) vs.
       `U_{12}(U_{23} v0) = ⟨0, 0, +V0 / 4, 0⟩` (`v1 = 0, 0 < v3`).
    3. Exact squared non-Abelian commutator norm:
       `‖U_{23}(U_{12} v0) - U_{12}(U_{23} v0)‖^2 = (5 * V0^2) / 16 > 0`, so `U_{23} U_{12} ≠ U_{12} U_{23}`! -/
theorem m161_four_cap_nonabelian_so3_dissipative_holonomy_commutator
    {F : Type u} [OrderedField F] (v1 v2 v3 V0 : F) (hV0 : (0 : F) < V0) :
    m161_octant12_4cap ⟨v1, v2, v3, 0⟩ = ⟨-(v2 / 2), v1 / 4, v3, 0⟩ ∧
    m161_octant23_4cap ⟨v1, v2, v3, 0⟩ = ⟨v1, -(v3 / 2), v2 / 4, 0⟩ ∧
    m161_octant23_4cap (m161_octant12_4cap ⟨0, V0, 0, 0⟩) = ⟨-(V0 / 2), 0, 0, 0⟩ ∧
    m161_octant12_4cap (m161_octant23_4cap ⟨0, V0, 0, 0⟩) = ⟨0, 0, V0 / 4, 0⟩ ∧
    (m161_octant23_4cap (m161_octant12_4cap ⟨0, V0, 0, 0⟩)).v1 < 0 ∧
    (0 : F) < (m161_octant12_4cap (m161_octant23_4cap ⟨0, V0, 0, 0⟩)).v3 ∧
    m161_normSq4 (m161_sub4
      (m161_octant23_4cap (m161_octant12_4cap ⟨0, V0, 0, 0⟩))
      (m161_octant12_4cap (m161_octant23_4cap ⟨0, V0, 0, 0⟩))) =
      (m161_natF 5 * sq V0) / m161_natF 16 ∧
    m161_octant23_4cap (m161_octant12_4cap ⟨0, V0, 0, 0⟩) ≠
      m161_octant12_4cap (m161_octant23_4cap ⟨0, V0, 0, 0⟩) := by
  have h_u12 : ∀ a b c : F, m161_octant12_4cap ⟨a, b, c, 0⟩ = ⟨-(b / 2), a / 4, c, 0⟩ := by
    intro a b c
    unfold m161_octant12_4cap
    rw [m161_proj4_embed12 ⟨1, 0, 1⟩ ⟨a, b, 0⟩ c,
        m161_proj4_embed12 ⟨1, 0, 0⟩ _ c,
        m161_proj4_embed12 ⟨1, 1, 0⟩ _ c,
        m161_proj4_embed12 ⟨0, 1, 0⟩ _ c,
        m161_proj4_embed12 ⟨0, 1, 1⟩ _ c,
        m161_proj4_embed12 ⟨0, 0, 1⟩ _ c]
    change (⟨(m161_octantCycle3 ⟨a, b, 0⟩).x, (m161_octantCycle3 ⟨a, b, 0⟩).y, c,
            (m161_octantCycle3 ⟨a, b, 0⟩).z⟩ : m161_Vec4 F) = _
    rw [(m161_three_cap_octant_holonomy_90deg_rotor_and_180deg_inverter a b).1]

  have h_u23 : ∀ a b c : F, m161_octant23_4cap ⟨a, b, c, 0⟩ = ⟨a, -(c / 2), b / 4, 0⟩ := by
    intro a b c
    unfold m161_octant23_4cap
    rw [m161_proj4_embed23 ⟨1, 0, 1⟩ a ⟨b, c, 0⟩,
        m161_proj4_embed23 ⟨1, 0, 0⟩ a _,
        m161_proj4_embed23 ⟨1, 1, 0⟩ a _,
        m161_proj4_embed23 ⟨0, 1, 0⟩ a _,
        m161_proj4_embed23 ⟨0, 1, 1⟩ a _,
        m161_proj4_embed23 ⟨0, 0, 1⟩ a _]
    change (⟨a, (m161_octantCycle3 ⟨b, c, 0⟩).x, (m161_octantCycle3 ⟨b, c, 0⟩).y,
            (m161_octantCycle3 ⟨b, c, 0⟩).z⟩ : m161_Vec4 F) = _
    rw [(m161_three_cap_octant_holonomy_90deg_rotor_and_180deg_inverter b c).1]

  have h_AB : m161_octant23_4cap (m161_octant12_4cap ⟨0, V0, 0, 0⟩) = ⟨-(V0 / 2), 0, 0, 0⟩ := by
    rw [h_u12 0 V0 0, m161_zero_div, h_u23 (-(V0 / 2)) 0 0, m161_zero_div, m161_zero_div, neg_zero]

  have h_BA : m161_octant12_4cap (m161_octant23_4cap ⟨0, V0, 0, 0⟩) = ⟨0, 0, V0 / 4, 0⟩ := by
    rw [h_u23 0 V0 0, m161_zero_div, neg_zero, h_u12 0 0 (V0 / 4), m161_zero_div, m161_zero_div, neg_zero]

  have h_v1_neg : (m161_octant23_4cap (m161_octant12_4cap ⟨0, V0, 0, 0⟩)).v1 < 0 := by
    rw [h_AB]
    show -(V0 / 2) < 0
    have hp : (0 : F) < V0 / 2 := div_pos hV0 two_pos
    have h1 := OrderedField.add_lt_add_left hp (-(V0 / 2))
    rw [add_zero, neg_add_cancel] at h1
    exact h1

  have h_v3_pos : (0 : F) < (m161_octant12_4cap (m161_octant23_4cap ⟨0, V0, 0, 0⟩)).v3 := by
    rw [h_BA]
    exact div_pos hV0 four_pos

  have h_comm_sq : m161_normSq4 (m161_sub4
      (m161_octant23_4cap (m161_octant12_4cap ⟨0, V0, 0, 0⟩))
      (m161_octant12_4cap (m161_octant23_4cap ⟨0, V0, 0, 0⟩))) =
      (m161_natF 5 * sq V0) / m161_natF 16 := by
    rw [h_AB, h_BA]
    unfold m161_normSq4 m161_dot4 m161_sub4
    dsimp only
    rw [sub_zero, sub_self, m161_zero_sub, mul_zero, add_zero, add_zero,
        neg_mul_neg, neg_mul_neg,
        m161_div_mul_div V0 V0 two_ne_zero two_ne_zero,
        m161_div_mul_div V0 V0 four_ne_zero four_ne_zero]
    have h2_nat : (2 : F) = m161_natF 2 := by
      show (1 : F) + 1 = ((0 : F) + 1) + 1; rw [zero_add]
    have h4_nat : (4 : F) = m161_natF 4 := by
      show ((1 : F) + 1) + (1 + 1) = ((((0 : F) + 1) + 1) + 1) + 1
      rw [zero_add, add_assoc ((1 : F) + 1) 1 1]
    rw [h2_nat, h4_nat, ← m161_natF_mul 2 2, ← m161_natF_mul 4 4]
    have h_scale4 : (V0 * V0) / m161_natF 4 = (m161_natF 4 * (V0 * V0)) / m161_natF 16 := by
      apply Eq.symm
      apply m161_div_eq_of_mul_eq (ne_of_gt (m161_natF_succ_pos 15))
      have h16 : (m161_natF 16 : F) = m161_natF 4 * m161_natF 4 := m161_natF_mul 4 4
      rw [h16, mul_assoc (m161_natF 4) (m161_natF 4) _,
          mul_div_cancel_left (V0 * V0) (ne_of_gt (m161_natF_succ_pos 3))]
    rw [h_scale4, m161_div_add_div_same]
    have h5 : m161_natF 4 * (V0 * V0) + V0 * V0 = m161_natF 5 * sq V0 := by
      unfold sq
      have h5_sp : (m161_natF 5 : F) = m161_natF 4 + 1 := rfl
      rw [h5_sp, add_mul, one_mul]
    rw [h5]

  have h_ne : m161_octant23_4cap (m161_octant12_4cap ⟨0, V0, 0, 0⟩) ≠
      m161_octant12_4cap (m161_octant23_4cap ⟨0, V0, 0, 0⟩) := by
    intro heq
    have hv3_eq : (m161_octant23_4cap (m161_octant12_4cap ⟨0, V0, 0, 0⟩)).v3 =
        (m161_octant12_4cap (m161_octant23_4cap ⟨0, V0, 0, 0⟩)).v3 := congrArg m161_Vec4.v3 heq
    rw [h_AB] at hv3_eq
    dsimp only at hv3_eq
    rw [← hv3_eq] at h_v3_pos
    exact OrderedField.lt_irrefl 0 h_v3_pos

  exact ⟨h_u12 v1 v2 v3, h_u23 v1 v2 v3, h_AB, h_BA, h_v1_neg, h_v3_pos, h_comm_sq, h_ne⟩

-- ============================================================================
-- THEOREM 11: 4-CAPACITOR ZENO-REFINED NON-ABELIAN SO(3, F) ASYMPTOTIC SEPARATION
-- ============================================================================
/-- **Theorem 11 (`m161_four_cap_zeno_refined_nonabelian_so3_asymptotic_separation`)**:
    Under `J`-step Weierstrass Zeno refinement (`3 * J` passive RC projections per octant loop)
    on 4 equal capacitors (`J = k + 1`):
    1. `U_{12}^{(J)} ⟨v1, v2, v3, 0⟩ = ⟨-α_J * v2, α_J^2 * v1, v3, 0⟩` and
       `U_{23}^{(J)} ⟨v1, v2, v3, 0⟩ = ⟨v1, -α_J * v3, α_J^2 * v2, 0⟩`.
    2. On `v0 = ⟨0, V0, 0, 0⟩`, `U_{23}^{(J)}(U_{12}^{(J)} v0) = ⟨-α_J * V0, 0, 0, 0⟩` and
       `U_{12}^{(J)}(U_{23}^{(J)} v0) = ⟨0, 0, α_J^2 * V0, 0⟩`, with exact squared non-Abelian
       commutator norm `(α_J^2 + α_J^4) * V0^2`.
    3. At `J = 9` (`k = 8`, `0 < V0`), the squared commutator separation strictly exceeds
       `(3 * V0^2) / 4` (more than `2.4x` larger than the coarse `5 / 16` separation of Theorem 10,
       converging to `2 * V0^2` as `J → ∞` with `O(1/J)` Joule loss)! -/
theorem m161_four_cap_zeno_refined_nonabelian_so3_asymptotic_separation
    {F : Type u} [OrderedField F] (k : Nat) (v1 v2 v3 V0 : F) (hV0 : (0 : F) < V0) :
    let J := k + 1
    let α : F := m161_meridianAlpha J
    m161_zenoOctant12_4cap J ⟨v1, v2, v3, 0⟩ = ⟨-(α * v2), sq α * v1, v3, 0⟩ ∧
    m161_zenoOctant23_4cap J ⟨v1, v2, v3, 0⟩ = ⟨v1, -(α * v3), sq α * v2, 0⟩ ∧
    m161_normSq4 (m161_sub4
      (m161_zenoOctant23_4cap J (m161_zenoOctant12_4cap J ⟨0, V0, 0, 0⟩))
      (m161_zenoOctant12_4cap J (m161_zenoOctant23_4cap J ⟨0, V0, 0, 0⟩))) =
      (sq α + sq (sq α)) * sq V0 ∧
    (3 * sq V0) / 4 < m161_normSq4 (m161_sub4
      (m161_zenoOctant23_4cap 9 (m161_zenoOctant12_4cap 9 ⟨0, V0, 0, 0⟩))
      (m161_zenoOctant12_4cap 9 (m161_zenoOctant23_4cap 9 ⟨0, V0, 0, 0⟩))) := by
  -- Inductive embedding lemmas lifting `m161_arcTransport` into 4D planes `(1,2,4)` and `(2,3,4)`
  have h_lift12 : ∀ (e1 e2 : m161_Vec3 F) (c s : Nat → F) (K : Nat) (w : m161_Vec3 F) (u3 : F),
      m161_arcTransport12_4cap e1 e2 c s K ⟨w.x, w.y, u3, w.z⟩ =
        ⟨(m161_arcTransport e1 e2 c s K w).x,
         (m161_arcTransport e1 e2 c s K w).y,
         u3,
         (m161_arcTransport e1 e2 c s K w).z⟩ := by
    intro e1 e2 c s K w u3
    induction K with
    | zero => rfl
    | succ m ih =>
      show m161_proj4 _ (m161_arcTransport12_4cap e1 e2 c s m ⟨w.x, w.y, u3, w.z⟩) = _
      rw [ih, m161_proj4_embed12 (m161_arcNormal e1 e2 c s (m + 1)) (m161_arcTransport e1 e2 c s m w) u3]
      rfl

  have h_lift23 : ∀ (e1 e2 : m161_Vec3 F) (c s : Nat → F) (K : Nat) (u1 : F) (w : m161_Vec3 F),
      m161_arcTransport23_4cap e1 e2 c s K ⟨u1, w.x, w.y, w.z⟩ =
        ⟨u1,
         (m161_arcTransport e1 e2 c s K w).x,
         (m161_arcTransport e1 e2 c s K w).y,
         (m161_arcTransport e1 e2 c s K w).z⟩ := by
    intro e1 e2 c s K u1 w
    induction K with
    | zero => rfl
    | succ m ih =>
      show m161_proj4 _ (m161_arcTransport23_4cap e1 e2 c s m ⟨u1, w.x, w.y, w.z⟩) = _
      rw [ih, m161_proj4_embed23 (m161_arcNormal e1 e2 c s (m + 1)) u1 (m161_arcTransport e1 e2 c s m w)]
      rfl

  -- Show 3D octant lune `m161_singleLune3 (m + 1) 1 ⟨a, b, 0⟩ = ⟨-(α * b), sq α * a, 0⟩`
  have h_oct3 : ∀ (m : Nat) (a b : F),
      let Jm := m + 1
      let αm : F := m161_meridianAlpha Jm
      m161_arcTransport ⟨0, 0, 1⟩ ⟨0, 1, 0⟩ (m161_weierArcC Jm (1 : F)) (m161_weierArcS Jm (1 : F)) Jm
        (m161_arcTransport ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ (m161_weierArcC Jm (1 : F)) (m161_weierArcS Jm (1 : F)) Jm
          (m161_arcTransport ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ (m161_weierArcC Jm (1 : F)) (m161_weierArcS Jm (1 : F)) Jm
            ⟨a, b, 0⟩)) = ⟨-(αm * b), sq αm * a, 0⟩ := by
    intro m a b
    let Jm := m + 1
    let αm : F := m161_meridianAlpha Jm
    have h_sl := (m161_balanced_bilune_exact_conformal_so2_givens_gate m (1 : F) a b).1
    have h_e2_eq : (⟨(1 : F) * m161_weierC (1 : F) - (0 : F) * m161_weierS (1 : F),
                     (0 : F) * m161_weierC (1 : F) + (1 : F) * m161_weierS (1 : F), 0⟩ : m161_Vec3 F) =
        ⟨0, 1, 0⟩ := by
      rw [m161_weier_one.1, m161_weier_one.2, mul_zero, zero_mul, mul_zero, sub_zero, one_mul, zero_add]
    have h_eorth_eq : (⟨-(0 : F), (1 : F), 0⟩ : m161_Vec3 F) = ⟨0, 1, 0⟩ := by
      rw [neg_zero]
    unfold m161_singleLune3 m161_luneFromDir3 at h_sl
    rw [h_e2_eq, h_eorth_eq] at h_sl
    dsimp only
    rw [h_sl, m161_weier_one.1, m161_weier_one.2]
    have h_beta_eq : m161_equatorBeta Jm (1 : F) = αm := rfl
    rw [h_beta_eq, mul_zero, mul_zero, zero_mul, zero_mul, mul_one, mul_one, m161_zero_sub, add_zero]

  have h_z12 : ∀ (m : Nat) (a b c : F),
      m161_zenoOctant12_4cap (m + 1) ⟨a, b, c, 0⟩ =
        ⟨-(m161_meridianAlpha (m + 1) * b), sq (m161_meridianAlpha (m + 1)) * a, c, 0⟩ := by
    intro m a b c
    unfold m161_zenoOctant12_4cap
    rw [h_lift12 _ _ _ _ (m + 1) ⟨a, b, 0⟩ c,
        h_lift12 _ _ _ _ (m + 1) _ c,
        h_lift12 _ _ _ _ (m + 1) _ c,
        h_oct3 m a b]

  have h_z23 : ∀ (m : Nat) (a b c : F),
      m161_zenoOctant23_4cap (m + 1) ⟨a, b, c, 0⟩ =
        ⟨a, -(m161_meridianAlpha (m + 1) * c), sq (m161_meridianAlpha (m + 1)) * b, 0⟩ := by
    intro m a b c
    unfold m161_zenoOctant23_4cap
    rw [h_lift23 _ _ _ _ (m + 1) a ⟨b, c, 0⟩,
        h_lift23 _ _ _ _ (m + 1) a _,
        h_lift23 _ _ _ _ (m + 1) a _,
        h_oct3 m b c]

  have h_norm_gen : ∀ (m : Nat),
      m161_normSq4 (m161_sub4
        (m161_zenoOctant23_4cap (m + 1) (m161_zenoOctant12_4cap (m + 1) ⟨0, V0, 0, 0⟩))
        (m161_zenoOctant12_4cap (m + 1) (m161_zenoOctant23_4cap (m + 1) ⟨0, V0, 0, 0⟩))) =
      (sq (m161_meridianAlpha (m + 1)) + sq (sq (m161_meridianAlpha (m + 1)))) * sq V0 := by
    intro m
    let αm : F := m161_meridianAlpha (m + 1)
    rw [h_z12 m 0 V0 0, mul_zero, h_z23 m (-(αm * V0)) 0 0, mul_zero, mul_zero, neg_zero,
        h_z23 m 0 V0 0, mul_zero, neg_zero, h_z12 m 0 0 (sq αm * V0), mul_zero, mul_zero, neg_zero]
    unfold m161_normSq4 m161_dot4 m161_sub4
    dsimp only
    rw [sub_zero, sub_self, m161_zero_sub, mul_zero, add_zero, add_zero,
        neg_mul_neg, neg_mul_neg,
        mul_mul_mul_comm αm V0 αm V0,
        mul_mul_mul_comm (sq αm) V0 (sq αm) V0,
        ← add_mul (αm * αm) (sq αm * sq αm) (V0 * V0)]
    rfl

  -- At `J = 9` (`m = 8`), `α_9^2 > 1 / 2` from Theorem 8 => `α_9^4 > 1 / 4` => `(α_9^2 + α_9^4) V0^2 > (3 / 4) V0^2`!
  have h_sep9 : (3 * sq V0) / 4 < m161_normSq4 (m161_sub4
      (m161_zenoOctant23_4cap 9 (m161_zenoOctant12_4cap 9 ⟨0, V0, 0, 0⟩))
      (m161_zenoOctant12_4cap 9 (m161_zenoOctant23_4cap 9 ⟨0, V0, 0, 0⟩))) := by
    rw [h_norm_gen 8]
    have h0_le : 2 * sq (0 : F) ≤ sq (m161_natF 9) := by
      unfold sq
      rw [mul_zero, mul_zero]
      exact sq_nonneg _
    have h_a9_gt : (1 : F) / 2 < sq (m161_meridianAlpha 9) :=
      (m161_constructive_zeno_joule_budget_and_half_barrier_breakout 7 (0 : F) h0_le).2.2.2.1
    let s9 : F := sq (m161_meridianAlpha 9)
    have h_half_pos : (0 : F) < (1 : F) / 2 := div_pos OrderedField.zero_lt_one two_pos
    have hs9_pos : (0 : F) < s9 := OrderedField.lt_trans h_half_pos h_a9_gt
    have h_s9_sq_gt : (1 : F) / 4 < sq s9 := by
      have h14 : (1 : F) / 4 = ((1 : F) / 2) * ((1 : F) / 2) := by
        rw [m161_div_mul_div _ _ two_ne_zero two_ne_zero, mul_one, m161_two_mul 2]
        rfl
      rw [h14]
      unfold sq
      exact OrderedField.lt_trans
        (mul_lt_mul_of_pos_right h_a9_gt h_half_pos)
        (mul_lt_mul_of_pos_left h_a9_gt hs9_pos)
    have h_sum_gt : (3 : F) / 4 < s9 + sq s9 := by
      have h34 : (3 : F) / 4 = (1 : F) / 2 + (1 : F) / 4 := by
        have h12_24 : (1 : F) / 2 = (2 : F) / 4 := by
          apply Eq.symm
          apply m161_div_eq_of_mul_eq four_ne_zero
          have h422 : (4 : F) = 2 * 2 := by rw [m161_two_mul 2]; rfl
          rw [h422, mul_assoc 2 2 _, mul_div_cancel_left (1 : F) two_ne_zero, mul_one]
        rw [h12_24, m161_div_add_div_same]
        rfl
      rw [h34]
      have h1 : (1 : F) / 2 + (1 : F) / 4 < s9 + (1 : F) / 4 := by
        rw [add_comm ((1 : F) / 2) _, add_comm s9 _]
        exact OrderedField.add_lt_add_left h_a9_gt ((1 : F) / 4)
      have h2 : s9 + (1 : F) / 4 < s9 + sq s9 :=
        OrderedField.add_lt_add_left h_s9_sq_gt s9
      exact OrderedField.lt_trans h1 h2
    have h_mul_v0 : ((3 : F) / 4) * sq V0 < (s9 + sq s9) * sq V0 :=
      mul_lt_mul_of_pos_right h_sum_gt (sq_pos_of_ne_zero (ne_of_gt hV0))
    have h_lhs : ((3 : F) / 4) * sq V0 = (3 * sq V0) / 4 := by
      rw [mul_comm ((3 : F) / 4) (sq V0), m161_mul_div_assoc, mul_comm (sq V0) 3]
    rw [← h_lhs]
    exact h_mul_v0

  exact ⟨h_z12 k v1 v2 v3, h_z23 k v1 v2 v3, h_norm_gen k, h_sep9⟩

-- ============================================================================
-- THEOREM 12: COTS CD4066B SWITCHED-RC HOLONOMY RATIONAL HARDWARE MASTER WITNESS
-- ============================================================================
/-- **Theorem 12 (`m161_cd4066_switched_rc_holonomy_rational_master_witness`)**:
    Over ANY `OrderedField F`, certifies the exact rational benchmark values for SPICE Pack 43:
    1. **B153_01 (3-Cap 90° Octant Rotor)**: Input `(1, 3/5, 0)` (`1.0 V, 0.6 V`) maps in 6 passive
       RC relaxations to `(-3/10, 1/4, 0)` (`-0.30 V, +0.25 V`, with `-3/10 < 0` polarity inversion).
    2. **B153_02 (3-Cap Isotropic 180° Inverter)**: Repeating the 6-step octant cycle twice maps
       `(1, 3/5, 0)` in 12 passive RC steps to `(-1/8, -3/40, 0)` (`-0.125 V, -0.075 V`).
    3. **Pythagorean Bi-Lune Conformal Givens Gate (`tau = 1/3`)**: Produces exact `SO(2, F)`
       rotation coefficients `C2 = 7 / 25` and `S2 = 24 / 25` (`(7/25)^2 + (24/25)^2 = 1`).
    4. **B153_03 (4-Cap Non-Abelian `SO(3)` Commutator)**: Input `(0, 1, 0, 0)` maps under
       `Γ_{12} → Γ_{23}` to `(-1/2, 0, 0, 0)` and under `Γ_{23} → Γ_{12}` to `(0, 0, +1/4, 0)`,
       with squared commutator distance `5 / 16 > 0`.
    5. **B153_04 (>50% Zeno Energy Breakout)**: `1 / 2 < (α_9)^2` and `1 / 2 < (lam_{25,1})^2`,
       strictly shattering both the `25%` 2-step transfer ceiling and the `50%` 1-step RC floor! -/
theorem m161_cd4066_switched_rc_holonomy_rational_master_witness
    {F : Type u} [OrderedField F] :
    let v_in : m161_Vec3 F := ⟨1, (3 : F) / m161_natF 5, 0⟩
    let tau : F := (1 : F) / 3
    let ct : F := m161_weierC tau
    let st : F := m161_weierS tau
    m161_octantCycle3 v_in = ⟨-((3 : F) / m161_natF 10), (1 : F) / 4, 0⟩ ∧
    (m161_octantCycle3 v_in).x < 0 ∧
    m161_octantCycle3 (m161_octantCycle3 v_in) =
      ⟨-((1 : F) / m161_natF 8), -((3 : F) / m161_natF 40), 0⟩ ∧
    sq ct - sq st = m161_natF 7 / m161_natF 25 ∧
    2 * (ct * st) = m161_natF 24 / m161_natF 25 ∧
    m161_octant23_4cap (m161_octant12_4cap ⟨(0 : F), 1, 0, 0⟩) = ⟨-((1 : F) / 2), 0, 0, 0⟩ ∧
    m161_octant12_4cap (m161_octant23_4cap ⟨(0 : F), 1, 0, 0⟩) = ⟨0, 0, (1 : F) / 4, 0⟩ ∧
    m161_normSq4 (m161_sub4
      (m161_octant23_4cap (m161_octant12_4cap ⟨(0 : F), 1, 0, 0⟩))
      (m161_octant12_4cap (m161_octant23_4cap ⟨(0 : F), 1, 0, 0⟩))) =
      m161_natF 5 / m161_natF 16 ∧
    (1 : F) / 2 < sq (m161_meridianAlpha 9) ∧
    (1 : F) / 2 < sq (m161_biLuneScale 25 (1 : F)) := by
  have h2_nat : (2 : F) = m161_natF 2 := by
    show (1 : F) + 1 = ((0 : F) + 1) + 1; rw [zero_add]
  have h3_nat : (3 : F) = m161_natF 3 := by
    show ((1 : F) + 1) + 1 = (((0 : F) + 1) + 1) + 1; rw [zero_add]
  have h4_nat : (4 : F) = m161_natF 4 := by
    show ((1 : F) + 1) + (1 + 1) = ((((0 : F) + 1) + 1) + 1) + 1
    rw [zero_add, add_assoc ((1 : F) + 1) 1 1]
  have h3_ne : (3 : F) ≠ 0 := ne_of_gt three_pos
  have h5_pos : (0 : F) < m161_natF 5 := m161_natF_succ_pos 4
  have h5_ne : m161_natF 5 ≠ (0 : F) := ne_of_gt h5_pos

  -- 1 & 2. 3-Cap octant & double-octant on `(1, 3/5, 0)`
  let v_in : m161_Vec3 F := ⟨1, (3 : F) / m161_natF 5, 0⟩
  have h3cap := m161_three_cap_octant_holonomy_90deg_rotor_and_180deg_inverter
    (1 : F) ((3 : F) / m161_natF 5)
  have h_3_5_2 : ((3 : F) / m161_natF 5) / 2 = (3 : F) / m161_natF 10 := by
    rw [m161_div_div (3 : F) h5_ne two_ne_zero, h2_nat, ← m161_natF_mul 5 2]
  have h_oct1 : m161_octantCycle3 v_in = ⟨-((3 : F) / m161_natF 10), (1 : F) / 4, 0⟩ := by
    have h1 := h3cap.1
    rw [h_3_5_2] at h1
    exact h1
  have h_oct1_neg : (m161_octantCycle3 v_in).x < 0 :=
    h3cap.2.2 (div_pos three_pos h5_pos)
  have h_2_4_8 : (2 : F) * 4 = m161_natF 8 := by
    rw [h2_nat, h4_nat, ← m161_natF_mul 2 4]
  have h_3_5_8 : ((3 : F) / m161_natF 5) / (2 * 4) = (3 : F) / m161_natF 40 := by
    rw [h_2_4_8, m161_div_div (3 : F) h5_ne (ne_of_gt (m161_natF_succ_pos 7)),
        ← m161_natF_mul 5 8]
  have h_oct2 : m161_octantCycle3 (m161_octantCycle3 v_in) =
      ⟨-((1 : F) / m161_natF 8), -((3 : F) / m161_natF 40), 0⟩ := by
    have h2 := h3cap.2.1
    rw [h_3_5_8, h_2_4_8] at h2
    exact h2

  -- 3. Pythagorean Givens `tau = 1 / 3 => ct = 4/5, st = 3/5 => C2 = 7/25, S2 = 24/25`
  let tau : F := (1 : F) / 3
  have h_sq_tau : sq tau = (1 : F) / m161_natF 9 := by
    unfold sq tau
    rw [m161_div_mul_div _ _ h3_ne h3_ne, mul_one, h3_nat, ← m161_natF_mul 3 3]
  have h9_ne : m161_natF 9 ≠ (0 : F) := ne_of_gt (m161_natF_succ_pos 8)
  have h10_ne : m161_natF 10 ≠ (0 : F) := ne_of_gt (m161_natF_succ_pos 9)
  have h1_9 : (1 : F) = m161_natF 9 / m161_natF 9 := by
    apply Eq.symm; apply m161_div_eq_of_mul_eq h9_ne; exact mul_one _
  have h_1add_tau : (1 : F) + sq tau = m161_natF 10 / m161_natF 9 := by
    calc
      (1 : F) + sq tau = m161_natF 9 / m161_natF 9 + (1 : F) / m161_natF 9 := by
        rw [h_sq_tau]
        exact congrArg (fun x => x + (1 : F) / m161_natF 9) h1_9
      _ = m161_natF 10 / m161_natF 9 := by
        rw [m161_div_add_div_same]
        rfl
  have h_1sub_tau : (1 : F) - sq tau = m161_natF 8 / m161_natF 9 := by
    calc
      (1 : F) - sq tau = m161_natF 9 / m161_natF 9 - (1 : F) / m161_natF 9 := by
        rw [h_sq_tau]
        exact congrArg (fun x => x - (1 : F) / m161_natF 9) h1_9
      _ = m161_natF 8 / m161_natF 9 := by
        rw [m161_div_sub_div_same]
        have h9_sp : (m161_natF 9 : F) = m161_natF 8 + 1 := rfl
        rw [h9_sp, add_sub_cancel]
  have h_ct : m161_weierC tau = m161_natF 4 / m161_natF 5 := by
    unfold m161_weierC
    rw [h_1sub_tau, h_1add_tau]
    apply m161_div_eq_of_mul_eq (ne_of_gt (div_pos (m161_natF_succ_pos 9) (m161_natF_succ_pos 8)))
    rw [m161_div_mul_div _ _ h9_ne h5_ne, ← m161_natF_mul 10 4, ← m161_natF_mul 9 5]
    apply m161_div_eq_of_mul_eq (ne_of_gt (m161_natF_succ_pos 44))
    have h45 : (m161_natF 45 : F) = m161_natF 5 * m161_natF 9 := m161_natF_mul 5 9
    have h40 : (m161_natF 40 : F) = m161_natF 5 * m161_natF 8 := m161_natF_mul 5 8
    rw [h45, mul_assoc (m161_natF 5) (m161_natF 9) _, mul_div_cancel_left _ h9_ne, ← h40]
  have h_st : m161_weierS tau = m161_natF 3 / m161_natF 5 := by
    unfold m161_weierS
    have h2t : 2 * tau = m161_natF 6 / m161_natF 9 := by
      unfold tau
      rw [m161_mul_div_assoc 2 1 3, mul_one, h2_nat, h3_nat]
      apply Eq.symm
      apply m161_div_eq_of_mul_eq h9_ne
      have h9_33 : (m161_natF 9 : F) = m161_natF 3 * m161_natF 3 := m161_natF_mul 3 3
      have h6_32 : (m161_natF 6 : F) = m161_natF 3 * m161_natF 2 := m161_natF_mul 3 2
      rw [h9_33, mul_assoc (m161_natF 3) (m161_natF 3) _,
          mul_div_cancel_left _ (ne_of_gt (m161_natF_succ_pos 2)), ← h6_32]
    rw [h2t, h_1add_tau]
    apply m161_div_eq_of_mul_eq (ne_of_gt (div_pos (m161_natF_succ_pos 9) (m161_natF_succ_pos 8)))
    rw [m161_div_mul_div _ _ h9_ne h5_ne, ← m161_natF_mul 10 3, ← m161_natF_mul 9 5]
    apply m161_div_eq_of_mul_eq (ne_of_gt (m161_natF_succ_pos 44))
    have h45 : (m161_natF 45 : F) = m161_natF 5 * m161_natF 9 := m161_natF_mul 5 9
    have h30 : (m161_natF 30 : F) = m161_natF 5 * m161_natF 6 := m161_natF_mul 5 6
    rw [h45, mul_assoc (m161_natF 5) (m161_natF 9) _, mul_div_cancel_left _ h9_ne, ← h30]

  have h_C2 : sq (m161_weierC tau) - sq (m161_weierS tau) = m161_natF 7 / m161_natF 25 := by
    rw [h_ct, h_st]
    unfold sq
    rw [m161_div_mul_div _ _ h5_ne h5_ne, m161_div_mul_div _ _ h5_ne h5_ne,
        ← m161_natF_mul 4 4, ← m161_natF_mul 3 3, ← m161_natF_mul 5 5,
        m161_div_sub_div_same]
    have h16 : (m161_natF 16 : F) = m161_natF 9 + m161_natF 7 := m161_natF_add 9 7
    rw [h16, add_comm (m161_natF 9) (m161_natF 7), add_sub_cancel]

  have h_S2 : 2 * (m161_weierC tau * m161_weierS tau) = m161_natF 24 / m161_natF 25 := by
    rw [h_ct, h_st, m161_div_mul_div _ _ h5_ne h5_ne,
        m161_mul_div_assoc 2 _ _, h2_nat,
        ← m161_natF_mul 4 3, ← m161_natF_mul 2 12, ← m161_natF_mul 5 5]

  -- 4. 4-Cap Non-Abelian commutator at `V0 = 1`
  have h4cap := m161_four_cap_nonabelian_so3_dissipative_holonomy_commutator
    (0 : F) (1 : F) (0 : F) (1 : F) OrderedField.zero_lt_one
  have h_comm_5_16 : m161_normSq4 (m161_sub4
      (m161_octant23_4cap (m161_octant12_4cap ⟨(0 : F), 1, 0, 0⟩))
      (m161_octant12_4cap (m161_octant23_4cap ⟨(0 : F), 1, 0, 0⟩))) =
      m161_natF 5 / m161_natF 16 := by
    have hc := h4cap.2.2.2.2.2.2.1
    unfold sq at hc
    rw [mul_one, mul_one] at hc
    exact hc

  -- 5. Zeno >50% breakout bounds
  have h0_le : 2 * sq (0 : F) ≤ sq (m161_natF 9) := by
    unfold sq; rw [mul_zero, mul_zero]; exact sq_nonneg _
  have h_zeno := m161_constructive_zeno_joule_budget_and_half_barrier_breakout 7 (0 : F) h0_le

  have _ := h10_ne
  exact ⟨h_oct1, h_oct1_neg, h_oct2, h_C2, h_S2,
         h4cap.2.2.1, h4cap.2.2.2.1, h_comm_5_16, h_zeno.2.2.2.1, h_zeno.2.2.2.2⟩

end M161InductorlessRCDissipativeZenoHolonomyModule
