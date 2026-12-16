/-!
================================================================================
MODULE M172: MULTI-LOOP CAPACITIVE-HODGE NON-LOCAL TIME-DEPENDENT FARADAY FLUX
GAUGE ALLOCATION & EXACT CHEBYSHEV 4-JJ / 5-JJ / 6-JJ Z_3 CYCLOTOMIC HARMONIC
RESUMMATION
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks
(2-jet Faraday loop electromotive force, capacitive displacement + arbitrary
nonlinear branch conduction, local nodal KCL, and Chebyshev / cyclotomic
polynomial algebra) over an arbitrary `OrderedField F` (`Init`-only, zero
external imports, zero custom axioms, zero `propext`, zero `Quot.sound`,
zero `Classical.choice`, zero `sorryAx`).
================================================================================
-/

section M172MultiLoopHodgeFluxGaugeChebyshevZ3Module

/-- Constructive natural-number embedding into `OrderedField F`. -/
def m172_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m172_natF k + 1

/-- Four-branch branch-vector in `F^4` for the canonical 3-node (`r = 2` active nodes),
    2-loop (`m = 2`) shared-branch capacitive mesh:
    - `e1`: ground `0 → node 1` (shared between Loop 1 and Loop 2)
    - `e2`: ground `0 → node 1` (Loop 1 chord)
    - `e3`: `node 1 → node 2` (inter-loop coupling branch)
    - `e4`: ground `0 → node 2` (Loop 2 chord). -/
structure m172_Branch4 (F : Type u) where
  x1 : F
  x2 : F
  x3 : F
  x4 : F

/-- Two-component node / cutset or fundamental-loop vector in `F^2`. -/
structure m172_Vec2 (F : Type u) where
  u1 : F
  u2 : F

/-- Four-branch positive diagonal capacitance mesh `C = diag(C1, C2, C3, C4)`. -/
structure m172_CapMesh4 (F : Type u) where
  C1 : F
  C2 : F
  C3 : F
  C4 : F

/-- Arbitrary `4 × 2` flux-allocation gauge matrix `W = [col1 | col2]`. -/
structure m172_GaugeMat4x2 (F : Type u) where
  col1 : m172_Branch4 F
  col2 : m172_Branch4 F

/-- Cutset divergence operator `D : F^4 → F^2`:
    `D = [[1, 1, -1, 0], [0, 0, 1, 1]]`. -/
def m172_cutsetD {F : Type u} [OrderedField F] (i : m172_Branch4 F) : m172_Vec2 F :=
  { u1 := (i.x1 + i.x2) - i.x3
    u2 := i.x3 + i.x4 }

/-- Transpose coboundary operator `D^T : F^2 → F^4`:
    `D^T (psi1, psi2) = (psi1, psi1, psi2 - psi1, psi2)`. -/
def m172_coboundaryDT {F : Type u} [OrderedField F] (psi : m172_Vec2 F) : m172_Branch4 F :=
  { x1 := psi.u1
    x2 := psi.u1
    x3 := psi.u2 - psi.u1
    x4 := psi.u2 }

/-- Fundamental cycle operator `B : F^4 → F^2`:
    `B = [[1, -1, 0, 0], [1, 0, 1, -1]]`. -/
def m172_cycleB {F : Type u} [OrderedField F] (x : m172_Branch4 F) : m172_Vec2 F :=
  { u1 := x.x1 - x.x2
    u2 := (x.x1 + x.x3) - x.x4 }

/-- Transpose cycle operator `B^T : F^2 → F^4`:
    `B^T (y1, y2) = (y1 + y2, -y1, y2, -y2)`. -/
def m172_cycleBT {F : Type u} [OrderedField F] (y : m172_Vec2 F) : m172_Branch4 F :=
  { x1 := y.u1 + y.u2
    x2 := -y.u1
    x3 := y.u2
    x4 := -y.u2 }

/-- Branchwise addition on `F^4`. -/
def m172_add4 {F : Type u} [OrderedField F] (a b : m172_Branch4 F) : m172_Branch4 F :=
  { x1 := a.x1 + b.x1
    x2 := a.x2 + b.x2
    x3 := a.x3 + b.x3
    x4 := a.x4 + b.x4 }

/-- Branchwise subtraction on `F^4`. -/
def m172_sub4 {F : Type u} [OrderedField F] (a b : m172_Branch4 F) : m172_Branch4 F :=
  { x1 := a.x1 - b.x1
    x2 := a.x2 - b.x2
    x3 := a.x3 - b.x3
    x4 := a.x4 - b.x4 }

/-- Diagonal capacitance action `C · x` on `F^4`. -/
def m172_mulCap4 {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F) (x : m172_Branch4 F) : m172_Branch4 F :=
  { x1 := C.C1 * x.x1
    x2 := C.C2 * x.x2
    x3 := C.C3 * x.x3
    x4 := C.C4 * x.x4 }

/-- Inverse diagonal capacitance action `C⁻¹ · x` on `F^4`. -/
def m172_invCap4 {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F) (x : m172_Branch4 F) : m172_Branch4 F :=
  { x1 := x.x1 / C.C1
    x2 := x.x2 / C.C2
    x3 := x.x3 / C.C3
    x4 := x.x4 / C.C4 }

/-- Action of a `4 × 2` flux-allocation gauge matrix `W · e` on `e ∈ F^2`. -/
def m172_applyW {F : Type u} [OrderedField F]
    (W : m172_GaugeMat4x2 F) (e : m172_Vec2 F) : m172_Branch4 F :=
  { x1 := W.col1.x1 * e.u1 + W.col2.x1 * e.u2
    x2 := W.col1.x2 * e.u1 + W.col2.x2 * e.u2
    x3 := W.col1.x3 * e.u1 + W.col2.x3 * e.u2
    x4 := W.col1.x4 * e.u1 + W.col2.x4 * e.u2 }

/-- Capacitive inner product `⟨x, y⟩_C = ∑_{k=1}^4 C_k x_k y_k` on `F^4`. -/
def m172_capInner4 {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F) (x y : m172_Branch4 F) : F :=
  ((C.C1 * (x.x1 * y.x1) + C.C2 * (x.x2 * y.x2)) + C.C3 * (x.x3 * y.x3)) +
    C.C4 * (x.x4 * y.x4)

/-- Doubled electrostatic capacitive energy `2 * T(v) = v^T C v` on `F^4`. -/
def m172_twoCapEnergy4 {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F) (v : m172_Branch4 F) : F :=
  ((C.C1 * sq v.x1 + C.C2 * sq v.x2) + C.C3 * sq v.x3) + C.C4 * sq v.x4

/-- Cutset capacitance quadratic form `u^T (D C D^T) u` on `F^2`. -/
def m172_cutsetCapQuad {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F) (u : m172_Vec2 F) : F :=
  ((C.C1 * sq u.u1 + C.C2 * sq u.u1) + C.C3 * sq (u.u2 - u.u1)) + C.C4 * sq u.u2

/-- Dual loop-elastance quadratic form `y^T (B C⁻¹ B^T) y` on `F^2`. -/
def m172_loopElastanceQuad {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F) (y : m172_Vec2 F) : F :=
  ((sq (y.u1 + y.u2) / C.C1 + sq y.u1 / C.C2) + sq y.u2 / C.C3) + sq y.u2 / C.C4

/-- Universal multi-loop Hodge capacitance denominator
    `Δ_C = (C1 + C2) * (C3 + C4) + C3 * C4`. -/
def m172_hodgeDenom {F : Type u} [OrderedField F] (C : m172_CapMesh4 F) : F :=
  (C.C1 + C.C2) * (C.C3 + C.C4) + C.C3 * C.C4

/-- Exact inverse loop-elastance action `(B C⁻¹ B^T)⁻¹ · e` on `F^2`. -/
def m172_invLoopElastance {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F) (e : m172_Vec2 F) : m172_Vec2 F :=
  let d := m172_hodgeDenom C
  { u1 := ((C.C2 * (C.C1 * (C.C3 + C.C4) + C.C3 * C.C4)) * e.u1 -
           ((C.C2 * (C.C3 * C.C4)) * e.u2)) / d
    u2 := (((C.C3 * C.C4) * (C.C1 + C.C2)) * e.u2 -
           ((C.C2 * (C.C3 * C.C4)) * e.u1)) / d }

/-- Capacitive-Metric Hodge Irrotational Gauge Matrix `W_irr = C⁻¹ B^T (B C⁻¹ B^T)⁻¹`. -/
def m172_wIrr {F : Type u} [OrderedField F] (C : m172_CapMesh4 F) : m172_GaugeMat4x2 F :=
  let d := m172_hodgeDenom C
  { col1 :=
      { x1 := (C.C2 * (C.C3 + C.C4)) / d
        x2 := -((C.C1 * (C.C3 + C.C4) + C.C3 * C.C4) / d)
        x3 := -((C.C2 * C.C4) / d)
        x4 := (C.C2 * C.C3) / d }
    col2 :=
      { x1 := (C.C3 * C.C4) / d
        x2 := (C.C3 * C.C4) / d
        x3 := (C.C4 * (C.C1 + C.C2)) / d
        x4 := -((C.C3 * (C.C1 + C.C2)) / d) } }

/-- Naive textbook spanning-tree chord flux-allocation gauge `W_chord`
    (placing `-Φ_ext,1` solely on chord `e2` and `-Φ_ext,2` solely on chord `e4`). -/
def m172_wChord {F : Type u} [OrderedField F] : m172_GaugeMat4x2 F :=
  { col1 := { x1 := 0, x2 := -1, x3 := 0, x4 := 0 }
    col2 := { x1 := 0, x2 := 0,  x3 := 0, x4 := -1 } }

/-- Chebyshev polynomial `T_1(x) = x`. -/
def m172_chebT1 {F : Type u} [OrderedField F] (x : F) : F := x

/-- Chebyshev polynomial `T_2(x) = 2 x^2 - 1`. -/
def m172_chebT2 {F : Type u} [OrderedField F] (x : F) : F := 2 * sq x - 1

/-- Chebyshev polynomial `T_3(x) = 4 x^3 - 3 x`. -/
def m172_chebT3 {F : Type u} [OrderedField F] (x : F) : F := 4 * (x * sq x) - 3 * x

/-- Chebyshev polynomial `T_4(x) = 8 x^4 - 8 x^2 + 1`. -/
def m172_chebT4 {F : Type u} [OrderedField F] (x : F) : F :=
  (m172_natF 8 * sq (sq x) - m172_natF 8 * sq x) + 1

/-- Degree-4 Chebyshev fundamental coefficient `α_1(W, κ) < 0` of a passive 2-element arm. -/
def m172_chebAlpha1 {F : Type u} [OrderedField F] (W kappa : F) : F :=
  -((W * (kappa * (m172_natF 32 + 3 * sq kappa))) / m172_natF 64)

/-- Degree-4 Chebyshev second-harmonic coefficient `α_2(W, κ) > 0` of a passive 2-element arm. -/
def m172_chebAlpha2 {F : Type u} [OrderedField F] (W kappa : F) : F :=
  (W * (sq kappa * (m172_natF 16 + m172_natF 5 * sq kappa))) / m172_natF 256

/-- Degree-4 Chebyshev third-harmonic coefficient `α_3(W, κ) < 0` of a passive 2-element arm. -/
def m172_chebAlpha3 {F : Type u} [OrderedField F] (W kappa : F) : F :=
  -((W * (kappa * sq kappa)) / m172_natF 64)

/-- Degree-4 Chebyshev fourth-harmonic coefficient `α_4(W, κ) > 0` of a passive 2-element arm. -/
def m172_chebAlpha4 {F : Type u} [OrderedField F] (W kappa : F) : F :=
  (W * (m172_natF 5 * sq (sq kappa))) / m172_natF 1024

/-- Double-angle cosine `2 u^2 - 1` on the algebraic unit circle. -/
def m172_cos2 {F : Type u} [OrderedField F] (u : F) : F := 2 * sq u - 1

/-- Double-angle sine `2 u v` on the algebraic unit circle. -/
def m172_sin2 {F : Type u} [OrderedField F] (u v : F) : F := 2 * (u * v)

/-- Homogeneous triple-angle cosine `u (u^2 - 3 v^2)`. -/
def m172_cos3 {F : Type u} [OrderedField F] (u v : F) : F := u * (sq u - 3 * sq v)

/-- Homogeneous triple-angle sine `v (3 u^2 - v^2)`. -/
def m172_sin3 {F : Type u} [OrderedField F] (u v : F) : F := v * (3 * sq u - sq v)

/-- Pure-rational `Z_3` Fluxoid Cosine Locus `V_{Z_3}(F) ⊂ F^3`:
    `c0 + c1 + c2 = 0` and `4 * (c0 c1 + c1 c2 + c2 c0) + 3 = 0`. -/
def m172_IsZ3CosineTriple {F : Type u} [OrderedField F] (c0 c1 c2 : F) : Prop :=
  (c0 + c1) + c2 = 0 ∧ 4 * ((c0 * c1 + c1 * c2) + c2 * c0) + 3 = 0

/-- Rational stereographic branch-0 cosine `(1 - 3 t^2) / (1 + 3 t^2)` on `V_{Z_3}(F)`. -/
def m172_z3RationalC0 {F : Type u} [OrderedField F] (t : F) : F :=
  (1 - 3 * sq t) / (1 + 3 * sq t)

/-- Rational stereographic branch-1 cosine `(3 t^2 - 6 t - 1) / (2 (1 + 3 t^2))` on `V_{Z_3}(F)`. -/
def m172_z3RationalC1 {F : Type u} [OrderedField F] (t : F) : F :=
  ((3 * sq t - m172_natF 6 * t) - 1) / (2 * (1 + 3 * sq t))

/-- Rational stereographic branch-2 cosine `(3 t^2 + 6 t - 1) / (2 (1 + 3 t^2))` on `V_{Z_3}(F)`. -/
def m172_z3RationalC2 {F : Type u} [OrderedField F] (t : F) : F :=
  ((3 * sq t + m172_natF 6 * t) - 1) / (2 * (1 + 3 * sq t))

/-- Exact quartic-root state function `G(S) = (((S^2 - 3 A)/2)^2 - (3 A^2 - 3 B^2 / 4)) / (2 S)`
    governing total 6-element `Z_3` energy `U_tot = -S`. -/
def m172_z3StateG {F : Type u} [OrderedField F] (A B S : F) : F :=
  (sq ((sq S - 3 * A) / 2) - (3 * sq A - (3 * sq B) / 4)) / (2 * S)

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC HELPERS (ZERO AXIOMS)
-- ============================================================================

private theorem m172_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m172_natF (a + b) : F) = m172_natF a + m172_natF b
  | 0 => by
      have h0 : (m172_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m172_natF (a + Nat.succ b) : F) = m172_natF (a + b) + 1 := rfl
      have hsb : (m172_natF (Nat.succ b) : F) = m172_natF b + 1 := rfl
      rw [hs, hsb, m172_natF_add a b, add_assoc]

private theorem m172_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m172_natF (a * b) : F) = m172_natF a * m172_natF b
  | 0 => by
      have h0 : (m172_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m172_natF (a * Nat.succ b) : F) = m172_natF (a * b + a) := rfl
      have hsb : (m172_natF (Nat.succ b) : F) = m172_natF b + 1 := rfl
      rw [hm, m172_natF_add (a * b) a, m172_natF_mul a b, hsb, mul_add, mul_one]

private theorem m172_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m172_natF (Nat.succ k)
  | 0 => by
      have h1 : (m172_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m172_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m172_div_eq_of_mul_eq {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) (h : b * c = a) : a / b = c :=
  ((eq_div_iff_mul_eq hb).mpr h).symm

private theorem m172_add_div {F : Type u} [OrderedField F] (a b d : F) :
    (a + b) / d = a / d + b / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem m172_sub_div {F : Type u} [OrderedField F] (a b d : F) :
    (a - b) / d = a / d - b / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private theorem m172_neg_div {F : Type u} [OrderedField F] (a d : F) :
    -(a / d) = (-a) / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem m172_mul_div_assoc {F : Type u} [OrderedField F] (a b d : F) :
    a * (b / d) = (a * b) / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m172_div_mul_assoc {F : Type u} [OrderedField F] (a d b : F) :
    (a / d) * b = (a * b) / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (inv d) b, ← mul_assoc]

private theorem m172_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc (b * d) * ((a / b) * (c / d))
    _ = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m172_sq_add {F : Type u} [OrderedField F] (a b : F) :
    sq (a + b) = (sq a + sq b) + 2 * (a * b) := by
  unfold sq
  have h2 : (2 : F) * (a * b) = a * b + a * b := by
    have ht : (2 : F) = 1 + 1 := rfl
    rw [ht, add_mul, one_mul]
  rw [h2, add_mul, mul_add, mul_add, mul_comm b a]
  rw [add_comm (a * b) (b * b), add_add_add_comm]

private theorem m172_sq_neg {F : Type u} [OrderedField F] (a : F) :
    sq (-a) = sq a := by
  unfold sq
  exact neg_mul_neg a a

private theorem m172_sq_sub {F : Type u} [OrderedField F] (a b : F) :
    sq (a - b) = (sq a + sq b) - 2 * (a * b) := by
  have h1 : sq (a + (-b)) = (sq a + sq (-b)) + 2 * (a * (-b)) := m172_sq_add a (-b)
  rw [sub_eq_add_neg a b, h1, m172_sq_neg b, mul_neg a b, mul_neg 2 (a * b), ← sub_eq_add_neg]

private theorem m172_sq_mul {F : Type u} [OrderedField F] (a b : F) :
    sq (a * b) = sq a * sq b :=
  mul_mul_mul_comm a b a b

private theorem m172_diff_sq {F : Type u} [OrderedField F] (a b : F) :
    (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  rw [mul_add (a - b) a b, sub_mul, sub_mul, mul_comm b a, sub_add_sub_cancel]

private theorem m172_add_sub_add_right {F : Type u} [OrderedField F] (x z y : F) :
    (x + y) - (z + y) = x - z := by
  rw [← sub_add_sub_comm x z y y, sub_self, add_zero]

private theorem m172_diff_cube {F : Type u} [OrderedField F] (a b : F) :
    (a - b) * ((sq a + sq b) + a * b) = a * sq a - b * sq b := by
  rw [sub_mul a b ((sq a + sq b) + a * b),
      mul_add a (sq a + sq b) (a * b), mul_add a (sq a) (sq b),
      mul_add b (sq a + sq b) (a * b), mul_add b (sq a) (sq b)]
  have p1 : a * (a * b) = b * sq a := by
    rw [← mul_assoc a a b, mul_comm (a * a) b]
    rfl
  have p2 : b * (a * b) = a * sq b := by
    rw [mul_comm a b, ← mul_assoc b b a, mul_comm (b * b) a]
    rfl
  rw [p1, p2, add_comm (b * sq a) (b * sq b),
      add_assoc (b * sq b) (b * sq a) (a * sq b),
      add_comm (b * sq a) (a * sq b),
      ← add_assoc (b * sq b) (a * sq b) (b * sq a),
      m172_add_sub_add_right (a * sq a + a * sq b) (b * sq b + a * sq b) (b * sq a),
      m172_add_sub_add_right (a * sq a) (b * sq b) (a * sq b)]

private theorem m172_sq_sum3 {F : Type u} [OrderedField F] (a b c : F) :
    sq ((a + b) + c) = ((sq a + sq b) + sq c) + 2 * ((a * b + b * c) + c * a) := by
  rw [m172_sq_add (a + b) c, m172_sq_add a b]
  rw [add_assoc (sq a + sq b) (2 * (a * b)) (sq c),
      add_comm (2 * (a * b)) (sq c),
      ← add_assoc (sq a + sq b) (sq c) (2 * (a * b)),
      add_assoc ((sq a + sq b) + sq c) (2 * (a * b)) (2 * ((a + b) * c)),
      ← mul_add (2 : F) (a * b) ((a + b) * c),
      add_mul a b c, mul_comm a c, add_comm (c * a) (b * c), ← add_assoc (a * b) (b * c) (c * a)]

private theorem m172_sub_sub_sub_comm {F : Type u} [OrderedField F] (a b c d : F) :
    (a - b) - (c - d) = (a - c) - (b - d) := by
  calc (a - b) - (c - d)
    _ = (a + (-b)) + (d + (-c)) := by
        rw [sub_eq_add_neg (a - b) (c - d), neg_sub c d,
            sub_eq_add_neg a b, sub_eq_add_neg d c]
    _ = (a + (-c)) + (d + (-b)) := by
        rw [add_comm d (-c), add_add_add_comm a (-b) (-c) d, add_comm (-b) d]
    _ = (a - c) - (b - d) := by
        rw [← sub_eq_add_neg a c, ← sub_eq_add_neg d b, ← neg_sub b d,
            ← sub_eq_add_neg (a - c) (b - d)]

private theorem m172_brahmagupta_orth {F : Type u} [OrderedField F] (a b c s : F) :
    sq (a * c + b * s) + sq (a * s - b * c) = (sq a + sq b) * (sq c + sq s) := by
  rw [m172_sq_add, m172_sq_sub, m172_sq_mul, m172_sq_mul, m172_sq_mul, m172_sq_mul]
  have hcross : (a * c) * (b * s) = (a * s) * (b * c) := by
    rw [mul_mul_mul_comm a c b s, mul_mul_mul_comm a s b c, mul_comm c s]
  rw [hcross, sub_eq_add_neg (sq a * sq s + sq b * sq c),
      add_add_add_comm (sq a * sq c + sq b * sq s), add_neg_cancel, add_zero]
  rw [add_mul (sq a) (sq b), mul_add (sq a), mul_add (sq b),
      add_comm (sq b * sq c) (sq b * sq s),
      add_add_add_comm (sq a * sq c) (sq a * sq s) (sq b * sq s) (sq b * sq c)]

private theorem m172_parallel_vec_norm {F : Type u} [OrderedField F] (a b c s : F) :
    sq (a * c + b * c) + sq (a * s + b * s) = sq (a + b) * (sq c + sq s) := by
  rw [← add_mul a b c, ← add_mul a b s, m172_sq_mul, m172_sq_mul, ← mul_add]

private theorem m172_double_angle_unit {F : Type u} [OrderedField F]
    {u v : F} (huv : sq u + sq v = 1) :
    m172_cos2 u = sq u - sq v ∧
    sq (m172_cos2 u) + sq (m172_sin2 u v) = 1 := by
  have hc2 : m172_cos2 u = sq u - sq v := by
    unfold m172_cos2
    have h2 : (2 : F) * sq u = sq u + sq u := by
      have ht : (2 : F) = 1 + 1 := rfl
      rw [ht, add_mul, one_mul]
    rw [h2, ← huv, sub_eq_add_neg (sq u + sq u), neg_add,
        add_comm (-(sq u)) (-(sq v)), add_assoc (sq u) (sq u),
        ← add_assoc (sq u) (-(sq v)) (-(sq u)),
        add_comm (sq u + -(sq v)) (-(sq u)), ← add_assoc,
        add_neg_cancel, zero_add, ← sub_eq_add_neg]
  refine ⟨hc2, ?_⟩
  rw [hc2]
  unfold m172_sin2
  have hb := m172_brahmagupta_orth u (-v) u v
  have h1 : u * u + (-v) * v = sq u - sq v := by
    rw [neg_mul, ← sub_eq_add_neg]
    rfl
  have h2 : u * v - (-v) * u = 2 * (u * v) := by
    rw [neg_mul, sub_eq_add_neg, neg_neg, mul_comm v u]
    have ht : (2 : F) = 1 + 1 := rfl
    rw [ht, add_mul, one_mul]
  rw [h1, h2, m172_sq_neg, huv, mul_one] at hb
  exact hb

private theorem m172_triple_angle_unit {F : Type u} [OrderedField F]
    {u v : F} (huv : sq u + sq v = 1) :
    m172_cos3 u v = m172_chebT3 u ∧
    sq (m172_cos3 u v) + sq (m172_sin3 u v) = 1 := by
  have hda := m172_double_angle_unit huv
  have hc3_t3 : m172_cos3 u v = m172_chebT3 u := by
    unfold m172_cos3 m172_chebT3
    have hv2 : sq v = 1 - sq u := by
      apply add_left_cancel (a := sq u)
      rw [huv, add_comm (sq u) (1 - sq u), sub_add_cancel]
    have h4 : (4 : F) = 1 + 3 := by
      show (1 + 1) + (1 + 1) = 1 + ((1 + 1) + 1)
      rw [add_assoc 1 1 (1 + 1), add_comm 1 (1 + 1)]
    rw [hv2, mul_sub (3 : F) 1 (sq u), mul_one,
        sub_eq_add_neg (sq u), neg_sub (3 : F) (3 * sq u), sub_eq_add_neg (3 * sq u) 3,
        ← add_assoc (sq u) (3 * sq u) (-3)]
    have h13 : sq u + 3 * sq u = 4 * sq u := by
      rw [h4, add_mul, one_mul]
    rw [h13, ← sub_eq_add_neg (4 * sq u) 3, mul_sub u (4 * sq u) 3,
        mul_comm u (4 * sq u), mul_assoc 4 (sq u) u, mul_comm (sq u) u, mul_comm u 3]
  refine ⟨hc3_t3, ?_⟩
  have hcs3 : m172_cos3 u v = u * m172_cos2 u - v * m172_sin2 u v := by
    rw [hda.1]
    unfold m172_cos3 m172_sin2
    have h3 : (3 : F) = 1 + 2 := by
      show (1 + 1) + 1 = 1 + (1 + 1)
      exact add_assoc 1 1 1
    rw [mul_sub u (sq u) (sq v), ← mul_assoc v 2 (u * v), mul_comm v 2,
        mul_assoc 2 v (u * v), mul_comm v (u * v), mul_assoc u v v]
    change u * (sq u - 3 * sq v) = u * sq u - u * sq v - 2 * (u * sq v)
    rw [mul_sub u (sq u) (3 * sq v), mul_comm 3 (sq v), ← mul_assoc u (sq v) 3,
        h3, mul_add (u * sq v) 1 2, mul_one, mul_comm (u * sq v) 2,
        sub_eq_add_neg (u * sq u), neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
  have hsn3 : m172_sin3 u v = v * m172_cos2 u + u * m172_sin2 u v := by
    rw [hda.1]
    unfold m172_sin3 m172_sin2
    have h3 : (3 : F) = 1 + 2 := by
      show (1 + 1) + 1 = 1 + (1 + 1)
      exact add_assoc 1 1 1
    rw [mul_sub v (sq u) (sq v), ← mul_assoc u 2 (u * v), mul_comm u 2,
        mul_assoc 2 u (u * v), ← mul_assoc u u v, mul_comm (u * u) v]
    change v * (3 * sq u - sq v) = (v * sq u - v * sq v) + 2 * (v * sq u)
    rw [mul_sub v (3 * sq u) (sq v), mul_comm 3 (sq u), ← mul_assoc v (sq u) 3,
        h3, mul_add (v * sq u) 1 2, mul_one, mul_comm (v * sq u) 2,
        sub_eq_add_neg (v * sq u + 2 * (v * sq u)),
        add_comm (v * sq u) (2 * (v * sq u)), add_assoc (2 * (v * sq u)) (v * sq u) (-(v * sq v)),
        add_comm (2 * (v * sq u)), ← sub_eq_add_neg]
  rw [hcs3, hsn3, ← neg_sub (v * m172_sin2 u v) (u * m172_cos2 u), m172_sq_neg,
      add_comm (sq (v * m172_sin2 u v - u * m172_cos2 u))]
  rw [m172_brahmagupta_orth v u (m172_cos2 u) (m172_sin2 u v),
      add_comm (sq v) (sq u), huv, hda.2, mul_one]

private theorem m172_same_sign_unit_cancel {F : Type u} [OrderedField F]
    {p q ua va ub vb : F}
    (hp : (0 : F) < p) (hq : (0 : F) < q)
    (hua : sq ua + sq va = 1) (hub : sq ub + sq vb = 1)
    (hx : p * ua + q * ub = 0) (hy : p * va + q * vb = 0) :
    p = q ∧ ub = -ua ∧ vb = -va := by
  have hpu : p * ua = -(q * ub) := by
    rw [add_comm] at hx
    exact eq_neg_of_add_eq_zero hx
  have hpv : p * va = -(q * vb) := by
    rw [add_comm] at hy
    exact eq_neg_of_add_eq_zero hy
  have hsq : sq p = sq q := by
    calc sq p
      _ = sq p * (sq ua + sq va) := by rw [hua, mul_one]
      _ = sq (p * ua) + sq (p * va) := by rw [mul_add, ← m172_sq_mul, ← m172_sq_mul]
      _ = sq (-(q * ub)) + sq (-(q * vb)) := by rw [hpu, hpv]
      _ = sq q * (sq ub + sq vb) := by
          rw [m172_sq_neg, m172_sq_neg, m172_sq_mul, m172_sq_mul, ← mul_add]
      _ = sq q := by rw [hub, mul_one]
  have hpq : p = q := by
    have hfac : (p - q) * (p + q) = 0 := by
      rw [m172_diff_sq, hsq, sub_self]
    have hsumNe : p + q ≠ 0 := ne_of_gt (add_pos hp hq)
    have hdiff0 : p - q = 0 := by
      apply eq_of_mul_right_cancel hsumNe
      rw [hfac, zero_mul]
    exact sub_eq_zero_iff.mp hdiff0
  rw [← hpq] at hx hy
  rw [← mul_add p ua ub] at hx
  rw [← mul_add p va vb] at hy
  have hpNe : p ≠ 0 := ne_of_gt hp
  have hub0 : ua + ub = 0 := by
    apply eq_of_mul_right_cancel hpNe
    rw [mul_comm (ua + ub) p, hx, zero_mul]
  have hvb0 : va + vb = 0 := by
    apply eq_of_mul_right_cancel hpNe
    rw [mul_comm (va + vb) p, hy, zero_mul]
  exact ⟨hpq, eq_neg_of_add_eq_zero hub0, eq_neg_of_add_eq_zero hvb0⟩

private theorem m172_hodgeDenom_pos {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F)
    (h1 : (0 : F) < C.C1) (h2 : (0 : F) < C.C2)
    (h3 : (0 : F) < C.C3) (h4 : (0 : F) < C.C4) :
    (0 : F) < m172_hodgeDenom C :=
  add_pos (OrderedField.mul_pos (add_pos h1 h2) (add_pos h3 h4))
    (OrderedField.mul_pos h3 h4)

private theorem m172_branch4_ext {F : Type u}
    {a b : m172_Branch4 F}
    (h1 : a.x1 = b.x1) (h2 : a.x2 = b.x2) (h3 : a.x3 = b.x3) (h4 : a.x4 = b.x4) :
    a = b := by
  cases a with
  | mk a1 a2 a3 a4 =>
    cases b with
    | mk b1 b2 b3 b4 =>
      change a1 = b1 at h1
      change a2 = b2 at h2
      change a3 = b3 at h3
      change a4 = b4 at h4
      rw [h1, h2, h3, h4]

private theorem m172_vec2_ext {F : Type u}
    {a b : m172_Vec2 F} (h1 : a.u1 = b.u1) (h2 : a.u2 = b.u2) : a = b := by
  cases a with
  | mk a1 a2 =>
    cases b with
    | mk b1 b2 =>
      change a1 = b1 at h1
      change a2 = b2 at h2
      rw [h1, h2]

private theorem m172_gauge4x2_ext {F : Type u}
    {A B : m172_GaugeMat4x2 F} (hc1 : A.col1 = B.col1) (hc2 : A.col2 = B.col2) :
    A = B := by
  cases A with
  | mk c1 c2 =>
    cases B with
    | mk d1 d2 =>
      change c1 = d1 at hc1
      change c2 = d2 at hc2
      rw [hc1, hc2]

private theorem m172_ker_cycleB_eq_im_coboundaryDT {F : Type u} [OrderedField F]
    (x : m172_Branch4 F) (hB : m172_cycleB x = { u1 := 0, u2 := 0 }) :
    x = m172_coboundaryDT { u1 := x.x1, u2 := x.x1 + x.x3 } := by
  have hb1 : x.x1 - x.x2 = 0 := congrArg m172_Vec2.u1 hB
  have hb2 : (x.x1 + x.x3) - x.x4 = 0 := congrArg m172_Vec2.u2 hB
  have hx12 : x.x1 = x.x2 := sub_eq_zero_iff.mp hb1
  have hx4  : x.x1 + x.x3 = x.x4 := sub_eq_zero_iff.mp hb2
  apply m172_branch4_ext
  · exact rfl
  · exact hx12.symm
  · show x.x3 = (x.x1 + x.x3) - x.x1
    rw [add_comm x.x1 x.x3, add_sub_cancel]
  · exact hx4.symm

private theorem m172_cutsetCapQuad_eq_inner {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F) (u : m172_Vec2 F) :
    m172_twoCapEnergy4 C (m172_coboundaryDT u) = m172_cutsetCapQuad C u := rfl

private theorem m172_cutset_adjoint_4 {F : Type u} [OrderedField F]
    (u : m172_Vec2 F) (i : m172_Branch4 F) :
    ((u.u1 * i.x1 + u.u1 * i.x2) + (u.u2 - u.u1) * i.x3) + u.u2 * i.x4 =
      u.u1 * (m172_cutsetD i).u1 + u.u2 * (m172_cutsetD i).u2 := by
  unfold m172_cutsetD
  show ((u.u1 * i.x1 + u.u1 * i.x2) + (u.u2 - u.u1) * i.x3) + u.u2 * i.x4 =
    u.u1 * ((i.x1 + i.x2) - i.x3) + u.u2 * (i.x3 + i.x4)
  rw [sub_mul u.u2 u.u1 i.x3, mul_sub u.u1 (i.x1 + i.x2) i.x3, mul_add u.u1 i.x1 i.x2,
      mul_add u.u2 i.x3 i.x4]
  rw [sub_eq_add_neg (u.u2 * i.x3) (u.u1 * i.x3),
      sub_eq_add_neg (u.u1 * i.x1 + u.u1 * i.x2) (u.u1 * i.x3)]
  rw [add_comm (u.u2 * i.x3) (-(u.u1 * i.x3)),
      ← add_assoc (u.u1 * i.x1 + u.u1 * i.x2) (-(u.u1 * i.x3)) (u.u2 * i.x3),
      add_assoc ((u.u1 * i.x1 + u.u1 * i.x2) + -(u.u1 * i.x3)) (u.u2 * i.x3) (u.u2 * i.x4)]

private theorem m172_capInner4_coboundary_left {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F) (u : m172_Vec2 F) (z : m172_Branch4 F) :
    m172_capInner4 C (m172_coboundaryDT u) z =
      u.u1 * (m172_cutsetD (m172_mulCap4 C z)).u1 +
      u.u2 * (m172_cutsetD (m172_mulCap4 C z)).u2 := by
  unfold m172_capInner4 m172_coboundaryDT m172_mulCap4
  have h1 : C.C1 * (u.u1 * z.x1) = u.u1 * (C.C1 * z.x1) := by
    rw [← mul_assoc C.C1 u.u1 z.x1, mul_comm C.C1 u.u1, mul_assoc]
  have h2 : C.C2 * (u.u1 * z.x2) = u.u1 * (C.C2 * z.x2) := by
    rw [← mul_assoc C.C2 u.u1 z.x2, mul_comm C.C2 u.u1, mul_assoc]
  have h3 : C.C3 * ((u.u2 - u.u1) * z.x3) = (u.u2 - u.u1) * (C.C3 * z.x3) := by
    rw [← mul_assoc C.C3 (u.u2 - u.u1) z.x3, mul_comm C.C3 (u.u2 - u.u1), mul_assoc]
  have h4 : C.C4 * (u.u2 * z.x4) = u.u2 * (C.C4 * z.x4) := by
    rw [← mul_assoc C.C4 u.u2 z.x4, mul_comm C.C4 u.u2, mul_assoc]
  show ((C.C1 * (u.u1 * z.x1) + C.C2 * (u.u1 * z.x2)) + C.C3 * ((u.u2 - u.u1) * z.x3)) +
        C.C4 * (u.u2 * z.x4) = _
  rw [h1, h2, h3, h4]
  exact m172_cutset_adjoint_4 u { x1 := C.C1 * z.x1, x2 := C.C2 * z.x2,
                                  x3 := C.C3 * z.x3, x4 := C.C4 * z.x4 }

private theorem m172_cutsetCap_spd {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F)
    (h1 : (0 : F) < C.C1) (h2 : (0 : F) < C.C2)
    (h3 : (0 : F) < C.C3) (h4 : (0 : F) < C.C4)
    (u : m172_Vec2 F) :
    (0 : F) ≤ m172_cutsetCapQuad C u ∧
    (m172_cutsetCapQuad C u = 0 ↔ (u.u1 = 0 ∧ u.u2 = 0)) := by
  unfold m172_cutsetCapQuad
  have t1 : (0 : F) ≤ C.C1 * sq u.u1 := mul_nonneg (le_of_lt h1) (sq_nonneg u.u1)
  have t2 : (0 : F) ≤ C.C2 * sq u.u1 := mul_nonneg (le_of_lt h2) (sq_nonneg u.u1)
  have t3 : (0 : F) ≤ C.C3 * sq (u.u2 - u.u1) :=
    mul_nonneg (le_of_lt h3) (sq_nonneg (u.u2 - u.u1))
  have t4 : (0 : F) ≤ C.C4 * sq u.u2 := mul_nonneg (le_of_lt h4) (sq_nonneg u.u2)
  have h_nn : (0 : F) ≤ ((C.C1 * sq u.u1 + C.C2 * sq u.u1) + C.C3 * sq (u.u2 - u.u1)) +
      C.C4 * sq u.u2 :=
    add_nonneg (add_nonneg (add_nonneg t1 t2) t3) t4
  refine ⟨h_nn, ?_⟩
  constructor
  · intro hz
    have hu1 : u.u1 = 0 := by
      cases OrderedField.lt_trichotomy u.u1 0 with
      | inl hlt =>
        have hne : u.u1 ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hlt)
        have hp : (0 : F) < ((C.C1 * sq u.u1 + C.C2 * sq u.u1) + C.C3 * sq (u.u2 - u.u1)) +
            C.C4 * sq u.u2 :=
          add_pos_of_pos_of_nonneg
            (add_pos_of_pos_of_nonneg
              (add_pos_of_pos_of_nonneg (OrderedField.mul_pos h1 (sq_pos_of_ne_zero hne)) t2) t3) t4
        rw [hz] at hp
        exact False.elim (OrderedField.lt_irrefl 0 hp)
      | inr hr =>
        cases hr with
        | inl heq => exact heq
        | inr hgt =>
          have hp : (0 : F) < ((C.C1 * sq u.u1 + C.C2 * sq u.u1) + C.C3 * sq (u.u2 - u.u1)) +
              C.C4 * sq u.u2 :=
            add_pos_of_pos_of_nonneg
              (add_pos_of_pos_of_nonneg
                (add_pos_of_pos_of_nonneg
                  (OrderedField.mul_pos h1 (sq_pos_of_ne_zero (ne_of_gt hgt))) t2) t3) t4
          rw [hz] at hp
          exact False.elim (OrderedField.lt_irrefl 0 hp)
    have hu2 : u.u2 = 0 := by
      cases OrderedField.lt_trichotomy u.u2 0 with
      | inl hlt =>
        have hne : u.u2 ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hlt)
        have hp : (0 : F) < ((C.C1 * sq u.u1 + C.C2 * sq u.u1) + C.C3 * sq (u.u2 - u.u1)) +
            C.C4 * sq u.u2 :=
          add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg t1 t2) t3)
            (OrderedField.mul_pos h4 (sq_pos_of_ne_zero hne))
        rw [hz] at hp
        exact False.elim (OrderedField.lt_irrefl 0 hp)
      | inr hr =>
        cases hr with
        | inl heq => exact heq
        | inr hgt =>
          have hp : (0 : F) < ((C.C1 * sq u.u1 + C.C2 * sq u.u1) + C.C3 * sq (u.u2 - u.u1)) +
              C.C4 * sq u.u2 :=
            add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg t1 t2) t3)
              (OrderedField.mul_pos h4 (sq_pos_of_ne_zero (ne_of_gt hgt)))
          rw [hz] at hp
          exact False.elim (OrderedField.lt_irrefl 0 hp)
    exact ⟨hu1, hu2⟩
  · intro h0
    unfold sq
    rw [h0.1, h0.2, sub_self, mul_zero, mul_zero, mul_zero, mul_zero, mul_zero,
        add_zero, add_zero, add_zero]

private theorem m172_cutsetCap_injective {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F)
    (h1 : (0 : F) < C.C1) (h2 : (0 : F) < C.C2)
    (h3 : (0 : F) < C.C3) (h4 : (0 : F) < C.C4)
    (u : m172_Vec2 F)
    (hD : m172_cutsetD (m172_mulCap4 C (m172_coboundaryDT u)) = { u1 := 0, u2 := 0 }) :
    u = { u1 := 0, u2 := 0 } := by
  have hQuad0 : m172_cutsetCapQuad C u = 0 := by
    have hEq : m172_cutsetCapQuad C u =
        m172_capInner4 C (m172_coboundaryDT u) (m172_coboundaryDT u) := rfl
    rw [hEq, m172_capInner4_coboundary_left, hD]
    show u.u1 * 0 + u.u2 * 0 = 0
    rw [mul_zero, mul_zero, add_zero]
  have h0 := (m172_cutsetCap_spd C h1 h2 h3 h4 u).2.mp hQuad0
  exact m172_vec2_ext h0.1 h0.2

private theorem m172_wIrr_col_props {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F)
    (h1 : (0 : F) < C.C1) (h2 : (0 : F) < C.C2)
    (h3 : (0 : F) < C.C3) (h4 : (0 : F) < C.C4) :
    m172_cycleB (m172_wIrr C).col1 = { u1 := 1, u2 := 0 } ∧
    m172_cycleB (m172_wIrr C).col2 = { u1 := 0, u2 := 1 } ∧
    m172_cutsetD (m172_mulCap4 C (m172_wIrr C).col1) = { u1 := 0, u2 := 0 } ∧
    m172_cutsetD (m172_mulCap4 C (m172_wIrr C).col2) = { u1 := 0, u2 := 0 } := by
  have hd : m172_hodgeDenom C ≠ 0 := ne_of_gt (m172_hodgeDenom_pos C h1 h2 h3 h4)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply m172_vec2_ext
    · show (C.C2 * (C.C3 + C.C4)) / m172_hodgeDenom C -
          (-((C.C1 * (C.C3 + C.C4) + C.C3 * C.C4) / m172_hodgeDenom C)) = 1
      rw [sub_eq_add_neg, neg_neg, ← m172_add_div]
      apply m172_div_eq_of_mul_eq hd
      unfold m172_hodgeDenom
      rw [mul_one, add_mul C.C1 C.C2 (C.C3 + C.C4),
          add_comm (C.C1 * (C.C3 + C.C4)) (C.C2 * (C.C3 + C.C4)), add_assoc]
    · show ((C.C2 * (C.C3 + C.C4)) / m172_hodgeDenom C +
          (-((C.C2 * C.C4) / m172_hodgeDenom C))) -
          (C.C2 * C.C3) / m172_hodgeDenom C = 0
      rw [← sub_eq_add_neg, ← m172_sub_div, ← m172_sub_div, mul_add C.C2 C.C3 C.C4,
          add_sub_cancel, sub_self, div_eq_mul_inv, zero_mul]
  · apply m172_vec2_ext
    · show (C.C3 * C.C4) / m172_hodgeDenom C - (C.C3 * C.C4) / m172_hodgeDenom C = 0
      exact sub_self _
    · show ((C.C3 * C.C4) / m172_hodgeDenom C + (C.C4 * (C.C1 + C.C2)) / m172_hodgeDenom C) -
          (-((C.C3 * (C.C1 + C.C2)) / m172_hodgeDenom C)) = 1
      rw [sub_eq_add_neg, neg_neg, ← m172_add_div, ← m172_add_div]
      apply m172_div_eq_of_mul_eq hd
      unfold m172_hodgeDenom
      rw [mul_one, add_assoc (C.C3 * C.C4), ← add_mul C.C4 C.C3 (C.C1 + C.C2),
          add_comm C.C4 C.C3, mul_comm (C.C3 + C.C4) (C.C1 + C.C2),
          add_comm (C.C3 * C.C4)]
  · apply m172_vec2_ext
    · show (C.C1 * ((C.C2 * (C.C3 + C.C4)) / m172_hodgeDenom C) +
          C.C2 * (-((C.C1 * (C.C3 + C.C4) + C.C3 * C.C4) / m172_hodgeDenom C))) -
          C.C3 * (-((C.C2 * C.C4) / m172_hodgeDenom C)) = 0
      rw [mul_neg, mul_neg, m172_mul_div_assoc, m172_mul_div_assoc, m172_mul_div_assoc,
          ← sub_eq_add_neg, ← m172_sub_div, sub_eq_add_neg _ (-_), neg_neg, ← m172_add_div]
      have hnum : (C.C1 * (C.C2 * (C.C3 + C.C4)) -
          C.C2 * (C.C1 * (C.C3 + C.C4) + C.C3 * C.C4)) + C.C3 * (C.C2 * C.C4) = 0 := by
        rw [mul_add C.C2 (C.C1 * (C.C3 + C.C4)) (C.C3 * C.C4)]
        have h12 : C.C1 * (C.C2 * (C.C3 + C.C4)) = C.C2 * (C.C1 * (C.C3 + C.C4)) := by
          rw [← mul_assoc C.C1 C.C2, mul_comm C.C1 C.C2, mul_assoc]
        have h23 : C.C3 * (C.C2 * C.C4) = C.C2 * (C.C3 * C.C4) := by
          rw [← mul_assoc C.C3 C.C2, mul_comm C.C3 C.C2, mul_assoc]
        rw [h12, h23, sub_eq_add_neg, neg_add,
            ← add_assoc (C.C2 * (C.C1 * (C.C3 + C.C4))), add_neg_cancel, zero_add, neg_add_cancel]
      rw [hnum, div_eq_mul_inv, zero_mul]
    · show C.C3 * (-((C.C2 * C.C4) / m172_hodgeDenom C)) +
          C.C4 * ((C.C2 * C.C3) / m172_hodgeDenom C) = 0
      rw [mul_neg, m172_mul_div_assoc, m172_mul_div_assoc]
      have h34 : C.C3 * (C.C2 * C.C4) = C.C4 * (C.C2 * C.C3) := by
        rw [mul_comm C.C2 C.C4, ← mul_assoc C.C3 C.C4 C.C2, mul_comm C.C3 C.C4, mul_assoc,
            mul_comm C.C3 C.C2]
      rw [h34, neg_add_cancel]
  · apply m172_vec2_ext
    · show (C.C1 * ((C.C3 * C.C4) / m172_hodgeDenom C) +
          C.C2 * ((C.C3 * C.C4) / m172_hodgeDenom C)) -
          C.C3 * ((C.C4 * (C.C1 + C.C2)) / m172_hodgeDenom C) = 0
      rw [m172_mul_div_assoc, m172_mul_div_assoc, m172_mul_div_assoc,
          ← m172_add_div, ← m172_sub_div, ← add_mul C.C1 C.C2 (C.C3 * C.C4)]
      have hnum : (C.C1 + C.C2) * (C.C3 * C.C4) = C.C3 * (C.C4 * (C.C1 + C.C2)) := by
        rw [← mul_assoc C.C3 C.C4 (C.C1 + C.C2), mul_comm (C.C1 + C.C2) (C.C3 * C.C4)]
      rw [hnum, sub_self, div_eq_mul_inv, zero_mul]
    · show C.C3 * ((C.C4 * (C.C1 + C.C2)) / m172_hodgeDenom C) +
          C.C4 * (-((C.C3 * (C.C1 + C.C2)) / m172_hodgeDenom C)) = 0
      rw [mul_neg, m172_mul_div_assoc, m172_mul_div_assoc,
          ← mul_assoc C.C3 C.C4, ← mul_assoc C.C4 C.C3, mul_comm C.C4 C.C3, add_neg_cancel]

-- ============================================================================
-- PUBLIC THEOREMS 1–5: CAPACITIVE-HODGE IRROTATIONAL FARADAY GAUGE THEORY
-- ============================================================================

/-- **Theorem 1 (`m172_loop_elastance_spd_and_hodge_right_inverse`)**:
    Dual Loop-Elastance Strict Positive-Definiteness, Explicit Hodge Factorization
    `W_irr = C⁻¹ B^T (B C⁻¹ B^T)⁻¹`, Exact Faraday Right-Inverse `B(W_irr e) = e`, and
    Capacitive-Hodge Cutset Orthogonality `D(C(W_irr e)) = (0, 0)`. -/
theorem m172_loop_elastance_spd_and_hodge_right_inverse
    {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F)
    (h1 : (0 : F) < C.C1) (h2 : (0 : F) < C.C2)
    (h3 : (0 : F) < C.C3) (h4 : (0 : F) < C.C4) :
    (0 : F) < m172_hodgeDenom C ∧
    (∀ y : m172_Vec2 F,
      (0 : F) ≤ m172_loopElastanceQuad C y ∧
      (m172_loopElastanceQuad C y = 0 ↔ (y.u1 = 0 ∧ y.u2 = 0))) ∧
    (∀ e : m172_Vec2 F,
      m172_applyW (m172_wIrr C) e =
        m172_invCap4 C (m172_cycleBT (m172_invLoopElastance C e)) ∧
      m172_cycleB (m172_applyW (m172_wIrr C) e) = e ∧
      m172_cutsetD (m172_mulCap4 C (m172_applyW (m172_wIrr C) e)) = { u1 := 0, u2 := 0 }) := by
  have hdPos : (0 : F) < m172_hodgeDenom C := m172_hodgeDenom_pos C h1 h2 h3 h4
  have hc1Ne : C.C1 ≠ 0 := ne_of_gt h1
  have hc2Ne : C.C2 ≠ 0 := ne_of_gt h2
  have hc3Ne : C.C3 ≠ 0 := ne_of_gt h3
  have hc4Ne : C.C4 ≠ 0 := ne_of_gt h4
  have hdNe  : m172_hodgeDenom C ≠ 0 := ne_of_gt hdPos
  have hCols := m172_wIrr_col_props C h1 h2 h3 h4
  refine ⟨hdPos, ?_, ?_⟩
  · intro y
    unfold m172_loopElastanceQuad
    have q1 : (0 : F) ≤ sq (y.u1 + y.u2) / C.C1 := by
      rw [div_eq_mul_inv]
      exact mul_nonneg (sq_nonneg _) (le_of_lt (inv_pos h1))
    have q2 : (0 : F) ≤ sq y.u1 / C.C2 := by
      rw [div_eq_mul_inv]
      exact mul_nonneg (sq_nonneg _) (le_of_lt (inv_pos h2))
    have q3 : (0 : F) ≤ sq y.u2 / C.C3 := by
      rw [div_eq_mul_inv]
      exact mul_nonneg (sq_nonneg _) (le_of_lt (inv_pos h3))
    have q4 : (0 : F) ≤ sq y.u2 / C.C4 := by
      rw [div_eq_mul_inv]
      exact mul_nonneg (sq_nonneg _) (le_of_lt (inv_pos h4))
    refine ⟨add_nonneg (add_nonneg (add_nonneg q1 q2) q3) q4, ?_⟩
    constructor
    · intro hz
      have hy1 : y.u1 = 0 := by
        cases OrderedField.lt_trichotomy y.u1 0 with
        | inl hlt =>
          have hne : y.u1 ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hlt)
          have hp : (0 : F) < ((sq (y.u1 + y.u2) / C.C1 + sq y.u1 / C.C2) + sq y.u2 / C.C3) +
              sq y.u2 / C.C4 :=
            add_pos_of_pos_of_nonneg
              (add_pos_of_pos_of_nonneg
                (add_pos_of_nonneg_of_pos q1 (div_pos (sq_pos_of_ne_zero hne) h2)) q3) q4
          rw [hz] at hp
          exact False.elim (OrderedField.lt_irrefl 0 hp)
        | inr hr =>
          cases hr with
          | inl heq => exact heq
          | inr hgt =>
            have hp : (0 : F) < ((sq (y.u1 + y.u2) / C.C1 + sq y.u1 / C.C2) + sq y.u2 / C.C3) +
                sq y.u2 / C.C4 :=
              add_pos_of_pos_of_nonneg
                (add_pos_of_pos_of_nonneg
                  (add_pos_of_nonneg_of_pos q1 (div_pos (sq_pos_of_ne_zero (ne_of_gt hgt)) h2))
                  q3) q4
            rw [hz] at hp
            exact False.elim (OrderedField.lt_irrefl 0 hp)
      have hy2 : y.u2 = 0 := by
        cases OrderedField.lt_trichotomy y.u2 0 with
        | inl hlt =>
          have hne : y.u2 ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hlt)
          have hp : (0 : F) < ((sq (y.u1 + y.u2) / C.C1 + sq y.u1 / C.C2) + sq y.u2 / C.C3) +
              sq y.u2 / C.C4 :=
            add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg q1 q2) q3)
              (div_pos (sq_pos_of_ne_zero hne) h4)
          rw [hz] at hp
          exact False.elim (OrderedField.lt_irrefl 0 hp)
        | inr hr =>
          cases hr with
          | inl heq => exact heq
          | inr hgt =>
            have hp : (0 : F) < ((sq (y.u1 + y.u2) / C.C1 + sq y.u1 / C.C2) + sq y.u2 / C.C3) +
                sq y.u2 / C.C4 :=
              add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg q1 q2) q3)
                (div_pos (sq_pos_of_ne_zero (ne_of_gt hgt)) h4)
            rw [hz] at hp
            exact False.elim (OrderedField.lt_irrefl 0 hp)
      exact ⟨hy1, hy2⟩
    · intro h0
      unfold sq
      rw [h0.1, h0.2, add_zero, mul_zero,
          div_eq_mul_inv 0 C.C1, zero_mul,
          div_eq_mul_inv 0 C.C2, zero_mul,
          div_eq_mul_inv 0 C.C3, zero_mul,
          div_eq_mul_inv 0 C.C4, zero_mul,
          add_zero, add_zero, add_zero]
  · intro e
    refine ⟨?_, ?_, ?_⟩
    · apply m172_branch4_ext
      · show ((C.C2 * (C.C3 + C.C4)) / m172_hodgeDenom C) * e.u1 +
              ((C.C3 * C.C4) / m172_hodgeDenom C) * e.u2 =
            (((C.C2 * (C.C1 * (C.C3 + C.C4) + C.C3 * C.C4)) * e.u1 -
              (C.C2 * (C.C3 * C.C4)) * e.u2) / m172_hodgeDenom C +
             (((C.C3 * C.C4) * (C.C1 + C.C2)) * e.u2 -
              (C.C2 * (C.C3 * C.C4)) * e.u1) / m172_hodgeDenom C) / C.C1
        rw [m172_div_mul_assoc, m172_div_mul_assoc, ← m172_add_div, ← m172_add_div]
        apply Eq.symm
        apply m172_div_eq_of_mul_eq hc1Ne
        rw [m172_mul_div_assoc]
        apply Eq.symm
        apply m172_div_eq_of_mul_eq hdNe
        rw [mul_div_cancel_left _ hdNe]
        have hR : ((C.C2 * (C.C1 * (C.C3 + C.C4) + C.C3 * C.C4)) * e.u1 -
            (C.C2 * (C.C3 * C.C4)) * e.u2) +
            (((C.C3 * C.C4) * (C.C1 + C.C2)) * e.u2 -
            (C.C2 * (C.C3 * C.C4)) * e.u1) =
            C.C1 * ((C.C2 * (C.C3 + C.C4)) * e.u1 + (C.C3 * C.C4) * e.u2) := by
          rw [mul_add C.C2 (C.C1 * (C.C3 + C.C4)) (C.C3 * C.C4),
              add_mul (C.C2 * (C.C1 * (C.C3 + C.C4))) (C.C2 * (C.C3 * C.C4)) e.u1,
              mul_add (C.C3 * C.C4) C.C1 C.C2,
              add_mul ((C.C3 * C.C4) * C.C1) ((C.C3 * C.C4) * C.C2) e.u2]
          rw [sub_add_sub_comm,
              add_comm (((C.C2 * (C.C1 * (C.C3 + C.C4))) * e.u1 + (C.C2 * (C.C3 * C.C4)) * e.u1))
                       (((C.C3 * C.C4) * C.C1) * e.u2 + ((C.C3 * C.C4) * C.C2) * e.u2)]
          have hc2 : (C.C3 * C.C4) * C.C2 = C.C2 * (C.C3 * C.C4) := mul_comm _ C.C2
          rw [hc2, add_add_add_comm (((C.C3 * C.C4) * C.C1) * e.u2) ((C.C2 * (C.C3 * C.C4)) * e.u2)
                                    ((C.C2 * (C.C1 * (C.C3 + C.C4))) * e.u1)
                                    ((C.C2 * (C.C3 * C.C4)) * e.u1),
              add_sub_cancel]
          rw [add_comm (((C.C3 * C.C4) * C.C1) * e.u2) ((C.C2 * (C.C1 * (C.C3 + C.C4))) * e.u1),
              mul_add C.C1 ((C.C2 * (C.C3 + C.C4)) * e.u1) ((C.C3 * C.C4) * e.u2)]
          have p1 : (C.C2 * (C.C1 * (C.C3 + C.C4))) * e.u1 =
              C.C1 * ((C.C2 * (C.C3 + C.C4)) * e.u1) := by
            rw [← mul_assoc C.C2 C.C1 (C.C3 + C.C4), mul_comm C.C2 C.C1, mul_assoc C.C1 C.C2,
                mul_assoc C.C1 (C.C2 * (C.C3 + C.C4)) e.u1]
          have p2 : ((C.C3 * C.C4) * C.C1) * e.u2 = C.C1 * ((C.C3 * C.C4) * e.u2) := by
            rw [mul_comm (C.C3 * C.C4) C.C1, mul_assoc]
          rw [p1, p2]
        exact hR.symm
      · show (-((C.C1 * (C.C3 + C.C4) + C.C3 * C.C4) / m172_hodgeDenom C)) * e.u1 +
              ((C.C3 * C.C4) / m172_hodgeDenom C) * e.u2 =
            (-((((C.C2 * (C.C1 * (C.C3 + C.C4) + C.C3 * C.C4)) * e.u1 -
               (C.C2 * (C.C3 * C.C4)) * e.u2) / m172_hodgeDenom C))) / C.C2
        rw [m172_neg_div (C.C1 * (C.C3 + C.C4) + C.C3 * C.C4) (m172_hodgeDenom C),
            m172_div_mul_assoc, m172_div_mul_assoc, ← m172_add_div]
        apply Eq.symm
        apply m172_div_eq_of_mul_eq hc2Ne
        rw [m172_mul_div_assoc,
            m172_neg_div ((C.C2 * (C.C1 * (C.C3 + C.C4) + C.C3 * C.C4)) * e.u1 -
                          (C.C2 * (C.C3 * C.C4)) * e.u2) (m172_hodgeDenom C)]
        apply congrArg (fun z => z / m172_hodgeDenom C)
        rw [neg_sub, neg_mul (C.C1 * (C.C3 + C.C4) + C.C3 * C.C4) e.u1,
            mul_add C.C2, mul_neg C.C2,
            ← mul_assoc C.C2 (C.C1 * (C.C3 + C.C4) + C.C3 * C.C4) e.u1,
            ← mul_assoc C.C2 (C.C3 * C.C4) e.u2,
            add_comm (-(C.C2 * (C.C1 * (C.C3 + C.C4) + C.C3 * C.C4) * e.u1)),
            ← sub_eq_add_neg]
      · show (-((C.C2 * C.C4) / m172_hodgeDenom C)) * e.u1 +
              ((C.C4 * (C.C1 + C.C2)) / m172_hodgeDenom C) * e.u2 =
            ((((C.C3 * C.C4) * (C.C1 + C.C2)) * e.u2 -
              (C.C2 * (C.C3 * C.C4)) * e.u1) / m172_hodgeDenom C) / C.C3
        rw [m172_neg_div, m172_div_mul_assoc, m172_div_mul_assoc, ← m172_add_div]
        apply Eq.symm
        apply m172_div_eq_of_mul_eq hc3Ne
        rw [m172_mul_div_assoc]
        apply Eq.symm
        apply m172_div_eq_of_mul_eq hdNe
        rw [mul_div_cancel_left _ hdNe, neg_mul (C.C2 * C.C4) e.u1, mul_add C.C3,
            mul_neg C.C3, add_comm (-(_)) _, ← sub_eq_add_neg,
            ← mul_assoc C.C3 (C.C4 * (C.C1 + C.C2)) e.u2, ← mul_assoc C.C3 C.C4 (C.C1 + C.C2),
            ← mul_assoc C.C3 (C.C2 * C.C4) e.u1]
        have hc32 : C.C3 * (C.C2 * C.C4) = C.C2 * (C.C3 * C.C4) := by
          rw [← mul_assoc C.C3 C.C2 C.C4, mul_comm C.C3 C.C2, mul_assoc]
        rw [hc32]
      · show ((C.C2 * C.C3) / m172_hodgeDenom C) * e.u1 +
              (-((C.C3 * (C.C1 + C.C2)) / m172_hodgeDenom C)) * e.u2 =
            (-(((((C.C3 * C.C4) * (C.C1 + C.C2)) * e.u2 -
                (C.C2 * (C.C3 * C.C4)) * e.u1) / m172_hodgeDenom C))) / C.C4
        rw [m172_neg_div (C.C3 * (C.C1 + C.C2)) (m172_hodgeDenom C),
            m172_div_mul_assoc, m172_div_mul_assoc, ← m172_add_div]
        apply Eq.symm
        apply m172_div_eq_of_mul_eq hc4Ne
        rw [m172_mul_div_assoc,
            m172_neg_div (((C.C3 * C.C4) * (C.C1 + C.C2)) * e.u2 -
                          (C.C2 * (C.C3 * C.C4)) * e.u1) (m172_hodgeDenom C)]
        apply congrArg (fun z => z / m172_hodgeDenom C)
        rw [neg_sub, neg_mul (C.C3 * (C.C1 + C.C2)) e.u2,
            mul_add C.C4, mul_neg C.C4, ← sub_eq_add_neg,
            ← mul_assoc C.C4 (C.C2 * C.C3) e.u1, ← mul_assoc C.C4 (C.C3 * (C.C1 + C.C2)) e.u2]
        have p1 : C.C4 * (C.C2 * C.C3) = C.C2 * (C.C3 * C.C4) := by
          rw [mul_comm C.C4 (C.C2 * C.C3), mul_assoc C.C2 C.C3 C.C4]
        have p2 : C.C4 * (C.C3 * (C.C1 + C.C2)) = (C.C3 * C.C4) * (C.C1 + C.C2) := by
          rw [← mul_assoc C.C4 C.C3, mul_comm C.C4 C.C3]
        rw [p1, p2]
    · have hB_lin : m172_cycleB (m172_applyW (m172_wIrr C) e) =
          { u1 := (m172_cycleB (m172_wIrr C).col1).u1 * e.u1 +
                  (m172_cycleB (m172_wIrr C).col2).u1 * e.u2
            u2 := (m172_cycleB (m172_wIrr C).col1).u2 * e.u1 +
                  (m172_cycleB (m172_wIrr C).col2).u2 * e.u2 } := by
        unfold m172_cycleB m172_applyW
        apply m172_vec2_ext
        · show (_ * e.u1 + _ * e.u2) - (_ * e.u1 + _ * e.u2) = _
          rw [sub_eq_add_neg, neg_add, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg,
              ← sub_mul, ← sub_mul]
        · show ((_ * e.u1 + _ * e.u2) + (_ * e.u1 + _ * e.u2)) - (_ * e.u1 + _ * e.u2) = _
          rw [add_add_add_comm, ← add_mul, ← add_mul, sub_eq_add_neg, neg_add,
              add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_mul, ← sub_mul]
      rw [hB_lin, hCols.1, hCols.2.1]
      apply m172_vec2_ext
      · show (1 : F) * e.u1 + 0 * e.u2 = e.u1
        rw [one_mul, zero_mul, add_zero]
      · show (0 : F) * e.u1 + 1 * e.u2 = e.u2
        rw [zero_mul, one_mul, zero_add]
    · have hDC_lin : m172_cutsetD (m172_mulCap4 C (m172_applyW (m172_wIrr C) e)) =
          { u1 := (m172_cutsetD (m172_mulCap4 C (m172_wIrr C).col1)).u1 * e.u1 +
                  (m172_cutsetD (m172_mulCap4 C (m172_wIrr C).col2)).u1 * e.u2
            u2 := (m172_cutsetD (m172_mulCap4 C (m172_wIrr C).col1)).u2 * e.u1 +
                  (m172_cutsetD (m172_mulCap4 C (m172_wIrr C).col2)).u2 * e.u2 } := by
        unfold m172_cutsetD m172_mulCap4 m172_applyW
        apply m172_vec2_ext
        · show ((C.C1 * (_ * e.u1 + _ * e.u2) + C.C2 * (_ * e.u1 + _ * e.u2)) -
                C.C3 * (_ * e.u1 + _ * e.u2)) = _
          rw [mul_add C.C1, mul_add C.C2, mul_add C.C3,
              ← mul_assoc C.C1, ← mul_assoc C.C1, ← mul_assoc C.C2, ← mul_assoc C.C2,
              ← mul_assoc C.C3, ← mul_assoc C.C3,
              add_add_add_comm, ← add_mul, ← add_mul,
              sub_eq_add_neg, neg_add, add_add_add_comm,
              ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_mul, ← sub_mul]
        · show C.C3 * (_ * e.u1 + _ * e.u2) + C.C4 * (_ * e.u1 + _ * e.u2) = _
          rw [mul_add C.C3, mul_add C.C4,
              ← mul_assoc C.C3, ← mul_assoc C.C3, ← mul_assoc C.C4, ← mul_assoc C.C4,
              add_add_add_comm, ← add_mul, ← add_mul]
      rw [hDC_lin, hCols.2.2.1, hCols.2.2.2]
      apply m172_vec2_ext
      · show (0 : F) * e.u1 + 0 * e.u2 = 0
        rw [zero_mul, zero_mul, add_zero]
      · show (0 : F) * e.u1 + 0 * e.u2 = 0
        rw [zero_mul, zero_mul, add_zero]

/-- **Theorem 2 (`m172_cutset_spd_and_spurious_faraday_acceleration_iff`)**:
    From raw 2-jet Faraday loop law (`a = D^T ddpsi + W a_ext` with `B W = I_2`) and raw nodal
    KCL (`D (C a + i_nl) = 0`), the equations of motion decompose into
    `D C D^T ddpsi + (D C W) a_ext + D i_nl = 0`, where the spurious inertial Faraday drive
    `(D C W) a_ext` vanishes for all `a_ext ∈ F^2` **if and only if** `W = W_irr`. -/
theorem m172_cutset_spd_and_spurious_faraday_acceleration_iff
    {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F)
    (h1 : (0 : F) < C.C1) (h2 : (0 : F) < C.C2)
    (h3 : (0 : F) < C.C3) (h4 : (0 : F) < C.C4)
    (W : m172_GaugeMat4x2 F)
    (hBW1 : m172_cycleB W.col1 = { u1 := 1, u2 := 0 })
    (hBW2 : m172_cycleB W.col2 = { u1 := 0, u2 := 1 }) :
    (∀ ddpsi a_ext : m172_Vec2 F, ∀ i_nl : m172_Branch4 F,
      m172_cutsetD (m172_add4 (m172_mulCap4 C
        (m172_add4 (m172_coboundaryDT ddpsi) (m172_applyW W a_ext))) i_nl) =
      { u1 := ((m172_cutsetD (m172_mulCap4 C (m172_coboundaryDT ddpsi))).u1 +
               (m172_cutsetD (m172_mulCap4 C (m172_applyW W a_ext))).u1) +
              (m172_cutsetD i_nl).u1
        u2 := ((m172_cutsetD (m172_mulCap4 C (m172_coboundaryDT ddpsi))).u2 +
               (m172_cutsetD (m172_mulCap4 C (m172_applyW W a_ext))).u2) +
              (m172_cutsetD i_nl).u2 }) ∧
    ((∀ a_ext : m172_Vec2 F,
        m172_cutsetD (m172_mulCap4 C (m172_applyW W a_ext)) = { u1 := 0, u2 := 0 }) ↔
      W = m172_wIrr C) := by
  have hColsIrr := m172_wIrr_col_props C h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · intro ddpsi a_ext i_nl
    unfold m172_cutsetD m172_add4 m172_mulCap4
    apply m172_vec2_ext
    · show (((C.C1 * (_ + _) + _) + (C.C2 * (_ + _) + _)) - (C.C3 * (_ + _) + _)) = _
      rw [mul_add C.C1, mul_add C.C2, mul_add C.C3]
      have lin : ∀ a1 b1 n1 a2 b2 n2 a3 b3 n3 : F,
          (((a1 + b1) + n1) + ((a2 + b2) + n2)) - ((a3 + b3) + n3) =
          (((a1 + a2) - a3) + ((b1 + b2) - b3)) + ((n1 + n2) - n3) := by
        intro a1 b1 n1 a2 b2 n2 a3 b3 n3
        rw [add_add_add_comm (a1 + b1) n1 (a2 + b2) n2,
            add_add_add_comm a1 b1 a2 b2,
            ← sub_add_sub_comm ((a1 + a2) + (b1 + b2)) (a3 + b3) (n1 + n2) n3,
            ← sub_add_sub_comm (a1 + a2) a3 (b1 + b2) b3]
      exact lin _ _ _ _ _ _ _ _ _
    · show (C.C3 * (_ + _) + _) + (C.C4 * (_ + _) + _) = _
      rw [mul_add C.C3, mul_add C.C4,
          add_add_add_comm (C.C3 * _ + C.C3 * _) _ (C.C4 * _ + C.C4 * _) _,
          add_add_add_comm (C.C3 * _) (C.C3 * _) (C.C4 * _) (C.C4 * _)]
  · constructor
    · intro hZero
      have hDC1 : m172_cutsetD (m172_mulCap4 C W.col1) = { u1 := 0, u2 := 0 } := by
        have he1 := hZero { u1 := 1, u2 := 0 }
        have hcol1 : m172_applyW W { u1 := 1, u2 := 0 } = W.col1 := by
          unfold m172_applyW
          apply m172_branch4_ext
          · show W.col1.x1 * 1 + W.col2.x1 * 0 = W.col1.x1
            rw [mul_one, mul_zero, add_zero]
          · show W.col1.x2 * 1 + W.col2.x2 * 0 = W.col1.x2
            rw [mul_one, mul_zero, add_zero]
          · show W.col1.x3 * 1 + W.col2.x3 * 0 = W.col1.x3
            rw [mul_one, mul_zero, add_zero]
          · show W.col1.x4 * 1 + W.col2.x4 * 0 = W.col1.x4
            rw [mul_one, mul_zero, add_zero]
        rw [hcol1] at he1
        exact he1
      have hDC2 : m172_cutsetD (m172_mulCap4 C W.col2) = { u1 := 0, u2 := 0 } := by
        have he2 := hZero { u1 := 0, u2 := 1 }
        have hcol2 : m172_applyW W { u1 := 0, u2 := 1 } = W.col2 := by
          unfold m172_applyW
          apply m172_branch4_ext
          · show W.col1.x1 * 0 + W.col2.x1 * 1 = W.col2.x1
            rw [mul_zero, mul_one, zero_add]
          · show W.col1.x2 * 0 + W.col2.x2 * 1 = W.col2.x2
            rw [mul_zero, mul_one, zero_add]
          · show W.col1.x3 * 0 + W.col2.x3 * 1 = W.col2.x3
            rw [mul_zero, mul_one, zero_add]
          · show W.col1.x4 * 0 + W.col2.x4 * 1 = W.col2.x4
            rw [mul_zero, mul_one, zero_add]
        rw [hcol2] at he2
        exact he2
      have hSubD : ∀ a b : m172_Branch4 F,
          m172_cutsetD (m172_mulCap4 C (m172_sub4 a b)) =
          { u1 := (m172_cutsetD (m172_mulCap4 C a)).u1 - (m172_cutsetD (m172_mulCap4 C b)).u1
            u2 := (m172_cutsetD (m172_mulCap4 C a)).u2 - (m172_cutsetD (m172_mulCap4 C b)).u2 } := by
        intro a b
        apply m172_vec2_ext
        · show ((C.C1 * (a.x1 - b.x1) + C.C2 * (a.x2 - b.x2)) - C.C3 * (a.x3 - b.x3)) =
              ((C.C1 * a.x1 + C.C2 * a.x2) - C.C3 * a.x3) -
              ((C.C1 * b.x1 + C.C2 * b.x2) - C.C3 * b.x3)
          rw [mul_sub, mul_sub, mul_sub, sub_add_sub_comm]
          exact m172_sub_sub_sub_comm _ _ _ _
        · show C.C3 * (a.x3 - b.x3) + C.C4 * (a.x4 - b.x4) =
              (C.C3 * a.x3 + C.C4 * a.x4) - (C.C3 * b.x3 + C.C4 * b.x4)
          rw [mul_sub, mul_sub, sub_add_sub_comm]
      have hSubB : ∀ a b : m172_Branch4 F,
          m172_cycleB (m172_sub4 a b) =
          { u1 := (m172_cycleB a).u1 - (m172_cycleB b).u1
            u2 := (m172_cycleB a).u2 - (m172_cycleB b).u2 } := by
        intro a b
        apply m172_vec2_ext
        · exact m172_sub_sub_sub_comm a.x1 b.x1 a.x2 b.x2
        · show ((a.x1 - b.x1) + (a.x3 - b.x3)) - (a.x4 - b.x4) =
              ((a.x1 + a.x3) - a.x4) - ((b.x1 + b.x3) - b.x4)
          rw [sub_add_sub_comm a.x1 b.x1 a.x3 b.x3]
          exact m172_sub_sub_sub_comm _ _ _ _
      apply m172_gauge4x2_ext
      · let d1 := m172_sub4 W.col1 (m172_wIrr C).col1
        have hBd1 : m172_cycleB d1 = { u1 := 0, u2 := 0 } := by
          rw [hSubB, hBW1, hColsIrr.1]
          apply m172_vec2_ext <;> exact sub_self _
        have hIm1 := m172_ker_cycleB_eq_im_coboundaryDT d1 hBd1
        have hDCd1 : m172_cutsetD (m172_mulCap4 C d1) = { u1 := 0, u2 := 0 } := by
          rw [hSubD, hDC1, hColsIrr.2.2.1]
          apply m172_vec2_ext <;> exact sub_self _
        rw [hIm1] at hDCd1
        have hu0 := m172_cutsetCap_injective C h1 h2 h3 h4 _ hDCd1
        have hd1_zero : d1 = { x1 := 0, x2 := 0, x3 := 0, x4 := 0 } := by
          rw [hIm1, hu0]
          unfold m172_coboundaryDT
          apply m172_branch4_ext
          · exact rfl
          · exact rfl
          · exact sub_self 0
          · exact rfl
        apply m172_branch4_ext
        · exact sub_eq_zero_iff.mp (congrArg m172_Branch4.x1 hd1_zero)
        · exact sub_eq_zero_iff.mp (congrArg m172_Branch4.x2 hd1_zero)
        · exact sub_eq_zero_iff.mp (congrArg m172_Branch4.x3 hd1_zero)
        · exact sub_eq_zero_iff.mp (congrArg m172_Branch4.x4 hd1_zero)
      · let d2 := m172_sub4 W.col2 (m172_wIrr C).col2
        have hBd2 : m172_cycleB d2 = { u1 := 0, u2 := 0 } := by
          rw [hSubB, hBW2, hColsIrr.2.1]
          apply m172_vec2_ext <;> exact sub_self _
        have hIm2 := m172_ker_cycleB_eq_im_coboundaryDT d2 hBd2
        have hDCd2 : m172_cutsetD (m172_mulCap4 C d2) = { u1 := 0, u2 := 0 } := by
          rw [hSubD, hDC2, hColsIrr.2.2.2]
          apply m172_vec2_ext <;> exact sub_self _
        rw [hIm2] at hDCd2
        have hu0 := m172_cutsetCap_injective C h1 h2 h3 h4 _ hDCd2
        have hd2_zero : d2 = { x1 := 0, x2 := 0, x3 := 0, x4 := 0 } := by
          rw [hIm2, hu0]
          unfold m172_coboundaryDT
          apply m172_branch4_ext
          · exact rfl
          · exact rfl
          · exact sub_self 0
          · exact rfl
        apply m172_branch4_ext
        · exact sub_eq_zero_iff.mp (congrArg m172_Branch4.x1 hd2_zero)
        · exact sub_eq_zero_iff.mp (congrArg m172_Branch4.x2 hd2_zero)
        · exact sub_eq_zero_iff.mp (congrArg m172_Branch4.x3 hd2_zero)
        · exact sub_eq_zero_iff.mp (congrArg m172_Branch4.x4 hd2_zero)
    · intro hEq a_ext
      rw [hEq]
      exact ((m172_loop_elastance_spd_and_hodge_right_inverse C h1 h2 h3 h4).2.2 a_ext).2.2

/-- **Theorem 3 (`m172_pythagorean_kinetic_decoupling_and_thomson_minimum_emf`)**:
    Capacitive-Hodge Pythagorean Electrostatic Kinetic Decoupling & Strict Thomson Minimum-EMF
    Principle (both on arbitrary finite `CircuitGraph V E` and on the 2-loop 4-branch mesh):
    every Faraday-admissible branch voltage `v` obeying `B v = v_ext` splits `C`-orthogonally
    as `v = D^T dpsi + W_irr v_ext` with **zero** gyroscopic `dpsi · v_ext` cross-term:
    `v^T C v = dpsi^T (D C D^T) dpsi + (W_irr v_ext)^T C (W_irr v_ext)`,
    uniquely minimizing capacitive EMF kinetic energy at `v = W_irr v_ext`. -/
theorem m172_pythagorean_kinetic_decoupling_and_thomson_minimum_emf
    {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F)
    (h1 : (0 : F) < C.C1) (h2 : (0 : F) < C.C2)
    (h3 : (0 : F) < C.C3) (h4 : (0 : F) < C.C4) :
    (∀ {V E : Nat} (G : CircuitGraph V E) (cap v_irr : Fin E → F) (psi : Fin V → F),
      (∀ w : Fin V, divergence G (fun e => cap e * v_irr e) w = 0) →
      dot (coboundary G psi) (fun e => cap e * v_irr e) = 0) ∧
    (∀ (dpsi v_ext : m172_Vec2 F),
      m172_twoCapEnergy4 C (m172_add4 (m172_coboundaryDT dpsi) (m172_applyW (m172_wIrr C) v_ext)) =
        m172_cutsetCapQuad C dpsi +
        m172_twoCapEnergy4 C (m172_applyW (m172_wIrr C) v_ext)) ∧
    (∀ (v : m172_Branch4 F) (v_ext : m172_Vec2 F),
      m172_cycleB v = v_ext →
      m172_twoCapEnergy4 C (m172_applyW (m172_wIrr C) v_ext) ≤ m172_twoCapEnergy4 C v ∧
      (m172_twoCapEnergy4 C v = m172_twoCapEnergy4 C (m172_applyW (m172_wIrr C) v_ext) ↔
        v = m172_applyW (m172_wIrr C) v_ext)) := by
  have hMain := m172_loop_elastance_spd_and_hodge_right_inverse C h1 h2 h3 h4
  have hQuadExpand : ∀ a b : m172_Branch4 F,
      m172_twoCapEnergy4 C (m172_add4 a b) =
        (m172_twoCapEnergy4 C a + m172_twoCapEnergy4 C b) +
        2 * m172_capInner4 C a b := by
    intro a b
    unfold m172_twoCapEnergy4 m172_add4 m172_capInner4
    have e1 : C.C1 * sq (a.x1 + b.x1) =
        (C.C1 * sq a.x1 + C.C1 * sq b.x1) + 2 * (C.C1 * (a.x1 * b.x1)) := by
      rw [m172_sq_add, mul_add, mul_add, ← mul_assoc C.C1 2, mul_comm C.C1 2, mul_assoc]
    have e2 : C.C2 * sq (a.x2 + b.x2) =
        (C.C2 * sq a.x2 + C.C2 * sq b.x2) + 2 * (C.C2 * (a.x2 * b.x2)) := by
      rw [m172_sq_add, mul_add, mul_add, ← mul_assoc C.C2 2, mul_comm C.C2 2, mul_assoc]
    have e3 : C.C3 * sq (a.x3 + b.x3) =
        (C.C3 * sq a.x3 + C.C3 * sq b.x3) + 2 * (C.C3 * (a.x3 * b.x3)) := by
      rw [m172_sq_add, mul_add, mul_add, ← mul_assoc C.C3 2, mul_comm C.C3 2, mul_assoc]
    have e4 : C.C4 * sq (a.x4 + b.x4) =
        (C.C4 * sq a.x4 + C.C4 * sq b.x4) + 2 * (C.C4 * (a.x4 * b.x4)) := by
      rw [m172_sq_add, mul_add, mul_add, ← mul_assoc C.C4 2, mul_comm C.C4 2, mul_assoc]
    show ((C.C1 * sq (a.x1 + b.x1) + C.C2 * sq (a.x2 + b.x2)) + C.C3 * sq (a.x3 + b.x3)) +
          C.C4 * sq (a.x4 + b.x4) = _
    rw [e1, e2, e3, e4]
    rw [add_add_add_comm (C.C1 * sq a.x1 + C.C1 * sq b.x1),
        add_add_add_comm (C.C1 * sq a.x1) (C.C1 * sq b.x1) (C.C2 * sq a.x2) (C.C2 * sq b.x2),
        ← mul_add (2 : F) (C.C1 * (a.x1 * b.x1)) (C.C2 * (a.x2 * b.x2))]
    rw [add_add_add_comm ((C.C1 * sq a.x1 + C.C2 * sq a.x2) + (C.C1 * sq b.x1 + C.C2 * sq b.x2)),
        add_add_add_comm (C.C1 * sq a.x1 + C.C2 * sq a.x2) (C.C1 * sq b.x1 + C.C2 * sq b.x2)
                         (C.C3 * sq a.x3) (C.C3 * sq b.x3),
        ← mul_add (2 : F) _ (C.C3 * (a.x3 * b.x3))]
    rw [add_add_add_comm (((C.C1 * sq a.x1 + C.C2 * sq a.x2) + C.C3 * sq a.x3) +
                          ((C.C1 * sq b.x1 + C.C2 * sq b.x2) + C.C3 * sq b.x3)),
        add_add_add_comm ((C.C1 * sq a.x1 + C.C2 * sq a.x2) + C.C3 * sq a.x3)
                         ((C.C1 * sq b.x1 + C.C2 * sq b.x2) + C.C3 * sq b.x3)
                         (C.C4 * sq a.x4) (C.C4 * sq b.x4),
        ← mul_add (2 : F) _ (C.C4 * (a.x4 * b.x4))]
  have hPyth : ∀ (dpsi v_ext : m172_Vec2 F),
      m172_twoCapEnergy4 C (m172_add4 (m172_coboundaryDT dpsi) (m172_applyW (m172_wIrr C) v_ext)) =
        m172_cutsetCapQuad C dpsi +
        m172_twoCapEnergy4 C (m172_applyW (m172_wIrr C) v_ext) := by
    intro dpsi v_ext
    rw [hQuadExpand, m172_cutsetCapQuad_eq_inner, m172_capInner4_coboundary_left,
        (hMain.2.2 v_ext).2.2]
    show (_ + _) + 2 * (dpsi.u1 * 0 + dpsi.u2 * 0) = _
    rw [mul_zero, mul_zero, add_zero, mul_zero, add_zero]
  refine ⟨?_, hPyth, ?_⟩
  · intro V E G cap v_irr psi hDiv
    rw [discrete_green_gauss G psi (fun e => cap e * v_irr e)]
    exact dot_zero_right psi _ hDiv
  · intro v v_ext hBv
    let wv := m172_applyW (m172_wIrr C) v_ext
    let dv := m172_sub4 v wv
    have hBdv : m172_cycleB dv = { u1 := 0, u2 := 0 } := by
      have hBwv : m172_cycleB wv = v_ext := (hMain.2.2 v_ext).2.1
      apply m172_vec2_ext
      · show (v.x1 - wv.x1) - (v.x2 - wv.x2) = 0
        have hEq1 : v.x1 - v.x2 = wv.x1 - wv.x2 :=
          (congrArg m172_Vec2.u1 hBv).trans (congrArg m172_Vec2.u1 hBwv).symm
        rw [m172_sub_sub_sub_comm, hEq1, sub_self]
      · show ((v.x1 - wv.x1) + (v.x3 - wv.x3)) - (v.x4 - wv.x4) = 0
        have hEq2 : (v.x1 + v.x3) - v.x4 = (wv.x1 + wv.x3) - wv.x4 :=
          (congrArg m172_Vec2.u2 hBv).trans (congrArg m172_Vec2.u2 hBwv).symm
        rw [sub_add_sub_comm v.x1 wv.x1 v.x3 wv.x3, m172_sub_sub_sub_comm, hEq2, sub_self]
    let dpsi : m172_Vec2 F := { u1 := dv.x1, u2 := dv.x1 + dv.x3 }
    have hdv_eq : dv = m172_coboundaryDT dpsi := m172_ker_cycleB_eq_im_coboundaryDT dv hBdv
    have hv_decomp : v = m172_add4 (m172_coboundaryDT dpsi) wv := by
      rw [← hdv_eq]
      apply m172_branch4_ext <;> exact (sub_add_cancel _ _).symm
    have hEv : m172_twoCapEnergy4 C v =
        m172_cutsetCapQuad C dpsi + m172_twoCapEnergy4 C (m172_applyW (m172_wIrr C) v_ext) := by
      rw [hv_decomp]
      exact hPyth dpsi v_ext
    have hSpd := m172_cutsetCap_spd C h1 h2 h3 h4 dpsi
    refine ⟨?_, ?_⟩
    · apply hyst_sub_nonneg_iff.mp
      rw [hEv, add_sub_cancel]
      exact hSpd.1
    · constructor
      · intro hEqE
        have hCut0 : m172_cutsetCapQuad C dpsi = 0 := by
          apply add_right_cancel (c := m172_twoCapEnergy4 C wv)
          rw [zero_add, ← hEv, hEqE]
        have hu0 := hSpd.2.mp hCut0
        rw [hv_decomp]
        have hdt0 : m172_coboundaryDT dpsi = { x1 := 0, x2 := 0, x3 := 0, x4 := 0 } := by
          unfold m172_coboundaryDT
          rw [hu0.1, hu0.2, sub_self]
        rw [hdt0]
        apply m172_branch4_ext <;> exact zero_add _
      · intro hvEq
        rw [hvEq]

/-- **Theorem 4 (`m172_opened_branch_divider_equals_nonlinear_irrotational_gauge`)**:
    Algebraic Proof of Opened-Conduction Capacitive-Divider Equivalence: when all nonlinear and
    inductive conduction paths are opened (`i_nl = 0`), a branch acceleration / voltage vector
    `a_open ∈ F^4` satisfies raw nodal KCL `D(C a_open) = 0` and raw Faraday loop EMF
    `B a_open = a_ext` **if and only if** `a_open = W_irr a_ext`. -/
theorem m172_opened_branch_divider_equals_nonlinear_irrotational_gauge
    {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F)
    (h1 : (0 : F) < C.C1) (h2 : (0 : F) < C.C2)
    (h3 : (0 : F) < C.C3) (h4 : (0 : F) < C.C4)
    (a_open : m172_Branch4 F) (a_ext : m172_Vec2 F) :
    (m172_cycleB a_open = a_ext ∧
     m172_cutsetD (m172_mulCap4 C a_open) = { u1 := 0, u2 := 0 }) ↔
      a_open = m172_applyW (m172_wIrr C) a_ext := by
  have hMain := m172_loop_elastance_spd_and_hodge_right_inverse C h1 h2 h3 h4
  constructor
  · intro hBoth
    let wv := m172_applyW (m172_wIrr C) a_ext
    let dv := m172_sub4 a_open wv
    have hBdv : m172_cycleB dv = { u1 := 0, u2 := 0 } := by
      have hBwv : m172_cycleB wv = a_ext := (hMain.2.2 a_ext).2.1
      apply m172_vec2_ext
      · have hEq1 : a_open.x1 - a_open.x2 = wv.x1 - wv.x2 :=
          (congrArg m172_Vec2.u1 hBoth.1).trans (congrArg m172_Vec2.u1 hBwv).symm
        show (a_open.x1 - wv.x1) - (a_open.x2 - wv.x2) = 0
        rw [m172_sub_sub_sub_comm, hEq1, sub_self]
      · have hEq2 : (a_open.x1 + a_open.x3) - a_open.x4 = (wv.x1 + wv.x3) - wv.x4 :=
          (congrArg m172_Vec2.u2 hBoth.1).trans (congrArg m172_Vec2.u2 hBwv).symm
        show ((a_open.x1 - wv.x1) + (a_open.x3 - wv.x3)) - (a_open.x4 - wv.x4) = 0
        rw [sub_add_sub_comm a_open.x1 wv.x1 a_open.x3 wv.x3, m172_sub_sub_sub_comm, hEq2, sub_self]
    let dpsi : m172_Vec2 F := { u1 := dv.x1, u2 := dv.x1 + dv.x3 }
    have hdv_eq : dv = m172_coboundaryDT dpsi := m172_ker_cycleB_eq_im_coboundaryDT dv hBdv
    have hDC_dv : m172_cutsetD (m172_mulCap4 C (m172_coboundaryDT dpsi)) = { u1 := 0, u2 := 0 } := by
      rw [← hdv_eq]
      have hDCwv := (hMain.2.2 a_ext).2.2
      apply m172_vec2_ext
      · have ha1 : ((C.C1 * a_open.x1 + C.C2 * a_open.x2) - C.C3 * a_open.x3) = 0 :=
          congrArg m172_Vec2.u1 hBoth.2
        have hw1 : ((C.C1 * wv.x1 + C.C2 * wv.x2) - C.C3 * wv.x3) = 0 :=
          congrArg m172_Vec2.u1 hDCwv
        show ((C.C1 * (a_open.x1 - wv.x1) + C.C2 * (a_open.x2 - wv.x2)) -
              C.C3 * (a_open.x3 - wv.x3)) = 0
        rw [mul_sub, mul_sub, mul_sub, sub_add_sub_comm, m172_sub_sub_sub_comm, ha1, hw1, sub_self]
      · have ha2 : C.C3 * a_open.x3 + C.C4 * a_open.x4 = 0 := congrArg m172_Vec2.u2 hBoth.2
        have hw2 : C.C3 * wv.x3 + C.C4 * wv.x4 = 0 := congrArg m172_Vec2.u2 hDCwv
        show C.C3 * (a_open.x3 - wv.x3) + C.C4 * (a_open.x4 - wv.x4) = 0
        rw [mul_sub, mul_sub, sub_add_sub_comm, ha2, hw2, sub_self]
    have hu0 := m172_cutsetCap_injective C h1 h2 h3 h4 dpsi hDC_dv
    have hdv0 : dv = { x1 := 0, x2 := 0, x3 := 0, x4 := 0 } := by
      rw [hdv_eq, hu0]
      unfold m172_coboundaryDT
      apply m172_branch4_ext
      · exact rfl
      · exact rfl
      · exact sub_self 0
      · exact rfl
    apply m172_branch4_ext
    · exact sub_eq_zero_iff.mp (congrArg m172_Branch4.x1 hdv0)
    · exact sub_eq_zero_iff.mp (congrArg m172_Branch4.x2 hdv0)
    · exact sub_eq_zero_iff.mp (congrArg m172_Branch4.x3 hdv0)
    · exact sub_eq_zero_iff.mp (congrArg m172_Branch4.x4 hdv0)
  · intro hEq
    rw [hEq]
    exact ⟨(hMain.2.2 a_ext).2.1, (hMain.2.2 a_ext).2.2⟩

/-- **Theorem 5 (`m172_nonlocal_multiloop_crosstalk_and_single_loop_formula_failure`)**:
    Non-Local Multi-Loop Capacitive Crosstalk & Failure of Both Chord Gauge and Single-Loop
    `C2 / (C1 + C2)` Gauge: for every `C1, C2, C3, C4 > 0`,
    1. Driving Loop 1 alone induces strictly non-zero opposite-sign irrotational weights on
       remote Loop-2 branches `e3` (`< 0`) and `e4` (`> 0`);
    2. Naive chord allocation `W_chord` injects strictly negative spurious inertial current
       `-C2 < 0` at Node 1;
    3. Naive single-loop allocation `(C2/(C1+C2), -C1/(C1+C2), 0, 0)` violates Loop-2 Faraday
       fluxoid neutrality, and *every* Faraday-valid gauge `w` assigning `w1 = C2 / (C1 + C2)`
       strictly violates irrotationality because
       `C2 / (C1 + C2) - (W_irr)_{1,1} = (C2 * C3 * C4) / ((C1 + C2) * Δ_C) > 0`. -/
theorem m172_nonlocal_multiloop_crosstalk_and_single_loop_formula_failure
    {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F)
    (h1 : (0 : F) < C.C1) (h2 : (0 : F) < C.C2)
    (h3 : (0 : F) < C.C3) (h4 : (0 : F) < C.C4) :
    (m172_wIrr C).col1.x3 < 0 ∧
    (0 : F) < (m172_wIrr C).col1.x4 ∧
    (m172_cutsetD (m172_mulCap4 C (m172_wChord (F := F)).col1)).u1 = -(C.C2) ∧
    (m172_cycleB { x1 := C.C2 / (C.C1 + C.C2)
                   x2 := -(C.C1 / (C.C1 + C.C2))
                   x3 := 0
                   x4 := 0 }).u2 = C.C2 / (C.C1 + C.C2) ∧
    C.C2 / (C.C1 + C.C2) - (m172_wIrr C).col1.x1 =
      (C.C2 * (C.C3 * C.C4)) / ((C.C1 + C.C2) * m172_hodgeDenom C) ∧
    (0 : F) < C.C2 / (C.C1 + C.C2) - (m172_wIrr C).col1.x1 := by
  have hdPos : (0 : F) < m172_hodgeDenom C := m172_hodgeDenom_pos C h1 h2 h3 h4
  have h12Pos : (0 : F) < C.C1 + C.C2 := add_pos h1 h2
  have hdNe : m172_hodgeDenom C ≠ 0 := ne_of_gt hdPos
  have h12Ne : C.C1 + C.C2 ≠ 0 := ne_of_gt h12Pos
  have hDiff : C.C2 / (C.C1 + C.C2) - (m172_wIrr C).col1.x1 =
      (C.C2 * (C.C3 * C.C4)) / ((C.C1 + C.C2) * m172_hodgeDenom C) := by
    show C.C2 / (C.C1 + C.C2) - (C.C2 * (C.C3 + C.C4)) / m172_hodgeDenom C = _
    apply Eq.symm
    apply m172_div_eq_of_mul_eq (mul_ne_zero h12Ne hdNe)
    rw [mul_sub]
    have p1 : ((C.C1 + C.C2) * m172_hodgeDenom C) * (C.C2 / (C.C1 + C.C2)) =
        C.C2 * m172_hodgeDenom C := by
      rw [mul_comm (C.C1 + C.C2) (m172_hodgeDenom C), mul_assoc,
          mul_div_cancel_left C.C2 h12Ne, mul_comm]
    have p2 : ((C.C1 + C.C2) * m172_hodgeDenom C) *
        ((C.C2 * (C.C3 + C.C4)) / m172_hodgeDenom C) =
        C.C2 * ((C.C1 + C.C2) * (C.C3 + C.C4)) := by
      rw [mul_assoc, mul_div_cancel_left _ hdNe,
          ← mul_assoc (C.C1 + C.C2) C.C2 (C.C3 + C.C4), mul_comm (C.C1 + C.C2) C.C2, mul_assoc]
    rw [p1, p2, ← mul_sub]
    unfold m172_hodgeDenom
    rw [add_comm ((C.C1 + C.C2) * (C.C3 + C.C4)) (C.C3 * C.C4), add_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_, hDiff, ?_⟩
  · show -((C.C2 * C.C4) / m172_hodgeDenom C) < 0
    have hp : (0 : F) < (C.C2 * C.C4) / m172_hodgeDenom C :=
      div_pos (OrderedField.mul_pos h2 h4) hdPos
    have hlt := OrderedField.add_lt_add_left hp (-((C.C2 * C.C4) / m172_hodgeDenom C))
    rw [add_zero, neg_add_cancel] at hlt
    exact hlt
  · exact div_pos (OrderedField.mul_pos h2 h3) hdPos
  · show ((C.C1 * 0 + C.C2 * (-1)) - C.C3 * 0) = -(C.C2)
    rw [mul_zero, zero_add, mul_neg, mul_one, mul_zero, sub_zero]
  · show (C.C2 / (C.C1 + C.C2) + 0) - 0 = C.C2 / (C.C1 + C.C2)
    rw [add_zero, sub_zero]
  · rw [hDiff]
    exact div_pos (OrderedField.mul_pos h2 (OrderedField.mul_pos h3 h4))
      (OrderedField.mul_pos h12Pos hdPos)

-- ============================================================================
-- PUBLIC THEOREMS 6–13: CHEBYSHEV HARMONIC TRICHOTOMY & Z_3 RESUMMATION
-- ============================================================================

/-- **Theorem 6 (`m172_chebyshev_passive_arm_alternating_signs`)**:
    Exact Degree-4 Chebyshev Polynomial Basis Identities & Strict Harmonic Sign Alternation
    of Any Passive 2-Element Series Arm (`W > 0, κ > 0`):
    `α_1(W, κ) < 0`, `α_2(W, κ) > 0`, `α_3(W, κ) < 0`, `α_4(W, κ) > 0`, with exact monomial
    to Chebyshev basis conversions `2 x^2 = T_2 + 1`, `4 x^3 = T_3 + 3 T_1`, and
    `8 x^4 = T_4 + 4 T_2 + 3`. -/
theorem m172_chebyshev_passive_arm_alternating_signs
    {F : Type u} [OrderedField F]
    {W kappa : F} (hW : (0 : F) < W) (hk : (0 : F) < kappa) :
    m172_chebAlpha1 W kappa < 0 ∧
    (0 : F) < m172_chebAlpha2 W kappa ∧
    m172_chebAlpha3 W kappa < 0 ∧
    (0 : F) < m172_chebAlpha4 W kappa ∧
    (∀ x : F,
      2 * sq x = m172_chebT2 x + 1 ∧
      4 * (x * sq x) = m172_chebT3 x + 3 * m172_chebT1 x ∧
      m172_natF 8 * sq (sq x) = (m172_chebT4 x + 4 * m172_chebT2 x) + 3) := by
  have hkNe : kappa ≠ 0 := ne_of_gt hk
  have hk2Pos : (0 : F) < sq kappa := sq_pos_of_ne_zero hkNe
  have hk4Pos : (0 : F) < sq (sq kappa) := sq_pos_of_ne_zero (ne_of_gt hk2Pos)
  have hneg_of_pos : ∀ {z : F}, (0 : F) < z → -z < 0 := by
    intro z hz
    have hlt := OrderedField.add_lt_add_left hz (-z)
    rw [add_zero, neg_add_cancel] at hlt
    exact hlt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold m172_chebAlpha1
    apply hneg_of_pos
    exact div_pos (OrderedField.mul_pos hW
      (OrderedField.mul_pos hk (add_pos (m172_natF_succ_pos 31)
        (OrderedField.mul_pos three_pos hk2Pos)))) (m172_natF_succ_pos 63)
  · unfold m172_chebAlpha2
    exact div_pos (OrderedField.mul_pos hW
      (OrderedField.mul_pos hk2Pos (add_pos (m172_natF_succ_pos 15)
        (OrderedField.mul_pos (m172_natF_succ_pos 4) hk2Pos)))) (m172_natF_succ_pos 255)
  · unfold m172_chebAlpha3
    apply hneg_of_pos
    exact div_pos (OrderedField.mul_pos hW (OrderedField.mul_pos hk hk2Pos))
      (m172_natF_succ_pos 63)
  · unfold m172_chebAlpha4
    exact div_pos (OrderedField.mul_pos hW
      (OrderedField.mul_pos (m172_natF_succ_pos 4) hk4Pos)) (m172_natF_succ_pos 1023)
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · unfold m172_chebT2
      exact (sub_add_cancel (2 * sq x) 1).symm
    · unfold m172_chebT3 m172_chebT1
      exact (sub_add_cancel (4 * (x * sq x)) (3 * x)).symm
    · unfold m172_chebT4 m172_chebT2
      have h8 : (m172_natF 8 : F) = 4 * 2 := by
        have h4 : (m172_natF 4 : F) = 4 := by
          show (((0 + 1) + 1) + 1) + 1 = (1 + 1) + (1 + 1)
          rw [zero_add, add_assoc (1 + 1) 1 1]
        have h2 : (m172_natF 2 : F) = 2 := by
          show (0 + 1) + 1 = 1 + 1
          rw [zero_add]
        rw [← h4, ← h2, ← m172_natF_mul 4 2]
      rw [mul_sub (4 : F) (2 * sq x) 1, ← mul_assoc 4 2 (sq x), ← h8, mul_one]
      have h143 : (1 : F) - 4 + 3 = 0 := by
        have h4 : (4 : F) = 1 + 3 := by
          show (1 + 1) + (1 + 1) = 1 + ((1 + 1) + 1)
          rw [add_assoc 1 1 (1 + 1), add_comm 1 (1 + 1)]
        rw [h4, sub_eq_add_neg 1 (1 + 3), neg_add, ← add_assoc 1 (-1) (-3),
            add_neg_cancel, zero_add, neg_add_cancel]
      have hCancelB : ∀ P Q : F, ((P - Q + 1) + (Q - 4)) + 3 = P + ((1 : F) - 4 + 3) := by
        intro P Q
        rw [← add_assoc P ((1 : F) - 4) 3]
        apply congrArg (fun z => z + 3)
        rw [add_comm (P - Q) 1, add_assoc 1 (P - Q) (Q - 4),
            sub_add_sub_cancel P Q 4, sub_eq_add_neg P 4,
            ← add_assoc 1 P (-4), add_comm 1 P, add_assoc P 1 (-4), ← sub_eq_add_neg 1 4]
      exact ((hCancelB (m172_natF 8 * sq (sq x)) (m172_natF 8 * sq x)).trans
        (by rw [h143, add_zero])).symm

/-- **Theorem 7 (`m172_four_junction_two_arm_double_harmonic_nogo`)**:
    Exact 4-Element (Two 2-Element Arms) Double-Harmonic No-Go Theorem:
    for *any* two passive arms with negative first harmonics (`a1a < 0, a1b < 0`) and positive
    second harmonics (`0 < a2a, 0 < a2b`) at unit-circle flux biases `ua^2 + va^2 = 1` and
    `ub^2 + vb^2 = 1`, cancelling the `m = 1` harmonic forces `a1a = a1b` and antipodal half-flux
    shifts `(ub, vb) = (-ua, -va)`, locking the `m = 2` double-angle vectors into constructive
    alignment with strictly positive squared norm `(a2a + a2b)^2 > 0`. -/
theorem m172_four_junction_two_arm_double_harmonic_nogo
    {F : Type u} [OrderedField F]
    {a1a a1b a2a a2b ua va ub vb : F}
    (ha1a : a1a < 0) (ha1b : a1b < 0)
    (ha2a : (0 : F) < a2a) (ha2b : (0 : F) < a2b)
    (hua : sq ua + sq va = 1) (hub : sq ub + sq vb = 1)
    (hm1x : a1a * ua + a1b * ub = 0) (hm1y : a1a * va + a1b * vb = 0) :
    a1a = a1b ∧
    ub = -ua ∧
    vb = -va ∧
    sq (a2a * m172_cos2 ua + a2b * m172_cos2 ub) +
      sq (a2a * m172_sin2 ua va + a2b * m172_sin2 ub vb) = sq (a2a + a2b) ∧
    (0 : F) < sq (a2a * m172_cos2 ua + a2b * m172_cos2 ub) +
      sq (a2a * m172_sin2 ua va + a2b * m172_sin2 ub vb) := by
  have hp : (0 : F) < -a1a := neg_pos_of_neg ha1a
  have hq : (0 : F) < -a1b := neg_pos_of_neg ha1b
  have hnx : (-a1a) * ua + (-a1b) * ub = 0 := by
    rw [neg_mul, neg_mul, ← neg_add, hm1x, neg_zero]
  have hny : (-a1a) * va + (-a1b) * vb = 0 := by
    rw [neg_mul, neg_mul, ← neg_add, hm1y, neg_zero]
  have hCancel := m172_same_sign_unit_cancel hp hq hua hub hnx hny
  have ha1Eq : a1a = a1b := by
    calc a1a
      _ = -(-a1a) := (neg_neg a1a).symm
      _ = -(-a1b) := by rw [hCancel.1]
      _ = a1b := neg_neg a1b
  have hc2Eq : m172_cos2 ub = m172_cos2 ua := by
    unfold m172_cos2
    rw [hCancel.2.1, m172_sq_neg]
  have hs2Eq : m172_sin2 ub vb = m172_sin2 ua va := by
    unfold m172_sin2
    rw [hCancel.2.1, hCancel.2.2, neg_mul_neg]
  have hNorm : sq (a2a * m172_cos2 ua + a2b * m172_cos2 ub) +
      sq (a2a * m172_sin2 ua va + a2b * m172_sin2 ub vb) = sq (a2a + a2b) := by
    rw [hc2Eq, hs2Eq, m172_parallel_vec_norm, (m172_double_angle_unit hua).2, mul_one]
  refine ⟨ha1Eq, hCancel.2.1, hCancel.2.2, hNorm, ?_⟩
  rw [hNorm]
  exact sq_pos_of_ne_zero (ne_of_gt (add_pos ha2a ha2b))

/-- **Theorem 8 (`m172_five_junction_quadrature_shunt_cancels_m1_m2_forces_m4`)**:
    5-Element Quarter-Flux Quadrature + Shunt Breakthrough & Universal `m = 4` Obstruction:
    1. Placing two passive 2-element arms in `π/2` quadrature `(ub, vb) = (-va, ua)` with
       `(a1a, a1b) = (-3 g0, -4 g0)`, `a2a = a2b = h`, and adding ONE 5th single-harmonic
       shunt of amplitude `5 g0` at rational Pythagorean angle `((-3 ua + 4 va)/5, (-3 va - 4 ua)/5)`
       annihilates **both** `m = 1` and `m = 2` while preserving strictly positive `m = 3`
       squared norm `a3a^2 + a3b^2 > 0`;
    2. **Universal `m = 4` Doubling Obstruction**: for *every* pair of passive arms (`a2a, a2b > 0`,
       `a4a, a4b > 0`) plus *arbitrary* `m = 1` shunts, cancelling `m = 2` forces
       `(c2b, s2b) = (-c2a, -s2a)` and hence identical `m = 4` vectors `(c4b, s4b) = (c4a, s4a)`
       with strictly positive `m = 4` squared norm `(a4a + a4b)^2 > 0`. -/
theorem m172_five_junction_quadrature_shunt_cancels_m1_m2_forces_m4
    {F : Type u} [OrderedField F]
    {g0 h a3a a3b ua va : F}
    (hg0 : (0 : F) < g0) (ha3a : a3a < 0) (ha3b : a3b < 0)
    (hua : sq ua + sq va = 1) :
    let ush := ((-(3 : F) * ua) + 4 * va) / m172_natF 5
    let vsh := ((-(3 : F) * va) - 4 * ua) / m172_natF 5
    (sq ush + sq vsh = 1 ∧
     ((-(3 * g0)) * ua + (-(4 * g0)) * (-va)) + (-(m172_natF 5 * g0)) * ush = 0 ∧
     ((-(3 * g0)) * va + (-(4 * g0)) * ua) + (-(m172_natF 5 * g0)) * vsh = 0 ∧
     h * m172_cos2 ua + h * m172_cos2 (-va) = 0 ∧
     h * m172_sin2 ua va + h * m172_sin2 (-va) ua = 0 ∧
     sq (a3a * m172_cos3 ua va + a3b * m172_cos3 (-va) ua) +
       sq (a3a * m172_sin3 ua va + a3b * m172_sin3 (-va) ua) = sq a3a + sq a3b ∧
     (0 : F) < sq a3a + sq a3b) ∧
    (∀ {a2a a2b a4a a4b ub vb : F},
      (0 : F) < a2a → (0 : F) < a2b → (0 : F) < a4a → (0 : F) < a4b →
      sq ub + sq vb = 1 →
      a2a * m172_cos2 ua + a2b * m172_cos2 ub = 0 →
      a2a * m172_sin2 ua va + a2b * m172_sin2 ub vb = 0 →
      sq (a4a * m172_cos2 (m172_cos2 ua) + a4b * m172_cos2 (m172_cos2 ub)) +
        sq (a4a * m172_sin2 (m172_cos2 ua) (m172_sin2 ua va) +
            a4b * m172_sin2 (m172_cos2 ub) (m172_sin2 ub vb)) = sq (a4a + a4b) ∧
      (0 : F) < sq (a4a + a4b)) := by
  have h5Pos : (0 : F) < m172_natF 5 := m172_natF_succ_pos 4
  have h5Ne  : m172_natF 5 ≠ (0 : F) := ne_of_gt h5Pos
  have h3Nat : (m172_natF 3 : F) = 3 := by
    show ((0 + 1) + 1) + 1 = (1 + 1) + 1
    rw [zero_add]
  have h4Nat : (m172_natF 4 : F) = 4 := by
    show (((0 + 1) + 1) + 1) + 1 = (1 + 1) + (1 + 1)
    rw [zero_add, add_assoc (1 + 1) 1 1]
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      unfold sq
      rw [m172_div_mul_div _ _ h5Ne h5Ne, m172_div_mul_div _ _ h5Ne h5Ne, ← m172_add_div]
      apply m172_div_eq_of_mul_eq (mul_ne_zero h5Ne h5Ne)
      rw [mul_one]
      have hb := m172_brahmagupta_orth (-(3 : F)) 4 ua va
      have h345 : sq (-(3 : F)) + sq (4 : F) = sq (m172_natF 5) := by
        rw [m172_sq_neg, ← h3Nat, ← h4Nat]
        unfold sq
        rw [← m172_natF_mul 3 3, ← m172_natF_mul 4 4, ← m172_natF_add 9 16, ← m172_natF_mul 5 5]
      change sq (m172_natF 5) = sq ((-(3 : F)) * ua + 4 * va) + sq ((-(3 : F)) * va - 4 * ua)
      rw [hb, h345, hua, mul_one]
    · dsimp only
      have h5cancel : (-(m172_natF 5 * g0)) * (((-(3 : F) * ua) + 4 * va) / m172_natF 5) =
          -(g0 * ((-(3 : F) * ua) + 4 * va)) := by
        rw [neg_mul, mul_comm (m172_natF 5) g0, mul_assoc g0 (m172_natF 5),
            mul_div_cancel_left _ h5Ne]
      rw [h5cancel, mul_add g0 (-(3 : F) * ua) (4 * va), neg_add]
      have t1 : (-(3 * g0)) * ua = g0 * (-(3 : F) * ua) := by
        rw [neg_mul (3 * g0) ua, neg_mul 3 ua, mul_neg g0 (3 * ua),
            mul_assoc 3 g0 ua, mul_comm g0 ua, ← mul_assoc 3 ua g0, mul_comm (3 * ua) g0]
      have t2 : (-(4 * g0)) * (-va) = g0 * (4 * va) := by
        rw [neg_mul_neg, mul_assoc 4 g0 va, mul_comm 4 (g0 * va),
            mul_assoc g0 va 4, mul_comm va 4]
      rw [t1, t2, add_add_add_comm, add_neg_cancel, add_neg_cancel, add_zero]
    · dsimp only
      have h5cancel : (-(m172_natF 5 * g0)) * (((-(3 : F) * va) - 4 * ua) / m172_natF 5) =
          -(g0 * (((-(3 : F) * va) - 4 * ua))) := by
        rw [neg_mul, mul_comm (m172_natF 5) g0, mul_assoc g0 (m172_natF 5),
            mul_div_cancel_left _ h5Ne]
      rw [h5cancel, mul_sub g0 (-(3 : F) * va) (4 * ua), neg_sub]
      have t1 : (-(3 * g0)) * va = g0 * (-(3 : F) * va) := by
        rw [neg_mul (3 * g0) va, neg_mul 3 va, mul_neg g0 (3 * va),
            mul_assoc 3 g0 va, mul_comm g0 va, ← mul_assoc 3 va g0, mul_comm (3 * va) g0]
      have t2 : (-(4 * g0)) * ua = -(g0 * (4 * ua)) := by
        rw [neg_mul (4 * g0) ua, mul_assoc 4 g0 ua, mul_comm g0 ua,
            ← mul_assoc 4 ua g0, mul_comm (4 * ua) g0]
      rw [t1, t2, sub_eq_add_neg (g0 * (4 * ua)),
          add_comm (g0 * (4 * ua)) (-(g0 * (-(3 : F) * va))),
          add_add_add_comm, add_neg_cancel, neg_add_cancel, add_zero]
    · have hc2q : m172_cos2 (-va) = -(m172_cos2 ua) := by
        have hqUnit : sq (-va) + sq ua = 1 := by
          rw [m172_sq_neg, add_comm (sq va) (sq ua), hua]
        rw [(m172_double_angle_unit hqUnit).1, (m172_double_angle_unit hua).1,
            m172_sq_neg, neg_sub]
      rw [hc2q, mul_neg, add_neg_cancel]
    · unfold m172_sin2
      rw [neg_mul, mul_comm va ua, mul_neg 2 (ua * va), mul_neg h, add_neg_cancel]
    · have hc3q : m172_cos3 (-va) ua = m172_sin3 ua va := by
        unfold m172_cos3 m172_sin3
        rw [m172_sq_neg, neg_mul, ← neg_sub (3 * sq ua) (sq va), mul_neg, neg_neg]
      have hs3q : m172_sin3 (-va) ua = -(m172_cos3 ua va) := by
        unfold m172_cos3 m172_sin3
        rw [m172_sq_neg, ← neg_sub (sq ua) (3 * sq va), mul_neg]
      rw [hc3q, hs3q, mul_neg a3b (m172_cos3 ua va), ← sub_eq_add_neg,
          m172_brahmagupta_orth, (m172_triple_angle_unit hua).2, mul_one]
    · have ha3Ne : a3a ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ ha3a)
      have _ := hg0
      have _ := ha3b
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha3Ne) (sq_nonneg a3b)
  · intro a2a a2b a4a a4b ub vb ha2a ha2b ha4a ha4b hub hm2x hm2y
    have hc2aUnit := (m172_double_angle_unit hua).2
    have hc2bUnit := (m172_double_angle_unit hub).2
    have hCancel := m172_same_sign_unit_cancel ha2a ha2b hc2aUnit hc2bUnit hm2x hm2y
    have hc4Eq : m172_cos2 (m172_cos2 ub) = m172_cos2 (m172_cos2 ua) := by
      show 2 * sq (m172_cos2 ub) - 1 = 2 * sq (m172_cos2 ua) - 1
      rw [hCancel.2.1, m172_sq_neg]
    have hs4Eq : m172_sin2 (m172_cos2 ub) (m172_sin2 ub vb) =
        m172_sin2 (m172_cos2 ua) (m172_sin2 ua va) := by
      show 2 * (m172_cos2 ub * m172_sin2 ub vb) = 2 * (m172_cos2 ua * m172_sin2 ua va)
      rw [hCancel.2.1, hCancel.2.2, neg_mul_neg]
    have hc4Unit := (m172_double_angle_unit hc2aUnit).2
    refine ⟨?_, sq_pos_of_ne_zero (ne_of_gt (add_pos ha4a ha4b))⟩
    rw [hc4Eq, hs4Eq, m172_parallel_vec_norm, hc4Unit, mul_one]


/-- **Theorem 9 (`m172_z3_rational_cosine_variety_emergent_bounds_and_triality`)**:
    Pure-Rational `Z_3` Fluxoid Cosine Variety `V_{Z_3}(F)`:
    1. Every `t ∈ F` maps rationally (with `1 + 3 t^2 > 0`, zero square roots!) into `V_{Z_3}(F)`;
    2. **Emergent Unit-Interval Bounds (Zero Premise Inequalities)**: from `V_{Z_3}(F)` alone,
       `3 (1 - c_k^2) = (c_{k+1} - c_{k+2})^2 ≥ 0`, constructively forcing `-1 ≤ c_k ≤ 1`;
    3. **Chebyshev `T_3` Triality & Range**: `T_3(c_0) = T_3(c_1) = T_3(c_2) = 4 c_0 c_1 c_2`
       with `1 - T_3(c_0) = (1 - c_0)(2 c_0 + 1)^2 ≥ 0` and
       `1 + T_3(c_0) = (1 + c_0)(2 c_0 - 1)^2 ≥ 0`. -/
theorem m172_z3_rational_cosine_variety_emergent_bounds_and_triality
    {F : Type u} [OrderedField F] :
    (∀ t : F,
      (0 : F) < 1 + 3 * sq t ∧
      m172_IsZ3CosineTriple (m172_z3RationalC0 t) (m172_z3RationalC1 t) (m172_z3RationalC2 t)) ∧
    (∀ {c0 c1 c2 : F},
      m172_IsZ3CosineTriple c0 c1 c2 →
      3 * (1 - sq c0) = sq (c1 - c2) ∧
      3 * (1 - sq c1) = sq (c2 - c0) ∧
      3 * (1 - sq c2) = sq (c0 - c1) ∧
      -(1 : F) ≤ c0 ∧ c0 ≤ 1 ∧
      m172_chebT3 c0 = 4 * (c0 * (c1 * c2)) ∧
      m172_chebT3 c1 = m172_chebT3 c0 ∧
      m172_chebT3 c2 = m172_chebT3 c0 ∧
      1 - m172_chebT3 c0 = (1 - c0) * sq (2 * c0 + 1) ∧
      1 + m172_chebT3 c0 = (1 + c0) * sq (2 * c0 - 1) ∧
      -(1 : F) ≤ m172_chebT3 c0 ∧ m172_chebT3 c0 ≤ 1) := by
  have h3Nat : (m172_natF 3 : F) = 3 := by
    show ((0 + 1) + 1) + 1 = (1 + 1) + 1
    rw [zero_add]
  have hCore : ∀ {a b c : F}, m172_IsZ3CosineTriple a b c →
      4 * (b * c) = 4 * sq a - 3 ∧
      3 * (1 - sq a) = sq (b - c) ∧
      m172_chebT3 a = 4 * (a * (b * c)) := by
    intro a b c hZ
    have hbc_sum : b + c = -a := by
      apply add_left_cancel (a := a)
      rw [← add_assoc, hZ.1, add_neg_cancel]
    have h4bc : 4 * (b * c) = 4 * sq a - 3 := by
      have hp : (a * b + b * c) + c * a = b * c - sq a := by
        rw [mul_comm c a, add_comm (a * b) (b * c), add_assoc (b * c), ← mul_add a b c,
            hbc_sum, mul_neg]
        change b * c + -(sq a) = b * c - sq a
        exact (sub_eq_add_neg _ _).symm
      have hZ2 := hZ.2
      rw [hp, mul_sub 4 (b * c) (sq a)] at hZ2
      apply add_right_cancel (c := 3 - 4 * sq a)
      calc 4 * (b * c) + (3 - 4 * sq a)
        _ = (4 * (b * c) - 4 * sq a) + 3 := by
            rw [sub_eq_add_neg (3 : F) (4 * sq a), add_comm 3 (-(4 * sq a)),
                ← add_assoc, ← sub_eq_add_neg]
        _ = 0 := hZ2
        _ = (4 * sq a - 3) + (3 - 4 * sq a) := by
            rw [← neg_sub (4 * sq a) 3, add_neg_cancel]
    have hSos : 3 * (1 - sq a) = sq (b - c) := by
      have hdiff4 : sq (b + c) - sq (b - c) = 4 * (b * c) := by
        rw [m172_sq_add, m172_sq_sub, sub_eq_add_neg ((sq b + sq c) + 2 * (b * c)),
            neg_sub (sq b + sq c) (2 * (b * c)), sub_eq_add_neg (2 * (b * c)),
            add_comm (2 * (b * c)) (-(sq b + sq c)),
            ← add_assoc ((sq b + sq c) + 2 * (b * c)),
            add_assoc (sq b + sq c) (2 * (b * c)) (-(sq b + sq c)),
            add_comm (2 * (b * c)) (-(sq b + sq c)), ← add_assoc (sq b + sq c),
            add_neg_cancel, zero_add, ← add_mul 2 2 (b * c)]
        rfl
      have hsum_sq : sq (b + c) = sq a := by rw [hbc_sum, m172_sq_neg]
      rw [hsum_sq, h4bc] at hdiff4
      apply add_right_cancel (c := 4 * sq a - 3)
      have hR : sq (b - c) + (4 * sq a - 3) = sq a := by
        rw [← hdiff4, add_comm (sq (b - c)), sub_add_cancel]
      rw [hR]
      have h413 : (4 : F) = 3 + 1 := by
        show (1 + 1) + (1 + 1) = ((1 + 1) + 1) + 1
        rw [add_assoc (1 + 1) 1 1]
      rw [mul_sub 3 1 (sq a), mul_one, h413, add_mul 3 1 (sq a), one_mul,
          sub_eq_add_neg 3 (3 * sq a), sub_eq_add_neg (3 * sq a + sq a) 3,
          add_comm (3 * sq a + sq a) (-3),
          add_add_add_comm 3 (-(3 * sq a)) (-3) (3 * sq a + sq a),
          add_neg_cancel, zero_add,
          ← add_assoc (-(3 * sq a)) (3 * sq a) (sq a), neg_add_cancel, zero_add]
    have hT3 : m172_chebT3 a = 4 * (a * (b * c)) := by
      unfold m172_chebT3
      calc 4 * (a * sq a) - 3 * a
        _ = a * (4 * sq a - 3) := by
            rw [mul_sub a (4 * sq a) 3, mul_comm a 3,
                ← mul_assoc a 4 (sq a), mul_comm a 4, mul_assoc 4 a (sq a)]
        _ = a * (4 * (b * c)) := by rw [← h4bc]
        _ = 4 * (a * (b * c)) := by rw [← mul_assoc a 4, mul_comm a 4, mul_assoc]
    exact ⟨h4bc, hSos, hT3⟩
  have hFacId : ∀ x : F, 1 - m172_chebT3 x = (1 - x) * sq (2 * x + 1) := by
    intro x
    unfold m172_chebT3
    rw [m172_sq_add (2 * x) 1, m172_sq_mul 2 x]
    have hsq2 : sq (2 : F) = 4 := by
      unfold sq
      show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
      rw [mul_add, mul_one]
    have hsq1 : sq (1 : F) = 1 := mul_one 1
    have h22 : (2 : F) * ((2 * x) * 1) = 4 * x := by
      rw [mul_one, ← mul_assoc 2 2 x]
      change sq (2 : F) * x = 4 * x
      rw [hsq2]
    rw [hsq2, hsq1, h22, sub_mul 1 x, one_mul, mul_add x (4 * sq x + 1) (4 * x),
        mul_add x (4 * sq x) 1, mul_one]
    have hc4 : x * (4 * sq x) = 4 * (x * sq x) := by
      rw [← mul_assoc x 4, mul_comm x 4, mul_assoc]
    have hc4c : x * (4 * x) = 4 * sq x := by
      rw [← mul_assoc x 4, mul_comm x 4, mul_assoc]
      rfl
    rw [hc4, hc4c, add_comm (4 * sq x) 1, add_assoc 1 (4 * sq x) (4 * x),
        add_comm (4 * sq x) (4 * x), ← add_assoc 1 (4 * x) (4 * sq x),
        m172_add_sub_add_right (1 + 4 * x) (4 * (x * sq x) + x) (4 * sq x)]
    have h413 : (4 : F) * x = 3 * x + x := by
      have h4 : (4 : F) = 3 + 1 := by
        show (1 + 1) + (1 + 1) = ((1 + 1) + 1) + 1
        rw [add_assoc (1 + 1) 1 1]
      rw [h4, add_mul, one_mul]
    rw [h413, ← add_assoc 1 (3 * x) x,
        m172_add_sub_add_right (1 + 3 * x) (4 * (x * sq x)) x,
        sub_eq_add_neg (1 + 3 * x) (4 * (x * sq x)),
        add_assoc 1 (3 * x) (-(4 * (x * sq x))),
        ← sub_eq_add_neg (3 * x) (4 * (x * sq x)),
        ← neg_sub (4 * (x * sq x)) (3 * x), ← sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · intro t
    let d := 1 + 3 * sq t
    have hdPos : (0 : F) < d :=
      add_pos_of_pos_of_nonneg OrderedField.zero_lt_one
        (mul_nonneg (le_of_lt three_pos) (sq_nonneg t))
    have hdNe : d ≠ 0 := ne_of_gt hdPos
    have h2dNe : 2 * d ≠ 0 := mul_ne_zero two_ne_zero hdNe
    refine ⟨hdPos, ?_, ?_⟩
    · unfold m172_z3RationalC0 m172_z3RationalC1 m172_z3RationalC2
      have hc0_2d : (1 - 3 * sq t) / d = (2 * (1 - 3 * sq t)) / (2 * d) := by
        apply Eq.symm
        apply m172_div_eq_of_mul_eq h2dNe
        rw [mul_assoc 2 d, mul_div_cancel_left _ hdNe]
      rw [hc0_2d, ← m172_add_div, ← m172_add_div]
      have hnum0 : (2 * (1 - 3 * sq t) + ((3 * sq t - m172_natF 6 * t) - 1)) +
          ((3 * sq t + m172_natF 6 * t) - 1) = 0 := by
        have h12 : (((3 * sq t - m172_natF 6 * t) - 1) +
            ((3 * sq t + m172_natF 6 * t) - 1)) = 2 * (3 * sq t - 1) := by
          rw [sub_add_sub_comm, sub_eq_add_neg (3 * sq t) (m172_natF 6 * t),
              add_add_add_comm (3 * sq t) (-(m172_natF 6 * t)) (3 * sq t) (m172_natF 6 * t),
              neg_add_cancel, add_zero]
          have h2 : (2 : F) = 1 + 1 := rfl
          rw [mul_sub 2 (3 * sq t) 1, mul_one, h2, add_mul 1 1 (3 * sq t), one_mul]
        rw [add_assoc (2 * (1 - 3 * sq t)), h12, ← mul_add 2 (1 - 3 * sq t) (3 * sq t - 1),
            ← neg_sub (1 : F) (3 * sq t), add_neg_cancel, mul_zero]
      rw [hnum0, div_eq_mul_inv, zero_mul]
    · unfold m172_z3RationalC0 m172_z3RationalC1 m172_z3RationalC2
      have hc12_sum : ((3 * sq t - m172_natF 6 * t) - 1) / (2 * d) +
          ((3 * sq t + m172_natF 6 * t) - 1) / (2 * d) = -((1 - 3 * sq t) / d) := by
        rw [← m172_add_div]
        have h12 : (((3 * sq t - m172_natF 6 * t) - 1) +
            ((3 * sq t + m172_natF 6 * t) - 1)) = 2 * (-(1 - 3 * sq t)) := by
          rw [sub_add_sub_comm, sub_eq_add_neg (3 * sq t) (m172_natF 6 * t),
              add_add_add_comm (3 * sq t) (-(m172_natF 6 * t)) (3 * sq t) (m172_natF 6 * t),
              neg_add_cancel, add_zero, neg_sub 1 (3 * sq t)]
          have h2 : (2 : F) = 1 + 1 := rfl
          rw [mul_sub 2 (3 * sq t) 1, mul_one, h2, add_mul 1 1 (3 * sq t), one_mul]
        rw [h12, m172_neg_div]
        apply m172_div_eq_of_mul_eq h2dNe
        rw [mul_assoc 2 d, mul_div_cancel_left _ hdNe]
      have hRearr : ((((1 - 3 * sq t) / d) * (((3 * sq t - m172_natF 6 * t) - 1) / (2 * d)) +
          (((3 * sq t - m172_natF 6 * t) - 1) / (2 * d)) *
          (((3 * sq t + m172_natF 6 * t) - 1) / (2 * d))) +
          (((3 * sq t + m172_natF 6 * t) - 1) / (2 * d)) * ((1 - 3 * sq t) / d)) =
          -(sq ((1 - 3 * sq t) / d)) +
          ((((3 * sq t - m172_natF 6 * t) - 1) / (2 * d)) *
           (((3 * sq t + m172_natF 6 * t) - 1) / (2 * d))) := by
        rw [mul_comm (((3 * sq t + m172_natF 6 * t) - 1) / (2 * d)) ((1 - 3 * sq t) / d),
            add_comm (((1 - 3 * sq t) / d) * _) (_ * _),
            add_assoc, ← mul_add ((1 - 3 * sq t) / d), hc12_sum, mul_neg, add_comm]
        rfl
      rw [hRearr, mul_add 4, mul_neg 4]
      have hsqdNe : sq d ≠ 0 := mul_ne_zero hdNe hdNe
      have h4_prod : 4 * ((((3 * sq t - m172_natF 6 * t) - 1) / (2 * d)) *
          (((3 * sq t + m172_natF 6 * t) - 1) / (2 * d))) =
          (sq (3 * sq t - 1) - sq (m172_natF 6 * t)) / sq d := by
        rw [m172_div_mul_div _ _ h2dNe h2dNe, m172_mul_div_assoc]
        have hden4 : (2 * d) * (2 * d) = 4 * sq d := by
          rw [mul_mul_mul_comm 2 d 2 d]
          have h22 : (2 : F) * 2 = 4 := by
            show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
            rw [mul_add, mul_one]
          rw [h22]
          rfl
        have hdiff_num : ((3 * sq t - m172_natF 6 * t) - 1) *
            ((3 * sq t + m172_natF 6 * t) - 1) =
            sq (3 * sq t - 1) - sq (m172_natF 6 * t) := by
          have p1 : (3 * sq t - m172_natF 6 * t) - 1 = (3 * sq t - 1) - m172_natF 6 * t := by
            rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-(m172_natF 6 * t)) (-1),
                ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
          have p2 : (3 * sq t + m172_natF 6 * t) - 1 = (3 * sq t - 1) + m172_natF 6 * t := by
            rw [sub_eq_add_neg, add_assoc, add_comm (m172_natF 6 * t) (-1),
                ← add_assoc, ← sub_eq_add_neg]
          rw [p1, p2, m172_diff_sq]
        rw [hden4, hdiff_num]
        apply m172_div_eq_of_mul_eq (mul_ne_zero four_ne_zero hsqdNe)
        rw [mul_assoc (4 : F) (sq d), mul_div_cancel_left _ hsqdNe]
      have h4_c0 : -(4 * sq ((1 - 3 * sq t) / d)) =
          (-(4 * sq (3 * sq t - 1))) / sq d := by
        have hsq_quot : sq ((1 - 3 * sq t) / d) = sq (3 * sq t - 1) / sq d := by
          have hns : sq (1 - 3 * sq t) = sq (3 * sq t - 1) := by
            rw [← neg_sub (3 * sq t) 1, m172_sq_neg]
          have hqd : ((1 - 3 * sq t) / d) * ((1 - 3 * sq t) / d) =
              sq (1 - 3 * sq t) / sq d := m172_div_mul_div _ _ hdNe hdNe
          show ((1 - 3 * sq t) / d) * ((1 - 3 * sq t) / d) = sq (3 * sq t - 1) / sq d
          rw [hqd, hns]
        rw [hsq_quot, m172_mul_div_assoc, m172_neg_div]
      rw [h4_prod, h4_c0, ← m172_add_div]
      apply add_right_cancel (c := -3)
      rw [add_assoc _ 3 (-3), add_neg_cancel, add_zero, zero_add]
      apply m172_div_eq_of_mul_eq hsqdNe
      have hRHS : -(4 * sq (3 * sq t - 1)) + (sq (3 * sq t - 1) - sq (m172_natF 6 * t)) =
          -(3 * sq (3 * sq t - 1) + sq (m172_natF 6 * t)) := by
        have h413 : (4 : F) = 3 + 1 := by
          show (1 + 1) + (1 + 1) = ((1 + 1) + 1) + 1
          rw [add_assoc (1 + 1) 1 1]
        rw [h413, add_mul 3 1 (sq (3 * sq t - 1)), one_mul, neg_add,
            sub_eq_add_neg (sq (3 * sq t - 1)),
            add_assoc (-(3 * sq (3 * sq t - 1))) (-(sq (3 * sq t - 1))),
            ← add_assoc (-(sq (3 * sq t - 1))) (sq (3 * sq t - 1)),
            neg_add_cancel, zero_add, ← neg_add]
      rw [hRHS, mul_neg (sq d) 3, mul_comm (sq d) 3]
      apply congrArg Neg.neg
      dsimp only [d]
      rw [m172_sq_add 1 (3 * sq t), m172_sq_sub (3 * sq t) 1]
      have hsq1 : sq (1 : F) = 1 := mul_one 1
      have h6t : sq (m172_natF 6 * t) = 3 * (4 * (3 * sq t)) := by
        have h6 : (m172_natF 6 : F) = 3 * 2 := by
          have h2 : (m172_natF 2 : F) = 2 := by
            show (0 + 1) + 1 = 1 + 1
            rw [zero_add]
          rw [← h3Nat, ← h2, ← m172_natF_mul 3 2]
        rw [m172_sq_mul, h6, m172_sq_mul 3 2]
        have hsq2 : sq (2 : F) = 4 := by
          unfold sq
          show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
          rw [mul_add, mul_one]
        rw [hsq2]
        unfold sq
        rw [mul_assoc (3 * 3) 4 (t * t), mul_assoc 3 3 (4 * (t * t)),
            ← mul_assoc 3 4 (t * t), mul_comm 3 4, mul_assoc 4 3 (t * t)]
      rw [hsq1, mul_one (3 * sq t), one_mul (3 * sq t), h6t, ← mul_add (3 : F),
          sub_eq_add_neg (sq (3 * sq t) + 1)]
      apply congrArg (fun z => 3 * z)
      have h422 : (4 : F) * (3 * sq t) = 2 * (3 * sq t) + 2 * (3 * sq t) := by
        have h4 : (4 : F) = 2 + 2 := rfl
        rw [h4, add_mul]
      rw [h422, add_assoc (sq (3 * sq t) + 1) (-(2 * (3 * sq t))),
          ← add_assoc (-(2 * (3 * sq t))) (2 * (3 * sq t)),
          neg_add_cancel, zero_add, add_comm (sq (3 * sq t)) 1]
  · intro c0 c1 c2 hZ
    have hZ1 : m172_IsZ3CosineTriple c1 c2 c0 := by
      refine ⟨?_, ?_⟩
      · rw [add_comm (c1 + c2) c0, ← add_assoc, hZ.1]
      · have hp : (c1 * c2 + c2 * c0) + c0 * c1 = (c0 * c1 + c1 * c2) + c2 * c0 := by
          rw [add_comm (c1 * c2 + c2 * c0) (c0 * c1), ← add_assoc]
        rw [hp]
        exact hZ.2
    have hZ2 : m172_IsZ3CosineTriple c2 c0 c1 := by
      refine ⟨?_, ?_⟩
      · rw [add_assoc c2 c0 c1, add_comm c2 (c0 + c1), hZ.1]
      · have hp : (c2 * c0 + c0 * c1) + c1 * c2 = (c0 * c1 + c1 * c2) + c2 * c0 := by
          rw [add_comm (c2 * c0) (c0 * c1), add_assoc (c0 * c1) (c2 * c0) (c1 * c2),
              add_comm (c2 * c0) (c1 * c2), ← add_assoc]
        rw [hp]
        exact hZ.2
    have hc0 := hCore hZ
    have hc1 := hCore hZ1
    have hc2 := hCore hZ2
    have hsq1 : sq (1 : F) = 1 := mul_one 1
    have h1_sq_nn : (0 : F) ≤ 1 - sq c0 := by
      cases OrderedField.lt_trichotomy (1 - sq c0) 0 with
      | inl hlt =>
        have h3neg : 3 * (1 - sq c0) < 0 := by
          have hp : (0 : F) < 3 * (-(1 - sq c0)) :=
            OrderedField.mul_pos three_pos (neg_pos_of_neg hlt)
          rw [mul_neg] at hp
          have hsub := OrderedField.add_lt_add_left hp (3 * (1 - sq c0))
          rw [add_zero, add_neg_cancel] at hsub
          exact hsub
        rw [hc0.2.1] at h3neg
        exact False.elim ((hyst_not_lt_iff_le.mpr (sq_nonneg (c1 - c2))) h3neg)
      | inr hr =>
        cases hr with
        | inl heq =>
          rw [heq]
          exact le_refl 0
        | inr hgt => exact le_of_lt hgt
    have hc0_ub : c0 ≤ 1 := by
      cases OrderedField.lt_trichotomy 1 c0 with
      | inl hgt1 =>
        have hm1 : (0 : F) < c0 - 1 := sub_pos_of_lt hgt1
        have hp1 : (0 : F) < c0 + 1 :=
          add_pos (OrderedField.lt_trans OrderedField.zero_lt_one hgt1) OrderedField.zero_lt_one
        have hprod : (0 : F) < (c0 - 1) * (c0 + 1) := OrderedField.mul_pos hm1 hp1
        have hexp : (c0 - 1) * (c0 + 1) = -(1 - sq c0) := by
          rw [m172_diff_sq, hsq1, neg_sub]
        rw [hexp] at hprod
        have hneg : 1 - sq c0 < 0 := by
          have hs := OrderedField.add_lt_add_left hprod (1 - sq c0)
          rw [add_zero, add_neg_cancel] at hs
          exact hs
        exact False.elim ((hyst_not_lt_iff_le.mpr h1_sq_nn) hneg)
      | inr hr =>
        cases hr with
        | inl heq =>
          rw [← heq]
          exact le_refl 1
        | inr hlt1 => exact le_of_lt hlt1
    have hc0_lb : -(1 : F) ≤ c0 := by
      cases OrderedField.lt_trichotomy c0 (-1) with
      | inl hltm1 =>
        have hgt1 : (1 : F) < -c0 := by
          have hs := OrderedField.add_lt_add_left hltm1 (1 + (-c0))
          rw [add_comm (1 + (-c0)) c0, ← add_assoc c0 1 (-c0), add_comm c0 1,
              add_assoc 1 c0 (-c0), add_neg_cancel, add_zero,
              add_comm 1 (-c0), add_assoc (-c0) 1 (-1), add_neg_cancel, add_zero] at hs
          exact hs
        have hm1 : (0 : F) < (-c0) - 1 := sub_pos_of_lt hgt1
        have hp1 : (0 : F) < (-c0) + 1 :=
          add_pos (OrderedField.lt_trans OrderedField.zero_lt_one hgt1) OrderedField.zero_lt_one
        have hprod : (0 : F) < ((-c0) - 1) * ((-c0) + 1) := OrderedField.mul_pos hm1 hp1
        have hexp : ((-c0) - 1) * ((-c0) + 1) = -(1 - sq c0) := by
          rw [m172_diff_sq, m172_sq_neg, hsq1, neg_sub]
        rw [hexp] at hprod
        have hneg : 1 - sq c0 < 0 := by
          have hs := OrderedField.add_lt_add_left hprod (1 - sq c0)
          rw [add_zero, add_neg_cancel] at hs
          exact hs
        exact False.elim ((hyst_not_lt_iff_le.mpr h1_sq_nn) hneg)
      | inr hr =>
        cases hr with
        | inl heq =>
          rw [heq]
          exact le_refl (-1)
        | inr hgtm1 => exact le_of_lt hgtm1
    have hT3_1 : m172_chebT3 c1 = m172_chebT3 c0 := by
      rw [hc1.2.2, hc0.2.2]
      apply congrArg (fun z => 4 * z)
      rw [← mul_assoc c1 c2 c0, mul_comm (c1 * c2) c0]
    have hT3_2 : m172_chebT3 c2 = m172_chebT3 c0 := by
      rw [hc2.2.2, hc0.2.2]
      apply congrArg (fun z => 4 * z)
      rw [← mul_assoc c2 c0 c1, mul_comm c2 c0, mul_assoc c0 c2 c1, mul_comm c2 c1]
    have hFacMinus : 1 - m172_chebT3 c0 = (1 - c0) * sq (2 * c0 + 1) := hFacId c0
    have hFacPlus : 1 + m172_chebT3 c0 = (1 + c0) * sq (2 * c0 - 1) := by
      have hNegT3 : m172_chebT3 (-c0) = -(m172_chebT3 c0) := by
        unfold m172_chebT3
        rw [m172_sq_neg, neg_mul c0 (sq c0), mul_neg 4, mul_neg 3,
            sub_eq_add_neg (-(4 * (c0 * sq c0))), neg_neg,
            add_comm (-(4 * (c0 * sq c0))) (3 * c0), ← sub_eq_add_neg,
            ← neg_sub (4 * (c0 * sq c0)) (3 * c0)]
      have hMirror := hFacId (-c0)
      rw [hNegT3, sub_eq_add_neg 1 (-(m172_chebT3 c0)), neg_neg,
          sub_eq_add_neg 1 (-c0), neg_neg] at hMirror
      have hsq_flip : sq (2 * (-c0) + 1) = sq (2 * c0 - 1) := by
        rw [mul_neg 2 c0, add_comm (-(2 * c0)) 1, ← sub_eq_add_neg,
            ← neg_sub (2 * c0) 1, m172_sq_neg]
      rw [hsq_flip] at hMirror
      exact hMirror
    have hT3_ub : m172_chebT3 c0 ≤ 1 := by
      apply hyst_sub_nonneg_iff.mp
      rw [hFacMinus]
      exact mul_nonneg (hyst_sub_nonneg_iff.mpr hc0_ub) (sq_nonneg _)
    have hT3_lb : -(1 : F) ≤ m172_chebT3 c0 := by
      apply hyst_sub_nonneg_iff.mp
      have hp : m172_chebT3 c0 - (-1) = 1 + m172_chebT3 c0 := by
        rw [sub_eq_add_neg, neg_neg, add_comm]
      rw [hp, hFacPlus]
      have h1c : (0 : F) ≤ 1 + c0 := by
        have hs := hyst_sub_nonneg_iff.mpr hc0_lb
        rw [sub_eq_add_neg, neg_neg, add_comm] at hs
        exact hs
      exact mul_nonneg h1c (sq_nonneg _)
    exact ⟨hc0.2.1, hc1.2.1, hc2.2.1, hc0_lb, hc0_ub, hc0.2.2, hT3_1, hT3_2,
      hFacMinus, hFacPlus, hT3_lb, hT3_ub⟩

/-- **Theorem 10 (`m172_internal_island_kcl_rational_circle_elimination`)**:
    Bottom-Up Rational Unit-Circle Elimination of the Internal Island Phase of a 2-Element
    Asymmetric Series Arm (`E1 > E2 > 0`, `c^2 + s^2 = 1`, `R > 0`, `R^2 = E1^2 + E2^2 + 2 E1 E2 c`):
    `R^2 ≥ (E1 - E2)^2 > 0`, `(c_σ, s_σ) = ((E1 + E2 c)/R, (E2 s)/R)` lies on the unit circle,
    satisfies raw internal-island KCL `E1 s_σ = E2 (s c_σ - c s_σ)`, carries terminal supercurrent
    `(E1 E2 s)/R`, and collapses the two-junction energy `-E1 c_σ - E2 (c c_σ + s s_σ)` to `-R`. -/
theorem m172_internal_island_kcl_rational_circle_elimination
    {F : Type u} [OrderedField F]
    {E1 E2 c s R : F}
    (hE2 : (0 : F) < E2) (hGt : E2 < E1)
    (hcs : sq c + sq s = 1)
    (hRpos : (0 : F) < R)
    (hRsq : sq R = (sq E1 + sq E2) + 2 * ((E1 * E2) * c)) :
    (0 : F) < sq (E1 - E2) ∧
    let c_sig := (E1 + E2 * c) / R
    let s_sig := (E2 * s) / R
    (sq c_sig + sq s_sig = 1 ∧
     E1 * s_sig - E2 * (s * c_sig - c * s_sig) = 0 ∧
     E1 * s_sig = ((E1 * E2) * s) / R ∧
     -(E1 * c_sig + E2 * (c * c_sig + s * s_sig)) = -R) := by
  have hRNe : R ≠ 0 := ne_of_gt hRpos
  have hDiffPos : (0 : F) < E1 - E2 := sub_pos_of_lt hGt
  refine ⟨sq_pos_of_ne_zero (ne_of_gt hDiffPos), ?_⟩
  dsimp only
  have hNumR : sq (E1 + E2 * c) + sq (E2 * s) = sq R := by
    rw [m172_sq_add, m172_sq_mul, m172_sq_mul,
        add_assoc (sq E1) (sq E2 * sq c) (2 * (E1 * (E2 * c))),
        add_comm (sq E2 * sq c) (2 * (E1 * (E2 * c))),
        ← add_assoc (sq E1), add_assoc (sq E1 + 2 * (E1 * (E2 * c))),
        ← mul_add (sq E2) (sq c) (sq s), hcs, mul_one,
        ← mul_assoc E1 E2 c,
        add_assoc (sq E1) (2 * ((E1 * E2) * c)) (sq E2),
        add_comm (2 * ((E1 * E2) * c)) (sq E2), ← add_assoc, hRsq]
  have _ := hE2
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ((E1 + E2 * c) / R) * ((E1 + E2 * c) / R) + ((E2 * s) / R) * ((E2 * s) / R) = 1
    rw [m172_div_mul_div _ _ hRNe hRNe, m172_div_mul_div _ _ hRNe hRNe, ← m172_add_div]
    change (sq (E1 + E2 * c) + sq (E2 * s)) / (R * R) = 1
    rw [hNumR]
    exact m172_div_eq_of_mul_eq (mul_ne_zero hRNe hRNe) (mul_one (sq R))
  · rw [m172_mul_div_assoc, m172_mul_div_assoc, m172_mul_div_assoc,
        ← m172_sub_div, m172_mul_div_assoc, ← m172_sub_div]
    have hnum0 : E1 * (E2 * s) - E2 * (s * (E1 + E2 * c) - c * (E2 * s)) = 0 := by
      have hsc : s * (E2 * c) = c * (E2 * s) := by
        rw [← mul_assoc s E2 c, mul_comm s E2, mul_assoc E2 s c, mul_comm s c,
            mul_comm E2 (c * s), mul_assoc c s E2, mul_comm s E2]
      rw [mul_add s E1 (E2 * c), hsc, add_sub_cancel,
          mul_comm s E1, ← mul_assoc E2 E1 s, mul_comm E2 E1, mul_assoc E1 E2 s, sub_self]
    rw [hnum0, div_eq_mul_inv, zero_mul]
  · rw [m172_mul_div_assoc, ← mul_assoc E1 E2 s]
  · apply congrArg Neg.neg
    rw [m172_mul_div_assoc, m172_mul_div_assoc, m172_mul_div_assoc,
        ← m172_add_div, m172_mul_div_assoc, ← m172_add_div]
    apply m172_div_eq_of_mul_eq hRNe
    have hnumR2 : E1 * (E1 + E2 * c) + E2 * (c * (E1 + E2 * c) + s * (E2 * s)) = sq R := by
      rw [mul_add E1 E1 (E2 * c), mul_add c E1 (E2 * c),
          mul_add E2 (c * E1 + c * (E2 * c)) (s * (E2 * s)),
          mul_add E2 (c * E1) (c * (E2 * c))]
      have p1 : E1 * (E2 * c) = (E1 * E2) * c := (mul_assoc E1 E2 c).symm
      have p2 : E2 * (c * E1) = (E1 * E2) * c := by
        rw [mul_comm c E1, ← mul_assoc E2 E1 c, mul_comm E2 E1]
      have p3 : E2 * (c * (E2 * c)) = sq E2 * sq c := by
        rw [mul_comm c (E2 * c), ← mul_assoc E2 (E2 * c) c, ← mul_assoc E2 E2 c, mul_assoc]
        rfl
      have p4 : E2 * (s * (E2 * s)) = sq E2 * sq s := by
        rw [mul_comm s (E2 * s), ← mul_assoc E2 (E2 * s) s, ← mul_assoc E2 E2 s, mul_assoc]
        rfl
      rw [p1, p2, p3, p4, add_assoc ((E1 * E2) * c) (sq E2 * sq c) (sq E2 * sq s),
          ← mul_add (sq E2) (sq c) (sq s), hcs, mul_one]
      change (sq E1 + (E1 * E2) * c) + ((E1 * E2) * c + sq E2) = sq R
      rw [add_comm ((E1 * E2) * c) (sq E2),
          add_add_add_comm (sq E1) ((E1 * E2) * c) (sq E2) ((E1 * E2) * c), hRsq]
      have h2 : (2 : F) = 1 + 1 := rfl
      rw [h2, add_mul 1 1 ((E1 * E2) * c), one_mul]
    rw [hnumR2]
    rfl

/-- **Theorem 11 (`m172_six_junction_z3_cyclotomic_resummation`)**:
    Exact All-Order 6-Element `Z_3` Cyclotomic Chebyshev Resummation Theorem:
    for *any* `E1, E2 ∈ F` (`A = E1^2 + E2^2`, `B = 2 E1 E2`) and *any* `Z_3` cosine triple
    `(c0, c1, c2) ∈ V_{Z_3}(F)`, the three arm squared-energies `r_k = A + B c_k` satisfy:
    1. `r0 + r1 + r2 = 3 A` (strictly phase-independent);
    2. `r0 r1 + r1 r2 + r2 r0 = 3 A^2 - (3 B^2) / 4` (strictly phase-independent);
    3. `r0 r1 r2 = E1^6 + E2^6 + 2 E1^3 E2^3 T_3(c0)` (pure `T_3(c0)` to all orders!). -/
theorem m172_six_junction_z3_cyclotomic_resummation
    {F : Type u} [OrderedField F]
    (E1 E2 : F) {c0 c1 c2 : F}
    (hZ : m172_IsZ3CosineTriple c0 c1 c2) :
    let A := sq E1 + sq E2
    let B := 2 * (E1 * E2)
    let r0 := A + B * c0
    let r1 := A + B * c1
    let r2 := A + B * c2
    (r0 + r1) + r2 = 3 * A ∧
    (r0 * r1 + r1 * r2) + r2 * r0 = 3 * sq A - (3 * sq B) / 4 ∧
    (r0 * r1) * r2 =
      (sq (E1 * sq E1) + sq (E2 * sq E2)) +
      2 * (((E1 * sq E1) * (E2 * sq E2)) * m172_chebT3 c0) := by
  have hThm9 := (m172_z3_rational_cosine_variety_emergent_bounds_and_triality (F := F)).2 hZ
  dsimp only
  let A := sq E1 + sq E2
  let B := 2 * (E1 * E2)
  have hSumC : (c0 + c1) + c2 = 0 := hZ.1
  have hPairC : (c0 * c1 + c1 * c2) + c2 * c0 = -((3 : F) / 4) := by
    apply eq_of_mul_right_cancel four_ne_zero
    rw [mul_comm _ (4 : F), mul_comm (-((3 : F) / 4)) 4,
        mul_neg (4 : F) ((3 : F) / 4), mul_div_cancel_left (3 : F) four_ne_zero]
    apply add_right_cancel (c := (3 : F))
    rw [neg_add_cancel]
    exact hZ.2
  have hProdC : (c0 * c1) * c2 = m172_chebT3 c0 / 4 := by
    apply Eq.symm
    apply m172_div_eq_of_mul_eq four_ne_zero
    rw [mul_assoc c0 c1 c2]
    exact hThm9.2.2.2.2.2.1.symm
  have h3A : (A + A) + A = 3 * A := by
    have h3 : (3 : F) = (1 + 1) + 1 := rfl
    rw [h3, add_mul, add_mul, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · show ((A + B * c0) + (A + B * c1)) + (A + B * c2) = 3 * A
    rw [add_add_add_comm A (B * c0) A (B * c1),
        add_add_add_comm (A + A) (B * c0 + B * c1) A (B * c2),
        ← mul_add B c0 c1, ← mul_add B (c0 + c1) c2, hSumC, mul_zero, add_zero, h3A]
  · show (((A + B * c0) * (A + B * c1) + (A + B * c1) * (A + B * c2)) +
          (A + B * c2) * (A + B * c0)) = 3 * sq A - (3 * sq B) / 4
    have hexp : ∀ u v : F, (A + B * u) * (A + B * v) =
        (sq A + (A * B) * (u + v)) + sq B * (u * v) := by
      intro u v
      rw [add_mul, mul_add A A (B * v), mul_add (B * u) A (B * v),
          mul_comm (B * u) A, ← mul_assoc A B v, ← mul_assoc A B u,
          add_assoc (A * A) ((A * B) * v) ((A * B) * u + (B * u) * (B * v)),
          ← add_assoc ((A * B) * v) ((A * B) * u), add_comm ((A * B) * v) ((A * B) * u),
          ← mul_add (A * B) u v, ← add_assoc (A * A), mul_mul_mul_comm B u B v]
      rfl
    rw [hexp c0 c1, hexp c1 c2, hexp c2 c0]
    rw [add_add_add_comm (sq A + (A * B) * (c0 + c1)),
        add_add_add_comm (sq A) ((A * B) * (c0 + c1)) (sq A) ((A * B) * (c1 + c2)),
        ← mul_add (A * B) (c0 + c1) (c1 + c2), ← mul_add (sq B) (c0 * c1) (c1 * c2),
        add_add_add_comm ((sq A + sq A) + (A * B) * ((c0 + c1) + (c1 + c2))),
        add_add_add_comm (sq A + sq A) ((A * B) * ((c0 + c1) + (c1 + c2)))
                         (sq A) ((A * B) * (c2 + c0)),
        ← mul_add (A * B), ← mul_add (sq B)]
    have h2sum0 : ((c0 + c1) + (c1 + c2)) + (c2 + c0) = 0 := by
      have hc120 : (c1 + c2) + c0 = 0 := by
        rw [add_comm (c1 + c2) c0, ← add_assoc, hSumC]
      rw [add_assoc (c0 + c1) (c1 + c2) (c2 + c0),
          add_comm (c1 + c2) (c2 + c0),
          add_assoc c2 c0 (c1 + c2), add_comm c0 (c1 + c2), hc120, add_zero, hSumC]
    have h3sqA : (sq A + sq A) + sq A = 3 * sq A := by
      have h3 : (3 : F) = (1 + 1) + 1 := rfl
      rw [h3, add_mul, add_mul, one_mul]
    rw [h2sum0, mul_zero, add_zero, h3sqA, hPairC, mul_neg,
        m172_mul_div_assoc, mul_comm (sq B) 3, ← sub_eq_add_neg]
  · show (((A + B * c0) * (A + B * c1)) * (A + B * c2)) =
        (sq (E1 * sq E1) + sq (E2 * sq E2)) +
        2 * (((E1 * sq E1) * (E2 * sq E2)) * m172_chebT3 c0)
    have h012 : ((A + B * c0) * (A + B * c1)) * (A + B * c2) =
        (((A * sq A + (sq A * B) * ((c0 + c1) + c2)) +
          (A * sq B) * ((c0 * c1 + c1 * c2) + c2 * c0)) +
         (B * sq B) * ((c0 * c1) * c2)) := by
      rw [add_mul A (B * c0) (A + B * c1), mul_add A A (B * c1), mul_add (B * c0) A (B * c1),
          mul_comm (B * c0) A]
      have h01 : (A * A + A * (B * c1)) + (A * (B * c0) + (B * c0) * (B * c1)) =
          (sq A + (A * B) * (c0 + c1)) + sq B * (c0 * c1) := by
        rw [← mul_assoc A B c1, ← mul_assoc A B c0, mul_mul_mul_comm B c0 B c1,
            add_assoc (A * A), ← add_assoc ((A * B) * c1) ((A * B) * c0),
            add_comm ((A * B) * c1) ((A * B) * c0), ← mul_add (A * B) c0 c1, ← add_assoc]
        rfl
      rw [h01, add_mul, mul_add (sq A + (A * B) * (c0 + c1)) A (B * c2),
          add_mul (sq A) ((A * B) * (c0 + c1)) A,
          add_mul (sq A) ((A * B) * (c0 + c1)) (B * c2),
          mul_add (sq B * (c0 * c1)) A (B * c2)]
      have t1 : sq A * A = A * sq A := mul_comm _ A
      have t2 : ((A * B) * (c0 + c1)) * A = (sq A * B) * (c0 + c1) := by
        rw [mul_comm _ A, ← mul_assoc A (A * B), ← mul_assoc A A B]
        rfl
      have t3 : sq A * (B * c2) = (sq A * B) * c2 := (mul_assoc _ B c2).symm
      have t4 : ((A * B) * (c0 + c1)) * (B * c2) = (A * sq B) * (c1 * c2 + c2 * c0) := by
        rw [mul_mul_mul_comm (A * B) (c0 + c1) B c2, mul_assoc A B B,
            add_mul c0 c1 c2, mul_comm c0 c2, add_comm (c2 * c0) (c1 * c2)]
        rfl
      have t5 : (sq B * (c0 * c1)) * A = (A * sq B) * (c0 * c1) := by
        rw [mul_comm _ A, mul_assoc A (sq B)]
      have t6 : (sq B * (c0 * c1)) * (B * c2) = (B * sq B) * ((c0 * c1) * c2) := by
        rw [mul_mul_mul_comm (sq B) (c0 * c1) B c2, mul_comm (sq B) B]
      rw [t1, t2, t3, t4, t5, t6]
      rw [← add_assoc (A * sq A + (sq A * B) * (c0 + c1)) ((sq A * B) * c2)
                      ((A * sq B) * (c1 * c2 + c2 * c0)),
          add_assoc (A * sq A) ((sq A * B) * (c0 + c1)) ((sq A * B) * c2),
          ← mul_add (sq A * B) (c0 + c1) c2,
          ← add_assoc ((A * sq A + (sq A * B) * ((c0 + c1) + c2)) +
                       (A * sq B) * (c1 * c2 + c2 * c0))
                      ((A * sq B) * (c0 * c1)) ((B * sq B) * ((c0 * c1) * c2)),
          add_assoc (A * sq A + (sq A * B) * ((c0 + c1) + c2))
                    ((A * sq B) * (c1 * c2 + c2 * c0)) ((A * sq B) * (c0 * c1)),
          ← mul_add (A * sq B) (c1 * c2 + c2 * c0) (c0 * c1),
          add_comm (c1 * c2 + c2 * c0) (c0 * c1), ← add_assoc (c0 * c1) (c1 * c2) (c2 * c0)]
    rw [h012, hSumC, mul_zero, add_zero, hPairC, hProdC]
    have hSqB : sq B = 4 * (sq E1 * sq E2) := by
      dsimp only [B]
      rw [m172_sq_mul 2 (E1 * E2), m172_sq_mul E1 E2]
      have hsq2 : sq (2 : F) = 4 := by
        unfold sq
        show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
        rw [mul_add, mul_one]
      rw [hsq2]
    have hTerm2 : (A * sq B) * (-((3 : F) / 4)) = -(3 * (A * (sq E1 * sq E2))) := by
      rw [hSqB, mul_neg, m172_mul_div_assoc,
          ← mul_assoc A (4 : F) (sq E1 * sq E2), mul_comm A (4 : F),
          mul_assoc (4 : F) A (sq E1 * sq E2),
          mul_assoc (4 : F) (A * (sq E1 * sq E2)) (3 : F),
          mul_comm (A * (sq E1 * sq E2)) (3 : F),
          mul_comm (4 : F) _, mul_div_cancel_right _ four_ne_zero]
    have hTerm3 : (B * sq B) * (m172_chebT3 c0 / 4) =
        2 * (((E1 * sq E1) * (E2 * sq E2)) * m172_chebT3 c0) := by
      rw [hSqB, m172_mul_div_assoc]
      dsimp only [B]
      have hnum : ((2 * (E1 * E2)) * ((4 : F) * (sq E1 * sq E2))) =
          (4 : F) * (2 * ((E1 * sq E1) * (E2 * sq E2))) := by
        rw [← mul_assoc (2 * (E1 * E2)) (4 : F), mul_comm (2 * (E1 * E2)) (4 : F),
            mul_assoc (4 : F) (2 * (E1 * E2)) (sq E1 * sq E2),
            mul_assoc (2 : F) (E1 * E2) (sq E1 * sq E2),
            mul_mul_mul_comm E1 E2 (sq E1) (sq E2)]
      rw [hnum, mul_assoc (4 : F) (2 * _) (m172_chebT3 c0),
          mul_comm (4 : F) _, mul_div_cancel_right _ four_ne_zero, mul_assoc 2]
    have hCubeA : A * sq A - 3 * (A * (sq E1 * sq E2)) =
        sq (E1 * sq E1) + sq (E2 * sq E2) := by
      dsimp only [A]
      rw [m172_sq_add (sq E1) (sq E2), mul_add (sq E1 + sq E2) (sq (sq E1) + sq (sq E2))]
      have h213 : (sq E1 + sq E2) * (2 * (sq E1 * sq E2)) =
          2 * ((sq E1 + sq E2) * (sq E1 * sq E2)) := by
        rw [← mul_assoc (sq E1 + sq E2) 2, mul_comm (sq E1 + sq E2) 2, mul_assoc]
      rw [h213, add_mul (sq E1) (sq E2) (sq (sq E1) + sq (sq E2)),
          mul_add (sq E1), mul_add (sq E2)]
      have p1 : sq E1 * sq (sq E1) = sq (E1 * sq E1) := (m172_sq_mul E1 (sq E1)).symm
      have p2 : sq E2 * sq (sq E2) = sq (E2 * sq E2) := (m172_sq_mul E2 (sq E2)).symm
      have p3 : sq E1 * sq (sq E2) = (sq E1 * sq E2) * sq E2 := by
        unfold sq
        rw [← mul_assoc (E1 * E1) (E2 * E2) (E2 * E2)]
      have p4 : sq E2 * sq (sq E1) = (sq E1 * sq E2) * sq E1 := by
        unfold sq
        rw [mul_comm (E2 * E2) ((E1 * E1) * (E1 * E1)),
            mul_assoc (E1 * E1) (E1 * E1) (E2 * E2),
            mul_comm (E1 * E1) (E2 * E2), ← mul_assoc,
            mul_comm (E1 * E1) (E2 * E2)]
      rw [p1, p2, p3, p4,
          add_comm ((sq E1 * sq E2) * sq E1) (sq (E2 * sq E2)),
          add_add_add_comm (sq (E1 * sq E1)) ((sq E1 * sq E2) * sq E2)
                           (sq (E2 * sq E2)) ((sq E1 * sq E2) * sq E1),
          ← mul_add (sq E1 * sq E2) (sq E2) (sq E1), add_comm (sq E2) (sq E1),
          mul_comm (sq E1 * sq E2) (sq E1 + sq E2),
          add_assoc (sq (E1 * sq E1) + sq (E2 * sq E2))]
      have h123 : ((sq E1 + sq E2) * (sq E1 * sq E2)) +
          2 * ((sq E1 + sq E2) * (sq E1 * sq E2)) =
          3 * ((sq E1 + sq E2) * (sq E1 * sq E2)) := by
        have h3 : (3 : F) = 1 + 2 := by
          show (1 + 1) + 1 = 1 + (1 + 1)
          exact add_assoc 1 1 1
        rw [h3, add_mul (1 : F) 2 ((sq E1 + sq E2) * (sq E1 * sq E2)), one_mul]
      rw [h123, add_sub_cancel]
    rw [hTerm2, hTerm3, ← sub_eq_add_neg (A * sq A), hCubeA]

/-- **Theorem 12 (`m172_six_junction_all_order_t3_strict_monotonicity`)**:
    Non-Perturbative All-Order Pure-`T_3` Total-Energy State Equation & Strict Ordering Theorem:
    for positive 6-element `Z_3` arm energies `R0, R1, R2 > 0` (`R_k^2 = A + B c_k`, `E1 > E2 > 0`)
    and total negative potential `S = R0 + R1 + R2 = -U_tot > 0`:
    1. `S^2 - 3 A = 2 (R0 R1 + R1 R2 + R2 R0) > 0` and `G(S) = R0 R1 R2 > 0` with
       `G(S)^2 = E1^6 + E2^6 + 2 E1^3 E2^3 T_3(c0)`;
    2. `G(Sa) - G(Sb) = ((Sa - Sb) * (Sa Sb ((Sa^2 - 3 A) + (Sb^2 - 3 A) + Sa Sb) + 3 (E1 - E2)^2 (E1 + E2)^2)) / (8 Sa Sb)`,
       proving strict monotonicity `G(Sb) < G(Sa) ↔ Sb < Sa` and `G(Sa) = G(Sb) ↔ Sa = Sb` to
       **all orders** in `E2 / E1`! -/
theorem m172_six_junction_all_order_t3_strict_monotonicity
    {F : Type u} [OrderedField F]
    {E1 E2 : F} (hE2 : (0 : F) < E2) (hGt : E2 < E1) :
    let A := sq E1 + sq E2
    let B := 2 * (E1 * E2)
    (∀ {c0 c1 c2 R0 R1 R2 : F},
      m172_IsZ3CosineTriple c0 c1 c2 →
      (0 : F) < R0 → (0 : F) < R1 → (0 : F) < R2 →
      sq R0 = A + B * c0 → sq R1 = A + B * c1 → sq R2 = A + B * c2 →
      let S := (R0 + R1) + R2
      (0 : F) < sq S - 3 * A ∧
      m172_z3StateG A B S = (R0 * R1) * R2 ∧
      sq (m172_z3StateG A B S) =
        (sq (E1 * sq E1) + sq (E2 * sq E2)) +
        2 * (((E1 * sq E1) * (E2 * sq E2)) * m172_chebT3 c0)) ∧
    (∀ {Sa Sb : F},
      (0 : F) < Sa → (0 : F) < Sb →
      (0 : F) < sq Sa - 3 * A → (0 : F) < sq Sb - 3 * A →
      m172_z3StateG A B Sa - m172_z3StateG A B Sb =
        ((Sa - Sb) * ((Sa * Sb) * (((sq Sa - 3 * A) + (sq Sb - 3 * A)) + Sa * Sb) +
          3 * (sq (E1 - E2) * sq (E1 + E2)))) / (m172_natF 8 * (Sa * Sb)) ∧
      (m172_z3StateG A B Sb < m172_z3StateG A B Sa ↔ Sb < Sa) ∧
      (m172_z3StateG A B Sa = m172_z3StateG A B Sb ↔ Sa = Sb)) := by
  dsimp only
  let A := sq E1 + sq E2
  let B := 2 * (E1 * E2)
  refine ⟨?_, ?_⟩
  · intro c0 c1 c2 R0 R1 R2 hZ hR0 hR1 hR2 hsq0 hsq1 hsq2
    let S := (R0 + R1) + R2
    have hResum := m172_six_junction_z3_cyclotomic_resummation E1 E2 hZ
    have he1 : (sq R0 + sq R1) + sq R2 = 3 * A := by
      rw [hsq0, hsq1, hsq2]
      exact hResum.1
    have he2 : (sq R0 * sq R1 + sq R1 * sq R2) + sq R2 * sq R0 =
        3 * sq A - (3 * sq B) / 4 := by
      rw [hsq0, hsq1, hsq2]
      exact hResum.2.1
    have he3 : (sq R0 * sq R1) * sq R2 =
        (sq (E1 * sq E1) + sq (E2 * sq E2)) +
        2 * (((E1 * sq E1) * (E2 * sq E2)) * m172_chebT3 c0) := by
      rw [hsq0, hsq1, hsq2]
      exact hResum.2.2
    have hS2_sub : sq S - 3 * A = 2 * ((R0 * R1 + R1 * R2) + R2 * R0) := by
      dsimp only [S]
      rw [m172_sq_sum3 R0 R1 R2, he1, add_comm (3 * A), add_sub_cancel]
    have hp2Pos : (0 : F) < (R0 * R1 + R1 * R2) + R2 * R0 :=
      add_pos (add_pos (OrderedField.mul_pos hR0 hR1) (OrderedField.mul_pos hR1 hR2))
        (OrderedField.mul_pos hR2 hR0)
    have hS2Pos : (0 : F) < sq S - 3 * A := by
      rw [hS2_sub]
      exact OrderedField.mul_pos two_pos hp2Pos
    have hG_eq : m172_z3StateG A B S = (R0 * R1) * R2 := by
      unfold m172_z3StateG
      rw [hS2_sub, mul_comm 2 ((R0 * R1 + R1 * R2) + R2 * R0),
          mul_div_cancel_right _ two_ne_zero]
      have hSqP2 : sq ((R0 * R1 + R1 * R2) + R2 * R0) =
          (3 * sq A - (3 * sq B) / 4) + (2 * S) * ((R0 * R1) * R2) := by
        rw [m172_sq_sum3 (R0 * R1) (R1 * R2) (R2 * R0),
            m172_sq_mul, m172_sq_mul, m172_sq_mul, he2]
        apply congrArg (fun z => (3 * sq A - (3 * sq B) / 4) + z)
        have hFactor : (((R0 * R1) * (R1 * R2) + (R1 * R2) * (R2 * R0)) +
            (R2 * R0) * (R0 * R1)) = S * ((R0 * R1) * R2) := by
          dsimp only [S]
          rw [add_mul (R0 + R1) R2 ((R0 * R1) * R2), add_mul R0 R1 ((R0 * R1) * R2)]
          have t1 : (R0 * R1) * (R1 * R2) = R1 * ((R0 * R1) * R2) := by
            rw [← mul_assoc (R0 * R1) R1 R2, mul_comm (R0 * R1) R1, mul_assoc]
          have t2 : (R1 * R2) * (R2 * R0) = R2 * ((R0 * R1) * R2) := by
            rw [mul_comm R2 R0, ← mul_assoc (R1 * R2) R0 R2,
                mul_comm (R1 * R2) R0, ← mul_assoc R0 R1 R2,
                mul_comm ((R0 * R1) * R2) R2]
          have t3 : (R2 * R0) * (R0 * R1) = R0 * ((R0 * R1) * R2) := by
            rw [mul_comm (R2 * R0) (R0 * R1), ← mul_assoc (R0 * R1) R2 R0,
                mul_comm ((R0 * R1) * R2) R0]
          rw [t1, t2, t3, add_comm (R1 * _ + R2 * _) (R0 * _), ← add_assoc]
        rw [hFactor, ← mul_assoc 2 S]
      have hSNe : 2 * S ≠ 0 :=
        mul_ne_zero two_ne_zero (ne_of_gt (add_pos (add_pos hR0 hR1) hR2))
      rw [hSqP2, add_comm (3 * sq A - (3 * sq B) / 4), add_sub_cancel,
          mul_comm (2 * S), mul_div_cancel_right _ hSNe]
    refine ⟨hS2Pos, hG_eq, ?_⟩
    rw [hG_eq, m172_sq_mul, m172_sq_mul]
    exact he3
  · intro Sa Sb hSa hSb hXa hXb
    let e1 := 3 * A
    let K  := 3 * (sq (E1 - E2) * sq (E1 + E2))
    have hE1Pos : (0 : F) < E1 := OrderedField.lt_trans hE2 hGt
    have hKPos  : (0 : F) < K :=
      OrderedField.mul_pos three_pos
        (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt (sub_pos_of_lt hGt)))
          (sq_pos_of_ne_zero (ne_of_gt (add_pos hE1Pos hE2))))
    have h8Pos  : (0 : F) < m172_natF 8 := m172_natF_succ_pos 7
    have h8Ne   : m172_natF 8 ≠ (0 : F) := ne_of_gt h8Pos
    have hSaNe  : Sa ≠ 0 := ne_of_gt hSa
    have hSbNe  : Sb ≠ 0 := ne_of_gt hSb
    have h8_42  : (m172_natF 8 : F) = 4 * 2 := by
      have h4 : (m172_natF 4 : F) = 4 := by
        show (((0 + 1) + 1) + 1) + 1 = (1 + 1) + (1 + 1)
        rw [zero_add, add_assoc (1 + 1) 1 1]
      have h2 : (m172_natF 2 : F) = 2 := by
        show (0 + 1) + 1 = 1 + 1
        rw [zero_add]
      rw [← h4, ← h2, ← m172_natF_mul 4 2]
    have h4e2 : 4 * (3 * sq A - (3 * sq B) / 4) = sq e1 + K := by
      dsimp only [e1, K, A, B]
      rw [m172_sq_mul 3 (sq E1 + sq E2), mul_sub 4 (3 * sq (sq E1 + sq E2)) _,
          mul_div_cancel_left (3 * sq (2 * (E1 * E2))) four_ne_zero]
      have h43 : (4 : F) * (3 * sq (sq E1 + sq E2)) =
          sq (3 : F) * sq (sq E1 + sq E2) + 3 * sq (sq E1 + sq E2) := by
        rw [← mul_assoc 4 3, mul_comm 4 3]
        have h4 : (4 : F) = 3 + 1 := by
          show (1 + 1) + (1 + 1) = ((1 + 1) + 1) + 1
          rw [add_assoc (1 + 1) 1 1]
        rw [h4, mul_add 3 3 1, mul_one, add_mul]
        rfl
      rw [h43, sub_eq_add_neg (sq (3 : F) * _ + _), add_assoc (sq (3 : F) * _), ← sub_eq_add_neg,
          ← mul_sub 3]
      apply congrArg (fun z => sq (3 : F) * sq (sq E1 + sq E2) + 3 * z)
      have hDiffAB : sq (sq E1 + sq E2) - sq (2 * (E1 * E2)) = sq (sq E1 - sq E2) := by
        rw [m172_sq_add, m172_sq_sub, m172_sq_mul 2 (E1 * E2), m172_sq_mul E1 E2]
        have h422 : sq (2 : F) * (sq E1 * sq E2) =
            2 * (sq E1 * sq E2) + 2 * (sq E1 * sq E2) := by
          unfold sq
          show ((1 + 1) * (1 + 1)) * _ = (1 + 1) * _ + (1 + 1) * _
          rw [mul_add (1 + 1) 1 1, mul_one, add_mul]
        rw [h422, sub_eq_add_neg ((sq (sq E1) + sq (sq E2)) + 2 * (sq E1 * sq E2)),
            neg_add, add_assoc (sq (sq E1) + sq (sq E2)),
            ← add_assoc (2 * (sq E1 * sq E2)), add_neg_cancel, zero_add, ← sub_eq_add_neg]
      rw [hDiffAB, ← m172_diff_sq E1 E2, m172_sq_mul]
    have hG_split : ∀ S : F, S ≠ 0 →
        m172_z3StateG A B S =
          (sq S * (sq S - 2 * e1) - K) / (m172_natF 8 * S) := by
      intro S hSNe
      unfold m172_z3StateG
      have h2S : 2 * S ≠ 0 := mul_ne_zero two_ne_zero hSNe
      have h8S : m172_natF 8 * S ≠ 0 := mul_ne_zero h8Ne hSNe
      apply Eq.symm
      apply m172_div_eq_of_mul_eq h8S
      rw [h8_42, mul_assoc (4 : F) 2 S,
          mul_assoc (4 : F) (2 * S),
          mul_div_cancel_left _ h2S, mul_sub 4]
      have h4sq : 4 * sq ((sq S - e1) / 2) = sq (sq S - e1) := by
        unfold sq
        rw [m172_div_mul_div _ _ two_ne_zero two_ne_zero]
        have h22 : (2 : F) * 2 = 4 := by
          show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
          rw [mul_add, mul_one]
        rw [h22, mul_div_cancel_left _ four_ne_zero]
      rw [h4sq, h4e2]
      have hSe1 : sq (sq S - e1) - sq e1 = sq S * (sq S - 2 * e1) := by
        rw [← m172_diff_sq (sq S - e1) e1, sub_add_cancel]
        have h2e : (2 : F) * e1 = e1 + e1 := by
          have h2 : (2 : F) = 1 + 1 := rfl
          rw [h2, add_mul, one_mul]
        rw [h2e, sub_eq_add_neg (sq S) (e1 + e1), neg_add, ← add_assoc,
            ← sub_eq_add_neg, ← sub_eq_add_neg, mul_comm]
      rw [sub_eq_add_neg (sq (sq S - e1)) (sq e1 + K), neg_add, ← add_assoc,
          ← sub_eq_add_neg (sq (sq S - e1)) (sq e1), hSe1, ← sub_eq_add_neg]
    have hFactDiff : m172_z3StateG A B Sa - m172_z3StateG A B Sb =
        ((Sa - Sb) * ((Sa * Sb) * (((sq Sa - e1) + (sq Sb - e1)) + Sa * Sb) + K)) /
        (m172_natF 8 * (Sa * Sb)) := by
      rw [hG_split Sa hSaNe, hG_split Sb hSbNe]
      have h8abNe : m172_natF 8 * (Sa * Sb) ≠ 0 :=
        mul_ne_zero h8Ne (mul_ne_zero hSaNe hSbNe)
      apply Eq.symm
      apply m172_div_eq_of_mul_eq h8abNe
      rw [mul_sub]
      have pA : (m172_natF 8 * (Sa * Sb)) *
          ((sq Sa * (sq Sa - 2 * e1) - K) / (m172_natF 8 * Sa)) =
          Sb * (sq Sa * (sq Sa - 2 * e1) - K) := by
        rw [← mul_assoc (m172_natF 8) Sa Sb, mul_comm (m172_natF 8 * Sa) Sb, mul_assoc Sb,
            mul_div_cancel_left _ (mul_ne_zero h8Ne hSaNe)]
      have pB : (m172_natF 8 * (Sa * Sb)) *
          ((sq Sb * (sq Sb - 2 * e1) - K) / (m172_natF 8 * Sb)) =
          Sa * (sq Sb * (sq Sb - 2 * e1) - K) := by
        rw [mul_comm Sa Sb, ← mul_assoc (m172_natF 8) Sb Sa, mul_comm (m172_natF 8 * Sb) Sa,
            mul_assoc Sa, mul_div_cancel_left _ (mul_ne_zero h8Ne hSbNe)]
      rw [pA, pB, mul_sub Sb, mul_sub Sa, m172_sub_sub_sub_comm]
      have hK_diff : Sb * K - Sa * K = -((Sa - Sb) * K) := by
        rw [← sub_mul Sb Sa K, ← neg_sub Sa Sb, neg_mul]
      have hMain_diff : Sb * (sq Sa * (sq Sa - 2 * e1)) - Sa * (sq Sb * (sq Sb - 2 * e1)) =
          (Sa - Sb) * ((Sa * Sb) * (((sq Sa - e1) + (sq Sb - e1)) + Sa * Sb)) := by
        have hSplitSa : sq Sa = Sa * Sa := rfl
        have hSplitSb : sq Sb = Sb * Sb := rfl
        have qA : Sb * (sq Sa * (sq Sa - 2 * e1)) =
            (Sa * Sb) * (Sa * sq Sa - (2 * e1) * Sa) := by
          calc Sb * (sq Sa * (sq Sa - 2 * e1))
            _ = (Sb * (Sa * Sa)) * (sq Sa - 2 * e1) := by
                rw [← mul_assoc Sb (sq Sa), hSplitSa]
            _ = ((Sa * Sb) * Sa) * (sq Sa - 2 * e1) := by
                rw [mul_comm Sb (Sa * Sa), mul_assoc Sa Sa Sb,
                    mul_comm Sa Sb, ← mul_assoc Sa Sb Sa, mul_comm Sa Sb]
            _ = (Sa * Sb) * (Sa * (sq Sa - 2 * e1)) := mul_assoc (Sa * Sb) Sa _
            _ = (Sa * Sb) * (Sa * sq Sa - (2 * e1) * Sa) := by
                rw [mul_sub Sa (sq Sa) (2 * e1), mul_comm Sa (2 * e1)]
        have qB : Sa * (sq Sb * (sq Sb - 2 * e1)) =
            (Sa * Sb) * (Sb * sq Sb - (2 * e1) * Sb) := by
          calc Sa * (sq Sb * (sq Sb - 2 * e1))
            _ = (Sa * (Sb * Sb)) * (sq Sb - 2 * e1) := by
                rw [← mul_assoc Sa (sq Sb), hSplitSb]
            _ = ((Sa * Sb) * Sb) * (sq Sb - 2 * e1) := by
                rw [← mul_assoc Sa Sb Sb]
            _ = (Sa * Sb) * (Sb * (sq Sb - 2 * e1)) := mul_assoc (Sa * Sb) Sb _
            _ = (Sa * Sb) * (Sb * sq Sb - (2 * e1) * Sb) := by
                rw [mul_sub Sb (sq Sb) (2 * e1), mul_comm Sb (2 * e1)]
        rw [qA, qB, ← mul_sub (Sa * Sb), m172_sub_sub_sub_comm,
            ← m172_diff_cube Sa Sb, ← mul_sub (2 * e1) Sa Sb,
            mul_comm (Sa - Sb) ((sq Sa + sq Sb) + Sa * Sb),
            ← sub_mul ((sq Sa + sq Sb) + Sa * Sb) (2 * e1) (Sa - Sb),
            mul_comm _ (Sa - Sb), ← mul_assoc (Sa * Sb) (Sa - Sb),
            mul_comm (Sa * Sb) (Sa - Sb), mul_assoc (Sa - Sb) (Sa * Sb)]
        apply congrArg (fun z => (Sa - Sb) * ((Sa * Sb) * z))
        have h2e : (2 : F) * e1 = e1 + e1 := by
          have h2 : (2 : F) = 1 + 1 := rfl
          rw [h2, add_mul, one_mul]
        rw [h2e, sub_eq_add_neg ((sq Sa + sq Sb) + Sa * Sb) (e1 + e1), neg_add,
            add_comm ((sq Sa + sq Sb) + Sa * Sb) (-e1 + -e1),
            ← add_assoc (-e1 + -e1) (sq Sa + sq Sb) (Sa * Sb),
            add_add_add_comm (-e1) (-e1) (sq Sa) (sq Sb),
            add_comm (-e1) (sq Sa), add_comm (-e1) (sq Sb),
            ← sub_eq_add_neg, ← sub_eq_add_neg]
      rw [hMain_diff, hK_diff, sub_eq_add_neg, neg_neg, ← mul_add (Sa - Sb)]
    have hBracketPos : (0 : F) <
        (Sa * Sb) * (((sq Sa - e1) + (sq Sb - e1)) + Sa * Sb) + K :=
      add_pos (OrderedField.mul_pos (OrderedField.mul_pos hSa hSb)
        (add_pos (add_pos hXa hXb) (OrderedField.mul_pos hSa hSb))) hKPos
    have hDenPos : (0 : F) < m172_natF 8 * (Sa * Sb) :=
      OrderedField.mul_pos h8Pos (OrderedField.mul_pos hSa hSb)
    refine ⟨hFactDiff, ?_, ?_⟩
    · constructor
      · intro hGlt
        have hDiffPos : (0 : F) < m172_z3StateG A B Sa - m172_z3StateG A B Sb :=
          sub_pos_of_lt hGlt
        rw [hFactDiff] at hDiffPos
        cases OrderedField.lt_trichotomy Sb Sa with
        | inl hlt => exact hlt
        | inr hr =>
          cases hr with
          | inl heq =>
            rw [heq, sub_self, zero_mul, div_eq_mul_inv, zero_mul] at hDiffPos
            exact False.elim (OrderedField.lt_irrefl 0 hDiffPos)
          | inr hgt =>
            have hneg_num : (0 : F) < (Sb - Sa) *
                ((Sa * Sb) * (((sq Sa - e1) + (sq Sb - e1)) + Sa * Sb) + K) :=
              OrderedField.mul_pos (sub_pos_of_lt hgt) hBracketPos
            have hq_pos : (0 : F) < ((Sb - Sa) *
                ((Sa * Sb) * (((sq Sa - e1) + (sq Sb - e1)) + Sa * Sb) + K)) /
                (m172_natF 8 * (Sa * Sb)) := div_pos hneg_num hDenPos
            have hsum0 := add_pos hDiffPos hq_pos
            rw [← m172_add_div, ← add_mul (Sa - Sb) (Sb - Sa),
                ← neg_sub Sb Sa, neg_add_cancel, zero_mul, div_eq_mul_inv, zero_mul] at hsum0
            exact False.elim (OrderedField.lt_irrefl 0 hsum0)
      · intro hSlt
        apply lt_of_sub_pos
        rw [hFactDiff]
        exact div_pos (OrderedField.mul_pos (sub_pos_of_lt hSlt) hBracketPos) hDenPos
    · constructor
      · intro hGEq
        have hDiff0 : m172_z3StateG A B Sa - m172_z3StateG A B Sb = 0 :=
          sub_eq_zero_iff.mpr hGEq
        rw [hFactDiff] at hDiff0
        have hMul0 : ((Sa - Sb) *
            ((Sa * Sb) * (((sq Sa - e1) + (sq Sb - e1)) + Sa * Sb) + K)) = 0 := by
          calc (Sa - Sb) * ((Sa * Sb) * (((sq Sa - e1) + (sq Sb - e1)) + Sa * Sb) + K)
            _ = (m172_natF 8 * (Sa * Sb)) *
                (((Sa - Sb) * ((Sa * Sb) * (((sq Sa - e1) + (sq Sb - e1)) + Sa * Sb) + K)) /
                 (m172_natF 8 * (Sa * Sb))) :=
                (mul_div_cancel_left _ (ne_of_gt hDenPos)).symm
            _ = 0 := by rw [hDiff0, mul_zero]
        have hSub0 : Sa - Sb = 0 := by
          apply eq_of_mul_right_cancel (ne_of_gt hBracketPos)
          rw [hMul0, zero_mul]
        exact sub_eq_zero_iff.mp hSub0
      · intro hSEq
        rw [hSEq]

/-- **Theorem 13 (`m172_master_hodge_and_eisenstein_z3_witness`)**:
    Unified Concrete Rational & Eisenstein Master Witness over Arbitrary `OrderedField F`:
    1. On the asymmetric 2-loop capacitive mesh `C = (1, 9, 3, 6)`, `Δ_C = 108`,
       `W_irr,1 = (3/4, -1/4, -1/2, 1/4)`, naive chord error is `-9 < 0`, and single-loop
       `9/10` exceeds `3/4` by `3/20 > 0`;
    2. On the 6-element Eisenstein `Z_3` triskelion `(E1, E2) = (8, 3)` (`A = 73, B = 48`),
       at the rational `Z_3` vacuum `t = 0 ↦ (1, -1/2, -1/2)` (`T_3 = 1`), arm energies are exact
       integers `(R0, R1, R2) = (11, 7, 7)` with total energy `-S = -25` and
       `G(25) = 539 = 8^3 + 3^3`, strictly exceeding the barrier peak `t = 1/3 ↦ (1/2, -1, 1/2)`
       (`T_3 = -1`) where `r0 r1 r2 = 485^2 = (8^3 - 3^3)^2 < 539^2`. -/
theorem m172_master_hodge_and_eisenstein_z3_witness
    {F : Type u} [OrderedField F] :
    let C : m172_CapMesh4 F :=
      { C1 := m172_natF 1, C2 := m172_natF 9, C3 := m172_natF 3, C4 := m172_natF 6 }
    let E1 : F := m172_natF 8
    let E2 : F := m172_natF 3
    let A  : F := sq E1 + sq E2
    let B  : F := 2 * (E1 * E2)
    m172_hodgeDenom C = m172_natF 108 ∧
    (m172_wIrr C).col1 =
      { x1 := 3 / 4, x2 := -(1 / 4), x3 := -(1 / 2), x4 := 1 / 4 } ∧
    (m172_cutsetD (m172_mulCap4 C (m172_wChord (F := F)).col1)).u1 = -(m172_natF 9) ∧
    (0 : F) < C.C2 / (C.C1 + C.C2) - (m172_wIrr C).col1.x1 ∧
    m172_z3RationalC0 (0 : F) = 1 ∧
    m172_z3RationalC1 (0 : F) = -(1 / 2) ∧
    m172_z3RationalC2 (0 : F) = -(1 / 2) ∧
    sq (m172_natF 11 : F) = A + B * m172_z3RationalC0 (0 : F) ∧
    sq (m172_natF 7 : F)  = A + B * m172_z3RationalC1 (0 : F) ∧
    m172_z3StateG A B (m172_natF 25) = m172_natF 539 ∧
    ((A + B * m172_z3RationalC0 ((1 : F) / 3)) *
     (A + B * m172_z3RationalC1 ((1 : F) / 3))) *
     (A + B * m172_z3RationalC2 ((1 : F) / 3)) = sq (m172_natF 485 : F) ∧
    sq (m172_natF 485 : F) < sq (m172_natF 539 : F) := by
  let C : m172_CapMesh4 F :=
    { C1 := m172_natF 1, C2 := m172_natF 9, C3 := m172_natF 3, C4 := m172_natF 6 }
  let E1 : F := m172_natF 8
  let E2 : F := m172_natF 3
  let A  : F := sq E1 + sq E2
  let B  : F := 2 * (E1 * E2)
  have h1Nat : (m172_natF 1 : F) = 1 := zero_add 1
  have h2Nat : (m172_natF 2 : F) = 2 := by
    show (0 + 1) + 1 = 1 + 1
    rw [zero_add]
  have h3Nat : (m172_natF 3 : F) = 3 := by
    show ((0 + 1) + 1) + 1 = (1 + 1) + 1
    rw [zero_add]
  have h4Nat : (m172_natF 4 : F) = 4 := by
    show (((0 + 1) + 1) + 1) + 1 = (1 + 1) + (1 + 1)
    rw [zero_add, add_assoc (1 + 1) 1 1]
  have hDen108 : m172_hodgeDenom C = m172_natF 108 := by
    show (m172_natF 1 + m172_natF 9) * (m172_natF 3 + m172_natF 6) +
         m172_natF 3 * m172_natF 6 = m172_natF 108
    rw [← m172_natF_add 1 9, ← m172_natF_add 3 6,
        ← m172_natF_mul 10 9, ← m172_natF_mul 3 6, ← m172_natF_add 90 18]
  have h27Ne : (m172_natF 27 : F) ≠ 0 := ne_of_gt (m172_natF_succ_pos 26)
  have h54Ne : (m172_natF 54 : F) ≠ 0 := ne_of_gt (m172_natF_succ_pos 53)
  have hCol1 : (m172_wIrr C).col1 =
      { x1 := 3 / 4, x2 := -(1 / 4), x3 := -(1 / 2), x4 := 1 / 4 } := by
    unfold m172_wIrr
    dsimp only
    rw [hDen108]
    apply m172_branch4_ext
    · show (m172_natF 9 * (m172_natF 3 + m172_natF 6)) / m172_natF 108 = 3 / 4
      rw [← m172_natF_add 3 6, ← m172_natF_mul 9 9]
      have h81 : (m172_natF 81 : F) = m172_natF 27 * 3 := by
        rw [← h3Nat, ← m172_natF_mul 27 3]
      have h108 : (m172_natF 108 : F) = m172_natF 27 * 4 := by
        rw [← h4Nat, ← m172_natF_mul 27 4]
      rw [h81, h108]
      apply m172_div_eq_of_mul_eq (mul_ne_zero h27Ne four_ne_zero)
      rw [mul_assoc (m172_natF 27) 4, mul_div_cancel_left 3 four_ne_zero]
    · apply congrArg Neg.neg
      show (m172_natF 1 * (m172_natF 3 + m172_natF 6) + m172_natF 3 * m172_natF 6) /
           m172_natF 108 = 1 / 4
      rw [← m172_natF_add 3 6, ← m172_natF_mul 1 9, ← m172_natF_mul 3 6, ← m172_natF_add 9 18]
      have h108 : (m172_natF 108 : F) = m172_natF 27 * 4 := by
        rw [← h4Nat, ← m172_natF_mul 27 4]
      rw [h108]
      apply m172_div_eq_of_mul_eq (mul_ne_zero h27Ne four_ne_zero)
      rw [mul_assoc (m172_natF 27) 4, mul_div_cancel_left 1 four_ne_zero, mul_one]
    · apply congrArg Neg.neg
      show (m172_natF 9 * m172_natF 6) / m172_natF 108 = 1 / 2
      rw [← m172_natF_mul 9 6]
      have h108 : (m172_natF 108 : F) = m172_natF 54 * 2 := by
        rw [← h2Nat, ← m172_natF_mul 54 2]
      rw [h108]
      apply m172_div_eq_of_mul_eq (mul_ne_zero h54Ne two_ne_zero)
      rw [mul_assoc (m172_natF 54) 2, mul_div_cancel_left 1 two_ne_zero, mul_one]
    · show (m172_natF 9 * m172_natF 3) / m172_natF 108 = 1 / 4
      rw [← m172_natF_mul 9 3]
      have h108 : (m172_natF 108 : F) = m172_natF 27 * 4 := by
        rw [← h4Nat, ← m172_natF_mul 27 4]
      rw [h108]
      apply m172_div_eq_of_mul_eq (mul_ne_zero h27Ne four_ne_zero)
      rw [mul_assoc (m172_natF 27) 4, mul_div_cancel_left 1 four_ne_zero, mul_one]
  have hThm5 := m172_nonlocal_multiloop_crosstalk_and_single_loop_formula_failure C
    (m172_natF_succ_pos 0) (m172_natF_succ_pos 8) (m172_natF_succ_pos 2) (m172_natF_succ_pos 5)
  have hc0_0 : m172_z3RationalC0 (0 : F) = 1 := by
    unfold m172_z3RationalC0 sq
    rw [mul_zero, mul_zero, sub_zero, add_zero]
    exact m172_div_eq_of_mul_eq (ne_of_gt OrderedField.zero_lt_one) (mul_one 1)
  have hc1_0 : m172_z3RationalC1 (0 : F) = -(1 / 2) := by
    unfold m172_z3RationalC1 sq
    rw [mul_zero, mul_zero, mul_zero, sub_self, add_zero, mul_one,
        sub_eq_add_neg 0 1, zero_add, ← m172_neg_div]
  have hc2_0 : m172_z3RationalC2 (0 : F) = -(1 / 2) := by
    unfold m172_z3RationalC2 sq
    rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero, mul_one,
        sub_eq_add_neg 0 1, zero_add, ← m172_neg_div]
  have hA73 : A = m172_natF 73 := by
    show m172_natF 8 * m172_natF 8 + m172_natF 3 * m172_natF 3 = m172_natF 73
    rw [← m172_natF_mul 8 8, ← m172_natF_mul 3 3, ← m172_natF_add 64 9]
  have hB48 : B = m172_natF 48 := by
    show 2 * (m172_natF 8 * m172_natF 3) = m172_natF 48
    rw [← h2Nat, ← m172_natF_mul 8 3, ← m172_natF_mul 2 24]
  have hR0_11 : sq (m172_natF 11 : F) = A + B * m172_z3RationalC0 (0 : F) := by
    rw [hc0_0, mul_one, hA73, hB48]
    unfold sq
    rw [← m172_natF_mul 11 11, ← m172_natF_add 73 48]
  have hR1_7 : sq (m172_natF 7 : F) = A + B * m172_z3RationalC1 (0 : F) := by
    rw [hc1_0, mul_neg, m172_mul_div_assoc, mul_one, hA73, hB48]
    have h48_2 : (m172_natF 48 : F) / 2 = m172_natF 24 := by
      apply m172_div_eq_of_mul_eq two_ne_zero
      rw [← h2Nat, ← m172_natF_mul 2 24]
    rw [h48_2, ← sub_eq_add_neg]
    have h73 : (m172_natF 73 : F) = m172_natF 24 + m172_natF 49 := m172_natF_add 24 49
    unfold sq
    rw [← m172_natF_mul 7 7, h73, add_comm (m172_natF 24) (m172_natF 49), add_sub_cancel]
  have hR2_7 : sq (m172_natF 7 : F) = A + B * m172_z3RationalC2 (0 : F) := by
    rw [hc2_0, ← hc1_0]
    exact hR1_7
  have hZ0 := (m172_z3_rational_cosine_variety_emergent_bounds_and_triality (F := F)).1 (0 : F)
  have hE2LtE1 : E2 < E1 := by
    apply lt_of_sub_pos
    show (0 : F) < m172_natF 8 - m172_natF 3
    have h8 : (m172_natF 8 : F) = m172_natF 3 + m172_natF 5 := m172_natF_add 3 5
    rw [h8, add_comm (m172_natF 3) (m172_natF 5), add_sub_cancel]
    exact m172_natF_succ_pos 4
  have hMono := (m172_six_junction_all_order_t3_strict_monotonicity
    (m172_natF_succ_pos 2) hE2LtE1).1 hZ0.2
    (m172_natF_succ_pos 10) (m172_natF_succ_pos 6) (m172_natF_succ_pos 6)
    hR0_11 hR1_7 hR2_7
  have hS25 : ((m172_natF 11 : F) + m172_natF 7) + m172_natF 7 = m172_natF 25 := by
    rw [← m172_natF_add 11 7, ← m172_natF_add 18 7]
  have hProd539 : ((m172_natF 11 : F) * m172_natF 7) * m172_natF 7 = m172_natF 539 := by
    rw [← m172_natF_mul 11 7, ← m172_natF_mul 77 7]
  have hG25 : m172_z3StateG A B (m172_natF 25) = m172_natF 539 := by
    have hG := hMono.2.1
    rw [hS25, hProd539] at hG
    exact hG
  have hc0_third : m172_z3RationalC0 ((1 : F) / 3) = 1 / 2 := by
    unfold m172_z3RationalC0 sq
    have h3Ne : (3 : F) ≠ 0 := ne_of_gt three_pos
    have h3sq : (3 : F) * (((1 : F) / 3) * ((1 : F) / 3)) = (1 : F) / 3 := by
      rw [← mul_assoc (3 : F) ((1 : F) / 3) ((1 : F) / 3),
          mul_div_cancel_left (1 : F) h3Ne, one_mul]
    rw [h3sq]
    have hnum : (1 : F) - (1 : F) / 3 = (2 : F) / 3 := by
      apply Eq.symm
      apply m172_div_eq_of_mul_eq h3Ne
      rw [mul_sub (3 : F) 1 ((1 : F) / 3), mul_one, mul_div_cancel_left (1 : F) h3Ne]
      have h3 : (3 : F) = 1 + 2 := add_assoc 1 1 1
      rw [h3, add_comm (1 : F) 2, add_sub_cancel]
    have hden : (1 : F) + (1 : F) / 3 = (4 : F) / 3 := by
      apply Eq.symm
      apply m172_div_eq_of_mul_eq h3Ne
      rw [mul_add (3 : F) 1 ((1 : F) / 3), mul_one, mul_div_cancel_left (1 : F) h3Ne]
      show ((1 : F) + 1 + 1) + 1 = (1 + 1) + (1 + 1)
      rw [add_assoc (1 + 1) 1 1]
    rw [hnum, hden]
    apply m172_div_eq_of_mul_eq (ne_of_gt (div_pos four_pos three_pos))
    rw [m172_div_mul_div (4 : F) 1 h3Ne two_ne_zero, mul_one]
    apply m172_div_eq_of_mul_eq (mul_ne_zero h3Ne two_ne_zero)
    rw [mul_comm (3 : F) 2, mul_assoc (2 : F) 3, mul_div_cancel_left (2 : F) h3Ne]
    show (2 : F) * 2 = 4
    show ((1 : F) + 1) * (1 + 1) = (1 + 1) + (1 + 1)
    rw [mul_add, mul_one]
  have hT3_half : m172_chebT3 ((1 : F) / 2) = -1 := by
    unfold m172_chebT3 sq
    rw [m172_div_mul_div 1 1 two_ne_zero two_ne_zero, mul_one]
    have h22 : (2 : F) * 2 = 4 := by
      show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
      rw [mul_add, mul_one]
    rw [h22, ← mul_assoc 4 (1 / 2) (1 / 4), mul_comm 4 (1 / 2),
        mul_assoc (1 / 2) 4 (1 / 4), mul_div_cancel_left 1 four_ne_zero, mul_one,
        m172_mul_div_assoc 3 1 2, mul_one, ← m172_sub_div]
    apply m172_div_eq_of_mul_eq two_ne_zero
    rw [mul_neg, mul_one]
    have h3 : (3 : F) = 1 + 2 := add_assoc 1 1 1
    rw [h3, sub_eq_add_neg 1 (1 + 2), neg_add, ← add_assoc 1 (-1) (-2),
        add_neg_cancel, zero_add]
  have hZ_third := (m172_z3_rational_cosine_variety_emergent_bounds_and_triality (F := F)).1
    ((1 : F) / 3)
  have hResum_third := (m172_six_junction_z3_cyclotomic_resummation E1 E2 hZ_third.2).2.2
  have hBarrier485 : ((A + B * m172_z3RationalC0 ((1 : F) / 3)) *
      (A + B * m172_z3RationalC1 ((1 : F) / 3))) *
      (A + B * m172_z3RationalC2 ((1 : F) / 3)) = sq (m172_natF 485 : F) := by
    rw [hResum_third, hc0_third, hT3_half, mul_neg, mul_one, mul_neg 2, ← sub_eq_add_neg]
    have hCubediff : (sq (E1 * sq E1) + sq (E2 * sq E2)) -
        2 * ((E1 * sq E1) * (E2 * sq E2)) = sq (E1 * sq E1 - E2 * sq E2) :=
      (m172_sq_sub (E1 * sq E1) (E2 * sq E2)).symm
    rw [hCubediff]
    have h512_27 : E1 * sq E1 - E2 * sq E2 = m172_natF 485 := by
      show m172_natF 8 * (m172_natF 8 * m172_natF 8) -
           m172_natF 3 * (m172_natF 3 * m172_natF 3) = m172_natF 485
      rw [← m172_natF_mul 8 8, ← m172_natF_mul 8 64,
          ← m172_natF_mul 3 3, ← m172_natF_mul 3 9]
      have h512 : (m172_natF 512 : F) = m172_natF 27 + m172_natF 485 := m172_natF_add 27 485
      rw [h512, add_comm (m172_natF 27) (m172_natF 485), add_sub_cancel]
    rw [h512_27]
  have h485Lt539 : sq (m172_natF 485 : F) < sq (m172_natF 539 : F) := by
    apply lt_of_sub_pos
    rw [← m172_diff_sq]
    have hSub : (m172_natF 539 : F) - m172_natF 485 = m172_natF 54 := by
      have h539 : (m172_natF 539 : F) = m172_natF 485 + m172_natF 54 := m172_natF_add 485 54
      rw [h539, add_comm (m172_natF 485) (m172_natF 54), add_sub_cancel]
    rw [hSub, ← m172_natF_add 539 485]
    exact OrderedField.mul_pos (m172_natF_succ_pos 53) (m172_natF_succ_pos 1023)
  exact ⟨hDen108, hCol1, hThm5.2.2.1, hThm5.2.2.2.2.2,
    hc0_0, hc1_0, hc2_0, hR0_11, hR1_7, hG25, hBarrier485, h485Lt539⟩

end M172MultiLoopHodgeFluxGaugeChebyshevZ3Module
