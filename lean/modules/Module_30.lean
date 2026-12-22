/-! ## Module 30: Emergent 3D Staggered Maxwell Yee-Space Cohomology (`div3D ∘ curl3D = 0`), Magnetic Monopole Invariance, & 6-Field `Nx × Ny × Nz` 3D Volume Poynting Theorem -/

section ThreeDimMaxwellYeeSpaceModule

variable {F : Type u} [OrderedField F]

/-- Local helper: left-commutativity of addition `a + (b + c) = b + (a + c)` over `OrderedField F`. -/
private theorem m27_add_left_comm (a b c : F) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc a b c, add_comm a b, add_assoc b a c]

/-- Local helper: right-commutativity of addition `(a + b) + c = (a + c) + b` over `OrderedField F`. -/
private theorem m27_add_right_comm (a b c : F) : (a + b) + c = (a + c) + b := by
  rw [add_assoc a b c, add_comm b c, ← add_assoc a c b]

/-- Local helper: discrete Schwarz mixed-difference commutation `(a - b) - (c - d) = (a - c) - (b - d)`. -/
private theorem m27_sub_sub_sub_comm (a b c d : F) :
    (a - b) - (c - d) = (a - c) - (b - d) := by
  calc (a - b) - (c - d)
    _ = (a + (-b)) + (-(c - d)) := by rw [sub_eq_add_neg (a - b) (c - d), sub_eq_add_neg a b]
    _ = (a + (-b)) + (d + (-c)) := by rw [neg_sub c d, sub_eq_add_neg d c]
    _ = (a + (-b)) + ((-c) + d) := by rw [add_comm d (-c)]
    _ = (a + (-c)) + ((-b) + d) := add_add_add_comm a (-b) (-c) d
    _ = (a - c) + (d - b) := by
        rw [← sub_eq_add_neg a c, add_comm (-b) d, ← sub_eq_add_neg d b]
    _ = (a - c) - (b - d) := by rw [← neg_sub b d, ← sub_eq_add_neg (a - c) (b - d)]

/-- Local helper: exact 3-term cyclic difference cancellation `((A - B) + (C - A)) + (B - C) = 0`. -/
theorem m27_cyclic_three_sub_zero (A B C : F) :
    ((A - B) + (C - A)) + (B - C) = 0 := by
  rw [add_comm (A - B) (C - A), sub_add_sub_cancel C A B, sub_add_sub_cancel C B C, sub_self]

/-- Local helper: `(-a) - (-b) = -(a - b)` over `OrderedField F`. -/
private theorem m27_neg_sub_neg (a b : F) : (-a) - (-b) = -(a - b) := by
  rw [sub_eq_add_neg (-a) (-b), neg_neg b, add_comm (-a) b, ← sub_eq_add_neg b a, neg_sub a b]

/-- Local helper: 3-component vector difference `((a1 + b1) + c1) - ((a0 + b0) + c0)`. -/
theorem m27_three_sub_decomp (a1 b1 c1 a0 b0 c0 : F) :
    ((a1 + b1) + c1) - ((a0 + b0) + c0) = ((a1 - a0) + (b1 - b0)) + (c1 - c0) := by
  rw [← sub_add_sub_comm (a1 + b1) (a0 + b0) c1 c0,
      ← sub_add_sub_comm a1 a0 b1 b0]

/-- Local helper: 3-component pairwise sum zip `((d1 + d2) + d3) + ((q1 + q2) + q3)`. -/
theorem m27_three_add_pair (d1 d2 d3 q1 q2 q3 : F) :
    ((d1 + d2) + d3) + ((q1 + q2) + q3) = ((d1 + q1) + (d2 + q2)) + (d3 + q3) := by
  rw [add_add_add_comm (d1 + d2) d3 (q1 + q2) q3,
      add_add_add_comm d1 d2 q1 q2]

/-! ### 30.1 Explicit 3D Staggered Maxwell Yee Operators & `div3D ∘ curl3D = 0` -/

/-- 3D staggered primal curl $x$-component `(∇ × E)_x = ∂_y E_z - ∂_z E_y` on `(x, y, z) : Nat³`. -/
def yee3dCurlX (Ey Ez : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  (Ez x (y + 1) z - Ez x y z) - (Ey x y (z + 1) - Ey x y z)

/-- 3D staggered primal curl $y$-component `(∇ × E)_y = ∂_z E_x - ∂_x E_z` on `(x, y, z) : Nat³`. -/
def yee3dCurlY (Ez Ex : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  (Ex x y (z + 1) - Ex x y z) - (Ez (x + 1) y z - Ez x y z)

/-- 3D staggered primal curl $z$-component `(∇ × E)_z = ∂_x E_y - ∂_y E_x` on `(x, y, z) : Nat³`. -/
def yee3dCurlZ (Ex Ey : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  (Ey (x + 1) y z - Ey x y z) - (Ex x (y + 1) z - Ex x y z)

/-- 3D staggered primal divergence `∇ · B = ∂_x B_x + ∂_y B_y + ∂_z B_z` on `(x, y, z) : Nat³`. -/
def yee3dDiv (Bx By Bz : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  ((Bx (x + 1) y z - Bx x y z) + (By x (y + 1) z - By x y z)) + (Bz x y (z + 1) - Bz x y z)

/-- **Theorem 30.1 (`emergent_yee3d_div_curl_zero`)**:
    Exact 3D staggered Maxwell Yee-space cochain nilpotency (`div3D ∘ curl3D = 0`):
    For EVERY 3D discrete electric field `(Ex, Ey, Ez : Nat → Nat → Nat → F)` and EVERY voxel
    `(x, y, z : Nat)`, all 12 finite-difference terms in
    `yee3dDiv (yee3dCurlX Ey Ez) (yee3dCurlY Ez Ex) (yee3dCurlZ Ex Ey) x y z` cancel identically! -/
theorem emergent_yee3d_div_curl_zero
    (Ex Ey Ez : Nat → Nat → Nat → F) (x y z : Nat) :
    yee3dDiv (yee3dCurlX Ey Ez) (yee3dCurlY Ez Ex) (yee3dCurlZ Ex Ey) x y z = 0 := by
  unfold yee3dDiv yee3dCurlX yee3dCurlY yee3dCurlZ
  let dxyEz := (Ez (x + 1) (y + 1) z - Ez (x + 1) y z) - (Ez x (y + 1) z - Ez x y z)
  let dxzEy := (Ey (x + 1) y (z + 1) - Ey (x + 1) y z) - (Ey x y (z + 1) - Ey x y z)
  let dyzEx := (Ex x (y + 1) (z + 1) - Ex x (y + 1) z) - (Ex x y (z + 1) - Ex x y z)
  have h_bx :
      ((Ez (x + 1) (y + 1) z - Ez (x + 1) y z) - (Ey (x + 1) y (z + 1) - Ey (x + 1) y z)) -
      ((Ez x (y + 1) z - Ez x y z) - (Ey x y (z + 1) - Ey x y z)) =
        dxyEz - dxzEy :=
    m27_sub_sub_sub_comm _ _ _ _
  have h_by :
      ((Ex x (y + 1) (z + 1) - Ex x (y + 1) z) - (Ez (x + 1) (y + 1) z - Ez x (y + 1) z)) -
      ((Ex x y (z + 1) - Ex x y z) - (Ez (x + 1) y z - Ez x y z)) =
        dyzEx - dxyEz := by
    rw [m27_sub_sub_sub_comm
          (Ex x (y + 1) (z + 1) - Ex x (y + 1) z)
          (Ez (x + 1) (y + 1) z - Ez x (y + 1) z)
          (Ex x y (z + 1) - Ex x y z)
          (Ez (x + 1) y z - Ez x y z),
        m27_sub_sub_sub_comm
          (Ez (x + 1) (y + 1) z) (Ez x (y + 1) z) (Ez (x + 1) y z) (Ez x y z)]
  have h_bz :
      ((Ey (x + 1) y (z + 1) - Ey x y (z + 1)) - (Ex x (y + 1) (z + 1) - Ex x y (z + 1))) -
      ((Ey (x + 1) y z - Ey x y z) - (Ex x (y + 1) z - Ex x y z)) =
        dxzEy - dyzEx := by
    rw [m27_sub_sub_sub_comm
          (Ey (x + 1) y (z + 1) - Ey x y (z + 1))
          (Ex x (y + 1) (z + 1) - Ex x y (z + 1))
          (Ey (x + 1) y z - Ey x y z)
          (Ex x (y + 1) z - Ex x y z),
        m27_sub_sub_sub_comm
          (Ey (x + 1) y (z + 1)) (Ey x y (z + 1)) (Ey (x + 1) y z) (Ey x y z),
        m27_sub_sub_sub_comm
          (Ex x (y + 1) (z + 1)) (Ex x y (z + 1)) (Ex x (y + 1) z) (Ex x y z)]
  rw [h_bx, h_by, h_bz]
  exact m27_cyclic_three_sub_zero dxyEz dxzEy dyzEx

/-- Local helper: linearity of `yee3dDiv` over vector field subtraction. -/
theorem m27_yee3dDiv_sub
    (Ax1 Ay1 Az1 Ax0 Ay0 Az0 : Nat → Nat → Nat → F) (x y z : Nat) :
    yee3dDiv Ax1 Ay1 Az1 x y z - yee3dDiv Ax0 Ay0 Az0 x y z =
      yee3dDiv
        (fun i j k => Ax1 i j k - Ax0 i j k)
        (fun i j k => Ay1 i j k - Ay0 i j k)
        (fun i j k => Az1 i j k - Az0 i j k) x y z := by
  unfold yee3dDiv
  rw [m27_three_sub_decomp,
      m27_sub_sub_sub_comm (Ax1 (x + 1) y z) (Ax1 x y z) (Ax0 (x + 1) y z) (Ax0 x y z),
      m27_sub_sub_sub_comm (Ay1 x (y + 1) z) (Ay1 x y z) (Ay0 x (y + 1) z) (Ay0 x y z),
      m27_sub_sub_sub_comm (Az1 x y (z + 1)) (Az1 x y z) (Az0 x y (z + 1)) (Az0 x y z)]

/-! ### 30.2 Emergent 3D Magnetic Monopole Invariance & Dual Charge Continuity -/

/-- **Theorem 30.2a (`emergent_yee3d_magnetic_monopole_invariance`)**:
    If `(Bx1, By1, Bz1)` evolves from `(Bx0, By0, Bz0)` via 3D discrete Faraday induction
    `Bx1 x y z - Bx0 x y z = -(dt * yee3dCurlX Ey_bar Ez_bar x y z)` (and cyclic `By1`, `Bz1`)
    for ALL `x y z : Nat` — even in arbitrary inhomogeneous, anisotropic, nonlinear, saturating,
    or hysteretic 3D media! — then `yee3dDiv Bx1 By1 Bz1 x y z = yee3dDiv Bx0 By0 Bz0 x y z`
    identically, and hence `yee3dDiv Bx0 By0 Bz0 x y z = 0 → yee3dDiv Bx1 By1 Bz1 x y z = 0`
    for every time step `dt`! -/
theorem emergent_yee3d_magnetic_monopole_invariance
    (dt : F)
    (Bx0 By0 Bz0 Bx1 By1 Bz1 Ex_bar Ey_bar Ez_bar : Nat → Nat → Nat → F)
    (h_faraday_x : ∀ x y z : Nat, Bx1 x y z - Bx0 x y z = -(dt * yee3dCurlX Ey_bar Ez_bar x y z))
    (h_faraday_y : ∀ x y z : Nat, By1 x y z - By0 x y z = -(dt * yee3dCurlY Ez_bar Ex_bar x y z))
    (h_faraday_z : ∀ x y z : Nat, Bz1 x y z - Bz0 x y z = -(dt * yee3dCurlZ Ex_bar Ey_bar x y z))
    (x y z : Nat) :
    yee3dDiv Bx1 By1 Bz1 x y z = yee3dDiv Bx0 By0 Bz0 x y z ∧
    (yee3dDiv Bx0 By0 Bz0 x y z = 0 → yee3dDiv Bx1 By1 Bz1 x y z = 0) := by
  have h_diff_zero : yee3dDiv Bx1 By1 Bz1 x y z - yee3dDiv Bx0 By0 Bz0 x y z = 0 := by
    rw [m27_yee3dDiv_sub Bx1 By1 Bz1 Bx0 By0 Bz0 x y z]
    unfold yee3dDiv
    dsimp only
    rw [h_faraday_x (x + 1) y z, h_faraday_x x y z,
        h_faraday_y x (y + 1) z, h_faraday_y x y z,
        h_faraday_z x y (z + 1), h_faraday_z x y z,
        m27_neg_sub_neg, m27_neg_sub_neg, m27_neg_sub_neg,
        ← mul_sub dt (yee3dCurlX Ey_bar Ez_bar (x + 1) y z) (yee3dCurlX Ey_bar Ez_bar x y z),
        ← mul_sub dt (yee3dCurlY Ez_bar Ex_bar x (y + 1) z) (yee3dCurlY Ez_bar Ex_bar x y z),
        ← mul_sub dt (yee3dCurlZ Ex_bar Ey_bar x y (z + 1)) (yee3dCurlZ Ex_bar Ey_bar x y z),
        ← neg_add, ← neg_add, ← mul_add, ← mul_add]
    have h_dc := emergent_yee3d_div_curl_zero Ex_bar Ey_bar Ez_bar x y z
    unfold yee3dDiv at h_dc
    rw [h_dc, mul_zero, neg_zero]
  have h_eq : yee3dDiv Bx1 By1 Bz1 x y z = yee3dDiv Bx0 By0 Bz0 x y z :=
    sub_eq_zero_iff.mp h_diff_zero
  exact ⟨h_eq, fun h0 => h_eq.trans h0⟩

/-- **Theorem 30.2b (`emergent_yee3d_monopole_trajectory_invariance`)**:
    Multi-step `K : Nat` trajectory magnetic monopole invariance across arbitrary variable time steps
    `dt : Nat → F` and arbitrary inhomogeneous/nonlinear/hysteretic 3D media:
    `yee3dDiv (Bx K) (By K) (Bz K) x y z = yee3dDiv (Bx 0) (By 0) (Bz 0) x y z` for all `K`. -/
theorem emergent_yee3d_monopole_trajectory_invariance
    (K : Nat) (dt : Nat → F)
    (Bx By Bz Ex_bar Ey_bar Ez_bar : Nat → Nat → Nat → Nat → F)
    (h_faraday_x : ∀ k x y z : Nat,
      Bx (k + 1) x y z - Bx k x y z = -(dt k * yee3dCurlX (Ey_bar k) (Ez_bar k) x y z))
    (h_faraday_y : ∀ k x y z : Nat,
      By (k + 1) x y z - By k x y z = -(dt k * yee3dCurlY (Ez_bar k) (Ex_bar k) x y z))
    (h_faraday_z : ∀ k x y z : Nat,
      Bz (k + 1) x y z - Bz k x y z = -(dt k * yee3dCurlZ (Ex_bar k) (Ey_bar k) x y z))
    (x y z : Nat) :
    yee3dDiv (Bx K) (By K) (Bz K) x y z = yee3dDiv (Bx 0) (By 0) (Bz 0) x y z := by
  induction K with
  | zero => rfl
  | succ k ih =>
    have h_step :=
      (emergent_yee3d_magnetic_monopole_invariance (dt k)
        (Bx k) (By k) (Bz k) (Bx (k + 1)) (By (k + 1)) (Bz (k + 1))
        (Ex_bar k) (Ey_bar k) (Ez_bar k)
        (h_faraday_x k) (h_faraday_y k) (h_faraday_z k) x y z).1
    exact h_step.trans ih

/-- Staggered West-face shift along $x$: returns boundary sheet `h_W0 y z` at `x = 0` and
    interior field `H x y z` at `x + 1` (avoiding `Nat` truncated subtraction). -/
def yee3dShiftX {α : Type u} (h_W0 : Nat → Nat → α) (H : Nat → Nat → Nat → α) :
    Nat → Nat → Nat → α
  | 0,     y, z => h_W0 y z
  | x + 1, y, z => H x y z

/-- Staggered South-face shift along $y$: returns boundary sheet `h_S0 x z` at `y = 0` and
    interior field `H x y z` at `y + 1`. -/
def yee3dShiftY {α : Type u} (h_S0 : Nat → Nat → α) (H : Nat → Nat → Nat → α) :
    Nat → Nat → Nat → α
  | x, 0,     z => h_S0 x z
  | x, y + 1, z => H x y z

/-- Staggered Bottom-face shift along $z$: returns boundary sheet `h_B0 x y` at `z = 0` and
    interior field `H x y z` at `z + 1`. -/
def yee3dShiftZ {α : Type u} (h_B0 : Nat → Nat → α) (H : Nat → Nat → Nat → α) :
    Nat → Nat → Nat → α
  | x, y, 0     => h_B0 x y
  | x, y, z + 1 => H x y z

/-- 3D staggered dual (backward) curl $x$-component `(∇* × H)_x = ∂⁻_y H_z - ∂⁻_z H_y`. -/
def yee3dDualCurlX
    (Hz_S0 Hy_B0 : Nat → Nat → F) (Hy Hz : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  (Hz x y z - yee3dShiftY Hz_S0 Hz x y z) - (Hy x y z - yee3dShiftZ Hy_B0 Hy x y z)

/-- 3D staggered dual (backward) curl $y$-component `(∇* × H)_y = ∂⁻_z H_x - ∂⁻_x H_z`. -/
def yee3dDualCurlY
    (Hx_B0 Hz_W0 : Nat → Nat → F) (Hz Hx : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  (Hx x y z - yee3dShiftZ Hx_B0 Hx x y z) - (Hz x y z - yee3dShiftX Hz_W0 Hz x y z)

/-- 3D staggered dual (backward) curl $z$-component `(∇* × H)_z = ∂⁻_x H_y - ∂⁻_y H_x`. -/
def yee3dDualCurlZ
    (Hy_W0 Hx_S0 : Nat → Nat → F) (Hx Hy : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  (Hy x y z - yee3dShiftX Hy_W0 Hy x y z) - (Hx x y z - yee3dShiftY Hx_S0 Hx x y z)

/-- 3D staggered dual (backward) vertex divergence `∇* · J = ∂⁻_x J_x + ∂⁻_y J_y + ∂⁻_z J_z`. -/
def yee3dDualDiv
    (Jx_W0 Jy_S0 Jz_B0 : Nat → Nat → F) (Jx Jy Jz : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  ((Jx x y z - yee3dShiftX Jx_W0 Jx x y z) +
   (Jy x y z - yee3dShiftY Jy_S0 Jy x y z)) +
  (Jz x y z - yee3dShiftZ Jz_B0 Jz x y z)

/-- **Theorem 30.2c (`emergent_yee3d_dual_div_curl_zero`)**:
    Dual 3D staggered Yee cochain nilpotency (`divStar3D ∘ dualCurl3D = 0`) at every interior
    primal vertex `(x + 1, y + 1, z + 1)`. -/
theorem emergent_yee3d_dual_div_curl_zero
    (Jx_W0 Jy_S0 Jz_B0 Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0 : Nat → Nat → F)
    (Hx Hy Hz : Nat → Nat → Nat → F) (x y z : Nat) :
    yee3dDualDiv Jx_W0 Jy_S0 Jz_B0
      (yee3dDualCurlX Hz_S0 Hy_B0 Hy Hz)
      (yee3dDualCurlY Hx_B0 Hz_W0 Hz Hx)
      (yee3dDualCurlZ Hy_W0 Hx_S0 Hx Hy)
      (x + 1) (y + 1) (z + 1) = 0 := by
  show (((Hz (x + 1) (y + 1) (z + 1) - Hz (x + 1) y (z + 1)) -
         (Hy (x + 1) (y + 1) (z + 1) - Hy (x + 1) (y + 1) z)) -
        ((Hz x (y + 1) (z + 1) - Hz x y (z + 1)) -
         (Hy x (y + 1) (z + 1) - Hy x (y + 1) z)) +
        (((Hx (x + 1) (y + 1) (z + 1) - Hx (x + 1) (y + 1) z) -
          (Hz (x + 1) (y + 1) (z + 1) - Hz x (y + 1) (z + 1))) -
         ((Hx (x + 1) y (z + 1) - Hx (x + 1) y z) -
          (Hz (x + 1) y (z + 1) - Hz x y (z + 1))))) +
       (((Hy (x + 1) (y + 1) (z + 1) - Hy x (y + 1) (z + 1)) -
         (Hx (x + 1) (y + 1) (z + 1) - Hx (x + 1) y (z + 1))) -
        ((Hy (x + 1) (y + 1) z - Hy x (y + 1) z) -
         (Hx (x + 1) (y + 1) z - Hx (x + 1) y z))) = 0
  let dxyHz :=
    (Hz (x + 1) (y + 1) (z + 1) - Hz (x + 1) y (z + 1)) -
    (Hz x (y + 1) (z + 1) - Hz x y (z + 1))
  let dxzHy :=
    (Hy (x + 1) (y + 1) (z + 1) - Hy (x + 1) (y + 1) z) -
    (Hy x (y + 1) (z + 1) - Hy x (y + 1) z)
  let dyzHx :=
    (Hx (x + 1) (y + 1) (z + 1) - Hx (x + 1) (y + 1) z) -
    (Hx (x + 1) y (z + 1) - Hx (x + 1) y z)
  have h1 :
      ((Hz (x + 1) (y + 1) (z + 1) - Hz (x + 1) y (z + 1)) -
       (Hy (x + 1) (y + 1) (z + 1) - Hy (x + 1) (y + 1) z)) -
      ((Hz x (y + 1) (z + 1) - Hz x y (z + 1)) -
       (Hy x (y + 1) (z + 1) - Hy x (y + 1) z)) = dxyHz - dxzHy :=
    m27_sub_sub_sub_comm _ _ _ _
  have h2 :
      ((Hx (x + 1) (y + 1) (z + 1) - Hx (x + 1) (y + 1) z) -
       (Hz (x + 1) (y + 1) (z + 1) - Hz x (y + 1) (z + 1))) -
      ((Hx (x + 1) y (z + 1) - Hx (x + 1) y z) -
       (Hz (x + 1) y (z + 1) - Hz x y (z + 1))) = dyzHx - dxyHz := by
    rw [m27_sub_sub_sub_comm
          (Hx (x + 1) (y + 1) (z + 1) - Hx (x + 1) (y + 1) z)
          (Hz (x + 1) (y + 1) (z + 1) - Hz x (y + 1) (z + 1))
          (Hx (x + 1) y (z + 1) - Hx (x + 1) y z)
          (Hz (x + 1) y (z + 1) - Hz x y (z + 1)),
        m27_sub_sub_sub_comm
          (Hz (x + 1) (y + 1) (z + 1)) (Hz x (y + 1) (z + 1))
          (Hz (x + 1) y (z + 1)) (Hz x y (z + 1))]
  have h3 :
      ((Hy (x + 1) (y + 1) (z + 1) - Hy x (y + 1) (z + 1)) -
       (Hx (x + 1) (y + 1) (z + 1) - Hx (x + 1) y (z + 1))) -
      ((Hy (x + 1) (y + 1) z - Hy x (y + 1) z) -
       (Hx (x + 1) (y + 1) z - Hx (x + 1) y z)) = dxzHy - dyzHx := by
    rw [m27_sub_sub_sub_comm
          (Hy (x + 1) (y + 1) (z + 1) - Hy x (y + 1) (z + 1))
          (Hx (x + 1) (y + 1) (z + 1) - Hx (x + 1) y (z + 1))
          (Hy (x + 1) (y + 1) z - Hy x (y + 1) z)
          (Hx (x + 1) (y + 1) z - Hx (x + 1) y z),
        m27_sub_sub_sub_comm
          (Hy (x + 1) (y + 1) (z + 1)) (Hy x (y + 1) (z + 1))
          (Hy (x + 1) (y + 1) z) (Hy x (y + 1) z),
        m27_sub_sub_sub_comm
          (Hx (x + 1) (y + 1) (z + 1)) (Hx (x + 1) y (z + 1))
          (Hx (x + 1) (y + 1) z) (Hx (x + 1) y z)]
  rw [h1, h2, h3]
  exact m27_cyclic_three_sub_zero dxyHz dxzHy dyzHx

/-- **Theorem 30.2d (`emergent_yee3d_charge_continuity`)**:
    From 3D discrete Ampère-Maxwell (`dD + dt * J = dt * dualCurl3D H`) and 3D discrete Coulomb-Gauss
    (`drho = dualDiv3D dD`) alone, local 3D discrete charge continuity
    `drho (x + 1) (y + 1) (z + 1) + dt * div3D_J (x + 1) (y + 1) (z + 1) = 0` emerges identically! -/
theorem emergent_yee3d_charge_continuity
    (dt : F)
    (dDx_W0 dDy_S0 dDz_B0 Jx_W0 Jy_S0 Jz_B0
     Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0 : Nat → Nat → F)
    (dDx dDy dDz Jx Jy Jz Hx Hy Hz drho : Nat → Nat → Nat → F)
    (h_ampere_x : ∀ u v w : Nat,
      dDx u v w + dt * Jx u v w = dt * yee3dDualCurlX Hz_S0 Hy_B0 Hy Hz u v w)
    (h_ampere_y : ∀ u v w : Nat,
      dDy u v w + dt * Jy u v w = dt * yee3dDualCurlY Hx_B0 Hz_W0 Hz Hx u v w)
    (h_ampere_z : ∀ u v w : Nat,
      dDz u v w + dt * Jz u v w = dt * yee3dDualCurlZ Hy_W0 Hx_S0 Hx Hy u v w)
    (h_gauss : ∀ u v w : Nat,
      drho u v w = yee3dDualDiv dDx_W0 dDy_S0 dDz_B0 dDx dDy dDz u v w)
    (x y z : Nat) :
    drho (x + 1) (y + 1) (z + 1) +
      dt * yee3dDualDiv Jx_W0 Jy_S0 Jz_B0 Jx Jy Jz (x + 1) (y + 1) (z + 1) = 0 := by
  rw [h_gauss (x + 1) (y + 1) (z + 1)]
  show (((dDx (x + 1) (y + 1) (z + 1) - dDx x (y + 1) (z + 1)) +
         (dDy (x + 1) (y + 1) (z + 1) - dDy (x + 1) y (z + 1))) +
        (dDz (x + 1) (y + 1) (z + 1) - dDz (x + 1) (y + 1) z)) +
       dt * (((Jx (x + 1) (y + 1) (z + 1) - Jx x (y + 1) (z + 1)) +
              (Jy (x + 1) (y + 1) (z + 1) - Jy (x + 1) y (z + 1))) +
             (Jz (x + 1) (y + 1) (z + 1) - Jz (x + 1) (y + 1) z)) = 0
  rw [mul_add dt, mul_add dt,
      mul_sub dt, mul_sub dt, mul_sub dt,
      m27_three_add_pair,
      sub_add_sub_comm (dDx (x + 1) (y + 1) (z + 1)) (dDx x (y + 1) (z + 1))
        (dt * Jx (x + 1) (y + 1) (z + 1)) (dt * Jx x (y + 1) (z + 1)),
      sub_add_sub_comm (dDy (x + 1) (y + 1) (z + 1)) (dDy (x + 1) y (z + 1))
        (dt * Jy (x + 1) (y + 1) (z + 1)) (dt * Jy (x + 1) y (z + 1)),
      sub_add_sub_comm (dDz (x + 1) (y + 1) (z + 1)) (dDz (x + 1) (y + 1) z)
        (dt * Jz (x + 1) (y + 1) (z + 1)) (dt * Jz (x + 1) (y + 1) z),
      h_ampere_x (x + 1) (y + 1) (z + 1), h_ampere_x x (y + 1) (z + 1),
      h_ampere_y (x + 1) (y + 1) (z + 1), h_ampere_y (x + 1) y (z + 1),
      h_ampere_z (x + 1) (y + 1) (z + 1), h_ampere_z (x + 1) (y + 1) z,
      ← mul_sub dt, ← mul_sub dt, ← mul_sub dt,
      ← mul_add dt, ← mul_add dt]
  have h_dual :=
    emergent_yee3d_dual_div_curl_zero
      Jx_W0 Jy_S0 Jz_B0 Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0 Hx Hy Hz x y z
  unfold yee3dDualDiv at h_dual
  change dt *
    (((yee3dDualCurlX Hz_S0 Hy_B0 Hy Hz (x + 1) (y + 1) (z + 1) -
       yee3dShiftX Jx_W0 (yee3dDualCurlX Hz_S0 Hy_B0 Hy Hz) (x + 1) (y + 1) (z + 1)) +
      (yee3dDualCurlY Hx_B0 Hz_W0 Hz Hx (x + 1) (y + 1) (z + 1) -
       yee3dShiftY Jy_S0 (yee3dDualCurlY Hx_B0 Hz_W0 Hz Hx) (x + 1) (y + 1) (z + 1))) +
     (yee3dDualCurlZ Hy_W0 Hx_S0 Hx Hy (x + 1) (y + 1) (z + 1) -
      yee3dShiftZ Jz_B0 (yee3dDualCurlZ Hy_W0 Hx_S0 Hx Hy) (x + 1) (y + 1) (z + 1))) = 0
  rw [h_dual, mul_zero]

/-! ### 30.3 3D Yee Cell Weber-Kohlrausch Transverse-Aspect Cancellation -/

/-- Local helper: transverse geometric aspect cancellation `((a * c) / b) * ((c * b) / a) = sq c`. -/
theorem m27_aspect_cancel {a b : F} (c : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((a * c) / b) * ((c * b) / a) = sq c := by
  have h1 : (a * c) / b = (a * inv b) * c := by
    rw [div_eq_mul_inv, mul_assoc a c (inv b), mul_comm c (inv b), ← mul_assoc]
  have h2 : (c * b) / a = (inv a * b) * c := by
    rw [div_eq_mul_inv, mul_comm c b, mul_comm (b * c) (inv a), ← mul_assoc (inv a) b c]
  rw [h1, h2,
      mul_mul_mul_comm (a * inv b) c (inv a * b) c,
      mul_mul_mul_comm a (inv b) (inv a) b,
      mul_inv_cancel ha, inv_mul_cancel hb, one_mul, one_mul]
  rfl

/-- **Theorem 30.3a (`yee3d_cubic_cell_weber_kohlrausch_scaling`)**:
    For a 3D staggered Maxwell Yee cell `dx × dy × dz` (`0 < dx, 0 < dy, 0 < dz`) with magnetic
    permeability `0 < mu0` and dielectric permittivity `0 < eps`, edge capacitance
    `Cx := eps * ((dy * dz) / dx)` and dual face inductance `Ly := mu0 * ((dz * dx) / dy)` satisfy:
    - `0 < Cx` and `0 < Ly`,
    - Exact 3D Weber-Kohlrausch transverse area/aspect cancellation
      `Cx * Ly = (mu0 * eps) * sq dz` (proving 3D wave speed squared `(mu0 * eps)⁻¹` is strictly
      invariant to transverse cell aspect ratio!),
    - `0 < (mu0 * eps) * sq dz` and strictly positive squared 3D cell surge impedance `0 < Ly / Cx`. -/
theorem yee3d_cubic_cell_weber_kohlrausch_scaling
    {mu0 eps dx dy dz : F}
    (h_mu0 : (0 : F) < mu0) (h_eps : (0 : F) < eps)
    (h_dx : (0 : F) < dx) (h_dy : (0 : F) < dy) (h_dz : (0 : F) < dz) :
    let Cx := eps * ((dy * dz) / dx)
    let Ly := mu0 * ((dz * dx) / dy)
    (0 : F) < Cx ∧
    (0 : F) < Ly ∧
    Cx * Ly = (mu0 * eps) * sq dz ∧
    (0 : F) < (mu0 * eps) * sq dz ∧
    (0 : F) < Ly / Cx := by
  intro Cx Ly
  have hdx_ne : dx ≠ 0 := ne_of_gt h_dx
  have hdy_ne : dy ≠ 0 := ne_of_gt h_dy
  have hdz_ne : dz ≠ 0 := ne_of_gt h_dz
  have hCx : (0 : F) < Cx :=
    OrderedField.mul_pos h_eps (div_pos (OrderedField.mul_pos h_dy h_dz) h_dx)
  have hLy : (0 : F) < Ly :=
    OrderedField.mul_pos h_mu0 (div_pos (OrderedField.mul_pos h_dz h_dx) h_dy)
  have h_wk : Cx * Ly = (mu0 * eps) * sq dz := by
    show (eps * ((dy * dz) / dx)) * (mu0 * ((dz * dx) / dy)) = (mu0 * eps) * sq dz
    rw [mul_mul_mul_comm eps ((dy * dz) / dx) mu0 ((dz * dx) / dy),
        mul_comm eps mu0,
        m27_aspect_cancel dz hdy_ne hdx_ne]
  have h_prod_pos : (0 : F) < (mu0 * eps) * sq dz :=
    OrderedField.mul_pos (OrderedField.mul_pos h_mu0 h_eps) (sq_pos_of_ne_zero hdz_ne)
  have h_z_pos : (0 : F) < Ly / Cx := div_pos hLy hCx
  exact ⟨hCx, hLy, h_wk, h_prod_pos, h_z_pos⟩

/-- **Theorem 30.3b (`yee3d_six_component_lc_pos_and_isotropy`)**:
    All 6 rectangular 3D Yee voxel reactive parameters `(Cx, Cy, Cz, Lx, Ly, Lz)` are strictly
    positive and obey cyclic 3-axis Weber-Kohlrausch transit-time scaling along $x, y, z$. -/
theorem yee3d_six_component_lc_pos_and_isotropy
    {mu0 eps dx dy dz : F}
    (h_mu0 : (0 : F) < mu0) (h_eps : (0 : F) < eps)
    (h_dx : (0 : F) < dx) (h_dy : (0 : F) < dy) (h_dz : (0 : F) < dz) :
    let Cx := eps * ((dy * dz) / dx)
    let Cy := eps * ((dz * dx) / dy)
    let Cz := eps * ((dx * dy) / dz)
    let Lx := mu0 * ((dy * dz) / dx)
    let Ly := mu0 * ((dz * dx) / dy)
    let Lz := mu0 * ((dx * dy) / dz)
    ((0 : F) < Cx ∧ (0 : F) < Cy ∧ (0 : F) < Cz ∧
     (0 : F) < Lx ∧ (0 : F) < Ly ∧ (0 : F) < Lz) ∧
    (Cx * Ly = (mu0 * eps) * sq dz ∧
     Cy * Lz = (mu0 * eps) * sq dx ∧
     Cz * Lx = (mu0 * eps) * sq dy) := by
  intro Cx Cy Cz Lx Ly Lz
  have h1 := yee3d_cubic_cell_weber_kohlrausch_scaling h_mu0 h_eps h_dx h_dy h_dz
  have h2 := yee3d_cubic_cell_weber_kohlrausch_scaling h_mu0 h_eps h_dy h_dz h_dx
  have h3 := yee3d_cubic_cell_weber_kohlrausch_scaling h_mu0 h_eps h_dz h_dx h_dy
  exact ⟨⟨h1.1, h2.1, h3.1, h3.2.1, h1.2.1, h2.2.1⟩, ⟨h1.2.2.1, h2.2.2.1, h3.2.2.1⟩⟩

/-! ### 30.4 6-Field 3D Yee Voxel Energy & Discrete 6-Face `E × H` Poynting Identity -/

/-- Total 6-field electromagnetic energy stored in a single 3D staggered Maxwell Yee voxel:
    `E_voxel = (Cx Ex² + Cy Ey² + Cz Ez²) / 2 + (Lx Hx² + Ly Hy² + Lz Hz²) / 2`. -/
def yee3dVoxelEnergy (Cx Cy Cz Lx Ly Lz Ex Ey Ez Hx Hy Hz : F) : F :=
  (((Cx * sq Ex) / 2 + (Cy * sq Ey) / 2) + (Cz * sq Ez) / 2) +
  (((Lx * sq Hx) / 2 + (Ly * sq Hy) / 2) + (Lz * sq Hz) / 2)

/-- Local helper: single magnetic-axis Implicit-Midpoint Faraday work decomposition. -/
theorem m27_faraday_axis_step
    (L dt H0 H1 H_bar Ea Ea_up Eb Eb_up : F)
    (h_mid : H_bar = (H0 + H1) / (1 + 1))
    (h_faraday : L * (H1 - H0) = -(dt * ((Ea_up - Ea) - (Eb_up - Eb)))) :
    (L * sq H1) / 2 - (L * sq H0) / 2 =
      dt * ((Ea * H_bar - Ea_up * H_bar) + (Eb_up * H_bar - Eb * H_bar)) := by
  have h_mid2 : (H1 + H0) / 2 = H_bar := by
    show (H1 + H0) / (1 + 1) = H_bar
    rw [add_comm H1 H0]
    exact h_mid.symm
  have h_curl_flip :
      -((Ea_up - Ea) - (Eb_up - Eb)) = (Ea - Ea_up) + (Eb_up - Eb) := by
    rw [neg_sub (Ea_up - Ea) (Eb_up - Eb),
        sub_eq_add_neg (Eb_up - Eb) (Ea_up - Ea),
        neg_sub Ea_up Ea,
        add_comm (Eb_up - Eb) (Ea - Ea_up)]
  calc (L * sq H1) / 2 - (L * sq H0) / 2
    _ = L * (H1 - H0) * ((H1 + H0) / 2) := midpoint_quadratic_diff L H1 H0
    _ = (-(dt * ((Ea_up - Ea) - (Eb_up - Eb)))) * H_bar := by rw [h_mid2, h_faraday]
    _ = (dt * (-((Ea_up - Ea) - (Eb_up - Eb)))) * H_bar := by rw [← mul_neg]
    _ = dt * ((-((Ea_up - Ea) - (Eb_up - Eb))) * H_bar) := mul_assoc dt _ H_bar
    _ = dt * (((Ea - Ea_up) + (Eb_up - Eb)) * H_bar) := by rw [h_curl_flip]
    _ = dt * ((Ea * H_bar - Ea_up * H_bar) + (Eb_up * H_bar - Eb * H_bar)) := by
        rw [add_mul, sub_mul, sub_mul]

/-- Local helper: single electric-axis Implicit-Midpoint Ampère-Maxwell + Ohm + port work decomposition. -/
theorem m27_ampere_axis_step
    (C G dt E0 E1 E_bar Ha Ha_dn Hb Hb_dn J_port : F)
    (h_mid : E_bar = (E0 + E1) / (1 + 1))
    (h_ampere : C * (E1 - E0) = dt * (((Ha - Ha_dn) - (Hb - Hb_dn)) + J_port - G * E_bar)) :
    ((C * sq E1) / 2 - (C * sq E0) / 2) + dt * (G * sq E_bar) =
      dt * ((E_bar * Ha - E_bar * Ha_dn) + (E_bar * Hb_dn - E_bar * Hb)) +
        dt * (E_bar * J_port) := by
  have h_mid2 : (E1 + E0) / 2 = E_bar := by
    show (E1 + E0) / (1 + 1) = E_bar
    rw [add_comm E1 E0]
    exact h_mid.symm
  have h_dual_curl :
      (Ha - Ha_dn) - (Hb - Hb_dn) = (Ha - Ha_dn) + (Hb_dn - Hb) := by
    rw [sub_eq_add_neg (Ha - Ha_dn) (Hb - Hb_dn), neg_sub Hb Hb_dn]
  have h_mul :
      (((Ha - Ha_dn) - (Hb - Hb_dn)) + J_port) * E_bar =
        ((E_bar * Ha - E_bar * Ha_dn) + (E_bar * Hb_dn - E_bar * Hb)) + E_bar * J_port := by
    rw [h_dual_curl, mul_comm _ E_bar, mul_add, mul_add, mul_sub, mul_sub]
  have h_diff :
      (C * sq E1) / 2 - (C * sq E0) / 2 =
        (dt * ((E_bar * Ha - E_bar * Ha_dn) + (E_bar * Hb_dn - E_bar * Hb)) +
          dt * (E_bar * J_port)) - dt * (G * sq E_bar) := by
    calc (C * sq E1) / 2 - (C * sq E0) / 2
      _ = C * (E1 - E0) * ((E1 + E0) / 2) := midpoint_quadratic_diff C E1 E0
      _ = (dt * ((((Ha - Ha_dn) - (Hb - Hb_dn)) + J_port) - G * E_bar)) * E_bar := by
          rw [h_mid2, h_ampere]
      _ = dt * (((((Ha - Ha_dn) - (Hb - Hb_dn)) + J_port) - G * E_bar) * E_bar) :=
          mul_assoc dt _ E_bar
      _ = dt * ((((Ha - Ha_dn) - (Hb - Hb_dn)) + J_port) * E_bar - (G * E_bar) * E_bar) := by
          rw [sub_mul]
      _ = dt * ((((E_bar * Ha - E_bar * Ha_dn) + (E_bar * Hb_dn - E_bar * Hb)) +
                  E_bar * J_port) - G * sq E_bar) := by
          rw [h_mul, mul_assoc G E_bar E_bar]
          rfl
      _ = (dt * ((E_bar * Ha - E_bar * Ha_dn) + (E_bar * Hb_dn - E_bar * Hb)) +
            dt * (E_bar * J_port)) - dt * (G * sq E_bar) := by
          rw [mul_sub, mul_add]
  rw [h_diff, sub_add_cancel]

/-- Local helper: interior voxel `E × H` cross-term cancellation into opposite face Poynting fluxes. -/
theorem m27_face_poynting_pair (a m b c n d : F) :
    ((a - m) + (m - b)) + ((n - c) + (d - n)) = (a - c) - (b - d) := by
  rw [sub_add_sub_cancel a m b,
      add_comm (n - c) (d - n),
      sub_add_sub_cancel d n c,
      ← neg_sub c d,
      ← sub_eq_add_neg (a - b) (c - d),
      m27_sub_sub_sub_comm a b c d]

/-- Local helper: 12-term Fubini grouping of the 6 Ampère and 6 Faraday curl-product terms
    into the 3 spatial face-normal axes ($x$, $y$, $z$). -/
theorem m27_rearrange_twelve (a1 a2 a3 a4 a5 a6 f1 f2 f3 f4 f5 f6 : F) :
    (((a1 + a2) + (a3 + a4)) + (a5 + a6)) + (((f1 + f2) + (f3 + f4)) + (f5 + f6)) =
      (((a4 + f5) + (a5 + f4)) + ((a6 + f1) + (a1 + f6))) + ((a2 + f3) + (a3 + f2)) := by
  repeat rw [add_assoc]
  rw [m27_add_left_comm a3 a4,
      m27_add_left_comm a2 a4,
      m27_add_left_comm a1 a4,
      m27_add_left_comm f4 f5,
      m27_add_left_comm f3 f5,
      m27_add_left_comm f2 f5,
      m27_add_left_comm f1 f5,
      m27_add_left_comm a6 f5,
      m27_add_left_comm a5 f5,
      m27_add_left_comm a3 f5,
      m27_add_left_comm a2 f5,
      m27_add_left_comm a1 f5,
      m27_add_left_comm a3 a5,
      m27_add_left_comm a2 a5,
      m27_add_left_comm a1 a5,
      m27_add_left_comm f3 f4,
      m27_add_left_comm f2 f4,
      m27_add_left_comm f1 f4,
      m27_add_left_comm a6 f4,
      m27_add_left_comm a3 f4,
      m27_add_left_comm a2 f4,
      m27_add_left_comm a1 f4,
      m27_add_left_comm a3 a6,
      m27_add_left_comm a2 a6,
      m27_add_left_comm a1 a6,
      m27_add_left_comm a3 f1,
      m27_add_left_comm a2 f1,
      m27_add_left_comm a1 f1,
      add_comm f3 f6,
      m27_add_left_comm f2 f6,
      m27_add_left_comm a3 f6,
      m27_add_left_comm a2 f6,
      add_comm f2 f3,
      m27_add_left_comm a3 f3]

/-- **Theorem 30.4 (`emergent_yee3d_voxel_poynting_step`)**:
    From ONLY the 3 discrete Implicit-Midpoint Faraday induction equations and 3 discrete
    Implicit-Midpoint Ampère-Maxwell + Ohm + port-current equations on a single 6-component
    staggered 3D Maxwell Yee voxel `(Cx, Cy, Cz, Lx, Ly, Lz, Gx, Gy, Gz, dt)`:
    - `Lx * (Hx1 - Hx0) = -(dt * ((Ez_N - Ez_bar) - (Ey_T - Ey_bar)))`
    - `Ly * (Hy1 - Hy0) = -(dt * ((Ex_T - Ex_bar) - (Ez_E - Ez_bar)))`
    - `Lz * (Hz1 - Hz0) = -(dt * ((Ey_E - Ey_bar) - (Ex_N - Ex_bar)))`
    - `Cx * (Ex1 - Ex0) = dt * (((Hz_bar - Hz_S) - (Hy_bar - Hy_B)) + Jx_port - Gx * Ex_bar)`
    - `Cy * (Ey1 - Ey0) = dt * (((Hx_bar - Hx_B) - (Hz_bar - Hz_W)) + Jy_port - Gy * Ey_bar)`
    - `Cz * (Ez1 - Ez0) = dt * (((Hy_bar - Hy_W) - (Hx_bar - Hx_S)) + Jz_port - Gz * Ez_bar)`
    all 6 interior `E_bar × H_bar` cross-products cancel identically, leaving the exact 6-face
    discrete 3D Poynting vector (`S = E × H`) divergence identity:
      `(E_vox_1 - E_vox_0) + Q_vox_joule =`
      `  dt * (((Sx_W - Sx_E) + (Sy_S - Sy_N)) + (Sz_B - Sz_T)) + W_vox_port`! -/
theorem emergent_yee3d_voxel_poynting_step
    (Cx Cy Cz Lx Ly Lz Gx Gy Gz dt
     Ex0 Ex1 Ey0 Ey1 Ez0 Ez1 Hx0 Hx1 Hy0 Hy1 Hz0 Hz1
     Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
     Ey_E Ez_E Ez_N Ex_N Ex_T Ey_T
     Hy_W Hz_W Hz_S Hx_S Hx_B Hy_B
     Jx_port Jy_port Jz_port : F)
    (h_Ex_bar : Ex_bar = (Ex0 + Ex1) / (1 + 1))
    (h_Ey_bar : Ey_bar = (Ey0 + Ey1) / (1 + 1))
    (h_Ez_bar : Ez_bar = (Ez0 + Ez1) / (1 + 1))
    (h_Hx_bar : Hx_bar = (Hx0 + Hx1) / (1 + 1))
    (h_Hy_bar : Hy_bar = (Hy0 + Hy1) / (1 + 1))
    (h_Hz_bar : Hz_bar = (Hz0 + Hz1) / (1 + 1))
    (h_faraday_x : Lx * (Hx1 - Hx0) = -(dt * ((Ez_N - Ez_bar) - (Ey_T - Ey_bar))))
    (h_faraday_y : Ly * (Hy1 - Hy0) = -(dt * ((Ex_T - Ex_bar) - (Ez_E - Ez_bar))))
    (h_faraday_z : Lz * (Hz1 - Hz0) = -(dt * ((Ey_E - Ey_bar) - (Ex_N - Ex_bar))))
    (h_ampere_x : Cx * (Ex1 - Ex0) = dt * (((Hz_bar - Hz_S) - (Hy_bar - Hy_B)) + Jx_port - Gx * Ex_bar))
    (h_ampere_y : Cy * (Ey1 - Ey0) = dt * (((Hx_bar - Hx_B) - (Hz_bar - Hz_W)) + Jy_port - Gy * Ey_bar))
    (h_ampere_z : Cz * (Ez1 - Ez0) = dt * (((Hy_bar - Hy_W) - (Hx_bar - Hx_S)) + Jz_port - Gz * Ez_bar)) :
    let E_vox_0 := yee3dVoxelEnergy Cx Cy Cz Lx Ly Lz Ex0 Ey0 Ez0 Hx0 Hy0 Hz0
    let E_vox_1 := yee3dVoxelEnergy Cx Cy Cz Lx Ly Lz Ex1 Ey1 Ez1 Hx1 Hy1 Hz1
    let Q_vox_joule := dt * ((Gx * sq Ex_bar + Gy * sq Ey_bar) + Gz * sq Ez_bar)
    let Sx_W := Ey_bar * Hz_W - Ez_bar * Hy_W
    let Sx_E := Ey_E * Hz_bar - Ez_E * Hy_bar
    let Sy_S := Ez_bar * Hx_S - Ex_bar * Hz_S
    let Sy_N := Ez_N * Hx_bar - Ex_N * Hz_bar
    let Sz_B := Ex_bar * Hy_B - Ey_bar * Hx_B
    let Sz_T := Ex_T * Hy_bar - Ey_T * Hx_bar
    let W_vox_port := dt * ((Ex_bar * Jx_port + Ey_bar * Jy_port) + Ez_bar * Jz_port)
    (E_vox_1 - E_vox_0) + Q_vox_joule =
      dt * (((Sx_W - Sx_E) + (Sy_S - Sy_N)) + (Sz_B - Sz_T)) + W_vox_port := by
  intro E_vox_0 E_vox_1 Q_vox_joule Sx_W Sx_E Sy_S Sy_N Sz_B Sz_T W_vox_port
  let dCx := (Cx * sq Ex1) / 2 - (Cx * sq Ex0) / 2
  let dCy := (Cy * sq Ey1) / 2 - (Cy * sq Ey0) / 2
  let dCz := (Cz * sq Ez1) / 2 - (Cz * sq Ez0) / 2
  let dLx := (Lx * sq Hx1) / 2 - (Lx * sq Hx0) / 2
  let dLy := (Ly * sq Hy1) / 2 - (Ly * sq Hy0) / 2
  let dLz := (Lz * sq Hz1) / 2 - (Lz * sq Hz0) / 2
  let qx := Gx * sq Ex_bar
  let qy := Gy * sq Ey_bar
  let qz := Gz * sq Ez_bar
  let a1 := Ex_bar * Hz_bar - Ex_bar * Hz_S
  let a2 := Ex_bar * Hy_B - Ex_bar * Hy_bar
  let a3 := Ey_bar * Hx_bar - Ey_bar * Hx_B
  let a4 := Ey_bar * Hz_W - Ey_bar * Hz_bar
  let a5 := Ez_bar * Hy_bar - Ez_bar * Hy_W
  let a6 := Ez_bar * Hx_S - Ez_bar * Hx_bar
  let f1 := Ez_bar * Hx_bar - Ez_N * Hx_bar
  let f2 := Ey_T * Hx_bar - Ey_bar * Hx_bar
  let f3 := Ex_bar * Hy_bar - Ex_T * Hy_bar
  let f4 := Ez_E * Hy_bar - Ez_bar * Hy_bar
  let f5 := Ey_bar * Hz_bar - Ey_E * Hz_bar
  let f6 := Ex_N * Hz_bar - Ex_bar * Hz_bar
  have hFx : dLx = dt * (f1 + f2) :=
    m27_faraday_axis_step Lx dt Hx0 Hx1 Hx_bar Ez_bar Ez_N Ey_bar Ey_T h_Hx_bar h_faraday_x
  have hFy : dLy = dt * (f3 + f4) :=
    m27_faraday_axis_step Ly dt Hy0 Hy1 Hy_bar Ex_bar Ex_T Ez_bar Ez_E h_Hy_bar h_faraday_y
  have hFz : dLz = dt * (f5 + f6) :=
    m27_faraday_axis_step Lz dt Hz0 Hz1 Hz_bar Ey_bar Ey_E Ex_bar Ex_N h_Hz_bar h_faraday_z
  have hAx : dCx + dt * qx = dt * (a1 + a2) + dt * (Ex_bar * Jx_port) :=
    m27_ampere_axis_step Cx Gx dt Ex0 Ex1 Ex_bar Hz_bar Hz_S Hy_bar Hy_B Jx_port h_Ex_bar h_ampere_x
  have hAy : dCy + dt * qy = dt * (a3 + a4) + dt * (Ey_bar * Jy_port) :=
    m27_ampere_axis_step Cy Gy dt Ey0 Ey1 Ey_bar Hx_bar Hx_B Hz_bar Hz_W Jy_port h_Ey_bar h_ampere_y
  have hAz : dCz + dt * qz = dt * (a5 + a6) + dt * (Ez_bar * Jz_port) :=
    m27_ampere_axis_step Cz Gz dt Ez0 Ez1 Ez_bar Hy_bar Hy_W Hx_bar Hx_S Jz_port h_Ez_bar h_ampere_z
  have h_ediff : E_vox_1 - E_vox_0 = ((dCx + dCy) + dCz) + ((dLx + dLy) + dLz) := by
    unfold E_vox_1 E_vox_0 yee3dVoxelEnergy
    rw [← sub_add_sub_comm
          (((Cx * sq Ex1) / 2 + (Cy * sq Ey1) / 2) + (Cz * sq Ez1) / 2)
          (((Cx * sq Ex0) / 2 + (Cy * sq Ey0) / 2) + (Cz * sq Ez0) / 2)
          (((Lx * sq Hx1) / 2 + (Ly * sq Hy1) / 2) + (Lz * sq Hz1) / 2)
          (((Lx * sq Hx0) / 2 + (Ly * sq Hy0) / 2) + (Lz * sq Hz0) / 2),
        m27_three_sub_decomp, m27_three_sub_decomp]
  have h_qsplit : Q_vox_joule = (dt * qx + dt * qy) + dt * qz := by
    unfold Q_vox_joule
    rw [mul_add, mul_add]
  have h_wsplit :
      (dt * (Ex_bar * Jx_port) + dt * (Ey_bar * Jy_port)) + dt * (Ez_bar * Jz_port) =
        W_vox_port := by
    unfold W_vox_port
    rw [← mul_add, ← mul_add]
  have h_curl_cancel :
      (((a1 + a2) + (a3 + a4)) + (a5 + a6)) + (((f1 + f2) + (f3 + f4)) + (f5 + f6)) =
        ((Sx_W - Sx_E) + (Sy_S - Sy_N)) + (Sz_B - Sz_T) := by
    rw [m27_rearrange_twelve a1 a2 a3 a4 a5 a6 f1 f2 f3 f4 f5 f6]
    have hx : (a4 + f5) + (a5 + f4) = Sx_W - Sx_E :=
      m27_face_poynting_pair
        (Ey_bar * Hz_W) (Ey_bar * Hz_bar) (Ey_E * Hz_bar)
        (Ez_bar * Hy_W) (Ez_bar * Hy_bar) (Ez_E * Hy_bar)
    have hy : (a6 + f1) + (a1 + f6) = Sy_S - Sy_N :=
      m27_face_poynting_pair
        (Ez_bar * Hx_S) (Ez_bar * Hx_bar) (Ez_N * Hx_bar)
        (Ex_bar * Hz_S) (Ex_bar * Hz_bar) (Ex_N * Hz_bar)
    have hz : (a2 + f3) + (a3 + f2) = Sz_B - Sz_T :=
      m27_face_poynting_pair
        (Ex_bar * Hy_B) (Ex_bar * Hy_bar) (Ex_T * Hy_bar)
        (Ey_bar * Hx_B) (Ey_bar * Hx_bar) (Ey_T * Hx_bar)
    rw [hx, hy, hz]
  calc (E_vox_1 - E_vox_0) + Q_vox_joule
    _ = (((dCx + dCy) + dCz) + ((dLx + dLy) + dLz)) + ((dt * qx + dt * qy) + dt * qz) := by
        rw [h_ediff, h_qsplit]
    _ = (((dCx + dCy) + dCz) + ((dt * qx + dt * qy) + dt * qz)) + ((dLx + dLy) + dLz) :=
        m27_add_right_comm _ _ _
    _ = (((dCx + dt * qx) + (dCy + dt * qy)) + (dCz + dt * qz)) + ((dLx + dLy) + dLz) := by
        rw [m27_three_add_pair dCx dCy dCz (dt * qx) (dt * qy) (dt * qz)]
    _ = (((dt * (a1 + a2) + dt * (Ex_bar * Jx_port)) +
          (dt * (a3 + a4) + dt * (Ey_bar * Jy_port))) +
         (dt * (a5 + a6) + dt * (Ez_bar * Jz_port))) +
        ((dt * (f1 + f2) + dt * (f3 + f4)) + dt * (f5 + f6)) := by
        rw [hAx, hAy, hAz, hFx, hFy, hFz]
    _ = (((dt * (a1 + a2) + dt * (a3 + a4)) + dt * (a5 + a6)) +
         ((dt * (Ex_bar * Jx_port) + dt * (Ey_bar * Jy_port)) + dt * (Ez_bar * Jz_port))) +
        ((dt * (f1 + f2) + dt * (f3 + f4)) + dt * (f5 + f6)) := by
        rw [← m27_three_add_pair
              (dt * (a1 + a2)) (dt * (a3 + a4)) (dt * (a5 + a6))
              (dt * (Ex_bar * Jx_port)) (dt * (Ey_bar * Jy_port)) (dt * (Ez_bar * Jz_port))]
    _ = (((dt * (a1 + a2) + dt * (a3 + a4)) + dt * (a5 + a6)) +
         ((dt * (f1 + f2) + dt * (f3 + f4)) + dt * (f5 + f6))) + W_vox_port := by
        rw [h_wsplit, m27_add_right_comm _ W_vox_port _]
    _ = dt * ((((a1 + a2) + (a3 + a4)) + (a5 + a6)) +
              (((f1 + f2) + (f3 + f4)) + (f5 + f6))) + W_vox_port := by
        rw [← mul_add dt (a1 + a2) (a3 + a4),
            ← mul_add dt ((a1 + a2) + (a3 + a4)) (a5 + a6),
            ← mul_add dt (f1 + f2) (f3 + f4),
            ← mul_add dt ((f1 + f2) + (f3 + f4)) (f5 + f6),
            ← mul_add dt]
    _ = dt * (((Sx_W - Sx_E) + (Sy_S - Sy_N)) + (Sz_B - Sz_T)) + W_vox_port := by
        rw [h_curl_cancel]

/-! ### 30.5 Triple-Sum `Nx × Ny × Nz` Telescoping & 3D Volume Poynting Theorem -/

/-- Local helper: triple `finSum` congruence over `Fin Nx × Fin Ny × Fin Nz`. -/
theorem m27_finSum3_congr {Nx Ny Nz : Nat}
    {f g : Fin Nx → Fin Ny → Fin Nz → F}
    (h : ∀ ix iy iz, f ix iy iz = g ix iy iz) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz))) =
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => g ix iy iz))) :=
  finSum_congr (fun ix => finSum_congr (fun iy => finSum_congr (fun iz => h ix iy iz)))

/-- Local helper: triple `finSum` of zero is zero. -/
theorem m27_finSum3_zero (Nx Ny Nz : Nat) :
    finSum Nx (fun (_ : Fin Nx) => finSum Ny (fun (_ : Fin Ny) => finSum Nz (fun (_ : Fin Nz) => (0 : F)))) = 0 := by
  calc finSum Nx (fun (_ : Fin Nx) => finSum Ny (fun (_ : Fin Ny) => finSum Nz (fun (_ : Fin Nz) => (0 : F))))
    _ = finSum Nx (fun (_ : Fin Nx) => finSum Ny (fun (_ : Fin Ny) => (0 : F))) :=
        finSum_congr (fun _ => finSum_congr (fun _ => finSum_zero Nz))
    _ = finSum Nx (fun (_ : Fin Nx) => (0 : F)) :=
        finSum_congr (fun _ => finSum_zero Ny)
    _ = 0 := finSum_zero Nx

/-- Local helper: triple `finSum` distributes over addition. -/
theorem m27_finSum3_add (Nx Ny Nz : Nat) (f g : Fin Nx → Fin Ny → Fin Nz → F) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz + g ix iy iz))) =
      finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz))) +
      finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => g ix iy iz))) := by
  calc finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz + g ix iy iz)))
    _ = finSum Nx (fun ix => finSum Ny (fun iy =>
          finSum Nz (fun iz => f ix iy iz) + finSum Nz (fun iz => g ix iy iz))) :=
        finSum_congr (fun ix => finSum_congr (fun iy => finSum_add Nz _ _))
    _ = finSum Nx (fun ix =>
          finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz)) +
          finSum Ny (fun iy => finSum Nz (fun iz => g ix iy iz))) :=
        finSum_congr (fun ix => finSum_add Ny _ _)
    _ = finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz))) +
        finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => g ix iy iz))) :=
        finSum_add Nx _ _

/-- Local helper: triple `finSum` distributes over subtraction. -/
theorem m27_finSum3_sub (Nx Ny Nz : Nat) (f g : Fin Nx → Fin Ny → Fin Nz → F) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz - g ix iy iz))) =
      finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz))) -
      finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => g ix iy iz))) := by
  calc finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz - g ix iy iz)))
    _ = finSum Nx (fun ix => finSum Ny (fun iy =>
          finSum Nz (fun iz => f ix iy iz) - finSum Nz (fun iz => g ix iy iz))) :=
        finSum_congr (fun ix => finSum_congr (fun iy => finSum_sub Nz _ _))
    _ = finSum Nx (fun ix =>
          finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz)) -
          finSum Ny (fun iy => finSum Nz (fun iz => g ix iy iz))) :=
        finSum_congr (fun ix => finSum_sub Ny _ _)
    _ = finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz))) -
        finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => g ix iy iz))) :=
        finSum_sub Nx _ _

/-- Local helper: triple `finSum` non-negativity. -/
theorem m27_finSum3_nonneg (Nx Ny Nz : Nat) (f : Fin Nx → Fin Ny → Fin Nz → F)
    (hf : ∀ ix iy iz, (0 : F) ≤ f ix iy iz) :
    (0 : F) ≤ finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz))) :=
  finSum_nonneg Nx _ (fun ix =>
    finSum_nonneg Ny _ (fun iy =>
      finSum_nonneg Nz _ (fun iz => hf ix iy iz)))

/-- Local helper: 3D Fubini + 1D telescoping along $z$ (`0` Bottom wall minus `Nz` Top wall). -/
theorem m27_finSum3_telescope_z (Nx Ny Nz : Nat) (dt : F) (Sz : Nat → Nat → Nat → F) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
      dt * (Sz ix.val iy.val iz.val - Sz ix.val iy.val (iz.val + 1))))) =
    finSum Nx (fun ix => finSum Ny (fun iy =>
      dt * (Sz ix.val iy.val 0 - Sz ix.val iy.val Nz))) := by
  apply finSum_congr
  intro ix
  apply finSum_congr
  intro iy
  calc finSum Nz (fun iz => dt * (Sz ix.val iy.val iz.val - Sz ix.val iy.val (iz.val + 1)))
    _ = dt * finSum Nz (fun iz => Sz ix.val iy.val iz.val - Sz ix.val iy.val (iz.val + 1)) :=
        (mul_finSum Nz dt _).symm
    _ = dt * (Sz ix.val iy.val 0 - Sz ix.val iy.val Nz) := by
        rw [yee2d_finSum_telescope Nz (fun z => Sz ix.val iy.val z)]

/-- Local helper: 3D Fubini + 1D telescoping along $y$ (`0` South wall minus `Ny` North wall). -/
theorem m27_finSum3_telescope_y (Nx Ny Nz : Nat) (dt : F) (Sy : Nat → Nat → Nat → F) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
      dt * (Sy ix.val iy.val iz.val - Sy ix.val (iy.val + 1) iz.val)))) =
    finSum Nx (fun ix => finSum Nz (fun iz =>
      dt * (Sy ix.val 0 iz.val - Sy ix.val Ny iz.val))) := by
  apply finSum_congr
  intro ix
  rw [finSum_comm Ny Nz]
  apply finSum_congr
  intro iz
  calc finSum Ny (fun iy => dt * (Sy ix.val iy.val iz.val - Sy ix.val (iy.val + 1) iz.val))
    _ = dt * finSum Ny (fun iy => Sy ix.val iy.val iz.val - Sy ix.val (iy.val + 1) iz.val) :=
        (mul_finSum Ny dt _).symm
    _ = dt * (Sy ix.val 0 iz.val - Sy ix.val Ny iz.val) := by
        rw [yee2d_finSum_telescope Ny (fun y => Sy ix.val y iz.val)]

/-- Local helper: 3D Fubini + 1D telescoping along $x$ (`0` West wall minus `Nx` East wall). -/
theorem m27_finSum3_telescope_x (Nx Ny Nz : Nat) (dt : F) (Sx : Nat → Nat → Nat → F) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
      dt * (Sx ix.val iy.val iz.val - Sx (ix.val + 1) iy.val iz.val)))) =
    finSum Ny (fun iy => finSum Nz (fun iz =>
      dt * (Sx 0 iy.val iz.val - Sx Nx iy.val iz.val))) := by
  rw [finSum_comm Nx Ny]
  apply finSum_congr
  intro iy
  rw [finSum_comm Nx Nz]
  apply finSum_congr
  intro iz
  calc finSum Nx (fun ix => dt * (Sx ix.val iy.val iz.val - Sx (ix.val + 1) iy.val iz.val))
    _ = dt * finSum Nx (fun ix => Sx ix.val iy.val iz.val - Sx (ix.val + 1) iy.val iz.val) :=
        (mul_finSum Nx dt _).symm
    _ = dt * (Sx 0 iy.val iz.val - Sx Nx iy.val iz.val) := by
        rw [yee2d_finSum_telescope Nx (fun x => Sx x iy.val iz.val)]

/-- Discrete $x$-normal Poynting flux `(E × H)_x = Ey * Hz - Ez * Hy` across staggered $x$-face `(x, y, z)`. -/
def yee3dPoyntingX
    (Hy_W0 Hz_W0 : Nat → Nat → F) (Ey Ez Hy Hz : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  Ey x y z * yee3dShiftX Hz_W0 Hz x y z - Ez x y z * yee3dShiftX Hy_W0 Hy x y z

/-- Discrete $y$-normal Poynting flux `(E × H)_y = Ez * Hx - Ex * Hz` across staggered $y$-face `(x, y, z)`. -/
def yee3dPoyntingY
    (Hz_S0 Hx_S0 : Nat → Nat → F) (Ez Ex Hz Hx : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  Ez x y z * yee3dShiftY Hx_S0 Hx x y z - Ex x y z * yee3dShiftY Hz_S0 Hz x y z

/-- Discrete $z$-normal Poynting flux `(E × H)_z = Ex * Hy - Ey * Hx` across staggered $z$-face `(x, y, z)`. -/
def yee3dPoyntingZ
    (Hx_B0 Hy_B0 : Nat → Nat → F) (Ex Ey Hx Hy : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  Ex x y z * yee3dShiftZ Hy_B0 Hy x y z - Ey x y z * yee3dShiftZ Hx_B0 Hx x y z

/-- Total 6-field electromagnetic energy stored across an `Nx × Ny × Nz` 3D Maxwell Yee volume. -/
def yee3dVolumeEnergy
    (Nx Ny Nz : Nat)
    (Cx Cy Cz Lx Ly Lz Ex Ey Ez Hx Hy Hz : Nat → Nat → Nat → F) : F :=
  finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
    yee3dVoxelEnergy
      (Cx ix.val iy.val iz.val) (Cy ix.val iy.val iz.val) (Cz ix.val iy.val iz.val)
      (Lx ix.val iy.val iz.val) (Ly ix.val iy.val iz.val) (Lz ix.val iy.val iz.val)
      (Ex ix.val iy.val iz.val) (Ey ix.val iy.val iz.val) (Ez ix.val iy.val iz.val)
      (Hx ix.val iy.val iz.val) (Hy ix.val iy.val iz.val) (Hz ix.val iy.val iz.val))))

/-- Total 3D anisotropic Ohmic Joule heat dissipated across an `Nx × Ny × Nz` 3D Yee volume. -/
def yee3dVolumeJouleHeat
    (Nx Ny Nz : Nat) (dt : F)
    (Gx Gy Gz Ex_bar Ey_bar Ez_bar : Nat → Nat → Nat → F) : F :=
  finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
    dt * ((Gx ix.val iy.val iz.val * sq (Ex_bar ix.val iy.val iz.val) +
           Gy ix.val iy.val iz.val * sq (Ey_bar ix.val iy.val iz.val)) +
          Gz ix.val iy.val iz.val * sq (Ez_bar ix.val iy.val iz.val)))))

/-- Net inward 3D Poynting flux (`E × H`) integrated across all 6 outer bounding walls of the
    `Nx × Ny × Nz` volume: West (`x = 0`) minus East (`x = Nx`), South (`y = 0`) minus North (`y = Ny`),
    and Bottom (`z = 0`) minus Top (`z = Nz`). -/
def yee3dSixWallPoyntingFlux
    (Nx Ny Nz : Nat) (dt : F)
    (Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0 : Nat → Nat → F)
    (Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar : Nat → Nat → Nat → F) : F :=
  (finSum Ny (fun iy => finSum Nz (fun iz =>
     dt * (yee3dPoyntingX Hy_W0 Hz_W0 Ey_bar Ez_bar Hy_bar Hz_bar 0 iy.val iz.val -
           yee3dPoyntingX Hy_W0 Hz_W0 Ey_bar Ez_bar Hy_bar Hz_bar Nx iy.val iz.val))) +
   finSum Nx (fun ix => finSum Nz (fun iz =>
     dt * (yee3dPoyntingY Hz_S0 Hx_S0 Ez_bar Ex_bar Hz_bar Hx_bar ix.val 0 iz.val -
           yee3dPoyntingY Hz_S0 Hx_S0 Ez_bar Ex_bar Hz_bar Hx_bar ix.val Ny iz.val)))) +
  finSum Nx (fun ix => finSum Ny (fun iy =>
    dt * (yee3dPoyntingZ Hx_B0 Hy_B0 Ex_bar Ey_bar Hx_bar Hy_bar ix.val iy.val 0 -
          yee3dPoyntingZ Hx_B0 Hy_B0 Ex_bar Ey_bar Hx_bar Hy_bar ix.val iy.val Nz)))

/-- Total external 3D vector port work `∑ dt * (E_bar · J_port)` injected into the `Nx × Ny × Nz` volume. -/
def yee3dVolumePortWork
    (Nx Ny Nz : Nat) (dt : F)
    (Ex_bar Ey_bar Ez_bar Jx_port Jy_port Jz_port : Nat → Nat → Nat → F) : F :=
  finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
    dt * ((Ex_bar ix.val iy.val iz.val * Jx_port ix.val iy.val iz.val +
           Ey_bar ix.val iy.val iz.val * Jy_port ix.val iy.val iz.val) +
          Ez_bar ix.val iy.val iz.val * Jz_port ix.val iy.val iz.val))))

/-- Total 3D electromagnetic radiation energy absorbed/escaped across all 6 Silver-Müller walls of
    an `Nx × Ny × Nz` Yee volume with lower-wall admittances `(Y_rad_W, Y_rad_S, Y_rad_B)` and
    upper-wall impedances `(Z_rad_E, Z_rad_N, Z_rad_T)`. -/
def yee3dSixWallRadLoss
    (Nx Ny Nz : Nat) (dt : F)
    (Y_rad_W Z_rad_E Y_rad_S Z_rad_N Y_rad_B Z_rad_T : Nat → Nat → F)
    (Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0 : Nat → Nat → F)
    (Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar : Nat → Nat → Nat → F) : F :=
  (finSum Ny (fun iy => finSum Nz (fun iz =>
     dt * (Y_rad_W iy.val iz.val *
             (sq (Ey_bar 0 iy.val iz.val) + sq (Ez_bar 0 iy.val iz.val)) +
           Z_rad_E iy.val iz.val *
             (sq (yee3dShiftX Hz_W0 Hz_bar Nx iy.val iz.val) +
              sq (yee3dShiftX Hy_W0 Hy_bar Nx iy.val iz.val))))) +
   finSum Nx (fun ix => finSum Nz (fun iz =>
     dt * (Y_rad_S ix.val iz.val *
             (sq (Ez_bar ix.val 0 iz.val) + sq (Ex_bar ix.val 0 iz.val)) +
           Z_rad_N ix.val iz.val *
             (sq (yee3dShiftY Hx_S0 Hx_bar ix.val Ny iz.val) +
              sq (yee3dShiftY Hz_S0 Hz_bar ix.val Ny iz.val)))))) +
  finSum Nx (fun ix => finSum Ny (fun iy =>
    dt * (Y_rad_B ix.val iy.val *
            (sq (Ex_bar ix.val iy.val 0) + sq (Ey_bar ix.val iy.val 0)) +
          Z_rad_T ix.val iy.val *
            (sq (yee3dShiftZ Hy_B0 Hy_bar ix.val iy.val Nz) +
             sq (yee3dShiftZ Hx_B0 Hx_bar ix.val iy.val Nz)))))

/-- **Theorem 30.5a (`emergent_yee3d_volume_poynting_balance`)**:
    Across an entire `Nx × Ny × Nz` 3D staggered Maxwell Yee volume (`x < Nx, y < Ny, z < Nz`)
    governed ONLY by the 3 discrete Implicit-Midpoint Faraday equations (`yee3dCurlX, Y, Z`) and
    3 discrete Implicit-Midpoint Ampère-Maxwell + Ohm + port-current equations (`yee3dDualCurlX, Y, Z`),
    **triple `finSum` + 3D Fubini commutation (`finSum_comm`) + 1D boundary telescoping
    (`yee2d_finSum_telescope`)** cancels ALL interior 3D Poynting `(E × H)` voxel faces identically,
    leaving the exact discrete 3D Gauss-Ostrogradsky-Poynting balance:
      `(E_vol_1 - E_vol_0) + Q_joule3D = Phi_6walls + W_port3D`! -/
theorem emergent_yee3d_volume_poynting_balance
    (Nx Ny Nz : Nat) (dt : F)
    (Cx Cy Cz Lx Ly Lz Gx Gy Gz
     Ex0 Ex1 Ey0 Ey1 Ez0 Ez1 Hx0 Hx1 Hy0 Hy1 Hz0 Hz1
     Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
     Jx_port Jy_port Jz_port : Nat → Nat → Nat → F)
    (Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0 : Nat → Nat → F)
    (h_Ex_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ex_bar x y z = (Ex0 x y z + Ex1 x y z) / (1 + 1))
    (h_Ey_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ey_bar x y z = (Ey0 x y z + Ey1 x y z) / (1 + 1))
    (h_Ez_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ez_bar x y z = (Ez0 x y z + Ez1 x y z) / (1 + 1))
    (h_Hx_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Hx_bar x y z = (Hx0 x y z + Hx1 x y z) / (1 + 1))
    (h_Hy_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Hy_bar x y z = (Hy0 x y z + Hy1 x y z) / (1 + 1))
    (h_Hz_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Hz_bar x y z = (Hz0 x y z + Hz1 x y z) / (1 + 1))
    (h_faraday_x : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Lx x y z * (Hx1 x y z - Hx0 x y z) = -(dt * yee3dCurlX Ey_bar Ez_bar x y z))
    (h_faraday_y : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ly x y z * (Hy1 x y z - Hy0 x y z) = -(dt * yee3dCurlY Ez_bar Ex_bar x y z))
    (h_faraday_z : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Lz x y z * (Hz1 x y z - Hz0 x y z) = -(dt * yee3dCurlZ Ex_bar Ey_bar x y z))
    (h_ampere_x : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Cx x y z * (Ex1 x y z - Ex0 x y z) =
        dt * (yee3dDualCurlX Hz_S0 Hy_B0 Hy_bar Hz_bar x y z + Jx_port x y z - Gx x y z * Ex_bar x y z))
    (h_ampere_y : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Cy x y z * (Ey1 x y z - Ey0 x y z) =
        dt * (yee3dDualCurlY Hx_B0 Hz_W0 Hz_bar Hx_bar x y z + Jy_port x y z - Gy x y z * Ey_bar x y z))
    (h_ampere_z : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Cz x y z * (Ez1 x y z - Ez0 x y z) =
        dt * (yee3dDualCurlZ Hy_W0 Hx_S0 Hx_bar Hy_bar x y z + Jz_port x y z - Gz x y z * Ez_bar x y z)) :
    let E_vol_0    := yee3dVolumeEnergy Nx Ny Nz Cx Cy Cz Lx Ly Lz Ex0 Ey0 Ez0 Hx0 Hy0 Hz0
    let E_vol_1    := yee3dVolumeEnergy Nx Ny Nz Cx Cy Cz Lx Ly Lz Ex1 Ey1 Ez1 Hx1 Hy1 Hz1
    let Q_joule3D  := yee3dVolumeJouleHeat Nx Ny Nz dt Gx Gy Gz Ex_bar Ey_bar Ez_bar
    let Phi_6walls := yee3dSixWallPoyntingFlux Nx Ny Nz dt
                        Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0
                        Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
    let W_port3D   := yee3dVolumePortWork Nx Ny Nz dt Ex_bar Ey_bar Ez_bar Jx_port Jy_port Jz_port
    (E_vol_1 - E_vol_0) + Q_joule3D = Phi_6walls + W_port3D := by
  intro E_vol_0 E_vol_1 Q_joule3D Phi_6walls W_port3D
  let Sx := yee3dPoyntingX Hy_W0 Hz_W0 Ey_bar Ez_bar Hy_bar Hz_bar
  let Sy := yee3dPoyntingY Hz_S0 Hx_S0 Ez_bar Ex_bar Hz_bar Hx_bar
  let Sz := yee3dPoyntingZ Hx_B0 Hy_B0 Ex_bar Ey_bar Hx_bar Hy_bar
  let e0 := fun (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz) =>
    yee3dVoxelEnergy
      (Cx ix.val iy.val iz.val) (Cy ix.val iy.val iz.val) (Cz ix.val iy.val iz.val)
      (Lx ix.val iy.val iz.val) (Ly ix.val iy.val iz.val) (Lz ix.val iy.val iz.val)
      (Ex0 ix.val iy.val iz.val) (Ey0 ix.val iy.val iz.val) (Ez0 ix.val iy.val iz.val)
      (Hx0 ix.val iy.val iz.val) (Hy0 ix.val iy.val iz.val) (Hz0 ix.val iy.val iz.val)
  let e1 := fun (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz) =>
    yee3dVoxelEnergy
      (Cx ix.val iy.val iz.val) (Cy ix.val iy.val iz.val) (Cz ix.val iy.val iz.val)
      (Lx ix.val iy.val iz.val) (Ly ix.val iy.val iz.val) (Lz ix.val iy.val iz.val)
      (Ex1 ix.val iy.val iz.val) (Ey1 ix.val iy.val iz.val) (Ez1 ix.val iy.val iz.val)
      (Hx1 ix.val iy.val iz.val) (Hy1 ix.val iy.val iz.val) (Hz1 ix.val iy.val iz.val)
  let qj := fun (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz) =>
    dt * ((Gx ix.val iy.val iz.val * sq (Ex_bar ix.val iy.val iz.val) +
           Gy ix.val iy.val iz.val * sq (Ey_bar ix.val iy.val iz.val)) +
          Gz ix.val iy.val iz.val * sq (Ez_bar ix.val iy.val iz.val))
  let fx := fun (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz) =>
    dt * (Sx ix.val iy.val iz.val - Sx (ix.val + 1) iy.val iz.val)
  let fy := fun (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz) =>
    dt * (Sy ix.val iy.val iz.val - Sy ix.val (iy.val + 1) iz.val)
  let fz := fun (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz) =>
    dt * (Sz ix.val iy.val iz.val - Sz ix.val iy.val (iz.val + 1))
  let wp := fun (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz) =>
    dt * ((Ex_bar ix.val iy.val iz.val * Jx_port ix.val iy.val iz.val +
           Ey_bar ix.val iy.val iz.val * Jy_port ix.val iy.val iz.val) +
          Ez_bar ix.val iy.val iz.val * Jz_port ix.val iy.val iz.val)
  have h_vox_all :
      ∀ (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz),
        (e1 ix iy iz - e0 ix iy iz) + qj ix iy iz =
          ((fx ix iy iz + fy ix iy iz) + fz ix iy iz) + wp ix iy iz := by
    intro ix iy iz
    have h_step :=
      emergent_yee3d_voxel_poynting_step
        (Cx ix.val iy.val iz.val) (Cy ix.val iy.val iz.val) (Cz ix.val iy.val iz.val)
        (Lx ix.val iy.val iz.val) (Ly ix.val iy.val iz.val) (Lz ix.val iy.val iz.val)
        (Gx ix.val iy.val iz.val) (Gy ix.val iy.val iz.val) (Gz ix.val iy.val iz.val) dt
        (Ex0 ix.val iy.val iz.val) (Ex1 ix.val iy.val iz.val)
        (Ey0 ix.val iy.val iz.val) (Ey1 ix.val iy.val iz.val)
        (Ez0 ix.val iy.val iz.val) (Ez1 ix.val iy.val iz.val)
        (Hx0 ix.val iy.val iz.val) (Hx1 ix.val iy.val iz.val)
        (Hy0 ix.val iy.val iz.val) (Hy1 ix.val iy.val iz.val)
        (Hz0 ix.val iy.val iz.val) (Hz1 ix.val iy.val iz.val)
        (Ex_bar ix.val iy.val iz.val) (Ey_bar ix.val iy.val iz.val) (Ez_bar ix.val iy.val iz.val)
        (Hx_bar ix.val iy.val iz.val) (Hy_bar ix.val iy.val iz.val) (Hz_bar ix.val iy.val iz.val)
        (Ey_bar (ix.val + 1) iy.val iz.val) (Ez_bar (ix.val + 1) iy.val iz.val)
        (Ez_bar ix.val (iy.val + 1) iz.val) (Ex_bar ix.val (iy.val + 1) iz.val)
        (Ex_bar ix.val iy.val (iz.val + 1)) (Ey_bar ix.val iy.val (iz.val + 1))
        (yee3dShiftX Hy_W0 Hy_bar ix.val iy.val iz.val)
        (yee3dShiftX Hz_W0 Hz_bar ix.val iy.val iz.val)
        (yee3dShiftY Hz_S0 Hz_bar ix.val iy.val iz.val)
        (yee3dShiftY Hx_S0 Hx_bar ix.val iy.val iz.val)
        (yee3dShiftZ Hx_B0 Hx_bar ix.val iy.val iz.val)
        (yee3dShiftZ Hy_B0 Hy_bar ix.val iy.val iz.val)
        (Jx_port ix.val iy.val iz.val) (Jy_port ix.val iy.val iz.val) (Jz_port ix.val iy.val iz.val)
        (h_Ex_bar ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_Ey_bar ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_Ez_bar ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_Hx_bar ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_Hy_bar ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_Hz_bar ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_faraday_x ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_faraday_y ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_faraday_z ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_ampere_x ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_ampere_y ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_ampere_z ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
    have h_dist :
        dt * (((Sx ix.val iy.val iz.val - Sx (ix.val + 1) iy.val iz.val) +
               (Sy ix.val iy.val iz.val - Sy ix.val (iy.val + 1) iz.val)) +
              (Sz ix.val iy.val iz.val - Sz ix.val iy.val (iz.val + 1))) + wp ix iy iz =
          ((fx ix iy iz + fy ix iy iz) + fz ix iy iz) + wp ix iy iz := by
      show dt * (((Sx ix.val iy.val iz.val - Sx (ix.val + 1) iy.val iz.val) +
                  (Sy ix.val iy.val iz.val - Sy ix.val (iy.val + 1) iz.val)) +
                 (Sz ix.val iy.val iz.val - Sz ix.val iy.val (iz.val + 1))) + wp ix iy iz =
           ((dt * (Sx ix.val iy.val iz.val - Sx (ix.val + 1) iy.val iz.val) +
             dt * (Sy ix.val iy.val iz.val - Sy ix.val (iy.val + 1) iz.val)) +
            dt * (Sz ix.val iy.val iz.val - Sz ix.val iy.val (iz.val + 1))) + wp ix iy iz
      rw [mul_add dt, mul_add dt]
    exact h_step.trans h_dist
  have h_lhs :
      finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
        (e1 ix iy iz - e0 ix iy iz) + qj ix iy iz))) =
        (E_vol_1 - E_vol_0) + Q_joule3D := by
    rw [m27_finSum3_add Nx Ny Nz (fun ix iy iz => e1 ix iy iz - e0 ix iy iz) qj,
        m27_finSum3_sub Nx Ny Nz e1 e0]
    rfl
  have h_rhs :
      finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
        ((fx ix iy iz + fy ix iy iz) + fz ix iy iz) + wp ix iy iz))) =
        Phi_6walls + W_port3D := by
    rw [m27_finSum3_add Nx Ny Nz (fun ix iy iz => (fx ix iy iz + fy ix iy iz) + fz ix iy iz) wp,
        m27_finSum3_add Nx Ny Nz (fun ix iy iz => fx ix iy iz + fy ix iy iz) fz,
        m27_finSum3_add Nx Ny Nz fx fy,
        m27_finSum3_telescope_x Nx Ny Nz dt Sx,
        m27_finSum3_telescope_y Nx Ny Nz dt Sy,
        m27_finSum3_telescope_z Nx Ny Nz dt Sz]
    rfl
  calc (E_vol_1 - E_vol_0) + Q_joule3D
    _ = finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
          (e1 ix iy iz - e0 ix iy iz) + qj ix iy iz))) := h_lhs.symm
    _ = finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
          ((fx ix iy iz + fy ix iy iz) + fz ix iy iz) + wp ix iy iz))) :=
        m27_finSum3_congr h_vox_all
    _ = Phi_6walls + W_port3D := h_rhs

/-! ### 30.6 Passive 6-Wall Silver-Müller Radiation Damping & Full-Wave Corollaries -/

/-- Local helper: Silver-Müller opposite-wall pair flux identity
    `dt * ((e1 * (-(yW * e1)) - e2 * (yW * e2)) - ((zE * h1) * h1 - (-(zE * h2)) * h2))`
    `= -(dt * (yW * (sq e1 + sq e2) + zE * (sq h1 + sq h2)))`. -/
theorem m27_silver_muller_wall_pair (dt yW zE e1 e2 h1 h2 : F) :
    dt * ((e1 * (-(yW * e1)) - e2 * (yW * e2)) -
          ((zE * h1) * h1 - (-(zE * h2)) * h2)) =
      -(dt * (yW * (sq e1 + sq e2) + zE * (sq h1 + sq h2))) := by
  have he1 : e1 * (-(yW * e1)) = -(yW * sq e1) := by
    unfold sq
    rw [mul_neg, mul_comm e1 (yW * e1), mul_assoc yW e1 e1]
  have he2 : e2 * (yW * e2) = yW * sq e2 := by
    unfold sq
    rw [mul_comm e2 (yW * e2), mul_assoc yW e2 e2]
  have hh1 : (zE * h1) * h1 = zE * sq h1 := by
    unfold sq
    exact mul_assoc zE h1 h1
  have hh2 : (-(zE * h2)) * h2 = -(zE * sq h2) := by
    unfold sq
    rw [neg_mul, mul_assoc zE h2 h2]
  have h_low : (-(yW * sq e1)) - (yW * sq e2) = -(yW * (sq e1 + sq e2)) := by
    rw [sub_eq_add_neg, ← neg_add, ← mul_add]
  have h_high : zE * sq h1 - (-(zE * sq h2)) = zE * (sq h1 + sq h2) := by
    rw [sub_eq_add_neg, neg_neg, ← mul_add]
  rw [he1, he2, hh1, hh2, h_low, h_high, sub_eq_add_neg, ← neg_add, mul_neg]

/-- **Theorem 30.5b (`emergent_yee3d_radiation_damped_volume_balance`)**:
    When the 6 bounding walls of the `Nx × Ny × Nz` 3D Yee volume terminate into passive
    Silver-Müller radiation boundaries (`0 ≤ dt`, lower-wall admittances `Y_rad_W, Y_rad_S, Y_rad_B ≥ 0`
    matching `H_tan = Y_rad (n_out × E_tan)`, and upper-wall impedances `Z_rad_E, Z_rad_N, Z_rad_T ≥ 0`
    matching `E_tan = Z_rad (H_tan × n_out)`):
    - `Phi_6walls = -Q_rad3D`,
    - `0 ≤ Q_rad3D`,
    - `(E_vol_1 - E_vol_0) + Q_joule3D = -Q_rad3D + W_port3D`, and
    - `(E_vol_1 - E_vol_0) + Q_joule3D + Q_rad3D = W_port3D`! -/
theorem emergent_yee3d_radiation_damped_volume_balance
    (Nx Ny Nz : Nat) (dt : F)
    (Cx Cy Cz Lx Ly Lz Gx Gy Gz
     Ex0 Ex1 Ey0 Ey1 Ez0 Ez1 Hx0 Hx1 Hy0 Hy1 Hz0 Hz1
     Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
     Jx_port Jy_port Jz_port : Nat → Nat → Nat → F)
    (Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0
     Y_rad_W Z_rad_E Y_rad_S Z_rad_N Y_rad_B Z_rad_T : Nat → Nat → F)
    (h_dt : (0 : F) ≤ dt)
    (h_rad_EW_nn : ∀ y z : Nat, y < Ny → z < Nz →
      (0 : F) ≤ Y_rad_W y z ∧ (0 : F) ≤ Z_rad_E y z)
    (h_rad_NS_nn : ∀ x z : Nat, x < Nx → z < Nz →
      (0 : F) ≤ Y_rad_S x z ∧ (0 : F) ≤ Z_rad_N x z)
    (h_rad_BT_nn : ∀ x y : Nat, x < Nx → y < Ny →
      (0 : F) ≤ Y_rad_B x y ∧ (0 : F) ≤ Z_rad_T x y)
    (h_bc_W : ∀ y z : Nat, y < Ny → z < Nz →
      Hz_W0 y z = -(Y_rad_W y z * Ey_bar 0 y z) ∧
      Hy_W0 y z = Y_rad_W y z * Ez_bar 0 y z)
    (h_bc_E : ∀ y z : Nat, y < Ny → z < Nz →
      Ey_bar Nx y z = Z_rad_E y z * yee3dShiftX Hz_W0 Hz_bar Nx y z ∧
      Ez_bar Nx y z = -(Z_rad_E y z * yee3dShiftX Hy_W0 Hy_bar Nx y z))
    (h_bc_S : ∀ x z : Nat, x < Nx → z < Nz →
      Hx_S0 x z = -(Y_rad_S x z * Ez_bar x 0 z) ∧
      Hz_S0 x z = Y_rad_S x z * Ex_bar x 0 z)
    (h_bc_N : ∀ x z : Nat, x < Nx → z < Nz →
      Ez_bar x Ny z = Z_rad_N x z * yee3dShiftY Hx_S0 Hx_bar x Ny z ∧
      Ex_bar x Ny z = -(Z_rad_N x z * yee3dShiftY Hz_S0 Hz_bar x Ny z))
    (h_bc_B : ∀ x y : Nat, x < Nx → y < Ny →
      Hy_B0 x y = -(Y_rad_B x y * Ex_bar x y 0) ∧
      Hx_B0 x y = Y_rad_B x y * Ey_bar x y 0)
    (h_bc_T : ∀ x y : Nat, x < Nx → y < Ny →
      Ex_bar x y Nz = Z_rad_T x y * yee3dShiftZ Hy_B0 Hy_bar x y Nz ∧
      Ey_bar x y Nz = -(Z_rad_T x y * yee3dShiftZ Hx_B0 Hx_bar x y Nz))
    (h_Ex_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ex_bar x y z = (Ex0 x y z + Ex1 x y z) / (1 + 1))
    (h_Ey_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ey_bar x y z = (Ey0 x y z + Ey1 x y z) / (1 + 1))
    (h_Ez_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ez_bar x y z = (Ez0 x y z + Ez1 x y z) / (1 + 1))
    (h_Hx_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Hx_bar x y z = (Hx0 x y z + Hx1 x y z) / (1 + 1))
    (h_Hy_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Hy_bar x y z = (Hy0 x y z + Hy1 x y z) / (1 + 1))
    (h_Hz_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Hz_bar x y z = (Hz0 x y z + Hz1 x y z) / (1 + 1))
    (h_faraday_x : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Lx x y z * (Hx1 x y z - Hx0 x y z) = -(dt * yee3dCurlX Ey_bar Ez_bar x y z))
    (h_faraday_y : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ly x y z * (Hy1 x y z - Hy0 x y z) = -(dt * yee3dCurlY Ez_bar Ex_bar x y z))
    (h_faraday_z : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Lz x y z * (Hz1 x y z - Hz0 x y z) = -(dt * yee3dCurlZ Ex_bar Ey_bar x y z))
    (h_ampere_x : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Cx x y z * (Ex1 x y z - Ex0 x y z) =
        dt * (yee3dDualCurlX Hz_S0 Hy_B0 Hy_bar Hz_bar x y z + Jx_port x y z - Gx x y z * Ex_bar x y z))
    (h_ampere_y : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Cy x y z * (Ey1 x y z - Ey0 x y z) =
        dt * (yee3dDualCurlY Hx_B0 Hz_W0 Hz_bar Hx_bar x y z + Jy_port x y z - Gy x y z * Ey_bar x y z))
    (h_ampere_z : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Cz x y z * (Ez1 x y z - Ez0 x y z) =
        dt * (yee3dDualCurlZ Hy_W0 Hx_S0 Hx_bar Hy_bar x y z + Jz_port x y z - Gz x y z * Ez_bar x y z)) :
    let E_vol_0    := yee3dVolumeEnergy Nx Ny Nz Cx Cy Cz Lx Ly Lz Ex0 Ey0 Ez0 Hx0 Hy0 Hz0
    let E_vol_1    := yee3dVolumeEnergy Nx Ny Nz Cx Cy Cz Lx Ly Lz Ex1 Ey1 Ez1 Hx1 Hy1 Hz1
    let Q_joule3D  := yee3dVolumeJouleHeat Nx Ny Nz dt Gx Gy Gz Ex_bar Ey_bar Ez_bar
    let Phi_6walls := yee3dSixWallPoyntingFlux Nx Ny Nz dt
                        Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0
                        Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
    let Q_rad3D    := yee3dSixWallRadLoss Nx Ny Nz dt
                        Y_rad_W Z_rad_E Y_rad_S Z_rad_N Y_rad_B Z_rad_T
                        Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0
                        Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
    let W_port3D   := yee3dVolumePortWork Nx Ny Nz dt Ex_bar Ey_bar Ez_bar Jx_port Jy_port Jz_port
    Phi_6walls = -Q_rad3D ∧
    (0 : F) ≤ Q_rad3D ∧
    (E_vol_1 - E_vol_0) + Q_joule3D = -Q_rad3D + W_port3D ∧
    (E_vol_1 - E_vol_0) + Q_joule3D + Q_rad3D = W_port3D := by
  intro E_vol_0 E_vol_1 Q_joule3D Phi_6walls Q_rad3D W_port3D
  have h_ew_neg :
      finSum Ny (fun iy => finSum Nz (fun iz =>
        dt * (yee3dPoyntingX Hy_W0 Hz_W0 Ey_bar Ez_bar Hy_bar Hz_bar 0 iy.val iz.val -
              yee3dPoyntingX Hy_W0 Hz_W0 Ey_bar Ez_bar Hy_bar Hz_bar Nx iy.val iz.val))) =
        -(finSum Ny (fun iy => finSum Nz (fun iz =>
            dt * (Y_rad_W iy.val iz.val *
                    (sq (Ey_bar 0 iy.val iz.val) + sq (Ez_bar 0 iy.val iz.val)) +
                  Z_rad_E iy.val iz.val *
                    (sq (yee3dShiftX Hz_W0 Hz_bar Nx iy.val iz.val) +
                     sq (yee3dShiftX Hy_W0 Hy_bar Nx iy.val iz.val)))))) := by
    calc finSum Ny (fun iy => finSum Nz (fun iz =>
           dt * (yee3dPoyntingX Hy_W0 Hz_W0 Ey_bar Ez_bar Hy_bar Hz_bar 0 iy.val iz.val -
                 yee3dPoyntingX Hy_W0 Hz_W0 Ey_bar Ez_bar Hy_bar Hz_bar Nx iy.val iz.val)))
      _ = finSum Ny (fun iy => finSum Nz (fun iz =>
            -(dt * (Y_rad_W iy.val iz.val *
                      (sq (Ey_bar 0 iy.val iz.val) + sq (Ez_bar 0 iy.val iz.val)) +
                    Z_rad_E iy.val iz.val *
                      (sq (yee3dShiftX Hz_W0 Hz_bar Nx iy.val iz.val) +
                       sq (yee3dShiftX Hy_W0 Hy_bar Nx iy.val iz.val)))))) := by
          apply finSum_congr
          intro iy
          apply finSum_congr
          intro iz
          have hw := h_bc_W iy.val iz.val iy.isLt iz.isLt
          have he := h_bc_E iy.val iz.val iy.isLt iz.isLt
          unfold yee3dPoyntingX
          show dt * ((Ey_bar 0 iy.val iz.val * Hz_W0 iy.val iz.val -
                      Ez_bar 0 iy.val iz.val * Hy_W0 iy.val iz.val) -
                     (Ey_bar Nx iy.val iz.val * yee3dShiftX Hz_W0 Hz_bar Nx iy.val iz.val -
                      Ez_bar Nx iy.val iz.val * yee3dShiftX Hy_W0 Hy_bar Nx iy.val iz.val)) = _
          rw [hw.1, hw.2, he.1, he.2]
          exact m27_silver_muller_wall_pair dt _ _ _ _ _ _
      _ = -(finSum Ny (fun iy => finSum Nz (fun iz =>
            dt * (Y_rad_W iy.val iz.val *
                    (sq (Ey_bar 0 iy.val iz.val) + sq (Ez_bar 0 iy.val iz.val)) +
                  Z_rad_E iy.val iz.val *
                    (sq (yee3dShiftX Hz_W0 Hz_bar Nx iy.val iz.val) +
                     sq (yee3dShiftX Hy_W0 Hy_bar Nx iy.val iz.val)))))) := by
          rw [finSum_congr (fun iy => finSum_neg Nz _), finSum_neg Ny _]
  have h_ns_neg :
      finSum Nx (fun ix => finSum Nz (fun iz =>
        dt * (yee3dPoyntingY Hz_S0 Hx_S0 Ez_bar Ex_bar Hz_bar Hx_bar ix.val 0 iz.val -
              yee3dPoyntingY Hz_S0 Hx_S0 Ez_bar Ex_bar Hz_bar Hx_bar ix.val Ny iz.val))) =
        -(finSum Nx (fun ix => finSum Nz (fun iz =>
            dt * (Y_rad_S ix.val iz.val *
                    (sq (Ez_bar ix.val 0 iz.val) + sq (Ex_bar ix.val 0 iz.val)) +
                  Z_rad_N ix.val iz.val *
                    (sq (yee3dShiftY Hx_S0 Hx_bar ix.val Ny iz.val) +
                     sq (yee3dShiftY Hz_S0 Hz_bar ix.val Ny iz.val)))))) := by
    calc finSum Nx (fun ix => finSum Nz (fun iz =>
           dt * (yee3dPoyntingY Hz_S0 Hx_S0 Ez_bar Ex_bar Hz_bar Hx_bar ix.val 0 iz.val -
                 yee3dPoyntingY Hz_S0 Hx_S0 Ez_bar Ex_bar Hz_bar Hx_bar ix.val Ny iz.val)))
      _ = finSum Nx (fun ix => finSum Nz (fun iz =>
            -(dt * (Y_rad_S ix.val iz.val *
                      (sq (Ez_bar ix.val 0 iz.val) + sq (Ex_bar ix.val 0 iz.val)) +
                    Z_rad_N ix.val iz.val *
                      (sq (yee3dShiftY Hx_S0 Hx_bar ix.val Ny iz.val) +
                       sq (yee3dShiftY Hz_S0 Hz_bar ix.val Ny iz.val)))))) := by
          apply finSum_congr
          intro ix
          apply finSum_congr
          intro iz
          have hs := h_bc_S ix.val iz.val ix.isLt iz.isLt
          have hn := h_bc_N ix.val iz.val ix.isLt iz.isLt
          unfold yee3dPoyntingY
          show dt * ((Ez_bar ix.val 0 iz.val * Hx_S0 ix.val iz.val -
                      Ex_bar ix.val 0 iz.val * Hz_S0 ix.val iz.val) -
                     (Ez_bar ix.val Ny iz.val * yee3dShiftY Hx_S0 Hx_bar ix.val Ny iz.val -
                      Ex_bar ix.val Ny iz.val * yee3dShiftY Hz_S0 Hz_bar ix.val Ny iz.val)) = _
          rw [hs.1, hs.2, hn.1, hn.2]
          exact m27_silver_muller_wall_pair dt _ _ _ _ _ _
      _ = -(finSum Nx (fun ix => finSum Nz (fun iz =>
            dt * (Y_rad_S ix.val iz.val *
                    (sq (Ez_bar ix.val 0 iz.val) + sq (Ex_bar ix.val 0 iz.val)) +
                  Z_rad_N ix.val iz.val *
                    (sq (yee3dShiftY Hx_S0 Hx_bar ix.val Ny iz.val) +
                     sq (yee3dShiftY Hz_S0 Hz_bar ix.val Ny iz.val)))))) := by
          rw [finSum_congr (fun ix => finSum_neg Nz _), finSum_neg Nx _]
  have h_bt_neg :
      finSum Nx (fun ix => finSum Ny (fun iy =>
        dt * (yee3dPoyntingZ Hx_B0 Hy_B0 Ex_bar Ey_bar Hx_bar Hy_bar ix.val iy.val 0 -
              yee3dPoyntingZ Hx_B0 Hy_B0 Ex_bar Ey_bar Hx_bar Hy_bar ix.val iy.val Nz))) =
        -(finSum Nx (fun ix => finSum Ny (fun iy =>
            dt * (Y_rad_B ix.val iy.val *
                    (sq (Ex_bar ix.val iy.val 0) + sq (Ey_bar ix.val iy.val 0)) +
                  Z_rad_T ix.val iy.val *
                    (sq (yee3dShiftZ Hy_B0 Hy_bar ix.val iy.val Nz) +
                     sq (yee3dShiftZ Hx_B0 Hx_bar ix.val iy.val Nz)))))) := by
    calc finSum Nx (fun ix => finSum Ny (fun iy =>
           dt * (yee3dPoyntingZ Hx_B0 Hy_B0 Ex_bar Ey_bar Hx_bar Hy_bar ix.val iy.val 0 -
                 yee3dPoyntingZ Hx_B0 Hy_B0 Ex_bar Ey_bar Hx_bar Hy_bar ix.val iy.val Nz)))
      _ = finSum Nx (fun ix => finSum Ny (fun iy =>
            -(dt * (Y_rad_B ix.val iy.val *
                      (sq (Ex_bar ix.val iy.val 0) + sq (Ey_bar ix.val iy.val 0)) +
                    Z_rad_T ix.val iy.val *
                      (sq (yee3dShiftZ Hy_B0 Hy_bar ix.val iy.val Nz) +
                       sq (yee3dShiftZ Hx_B0 Hx_bar ix.val iy.val Nz)))))) := by
          apply finSum_congr
          intro ix
          apply finSum_congr
          intro iy
          have hb := h_bc_B ix.val iy.val ix.isLt iy.isLt
          have ht := h_bc_T ix.val iy.val ix.isLt iy.isLt
          unfold yee3dPoyntingZ
          show dt * ((Ex_bar ix.val iy.val 0 * Hy_B0 ix.val iy.val -
                      Ey_bar ix.val iy.val 0 * Hx_B0 ix.val iy.val) -
                     (Ex_bar ix.val iy.val Nz * yee3dShiftZ Hy_B0 Hy_bar ix.val iy.val Nz -
                      Ey_bar ix.val iy.val Nz * yee3dShiftZ Hx_B0 Hx_bar ix.val iy.val Nz)) = _
          rw [hb.1, hb.2, ht.1, ht.2]
          exact m27_silver_muller_wall_pair dt _ _ _ _ _ _
      _ = -(finSum Nx (fun ix => finSum Ny (fun iy =>
            dt * (Y_rad_B ix.val iy.val *
                    (sq (Ex_bar ix.val iy.val 0) + sq (Ey_bar ix.val iy.val 0)) +
                  Z_rad_T ix.val iy.val *
                    (sq (yee3dShiftZ Hy_B0 Hy_bar ix.val iy.val Nz) +
                     sq (yee3dShiftZ Hx_B0 Hx_bar ix.val iy.val Nz)))))) := by
          rw [finSum_congr (fun ix => finSum_neg Ny _), finSum_neg Nx _]
  have h_phi_eq : Phi_6walls = -Q_rad3D := by
    unfold Phi_6walls yee3dSixWallPoyntingFlux Q_rad3D yee3dSixWallRadLoss
    rw [h_ew_neg, h_ns_neg, h_bt_neg, ← neg_add, ← neg_add]
  have h_qrad_nn : (0 : F) ≤ Q_rad3D := by
    unfold Q_rad3D yee3dSixWallRadLoss
    apply add_nonneg
    · apply add_nonneg
      · apply finSum_nonneg Ny
        intro iy
        apply finSum_nonneg Nz
        intro iz
        have hr := h_rad_EW_nn iy.val iz.val iy.isLt iz.isLt
        exact mul_nonneg h_dt (add_nonneg
          (mul_nonneg hr.1 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
          (mul_nonneg hr.2 (add_nonneg (sq_nonneg _) (sq_nonneg _))))
      · apply finSum_nonneg Nx
        intro ix
        apply finSum_nonneg Nz
        intro iz
        have hr := h_rad_NS_nn ix.val iz.val ix.isLt iz.isLt
        exact mul_nonneg h_dt (add_nonneg
          (mul_nonneg hr.1 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
          (mul_nonneg hr.2 (add_nonneg (sq_nonneg _) (sq_nonneg _))))
    · apply finSum_nonneg Nx
      intro ix
      apply finSum_nonneg Ny
      intro iy
      have hr := h_rad_BT_nn ix.val iy.val ix.isLt iy.isLt
      exact mul_nonneg h_dt (add_nonneg
        (mul_nonneg hr.1 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_nonneg hr.2 (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  have h_vol : (E_vol_1 - E_vol_0) + Q_joule3D = Phi_6walls + W_port3D :=
    emergent_yee3d_volume_poynting_balance Nx Ny Nz dt
      Cx Cy Cz Lx Ly Lz Gx Gy Gz
      Ex0 Ex1 Ey0 Ey1 Ez0 Ez1 Hx0 Hx1 Hy0 Hy1 Hz0 Hz1
      Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
      Jx_port Jy_port Jz_port
      Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0
      h_Ex_bar h_Ey_bar h_Ez_bar h_Hx_bar h_Hy_bar h_Hz_bar
      h_faraday_x h_faraday_y h_faraday_z
      h_ampere_x h_ampere_y h_ampere_z
  have h_bal_neg : (E_vol_1 - E_vol_0) + Q_joule3D = -Q_rad3D + W_port3D := by
    rw [h_vol, h_phi_eq]
  have h_bal_lhs : (E_vol_1 - E_vol_0) + Q_joule3D + Q_rad3D = W_port3D := by
    rw [h_bal_neg, add_comm (-Q_rad3D) W_port3D, ← sub_eq_add_neg W_port3D Q_rad3D,
        sub_add_cancel W_port3D Q_rad3D]
  exact ⟨h_phi_eq, h_qrad_nn, h_bal_neg, h_bal_lhs⟩

/-- **Theorem 30.6a (`emergent_yee3d_volume_energy_and_joule_nonneg`)**:
    In any passive 3D medium (`Cx, Cy, Cz, Lx, Ly, Lz ≥ 0` and `Gx, Gy, Gz ≥ 0`, `0 ≤ dt`),
    both the 6-field 3D stored electromagnetic energy `E_vol` and the 3D Ohmic Joule dissipation
    `Q_joule3D` are unconditionally non-negative. -/
theorem emergent_yee3d_volume_energy_and_joule_nonneg
    (Nx Ny Nz : Nat) (dt : F)
    (Cx Cy Cz Lx Ly Lz Gx Gy Gz Ex Ey Ez Hx Hy Hz Ex_bar Ey_bar Ez_bar : Nat → Nat → Nat → F)
    (h_dt : (0 : F) ≤ dt)
    (h_lc_nn : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      (0 : F) ≤ Cx x y z ∧ (0 : F) ≤ Cy x y z ∧ (0 : F) ≤ Cz x y z ∧
      (0 : F) ≤ Lx x y z ∧ (0 : F) ≤ Ly x y z ∧ (0 : F) ≤ Lz x y z)
    (h_g_nn : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      (0 : F) ≤ Gx x y z ∧ (0 : F) ≤ Gy x y z ∧ (0 : F) ≤ Gz x y z) :
    (0 : F) ≤ yee3dVolumeEnergy Nx Ny Nz Cx Cy Cz Lx Ly Lz Ex Ey Ez Hx Hy Hz ∧
    (0 : F) ≤ yee3dVolumeJouleHeat Nx Ny Nz dt Gx Gy Gz Ex_bar Ey_bar Ez_bar := by
  have h_inv2 : (0 : F) ≤ inv 2 := le_of_lt (inv_pos two_pos)
  have h_half_nn : ∀ {m u : F}, (0 : F) ≤ m → (0 : F) ≤ (m * sq u) / 2 := by
    intro m u hm
    rw [div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg hm (sq_nonneg u)) h_inv2
  constructor
  · unfold yee3dVolumeEnergy yee3dVoxelEnergy
    apply m27_finSum3_nonneg Nx Ny Nz
    intro ix iy iz
    have hlc := h_lc_nn ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt
    exact add_nonneg
      (add_nonneg
        (add_nonneg (h_half_nn hlc.1) (h_half_nn hlc.2.1))
        (h_half_nn hlc.2.2.1))
      (add_nonneg
        (add_nonneg (h_half_nn hlc.2.2.2.1) (h_half_nn hlc.2.2.2.2.1))
        (h_half_nn hlc.2.2.2.2.2))
  · unfold yee3dVolumeJouleHeat
    apply m27_finSum3_nonneg Nx Ny Nz
    intro ix iy iz
    have hg := h_g_nn ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt
    exact mul_nonneg h_dt
      (add_nonneg
        (add_nonneg
          (mul_nonneg hg.1 (sq_nonneg _))
          (mul_nonneg hg.2.1 (sq_nonneg _)))
        (mul_nonneg hg.2.2 (sq_nonneg _)))

/-- **Theorem 30.6b (`emergent_yee3d_passive_radiative_decay`)**:
    In any undriven (`W_port3D = 0`) passive 3D Maxwell Yee volume (`0 ≤ Q_joule3D`, `0 ≤ Q_rad3D`)
    satisfying `(E_vol_1 - E_vol_0) + Q_joule3D + Q_rad3D = 0`, total 3D electromagnetic energy
    monotonically decays (`E_vol_1 ≤ E_vol_0`, with exact conservation `E_vol_1 = E_vol_0` in a
    lossless PEC/PMC cavity `Q_joule3D = 0 ∧ Q_rad3D = 0`). -/
theorem emergent_yee3d_passive_radiative_decay
    {E_vol_0 E_vol_1 Q_joule3D Q_rad3D : F}
    (h_bal : (E_vol_1 - E_vol_0) + Q_joule3D + Q_rad3D = 0)
    (h_joule_nn : (0 : F) ≤ Q_joule3D)
    (h_rad_nn : (0 : F) ≤ Q_rad3D) :
    E_vol_1 + (Q_joule3D + Q_rad3D) = E_vol_0 ∧
    E_vol_1 ≤ E_vol_0 := by
  have h_assoc : (E_vol_1 - E_vol_0) + (Q_joule3D + Q_rad3D) = 0 := by
    rw [← add_assoc]
    exact h_bal
  have h_diff : E_vol_0 - E_vol_1 = Q_joule3D + Q_rad3D := by
    have h_neg := eq_neg_of_add_eq_zero h_assoc
    rw [neg_sub E_vol_1 E_vol_0] at h_neg
    exact h_neg.symm
  have h_cons : E_vol_1 + (Q_joule3D + Q_rad3D) = E_vol_0 := by
    rw [← h_diff, add_comm E_vol_1 (E_vol_0 - E_vol_1), sub_add_cancel]
  have h_le : E_vol_1 ≤ E_vol_0 := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_diff]
    exact add_nonneg h_joule_nn h_rad_nn
  exact ⟨h_cons, h_le⟩

/-- **Theorem 30.6c (`emergent_yee3d_six_wall_radiation_strict_pos`)**:
    Strict positivity of 3D spatial radiation damping (`0 < Q_rad3D`) whenever `0 < dt` and at
    least one boundary patch (e.g., on the West radiation wall `x = 0` at `(y0, z0)`) has positive
    Silver-Müller admittance `0 < Y_rad_W y0.val z0.val` and non-zero tangential wave field
    `Ey_bar 0 y0.val z0.val ≠ 0`. -/
theorem emergent_yee3d_six_wall_radiation_strict_pos
    (Nx Ny Nz : Nat) (dt : F)
    (Y_rad_W Z_rad_E Y_rad_S Z_rad_N Y_rad_B Z_rad_T : Nat → Nat → F)
    (Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0 : Nat → Nat → F)
    (Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar : Nat → Nat → Nat → F)
    (y0 : Fin Ny) (z0 : Fin Nz)
    (h_dt : (0 : F) < dt)
    (h_rad_EW_nn : ∀ y z : Nat, y < Ny → z < Nz →
      (0 : F) ≤ Y_rad_W y z ∧ (0 : F) ≤ Z_rad_E y z)
    (h_rad_NS_nn : ∀ x z : Nat, x < Nx → z < Nz →
      (0 : F) ≤ Y_rad_S x z ∧ (0 : F) ≤ Z_rad_N x z)
    (h_rad_BT_nn : ∀ x y : Nat, x < Nx → y < Ny →
      (0 : F) ≤ Y_rad_B x y ∧ (0 : F) ≤ Z_rad_T x y)
    (h_yW_pos : (0 : F) < Y_rad_W y0.val z0.val)
    (h_Ey_ne : Ey_bar 0 y0.val z0.val ≠ 0) :
    (0 : F) <
      yee3dSixWallRadLoss Nx Ny Nz dt
        Y_rad_W Z_rad_E Y_rad_S Z_rad_N Y_rad_B Z_rad_T
        Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0
        Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar := by
  unfold yee3dSixWallRadLoss
  have h_dt_nn : (0 : F) ≤ dt := le_of_lt h_dt
  have h_ew_pos :
      (0 : F) < finSum Ny (fun iy => finSum Nz (fun iz =>
        dt * (Y_rad_W iy.val iz.val *
                (sq (Ey_bar 0 iy.val iz.val) + sq (Ez_bar 0 iy.val iz.val)) +
              Z_rad_E iy.val iz.val *
                (sq (yee3dShiftX Hz_W0 Hz_bar Nx iy.val iz.val) +
                 sq (yee3dShiftX Hy_W0 Hy_bar Nx iy.val iz.val))))) := by
    apply finSum_pos_of_pos_at Ny _ _ y0
    · apply finSum_pos_of_pos_at Nz _ _ z0
      · have hr0 := h_rad_EW_nn y0.val z0.val y0.isLt z0.isLt
        have h_e_pos : (0 : F) < sq (Ey_bar 0 y0.val z0.val) + sq (Ez_bar 0 y0.val z0.val) :=
          add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h_Ey_ne) (sq_nonneg _)
        have h_w_pos :
            (0 : F) < Y_rad_W y0.val z0.val *
              (sq (Ey_bar 0 y0.val z0.val) + sq (Ez_bar 0 y0.val z0.val)) :=
          OrderedField.mul_pos h_yW_pos h_e_pos
        have h_e_nn :
            (0 : F) ≤ Z_rad_E y0.val z0.val *
              (sq (yee3dShiftX Hz_W0 Hz_bar Nx y0.val z0.val) +
               sq (yee3dShiftX Hy_W0 Hy_bar Nx y0.val z0.val)) :=
          mul_nonneg hr0.2 (add_nonneg (sq_nonneg _) (sq_nonneg _))
        exact OrderedField.mul_pos h_dt (add_pos_of_pos_of_nonneg h_w_pos h_e_nn)
      · intro iz
        have hr := h_rad_EW_nn y0.val iz.val y0.isLt iz.isLt
        exact mul_nonneg h_dt_nn (add_nonneg
          (mul_nonneg hr.1 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
          (mul_nonneg hr.2 (add_nonneg (sq_nonneg _) (sq_nonneg _))))
    · intro iy
      apply finSum_nonneg Nz
      intro iz
      have hr := h_rad_EW_nn iy.val iz.val iy.isLt iz.isLt
      exact mul_nonneg h_dt_nn (add_nonneg
        (mul_nonneg hr.1 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_nonneg hr.2 (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  have h_ns_nn :
      (0 : F) ≤ finSum Nx (fun ix => finSum Nz (fun iz =>
        dt * (Y_rad_S ix.val iz.val *
                (sq (Ez_bar ix.val 0 iz.val) + sq (Ex_bar ix.val 0 iz.val)) +
              Z_rad_N ix.val iz.val *
                (sq (yee3dShiftY Hx_S0 Hx_bar ix.val Ny iz.val) +
                 sq (yee3dShiftY Hz_S0 Hz_bar ix.val Ny iz.val))))) := by
    apply finSum_nonneg Nx
    intro ix
    apply finSum_nonneg Nz
    intro iz
    have hr := h_rad_NS_nn ix.val iz.val ix.isLt iz.isLt
    exact mul_nonneg h_dt_nn (add_nonneg
      (mul_nonneg hr.1 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg hr.2 (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  have h_bt_nn :
      (0 : F) ≤ finSum Nx (fun ix => finSum Ny (fun iy =>
        dt * (Y_rad_B ix.val iy.val *
                (sq (Ex_bar ix.val iy.val 0) + sq (Ey_bar ix.val iy.val 0)) +
              Z_rad_T ix.val iy.val *
                (sq (yee3dShiftZ Hy_B0 Hy_bar ix.val iy.val Nz) +
                 sq (yee3dShiftZ Hx_B0 Hx_bar ix.val iy.val Nz))))) := by
    apply finSum_nonneg Nx
    intro ix
    apply finSum_nonneg Ny
    intro iy
    have hr := h_rad_BT_nn ix.val iy.val ix.isLt iy.isLt
    exact mul_nonneg h_dt_nn (add_nonneg
      (mul_nonneg hr.1 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg hr.2 (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h_ew_pos h_ns_nn) h_bt_nn

/-- Constructive 3D Kronecker delta collapse over an `Nx × Ny × Nz` volume (zero `Classical.choice`). -/
theorem emergent_yee3d_finSum3_ite_eq
    (Nx Ny Nz : Nat) (x0 : Fin Nx) (y0 : Fin Ny) (z0 : Fin Nz)
    (g : Fin Nx → Fin Ny → Fin Nz → F) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
      if x0 = ix ∧ y0 = iy ∧ z0 = iz then g ix iy iz else 0))) =
      g x0 y0 z0 := by
  have h_plane :
      ∀ (ix : Fin Nx) (iy : Fin Ny),
        finSum Nz (fun iz => if x0 = ix ∧ y0 = iy ∧ z0 = iz then g ix iy iz else 0) =
          if x0 = ix ∧ y0 = iy then g ix iy z0 else 0 := by
    intro ix iy
    cases (inferInstance : Decidable (x0 = ix ∧ y0 = iy)) with
    | isTrue hxy =>
      rw [if_pos hxy]
      have h_z :
          finSum Nz (fun iz => if x0 = ix ∧ y0 = iy ∧ z0 = iz then g ix iy iz else 0) =
          finSum Nz (fun iz => if z0 = iz then g ix iy iz else 0) := by
        apply finSum_congr
        intro iz
        cases (inferInstance : Decidable (z0 = iz)) with
        | isTrue hz => rw [if_pos ⟨hxy.1, hxy.2, hz⟩, if_pos hz]
        | isFalse hz =>
          have hnot : ¬(x0 = ix ∧ y0 = iy ∧ z0 = iz) := fun h => hz h.2.2
          rw [if_neg hnot, if_neg hz]
      rw [h_z]
      exact finSum_ite_eq Nz z0 (fun iz => g ix iy iz)
    | isFalse hxy =>
      rw [if_neg hxy]
      have h0 :
          finSum Nz (fun iz => if x0 = ix ∧ y0 = iy ∧ z0 = iz then g ix iy iz else 0) =
          finSum Nz (fun _ => (0 : F)) := by
        apply finSum_congr
        intro iz
        have hnot : ¬(x0 = ix ∧ y0 = iy ∧ z0 = iz) := fun h => hxy ⟨h.1, h.2.1⟩
        exact if_neg hnot
      rw [h0]
      exact finSum_zero Nz
  have h_line :
      ∀ (ix : Fin Nx),
        finSum Ny (fun iy => if x0 = ix ∧ y0 = iy then g ix iy z0 else 0) =
          if x0 = ix then g ix y0 z0 else 0 := by
    intro ix
    cases (inferInstance : Decidable (x0 = ix)) with
    | isTrue hx =>
      rw [if_pos hx]
      have h_y :
          finSum Ny (fun iy => if x0 = ix ∧ y0 = iy then g ix iy z0 else 0) =
          finSum Ny (fun iy => if y0 = iy then g ix iy z0 else 0) := by
        apply finSum_congr
        intro iy
        cases (inferInstance : Decidable (y0 = iy)) with
        | isTrue hy => rw [if_pos ⟨hx, hy⟩, if_pos hy]
        | isFalse hy =>
          have hnot : ¬(x0 = ix ∧ y0 = iy) := fun h => hy h.2
          rw [if_neg hnot, if_neg hy]
      rw [h_y]
      exact finSum_ite_eq Ny y0 (fun iy => g ix iy z0)
    | isFalse hx =>
      rw [if_neg hx]
      have h0 :
          finSum Ny (fun iy => if x0 = ix ∧ y0 = iy then g ix iy z0 else 0) =
          finSum Ny (fun _ => (0 : F)) := by
        apply finSum_congr
        intro iy
        have hnot : ¬(x0 = ix ∧ y0 = iy) := fun h => hx h.1
        exact if_neg hnot
      rw [h0]
      exact finSum_zero Ny
  calc finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
         if x0 = ix ∧ y0 = iy ∧ z0 = iz then g ix iy iz else 0)))
    _ = finSum Nx (fun ix => finSum Ny (fun iy =>
          if x0 = ix ∧ y0 = iy then g ix iy z0 else 0)) :=
        finSum_congr (fun ix => finSum_congr (fun iy => h_plane ix iy))
    _ = finSum Nx (fun ix => if x0 = ix then g ix y0 z0 else 0) :=
        finSum_congr h_line
    _ = g x0 y0 z0 := finSum_ite_eq Nx x0 (fun ix => g ix y0 z0)

/-- Collapse of 3D volume port work when two $z$-directed dipole/via circuit ports at
    `(x1, y1, z1)` and `(x2, y2, z2)` inject currents `i_C1` and `i_C2` into the 3D Yee volume. -/
theorem emergent_yee3d_two_port_work_collapse
    (Nx Ny Nz : Nat) (dt i_C1 i_C2 : F)
    (x1 x2 : Fin Nx) (y1 y2 : Fin Ny) (z1 z2 : Fin Nz)
    (Ex_bar Ey_bar Ez_bar Jx_port Jy_port Jz_port : Nat → Nat → Nat → F)
    (h_jx0 : ∀ (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz), Jx_port ix.val iy.val iz.val = 0)
    (h_jy0 : ∀ (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz), Jy_port ix.val iy.val iz.val = 0)
    (h_jz : ∀ (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz),
      Jz_port ix.val iy.val iz.val =
        (if x1 = ix ∧ y1 = iy ∧ z1 = iz then i_C1 else 0) +
        (if x2 = ix ∧ y2 = iy ∧ z2 = iz then i_C2 else 0)) :
    yee3dVolumePortWork Nx Ny Nz dt Ex_bar Ey_bar Ez_bar Jx_port Jy_port Jz_port =
      dt * (Ez_bar x1.val y1.val z1.val * i_C1) + dt * (Ez_bar x2.val y2.val z2.val * i_C2) := by
  unfold yee3dVolumePortWork
  let f1 := fun (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz) =>
    if x1 = ix ∧ y1 = iy ∧ z1 = iz then dt * (Ez_bar ix.val iy.val iz.val * i_C1) else 0
  let f2 := fun (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz) =>
    if x2 = ix ∧ y2 = iy ∧ z2 = iz then dt * (Ez_bar ix.val iy.val iz.val * i_C2) else 0
  have h_vox :
      ∀ (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz),
        dt * ((Ex_bar ix.val iy.val iz.val * Jx_port ix.val iy.val iz.val +
               Ey_bar ix.val iy.val iz.val * Jy_port ix.val iy.val iz.val) +
              Ez_bar ix.val iy.val iz.val * Jz_port ix.val iy.val iz.val) =
          f1 ix iy iz + f2 ix iy iz := by
    intro ix iy iz
    rw [h_jx0 ix iy iz, h_jy0 ix iy iz, mul_zero, mul_zero, add_zero, zero_add,
        h_jz ix iy iz, mul_add (Ez_bar ix.val iy.val iz.val), mul_add dt,
        mul_ite_zero (x1 = ix ∧ y1 = iy ∧ z1 = iz) (Ez_bar ix.val iy.val iz.val) i_C1,
        mul_ite_zero (x1 = ix ∧ y1 = iy ∧ z1 = iz) dt (Ez_bar ix.val iy.val iz.val * i_C1),
        mul_ite_zero (x2 = ix ∧ y2 = iy ∧ z2 = iz) (Ez_bar ix.val iy.val iz.val) i_C2,
        mul_ite_zero (x2 = ix ∧ y2 = iy ∧ z2 = iz) dt (Ez_bar ix.val iy.val iz.val * i_C2)]
  calc finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
         dt * ((Ex_bar ix.val iy.val iz.val * Jx_port ix.val iy.val iz.val +
                Ey_bar ix.val iy.val iz.val * Jy_port ix.val iy.val iz.val) +
               Ez_bar ix.val iy.val iz.val * Jz_port ix.val iy.val iz.val))))
    _ = finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
          f1 ix iy iz + f2 ix iy iz))) := m27_finSum3_congr h_vox
    _ = finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f1 ix iy iz))) +
        finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f2 ix iy iz))) :=
        m27_finSum3_add Nx Ny Nz f1 f2
    _ = dt * (Ez_bar x1.val y1.val z1.val * i_C1) + dt * (Ez_bar x2.val y2.val z2.val * i_C2) := by
        rw [emergent_yee3d_finSum3_ite_eq Nx Ny Nz x1 y1 z1
              (fun ix iy iz => dt * (Ez_bar ix.val iy.val iz.val * i_C1)),
            emergent_yee3d_finSum3_ite_eq Nx Ny Nz x2 y2 z2
              (fun ix iy iz => dt * (Ez_bar ix.val iy.val iz.val * i_C2))]

/-- **Theorem 30.6d (`emergent_yee3d_radiation_damped_two_cap_accounting`)**:
    3D Full-Wave Maxwell Resolution of the Lossless (`Gx = Gy = Gz = 0`) Two-Capacitor Paradox:
    When two lumped capacitors `0 < C1` and `0 < C2` at arbitrary 3D voxel coordinates
    `(x1, y1, z1)` and `(x2, y2, z2)` are coupled purely through a lossless 6-field `Nx × Ny × Nz`
    3D Maxwell Yee volume terminated by passive 6-wall Silver-Müller radiation boundaries (`0 ≤ dt`),
    exact total 3D electromagnetic energy conservation and radiative Lyapunov decay emerge with
    ZERO Ohmic resistance:
    - `(E_C1_1 + E_C2_1 + E_vol_1) + Q_rad3D = E_C1_0 + E_C2_0 + E_vol_0`
    - `0 ≤ Q_rad3D`
    - `E_C1_1 + E_C2_1 + E_vol_1 ≤ E_C1_0 + E_C2_0 + E_vol_0`! -/
theorem emergent_yee3d_radiation_damped_two_cap_accounting
    (Nx Ny Nz : Nat) (dt C1 C2 vC1_0 vC1_1 vC2_0 vC2_1 vC1_bar vC2_bar i_C1 i_C2 : F)
    (x1 x2 : Fin Nx) (y1 y2 : Fin Ny) (z1 z2 : Fin Nz)
    (Cx Cy Cz Lx Ly Lz Gx Gy Gz
     Ex0 Ex1 Ey0 Ey1 Ez0 Ez1 Hx0 Hx1 Hy0 Hy1 Hz0 Hz1
     Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
     Jx_port Jy_port Jz_port : Nat → Nat → Nat → F)
    (Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0
     Y_rad_W Z_rad_E Y_rad_S Z_rad_N Y_rad_B Z_rad_T : Nat → Nat → F)
    (h_dt : (0 : F) ≤ dt)
    (h_lossless : ∀ x y z : Nat, Gx x y z = 0 ∧ Gy x y z = 0 ∧ Gz x y z = 0)
    (h_rad_EW_nn : ∀ y z : Nat, y < Ny → z < Nz →
      (0 : F) ≤ Y_rad_W y z ∧ (0 : F) ≤ Z_rad_E y z)
    (h_rad_NS_nn : ∀ x z : Nat, x < Nx → z < Nz →
      (0 : F) ≤ Y_rad_S x z ∧ (0 : F) ≤ Z_rad_N x z)
    (h_rad_BT_nn : ∀ x y : Nat, x < Nx → y < Ny →
      (0 : F) ≤ Y_rad_B x y ∧ (0 : F) ≤ Z_rad_T x y)
    (h_bc_W : ∀ y z : Nat, y < Ny → z < Nz →
      Hz_W0 y z = -(Y_rad_W y z * Ey_bar 0 y z) ∧
      Hy_W0 y z = Y_rad_W y z * Ez_bar 0 y z)
    (h_bc_E : ∀ y z : Nat, y < Ny → z < Nz →
      Ey_bar Nx y z = Z_rad_E y z * yee3dShiftX Hz_W0 Hz_bar Nx y z ∧
      Ez_bar Nx y z = -(Z_rad_E y z * yee3dShiftX Hy_W0 Hy_bar Nx y z))
    (h_bc_S : ∀ x z : Nat, x < Nx → z < Nz →
      Hx_S0 x z = -(Y_rad_S x z * Ez_bar x 0 z) ∧
      Hz_S0 x z = Y_rad_S x z * Ex_bar x 0 z)
    (h_bc_N : ∀ x z : Nat, x < Nx → z < Nz →
      Ez_bar x Ny z = Z_rad_N x z * yee3dShiftY Hx_S0 Hx_bar x Ny z ∧
      Ex_bar x Ny z = -(Z_rad_N x z * yee3dShiftY Hz_S0 Hz_bar x Ny z))
    (h_bc_B : ∀ x y : Nat, x < Nx → y < Ny →
      Hy_B0 x y = -(Y_rad_B x y * Ex_bar x y 0) ∧
      Hx_B0 x y = Y_rad_B x y * Ey_bar x y 0)
    (h_bc_T : ∀ x y : Nat, x < Nx → y < Ny →
      Ex_bar x y Nz = Z_rad_T x y * yee3dShiftZ Hy_B0 Hy_bar x y Nz ∧
      Ey_bar x y Nz = -(Z_rad_T x y * yee3dShiftZ Hx_B0 Hx_bar x y Nz))
    (h_Ex_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ex_bar x y z = (Ex0 x y z + Ex1 x y z) / (1 + 1))
    (h_Ey_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ey_bar x y z = (Ey0 x y z + Ey1 x y z) / (1 + 1))
    (h_Ez_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ez_bar x y z = (Ez0 x y z + Ez1 x y z) / (1 + 1))
    (h_Hx_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Hx_bar x y z = (Hx0 x y z + Hx1 x y z) / (1 + 1))
    (h_Hy_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Hy_bar x y z = (Hy0 x y z + Hy1 x y z) / (1 + 1))
    (h_Hz_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Hz_bar x y z = (Hz0 x y z + Hz1 x y z) / (1 + 1))
    (h_faraday_x : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Lx x y z * (Hx1 x y z - Hx0 x y z) = -(dt * yee3dCurlX Ey_bar Ez_bar x y z))
    (h_faraday_y : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ly x y z * (Hy1 x y z - Hy0 x y z) = -(dt * yee3dCurlY Ez_bar Ex_bar x y z))
    (h_faraday_z : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Lz x y z * (Hz1 x y z - Hz0 x y z) = -(dt * yee3dCurlZ Ex_bar Ey_bar x y z))
    (h_ampere_x : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Cx x y z * (Ex1 x y z - Ex0 x y z) =
        dt * (yee3dDualCurlX Hz_S0 Hy_B0 Hy_bar Hz_bar x y z + Jx_port x y z - Gx x y z * Ex_bar x y z))
    (h_ampere_y : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Cy x y z * (Ey1 x y z - Ey0 x y z) =
        dt * (yee3dDualCurlY Hx_B0 Hz_W0 Hz_bar Hx_bar x y z + Jy_port x y z - Gy x y z * Ey_bar x y z))
    (h_ampere_z : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Cz x y z * (Ez1 x y z - Ez0 x y z) =
        dt * (yee3dDualCurlZ Hy_W0 Hx_S0 Hx_bar Hy_bar x y z + Jz_port x y z - Gz x y z * Ez_bar x y z))
    (h_jx0 : ∀ (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz), Jx_port ix.val iy.val iz.val = 0)
    (h_jy0 : ∀ (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz), Jy_port ix.val iy.val iz.val = 0)
    (h_jz : ∀ (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz),
      Jz_port ix.val iy.val iz.val =
        (if x1 = ix ∧ y1 = iy ∧ z1 = iz then i_C1 else 0) +
        (if x2 = ix ∧ y2 = iy ∧ z2 = iz then i_C2 else 0))
    (h_cap1 : C1 * (vC1_1 - vC1_0) = -(dt * i_C1))
    (h_mid1 : vC1_bar = (vC1_0 + vC1_1) / (1 + 1))
    (h_via1 : Ez_bar x1.val y1.val z1.val = vC1_bar)
    (h_cap2 : C2 * (vC2_1 - vC2_0) = -(dt * i_C2))
    (h_mid2 : vC2_bar = (vC2_0 + vC2_1) / (1 + 1))
    (h_via2 : Ez_bar x2.val y2.val z2.val = vC2_bar) :
    let E_C1_0  := (C1 * sq vC1_0) / 2
    let E_C1_1  := (C1 * sq vC1_1) / 2
    let E_C2_0  := (C2 * sq vC2_0) / 2
    let E_C2_1  := (C2 * sq vC2_1) / 2
    let E_vol_0 := yee3dVolumeEnergy Nx Ny Nz Cx Cy Cz Lx Ly Lz Ex0 Ey0 Ez0 Hx0 Hy0 Hz0
    let E_vol_1 := yee3dVolumeEnergy Nx Ny Nz Cx Cy Cz Lx Ly Lz Ex1 Ey1 Ez1 Hx1 Hy1 Hz1
    let Q_rad3D := yee3dSixWallRadLoss Nx Ny Nz dt
                     Y_rad_W Z_rad_E Y_rad_S Z_rad_N Y_rad_B Z_rad_T
                     Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0
                     Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
    (E_C1_1 + E_C2_1 + E_vol_1) + Q_rad3D = E_C1_0 + E_C2_0 + E_vol_0 ∧
    (0 : F) ≤ Q_rad3D ∧
    E_C1_1 + E_C2_1 + E_vol_1 ≤ E_C1_0 + E_C2_0 + E_vol_0 := by
  intro E_C1_0 E_C1_1 E_C2_0 E_C2_1 E_vol_0 E_vol_1 Q_rad3D
  have h_rad :=
    emergent_yee3d_radiation_damped_volume_balance Nx Ny Nz dt
      Cx Cy Cz Lx Ly Lz Gx Gy Gz
      Ex0 Ex1 Ey0 Ey1 Ez0 Ez1 Hx0 Hx1 Hy0 Hy1 Hz0 Hz1
      Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
      Jx_port Jy_port Jz_port
      Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0
      Y_rad_W Z_rad_E Y_rad_S Z_rad_N Y_rad_B Z_rad_T
      h_dt h_rad_EW_nn h_rad_NS_nn h_rad_BT_nn
      h_bc_W h_bc_E h_bc_S h_bc_N h_bc_B h_bc_T
      h_Ex_bar h_Ey_bar h_Ez_bar h_Hx_bar h_Hy_bar h_Hz_bar
      h_faraday_x h_faraday_y h_faraday_z
      h_ampere_x h_ampere_y h_ampere_z
  have h_qrad_nn : (0 : F) ≤ Q_rad3D := h_rad.2.1
  have h_joule_zero : yee3dVolumeJouleHeat Nx Ny Nz dt Gx Gy Gz Ex_bar Ey_bar Ez_bar = 0 := by
    unfold yee3dVolumeJouleHeat
    calc finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
           dt * ((Gx ix.val iy.val iz.val * sq (Ex_bar ix.val iy.val iz.val) +
                  Gy ix.val iy.val iz.val * sq (Ey_bar ix.val iy.val iz.val)) +
                 Gz ix.val iy.val iz.val * sq (Ez_bar ix.val iy.val iz.val)))))
      _ = finSum Nx (fun _ => finSum Ny (fun _ => finSum Nz (fun _ => (0 : F)))) := by
          apply m27_finSum3_congr
          intro ix iy iz
          have hl := h_lossless ix.val iy.val iz.val
          rw [hl.1, hl.2.1, hl.2.2, zero_mul, zero_mul, zero_mul, add_zero, add_zero, mul_zero]
      _ = 0 := m27_finSum3_zero Nx Ny Nz
  have h_wport :
      yee3dVolumePortWork Nx Ny Nz dt Ex_bar Ey_bar Ez_bar Jx_port Jy_port Jz_port =
        dt * (vC1_bar * i_C1) + dt * (vC2_bar * i_C2) := by
    rw [emergent_yee3d_two_port_work_collapse Nx Ny Nz dt i_C1 i_C2
          x1 x2 y1 y2 z1 z2 Ex_bar Ey_bar Ez_bar Jx_port Jy_port Jz_port h_jx0 h_jy0 h_jz,
        h_via1, h_via2]
  have h_vol_step :
      (E_vol_1 - E_vol_0) + Q_rad3D = dt * (vC1_bar * i_C1) + dt * (vC2_bar * i_C2) := by
    have hb :
        (E_vol_1 - E_vol_0) +
          yee3dVolumeJouleHeat Nx Ny Nz dt Gx Gy Gz Ex_bar Ey_bar Ez_bar + Q_rad3D =
          yee3dVolumePortWork Nx Ny Nz dt Ex_bar Ey_bar Ez_bar Jx_port Jy_port Jz_port :=
      h_rad.2.2.2
    rw [h_joule_zero, add_zero, h_wport] at hb
    exact hb
  have h_c1_mid : (vC1_1 + vC1_0) / 2 = vC1_bar := by
    show (vC1_1 + vC1_0) / (1 + 1) = vC1_bar
    rw [add_comm vC1_1 vC1_0]
    exact h_mid1.symm
  have h_c2_mid : (vC2_1 + vC2_0) / 2 = vC2_bar := by
    show (vC2_1 + vC2_0) / (1 + 1) = vC2_bar
    rw [add_comm vC2_1 vC2_0]
    exact h_mid2.symm
  have h_c1_diff : E_C1_1 - E_C1_0 = -(dt * (vC1_bar * i_C1)) := by
    show (C1 * sq vC1_1) / 2 - (C1 * sq vC1_0) / 2 = -(dt * (vC1_bar * i_C1))
    rw [midpoint_quadratic_diff C1 vC1_1 vC1_0, h_c1_mid, h_cap1,
        neg_mul (dt * i_C1) vC1_bar, mul_assoc dt i_C1 vC1_bar, mul_comm i_C1 vC1_bar]
  have h_c2_diff : E_C2_1 - E_C2_0 = -(dt * (vC2_bar * i_C2)) := by
    show (C2 * sq vC2_1) / 2 - (C2 * sq vC2_0) / 2 = -(dt * (vC2_bar * i_C2))
    rw [midpoint_quadratic_diff C2 vC2_1 vC2_0, h_c2_mid, h_cap2,
        neg_mul (dt * i_C2) vC2_bar, mul_assoc dt i_C2 vC2_bar, mul_comm i_C2 vC2_bar]
  let P := dt * (vC1_bar * i_C1) + dt * (vC2_bar * i_C2)
  have h_tot_bal :
      ((E_C1_1 + E_C2_1 + E_vol_1) - (E_C1_0 + E_C2_0 + E_vol_0)) + 0 + Q_rad3D = 0 := by
    rw [add_zero, m27_three_sub_decomp E_C1_1 E_C2_1 E_vol_1 E_C1_0 E_C2_0 E_vol_0,
        h_c1_diff, h_c2_diff, ← neg_add, add_assoc (-P) (E_vol_1 - E_vol_0) Q_rad3D,
        h_vol_step, neg_add_cancel P]
  have h_decay :=
    emergent_yee3d_passive_radiative_decay h_tot_bal (le_refl 0) h_qrad_nn
  rw [zero_add] at h_decay
  exact ⟨h_decay.1, h_qrad_nn, h_decay.2⟩

/-- **Theorem 30.6e (`emergent_yee3d_trajectory_conservation`)**:
    Multi-step `K : Nat` trajectory 3D radiative Maxwell Yee volume conservation across arbitrary
    variable time steps `dt_k`:
    `(E_vol K - E_vol 0) + cumTrajectorySum (fun k => Q_joule3D k + Q_rad3D k) K = cumTrajectorySum W_port3D K`. -/
theorem emergent_yee3d_trajectory_conservation
    (K : Nat) (E_vol Q_joule3D Q_rad3D W_port3D : Nat → F)
    (h_step : ∀ k : Nat, (E_vol (k + 1) - E_vol k) + Q_joule3D k + Q_rad3D k = W_port3D k) :
    (E_vol K - E_vol 0) + cumTrajectorySum (fun k => Q_joule3D k + Q_rad3D k) K =
      cumTrajectorySum W_port3D K := by
  apply simulator_trajectory_conservation K E_vol (fun k => Q_joule3D k + Q_rad3D k) W_port3D
  intro k
  rw [← add_assoc]
  exact h_step k

end ThreeDimMaxwellYeeSpaceModule
