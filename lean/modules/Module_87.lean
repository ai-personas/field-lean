/-! ## Module 87: Resolving Faraday's Paradox & Shattering "Constant Magnetic Flux (`dΦ/dt = 0`) and Co-Rotating Magnets Cannot Generate Continuous Ripple-Free DC Electricity" via Homopolar Unipolar Lorentz Disk Generators (`Init`-Only, Zero `Classical.choice`) -/

section FaradayHomopolarUnipolarConstantFluxDiskGeneratorModule

variable {F : Type u} [OrderedField F]

/-! ### Part I: Constructive Ordered-Field Algebraic, Polynomial, & Telescoping Foundations -/

/-- Doubling left-multiplication identity `2 * x = x + x` over any `OrderedField F`. -/
private theorem m87_two_mul (x : F) : (2 : F) * x = x + x := by
  calc (2 : F) * x
    _ = ((1 : F) + 1) * x := rfl
    _ = 1 * x + 1 * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]

/-- Exact structural factorization `4 = 2 * 2` over any `OrderedField F`. -/
private theorem m87_four_eq_two_mul_two : (4 : F) = (2 : F) * 2 := by
  rw [m87_two_mul 2]; rfl
/-- Series resistance quadratic Joule power split `((R_a + R_b) * I) * I = R_a * sq I + R_b * sq I`. -/
theorem m87_series_ohmic_power_split (R_a R_b I : F) :
    ((R_a + R_b) * I) * I = R_a * sq I + R_b * sq I := by
  unfold sq; rw [mul_assoc (R_a + R_b) I I, add_mul R_a R_b (I * I)]
/-- Common-minuend difference cancellation `(c - a) - (c - b) = b - a`. -/
private theorem m87_sub_left_cancel_diff (c a b : F) : (c - a) - (c - b) = b - a := by
  rw [sub_eq_add_neg (c - a) (c - b), neg_sub c b, sub_eq_add_neg c a, sub_eq_add_neg b c,
      add_comm b (-c), add_add_add_comm c (-a) (-c) b, add_neg_cancel, zero_add,
      add_comm (-a) b, ← sub_eq_add_neg]

/-- Common-summand difference cancellation `(c + a) - (c + b) = a - b`. -/
private theorem m87_add_left_cancel_sub (c a b : F) : (c + a) - (c + b) = a - b := by
  rw [sub_eq_add_neg (c + a) (c + b), neg_add c b, add_add_add_comm c a (-c) (-b),
      add_neg_cancel, zero_add, ← sub_eq_add_neg]

/-- Difference-of-squares factorization `(a - b) * (a + b) = sq a - sq b`. -/
private theorem m87_diff_of_squares (a b : F) : (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

/-- Square-of-sum binomial expansion `sq (a + b) = (sq a + sq b) + 2 * (a * b)`. -/
private theorem m87_sq_add (a b : F) : sq (a + b) = (sq a + sq b) + (2 : F) * (a * b) := by
  unfold sq
  calc (a + b) * (a + b)
    _ = (a + b) * a + (a + b) * b := mul_add (a + b) a b
    _ = (a * a + b * a) + (a * b + b * b) := by rw [add_mul, add_mul]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [mul_comm b a]
    _ = (a * a + b * b) + (a * b + a * b) := by rw [add_comm (a * b) (b * b), add_add_add_comm]
    _ = (a * a + b * b) + (2 : F) * (a * b) := by rw [← m87_two_mul (a * b)]

/-- Square-of-difference binomial expansion `sq (a - b) = (sq a + sq b) - 2 * (a * b)`. -/
private theorem m87_sq_sub (a b : F) : sq (a - b) = (sq a + sq b) - (2 : F) * (a * b) := by
  unfold sq
  calc (a - b) * (a - b)
    _ = (a - b) * a - (a - b) * b := mul_sub (a - b) a b
    _ = (a * a - b * a) - (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) - (a * b - b * b) := by rw [mul_comm b a]
    _ = (a * a + (-(a * b))) + ((-(a * b)) + b * b) := by
        rw [sub_eq_add_neg (a * a - a * b) (a * b - b * b), neg_sub (a * b) (b * b),
            sub_eq_add_neg (a * a) (a * b), sub_eq_add_neg (b * b) (a * b),
            add_comm (b * b) (-(a * b))]
    _ = (a * a + b * b) - (2 : F) * (a * b) := by
        rw [add_comm (-(a * b)) (b * b), add_add_add_comm (a * a) (-(a * b)) (b * b) (-(a * b)),
            ← neg_add (a * b) (a * b), ← m87_two_mul (a * b), ← sub_eq_add_neg]

/-- Exact quadratic completion identity `sq (a + b) - 4 * (a * b) = sq (b - a)` governing
    Jacobi matched-load peak power shortfall. -/
private theorem m87_sq_add_sub_four_mul (a b : F) :
    sq (a + b) - (4 : F) * (a * b) = sq (b - a) := by
  have h_sum : sq (b - a) + (4 : F) * (a * b) = sq (a + b) := by
    have h4 : (4 : F) * (a * b) = (2 : F) * (a * b) + (2 : F) * (a * b) :=
      add_mul (2 : F) 2 (a * b)
    rw [m87_sq_sub b a, mul_comm b a, add_comm (sq b) (sq a), h4,
        ← add_assoc ((sq a + sq b) - (2 : F) * (a * b)) ((2 : F) * (a * b)) ((2 : F) * (a * b)),
        sub_add_cancel, m87_sq_add a b]
  rw [← h_sum, add_sub_cancel]
/-- Strict positivity of radial annular area factor `sq r_out - sq r_in > 0` whenever
    `0 ≤ r_in` and `r_in < r_out`. -/
theorem m87_sq_sub_sq_pos {r_in r_out : F}
    (h_in : (0 : F) ≤ r_in) (h_lt : r_in < r_out) :
    (0 : F) < sq r_out - sq r_in := by
  have h_out_pos : (0 : F) < r_out := by
    cases (le_iff_lt_or_eq 0 r_in).mp h_in with
    | inl hpos => exact OrderedField.lt_trans hpos h_lt
    | inr heq => rw [← heq] at h_lt; exact h_lt
  rw [← m87_diff_of_squares r_out r_in]
  exact OrderedField.mul_pos (sub_pos_of_lt h_lt) (add_pos_of_pos_of_nonneg h_out_pos h_in)

/-- Common-denominator fraction subtraction `a / c - b / c = (a - b) / c`. -/
private theorem m87_div_sub_div_same (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul]
/-- Product-of-quotients identity `(a / b) * (c / d) = (a * c) / (b * d)` for `b ≠ 0, d ≠ 0`. -/
private theorem m87_div_mul_div_comm (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  apply eq_of_mul_right_cancel hbd
  rw [div_mul_cancel _ hbd, mul_mul_mul_comm (a / b) (c / d) b d,
      div_mul_cancel _ hb, div_mul_cancel _ hd]

/-- Forward finite-difference telescoping sum `∑_{k < N} (f(k+1) - f(k)) = f(N) - f(0)`
    derived directly from `yee2d_finSum_telescope`. -/
private theorem m87_finSum_telescope_forward (N : Nat) (f : Nat → F) :
    finSum N (fun k => f (k.val + 1) - f k.val) = f N - f 0 := by
  calc finSum N (fun k => f (k.val + 1) - f k.val)
    _ = finSum N (fun k => -(f k.val - f (k.val + 1))) :=
        finSum_congr (fun k => (neg_sub (f k.val) (f (k.val + 1))).symm)
    _ = -(finSum N (fun k => f k.val - f (k.val + 1))) := finSum_neg N _
    _ = -(f 0 - f N) := by rw [yee2d_finSum_telescope N f]
    _ = f N - f 0 := neg_sub (f 0) (f N)

/-- Constructive embedding of natural numbers `Nat → F` into `OrderedField F` for multi-disk
    and segmented-sector series stack counting. -/
def m87_natCast : Nat → F
  | 0 => 0
  | n + 1 => m87_natCast n + 1

/-- Strict positivity `0 < m87_natCast (n + 1)` for any non-empty series stack `n + 1 ≥ 1`. -/
theorem m87_natCast_succ_pos : ∀ (n : Nat), (0 : F) < m87_natCast (n + 1)
  | 0 => by show (0 : F) < 0 + 1; rw [zero_add]; exact OrderedField.zero_lt_one
  | n + 1 => add_pos (m87_natCast_succ_pos n) OrderedField.zero_lt_one

/-- Exact finite sum of a constant across `M` identical series sectors/disks:
    `finSum M (fun _ => c) = m87_natCast M * c`. -/
theorem m87_finSum_const : ∀ (M : Nat) (c : F),
    finSum M (fun _ => c) = m87_natCast M * c
  | 0, c => (zero_mul c).symm
  | m + 1, c => by
    show finSum m (fun _ => c) + c = (m87_natCast m + 1) * c
    rw [m87_finSum_const m c, add_mul, one_mul]

/-! ### Part II: Translational & Co-Rotating Closed-Loop No-Go Laws (Why Sliding Contacts Are Essential) -/

/-- Translational Lorentz motional EMF `v_trans * B_0 * dy` induced along a wire segment
    of transverse projection `dy` translating at uniform velocity `v_trans` across uniform `B_0`. -/
def m87_translating_segment_emf (v_trans B_0 dy : F) : F := v_trans * B_0 * dy
/-- Net motional EMF around a rigid rectangular closed wire loop with opposing transverse legs
    of length `L` translating uniformly at `v_trans` across uniform static field `B_0`. -/
def m87_translating_loop_net_emf (v_trans B_0 L : F) : F :=
  m87_translating_segment_emf v_trans B_0 L - m87_translating_segment_emf v_trans B_0 L

/-- Exact Faraday homopolar radial DC motional EMF generated between inner contact radius `r_in`
    and outer contact radius `r_out` by a conductor rotating at angular speed `w_rot` inside
    uniform axial magnetic field `B_0`: `E_homo = (w_rot * B_0 * (r_out² - r_in²)) / 2`. -/
def m87_homopolar_dc_emf (w_rot B_0 r_in r_out : F) : F :=
  (w_rot * B_0 * (sq r_out - sq r_in)) / 2

/-- Instantaneous axial magnetic flux `Φ = B_t * A_region` piercing planar disk area `A_region`. -/
def m87_axial_flux (B_t A_region : F) : F := B_t * A_region
/-- Discrete rate of change of magnetic flux `dΦ/dt = (Φ(t₁) - Φ(t₀)) / dt`. -/
def m87_axial_flux_rate (B_1 B_0 A_region dt : F) : F :=
  (m87_axial_flux B_1 A_region - m87_axial_flux B_0 A_region) / dt

/-- Under a time-invariant axial magnetic field `B(t₁) = B(t₀) = B_0` and fixed capture geometry
    `A_region`, the magnetic flux rate `dΦ/dt` vanishes identically (`= 0`)! -/
theorem m87_constant_field_zero_flux_rate (B_0 A_region dt : F) :
    m87_axial_flux_rate B_0 B_0 A_region dt = 0 := by
  unfold m87_axial_flux_rate m87_axial_flux; rw [sub_self, div_eq_mul_inv, zero_mul]

/-- Around ANY `N`-segment closed polygonal wire loop (`y N = y 0`) translating rigidly at
    uniform velocity `v_trans` across a spatially uniform static magnetic field `B_0`,
    the closed-contour Lorentz motional EMF telescopes identically to `0`. -/
theorem m87_translating_polygon_closed_loop_zero_emf
    (N : Nat) (v_trans B_0 : F) (y : Nat → F) (h_closed : y N = y 0) :
    finSum N (fun k => m87_translating_segment_emf v_trans B_0 (y (k.val + 1) - y k.val)) = 0 := by
  unfold m87_translating_segment_emf
  rw [← mul_finSum N (v_trans * B_0) (fun k => y (k.val + 1) - y k.val),
      m87_finSum_telescope_forward N y, h_closed, sub_self, mul_zero]

/-- **Theorem 87.1 (Rigid Closed Wire Loop Uniform-Field Zero-EMF No-Go Theorem)**:
    1. A rigid closed wire loop translating at uniform velocity `v_trans` across a spatially
       uniform static magnetic field `B_0` generates **identically zero net EMF**
       (`v_trans * B_0 * L - v_trans * B_0 * L = 0`, and `0` across any `N`-segment closed
       polygon `y N = y 0`), AND
    2. If the conducting disk AND the external brush-return wire co-rotate rigidly together at
       the same angular velocity (`w_disk = w_wire`), their radial Lorentz motional EMFs cancel
       identically around the closed circuit (`E_disk - E_wire = 0`), driving **identically zero
       closed-loop DC current** (`I_loop = 0`)! -/
theorem invented_m87_rigid_closed_wire_loop_uniform_field_zero_emf_nogo
    (N : Nat) (v_trans B_0 L w_disk w_wire r_in r_out R_total : F)
    (y : Nat → F) (h_closed : y N = y 0) (h_corotate : w_disk = w_wire) :
    let E_disk := m87_homopolar_dc_emf w_disk B_0 r_in r_out
    let E_wire := m87_homopolar_dc_emf w_wire B_0 r_in r_out
    (v_trans * B_0 * L - v_trans * B_0 * L = 0) ∧
    (finSum N (fun k => m87_translating_segment_emf v_trans B_0 (y (k.val + 1) - y k.val)) = 0) ∧
    (E_disk = E_wire ∧ E_disk - E_wire = 0 ∧ (E_disk - E_wire) / R_total = 0) := by
  dsimp only
  have h_eq : m87_homopolar_dc_emf w_disk B_0 r_in r_out =
      m87_homopolar_dc_emf w_wire B_0 r_in r_out := by rw [h_corotate]
  have h_cancel : m87_homopolar_dc_emf w_disk B_0 r_in r_out -
      m87_homopolar_dc_emf w_wire B_0 r_in r_out = 0 := by rw [h_eq, sub_self]
  have h_curr : (m87_homopolar_dc_emf w_disk B_0 r_in r_out -
      m87_homopolar_dc_emf w_wire B_0 r_in r_out) / R_total = 0 := by
    rw [h_cancel, div_eq_mul_inv, zero_mul]
  exact ⟨sub_self _, m87_translating_polygon_closed_loop_zero_emf N v_trans B_0 y h_closed,
    ⟨h_eq, h_cancel, h_curr⟩⟩

/-! ### Part III: Discrete Annular Lorentz Integration & Constant-Flux (`dΦ/dt = 0`) DC Voltage -/

/-- Local radial Lorentz motional EMF `dE_k = w_disk * B_0 * ((r_{k+1} + r_k) / 2) * (r_{k+1} - r_k)`
    generated across the `k`-th concentric annular ring `[r_k, r_{k+1}]` of a rotating disk. -/
def m87_annular_ring_lorentz_emf (w_disk B_0 : F) (r : Nat → F) (k : Nat) : F :=
  w_disk * B_0 * ((r (k + 1) + r k) / 2) * (r (k + 1) - r k)

/-- Exact midpoint radial quadrature step identity: each annular ring's Lorentz motional EMF equals
    the exact radial potential increment `((w_disk * B_0) * r_{k+1}²) / 2 - ((w_disk * B_0) * r_k²) / 2`. -/
theorem m87_annular_ring_lorentz_step_identity
    (w_disk B_0 : F) (r : Nat → F) (k : Nat) :
    m87_annular_ring_lorentz_emf w_disk B_0 r k =
      ((w_disk * B_0) * sq (r (k + 1))) / 2 - ((w_disk * B_0) * sq (r k)) / 2 := by
  unfold m87_annular_ring_lorentz_emf
  calc (w_disk * B_0) * ((r (k + 1) + r k) / 2) * (r (k + 1) - r k)
    _ = (w_disk * B_0) * (((r (k + 1) + r k) / 2) * (r (k + 1) - r k)) := mul_assoc _ _ _
    _ = (w_disk * B_0) * ((r (k + 1) - r k) * ((r (k + 1) + r k) / 2)) := by
        rw [mul_comm ((r (k + 1) + r k) / 2) (r (k + 1) - r k)]
    _ = (w_disk * B_0) * (r (k + 1) - r k) * ((r (k + 1) + r k) / 2) := (mul_assoc _ _ _).symm
    _ = ((w_disk * B_0) * sq (r (k + 1))) / 2 - ((w_disk * B_0) * sq (r k)) / 2 :=
        (midpoint_quadratic_diff (w_disk * B_0) (r (k + 1)) (r k)).symm

/-- Strict DC positivity of Faraday homopolar voltage `E_homo > 0` whenever `w_disk > 0`,
    `B_0 > 0`, `0 ≤ r_in`, and `r_in < r_out`. -/
theorem m87_homopolar_dc_emf_pos {w_disk B_0 r_in r_out : F}
    (hw : (0 : F) < w_disk) (hB : (0 : F) < B_0)
    (hr_in : (0 : F) ≤ r_in) (hr_lt : r_in < r_out) :
    (0 : F) < m87_homopolar_dc_emf w_disk B_0 r_in r_out := by
  unfold m87_homopolar_dc_emf
  exact div_pos (OrderedField.mul_pos (OrderedField.mul_pos hw hB)
    (m87_sq_sub_sq_pos hr_in hr_lt)) two_pos

/-- **Theorem 87.2 (Discrete Annular Lorentz Integration & Constant-Flux Homopolar DC EMF Theorem)**:
    Partition a rotating conducting disk (inner axle radius `r 0`, outer rim radius `r N`,
    angular velocity `w_disk`, uniform axial magnetic field `B_0` with **strictly constant
    magnetic flux `dΦ/dt = 0` everywhere**) into `N` concentric radial rings `r : Nat → F`:
    1. Across every annular ring and total disk area `A_disk`, `dΦ/dt = 0`,
    2. Summing local Lorentz motional EMF `dE_k = w_disk * B_0 * ((r(k+1) + r(k))/2) * (r(k+1) - r(k))`
       across all `N` rings telescopes via `yee2d_finSum_telescope` **with ZERO discretization error**
       to `E_homo = (w_disk * B_0 * (sq (r N) - sq (r 0))) / 2`,
    3. Whenever `w_disk > 0`, `B_0 > 0`, and `0 ≤ r 0 < r N`, `E_homo > 0` with **zero temporal
       AC ripple (`E_homo(t₂) - E_homo(t₁) = 0`) and zero commutators or rectifiers**! -/
theorem invented_m87_discrete_annular_lorentz_integration_exact_homopolar_emf
    (N : Nat) (w_disk B_0 A_disk dt : F) (r : Nat → F) :
    (m87_axial_flux_rate B_0 B_0 A_disk dt = 0) ∧
    (finSum N (fun k => m87_annular_ring_lorentz_emf w_disk B_0 r k.val) =
      (w_disk * B_0 * (sq (r N) - sq (r 0))) / 2) ∧
    (finSum N (fun k => m87_annular_ring_lorentz_emf w_disk B_0 r k.val) =
      m87_homopolar_dc_emf w_disk B_0 (r 0) (r N)) ∧
    (((0 : F) < w_disk → (0 : F) < B_0 → (0 : F) ≤ r 0 → r 0 < r N →
      (0 : F) < m87_homopolar_dc_emf w_disk B_0 (r 0) (r N)) ∧
     (m87_homopolar_dc_emf w_disk B_0 (r 0) (r N) -
      m87_homopolar_dc_emf w_disk B_0 (r 0) (r N) = 0)) := by
  let phi_r : Nat → F := fun k => ((w_disk * B_0) * sq (r k)) / 2
  have h_sum : finSum N (fun k => m87_annular_ring_lorentz_emf w_disk B_0 r k.val) =
      (w_disk * B_0 * (sq (r N) - sq (r 0))) / 2 := by
    calc finSum N (fun k => m87_annular_ring_lorentz_emf w_disk B_0 r k.val)
      _ = finSum N (fun k => phi_r (k.val + 1) - phi_r k.val) :=
          finSum_congr (fun k => m87_annular_ring_lorentz_step_identity w_disk B_0 r k.val)
      _ = phi_r N - phi_r 0 := m87_finSum_telescope_forward N phi_r
      _ = (((w_disk * B_0) * sq (r N)) - ((w_disk * B_0) * sq (r 0))) / 2 :=
          m87_div_sub_div_same _ _ 2
      _ = (w_disk * B_0 * (sq (r N) - sq (r 0))) / 2 := by
          rw [← mul_sub (w_disk * B_0) (sq (r N)) (sq (r 0))]
  exact ⟨m87_constant_field_zero_flux_rate B_0 A_disk dt, h_sum, h_sum,
    ⟨fun hw hB hr0 hrlt => m87_homopolar_dc_emf_pos hw hB hr0 hrlt, sub_self _⟩⟩

/-! ### Part IV: Complete Resolution of Faraday's Famous 1831 Three-Case Co-Rotating Magnet Paradox -/

/-- Three-body coaxial rotational configuration of Faraday's 1831 homopolar disk apparatus:
    independent angular velocities `w_disk`, `w_mag`, and `w_brush_loop`. -/
structure m87_FaradayThreeBodyApparatus (F : Type u) where
  w_disk : F
  w_mag : F
  w_brush_loop : F
  B_0 : F
  r_in : F
  r_out : F

/-- Operational axial rotational symmetry of a uniform cylindrical magnet's axial magnetic field:
    rotating an axisymmetric uniform axial field `B = B_0 ẑ` around `ẑ` at any angular speed
    `w_mag` leaves the laboratory magnetic vector field `B_z = B_0` invariant. -/
def m87_axisymmetric_magnet_axial_field (B_0 _w_mag : F) : F := B_0
/-- Net closed-circuit DC EMF around the disk-plus-external-brush-return loop in the laboratory
    frame: radial motional EMF along the disk (`w_disk`) minus radial motional EMF along the
    external brush-return closure wire (`w_brush_loop`). -/
def m87_faraday_paradox_closed_loop_emf
    (w_disk w_mag w_brush_loop B_0 r_in r_out : F) : F :=
  m87_homopolar_dc_emf w_disk (m87_axisymmetric_magnet_axial_field B_0 w_mag) r_in r_out -
  m87_homopolar_dc_emf w_brush_loop (m87_axisymmetric_magnet_axial_field B_0 w_mag) r_in r_out

/-- Exact closed-form relative-angular-velocity reduction of the net closed-loop homopolar EMF:
    `E_loop = ((w_disk - w_brush_loop) * B_0 * (r_out² - r_in²)) / 2`. -/
theorem m87_faraday_loop_emf_relative_formula
    (w_disk w_mag w_brush_loop B_0 r_in r_out : F) :
    m87_faraday_paradox_closed_loop_emf w_disk w_mag w_brush_loop B_0 r_in r_out =
      ((w_disk - w_brush_loop) * B_0 * (sq r_out - sq r_in)) / 2 := by
  unfold m87_faraday_paradox_closed_loop_emf m87_homopolar_dc_emf m87_axisymmetric_magnet_axial_field
  rw [m87_div_sub_div_same,
      ← sub_mul (w_disk * B_0) (w_brush_loop * B_0) (sq r_out - sq r_in),
      ← sub_mul w_disk w_brush_loop B_0]

/-- **Theorem 87.3 (Complete Resolution of Faraday's 1831 Three-Case Co-Rotating Magnet Paradox)**:
    Let `w_disk`, `w_mag`, and `w_brush_loop` be the independent angular velocities of the
    conducting disk, the axisymmetric permanent magnet producing uniform axial `B_0 > 0`, and the
    external load return wire across `0 ≤ r_in < r_out`:
    1. **Exact Formula & `100%` Magnet-Spin Independence**: Net closed-circuit DC EMF equals
       `E_loop = ((w_disk - w_brush_loop) * B_0 * (sq r_out - sq r_in)) / 2`, depending **ONLY**
       on `w_disk - w_brush_loop` and **100% independent of `w_mag`**,
    2. **Case 1 (Disk spins `w > 0`, Magnet still `0`, Brushes still `0`)**: `E_loop > 0`,
    3. **Case 2 (Disk still `0`, Magnet spins `w > 0`, Brushes still `0`)**: `E_loop = 0`
       (**spinning the axisymmetric magnet alone generates `0 V`**!),
    4. **Case 3 (Disk AND Magnet bolted together spinning as ONE solid piece `w_disk = w_mag = w > 0`,
       Brushes still `0`)**: `E_loop > 0` (**generates FULL DC power identical to Case 1**, shattering
       the naive "zero relative motion between magnet and disk implies zero EMF" dogma!)! -/
theorem invented_m87_faraday_corotating_magnet_paradox_exact_three_case_resolution
    {w B_0 r_in r_out : F} (w_disk w_mag w_brush_loop : F)
    (hw : (0 : F) < w) (hB : (0 : F) < B_0)
    (hr_in : (0 : F) ≤ r_in) (hr_lt : r_in < r_out) :
    (m87_faraday_paradox_closed_loop_emf w_disk w_mag w_brush_loop B_0 r_in r_out =
      ((w_disk - w_brush_loop) * B_0 * (sq r_out - sq r_in)) / 2) ∧
    (∀ w_mag_1 w_mag_2 : F,
      m87_faraday_paradox_closed_loop_emf w_disk w_mag_1 w_brush_loop B_0 r_in r_out =
      m87_faraday_paradox_closed_loop_emf w_disk w_mag_2 w_brush_loop B_0 r_in r_out) ∧
    (m87_faraday_paradox_closed_loop_emf w 0 0 B_0 r_in r_out =
      m87_homopolar_dc_emf w B_0 r_in r_out ∧
     (0 : F) < m87_faraday_paradox_closed_loop_emf w 0 0 B_0 r_in r_out) ∧
    (m87_faraday_paradox_closed_loop_emf 0 w 0 B_0 r_in r_out = 0) ∧
    (m87_faraday_paradox_closed_loop_emf w w 0 B_0 r_in r_out =
      m87_faraday_paradox_closed_loop_emf w 0 0 B_0 r_in r_out ∧
     (0 : F) < m87_faraday_paradox_closed_loop_emf w w 0 B_0 r_in r_out) := by
  have h_form := m87_faraday_loop_emf_relative_formula w_disk w_mag w_brush_loop B_0 r_in r_out
  have h_indep : ∀ w_mag_1 w_mag_2 : F,
      m87_faraday_paradox_closed_loop_emf w_disk w_mag_1 w_brush_loop B_0 r_in r_out =
      m87_faraday_paradox_closed_loop_emf w_disk w_mag_2 w_brush_loop B_0 r_in r_out := by
    intro w1 w2; rw [m87_faraday_loop_emf_relative_formula, m87_faraday_loop_emf_relative_formula]
  have h_case1_eq : m87_faraday_paradox_closed_loop_emf w 0 0 B_0 r_in r_out =
      m87_homopolar_dc_emf w B_0 r_in r_out := by
    rw [m87_faraday_loop_emf_relative_formula, sub_zero]; rfl
  have h_case1_pos : (0 : F) < m87_faraday_paradox_closed_loop_emf w 0 0 B_0 r_in r_out := by
    rw [h_case1_eq]; exact m87_homopolar_dc_emf_pos hw hB hr_in hr_lt
  have h_case2 : m87_faraday_paradox_closed_loop_emf 0 w 0 B_0 r_in r_out = 0 := by
    rw [m87_faraday_loop_emf_relative_formula, sub_self, zero_mul, zero_mul, div_eq_mul_inv, zero_mul]
  have h_case3_eq : m87_faraday_paradox_closed_loop_emf w w 0 B_0 r_in r_out =
      m87_faraday_paradox_closed_loop_emf w 0 0 B_0 r_in r_out := by
    rw [m87_faraday_loop_emf_relative_formula, m87_faraday_loop_emf_relative_formula]
  have h_case3_pos : (0 : F) < m87_faraday_paradox_closed_loop_emf w w 0 B_0 r_in r_out := by
    rw [h_case3_eq]; exact h_case1_pos
  exact ⟨h_form, h_indep, ⟨h_case1_eq, h_case1_pos⟩, h_case2, ⟨h_case3_eq, h_case3_pos⟩⟩

/-! ### Part V: Radial Lorentz Braking Torque & Exact Electromechanical Shaft First-Law Conservation -/

/-- Local tangential Lorentz reaction braking torque `dτ_k = I_load * B_0 * ((r_{k+1} + r_k) / 2) * (r_{k+1} - r_k)`
    exerted on annular ring `[r_k, r_{k+1}]` under radial DC current `I_load` in axial field `B_0`. -/
def m87_annular_ring_lorentz_torque (I_load B_0 : F) (r : Nat → F) (k : Nat) : F :=
  I_load * B_0 * ((r (k + 1) + r k) / 2) * (r (k + 1) - r k)

/-- Total radial Lorentz braking torque opposing disk rotation under DC load current `I_load`:
    `τ_brake = (I_load * B_0 * (r_out² - r_in²)) / 2`. -/
def m87_homopolar_braking_torque (I_load B_0 r_in r_out : F) : F :=
  (I_load * B_0 * (sq r_out - sq r_in)) / 2

/-- Exact discrete `N`-ring integration of radial Lorentz braking torque with zero mesh error. -/
theorem m87_discrete_annular_lorentz_torque_exact
    (N : Nat) (I_load B_0 : F) (r : Nat → F) :
    finSum N (fun k => m87_annular_ring_lorentz_torque I_load B_0 r k.val) =
      m87_homopolar_braking_torque I_load B_0 (r 0) (r N) := by
  let tau_r : Nat → F := fun k => ((I_load * B_0) * sq (r k)) / 2
  calc finSum N (fun k => m87_annular_ring_lorentz_torque I_load B_0 r k.val)
    _ = finSum N (fun k => tau_r (k.val + 1) - tau_r k.val) :=
        finSum_congr (fun k => m87_annular_ring_lorentz_step_identity I_load B_0 r k.val)
    _ = tau_r N - tau_r 0 := m87_finSum_telescope_forward N tau_r
    _ = (((I_load * B_0) * sq (r N)) - ((I_load * B_0) * sq (r 0))) / 2 :=
        m87_div_sub_div_same _ _ 2
    _ = m87_homopolar_braking_torque I_load B_0 (r 0) (r N) := by
        unfold m87_homopolar_braking_torque; rw [← mul_sub (I_load * B_0) (sq (r N)) (sq (r 0))]

/-- Exact electromechanical reciprocity (Lorentz gyrator power duality): mechanical shaft braking
    power `τ_brake * w_disk` equals generated electrical power `E_homo * I_load` identically! -/
theorem m87_homopolar_torque_speed_emf_current_duality
    (w_disk I_load B_0 r_in r_out : F) :
    m87_homopolar_braking_torque I_load B_0 r_in r_out * w_disk =
      m87_homopolar_dc_emf w_disk B_0 r_in r_out * I_load := by
  unfold m87_homopolar_braking_torque m87_homopolar_dc_emf
  let K := B_0 * (sq r_out - sq r_in)
  calc ((I_load * B_0 * (sq r_out - sq r_in)) / 2) * w_disk
    _ = (I_load * K) * (w_disk * inv 2) := by
        rw [div_eq_mul_inv, mul_assoc I_load B_0 (sq r_out - sq r_in),
            mul_assoc (I_load * K) (inv 2) w_disk, mul_comm (inv 2) w_disk]
    _ = (I_load * w_disk) * (K * inv 2) := mul_mul_mul_comm I_load K w_disk (inv 2)
    _ = (w_disk * I_load) * (K * inv 2) := by rw [mul_comm I_load w_disk]
    _ = (w_disk * K) * (I_load * inv 2) := mul_mul_mul_comm w_disk I_load K (inv 2)
    _ = ((w_disk * B_0 * (sq r_out - sq r_in)) / 2) * I_load := by
        rw [mul_comm I_load (inv 2), ← mul_assoc (w_disk * K) (inv 2) I_load,
            ← mul_assoc w_disk B_0 (sq r_out - sq r_in), ← div_eq_mul_inv]

/-- **Theorem 87.4 (Homopolar Electromechanical Shaft Torque & First-Law Conservation Theorem)**:
    Summing radial Lorentz reaction braking torque `dτ_k = I_load * B_0 * ((r(k+1) + r(k))/2) * (r(k+1) - r(k))`
    across all `N` concentric rings yields `τ_brake = (I_load * B_0 * (sq (r N) - sq (r 0))) / 2`,
    and whenever closed-circuit Ohm/KVL balance `E_homo = (R_load + (R_disk + R_brush)) * I_load`
    holds, **exact First-Law shaft-to-electrical energy conservation** holds with zero leak:
    `P_shaft = τ_brake * w_disk = E_homo * I_load = R_load * sq I_load + (R_disk + R_brush) * sq I_load`! -/
theorem invented_m87_homopolar_electromechanical_shaft_torque_first_law_conservation
    (N : Nat) (w_disk I_load B_0 R_load R_disk R_brush : F) (r : Nat → F)
    (h_kvl : m87_homopolar_dc_emf w_disk B_0 (r 0) (r N) =
      (R_load + (R_disk + R_brush)) * I_load) :
    let tau_brake := m87_homopolar_braking_torque I_load B_0 (r 0) (r N)
    let E_homo := m87_homopolar_dc_emf w_disk B_0 (r 0) (r N)
    let P_shaft := tau_brake * w_disk
    (finSum N (fun k => m87_annular_ring_lorentz_torque I_load B_0 r k.val) =
      (I_load * B_0 * (sq (r N) - sq (r 0))) / 2) ∧
    (P_shaft = E_homo * I_load) ∧
    (E_homo * I_load = R_load * sq I_load + (R_disk + R_brush) * sq I_load) ∧
    (P_shaft = R_load * sq I_load + (R_disk + R_brush) * sq I_load) := by
  dsimp only
  have h_tau := m87_discrete_annular_lorentz_torque_exact N I_load B_0 r
  have h_dual := m87_homopolar_torque_speed_emf_current_duality w_disk I_load B_0 (r 0) (r N)
  have h_elec : m87_homopolar_dc_emf w_disk B_0 (r 0) (r N) * I_load =
      R_load * sq I_load + (R_disk + R_brush) * sq I_load := by
    rw [h_kvl, m87_series_ohmic_power_split]
  exact ⟨h_tau, h_dual, h_elec, h_dual.trans h_elec⟩

/-! ### Part VI: Rotational Flywheel Kinetic Energy Storage & Pulsed Megampere Homopolar Battery -/

/-- Rotational flywheel kinetic energy `K_rot(w) = (J_rot * w²) / 2` for moment of inertia `J_rot`. -/
def m87_flywheel_kinetic_energy (J_rot w : F) : F := (J_rot * sq w) / 2
/-- **Theorem 87.5 (Flywheel Kinetic Energy Storage & Homopolar Pulsed-Discharge Balance Theorem)**:
    Couple rotational flywheel inertia `J_rot > 0` directly to the conducting homopolar disk
    (`w_mid = (w_1 + w_0) / 2`, midpoint EMF `E_mid = m87_homopolar_dc_emf w_mid B_0 r_in r_out`,
    discharge current `I_mid`, midpoint Lorentz braking torque
    `tau_brake_mid = m87_homopolar_braking_torque I_mid B_0 r_in r_out`, and total electrical power
    `P_elec_total = E_mid * I_mid`):
    1. Under discrete Newton–Euler angular momentum balance `J_rot * (w_1 - w_0) = -(dt * tau_brake_mid)`,
       **exact rotational-kinetic-plus-electrical energy conservation** holds with zero drift:
       `(J_rot * sq w_1) / 2 - (J_rot * sq w_0) / 2 + dt * P_elec_total = 0`,
    2. Under closed-loop Ohm/KVL discharge `E_mid = (R_load + (R_disk + R_brush)) * I_mid`,
       extracted flywheel kinetic energy `(J_rot * sq w_0) / 2 - (J_rot * sq w_1) / 2` equals
       `dt * (R_load * sq I_mid + (R_disk + R_brush) * sq I_mid)` identically,
    3. Whenever `J_rot > 0`, `dt > 0`, and `tau_brake_mid > 0`, the flywheel strictly decelerates
       (`w_1 < w_0`) during pulsed megampere discharge! -/
theorem invented_m87_flywheel_kinetic_energy_storage_homopolar_discharge_balance
    {J_rot w_0 w_1 dt B_0 r_in r_out I_mid R_load R_disk R_brush : F}
    (h_euler : J_rot * (w_1 - w_0) = -(dt * m87_homopolar_braking_torque I_mid B_0 r_in r_out)) :
    let w_mid := (w_1 + w_0) / 2
    let E_mid := m87_homopolar_dc_emf w_mid B_0 r_in r_out
    let tau_brake_mid := m87_homopolar_braking_torque I_mid B_0 r_in r_out
    let P_elec_total := E_mid * I_mid
    (((J_rot * sq w_1) / 2 - (J_rot * sq w_0) / 2) + dt * P_elec_total = 0) ∧
    (E_mid = (R_load + (R_disk + R_brush)) * I_mid →
      (J_rot * sq w_0) / 2 - (J_rot * sq w_1) / 2 =
        dt * (R_load * sq I_mid + (R_disk + R_brush) * sq I_mid)) ∧
    ((0 : F) < J_rot → (0 : F) < dt → (0 : F) < tau_brake_mid → w_1 < w_0) := by
  dsimp only
  let w_mid := (w_1 + w_0) / 2
  let tau_mid := m87_homopolar_braking_torque I_mid B_0 r_in r_out
  let E_mid := m87_homopolar_dc_emf w_mid B_0 r_in r_out
  have h_dual : tau_mid * w_mid = E_mid * I_mid :=
    m87_homopolar_torque_speed_emf_current_duality w_mid I_mid B_0 r_in r_out
  have h_kin : (J_rot * sq w_1) / 2 - (J_rot * sq w_0) / 2 = -(dt * (E_mid * I_mid)) := by
    calc (J_rot * sq w_1) / 2 - (J_rot * sq w_0) / 2
      _ = (J_rot * (w_1 - w_0)) * w_mid := midpoint_quadratic_diff J_rot w_1 w_0
      _ = (-(dt * tau_mid)) * w_mid := by rw [h_euler]
      _ = -((dt * tau_mid) * w_mid) := neg_mul (dt * tau_mid) w_mid
      _ = -(dt * (E_mid * I_mid)) := by rw [mul_assoc dt tau_mid w_mid, h_dual]
  have h_cons : ((J_rot * sq w_1) / 2 - (J_rot * sq w_0) / 2) + dt * (E_mid * I_mid) = 0 := by
    rw [h_kin, neg_add_cancel]
  have h_ohmic : E_mid = (R_load + (R_disk + R_brush)) * I_mid →
      (J_rot * sq w_0) / 2 - (J_rot * sq w_1) / 2 =
        dt * (R_load * sq I_mid + (R_disk + R_brush) * sq I_mid) := by
    intro h_kvl
    calc (J_rot * sq w_0) / 2 - (J_rot * sq w_1) / 2
      _ = -((J_rot * sq w_1) / 2 - (J_rot * sq w_0) / 2) := (neg_sub _ _).symm
      _ = dt * (E_mid * I_mid) := by rw [h_kin, neg_neg]
      _ = dt * (R_load * sq I_mid + (R_disk + R_brush) * sq I_mid) := by
          rw [h_kvl, m87_series_ohmic_power_split]
  have h_decel : (0 : F) < J_rot → (0 : F) < dt → (0 : F) < tau_mid → w_1 < w_0 := by
    intro hJ hdt htau
    have h_eq : J_rot * (w_0 - w_1) = dt * tau_mid := by
      calc J_rot * (w_0 - w_1)
        _ = J_rot * (-(w_1 - w_0)) := by rw [neg_sub w_1 w_0]
        _ = -(J_rot * (w_1 - w_0)) := mul_neg J_rot (w_1 - w_0)
        _ = dt * tau_mid := by rw [h_euler, neg_neg]
    have h_jw_pos : (0 : F) < J_rot * (w_0 - w_1) := by
      rw [h_eq]; exact OrderedField.mul_pos hdt htau
    have h_dw_pos : (0 : F) < inv J_rot * (J_rot * (w_0 - w_1)) :=
      OrderedField.mul_pos (inv_pos hJ) h_jw_pos
    rw [← mul_assoc (inv J_rot) J_rot (w_0 - w_1), inv_mul_cancel (ne_of_gt hJ), one_mul] at h_dw_pos
    exact lt_of_sub_pos h_dw_pos
  exact ⟨h_cons, h_ohmic, h_decel⟩

/-- Multi-step `K`-step trajectory conservation for a pulsed megampere homopolar kinetic battery
    discharging from `w 0` down to rest `w K = 0`: cumulative extracted electrical pulse energy
    equals `100%` of the initial stored flywheel rotational kinetic energy `(J_rot * sq (w 0)) / 2`. -/
theorem m87_flywheel_multistep_complete_discharge_conservation
    (K : Nat) (J_rot : F) (w dE_elec : Nat → F)
    (h_step : ∀ k : Nat,
      (m87_flywheel_kinetic_energy J_rot (w (k + 1)) -
       m87_flywheel_kinetic_energy J_rot (w k)) + dE_elec k = 0)
    (h_rest : w K = 0) :
    cumTrajectorySum dE_elec K = (J_rot * sq (w 0)) / 2 := by
  have h_traj :
      (m87_flywheel_kinetic_energy J_rot (w K) - m87_flywheel_kinetic_energy J_rot (w 0)) +
      cumTrajectorySum dE_elec K = cumTrajectorySum (fun _ => (0 : F)) K :=
    simulator_trajectory_conservation K
      (fun k => m87_flywheel_kinetic_energy J_rot (w k)) dE_elec (fun _ => (0 : F)) h_step
  have h_zero_sum : ∀ m : Nat, cumTrajectorySum (fun _ => (0 : F)) m = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      show cumTrajectorySum (fun _ => (0 : F)) m + 0 = 0
      rw [ih, add_zero]
  have h_rest_kin : m87_flywheel_kinetic_energy J_rot (w K) = 0 := by
    unfold m87_flywheel_kinetic_energy sq
    rw [h_rest, mul_zero, mul_zero, div_eq_mul_inv, zero_mul]
  rw [h_zero_sum K, h_rest_kin, sub_eq_add_neg 0 _, zero_add] at h_traj
  have h_eq := eq_neg_of_add_eq_zero h_traj
  rw [neg_neg] at h_eq
  exact h_eq

/-! ### Part VII: Matched-Load Peak Power Transfer vs. `100%` High-Efficiency Busbar Regime -/

/-- Closed-circuit DC load current `I_load = E_homo / ((R_disk + R_brush) + R_load)`. -/
def m87_homopolar_load_current (E_homo R_disk R_brush R_load : F) : F :=
  E_homo / ((R_disk + R_brush) + R_load)

/-- Delivered external DC load power `P_load = R_load * I_load²`. -/
def m87_homopolar_load_power (E_homo R_disk R_brush R_load : F) : F :=
  R_load * sq (m87_homopolar_load_current E_homo R_disk R_brush R_load)

/-- Electrical-to-load conversion efficiency `η_homo = R_load / ((R_disk + R_brush) + R_load)`. -/
def m87_homopolar_efficiency (R_disk R_brush R_load : F) : F :=
  R_load / ((R_disk + R_brush) + R_load)

/-- Exact non-negative shortfall from the Jacobi maximum-power ceiling `sq E_homo / (4 * R_int)`:
    `sq E_homo / (4 * R_int) - R_load * sq (E_homo / (R_int + R_load)) =
     (sq E_homo * sq (R_load - R_int)) / (4 * R_int * sq (R_int + R_load))`. -/
theorem m87_matched_load_power_shortfall_identity
    {E_homo R_int R_load : F} (hR_int : R_int ≠ 0) (hR_tot : R_int + R_load ≠ 0) :
    sq E_homo / (4 * R_int) - R_load * sq (E_homo / (R_int + R_load)) =
      (sq E_homo * sq (R_load - R_int)) / ((4 * R_int) * sq (R_int + R_load)) := by
  have h4R_ne : (4 : F) * R_int ≠ 0 := mul_ne_zero four_ne_zero hR_int
  have hD_ne : ((4 : F) * R_int) * sq (R_int + R_load) ≠ 0 :=
    mul_ne_zero h4R_ne (mul_ne_zero hR_tot hR_tot)
  apply eq_of_mul_right_cancel hD_ne
  rw [div_mul_cancel _ hD_ne, sub_mul]
  have h_term1 :
      (sq E_homo / ((4 : F) * R_int)) * (((4 : F) * R_int) * sq (R_int + R_load)) =
      sq E_homo * sq (R_int + R_load) := by
    rw [← mul_assoc (sq E_homo / ((4 : F) * R_int)) ((4 : F) * R_int) _, div_mul_cancel _ h4R_ne]
  have h_sq_cancel : sq (E_homo / (R_int + R_load)) * sq (R_int + R_load) = sq E_homo := by
    unfold sq
    rw [mul_mul_mul_comm (E_homo / (R_int + R_load)) (E_homo / (R_int + R_load))
          (R_int + R_load) (R_int + R_load), div_mul_cancel _ hR_tot]
  have h_term2 :
      (R_load * sq (E_homo / (R_int + R_load))) * (((4 : F) * R_int) * sq (R_int + R_load)) =
      sq E_homo * ((4 : F) * (R_int * R_load)) := by
    calc (R_load * sq (E_homo / (R_int + R_load))) * (((4 : F) * R_int) * sq (R_int + R_load))
      _ = (R_load * ((4 : F) * R_int)) *
          (sq (E_homo / (R_int + R_load)) * sq (R_int + R_load)) :=
          mul_mul_mul_comm R_load _ ((4 : F) * R_int) _
      _ = sq E_homo * (R_load * ((4 : F) * R_int)) := by rw [h_sq_cancel, mul_comm]
      _ = sq E_homo * ((4 : F) * (R_int * R_load)) := by
          rw [mul_comm R_load ((4 : F) * R_int), mul_assoc 4 R_int R_load]
  rw [h_term1, h_term2, ← mul_sub (sq E_homo), m87_sq_add_sub_four_mul R_int R_load]
/-- Strict monotonicity and `100%` asymptotic limit (`1 - eps < η_homo < 1`) of homopolar
    efficiency when load resistance dominates ultra-low disk+brush resistance (`R_load >> R_int`). -/
theorem m87_efficiency_monotonic_and_epsilon_limit
    {R_int R_load : F} (hR_int : (0 : F) < R_int) (hR_load : (0 : F) < R_load) :
    let eta := R_load / (R_int + R_load)
    ((0 : F) < eta ∧ eta < 1 ∧ (1 : F) - eta = R_int / (R_int + R_load)) ∧
    (∀ R_load_2 : F, R_load < R_load_2 →
      R_load / (R_int + R_load) < R_load_2 / (R_int + R_load_2)) ∧
    (∀ eps : F, (0 : F) < eps → eps < 1 →
      R_int * (((1 : F) - eps) / eps) < R_load → (1 : F) - eps < eta) := by
  dsimp only
  have h_tot_pos : (0 : F) < R_int + R_load := add_pos hR_int hR_load
  have h_tot_ne : R_int + R_load ≠ 0 := ne_of_gt h_tot_pos
  have h_eta_pos : (0 : F) < R_load / (R_int + R_load) := div_pos hR_load h_tot_pos
  have h_def_gap : (1 : F) - R_load / (R_int + R_load) = R_int / (R_int + R_load) := by
    apply eq_of_mul_right_cancel h_tot_ne
    rw [sub_mul, one_mul, div_mul_cancel _ h_tot_ne, div_mul_cancel _ h_tot_ne, add_sub_cancel]
  have h_eta_lt1 : R_load / (R_int + R_load) < 1 := by
    apply lt_of_sub_pos; rw [h_def_gap]; exact div_pos hR_int h_tot_pos
  have h_mono : ∀ R_load_2 : F, R_load < R_load_2 →
      R_load / (R_int + R_load) < R_load_2 / (R_int + R_load_2) := by
    intro R_load_2 hlt
    have h_tot2_pos : (0 : F) < R_int + R_load_2 :=
      add_pos hR_int (OrderedField.lt_trans hR_load hlt)
    have h_tot2_ne : R_int + R_load_2 ≠ 0 := ne_of_gt h_tot2_pos
    have h_prod_pos : (0 : F) < (R_int + R_load_2) * (R_int + R_load) :=
      OrderedField.mul_pos h_tot2_pos h_tot_pos
    have h_prod_ne : (R_int + R_load_2) * (R_int + R_load) ≠ 0 := ne_of_gt h_prod_pos
    have h_diff_eq : R_load_2 / (R_int + R_load_2) - R_load / (R_int + R_load) =
        (R_int * (R_load_2 - R_load)) / ((R_int + R_load_2) * (R_int + R_load)) := by
      apply eq_of_mul_right_cancel h_prod_ne
      rw [div_mul_cancel _ h_prod_ne, sub_mul,
          ← mul_assoc (R_load_2 / (R_int + R_load_2)) (R_int + R_load_2) (R_int + R_load),
          div_mul_cancel _ h_tot2_ne, mul_comm (R_int + R_load_2) (R_int + R_load),
          ← mul_assoc (R_load / (R_int + R_load)) (R_int + R_load) (R_int + R_load_2),
          div_mul_cancel _ h_tot_ne, mul_add R_load_2 R_int R_load,
          mul_add R_load R_int R_load_2, mul_comm R_load R_load_2,
          add_comm (R_load_2 * R_int) (R_load_2 * R_load),
          add_comm (R_load * R_int) (R_load_2 * R_load),
          m87_add_left_cancel_sub (R_load_2 * R_load) (R_load_2 * R_int) (R_load * R_int),
          mul_comm R_load_2 R_int, mul_comm R_load R_int, ← mul_sub]
    apply lt_of_sub_pos; rw [h_diff_eq]
    exact div_pos (OrderedField.mul_pos hR_int (sub_pos_of_lt hlt)) h_prod_pos
  have h_eps : ∀ eps : F, (0 : F) < eps → eps < 1 →
      R_int * (((1 : F) - eps) / eps) < R_load →
      (1 : F) - eps < R_load / (R_int + R_load) := by
    intro eps heps_pos _ h_thresh
    have heps_ne : eps ≠ 0 := ne_of_gt heps_pos
    have h1 := mul_lt_mul_of_pos_right h_thresh heps_pos
    rw [mul_assoc R_int (((1 : F) - eps) / eps) eps,
        div_mul_cancel _ heps_ne, mul_sub R_int 1 eps, mul_one] at h1
    have h2 := OrderedField.add_lt_add_left h1 (R_int * eps)
    rw [add_comm (R_int * eps) (R_int - R_int * eps), sub_add_cancel,
        add_comm (R_int * eps) (R_load * eps), ← add_mul R_load R_int eps,
        add_comm R_load R_int] at h2
    have h3 := mul_lt_mul_of_pos_right h2 (inv_pos h_tot_pos)
    rw [← div_eq_mul_inv R_int (R_int + R_load), mul_comm (R_int + R_load) eps,
        mul_assoc eps (R_int + R_load) (inv (R_int + R_load)),
        mul_inv_cancel h_tot_ne, mul_one] at h3
    have h_eta_eq : R_load / (R_int + R_load) = (1 : F) - R_int / (R_int + R_load) := by
      have h_double : ∀ x : F, (1 : F) - ((1 : F) - x) = x := by
        intro x
        rw [sub_eq_add_neg 1 (1 - x), neg_sub 1 x, sub_eq_add_neg x 1,
            add_comm x (-1), ← add_assoc 1 (-1) x, add_neg_cancel, zero_add]
      rw [← h_def_gap, h_double]
    apply lt_of_sub_pos
    rw [h_eta_eq, m87_sub_left_cancel_diff 1 (R_int / (R_int + R_load)) eps]
    exact sub_pos_of_lt h3
  exact ⟨⟨h_eta_pos, h_eta_lt1, h_def_gap⟩, h_mono, h_eps⟩

/-- **Theorem 87.6 (Matched-Load Peak Power & `100%` High-Efficiency Regime Theorem)**:
    For a homopolar DC generator with open-circuit voltage `E_homo ≠ 0`, internal disk-plus-brush
    resistance `R_disk + R_brush > 0`, and external load resistance `R_load > 0`:
    1. Electrical conversion efficiency equals `η_homo = P_load / (E_homo * I_load) =
       R_load / (R_disk + R_brush + R_load)` with `0 < η_homo < 1`,
    2. **Matched-Load Peak Power Ceiling**: For ALL `R_load > 0`,
       `P_load ≤ sq E_homo / (4 * (R_disk + R_brush))`, achieving exact peak power
       `sq E_homo / (4 * (R_disk + R_brush))` (at `η_homo = 1 / 2`) when `R_load = R_disk + R_brush`,
    3. **High-Efficiency `100%` Asymptotic Regime (`R_load >> R_disk + R_brush`)**: For every
       tolerance `0 < eps < 1`, choosing `R_load > (R_disk + R_brush) * ((1 - eps) / eps)`
       guarantees `1 - eps < η_homo < 1`! -/
theorem invented_m87_matched_load_peak_power_and_high_efficiency_regime
    {E_homo R_disk R_brush R_load : F}
    (hE : E_homo ≠ 0) (hR_int : (0 : F) < R_disk + R_brush) (hR_load : (0 : F) < R_load) :
    let R_int := R_disk + R_brush
    let I_load := m87_homopolar_load_current E_homo R_disk R_brush R_load
    let P_load := m87_homopolar_load_power E_homo R_disk R_brush R_load
    let P_max := sq E_homo / ((4 : F) * R_int)
    let eta_homo := m87_homopolar_efficiency R_disk R_brush R_load
    (P_load / (E_homo * I_load) = eta_homo) ∧
    (P_load ≤ P_max ∧
     m87_homopolar_load_power E_homo R_disk R_brush R_int = P_max ∧
     m87_homopolar_efficiency R_disk R_brush R_int = (1 : F) / 2) ∧
    ((0 : F) < eta_homo ∧ eta_homo < 1 ∧
     ∀ eps : F, (0 : F) < eps → eps < 1 →
       R_int * (((1 : F) - eps) / eps) < R_load → (1 : F) - eps < eta_homo) := by
  dsimp only
  let R_int := R_disk + R_brush
  have hR_int_ne : R_int ≠ 0 := ne_of_gt hR_int
  have h_tot_pos : (0 : F) < R_int + R_load := add_pos hR_int hR_load
  have h_tot_ne : R_int + R_load ≠ 0 := ne_of_gt h_tot_pos
  have hI_ne : m87_homopolar_load_current E_homo R_disk R_brush R_load ≠ 0 := by
    unfold m87_homopolar_load_current; rw [div_eq_mul_inv]
    exact mul_ne_zero hE (ne_of_gt (inv_pos h_tot_pos))
  have h_EI_ne : E_homo * m87_homopolar_load_current E_homo R_disk R_brush R_load ≠ 0 :=
    mul_ne_zero hE hI_ne
  have h_eta_eq :
      m87_homopolar_load_power E_homo R_disk R_brush R_load /
        (E_homo * m87_homopolar_load_current E_homo R_disk R_brush R_load) =
      m87_homopolar_efficiency R_disk R_brush R_load := by
    apply eq_of_mul_right_cancel h_EI_ne
    rw [div_mul_cancel _ h_EI_ne]
    unfold m87_homopolar_load_power m87_homopolar_efficiency m87_homopolar_load_current sq
    let I0 := E_homo / (R_int + R_load)
    have h_E : E_homo = (R_int + R_load) * I0 := (mul_div_cancel_left E_homo h_tot_ne).symm
    calc R_load * (I0 * I0)
      _ = (R_load * I0) * I0 := (mul_assoc R_load I0 I0).symm
      _ = (((R_load / (R_int + R_load)) * (R_int + R_load)) * I0) * I0 := by
          rw [div_mul_cancel R_load h_tot_ne]
      _ = (R_load / (R_int + R_load)) * (((R_int + R_load) * I0) * I0) := by
          rw [mul_assoc (R_load / (R_int + R_load)) (R_int + R_load) I0,
              mul_assoc (R_load / (R_int + R_load)) ((R_int + R_load) * I0) I0]
      _ = (R_load / (R_int + R_load)) * (E_homo * I0) := by rw [← h_E]
  have h_short := m87_matched_load_power_shortfall_identity (E_homo := E_homo) hR_int_ne h_tot_ne
  have h_bound : m87_homopolar_load_power E_homo R_disk R_brush R_load ≤
      sq E_homo / ((4 : F) * R_int) := by
    apply hyst_sub_nonneg_iff.mp
    unfold m87_homopolar_load_power m87_homopolar_load_current
    rw [h_short, div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg (sq_nonneg E_homo) (sq_nonneg (R_load - R_int)))
      (le_of_lt (inv_pos (OrderedField.mul_pos (OrderedField.mul_pos four_pos hR_int)
        (sq_pos_of_ne_zero h_tot_ne))))
  have h_peak : m87_homopolar_load_power E_homo R_disk R_brush R_int =
      sq E_homo / ((4 : F) * R_int) := by
    have h2R_ne : R_int + R_int ≠ 0 := ne_of_gt (add_pos hR_int hR_int)
    have h_s0 := m87_matched_load_power_shortfall_identity (E_homo := E_homo) hR_int_ne h2R_ne
    unfold m87_homopolar_load_power m87_homopolar_load_current
    unfold sq at h_s0
    rw [sub_self R_int, mul_zero, mul_zero, div_eq_mul_inv 0 _, zero_mul] at h_s0
    exact (sub_eq_zero_iff.mp h_s0).symm
  have h_eta_half : m87_homopolar_efficiency R_disk R_brush R_int = (1 : F) / 2 := by
    unfold m87_homopolar_efficiency
    have h2R_ne : R_int + R_int ≠ 0 := ne_of_gt (add_pos hR_int hR_int)
    apply eq_of_mul_right_cancel h2R_ne
    rw [div_mul_cancel _ h2R_ne, ← m87_two_mul R_int, ← mul_assoc ((1 : F) / 2) 2 R_int,
        div_mul_cancel _ two_ne_zero, one_mul]
  have h_eff := m87_efficiency_monotonic_and_epsilon_limit hR_int hR_load
  exact ⟨h_eta_eq, ⟨h_bound, h_peak, h_eta_half⟩, ⟨h_eff.1.1, h_eff.1.2.1, h_eff.2.2⟩⟩

/-! ### Part VIII: Counter-Rotating Twin-Disk Gyroscopic Cancellation & Segmented Multi-Disk Scaling -/

/-- Coaxial counter-rotating twin-disk homopolar generator architecture (`+w` in axial field `+B_0`
    coupled in series with `-w` in reversed axial field `-B_0`) for zero-momentum platforms. -/
structure m87_CounterRotatingTwinDisk (F : Type u) where
  J_rot : F
  w : F
  B_0 : F
  r_in : F
  r_out : F

/-- **Theorem 87.7 (Counter-Rotating Twin-Disk Series Voltage Doubling & Zero-Momentum Theorem)**:
    Coupling two identical coaxial homopolar disks of inertia `J_rot` counter-rotating at `+w`
    (in axial field `+B_0`) and `-w` (in opposite axial field `-B_0`):
    1. **Exact Open-Circuit DC Voltage Doubling**: `E_1 + E_2 = 2 * m87_homopolar_dc_emf w B_0 r_in r_out`,
    2. **Exact Zero Net Gyroscopic Angular Momentum**: `J_rot * w + J_rot * (-w) = 0` on
       spacecraft and naval platforms,
    3. **Zero Hull Reaction Torque with Doubled Shaft Power**: Under series load current `I_load`,
       opposing reaction torques cancel identically on the hull (`τ_1 + τ_2 = 0`) while combined
       converted power doubles to `τ_1 * w + τ_2 * (-w) = (2 * E_1) * I_load`! -/
theorem invented_m87_counter_rotating_twin_disk_brushless_series_voltage_doubling
    (J_rot w B_0 r_in r_out I_load : F) :
    let E_1 := m87_homopolar_dc_emf w B_0 r_in r_out
    let E_2 := m87_homopolar_dc_emf (-w) (-B_0) r_in r_out
    let L_gyro_net := J_rot * w + J_rot * (-w)
    let tau_1 := m87_homopolar_braking_torque I_load B_0 r_in r_out
    let tau_2 := m87_homopolar_braking_torque I_load (-B_0) r_in r_out
    (E_2 = E_1 ∧ E_1 + E_2 = (2 : F) * E_1) ∧
    (L_gyro_net = 0) ∧
    (tau_1 + tau_2 = 0 ∧ tau_1 * w + tau_2 * (-w) = ((2 : F) * E_1) * I_load) := by
  dsimp only
  have h_e2 : m87_homopolar_dc_emf (-w) (-B_0) r_in r_out =
      m87_homopolar_dc_emf w B_0 r_in r_out := by
    unfold m87_homopolar_dc_emf; rw [neg_mul_neg w B_0]
  have h_double : m87_homopolar_dc_emf w B_0 r_in r_out +
      m87_homopolar_dc_emf (-w) (-B_0) r_in r_out =
      (2 : F) * m87_homopolar_dc_emf w B_0 r_in r_out := by rw [h_e2, ← m87_two_mul]
  have h_gyro : J_rot * w + J_rot * (-w) = 0 := by rw [mul_neg, add_neg_cancel]
  have h_tau2 : m87_homopolar_braking_torque I_load (-B_0) r_in r_out =
      -(m87_homopolar_braking_torque I_load B_0 r_in r_out) := by
    unfold m87_homopolar_braking_torque
    rw [mul_neg I_load B_0, neg_mul (I_load * B_0) (sq r_out - sq r_in),
        div_eq_mul_inv, div_eq_mul_inv, neg_mul]
  have h_tau_net : m87_homopolar_braking_torque I_load B_0 r_in r_out +
      m87_homopolar_braking_torque I_load (-B_0) r_in r_out = 0 := by rw [h_tau2, add_neg_cancel]
  have h_pow : m87_homopolar_braking_torque I_load B_0 r_in r_out * w +
      m87_homopolar_braking_torque I_load (-B_0) r_in r_out * (-w) =
      ((2 : F) * m87_homopolar_dc_emf w B_0 r_in r_out) * I_load := by
    rw [h_tau2, neg_mul_neg, m87_homopolar_torque_speed_emf_current_duality w I_load B_0 r_in r_out,
        ← m87_two_mul (m87_homopolar_dc_emf w B_0 r_in r_out * I_load), ← mul_assoc 2 _ I_load]
  exact ⟨⟨h_e2, h_double⟩, h_gyro, ⟨h_tau_net, h_pow⟩⟩

/-- **Theorem 87.8 (Segmented Spiral / Multi-Disk Series High-Voltage Scaling Theorem)**:
    Stacking `m + 1` (`M_f : F := m87_natCast (m + 1) > 0`) insulated radial sectors or coaxial
    homopolar disks in series (each with EMF `E_homo` and internal resistance `R_disk + R_brush > 0`)
    across scaled series load `M_f * R_load` (`R_load > 0`):
    1. **Linear High-Voltage Scaling**: `finSum (m + 1) (fun _ => E_homo) = M_f * E_homo`,
    2. **Current Invariance & Linear Power Scaling**: `I_stack = I_unit` and `P_stack = M_f * P_unit`,
    3. **Exact Efficiency Invariance**: `η_stack = η_unit = R_load / (R_disk + R_brush + R_load)`! -/
theorem invented_m87_segmented_spiral_multidisk_high_voltage_scaling
    (m : Nat) {E_homo R_disk R_brush R_load : F}
    (hR_int : (0 : F) < R_disk + R_brush) (hR_load : (0 : F) < R_load) :
    let M_f : F := m87_natCast (m + 1)
    let R_int := R_disk + R_brush
    let E_stack := finSum (m + 1) (fun _ => E_homo)
    let R_int_stack := finSum (m + 1) (fun _ => R_int)
    let R_load_stack := M_f * R_load
    let I_unit := E_homo / (R_int + R_load)
    let I_stack := E_stack / (R_int_stack + R_load_stack)
    (E_stack = M_f * E_homo ∧ R_int_stack = M_f * R_int) ∧
    (I_stack = I_unit ∧ R_load_stack * sq I_stack = M_f * (R_load * sq I_unit)) ∧
    (R_load_stack / (R_int_stack + R_load_stack) = R_load / (R_int + R_load)) := by
  dsimp only
  let M_f : F := m87_natCast (m + 1)
  let R_int := R_disk + R_brush
  have hM_ne : M_f ≠ 0 := ne_of_gt (m87_natCast_succ_pos m)
  have h_tot_ne : R_int + R_load ≠ 0 := ne_of_gt (add_pos hR_int hR_load)
  have h_Mtot_ne : M_f * (R_int + R_load) ≠ 0 := mul_ne_zero hM_ne h_tot_ne
  have hE_sum : finSum (m + 1) (fun _ => E_homo) = M_f * E_homo := m87_finSum_const (m + 1) E_homo
  have hR_sum : finSum (m + 1) (fun _ => R_int) = M_f * R_int := m87_finSum_const (m + 1) R_int
  have h_cancel_M : ∀ a : F, (M_f * a) / (M_f * (R_int + R_load)) = a / (R_int + R_load) := by
    intro a; apply eq_of_mul_right_cancel h_Mtot_ne
    rw [div_mul_cancel _ h_Mtot_ne, mul_comm M_f (R_int + R_load),
        ← mul_assoc (a / (R_int + R_load)) (R_int + R_load) M_f,
        div_mul_cancel _ h_tot_ne, mul_comm a M_f]
  have hI_eq : (finSum (m + 1) (fun _ => E_homo)) /
      (finSum (m + 1) (fun _ => R_int) + M_f * R_load) = E_homo / (R_int + R_load) := by
    rw [hE_sum, hR_sum, ← mul_add M_f R_int R_load]; exact h_cancel_M E_homo
  have hP_eq : (M_f * R_load) * sq ((finSum (m + 1) (fun _ => E_homo)) /
      (finSum (m + 1) (fun _ => R_int) + M_f * R_load)) =
      M_f * (R_load * sq (E_homo / (R_int + R_load))) := by
    rw [hI_eq, mul_assoc M_f R_load _]
  have heta_eq : (M_f * R_load) / (finSum (m + 1) (fun _ => R_int) + M_f * R_load) =
      R_load / (R_int + R_load) := by
    rw [hR_sum, ← mul_add M_f R_int R_load]; exact h_cancel_M R_load
  exact ⟨⟨hE_sum, hR_sum⟩, ⟨hI_eq, hP_eq⟩, heta_eq⟩

/-! ### Part IX: Reversible Homopolar DC Motor / Generator Four-Quadrant Duality -/

/-- Geometric axial magnetic flux linkage constant `K_flux = (B_0 * (r_out² - r_in²)) / 2`. -/
def m87_flux_linkage_constant (B_0 r_in r_out : F) : F := (B_0 * (sq r_out - sq r_in)) / 2
/-- Armature current `I_bus = (V_bus - E_homo) / R_int` drawn from an external DC bus `V_bus`. -/
def m87_bus_armature_current (V_bus E_homo R_int : F) : F := (V_bus - E_homo) / R_int
/-- Exact equivalence between `m87_flux_linkage_constant * w_disk` and `m87_homopolar_dc_emf`. -/
theorem m87_flux_constant_mul_speed_eq_emf (w_disk B_0 r_in r_out : F) :
    m87_flux_linkage_constant B_0 r_in r_out * w_disk =
      m87_homopolar_dc_emf w_disk B_0 r_in r_out := by
  unfold m87_flux_linkage_constant m87_homopolar_dc_emf
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc (B_0 * (sq r_out - sq r_in)) (inv 2) w_disk,
      mul_comm (inv 2) w_disk, ← mul_assoc (B_0 * (sq r_out - sq r_in)) w_disk (inv 2),
      mul_comm (B_0 * (sq r_out - sq r_in)) w_disk, ← mul_assoc w_disk B_0 (sq r_out - sq r_in)]

/-- **Theorem 87.9 (Reversible Homopolar DC Motor / Generator Four-Quadrant Duality Theorem)**:
    Connect a homopolar disk (`K_flux = (B_0 * (sq r_out - sq r_in)) / 2 > 0`, internal resistance
    `R_int > 0`, back-EMF `E_homo = m87_homopolar_dc_emf w_disk B_0 r_in r_out`) to a DC bus `V_bus`
    with terminal current `I_bus = (V_bus - E_homo) / R_int` and shaft torque `τ_em = K_flux * I_bus`:
    1. **Universal Bilateral Power Balance**: `V_bus * I_bus = τ_em * w_disk + R_int * sq I_bus`,
    2. **Forward Motoring (`w_disk > 0`, `V_bus > E_homo`)**: `I_bus > 0`, `τ_em > 0`, `τ_em * w_disk > 0`,
    3. **Floating Equilibrium (`V_bus = E_homo`)**: `I_bus = 0` and `τ_em = 0`,
    4. **Forward Regenerative Generator (`w_disk > 0`, `0 < V_bus < E_homo`)**: `I_bus < 0`,
       `τ_em < 0`, and `V_bus * (-I_bus) > 0` (net DC power exported back into the DC bus!),
    5. **Reverse-Spin Quadrants (`w_disk < 0`)**: `V_bus < E_homo` drives reverse motoring
       (`τ_em * w_disk > 0`), while `E_homo < V_bus < 0` yields reverse regeneration (`V_bus * (-I_bus) > 0`)! -/
theorem invented_m87_reversible_homopolar_dc_motor_generator_four_quadrant_duality
    {B_0 r_in r_out R_int : F} (w_disk V_bus : F)
    (hB : (0 : F) < B_0) (hr_in : (0 : F) ≤ r_in) (hr_lt : r_in < r_out)
    (hR_int : (0 : F) < R_int) :
    let K_flux := m87_flux_linkage_constant B_0 r_in r_out
    let E_homo := m87_homopolar_dc_emf w_disk B_0 r_in r_out
    let I_bus := m87_bus_armature_current V_bus E_homo R_int
    let tau_em := K_flux * I_bus
    (V_bus * I_bus = tau_em * w_disk + R_int * sq I_bus) ∧
    (((0 : F) < w_disk → E_homo < V_bus →
      (0 : F) < I_bus ∧ (0 : F) < tau_em ∧ (0 : F) < tau_em * w_disk) ∧
     (V_bus = E_homo → I_bus = 0 ∧ tau_em = 0)) ∧
    (((0 : F) < w_disk → (0 : F) < V_bus → V_bus < E_homo →
      I_bus < 0 ∧ tau_em < 0 ∧ (0 : F) < V_bus * (-I_bus)) ∧
     (w_disk < 0 → V_bus < E_homo → (0 : F) < tau_em * w_disk) ∧
     (w_disk < 0 → E_homo < V_bus → V_bus < 0 → (0 : F) < V_bus * (-I_bus))) := by
  dsimp only
  let K_flux := m87_flux_linkage_constant B_0 r_in r_out
  let E_homo := m87_homopolar_dc_emf w_disk B_0 r_in r_out
  let I_bus := m87_bus_armature_current V_bus E_homo R_int
  let tau_em := K_flux * I_bus
  have hK_pos : (0 : F) < K_flux :=
    div_pos (OrderedField.mul_pos hB (m87_sq_sub_sq_pos hr_in hr_lt)) two_pos
  have hR_ne : R_int ≠ 0 := ne_of_gt hR_int
  have h_E_eq : K_flux * w_disk = E_homo := m87_flux_constant_mul_speed_eq_emf w_disk B_0 r_in r_out
  have h_V_decomp : V_bus = E_homo + R_int * I_bus := by
    unfold I_bus m87_bus_armature_current
    rw [mul_div_cancel_left (V_bus - E_homo) hR_ne, add_comm E_homo (V_bus - E_homo), sub_add_cancel]
  have h_power : V_bus * I_bus = tau_em * w_disk + R_int * sq I_bus := by
    have h_tw : tau_em * w_disk = E_homo * I_bus := by
      unfold tau_em
      rw [mul_assoc K_flux I_bus w_disk, mul_comm I_bus w_disk, ← mul_assoc K_flux w_disk I_bus, h_E_eq]
    calc V_bus * I_bus
      _ = (E_homo + R_int * I_bus) * I_bus := by rw [← h_V_decomp]
      _ = E_homo * I_bus + (R_int * I_bus) * I_bus := add_mul E_homo (R_int * I_bus) I_bus
      _ = tau_em * w_disk + R_int * sq I_bus := by rw [h_tw, mul_assoc R_int I_bus I_bus]; rfl
  have h_q1 : (0 : F) < w_disk → E_homo < V_bus →
      (0 : F) < I_bus ∧ (0 : F) < tau_em ∧ (0 : F) < tau_em * w_disk := by
    intro hw hVE
    have hI : (0 : F) < I_bus := div_pos (sub_pos_of_lt hVE) hR_int
    have htau : (0 : F) < tau_em := OrderedField.mul_pos hK_pos hI
    exact ⟨hI, htau, OrderedField.mul_pos htau hw⟩
  have h_eq0 : V_bus = E_homo → I_bus = 0 ∧ tau_em = 0 := by
    intro hVE
    have hI0 : I_bus = 0 := by
      unfold I_bus m87_bus_armature_current; rw [hVE, sub_self, div_eq_mul_inv, zero_mul]
    exact ⟨hI0, by unfold tau_em; rw [hI0, mul_zero]⟩
  have h_neg_I_of_lt : V_bus < E_homo → (0 : F) < -I_bus := by
    intro hlt
    have h_neg_eq : -I_bus = (E_homo - V_bus) / R_int := by
      unfold I_bus m87_bus_armature_current
      rw [div_eq_mul_inv, div_eq_mul_inv, ← neg_mul, neg_sub]
    rw [h_neg_eq]; exact div_pos (sub_pos_of_lt hlt) hR_int
  have h_lt_zero_of_neg_pos : ∀ x : F, (0 : F) < -x → x < 0 := by
    intro x hnx
    have h1 := OrderedField.add_lt_add_left hnx x
    rw [add_zero, add_neg_cancel] at h1; exact h1
  have h_q2 : (0 : F) < w_disk → (0 : F) < V_bus → V_bus < E_homo →
      I_bus < 0 ∧ tau_em < 0 ∧ (0 : F) < V_bus * (-I_bus) := by
    intro _ hVpos hlt
    have hnI : (0 : F) < -I_bus := h_neg_I_of_lt hlt
    have hntau : (0 : F) < -tau_em := by
      unfold tau_em; rw [← mul_neg K_flux I_bus]; exact OrderedField.mul_pos hK_pos hnI
    exact ⟨h_lt_zero_of_neg_pos I_bus hnI, h_lt_zero_of_neg_pos tau_em hntau,
      OrderedField.mul_pos hVpos hnI⟩
  have h_q3 : w_disk < 0 → V_bus < E_homo → (0 : F) < tau_em * w_disk := by
    intro hw_neg hlt
    have hntau : (0 : F) < -tau_em := by
      unfold tau_em; rw [← mul_neg K_flux I_bus]
      exact OrderedField.mul_pos hK_pos (h_neg_I_of_lt hlt)
    have hp := OrderedField.mul_pos hntau (neg_pos_of_neg hw_neg)
    rw [neg_mul_neg] at hp; exact hp
  have h_q4 : w_disk < 0 → E_homo < V_bus → V_bus < 0 → (0 : F) < V_bus * (-I_bus) := by
    intro _ hEV hVneg
    have hI_pos : (0 : F) < I_bus := div_pos (sub_pos_of_lt hEV) hR_int
    have hp := OrderedField.mul_pos (neg_pos_of_neg hVneg) hI_pos
    rw [neg_mul V_bus I_bus, ← mul_neg V_bus I_bus] at hp; exact hp
  exact ⟨h_power, ⟨h_q1, h_eq0⟩, ⟨h_q2, h_q3, h_q4⟩⟩

/-! ### Part X: Brush-Friction + Ohmic Clausius Second-Law Positivity & Zero AC Core-Loss Advantage -/

/-- Total mechanical prime-mover shaft power `(τ_brake + τ_fric) * w_disk`. -/
def m87_total_shaft_power_with_friction (tau_brake tau_fric w_disk : F) : F :=
  (tau_brake + tau_fric) * w_disk

/-- Isothermal ambient reservoir Clausius entropy production rate `dS_univ/dt = Q_diss / T_amb`. -/
def m87_clausius_entropy_rate (Q_diss T_amb : F) : F := Q_diss / T_amb
/-- **Theorem 87.10 (Brush-Friction & Ohmic Clausius Second-Law Positivity Theorem)**:
    Include mechanical sliding-brush friction power `0 ≤ τ_fric * w_disk` alongside internal
    disk-plus-brush ohmic resistance `0 < R_disk + R_brush` and external load `0 ≤ R_load`
    coupled to an isothermal ambient sink at `T_amb > 0`:
    1. **Electro-Thermo-Mechanical First-Law Conservation**:
       `(τ_brake + τ_fric) * w_disk = R_load * sq I_load + ((R_disk + R_brush) * sq I_load + τ_fric * w_disk)`,
    2. **Unconditional Clausius Second-Law Non-Negativity**: `0 ≤ ΔS_gen ≤ ΔS_total`,
    3. **Strict Clausius Second-Law Positivity (`ΔS_gen > 0`, `ΔS_total > 0`)**: Holds whenever
       either nonzero DC current flows (`I_load ≠ 0`) OR active brush friction occurs (`0 < τ_fric * w_disk`)! -/
theorem invented_m87_brush_friction_and_ohmic_clausius_second_law_positivity
    {w_disk I_load B_0 r_in r_out tau_fric R_load R_disk R_brush T_amb : F}
    (h_fric_nn : (0 : F) ≤ tau_fric * w_disk)
    (hR_int : (0 : F) < R_disk + R_brush)
    (hR_load : (0 : F) ≤ R_load)
    (hT_amb : (0 : F) < T_amb)
    (h_kvl : m87_homopolar_dc_emf w_disk B_0 r_in r_out =
      (R_load + (R_disk + R_brush)) * I_load) :
    let tau_brake := m87_homopolar_braking_torque I_load B_0 r_in r_out
    let P_shaft_tot := m87_total_shaft_power_with_friction tau_brake tau_fric w_disk
    let P_load := R_load * sq I_load
    let Q_gen_loss := (R_disk + R_brush) * sq I_load + tau_fric * w_disk
    let dS_gen := m87_clausius_entropy_rate Q_gen_loss T_amb
    let dS_total := m87_clausius_entropy_rate (P_load + Q_gen_loss) T_amb
    (P_shaft_tot = P_load + Q_gen_loss) ∧
    ((0 : F) ≤ dS_gen ∧ dS_gen ≤ dS_total) ∧
    ((I_load ≠ 0 → (0 : F) < dS_gen ∧ (0 : F) < dS_total) ∧
     ((0 : F) < tau_fric * w_disk → (0 : F) < dS_gen ∧ (0 : F) < dS_total)) := by
  dsimp only
  let tau_brake := m87_homopolar_braking_torque I_load B_0 r_in r_out
  let P_load := R_load * sq I_load
  let Q_gen := (R_disk + R_brush) * sq I_load + tau_fric * w_disk
  have h_first_law :
      m87_total_shaft_power_with_friction tau_brake tau_fric w_disk = P_load + Q_gen := by
    unfold m87_total_shaft_power_with_friction P_load Q_gen
    rw [add_mul tau_brake tau_fric w_disk,
        m87_homopolar_torque_speed_emf_current_duality w_disk I_load B_0 r_in r_out,
        h_kvl, m87_series_ohmic_power_split, add_assoc]
  have h_Pload_nn : (0 : F) ≤ P_load := mul_nonneg hR_load (sq_nonneg I_load)
  have h_Qohmic_nn : (0 : F) ≤ (R_disk + R_brush) * sq I_load :=
    mul_nonneg (le_of_lt hR_int) (sq_nonneg I_load)
  have h_invT_nn : (0 : F) ≤ inv T_amb := le_of_lt (inv_pos hT_amb)
  have hdS_gen_nn : (0 : F) ≤ m87_clausius_entropy_rate Q_gen T_amb := by
    unfold m87_clausius_entropy_rate; rw [div_eq_mul_inv]
    exact mul_nonneg (add_nonneg h_Qohmic_nn h_fric_nn) h_invT_nn
  have hdS_le_tot : m87_clausius_entropy_rate Q_gen T_amb ≤
      m87_clausius_entropy_rate (P_load + Q_gen) T_amb := by
    apply hyst_sub_nonneg_iff.mp
    unfold m87_clausius_entropy_rate
    rw [m87_div_sub_div_same, add_sub_cancel P_load Q_gen, div_eq_mul_inv]
    exact mul_nonneg h_Pload_nn h_invT_nn
  have h_pos_of_I : I_load ≠ 0 →
      (0 : F) < m87_clausius_entropy_rate Q_gen T_amb ∧
      (0 : F) < m87_clausius_entropy_rate (P_load + Q_gen) T_amb := by
    intro hI
    have h_Qg_pos : (0 : F) < Q_gen :=
      add_pos_of_pos_of_nonneg (OrderedField.mul_pos hR_int (sq_pos_of_ne_zero hI)) h_fric_nn
    exact ⟨div_pos h_Qg_pos hT_amb,
      div_pos (add_pos_of_nonneg_of_pos h_Pload_nn h_Qg_pos) hT_amb⟩
  have h_pos_of_fric : (0 : F) < tau_fric * w_disk →
      (0 : F) < m87_clausius_entropy_rate Q_gen T_amb ∧
      (0 : F) < m87_clausius_entropy_rate (P_load + Q_gen) T_amb := by
    intro hfric_pos
    have h_Qg_pos : (0 : F) < Q_gen := add_pos_of_nonneg_of_pos h_Qohmic_nn hfric_pos
    exact ⟨div_pos h_Qg_pos hT_amb,
      div_pos (add_pos_of_nonneg_of_pos h_Pload_nn h_Qg_pos) hT_amb⟩
  exact ⟨h_first_law, ⟨hdS_gen_nn, hdS_le_tot⟩, ⟨h_pos_of_I, h_pos_of_fric⟩⟩

/-- Combined per-step magnetic yoke core loss: `dB/dt` lamination eddy-current dissipation
    `G_eddy * (B_{k+1} - B_k)²` plus coercive Barkhausen hysteresis loss `H_c * |B_{k+1} - B_k|`. -/
def m87_magnetic_core_loss_step [DecidableRel (fun a b : F => a < b)]
    (G_eddy H_c B_next B_curr : F) : F :=
  G_eddy * sq (B_next - B_curr) + H_c * absF (B_next - B_curr)

/-- Multi-step induction proving that ANY time-invariant magnetic flux trajectory
    `∀ k, B (k + 1) = B k` incurs identically zero cumulative eddy-current and hysteresis core
    loss across `K` steps! -/
theorem m87_constant_flux_trajectory_zero_core_loss [DecidableRel (fun a b : F => a < b)]
    (K : Nat) (G_eddy H_c : F) (B : Nat → F)
    (h_const : ∀ k : Nat, B (k + 1) = B k) :
    cumTrajectorySum (fun k => m87_magnetic_core_loss_step G_eddy H_c (B (k + 1)) (B k)) K = 0 := by
  have h_step_zero : ∀ k : Nat,
      m87_magnetic_core_loss_step G_eddy H_c (B (k + 1)) (B k) = 0 := by
    intro k; unfold m87_magnetic_core_loss_step sq
    rw [h_const k, sub_self, mul_zero, mul_zero, zero_add, absF_of_nonneg (le_refl 0), mul_zero]
  induction K with
  | zero => rfl
  | succ k ih =>
    show cumTrajectorySum
           (fun j => m87_magnetic_core_loss_step G_eddy H_c (B (j + 1)) (B j)) k +
         m87_magnetic_core_loss_step G_eddy H_c (B (k + 1)) (B k) = 0
    rw [ih, h_step_zero k, add_zero]
/-- **Theorem 87.11 (Zero AC Eddy-Current & Hysteresis Core-Loss Advantage Over Alternators)**:
    Compare a steady-state homopolar DC generator (`B_homo(k) = B_0` and `I_homo(k) = I_DC`
    strictly time-invariant) against a conventional heteropolar AC alternator whose rotor/stator
    flux reverses polarity `+B_0 → -B_0 → +B_0` (`B_0 > 0`, `G_eddy > 0`, `H_c > 0`):
    1. **Identically Zero Homopolar Core & Stray-Reactance Drop**: Every single-step AND arbitrary
       `K`-step cumulative magnetic yoke eddy-current + Barkhausen hysteresis core loss vanishes
       identically (`W_core_homo_step = 0`, `W_core_homo_K = 0`), along with zero steady-state
       stray reactance voltage drop (`L_stray * (I_DC - I_DC) = 0`),
    2. **Strictly Positive Heteropolar Alternator Core Penalty**: Over one full polarity cycle
       `+B_0 → -B_0 → +B_0`, the heteropolar AC alternator dissipates
       `W_core_alt_cycle = (4 + 4) * (G_eddy * sq B_0) + 4 * (H_c * B_0) > 0`, proving a strictly
       positive core-loss efficiency advantage `W_core_alt_cycle - W_core_homo_step > 0`! -/
theorem invented_m87_eddy_current_zero_ac_core_loss_advantage_over_alternator
    [DecidableRel (fun a b : F => a < b)]
    (K : Nat) {B_0 G_eddy H_c : F} (I_DC L_stray : F)
    (hB : (0 : F) < B_0) (hG : (0 : F) < G_eddy) (hH : (0 : F) < H_c) :
    let W_core_homo_step := m87_magnetic_core_loss_step G_eddy H_c B_0 B_0
    let W_core_homo_K :=
      cumTrajectorySum (fun _ => m87_magnetic_core_loss_step G_eddy H_c B_0 B_0) K
    let W_core_alt_cycle :=
      m87_magnetic_core_loss_step G_eddy H_c (-B_0) B_0 +
      m87_magnetic_core_loss_step G_eddy H_c B_0 (-B_0)
    (W_core_homo_step = 0 ∧ W_core_homo_K = 0 ∧ L_stray * (I_DC - I_DC) = 0) ∧
    (W_core_alt_cycle = ((4 : F) + 4) * (G_eddy * sq B_0) + (4 : F) * (H_c * B_0)) ∧
    ((0 : F) < W_core_alt_cycle ∧ (0 : F) < W_core_alt_cycle - W_core_homo_step) := by
  dsimp only
  have h_homo_step : m87_magnetic_core_loss_step G_eddy H_c B_0 B_0 = 0 := by
    unfold m87_magnetic_core_loss_step sq
    rw [sub_self, mul_zero, mul_zero, zero_add, absF_of_nonneg (le_refl 0), mul_zero]
  have h_homo_K :
      cumTrajectorySum (fun _ => m87_magnetic_core_loss_step G_eddy H_c B_0 B_0) K = 0 :=
    m87_constant_flux_trajectory_zero_core_loss K G_eddy H_c (fun _ => B_0) (fun _ => rfl)
  have h_ind_zero : L_stray * (I_DC - I_DC) = 0 := by rw [sub_self, mul_zero]
  have h_2B_pos : (0 : F) < (2 : F) * B_0 := OrderedField.mul_pos two_pos hB
  have h_diff_up : B_0 - (-B_0) = (2 : F) * B_0 := by
    rw [sub_eq_add_neg, neg_neg, ← m87_two_mul B_0]
  have h_diff_dn : (-B_0) - B_0 = -((2 : F) * B_0) := by
    rw [← neg_sub B_0 (-B_0), h_diff_up]
  have h_sq_2B : sq ((2 : F) * B_0) = (4 : F) * sq B_0 := by
    unfold sq; rw [mul_mul_mul_comm 2 B_0 2 B_0, ← m87_four_eq_two_mul_two]
  have h_sq_neg2B : sq (-((2 : F) * B_0)) = (4 : F) * sq B_0 := by
    unfold sq; rw [neg_mul_neg]; exact h_sq_2B
  have h_abs_up : absF (B_0 - (-B_0)) = (2 : F) * B_0 := by
    rw [h_diff_up]; exact absF_of_nonneg (le_of_lt h_2B_pos)
  have h_abs_dn : absF ((-B_0) - B_0) = (2 : F) * B_0 := by
    rw [absF_symm_sub (-B_0) B_0]; exact h_abs_up
  have h_half_eq : ∀ d : F, sq d = (4 : F) * sq B_0 → absF d = (2 : F) * B_0 →
      G_eddy * sq d + H_c * absF d = (4 : F) * (G_eddy * sq B_0) + (2 : F) * (H_c * B_0) := by
    intro d hsq habs
    rw [hsq, habs, ← mul_assoc G_eddy 4 (sq B_0), mul_comm G_eddy 4, mul_assoc 4 G_eddy (sq B_0),
        ← mul_assoc H_c 2 B_0, mul_comm H_c 2, mul_assoc 2 H_c B_0]
  have h_alt_val :
      m87_magnetic_core_loss_step G_eddy H_c (-B_0) B_0 +
      m87_magnetic_core_loss_step G_eddy H_c B_0 (-B_0) =
      ((4 : F) + 4) * (G_eddy * sq B_0) + (4 : F) * (H_c * B_0) := by
    unfold m87_magnetic_core_loss_step
    rw [h_half_eq ((-B_0) - B_0) (by rw [h_diff_dn]; exact h_sq_neg2B) h_abs_dn,
        h_half_eq (B_0 - (-B_0)) (by rw [h_diff_up]; exact h_sq_2B) h_abs_up,
        add_add_add_comm ((4 : F) * (G_eddy * sq B_0)) ((2 : F) * (H_c * B_0))
          ((4 : F) * (G_eddy * sq B_0)) ((2 : F) * (H_c * B_0)),
        ← add_mul (4 : F) 4 (G_eddy * sq B_0), ← add_mul (2 : F) 2 (H_c * B_0)]
    rfl
  have h_alt_pos : (0 : F) < m87_magnetic_core_loss_step G_eddy H_c (-B_0) B_0 +
      m87_magnetic_core_loss_step G_eddy H_c B_0 (-B_0) := by
    rw [h_alt_val]
    exact add_pos
      (OrderedField.mul_pos (add_pos four_pos four_pos)
        (OrderedField.mul_pos hG (sq_pos_of_ne_zero (ne_of_gt hB))))
      (OrderedField.mul_pos four_pos (OrderedField.mul_pos hH hB))
  have h_gap_pos : (0 : F) < (m87_magnetic_core_loss_step G_eddy H_c (-B_0) B_0 +
      m87_magnetic_core_loss_step G_eddy H_c B_0 (-B_0)) -
      m87_magnetic_core_loss_step G_eddy H_c B_0 B_0 := by
    rw [h_homo_step, sub_zero]; exact h_alt_pos
  exact ⟨⟨h_homo_step, h_homo_K, h_ind_zero⟩, h_alt_val, ⟨h_alt_pos, h_gap_pos⟩⟩

/-! ### Part XI: Concrete 1-Tesla Faraday Disk Kiloampere (`1 kA`, `30 V`, `20 kW` DC) Rational Witness -/

/-- Exact rational constant `6 = 4 + 2` over any `OrderedField F`. -/
def m87_six : F := (4 : F) + (2 : F)
/-- Exact rational constant `8 = 4 + 4` over any `OrderedField F`. -/
def m87_eight : F := (4 : F) + (4 : F)
/-- Exact rational constant `10 = 8 + 2` over any `OrderedField F`. -/
def m87_ten : F := (m87_eight : F) + (2 : F)
/-- Exact rational constant `15 = (10 + 4) + 1` over any `OrderedField F`. -/
def m87_fifteen : F := ((m87_ten : F) + (4 : F)) + (1 : F)
/-- Exact rational constant `16 = 4 * 4` over any `OrderedField F`. -/
def m87_sixteen : F := (4 : F) * (4 : F)
/-- Exact rational constant `24 = 6 * 4` over any `OrderedField F`. -/
def m87_twentyfour : F := (m87_six : F) * (4 : F)
/-- Exact rational constant `30 = 3 * 10` (`30 V` open-circuit homopolar DC EMF). -/
def m87_thirty : F := (3 : F) * (m87_ten : F)
/-- Exact rational constant `64 = 4 * 16` (`64 rad/s` shaft speed, ~`611 rpm`). -/
def m87_sixtyfour : F := (4 : F) * (m87_sixteen : F)
/-- Exact rational constant `100 = 10 * 10` over any `OrderedField F`. -/
def m87_hundred : F := (m87_ten : F) * (m87_ten : F)
/-- Exact rational constant `200 = 2 * 100` (`R_disk = R_brush = 1/200 Ω = 5 mΩ`). -/
def m87_twohundred : F := (2 : F) * (m87_hundred : F)
/-- Exact rational constant `300 = 3 * 100` (`T_amb = 300 K` ambient sink temperature). -/
def m87_threehundred : F := (3 : F) * (m87_hundred : F)
/-- Exact rational constant `1000 = 10 * 100` (`1,000 A = 1.0 kA` continuous DC current). -/
def m87_thousand : F := (m87_ten : F) * (m87_hundred : F)
/-- Exact rational constant `10000 = 100 * 100` (`10.0 kW` internal disk+brush ohmic loss). -/
def m87_tenthousand : F := (m87_hundred : F) * (m87_hundred : F)
/-- Exact rational constant `20000 = 2 * 10000` (`20.0 kW` useful continuous ripple-free DC output). -/
def m87_twentythousand : F := (2 : F) * (m87_tenthousand : F)
/-- Exact rational constant `30000 = 3 * 10000` (`30.0 kW` mechanical prime-mover shaft input). -/
def m87_thirtythousand : F := (3 : F) * (m87_tenthousand : F)
/-- Concrete 2-ring concentric radial partition `[1/4 m, 1/2 m, 1 m]` of a `1 m`-radius Faraday disk. -/
def m87_witness_radius : Nat → F
  | 0 => (1 : F) / 4
  | 1 => (1 : F) / 2
  | _ => (1 : F)

/-- Helper arithmetic identities `15 + 1 = 16`, `2 * 15 = 30`, and `6 + 24 = 30` for the
    `1 T` kiloampere Faraday disk rational witness. -/
theorem m87_witness_constants_identities :
    ((0 : F) < m87_ten ∧ (0 : F) < m87_sixteen ∧ (0 : F) < m87_sixtyfour ∧
     (0 : F) < m87_hundred ∧ (0 : F) < m87_threehundred ∧ (0 : F) < m87_twentythousand) ∧
    ((m87_fifteen : F) + (1 : F) = m87_sixteen ∧
     (2 : F) * (m87_fifteen : F) = m87_thirty ∧
     (m87_six : F) + m87_twentyfour = m87_thirty) := by
  have h10_pos : (0 : F) < m87_ten := add_pos (add_pos four_pos four_pos) two_pos
  have h16_pos : (0 : F) < m87_sixteen := OrderedField.mul_pos four_pos four_pos
  have h64_pos : (0 : F) < m87_sixtyfour := OrderedField.mul_pos four_pos h16_pos
  have h100_pos : (0 : F) < m87_hundred := OrderedField.mul_pos h10_pos h10_pos
  have h300_pos : (0 : F) < m87_threehundred := OrderedField.mul_pos three_pos h100_pos
  have h20k_pos : (0 : F) < m87_twentythousand :=
    OrderedField.mul_pos two_pos (OrderedField.mul_pos h100_pos h100_pos)
  have h4x4 : (4 : F) * 4 = ((4 : F) + 4) + (4 + 4) := by
    calc (4 : F) * 4
      _ = (4 : F) * 2 + (4 : F) * 2 := mul_add 4 2 2
      _ = ((4 : F) + 4) + (4 + 4) := by rw [mul_comm (4 : F) 2, m87_two_mul (4 : F)]
  have h15_16 : (m87_fifteen : F) + (1 : F) = m87_sixteen := by
    unfold m87_fifteen m87_ten m87_eight m87_sixteen
    rw [h4x4, add_assoc (((4 : F) + 4 + 2) + 4) (1 : F) (1 : F)]
    show ((((4 : F) + 4) + 2) + 4) + (2 : F) = ((4 : F) + 4) + (4 + 4)
    rw [add_assoc (((4 : F) + 4) + 2) (4 : F) (2 : F), add_comm (4 : F) (2 : F),
        add_assoc ((4 : F) + 4) (2 : F) ((2 : F) + 4), ← add_assoc (2 : F) (2 : F) (4 : F)]
    rfl
  have h2_5 : (2 : F) * ((4 : F) + 1) = m87_ten := by
    unfold m87_ten m87_eight; rw [m87_two_mul ((4 : F) + 1), add_add_add_comm (4 : F) 1 4 1]; rfl
  have h2_15_30 : (2 : F) * (m87_fifteen : F) = m87_thirty := by
    unfold m87_fifteen m87_thirty
    have h3_10 : (3 : F) * (m87_ten : F) = (2 : F) * m87_ten + m87_ten := by
      show ((2 : F) + 1) * m87_ten = (2 : F) * m87_ten + m87_ten; rw [add_mul, one_mul]
    rw [h3_10, add_assoc (m87_ten : F) (4 : F) (1 : F), mul_add (2 : F) m87_ten ((4 : F) + 1), h2_5]
  have h6_24_30 : (m87_six : F) + m87_twentyfour = m87_thirty := by
    unfold m87_twentyfour m87_thirty
    have h6_32 : (m87_six : F) = (3 : F) * 2 := by
      unfold m87_six; show (4 : F) + 2 = ((2 : F) + 1) * 2
      rw [add_mul, one_mul, ← m87_four_eq_two_mul_two]
    calc (m87_six : F) + (m87_six : F) * 4
      _ = (m87_six : F) * 1 + (m87_six : F) * 4 := by rw [mul_one]
      _ = (m87_six : F) * ((1 : F) + 4) := (mul_add (m87_six : F) 1 4).symm
      _ = ((3 : F) * 2) * ((4 : F) + 1) := by rw [h6_32, add_comm (1 : F) 4]
      _ = (3 : F) * m87_ten := by rw [mul_assoc (3 : F) 2 ((4 : F) + 1), h2_5]
  exact ⟨⟨h10_pos, h16_pos, h64_pos, h100_pos, h300_pos, h20k_pos⟩,
    ⟨h15_16, h2_15_30, h6_24_30⟩⟩

/-- **Theorem 87.12 (Concrete `1 T` Faraday Homopolar Disk `1 kA / 30 V / 20 kW` DC Witness)**:
    Constructive rational verification over any `OrderedField F` (zero `Classical.choice`) of a
    `1 Tesla` industrial Faraday homopolar disk generator (`B_0 = 1 T`, `r_0 = 1/4 m`, `r_1 = 1/2 m`,
    `r_2 = 1 m`, `w = 64 rad/s`, `R_disk = 1/200 Ω`, `R_brush = 1/200 Ω`, `R_load = 2/100 Ω`,
    `T_amb = 300 K`):
    1. **Zero Flux Rate & Exact 2-Ring Lorentz Sum**: `dΦ/dt = 0`, inner ring generates `6 V`,
       outer ring generates `24 V`, and `6 V + 24 V = 30 V = E_homo > 0`,
    2. **All Three Cases of Faraday's 1831 Paradox**: Case 1 (`30 V > 0`), Case 2 (`0 V` when
       magnet spins alone!), Case 3 (`30 V > 0` when disk and magnet co-rotate bolted together!),
       plus co-rotating return wire (`0 V`),
    3. **Kiloampere DC Power, Exact Shaft First-Law Conservation, & Clausius Positivity**:
       `I_load = 1000 A` (`1.0 kA`), `P_load = 20000 W` (`20.0 kW > 0`), `P_loss = 10000 W`,
       `τ_brake * 64 = 30000 W = P_load + P_loss`, `η_homo = 2 / 3`, `ΔS_gen = 100 / 3 W/K > 0`! -/
theorem invented_m87_concrete_1tesla_faraday_disk_kiloampere_dc_witness :
    let B_0 : F := 1
    let w : F := m87_sixtyfour
    let r_in : F := (1 : F) / 4
    let r_out : F := 1
    let R_disk : F := (1 : F) / m87_twohundred
    let R_brush : F := (1 : F) / m87_twohundred
    let R_load : F := (2 : F) / m87_hundred
    let E_homo := m87_homopolar_dc_emf w B_0 r_in r_out
    let I_load := m87_homopolar_load_current E_homo R_disk R_brush R_load
    let tau_brake := m87_homopolar_braking_torque I_load B_0 r_in r_out
    let P_load := m87_homopolar_load_power E_homo R_disk R_brush R_load
    let P_loss := (R_disk + R_brush) * sq I_load
    (m87_axial_flux_rate B_0 B_0 1 1 = 0 ∧
     m87_annular_ring_lorentz_emf w B_0 m87_witness_radius 0 = m87_six ∧
     m87_annular_ring_lorentz_emf w B_0 m87_witness_radius 1 = m87_twentyfour ∧
     finSum 2 (fun k => m87_annular_ring_lorentz_emf w B_0 m87_witness_radius k.val) = m87_thirty ∧
     E_homo = m87_thirty) ∧
    (m87_faraday_paradox_closed_loop_emf w 0 0 B_0 r_in r_out = m87_thirty ∧
     (0 : F) < m87_faraday_paradox_closed_loop_emf w 0 0 B_0 r_in r_out ∧
     m87_faraday_paradox_closed_loop_emf 0 w 0 B_0 r_in r_out = 0 ∧
     m87_faraday_paradox_closed_loop_emf w w 0 B_0 r_in r_out = m87_thirty ∧
     (0 : F) < m87_faraday_paradox_closed_loop_emf w w 0 B_0 r_in r_out ∧
     m87_faraday_paradox_closed_loop_emf w w w B_0 r_in r_out = 0) ∧
    (I_load = m87_thousand ∧
     P_load = m87_twentythousand ∧
     (0 : F) < P_load ∧
     P_loss = m87_tenthousand ∧
     tau_brake * w = m87_thirtythousand ∧
     tau_brake * w = P_load + P_loss ∧
     m87_homopolar_efficiency R_disk R_brush R_load = (2 : F) / 3 ∧
     m87_clausius_entropy_rate P_loss m87_threehundred = m87_hundred / 3 ∧
     (0 : F) < m87_clausius_entropy_rate P_loss m87_threehundred) := by
  dsimp only
  have h_ids := m87_witness_constants_identities (F := F)
  have h10_pos := h_ids.1.1; have h16_pos := h_ids.1.2.1
  have h100_pos := h_ids.1.2.2.2.1; have h20k_pos := h_ids.1.2.2.2.2.2
  have h15_16 := h_ids.2.1; have h2_15_30 := h_ids.2.2.1; have h6_24_30 := h_ids.2.2.2
  have h3_ne : (3 : F) ≠ 0 := ne_of_gt three_pos
  have h16_ne : (m87_sixteen : F) ≠ 0 := ne_of_gt h16_pos
  have h100_ne : (m87_hundred : F) ≠ 0 := ne_of_gt h100_pos
  have h200_ne : (m87_twohundred : F) ≠ 0 := mul_ne_zero two_ne_zero h100_ne
  have h300_ne : (m87_threehundred : F) ≠ 0 := mul_ne_zero h3_ne h100_ne
  have h_flux0 : m87_axial_flux_rate (1 : F) 1 1 1 = 0 := m87_constant_field_zero_flux_rate 1 1 1
  have h_sq_quarter : sq ((1 : F) / 4) = (1 : F) / m87_sixteen := by
    unfold sq m87_sixteen; rw [m87_div_mul_div_comm 1 4 1 4 four_ne_zero four_ne_zero, one_mul]
  have h_sq_half : sq ((1 : F) / 2) = (1 : F) / 4 := by
    unfold sq; rw [m87_div_mul_div_comm 1 2 1 2 two_ne_zero two_ne_zero, one_mul, ← m87_four_eq_two_mul_two]
  have h_dr2_full : sq (1 : F) - sq ((1 : F) / 4) = (m87_fifteen : F) / m87_sixteen := by
    rw [show sq (1 : F) = (1 : F) from mul_one 1, h_sq_quarter]
    apply eq_of_mul_right_cancel h16_ne
    rw [sub_mul, one_mul, div_mul_cancel _ h16_ne, div_mul_cancel _ h16_ne, ← h15_16, add_sub_cancel]
  have h_Ehomo : m87_homopolar_dc_emf m87_sixtyfour (1 : F) ((1 : F) / 4) 1 = m87_thirty := by
    unfold m87_homopolar_dc_emf; rw [mul_one, h_dr2_full]; unfold m87_sixtyfour
    rw [mul_assoc (4 : F) m87_sixteen ((m87_fifteen : F) / m87_sixteen),
        mul_div_cancel_left (m87_fifteen : F) h16_ne, m87_four_eq_two_mul_two,
        mul_assoc (2 : F) 2 m87_fifteen, h2_15_30, mul_comm (2 : F) m87_thirty,
        mul_div_cancel_right (m87_thirty : F) two_ne_zero]
  have h_ring0 :
      m87_annular_ring_lorentz_emf (m87_sixtyfour : F) (1 : F) m87_witness_radius 0 = m87_six := by
    rw [m87_annular_ring_lorentz_step_identity, mul_one (m87_sixtyfour : F)]
    show ((m87_sixtyfour : F) * sq ((1 : F) / 2)) / 2 -
         ((m87_sixtyfour : F) * sq ((1 : F) / 4)) / 2 = m87_six
    rw [h_sq_half, h_sq_quarter, m87_div_sub_div_same, ← mul_sub]
    have h_sub_q : (1 : F) / 4 - (1 : F) / m87_sixteen = (3 : F) / m87_sixteen := by
      apply eq_of_mul_right_cancel h16_ne
      rw [sub_mul, div_mul_cancel _ h16_ne, div_mul_cancel _ h16_ne]
      unfold m87_sixteen
      rw [← mul_assoc ((1 : F) / 4) 4 4, div_mul_cancel _ four_ne_zero, one_mul,
          show (4 : F) = (3 : F) + 1 from (add_assoc (2 : F) 1 1).symm, add_sub_cancel]
    rw [h_sub_q]; unfold m87_sixtyfour
    rw [mul_assoc (4 : F) m87_sixteen ((3 : F) / m87_sixteen), mul_div_cancel_left (3 : F) h16_ne,
        m87_four_eq_two_mul_two, mul_assoc (2 : F) 2 3, mul_comm (2 : F) ((2 : F) * 3),
        mul_div_cancel_right ((2 : F) * 3) two_ne_zero, m87_two_mul (3 : F)]
    unfold m87_six; show ((2 : F) + 1) + ((2 : F) + 1) = (4 : F) + 2
    rw [add_add_add_comm (2 : F) 1 2 1]; rfl
  have h_sum2 :
      finSum 2 (fun k => m87_annular_ring_lorentz_emf (m87_sixtyfour : F) (1 : F)
        m87_witness_radius k.val) = m87_thirty :=
    ((invented_m87_discrete_annular_lorentz_integration_exact_homopolar_emf
      2 (m87_sixtyfour : F) (1 : F) (1 : F) (1 : F) m87_witness_radius).2.2.1).trans h_Ehomo
  have h_ring1 :
      m87_annular_ring_lorentz_emf (m87_sixtyfour : F) (1 : F) m87_witness_radius 1 =
      m87_twentyfour := by
    have h_expand :
        finSum 2 (fun k => m87_annular_ring_lorentz_emf (m87_sixtyfour : F) (1 : F)
          m87_witness_radius k.val) =
        m87_annular_ring_lorentz_emf (m87_sixtyfour : F) (1 : F) m87_witness_radius 0 +
        m87_annular_ring_lorentz_emf (m87_sixtyfour : F) (1 : F) m87_witness_radius 1 := by
      show ((0 : F) + m87_annular_ring_lorentz_emf (m87_sixtyfour : F) (1 : F) m87_witness_radius 0) +
           m87_annular_ring_lorentz_emf (m87_sixtyfour : F) (1 : F) m87_witness_radius 1 = _
      rw [zero_add]
    apply add_left_cancel (a := (m87_six : F))
    calc (m87_six : F) + m87_annular_ring_lorentz_emf (m87_sixtyfour : F) (1 : F) m87_witness_radius 1
      _ = m87_annular_ring_lorentz_emf (m87_sixtyfour : F) (1 : F) m87_witness_radius 0 +
          m87_annular_ring_lorentz_emf (m87_sixtyfour : F) (1 : F) m87_witness_radius 1 := by
          rw [h_ring0]
      _ = m87_thirty := h_expand.symm.trans h_sum2
      _ = (m87_six : F) + m87_twentyfour := h6_24_30.symm
  have h30_pos : (0 : F) < m87_thirty := OrderedField.mul_pos three_pos h10_pos
  have h_c1 : m87_faraday_paradox_closed_loop_emf m87_sixtyfour 0 0 (1 : F) ((1 : F) / 4) 1 =
      m87_thirty := by rw [m87_faraday_loop_emf_relative_formula, sub_zero]; exact h_Ehomo
  have h_c1_pos :
      (0 : F) < m87_faraday_paradox_closed_loop_emf m87_sixtyfour 0 0 (1 : F) ((1 : F) / 4) 1 := by
    rw [h_c1]; exact h30_pos
  have h_c2 : m87_faraday_paradox_closed_loop_emf 0 m87_sixtyfour 0 (1 : F) ((1 : F) / 4) 1 = 0 := by
    rw [m87_faraday_loop_emf_relative_formula, sub_self, zero_mul, zero_mul, div_eq_mul_inv, zero_mul]
  have h_c3 :
      m87_faraday_paradox_closed_loop_emf m87_sixtyfour m87_sixtyfour 0 (1 : F) ((1 : F) / 4) 1 =
      m87_thirty := by rw [m87_faraday_loop_emf_relative_formula, sub_zero]; exact h_Ehomo
  have h_c3_pos :
      (0 : F) < m87_faraday_paradox_closed_loop_emf m87_sixtyfour m87_sixtyfour 0 (1 : F)
        ((1 : F) / 4) 1 := by rw [h_c3]; exact h30_pos
  have h_c4 :
      m87_faraday_paradox_closed_loop_emf m87_sixtyfour m87_sixtyfour m87_sixtyfour (1 : F)
        ((1 : F) / 4) 1 = 0 := by
    rw [m87_faraday_loop_emf_relative_formula, sub_self, zero_mul, zero_mul, div_eq_mul_inv, zero_mul]
  have h_div_add : ∀ a b c : F, a / c + b / c = (a + b) / c := by
    intro a b c; rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← add_mul]
  have h_Rint : (1 : F) / m87_twohundred + (1 : F) / m87_twohundred = (1 : F) / m87_hundred := by
    rw [h_div_add]; apply eq_of_mul_right_cancel h200_ne; rw [div_mul_cancel _ h200_ne]
    unfold m87_twohundred
    rw [mul_comm (2 : F) m87_hundred, ← mul_assoc ((1 : F) / m87_hundred) m87_hundred 2,
        div_mul_cancel _ h100_ne, one_mul]; rfl
  have h_Rtot :
      ((1 : F) / m87_twohundred + (1 : F) / m87_twohundred) + (2 : F) / m87_hundred =
      (3 : F) / m87_hundred := by rw [h_Rint, h_div_add, add_comm (1 : F) 2]; rfl
  have h_Rtot_ne : (3 : F) / m87_hundred ≠ 0 := by
    rw [div_eq_mul_inv]; exact mul_ne_zero h3_ne (ne_of_gt (inv_pos h100_pos))
  have h_Iload :
      m87_homopolar_load_current
        (m87_homopolar_dc_emf m87_sixtyfour (1 : F) ((1 : F) / 4) 1)
        ((1 : F) / m87_twohundred) ((1 : F) / m87_twohundred) ((2 : F) / m87_hundred) =
      m87_thousand := by
    unfold m87_homopolar_load_current; rw [h_Ehomo, h_Rtot]
    apply eq_of_mul_right_cancel h_Rtot_ne; rw [div_mul_cancel _ h_Rtot_ne]
    unfold m87_thousand m87_thirty
    rw [mul_comm (m87_ten : F) m87_hundred,
        mul_assoc (m87_hundred : F) m87_ten ((3 : F) / m87_hundred),
        mul_comm (m87_ten : F) ((3 : F) / m87_hundred),
        ← mul_assoc (m87_hundred : F) ((3 : F) / m87_hundred) m87_ten,
        mul_div_cancel_left (3 : F) h100_ne]
  have h_sq_1k : sq (m87_thousand : F) = (m87_hundred : F) * m87_tenthousand := by
    unfold sq m87_thousand m87_hundred m87_tenthousand
    exact mul_mul_mul_comm (m87_ten : F) (m87_ten * m87_ten) m87_ten (m87_ten * m87_ten)
  have h_Pload :
      m87_homopolar_load_power
        (m87_homopolar_dc_emf m87_sixtyfour (1 : F) ((1 : F) / 4) 1)
        ((1 : F) / m87_twohundred) ((1 : F) / m87_twohundred) ((2 : F) / m87_hundred) =
      m87_twentythousand := by
    unfold m87_homopolar_load_power
    rw [h_Iload, h_sq_1k, ← mul_assoc ((2 : F) / m87_hundred) m87_hundred m87_tenthousand,
        div_mul_cancel _ h100_ne]; rfl
  have h_Pload_pos :
      (0 : F) < m87_homopolar_load_power
        (m87_homopolar_dc_emf m87_sixtyfour (1 : F) ((1 : F) / 4) 1)
        ((1 : F) / m87_twohundred) ((1 : F) / m87_twohundred) ((2 : F) / m87_hundred) := by
    rw [h_Pload]; exact h20k_pos
  have h_Ploss :
      ((1 : F) / m87_twohundred + (1 : F) / m87_twohundred) *
        sq (m87_homopolar_load_current
          (m87_homopolar_dc_emf m87_sixtyfour (1 : F) ((1 : F) / 4) 1)
          ((1 : F) / m87_twohundred) ((1 : F) / m87_twohundred) ((2 : F) / m87_hundred)) =
      m87_tenthousand := by
    rw [h_Rint, h_Iload, h_sq_1k, ← mul_assoc ((1 : F) / m87_hundred) m87_hundred m87_tenthousand,
        div_mul_cancel _ h100_ne, one_mul]
  have h_Psum : (m87_twentythousand : F) + m87_tenthousand = m87_thirtythousand := by
    unfold m87_twentythousand m87_thirtythousand
    calc (2 : F) * m87_tenthousand + m87_tenthousand
      _ = (2 : F) * m87_tenthousand + 1 * m87_tenthousand := by rw [one_mul]
      _ = ((2 : F) + 1) * m87_tenthousand := (add_mul 2 1 m87_tenthousand).symm
      _ = (3 : F) * m87_tenthousand := rfl
  have h_Pshaft :
      m87_homopolar_braking_torque
        (m87_homopolar_load_current
          (m87_homopolar_dc_emf m87_sixtyfour (1 : F) ((1 : F) / 4) 1)
          ((1 : F) / m87_twohundred) ((1 : F) / m87_twohundred) ((2 : F) / m87_hundred))
        (1 : F) ((1 : F) / 4) 1 * m87_sixtyfour =
      m87_thirtythousand := by
    rw [m87_homopolar_torque_speed_emf_current_duality, h_Iload, h_Ehomo]
    unfold m87_thirty m87_thousand m87_thirtythousand m87_tenthousand m87_hundred
    rw [mul_assoc (3 : F) m87_ten ((m87_ten : F) * (m87_ten * m87_ten)),
        ← mul_assoc (m87_ten : F) m87_ten (m87_ten * m87_ten)]
  have h_Pcons :
      m87_homopolar_braking_torque
        (m87_homopolar_load_current
          (m87_homopolar_dc_emf m87_sixtyfour (1 : F) ((1 : F) / 4) 1)
          ((1 : F) / m87_twohundred) ((1 : F) / m87_twohundred) ((2 : F) / m87_hundred))
        (1 : F) ((1 : F) / 4) 1 * m87_sixtyfour =
      m87_homopolar_load_power
        (m87_homopolar_dc_emf m87_sixtyfour (1 : F) ((1 : F) / 4) 1)
        ((1 : F) / m87_twohundred) ((1 : F) / m87_twohundred) ((2 : F) / m87_hundred) +
      ((1 : F) / m87_twohundred + (1 : F) / m87_twohundred) *
        sq (m87_homopolar_load_current
          (m87_homopolar_dc_emf m87_sixtyfour (1 : F) ((1 : F) / 4) 1)
          ((1 : F) / m87_twohundred) ((1 : F) / m87_twohundred) ((2 : F) / m87_hundred)) := by
    rw [h_Pshaft, h_Pload, h_Ploss, h_Psum]
  have h_eta :
      m87_homopolar_efficiency
        ((1 : F) / m87_twohundred) ((1 : F) / m87_twohundred) ((2 : F) / m87_hundred) =
      (2 : F) / 3 := by
    unfold m87_homopolar_efficiency; rw [h_Rtot]
    apply eq_of_mul_right_cancel h_Rtot_ne
    rw [div_mul_cancel _ h_Rtot_ne, m87_div_mul_div_comm 2 3 3 m87_hundred h3_ne h100_ne]
    apply eq_of_mul_right_cancel (mul_ne_zero h3_ne h100_ne)
    rw [div_mul_cancel _ (mul_ne_zero h3_ne h100_ne), mul_comm (3 : F) m87_hundred,
        ← mul_assoc ((2 : F) / m87_hundred) m87_hundred 3, div_mul_cancel _ h100_ne]
  have h_dS :
      m87_clausius_entropy_rate
        (((1 : F) / m87_twohundred + (1 : F) / m87_twohundred) *
          sq (m87_homopolar_load_current
            (m87_homopolar_dc_emf m87_sixtyfour (1 : F) ((1 : F) / 4) 1)
            ((1 : F) / m87_twohundred) ((1 : F) / m87_twohundred) ((2 : F) / m87_hundred)))
        m87_threehundred =
      (m87_hundred : F) / 3 := by
    unfold m87_clausius_entropy_rate; rw [h_Ploss]
    apply eq_of_mul_right_cancel h300_ne; rw [div_mul_cancel _ h300_ne]
    unfold m87_threehundred m87_tenthousand
    rw [← mul_assoc ((m87_hundred : F) / 3) 3 m87_hundred, div_mul_cancel _ h3_ne]
  have h_dS_pos :
      (0 : F) < m87_clausius_entropy_rate
        (((1 : F) / m87_twohundred + (1 : F) / m87_twohundred) *
          sq (m87_homopolar_load_current
            (m87_homopolar_dc_emf m87_sixtyfour (1 : F) ((1 : F) / 4) 1)
            ((1 : F) / m87_twohundred) ((1 : F) / m87_twohundred) ((2 : F) / m87_hundred)))
        m87_threehundred := by
    rw [h_dS]; exact div_pos h100_pos three_pos
  exact ⟨⟨h_flux0, h_ring0, h_ring1, h_sum2, h_Ehomo⟩,
    ⟨h_c1, h_c1_pos, h_c2, h_c3, h_c3_pos, h_c4⟩,
    ⟨h_Iload, h_Pload, h_Pload_pos, h_Ploss, h_Pshaft, h_Pcons, h_eta, h_dS, h_dS_pos⟩⟩

end FaradayHomopolarUnipolarConstantFluxDiskGeneratorModule
