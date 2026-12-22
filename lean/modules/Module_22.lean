/-! ## Module 22: 2D Maxwell Yee-Grid Parallel-Plate Waveguides, Discrete 2D Green-Stokes Poynting Theorem, & Spatial Radiation Damping -/

section TwoDimMaxwellYeePlaneModule

variable {F : Type u} [OrderedField F]

/-- **Theorem 22.1a (`parallel_plate_weber_kohlrausch_invariance`)**:
    For a parallel-plate electromagnetic waveguide with plate separation `0 < d`, vacuum magnetic
    permeability `0 < mu0`, and dielectric permittivity `0 < eps`, define sheet inductance per square
    `l_sq := mu0 * d` and sheet capacitance per unit area `c_sq := eps / d`. Then:
    - `0 < l_sq` and `0 < c_sq`,
    - Exact 2D Weber-Kohlrausch plate-separation invariance `l_sq * c_sq = mu0 * eps`
      (proving 2D electromagnetic wave velocity squared `(l_sq * c_sq)⁻¹ = (mu0 * eps)⁻¹` is strictly
      independent of parallel-plate separation `d`!),
    - Strictly positive squared sheet surge impedance `0 < l_sq / c_sq`. -/
theorem parallel_plate_weber_kohlrausch_invariance {mu0 eps d : F}
    (h_mu0 : (0 : F) < mu0) (h_eps : (0 : F) < eps) (h_d : (0 : F) < d) :
    let l_sq := mu0 * d
    let c_sq := eps / d
    (0 : F) < l_sq ∧
    (0 : F) < c_sq ∧
    l_sq * c_sq = mu0 * eps ∧
    (0 : F) < l_sq / c_sq ∧
    l_sq / c_sq = (mu0 / eps) * sq d := by
  intro l_sq c_sq
  have hl : (0 : F) < l_sq := OrderedField.mul_pos h_mu0 h_d
  have hc : (0 : F) < c_sq := div_pos h_eps h_d
  have hd_ne : d ≠ 0 := ne_of_gt h_d
  have h_eps_ne : eps ≠ 0 := ne_of_gt h_eps
  have h_wk : l_sq * c_sq = mu0 * eps := by
    show (mu0 * d) * (eps / d) = mu0 * eps
    calc (mu0 * d) * (eps / d)
      _ = mu0 * (d * (eps / d)) := mul_assoc mu0 d (eps / d)
      _ = mu0 * eps := by rw [mul_div_cancel_left eps hd_ne]
  have h_z_sq : (0 : F) < l_sq / c_sq := div_pos hl hc
  have h_z_formula : l_sq / c_sq = (mu0 / eps) * sq d := by
    apply eq_of_mul_right_cancel (ne_of_gt hc)
    show (l_sq / c_sq) * c_sq = ((mu0 / eps) * sq d) * (eps / d)
    rw [div_mul_cancel l_sq (ne_of_gt hc)]
    unfold sq
    calc mu0 * d
      _ = (mu0 * d) * (d / d) := by
          have hdd : d / d = (1 : F) := by
            rw [div_eq_mul_inv, mul_inv_cancel hd_ne]
          rw [hdd, mul_one]
      _ = ((mu0 / eps) * eps) * (d * (d / d)) := by
          rw [div_mul_cancel mu0 h_eps_ne, mul_assoc]
      _ = ((mu0 / eps) * (d * d)) * (eps / d) := by
          rw [div_eq_mul_inv d d, ← mul_assoc d d (inv d), div_eq_mul_inv eps d]
          exact (mul_mul_mul_comm (mu0 / eps) (d * d) eps (inv d)).symm
  exact ⟨hl, hc, h_wk, h_z_sq, h_z_formula⟩

/-- **Theorem 22.1b (`yee2d_cell_lc_transit_scaling`)**:
    For a rectangular `dx × dy` parallel-plate Yee cell with plate separation `0 < d` and side lengths
    `0 < dx`, `0 < dy`, the product of $x$-directed cell inductance `Lx_cell = mu0 * d * (dx / dy)` and
    cell parallel-plate capacitance `C_cell = eps * ((dx * dy) / d)` satisfies exact separation- and
    aspect-independent transit-time scaling:
      `(mu0 * d * (dx / dy)) * (eps * ((dx * dy) / d)) = (mu0 * eps) * sq dx`. -/
theorem yee2d_cell_lc_transit_scaling (mu0 eps : F) {d dx dy : F}
    (h_d : (0 : F) < d) (h_dx : (0 : F) < dx) (h_dy : (0 : F) < dy) :
    (mu0 * d * (dx / dy)) * (eps * ((dx * dy) / d)) = (mu0 * eps) * sq dx ∧
    (0 : F) < dx * dy := by
  refine ⟨?_, OrderedField.mul_pos h_dx h_dy⟩
  have hd_ne : d ≠ 0 := ne_of_gt h_d
  have hdy_ne : dy ≠ 0 := ne_of_gt h_dy
  have h_d_cancel : d * (eps * ((dx * dy) / d)) = eps * (dx * dy) := by
    calc d * (eps * ((dx * dy) / d))
      _ = (d * eps) * ((dx * dy) / d) := (mul_assoc d eps ((dx * dy) / d)).symm
      _ = (eps * d) * ((dx * dy) / d) := by rw [mul_comm d eps]
      _ = eps * (d * ((dx * dy) / d)) := mul_assoc eps d ((dx * dy) / d)
      _ = eps * (dx * dy) := by rw [mul_div_cancel_left (dx * dy) hd_ne]
  have h_dy_cancel : (dx / dy) * (dx * dy) = sq dx := by
    unfold sq
    calc (dx / dy) * (dx * dy)
      _ = (dx / dy) * (dy * dx) := by rw [mul_comm dx dy]
      _ = ((dx / dy) * dy) * dx := (mul_assoc (dx / dy) dy dx).symm
      _ = dx * dx := by rw [div_mul_cancel dx hdy_ne]
  calc (mu0 * d * (dx / dy)) * (eps * ((dx * dy) / d))
    _ = (mu0 * (d * (dx / dy))) * (eps * ((dx * dy) / d)) := by rw [mul_assoc mu0 d (dx / dy)]
    _ = (mu0 * ((dx / dy) * d)) * (eps * ((dx * dy) / d)) := by rw [mul_comm d (dx / dy)]
    _ = ((mu0 * (dx / dy)) * d) * (eps * ((dx * dy) / d)) := by rw [← mul_assoc mu0 (dx / dy) d]
    _ = (mu0 * (dx / dy)) * (d * (eps * ((dx * dy) / d))) :=
        mul_assoc (mu0 * (dx / dy)) d (eps * ((dx * dy) / d))
    _ = (mu0 * (dx / dy)) * (eps * (dx * dy)) := by rw [h_d_cancel]
    _ = (mu0 * eps) * ((dx / dy) * (dx * dy)) :=
        mul_mul_mul_comm mu0 (dx / dy) eps (dx * dy)
    _ = (mu0 * eps) * sq dx := by rw [h_dy_cancel]

/-- Strict positivity of rectangular 2D Yee-cell physical parameters `Lx_cell`, `Ly_cell`, `C_cell`
    derived from `0 < mu0`, `0 < eps`, `0 < d`, `0 < dx`, `0 < dy`. -/
theorem yee2d_cell_lc_pos {mu0 eps d dx dy : F}
    (h_mu0 : (0 : F) < mu0) (h_eps : (0 : F) < eps)
    (h_d : (0 : F) < d) (h_dx : (0 : F) < dx) (h_dy : (0 : F) < dy) :
    (0 : F) < mu0 * d * (dx / dy) ∧
    (0 : F) < mu0 * d * (dy / dx) ∧
    (0 : F) < eps * ((dx * dy) / d) := by
  have h_l_sq : (0 : F) < mu0 * d := OrderedField.mul_pos h_mu0 h_d
  have h_Lx : (0 : F) < mu0 * d * (dx / dy) := OrderedField.mul_pos h_l_sq (div_pos h_dx h_dy)
  have h_Ly : (0 : F) < mu0 * d * (dy / dx) := OrderedField.mul_pos h_l_sq (div_pos h_dy h_dx)
  have h_area : (0 : F) < dx * dy := OrderedField.mul_pos h_dx h_dy
  have h_C : (0 : F) < eps * ((dx * dy) / d) := OrderedField.mul_pos h_eps (div_pos h_area h_d)
  exact ⟨h_Lx, h_Ly, h_C⟩

/-- Electromagnetic energy stored in a single 2D staggered Maxwell Yee cell `(Lx, Ly, C_cell)`:
    `E_cell = (Lx * ix^2) / 2 + (Ly * iy^2) / 2 + (C_cell * vc^2) / 2`. -/
def yee2dCellEnergy (Lx Ly C_cell ix iy vc : F) : F :=
  (Lx * sq ix) / 2 + (Ly * sq iy) / 2 + (C_cell * sq vc) / 2

/-- **Theorem 22.2 (`yee2d_cell_poynting_step`)**:
    For a single 2D staggered Maxwell Yee cell `(Lx, Ly, C_cell, Rx, Ry, G_diel, dt)` obeying ONLY
    raw discrete Implicit-Midpoint Faraday induction ($x$ and $y$ surface loops) and 2D Ampère-Maxwell
    displacement-current continuity with external port injection `i_port`:
    - `Lx * (ix1 - ix0) = dt * (v_W - v_cell - Rx * ix_bar)`
    - `Ly * (iy1 - iy0) = dt * (v_S - v_cell - Ry * iy_bar)`
    - `C_cell * (vc1 - vc0) = dt * ((ix_bar - ix_E_bar) + (iy_bar - iy_N_bar) + i_port - G_diel * v_cell)`
    where `v_cell = (vc0 + vc1) / (1 + 1)`, `ix_bar = (ix0 + ix1) / (1 + 1)`, and
    `iy_bar = (iy0 + iy1) / (1 + 1)`, the exact 4-face discrete 2D Poynting identity emerges:
      `(E_cell_1 - E_cell_0) + dt * (Rx * sq ix_bar + Ry * sq iy_bar + G_diel * sq v_cell) =`
      `  dt * ((v_W * ix_bar - v_cell * ix_E_bar) + (v_S * iy_bar - v_cell * iy_N_bar) + v_cell * i_port)`. -/
theorem yee2d_cell_poynting_step
    (Lx Ly C_cell Rx Ry G_diel dt
     ix0 ix1 iy0 iy1 vc0 vc1
     ix_bar iy_bar v_cell
     v_W v_S ix_E_bar iy_N_bar i_port : F)
    (h_v_cell : v_cell = (vc0 + vc1) / (1 + 1))
    (h_ix_bar : ix_bar = (ix0 + ix1) / (1 + 1))
    (h_iy_bar : iy_bar = (iy0 + iy1) / (1 + 1))
    (h_faraday_x : Lx * (ix1 - ix0) = dt * (v_W - v_cell - Rx * ix_bar))
    (h_faraday_y : Ly * (iy1 - iy0) = dt * (v_S - v_cell - Ry * iy_bar))
    (h_ampere : C_cell * (vc1 - vc0) =
      dt * ((ix_bar - ix_E_bar) + (iy_bar - iy_N_bar) + i_port - G_diel * v_cell)) :
    let E_cell_0 := yee2dCellEnergy Lx Ly C_cell ix0 iy0 vc0
    let E_cell_1 := yee2dCellEnergy Lx Ly C_cell ix1 iy1 vc1
    (E_cell_1 - E_cell_0) + dt * (Rx * sq ix_bar + Ry * sq iy_bar + G_diel * sq v_cell) =
      dt * ((v_W * ix_bar - v_cell * ix_E_bar) + (v_S * iy_bar - v_cell * iy_N_bar) + v_cell * i_port) := by
  intro E_cell_0 E_cell_1
  have h_vc_mid : (vc1 + vc0) / 2 = v_cell := by
    show (vc1 + vc0) / (1 + 1) = v_cell
    rw [add_comm vc1 vc0]
    exact h_v_cell.symm
  have h_ix_mid : (ix1 + ix0) / 2 = ix_bar := by
    show (ix1 + ix0) / (1 + 1) = ix_bar
    rw [add_comm ix1 ix0]
    exact h_ix_bar.symm
  have h_iy_mid : (iy1 + iy0) / 2 = iy_bar := by
    show (iy1 + iy0) / (1 + 1) = iy_bar
    rw [add_comm iy1 iy0]
    exact h_iy_bar.symm
  have h_mag_x :
      ((Lx * sq ix1) / 2 - (Lx * sq ix0) / 2) + dt * (Rx * sq ix_bar) =
        dt * (v_W * ix_bar - v_cell * ix_bar) := by
    have h1 :
        (Lx * sq ix1) / 2 - (Lx * sq ix0) / 2 =
          dt * (v_W * ix_bar - v_cell * ix_bar) - dt * (Rx * sq ix_bar) := by
      rw [midpoint_quadratic_diff Lx ix1 ix0, h_ix_mid, h_faraday_x,
          mul_assoc dt ((v_W - v_cell) - Rx * ix_bar) ix_bar,
          sub_mul, sub_mul, mul_assoc Rx ix_bar ix_bar, mul_sub]
      rfl
    rw [h1, sub_add_cancel]
  have h_mag_y :
      ((Ly * sq iy1) / 2 - (Ly * sq iy0) / 2) + dt * (Ry * sq iy_bar) =
        dt * (v_S * iy_bar - v_cell * iy_bar) := by
    have h1 :
        (Ly * sq iy1) / 2 - (Ly * sq iy0) / 2 =
          dt * (v_S * iy_bar - v_cell * iy_bar) - dt * (Ry * sq iy_bar) := by
      rw [midpoint_quadratic_diff Ly iy1 iy0, h_iy_mid, h_faraday_y,
          mul_assoc dt ((v_S - v_cell) - Ry * iy_bar) iy_bar,
          sub_mul, sub_mul, mul_assoc Ry iy_bar iy_bar, mul_sub]
      rfl
    rw [h1, sub_add_cancel]
  have h_elec :
      ((C_cell * sq vc1) / 2 - (C_cell * sq vc0) / 2) + dt * (G_diel * sq v_cell) =
        dt * (((v_cell * ix_bar - v_cell * ix_E_bar) +
               (v_cell * iy_bar - v_cell * iy_N_bar)) + v_cell * i_port) := by
    have h_curr_mul :
        (((ix_bar - ix_E_bar) + (iy_bar - iy_N_bar)) + i_port) * v_cell =
          ((v_cell * ix_bar - v_cell * ix_E_bar) +
           (v_cell * iy_bar - v_cell * iy_N_bar)) + v_cell * i_port := by
      rw [mul_comm _ v_cell, mul_add, mul_add, mul_sub, mul_sub]
    have h1 :
        (C_cell * sq vc1) / 2 - (C_cell * sq vc0) / 2 =
          dt * (((v_cell * ix_bar - v_cell * ix_E_bar) +
                 (v_cell * iy_bar - v_cell * iy_N_bar)) + v_cell * i_port) -
            dt * (G_diel * sq v_cell) := by
      rw [midpoint_quadratic_diff C_cell vc1 vc0, h_vc_mid, h_ampere,
          mul_assoc dt _ v_cell, sub_mul, h_curr_mul, mul_assoc G_diel v_cell v_cell, mul_sub]
      rfl
    rw [h1, sub_add_cancel]
  let dLx := (Lx * sq ix1) / 2 - (Lx * sq ix0) / 2
  let dLy := (Ly * sq iy1) / 2 - (Ly * sq iy0) / 2
  let dC  := (C_cell * sq vc1) / 2 - (C_cell * sq vc0) / 2
  let qx  := Rx * sq ix_bar
  let qy  := Ry * sq iy_bar
  let qg  := G_diel * sq v_cell
  have h_ediff : E_cell_1 - E_cell_0 = (dLx + dLy) + dC := by
    show (((Lx * sq ix1) / 2 + (Ly * sq iy1) / 2) + (C_cell * sq vc1) / 2) -
         (((Lx * sq ix0) / 2 + (Ly * sq iy0) / 2) + (C_cell * sq vc0) / 2) =
         (dLx + dLy) + dC
    calc (((Lx * sq ix1) / 2 + (Ly * sq iy1) / 2) + (C_cell * sq vc1) / 2) -
         (((Lx * sq ix0) / 2 + (Ly * sq iy0) / 2) + (C_cell * sq vc0) / 2)
      _ = (((Lx * sq ix1) / 2 + (Ly * sq iy1) / 2) -
           ((Lx * sq ix0) / 2 + (Ly * sq iy0) / 2)) + dC :=
          (sub_add_sub_comm _ _ _ _).symm
      _ = (dLx + dLy) + dC := by
          rw [← sub_add_sub_comm ((Lx * sq ix1) / 2) ((Lx * sq ix0) / 2)
                ((Ly * sq iy1) / 2) ((Ly * sq iy0) / 2)]
  have h_qsplit : dt * ((qx + qy) + qg) = (dt * qx + dt * qy) + dt * qg := by
    rw [mul_add, mul_add]
  calc (E_cell_1 - E_cell_0) + dt * ((qx + qy) + qg)
    _ = ((dLx + dLy) + dC) + ((dt * qx + dt * qy) + dt * qg) := by rw [h_ediff, h_qsplit]
    _ = ((dLx + dLy) + (dt * qx + dt * qy)) + (dC + dt * qg) :=
        add_add_add_comm (dLx + dLy) dC (dt * qx + dt * qy) (dt * qg)
    _ = ((dLx + dt * qx) + (dLy + dt * qy)) + (dC + dt * qg) := by
        rw [add_add_add_comm dLx dLy (dt * qx) (dt * qy)]
    _ = (dt * (v_W * ix_bar - v_cell * ix_bar) + dt * (v_S * iy_bar - v_cell * iy_bar)) +
        dt * (((v_cell * ix_bar - v_cell * ix_E_bar) +
               (v_cell * iy_bar - v_cell * iy_N_bar)) + v_cell * i_port) := by
        rw [h_mag_x, h_mag_y, h_elec]
    _ = dt * (((v_W * ix_bar - v_cell * ix_bar) + (v_S * iy_bar - v_cell * iy_bar)) +
              (((v_cell * ix_bar - v_cell * ix_E_bar) +
                (v_cell * iy_bar - v_cell * iy_N_bar)) + v_cell * i_port)) := by
        rw [← mul_add, ← mul_add]
    _ = dt * ((((v_W * ix_bar - v_cell * ix_bar) + (v_S * iy_bar - v_cell * iy_bar)) +
               ((v_cell * ix_bar - v_cell * ix_E_bar) +
                (v_cell * iy_bar - v_cell * iy_N_bar))) + v_cell * i_port) := by
        rw [← add_assoc
              ((v_W * ix_bar - v_cell * ix_bar) + (v_S * iy_bar - v_cell * iy_bar))
              ((v_cell * ix_bar - v_cell * ix_E_bar) + (v_cell * iy_bar - v_cell * iy_N_bar))
              (v_cell * i_port)]
    _ = dt * ((((v_W * ix_bar - v_cell * ix_bar) + (v_cell * ix_bar - v_cell * ix_E_bar)) +
               ((v_S * iy_bar - v_cell * iy_bar) + (v_cell * iy_bar - v_cell * iy_N_bar))) +
              v_cell * i_port) := by
        rw [add_add_add_comm
              (v_W * ix_bar - v_cell * ix_bar)
              (v_S * iy_bar - v_cell * iy_bar)
              (v_cell * ix_bar - v_cell * ix_E_bar)
              (v_cell * iy_bar - v_cell * iy_N_bar)]
    _ = dt * ((v_W * ix_bar - v_cell * ix_E_bar) + (v_S * iy_bar - v_cell * iy_N_bar) + v_cell * i_port) := by
        rw [sub_add_sub_cancel (v_W * ix_bar) (v_cell * ix_bar) (v_cell * ix_E_bar),
            sub_add_sub_cancel (v_S * iy_bar) (v_cell * iy_bar) (v_cell * iy_N_bar)]

/-- 1D inductive discrete divergence / finite-sum telescoping lemma:
    `∑_{k < N} (f k - f (k + 1)) = f 0 - f N`. -/
theorem yee2d_finSum_telescope : ∀ (N : Nat) (f : Nat → F),
    finSum N (fun k => f k.val - f (k.val + 1)) = f 0 - f N
  | 0, f => (sub_self (f 0)).symm
  | n + 1, f => by
    show finSum n (fun k => f (castSuccFin k).val - f ((castSuccFin k).val + 1)) +
           (f (lastFin n).val - f ((lastFin n).val + 1)) = f 0 - f (n + 1)
    have h_head :
        finSum n (fun k => f (castSuccFin k).val - f ((castSuccFin k).val + 1)) =
        finSum n (fun k => f k.val - f (k.val + 1)) := rfl
    rw [h_head, yee2d_finSum_telescope n f]
    exact sub_add_sub_cancel (f 0) (f n) (f (n + 1))

/-- Total electromagnetic wave energy stored across an `Nx × Ny` 2D Maxwell Yee plane
    (`r < Ny` rows South-to-North, `c < Nx` columns West-to-East). -/
def yee2dGridEnergy (Nx Ny : Nat) (Lx Ly C_cell ix iy vc : Nat → Nat → F) : F :=
  finSum Ny (fun r => finSum Nx (fun c =>
    yee2dCellEnergy (Lx r.val c.val) (Ly r.val c.val) (C_cell r.val c.val)
      (ix r.val c.val) (iy r.val c.val) (vc r.val c.val)))

/-- Total 2D conductive-sheet Ohmic + dielectric shunt Joule heat dissipated across an `Nx × Ny` Yee plane. -/
def yee2dGridHeat (Nx Ny : Nat) (dt : F)
    (Rx Ry G_diel ix_bar iy_bar v_cell : Nat → Nat → F) : F :=
  finSum Ny (fun r => finSum Nx (fun c =>
    dt * (Rx r.val c.val * sq (ix_bar r.val c.val) +
          Ry r.val c.val * sq (iy_bar r.val c.val) +
          G_diel r.val c.val * sq (v_cell r.val c.val))))

/-- Total net perimeter Poynting energy flux entering across the 4 outer edges of the `Nx × Ny` Yee plane:
    West (`c = 0`) minus East (`c = Nx`) summed over rows `r < Ny`, plus
    South (`r = 0`) minus North (`r = Ny`) summed over columns `c < Nx`. -/
def yee2dPerimeterFlux (Nx Ny : Nat) (dt : F)
    (v_EW i_EW v_NS i_NS : Nat → Nat → F) : F :=
  finSum Ny (fun r =>
    dt * (v_EW r.val 0 * i_EW r.val 0 - v_EW r.val Nx * i_EW r.val Nx)) +
  finSum Nx (fun c =>
    dt * (v_NS 0 c.val * i_NS 0 c.val - v_NS Ny c.val * i_NS Ny c.val))

/-- Total external circuit port work injected across all cells `(r, c)` of the `Nx × Ny` Yee plane. -/
def yee2dGridPortWork (Nx Ny : Nat) (dt : F) (v_cell i_port : Nat → Nat → F) : F :=
  finSum Ny (fun r => finSum Nx (fun c =>
    dt * (v_cell r.val c.val * i_port r.val c.val)))

/-- Total spatial electromagnetic wave energy absorbed / radiated across the 4 perimeter edges of an
    `Nx × Ny` Yee plane terminated into matched radiation conductances `(G_rad_W, G_rad_E, G_rad_S, G_rad_N)`. -/
def yee2dPerimeterRadLoss (Nx Ny : Nat) (dt : F)
    (G_rad_W G_rad_E G_rad_S G_rad_N : Nat → F)
    (v_EW v_NS : Nat → Nat → F) : F :=
  finSum Ny (fun r =>
    dt * (G_rad_W r.val * sq (v_EW r.val 0) + G_rad_E r.val * sq (v_EW r.val Nx))) +
  finSum Nx (fun c =>
    dt * (G_rad_S c.val * sq (v_NS 0 c.val) + G_rad_N c.val * sq (v_NS Ny c.val)))

/-- **Theorem 22.3a (`yee2d_grid_poynting_balance`)**:
    Across an entire `Nx × Ny` 2D staggered Maxwell Yee plane (`r < Ny`, `c < Nx`) where adjacent cells
    share staggered East-West faces (`v_EW r (c + 1) = v_cell r c`, `i_EW r c = ix_bar r c`, so every
    interior face `(r, c + 1)` carries flux `v_cell r c * ix_bar r (c + 1)`) and staggered North-South
    faces (`v_NS (r + 1) c = v_cell r c`, `i_NS r c = iy_bar r c`, so every interior face `(r + 1, c)`
    carries flux `v_cell r c * iy_bar (r + 1) c`), **inductive row telescoping + Fubini column telescoping**
    cancels ALL interior 2D Poynting fluxes identically, leaving the exact 2D discrete Green-Stokes
    Poynting balance:
      `(E_plane_1 - E_plane_0) + Q_heat = Φ_perimeter + W_port`! -/
theorem yee2d_grid_poynting_balance
    (Nx Ny : Nat) (dt : F)
    (Lx Ly C_cell Rx Ry G_diel
     ix0 ix1 iy0 iy1 vc0 vc1
     ix_bar iy_bar v_cell
     v_EW i_EW v_NS i_NS i_port : Nat → Nat → F)
    (h_v_cell : ∀ r c : Nat, r < Ny → c < Nx → v_cell r c = (vc0 r c + vc1 r c) / (1 + 1))
    (h_ix_bar : ∀ r c : Nat, r < Ny → c < Nx → ix_bar r c = (ix0 r c + ix1 r c) / (1 + 1))
    (h_iy_bar : ∀ r c : Nat, r < Ny → c < Nx → iy_bar r c = (iy0 r c + iy1 r c) / (1 + 1))
    (h_faraday_x : ∀ r c : Nat, r < Ny → c < Nx →
      Lx r c * (ix1 r c - ix0 r c) = dt * (v_EW r c - v_cell r c - Rx r c * ix_bar r c))
    (h_faraday_y : ∀ r c : Nat, r < Ny → c < Nx →
      Ly r c * (iy1 r c - iy0 r c) = dt * (v_NS r c - v_cell r c - Ry r c * iy_bar r c))
    (h_ampere : ∀ r c : Nat, r < Ny → c < Nx →
      C_cell r c * (vc1 r c - vc0 r c) =
        dt * ((ix_bar r c - i_EW r (c + 1)) + (iy_bar r c - i_NS (r + 1) c) +
              i_port r c - G_diel r c * v_cell r c))
    (h_vEW_link : ∀ r c : Nat, r < Ny → c < Nx → v_EW r (c + 1) = v_cell r c)
    (h_iEW_link : ∀ r c : Nat, r < Ny → c < Nx → i_EW r c = ix_bar r c)
    (h_vNS_link : ∀ r c : Nat, r < Ny → c < Nx → v_NS (r + 1) c = v_cell r c)
    (h_iNS_link : ∀ r c : Nat, r < Ny → c < Nx → i_NS r c = iy_bar r c) :
    let E_plane_0 := yee2dGridEnergy Nx Ny Lx Ly C_cell ix0 iy0 vc0
    let E_plane_1 := yee2dGridEnergy Nx Ny Lx Ly C_cell ix1 iy1 vc1
    let Q_heat    := yee2dGridHeat Nx Ny dt Rx Ry G_diel ix_bar iy_bar v_cell
    let Phi_perim := yee2dPerimeterFlux Nx Ny dt v_EW i_EW v_NS i_NS
    let W_port    := yee2dGridPortWork Nx Ny dt v_cell i_port
    (E_plane_1 - E_plane_0) + Q_heat = Phi_perim + W_port := by
  intro E_plane_0 E_plane_1 Q_heat Phi_perim W_port
  let e0 := fun (r : Fin Ny) (c : Fin Nx) =>
    yee2dCellEnergy (Lx r.val c.val) (Ly r.val c.val) (C_cell r.val c.val)
      (ix0 r.val c.val) (iy0 r.val c.val) (vc0 r.val c.val)
  let e1 := fun (r : Fin Ny) (c : Fin Nx) =>
    yee2dCellEnergy (Lx r.val c.val) (Ly r.val c.val) (C_cell r.val c.val)
      (ix1 r.val c.val) (iy1 r.val c.val) (vc1 r.val c.val)
  let qh := fun (r : Fin Ny) (c : Fin Nx) =>
    dt * (Rx r.val c.val * sq (ix_bar r.val c.val) +
          Ry r.val c.val * sq (iy_bar r.val c.val) +
          G_diel r.val c.val * sq (v_cell r.val c.val))
  let fEW := fun (r : Fin Ny) (c : Fin Nx) =>
    dt * (v_EW r.val c.val * i_EW r.val c.val - v_EW r.val (c.val + 1) * i_EW r.val (c.val + 1))
  let fNS := fun (r : Fin Ny) (c : Fin Nx) =>
    dt * (v_NS r.val c.val * i_NS r.val c.val - v_NS (r.val + 1) c.val * i_NS (r.val + 1) c.val)
  let wp := fun (r : Fin Ny) (c : Fin Nx) =>
    dt * (v_cell r.val c.val * i_port r.val c.val)
  have h_cell_all :
      ∀ (r : Fin Ny) (c : Fin Nx),
        (e1 r c - e0 r c) + qh r c = (fEW r c + fNS r c) + wp r c := by
    intro r c
    have h_step :=
      yee2d_cell_poynting_step
        (Lx r.val c.val) (Ly r.val c.val) (C_cell r.val c.val)
        (Rx r.val c.val) (Ry r.val c.val) (G_diel r.val c.val) dt
        (ix0 r.val c.val) (ix1 r.val c.val)
        (iy0 r.val c.val) (iy1 r.val c.val)
        (vc0 r.val c.val) (vc1 r.val c.val)
        (ix_bar r.val c.val) (iy_bar r.val c.val) (v_cell r.val c.val)
        (v_EW r.val c.val) (v_NS r.val c.val)
        (i_EW r.val (c.val + 1)) (i_NS (r.val + 1) c.val) (i_port r.val c.val)
        (h_v_cell r.val c.val r.isLt c.isLt)
        (h_ix_bar r.val c.val r.isLt c.isLt)
        (h_iy_bar r.val c.val r.isLt c.isLt)
        (h_faraday_x r.val c.val r.isLt c.isLt)
        (h_faraday_y r.val c.val r.isLt c.isLt)
        (h_ampere r.val c.val r.isLt c.isLt)
    have h_rhs :
        dt * ((v_EW r.val c.val * ix_bar r.val c.val - v_cell r.val c.val * i_EW r.val (c.val + 1)) +
              (v_NS r.val c.val * iy_bar r.val c.val - v_cell r.val c.val * i_NS (r.val + 1) c.val) +
              v_cell r.val c.val * i_port r.val c.val) =
        (fEW r c + fNS r c) + wp r c := by
      show dt * ((v_EW r.val c.val * ix_bar r.val c.val - v_cell r.val c.val * i_EW r.val (c.val + 1)) +
                 (v_NS r.val c.val * iy_bar r.val c.val - v_cell r.val c.val * i_NS (r.val + 1) c.val) +
                 v_cell r.val c.val * i_port r.val c.val) =
           (dt * (v_EW r.val c.val * i_EW r.val c.val - v_EW r.val (c.val + 1) * i_EW r.val (c.val + 1)) +
            dt * (v_NS r.val c.val * i_NS r.val c.val - v_NS (r.val + 1) c.val * i_NS (r.val + 1) c.val)) +
           dt * (v_cell r.val c.val * i_port r.val c.val)
      rw [← h_iEW_link r.val c.val r.isLt c.isLt,
          ← h_iNS_link r.val c.val r.isLt c.isLt,
          mul_add, mul_add,
          h_vEW_link r.val c.val r.isLt c.isLt,
          h_vNS_link r.val c.val r.isLt c.isLt]
    exact h_step.trans h_rhs
  have h_lhs_sum :
      finSum Ny (fun r => finSum Nx (fun c => (e1 r c - e0 r c) + qh r c)) =
        (E_plane_1 - E_plane_0) + Q_heat := by
    calc finSum Ny (fun r => finSum Nx (fun c => (e1 r c - e0 r c) + qh r c))
      _ = finSum Ny (fun r => finSum Nx (fun c => e1 r c - e0 r c) + finSum Nx (fun c => qh r c)) :=
          finSum_congr (fun r => finSum_add Nx _ _)
      _ = finSum Ny (fun r => finSum Nx (fun c => e1 r c - e0 r c)) +
          finSum Ny (fun r => finSum Nx (fun c => qh r c)) := finSum_add Ny _ _
      _ = finSum Ny (fun r => finSum Nx (fun c => e1 r c) - finSum Nx (fun c => e0 r c)) + Q_heat := by
          rw [finSum_congr (fun r => finSum_sub Nx _ _)]
          rfl
      _ = (E_plane_1 - E_plane_0) + Q_heat := by
          rw [finSum_sub Ny _ _]
          rfl
  have h_ew_sum :
      finSum Ny (fun r => finSum Nx (fun c => fEW r c)) =
        finSum Ny (fun r => dt * (v_EW r.val 0 * i_EW r.val 0 - v_EW r.val Nx * i_EW r.val Nx)) := by
    apply finSum_congr
    intro r
    calc finSum Nx (fun c => dt * (v_EW r.val c.val * i_EW r.val c.val -
                                   v_EW r.val (c.val + 1) * i_EW r.val (c.val + 1)))
      _ = dt * finSum Nx (fun c => v_EW r.val c.val * i_EW r.val c.val -
                                   v_EW r.val (c.val + 1) * i_EW r.val (c.val + 1)) :=
          (mul_finSum Nx dt _).symm
      _ = dt * (v_EW r.val 0 * i_EW r.val 0 - v_EW r.val Nx * i_EW r.val Nx) := by
          rw [yee2d_finSum_telescope Nx (fun c => v_EW r.val c * i_EW r.val c)]
  have h_ns_sum :
      finSum Ny (fun r => finSum Nx (fun c => fNS r c)) =
        finSum Nx (fun c => dt * (v_NS 0 c.val * i_NS 0 c.val - v_NS Ny c.val * i_NS Ny c.val)) := by
    rw [finSum_comm Ny Nx fNS]
    apply finSum_congr
    intro c
    calc finSum Ny (fun r => dt * (v_NS r.val c.val * i_NS r.val c.val -
                                   v_NS (r.val + 1) c.val * i_NS (r.val + 1) c.val))
      _ = dt * finSum Ny (fun r => v_NS r.val c.val * i_NS r.val c.val -
                                   v_NS (r.val + 1) c.val * i_NS (r.val + 1) c.val) :=
          (mul_finSum Ny dt _).symm
      _ = dt * (v_NS 0 c.val * i_NS 0 c.val - v_NS Ny c.val * i_NS Ny c.val) := by
          rw [yee2d_finSum_telescope Ny (fun r => v_NS r c.val * i_NS r c.val)]
  have h_rhs_sum :
      finSum Ny (fun r => finSum Nx (fun c => (fEW r c + fNS r c) + wp r c)) =
        Phi_perim + W_port := by
    calc finSum Ny (fun r => finSum Nx (fun c => (fEW r c + fNS r c) + wp r c))
      _ = finSum Ny (fun r => finSum Nx (fun c => fEW r c + fNS r c) + finSum Nx (fun c => wp r c)) :=
          finSum_congr (fun r => finSum_add Nx _ _)
      _ = finSum Ny (fun r => finSum Nx (fun c => fEW r c + fNS r c)) + W_port :=
          finSum_add Ny _ _
      _ = finSum Ny (fun r => finSum Nx (fun c => fEW r c) + finSum Nx (fun c => fNS r c)) + W_port := by
          rw [finSum_congr (fun r => finSum_add Nx _ _)]
      _ = (finSum Ny (fun r => finSum Nx (fun c => fEW r c)) +
           finSum Ny (fun r => finSum Nx (fun c => fNS r c))) + W_port := by
          rw [finSum_add Ny _ _]
      _ = Phi_perim + W_port := by
          unfold Phi_perim yee2dPerimeterFlux
          rw [h_ew_sum, h_ns_sum]
  calc (E_plane_1 - E_plane_0) + Q_heat
    _ = finSum Ny (fun r => finSum Nx (fun c => (e1 r c - e0 r c) + qh r c)) := h_lhs_sum.symm
    _ = finSum Ny (fun r => finSum Nx (fun c => (fEW r c + fNS r c) + wp r c)) :=
        finSum_congr (fun r => finSum_congr (fun c => h_cell_all r c))
    _ = Phi_perim + W_port := h_rhs_sum

/-- **Theorem 22.3b (`yee2d_grid_radiation_poynting_balance`)**:
    When the 4 perimeter edges of the `Nx × Ny` 2D Yee plane terminate into passive radiation
    conductances `G_rad_W r ≥ 0`, `G_rad_E r ≥ 0`, `G_rad_S c ≥ 0`, `G_rad_N c ≥ 0` (`0 ≤ dt`):
    - `i_EW r 0 = -(G_rad_W r * v_EW r 0)` (outward West radiation `-i_EW r 0 = G_rad_W r * v_EW r 0`)
    - `i_EW r Nx = G_rad_E r * v_EW r Nx` (outward East radiation)
    - `i_NS 0 c = -(G_rad_S c * v_NS 0 c)` (outward South radiation `-i_NS 0 c = G_rad_S c * v_NS 0 c`)
    - `i_NS Ny c = G_rad_N c * v_NS Ny c` (outward North radiation),
    the perimeter Poynting flux equals `- Q_rad` where `0 ≤ Q_rad`, yielding exact radiation-damped
    2D Poynting balance:
      `(E_plane_1 - E_plane_0) + Q_heat = - Q_rad + W_port` and `0 ≤ Q_rad`! -/
theorem yee2d_grid_radiation_poynting_balance
    (Nx Ny : Nat) (dt : F)
    (Lx Ly C_cell Rx Ry G_diel
     ix0 ix1 iy0 iy1 vc0 vc1
     ix_bar iy_bar v_cell
     v_EW i_EW v_NS i_NS i_port : Nat → Nat → F)
    (G_rad_W G_rad_E G_rad_S G_rad_N : Nat → F)
    (h_dt : (0 : F) ≤ dt)
    (h_rad_EW_nn : ∀ r : Nat, r < Ny → (0 : F) ≤ G_rad_W r ∧ (0 : F) ≤ G_rad_E r)
    (h_rad_NS_nn : ∀ c : Nat, c < Nx → (0 : F) ≤ G_rad_S c ∧ (0 : F) ≤ G_rad_N c)
    (h_bc_W : ∀ r : Nat, r < Ny → i_EW r 0 = -(G_rad_W r * v_EW r 0))
    (h_bc_E : ∀ r : Nat, r < Ny → i_EW r Nx = G_rad_E r * v_EW r Nx)
    (h_bc_S : ∀ c : Nat, c < Nx → i_NS 0 c = -(G_rad_S c * v_NS 0 c))
    (h_bc_N : ∀ c : Nat, c < Nx → i_NS Ny c = G_rad_N c * v_NS Ny c)
    (h_v_cell : ∀ r c : Nat, r < Ny → c < Nx → v_cell r c = (vc0 r c + vc1 r c) / (1 + 1))
    (h_ix_bar : ∀ r c : Nat, r < Ny → c < Nx → ix_bar r c = (ix0 r c + ix1 r c) / (1 + 1))
    (h_iy_bar : ∀ r c : Nat, r < Ny → c < Nx → iy_bar r c = (iy0 r c + iy1 r c) / (1 + 1))
    (h_faraday_x : ∀ r c : Nat, r < Ny → c < Nx →
      Lx r c * (ix1 r c - ix0 r c) = dt * (v_EW r c - v_cell r c - Rx r c * ix_bar r c))
    (h_faraday_y : ∀ r c : Nat, r < Ny → c < Nx →
      Ly r c * (iy1 r c - iy0 r c) = dt * (v_NS r c - v_cell r c - Ry r c * iy_bar r c))
    (h_ampere : ∀ r c : Nat, r < Ny → c < Nx →
      C_cell r c * (vc1 r c - vc0 r c) =
        dt * ((ix_bar r c - i_EW r (c + 1)) + (iy_bar r c - i_NS (r + 1) c) +
              i_port r c - G_diel r c * v_cell r c))
    (h_vEW_link : ∀ r c : Nat, r < Ny → c < Nx → v_EW r (c + 1) = v_cell r c)
    (h_iEW_link : ∀ r c : Nat, r < Ny → c < Nx → i_EW r c = ix_bar r c)
    (h_vNS_link : ∀ r c : Nat, r < Ny → c < Nx → v_NS (r + 1) c = v_cell r c)
    (h_iNS_link : ∀ r c : Nat, r < Ny → c < Nx → i_NS r c = iy_bar r c) :
    let E_plane_0 := yee2dGridEnergy Nx Ny Lx Ly C_cell ix0 iy0 vc0
    let E_plane_1 := yee2dGridEnergy Nx Ny Lx Ly C_cell ix1 iy1 vc1
    let Q_heat    := yee2dGridHeat Nx Ny dt Rx Ry G_diel ix_bar iy_bar v_cell
    let Q_rad     := yee2dPerimeterRadLoss Nx Ny dt G_rad_W G_rad_E G_rad_S G_rad_N v_EW v_NS
    let W_port    := yee2dGridPortWork Nx Ny dt v_cell i_port
    yee2dPerimeterFlux Nx Ny dt v_EW i_EW v_NS i_NS = -Q_rad ∧
    (0 : F) ≤ Q_rad ∧
    (E_plane_1 - E_plane_0) + Q_heat = -Q_rad + W_port := by
  intro E_plane_0 E_plane_1 Q_heat Q_rad W_port
  have h_pair_neg : ∀ (g1 v1 g2 v2 : F),
      dt * (v1 * (-(g1 * v1)) - v2 * (g2 * v2)) = -(dt * (g1 * sq v1 + g2 * sq v2)) := by
    intro g1 v1 g2 v2
    have h1 : v1 * (-(g1 * v1)) = -(g1 * sq v1) := by
      unfold sq
      rw [mul_neg, mul_comm v1 (g1 * v1), mul_assoc g1 v1 v1]
    have h2 : v2 * (g2 * v2) = g2 * sq v2 := by
      unfold sq
      rw [mul_comm v2 (g2 * v2), mul_assoc g2 v2 v2]
    rw [h1, h2, sub_eq_add_neg, ← neg_add, mul_neg]
  have h_ew_rad :
      finSum Ny (fun r => dt * (v_EW r.val 0 * i_EW r.val 0 - v_EW r.val Nx * i_EW r.val Nx)) =
        -(finSum Ny (fun r =>
          dt * (G_rad_W r.val * sq (v_EW r.val 0) + G_rad_E r.val * sq (v_EW r.val Nx)))) := by
    calc finSum Ny (fun r => dt * (v_EW r.val 0 * i_EW r.val 0 - v_EW r.val Nx * i_EW r.val Nx))
      _ = finSum Ny (fun r =>
            -(dt * (G_rad_W r.val * sq (v_EW r.val 0) + G_rad_E r.val * sq (v_EW r.val Nx)))) := by
          apply finSum_congr
          intro r
          rw [h_bc_W r.val r.isLt, h_bc_E r.val r.isLt]
          exact h_pair_neg _ _ _ _
      _ = -(finSum Ny (fun r =>
            dt * (G_rad_W r.val * sq (v_EW r.val 0) + G_rad_E r.val * sq (v_EW r.val Nx)))) :=
          finSum_neg Ny _
  have h_ns_rad :
      finSum Nx (fun c => dt * (v_NS 0 c.val * i_NS 0 c.val - v_NS Ny c.val * i_NS Ny c.val)) =
        -(finSum Nx (fun c =>
          dt * (G_rad_S c.val * sq (v_NS 0 c.val) + G_rad_N c.val * sq (v_NS Ny c.val)))) := by
    calc finSum Nx (fun c => dt * (v_NS 0 c.val * i_NS 0 c.val - v_NS Ny c.val * i_NS Ny c.val))
      _ = finSum Nx (fun c =>
            -(dt * (G_rad_S c.val * sq (v_NS 0 c.val) + G_rad_N c.val * sq (v_NS Ny c.val)))) := by
          apply finSum_congr
          intro c
          rw [h_bc_S c.val c.isLt, h_bc_N c.val c.isLt]
          exact h_pair_neg _ _ _ _
      _ = -(finSum Nx (fun c =>
            dt * (G_rad_S c.val * sq (v_NS 0 c.val) + G_rad_N c.val * sq (v_NS Ny c.val)))) :=
          finSum_neg Nx _
  have h_flux_eq : yee2dPerimeterFlux Nx Ny dt v_EW i_EW v_NS i_NS = -Q_rad := by
    unfold yee2dPerimeterFlux Q_rad yee2dPerimeterRadLoss
    rw [h_ew_rad, h_ns_rad, ← neg_add]
  have h_qrad_nn : (0 : F) ≤ Q_rad := by
    unfold Q_rad yee2dPerimeterRadLoss
    apply add_nonneg
    · apply finSum_nonneg Ny
      intro r
      have hr := h_rad_EW_nn r.val r.isLt
      exact mul_nonneg h_dt (add_nonneg
        (mul_nonneg hr.1 (sq_nonneg (v_EW r.val 0)))
        (mul_nonneg hr.2 (sq_nonneg (v_EW r.val Nx))))
    · apply finSum_nonneg Nx
      intro c
      have hc := h_rad_NS_nn c.val c.isLt
      exact mul_nonneg h_dt (add_nonneg
        (mul_nonneg hc.1 (sq_nonneg (v_NS 0 c.val)))
        (mul_nonneg hc.2 (sq_nonneg (v_NS Ny c.val))))
  have h_bal :=
    yee2d_grid_poynting_balance Nx Ny dt
      Lx Ly C_cell Rx Ry G_diel ix0 ix1 iy0 iy1 vc0 vc1
      ix_bar iy_bar v_cell v_EW i_EW v_NS i_NS i_port
      h_v_cell h_ix_bar h_iy_bar h_faraday_x h_faraday_y h_ampere
      h_vEW_link h_iEW_link h_vNS_link h_iNS_link
  have h_rad_bal : (E_plane_1 - E_plane_0) + Q_heat = -Q_rad + W_port := by
    show (E_plane_1 - E_plane_0) + Q_heat = -Q_rad + W_port
    rw [h_bal, h_flux_eq]
  exact ⟨h_flux_eq, h_qrad_nn, h_rad_bal⟩

/-- Strict positivity of 2D perimeter radiation damping (`0 < Q_rad`) whenever `0 < dt` and at least
    one boundary face (e.g., on the East radiation boundary at row `r0`) has `0 < G_rad_E r0` and a
    non-zero arriving wave voltage `v_EW r0 Nx ≠ 0`. -/
theorem yee2d_perimeter_radiation_strict_pos
    (Nx Ny : Nat) (dt : F)
    (G_rad_W G_rad_E G_rad_S G_rad_N : Nat → F)
    (v_EW v_NS : Nat → Nat → F)
    (r0 : Fin Ny)
    (h_dt : (0 : F) < dt)
    (h_rad_EW_nn : ∀ r : Nat, r < Ny → (0 : F) ≤ G_rad_W r ∧ (0 : F) ≤ G_rad_E r)
    (h_rad_NS_nn : ∀ c : Nat, c < Nx → (0 : F) ≤ G_rad_S c ∧ (0 : F) ≤ G_rad_N c)
    (h_gE_pos : (0 : F) < G_rad_E r0.val)
    (h_vE_ne : v_EW r0.val Nx ≠ 0) :
    (0 : F) < yee2dPerimeterRadLoss Nx Ny dt G_rad_W G_rad_E G_rad_S G_rad_N v_EW v_NS := by
  unfold yee2dPerimeterRadLoss
  have h_dt_nn : (0 : F) ≤ dt := le_of_lt h_dt
  have h_ew_pos :
      (0 : F) < finSum Ny (fun r =>
        dt * (G_rad_W r.val * sq (v_EW r.val 0) + G_rad_E r.val * sq (v_EW r.val Nx))) := by
    apply finSum_pos_of_pos_at Ny _ _ r0
    · have hr0 := h_rad_EW_nn r0.val r0.isLt
      have h_w_nn : (0 : F) ≤ G_rad_W r0.val * sq (v_EW r0.val 0) :=
        mul_nonneg hr0.1 (sq_nonneg (v_EW r0.val 0))
      have h_e_pos : (0 : F) < G_rad_E r0.val * sq (v_EW r0.val Nx) :=
        OrderedField.mul_pos h_gE_pos (sq_pos_of_ne_zero h_vE_ne)
      exact OrderedField.mul_pos h_dt (add_pos_of_nonneg_of_pos h_w_nn h_e_pos)
    · intro r
      have hr := h_rad_EW_nn r.val r.isLt
      exact mul_nonneg h_dt_nn (add_nonneg
        (mul_nonneg hr.1 (sq_nonneg (v_EW r.val 0)))
        (mul_nonneg hr.2 (sq_nonneg (v_EW r.val Nx))))
  have h_ns_nn :
      (0 : F) ≤ finSum Nx (fun c =>
        dt * (G_rad_S c.val * sq (v_NS 0 c.val) + G_rad_N c.val * sq (v_NS Ny c.val))) := by
    apply finSum_nonneg Nx
    intro c
    have hc := h_rad_NS_nn c.val c.isLt
    exact mul_nonneg h_dt_nn (add_nonneg
      (mul_nonneg hc.1 (sq_nonneg (v_NS 0 c.val)))
      (mul_nonneg hc.2 (sq_nonneg (v_NS Ny c.val))))
  exact add_pos_of_pos_of_nonneg h_ew_pos h_ns_nn

/-- Constructive 2D Kronecker delta collapse over an `Nx × Ny` grid (zero `Classical.choice`). -/
theorem yee2d_finSum2_ite_eq (Nx Ny : Nat) (r0 : Fin Ny) (c0 : Fin Nx)
    (g : Fin Ny → Fin Nx → F) :
    finSum Ny (fun r => finSum Nx (fun c => if r0 = r ∧ c0 = c then g r c else 0)) =
      g r0 c0 := by
  have h_row :
      ∀ r : Fin Ny,
        finSum Nx (fun c => if r0 = r ∧ c0 = c then g r c else 0) =
          if r0 = r then g r c0 else 0 := by
    intro r
    cases (inferInstance : Decidable (r0 = r)) with
    | isTrue hr =>
      rw [if_pos hr]
      have h_inner :
          finSum Nx (fun c => if r0 = r ∧ c0 = c then g r c else 0) =
          finSum Nx (fun c => if c0 = c then g r c else 0) := by
        apply finSum_congr
        intro c
        cases (inferInstance : Decidable (c0 = c)) with
        | isTrue hc => rw [if_pos ⟨hr, hc⟩, if_pos hc]
        | isFalse hc =>
          have hnot : ¬(r0 = r ∧ c0 = c) := fun h => hc h.2
          rw [if_neg hnot, if_neg hc]
      rw [h_inner]
      exact finSum_ite_eq Nx c0 (fun c => g r c)
    | isFalse hr =>
      rw [if_neg hr]
      have h_zero :
          finSum Nx (fun c => if r0 = r ∧ c0 = c then g r c else 0) =
          finSum Nx (fun _ => (0 : F)) := by
        apply finSum_congr
        intro c
        have hnot : ¬(r0 = r ∧ c0 = c) := fun h => hr h.1
        exact if_neg hnot
      rw [h_zero]
      exact finSum_zero Nx
  calc finSum Ny (fun r => finSum Nx (fun c => if r0 = r ∧ c0 = c then g r c else 0))
    _ = finSum Ny (fun r => if r0 = r then g r c0 else 0) := finSum_congr h_row
    _ = g r0 c0 := finSum_ite_eq Ny r0 (fun r => g r c0)

/-- Collapse of 2D grid port work when two external circuit ports at `(r1, c1)` and `(r2, c2)`
    inject currents `i_C1` and `i_C2` into the 2D parallel-plate Yee plane. -/
theorem yee2d_two_port_work_collapse
    (Nx Ny : Nat) (dt i_C1 i_C2 : F)
    (r1 r2 : Fin Ny) (c1 c2 : Fin Nx)
    (v_cell i_port : Nat → Nat → F)
    (h_port : ∀ (r : Fin Ny) (c : Fin Nx),
      i_port r.val c.val =
        (if r1 = r ∧ c1 = c then i_C1 else 0) +
        (if r2 = r ∧ c2 = c then i_C2 else 0)) :
    yee2dGridPortWork Nx Ny dt v_cell i_port =
      dt * (v_cell r1.val c1.val * i_C1) + dt * (v_cell r2.val c2.val * i_C2) := by
  unfold yee2dGridPortWork
  let f1 := fun (r : Fin Ny) (c : Fin Nx) =>
    if r1 = r ∧ c1 = c then dt * (v_cell r.val c.val * i_C1) else 0
  let f2 := fun (r : Fin Ny) (c : Fin Nx) =>
    if r2 = r ∧ c2 = c then dt * (v_cell r.val c.val * i_C2) else 0
  have h_split :
      ∀ (r : Fin Ny) (c : Fin Nx),
        dt * (v_cell r.val c.val * i_port r.val c.val) = f1 r c + f2 r c := by
    intro r c
    rw [h_port r c, mul_add (v_cell r.val c.val), mul_add dt,
        mul_ite_zero (r1 = r ∧ c1 = c) (v_cell r.val c.val) i_C1,
        mul_ite_zero (r1 = r ∧ c1 = c) dt (v_cell r.val c.val * i_C1),
        mul_ite_zero (r2 = r ∧ c2 = c) (v_cell r.val c.val) i_C2,
        mul_ite_zero (r2 = r ∧ c2 = c) dt (v_cell r.val c.val * i_C2)]
  calc finSum Ny (fun r => finSum Nx (fun c => dt * (v_cell r.val c.val * i_port r.val c.val)))
    _ = finSum Ny (fun r => finSum Nx (fun c => f1 r c + f2 r c)) :=
        finSum_congr (fun r => finSum_congr (fun c => h_split r c))
    _ = finSum Ny (fun r => finSum Nx (fun c => f1 r c) + finSum Nx (fun c => f2 r c)) :=
        finSum_congr (fun r => finSum_add Nx _ _)
    _ = finSum Ny (fun r => finSum Nx (fun c => f1 r c)) +
        finSum Ny (fun r => finSum Nx (fun c => f2 r c)) := finSum_add Ny _ _
    _ = dt * (v_cell r1.val c1.val * i_C1) + dt * (v_cell r2.val c2.val * i_C2) := by
        rw [yee2d_finSum2_ite_eq Nx Ny r1 c1 (fun r c => dt * (v_cell r.val c.val * i_C1)),
            yee2d_finSum2_ite_eq Nx Ny r2 c2 (fun r c => dt * (v_cell r.val c.val * i_C2))]

/-- **Theorem 22.4 (`yee2d_radiation_damped_two_cap_accounting`)**:
    When two lumped capacitors `0 < C1` and `0 < C2` at arbitrary plane ports `(r1, c1)` and `(r2, c2)`
    are coupled strictly through a **lossless** (`Rx = 0, Ry = 0, G_diel = 0`) `Nx × Ny` 2D Maxwell Yee
    parallel-plate plane terminated at its perimeter by non-negative radiation conductances
    `G_rad_W, G_rad_E, G_rad_S, G_rad_N ≥ 0` (`0 ≤ dt`), exact total electromagnetic energy conservation
    and radiation damping emerge with ZERO Ohmic metal resistance:
    - `(E_C1_1 + E_C2_1 + E_plane_1) + Q_rad = E_C1_0 + E_C2_0 + E_plane_0`
    - `0 ≤ Q_rad`
    - `E_C1_1 + E_C2_1 + E_plane_1 ≤ E_C1_0 + E_C2_0 + E_plane_0`
    - `0 ≤ E_C1_1` and `0 ≤ E_C2_1`,
    resolving the `R = 0` two-capacitor paradox in 2D via spatial electromagnetic radiation! -/
theorem yee2d_radiation_damped_two_cap_accounting
    (Nx Ny : Nat) (dt C1 C2 vC1_0 vC1_1 vC2_0 vC2_1 vC1_bar vC2_bar i_C1 i_C2 : F)
    (r1 r2 : Fin Ny) (c1 c2 : Fin Nx)
    (Lx Ly C_cell Rx Ry G_diel
     ix0 ix1 iy0 iy1 vc0 vc1
     ix_bar iy_bar v_cell
     v_EW i_EW v_NS i_NS i_port : Nat → Nat → F)
    (G_rad_W G_rad_E G_rad_S G_rad_N : Nat → F)
    (h_C1 : (0 : F) < C1)
    (h_C2 : (0 : F) < C2)
    (h_dt : (0 : F) ≤ dt)
    (h_lossless : ∀ r c : Nat, Rx r c = 0 ∧ Ry r c = 0 ∧ G_diel r c = 0)
    (h_rad_EW_nn : ∀ r : Nat, r < Ny → (0 : F) ≤ G_rad_W r ∧ (0 : F) ≤ G_rad_E r)
    (h_rad_NS_nn : ∀ c : Nat, c < Nx → (0 : F) ≤ G_rad_S c ∧ (0 : F) ≤ G_rad_N c)
    (h_bc_W : ∀ r : Nat, r < Ny → i_EW r 0 = -(G_rad_W r * v_EW r 0))
    (h_bc_E : ∀ r : Nat, r < Ny → i_EW r Nx = G_rad_E r * v_EW r Nx)
    (h_bc_S : ∀ c : Nat, c < Nx → i_NS 0 c = -(G_rad_S c * v_NS 0 c))
    (h_bc_N : ∀ c : Nat, c < Nx → i_NS Ny c = G_rad_N c * v_NS Ny c)
    (h_v_cell : ∀ r c : Nat, r < Ny → c < Nx → v_cell r c = (vc0 r c + vc1 r c) / (1 + 1))
    (h_ix_bar : ∀ r c : Nat, r < Ny → c < Nx → ix_bar r c = (ix0 r c + ix1 r c) / (1 + 1))
    (h_iy_bar : ∀ r c : Nat, r < Ny → c < Nx → iy_bar r c = (iy0 r c + iy1 r c) / (1 + 1))
    (h_faraday_x : ∀ r c : Nat, r < Ny → c < Nx →
      Lx r c * (ix1 r c - ix0 r c) = dt * (v_EW r c - v_cell r c - Rx r c * ix_bar r c))
    (h_faraday_y : ∀ r c : Nat, r < Ny → c < Nx →
      Ly r c * (iy1 r c - iy0 r c) = dt * (v_NS r c - v_cell r c - Ry r c * iy_bar r c))
    (h_ampere : ∀ r c : Nat, r < Ny → c < Nx →
      C_cell r c * (vc1 r c - vc0 r c) =
        dt * ((ix_bar r c - i_EW r (c + 1)) + (iy_bar r c - i_NS (r + 1) c) +
              i_port r c - G_diel r c * v_cell r c))
    (h_vEW_link : ∀ r c : Nat, r < Ny → c < Nx → v_EW r (c + 1) = v_cell r c)
    (h_iEW_link : ∀ r c : Nat, r < Ny → c < Nx → i_EW r c = ix_bar r c)
    (h_vNS_link : ∀ r c : Nat, r < Ny → c < Nx → v_NS (r + 1) c = v_cell r c)
    (h_iNS_link : ∀ r c : Nat, r < Ny → c < Nx → i_NS r c = iy_bar r c)
    (h_port : ∀ (r : Fin Ny) (c : Fin Nx),
      i_port r.val c.val =
        (if r1 = r ∧ c1 = c then i_C1 else 0) +
        (if r2 = r ∧ c2 = c then i_C2 else 0))
    (h_cap1 : C1 * (vC1_1 - vC1_0) = -(dt * i_C1))
    (h_mid1 : vC1_bar = (vC1_0 + vC1_1) / (1 + 1))
    (h_via1 : v_cell r1.val c1.val = vC1_bar)
    (h_cap2 : C2 * (vC2_1 - vC2_0) = -(dt * i_C2))
    (h_mid2 : vC2_bar = (vC2_0 + vC2_1) / (1 + 1))
    (h_via2 : v_cell r2.val c2.val = vC2_bar) :
    let E_C1_0    := (C1 * sq vC1_0) / 2
    let E_C1_1    := (C1 * sq vC1_1) / 2
    let E_C2_0    := (C2 * sq vC2_0) / 2
    let E_C2_1    := (C2 * sq vC2_1) / 2
    let E_plane_0 := yee2dGridEnergy Nx Ny Lx Ly C_cell ix0 iy0 vc0
    let E_plane_1 := yee2dGridEnergy Nx Ny Lx Ly C_cell ix1 iy1 vc1
    let Q_rad     := yee2dPerimeterRadLoss Nx Ny dt G_rad_W G_rad_E G_rad_S G_rad_N v_EW v_NS
    (E_C1_1 + E_C2_1 + E_plane_1) + Q_rad = E_C1_0 + E_C2_0 + E_plane_0 ∧
    (0 : F) ≤ Q_rad ∧
    E_C1_1 + E_C2_1 + E_plane_1 ≤ E_C1_0 + E_C2_0 + E_plane_0 ∧
    (0 : F) ≤ E_C1_1 ∧
    (0 : F) ≤ E_C2_1 := by
  intro E_C1_0 E_C1_1 E_C2_0 E_C2_1 E_plane_0 E_plane_1 Q_rad
  have h_rad_poynting :=
    yee2d_grid_radiation_poynting_balance Nx Ny dt
      Lx Ly C_cell Rx Ry G_diel ix0 ix1 iy0 iy1 vc0 vc1
      ix_bar iy_bar v_cell v_EW i_EW v_NS i_NS i_port
      G_rad_W G_rad_E G_rad_S G_rad_N
      h_dt h_rad_EW_nn h_rad_NS_nn h_bc_W h_bc_E h_bc_S h_bc_N
      h_v_cell h_ix_bar h_iy_bar h_faraday_x h_faraday_y h_ampere
      h_vEW_link h_iEW_link h_vNS_link h_iNS_link
  have h_qrad_nn : (0 : F) ≤ Q_rad := h_rad_poynting.2.1
  have h_heat_zero : yee2dGridHeat Nx Ny dt Rx Ry G_diel ix_bar iy_bar v_cell = 0 := by
    unfold yee2dGridHeat
    calc finSum Ny (fun r => finSum Nx (fun c =>
           dt * (Rx r.val c.val * sq (ix_bar r.val c.val) +
                 Ry r.val c.val * sq (iy_bar r.val c.val) +
                 G_diel r.val c.val * sq (v_cell r.val c.val))))
      _ = finSum Ny (fun _ => (0 : F)) := by
          apply finSum_congr
          intro r
          calc finSum Nx (fun c =>
                 dt * (Rx r.val c.val * sq (ix_bar r.val c.val) +
                       Ry r.val c.val * sq (iy_bar r.val c.val) +
                       G_diel r.val c.val * sq (v_cell r.val c.val)))
            _ = finSum Nx (fun _ => (0 : F)) := by
                apply finSum_congr
                intro c
                have hl := h_lossless r.val c.val
                rw [hl.1, hl.2.1, hl.2.2, zero_mul, zero_mul, zero_mul, add_zero, add_zero, mul_zero]
            _ = 0 := finSum_zero Nx
      _ = 0 := finSum_zero Ny
  have h_wport :
      yee2dGridPortWork Nx Ny dt v_cell i_port =
        dt * (vC1_bar * i_C1) + dt * (vC2_bar * i_C2) := by
    rw [yee2d_two_port_work_collapse Nx Ny dt i_C1 i_C2 r1 r2 c1 c2 v_cell i_port h_port,
        h_via1, h_via2]
  have h_plane_step :
      E_plane_1 - E_plane_0 = (-Q_rad) + (dt * (vC1_bar * i_C1) + dt * (vC2_bar * i_C2)) := by
    have hb : (E_plane_1 - E_plane_0) + yee2dGridHeat Nx Ny dt Rx Ry G_diel ix_bar iy_bar v_cell =
                (-Q_rad) + yee2dGridPortWork Nx Ny dt v_cell i_port := h_rad_poynting.2.2
    rw [h_heat_zero, add_zero, h_wport] at hb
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
  let P1 := dt * (vC1_bar * i_C1)
  let P2 := dt * (vC2_bar * i_C2)
  have h_tot_diff :
      (E_C1_1 + E_C2_1 + E_plane_1) - (E_C1_0 + E_C2_0 + E_plane_0) = -Q_rad := by
    calc (E_C1_1 + E_C2_1 + E_plane_1) - (E_C1_0 + E_C2_0 + E_plane_0)
      _ = ((E_C1_1 + E_C2_1) - (E_C1_0 + E_C2_0)) + (E_plane_1 - E_plane_0) :=
          (sub_add_sub_comm (E_C1_1 + E_C2_1) (E_C1_0 + E_C2_0) E_plane_1 E_plane_0).symm
      _ = ((E_C1_1 - E_C1_0) + (E_C2_1 - E_C2_0)) + (E_plane_1 - E_plane_0) := by
          rw [← sub_add_sub_comm E_C1_1 E_C1_0 E_C2_1 E_C2_0]
      _ = ((-P1) + (-P2)) + ((-Q_rad) + (P1 + P2)) := by
          rw [h_c1_diff, h_c2_diff, h_plane_step]
      _ = (-(P1 + P2)) + ((P1 + P2) + (-Q_rad)) := by
          rw [← neg_add P1 P2, add_comm (-Q_rad) (P1 + P2)]
      _ = ((-(P1 + P2)) + (P1 + P2)) + (-Q_rad) :=
          (add_assoc (-(P1 + P2)) (P1 + P2) (-Q_rad)).symm
      _ = -Q_rad := by rw [neg_add_cancel (P1 + P2), zero_add]
  have h_cons : (E_C1_1 + E_C2_1 + E_plane_1) + Q_rad = E_C1_0 + E_C2_0 + E_plane_0 := by
    apply add_right_cancel (c := -(E_C1_0 + E_C2_0 + E_plane_0))
    calc ((E_C1_1 + E_C2_1 + E_plane_1) + Q_rad) + (-(E_C1_0 + E_C2_0 + E_plane_0))
      _ = ((E_C1_1 + E_C2_1 + E_plane_1) + (-(E_C1_0 + E_C2_0 + E_plane_0))) + Q_rad := by
          rw [add_assoc (E_C1_1 + E_C2_1 + E_plane_1) Q_rad _,
              add_comm Q_rad _,
              ← add_assoc (E_C1_1 + E_C2_1 + E_plane_1) _ Q_rad]
      _ = ((E_C1_1 + E_C2_1 + E_plane_1) - (E_C1_0 + E_C2_0 + E_plane_0)) + Q_rad := by
          rw [← sub_eq_add_neg]
      _ = (-Q_rad) + Q_rad := by rw [h_tot_diff]
      _ = 0 := neg_add_cancel Q_rad
      _ = (E_C1_0 + E_C2_0 + E_plane_0) + (-(E_C1_0 + E_C2_0 + E_plane_0)) :=
          (add_neg_cancel _).symm
  have h_decay : E_C1_1 + E_C2_1 + E_plane_1 ≤ E_C1_0 + E_C2_0 + E_plane_0 := by
    apply (hyst_sub_nonneg_iff (a := E_C1_1 + E_C2_1 + E_plane_1)
                                (b := E_C1_0 + E_C2_0 + E_plane_0)).mp
    have h_diff_rev :
        (E_C1_0 + E_C2_0 + E_plane_0) - (E_C1_1 + E_C2_1 + E_plane_1) = Q_rad := by
      rw [← neg_sub (E_C1_1 + E_C2_1 + E_plane_1) (E_C1_0 + E_C2_0 + E_plane_0),
          h_tot_diff, neg_neg]
    rw [h_diff_rev]
    exact h_qrad_nn
  have h_inv2_nn : (0 : F) ≤ inv 2 := le_of_lt (inv_pos two_pos)
  have h_ec1_nn : (0 : F) ≤ E_C1_1 := by
    show (0 : F) ≤ (C1 * sq vC1_1) / 2
    rw [div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg (le_of_lt h_C1) (sq_nonneg vC1_1)) h_inv2_nn
  have h_ec2_nn : (0 : F) ≤ E_C2_1 := by
    show (0 : F) ≤ (C2 * sq vC2_1) / 2
    rw [div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg (le_of_lt h_C2) (sq_nonneg vC2_1)) h_inv2_nn
  exact ⟨h_cons, h_qrad_nn, h_decay, h_ec1_nn, h_ec2_nn⟩

end TwoDimMaxwellYeePlaneModule
