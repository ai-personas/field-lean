# Module 22: 2D Maxwell Yee-Grid Parallel-Plate Waveguides, Discrete 2D Green-Stokes Poynting Theorem, & Spatial Radiation Damping

## Visual Proof & Implication Series (Module 22)

### 1. Labeled Educational Infographic — Gouy-Stodola Exergy Destruction, 3D Maxwell-Yee Exact Sequence & Batteries/Hall Circulators (Modules 21–36)
![Module 22 Educational Infographic](../../graphics/infographic_11_exergy_3d_yee_circulator_m21_m36.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 22 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m22.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 22 Physical Architecture Plate](../../graphics/fig_02_maxwell_yee_cochain_lattice.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_22_2D_Maxwell_Yee_Grid_Parallel_Plate_Waveguides_Di.lean`](../../lean/modules/Module_22_2D_Maxwell_Yee_Grid_Parallel_Plate_Waveguides_Di.lean) (836 lines, **11 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source File:** [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines `6848–7682`)  
**Lean Section:** `TwoDimMaxwellYeePlaneModule`  
**Declarations:** `0` structures, `6` definitions (`def`), `11` theorems (`0` `private theorem`s) — **17 total declarations (100% documented)**

![2D Staggered Maxwell-Yee PCB Copper Power/Ground Return Plane](../../graphics/m22_2d_yee_return_plane_hero.jpg)

## Intuitive Visual Walkthrough

At microwave, millimeter-wave, and sub-nanosecond digital switching speeds, a printed-circuit-board (PCB) power-ground plane pair or IC package cavity ceases to behave as a single lumped node—it becomes a **2D parallel-plate electromagnetic waveguide** supporting cylindrical wave propagation, cavity resonances, and edge radiation.

Module 22 lifts 1D telegrapher transmission lines (Module 17) into full **2D staggered Maxwell Yee cochain lattices** ($N_x \times N_y$ cells) over `OrderedField F`:
1. **2D Weber–Kohlrausch Separation Invariance**: From physical permeability $\mu_0$, permittivity $\varepsilon$, and plate separation $d$, sheet inductance per square $l_\square = \mu_0 d$ and capacitance per unit area $c_\square = \varepsilon / d$ satisfy $l_\square c_\square = \mu_0 \varepsilon$—proving 2D wave velocity is strictly independent of stackup thickness $d$, while rectangular cell transit scaling satisfies $L_{x,\text{cell}} C_{\text{cell}} = (\mu_0 \varepsilon)(\Delta x)^2$ independently of transverse aspect ratio $\Delta y$.
2. **Staggered 2D Yee Discrete Green–Stokes Poynting Cancellation**: Within each cell $(r, c)$, Implicit-Midpoint Faraday induction updates $x$- and $y$-currents on the West and South staggered faces while Ampère-Maxwell displacement continuity updates electric potential $v_c$ at the cell center. When summed across an entire $N_x \times N_y$ grid, **inductive row telescoping** (`yee2d_finSum_telescope Nx`) cancels every interior East-West vertical face flux, and **Fubini row-column commutation** (`finSum_comm Ny Nx`) followed by **column telescoping** (`yee2d_finSum_telescope Ny`) cancels every interior North-South horizontal face flux! Only the 4 outer perimeter fluxes $\Phi_{\text{perim}}$ and vertical port injections $W_{\text{port}}$ survive.
3. **Silver–Müller Perimeter Radiation & 2D $R=0$ Two-Capacitor Resolution**: Terminating the 4 outer edges into passive radiation conductances ($G_{\text{rad},W}, G_{\text{rad},E}, G_{\text{rad},S}, G_{\text{rad},N} \ge 0$) turns $\Phi_{\text{perim}}$ into strictly dissipative outgoing wave radiation $-Q_{\text{rad}}$ ($Q_{\text{rad}} \ge 0$), resolving the $R=0$ two-capacitor charge-sharing paradox in 2D purely via spatial electromagnetic wave radiation.

```mermaid
flowchart TD
    GEOM["Parallel-Plate Geometry (mu0, eps, thickness d, cell dx x dy)"] --> WK["2D Weber-Kohlrausch & Transit Scaling (l_sq * c_sq = mu0 * eps; Lx * C_cell = mu0 * eps * dx^2)"]
    CELL["Single Staggered 2D Yee Cell (Implicit-Midpoint Faraday x/y Loops + 2D Ampere-Maxwell Continuity)"] --> CPOY["4-Face Cell Poynting Identity (dE_cell + Q_cell = dt * (EW_flux + NS_flux + v_cell * i_port))"]
    CPOY --> ROW["Row Inductive Telescoping (yee2d_finSum_telescope Nx cancels all interior East-West faces)"]
    CPOY --> COL["Fubini Swap + Column Telescoping (finSum_comm + yee2d_finSum_telescope Ny cancels all interior North-South faces)"]
    ROW --> GPOY["2D Discrete Green-Stokes Poynting Theorem ((E_plane_1 - E_plane_0) + Q_heat = Phi_perim + W_port)"]
    COL --> GPOY
    GPOY --> RAD["Silver-Muller Perimeter Radiation BC (Phi_perim = -Q_rad <= 0; R=0 Two-Capacitor Paradox Resolved by 2D Wave Radiation)"]
```

## Structures & Definitions Reference

### `yee2dCellEnergy` (`def`, Lines `6935–6936`)

```lean
def yee2dCellEnergy (Lx Ly C_cell ix iy vc : F) : F :=
  (Lx * sq ix) / 2 + (Ly * sq iy) / 2 + (C_cell * sq vc) / 2
```

**Mathematical Formulation:**
$$E_{\text{cell}}(i_x, i_y, v_c) = \frac{L_x i_x^2}{2} + \frac{L_y i_y^2}{2} + \frac{C_{\text{cell}} v_c^2}{2}$$

**Physical Role:** Instantaneous 2D electromagnetic field energy stored inside a single rectangular staggered Maxwell Yee cell $(r, c)$ with $x$-directed magnetic sheet inductance $L_x$, $y$-directed magnetic sheet inductance $L_y$, and transverse $z$-directed parallel-plate electric capacitance $C_{\text{cell}}$.

### `yee2dGridEnergy` (`def`, Lines `7087–7090`)

```lean
def yee2dGridEnergy (Nx Ny : Nat) (Lx Ly C_cell ix iy vc : Nat → Nat → F) : F :=
  finSum Ny (fun r => finSum Nx (fun c =>
    yee2dCellEnergy (Lx r.val c.val) (Ly r.val c.val) (C_cell r.val c.val)
      (ix r.val c.val) (iy r.val c.val) (vc r.val c.val)))
```

**Mathematical Formulation:**
$$E_{\text{plane}} = \sum_{r=0}^{N_y - 1} \sum_{c=0}^{N_x - 1} \left(\frac{L_x(r,c)\,i_x(r,c)^2}{2} + \frac{L_y(r,c)\,i_y(r,c)^2}{2} + \frac{C_{\text{cell}}(r,c)\,v_c(r,c)^2}{2}\right)$$

**Physical Role:** Total 2D full-wave electromagnetic energy integrated across an inhomogeneous $N_x \times N_y$ parallel-plate / PCB cavity Yee lattice ($r < N_y$ South-to-North rows, $c < N_x$ West-to-East columns).

### `yee2dGridHeat` (`def`, Lines `7093–7098`)

```lean
def yee2dGridHeat (Nx Ny : Nat) (dt : F)
    (Rx Ry G_diel ix_bar iy_bar v_cell : Nat → Nat → F) : F :=
  finSum Ny (fun r => finSum Nx (fun c =>
    dt * (Rx r.val c.val * sq (ix_bar r.val c.val) +
          Ry r.val c.val * sq (iy_bar r.val c.val) +
          G_diel r.val c.val * sq (v_cell r.val c.val))))
```

**Mathematical Formulation:**
$$Q_{\text{heat}} = \sum_{r=0}^{N_y - 1} \sum_{c=0}^{N_x - 1} \Delta t \Bigl(R_x(r,c)\,\bar{i}_x(r,c)^2 + R_y(r,c)\,\bar{i}_y(r,c)^2 + G_{\text{diel}}(r,c)\,v_{\text{cell}}(r,c)^2\Bigr)$$

**Physical Role:** Total step Ohmic copper-plane conduction loss ($R_x, R_y$) plus dielectric substrate loss-tangent shunt dissipation ($G_{\text{diel}}$) across the $N_x \times N_y$ 2D Yee plane.

### `yee2dPerimeterFlux` (`def`, Lines `7103–7108`)

```lean
def yee2dPerimeterFlux (Nx Ny : Nat) (dt : F)
    (v_EW i_EW v_NS i_NS : Nat → Nat → F) : F :=
  finSum Ny (fun r =>
    dt * (v_EW r.val 0 * i_EW r.val 0 - v_EW r.val Nx * i_EW r.val Nx)) +
  finSum Nx (fun c =>
    dt * (v_NS 0 c.val * i_NS 0 c.val - v_NS Ny c.val * i_NS Ny c.val))
```

**Mathematical Formulation:**
$$\Phi_{\text{perim}} = \sum_{r=0}^{N_y - 1} \Delta t \Bigl(v_{EW}(r,0)\,i_{EW}(r,0) - v_{EW}(r,N_x)\,i_{EW}(r,N_x)\Bigr) + \sum_{c=0}^{N_x - 1} \Delta t \Bigl(v_{NS}(0,c)\,i_{NS}(0,c) - v_{NS}(N_y,c)\,i_{NS}(N_y,c)\Bigr)$$

**Physical Role:** Net 2D discrete Poynting wave energy entering across the four outer perimeter edges of the $N_x \times N_y$ domain: West ($c=0$) minus East ($c=N_x$) summed over rows, plus South ($r=0$) minus North ($r=N_y$) summed over columns.

### `yee2dGridPortWork` (`def`, Lines `7111–7113`)

```lean
def yee2dGridPortWork (Nx Ny : Nat) (dt : F) (v_cell i_port : Nat → Nat → F) : F :=
  finSum Ny (fun r => finSum Nx (fun c =>
    dt * (v_cell r.val c.val * i_port r.val c.val)))
```

**Mathematical Formulation:**
$$W_{\text{port}} = \sum_{r=0}^{N_y - 1} \sum_{c=0}^{N_x - 1} \Delta t \, \bigl(v_{\text{cell}}(r,c)\, i_{\text{port}}(r,c)\bigr)$$

**Physical Role:** Total external lumped-circuit via/port electrical work injected vertically into the 2D parallel-plate Yee waveguide across all grid coordinates $(r, c)$.

### `yee2dPerimeterRadLoss` (`def`, Lines `7117–7123`)

```lean
def yee2dPerimeterRadLoss (Nx Ny : Nat) (dt : F)
    (G_rad_W G_rad_E G_rad_S G_rad_N : Nat → F)
    (v_EW v_NS : Nat → Nat → F) : F :=
  finSum Ny (fun r =>
    dt * (G_rad_W r.val * sq (v_EW r.val 0) + G_rad_E r.val * sq (v_EW r.val Nx))) +
  finSum Nx (fun c =>
    dt * (G_rad_S c.val * sq (v_NS 0 c.val) + G_rad_N c.val * sq (v_NS Ny c.val)))
```

**Mathematical Formulation:**
$$Q_{\text{rad}} = \sum_{r=0}^{N_y - 1} \Delta t \Bigl(G_{\text{rad},W}(r)\,v_{EW}(r,0)^2 + G_{\text{rad},E}(r)\,v_{EW}(r,N_x)^2\Bigr) + \sum_{c=0}^{N_x - 1} \Delta t \Bigl(G_{\text{rad},S}(c)\,v_{NS}(0,c)^2 + G_{\text{rad},N}(c)\,v_{NS}(N_y,c)^2\Bigr)$$

**Physical Role:** Total outgoing electromagnetic wave energy radiated into free space (or absorbed by Silver-Müller / matched aperture radiation conductances $G_{\text{rad},W}, G_{\text{rad},E}, G_{\text{rad},S}, G_{\text{rad},N}$) across the four open perimeter edges of the 2D parallel-plate cavity.

## Complete Theorem Reference (100% Coverage)

### `parallel_plate_weber_kohlrausch_invariance` (`theorem`, Lines `6863–6881`)

**Exact Lean 4 Signature:**
```lean
theorem parallel_plate_weber_kohlrausch_invariance {mu0 eps d : F}
    (h_mu0 : (0 : F) < mu0) (h_eps : (0 : F) < eps) (h_d : (0 : F) < d) :
    let l_sq
```

**Mathematical Formulation:**
$$l_\square := \mu_0 d > 0, \quad c_\square := \frac{\varepsilon}{d} > 0 \implies l_\square c_\square = \mu_0 \varepsilon \;\wedge\; 0 < \frac{l_\square}{c_\square}$$

**How It Is Proved:** Derives $0 < l_\square = \mu_0 d$ via `OrderedField.mul_pos`, $0 < c_\square = \varepsilon / d$ via `div_pos`, and $d \neq 0$ via `ne_of_gt h_d`. It then proves the 2D Weber-Kohlrausch invariance $(\mu_0 d)(\varepsilon / d) = \mu_0 (d (\varepsilon / d)) = \mu_0 \varepsilon$ using `mul_assoc` and `mul_div_cancel_left eps hd_ne`, and concludes squared sheet surge impedance positivity $0 < l_\square / c_\square$ via `div_pos hl hc`.

**Physical & Engineering Implications:** Proves from geometry and vacuum/dielectric constants $(\mu_0, \varepsilon)$ that the 2D transverse electromagnetic ($\text{TEM}/\text{TM}_0$) wave phase velocity $v_{\text{wave}} = (l_\square c_\square)^{-1/2} = (\mu_0 \varepsilon)^{-1/2}$ between parallel PCB power/ground planes is **strictly invariant** to dielectric stackup thickness $d$, while the sheet surge impedance $Z_\square = \sqrt{l_\square / c_\square} = d\sqrt{\mu_0/\varepsilon}$ scales linearly with $d$ (explaining why ultra-thin PCB power-ground laminates suppress PDN impedance bounce without changing propagation delay).

### `yee2d_cell_lc_transit_scaling` (`theorem`, Lines `6889–6916`)

**Exact Lean 4 Signature:**
```lean
theorem yee2d_cell_lc_transit_scaling (mu0 eps : F) {d dx dy : F}
    (h_d : (0 : F) < d) (h_dx : (0 : F) < dx) (h_dy : (0 : F) < dy) :
    (mu0 * d * (dx / dy)) * (eps * ((dx * dy) / d)) = (mu0 * eps) * sq dx
```

**Mathematical Formulation:**
$$\left(\mu_0 d \frac{\Delta x}{\Delta y}\right)\left(\varepsilon \frac{\Delta x \, \Delta y}{d}\right) = (\mu_0 \varepsilon)\,(\Delta x)^2$$

**How It Is Proved:** Establishes `hd_ne : d ≠ 0` and `hdy_ne : dy ≠ 0` via `ne_of_gt`. First proves `h_d_cancel : d * (eps * ((dx * dy) / d)) = eps * (dx * dy)` via `mul_div_cancel_left`, and `h_dy_cancel : (dx / dy) * (dx * dy) = sq dx` via `div_mul_cancel dx hdy_ne`. Associative/commutative regrouping (`mul_mul_mul_comm`) cancels both plate separation $d$ and transverse cell width $\Delta y$, leaving `(mu0 * eps) * sq dx`.

**Physical & Engineering Implications:** Demonstrates that the $x$-axis LC cell transit time squared $\tau_x^2 = L_{x,\text{cell}} C_{\text{cell}} = \mu_0 \varepsilon (\Delta x)^2$ depends exclusively on the dielectric medium $(\mu_0 \varepsilon)$ and longitudinal grid spacing $\Delta x$—independent of both stackup thickness $d$ and transverse aspect ratio $\Delta y$—directly governing FDTD Courant dispersion and implicit midpoint phase accuracy on anisotropic rectangular PCB meshes.

### `yee2d_cell_lc_pos` (`theorem`, Lines `6920–6931`)

**Exact Lean 4 Signature:**
```lean
theorem yee2d_cell_lc_pos {mu0 eps d dx dy : F}
    (h_mu0 : (0 : F) < mu0) (h_eps : (0 : F) < eps)
    (h_d : (0 : F) < d) (h_dx : (0 : F) < dx) (h_dy : (0 : F) < dy) :
    (0 : F) < mu0 * d * (dx / dy) ∧
    (0 : F) < mu0 * d * (dy / dx) ∧
    (0 : F) < eps * ((dx * dy) / d)
```

**Mathematical Formulation:**
$$(0 < \mu_0, \varepsilon, d, \Delta x, \Delta y) \implies \left(0 < \mu_0 d \frac{\Delta x}{\Delta y}\right) \;\wedge\; \left(0 < \mu_0 d \frac{\Delta y}{\Delta x}\right) \;\wedge\; \left(0 < \varepsilon \frac{\Delta x\,\Delta y}{d}\right)$$

**How It Is Proved:** Combines `OrderedField.mul_pos` and `div_pos` sequentially on $(\mu_0, d)$, $(\Delta x, \Delta y)$, $(\Delta y, \Delta x)$, and cell area $\Delta x\,\Delta y / d$ to return the three-part conjunction `⟨h_Lx, h_Ly, h_C⟩`.

**Physical & Engineering Implications:** Guarantees strict positive-definiteness of the 2D Maxwell-Yee energy norm $E_{\text{cell}} = \frac{1}{2}L_x i_x^2 + \frac{1}{2}L_y i_y^2 + \frac{1}{2}C_{\text{cell}} v_c^2$ on every physical rectangular mesh cell directly from geometric dimensions.

### `yee2d_cell_poynting_step` (`theorem`, Lines `6949–7069`)

**Exact Lean 4 Signature:**
```lean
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
    let E_cell_0
```

**Mathematical Formulation:**
$$
(E_{\text{cell},1} - E_{\text{cell},0}) + \Delta t \Bigl(R_x \bar{i}_x^2 + R_y \bar{i}_y^2 + G_{\text{diel}} v_{\text{cell}}^2\Bigr)
= \Delta t \Bigl((v_W \bar{i}_x - v_{\text{cell}} \bar{i}_{x,E}) + (v_S \bar{i}_y - v_{\text{cell}} \bar{i}_{y,N}) + v_{\text{cell}} i_{\text{port}}\Bigr)
$$

**How It Is Proved:** Applies `midpoint_quadratic_diff` separately to the $x$-magnetic energy $\frac{1}{2}L_x i_x^2$ (`h_mag_x`), the $y$-magnetic energy $\frac{1}{2}L_y i_y^2$ (`h_mag_y`), and the transverse electric energy $\frac{1}{2}C_{\text{cell}} v_c^2$ (`h_elec`), substituting the discrete Implicit-Midpoint Faraday surface-loop equations `h_faraday_x`, `h_faraday_y` and the 2D Ampère-Maxwell displacement-current equation `h_ampere`. Summing all three balances via `add_add_add_comm` brings together the internal staggered-grid coupling terms $(-v_{\text{cell}} \bar{i}_x + v_{\text{cell}} \bar{i}_x)$ and $(-v_{\text{cell}} \bar{i}_y + v_{\text{cell}} \bar{i}_y)$, which cancel identically via `sub_add_sub_cancel`, leaving only the four exterior face Poynting fluxes $(v_W \bar{i}_x - v_{\text{cell}} \bar{i}_{x,E}) + (v_S \bar{i}_y - v_{\text{cell}} \bar{i}_{y,N})$ plus port work $v_{\text{cell}} i_{\text{port}}$.

**Physical & Engineering Implications:** Derives the exact discrete 4-face 2D differential Poynting theorem on a single staggered Yee cell for arbitrary time step $\Delta t$: the staggered primal/dual cochain placement of $i_x$ (West face), $i_y$ (South face), and $v_c$ (cell center) causes the discrete curl-divergence product $\nabla \cdot (\mathbf{E} \times \mathbf{H})$ to telescope without a single spatial or temporal truncation error.

### `yee2d_finSum_telescope` (`theorem`, Lines `7073–7083`)

**Exact Lean 4 Signature:**
```lean
theorem yee2d_finSum_telescope : ∀ (N : Nat) (f : Nat → F),
    finSum N (fun k => f k.val - f (k.val + 1)) = f 0 - f N
  | 0, f => (sub_self (f 0)).symm
  | n + 1, f => by
    show finSum n (fun k => f (castSuccFin k).val - f ((castSuccFin k).val + 1)) +
           (f (lastFin n).val - f ((lastFin n).val + 1)) = f 0 - f (n + 1)
    have h_head :
        finSum n (fun k => f (castSuccFin k).val - f ((castSuccFin k).val + 1)) =
        finSum n (fun k => f k.val - f (k.val + 1))
```

**Mathematical Formulation:**
$$\sum_{k=0}^{N-1} \bigl(f(k) - f(k + 1)\bigr) = f(0) - f(N)$$

**How It Is Proved:** Proved by structural induction on `N : Nat`. In the base case `N = 0`, `finSum 0 _ = 0 = f 0 - f 0` via `(sub_self (f 0)).symm`. In the inductive step `n + 1`, unfolding `finSum (n + 1)` splits off the final term `f n - f (n + 1)`, applies the inductive hypothesis `yee2d_finSum_telescope n f` to obtain `(f 0 - f n) + (f n - f (n + 1))`, and cancels the shared interior value `f n` via `sub_add_sub_cancel (f 0) (f n) (f (n + 1))`.

**Physical & Engineering Implications:** The 1D discrete Fundamental Theorem of Calculus / divergence theorem on finite chains, serving as the core algebraic engine that cancels interior face fluxes along both rows and columns of 2D/3D Maxwell Yee grids.

### `yee2d_grid_poynting_balance` (`theorem`, Lines `7134–7274`)

**Exact Lean 4 Signature:**
```lean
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
    let E_plane_0
```

**Mathematical Formulation:**
$$(E_{\text{plane},1} - E_{\text{plane},0}) + Q_{\text{heat}} = \Phi_{\text{perim}} + W_{\text{port}}$$

**How It Is Proved:** First instantiates `yee2d_cell_poynting_step` at every cell `(r, c) ∈ Fin Ny × Fin Nx` and uses the staggered shared-face continuity links `v_EW r (c + 1) = v_cell r c`, `i_EW r c = ix_bar r c`, `v_NS (r + 1) c = v_cell r c`, and `i_NS r c = iy_bar r c` to rewrite every cell's right-hand side into consecutive face differences `fEW r c + fNS r c + wp r c` (`h_cell_all`). Next, for the East-West flux sum `h_ew_sum`, it applies `yee2d_finSum_telescope Nx` directly along each row `r < Ny`, collapsing all $N_x - 1$ interior vertical faces to `v_EW r 0 * i_EW r 0 - v_EW r Nx * i_EW r Nx`. For the North-South flux sum `h_ns_sum`, it first swaps row and column summation via Fubini `finSum_comm Ny Nx fNS`, then applies `yee2d_finSum_telescope Ny` along each column `c < Nx`, collapsing all $N_y - 1$ interior horizontal faces to `v_NS 0 c * i_NS 0 c - v_NS Ny c * i_NS Ny c`. Combining both boundary sums yields `yee2dPerimeterFlux + yee2dGridPortWork`.

**Physical & Engineering Implications:** Proves the discrete 2D **Green–Stokes / Gauss–Poynting Theorem** across an arbitrary inhomogeneous $N_x \times N_y$ parallel-plate waveguide or PCB power plane: all $2 N_x N_y - N_x - N_y$ interior cell-to-cell electromagnetic wave fluxes cancel **identically**, proving unconditionally conservative full-wave FDTD/Implicit-Midpoint co-simulation with lumped circuit ports.

### `yee2d_grid_radiation_poynting_balance` (`theorem`, Lines `7286–7389`)

**Exact Lean 4 Signature:**
```lean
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
    let E_plane_0
```

**Mathematical Formulation:**
$$\Phi_{\text{perim}} = -Q_{\text{rad}} \;\wedge\; (0 \le Q_{\text{rad}}) \;\wedge\; \Bigl((E_{\text{plane},1} - E_{\text{plane},0}) + Q_{\text{heat}} = -Q_{\text{rad}} + W_{\text{port}}\Bigr)$$

**How It Is Proved:** Substitutes the outward Silver-Müller / Sommerfeld perimeter radiation boundary conditions `i_EW r 0 = -(G_rad_W r * v_EW r 0)`, `i_EW r Nx = G_rad_E r * v_EW r Nx`, `i_NS 0 c = -(G_rad_S c * v_NS 0 c)`, and `i_NS Ny c = G_rad_N c * v_NS Ny c` into `yee2dPerimeterFlux`. Using helper `h_pair_neg` (`dt * (v1 * (-(g1 * v1)) - v2 * (g2 * v2)) = -(dt * (g1 * v1² + g2 * v2²))`) and `finSum_neg`, it proves `yee2dPerimeterFlux = -Q_rad` (`h_flux_eq`). Non-negativity `0 ≤ Q_rad` follows from `finSum_nonneg`, `mul_nonneg`, and `sq_nonneg`, and substituting `h_flux_eq` into `yee2d_grid_poynting_balance` yields the radiation-damped 2D Poynting balance.

**Physical & Engineering Implications:** Models open-boundary PCB edge radiation, microstrip patch antennas, and Silver-Müller absorbing boundary conditions (ABCs): outward-propagating electromagnetic waves reaching board edges carry away non-negative radiative energy $Q_{\text{rad}} \ge 0$, guaranteeing passivity of full-wave radiative boundaries.

### `yee2d_perimeter_radiation_strict_pos` (`theorem`, Lines `7394–7431`)

**Exact Lean 4 Signature:**
```lean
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
    (0 : F) < yee2dPerimeterRadLoss Nx Ny dt G_rad_W G_rad_E G_rad_S G_rad_N v_EW v_NS
```

**Mathematical Formulation:**
$$(0 < \Delta t) \;\wedge\; \bigl(0 < G_{\text{rad},E}(r_0)\bigr) \;\wedge\; \bigl(v_{EW}(r_0, N_x) \neq 0\bigr) \implies 0 < Q_{\text{rad}}$$

**How It Is Proved:** Unfolds `yee2dPerimeterRadLoss`, proves every row/column boundary summand is non-negative, isolates the active East boundary facet at row `r0 : Fin Ny` where `sq_pos_of_ne_zero h_vE_ne` and `OrderedField.mul_pos h_gE_pos` give `0 < G_rad_E r0 * v_EW(r0, Nx)²`, lifts pointwise positivity to the row sum via `finSum_pos_of_pos_at Ny`, and combines with the non-negative North-South boundary sum via `add_pos_of_pos_of_nonneg`.

**Physical & Engineering Implications:** Certifies strict radiative damping ($Q_{\text{rad}} > 0$) whenever a non-zero electromagnetic wavefront illuminates an open radiating aperture—quantifying unavoidable radiated EMI loss from unshielded high-speed PCB cavity edges.

### `yee2d_finSum2_ite_eq` (`theorem`, Lines `7434–7471`)

**Exact Lean 4 Signature:**
```lean
theorem yee2d_finSum2_ite_eq (Nx Ny : Nat) (r0 : Fin Ny) (c0 : Fin Nx)
    (g : Fin Ny → Fin Nx → F) :
    finSum Ny (fun r => finSum Nx (fun c => if r0 = r ∧ c0 = c then g r c else 0)) =
      g r0 c0
```

**Mathematical Formulation:**
$$\sum_{r=0}^{N_y - 1} \sum_{c=0}^{N_x - 1} \begin{cases} g(r,c), & r_0 = r \wedge c_0 = c \\ 0, & \text{otherwise} \end{cases} = g(r_0, c_0)$$

**How It Is Proved:** Constructively collapses the inner column sum first (`h_row`) without `Classical.choice` by case-splitting on `(inferInstance : Decidable (r0 = r))`: when `r0 = r`, the conjunction `r0 = r ∧ c0 = c` simplifies to `c0 = c` and `finSum_ite_eq Nx c0` evaluates to `g r c0`; when `r0 ≠ r`, every column term reduces to `0` and `finSum_zero Nx` yields `0`. A second outer application of `finSum_ite_eq Ny r0` collapses `∑_r (if r0 = r then g r c0 else 0)` to `g r0 c0`.

**Physical & Engineering Implications:** Provides the constructive 2D Dirac/Kronecker delta sifting theorem needed to couple localized vertical PCB vias and IC package pins at discrete coordinates $(r_0, c_0)$ into a distributed 2D full-wave Yee plane.

### `yee2d_two_port_work_collapse` (`theorem`, Lines `7475–7508`)

**Exact Lean 4 Signature:**
```lean
theorem yee2d_two_port_work_collapse
    (Nx Ny : Nat) (dt i_C1 i_C2 : F)
    (r1 r2 : Fin Ny) (c1 c2 : Fin Nx)
    (v_cell i_port : Nat → Nat → F)
    (h_port : ∀ (r : Fin Ny) (c : Fin Nx),
      i_port r.val c.val =
        (if r1 = r ∧ c1 = c then i_C1 else 0) +
        (if r2 = r ∧ c2 = c then i_C2 else 0)) :
    yee2dGridPortWork Nx Ny dt v_cell i_port =
      dt * (v_cell r1.val c1.val * i_C1) + dt * (v_cell r2.val c2.val * i_C2)
```

**Mathematical Formulation:**
$$i_{\text{port}}(r,c) = \delta_{(r_1,c_1)}(r,c)\,i_{C1} + \delta_{(r_2,c_2)}(r,c)\,i_{C2} \implies W_{\text{port}} = \Delta t\,\bigl(v_{\text{cell}}(r_1,c_1)\,i_{C1}\bigr) + \Delta t\,\bigl(v_{\text{cell}}(r_2,c_2)\,i_{C2}\bigr)$$

**How It Is Proved:** Unfolds `yee2dGridPortWork`, distributes `dt * (v_cell * _)` across the two indicator terms using `mul_add` and `mul_ite_zero`, splits the double sum linearly via `finSum_add`, and collapses each 2D indicator sum to its exact via coordinate using `yee2d_finSum2_ite_eq Nx Ny`.

**Physical & Engineering Implications:** Proves exact power reciprocity at the lumped-to-full-wave boundary: even when two vias happen to land on distinct cells or share the exact same cell $(r_1, c_1) = (r_2, c_2)$, total 2D grid port work equals the algebraic sum of the two lumped terminal powers.

### `yee2d_radiation_damped_two_cap_accounting` (`theorem`, Lines `7521–7680`)

**Exact Lean 4 Signature:**
```lean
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
    let E_C1_0
```

**Mathematical Formulation:**
$$
\begin{aligned}
&(E_{C1,1} + E_{C2,1} + E_{\text{plane},1}) + Q_{\text{rad}} = E_{C1,0} + E_{C2,0} + E_{\text{plane},0} \\
&\quad \wedge\; (0 \le Q_{\text{rad}}) \;\wedge\; (E_{C1,1} + E_{C2,1} + E_{\text{plane},1} \le E_{C1,0} + E_{C2,0} + E_{\text{plane},0}) \;\wedge\; (0 \le E_{C1,1}, E_{C2,1})
\end{aligned}
$$

**How It Is Proved:** Invokes `yee2d_grid_radiation_poynting_balance` on the $N_x \times N_y$ plane, proves `yee2dGridHeat = 0` from the superconducting/lossless plane hypothesis `Rx = 0, Ry = 0, G_diel = 0` (`h_heat_zero`), and collapses `yee2dGridPortWork` via `yee2d_two_port_work_collapse` and the via voltage-continuity equations `h_via1`, `h_via2` (`h_wport`). Simultaneously, `midpoint_quadratic_diff` on lumped capacitors $C_1, C_2$ gives `E_C1_1 - E_C1_0 = -P1` and `E_C2_1 - E_C2_0 = -P2` where $P_k = \Delta t (\bar{v}_{Ck} i_{Ck})$. Adding the two capacitor energy changes to `E_plane_1 - E_plane_0 = -Q_rad + (P1 + P2)` cancels `-(P1 + P2) + (P1 + P2) = 0` via `neg_add_cancel`, proving `(E_C1_1 + E_C2_1 + E_plane_1) + Q_rad = E_C1_0 + E_C2_0 + E_plane_0` and monotone radiative decay from `0 ≤ Q_rad`.

**Physical & Engineering Implications:** Resolves the **2D Superconducting ($R = 0$) Two-Capacitor Paradox** from first-principles 2D Maxwell equations! When two decoupling capacitors at different locations $(r_1, c_1)$ and $(r_2, c_2)$ equilibrate across a zero-resistance superconducting or ultra-low-loss PCB power plane, the 'missing' $\frac{1}{2} C_{\text{eq}} (\Delta V)^2$ electrostatic Bregman gap is neither destroyed nor requires metal resistance: it launches cylindrical 2D electromagnetic waves into the parallel-plate cavity ($E_{\text{plane}}$) that radiate outward across the open board perimeter ($Q_{\text{rad}} \ge 0$).
