# Module 30: Emergent 3D Staggered Maxwell Yee-Space Cohomology (`div3D ∘ curl3D = 0`), Magnetic Monopole Invariance, & 6-Field `Nx × Ny × Nz` 3D Volume Poynting Theorem

## Visual Proof & Implication Series (Module 30)

### 1. Labeled Educational Infographic — Gouy-Stodola Exergy Destruction, 3D Maxwell-Yee Exact Sequence & Batteries/Hall Circulators (Modules 21–36)
![Module 30 Educational Infographic](../../graphics/infographic_11_exergy_3d_yee_circulator_m21_m36.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 30 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m30.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 30 Physical Architecture Plate](../../graphics/fig_02_maxwell_yee_cochain_lattice.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_30_Emergent_3D_Staggered_Maxwell_Yee_Space_Cohomolo.lean`](../../lean/modules/Module_30_Emergent_3D_Staggered_Maxwell_Yee_Space_Cohomolo.lean) (1,804 lines, **39 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source File:** `axiomatic_circuits.lean` (Lines 15224–17027)  
**Lean Section:** `AxiomaticCircuits.ThreeDimMaxwellYeeSpaceModule`  
**Declaration Count:** 20 Definitions (`def`) and 39 Theorems (`theorem`) — **100% Documented**

![Module 30 Hero — 3D Cubic Maxwell-Yee Cochain Lattice & Dual Magnetic Flux Faces](../../graphics/m30_3d_maxwell_yee_cochain_hero.jpg)

## Intuitive Visual Walkthrough

Why did Kane Yee's 1966 staggered 3D grid survive six decades of computational electromagnetics without ever generating spurious magnetic monopoles or violating Poynting energy conservation? Module 30 proves from scratch over an arbitrary `OrderedField F` (with zero differential-geometry axioms, zero `Mathlib`, and zero continuum Taylor approximations) that the 3D Yee lattice is an **exact discrete de Rham cochain complex** paired with its dual cellular complex:

1. **Primal & Dual 3D Cochain Cohomology (`div3D (curl3D E) = 0` and `dualDiv3D (dualCurl3D H) = 0`):** Place electric fields $(E_x, E_y, E_z)$ as **1-cochains on primal cube edges** and magnetic fluxes $(B_x, B_y, B_z)$ as **2-cochains on primal cube faces**. Each of the 6 faces of a voxel cube computes its Faraday curl around its 4 bounding edges, and the 3-cell divergence `yee3dDiv` sums outward flux across all 6 faces. Because every one of the 12 edges of a cube borders *exactly two* faces with opposite right-hand orientations, all 12 edge evaluations cancel in pairs (`emergent_yee3d_div_curl_zero`) via discrete Schwarz commutation (`m27_sub_sub_sub_comm`) and cyclic 3-term telescoping (`m27_cyclic_three_sub_zero`). On the staggered dual complex (built cleanly over `Nat` via boundary-injecting shifts `yee3dShiftX/Y/Z` that avoid `0 - 1 = 0` truncation), the dual identity `emergent_yee3d_dual_div_curl_zero` holds around every interior primal vertex.
2. **Exact Magnetic Monopole & Electric Charge Preservation:** Because $\nabla_{\mathrm{Yee}} \cdot (\nabla_{\mathrm{Yee}} \times E) = 0$ is a purely topological identity, evolving $B$ via discrete Faraday induction locks $\nabla_{\mathrm{Yee}} \cdot B^{(K)} = \nabla_{\mathrm{Yee}} \cdot B^{(0)}$ across *every* multi-step trajectory $K$ (`emergent_yee3d_monopole_trajectory_invariance`)—even inside inhomogeneous, anisotropic, nonlinear, or hysteretic media! Dually, combining discrete Ampère–Maxwell with Gauss's electric law forces exact 3D local charge continuity $\Delta \rho + \Delta t (\nabla^*_{\mathrm{Yee}} \cdot J) = 0$ at every interior vertex (`emergent_yee3d_charge_continuity`).
3. **6-Field 3D Volume Poynting Theorem & Lossless Two-Capacitor Radiation Resolution:** Inside each 6-field voxel, pairing 3 Implicit-Midpoint Faraday updates with 3 Implicit-Midpoint Ampère–Maxwell + Ohm + port updates cancels all 6 interior $\bar{E} \times \bar{H}$ cross-terms (`m27_face_poynting_pair`), leaving pure 6-face Poynting flux divergence (`emergent_yee3d_voxel_poynting_step`). Summing over an arbitrary $N_x \times N_y \times N_z$ volume and applying 3D Fubini commutation (`finSum_comm`) + 1D boundary telescoping (`m27_finSum3_telescope_x/y/z`) cancels *every single interior face* in 3D space, leaving only the 6 outer walls (`emergent_yee3d_volume_poynting_balance`). Terminating those 6 walls in passive Silver–Müller wave impedances converts $\Phi_{\mathrm{6walls}}$ into strictly non-negative outgoing 3D radiation loss $-Q_{\mathrm{rad,3D}} \le 0$ (`emergent_yee3d_radiation_damped_volume_balance`), resolving the zero-resistance ($G=0$) **3D Two-Capacitor Paradox** via pure 3D electromagnetic radiation (`emergent_yee3d_radiation_damped_two_cap_accounting`).

### Architecture & Proof Dependency Flow

```mermaid
flowchart TD
    A["3D Staggered Yee Primal & Dual Operators (yee3dCurlX/Y/Z, yee3dDiv, yee3dDualCurlX/Y/Z, yee3dDualDiv)"] --> B["Primal Cohomology: div3D (curl3D E) = 0 (emergent_yee3d_div_curl_zero)"]
    A --> C["Dual Cohomology: dualDiv3D (dualCurl3D H) = 0 (emergent_yee3d_dual_div_curl_zero)"]
    B --> D["Gauss Magnetic Monopole Invariance Across K Steps (emergent_yee3d_monopole_trajectory_invariance)"]
    C --> E["3D Local Electric Charge Continuity Δρ + dt div* J = 0 (emergent_yee3d_charge_continuity)"]
    F["3D Voxel Geometry (dx × dy × dz)"] --> G["3-Axis Weber-Kohlrausch Speed-of-Light Isotropy Cx Ly = μ0 ε dz² (yee3d_six_component_lc_pos_and_isotropy)"]
    H["6-Field Midpoint Faraday + Ampère-Ohm-Port Updates"] --> I["Single-Voxel 6-Face Poynting Step (emergent_yee3d_voxel_poynting_step)"]
    I --> J["3D Fubini + Telescoping Nx × Ny × Nz Volume Poynting Balance (emergent_yee3d_volume_poynting_balance)"]
    J --> K["6-Wall Silver-Müller Radiation Damping Φ_6walls = -Q_rad3D ≤ 0 (emergent_yee3d_radiation_damped_volume_balance)"]
    K --> L["3D Full-Wave Lossless Two-Capacitor Radiative Resolution (emergent_yee3d_radiation_damped_two_cap_accounting)"]
```

## 3D Staggered Yee Operators & Energy Functionals (`def`)

### `yee3dCurlX` (Lines 15274–15275)

```lean
def yee3dCurlX (Ey Ez : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  (Ez x (y + 1) z - Ez x y z) - (Ey x y (z + 1) - Ey x y z)
```

**Mathematical Definition:**
$$(\nabla_{\mathrm{Yee}} \times E)_x(x,y,z) = \bigl(E_z(x, y+1, z) - E_z(x, y, z)\bigr) - \bigl(E_y(x, y, z+1) - E_y(x, y, z)\bigr)$$

**Physical Role:** Discrete Stokes circulation of tangential electric 1-cochains $(E_y, E_z)$ around the primal $x$-normal plaquette (face) at $(x, y, z)$, driving Faraday magnetic flux induction $-\partial_t B_x$.

### `yee3dCurlY` (Lines 15278–15279)

```lean
def yee3dCurlY (Ez Ex : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  (Ex x y (z + 1) - Ex x y z) - (Ez (x + 1) y z - Ez x y z)
```

**Mathematical Definition:**
$$(\nabla_{\mathrm{Yee}} \times E)_y(x,y,z) = \bigl(E_x(x, y, z+1) - E_x(x, y, z)\bigr) - \bigl(E_z(x+1, y, z) - E_z(x, y, z)\bigr)$$

**Physical Role:** Discrete Stokes circulation of tangential electric 1-cochains $(E_z, E_x)$ around the primal $y$-normal plaquette at $(x, y, z)$, driving Faraday magnetic flux induction $-\partial_t B_y$.

### `yee3dCurlZ` (Lines 15282–15283)

```lean
def yee3dCurlZ (Ex Ey : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  (Ey (x + 1) y z - Ey x y z) - (Ex x (y + 1) z - Ex x y z)
```

**Mathematical Definition:**
$$(\nabla_{\mathrm{Yee}} \times E)_z(x,y,z) = \bigl(E_y(x+1, y, z) - E_y(x, y, z)\bigr) - \bigl(E_x(x, y+1, z) - E_x(x, y, z)\bigr)$$

**Physical Role:** Discrete Stokes circulation of tangential electric 1-cochains $(E_x, E_y)$ around the primal $z$-normal plaquette at $(x, y, z)$, driving Faraday magnetic flux induction $-\partial_t B_z$.

### `yee3dDiv` (Lines 15286–15287)

```lean
def yee3dDiv (Bx By Bz : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  ((Bx (x + 1) y z - Bx x y z) + (By x (y + 1) z - By x y z)) + (Bz x y (z + 1) - Bz x y z)
```

**Mathematical Definition:**
$$(\nabla_{\mathrm{Yee}} \cdot B)(x,y,z) = \bigl(B_x(x+1,y,z) - B_x(x,y,z)\bigr) + \bigl(B_y(x,y+1,z) - B_y(x,y,z)\bigr) + \bigl(B_z(x,y,z+1) - B_z(x,y,z)\bigr)$$

**Physical Role:** Discrete Gauss coboundary operator summing outward magnetic 2-cochain face fluxes $(B_x, B_y, B_z)$ across the 6 faces of primal 3-cell (cube) $(x, y, z)$, measuring local magnetic monopole charge.

### `yee3dShiftX` (Lines 15411–15414)

```lean
def yee3dShiftX {α : Type u} (h_W0 : Nat → Nat → α) (H : Nat → Nat → Nat → α) :
    Nat → Nat → Nat → α
  | 0,     y, z => h_W0 y z
  | x + 1, y, z => H x y z
```

**Mathematical Definition:**
$$\mathrm{Shift}_x(h_{W0}, H)(x, y, z) = \begin{cases} h_{W0}(y, z) & \text{if } x = 0 \\ H(x - 1, y, z) & \text{if } x \ge 1 \end{cases}$$

**Physical Role:** Total pattern-matched backward index shift along $x$ over `Nat`, injecting the West-wall boundary tangential magnetic sheet $h_{W0}(y,z)$ at $x = 0$ and avoiding `Nat` truncated-subtraction hazards (`0 - 1 = 0`).

### `yee3dShiftY` (Lines 15418–15421)

```lean
def yee3dShiftY {α : Type u} (h_S0 : Nat → Nat → α) (H : Nat → Nat → Nat → α) :
    Nat → Nat → Nat → α
  | x, 0,     z => h_S0 x z
  | x, y + 1, z => H x y z
```

**Mathematical Definition:**
$$\mathrm{Shift}_y(h_{S0}, H)(x, y, z) = \begin{cases} h_{S0}(x, z) & \text{if } y = 0 \\ H(x, y - 1, z) & \text{if } y \ge 1 \end{cases}$$

**Physical Role:** Total pattern-matched backward index shift along $y$, injecting the South-wall boundary magnetic sheet $h_{S0}(x,z)$ at $y = 0$ and the interior dual field $H(x, y-1, z)$ for $y \ge 1$.

### `yee3dShiftZ` (Lines 15425–15428)

```lean
def yee3dShiftZ {α : Type u} (h_B0 : Nat → Nat → α) (H : Nat → Nat → Nat → α) :
    Nat → Nat → Nat → α
  | x, y, 0     => h_B0 x y
  | x, y, z + 1 => H x y z
```

**Mathematical Definition:**
$$\mathrm{Shift}_z(h_{B0}, H)(x, y, z) = \begin{cases} h_{B0}(x, y) & \text{if } z = 0 \\ H(x, y, z - 1) & \text{if } z \ge 1 \end{cases}$$

**Physical Role:** Total pattern-matched backward index shift along $z$, injecting the Bottom-wall boundary magnetic sheet $h_{B0}(x,y)$ at $z = 0$ and the interior dual field $H(x, y, z-1)$ for $z \ge 1$.

### `yee3dDualCurlX` (Lines 15431–15433)

```lean
def yee3dDualCurlX
    (Hz_S0 Hy_B0 : Nat → Nat → F) (Hy Hz : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  (Hz x y z - yee3dShiftY Hz_S0 Hz x y z) - (Hy x y z - yee3dShiftZ Hy_B0 Hy x y z)
```

**Mathematical Definition:**
$$(\nabla^*_{\mathrm{Yee}} \times H)_x(x,y,z) = \bigl(H_z(x,y,z) - \mathrm{Shift}_y(H_{z,S0}, H_z)(x,y,z)\bigr) - \bigl(H_y(x,y,z) - \mathrm{Shift}_z(H_{y,B0}, H_y)(x,y,z)\bigr)$$

**Physical Role:** Dual staggered Ampère circulation of magnetic 1-cochains $(H_y, H_z)$ around the dual $x$-face pierced by primal electric edge $E_x(x,y,z)$.

### `yee3dDualCurlY` (Lines 15436–15438)

```lean
def yee3dDualCurlY
    (Hx_B0 Hz_W0 : Nat → Nat → F) (Hz Hx : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  (Hx x y z - yee3dShiftZ Hx_B0 Hx x y z) - (Hz x y z - yee3dShiftX Hz_W0 Hz x y z)
```

**Mathematical Definition:**
$$(\nabla^*_{\mathrm{Yee}} \times H)_y(x,y,z) = \bigl(H_x(x,y,z) - \mathrm{Shift}_z(H_{x,B0}, H_x)(x,y,z)\bigr) - \bigl(H_z(x,y,z) - \mathrm{Shift}_x(H_{z,W0}, H_z)(x,y,z)\bigr)$$

**Physical Role:** Dual staggered Ampère circulation of magnetic 1-cochains $(H_z, H_x)$ around the dual $y$-face pierced by primal electric edge $E_y(x,y,z)$.

### `yee3dDualCurlZ` (Lines 15441–15443)

```lean
def yee3dDualCurlZ
    (Hy_W0 Hx_S0 : Nat → Nat → F) (Hx Hy : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  (Hy x y z - yee3dShiftX Hy_W0 Hy x y z) - (Hx x y z - yee3dShiftY Hx_S0 Hx x y z)
```

**Mathematical Definition:**
$$(\nabla^*_{\mathrm{Yee}} \times H)_z(x,y,z) = \bigl(H_y(x,y,z) - \mathrm{Shift}_x(H_{y,W0}, H_y)(x,y,z)\bigr) - \bigl(H_x(x,y,z) - \mathrm{Shift}_y(H_{x,S0}, H_x)(x,y,z)\bigr)$$

**Physical Role:** Dual staggered Ampère circulation of magnetic 1-cochains $(H_x, H_y)$ around the dual $z$-face pierced by primal electric edge $E_z(x,y,z)$.

### `yee3dDualDiv` (Lines 15446–15450)

```lean
def yee3dDualDiv
    (Jx_W0 Jy_S0 Jz_B0 : Nat → Nat → F) (Jx Jy Jz : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  ((Jx x y z - yee3dShiftX Jx_W0 Jx x y z) +
   (Jy x y z - yee3dShiftY Jy_S0 Jy x y z)) +
  (Jz x y z - yee3dShiftZ Jz_B0 Jz x y z)
```

**Mathematical Definition:**
$$(\nabla^*_{\mathrm{Yee}} \cdot J)(x,y,z) = \bigl(J_x - \mathrm{Shift}_x(J_{x,W0}, J_x)\bigr) + \bigl(J_y - \mathrm{Shift}_y(J_{y,S0}, J_y)\bigr) + \bigl(J_z - \mathrm{Shift}_z(J_{z,B0}, J_z)\bigr)$$

**Physical Role:** Dual staggered vertex divergence summing net electric flux $\Delta D$ or current $J$ leaving the dual control volume centered at primal vertex $(x, y, z)$, encoding Kirchhoff's Current Law (KCL) and Gauss's Electric Law on the 3D Yee lattice.

### `yee3dVoxelEnergy` (Lines 15657–15659)

```lean
def yee3dVoxelEnergy (Cx Cy Cz Lx Ly Lz Ex Ey Ez Hx Hy Hz : F) : F :=
  (((Cx * sq Ex) / 2 + (Cy * sq Ey) / 2) + (Cz * sq Ez) / 2) +
  (((Lx * sq Hx) / 2 + (Ly * sq Hy) / 2) + (Lz * sq Hz) / 2)
```

**Mathematical Definition:**
$$\mathcal{E}_{\mathrm{vox}} = \frac{C_x E_x^2 + C_y E_y^2 + C_z E_z^2}{2} + \frac{L_x H_x^2 + L_y H_y^2 + L_z H_z^2}{2}$$

**Physical Role:** Exact 6-field electromagnetic energy stored inside a single 3D staggered Yee voxel, combining 3 primal edge-capacitor dielectric energies and 3 dual face-inductor magnetic energies.

### `yee3dPoyntingX` (Lines 16035–16037)

```lean
def yee3dPoyntingX
    (Hy_W0 Hz_W0 : Nat → Nat → F) (Ey Ez Hy Hz : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  Ey x y z * yee3dShiftX Hz_W0 Hz x y z - Ez x y z * yee3dShiftX Hy_W0 Hy x y z
```

**Mathematical Definition:**
$$S_x(x,y,z) = E_y(x,y,z)\,\mathrm{Shift}_x(H_{z,W0}, H_z)(x,y,z) - E_z(x,y,z)\,\mathrm{Shift}_x(H_{y,W0}, H_y)(x,y,z)$$

**Physical Role:** Discrete $x$-normal Poynting vector flux $(E \times H)_x$ crossing the staggered $yz$-wall face at index $(x, y, z)$.

### `yee3dPoyntingY` (Lines 16040–16042)

```lean
def yee3dPoyntingY
    (Hz_S0 Hx_S0 : Nat → Nat → F) (Ez Ex Hz Hx : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  Ez x y z * yee3dShiftY Hx_S0 Hx x y z - Ex x y z * yee3dShiftY Hz_S0 Hz x y z
```

**Mathematical Definition:**
$$S_y(x,y,z) = E_z(x,y,z)\,\mathrm{Shift}_y(H_{x,S0}, H_x)(x,y,z) - E_x(x,y,z)\,\mathrm{Shift}_y(H_{z,S0}, H_z)(x,y,z)$$

**Physical Role:** Discrete $y$-normal Poynting vector flux $(E \times H)_y$ crossing the staggered $xz$-wall face at index $(x, y, z)$.

### `yee3dPoyntingZ` (Lines 16045–16047)

```lean
def yee3dPoyntingZ
    (Hx_B0 Hy_B0 : Nat → Nat → F) (Ex Ey Hx Hy : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  Ex x y z * yee3dShiftZ Hy_B0 Hy x y z - Ey x y z * yee3dShiftZ Hx_B0 Hx x y z
```

**Mathematical Definition:**
$$S_z(x,y,z) = E_x(x,y,z)\,\mathrm{Shift}_z(H_{y,B0}, H_y)(x,y,z) - E_y(x,y,z)\,\mathrm{Shift}_z(H_{x,B0}, H_x)(x,y,z)$$

**Physical Role:** Discrete $z$-normal Poynting vector flux $(E \times H)_z$ crossing the staggered $xy$-wall face at index $(x, y, z)$.

### `yee3dVolumeEnergy` (Lines 16050–16058)

```lean
def yee3dVolumeEnergy
    (Nx Ny Nz : Nat)
    (Cx Cy Cz Lx Ly Lz Ex Ey Ez Hx Hy Hz : Nat → Nat → Nat → F) : F :=
  finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
    yee3dVoxelEnergy
      (Cx ix.val iy.val iz.val) (Cy ix.val iy.val iz.val) (Cz ix.val iy.val iz.val)
      (Lx ix.val iy.val iz.val) (Ly ix.val iy.val iz.val) (Lz ix.val iy.val iz.val)
      (Ex ix.val iy.val iz.val) (Ey ix.val iy.val iz.val) (Ez ix.val iy.val iz.val)
      (Hx ix.val iy.val iz.val) (Hy ix.val iy.val iz.val) (Hz ix.val iy.val iz.val))))
```

**Mathematical Definition:**
$$\mathcal{E}_{\mathrm{vol}} = \sum_{x=0}^{N_x - 1} \sum_{y=0}^{N_y - 1} \sum_{z=0}^{N_z - 1} \mathcal{E}_{\mathrm{vox}}(x, y, z)$$

**Physical Role:** Total 6-field stored electromagnetic energy integrated via triple `finSum` across the entire $N_x \times N_y \times N_z$ inhomogeneous, anisotropic 3D Yee volume.

### `yee3dVolumeJouleHeat` (Lines 16061–16067)

```lean
def yee3dVolumeJouleHeat
    (Nx Ny Nz : Nat) (dt : F)
    (Gx Gy Gz Ex_bar Ey_bar Ez_bar : Nat → Nat → Nat → F) : F :=
  finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
    dt * ((Gx ix.val iy.val iz.val * sq (Ex_bar ix.val iy.val iz.val) +
           Gy ix.val iy.val iz.val * sq (Ey_bar ix.val iy.val iz.val)) +
          Gz ix.val iy.val iz.val * sq (Ez_bar ix.val iy.val iz.val)))))
```

**Mathematical Definition:**
$$Q_{\mathrm{Joule,3D}} = \sum_{x=0}^{N_x - 1} \sum_{y=0}^{N_y - 1} \sum_{z=0}^{N_z - 1} \Delta t \bigl(G_x \bar{E}_x^2 + G_y \bar{E}_y^2 + G_z \bar{E}_z^2\bigr)$$

**Physical Role:** Total 3D anisotropic bulk Ohmic Joule heat dissipated over $\Delta t$ across all $N_x \times N_y \times N_z$ voxels.

### `yee3dSixWallPoyntingFlux` (Lines 16072–16084)

```lean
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
```

**Mathematical Definition:**
$$\Phi_{\mathrm{6walls}} = \Delta t \sum_{y,z} \bigl(S_x(0,y,z) - S_x(N_x,y,z)\bigr) + \Delta t \sum_{x,z} \bigl(S_y(x,0,z) - S_y(x,N_y,z)\bigr) + \Delta t \sum_{x,y} \bigl(S_z(x,y,0) - S_z(x,y,N_z)\bigr)$$

**Physical Role:** Net inward electromagnetic Poynting wave energy entering across the 6 outer bounding walls of the $N_x \times N_y \times N_z$ box: West ($x=0$) minus East ($x=N_x$), South ($y=0$) minus North ($y=N_y$), and Bottom ($z=0$) minus Top ($z=N_z$).

### `yee3dVolumePortWork` (Lines 16087–16093)

```lean
def yee3dVolumePortWork
    (Nx Ny Nz : Nat) (dt : F)
    (Ex_bar Ey_bar Ez_bar Jx_port Jy_port Jz_port : Nat → Nat → Nat → F) : F :=
  finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
    dt * ((Ex_bar ix.val iy.val iz.val * Jx_port ix.val iy.val iz.val +
           Ey_bar ix.val iy.val iz.val * Jy_port ix.val iy.val iz.val) +
          Ez_bar ix.val iy.val iz.val * Jz_port ix.val iy.val iz.val))))
```

**Mathematical Definition:**
$$W_{\mathrm{port,3D}} = \sum_{x=0}^{N_x - 1} \sum_{y=0}^{N_y - 1} \sum_{z=0}^{N_z - 1} \Delta t \bigl(\bar{E}_x J_{x,\mathrm{port}} + \bar{E}_y J_{y,\mathrm{port}} + \bar{E}_z J_{z,\mathrm{port}}\bigr)$$

**Physical Role:** Total electrical port work injected into the 3D electromagnetic volume by embedded 3D antenna feeds, vias, or lumped circuit ports $J_{\mathrm{port}}$.

### `yee3dSixWallRadLoss` (Lines 16098–16120)

```lean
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
```

**Mathematical Definition:**
$$Q_{\mathrm{rad,3D}} = \Delta t \sum_{y,z} \Bigl(Y_W(\bar{E}_{y,0}^2 + \bar{E}_{z,0}^2) + Z_E(\bar{H}_{z,N_x}^2 + \bar{H}_{y,N_x}^2)\Bigr) + \Delta t \sum_{x,z} \Bigl(Y_S(\bar{E}_{z,0}^2 + \bar{E}_{x,0}^2) + Z_N(\bar{H}_{x,N_y}^2 + \bar{H}_{z,N_y}^2)\Bigr) + \Delta t \sum_{x,y} \Bigl(Y_B(\bar{E}_{x,0}^2 + \bar{E}_{y,0}^2) + Z_T(\bar{H}_{y,N_z}^2 + \bar{H}_{x,N_z}^2)\Bigr)$$

**Physical Role:** Total outgoing 3D electromagnetic radiation energy absorbed across all 6 Silver–Müller radiation boundary walls (parameterized by lower-wall wave admittances $Y_{\mathrm{rad}}$ and upper-wall wave impedances $Z_{\mathrm{rad}}$).

## Complete Theorem Catalog (39 Theorems — 100% Coverage)

### 1. `m27_add_left_comm` (Lines 15231–15232)

**Lean 4.15.0 Signature:**
```lean
theorem m27_add_left_comm (a b c : F) : a + (b + c) = b + (a + c)
```

**Mathematical Statement:**
$$\forall\, a, b, c \in F,\quad a + (b + c) = b + (a + c)$$

**How It Is Proved:** Reassociates via `← add_assoc a b c`, commutes $a + b = b + a$ via `add_comm`, and restores right association with `add_assoc b a c`.

**Physical & Engineering Implications:** Fundamental bubble-swap primitive used 32 times in `m27_rearrange_twelve` to permute the 12 3D curl-product terms into 3 face-normal Poynting pairs without external ring-solver tactics.

### 2. `m27_add_right_comm` (Lines 15235–15236)

**Lean 4.15.0 Signature:**
```lean
theorem m27_add_right_comm (a b c : F) : (a + b) + c = (a + c) + b
```

**Mathematical Statement:**
$$\forall\, a, b, c \in F,\quad (a + b) + c = (a + c) + b$$

**How It Is Proved:** Reassociates via `add_assoc a b c`, swaps $b + c = c + b$ via `add_comm`, and reassociates left via `← add_assoc a c b`.

**Physical & Engineering Implications:** Groups electric stored-energy differences $\Delta \mathcal{E}_E$ with Ohmic Joule dissipation $Q_{\mathrm{Joule}}$ before pairing with magnetic Faraday energy increments $\Delta \mathcal{E}_H$.

### 3. `m27_sub_sub_sub_comm` (Lines 15239–15248)

**Lean 4.15.0 Signature:**
```lean
theorem m27_sub_sub_sub_comm (a b c d : F) :
    (a - b) - (c - d) = (a - c) - (b - d)
```

**Mathematical Statement:**
$$\forall\, a, b, c, d \in F,\quad (a - b) - (c - d) = (a - c) - (b - d)$$

**How It Is Proved:** Rewrites differences as negated additions via `sub_eq_add_neg` and `neg_sub`, permutes the inner terms via `add_add_add_comm a (-b) (-c) d`, and folds back into differences.

**Physical & Engineering Implications:** **Discrete Schwarz Mixed-Partial Commutation Lemma** ($\partial_x \partial_y = \partial_y \partial_x$ on $\mathbb{N}^3$): ensures mixed 2D finite differences on adjacent cube faces commute identically, powering `div3D ∘ curl3D = 0`.

### 4. `m27_cyclic_three_sub_zero` (Lines 15251–15253)

**Lean 4.15.0 Signature:**
```lean
theorem m27_cyclic_three_sub_zero (A B C : F) :
    ((A - B) + (C - A)) + (B - C) = 0
```

**Mathematical Statement:**
$$\forall\, A, B, C \in F,\quad ((A - B) + (C - A)) + (B - C) = 0$$

**How It Is Proved:** Commutes $(A - B) + (C - A)$ to $(C - A) + (A - B)$, telescopes twice via `sub_add_sub_cancel`, and closes with `sub_self`.

**Physical & Engineering Implications:** Topological cycle-cancellation identity on the boundary of a 3-cube: once the 12 face-edge terms of $\nabla \cdot (\nabla \times E)$ are grouped into 3 mixed-difference pairs $(A - B)$, $(C - A)$, and $(B - C)$, their sum vanishes identically.

### 5. `m27_neg_sub_neg` (Lines 15256–15257)

**Lean 4.15.0 Signature:**
```lean
theorem m27_neg_sub_neg (a b : F) : (-a) - (-b) = -(a - b)
```

**Mathematical Statement:**
$$\forall\, a, b \in F,\quad (-a) - (-b) = -(a - b)$$

**How It Is Proved:** Expands via `sub_eq_add_neg (-a) (-b)` and `neg_neg b`, commutes $(-a) + b = b - a$, and flips sign via `neg_sub a b`.

**Physical & Engineering Implications:** Pulls the Faraday minus sign $-(\Delta t \cdot \nabla \times E)$ cleanly outside spatial finite differences when taking the 3D divergence of magnetic flux updates.

### 6. `m27_three_sub_decomp` (Lines 15260–15263)

**Lean 4.15.0 Signature:**
```lean
theorem m27_three_sub_decomp (a1 b1 c1 a0 b0 c0 : F) :
    ((a1 + b1) + c1) - ((a0 + b0) + c0) = ((a1 - a0) + (b1 - b0)) + (c1 - c0)
```

**Mathematical Statement:**
$$\forall\, a_1, b_1, c_1, a_0, b_0, c_0 \in F,\quad ((a_1 + b_1) + c_1) - ((a_0 + b_0) + c_0) = ((a_1 - a_0) + (b_1 - b_0)) + (c_1 - c_0)$$

**How It Is Proved:** Applies `← sub_add_sub_comm` twice in succession to distribute subtraction across 3-component vector sums.

**Physical & Engineering Implications:** Decomposes 3-axis field energy increments ($E_x, E_y, E_z$ and $H_x, H_y, H_z$) and 3D divergence differences into component-wise step differences.

### 7. `m27_three_add_pair` (Lines 15266–15269)

**Lean 4.15.0 Signature:**
```lean
theorem m27_three_add_pair (d1 d2 d3 q1 q2 q3 : F) :
    ((d1 + d2) + d3) + ((q1 + q2) + q3) = ((d1 + q1) + (d2 + q2)) + (d3 + q3)
```

**Mathematical Statement:**
$$\forall\, d_1, d_2, d_3, q_1, q_2, q_3 \in F,\quad ((d_1 + d_2) + d_3) + ((q_1 + q_2) + q_3) = ((d_1 + q_1) + (d_2 + q_2)) + (d_3 + q_3)$$

**How It Is Proved:** Applies `add_add_add_comm` at the outer 2+1 split and again at the inner 1+1 split.

**Physical & Engineering Implications:** Zips 3-component displacement increments $(\Delta D_x, \Delta D_y, \Delta D_z)$ with 3-component conduction currents $(\Delta t J_x, \Delta t J_y, \Delta t J_z)$ in 3D charge continuity and 3D voxel Poynting proofs.

### 8. `emergent_yee3d_div_curl_zero` (Lines 15294–15331)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_yee3d_div_curl_zero
    (Ex Ey Ez : Nat → Nat → Nat → F) (x y z : Nat) :
    yee3dDiv (yee3dCurlX Ey Ez) (yee3dCurlY Ez Ex) (yee3dCurlZ Ex Ey) x y z = 0
```

**Mathematical Statement:**
$$\forall\, E_x, E_y, E_z : \mathbb{N}^3 \to F,\; \forall\, x, y, z \in \mathbb{N},\quad \nabla_{\mathrm{Yee}} \cdot (\nabla_{\mathrm{Yee}} \times E)(x, y, z) = 0$$

**How It Is Proved:** Unfolds `yee3dDiv` and `yee3dCurlX/Y/Z` (12 lattice evaluations on the 12 edges of voxel cube $(x,y,z)$), applies discrete Schwarz commutation `m27_sub_sub_sub_comm` along $x$, $y$, and $z$ to rewrite the three face differences as $(d_{xy} E_z - d_{xz} E_y)$, $(d_{yz} E_x - d_{xy} E_z)$, and $(d_{xz} E_y - d_{yz} E_x)$, and cancels the 3-cycle via `m27_cyclic_three_sub_zero`.

**Physical & Engineering Implications:** **Exact 3D Primal De Rham Cochain Nilpotency ($d_2 \circ d_1 = 0$):** every edge of a 3D Yee cube is shared by two faces with opposite Stokes orientations, so discrete divergence of discrete curl vanishes to **zero machine/algebraic error** at every finite grid spacing—preventing spurious numerical magnetic monopoles in 3D FDTD/FIT solvers.

### 9. `m27_yee3dDiv_sub` (Lines 15334–15345)

**Lean 4.15.0 Signature:**
```lean
theorem m27_yee3dDiv_sub
    (Ax1 Ay1 Az1 Ax0 Ay0 Az0 : Nat → Nat → Nat → F) (x y z : Nat) :
    yee3dDiv Ax1 Ay1 Az1 x y z - yee3dDiv Ax0 Ay0 Az0 x y z =
      yee3dDiv
        (fun i j k => Ax1 i j k - Ax0 i j k)
        (fun i j k => Ay1 i j k - Ay0 i j k)
        (fun i j k => Az1 i j k - Az0 i j k) x y z
```

**Mathematical Statement:**
$$(\nabla_{\mathrm{Yee}} \cdot A^{(1)})(x,y,z) - (\nabla_{\mathrm{Yee}} \cdot A^{(0)})(x,y,z) = \bigl(\nabla_{\mathrm{Yee}} \cdot (A^{(1)} - A^{(0)})\bigr)(x,y,z)$$

**How It Is Proved:** Unfolds `yee3dDiv`, separates the $x, y, z$ axis differences via `m27_three_sub_decomp`, and swaps time-difference and space-difference order on each axis via `m27_sub_sub_sub_comm`.

**Physical & Engineering Implications:** Proves linearity of 3D primal divergence over time-step differences $B^{(1)} - B^{(0)}$, commuting $\Delta_t$ and $\nabla_{\mathrm{Yee}} \cdot$ without continuum differentiability assumptions.

### 10. `emergent_yee3d_magnetic_monopole_invariance` (Lines 15356–15382)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_yee3d_magnetic_monopole_invariance
    (dt : F)
    (Bx0 By0 Bz0 Bx1 By1 Bz1 Ex_bar Ey_bar Ez_bar : Nat → Nat → Nat → F)
    (h_faraday_x : ∀ x y z : Nat, Bx1 x y z - Bx0 x y z = -(dt * yee3dCurlX Ey_bar Ez_bar x y z))
    (h_faraday_y : ∀ x y z : Nat, By1 x y z - By0 x y z = -(dt * yee3dCurlY Ez_bar Ex_bar x y z))
    (h_faraday_z : ∀ x y z : Nat, Bz1 x y z - Bz0 x y z = -(dt * yee3dCurlZ Ex_bar Ey_bar x y z))
    (x y z : Nat) :
    yee3dDiv Bx1 By1 Bz1 x y z = yee3dDiv Bx0 By0 Bz0 x y z ∧
    (yee3dDiv Bx0 By0 Bz0 x y z = 0 → yee3dDiv Bx1 By1 Bz1 x y z = 0)
```

**Mathematical Statement:**
$$\bigl(\forall\, x,y,z,\; B^{(1)} - B^{(0)} = -\Delta t \, (\nabla_{\mathrm{Yee}} \times \bar{E})\bigr) \implies (\nabla_{\mathrm{Yee}} \cdot B^{(1)})(x,y,z) = (\nabla_{\mathrm{Yee}} \cdot B^{(0)})(x,y,z) \;\land\; \bigl(\nabla_{\mathrm{Yee}} \cdot B^{(0)} = 0 \implies \nabla_{\mathrm{Yee}} \cdot B^{(1)} = 0\bigr)$$

**How It Is Proved:** Applies `m27_yee3dDiv_sub`, substitutes the 3D discrete Faraday updates on all 6 faces of cube $(x,y,z)$, factors $-\Delta t$ out via `m27_neg_sub_neg` and `mul_sub`/`mul_add`, and annihilates $\nabla_{\mathrm{Yee}} \cdot (\nabla_{\mathrm{Yee}} \times \bar{E}) = 0$ via `emergent_yee3d_div_curl_zero`.

**Physical & Engineering Implications:** Proves **Gauss's Magnetic Law ($\nabla \cdot B = 0$) as an exact dynamical invariant** of Faraday's law rather than an independent constraint—holding identically even inside arbitrary inhomogeneous, anisotropic, saturating, or hysteretic ferromagnetic 3D materials!

### 11. `emergent_yee3d_monopole_trajectory_invariance` (Lines 15388–15407)

**Lean 4.15.0 Signature:**
```lean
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
    yee3dDiv (Bx K) (By K) (Bz K) x y z = yee3dDiv (Bx 0) (By 0) (Bz 0) x y z
```

**Mathematical Statement:**
$$\forall\, K \in \mathbb{N},\quad \bigl(\nabla_{\mathrm{Yee}} \cdot B^{(K)}\bigr)(x,y,z) = \bigl(\nabla_{\mathrm{Yee}} \cdot B^{(0)}\bigr)(x,y,z)$$

**How It Is Proved:** Inducts on step count `K : Nat`: the base case `K = 0` holds by `rfl`, and the inductive step chains `emergent_yee3d_magnetic_monopole_invariance` at variable step size `dt k` with the inductive hypothesis via `.trans`.

**Physical & Engineering Implications:** Guarantees zero long-time secular drift of $\nabla \cdot B$ across arbitrarily many adaptive-time-step 3D full-wave steps $K$, eliminating any need for hyperbolic/elliptic divergence cleaning in Yee-staggered solvers.

### 12. `emergent_yee3d_dual_div_curl_zero` (Lines 15455–15520)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_yee3d_dual_div_curl_zero
    (Jx_W0 Jy_S0 Jz_B0 Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0 : Nat → Nat → F)
    (Hx Hy Hz : Nat → Nat → Nat → F) (x y z : Nat) :
    yee3dDualDiv Jx_W0 Jy_S0 Jz_B0
      (yee3dDualCurlX Hz_S0 Hy_B0 Hy Hz)
      (yee3dDualCurlY Hx_B0 Hz_W0 Hz Hx)
      (yee3dDualCurlZ Hy_W0 Hx_S0 Hx Hy)
      (x + 1) (y + 1) (z + 1) = 0
```

**Mathematical Statement:**
$$\forall\, x, y, z \in \mathbb{N},\quad \bigl(\nabla^*_{\mathrm{Yee}} \cdot (\nabla^*_{\mathrm{Yee}} \times H)\bigr)(x+1, y+1, z+1) = 0$$

**How It Is Proved:** Evaluates `yee3dDualDiv` of `(yee3dDualCurlX, yee3dDualCurlY, yee3dDualCurlZ)` at interior primal vertex $(x+1, y+1, z+1)$ where `yee3dShiftX/Y/Z` reduce definitionally to interior dual cells, groups mixed differences $(d_{xy} H_z, d_{xz} H_y, d_{yz} H_x)$ via `m27_sub_sub_sub_comm`, and closes with `m27_cyclic_three_sub_zero`.

**Physical & Engineering Implications:** **Exact 3D Dual De Rham Cochain Nilpotency ($d^*_2 \circ d^*_1 = 0$):** proves that the dual staggered curl-divergence complex around every primal vertex is also an exact cochain complex, forming the topological foundation for 3D electric charge conservation.

### 13. `emergent_yee3d_charge_continuity` (Lines 15526–15574)

**Lean 4.15.0 Signature:**
```lean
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
      dt * yee3dDualDiv Jx_W0 Jy_S0 Jz_B0 Jx Jy Jz (x + 1) (y + 1) (z + 1) = 0
```

**Mathematical Statement:**
$$\bigl(\Delta D + \Delta t \, J = \Delta t \, (\nabla^*_{\mathrm{Yee}} \times H)\bigr) \land \bigl(\Delta \rho = \nabla^*_{\mathrm{Yee}} \cdot \Delta D\bigr) \implies \Delta \rho(x+1,y+1,z+1) + \Delta t \, (\nabla^*_{\mathrm{Yee}} \cdot J)(x+1,y+1,z+1) = 0$$

**How It Is Proved:** Substitutes $\Delta \rho = \nabla^*_{\mathrm{Yee}} \cdot \Delta D$, zips $\Delta D + \Delta t J$ component-by-component across the 6 dual faces via `m27_three_add_pair` and `sub_add_sub_comm`, replaces each sum with $\Delta t (\nabla^*_{\mathrm{Yee}} \times H)$ via the 3D Ampère-Maxwell equations, and annihilates $\nabla^*_{\mathrm{Yee}} \cdot (\nabla^*_{\mathrm{Yee}} \times H) = 0$ via `emergent_yee3d_dual_div_curl_zero`.

**Physical & Engineering Implications:** Derives **exact 3D local discrete charge conservation ($\partial_t \rho + \nabla \cdot J = 0$, i.e., 3D KCL)** directly from Ampère–Maxwell and Gauss's electric law at every primal lattice vertex, guaranteeing seamless charge consistency when coupling lumped SPICE/MNA circuit vias into 3D full-wave grids.

### 14. `m27_aspect_cancel` (Lines 15579–15589)

**Lean 4.15.0 Signature:**
```lean
theorem m27_aspect_cancel {a b : F} (c : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((a * c) / b) * ((c * b) / a) = sq c
```

**Mathematical Statement:**
$$a \neq 0 \land b \neq 0 \implies \left(\frac{a c}{b}\right)\left(\frac{c b}{a}\right) = c^2$$

**How It Is Proved:** Rewrites divisions via `div_eq_mul_inv`, regroups $(a \cdot b^{-1})(a^{-1} \cdot b)(c \cdot c)$ via `mul_mul_mul_comm`, and cancels $a \cdot a^{-1} = 1$ and $b^{-1} \cdot b = 1$ via `mul_inv_cancel` and `inv_mul_cancel`.

**Physical & Engineering Implications:** Algebraic heart of 3D rectangular-mesh metric cancellation: transverse cell dimensions $\Delta x$ and $\Delta y$ cancel out of the longitudinal $L C$ product along $z$.

### 15. `yee3d_cubic_cell_weber_kohlrausch_scaling` (Lines 15600–15627)

**Lean 4.15.0 Signature:**
```lean
theorem yee3d_cubic_cell_weber_kohlrausch_scaling
    {mu0 eps dx dy dz : F}
    (h_mu0 : (0 : F) < mu0) (h_eps : (0 : F) < eps)
    (h_dx : (0 : F) < dx) (h_dy : (0 : F) < dy) (h_dz : (0 : F) < dz) :
    let Cx
```

**Mathematical Statement:**
$$\mu_0, \varepsilon, \Delta x, \Delta y, \Delta z > 0 \implies \text{for } C_x = \varepsilon\frac{\Delta y \Delta z}{\Delta x},\; L_y = \mu_0\frac{\Delta z \Delta x}{\Delta y}:\quad C_x > 0 \land L_y > 0 \land C_x L_y = \mu_0 \varepsilon (\Delta z)^2 > 0 \land \frac{L_y}{C_x} > 0$$

**How It Is Proved:** Proves strict positivity of $C_x$ and $L_y$ via `OrderedField.mul_pos` and `div_pos`, commutes $\varepsilon$ and $\mu_0$ via `mul_mul_mul_comm`, and cancels the transverse aspect ratios $(\Delta y / \Delta x)(\Delta x / \Delta y) = 1$ via `m27_aspect_cancel`.

**Physical & Engineering Implications:** **3D Weber–Kohlrausch Speed-of-Light Scaling:** proves that on an arbitrary non-cubic stretched 3D Yee grid ($\Delta x \neq \Delta y \neq \Delta z$), the per-cell $LC$ transit time squared along $\Delta z$ equals $\mu_0 \varepsilon (\Delta z)^2 = (\Delta z / c)^2$, completely independent of transverse aspect ratio $\Delta x / \Delta y$!

### 16. `yee3d_six_component_lc_pos_and_isotropy` (Lines 15632–15651)

**Lean 4.15.0 Signature:**
```lean
theorem yee3d_six_component_lc_pos_and_isotropy
    {mu0 eps dx dy dz : F}
    (h_mu0 : (0 : F) < mu0) (h_eps : (0 : F) < eps)
    (h_dx : (0 : F) < dx) (h_dy : (0 : F) < dy) (h_dz : (0 : F) < dz) :
    let Cx
```

**Mathematical Statement:**
$$\mu_0, \varepsilon, \Delta x, \Delta y, \Delta z > 0 \implies (C_x, C_y, C_z, L_x, L_y, L_z > 0) \;\land\; \bigl(C_x L_y = \mu_0 \varepsilon \Delta z^2 \land C_y L_z = \mu_0 \varepsilon \Delta x^2 \land C_z L_x = \mu_0 \varepsilon \Delta y^2\bigr)$$

**How It Is Proved:** Instantiates `yee3d_cubic_cell_weber_kohlrausch_scaling` three times under cyclic permutation of $(\Delta x, \Delta y, \Delta z)$ and assembles the 6 positivity witnesses and 3 isotropic propagation-speed identities.

**Physical & Engineering Implications:** Certifies positive-definiteness of the 6-component 3D Yee reactive energy norm $\mathcal{E}_{\mathrm{vox}}$ and exact 3-axis speed-of-light isotropy $c = 1/\sqrt{\mu_0 \varepsilon}$ on arbitrary orthogonal graded 3D meshes.

### 17. `m27_faraday_axis_step` (Lines 15662–15685)

**Lean 4.15.0 Signature:**
```lean
theorem m27_faraday_axis_step
    (L dt H0 H1 H_bar Ea Ea_up Eb Eb_up : F)
    (h_mid : H_bar = (H0 + H1) / (1 + 1))
    (h_faraday : L * (H1 - H0) = -(dt * ((Ea_up - Ea) - (Eb_up - Eb)))) :
    (L * sq H1) / 2 - (L * sq H0) / 2 =
      dt * ((Ea * H_bar - Ea_up * H_bar) + (Eb_up * H_bar - Eb * H_bar))
```

**Mathematical Statement:**
$$\bar{H} = \frac{H_0 + H_1}{2} \land L(H_1 - H_0) = -\Delta t\bigl((E_{a,\mathrm{up}} - E_a) - (E_{b,\mathrm{up}} - E_b)\bigr) \implies \frac{L H_1^2}{2} - \frac{L H_0^2}{2} = \Delta t\bigl((E_a \bar{H} - E_{a,\mathrm{up}} \bar{H}) + (E_{b,\mathrm{up}} \bar{H} - E_b \bar{H})\bigr)$$

**How It Is Proved:** Applies `midpoint_quadratic_diff L H1 H0`, substitutes the Implicit-Midpoint Faraday update, flips the negated circulation via `neg_sub`, and distributes multiplication by $\bar{H}$.

**Physical & Engineering Implications:** Proves exact symplectic (zero numerical damping) magnetic stored-energy update along a single magnetic axis under Implicit-Midpoint time integration.

### 18. `m27_ampere_axis_step` (Lines 15688–15725)

**Lean 4.15.0 Signature:**
```lean
theorem m27_ampere_axis_step
    (C G dt E0 E1 E_bar Ha Ha_dn Hb Hb_dn J_port : F)
    (h_mid : E_bar = (E0 + E1) / (1 + 1))
    (h_ampere : C * (E1 - E0) = dt * (((Ha - Ha_dn) - (Hb - Hb_dn)) + J_port - G * E_bar)) :
    ((C * sq E1) / 2 - (C * sq E0) / 2) + dt * (G * sq E_bar) =
      dt * ((E_bar * Ha - E_bar * Ha_dn) + (E_bar * Hb_dn - E_bar * Hb)) +
        dt * (E_bar * J_port)
```

**Mathematical Statement:**
$$\bar{E} = \frac{E_0 + E_1}{2} \land C(E_1 - E_0) = \Delta t\bigl(((H_a - H_{a,\mathrm{dn}}) - (H_b - H_{b,\mathrm{dn}})) + J_{\mathrm{port}} - G \bar{E}\bigr) \implies \left(\frac{C E_1^2}{2} - \frac{C E_0^2}{2}\right) + \Delta t G \bar{E}^2 = \Delta t\bigl((\bar{E} H_a - \bar{E} H_{a,\mathrm{dn}}) + (\bar{E} H_{b,\mathrm{dn}} - \bar{E} H_b)\bigr) + \Delta t (\bar{E} J_{\mathrm{port}})$$

**How It Is Proved:** Applies `midpoint_quadratic_diff C E1 E0`, substitutes the Implicit-Midpoint Ampère–Maxwell + Ohm + port update, expands products with $\bar{E}$, and moves $-\Delta t G \bar{E}^2$ to the left-hand side via `sub_add_cancel`.

**Physical & Engineering Implications:** Proves exact single-axis electric stored-energy plus Joule dissipation balance, cleanly isolating the 4 dual-curl $\bar{E} \bar{H}$ products and local port work $\Delta t \bar{E} J_{\mathrm{port}}$.

### 19. `m27_face_poynting_pair` (Lines 15728–15735)

**Lean 4.15.0 Signature:**
```lean
theorem m27_face_poynting_pair (a m b c n d : F) :
    ((a - m) + (m - b)) + ((n - c) + (d - n)) = (a - c) - (b - d)
```

**Mathematical Statement:**
$$\forall\, a, m, b, c, n, d \in F,\quad ((a - m) + (m - b)) + ((n - c) + (d - n)) = (a - c) - (b - d)$$

**How It Is Proved:** Telescopes the interior voxel products $\mp m$ and $\pm n$ via `sub_add_sub_cancel`, then regroups $(a - b) - (c - d) = (a - c) - (b - d)$ via `m27_sub_sub_sub_comm`.

**Physical & Engineering Implications:** **Discrete Vector Calculus Identity $\nabla \cdot (E \times H) = H \cdot (\nabla \times E) - E \cdot (\nabla \times H)$ on a Single Axis:** cancels the interior self-cross terms $m = \bar{E}_y \bar{H}_z$ and $n = \bar{E}_z \bar{H}_y$ inside a voxel, leaving pure opposite-wall Poynting flux difference $S_W - S_E$!

### 20. `m27_rearrange_twelve` (Lines 15739–15776)

**Lean 4.15.0 Signature:**
```lean
theorem m27_rearrange_twelve (a1 a2 a3 a4 a5 a6 f1 f2 f3 f4 f5 f6 : F) :
    (((a1 + a2) + (a3 + a4)) + (a5 + a6)) + (((f1 + f2) + (f3 + f4)) + (f5 + f6)) =
      (((a4 + f5) + (a5 + f4)) + ((a6 + f1) + (a1 + f6))) + ((a2 + f3) + (a3 + f2))
```

**Mathematical Statement:**
$$(((a_1 + a_2) + (a_3 + a_4)) + (a_5 + a_6)) + (((f_1 + f_2) + (f_3 + f_4)) + (f_5 + f_6)) = (((a_4 + f_5) + (a_5 + f_4)) + ((a_6 + f_1) + (a_1 + f_6))) + ((a_2 + f_3) + (a_3 + f_2))$$

**How It Is Proved:** Normalizes associativity with `simp only [add_assoc]` and executes an explicit 34-step sequence of `m27_add_left_comm` and `add_comm` swaps.

**Physical & Engineering Implications:** Re-routes the 6 Ampère curl products $(a_1 \dots a_6)$ and 6 Faraday curl products $(f_1 \dots f_6)$ from field-component order ($E_x, E_y, E_z, H_x, H_y, H_z$) into spatial face-normal order ($x$-faces, $y$-faces, $z$-faces).

### 21. `emergent_yee3d_voxel_poynting_step` (Lines 15792–15919)

**Lean 4.15.0 Signature:**
```lean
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
    let E_vox_0
```

**Mathematical Statement:**
$$(\mathcal{E}_{\mathrm{vox}}^{(1)} - \mathcal{E}_{\mathrm{vox}}^{(0)}) + \Delta t(G_x \bar{E}_x^2 + G_y \bar{E}_y^2 + G_z \bar{E}_z^2) = \Delta t\bigl((S_{x,W} - S_{x,E}) + (S_{y,S} - S_{y,N}) + (S_{z,B} - S_{z,T})\bigr) + \Delta t(\bar{E} \cdot J_{\mathrm{port}})$$

**How It Is Proved:** Combines 3 applications of `m27_faraday_axis_step` ($H_x, H_y, H_z$) and 3 applications of `m27_ampere_axis_step` ($E_x, E_y, E_z$), regroups all 12 curl-product terms via `m27_rearrange_twelve`, and cancels all 6 interior $\bar{E} \times \bar{H}$ products via three calls to `m27_face_poynting_pair`.

**Physical & Engineering Implications:** **Single-Voxel 3D Discrete Poynting Theorem:** proves that Implicit-Midpoint staggered Maxwell dynamics conserve 6-field electromagnetic energy locally to **zero time-discretization and zero space-discretization error** at every finite $\Delta t, \Delta x, \Delta y, \Delta z$.

### 22. `m27_finSum3_congr` (Lines 15924–15929)

**Lean 4.15.0 Signature:**
```lean
theorem m27_finSum3_congr {Nx Ny Nz : Nat}
    {f g : Fin Nx → Fin Ny → Fin Nz → F}
    (h : ∀ ix iy iz, f ix iy iz = g ix iy iz) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz))) =
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => g ix iy iz)))
```

**Mathematical Statement:**
$$\bigl(\forall\, i_x, i_y, i_z,\; f(i_x,i_y,i_z) = g(i_x,i_y,i_z)\bigr) \implies \sum_{i_x=0}^{N_x-1}\sum_{i_y=0}^{N_y-1}\sum_{i_z=0}^{N_z-1} f = \sum_{i_x=0}^{N_x-1}\sum_{i_y=0}^{N_y-1}\sum_{i_z=0}^{N_z-1} g$$

**How It Is Proved:** Nests three applications of 1D `finSum_congr` across `Fin Nx`, `Fin Ny`, and `Fin Nz`.

**Physical & Engineering Implications:** Lifts pointwise voxel identities (such as `emergent_yee3d_voxel_poynting_step`) directly to 3D volume integrals over $N_x \times N_y \times N_z$.

### 23. `m27_finSum3_zero` (Lines 15932–15939)

**Lean 4.15.0 Signature:**
```lean
theorem m27_finSum3_zero (Nx Ny Nz : Nat) :
    finSum Nx (fun (_ : Fin Nx) => finSum Ny (fun (_ : Fin Ny) => finSum Nz (fun (_ : Fin Nz) => (0 : F)))) = 0
```

**Mathematical Statement:**
$$\sum_{i_x=0}^{N_x-1}\sum_{i_y=0}^{N_y-1}\sum_{i_z=0}^{N_z-1} (0 : F) = 0$$

**How It Is Proved:** Collapses the inner `Nz`, middle `Ny`, and outer `Nx` sums sequentially using `finSum_zero` and `finSum_congr`.

**Physical & Engineering Implications:** Proves identically zero 3D volume Joule dissipation $Q_{\mathrm{Joule,3D}} = 0$ in lossless ($G_x = G_y = G_z = 0$) 3D cavities and waveguides.

### 24. `m27_finSum3_add` (Lines 15942–15956)

**Lean 4.15.0 Signature:**
```lean
theorem m27_finSum3_add (Nx Ny Nz : Nat) (f g : Fin Nx → Fin Ny → Fin Nz → F) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz + g ix iy iz))) =
      finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz))) +
      finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => g ix iy iz)))
```

**Mathematical Statement:**
$$\sum_{i_x, i_y, i_z} \bigl(f(i_x,i_y,i_z) + g(i_x,i_y,i_z)\bigr) = \sum_{i_x, i_y, i_z} f + \sum_{i_x, i_y, i_z} g$$

**How It Is Proved:** Applies 1D `finSum_add` successively from the innermost $z$-sum through the $y$-sum to the outermost $x$-sum.

**Physical & Engineering Implications:** Splits 3D volume integrals of voxel energy + Joule heat and 3-axis Poynting flux divergences + port work into separate macroscopic volume terms.

### 25. `m27_finSum3_sub` (Lines 15959–15973)

**Lean 4.15.0 Signature:**
```lean
theorem m27_finSum3_sub (Nx Ny Nz : Nat) (f g : Fin Nx → Fin Ny → Fin Nz → F) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz - g ix iy iz))) =
      finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz))) -
      finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => g ix iy iz)))
```

**Mathematical Statement:**
$$\sum_{i_x, i_y, i_z} \bigl(f(i_x,i_y,i_z) - g(i_x,i_y,i_z)\bigr) = \sum_{i_x, i_y, i_z} f - \sum_{i_x, i_y, i_z} g$$

**How It Is Proved:** Applies 1D `finSum_sub` successively across $z$, $y$, and $x$.

**Physical & Engineering Implications:** Converts the sum of per-voxel energy changes $\sum (\mathcal{E}_{\mathrm{vox}}^{(1)} - \mathcal{E}_{\mathrm{vox}}^{(0)})$ into the macroscopic 3D volume energy increment $\mathcal{E}_{\mathrm{vol}}^{(1)} - \mathcal{E}_{\mathrm{vol}}^{(0)}$.

### 26. `m27_finSum3_nonneg` (Lines 15976–15981)

**Lean 4.15.0 Signature:**
```lean
theorem m27_finSum3_nonneg (Nx Ny Nz : Nat) (f : Fin Nx → Fin Ny → Fin Nz → F)
    (hf : ∀ ix iy iz, (0 : F) ≤ f ix iy iz) :
    (0 : F) ≤ finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz)))
```

**Mathematical Statement:**
$$\bigl(\forall\, i_x, i_y, i_z,\; 0 \le f(i_x,i_y,i_z)\bigr) \implies 0 \le \sum_{i_x=0}^{N_x-1}\sum_{i_y=0}^{N_y-1}\sum_{i_z=0}^{N_z-1} f(i_x,i_y,i_z)$$

**How It Is Proved:** Nests three applications of 1D `finSum_nonneg` across `Nx`, `Ny`, and `Nz`.

**Physical & Engineering Implications:** Certifies global Lyapunov positive-semidefiniteness of 3D stored field energy $\mathcal{E}_{\mathrm{vol}} \ge 0$ and 3D Ohmic dissipation $Q_{\mathrm{Joule,3D}} \ge 0$.

### 27. `m27_finSum3_telescope_z` (Lines 15984–15997)

**Lean 4.15.0 Signature:**
```lean
theorem m27_finSum3_telescope_z (Nx Ny Nz : Nat) (dt : F) (Sz : Nat → Nat → Nat → F) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
      dt * (Sz ix.val iy.val iz.val - Sz ix.val iy.val (iz.val + 1))))) =
    finSum Nx (fun ix => finSum Ny (fun iy =>
      dt * (Sz ix.val iy.val 0 - Sz ix.val iy.val Nz)))
```

**Mathematical Statement:**
$$\sum_{x=0}^{N_x-1}\sum_{y=0}^{N_y-1}\sum_{z=0}^{N_z-1} \Delta t\bigl(S_z(x,y,z) - S_z(x,y,z+1)\bigr) = \sum_{x=0}^{N_x-1}\sum_{y=0}^{N_y-1} \Delta t\bigl(S_z(x,y,0) - S_z(x,y,N_z)\bigr)$$

**How It Is Proved:** Factors $\Delta t$ out of the innermost `finSum Nz` via `(mul_finSum Nz dt _).symm` and telescopes the 1D $z$-column directly via `yee2d_finSum_telescope Nz`.

**Physical & Engineering Implications:** Cancels all $N_x N_y (N_z - 1)$ horizontal interior $xy$-faces between vertically stacked voxels, leaving only the Bottom ($z = 0$) and Top ($z = N_z$) outer boundary walls.

### 28. `m27_finSum3_telescope_y` (Lines 16000–16014)

**Lean 4.15.0 Signature:**
```lean
theorem m27_finSum3_telescope_y (Nx Ny Nz : Nat) (dt : F) (Sy : Nat → Nat → Nat → F) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
      dt * (Sy ix.val iy.val iz.val - Sy ix.val (iy.val + 1) iz.val)))) =
    finSum Nx (fun ix => finSum Nz (fun iz =>
      dt * (Sy ix.val 0 iz.val - Sy ix.val Ny iz.val)))
```

**Mathematical Statement:**
$$\sum_{x=0}^{N_x-1}\sum_{y=0}^{N_y-1}\sum_{z=0}^{N_z-1} \Delta t\bigl(S_y(x,y,z) - S_y(x,y+1,z)\bigr) = \sum_{x=0}^{N_x-1}\sum_{z=0}^{N_z-1} \Delta t\bigl(S_y(x,0,z) - S_y(x,N_y,z)\bigr)$$

**How It Is Proved:** Applies discrete Fubini commutation `finSum_comm Ny Nz` inside the outer `Nx` sum to bring `Ny` innermost, then factors $\Delta t$ and telescopes via `yee2d_finSum_telescope Ny`.

**Physical & Engineering Implications:** Cancels all $N_x (N_y - 1) N_z$ interior $xz$-faces along $y$, leaving only the South ($y = 0$) and North ($y = N_y$) outer boundary walls.

### 29. `m27_finSum3_telescope_x` (Lines 16017–16032)

**Lean 4.15.0 Signature:**
```lean
theorem m27_finSum3_telescope_x (Nx Ny Nz : Nat) (dt : F) (Sx : Nat → Nat → Nat → F) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
      dt * (Sx ix.val iy.val iz.val - Sx (ix.val + 1) iy.val iz.val)))) =
    finSum Ny (fun iy => finSum Nz (fun iz =>
      dt * (Sx 0 iy.val iz.val - Sx Nx iy.val iz.val)))
```

**Mathematical Statement:**
$$\sum_{x=0}^{N_x-1}\sum_{y=0}^{N_y-1}\sum_{z=0}^{N_z-1} \Delta t\bigl(S_x(x,y,z) - S_x(x+1,y,z)\bigr) = \sum_{y=0}^{N_y-1}\sum_{z=0}^{N_z-1} \Delta t\bigl(S_x(0,y,z) - S_x(N_x,y,z)\bigr)$$

**How It Is Proved:** Applies two discrete Fubini swaps (`finSum_comm Nx Ny` followed by `finSum_comm Nx Nz`) to move `Nx` to the innermost sum, then factors $\Delta t$ and telescopes via `yee2d_finSum_telescope Nx`.

**Physical & Engineering Implications:** Cancels all $(N_x - 1) N_y N_z$ interior $yz$-faces along $x$, leaving only the West ($x = 0$) and East ($x = N_x$) outer boundary walls.

### 30. `emergent_yee3d_volume_poynting_balance` (Lines 16130–16279)

**Lean 4.15.0 Signature:**
```lean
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
    let E_vol_0
```

**Mathematical Statement:**
$$\bigl(\mathcal{E}_{\mathrm{vol}}^{(1)} - \mathcal{E}_{\mathrm{vol}}^{(0)}\bigr) + Q_{\mathrm{Joule,3D}} = \Phi_{\mathrm{6walls}} + W_{\mathrm{port,3D}}$$

**How It Is Proved:** Applies `emergent_yee3d_voxel_poynting_step` at every `(ix, iy, iz) : Fin Nx × Fin Ny × Fin Nz`, sums across the 3D grid via `m27_finSum3_congr`, splits volume sums via `m27_finSum3_add` and `m27_finSum3_sub`, and collapses all three spatial flux-divergence sums onto the 6 outer walls via `m27_finSum3_telescope_x`, `m27_finSum3_telescope_y`, and `m27_finSum3_telescope_z`.

**Physical & Engineering Implications:** **The Full 6-Field $N_x \times N_y \times N_z$ 3D Gauss–Ostrogradsky–Poynting Theorem:** proves exact discrete 3D electromagnetic energy conservation over arbitrary inhomogeneous, anisotropic, conductive 3D domains of any finite grid size $N_x \times N_y \times N_z$, where every shared interior face cancels by Newton–Leibniz/Gauss telescoping.

### 31. `m27_silver_muller_wall_pair` (Lines 16286–16306)

**Lean 4.15.0 Signature:**
```lean
theorem m27_silver_muller_wall_pair (dt yW zE e1 e2 h1 h2 : F) :
    dt * ((e1 * (-(yW * e1)) - e2 * (yW * e2)) -
          ((zE * h1) * h1 - (-(zE * h2)) * h2)) =
      -(dt * (yW * (sq e1 + sq e2) + zE * (sq h1 + sq h2)))
```

**Mathematical Statement:**
$$\Delta t \Bigl(\bigl(e_1(-y_W e_1) - e_2(y_W e_2)\bigr) - \bigl((z_E h_1)h_1 - (-z_E h_2)h_2\bigr)\Bigr) = -\Delta t\Bigl(y_W(e_1^2 + e_2^2) + z_E(h_1^2 + h_2^2)\Bigr)$$

**How It Is Proved:** Unfolds `sq`, simplifies each tangential cross-product $e_1(-y_W e_1) = -y_W e_1^2$, $-e_2(y_W e_2) = -y_W e_2^2$, $(z_E h_1)h_1 = z_E h_1^2$, and $-(-z_E h_2)h_2 = +z_E h_2^2$, and factors $-\Delta t$.

**Physical & Engineering Implications:** Shows why right-handed outward wave-impedance matching ($H_{\mathrm{tan}} = Y_{\mathrm{rad}}(\hat{n}_{\mathrm{out}} \times E_{\mathrm{tan}})$ on lower walls and $E_{\mathrm{tan}} = Z_{\mathrm{rad}}(H_{\mathrm{tan}} \times \hat{n}_{\mathrm{out}})$ on upper walls) turns inward Poynting flux $S_{\mathrm{low}} - S_{\mathrm{high}}$ into a strictly negative sum-of-squares radiative sink.

### 32. `emergent_yee3d_radiation_damped_volume_balance` (Lines 16317–16556)

**Lean 4.15.0 Signature:**
```lean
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
    let E_vol_0
```

**Mathematical Statement:**
$$\Phi_{\mathrm{6walls}} = -Q_{\mathrm{rad,3D}} \;\land\; 0 \le Q_{\mathrm{rad,3D}} \;\land\; (\mathcal{E}_{\mathrm{vol}}^{(1)} - \mathcal{E}_{\mathrm{vol}}^{(0)}) + Q_{\mathrm{Joule,3D}} = -Q_{\mathrm{rad,3D}} + W_{\mathrm{port,3D}} \;\land\; (\mathcal{E}_{\mathrm{vol}}^{(1)} - \mathcal{E}_{\mathrm{vol}}^{(0)}) + Q_{\mathrm{Joule,3D}} + Q_{\mathrm{rad,3D}} = W_{\mathrm{port,3D}}$$

**How It Is Proved:** Substitutes the 6-wall Silver–Müller boundary conditions (`h_bc_W/E/S/N/B/T`) into `yee3dSixWallPoyntingFlux`, applies `m27_silver_muller_wall_pair` across all three opposite-wall pairs ($EW$, $NS$, $BT$) to prove $\Phi_{\mathrm{6walls}} = -Q_{\mathrm{rad,3D}}$, establishes $0 \le Q_{\mathrm{rad,3D}}$ via `finSum_nonneg` and `sq_nonneg`, and combines with `emergent_yee3d_volume_poynting_balance`.

**Physical & Engineering Implications:** Proves unconditional **3D open-boundary full-wave passivity**: terminating a 3D Yee volume in passive Silver–Müller absorbing radiation boundaries ($Y_{\mathrm{rad}}, Z_{\mathrm{rad}} \ge 0$) guarantees non-negative radiative energy escape $Q_{\mathrm{rad,3D}} \ge 0$ with zero artificial boundary energy generation.

### 33. `emergent_yee3d_volume_energy_and_joule_nonneg` (Lines 16562–16599)

**Lean 4.15.0 Signature:**
```lean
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
    (0 : F) ≤ yee3dVolumeJouleHeat Nx Ny Nz dt Gx Gy Gz Ex_bar Ey_bar Ez_bar
```

**Mathematical Statement:**
$$\Delta t \ge 0 \land (C_{x,y,z}, L_{x,y,z} \ge 0) \land (G_{x,y,z} \ge 0) \implies 0 \le \mathcal{E}_{\mathrm{vol}} \;\land\; 0 \le Q_{\mathrm{Joule,3D}}$$

**How It Is Proved:** Proves $(m u^2)/2 \ge 0$ for $m \ge 0$ using `sq_nonneg` and `inv_pos two_pos`, then applies `m27_finSum3_nonneg` across all $N_x \times N_y \times N_z$ voxels for both `yee3dVolumeEnergy` and `yee3dVolumeJouleHeat`.

**Physical & Engineering Implications:** Certifies that the 6-field 3D Yee energy functional $\mathcal{E}_{\mathrm{vol}}$ is a true non-negative Lyapunov storage function over any passive inhomogeneous anisotropic 3D medium.

### 34. `emergent_yee3d_passive_radiative_decay` (Lines 16606–16626)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_yee3d_passive_radiative_decay
    {E_vol_0 E_vol_1 Q_joule3D Q_rad3D : F}
    (h_bal : (E_vol_1 - E_vol_0) + Q_joule3D + Q_rad3D = 0)
    (h_joule_nn : (0 : F) ≤ Q_joule3D)
    (h_rad_nn : (0 : F) ≤ Q_rad3D) :
    E_vol_1 + (Q_joule3D + Q_rad3D) = E_vol_0 ∧
    E_vol_1 ≤ E_vol_0
```

**Mathematical Statement:**
$$(\mathcal{E}_{\mathrm{vol}}^{(1)} - \mathcal{E}_{\mathrm{vol}}^{(0)}) + Q_{\mathrm{Joule,3D}} + Q_{\mathrm{rad,3D}} = 0 \land Q_{\mathrm{Joule,3D}} \ge 0 \land Q_{\mathrm{rad,3D}} \ge 0 \implies \mathcal{E}_{\mathrm{vol}}^{(1)} + (Q_{\mathrm{Joule,3D}} + Q_{\mathrm{rad,3D}}) = \mathcal{E}_{\mathrm{vol}}^{(0)} \;\land\; \mathcal{E}_{\mathrm{vol}}^{(1)} \le \mathcal{E}_{\mathrm{vol}}^{(0)}$$

**How It Is Proved:** Reassociates the zero-port energy balance to $\mathcal{E}_{\mathrm{vol}}^{(0)} - \mathcal{E}_{\mathrm{vol}}^{(1)} = Q_{\mathrm{Joule,3D}} + Q_{\mathrm{rad,3D}}$ via `eq_neg_of_add_eq_zero` and `neg_sub`, and applies `add_nonneg` + `hyst_sub_nonneg_iff.mp`.

**Physical & Engineering Implications:** Proves unconditional **Lyapunov stability** ($\mathcal{E}_{\mathrm{vol}}^{(1)} \le \mathcal{E}_{\mathrm{vol}}^{(0)}$) of Implicit-Midpoint 3D FDTD at *arbitrary* Courant numbers (no CFL blow-up!), reducing to exact symplectic energy conservation $\mathcal{E}_{\mathrm{vol}}^{(1)} = \mathcal{E}_{\mathrm{vol}}^{(0)}$ inside lossless PEC/PMC 3D cavities ($Q_{\mathrm{Joule,3D}} = Q_{\mathrm{rad,3D}} = 0$).

### 35. `emergent_yee3d_six_wall_radiation_strict_pos` (Lines 16633–16719)

**Lean 4.15.0 Signature:**
```lean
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
        Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
```

**Mathematical Statement:**
$$\Delta t > 0 \land Y_{\mathrm{rad},W}(y_0, z_0) > 0 \land \bar{E}_y(0, y_0, z_0) \neq 0 \implies 0 < Q_{\mathrm{rad,3D}}$$

**How It Is Proved:** Applies `finSum_pos_of_pos_at` twice (at `y0 : Fin Ny` and `z0 : Fin Nz`) on the West-East wall sum using `sq_pos_of_ne_zero h_Ey_ne` and `OrderedField.mul_pos`, and combines with non-negativity of the remaining North-South and Bottom-Top wall sums via `add_pos_of_pos_of_nonneg`.

**Physical & Engineering Implications:** Certifies strict radiative energy loss ($Q_{\mathrm{rad,3D}} > 0$) whenever a non-zero tangential electromagnetic wave front strikes an active radiation boundary patch—guaranteeing strict far-field damping even in completely lossless ($G = 0$) free space.

### 36. `emergent_yee3d_finSum3_ite_eq` (Lines 16722–16797)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_yee3d_finSum3_ite_eq
    (Nx Ny Nz : Nat) (x0 : Fin Nx) (y0 : Fin Ny) (z0 : Fin Nz)
    (g : Fin Nx → Fin Ny → Fin Nz → F) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
      if x0 = ix ∧ y0 = iy ∧ z0 = iz then g ix iy iz else 0))) =
      g x0 y0 z0
```

**Mathematical Statement:**
$$\sum_{i_x=0}^{N_x-1}\sum_{i_y=0}^{N_y-1}\sum_{i_z=0}^{N_z-1} \bigl(\text{if } x_0 = i_x \land y_0 = i_y \land z_0 = i_z \text{ then } g(i_x,i_y,i_z) \text{ else } 0\bigr) = g(x_0, y_0, z_0)$$

**How It Is Proved:** Collapses the 3D Kronecker delta constructively in three dimensional stages (`h_plane` over `Fin Nz`, `h_line` over `Fin Ny`, and final collapse over `Fin Nx`) using `Decidable` equality on `Fin` (`inferInstance`) and 1D `finSum_ite_eq` / `finSum_zero`, with zero `Classical.choice`.

**Physical & Engineering Implications:** Discrete 3D Dirac-delta sifting theorem: enables exact embedding of localized 1D SPICE/MNA circuit vias, bondwires, and dipole feeds at specific 3D voxel coordinates $(x_0, y_0, z_0)$ inside an $N_x \times N_y \times N_z$ full-wave domain.

### 37. `emergent_yee3d_two_port_work_collapse` (Lines 16801–16844)

**Lean 4.15.0 Signature:**
```lean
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
      dt * (Ez_bar x1.val y1.val z1.val * i_C1) + dt * (Ez_bar x2.val y2.val z2.val * i_C2)
```

**Mathematical Statement:**
$$J_x = 0 \land J_y = 0 \land J_z = i_{C1}\delta_{(x_1,y_1,z_1)} + i_{C2}\delta_{(x_2,y_2,z_2)} \implies W_{\mathrm{port,3D}} = \Delta t\bigl(\bar{E}_z(x_1,y_1,z_1)\,i_{C1}\bigr) + \Delta t\bigl(\bar{E}_z(x_2,y_2,z_2)\,i_{C2}\bigr)$$

**How It Is Proved:** Eliminates the zero $x$ and $y$ current components, distributes $\Delta t \bar{E}_z$ across the two Kronecker delta indicator terms via `mul_ite_zero`, splits the volume sum via `m27_finSum3_add`, and collapses each 3D delta sum via `emergent_yee3d_finSum3_ite_eq`.

**Physical & Engineering Implications:** Bridges 3D distributed continuum-like port work $\iiint E \cdot J_{\mathrm{port}}\,dV$ and lumped 2-port circuit terminal work $\Delta t (v_1 i_1 + v_2 i_2)$ across arbitrary distinct or coincident 3D via coordinates.

### 38. `emergent_yee3d_radiation_damped_two_cap_accounting` (Lines 16856–17010)

**Lean 4.15.0 Signature:**
```lean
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
    let E_C1_0
```

**Mathematical Statement:**
$$G_{x,y,z} = 0 \implies \bigl(\mathcal{E}_{C1}^{(1)} + \mathcal{E}_{C2}^{(1)} + \mathcal{E}_{\mathrm{vol}}^{(1)}\bigr) + Q_{\mathrm{rad,3D}} = \mathcal{E}_{C1}^{(0)} + \mathcal{E}_{C2}^{(0)} + \mathcal{E}_{\mathrm{vol}}^{(0)} \;\land\; 0 \le Q_{\mathrm{rad,3D}} \;\land\; \mathcal{E}_{C1}^{(1)} + \mathcal{E}_{C2}^{(1)} + \mathcal{E}_{\mathrm{vol}}^{(1)} \le \mathcal{E}_{C1}^{(0)} + \mathcal{E}_{C2}^{(0)} + \mathcal{E}_{\mathrm{vol}}^{(0)}$$

**How It Is Proved:** Combines `emergent_yee3d_radiation_damped_volume_balance` with `m27_finSum3_zero` (vanishing bulk Joule heat $G_{x,y,z}=0$), collapses 3D port work to the two $z$-directed capacitor vias via `emergent_yee3d_two_port_work_collapse`, cancels the via exchange power $\Delta t(v_{C1} i_{C1} + v_{C2} i_{C2})$ identically against the two lumped capacitor midpoint updates `midpoint_quadratic_diff`, and concludes via `emergent_yee3d_passive_radiative_decay`.

**Physical & Engineering Implications:** **3D Full-Wave Maxwell Resolution of the Superconducting ($R = 0$) Two-Capacitor Paradox:** when two lumped capacitors discharge into each other across a zero-resistance 3D structure in open space, the 'missing' $\frac{1}{2} C_{\mathrm{eff}} (\Delta V)^2$ electrostatic energy is neither lost nor paradoxical—it converts conservatively into 3D $(E, H)$ wave energy $\mathcal{E}_{\mathrm{vol}}$ and radiates away across the 6 Silver–Müller far-field walls ($Q_{\mathrm{rad,3D}} \ge 0$).

### 39. `emergent_yee3d_trajectory_conservation` (Lines 17016–17024)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_yee3d_trajectory_conservation
    (K : Nat) (E_vol Q_joule3D Q_rad3D W_port3D : Nat → F)
    (h_step : ∀ k : Nat, (E_vol (k + 1) - E_vol k) + Q_joule3D k + Q_rad3D k = W_port3D k) :
    (E_vol K - E_vol 0) + cumTrajectorySum (fun k => Q_joule3D k + Q_rad3D k) K =
      cumTrajectorySum W_port3D K
```

**Mathematical Statement:**
$$\forall\, K \in \mathbb{N},\quad \bigl(\mathcal{E}_{\mathrm{vol}}(K) - \mathcal{E}_{\mathrm{vol}}(0)\bigr) + \sum_{k=0}^{K-1}\bigl(Q_{\mathrm{Joule,3D}}(k) + Q_{\mathrm{rad,3D}}(k)\bigr) = \sum_{k=0}^{K-1} W_{\mathrm{port,3D}}(k)$$

**How It Is Proved:** Reduces multi-step 3D volume conservation across `K` variable time steps directly to the universal telescoping simulator theorem `simulator_trajectory_conservation` with combined step dissipation `fun k => Q_joule3D k + Q_rad3D k`.

**Physical & Engineering Implications:** Certifies exact global energy accounting over arbitrary multi-step transient 3D full-wave + lumped-circuit co-simulations, guaranteeing zero cumulative energy drift over millions of time steps.