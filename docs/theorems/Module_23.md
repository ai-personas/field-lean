# Module 23: Complete Electro-Thermo-Magnetic & 2D Radiative Network Conservation, Passive Decay, & Network Clausius Second Law

## Visual Proof & Implication Series (Module 23)

### 1. Labeled Educational Infographic — Gouy-Stodola Exergy Destruction, 3D Maxwell-Yee Exact Sequence & Batteries/Hall Circulators (Modules 21–36)
![Module 23 Educational Infographic](../../graphics/infographic_11_exergy_3d_yee_circulator_m21_m36.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 23 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m23.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 23 Physical Architecture Plate](../../graphics/m21_28_third_law_thermal_barrier.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_23_Complete_Electro_Thermo_Magnetic_2D_Radiative_Ne.lean`](../../lean/modules/Module_23_Complete_Electro_Thermo_Magnetic_2D_Radiative_Ne.lean) (1,155 lines, **21 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source File:** [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines `7684–8838`)  
**Lean Section:** `CompleteElectroThermoMagneticNetworkModule`  
**Declarations:** `1` structure, `16` definitions (`def`), `21` theorems (`0` `private theorem`s) — **38 total declarations (100% documented)**

![Maxwell Yee Grid Lattice](../../graphics/fig_02_maxwell_yee_cochain_lattice.jpg)

## Intuitive Visual Walkthrough

Module 23 synthesizes the grand electrodynamic network (Module 20), coupled electro-thermal calorimetry & Curie magnetothermal physics (Module 21), and 2D Maxwell-Yee spatial electromagnetic wave radiation (Module 22) into a single closed multi-physics system: `CompleteElectroThermoMagneticStep`.

Follow how energy and entropy move through a real electronic board in Module 23:
1. **3-Pin MOSFET Fubini Projection & Six-Channel Self-Heating**: Every branch $e \in \operatorname{Fin} E$ carries its own thermal heat capacity $C_{\text{th}}(e)$ and logarithmic-mean temperature $T_{\ln}(e)$. Three-pin MOSFETs (`gatePin`, `drainPin`, `srcPin`) project onto their drain-source channel edges via Fubini summation swap (`cetm_mosfet_three_pin_fubini_projection`), depositing channel heat alongside PTC/NTC thermo-resistor Joule heat, Shockley diode heat, Barkhausen hysteresis heat, Bertotti eddy/excess core heat, and Chua-Strukov memristor heat into $Q_{\text{elec\_diss}}(e) \ge 0$.
2. **Exact Cross-Subsystem First-Law Cancellation**: In the electromagnetic + 2D Yee subsystem (`cetm_electromagnetic_subsystem_balance`), $Q_{\text{TotalElecDiss}}$ and Curie magnetocaloric work $Q_{\text{Magnetocaloric}}$ appear as outgoing energy sinks. In the phonon thermal subsystem (`cetm_thermal_calorimetry_balance`), those exact same quantities appear as incoming heat/spin-exchange sources! When added together in **Theorem 23.1** (`complete_electrothermomagnetic_conservation`), all six internal dissipation channels and $Q_{\text{Magnetocaloric}}$ **cancel identically**, leaving $\Delta(E_{\text{EM}} + U_{\text{Thermal}}) + Q_{\text{AmbientSink}} + Q_{\text{Rad2D}} = W_{\text{Source}}$.
3. **Network Clausius Second Law & Gouy–Stodola Exergy Decay**: Across all $E$ thermal nodes (including active magnetocaloric spin-lattice exchange), total Clausius entropy production $\sigma_{\text{Clausius}} \ge 0$ emerges algebraically without a single Second-Law axiom (**Theorem 23.3**). Even better, multiplying $\sigma_{\text{Clausius}}$ by $T_{\text{amb}}$ and combining it with the First Law cancels $Q_{\text{AmbientSink}}$ identically, proving **Theorem 23.4 (`cetm_gouy_stodola_availability_decay`)**: $\Delta E_{\text{tot}} - T_{\text{amb}}\,\Delta S = -T_{\text{amb}}\,\sigma_{\text{Clausius}} - Q_{\text{Rad2D}} \le 0$ unconditionally—even when cold sub-ambient nodes absorb heat from the room!

```mermaid
flowchart TD
    EM["Electromagnetic + 2D Yee Subsystem (dE_EM + Q_TotalElecDiss + Q_Magnetocaloric + Q_Rad2D = W_Source)"] --> FIRST["Theorem 23.1: Complete First-Law Conservation (All 6 Dissipation Channels & Q_mc Cancel Identically: d(E_EM + U_Th) + Q_Sink + Q_Rad2D = W_Source)"]
    TH["Thermal Phonon Calorimetry Subsystem ((dU_Th - Q_Magnetocaloric) + Q_Sink = Q_TotalElecDiss)"] --> FIRST
    TH --> CLAUS["Node Clausius-Fourier Identity (dS_node + Q_sink_node/T_amb = Q_diss/T_ln + dt*G_th*(T_ln - T_amb)^2 / (T_ln*T_amb))"]
    DISS["Pointwise Node Passivity (0 <= Q_elec_diss(e) across PTC/NTC, Diode, Barkhausen, Bertotti, 3-Pin MOSFET, Memristor)"] --> CLAUS
    CLAUS --> SECOND["Theorem 23.3: Network & Magnetocaloric Clausius Second Law (0 <= sigma_Clausius; Strict 0 < sigma_Clausius when active)"]
    FIRST --> GOUY["Theorem 23.4: Emergent Gouy-Stodola Exergy / Availability Decay (dE_tot - T_amb * dS = -(T_amb * sigma_Clausius + Q_Rad2D) <= 0 for ALL T_ln > 0)"]
    SECOND --> GOUY
```

## Structures & Definitions Reference

### `cetmThermoResPTC` (`def`, Lines `7702–7703`)

```lean
def cetmThermoResPTC (R_0 alpha_ptc dT_pos : F) : F :=
  R_0 * (1 + alpha_ptc * dT_pos)
```

**Mathematical Formulation:**
$$R_{\text{ptc}}(R_0, \alpha_{\text{ptc}}, \Delta T_+) = R_0 (1 + \alpha_{\text{ptc}} \, \Delta T_+)$$

**Physical Role:** Concrete linear Matthiessen metallic positive-temperature-coefficient (PTC) branch thermo-resistance ($R_0 > 0, \alpha_{\text{ptc}} \ge 0, \Delta T_+ \ge 0$).

### `cetmThermoResNTC` (`def`, Lines `7715–7716`)

```lean
def cetmThermoResNTC (R_0 beta_ntc dT_pos : F) : F :=
  R_0 / (1 + beta_ntc * dT_pos)
```

**Mathematical Formulation:**
$$R_{\text{ntc}}(R_0, \beta_{\text{ntc}}, \Delta T_+) = \frac{R_0}{1 + \beta_{\text{ntc}} \, \Delta T_+}$$

**Physical Role:** Concrete rational semiconductor negative-temperature-coefficient (NTC) branch thermo-resistance ($R_0 > 0, \beta_{\text{ntc}} \ge 0, \Delta T_+ \ge 0$).

### `cetmYee2DPerimeterRad` (`def`, Lines `7780–7782`)

```lean
def cetmYee2DPerimeterRad {N_perim : Nat}
    (dt : F) (G_rad v_perim : Fin N_perim → F) : F :=
  dt * finSum N_perim (fun p => G_rad p * sq (v_perim p))
```

**Mathematical Formulation:**
$$Q_{\text{rad2d}} = \Delta t \sum_{p=0}^{N_{\text{perim}} - 1} G_{\text{rad}}(p)\, v_{\text{perim}}(p)^2$$

**Physical Role:** Aggregated 2D Maxwell-Yee Silver–Müller outgoing perimeter wave energy radiated across $N_{\text{perim}}$ open boundary facets.

### `CompleteElectroThermoMagneticStep` (`structure`, Lines `7897–8033`)

```lean
structure CompleteElectroThermoMagneticStep {V E T M N_yee : Nat} (G : CircuitGraph V E) where
  dt             : F
  -- (1) Nonlinear / linear capacitive electric storage:
  q_C            : Fin E → (F → F)
  U_C            : Fin E → (F → F)
  v_bar          : Fin E → (F → F → F)
  -- (2) Linear, saturating, Barkhausen hysteretic, & Curie magnetothermal magnetic storage:
  Phi_L          : Fin E → (F → F → F → F)
  U_L            : Fin E → (F → F → F → F)
  q_hyst_step    : Fin E → F
  q_mc           : Fin E → F
  -- Multi-winding saturating transformers (T coupled 2-port cores):
  priEdge        : Fin T → Fin E
  secEdge        : Fin T → Fin E
  Phi_tx1        : Fin T → (F → F → F)
  Phi_tx2        : Fin T → (F → F → F)
  U_tx           : Fin T → (F → F → F)
  -- (3) ThermoResistor (R_th e > 0), ShockleyDiode, Bertotti, 3-pin MOSFETs, & Memristors:
  R_th           : Fin E → F
  i_D            : Fin E → (F → F)
  G_eddy         : Fin E → F
  i_exc          : Fin E → (F → F)
  gatePin        : Fin M → Fin V
  dsEdge         : Fin M → Fin E
  F_ch           : Fin M → (F → F)
  R_mem_bar      : Fin E → (F → F → F)
  -- (4) 2D Maxwell-Yee radiative plane storage & perimeter wave radiation:
  uYee_0         : Fin N_yee → F
  uYee_1         : Fin N_yee → F
  Q_rad2d        : F
  -- (5) Coupled local thermal nodes (calorimetry + logarithmic-mean Fourier sink to T_amb):
  C_th           : Fin E → F
  G_th           : Fin E → F
  T_amb          : F
  T_0            : Fin E → F
  T_1            : Fin E → F
  T_ln           : Fin E → F
  Q_elec_diss    : Fin E → F
  -- Electrical endpoint states (step 0 and step 1):
  vC_0           : Fin E → F
  vC_1           : Fin E → F
  iL_0           : Fin E → F
  iL_1           : Fin E → F
  z_0            : Fin E → F
  z_1            : Fin E → F
  iTx1_0         : Fin T → F
  iTx1_1         : Fin T → F
  iTx2_0         : Fin T → F
  iTx2_1         : Fin T → F
  qM_0           : Fin E → F
  qM_1           : Fin E → F
  -- Step nodal potentials & branch/port currents:
  phi_bar        : Fin V → F
  iC_bar         : Fin E → F
  iR_bar         : Fin E → F
  iD_bar         : Fin E → F
  iL_bar         : Fin E → F
  vL_bar         : Fin E → F
  iEddy_bar      : Fin E → F
  iExc_bar       : Fin E → F
  iTx1_bar       : Fin T → F
  iTx2_bar       : Fin T → F
  vTx1_bar       : Fin T → F
  vTx2_bar       : Fin T → F
  iTx_bar        : Fin E → F
  vG_bar         : Fin M → F
  vD_bar         : Fin M → F
  vS_bar         : Fin M → F
  vDS_bar        : Fin M → F
  iDS_bar        : Fin M → F
  iMos_bar       : Fin E → F
  vM_bar         : Fin E → F
  iM_bar         : Fin E → F
  iYee_bar       : Fin E → F
  iS_bar         : Fin E → F
  i_bar          : Fin E → F
  -- Purely local constitutive, Faraday, Poynting, incidence, & thermal calorimetry equations:
  h_cap_law      : ∀ e : Fin E, NonlinearCapLaw (q_C e) (U_C e) (v_bar e)
  h_vbar_pot     : ∀ e : Fin E, v_bar e (vC_0 e) (vC_1 e) = coboundary G phi_bar e
  h_cap_step     : ∀ e : Fin E, q_C e (vC_1 e) - q_C e (vC_0 e) = dt * iC_bar e
  h_ind_work     : ∀ e : Fin E,
    iL_bar e * (Phi_L e (iL_1 e) (z_1 e) (T_1 e) - Phi_L e (iL_0 e) (z_0 e) (T_0 e)) =
      ((U_L e (iL_1 e) (z_1 e) (T_1 e) - U_L e (iL_0 e) (z_0 e) (T_0 e)) + q_hyst_step e) + q_mc e
  h_ind_step     : ∀ e : Fin E,
    Phi_L e (iL_1 e) (z_1 e) (T_1 e) - Phi_L e (iL_0 e) (z_0 e) (T_0 e) = dt * vL_bar e
  h_eddy_bar     : ∀ e : Fin E, iEddy_bar e = G_eddy e * vL_bar e
  h_exc_bar      : ∀ e : Fin E, iExc_bar e = i_exc e (vL_bar e)
  h_ind_pot      : ∀ e : Fin E,
    vL_bar e = coboundary G phi_bar e ∨ (vL_bar e = 0 ∧ iL_bar e = 0 ∧ iExc_bar e = 0)
  h_iTx_edge     : ∀ e : Fin E,
    iTx_bar e = finSum T (fun t =>
      (if e = priEdge t then iTx1_bar t else 0) +
      (if e = secEdge t then iTx2_bar t else 0))
  h_vTx1_pot     : ∀ t : Fin T, vTx1_bar t = coboundary G phi_bar (priEdge t)
  h_vTx2_pot     : ∀ t : Fin T, vTx2_bar t = coboundary G phi_bar (secEdge t)
  h_tx1_step     : ∀ t : Fin T,
    Phi_tx1 t (iTx1_1 t) (iTx2_1 t) - Phi_tx1 t (iTx1_0 t) (iTx2_0 t) = dt * vTx1_bar t
  h_tx2_step     : ∀ t : Fin T,
    Phi_tx2 t (iTx1_1 t) (iTx2_1 t) - Phi_tx2 t (iTx1_0 t) (iTx2_0 t) = dt * vTx2_bar t
  h_tx_grad      : ∀ t : Fin T,
    iTx1_bar t * (Phi_tx1 t (iTx1_1 t) (iTx2_1 t) - Phi_tx1 t (iTx1_0 t) (iTx2_0 t)) +
    iTx2_bar t * (Phi_tx2 t (iTx1_1 t) (iTx2_1 t) - Phi_tx2 t (iTx1_0 t) (iTx2_0 t)) =
      U_tx t (iTx1_1 t) (iTx2_1 t) - U_tx t (iTx1_0 t) (iTx2_0 t)
  h_R_th_pos     : ∀ e : Fin E, (0 : F) < R_th e
  h_thermo_res   : ∀ e : Fin E, coboundary G phi_bar e = R_th e * iR_bar e ∨ iR_bar e = 0
  h_diode_bar    : ∀ e : Fin E, iD_bar e = i_D e (coboundary G phi_bar e)
  h_vG_pin       : ∀ m : Fin M, vG_bar m = phi_bar (gatePin m)
  h_vD_pin       : ∀ m : Fin M, vD_bar m = phi_bar (G.src (dsEdge m))
  h_vS_pin       : ∀ m : Fin M, vS_bar m = phi_bar (G.dst (dsEdge m))
  h_vDS_def      : ∀ m : Fin M, vDS_bar m = vD_bar m - vS_bar m
  h_mos_ids      : ∀ m : Fin M,
    iDS_bar m = F_ch m (vG_bar m - vS_bar m) - F_ch m (vG_bar m - vD_bar m)
  h_iMos_edge    : ∀ e : Fin E,
    iMos_bar e = finSum M (fun m => if e = dsEdge m then iDS_bar m else 0)
  h_mem_pot      : ∀ e : Fin E, vM_bar e = coboundary G phi_bar e
  h_mem_step     : ∀ e : Fin E, qM_1 e - qM_0 e = dt * iM_bar e
  h_mem_power    : ∀ e : Fin E,
    vM_bar e * iM_bar e = R_mem_bar e (qM_0 e) (qM_1 e) * sq (iM_bar e)
  h_yee2d_poynting :
    (finSum N_yee uYee_1 - finSum N_yee uYee_0) + Q_rad2d =
      dt * finSum E (fun e => coboundary G phi_bar e * iYee_bar e)
  h_rad2d_nonneg : (0 : F) ≤ Q_rad2d
  h_elec_diss_def : ∀ e : Fin E,
    Q_elec_diss e =
      ((((dt * (R_th e * sq (iR_bar e)) +
          dt * (coboundary G phi_bar e * i_D e (coboundary G phi_bar e))) +
         q_hyst_step e) +
        dt * (G_eddy e * sq (vL_bar e) + vL_bar e * i_exc e (vL_bar e))) +
       dt * finSum M (fun m => if e = dsEdge m then vDS_bar m * iDS_bar m else 0)) +
      dt * (R_mem_bar e (qM_0 e) (qM_1 e) * sq (iM_bar e))
  h_thermal_balance : ∀ e : Fin E,
    C_th e * (T_1 e - T_0 e) - q_mc e + dt * (G_th e * (T_ln e - T_amb)) = Q_elec_diss e
  h_channel_sum  : ∀ e : Fin E,
    i_bar e =
      ((((((((iC_bar e + iR_bar e) + iD_bar e) + iL_bar e) +
           (iEddy_bar e + iExc_bar e)) + iTx_bar e) + iMos_bar e) + iM_bar e) + iYee_bar e) - iS_bar e
  h_continuity   : ∀ w : Fin V, divergence G i_bar w = 0
```

**Mathematical Formulation:**
$$
\begin{aligned}
(\operatorname{div}_G \bar{i})(w) &= 0 \quad \forall w \in \operatorname{Fin} V, \\
C_{\text{th}}(e)\bigl(T_1(e) - T_0(e)\bigr) - q_{\text{mc}}(e) + \Delta t \, G_{\text{th}}(e)\bigl(T_{\ln}(e) - T_{\text{amb}}\bigr) &= Q_{\text{elec\_diss}}(e) \quad \forall e \in \operatorname{Fin} E, \\
\Bigl(\sum_{c=0}^{N_{\text{yee}}-1} u_{\text{Yee},1}(c) - \sum_{c=0}^{N_{\text{yee}}-1} u_{\text{Yee},0}(c)\Bigr) + Q_{\text{rad2d}} &= \Delta t \sum_{e=0}^{E-1} (\delta_G \bar{\phi})(e)\,\bar{i}_{\text{Yee}}(e)
\end{aligned}
$$

**Physical Role:** Master step record over `G : CircuitGraph V E` coupling: (1) nonlinear/linear capacitive storage `U_C`, (2) Curie-Barkhausen-saturating inductors `U_L(i_L, z, T)` with reversible magnetocaloric exchange `q_mc` and `T` multi-winding saturating transformers `U_tx`, (3) PTC/NTC `ThermoResistor` branches (`R_th > 0`), Shockley diodes `i_D`, Bertotti eddy/excess losses (`G_eddy`, `i_exc`), `M` 3-pin insulated-gate MOSFETs (`gatePin`, `dsEdge`, `F_ch`), and Chua-Strukov memristors `R_mem_bar`, (4) `N_yee` 2D Maxwell-Yee radiative cavity cells with perimeter radiation `Q_rad2d ≥ 0`, and (5) `E` local calorimetric thermal nodes exchanging heat with ambient bath `T_amb` at logarithmic-mean temperatures `T_ln`—with zero assumed global First-Law or Second-Law axioms.

### `cetmStoredEM` (`def`, Lines `8039–8049`)

```lean
def cetmStoredEM {E T N_yee : Nat}
    (U_C : Fin E → (F → F))
    (U_L : Fin E → (F → F → F → F))
    (U_tx : Fin T → (F → F → F))
    (vC iL z T_node : Fin E → F)
    (iTx1 iTx2 : Fin T → F)
    (uYee : Fin N_yee → F) : F :=
  ((finSum E (fun e => U_C e (vC e)) +
    finSum E (fun e => U_L e (iL e) (z e) (T_node e))) +
   finSum T (fun t => U_tx t (iTx1 t) (iTx2 t))) +
  finSum N_yee uYee
```

**Mathematical Formulation:**
$$E_{\text{EM}} = \sum_{e=0}^{E-1} U_{C,e}\bigl(v_C(e)\bigr) + \sum_{e=0}^{E-1} U_{L,e}\bigl(i_L(e), z(e), T(e)\bigr) + \sum_{t=0}^{T-1} U_{\text{tx},t}\bigl(i_{\text{Tx}1}(t), i_{\text{Tx}2}(t)\bigr) + \sum_{c=0}^{N_{\text{yee}}-1} u_{\text{Yee}}(c)$$

**Physical Role:** Total reversible electromagnetic wave and lumped storage energy across capacitors, Curie-hysteretic inductors, saturating multi-winding transformers, and 2D Maxwell-Yee plane cells.

### `cetmStoredThermal` (`def`, Lines `8053–8054`)

```lean
def cetmStoredThermal {E : Nat} (C_th T_node : Fin E → F) : F :=
  finSum E (fun e => C_th e * T_node e)
```

**Mathematical Formulation:**
$$U_{\text{Thermal}} = \sum_{e=0}^{E-1} C_{\text{th}}(e)\, T(e)$$

**Physical Role:** Total internal calorimetric phonon thermal energy across all $E$ local component thermal nodes.

### `cetmStepJoule` (`def`, Lines `8056–8058`)

```lean
def cetmStepJoule {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.R_th e * sq (S.iR_bar e))
```

**Mathematical Formulation:**
$$Q_{\text{Joule}}(S) = \Delta t \sum_{e=0}^{E-1} R_{\text{th}}(e)\,\bar{i}_R(e)^2$$

**Physical Role:** Network PTC/NTC thermo-resistive Joule heat generated during step $\Delta t$.

### `cetmStepDiodeDiss` (`def`, Lines `8060–8062`)

```lean
def cetmStepDiodeDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e))
```

**Mathematical Formulation:**
$$Q_{\text{Diode}}(S) = \Delta t \sum_{e=0}^{E-1} (\delta_G \bar{\phi})(e)\, i_{D,e}\bigl((\delta_G \bar{\phi})(e)\bigr)$$

**Physical Role:** Network Shockley `p-n` junction carrier-transport heat generated during step $\Delta t$.

### `cetmStepBarkhausen` (`def`, Lines `8064–8066`)

```lean
def cetmStepBarkhausen {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  finSum E (fun e => S.q_hyst_step e)
```

**Mathematical Formulation:**
$$Q_{\text{Barkhausen}}(S) = \sum_{e=0}^{E-1} q_{\text{hyst,step}}(e)$$

**Physical Role:** Network rate-independent Barkhausen domain-wall pinning hysteresis heat.

### `cetmStepBertotti` (`def`, Lines `8068–8071`)

```lean
def cetmStepBertotti {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e =>
    S.G_eddy e * sq (S.vL_bar e) + S.vL_bar e * S.i_exc e (S.vL_bar e))
```

**Mathematical Formulation:**
$$Q_{\text{Bertotti}}(S) = \Delta t \sum_{e=0}^{E-1} \Bigl(G_{\text{eddy}}(e)\,\bar{v}_L(e)^2 + \bar{v}_L(e)\, i_{\text{exc},e}\bigl(\bar{v}_L(e)\bigr)\Bigr)$$

**Physical Role:** Network dynamic Foucault bulk eddy + Bertotti active-domain-wall excess core heat.

### `cetmStepMosfetDiss` (`def`, Lines `8073–8075`)

```lean
def cetmStepMosfetDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum M (fun m => S.vDS_bar m * S.iDS_bar m)
```

**Mathematical Formulation:**
$$Q_{\text{MOSFET}}(S) = \Delta t \sum_{m=0}^{M-1} \bar{v}_{DS}(m)\,\bar{i}_{DS}(m)$$

**Physical Role:** Network 3-pin drift-sheet MOSFET channel conduction heat across all $M$ transistors.

### `cetmStepMemristorDiss` (`def`, Lines `8077–8079`)

```lean
def cetmStepMemristorDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.R_mem_bar e (S.qM_0 e) (S.qM_1 e) * sq (S.iM_bar e))
```

**Mathematical Formulation:**
$$Q_{\text{Memristor}}(S) = \Delta t \sum_{e=0}^{E-1} \bar{R}_{\text{mem},e}\bigl(q_{M,0}(e), q_{M,1}(e)\bigr)\,\bar{i}_M(e)^2$$

**Physical Role:** Network Chua-Strukov memristive filamentary Joule heat.

### `cetmTotalElecDiss` (`def`, Lines `8081–8084`)

```lean
def cetmTotalElecDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  ((((cetmStepJoule S + cetmStepDiodeDiss S) + cetmStepBarkhausen S) +
     cetmStepBertotti S) + cetmStepMosfetDiss S) + cetmStepMemristorDiss S
```

**Mathematical Formulation:**
$$Q_{\text{TotalElecDiss}}(S) = Q_{\text{Joule}} + Q_{\text{Diode}} + Q_{\text{Barkhausen}} + Q_{\text{Bertotti}} + Q_{\text{MOSFET}} + Q_{\text{Memristor}}$$

**Physical Role:** Sum of all six irreversible internal electrical-to-thermal dissipation channels.

### `cetmStepMagnetocaloric` (`def`, Lines `8086–8088`)

```lean
def cetmStepMagnetocaloric {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  finSum E (fun e => S.q_mc e)
```

**Mathematical Formulation:**
$$Q_{\text{Magnetocaloric}}(S) = \sum_{e=0}^{E-1} q_{\text{mc}}(e)$$

**Physical Role:** Net reversible Curie magnetocaloric spin-to-lattice energy transferred across all $E$ branches.

### `cetmStepAmbientSink` (`def`, Lines `8090–8092`)

```lean
def cetmStepAmbientSink {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.G_th e * (S.T_ln e - S.T_amb))
```

**Mathematical Formulation:**
$$Q_{\text{AmbientSink}}(S) = \Delta t \sum_{e=0}^{E-1} G_{\text{th}}(e)\bigl(T_{\ln}(e) - T_{\text{amb}}\bigr)$$

**Physical Role:** Total Fourier conductive heat rejected from all $E$ local thermal nodes into the isothermal ambient environment $T_{\text{amb}}$.

### `cetmStepRad2D` (`def`, Lines `8094–8096`)

```lean
def cetmStepRad2D {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.Q_rad2d
```

**Mathematical Formulation:**
$$Q_{\text{Rad2D}}(S) = S.Q_{\text{rad2d}}$$

**Physical Role:** Total outgoing 2D Maxwell-Yee electromagnetic wave energy radiated out of the network's parallel-plate perimeter.

### `cetmStepSourceWork` (`def`, Lines `8098–8100`)

```lean
def cetmStepSourceWork {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e)
```

**Mathematical Formulation:**
$$W_{\text{Source}}(S) = \Delta t \sum_{e=0}^{E-1} (\delta_G \bar{\phi})(e)\,\bar{i}_S(e)$$

**Physical Role:** Total external electrical work supplied by current sources `iS_bar` over step $\Delta t$.

## Complete Theorem Reference (100% Coverage)

### `cetm_add_right_comm` (`theorem`, Lines `7691–7692`)

**Exact Lean 4 Signature:**
```lean
theorem cetm_add_right_comm (a b c : F) : (a + b) + c = (a + c) + b
```

**Mathematical Formulation:**
$$(a + b) + c = (a + c) + b$$

**How It Is Proved:** Rewrites `(a + b) + c` via `add_assoc a b c`, commutes `b + c = c + b` via `add_comm b c`, and re-associates via `← add_assoc a c b`.

**Physical & Engineering Implications:** Provides right-commutativity normalization for deterministic `OrderedField` term permutation across 10-channel electro-thermo-magnetic energy sums without external `abel` or `ring` tactics.

### `cetm_div_nonneg` (`theorem`, Lines `7695–7698`)

**Exact Lean 4 Signature:**
```lean
theorem cetm_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b
```

**Mathematical Formulation:**
$$(0 \le a) \;\wedge\; (0 < b) \implies 0 \le \frac{a}{b}$$

**How It Is Proved:** Rewrites division as multiplication by the multiplicative inverse via `div_eq_mul_inv` and applies `mul_nonneg ha (le_of_lt (inv_pos hb))`.

**Physical & Engineering Implications:** Core order-field positivity rule used to certify non-negativity of Clausius entropy ratios $Q_{\text{diss}}/T_{\ln}$ and Fourier thermal-gradient ratios at strictly positive absolute temperatures.

### `cetm_thermo_res_ptc_pos` (`theorem`, Lines `7706–7711`)

**Exact Lean 4 Signature:**
```lean
theorem cetm_thermo_res_ptc_pos {R_0 alpha_ptc dT_pos : F}
    (hR0 : (0 : F) < R_0) (hAlpha : (0 : F) ≤ alpha_ptc) (hdT : (0 : F) ≤ dT_pos) :
    (0 : F) < cetmThermoResPTC R_0 alpha_ptc dT_pos
```

**Mathematical Formulation:**
$$(0 < R_0) \;\wedge\; (0 \le \alpha_{\text{ptc}}) \;\wedge\; (0 \le \Delta T_+) \implies 0 < R_0 (1 + \alpha_{\text{ptc}}\,\Delta T_+)$$

**How It Is Proved:** Unfolds `cetmThermoResPTC` and applies `OrderedField.mul_pos hR0` to `add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (mul_nonneg hAlpha hdT)`.

**Physical & Engineering Implications:** Guarantees strict positive resistance ($R_{\text{th}}(e) > 0$) for metallic PTC branches inside `CompleteElectroThermoMagneticStep`.

### `cetm_thermo_res_ntc_pos` (`theorem`, Lines `7719–7724`)

**Exact Lean 4 Signature:**
```lean
theorem cetm_thermo_res_ntc_pos {R_0 beta_ntc dT_pos : F}
    (hR0 : (0 : F) < R_0) (hBeta : (0 : F) ≤ beta_ntc) (hdT : (0 : F) ≤ dT_pos) :
    (0 : F) < cetmThermoResNTC R_0 beta_ntc dT_pos
```

**Mathematical Formulation:**
$$(0 < R_0) \;\wedge\; (0 \le \beta_{\text{ntc}}) \;\wedge\; (0 \le \Delta T_+) \implies 0 < \frac{R_0}{1 + \beta_{\text{ntc}}\,\Delta T_+}$$

**How It Is Proved:** Unfolds `cetmThermoResNTC` and applies `div_pos hR0` to `add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (mul_nonneg hBeta hdT)`.

**Physical & Engineering Implications:** Guarantees strict positive resistance ($R_{\text{th}}(e) > 0$) and absence of thermal-runaway division singularities for rational semiconductor NTC branches inside `CompleteElectroThermoMagneticStep`.

### `cetm_curie_inductor_work_identity` (`theorem`, Lines `7731–7776`)

**Exact Lean 4 Signature:**
```lean
theorem cetm_curie_inductor_work_identity (L0 L1 i0 i1 : F) :
    ((i1 + i0) / 2) * (L1 * i1 - L0 * i0) =
      ((L1 * sq i1) / 2 - (L0 * sq i0) / 2) + ((L1 - L0) * (i0 * i1)) / 2
```

**Mathematical Formulation:**
$$\left(\frac{i_1 + i_0}{2}\right)(L_1 i_1 - L_0 i_0) = \left(\frac{L_1 i_1^2}{2} - \frac{L_0 i_0^2}{2}\right) + \frac{(L_1 - L_0)(i_0 i_1)}{2}$$

**How It Is Proved:** Clears the denominator $2 \neq 0$ via `eq_of_mul_right_cancel two_ne_zero` and `div_mul_cancel _ two_ne_zero`. Expanding `(i1 + i0) * (L1 * i1 - L0 * i0)` distributively and commuting scalar factors reveals `(L1 * i1² + L1 * (i0 * i1)) - (L0 * (i0 * i1) + L0 * i0²)`, which matches the doubled right-hand side `(L1 * i1² - L0 * i0²) + (L1 - L0)*(i0 * i1)` identically via `sub_add_sub_comm`.

**Physical & Engineering Implications:** Gives an explicit closed-form midpoint work decomposition for a temperature-dependent Curie inductor $\Phi_L(i, T) = L(T)\,i$: electrical terminal work splits into exact stored magnetic energy change $\Delta(\frac{1}{2}L(T)i^2)$ plus reversible magnetocaloric work $q_{\text{mc}} = \frac{1}{2}(L(T_1) - L(T_0)) i_0 i_1$ exchanged with the local thermal node.

### `cetm_yee2d_perimeter_rad_nonneg` (`theorem`, Lines `7785–7789`)

**Exact Lean 4 Signature:**
```lean
theorem cetm_yee2d_perimeter_rad_nonneg {N_perim : Nat}
    {dt : F} {G_rad : Fin N_perim → F} (v_perim : Fin N_perim → F)
    (hdt : (0 : F) ≤ dt) (hG : ∀ p : Fin N_perim, (0 : F) ≤ G_rad p) :
    (0 : F) ≤ cetmYee2DPerimeterRad dt G_rad v_perim
```

**Mathematical Formulation:**
$$(0 \le \Delta t) \;\wedge\; \bigl(\forall p,\; 0 \le G_{\text{rad}}(p)\bigr) \implies 0 \le \Delta t \sum_{p=0}^{N_{\text{perim}}-1} G_{\text{rad}}(p)\, v_{\text{perim}}(p)^2$$

**How It Is Proved:** Applies `mul_nonneg hdt` to `finSum_nonneg N_perim`, where each boundary facet summand is non-negative by `mul_nonneg (hG p) (sq_nonneg (v_perim p))`.

**Physical & Engineering Implications:** Discharges the `h_rad2d_nonneg : 0 ≤ Q_rad2d` hypothesis of `CompleteElectroThermoMagneticStep` directly from passive Silver-Müller aperture radiation conductances.

### `cetm_mosfet_three_pin_fubini_projection` (`theorem`, Lines `7797–7846`)

**Exact Lean 4 Signature:**
```lean
theorem cetm_mosfet_three_pin_fubini_projection {V M : Nat}
    (phi_bar : Fin V → F)
    (gatePin drainPin srcPin : Fin M → Fin V)
    (iDS_bar : Fin M → F)
    (iMos_pin : Fin V → F)
    (h_pin : ∀ v : Fin V,
      iMos_pin v = finSum M (fun m =>
        ((if v = gatePin m then mosfetIG else 0) +
         (if v = drainPin m then iDS_bar m else 0)) +
        (if v = srcPin m then -(iDS_bar m) else 0))) :
    finSum V (fun v => phi_bar v * iMos_pin v) =
      finSum M (fun m => (phi_bar (drainPin m) - phi_bar (srcPin m)) * iDS_bar m)
```

**Mathematical Formulation:**
$$\sum_{v=0}^{V-1} \bar{\phi}(v)\,\bar{i}_{\text{Mos,pin}}(v) = \sum_{m=0}^{M-1} \Bigl(\bar{\phi}\bigl(\text{drainPin}(m)\bigr) - \bar{\phi}\bigl(\text{srcPin}(m)\bigr)\Bigr)\,\bar{i}_{DS}(m)$$

**How It Is Proved:** Substitutes the 3-pin nodal current incidence sum `h_pin` (having gate pin current `mosfetIG = 0`, drain pin current `+iDS_bar m`, and source pin current `-iDS_bar m`), flips the Kronecker equality orientation using `h_flip`, swaps vertex summation `Fin V` and device summation `Fin M` via Fubini `finSum_comm V M`, and collapses all three inner vertex sums via `finSum_ite_eq V`. Unfolding `mosfetIG = 0` annihilates the arbitrary `gatePin m` potential term (`mul_zero`, `zero_add`), leaving `(phi_bar (drainPin m) - phi_bar (srcPin m)) * iDS_bar m`.

**Physical & Engineering Implications:** Proves at the **nodal 3-pin vertex level** (`gatePin, drainPin, srcPin : Fin M → Fin V`) that arbitrary gate wiring topology exerts zero net conduction power on KCL—only the drain-to-source potential drop enters the network energy balance.

### `cetm_mosfet_edge_diss_sum` (`theorem`, Lines `7849–7879`)

**Exact Lean 4 Signature:**
```lean
theorem cetm_mosfet_edge_diss_sum {E M : Nat}
    (dt : F) (dsEdge : Fin M → Fin E) (vDS_bar iDS_bar : Fin M → F) :
    finSum E (fun e => dt * finSum M (fun m =>
      if e = dsEdge m then vDS_bar m * iDS_bar m else 0)) =
    dt * finSum M (fun m => vDS_bar m * iDS_bar m)
```

**Mathematical Formulation:**
$$\sum_{e=0}^{E-1} \Delta t \sum_{m=0}^{M-1} \begin{cases} \bar{v}_{DS}(m)\,\bar{i}_{DS}(m), & e = \text{dsEdge}(m) \\ 0, & \text{otherwise} \end{cases} = \Delta t \sum_{m=0}^{M-1} \bar{v}_{DS}(m)\,\bar{i}_{DS}(m)$$

**How It Is Proved:** Factors `dt` outside the outer sum via `← mul_finSum E dt`, normalizes `e = dsEdge m` to `dsEdge m = e` by decidable equality case analysis, swaps `Fin E` and `Fin M` via `finSum_comm E M`, and collapses the inner edge sum via `finSum_ite_eq E (dsEdge m)`.

**Physical & Engineering Implications:** Ensures that localizing each 3-terminal MOSFET's channel heating onto its physical drain-source branch thermal node `e = dsEdge m` aggregates across the chip without double-counting or dropping a single milliwatt of transistor self-heating.

### `cetm_total_elec_diss_eq` (`theorem`, Lines `8104–8132`)

**Exact Lean 4 Signature:**
```lean
theorem cetm_total_elec_diss_eq {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F
```

**Mathematical Formulation:**
$$\sum_{e=0}^{E-1} Q_{\text{elec\_diss}}(e) = Q_{\text{Joule}} + Q_{\text{Diode}} + Q_{\text{Barkhausen}} + Q_{\text{Bertotti}} + Q_{\text{MOSFET}} + Q_{\text{Memristor}}$$

**How It Is Proved:** Rewrites the integrand via `finSum_congr S.h_elec_diss_def`, splits the six-channel sum across `Fin E` via five applications of `finSum_add`, factors `S.dt` out of the resistive, diode, Bertotti, and memristor sums via `← mul_finSum`, and collapses the localized MOSFET channel sum via `cetm_mosfet_edge_diss_sum`.

**Physical & Engineering Implications:** Establishes exact calorimetric conservation between local branch heat generation $Q_{\text{elec\_diss}}(e)$ (which drives local self-heating $\Delta T(e)$) and the global six-channel electrical dissipation total `cetmTotalElecDiss S`.

### `cetm_elec_diss_node_nonneg` (`theorem`, Lines `8136–8171`)

**Exact Lean 4 Signature:**
```lean
theorem cetm_elec_diss_node_nonneg {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F
```

**Mathematical Formulation:**
$$\forall e \in \operatorname{Fin} E,\quad 0 \le Q_{\text{elec\_diss}}(e)$$

**How It Is Proved:** Expands `S.h_elec_diss_def e` and proves pointwise non-negativity of all six local dissipation summands at branch `e`: `R_th e * iR_bar² ≥ 0` (from `S.h_R_th_pos e` and `sq_nonneg`), `diode_nonneg_power`, `0 ≤ q_hyst_step e`, Bertotti `G_eddy * vL_bar² + vL_bar * i_exc(vL_bar) ≥ 0`, localized MOSFET channel heat via `mosfet_drift_sheet_channel_power_nonneg`, and memristor `R_mem_bar * iM_bar² ≥ 0`, combining them via five nested `add_nonneg` steps.

**Physical & Engineering Implications:** Guarantees that no passive or active-channel branch in the coupled network can locally act as a Maxwell demon absorbing phonon heat to create free electrical power ($Q_{\text{elec\_diss}}(e) \ge 0$ at every node $e$).

### `cetm_electromagnetic_subsystem_balance` (`theorem`, Lines `8178–8408`)

**Exact Lean 4 Signature:**
```lean
theorem cetm_electromagnetic_subsystem_balance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F
```

**Mathematical Formulation:**
$$(E_{\text{EM},1} - E_{\text{EM},0}) + Q_{\text{TotalElecDiss}} + Q_{\text{Magnetocaloric}} + Q_{\text{Rad2D}} = W_{\text{Source}}$$

**How It Is Proved:** Invokes `emergent_faraday_tellegen` with zero loop-EMF offset (`dPhi = 0`) and `S.h_continuity` to derive `h_orth : S.dt * dot (coboundary G S.phi_bar) S.i_bar = 0`. It then matches all nine branch current channels in `S.h_channel_sum` against their physical energy/work counterparts: nonlinear capacitors (`h_cap_diff`), PTC/NTC thermo-resistors (`h_res_sum`, splitting on `S.h_thermo_res`), Shockley diodes (`h_diode_sum`), Curie-Barkhausen inductors (`h_ind_diff`, yielding $\Delta U_L + Q_{\text{Barkhausen}} + Q_{\text{Magnetocaloric}}$), Bertotti core losses (`h_bertotti_sum`), multi-winding transformers (`h_tx_diff` via `unified_tx_edge_to_port_power`), 3-pin MOSFETs (`h_mos_sum` via `unified_mosfet_edge_to_channel_power`), memristors (`h_mem_sum`), and 2D Maxwell-Yee radiative planes (`h_yee_diff` via `S.h_yee2d_poynting`, yielding $\Delta U_{\text{Yee}} + Q_{\text{Rad2D}}$). Repeated right-commutativity normalization via `cetm_add_right_comm` aligns the 12 terms to `cetmStepSourceWork S`.

**Physical & Engineering Implications:** Provides the exact open-subsystem electromagnetic + 2D full-wave Poynting energy balance prior to closing the thermal loop, explicitly tracking how electrical energy exits into six irreversible heat channels, reversible magnetocaloric spin work, and 2D spatial radiation.

### `cetm_thermal_calorimetry_balance` (`theorem`, Lines `8413–8428`)

**Exact Lean 4 Signature:**
```lean
theorem cetm_thermal_calorimetry_balance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F
```

**Mathematical Formulation:**
$$\bigl((U_{\text{Thermal},1} - U_{\text{Thermal},0}) - Q_{\text{Magnetocaloric}}\bigr) + Q_{\text{AmbientSink}} = Q_{\text{TotalElecDiss}}$$

**How It Is Proved:** Rewrites the right-hand side to `finSum E S.Q_elec_diss` via `← cetm_total_elec_diss_eq S`, combines `cetmStoredThermal S.C_th S.T_1 - cetmStoredThermal S.C_th S.T_0` into `∑_e C_th e * (T_1 e - T_0 e)` via `← finSum_sub` and `mul_sub`, pulls `S.dt` inside `cetmStepAmbientSink` via `mul_finSum`, and merges the three sums via `← finSum_sub` and `← finSum_add` to match `finSum_congr S.h_thermal_balance`.

**Physical & Engineering Implications:** Aggregates the phonon calorimetry ledger across all $E$ self-heating components on a board or IC die, balancing total electrical dissipation against net thermal storage rise, magnetocaloric spin exchange, and heat-sink rejection.

### `complete_electrothermomagnetic_conservation` (`theorem`, Lines `8438–8467`)

**Exact Lean 4 Signature:**
```lean
theorem complete_electrothermomagnetic_conservation {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F
```

**Mathematical Formulation:**
$$\bigl((E_{\text{EM},1} + U_{\text{Thermal},1}) - (E_{\text{EM},0} + U_{\text{Thermal},0})\bigr) + Q_{\text{AmbientSink}} + Q_{\text{Rad2D}} = W_{\text{Source}}$$

**How It Is Proved:** Substitutes `← cetm_thermal_calorimetry_balance S` directly for `cetmTotalElecDiss S` inside `cetm_electromagnetic_subsystem_balance S`! This simultaneously eliminates all six internal electrical dissipation channels (`Q_Joule`, `Q_Diode`, `Q_Barkhausen`, `Q_Bertotti`, `Q_MOSFET`, `Q_Memristor`), and `h_cancel_mc` cancels `-Q_MC` from the thermal lattice against `+Q_MC` from the Curie magnetic cores via `cetm_add_right_comm` and `sub_add_cancel`, leaving only total stored energy $\Delta(E_{\text{EM}} + U_{\text{Thermal}})$ plus external boundary outflows $Q_{\text{AmbientSink}} + Q_{\text{Rad2D}} = W_{\text{Source}}$.

**Physical & Engineering Implications:** **Theorem 23.1 (Complete First Law of Electro-Thermo-Magnetics & 2D Radiation)**: Proves that when electrical, magnetic, full-wave 2D radiative, and thermal phonon degrees of freedom are solved together, internal Joule/diode/MOSFET/memristor/Barkhausen/Bertotti heating and Curie magnetocaloric work are **purely internal energy conversions** that conserve total energy to zero algebraic error for any $\Delta t$.

### `complete_isolated_total_energy_nonincreasing` (`theorem`, Lines `8475–8518`)

**Exact Lean 4 Signature:**
```lean
theorem complete_isolated_total_energy_nonincreasing {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F
```

**Mathematical Formulation:**
$$
\bigl(\forall e,\; \bar{i}_S(e) = 0\bigr) \implies
\begin{aligned}
&(E_{\text{EM},1} + U_{\text{Thermal},1}) + Q_{\text{AmbientSink}} = (E_{\text{EM},0} + U_{\text{Thermal},0}) - Q_{\text{Rad2D}} \\
&\quad \wedge\; (E_{\text{EM},1} + U_{\text{Thermal},1}) + Q_{\text{AmbientSink}} \le E_{\text{EM},0} + U_{\text{Thermal},0}
\end{aligned}
$$

**How It Is Proved:** Annihilates `cetmStepSourceWork S = 0` from `h_no_src`, substitutes into `complete_electrothermomagnetic_conservation S` to get `((E1 - E0) + QS) + QR = 0`, rearranges via `eq_neg_of_add_eq_zero` and `cetm_add_right_comm` to `E1 + QS = E0 - QR`, and uses `S.h_rad2d_nonneg : 0 ≤ QR` with `hyst_sub_nonneg_iff.mp` to prove `E1 + QS ≤ E0`.

**Physical & Engineering Implications:** Shows that in any unforced circuit, the sum of internal electro-thermo-magnetic energy and heat delivered to the ambient sink can only decrease by the exact electromagnetic wave energy $Q_{\text{Rad2D}} \ge 0$ radiated into free space.

### `cetm_adiabatic_enclosure_conservation_and_decay` (`theorem`, Lines `8523–8548`)

**Exact Lean 4 Signature:**
```lean
theorem cetm_adiabatic_enclosure_conservation_and_decay {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F
```

**Mathematical Formulation:**
$$
\bigl(\forall e,\; \bar{i}_S(e) = 0 \;\wedge\; G_{\text{th}}(e) = 0\bigr) \implies
\begin{aligned}
&E_{\text{EM},1} + U_{\text{Thermal},1} = (E_{\text{EM},0} + U_{\text{Thermal},0}) - Q_{\text{Rad2D}} \\
&\quad \wedge\; E_{\text{EM},1} + U_{\text{Thermal},1} \le E_{\text{EM},0} + U_{\text{Thermal},0}
\end{aligned}
$$

**How It Is Proved:** Proves `h_sink0 : cetmStepAmbientSink S = 0` from `h_adiab : ∀ e, S.G_th e = 0` via `zero_mul` and `finSum_zero E`, then specializes both conjuncts of `complete_isolated_total_energy_nonincreasing` by rewriting `add_zero`.

**Physical & Engineering Implications:** Models thermally insulated (vacuum-packaged or short-pulse adiabatic) electronics: total internal electromagnetic + phonon energy decays solely through 2D radiated EMI $Q_{\text{Rad2D}}$, and is **identically conserved** inside a shielded PEC/faraday cavity ($Q_{\text{Rad2D}} = 0$).

### `complete_electrothermomagnetic_isothermal_equilibrium_decay` (`theorem`, Lines `8557–8581`)

**Exact Lean 4 Signature:**
```lean
theorem complete_electrothermomagnetic_isothermal_equilibrium_decay
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F
```

**Mathematical Formulation:**
$$\bigl(\forall e,\; \bar{i}_S(e) = 0 \;\wedge\; 0 \le G_{\text{th}}(e) \;\wedge\; T_{\text{amb}} \le T_{\ln}(e)\bigr) \implies E_{\text{EM},1} + U_{\text{Thermal},1} \le E_{\text{EM},0} + U_{\text{Thermal},0}$$

**How It Is Proved:** Proves `0 ≤ cetmStepAmbientSink S` (`h_sink_nn`) from `0 ≤ dt`, `0 ≤ G_th e`, and `T_amb ≤ T_ln e` (`0 ≤ T_ln e - T_amb`), giving `E1 ≤ E1 + QS`, and chains transitively (`hyst_le_trans`) with `(complete_isolated_total_energy_nonincreasing S h_no_src).2` (`E1 + QS ≤ E0`).

**Physical & Engineering Implications:** Guarantees monotone decay of total internal energy $E_{\text{EM}} + U_{\text{Thermal}}$ whenever an unpowered electronic assembly cools down from operating temperatures at or above ambient ($T_{\ln}(e) \ge T_{\text{amb}}$).

### `cetm_node_clausius_fourier_identity` (`theorem`, Lines `8588–8627`)

**Exact Lean 4 Signature:**
```lean
theorem cetm_node_clausius_fourier_identity
    {C_th T0 T1 q_mc dt G_th T_ln T_amb Q_diss : F}
    (hT_ln : T_ln ≠ 0) (hT_amb : T_amb ≠ 0)
    (h_bal : C_th * (T1 - T0) - q_mc + dt * (G_th * (T_ln - T_amb)) = Q_diss) :
    (C_th * (T1 - T0) - q_mc) / T_ln + (dt * G_th * (T_ln - T_amb)) / T_amb =
      Q_diss / T_ln + (dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb)
```

**Mathematical Formulation:**
$$\frac{C_{\text{th}}(T_1 - T_0) - q_{\text{mc}}}{T_{\ln}} + \frac{\Delta t \, G_{\text{th}}(T_{\ln} - T_{\text{amb}})}{T_{\text{amb}}} = \frac{Q_{\text{diss}}}{T_{\ln}} + \frac{\Delta t \, G_{\text{th}}(T_{\ln} - T_{\text{amb}})^2}{T_{\ln} T_{\text{amb}}}$$

**How It Is Proved:** Generalizes Module 21's Clausius-Fourier identity to include reversible Curie magnetocaloric spin-lattice work `q_mc`. Multiplying both sides by `T_ln * T_amb ≠ 0` (`eq_of_mul_right_cancel h_prod_ne`) and writing $A := C_{\text{th}}(T_1 - T_0) - q_{\text{mc}}$, $K := \Delta t\,G_{\text{th}}$, $D := T_{\ln} - T_{\text{amb}}$ transforms the left-hand side into $A T_{\text{amb}} + (K D)(T_{\text{amb}} + D) = (A + K D) T_{\text{amb}} + K D^2 = Q_{\text{diss}} T_{\text{amb}} + K D^2$ via `h_bal`, matching the cleared right-hand side.

**Physical & Engineering Implications:** Demonstrates that subtracting reversible spin entropy $-q_{\text{mc}}/T_{\ln}$ from lattice phonon entropy $C_{\text{th}}(T_1 - T_0)/T_{\ln}$ preserves the exact quadratic positivity structure of irreversible entropy production.

### `cetm_magnetocaloric_clausius_second_law` (`theorem`, Lines `8635–8664`)

**Exact Lean 4 Signature:**
```lean
theorem cetm_magnetocaloric_clausius_second_law
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F
```

**Mathematical Formulation:**
$$0 \le \sum_{e=0}^{E-1} \left(\frac{C_{\text{th}}(e)\bigl(T_1(e) - T_0(e)\bigr) - q_{\text{mc}}(e)}{T_{\ln}(e)} + \frac{\Delta t \, G_{\text{th}}(e)\bigl(T_{\ln}(e) - T_{\text{amb}}\bigr)}{T_{\text{amb}}}\right)$$

**How It Is Proved:** Applies `finSum_nonneg E`, rewrites each node `e`'s entropy production via `cetm_node_clausius_fourier_identity` using `S.h_thermal_balance e`, invokes `cetm_elec_diss_node_nonneg` to certify `0 ≤ Q_elec_diss e`, and uses `cetm_div_nonneg` and `sq_nonneg` to prove both `Q_elec_diss e / T_ln e ≥ 0` and `(dt * G_th e * (T_ln e - T_amb)²) / (T_ln e * T_amb) ≥ 0`.

**Physical & Engineering Implications:** Proves the **Full-Network Magnetocaloric Clausius Second Law**: even in circuits exploiting active magnetocaloric refrigeration cycles where $q_{\text{mc}}(e)$ locally cools thermal nodes below $T_{\text{amb}}$, total universe entropy production across all $E$ nodes is unconditionally non-negative.

### `complete_network_clausius_second_law` (`theorem`, Lines `8672–8702`)

**Exact Lean 4 Signature:**
```lean
theorem complete_network_clausius_second_law
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F
```

**Mathematical Formulation:**
$$\bigl(\forall e,\; q_{\text{mc}}(e) = 0\bigr) \implies 0 \le \sum_{e=0}^{E-1} \left(\frac{C_{\text{th}}(e)\bigl(T_1(e) - T_0(e)\bigr)}{T_{\ln}(e)} + \frac{\Delta t \, G_{\text{th}}(e)\bigl(T_{\ln}(e) - T_{\text{amb}}\bigr)}{T_{\text{amb}}}\right)$$

**How It Is Proved:** Instantiates `cetm_magnetocaloric_clausius_second_law` and simplifies `C_th e * (T_1 e - T_0 e) - q_mc e` to `C_th e * (T_1 e - T_0 e)` across the finite sum via `finSum_congr`, `hq_mc e`, and `sub_zero`.

**Physical & Engineering Implications:** **Theorem 23.3 (Network Clausius Second Law)**: Certifies non-negative total Clausius entropy generation across arbitrary multi-node electro-thermal networks of PTC/NTC resistors, diodes, Barkhausen/Bertotti magnetics, 3-pin MOSFETs, and memristors.

### `cetm_network_clausius_strict_pos` (`theorem`, Lines `8708–8762`)

**Exact Lean 4 Signature:**
```lean
theorem cetm_network_clausius_strict_pos
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F
```

**Mathematical Formulation:**
$$\Bigl(0 < Q_{\text{elec\_diss}}(e_0) \;\vee\; \bigl(0 < \Delta t \;\wedge\; 0 < G_{\text{th}}(e_0) \;\wedge\; T_{\ln}(e_0) \neq T_{\text{amb}}\bigr)\Bigr) \implies 0 < \sigma_{\text{Clausius}}$$

**How It Is Proved:** Applies `finSum_pos_of_pos_at E` anchored at the active branch `e0 : Fin E`. Every branch `e` has non-negative entropy production via `cetm_node_clausius_fourier_identity` and `cetm_elec_diss_node_nonneg`, while at `e0` case analysis on `h_act` proves strict positivity of either `Q_elec_diss e0 / T_ln e0 > 0` or the Fourier square `(dt * G_th e0 * (T_ln e0 - T_amb)²) / (T_ln e0 * T_amb) > 0` (`sq_pos_of_ne_zero`).

**Physical & Engineering Implications:** Proves that a single conducting transistor, diode, resistor, hysteretic core, or a single warm node relaxing toward ambient strictly increases the total entropy of the universe.

### `cetm_gouy_stodola_availability_decay` (`theorem`, Lines `8770–8835`)

**Exact Lean 4 Signature:**
```lean
theorem cetm_gouy_stodola_availability_decay
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F
```

**Mathematical Formulation:**
$$\bigl(\forall e,\; \bar{i}_S(e) = 0\bigr) \implies \Bigl((E_{\text{EM},1} + U_{\text{Thermal},1}) - (E_{\text{EM},0} + U_{\text{Thermal},0})\Bigr) - T_{\text{amb}} \sum_{e=0}^{E-1} \frac{C_{\text{th}}(e)\bigl(T_1(e) - T_0(e)\bigr) - q_{\text{mc}}(e)}{T_{\ln}(e)} \le 0$$

**How It Is Proved:** Unifies the First Law (`complete_electrothermomagnetic_conservation`) and the Magnetocaloric Clausius Second Law (`cetm_magnetocaloric_clausius_second_law`)! First proves `h_tamb_sig : T_amb * SIG = T_amb * DS + cetmStepAmbientSink S` by distributing `T_amb` and cancelling `T_amb` in `(dt * G_th e * (T_ln e - T_amb)) / T_amb` via `mul_div_cancel_left`. Adding `(DE - T_amb * DS) + (T_amb * SIG + cetmStepRad2D S)` cancels `-T_amb * DS + T_amb * DS` via `sub_add_cancel`, collapsing directly to the unforced First-Law sum `(DE + cetmStepAmbientSink S) + cetmStepRad2D S = 0` (`h_gouy`). Hence `-(DE - T_amb * DS) = T_amb * SIG + Q_Rad2D ≥ 0` (since `T_amb > 0`, `SIG ≥ 0`, and `Q_Rad2D ≥ 0`), and `nonpos_of_neg_nonneg` concludes `DE - T_amb * DS ≤ 0`.

**Physical & Engineering Implications:** **Theorem 23.4 (Emergent Gouy–Stodola Exergy / Helmholtz Availability Decay)**: When components operate *below* ambient temperature ($T_{\ln}(e) < T_{\text{amb}}$, e.g. pre-cooled cryo-electronics or magnetocaloric cold stages), internal energy $E_{\text{EM}} + U_{\text{Thermal}}$ can *increase* as heat flows inward from the warmer room—so internal energy alone is not a Lyapunov function! Theorem 23.4 proves that the **Helmholtz/Gouy–Stodola exergy (free availability)** $A = E_{\text{EM}} + U_{\text{Thermal}} - T_{\text{amb}} S$ decays **unconditionally** ($\Delta A = -T_{\text{amb}}\,\sigma_{\text{Clausius}} - Q_{\text{Rad2D}} \le 0$) at *all* positive temperatures above, at, or below ambient, providing the universal thermodynamic Lyapunov functional for coupled multi-physics hardware.
