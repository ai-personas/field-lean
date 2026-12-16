# Module 63: Shattering "No Fuel-Free Electricity in Complete Nighttime Darkness" via `8–13 μm` Atmospheric-Window Radiative Cold-Sky (`3 K`) Sub-Ambient Thermoelectric & Thermoradiative Power Engines (`Init`-Only, Zero `Classical.choice`)

> **Module Navigation**: [← Previous Module: Module 62 — Magnet-Free N-Path CMOS Gyrators, Isolators & 0-dB Circulators (`Module_62_Magnet_Free_CMOS_Circulators.md`)](Module_62_Magnet_Free_CMOS_Circulators.md) · [Theorem Encyclopedia Index (`THEOREM_ENCYCLOPEDIA_INDEX.md`)](../THEOREM_ENCYCLOPEDIA_INDEX.md) · [Next Module: Module 64 — Room-Temperature Sub-k_B T_amb Wave-Port & Capacitive Cold Damping (`Module_64_Room_Temperature_Cold_Damping.md`) →](Module_64_Room_Temperature_Cold_Damping.md)

## Visual Proof & Implication Series (Module 63)

### 1. Labeled Educational Infographic — Shattering Classical Circuit No-Go Barriers Part A: PISI Direct Antenna Modulation, Magnet-Free CMOS Circulators, Cold-Sky Nighttime Engines, Room-Temp Cold Damping, LC Tsunami Boost & PT-Symmetric WPT (Modules 61–66)
![Module 63 Educational Infographic](../../graphics/infographic_14_impossible_breakthroughs_m61_m66.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 63 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m63.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 63 Physical Architecture Plate](../../graphics/m63_cold_sky_nighttime_engine_hero.jpg)

> **Lean 4.15.0 Module Source**: [`lean/axiomatic_circuits.lean` (Lines `57430–59333`)](../../lean/axiomatic_circuits.lean) (1,903 lines, **42 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)

- **Source File**: `axiomatic_circuits.lean` (Lines `57430–59333`; `#print axioms` machine audit Lines `95391–95432`; module slice `module_63.lean`)
- **Namespace / Section**: `AxiomaticCircuits` / `section FuelFreeRadiativeColdSkyNighttimePowerEngineModule`
- **Ordered-Field Foundation**: Stock Lean `4.15.0` `Init` core over `variable {F : Type u} [OrderedField F]` (zero `Mathlib`, zero `Classical.choice`, zero `sorry`, zero custom `axiom`)
- **Declarations**: `1` structure(s), `12` definition(s) (`def`), and **`42` machine-verified theorems** (`30` algebraic/structural lemmas + `12` flagship physical breakthrough theorems — **100% documented below**)

## 1. Big Picture, Classical "Impossible" Barrier & Physical Breakthrough Walkthrough

At midnight in complete darkness with zero solar irradiance ($G_{\mathrm{sol}} = 0$), zero wind, and zero chemical fuel, a harvester immersed solely in isothermal ambient air ($T_{\mathrm{amb}} \approx 300\text{ K}$) faces **Lord Kelvin and Max Planck's Single-Bath No-Go Law**: extracting positive electrical work $P_{\mathrm{load}} > 0$ from a single isothermal bath would force universe entropy change $\Delta S_{\mathrm{univ}} = -P_{\mathrm{load}} / T_{\mathrm{amb}} < 0$, violating Clausius's Second Law! For decades, off-grid sensors assumed nighttime operation *required* daytime battery reserves.

**Module 63 shatters the "no fuel-free electricity in pitch darkness" barrier without violating Kelvin–Planck by coupling through Earth's transparent $8\text{–}13\,\mu\text{m}$ mid-infrared atmospheric window directly to the $3\text{ K}$ cosmic cold sink ($T_{\mathrm{sky}} \ll T_{\mathrm{amb}}$):**

1. **Exact Kelvin–Planck Single-Bath Darkness No-Go vs. Quartic $8\text{–}13\,\mu\text{m}$ Radiative Escape (`Theorems 63.1–63.4`)**: Proves $\Delta S_{\mathrm{univ}} = -P_{\mathrm{load}}/T_{\mathrm{amb}} \implies P_{\mathrm{load}} = 0, I_{\mathrm{load}} = 0$ when $T_{\mathrm{sink}} = T_{\mathrm{amb}}$, then breaks the single-bath hypothesis via exact non-linearized quartic Stefan–Boltzmann factorization
   $$Q_{\mathrm{rad,win}} = (\varepsilon_{\mathrm{win}} \sigma_{\mathrm{SB}} A_{\mathrm{emit}})(T_{\mathrm{plate}}^4 - T_{\mathrm{sky}}^4) = K_{\mathrm{sky,eff}}(T_{\mathrm{plate}} - T_{\mathrm{sky}}) > 0$$
   passively cooling the emitter strictly below night-air temperature ($T_{\mathrm{sky}} < T_{\mathrm{plate}} < T_{\mathrm{amb}}$) and proving exact depression amplification from an IR-transparent polyethylene/vacuum convection shield ($K_{\mathrm{air,shield}} < K_{\mathrm{air,bare}} \implies T_{\mathrm{plate,shield}} < T_{\mathrm{plate,bare}}$).
2. **Zero-Calculus Dual Electrical-Thermal Impedance Matching & 2-Node Fin Thévenin Reduction (`Theorems 63.5–63.6`)**: Using pure completion-of-the-square identities (`m63_completion_of_square_sum_diff`), proves that nighttime harvested DC power attains its unique global maximum
   $$P_{\mathrm{dark,max}} = \frac{\alpha_S^2 K_{\mathrm{sky}} (T_{\mathrm{amb}} - T_{\mathrm{sky}})^2}{16 R_{\mathrm{int}} K_{\mathrm{teg}}}$$
   **if and only if** both electrical load matching ($R_{\mathrm{load}} = R_{\mathrm{int}}$) AND thermal conductance matching ($K_{\mathrm{teg}} = K_{\mathrm{sky}}$) hold simultaneously, and solves the full 2-node finite-fin + parasitic-bypass network ($T_{\mathrm{sky}} < T_c < T_h < T_{\mathrm{amb}}$).
3. **Full Nonlinear Peltier + Half-Joule Self-Consistent Back-Action, 3-Channel Clausius Positivity & Dark Carnot Bound (`Theorems 63.7–63.8`)**: Even when load current $I$ pumps reversible Peltier heat $\alpha_S T_{\mathrm{plate}} I$ and half-Joule heat $\frac{1}{2} R_{\mathrm{int}} I^2$ back into the cold plate (`m63_PeltierColdSkyHarvesterState`), proves $T_{\mathrm{plate,oc}} < T_{\mathrm{plate}} < T_{\mathrm{amb}}$ (back-action *never* erases the sub-ambient drop!), effective TEG conductance rises to $K_{\mathrm{teg}}(1 + ZT_m/2)$, reversible Peltier terms cancel identically in $\Delta S_{\mathrm{univ}} > 0$, and exact Gouy–Stodola lost work enforces $P_{\mathrm{elec}} \le Q_{\mathrm{air,in}}\frac{T_{\mathrm{amb}} - T_{\mathrm{sky}}}{T_{\mathrm{amb}}}$.
4. **Negative-Illumination Thermoradiative (`TR`) Photodiode Dark Power, 24-Hour Round-the-Clock Solar+Cold-Sky Harvesting & Supercapacitor Dark Charging (`Theorems 63.9–63.12`)**: Proves that an uncooled warm narrow-bandgap $p$-$n$ photodiode facing $T_{\mathrm{sky}} < T_{\mathrm{amb}}$ emits more IR photons than it absorbs ($I_{\mathrm{rad,net}} > 0$), generating strictly positive DC power $P_{\mathrm{TR}} = (-v)(I_{\mathrm{rad,net}} - I_{\mathrm{dark}}(v)) > 0$ at constructive bias $v_{\mathrm{half}} = v_{\mathrm{oc}}/2 < 0$ obeying the photonic Gouy–Stodola Carnot law; unifies daytime solar heating ($T_{\mathrm{plate,day}} > T_{\mathrm{amb}}$) and nighttime radiative cooling ($T_{\mathrm{plate,night}} < T_{\mathrm{amb}}$, $V_{\mathrm{day}} V_{\mathrm{night}} < 0$) for uninterrupted 24-hour DC power; and proves drift-free implicit-midpoint dark supercapacitor charging ($\Delta E_{\mathrm{cap}} > 0$).

## 2. Circuit Architecture & Proof Dependency Mermaid Schematic

```mermaid
flowchart TD
  AIR["Warm Nighttime Ambient Air Bath (T_amb ~ 300 K, Zero Sunlight G_sol = 0)"] --> FIN["Ambient Heat-Exchanger Fin (K_fin > 0) -> Hot Junction T_h"]
  FIN --> TEG["Seebeck-Peltier TEG (alpha_S, R_int, K_teg*(1 + ZT_m/2)) OR Narrow-Gap Thermoradiative p-n Diode (v < 0)"]
  TEG --> PLATE["Selective 8-13 um Emitter Cold Plate (T_sky < T_plate_oc < T_plate < T_amb) + IR Wind Shield"]
  PLATE --> SKY["8-13 um Atmospheric Window Quartic Flux Q_rad = K_sky_eff * (T_plate - T_sky) -> 3 K Outer Space"]
  TEG --> LOAD["Dual-Matched Load (R_load = R_int, K_teg = K_sky) & Implicit-Midpoint Dark Supercapacitor Bank (dE_cap > 0)"]
```

## 3. Three-Panel Visual Proof & Hardware Implication Storyboard Walkthrough

- **Panel (a) — Kelvin–Planck Isothermal Trap vs. $8\text{–}13\,\mu\text{m}$ Cold-Sky Escape (`Theorems 63.1–63.4`)**: Without sky access ($T_{\mathrm{sink}} = T_{\mathrm{amb}}$), $\Delta S_{\mathrm{univ}} = -P_{\mathrm{load}}/T_{\mathrm{amb}} \ge 0$ forces $P_{\mathrm{load}} = 0$. Radiating through the $8\text{–}13\,\mu\text{m}$ window to $T_{\mathrm{sky}} < T_{\mathrm{amb}}$ passively depresses $T_{\mathrm{plate}} < T_{\mathrm{amb}}$, amplified by an IR-transparent convection shield.
- **Panel (b) — Dual Impedance Matching & Self-Consistent Peltier Gouy–Stodola Closure (`Theorems 63.5–63.8`)**: Completing the square without calculus proves global peak nighttime power iff $R_{\mathrm{load}} = R_{\mathrm{int}}$ and $K_{\mathrm{teg}} = K_{\mathrm{sky}}$, while full nonlinear Peltier + Joule back-action preserves $T_{\mathrm{sky}} < T_{\mathrm{plate}} < T_{\mathrm{amb}}$ and $\Delta S_{\mathrm{univ}} > 0$.
- **Panel (c) — Thermoradiative Photodiodes, 24-Hour Solar+Sky Rectification & Dark Storage (`Theorems 63.9–63.12`)**: Warm HgCdTe/InSb $p$-$n$ junctions generate dark power at $v = v_{\mathrm{oc}}/2 < 0$ via net photon export to space, dual-band plates harvest continuously across day ($V_{\mathrm{day}} > 0$) and night ($V_{\mathrm{night}} < 0$), and dark supercapacitors charge with exact First-Law balance.

## 4. Physical Structures & State-Space Definitions (`13` Declarations)

### 4.1 `m63_PeltierColdSkyHarvesterState` (`structure`, Lines `58245–58269`)

```lean
structure m63_PeltierColdSkyHarvesterState (F : Type u) [OrderedField F] where
  alpha_S : F
  R_int : F
  R_load : F
  K_teg : F
  K_sky : F
  T_amb : F
  T_sky : F
  T_plate : F
  h_alpha : alpha_S ≠ 0
  hR_int : (0 : F) < R_int
  hR_load : (0 : F) < R_load
  hK_teg : (0 : F) < K_teg
  hK_sky : (0 : F) < K_sky
  hT_sky : (0 : F) < T_sky
  hT_lt : T_sky < T_amb
  hT_plate_nonneg : (0 : F) ≤ T_plate
  /-- Exact cold-plate steady-state radiative balance including reversible Peltier heat pumping
      `alpha_S * T_plate * I`, Fourier conduction `K_teg * (T_amb - T_plate)`, and half-Joule
      feedback `(R_int * I^2) / 2` where `I = (alpha_S * (T_amb - T_plate)) / (R_int + R_load)`. -/
  h_cold_balance :
    K_sky * (T_plate - T_sky) =
      alpha_S * T_plate * ((alpha_S * (T_amb - T_plate)) / (R_int + R_load)) +
        K_teg * (T_amb - T_plate) +
        (R_int * sq ((alpha_S * (T_amb - T_plate)) / (R_int + R_load))) / 2
```

- **Physical & Mathematical Role**: Self-consistent steady-state nighttime cold-sky Seebeck–Peltier–Fourier–Joule harvester operating between ambient air (`T_amb`) and radiative cold-sky sink (`T_sky < T_amb`).

### 4.2 `m63_radSkyEffConductance` (`def`, Lines `57684–57685`)

```lean
def m63_radSkyEffConductance (eps_win sigma_SB A_emit T_plate T_sky : F) : F :=
  (eps_win * sigma_SB * A_emit) * ((T_plate + T_sky) * (sq T_plate + sq T_sky))
```

- **Physical & Mathematical Role**: Exact nonlinear Stefan-Boltzmann radiative chord conductance across the `8–13 μm` atmospheric transparency window between emitter `T_plate` and outer-space cold sink `T_sky`: `K_sky_eff = (ε_win * σ_SB * A_emit) * ((T_plate + T_sky) * (T_plate^2 + T_sky^2))`.

### 4.3 `m63_radWindowNetFlux` (`def`, Lines `57689–57690`)

```lean
def m63_radWindowNetFlux (eps_win sigma_SB A_emit T_plate T_sky : F) : F :=
  (eps_win * sigma_SB * A_emit) * (sq (sq T_plate) - sq (sq T_sky))
```

- **Physical & Mathematical Role**: Net upward thermal infrared radiative power emitted through the `8–13 μm` atmospheric window: `Q_rad_win = (ε_win * σ_SB * A_emit) * (T_plate^4 - T_sky^4)`.

### 4.4 `m63_coldPlateEquilibriumTemp` (`def`, Lines `57735–57736`)

```lean
def m63_coldPlateEquilibriumTemp (K_air K_sky T_amb T_sky : F) : F :=
  (K_air * T_amb + K_sky * T_sky) / (K_air + K_sky)
```

- **Physical & Mathematical Role**: Steady-state cold-plate equilibrium temperature between ambient air (`K_air` at `T_amb`) and radiative cold sky (`K_sky` at `T_sky`): `T_plate = (K_air * T_amb + K_sky * T_sky) / (K_air + K_sky)`.

### 4.5 `m63_peltierCurrent` (`def`, Lines `58271–58272`)

```lean
def m63_peltierCurrent (S : m63_PeltierColdSkyHarvesterState F) : F :=
  (S.alpha_S * (S.T_amb - S.T_plate)) / (S.R_int + S.R_load)
```

- **Physical & Mathematical Role**: Explicit `Init`-only polymorphic operator/constant `m63_peltierCurrent` defined over `OrderedField F` (module lines `842–843`).

### 4.6 `m63_peltierAirHeatIn` (`def`, Lines `58274–58277`)

```lean
def m63_peltierAirHeatIn (S : m63_PeltierColdSkyHarvesterState F) : F :=
  S.alpha_S * S.T_amb * m63_peltierCurrent S +
    S.K_teg * (S.T_amb - S.T_plate) -
    (S.R_int * sq (m63_peltierCurrent S)) / 2
```

- **Physical & Mathematical Role**: Explicit `Init`-only polymorphic operator/constant `m63_peltierAirHeatIn` defined over `OrderedField F` (module lines `845–848`).

### 4.7 `m63_peltierSkyRadOut` (`def`, Lines `58279–58280`)

```lean
def m63_peltierSkyRadOut (S : m63_PeltierColdSkyHarvesterState F) : F :=
  S.K_sky * (S.T_plate - S.T_sky)
```

- **Physical & Mathematical Role**: Explicit `Init`-only polymorphic operator/constant `m63_peltierSkyRadOut` defined over `OrderedField F` (module lines `850–851`).

### 4.8 `m63_peltierElecPower` (`def`, Lines `58282–58283`)

```lean
def m63_peltierElecPower (S : m63_PeltierColdSkyHarvesterState F) : F :=
  S.R_load * sq (m63_peltierCurrent S)
```

- **Physical & Mathematical Role**: Explicit `Init`-only polymorphic operator/constant `m63_peltierElecPower` defined over `OrderedField F` (module lines `853–854`).

### 4.9 `m63_peltierUniverseEntropy` (`def`, Lines `58285–58286`)

```lean
def m63_peltierUniverseEntropy (S : m63_PeltierColdSkyHarvesterState F) : F :=
  m63_peltierSkyRadOut S / S.T_sky - m63_peltierAirHeatIn S / S.T_amb
```

- **Physical & Mathematical Role**: Explicit `Init`-only polymorphic operator/constant `m63_peltierUniverseEntropy` defined over `OrderedField F` (module lines `856–857`).

### 4.10 `m63_trPhotonRate` (`def`, Lines `58702–58703`)

```lean
def m63_trPhotonRate (N_0 E_ph k_B T mu : F) (exp : F → F) : F :=
  N_0 * exp ((-E_ph + mu) / (k_B * T))
```

- **Physical & Mathematical Role**: Above-bandgap thermal infrared photon emission rate of a narrow-bandgap `p-n` junction at temperature `T` and quasi-Fermi chemical potential `mu` (`mu = q_e * v`): `N_dot(T, mu) = N_0 * exp((-E_ph + mu) / (k_B * T))`.

### 4.11 `m63_trNetRadCurrent` (`def`, Lines `58707–58708`)

```lean
def m63_trNetRadCurrent (q_e N_0 E_ph k_B T_amb T_sky : F) (exp : F → F) : F :=
  q_e * (m63_trPhotonRate N_0 E_ph k_B T_amb 0 exp - m63_trPhotonRate N_0 E_ph k_B T_sky 0 exp)
```

- **Physical & Mathematical Role**: Zero-bias net radiative infrared current of a `T_amb` junction facing a `T_sky < T_amb` cold sky (`I_rad_net > 0`: emits MORE infrared photons to `3 K` space than it absorbs!).

### 4.12 `m63_trDarkLossCurrent` (`def`, Lines `58713–58716`)

```lean
def m63_trDarkLossCurrent (q_e N_0 E_ph I_nr k_B T_amb : F) (exp : F → F) (v : F) : F :=
  q_e * (m63_trPhotonRate N_0 E_ph k_B T_amb 0 exp -
         m63_trPhotonRate N_0 E_ph k_B T_amb (q_e * v) exp) +
    I_nr * (1 - exp ((q_e * v) / (k_B * T_amb)))
```

- **Physical & Mathematical Role**: Voltage-dependent dark opposition current under negative bias `v < 0` (radiative carrier depletion + non-radiative Auger/SRH dark generation `I_nr ≥ 0`), satisfying `I_dark(0) = 0` and `0 < I_dark(v)` for `v < 0`.

### 4.13 `m63_diurnalPlateTemp` (`def`, Lines `59087–59088`)

```lean
def m63_diurnalPlateTemp (alpha_sol G_sol K_teg K_sky T_amb T_sky : F) : F :=
  (alpha_sol * G_sol + K_teg * T_amb + K_sky * T_sky) / (K_teg + K_sky)
```

- **Physical & Mathematical Role**: Dual-mode 24-hour solar-absorber / `8–13 μm` radiative-emitter plate equilibrium temperature under solar irradiance `G_sol ≥ 0`, solar absorptance `alpha_sol > 0`, TEG conductance `K_teg`, and radiative sky conductance `K_sky`: `T_plate(G_sol) = (alpha_sol * G_sol + K_teg * T_amb + K_sky * T_sky) / (K_teg + K_sky)`.

## 5. Complete Machine-Verified Theorem Catalog (42 / 42 Theorems — 100% Coverage)

| # | Verbatim Lean 4 Identifier | Classification | Monolith Lines | Core Verified Statement |
| :--- | :--- | :--- | :--- | :--- |
| 1 | `m63_ne_of_lt` | `OrderedField` Algebraic Lemma | `57438–57439` | `a ≠ b` |
| 2 | `m63_two_mul` | `OrderedField` Algebraic Lemma | `57441–57445` | `(2 : F) * x = x + x` |
| 3 | `m63_mul_two` | `OrderedField` Algebraic Lemma | `57447–57448` | `x * (2 : F) = x + x` |
| 4 | `m63_two_mul_two` | `OrderedField` Algebraic Lemma | `57450–57452` | `(2 : F) * 2 = 4` |
| 5 | `m63_div_nonneg` | `OrderedField` Algebraic Lemma | `57454–57457` | `(0 : F) ≤ a / b` |
| 6 | `m63_neg_div` | `OrderedField` Algebraic Lemma | `57459–57460` | `(-a) / b = -(a / b)` |
| 7 | `m63_add_div` | `OrderedField` Algebraic Lemma | `57462–57463` | `(a + b) / c = a / c + b / c` |
| 8 | `m63_sub_div` | `OrderedField` Algebraic Lemma | `57465–57466` | `(a - b) / c = a / c - b / c` |
| 9 | `m63_mul_div_assoc` | `OrderedField` Algebraic Lemma | `57468–57469` | `a * (b / c) = (a * b) / c` |
| 10 | `m63_div_mul_eq_mul_div` | `OrderedField` Algebraic Lemma | `57471–57472` | `(a / b) * c = (a * c) / b` |
| 11 | `m63_inv_mul` | `OrderedField` Algebraic Lemma | `57474–57478` | `inv (a * b) = inv a * inv b` |
| 12 | `m63_div_div_eq_div_mul` | `OrderedField` Algebraic Lemma | `57480–57482` | `(a / b) / c = a / (b * c)` |
| 13 | `m63_mul_div_mul_comm` | `OrderedField` Algebraic Lemma | `57484–57486` | `(a / b) * (c / d) = (a * c) / (b * d)` |
| 14 | `m63_mul_div_mul_cancel_right` | `OrderedField` Algebraic Lemma | `57488–57490` | `(a * k) / (b * k) = a / b` |
| 15 | `m63_div_sub_div` | `OrderedField` Algebraic Lemma | `57492–57502` | `a / b - c / d = (a * d - c * b) / (b * d)` |
| 16 | `m63_div_add_div` | `OrderedField` Algebraic Lemma | `57504–57514` | `a / b + c / d = (a * d + c * b) / (b * d)` |
| 17 | `m63_sq_mul` | `OrderedField` Algebraic Lemma | `57516–57518` | `sq (a * b) = sq a * sq b` |
| 18 | `m63_sq_div` | `OrderedField` Algebraic Lemma | `57520–57522` | `sq (a / b) = sq a / sq b` |
| 19 | `m63_sq_neg` | `OrderedField` Algebraic Lemma | `57524–57526` | `sq (-a) = sq a` |
| 20 | `m63_sq_sub_comm` | `OrderedField` Algebraic Lemma | `57528–57529` | `sq (a - b) = sq (b - a)` |
| 21 | `m63_sq_eq_zero_iff` | `OrderedField` Algebraic Lemma | `57531–57548` | `sq x = 0 ↔ x = 0` |
| 22 | `m63_diff_of_squares` | `OrderedField` Algebraic Lemma | `57550–57556` | `sq x - sq y = (x - y) * (x + y)` |
| 23 | `m63_diff_of_fourth_powers` | `OrderedField` Algebraic Lemma | `57560–57562` | Exact quartic Stefan-Boltzmann factorization: `T_plate^4 - T_sky^4 = (T_plate - T_sky) * ((T_plate + T_sky) * (T_plate^2 + T_sky^2))`. |
| 24 | `m63_completion_of_square_sum_diff` | `OrderedField` Algebraic Lemma | `57567–57591` | Exact zero-calculus completion-of-the-square identity underlying BOTH electrical load matching (`R_load = R_int`) and thermal conductance matching (... |
| 25 | `m63_mul_le_mul_of_nonneg_left` | `OrderedField` Algebraic Lemma | `57593–57597` | `c * a ≤ c * b` |
| 26 | `m63_mul_le_mul_of_nonneg_right` | `OrderedField` Algebraic Lemma | `57599–57602` | `a * c ≤ b * c` |
| 27 | `m63_div_lt_div_of_pos` | `OrderedField` Algebraic Lemma | `57604–57607` | `a / c < b / c` |
| 28 | `m63_strict_mono_lt_iff` | `OrderedField` Algebraic Lemma | `57609–57623` | `f x < f y ↔ x < y` |
| 29 | `invented_kelvin_planck_isothermal_darkness_zero_power_nogo` | **Theorem 63.1** | `57637–57679` | Kelvin–Planck Isothermal Single-Bath Darkness No-Go Theorem. In complete nighttime darkness with zero radiative cold-sky access, any steady-state harvester... |
| 30 | `invented_atmospheric_window_selective_ir_radiative_net_flux` | **Theorem 63.2** | `57701–57728` | `8–13 μm` Atmospheric-Window Quartic Stefan–Boltzmann Radiative Cold-Sky Escape. Coupling a selective mid-infrared emitter (`ε_win > 0`, area `A_emit > 0`,... |
| 31 | `invented_cold_sky_passive_subambient_cooling_equilibrium` | **Theorem 63.3** | `57747–57807` | Passive Sub-Ambient Cold-Plate Equilibrium in Pitch Darkness. Coupling warm night air (`T_amb`) via convection conductance `K_air > 0` to a selective IR... |
| 32 | `invented_vacuum_wind_shield_parasitic_suppression_gain` | **Theorem 63.4** | `57817–57874` | IR-Transparent Convection Wind-Shield Sub-Ambient Depression Amplification. Suppressing parasitic air convection from `K_air_bare` down to `K_air_shield`... |
| 33 | `invented_cold_sky_nighttime_optimal_power_and_load_matching` | **Theorem 63.5** | `57897–58133` | Continuous Nighttime DC Power Harvesting & Dual Thermal-Electrical Impedance Matching. Coupling a Seebeck thermoelectric generator (`alpha_S ≠ 0`, internal... |
| 34 | `invented_finite_fin_parasitic_bypass_effective_thevenin_conductance` | **Theorem 63.6** | `58146–58239` | 2-Node Finite Ambient Fin (`K_fin`) + Parasitic Convective Bypass (`K_par`) Exact Thermal Thévenin Reduction. In practical nighttime hardware with finite... |
| 35 | `m63_peltier_alpha_mul_current` | `OrderedField` Algebraic Lemma | `58288–58292` | `S.alpha_S * m63_peltierCurrent S = (sq S.alpha_S / (S.R_int + S.R_load)) * (S.T_amb - S.T_plate)` |
| 36 | `m63_peltier_first_law_core` | Structural Physics Lemma | `58294–58337` | `m63_peltierAirHeatIn S = m63_peltierElecPower S + m63_peltierSkyRadOut S` |
| 37 | `invented_cold_sky_peltier_coupled_first_and_second_law` | **Theorem 63.7** | `58355–58583` | Peltier Back-Action Self-Consistent Coupled Harvester First Law, Second Law & Cold-Sky Dark Carnot Limit. For ANY non-negative steady-state plate... |
| 38 | `invented_peltier_backaction_open_vs_loaded_plate_warming` | **Theorem 63.8** | `58597–58695` | Peltier + Half-Joule Closed-Circuit Plate Warming & Dimensionless `ZT` Effective Conductance. Closing the electrical load on a nighttime cold-sky harvester... |
| 39 | `invented_thermoradiative_photodiode_dark_power_generation` | **Theorem 63.9** | `58734–58967` | Negative-Illumination Thermoradiative (`TR`) Photodiode Dark Power & Photonic Gouy–Stodola Second Law. A warm narrow-bandgap `p-n` junction (`E_ph > 0`,... |
| 40 | `invented_thermoradiative_midpoint_bias_constructive_witness` | **Theorem 63.10** | `58979–59079` | Constructive Closed-Form Half-Open-Circuit Nighttime Thermoradiative Bias Witness. In the radiative limit (`I_nr = 0`), setting... |
| 41 | `invented_twenty_four_hour_solar_plus_cold_sky_continuous_harvesting` | **Theorem 63.11** | `59106–59218` | 24-Hour Round-the-Clock Day-Solar + Night-Radiative Uninterrupted Power Theorem. Coupling a selective dual-band solar/IR plate to an ambient fin (`T_amb`)... |
| 42 | `invented_nighttime_cold_sky_supercapacitor_dark_charging_conservation` | **Theorem 63.12** | `59232–59330` | Nighttime Cold-Sky Array Implicit-Midpoint Supercapacitor Dark-Charging Theorem. Driving an energy-storage supercapacitor (`C_store > 0`, initial voltage... |

### Detailed Theorem-by-Theorem Reference

#### 5.1 `m63_ne_of_lt` — `OrderedField` Algebraic Lemma (Lines `57438–57439`, Slice `L9–L10`)

```lean
theorem m63_ne_of_lt {a b : F} (h : a < b) : a ≠ b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_ne_of_lt {a b : F} (h : a < b) : a ≠ b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.2 `m63_two_mul` — `OrderedField` Algebraic Lemma (Lines `57441–57445`, Slice `L12–L16`)

```lean
theorem m63_two_mul (x : F) : (2 : F) * x = x + x
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_two_mul (x : F) : (2 : F) * x = x + x` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 4-line `Init`-only proof using explicit `calc` equational chain.

#### 5.3 `m63_mul_two` — `OrderedField` Algebraic Lemma (Lines `57447–57448`, Slice `L18–L19`)

```lean
theorem m63_mul_two (x : F) : x * (2 : F) = x + x
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_mul_two (x : F) : x * (2 : F) = x + x` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m63_two_mul`.

#### 5.4 `m63_two_mul_two` — `OrderedField` Algebraic Lemma (Lines `57450–57452`, Slice `L21–L23`)

```lean
theorem m63_two_mul_two : (2 : F) * 2 = 4
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_two_mul_two : (2 : F) * 2 = 4` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m63_two_mul`.

#### 5.5 `m63_div_nonneg` — `OrderedField` Algebraic Lemma (Lines `57454–57457`, Slice `L25–L28`)

```lean
theorem m63_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.6 `m63_neg_div` — `OrderedField` Algebraic Lemma (Lines `57459–57460`, Slice `L30–L31`)

```lean
theorem m63_neg_div (a b : F) : (-a) / b = -(a / b)
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_neg_div (a b : F) : (-a) / b = -(a / b)` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.7 `m63_add_div` — `OrderedField` Algebraic Lemma (Lines `57462–57463`, Slice `L33–L34`)

```lean
theorem m63_add_div (a b c : F) : (a + b) / c = a / c + b / c
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_add_div (a b c : F) : (a + b) / c = a / c + b / c` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.8 `m63_sub_div` — `OrderedField` Algebraic Lemma (Lines `57465–57466`, Slice `L36–L37`)

```lean
theorem m63_sub_div (a b c : F) : (a - b) / c = a / c - b / c
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_sub_div (a b c : F) : (a - b) / c = a / c - b / c` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.9 `m63_mul_div_assoc` — `OrderedField` Algebraic Lemma (Lines `57468–57469`, Slice `L39–L40`)

```lean
theorem m63_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.10 `m63_div_mul_eq_mul_div` — `OrderedField` Algebraic Lemma (Lines `57471–57472`, Slice `L42–L43`)

```lean
theorem m63_div_mul_eq_mul_div (a b c : F) : (a / b) * c = (a * c) / b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_div_mul_eq_mul_div (a b c : F) : (a / b) * c = (a * c) / b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.11 `m63_inv_mul` — `OrderedField` Algebraic Lemma (Lines `57474–57478`, Slice `L45–L49`)

```lean
theorem m63_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : inv (a * b) = inv a * inv b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 3-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`).

#### 5.12 `m63_div_div_eq_div_mul` — `OrderedField` Algebraic Lemma (Lines `57480–57482`, Slice `L51–L53`)

```lean
theorem m63_div_div_eq_div_mul (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c)
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_div_div_eq_div_mul (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) : (a / b) / c = a / (b * c)` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m63_inv_mul`.

#### 5.13 `m63_mul_div_mul_comm` — `OrderedField` Algebraic Lemma (Lines `57484–57486`, Slice `L55–L57`)

```lean
theorem m63_mul_div_mul_comm (a : F) {b : F} (c : F) {d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d)
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_mul_div_mul_comm (a : F) {b : F} (c : F) {d : F} (hb : b ≠ 0) (hd : d ≠ 0) : (a / b) * (c / d) = (a * c) / (b * d)` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m63_inv_mul`.

#### 5.14 `m63_mul_div_mul_cancel_right` — `OrderedField` Algebraic Lemma (Lines `57488–57490`, Slice `L59–L61`)

```lean
theorem m63_mul_div_mul_cancel_right (a b : F) {k : F} (hb : b ≠ 0) (hk : k ≠ 0) :
    (a * k) / (b * k) = a / b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_mul_div_mul_cancel_right (a b : F) {k : F} (hb : b ≠ 0) (hk : k ≠ 0) : (a * k) / (b * k) = a / b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m63_mul_div_mul_comm`.

#### 5.15 `m63_div_sub_div` — `OrderedField` Algebraic Lemma (Lines `57492–57502`, Slice `L63–L73`)

```lean
theorem m63_div_sub_div (a : F) {b : F} (c : F) {d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d)
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_div_sub_div (a : F) {b : F} (c : F) {d : F} (hb : b ≠ 0) (hd : d ≠ 0) : a / b - c / d = (a * d - c * b) / (b * d)` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 9-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), explicit `calc` equational chain.

#### 5.16 `m63_div_add_div` — `OrderedField` Algebraic Lemma (Lines `57504–57514`, Slice `L75–L85`)

```lean
theorem m63_div_add_div (a : F) {b : F} (c : F) {d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d)
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_div_add_div (a : F) {b : F} (c : F) {d : F} (hb : b ≠ 0) (hd : d ≠ 0) : a / b + c / d = (a * d + c * b) / (b * d)` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 9-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), explicit `calc` equational chain.

#### 5.17 `m63_sq_mul` — `OrderedField` Algebraic Lemma (Lines `57516–57518`, Slice `L87–L89`)

```lean
theorem m63_sq_mul (a b : F) : sq (a * b) = sq a * sq b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_sq_mul (a b : F) : sq (a * b) = sq a * sq b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.18 `m63_sq_div` — `OrderedField` Algebraic Lemma (Lines `57520–57522`, Slice `L91–L93`)

```lean
theorem m63_sq_div (a : F) {b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_sq_div (a : F) {b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m63_mul_div_mul_comm`.

#### 5.19 `m63_sq_neg` — `OrderedField` Algebraic Lemma (Lines `57524–57526`, Slice `L95–L97`)

```lean
theorem m63_sq_neg (a : F) : sq (-a) = sq a
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_sq_neg (a : F) : sq (-a) = sq a` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.20 `m63_sq_sub_comm` — `OrderedField` Algebraic Lemma (Lines `57528–57529`, Slice `L99–L100`)

```lean
theorem m63_sq_sub_comm (a b : F) : sq (a - b) = sq (b - a)
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_sq_sub_comm (a b : F) : sq (a - b) = sq (b - a)` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m63_sq_neg`.

#### 5.21 `m63_sq_eq_zero_iff` — `OrderedField` Algebraic Lemma (Lines `57531–57548`, Slice `L102–L119`)

```lean
theorem m63_sq_eq_zero_iff {x : F} : sq x = 0 ↔ x = 0
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_sq_eq_zero_iff {x : F} : sq x = 0 ↔ x = 0` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 17-line `Init`-only proof using sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`). Invokes `m63_ne_of_lt`.

#### 5.22 `m63_diff_of_squares` — `OrderedField` Algebraic Lemma (Lines `57550–57556`, Slice `L121–L127`)

```lean
theorem m63_diff_of_squares (x y : F) : sq x - sq y = (x - y) * (x + y)
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_diff_of_squares (x y : F) : sq x - sq y = (x - y) * (x + y)` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 6-line `Init`-only proof using explicit `calc` equational chain.

#### 5.23 `m63_diff_of_fourth_powers` — `OrderedField` Algebraic Lemma (Lines `57560–57562`, Slice `L131–L133`)

```lean
theorem m63_diff_of_fourth_powers (a b : F) :
    sq (sq a) - sq (sq b) = (a - b) * ((a + b) * (sq a + sq b))
```

- **Physical & Mathematical Statement**: Exact quartic Stefan-Boltzmann factorization: `T_plate^4 - T_sky^4 = (T_plate - T_sky) * ((T_plate + T_sky) * (T_plate^2 + T_sky^2))`.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m63_diff_of_squares`.

#### 5.24 `m63_completion_of_square_sum_diff` — `OrderedField` Algebraic Lemma (Lines `57567–57591`, Slice `L138–L162`)

```lean
theorem m63_completion_of_square_sum_diff (a b : F) :
    sq (a + b) - 4 * (a * b) = sq (a - b)
```

- **Physical & Mathematical Statement**: Exact zero-calculus completion-of-the-square identity underlying BOTH electrical load matching (`R_load = R_int`) and thermal conductance matching (`K_teg = K_sky`): `(a + b)^2 - 4 * (a * b) = (a - b)^2`.
- **Proof Mechanism**: Constructive 23-line `Init`-only proof using explicit `calc` equational chain. Invokes `m63_two_mul`, `m63_diff_of_squares`, `m63_two_mul_two`.

#### 5.25 `m63_mul_le_mul_of_nonneg_left` — `OrderedField` Algebraic Lemma (Lines `57593–57597`, Slice `L164–L168`)

```lean
theorem m63_mul_le_mul_of_nonneg_left {a b c : F} (hc : (0 : F) ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_mul_le_mul_of_nonneg_left {a b c : F} (hc : (0 : F) ≤ c) (hab : a ≤ b) : c * a ≤ c * b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 3-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `hyst_sub_nonneg_iff`.

#### 5.26 `m63_mul_le_mul_of_nonneg_right` — `OrderedField` Algebraic Lemma (Lines `57599–57602`, Slice `L170–L173`)

```lean
theorem m63_mul_le_mul_of_nonneg_right {a b c : F} (hc : (0 : F) ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_mul_le_mul_of_nonneg_right {a b c : F} (hc : (0 : F) ≤ c) (hab : a ≤ b) : a * c ≤ b * c` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m63_mul_le_mul_of_nonneg_left`.

#### 5.27 `m63_div_lt_div_of_pos` — `OrderedField` Algebraic Lemma (Lines `57604–57607`, Slice `L175–L178`)

```lean
theorem m63_div_lt_div_of_pos {a b c : F} (hc : (0 : F) < c) (hab : a < b) :
    a / c < b / c
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_div_lt_div_of_pos {a b c : F} (hc : (0 : F) < c) (hab : a < b) : a / c < b / c` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.28 `m63_strict_mono_lt_iff` — `OrderedField` Algebraic Lemma (Lines `57609–57623`, Slice `L180–L194`)

```lean
theorem m63_strict_mono_lt_iff {f : F → F}
    (hmono : ∀ x y : F, x < y → f x < f y) (x y : F) :
    f x < f y ↔ x < y
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_strict_mono_lt_iff {f : F → F} (hmono : ∀ x y : F, x < y → f x < f y) (x y : F) : f x < f y ↔ x < y` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 12-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.29 `invented_kelvin_planck_isothermal_darkness_zero_power_nogo` — **Theorem 63.1** (Lines `57637–57679`, Slice `L208–L250`)

```lean
theorem invented_kelvin_planck_isothermal_darkness_zero_power_nogo
    {T_amb T_sink Q_air_in Q_sink_out P_load : F}
    (hT_amb : (0 : F) < T_amb)
    (h_isothermal : T_sink = T_amb)
    (h_first_law : Q_air_in = P_load + Q_sink_out)
    (h_clausius : (0 : F) ≤ Q_sink_out / T_sink - Q_air_in / T_amb) :
    let dS_univ := Q_sink_out / T_sink - Q_air_in / T_amb
    dS_univ = -(P_load / T_amb) ∧
    P_load ≤ 0 ∧
    (∀ R_load I_load : F, (0 : F) < R_load → P_load = R_load * sq I_load →
      P_load = 0 ∧ I_load = 0)
```

- **Physical & Mathematical Statement**: **Theorem 63.1 (`invented_kelvin_planck_isothermal_darkness_zero_power_nogo`)**: **Kelvin–Planck Isothermal Single-Bath Darkness No-Go Theorem**. In complete nighttime darkness with **zero radiative cold-sky access**, any steady-state harvester coupled solely to ambient air at `T_amb > 0` and an isothermal local sink `T_sink = T_amb` obeying First-Law energy conservation (`Q_air_in = P_load + Q_sink_out`) and Clausius's Second Law (`0 ≤ Q_sink_out / T_sink - Q_air_in / T_amb`) satisfies: 1. Exact entropy-power duality `ΔS_univ = -(P_load / T_amb)`, 2. **Strict Kelvin–Planck no-go**: `P_load ≤ 0` (zero positive DC electrical output!), 3. For any passive resistive load `P_load = R_load * I_load^2` with `R_load > 0`, both `P_load = 0` and `I_load = 0` vanish identically.
- **Proof Mechanism**: Constructive 32-line `Init`-only proof using sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), explicit `calc` equational chain. Invokes `m63_sub_div`, `m63_neg_div`, `m63_mul_le_mul_of_nonneg_right`, `hyst_le_antisymm`, `m63_sq_eq_zero_iff`.

#### 5.30 `invented_atmospheric_window_selective_ir_radiative_net_flux` — **Theorem 63.2** (Lines `57701–57728`, Slice `L272–L299`)

```lean
theorem invented_atmospheric_window_selective_ir_radiative_net_flux
    {eps_win sigma_SB A_emit T_plate T_sky : F}
    (heps : (0 : F) < eps_win) (hsigma : (0 : F) < sigma_SB) (hA : (0 : F) < A_emit)
    (hT_sky : (0 : F) < T_sky) (hT_lt : T_sky < T_plate) :
    m63_radWindowNetFlux eps_win sigma_SB A_emit T_plate T_sky =
      m63_radSkyEffConductance eps_win sigma_SB A_emit T_plate T_sky * (T_plate - T_sky) ∧
    (0 : F) < m63_radSkyEffConductance eps_win sigma_SB A_emit T_plate T_sky ∧
    (0 : F) < m63_radWindowNetFlux eps_win sigma_SB A_emit T_plate T_sky
```

- **Physical & Mathematical Statement**: **Theorem 63.2 (`invented_atmospheric_window_selective_ir_radiative_net_flux`)**: **`8–13 μm` Atmospheric-Window Quartic Stefan–Boltzmann Radiative Cold-Sky Escape**. Coupling a selective mid-infrared emitter (`ε_win > 0`, area `A_emit > 0`, Stefan–Boltzmann constant `σ_SB > 0`) through the transparent `8–13 μm` atmospheric window to `3 K` outer space (`0 < T_sky < T_plate`) breaks the single-bath hypothesis in complete darkness: 1. Exact quartic conductance factorization `Q_rad_win = K_sky_eff * (T_plate - T_sky)` (zero linearization approximation!), 2. Strictly positive effective radiative sky conductance `0 < K_sky_eff`, 3. Strictly positive net upward infrared cooling flux `0 < Q_rad_win` in pitch darkness.
- **Proof Mechanism**: Constructive 20-line `Init`-only proof using sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`). Invokes `m63_radSkyEffConductance`, `m63_radWindowNetFlux`, `m63_diff_of_fourth_powers`.

#### 5.31 `invented_cold_sky_passive_subambient_cooling_equilibrium` — **Theorem 63.3** (Lines `57747–57807`, Slice `L318–L378`)

```lean
theorem invented_cold_sky_passive_subambient_cooling_equilibrium
    {K_air K_sky T_amb T_sky : F}
    (hK_air : (0 : F) < K_air) (hK_sky : (0 : F) < K_sky)
    (hT_sky : (0 : F) < T_sky) (hT_lt : T_sky < T_amb) :
    let T_plate := m63_coldPlateEquilibriumTemp K_air K_sky T_amb T_sky
    K_air * (T_amb - T_plate) = K_sky * (T_plate - T_sky) ∧
    T_amb - T_plate = (K_sky / (K_air + K_sky)) * (T_amb - T_sky) ∧
    T_plate - T_sky = (K_air / (K_air + K_sky)) * (T_amb - T_sky) ∧
    T_sky < T_plate ∧
    T_plate < T_amb ∧
    (0 : F) < T_amb - T_plate
```

- **Physical & Mathematical Statement**: **Theorem 63.3 (`invented_cold_sky_passive_subambient_cooling_equilibrium`)**: **Passive Sub-Ambient Cold-Plate Equilibrium in Pitch Darkness**. Coupling warm night air (`T_amb`) via convection conductance `K_air > 0` to a selective IR emitter coupled (`K_sky > 0`) to `0 < T_sky < T_amb` passively cools the emitter strictly below ambient air temperature (`T_sky < T_plate < T_amb`) with zero fuel and zero input work: 1. Exact steady-state dark heat balance `K_air * (T_amb - T_plate) = K_sky * (T_plate - T_sky)`, 2. Exact sub-ambient temperature drop `T_amb - T_plate = (K_sky / (K_air + K_sky)) * (T_amb - T_sky)`, 3. Exact elevation above cold sky `T_plate - T_sky = (K_air / (K_air + K_sky)) * (T_amb - T_sky)`, 4. Strict sub-ambient sandwiching `T_sky < T_plate ∧ T_plate < T_amb` and `0 < T_amb - T_plate`.
- **Proof Mechanism**: Constructive 50-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m63_coldPlateEquilibriumTemp`, `m63_div_mul_eq_mul_div`, `m63_mul_div_assoc`.

#### 5.32 `invented_vacuum_wind_shield_parasitic_suppression_gain` — **Theorem 63.4** (Lines `57817–57874`, Slice `L388–L445`)

```lean
theorem invented_vacuum_wind_shield_parasitic_suppression_gain
    {K_air_shield K_air_bare K_sky T_amb T_sky : F}
    (hK_sh : (0 : F) < K_air_shield) (hK_lt : K_air_shield < K_air_bare)
    (hK_sky : (0 : F) < K_sky) (hT_sky : (0 : F) < T_sky) (hT_lt : T_sky < T_amb) :
    let T_plate_shield := m63_coldPlateEquilibriumTemp K_air_shield K_sky T_amb T_sky
    let T_plate_bare := m63_coldPlateEquilibriumTemp K_air_bare K_sky T_amb T_sky
    (T_amb - T_plate_shield) - (T_amb - T_plate_bare) =
      ((K_sky * (K_air_bare - K_air_shield)) /
        ((K_air_shield + K_sky) * (K_air_bare + K_sky))) * (T_amb - T_sky) ∧
    T_plate_shield < T_plate_bare ∧
    T_amb - T_plate_bare < T_amb - T_plate_shield
```

- **Physical & Mathematical Statement**: **Theorem 63.4 (`invented_vacuum_wind_shield_parasitic_suppression_gain`)**: **IR-Transparent Convection Wind-Shield Sub-Ambient Depression Amplification**. Suppressing parasitic air convection from `K_air_bare` down to `K_air_shield` (`0 < K_air_shield < K_air_bare`) via an `8–13 μm` IR-transparent polyethylene/vacuum shield at fixed sky conductance `K_sky > 0` and `T_sky < T_amb` deepens the sub-ambient drop by the exact positive amount `(T_amb - T_plate_shield) - (T_amb - T_plate_bare) = ((K_sky * (K_air_bare - K_air_shield)) / ((K_air_shield + K_sky) * (K_air_bare + K_sky))) * (T_amb - T_sky) > 0`, driving `T_plate_shield < T_plate_bare`.
- **Proof Mechanism**: Constructive 47-line `Init`-only proof using strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`). Invokes `invented_cold_sky_passive_subambient_cooling_equilibrium`, `m63_div_sub_div`, `m63_coldPlateEquilibriumTemp`.

#### 5.33 `invented_cold_sky_nighttime_optimal_power_and_load_matching` — **Theorem 63.5** (Lines `57897–58133`, Slice `L468–L704`)

```lean
theorem invented_cold_sky_nighttime_optimal_power_and_load_matching
    {alpha_S R_int R_load K_teg K_sky T_amb T_sky : F}
    (h_alpha : alpha_S ≠ 0)
    (hR_int : (0 : F) < R_int) (hR_load : (0 : F) < R_load)
    (hK_teg : (0 : F) < K_teg) (hK_sky : (0 : F) < K_sky)
    (hT_sky : (0 : F) < T_sky) (hT_lt : T_sky < T_amb) :
    let T_cold := m63_coldPlateEquilibriumTemp K_teg K_sky T_amb T_sky
    let V_oc_dark := alpha_S * (T_amb - T_cold)
    let P_load := R_load * sq (V_oc_dark / (R_int + R_load))
    let P_elec_max := sq V_oc_dark / (4 * R_int)
    let G_flux := K_teg * sq (T_amb - T_cold)
    let G_flux_max := (K_sky * sq (T_amb - T_sky)) / 4
    let P_dark_global_max := (sq alpha_S * G_flux_max) / (4 * (R_int * K_teg))
    (V_oc_dark = alpha_S * ((K_sky / (K_teg + K_sky)) * (T_amb - T_sky)) ∧ V_oc_dark ≠ 0) ∧
    (P_elec_max - P_load =
      (sq V_oc_dark * sq (R_load - R_int)) / ((4 * R_int) * sq (R_int + R_load))) ∧
    ((0 : F) < P_load ∧ P_load ≤ P_elec_max ∧ (P_load = P_elec_max ↔ R_load = R_int)) ∧
    (G_flux_max - G_flux =
      (K_sky * sq (T_amb - T_sky) * sq (K_teg - K_sky)) / (4 * sq (K_teg + K_sky))) ∧
    (G_flux ≤ G_flux_max ∧ (G_flux = G_flux_max ↔ K_teg = K_sky) ∧
      P_load ≤ P_dark_global_max ∧
      (P_load = P_dark_global_max ↔ (R_load = R_int ∧ K_teg = K_sky)))
```

- **Physical & Mathematical Statement**: **Theorem 63.5 (`invented_cold_sky_nighttime_optimal_power_and_load_matching`)**: **Continuous Nighttime DC Power Harvesting & Dual Thermal-Electrical Impedance Matching**. Coupling a Seebeck thermoelectric generator (`alpha_S ≠ 0`, internal resistance `R_int > 0`, internal thermal conductance `K_teg > 0`) between ambient air (`T_amb`) and the radiative cold-sky plate (`K_sky > 0` to `T_sky < T_amb`) driving electrical load `R_load > 0`: 1. **Exact Nighttime Open-Circuit Voltage**: `V_oc_dark = alpha_S * ((K_sky / (K_teg + K_sky)) * (T_amb - T_sky)) ≠ 0`, 2. **Zero-Calculus Electrical Completion of the Square**: `P_elec_max - P_load = (sq V_oc_dark * sq (R_load - R_int)) / ((4 * R_int) * sq (R_int + R_load))`, proving `0 < P_load ≤ P_elec_max = sq V_oc_dark / (4 * R_int)` with equality **iff `R_load = R_int`**, 3. **Zero-Calculus Thermal Impedance Matching (`K_teg = K_sky`)**: The thermal gradient-flux product `G_flux = K_teg * sq (T_amb - T_cold)` satisfies `G_flux_max - G_flux = (K_sky * sq (T_amb - T_sky) * sq (K_teg - K_sky)) / (4 * sq (K_teg + K_sky))` where `G_flux_max = (K_sky * sq (T_amb - T_sky)) / 4`, proving `G_flux ≤ G_flux_max` with unique maximum **iff `K_teg = K_sky`**, 4. **Global Dual-Matched Nighttime Power Ceiling (`Z * K_sky * ΔT_sky^2 / 16`)**: For fixed TEG material invariant `R_K_prod = R_int * K_teg`, harvested power satisfies `P_load ≤ P_dark_global_max = (sq alpha_S * G_flux_max) / (4 * (R_int * K_teg))` with equality **iff `R_load = R_int ∧ K_teg = K_sky`**.
- **Proof Mechanism**: Constructive 215-line `Init`-only proof using sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `invented_cold_sky_passive_subambient_cooling_equilibrium`, `m63_coldPlateEquilibriumTemp`, `m63_sq_div`, `m63_mul_div_assoc`, `m63_div_sub_div`, `m63_completion_of_square_sum_diff`, `hyst_sub_nonneg_iff`.

#### 5.34 `invented_finite_fin_parasitic_bypass_effective_thevenin_conductance` — **Theorem 63.6** (Lines `58146–58239`, Slice `L717–L810`)

```lean
theorem invented_finite_fin_parasitic_bypass_effective_thevenin_conductance
    {alpha_S R_int K_fin K_teg K_par K_sky T_amb T_sky : F}
    (h_alpha : alpha_S ≠ 0) (hR_int : (0 : F) < R_int)
    (hK_fin : (0 : F) < K_fin) (hK_teg : (0 : F) < K_teg)
    (hK_par : (0 : F) ≤ K_par) (hK_sky : (0 : F) < K_sky)
    (hT_lt : T_sky < T_amb) :
    let D := K_fin * (K_teg + K_par + K_sky) + K_teg * (K_par + K_sky)
    let T_h := T_amb - ((K_teg * K_sky) / D) * (T_amb - T_sky)
    let T_c := T_amb - (((K_fin + K_teg) * K_sky) / D) * (T_amb - T_sky)
    let P_matched := sq (alpha_S * (T_h - T_c)) / (4 * R_int)
    K_fin * (T_amb - T_h) = K_teg * (T_h - T_c) ∧
    K_teg * (T_h - T_c) + K_par * (T_amb - T_c) = K_sky * (T_c - T_sky) ∧
    T_h - T_c = ((K_fin * K_sky) / D) * (T_amb - T_sky) ∧
    T_sky < T_c ∧ T_c < T_h ∧ T_h < T_amb ∧
    (0 : F) < P_matched
```

- **Physical & Mathematical Statement**: **Theorem 63.6 (`invented_finite_fin_parasitic_bypass_effective_thevenin_conductance`)**: **2-Node Finite Ambient Fin (`K_fin`) + Parasitic Convective Bypass (`K_par`) Exact Thermal Thévenin Reduction**. In practical nighttime hardware with finite ambient air-fin conductance `K_fin > 0`, TEG conductance `K_teg > 0`, parasitic air-to-plate convective leak `K_par ≥ 0`, and radiative sky conductance `K_sky > 0` (`T_sky < T_amb`): 1. Exact 2-node thermal balances hold at both hot junction `T_h` and cold emitter `T_c`, 2. Exact internal TEG junction drop `T_h - T_c = ((K_fin * K_sky) / (K_fin * (K_teg + K_par + K_sky) + K_teg * (K_par + K_sky))) * (T_amb - T_sky)`, 3. Strict 4-level temperature ordering `T_sky < T_c ∧ T_c < T_h ∧ T_h < T_amb` and strictly positive harvested nighttime matched DC power `0 < sq (alpha_S * (T_h - T_c)) / (4 * R_int)`.
- **Proof Mechanism**: Constructive 79-line `Init`-only proof using sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m63_sub_div`, `m63_mul_div_assoc`, `m63_add_div`.

#### 5.35 `m63_peltier_alpha_mul_current` — `OrderedField` Algebraic Lemma (Lines `58288–58292`, Slice `L859–L863`)

```lean
theorem m63_peltier_alpha_mul_current (S : m63_PeltierColdSkyHarvesterState F) :
    S.alpha_S * m63_peltierCurrent S =
      (sq S.alpha_S / (S.R_int + S.R_load)) * (S.T_amb - S.T_plate)
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_peltier_alpha_mul_current (S : m63_PeltierColdSkyHarvesterState F) : S.alpha_S * m63_peltierCurrent S = (sq S.alpha_S / (S.R_int + S.R_load)) * (S.T_amb - S.T_plate)` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m63_peltierCurrent`, `m63_mul_div_assoc`, `m63_div_mul_eq_mul_div`.

#### 5.36 `m63_peltier_first_law_core` — Structural Physics Lemma (Lines `58294–58337`, Slice `L865–L908`)

```lean
theorem m63_peltier_first_law_core (S : m63_PeltierColdSkyHarvesterState F) :
    m63_peltierAirHeatIn S = m63_peltierElecPower S + m63_peltierSkyRadOut S
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m63_peltier_first_law_core (S : m63_PeltierColdSkyHarvesterState F) : m63_peltierAirHeatIn S = m63_peltierElecPower S + m63_peltierSkyRadOut S` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 42-line `Init`-only proof using strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m63_peltierCurrent`, `m63_add_div`, `m63_mul_two`, `m63_peltierAirHeatIn`, `m63_peltierSkyRadOut`, `m63_peltierElecPower`.

#### 5.37 `invented_cold_sky_peltier_coupled_first_and_second_law` — **Theorem 63.7** (Lines `58355–58583`, Slice `L926–L1154`)

```lean
theorem invented_cold_sky_peltier_coupled_first_and_second_law
    (S : m63_PeltierColdSkyHarvesterState F) :
    let Q_air_in := m63_peltierAirHeatIn S
    let Q_sky_out := m63_peltierSkyRadOut S
    let P_elec := m63_peltierElecPower S
    let I := m63_peltierCurrent S
    let dS_univ := m63_peltierUniverseEntropy S
    (S.T_sky < S.T_plate ∧ S.T_plate < S.T_amb) ∧
    (Q_air_in = P_elec + Q_sky_out) ∧
    ((0 : F) < P_elec ∧ (0 : F) < Q_sky_out ∧ (0 : F) < Q_air_in) ∧
    (dS_univ =
        (S.K_sky * sq (S.T_plate - S.T_sky)) / (S.T_sky * S.T_plate) +
        (S.K_teg * sq (S.T_amb - S.T_plate) +
          ((S.R_int * sq I) / 2) * (S.T_amb + S.T_plate)) / (S.T_plate * S.T_amb) ∧
      (0 : F) ≤ dS_univ ∧ (0 : F) < dS_univ) ∧
    (Q_air_in * ((S.T_amb - S.T_sky) / S.T_amb) - P_elec = S.T_sky * dS_univ ∧
      P_elec ≤ Q_air_in * ((S.T_amb - S.T_sky) / S.T_amb))
```

- **Physical & Mathematical Statement**: **Theorem 63.7 (`invented_cold_sky_peltier_coupled_first_and_second_law`)**: **Peltier Back-Action Self-Consistent Coupled Harvester First Law, Second Law & Cold-Sky Dark Carnot Limit**. For ANY non-negative steady-state plate temperature `T_plate ≥ 0` satisfying the full nonlinear Peltier + half-Joule + Fourier + radiative cold-sky balance: 1. **Emergent Sub-Ambient Operating Window**: `T_sky < T_plate ∧ T_plate < T_amb` emerges automatically (neither Peltier heat pumping nor Joule self-heating can ever erase the sub-ambient drop!), 2. **Exact First-Law Energy Conservation**: `Q_air_in = P_elec + Q_sky_out`, 3. **Strictly Positive Nighttime Harvested DC Power**: `0 < P_elec`, `0 < Q_sky_out`, `0 < Q_air_in`, 4. **Exact 3-Channel Clausius Irreversibility Decomposition & Strict Second Law (`ΔS_univ ≥ 0`)**: Reversible Peltier terms cancel to zero in universe entropy production, leaving a pure sum of radiative, Fourier, and Joule squares (`0 < ΔS_univ` and `0 ≤ ΔS_univ`), 5. **Exact Gouy–Stodola Lost-Work Identity & Cold-Sky Dark Carnot Limit**: `Q_air_in * ((T_amb - T_sky) / T_amb) - P_elec = T_sky * ΔS_univ` and `P_elec ≤ Q_air_in * ((T_amb - T_sky) / T_amb)`.
- **Proof Mechanism**: Constructive 212-line `Init`-only proof using sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m63_peltierAirHeatIn`, `m63_peltierElecPower`, `m63_peltierSkyRadOut`, `m63_peltier_first_law_core`, `m63_peltierCurrent`, `m63_peltier_alpha_mul_current`, `m63_div_nonneg`.

#### 5.38 `invented_peltier_backaction_open_vs_loaded_plate_warming` — **Theorem 63.8** (Lines `58597–58695`, Slice `L1168–L1266`)

```lean
theorem invented_peltier_backaction_open_vs_loaded_plate_warming
    (S : m63_PeltierColdSkyHarvesterState F)
    {T_m : F} (hT_m : (0 : F) < T_m) :
    let T_plate_oc := m63_coldPlateEquilibriumTemp S.K_teg S.K_sky S.T_amb S.T_sky
    let I := m63_peltierCurrent S
    let ZT_m := (sq S.alpha_S * T_m) / (S.R_int * S.K_teg)
    (S.K_teg + S.K_sky) * (S.T_plate - T_plate_oc) =
      S.alpha_S * S.T_plate * I + (S.R_int * sq I) / 2 ∧
    T_plate_oc < S.T_plate ∧
    S.T_plate < S.T_amb ∧
    S.K_teg + (sq S.alpha_S * T_m) / (S.R_int + S.R_int) = S.K_teg * (1 + ZT_m / 2) ∧
    S.K_teg < S.K_teg * (1 + ZT_m / 2)
```

- **Physical & Mathematical Statement**: **Theorem 63.8 (`invented_peltier_backaction_open_vs_loaded_plate_warming`)**: **Peltier + Half-Joule Closed-Circuit Plate Warming & Dimensionless `ZT` Effective Conductance**. Closing the electrical load on a nighttime cold-sky harvester (`S`) shifts the cold-plate temperature `S.T_plate` relative to its open-circuit sub-ambient minimum `T_plate_oc = (K_teg * T_amb + K_sky * T_sky) / (K_teg + K_sky)` according to: 1. Exact back-action balance `(K_teg + K_sky) * (S.T_plate - T_plate_oc) = alpha_S * S.T_plate * I + (R_int * I^2) / 2 > 0`, 2. Strict bracket `T_plate_oc < S.T_plate ∧ S.T_plate < S.T_amb` (loading warms the cold plate above `T_plate_oc`, yet never collapses the sub-ambient drop!), 3. At matched electrical load (`R_load = R_int`) and reference junction temperature `T_m > 0` (`ZT_m = (alpha_S^2 * T_m) / (R_int * K_teg)`), Peltier heat transport boosts effective TEG thermal conductance to `K_teg * (1 + ZT_m / 2) > K_teg`.
- **Proof Mechanism**: Constructive 87-line `Init`-only proof using sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `invented_cold_sky_peltier_coupled_first_and_second_law`, `m63_coldPlateEquilibriumTemp`, `invented_cold_sky_passive_subambient_cooling_equilibrium`, `m63_peltierCurrent`, `m63_peltier_alpha_mul_current`, `m63_div_nonneg`, `m63_div_div_eq_div_mul`.

#### 5.39 `invented_thermoradiative_photodiode_dark_power_generation` — **Theorem 63.9** (Lines `58734–58967`, Slice `L1305–L1538`)

```lean
theorem invented_thermoradiative_photodiode_dark_power_generation
    {q_e N_0 E_ph I_nr k_B T_amb T_sky v : F} {exp : F → F}
    (hexp : BoltzmannExpLaw exp)
    (hq : (0 : F) < q_e) (hN0 : (0 : F) < N_0) (hEph : (0 : F) < E_ph)
    (hInr : (0 : F) ≤ I_nr) (hkB : (0 : F) < k_B)
    (hT_sky : (0 : F) < T_sky) (hT_lt : T_sky < T_amb)
    (hv_neg : v < 0)
    (h_active :
      m63_trDarkLossCurrent q_e N_0 E_ph I_nr k_B T_amb exp v <
        m63_trNetRadCurrent q_e N_0 E_ph k_B T_amb T_sky exp) :
    let I_rad_net := m63_trNetRadCurrent q_e N_0 E_ph k_B T_amb T_sky exp
    let I_dark := m63_trDarkLossCurrent q_e N_0 E_ph I_nr k_B T_amb exp
    let P_TR := (-v) * (I_rad_net - I_dark v)
    let N_net_v := m63_trPhotonRate N_0 E_ph k_B T_amb (q_e * v) exp -
                   m63_trPhotonRate N_0 E_ph k_B T_sky 0 exp
    let Q_rad_sky := E_ph * N_net_v
    let Q_amb_in := P_TR + Q_rad_sky
    let dS_photonic := Q_rad_sky / T_sky - Q_amb_in / T_amb
    (0 : F) < I_rad_net ∧
    (I_dark 0 = 0 ∧ (0 : F) < I_dark v) ∧
    (0 : F) < P_TR ∧
    q_e * (-v) < E_ph * ((T_amb - T_sky) / T_sky) ∧
    ((0 : F) < dS_photonic ∧
      Q_amb_in * ((T_amb - T_sky) / T_amb) - P_TR = T_sky * dS_photonic ∧
      P_TR ≤ Q_amb_in * ((T_amb - T_sky) / T_amb))
```

- **Physical & Mathematical Statement**: **Theorem 63.9 (`invented_thermoradiative_photodiode_dark_power_generation`)**: **Negative-Illumination Thermoradiative (`TR`) Photodiode Dark Power & Photonic Gouy–Stodola Second Law**. A warm narrow-bandgap `p-n` junction (`E_ph > 0`, `q_e > 0`, `N_0 > 0`, `I_nr ≥ 0`, `BoltzmannExpLaw exp`) at ambient air temperature `T_amb` facing `0 < T_sky < T_amb` through the `8–13 μm` atmospheric window in total darkness satisfies: 1. **Reverse-Sign Net Radiative Photocurrent**: `0 < I_rad_net` (the warm junction emits strictly more infrared photons to `3 K` space than it absorbs), 2. **Dark Opposition Law**: `I_dark 0 = 0` and `0 < I_dark v` at negative bias `v < 0`, 3. **Strictly Positive Nighttime DC Power**: throughout the active negative-bias quadrant (`v < 0` and `I_dark v < I_rad_net`), `P_TR = (-v) * (I_rad_net - I_dark v) > 0`! 4. **Exact Chemical-Potential & Photonic Gouy–Stodola Second Law**: `q_e * (-v) < E_ph * ((T_amb - T_sky) / T_sky)`, strictly positive photonic entropy production `0 < ΔS_photonic = Q_rad_sky / T_sky - Q_amb_in / T_amb`, exact Gouy–Stodola lost-work balance `Q_amb_in * ((T_amb - T_sky) / T_amb) - P_TR = T_sky * ΔS_photonic`, and Carnot efficiency ceiling `P_TR ≤ Q_amb_in * ((T_amb - T_sky) / T_amb)`.
- **Proof Mechanism**: Constructive 209-line `Init`-only proof using axiomatic `BoltzmannExpLaw` exponential homomorphism and strict monotonicity, strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m63_neg_div`, `m63_div_sub_div`, `m63_trNetRadCurrent`, `m63_trPhotonRate`, `m63_trDarkLossCurrent`, `m63_div_lt_div_of_pos`, `hyst_sub_nonneg_iff`.

#### 5.40 `invented_thermoradiative_midpoint_bias_constructive_witness` — **Theorem 63.10** (Lines `58979–59079`, Slice `L1550–L1650`)

```lean
theorem invented_thermoradiative_midpoint_bias_constructive_witness
    {q_e N_0 E_ph k_B T_amb T_sky : F} {exp : F → F}
    (hexp : BoltzmannExpLaw exp)
    (hq : (0 : F) < q_e) (hN0 : (0 : F) < N_0) (hEph : (0 : F) < E_ph)
    (hkB : (0 : F) < k_B) (hT_sky : (0 : F) < T_sky) (hT_lt : T_sky < T_amb) :
    let v_oc := -((E_ph * (T_amb - T_sky)) / (q_e * T_sky))
    let v_half := v_oc / 2
    let I_rad_net := m63_trNetRadCurrent q_e N_0 E_ph k_B T_amb T_sky exp
    let I_dark := m63_trDarkLossCurrent q_e N_0 E_ph 0 k_B T_amb exp
    (v_oc < 0 ∧ I_rad_net - I_dark v_oc = 0) ∧
    (v_oc < v_half ∧ v_half < 0 ∧ I_dark v_half < I_rad_net) ∧
    (0 : F) < (-v_half) * (I_rad_net - I_dark v_half)
```

- **Physical & Mathematical Statement**: **Theorem 63.10 (`invented_thermoradiative_midpoint_bias_constructive_witness`)**: **Constructive Closed-Form Half-Open-Circuit Nighttime Thermoradiative Bias Witness**. In the radiative limit (`I_nr = 0`), setting `v_oc = -((E_ph * (T_amb - T_sky)) / (q_e * T_sky))` and explicit rational operating point `v_half = v_oc / 2`: 1. `v_oc < 0` is the exact radiative open-circuit pinch-off voltage (`I_rad_net - I_dark v_oc = 0`), 2. `v_oc < v_half ∧ v_half < 0` lies strictly inside the active negative-bias harvesting window (`I_dark v_half < I_rad_net`), 3. Strictly positive nighttime thermoradiative DC power `0 < (-v_half) * (I_rad_net - I_dark v_half)` is constructively realized for every `0 < T_sky < T_amb`!
- **Proof Mechanism**: Constructive 89-line `Init`-only proof using axiomatic `BoltzmannExpLaw` exponential homomorphism and strict monotonicity, strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m63_mul_div_assoc`, `m63_mul_div_mul_cancel_right`, `m63_add_div`, `m63_neg_div`, `m63_div_div_eq_div_mul`, `m63_trNetRadCurrent`, `m63_trDarkLossCurrent`.

#### 5.41 `invented_twenty_four_hour_solar_plus_cold_sky_continuous_harvesting` — **Theorem 63.11** (Lines `59106–59218`, Slice `L1677–L1789`)

```lean
theorem invented_twenty_four_hour_solar_plus_cold_sky_continuous_harvesting
    {alpha_S R_int alpha_sol G_sol_day K_teg K_sky T_amb T_sky dt_day dt_night : F}
    (h_alpha : alpha_S ≠ 0) (hR_int : (0 : F) < R_int)
    (hK_teg : (0 : F) < K_teg) (hK_sky : (0 : F) < K_sky)
    (hT_lt : T_sky < T_amb)
    (h_day_sun : K_sky * (T_amb - T_sky) < alpha_sol * G_sol_day)
    (hdt_day : (0 : F) < dt_day) (hdt_night : (0 : F) < dt_night) :
    let T_plate_day := m63_diurnalPlateTemp alpha_sol G_sol_day K_teg K_sky T_amb T_sky
    let T_plate_night := m63_diurnalPlateTemp alpha_sol 0 K_teg K_sky T_amb T_sky
    let V_day := alpha_S * (T_plate_day - T_amb)
    let V_night := alpha_S * (T_plate_night - T_amb)
    let P_day := sq V_day / (4 * R_int)
    let P_night := sq V_night / (4 * R_int)
    (∀ T_plate : F, T_plate ≠ T_amb →
      (0 : F) < sq (alpha_S * (T_plate - T_amb)) ∧
      (0 : F) < sq (alpha_S * (T_plate - T_amb)) / (4 * R_int)) ∧
    (T_amb < T_plate_day ∧ (0 : F) < P_day) ∧
    (T_plate_night < T_amb ∧ (0 : F) < P_night) ∧
    V_day * V_night < 0 ∧
    (dt_day * P_day < dt_day * P_day + dt_night * P_night ∧
      (0 : F) < dt_day * P_day + dt_night * P_night) ∧
    (∀ (N : Nat) (T_seq dt_seq : Fin (N + 1) → F),
      (∀ k, T_seq k ≠ T_amb) → (∀ k, (0 : F) < dt_seq k) →
      (0 : F) < finSum (N + 1)
        (fun k => dt_seq k * (sq (alpha_S * (T_seq k - T_amb)) / (4 * R_int))))
```

- **Physical & Mathematical Statement**: **Theorem 63.11 (`invented_twenty_four_hour_solar_plus_cold_sky_continuous_harvesting`)**: **24-Hour Round-the-Clock Day-Solar + Night-Radiative Uninterrupted Power Theorem**. Coupling a selective dual-band solar/IR plate to an ambient fin (`T_amb`) through a Seebeck harvester (`alpha_S ≠ 0`, `R_int > 0`, `K_teg > 0`) with a polarity-rectifying bridge: 1. **Polarity-Invariant Harvesting**: `0 < sq (alpha_S * (T_plate - T_amb))` and matched output power `0 < sq (alpha_S * (T_plate - T_amb)) / (4 * R_int)` hold **whenever `T_plate ≠ T_amb`**! 2. **Daytime Solar Heating (`T_plate_day > T_amb`)**: when `K_sky * (T_amb - T_sky) < alpha_sol * G_sol_day`, `T_amb < T_plate_day` and `0 < P_day`, 3. **Pitch-Dark Nighttime Cooling (`G_sol = 0`, `T_plate_night < T_amb`)**: when `T_sky < T_amb`, `T_plate_night < T_amb` and `0 < P_night`, 4. **Sunset/Sunrise Current-Polarity Reversal**: `V_day * V_night < 0` (rectified to continuous unipolar DC power via `sq V_harv > 0`), 5. **Strict Nighttime Energy Augmentation & Multi-Step 24-Hour Trajectory Positivity**: `dt_day * P_day < dt_day * P_day + dt_night * P_night` for `dt_day, dt_night > 0`, and for any `(N + 1)`-step diurnal schedule (`T_plate_seq k ≠ T_amb`, `dt_seq k > 0`), total harvested energy `finSum (N + 1) ...` is strictly positive!
- **Proof Mechanism**: Constructive 88-line `Init`-only proof using finite-sum (`finSum` / `cumTrajectorySum`) linearity, telescoping, and positivity lemmas, nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m63_diurnalPlateTemp`, `m63_neg_div`, `m63_ne_of_lt`.

#### 5.42 `invented_nighttime_cold_sky_supercapacitor_dark_charging_conservation` — **Theorem 63.12** (Lines `59232–59330`, Slice `L1803–L1901`)

```lean
theorem invented_nighttime_cold_sky_supercapacitor_dark_charging_conservation
    {V_arr_dark R_arr C_store dt_night v0 : F}
    (hR : (0 : F) < R_arr) (hC : (0 : F) < C_store) (hdt : (0 : F) < dt_night)
    (hv0_nn : (0 : F) ≤ v0) (hv0_lt : v0 < V_arr_dark) :
    let D_chg := 2 * (R_arr * C_store) + dt_night
    let I_chg := ((2 * C_store) * (V_arr_dark - v0)) / D_chg
    let v1 := v0 + ((2 * dt_night) * (V_arr_dark - v0)) / D_chg
    let dE_cap := (C_store * sq v1) / 2 - (C_store * sq v0) / 2
    C_store * (v1 - v0) = dt_night * I_chg ∧
    V_arr_dark - (v1 + v0) / 2 = R_arr * I_chg ∧
    (v0 < v1 ∧ (v1 + v0) / 2 < V_arr_dark) ∧
    dE_cap + dt_night * (R_arr * sq I_chg) = dt_night * (V_arr_dark * I_chg) ∧
    (0 : F) < dE_cap
```

- **Physical & Mathematical Statement**: **Theorem 63.12 (`invented_nighttime_cold_sky_supercapacitor_dark_charging_conservation`)**: **Nighttime Cold-Sky Array Implicit-Midpoint Supercapacitor Dark-Charging Theorem**. Driving an energy-storage supercapacitor (`C_store > 0`, initial voltage `0 ≤ v0 < V_arr_dark`) in complete nighttime darkness from an `8–13 μm` radiative cold-sky array (`V_arr_dark > 0`, internal resistance `R_arr > 0`) over dark step `dt_night > 0` via implicit-midpoint dynamics: 1. Exact discrete KCL (`C_store * (v1 - v0) = dt_night * I_chg`) and midpoint KVL (`V_arr_dark - (v1 + v0) / 2 = R_arr * I_chg`), 2. Strict nighttime voltage rise `v0 < v1` and midpoint bracket `v0 < (v1 + v0) / 2 < V_arr_dark`, 3. Exact discrete First-Law energy conservation (zero numerical drift!): `((C_store * v1^2) / 2 - (C_store * v0^2) / 2) + dt_night * (R_arr * I_chg^2) = dt_night * (V_arr_dark * I_chg)`, 4. Strictly positive electrical energy `0 < (C_store * v1^2) / 2 - (C_store * v0^2) / 2` accumulated into the supercapacitor in pitch darkness!
- **Proof Mechanism**: Constructive 86-line `Init`-only proof using Module 1's calculus-free quadratic difference identity `midpoint_quadratic_diff`, nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m63_mul_div_assoc`, `m63_two_mul`.

## 6. Practical Hardware Engineering Design Rules & Verification Audit Summary

- **Rule 1 (Dual Thermal–Electrical Matching)**: Size TEG leg geometry (area-to-length ratio) so effective thermal conductance $K_{\mathrm{teg}}(1 + ZT_m/2)$ matches the $8\text{–}13\,\mu\text{m}$ radiative sky chord conductance $K_{\mathrm{sky,eff}} \approx 4 \varepsilon_{\mathrm{win}} \sigma_{\mathrm{SB}} A_{\mathrm{emit}} T_{\mathrm{amb}}^3$ (`Theorems 63.2, 63.5, 63.8`), and match MPPT input resistance $R_{\mathrm{load}} = R_{\mathrm{int}}$.
- **Rule 2 (Convection Shielding & High-$K_{\mathrm{fin}}$ Ambient Coupling)**: Enclose the selective emitter under an $8\text{–}13\,\mu\text{m}$-transparent LDPE film (`Theorem 63.4`) while maximizing bottom-side ambient fin conductance $K_{\mathrm{fin}} \gg K_{\mathrm{teg}}$ (`Theorem 63.6`) so virtually the entire sub-ambient drop lands across the active TEG junctions.
- **Rule 3 (Bipolar Bridge for 24-Hour Uninterrupted Harvesting)**: Because Seebeck polarity reverses at sunrise and sunset ($V_{\mathrm{day}} V_{\mathrm{night}} < 0$, `Theorem 63.11`), pair the harvester with a zero-backfeed active MOSFET rectifier (`Module 51`) feeding a dark-charging supercapacitor bank (`Theorem 63.12`).
- **Machine-Checked Axiom Audit**: Every public theorem in `Module 63` is audited via `#print axioms` at lines `95391–95432` of `lean/axiomatic_circuits.lean` under stock Lean `4.15.0` with **zero `sorryAx`**, **zero `Classical.choice`**, and **zero custom axioms**.

> **Module Navigation**: [← Previous Module: Module 62 — Magnet-Free N-Path CMOS Gyrators, Isolators & 0-dB Circulators (`Module_62_Magnet_Free_CMOS_Circulators.md`)](Module_62_Magnet_Free_CMOS_Circulators.md) · [Theorem Encyclopedia Index (`THEOREM_ENCYCLOPEDIA_INDEX.md`)](../THEOREM_ENCYCLOPEDIA_INDEX.md) · [Next Module: Module 64 — Room-Temperature Sub-k_B T_amb Wave-Port & Capacitive Cold Damping (`Module_64_Room_Temperature_Cold_Damping.md`) →](Module_64_Room_Temperature_Cold_Damping.md)
