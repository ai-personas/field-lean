# Module 45: Emergent Adiabatic $N$-Step Staircase Capacitor Charging, Variational Optimal Schedule, Switched-Capacitor Voltage-Doubler Conservation, & Reversible CMOS Bit-Erasure Entropy

## Visual Proof & Implication Series (Module 45)

### 1. Labeled Educational Infographic — Foster Reactance Synthesis, Manley-Rowe, Kron Schur Metric & 16-Domain OmniPhysical Unification (Modules 37–48)
![Module 45 Educational Infographic](../../graphics/infographic_12_foster_kron_omniphysical_m37_m48.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 45 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m45.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 45 Physical Architecture Plate](../../graphics/m37_46_foster_manley_rowe_symplectic_bragg.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_45_Emergent_Adiabatic_N_Step_Staircase_Capacitor_Ch.lean`](../../lean/modules/Module_45_Emergent_Adiabatic_N_Step_Staircase_Capacitor_Ch.lean) (1,255 lines, **38 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)

**Source File:** `axiomatic_circuits.lean` (Lines `34253–35506`)  
**Section:** `AdiabaticChargingAndChargePumpModule`  
**Typeclass Foundation:** `variable {F : Type u} [OrderedField F]` (Stock Lean 4.15.0 `Init`-only, zero Mathlib, zero `Classical.choice`, `#print axioms` clean)  
**Declaration Inventory:** `1` Structure, `4` Definitions, `38` Theorems (`0` `private theorem`s — 100% public & machine-audited)

![Adiabatic Staircase & Switched-Capacitor Power](../../graphics/fig_08_wave3_practical_power_board.jpg)

---

## 1. Intuitive Visual Walkthrough

Why does a conventional CMOS logic gate or power-rail switch waste half of the supply energy as heat every time it charges a load capacitor, regardless of how low we make the wire resistance $R$ or parasitic trace inductance $L$? And how do adiabatic power-clocked circuits and switched-capacitor charge pumps systematically break through that apparent barrier?

1. **The $R, L$-Independent $\frac{1}{2} C (\Delta V)^2$ Single-Step Charging Loss (`emergent_single_rail_step_charging_dissipation`)**:  
   Suppose a capacitor $C > 0$ initially at voltage $v_{\text{prev}}$ is connected through an arbitrary series $R$-$L$-$C$ loop ($L \ge 0$, arbitrary $R$) to a stiff constant voltage rail $V_{\text{rail}}$. Over any rest-to-rest transient ($i_0 = 0 \to i_M = 0$), the rail delivers charge $\Delta Q = C (V_{\text{rail}} - v_{\text{prev}})$ at fixed potential $V_{\text{rail}}$, performing work $W_{\text{rail}} = V_{\text{rail}} C (V_{\text{rail}} - v_{\text{prev}})$. Meanwhile, the capacitor's stored electrostatic energy rises by $\Delta U_{\text{cap}} = \frac{1}{2} C V_{\text{rail}}^2 - \frac{1}{2} C v_{\text{prev}}^2 = C (V_{\text{rail}} - v_{\text{prev}})\frac{V_{\text{rail}} + v_{\text{prev}}}{2}$ (via the midpoint quadratic identity). Because the magnetic energy $\frac{1}{2} L i^2$ starts and ends at zero, subtracting $\Delta U_{\text{cap}}$ from $W_{\text{rail}}$ forces the cumulative Joule heat $Q_{\text{Joule}} = \sum_m \Delta t_m R i_{\text{mid},m}^2$ to equal
   $$Q_{\text{step}} = \frac{1}{2} C (V_{\text{rail}} - v_{\text{prev}})^2$$
   **independently of $R$ and $L$**. Lowering $R$ simply causes higher peak currents or longer $L C$ ringing before settling, leaving the integrated heat invariant.

2. **Breaking the $\frac{1}{2} C V^2$ Myth via $(N+1)$-Step Adiabatic Staircase Scaling (`emergent_adiabatic_uniform_staircase_one_over_N_loss`)**:  
   The $\frac{1}{2} C (\Delta V)^2$ loss scales *quadratically* in the voltage jump $\Delta V$, whereas stored charge scales *linearly*. If instead of jumping directly from $0$ to $V$ in one step, we step across $N + 1$ intermediate voltage rails $v_k = \frac{k}{N+1} V$ ($k = 0, 1, \dots, N+1$), each individual step jumps by only $\Delta v = \frac{V}{N+1}$ and dissipates $\frac{1}{2} C \left(\frac{V}{N+1}\right)^2$. Summing over all $N + 1$ steps collapses to
   $$Q_{\text{total}} = (N + 1) \cdot \frac{1}{2} C \left(\frac{V}{N+1}\right)^2 = \frac{\frac{1}{2} C V^2}{N + 1}$$
   while the capacitor still reaches full voltage $v_{N+1} = V$ and full stored energy $\frac{1}{2} C V^2$. Choosing $N + 1 > \frac{C V^2 / 2}{\varepsilon}$ makes total charging dissipation strictly smaller than any positive threshold $\varepsilon > 0$.

3. **Calculus-Free Variance Proof of Unique Uniform-Step Optimality (`emergent_optimal_adiabatic_staircase_unique_minimum` & `emergent_optimal_adiabatic_staircase_node_voltages_unique`)**:  
   Could a clever non-uniform rail spacing (e.g., smaller steps early and larger steps late, or Chebyshev/exponential spacing) do even better than $\frac{C V^2}{2(N+1)}$? Without derivatives, Lagrange multipliers, or real-analysis limits, Module 45 completes the square on each step increment $\Delta v_k = v_{k+1} - v_k$ around the mean step $\mu = \frac{V}{N+1}$. Because $\sum_{k=0}^{N} \Delta v_k = v_{N+1} - v_0 = V$ by telescoping, the cross term sums identically to $2 B$ where $B = \frac{C V^2 / 2}{N+1}$, yielding the exact discrete variance identity:
   $$\sum_{k=0}^{N} \frac{1}{2} C (\Delta v_k)^2 - \frac{\frac{1}{2} C V^2}{N + 1} = \sum_{k=0}^{N} \frac{1}{2} C (\Delta v_k - \mu)^2 \ge 0.$$
   Because a finite sum of non-negative squares in an `OrderedField` vanishes if and only if every summand vanishes (`m45_finSum_eq_zero_of_nonneg`), the uniform staircase $v_j = j \cdot \frac{V}{N+1}$ is the **unique** global minimizer of Joule dissipation.

4. **Flying-Capacitor / Dickson Voltage Doubler $2 V_{dd}$ Convergence (`emergent_flying_capacitor_voltage_doubler_accounting` & `emergent_flying_capacitor_multi_cycle_convergence`)**:  
   In a two-phase switched-capacitor voltage doubler:
   - **Phase 1**: Flying capacitor $C_{\text{fly}}$ charges to $V_{dd}$ against ground, dissipating $\frac{1}{2} C_{\text{fly}} (V_{dd} - v_{\text{fly},0})^2$.
   - **Phase 2 (Bootstrap)**: Disconnecting $C_{\text{fly}}$'s bottom plate from ground and tying it to $V_{dd}$ shifts its open-circuit top-plate potential to $V_{dd} + V_{dd} = 2 V_{dd}$ while conserving dielectric potential difference. Connecting the top plate to output reservoir $C_{\text{out}}$ (initially at $v_{\text{out},0}$) shares charge while the $V_{dd}$ rail performs boost work $W_{\text{batt},2} = V_{dd} C_{\text{fly}} (2 V_{dd} - v_{\text{out},1})$.  
   Module 45 proves an exact boosted-plate Thévenin energy identity (`m45_boosted_plate_thevenin_energy_identity`): $C_{\text{fly}}$'s electrostatic change plus Phase-2 battery work equals the energy drop of a grounded $C_{\text{fly}}$ initialized at $2 V_{dd}$! Consequently, the output deficit contracts geometrically every clock cycle $c$:
   $$2 V_{dd} - v_{\text{out}}(K) = \left(\frac{C_{\text{out}}}{C_{\text{fly}} + C_{\text{out}}}\right)^K (2 V_{dd} - v_{\text{out}}(0)), \qquad 0 < \frac{C_{\text{out}}}{C_{\text{fly}} + C_{\text{out}}} < 1,$$
   and Phase-2 switching loss equals $\frac{C_{\text{fly}} C_{\text{out}}}{2(C_{\text{fly}} + C_{\text{out}})} (2 V_{dd} - v_{\text{out},0})^2 \ge 0$.

5. **Reversible vs. Irreversible CMOS Bit-Erasure Clausius Entropy (`emergent_cmos_irreversible_vs_adiabatic_erasure_entropy` & `emergent_adiabatic_cmos_full_charge_discharge_cycle`)**:  
   Dumping a charged logic-1 node ($V_{dd} \ne 0$) directly to ground dumps $E_{\text{bit}} = \frac{1}{2} C V_{dd}^2$ into the ambient bath $T_{\text{amb}} > 0$, producing Clausius entropy $\Delta S_{\text{direct}} = \frac{C V_{dd}^2}{2 T_{\text{amb}}} > 0$ (and $C V_{dd}^2 / T_{\text{amb}}$ over a full $0 \to V_{dd} \to 0$ cycle). Stepping down an $(N+1)$-rail power-clock staircase $v_{\text{dis}}(k) = V_{dd} - k \frac{V_{dd}}{N+1}$ recovers $\frac{N}{N+1} E_{\text{bit}}$ directly back into the supply rails and cuts both heat dissipation and Clausius entropy production by an exact factor of $N + 1$ — proving there is **no fixed $C V_{dd}^2$ classical circuit dissipation floor** prior to logical information erasure (Landauer's $k_B T \ln 2$ limit).

```mermaid
flowchart TD
    A["Raw Midpoint RLC Substep Laws (Coulomb + Faraday + Ohm)"] --> B["m45_rlc_rail_transient_conservation (M-Substep Telescope)"]
    B --> C["emergent_single_rail_step_charging_dissipation: Q_step = (1/2) C (V_rail - v_prev)^2 (R, L Independent)"]
    C --> D["(N+1)-Step Uniform Adiabatic Staircase: Q_total = ((1/2) C V^2) / (N+1) -> 0"]
    C --> E["Pointwise Variance Completion Around Mean Step mu = V / (N+1)"]
    E --> F["emergent_optimal_adiabatic_staircase_unique_minimum: Unique Global Optimum v_j = j * V / (N+1)"]
    C --> G["Boosted-Plate Virtual-2Vdd Identity + Two-Cap Parallel Quadratic Gap"]
    G --> H["emergent_flying_capacitor_voltage_doubler_accounting & alpha^K Geometric Convergence to 2 V_dd"]
    D --> I["emergent_cmos_irreversible_vs_adiabatic_erasure_entropy: (N/(N+1)) Rail Energy Recovery & 1/(N+1) Clausius Entropy"]
    I --> J["emergent_adiabatic_cmos_full_charge_discharge_cycle: C V_dd^2 / (N+1) Full Cycle Scaling"]
```

---

## 2. Structures and Definitions

### `m45_natToField` (`def`, Lines `34261–34263`)
```lean
def m45_natToField : Nat → F
  | 0 => 0
  | n + 1 => m45_natToField n + 1
```
- **Mathematical Definition**: Recursive natural-number embedding $\iota_F : \mathbb{N} \to F$ defined by $\iota_F(0) = 0$ and $\iota_F(n + 1) = \iota_F(n) + 1$.
- **Physical & Engineering Role**: Maps discrete rail-step counts $N + 1$ and rail indices $k$ into any abstract `OrderedField F` without relying on Mathlib's `Nat.cast` or classical axioms.

### `m45_pow` (`def`, Lines `34266–34268`)
```lean
def m45_pow (x : F) : Nat → F
  | 0 => 1
  | k + 1 => m45_pow x k * x
```
- **Mathematical Definition**: Right-recursive integer exponentiation $x^0 = 1$, $x^{k+1} = x^k \cdot x$ in $F$.
- **Physical & Engineering Role**: Expresses the multi-cycle charge-pump contraction factor $\alpha^K = \left(\frac{C_{\text{out}}}{C_{\text{fly}} + C_{\text{out}}}\right)^K$ across $K$ switching clock cycles.

### `m45_RailChargingTransient` (`structure`, Lines `34473–34486`)
```lean
structure m45_RailChargingTransient (F : Type u) [OrderedField F] (M : Nat) where
  C       : F
  L       : F
  R       : F
  V_rail  : F
  dt      : Fin M → F
  v       : Nat → F
  i       : Nat → F
  i_mid   : Fin M → F
  vL_mid  : Fin M → F
  h_i_mid : ∀ m : Fin M, i_mid m = (i (m.val + 1) + i m.val) / 2
  h_coul  : ∀ m : Fin M, C * (v (m.val + 1) - v m.val) = dt m * i_mid m
  h_ind   : ∀ m : Fin M, L * (i (m.val + 1) - i m.val) = dt m * vL_mid m
  h_loop  : ∀ m : Fin M, (V_rail - (v (m.val + 1) + v m.val) / 2) - R * i_mid m = vL_mid m
```
- **Mathematical Definition**: An $M$-substep variable-timestep ($\Delta t_m$) implicit-midpoint trajectory $(v_k, i_k)_{k=0}^M$ of a series $R$-$L$-$C$ branch driven by constant voltage rail $V_{\text{rail}}$, governed purely by Coulomb charge continuity $C(v_{m+1} - v_m) = \Delta t_m i_{\text{mid},m}$, Faraday-Biot-Savart flux-current law $L(i_{m+1} - i_m) = \Delta t_m v_{L,\text{mid},m}$, and Kirchhoff-Ohm loop balance $(V_{\text{rail}} - \frac{v_{m+1}+v_m}{2}) - R i_{\text{mid},m} = v_{L,\text{mid},m}$.
- **Physical & Engineering Role**: Captures arbitrary underdamped ringing, critically damped, overdamped, or time-varying-step charging transients on real interconnect traces without assuming continuous ODE integration or pre-postulating $\frac{1}{2} C (\Delta V)^2$ loss.

### `m45_uniformStaircase` (`def`, Lines `34621–34622`)
```lean
def m45_uniformStaircase (N : Nat) (V : F) (k : Nat) : F :=
  m45_natToField k * (V / m45_natToField (N + 1))
```
- **Mathematical Definition**: $v_{\text{chg}}(k) = k \cdot \frac{V}{N + 1}$ for $k \in \mathbb{N}$.
- **Physical & Engineering Role**: Constructive witness of the $(N+1)$-step uniform upward adiabatic voltage-rail staircase schedule from $0$ to $V$.

### `m45_uniformDischargeStaircase` (`def`, Lines `35298–35299`)
```lean
def m45_uniformDischargeStaircase (N : Nat) (V_dd : F) (k : Nat) : F :=
  V_dd - m45_natToField k * (V_dd / m45_natToField (N + 1))
```
- **Mathematical Definition**: $v_{\text{dis}}(k) = V_{dd} - k \cdot \frac{V_{dd}}{N + 1}$ for $k \in \mathbb{N}$.
- **Physical & Engineering Role**: Constructive witness of the $(N+1)$-step uniform downward energy-recovery rail schedule discharging a CMOS logic-1 node from $V_{dd}$ back to $0$ while returning work to intermediate tank rails.

---

## 3. Complete Theorem Catalog (38 / 38 Theorems — 100% Coverage)

### Part 0: Constructive `OrderedField F` & Finite-Sum Foundations

#### 1. `m45_natToField_nonneg` (Lines `34271–34273`)
```lean
theorem m45_natToField_nonneg : ∀ (n : Nat), (0 : F) ≤ m45_natToField n
```
- **LaTeX Statement**: $\forall n \in \mathbb{N},\; 0 \le \iota_F(n)$.
- **How It Is Proved**: Structural recursion on `n`: base case `0` by `le_refl 0`; inductive step `n + 1` via `add_nonneg` combining the induction hypothesis with `le_of_lt OrderedField.zero_lt_one`.
- **Physical & Engineering Implications**: Guarantees non-negativity of step counts and energy-recovery numerators $\iota_F(N)$ in $N$-rail adiabatic power clocks.

#### 2. `m45_natToField_succ_pos` (Lines `34277–34284`)
```lean
theorem m45_natToField_succ_pos : ∀ (n : Nat), (0 : F) < m45_natToField (n + 1)
```
- **LaTeX Statement**: $\forall n \in \mathbb{N},\; 0 < \iota_F(n + 1)$.
- **How It Is Proved**: Induction on `n`: for `0`, rewrites `0 + 1 = 1` via `zero_add` and applies `OrderedField.zero_lt_one`; for `n + 1`, applies `add_pos` to `m45_natToField_succ_pos n` and `0 < 1`.
- **Physical & Engineering Implications**: Ensures the $(N+1)$-step adiabatic divisor $K_F = \iota_F(N + 1)$ is strictly positive in any characteristic-zero ordered field.

#### 3. `m45_natToField_succ_ne_zero` (Lines `34287–34288`)
```lean
theorem m45_natToField_succ_ne_zero (n : Nat) : m45_natToField (F := F) (n + 1) ≠ 0
```
- **LaTeX Statement**: $\forall n \in \mathbb{N},\; \iota_F(n + 1) \ne 0$.
- **How It Is Proved**: Direct application of `ne_of_gt` to `m45_natToField_succ_pos n`.
- **Physical & Engineering Implications**: Permits exact division and multiplicative cancellation by $N + 1$ in voltage-step increments $\frac{V}{N+1}$ and loss expressions $\frac{C V^2}{2(N+1)}$.

#### 4. `m45_one_lt_natToField_succ_of_one_le` (Lines `34291–34300`)
```lean
theorem m45_one_lt_natToField_succ_of_one_le {N : Nat} (hN : 1 ≤ N) :
    (1 : F) < m45_natToField (N + 1)
```
- **LaTeX Statement**: $1 \le N \implies 1 < \iota_F(N + 1)$.
- **How It Is Proved**: Case-splits on `N`: `zero` contradicts `1 ≤ 0`; `succ M` writes $\iota_F(M + 2) = \iota_F(M + 1) + 1$ and shifts `0 < m45_natToField (M + 1)` by `+ 1` via `OrderedField.add_lt_add_left`.
- **Physical & Engineering Implications**: Proves that using at least one intermediate voltage rail ($N \ge 1$, i.e., $\ge 2$ steps) strictly reduces charging loss and bit-erasure entropy below the 1-step $\frac{1}{2} C V^2$ benchmark.

#### 5. `m45_two_mul` (Lines `34303–34305`)
```lean
theorem m45_two_mul (x : F) : (2 : F) * x = x + x
```
- **LaTeX Statement**: $2 x = x + x$.
- **How It Is Proved**: Expands `(2 : F)` as `1 + 1` and rewrites with `add_mul` and `one_mul`.
- **Physical & Engineering Implications**: Connects doubled voltage $2 V_{dd}$ in switched-capacitor charge pumps to the physical series stacking $V_{dd} + V_{dd}$ of rail and flying capacitor.

#### 6. `m45_mul_two` (Lines `34308–34309`)
```lean
theorem m45_mul_two (x : F) : x * (2 : F) = x + x
```
- **LaTeX Statement**: $x \cdot 2 = x + x$.
- **How It Is Proved**: Commutes via `mul_comm` and applies `m45_two_mul`.
- **Physical & Engineering Implications**: Clears denominators of $2$ in electrostatic energy $\frac{1}{2} C v^2$ and midpoint average $\frac{v_1 + v_0}{2}$ proofs.

#### 7. `m45_eq_of_mul_left_cancel` (Lines `34312–34314`)
```lean
theorem m45_eq_of_mul_left_cancel {a b k : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b
```
- **LaTeX Statement**: $k \ne 0 \land k a = k b \implies a = b$.
- **How It Is Proved**: Commutes both products to right-multiplication and invokes `eq_of_mul_right_cancel hk`.
- **Physical & Engineering Implications**: Cancels positive capacitance $C > 0$ from $C (\Delta v_k - \mu)^2 = 0$ when proving unique optimality of the uniform staircase.

#### 8. `m45_lt_of_mul_pos_right` (Lines `34317–34321`)
```lean
theorem m45_lt_of_mul_pos_right {a b c : F} (hc : (0 : F) < c) (h : a * c < b * c) : a < b
```
- **LaTeX Statement**: $0 < c \land a c < b c \implies a < b$.
- **How It Is Proved**: Multiplies both sides on the right by `inv c > 0` (`inv_pos hc`), reassociates, and cancels `c * inv c = 1` via `mul_inv_cancel`.
- **Physical & Engineering Implications**: Converts cleared-denominator inequalities (such as $Q_{\text{total}} \cdot K_F < E_{\text{cap}} \cdot K_F$) into fractional loss bounds.

#### 9. `m45_div_nonneg` (Lines `34324–34326`)
```lean
theorem m45_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b
```
- **LaTeX Statement**: $0 \le a \land 0 < b \implies 0 \le \frac{a}{b}$.
- **How It Is Proved**: Rewrites `a / b = a * inv b` (`div_eq_mul_inv`) and applies `mul_nonneg` with `le_of_lt (inv_pos hb)`.
- **Physical & Engineering Implications**: Establishes non-negativity of step Joule dissipation $\frac{C (\Delta v)^2}{2} \ge 0$ and pointwise variance summands.

#### 10. `m45_add_div` (Lines `34329–34330`)
```lean
theorem m45_add_div (a b c : F) : (a + b) / c = a / c + b / c
```
- **LaTeX Statement**: $\frac{a + b}{c} = \frac{a}{c} + \frac{b}{c}$.
- **How It Is Proved**: Expands division into multiplication by `inv c` (`div_eq_mul_inv`) and distributes via `add_mul`.
- **Physical & Engineering Implications**: Combines charging and discharging half-cycle dissipations over a common divisor $K_F$ or $2$.

#### 11. `m45_sub_div` (Lines `34333–34334`)
```lean
theorem m45_sub_div (a b c : F) : (a - b) / c = a / c - b / c
```
- **LaTeX Statement**: $\frac{a - b}{c} = \frac{a}{c} - \frac{b}{c}$.
- **How It Is Proved**: Rewrites via `div_eq_mul_inv` and `sub_mul`.
- **Physical & Engineering Implications**: Supports fractional voltage-difference splits across capacitive dividers.

#### 12. `m45_div_div` (Lines `34337–34346`)
```lean
theorem m45_div_div (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c)
```
- **LaTeX Statement**: $b \ne 0 \land c \ne 0 \implies \frac{a / b}{c} = \frac{a}{b c}$.
- **How It Is Proved**: Cancels `b * c ≠ 0` on the right via `eq_of_mul_right_cancel` and chains `div_mul_cancel` steps in a `calc` block.
- **Physical & Engineering Implications**: Identifies $\frac{(C V^2)/2}{N+1} = \frac{C V^2}{2(N+1)}$ and shows that dividing adiabatic heat by $T_{\text{amb}}$ commutes with the $(N+1)$-step scaling factor.

#### 13. `m45_sq_zero` (Lines `34349–34351`)
```lean
theorem m45_sq_zero : sq (0 : F) = 0
```
- **LaTeX Statement**: $0^2 = 0$.
- **How It Is Proved**: Unfolds `sq` and applies `mul_zero 0`.
- **Physical & Engineering Implications**: Ensures zero stored inductor energy $\frac{1}{2} L i^2 = 0$ at rest endpoints $i_0 = i_f = 0$ and zero capacitor energy at $0\text{ V}$.

#### 14. `m45_sq_neg` (Lines `34354–34356`)
```lean
theorem m45_sq_neg (x : F) : sq (-x) = sq x
```
- **LaTeX Statement**: $(-x)^2 = x^2$.
- **How It Is Proved**: Unfolds `sq` and applies `neg_mul_neg x x`.
- **Physical & Engineering Implications**: Establishes sign symmetry of quadratic energy losses between charging ($\Delta V > 0$) and discharging ($\Delta V < 0$).

#### 15. `m45_sq_sub_comm` (Lines `34359–34360`)
```lean
theorem m45_sq_sub_comm (a b : F) : sq (a - b) = sq (b - a)
```
- **LaTeX Statement**: $(a - b)^2 = (b - a)^2$.
- **How It Is Proved**: Rewrites `a - b = -(b - a)` via `← neg_sub` and applies `m45_sq_neg`.
- **Physical & Engineering Implications**: Proves that discharging a logic-1 capacitor from $V_{dd}$ to $0$ dissipates the exact same $\frac{1}{2} C (0 - V_{dd})^2 = \frac{1}{2} C V_{dd}^2$ as charging from $0$ to $V_{dd}$.

#### 16. `m45_eq_zero_of_sq_eq_zero` (Lines `34364–34377`)
```lean
theorem m45_eq_zero_of_sq_eq_zero {x : F} (h : sq x = 0) : x = 0
```
- **LaTeX Statement**: $x^2 = 0 \implies x = 0$.
- **How It Is Proved**: Constructive case analysis on `OrderedField.lt_trichotomy x 0`: both $x < 0$ and $x > 0$ yield $0 < x^2$ via `sq_pos_of_ne_zero`, contradicting $x^2 = 0$ by `OrderedField.lt_irrefl 0`; leaving $x = 0$ without invoking `Classical.byContradiction`.
- **Physical & Engineering Implications**: Extracts $\Delta v_k - \mu = 0$ from $(\Delta v_k - \mu)^2 = 0$ in the constructive uniqueness proof of the uniform adiabatic staircase.

#### 17. `m45_finSum_const` (Lines `34380–34385`)
```lean
theorem m45_finSum_const : ∀ (n : Nat) (c : F),
    finSum n (fun _ => c) = m45_natToField n * c
```
- **LaTeX Statement**: $\sum_{k=0}^{n-1} c = \iota_F(n) \cdot c$.
- **How It Is Proved**: Induction on `n` using `zero_mul`, `add_mul`, and `one_mul`.
- **Physical & Engineering Implications**: Evaluates the sum of $N + 1$ identical uniform-step dissipations $\frac{1}{2} C (V / K_F)^2$ to $K_F \cdot \frac{1}{2} C (V / K_F)^2$.

#### 18. `m45_finSum_div` (Lines `34388–34396`)
```lean
theorem m45_finSum_div : ∀ (n : Nat) (f : Fin n → F) (c : F),
    finSum n (fun k => f k / c) = (finSum n f) / c
```
- **LaTeX Statement**: $\sum_{k=0}^{n-1} \frac{f(k)}{c} = \frac{1}{c} \sum_{k=0}^{n-1} f(k)$.
- **How It Is Proved**: Induction on `n` splitting `Fin (n + 1)` into `castSuccFin` and `lastFin n`, applying `m45_add_div`.
- **Physical & Engineering Implications**: Pulls common bath-temperature or step-count denominators outside finite multi-step sums.

#### 19. `m45_finSum_forward_telescope` (Lines `34400–34412`)
```lean
theorem m45_finSum_forward_telescope : ∀ (K : Nat) (v : Nat → F),
    finSum K (fun k => v (k.val + 1) - v k.val) = v K - v 0
```
- **LaTeX Statement**: $\sum_{k=0}^{K-1} \bigl(v(k+1) - v(k)\bigr) = v(K) - v(0)$.
- **How It Is Proved**: Structural induction on `K`; in the inductive step `n + 1`, combines $(v_n - v_0) + (v_{n+1} - v_n)$ via `sub_add_sub_cancel` to obtain $v_{n+1} - v_0$.
- **Physical & Engineering Implications**: Telescopes discrete capacitor energy $\frac{1}{2} C v_k^2$, inductor energy $\frac{1}{2} L i_k^2$, and voltage increments $\Delta v_k$ across arbitrary multi-step transients and staircases.

#### 20. `m45_add_eq_zero_of_nonneg` (Lines `34415–34429`)
```lean
theorem m45_add_eq_zero_of_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b)
    (hab : a + b = 0) : a = 0 ∧ b = 0
```
- **LaTeX Statement**: $0 \le a \land 0 \le b \land a + b = 0 \implies a = 0 \land b = 0$.
- **How It Is Proved**: Splits $0 \le a$ via `le_iff_lt_or_eq`: if $0 < a$, `add_pos_of_pos_of_nonneg` gives $0 < a + b = 0$ (contradicting `lt_irrefl`); if $a = 0$, $0 + b = 0$ yields $b = 0$.
- **Physical & Engineering Implications**: Inductive building block for proving zero total variance forces every step's deviation from uniform spacing to vanish.

#### 21. `m45_finSum_eq_zero_of_nonneg` (Lines `34433–34453`)
```lean
theorem m45_finSum_eq_zero_of_nonneg (n : Nat) :
    ∀ (f : Fin n → F),
      (∀ k : Fin n, (0 : F) ≤ f k) → finSum n f = 0 → ∀ k : Fin n, f k = 0
```
- **LaTeX Statement**: $\Bigl(\forall k \in \{0,\dots,n-1\},\; 0 \le f(k)\Bigr) \land \sum_{k=0}^{n-1} f(k) = 0 \implies \forall k,\; f(k) = 0$.
- **How It Is Proved**: Induction on `n`: splits `finSum (n + 1) f` into the non-negative prefix sum (`finSum_nonneg`) plus `f (lastFin n)`, applies `m45_add_eq_zero_of_nonneg`, and dispatches index `k` via `lt_or_eq_of_lt_succ k.isLt`.
- **Physical & Engineering Implications**: Axiom-free discrete strict-convexity engine: whenever a sum of non-negative step losses or squared deviations vanishes, every single step must individually satisfy the zero-loss/zero-deviation condition.

---

### Part 1: Single-Step vs. Multi-Step Staircase Capacitor Charging Exact Accounting

#### 22. `m45_rail_minus_midpoint` (Lines `34458–34468`)
```lean
theorem m45_rail_minus_midpoint (V_rail v_prev : F) :
    V_rail - (V_rail + v_prev) / 2 = (V_rail - v_prev) / 2
```
- **LaTeX Statement**: $V_{\text{rail}} - \frac{V_{\text{rail}} + v_{\text{prev}}}{2} = \frac{V_{\text{rail}} - v_{\text{prev}}}{2}$.
- **How It Is Proved**: Multiplies both sides by `2 ≠ 0` (`eq_of_mul_right_cancel two_ne_zero`), expands $2 V_{\text{rail}} = V_{\text{rail}} + V_{\text{rail}}$, and cancels $(V_{\text{rail}} - V_{\text{rail}}) + (V_{\text{rail}} - v_{\text{prev}})$.
- **Physical & Engineering Implications**: Explains algebraically why half the rail-to-initial voltage gap is lost: the rail supplies charge at $V_{\text{rail}}$, whereas the capacitor integrates charge at its midpoint potential $\frac{V_{\text{rail}} + v_{\text{prev}}}{2}$, leaving an average drop of $\frac{V_{\text{rail}} - v_{\text{prev}}}{2}$ across the loop impedance.

#### 23. `m45_rlc_rail_transient_conservation` (Lines `34492–34552`)
```lean
theorem m45_rlc_rail_transient_conservation {M : Nat}
    (T : m45_RailChargingTransient F M) :
    (((T.C * sq (T.v M)) / 2 + (T.L * sq (T.i M)) / 2) -
     ((T.C * sq (T.v 0)) / 2 + (T.L * sq (T.i 0)) / 2)) +
      finSum M (fun m => T.dt m * (T.R * sq (T.i_mid m))) =
    T.V_rail * (T.C * (T.v M - T.v 0))
```
- **LaTeX Statement**:
  $$\left[\left(\frac{1}{2} C v_M^2 + \frac{1}{2} L i_M^2\right) - \left(\frac{1}{2} C v_0^2 + \frac{1}{2} L i_0^2\right)\right] + \sum_{m=0}^{M-1} \Delta t_m R i_{\text{mid},m}^2 = V_{\text{rail}} \, C (v_M - v_0).$$
- **How It Is Proved**: At each substep $m$, applies `midpoint_quadratic_diff` to both $\frac{1}{2} C v^2$ (substituting `h_coul`) and $\frac{1}{2} L i^2$ (substituting `h_ind` and `h_loop`), adds $\Delta t_m R i_{\text{mid},m}^2 = \Delta q_m (R i_{\text{mid},m})$, cancels both $R i_{\text{mid},m}$ and $v_{\text{mid}}$ to obtain $V_{\text{rail}} C (v_{m+1} - v_m)$, and telescopes all three sums over `Fin M` via `m45_finSum_forward_telescope`.
- **Physical & Engineering Implications**: Derives exact global energy conservation for an arbitrary $M$-substep $R$-$L$-$C$ rail-charging transient purely from raw Coulomb, Faraday, and Ohm laws — without any continuous differential calculus or postulated energy formulas.

#### 24. `emergent_single_rail_step_charging_dissipation` — **Theorem 45.1** (Lines `34564–34617`)
```lean
theorem emergent_single_rail_step_charging_dissipation
    {C L : F} (hC : (0 : F) < C) (_hL : (0 : F) ≤ L)
    (V_rail v_prev : F) :
    let W_rail := V_rail * (C * (V_rail - v_prev))
    let dU_cap := (C * sq V_rail) / 2 - (C * sq v_prev) / 2
    let Q_step := (C * sq (V_rail - v_prev)) / 2
    (W_rail - dU_cap = Q_step) ∧
    ((0 : F) ≤ Q_step) ∧
    (V_rail ≠ v_prev ↔ (0 : F) < Q_step) ∧
    (∀ (i_0 i_f Q_joule : F),
      i_0 = 0 → i_f = 0 →
      (((C * sq V_rail) / 2 + (L * sq i_f) / 2) -
       ((C * sq v_prev) / 2 + (L * sq i_0) / 2)) + Q_joule = W_rail →
      Q_joule = Q_step)
```
- **LaTeX Statement**: For $C > 0$, $L \ge 0$, $W_{\text{rail}} = V_{\text{rail}} C (V_{\text{rail}} - v_{\text{prev}})$, $\Delta U_{\text{cap}} = \frac{1}{2} C V_{\text{rail}}^2 - \frac{1}{2} C v_{\text{prev}}^2$, and $Q_{\text{step}} = \frac{1}{2} C (V_{\text{rail}} - v_{\text{prev}})^2$:
  $$W_{\text{rail}} - \Delta U_{\text{cap}} = Q_{\text{step}} \ge 0, \qquad \bigl(V_{\text{rail}} \ne v_{\text{prev}} \iff Q_{\text{step}} > 0\bigr),$$
  and for any rest-to-rest $R$-$L$-$C$ transient ($i_0 = i_f = 0$) satisfying $\Delta U_{LC} + Q_{\text{Joule}} = W_{\text{rail}}$, $Q_{\text{Joule}} = \frac{1}{2} C (V_{\text{rail}} - v_{\text{prev}})^2$.
- **How It Is Proved**: Factors $\Delta U_{\text{cap}}$ with `midpoint_quadratic_diff`, subtracts from $W_{\text{rail}}$ using `m45_rail_minus_midpoint`, proves non-negativity via `m45_div_nonneg` and `sq_nonneg`, establishes strict positivity equivalence via `sq_pos_of_ne_zero`, and evaluates $\frac{1}{2} L \cdot 0^2 = 0$ at $i_0 = i_f = 0$ to prove $R, L$-invariance of $Q_{\text{Joule}}$.
- **Physical & Engineering Implications**: Proves rigorously why making MOSFET $R_{\text{on}}$ smaller or adding parasitic series inductance $L$ (as long as the current settles to rest at the rail without switching disconnection) can **never** alter single-rail step charging dissipation $\frac{1}{2} C (\Delta V)^2$. To beat $\frac{1}{2} C V^2$, one must either step the rail potential (adiabatic staircase) or interrupt the resonant $LC$ trajectory synchronously (Module 49 deadbeat precharge).

#### 25. `m45_uniformStaircase_props` (Lines `34627–34642`)
```lean
theorem m45_uniformStaircase_props (N : Nat) (V : F) :
    m45_uniformStaircase N V 0 = 0 ∧
    m45_uniformStaircase N V (N + 1) = V ∧
    (∀ k : Nat, m45_uniformStaircase N V (k + 1) - m45_uniformStaircase N V k =
      V / m45_natToField (N + 1))
```
- **LaTeX Statement**: $v_{\text{chg}}(0) = 0$, $v_{\text{chg}}(N + 1) = V$, and $\forall k \in \mathbb{N},\; v_{\text{chg}}(k + 1) - v_{\text{chg}}(k) = \frac{V}{N + 1}$.
- **How It Is Proved**: Unfolds `m45_uniformStaircase`; uses `zero_mul` at $k = 0$, `mul_div_cancel_left` with `m45_natToField_succ_ne_zero N` at $k = N + 1$, and `(k + 1)*d - k*d = d` via `add_mul`, `one_mul`, and `add_sub_cancel`.
- **Physical & Engineering Implications**: Certifies that `m45_uniformStaircase N V` satisfies the boundary and uniform-increment hypotheses of Theorem 45.2.

#### 26. `m45_uniform_loss_collapse` (Lines `34646–34667`)
```lean
theorem m45_uniform_loss_collapse (C V : F) {K_F : F} (hK : K_F ≠ 0) :
    K_F * ((C * sq (V / K_F)) / 2) = ((C * sq V) / 2) / K_F
```
- **LaTeX Statement**: For $K_F \ne 0$, $K_F \cdot \frac{C (V / K_F)^2}{2} = \frac{(C V^2) / 2}{K_F}$.
- **How It Is Proved**: Cancels `2 * K_F ≠ 0` on the right (`eq_of_mul_right_cancel`), regrouping $(V / K_F)^2 \cdot K_F^2 = ((V / K_F) K_F)^2 = V^2$ on the left and applying `m45_div_div` + `div_mul_cancel` on the right.
- **Physical & Engineering Implications**: Core algebraic mechanism of adiabatic computing: $K_F$ steps of amplitude $V / K_F$ multiply $1 / K_F^2$ by $K_F$, leaving net $1 / K_F$ energy scaling.

#### 27. `emergent_adiabatic_uniform_staircase_one_over_N_loss` — **Theorem 45.2** (Lines `34682–34764`)
```lean
theorem emergent_adiabatic_uniform_staircase_one_over_N_loss
    {C : F} (hC : (0 : F) < C) (N : Nat) (V : F) (v_sched : Nat → F)
    (hv0 : v_sched 0 = 0)
    (hdv : ∀ k : Fin (N + 1),
      v_sched (k.val + 1) - v_sched k.val = V / m45_natToField (N + 1)) :
    let K_F := m45_natToField (N + 1)
    let Q_total := finSum (N + 1) (fun k => (C * sq (v_sched (k.val + 1) - v_sched k.val)) / 2)
    let W_total := finSum (N + 1) (fun k => v_sched (k.val + 1) * (C * (v_sched (k.val + 1) - v_sched k.val)))
    (v_sched (N + 1) = V ∧ (C * sq (v_sched (N + 1))) / 2 = (C * sq V) / 2) ∧
    (Q_total = ((C * sq V) / 2) / K_F ∧
     Q_total = (C * sq V) / (2 * K_F) ∧
     W_total = (C * sq V) / 2 + Q_total) ∧
    (1 ≤ N → V ≠ 0 → (0 : F) < Q_total ∧ Q_total < (C * sq V) / 2) ∧
    (∀ eps : F, (0 : F) < eps → ((C * sq V) / 2) / eps < K_F → Q_total < eps)
```
- **LaTeX Statement**: For any $(N+1)$-step schedule with $v_0 = 0$ and $v_{k+1} - v_k = \frac{V}{N+1}$ ($C > 0$):
  1. $v_{N+1} = V$ and $\frac{1}{2} C v_{N+1}^2 = \frac{1}{2} C V^2$,
  2. $Q_{\text{total}} = \frac{\frac{1}{2} C V^2}{N + 1} = \frac{C V^2}{2(N+1)}$ and $W_{\text{total}} = \frac{1}{2} C V^2 + Q_{\text{total}}$,
  3. For $N \ge 1$ and $V \ne 0$, $0 < Q_{\text{total}} < \frac{1}{2} C V^2$,
  4. $\forall \varepsilon > 0,\; \frac{C V^2 / 2}{\varepsilon} < N + 1 \implies Q_{\text{total}} < \varepsilon$.
- **How It Is Proved**: Telescopes `v_sched` via `m45_finSum_forward_telescope` + `m45_finSum_const` to verify $v_{N+1} = V$; sums step dissipations via `m45_uniform_loss_collapse` and `m45_div_div`; telescopes multi-rail supply work $W_{\text{total}}$ using Theorem 45.1 at each step; proves strict improvement $Q_{\text{total}} < E_{\text{cap}}$ from $1 < K_F$ (`m45_one_lt_natToField_succ_of_one_le`); and proves the arbitrary-$\varepsilon$ bound by cross-multiplying with `heps` and `hK_pos`.
- **Physical & Engineering Implications**: Formal refutation of the folk "$\frac{1}{2} C V^2$ mandatory capacitor-charging loss myth": a multi-rail tank or stepwise power clock delivers the full $\frac{1}{2} C V^2$ electrostatic energy to a load capacitor with arbitrarily small Joule heat $O(1/N)$.

---

### Part 2: Variational Optimal Staircase Schedule Theorem

#### 28. `m45_pointwise_variance_decomp` (Lines `34771–34797`)
```lean
theorem m45_pointwise_variance_decomp (C x mu : F) :
    (C * sq (x - mu)) / 2 = ((C * sq x) / 2 - (C * mu) * x) + (C * sq mu) / 2
```
- **LaTeX Statement**: $\frac{1}{2} C (x - \mu)^2 = \left(\frac{1}{2} C x^2 - C \mu x\right) + \frac{1}{2} C \mu^2$.
- **How It Is Proved**: Multiplies both sides by `2 ≠ 0` and expands $(x - \mu)(x - \mu) = (x^2 - 2 \mu x) + \mu^2$ via ring distributivity and associativity in `OrderedField F`.
- **Physical & Engineering Implications**: Pointwise quadratic completion around mean step increment $\mu = \frac{V}{N+1}$ enabling calculus-free variational optimization.

#### 29. `m45_sub_double_add` (Lines `34800–34805`)
```lean
theorem m45_sub_double_add (A B : F) : (A - (B + B)) + B = A - B
```
- **LaTeX Statement**: $\bigl(A - (B + B)\bigr) + B = A - B$.
- **How It Is Proved**: Rewrites subtraction as addition of negatives (`sub_eq_add_neg`, `neg_add`) and cancels `(-B) + B = 0`.
- **Physical & Engineering Implications**: Collapses the summed cross term $-2 B$ and mean term $+B$ in the global variance identity $(Q_{\text{sched}} - 2 B) + B = Q_{\text{sched}} - B$.

#### 30. `emergent_optimal_adiabatic_staircase_unique_minimum` — **Theorem 45.3** (Lines `34818–34913`)
```lean
theorem emergent_optimal_adiabatic_staircase_unique_minimum
    {C : F} (hC : (0 : F) < C) (N : Nat) (V : F) (v_sched : Nat → F)
    (hv0 : v_sched 0 = 0) (hvN : v_sched (N + 1) = V) :
    let K_F := m45_natToField (N + 1)
    let mu := V / K_F
    let Q_sched := finSum (N + 1) (fun k => (C * sq (v_sched (k.val + 1) - v_sched k.val)) / 2)
    let Q_var := finSum (N + 1) (fun k => (C * sq ((v_sched (k.val + 1) - v_sched k.val) - mu)) / 2)
    (Q_sched - ((C * sq V) / 2) / K_F = Q_var) ∧
    ((C * sq V) / (2 * K_F) ≤ Q_sched) ∧
    (Q_sched = (C * sq V) / (2 * K_F) ↔
      ∀ k : Fin (N + 1), v_sched (k.val + 1) - v_sched k.val = mu)
```
- **LaTeX Statement**: Across **all** $(N+1)$-step schedules $v_0 = 0 \to v_{N+1} = V$ ($C > 0$, $\mu = \frac{V}{N+1}$):
  $$\sum_{k=0}^{N} \frac{1}{2} C (v_{k+1} - v_k)^2 - \frac{\frac{1}{2} C V^2}{N + 1} = \sum_{k=0}^{N} \frac{1}{2} C \bigl((v_{k+1} - v_k) - \mu\bigr)^2 \ge 0,$$
  so $\frac{C V^2}{2(N+1)} \le Q_{\text{sched}}$, with equality **if and only if** $v_{k+1} - v_k = \frac{V}{N+1}$ for every $k \in \{0, \dots, N\}$.
- **How It Is Proved**: Sums `m45_pointwise_variance_decomp` over `Fin (N + 1)`, evaluates $\sum \Delta v_k = V$ by `m45_finSum_forward_telescope`, simplifies the linear cross sum to $B + B$ and constant sum to $B = \frac{C V^2 / 2}{K_F}$, applies `m45_sub_double_add` to get $Q_{\text{sched}} - B = Q_{\text{var}} \ge 0$, and proves equality iff $Q_{\text{var}} = 0$ iff each non-negative summand vanishes (`m45_finSum_eq_zero_of_nonneg`), cancelling $C > 0$ and $2 \ne 0$ and applying `m45_eq_zero_of_sq_eq_zero`.
- **Physical & Engineering Implications**: Establishes the fundamental variational design rule for stepwise adiabatic drivers and split-capacitor charge-recycling banks: **equal voltage spacing $\Delta V = V / (N+1)$** uniquely minimizes energy loss among all possible rail allocations.

#### 31. `emergent_optimal_adiabatic_staircase_node_voltages_unique` — **Corollary 45.3b** (Lines `34919–34942`)
```lean
theorem emergent_optimal_adiabatic_staircase_node_voltages_unique
    {C : F} (hC : (0 : F) < C) (N : Nat) (V : F) (v_sched : Nat → F)
    (hv0 : v_sched 0 = 0) (hvN : v_sched (N + 1) = V)
    (h_opt : finSum (N + 1) (fun k => (C * sq (v_sched (k.val + 1) - v_sched k.val)) / 2) =
               (C * sq V) / (2 * m45_natToField (N + 1))) :
    ∀ j : Nat, j ≤ N + 1 → v_sched j = m45_uniformStaircase N V j
```
- **LaTeX Statement**: If $v_0 = 0$, $v_{N+1} = V$, and $Q_{\text{sched}} = \frac{C V^2}{2(N+1)}$, then $\forall j \le N + 1,\; v_j = j \cdot \frac{V}{N + 1}$.
- **How It Is Proved**: Extracts $\Delta v_k = \frac{V}{N+1}$ for all $k < N + 1$ from Theorem 45.3's `↔` characterization, then inducts on `j` from $v_0 = 0$ using $v_{j+1} = (v_{j+1} - v_j) + v_j$ and `m45_uniformStaircase_props`.
- **Physical & Engineering Implications**: Upgrades increment-level uniqueness to exact node-voltage uniqueness: every intermediate tank capacitor rail voltage in an optimal $N$-tank adiabatic driver is uniquely pinned to $\frac{j}{N+1} V_{dd}$.

---

### Part 3: Switched-Capacitor Dickson / Flying-Capacitor Voltage-Doubler Exact Accounting

#### 32. `m45_boosted_plate_thevenin_energy_identity` (Lines `34952–34977`)
```lean
theorem m45_boosted_plate_thevenin_energy_identity (C_fly V_dd v_out_1 : F) :
    ((C_fly * sq V_dd) / 2 - (C_fly * sq (v_out_1 - V_dd)) / 2) +
      V_dd * (C_fly * (2 * V_dd - v_out_1)) =
    (C_fly * sq (2 * V_dd)) / 2 - (C_fly * sq v_out_1) / 2
```
- **LaTeX Statement**:
  $$\left(\frac{1}{2} C_{\text{fly}} V_{dd}^2 - \frac{1}{2} C_{\text{fly}} (v_{\text{out},1} - V_{dd})^2\right) + V_{dd} C_{\text{fly}} (2 V_{dd} - v_{\text{out},1}) = \frac{1}{2} C_{\text{fly}} (2 V_{dd})^2 - \frac{1}{2} C_{\text{fly}} v_{\text{out},1}^2.$$
- **How It Is Proved**: Factors both differences of squares via `midpoint_quadratic_diff`, notes that $V_{dd} - (v_{\text{out},1} - V_{dd}) = 2 V_{dd} - v_{\text{out},1}$ and $V_{dd} + (v_{\text{out},1} - V_{dd}) = v_{\text{out},1}$, factors out $C_{\text{fly}} (2 V_{dd} - v_{\text{out},1})$, and combines the midpoint potentials $\frac{v_{\text{out},1}}{2} + V_{dd} = \frac{2 V_{dd} + v_{\text{out},1}}{2}$.
- **Physical & Engineering Implications**: Exact Thévenin energy equivalence of bottom-plate bootstrapping: lifting $C_{\text{fly}}$'s bottom plate to $V_{dd}$ makes the combined $(C_{\text{fly}} + V_{dd}\text{ supply})$ subsystem energetically identical to a single grounded capacitor pre-charged to $2 V_{dd}$.

#### 33. `m45_two_cap_voltage_form_gap` (Lines `34983–35076`)
```lean
theorem m45_two_cap_voltage_form_gap {C1 C2 : F} (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2)
    (v1 v2 v_eq : F) (h_eq : (C1 + C2) * v_eq = C1 * v1 + C2 * v2) :
    ((C1 * sq v1) / 2 + (C2 * sq v2) / 2) - ((C1 + C2) * sq v_eq) / 2 =
      ((C1 * C2) / (2 * (C1 + C2))) * sq (v1 - v2)
```
- **LaTeX Statement**: For $C_1, C_2 > 0$ and $(C_1 + C_2) v_{\text{eq}} = C_1 v_1 + C_2 v_2$:
  $$\left(\frac{1}{2} C_1 v_1^2 + \frac{1}{2} C_2 v_2^2\right) - \frac{1}{2} (C_1 + C_2) v_{\text{eq}}^2 = \frac{C_1 C_2}{2 (C_1 + C_2)} (v_1 - v_2)^2.$$
- **How It Is Proved**: Clears the non-zero denominator $2 (C_1 + C_2)$ via `eq_of_mul_right_cancel`, substitutes $((C_1 + C_2) v_{\text{eq}})^2 = (C_1 v_1 + C_2 v_2)^2$, expands Lagrange's two-square identity $(C_1 v_1^2 + C_2 v_2^2)(C_1 + C_2) - (C_1 v_1 + C_2 v_2)^2 = C_1 C_2 (v_1 - v_2)^2$, and matches both sides.
- **Physical & Engineering Implications**: Classic two-capacitor charge-sharing loss formula in voltage form, showing that parallel charge redistribution dissipates $\frac{1}{2} C_{\text{series}} (\Delta V)^2$ where $C_{\text{series}} = \frac{C_1 C_2}{C_1 + C_2}$.

#### 34. `emergent_flying_capacitor_voltage_doubler_accounting` — **Theorem 45.4** (Lines `35097–35251`)
```lean
theorem emergent_flying_capacitor_voltage_doubler_accounting
    {C_fly C_out : F} (hC_fly : (0 : F) < C_fly) (hC_out : (0 : F) < C_out)
    (V_dd v_fly_0 v_out_0 v_out_1 : F) :
    let h_charge_cons :=
      C_fly * (v_out_1 - V_dd) + C_out * v_out_1 = C_fly * V_dd + C_out * v_out_0
    let U_cap_0 := (C_fly * sq V_dd) / 2 + (C_out * sq v_out_0) / 2
    let U_cap_1 := (C_fly * sq (v_out_1 - V_dd)) / 2 + (C_out * sq v_out_1) / 2
    let W_batt_2 := V_dd * (C_fly * (2 * V_dd - v_out_1))
    let Q_loss_2 := ((C_fly * C_out) / (2 * (C_fly + C_out))) * sq (2 * V_dd - v_out_0)
    ((V_dd * (C_fly * (V_dd - v_fly_0)) - ((C_fly * sq V_dd) / 2 - (C_fly * sq v_fly_0) / 2) =
        (C_fly * sq (V_dd - v_fly_0)) / 2) ∧
     (V_dd + V_dd = 2 * V_dd ∧ (2 * V_dd) - V_dd = V_dd)) ∧
    (h_charge_cons ↔ v_out_1 = ((2 * C_fly) * V_dd + C_out * v_out_0) / (C_fly + C_out)) ∧
    (h_charge_cons →
      (2 * V_dd - v_out_1 = (C_out / (C_fly + C_out)) * (2 * V_dd - v_out_0)) ∧
      (v_out_0 < 2 * V_dd → v_out_0 < v_out_1 ∧ v_out_1 < 2 * V_dd)) ∧
    (h_charge_cons →
      (U_cap_0 - U_cap_1) + W_batt_2 = Q_loss_2 ∧ (0 : F) ≤ Q_loss_2)
```
- **LaTeX Statement**: For $C_{\text{fly}} > 0$, $C_{\text{out}} > 0$:
  1. **Phase 1 & Bootstrap**: Phase-1 loss is $\frac{1}{2} C_{\text{fly}} (V_{dd} - v_{\text{fly},0})^2$, and open-circuit top potential shifts to $V_{dd} + V_{dd} = 2 V_{dd}$.
  2. **Phase-2 Charge Conservation**: $C_{\text{fly}}(v_{\text{out},1} - V_{dd}) + C_{\text{out}} v_{\text{out},1} = C_{\text{fly}} V_{dd} + C_{\text{out}} v_{\text{out},0} \iff v_{\text{out},1} = \frac{2 C_{\text{fly}} V_{dd} + C_{\text{out}} v_{\text{out},0}}{C_{\text{fly}} + C_{\text{out}}}$.
  3. **Monotone Step & Deficit Contraction**: $2 V_{dd} - v_{\text{out},1} = \frac{C_{\text{out}}}{C_{\text{fly}} + C_{\text{out}}} (2 V_{dd} - v_{\text{out},0})$, and $v_{\text{out},0} < 2 V_{dd} \implies v_{\text{out},0} < v_{\text{out},1} < 2 V_{dd}$.
  4. **Exact Phase-2 Energy Balance**: $(U_{\text{cap},0} - U_{\text{cap},1}) + W_{\text{batt},2} = \frac{C_{\text{fly}} C_{\text{out}}}{2(C_{\text{fly}} + C_{\text{out}})} (2 V_{dd} - v_{\text{out},0})^2 \ge 0$.
- **How It Is Proved**: Phase 1 follows from Theorem 45.1; Phase-2 voltage is solved via `eq_div_iff_mul_eq` with $C_{\text{fly}} + C_{\text{out}} > 0$; strict monotonic bracketing $v_{\text{out},0} < v_{\text{out},1} < 2 V_{dd}$ follows from positive step increment $\frac{C_{\text{fly}}}{C_{\text{fly}} + C_{\text{out}}}(2 V_{dd} - v_{\text{out},0}) > 0$ and positive remaining deficit $\frac{C_{\text{out}}}{C_{\text{fly}} + C_{\text{out}}}(2 V_{dd} - v_{\text{out},0}) > 0$; and Phase-2 energy conservation chains `m45_boosted_plate_thevenin_energy_identity` directly into `m45_two_cap_voltage_form_gap` with $v_1 = 2 V_{dd}$ and $v_2 = v_{\text{out},0}$.
- **Physical & Engineering Implications**: Complete charge-and-energy accounting of Dickson / flying-capacitor DC-DC voltage doublers used in flash memory wordline drivers, gate-drive bootstrap supplies, and on-chip PMICs — accounting for the often-forgotten Phase-2 rail work $V_{dd} \Delta Q$ during bottom-plate boosting.

#### 35. `emergent_flying_capacitor_multi_cycle_convergence` — **Corollary 45.4b** (Lines `35258–35291`)
```lean
theorem emergent_flying_capacitor_multi_cycle_convergence
    {C_fly C_out : F} (hC_fly : (0 : F) < C_fly) (hC_out : (0 : F) < C_out)
    (V_dd : F) (v_out : Nat → F)
    (h_cycle : ∀ c : Nat,
      C_fly * (v_out (c + 1) - V_dd) + C_out * v_out (c + 1) =
        C_fly * V_dd + C_out * v_out c) :
    let alpha := C_out / (C_fly + C_out)
    ((0 : F) < alpha ∧ alpha < 1) ∧
    (∀ K : Nat, 2 * V_dd - v_out K = m45_pow alpha K * (2 * V_dd - v_out 0))
```
- **LaTeX Statement**: Let $\alpha = \frac{C_{\text{out}}}{C_{\text{fly}} + C_{\text{out}}}$. Then $0 < \alpha < 1$, and after $K$ clock cycles,
  $$2 V_{dd} - v_{\text{out}}(K) = \alpha^K \bigl(2 V_{dd} - v_{\text{out}}(0)\bigr).$$
- **How It Is Proved**: Proves $0 < \alpha$ via `div_pos` and $\alpha < 1$ via `m45_lt_of_mul_pos_right` from $C_{\text{out}} < C_{\text{fly}} + C_{\text{out}}$, then inducts on `K` applying Theorem 45.4's single-cycle contraction `h_step` at each step $c \to c + 1$.
- **Physical & Engineering Implications**: Gives the exact closed-form unloaded startup settling trajectory and equivalent switched-capacitor time constant of a flying-capacitor charge pump.

---

### Part 4: Irreversible vs. Adiabatic CMOS Logic Bit-Erasure Clausius Entropy Floor

#### 36. `m45_uniformDischargeStaircase_props` (Lines `35304–35328`)
```lean
theorem m45_uniformDischargeStaircase_props (N : Nat) (V_dd : F) :
    m45_uniformDischargeStaircase N V_dd 0 = V_dd ∧
    m45_uniformDischargeStaircase N V_dd (N + 1) = 0 ∧
    (∀ k : Nat,
      m45_uniformDischargeStaircase N V_dd k - m45_uniformDischargeStaircase N V_dd (k + 1) =
        V_dd / m45_natToField (N + 1))
```
- **LaTeX Statement**: $v_{\text{dis}}(0) = V_{dd}$, $v_{\text{dis}}(N + 1) = 0$, and $\forall k \in \mathbb{N},\; v_{\text{dis}}(k) - v_{\text{dis}}(k + 1) = \frac{V_{dd}}{N + 1}$.
- **How It Is Proved**: Unfolds `m45_uniformDischargeStaircase`; verifies boundary values via `zero_mul`, `mul_div_cancel_left`, and `sub_self`; proves the constant downward step $d = \frac{V_{dd}}{N+1}$ via `neg_sub` and `sub_add_sub_cancel`.
- **Physical & Engineering Implications**: Certifies that the $(N+1)$-step adiabatic reset waveform reaches exact $0\text{ V}$ logic-0 ground in uniform downward steps.

#### 37. `emergent_cmos_irreversible_vs_adiabatic_erasure_entropy` — **Theorem 45.5** (Lines `35348–35459`)
```lean
theorem emergent_cmos_irreversible_vs_adiabatic_erasure_entropy
    {C T_amb : F} (hC : (0 : F) < C) (hT_amb : (0 : F) < T_amb)
    {V_dd : F} (hV_dd : V_dd ≠ 0) (N : Nat) :
    let K_F := m45_natToField (N + 1)
    let v_dis := m45_uniformDischargeStaircase N V_dd
    let E_bit := (C * sq V_dd) / 2
    let Q_direct := (C * sq ((0 : F) - V_dd)) / 2
    let dS_direct := (C * sq V_dd) / (2 * T_amb)
    let Q_adiab := finSum (N + 1) (fun k => (C * sq (v_dis (k.val + 1) - v_dis k.val)) / 2)
    let dS_adiab := ((C * sq V_dd) / (2 * T_amb)) / K_F
    let E_recovered := finSum (N + 1) (fun k => v_dis (k.val + 1) * (C * (v_dis k.val - v_dis (k.val + 1))))
    (Q_direct = E_bit ∧ Q_direct / T_amb = dS_direct ∧ (0 : F) < dS_direct) ∧
    (v_dis 0 = V_dd ∧ v_dis (N + 1) = 0 ∧
     Q_adiab = E_bit / K_F ∧ Q_adiab / T_amb = dS_adiab ∧ (0 : F) < dS_adiab) ∧
    (K_F * dS_adiab = dS_direct ∧ dS_adiab = dS_direct / K_F ∧
     (1 ≤ N → dS_adiab < dS_direct)) ∧
    (E_recovered = (m45_natToField N / K_F) * E_bit ∧
     E_recovered + Q_adiab = E_bit)
```
- **LaTeX Statement**: For $C > 0$, $T_{\text{amb}} > 0$, $V_{dd} \ne 0$, $E_{\text{bit}} = \frac{1}{2} C V_{dd}^2$, and $K_F = N + 1$:
  1. **Direct 1-Step Reset**: $Q_{\text{direct}} = E_{\text{bit}}$ and $\Delta S_{\text{direct}} = \frac{Q_{\text{direct}}}{T_{\text{amb}}} = \frac{C V_{dd}^2}{2 T_{\text{amb}}} > 0$.
  2. **$(N+1)$-Step Adiabatic Reset**: $Q_{\text{adiab}} = \frac{E_{\text{bit}}}{N + 1}$ and $\Delta S_{\text{adiab}} = \frac{Q_{\text{adiab}}}{T_{\text{amb}}} = \frac{\Delta S_{\text{direct}}}{N + 1} > 0$, with $\Delta S_{\text{adiab}} < \Delta S_{\text{direct}}$ whenever $N \ge 1$.
  3. **Exact Supply-Rail Energy Recovery**:
     $$E_{\text{recovered}} = \sum_{k=0}^{N} v_{\text{dis}}(k+1) C \bigl(v_{\text{dis}}(k) - v_{\text{dis}}(k+1)\bigr) = \frac{N}{N + 1} E_{\text{bit}}, \qquad E_{\text{recovered}} + Q_{\text{adiab}} = E_{\text{bit}}.$$
- **How It Is Proved**: Uses `m45_sq_sub_comm` and `m45_uniform_loss_collapse` to compute $Q_{\text{direct}}$ and $Q_{\text{adiab}}$; commutes `2`, `K_F`, and `T_amb` in denominators via `m45_div_div`; proves step-by-step energy recovery $E_{\text{rec},k} + Q_k = U_k - U_{k+1}$ from Theorem 45.1 and telescopes over `Fin (N + 1)` via `yee2d_finSum_telescope` to get $E_{\text{recovered}} + Q_{\text{adiab}} = E_{\text{bit}}$; finally solves $E_{\text{bit}} - \frac{E_{\text{bit}}}{N+1} = \frac{N}{N+1} E_{\text{bit}}$.
- **Physical & Engineering Implications**: Distinguishes **physical circuit charging/discharging dissipation** from **logical Landauer bit erasure**: when a logic gate's output transition is reversible (known to the power-clock driver), $\frac{N}{N+1}$ of the stored bit energy is returned directly into the power supply and Clausius entropy production $\Delta S_{\text{adiab}} = \frac{C V_{dd}^2}{2(N+1)T_{\text{amb}}}$ scales down as $\frac{1}{N+1}$ without limit.

#### 38. `emergent_adiabatic_cmos_full_charge_discharge_cycle` — **Corollary 45.6** (Lines `35468–35504`)
```lean
theorem emergent_adiabatic_cmos_full_charge_discharge_cycle
    {C T_amb : F} (hC : (0 : F) < C) (hT_amb : (0 : F) < T_amb)
    {V_dd : F} (hV_dd : V_dd ≠ 0) (N : Nat) :
    let K_F := m45_natToField (N + 1)
    let v_chg := m45_uniformStaircase N V_dd
    let v_dis := m45_uniformDischargeStaircase N V_dd
    let Q_cycle_cmos := (C * sq (V_dd - 0)) / 2 + (C * sq ((0 : F) - V_dd)) / 2
    let Q_cycle_adiab :=
      finSum (N + 1) (fun k => (C * sq (v_chg (k.val + 1) - v_chg k.val)) / 2) +
      finSum (N + 1) (fun k => (C * sq (v_dis (k.val + 1) - v_dis k.val)) / 2)
    Q_cycle_cmos = C * sq V_dd ∧
    Q_cycle_adiab = (C * sq V_dd) / K_F ∧
    K_F * (Q_cycle_adiab / T_amb) = Q_cycle_cmos / T_amb
```
- **LaTeX Statement**: Over a full $0 \to V_{dd} \to 0$ charge-and-reset switching cycle ($C > 0$, $T_{\text{amb}} > 0$, $V_{dd} \ne 0$):
  $$Q_{\text{cycle,CMOS}} = C V_{dd}^2, \qquad Q_{\text{cycle,adiab}} = \frac{C V_{dd}^2}{N + 1}, \qquad (N + 1) \frac{Q_{\text{cycle,adiab}}}{T_{\text{amb}}} = \frac{Q_{\text{cycle,CMOS}}}{T_{\text{amb}}}.$$
- **How It Is Proved**: Combines $\frac{1}{2} C V_{dd}^2 + \frac{1}{2} C V_{dd}^2 = C V_{dd}^2$ with Theorem 45.2 (upward staircase charging loss $\frac{C V_{dd}^2 / 2}{K_F}$) and Theorem 45.5 (downward staircase discharge loss $\frac{C V_{dd}^2 / 2}{K_F}$) via `m45_add_div` and `m45_div_div`.
- **Physical & Engineering Implications**: Establishes the iconic $P_{\text{dyn}} = f C V_{dd}^2$ CMOS dynamic power law alongside its exact $(N+1)$-step reversible adiabatic counterpart $P_{\text{adiab}} = \frac{f C V_{dd}^2}{N + 1}$, grounding ultra-low-power reversible VLSI, charge-recovery clock trees, and cryogenic quantum-control CMOS interfaces.