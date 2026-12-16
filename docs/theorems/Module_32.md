# Module 32: Emergent Electrochemical Intercalation Batteries, Nernst–Gibbs Open-Circuit Potential, Asymmetric Butler–Volmer Kinetics, & SoC Bregman Cell-Mixing Loss

## Visual Proof & Implication Series (Module 32)

### 1. Labeled Educational Infographic — Gouy-Stodola Exergy Destruction, 3D Maxwell-Yee Exact Sequence & Batteries/Hall Circulators (Modules 21–36)
![Module 32 Educational Infographic](../../graphics/infographic_11_exergy_3d_yee_circulator_m21_m36.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 32 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m32.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 32 Physical Architecture Plate](../../graphics/fig_12_omniphysical_16_domain_synthesis.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_32_Emergent_Electrochemical_Intercalation_Batteries.lean`](../../lean/modules/Module_32_Emergent_Electrochemical_Intercalation_Batteries.lean) (1,039 lines, **31 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source File:** `axiomatic_circuits.lean` (Lines 17929–18967)  
**Lean Section:** `AxiomaticCircuits.ElectrochemicalBatteryAndBregmanMixingModule`  
**Declaration Count:** 2 Structures (`structure`), 6 Definitions (`def`), and 31 Theorems (10 `private theorem` + 21 `theorem`) — **100% Documented**

![Electrochemical Intercalation Batteries](../../graphics/fig_03_semiconductor_ferroelectric_electrochem.jpg)

## Intuitive Visual Walkthrough

A lithium-ion or intercalation battery cell combines a **conservative nonlinear chemical energy reservoir** (governed by its Nernst–Gibbs open-circuit potential $\mu_{\mathrm{ocv}}(q)$ as ions intercalate into host crystal lattices) in series with **two irreversible dissipative barriers**: bulk electrolyte/SEI Ohmic resistance $R_{\mathrm{el}}$ and nonlinear electrode–electrolyte charge-transfer kinetics governed by the **asymmetric Butler–Volmer equation**. Module 32 formalizes all three phenomena over an arbitrary `OrderedField F` without transcendental calculus axioms or small-signal linearizations:

1. **Asymmetric Butler–Volmer Electrode Kinetics & Diode Isomorphism:** Building directly on an operational `BoltzmannExpLaw exp`, the asymmetric anodic-minus-cathodic Faradaic reaction law
$$i_{\mathrm{BV}}(\eta) = I_0 \bigl(\exp(\alpha_a \eta) - \exp(-\alpha_c \eta)\bigr)$$
is proved to satisfy `IsDriftDiffusionDiode` (`butler_volmer_is_drift_diffusion_diode`), guaranteeing zero net current at detailed-balance exchange equilibrium ($\eta = 0$), strict monotonicity across all anodic and cathodic polarizations, exact anodic–cathodic polarity reciprocity $i_{\mathrm{BV}}(I_0, \alpha_a, \alpha_c; -\eta) = -i_{\mathrm{BV}}(I_0, \alpha_c, \alpha_a; \eta)$ (`butler_volmer_anodic_cathodic_reciprocity`), and strict Second-Law interfacial reaction heat $\eta \cdot i_{\mathrm{BV}}(\eta) > 0$ for every $\eta \neq 0$ (`butler_volmer_strict_pos_overpotential_heat`).
2. **Nernst–Gibbs Open-Circuit Potential & Closed-Cycle Hysteresis:** For the nonlinear cubic intercalation OCV curve $\mu_{\mathrm{ocv}}(q) = E_0 + k_1 q + k_3 q^3$ ($k_1 > 0,\, k_3 \ge 0$) and quartic chemical Gibbs free energy $G_{\mathrm{chem}}(q) = E_0 q + \frac{1}{2} k_1 q^2 + \frac{1}{4} k_3 q^4$, Module 32 constructs a **division-by-variable-free polynomial secant chemical potential** $\mu_{\mathrm{sec}}(q_0, q_1)$ that satisfies $(q_1 - q_0)\mu_{\mathrm{sec}}(q_0, q_1) = G_{\mathrm{chem}}(q_1) - G_{\mathrm{chem}}(q_0)$ identically (`cubic_intercalation_satisfies_gibbs_law`). Around *any* closed $K$-step State-of-Charge cycle ($q_K = q_0$), conservative Gibbs energy telescopes to zero, proving that charging electrical work input strictly exceeds recovered discharging work by cumulative Ohmic + Butler–Volmer reaction heat: $W_{\mathrm{in}} - W_{\mathrm{out}} = Q_{\mathrm{loss}} > 0$ (`emergent_battery_roundtrip_work_in_gt_work_out`).
3. **Two-Battery SoC Equalization Bregman Mixing Loss:** What happens when two identical nonlinear cells at distinct initial States of Charge ($q_{1,0} \neq q_{2,0}$) are connected in parallel inside an EV or grid pack? Strict Nernst monotonicity (`muIntercalation_strict_mono`) forces both cells to converge to the midpoint charge $q_f = (q_{1,0} + q_{2,0})/2$. The nominal Nernst voltage plateau $E_0$ cancels completely (`bregmanIntercalation_plateau_invariance`), and the chemical Gibbs free energy lost to heat decomposes into the exact sum of **quartic sum-of-squares Gibbs Bregman divergences** $D_G(q_{1,0} \parallel q_f) + D_G(q_{2,0} \parallel q_f) > 0$ (`emergent_two_battery_soc_equalization_bregman_gap`)—which is proved **100% invariant** to busbar/electrolyte loop resistance $R_{\mathrm{loop}}$ (even when $R_{\mathrm{loop}} = 0$!), Butler–Volmer parameters, and time-stepping trajectory (`emergent_two_battery_parallel_trajectory_dissipation_invariance`).

### Architecture & Proof Dependency Flow

```mermaid
flowchart TD
    A["Asymmetric Butler-Volmer Law i_BV(η) = I0 (exp(α_a η) - exp(-α_c η))"] --> B["Drift-Diffusion Diode Isomorphism & Polarity Reciprocity (butler_volmer_is_drift_diffusion_diode)"]
    B --> C["Strict Second-Law Overpotential Heat η · i_BV(η) > 0 (butler_volmer_strict_pos_overpotential_heat)"]
    D["Cubic Nernst OCV μ_ocv(q) = E0 + k1 q + k3 q³ & Quartic Gibbs G_chem(q)"] --> E["Strict Thermodynamic Stability ∂μ/∂q > 0 (muIntercalation_strict_mono)"]
    D --> F["Division-Free Polynomial Secant Gibbs Law Δq · μ_sec = ΔG_chem (cubic_intercalation_satisfies_gibbs_law)"]
    C --> G["Single-Step Battery First & Second Law (emergent_battery_step_first_and_second_law)"]
    F --> G
    G --> H["Closed-Cycle Round-Trip Hysteresis Loss W_in - W_out = Q_loss > 0 (emergent_battery_roundtrip_work_in_gt_work_out)"]
    D --> I["Quartic Gibbs Bregman Divergence SOS & E0 Plateau Cancellation (bregmanIntercalation_four_mul_sos)"]
    E --> J["Two-Battery SoC Equalization Bregman Gap ΔG_mix = D_G(q1_0 || q_f) + D_G(q2_0 || q_f) > 0"]
    I --> J
    F --> K["Path- & R_loop-Independent Parallel Trajectory Heat Invariance (emergent_two_battery_parallel_trajectory_dissipation_invariance)"]
    J --> K
```

## Thermodynamic & Kinetic Contracts (`structure`) and Definitions (`def`)

### `structure IsButlerVolmerOverpotential` (Lines 18083–18085)

```lean
structure IsButlerVolmerOverpotential (eta_BV : F → F) : Prop where
  zero_current : eta_BV 0 = 0
  strict_mono  : ∀ i1 i2 : F, i1 < i2 → eta_BV i1 < eta_BV i2
```

**Mathematical Specification:**
$$\eta_{\mathrm{BV}}(0) = 0 \quad\land\quad \forall\, i_1, i_2 \in F,\; i_1 < i_2 \implies \eta_{\mathrm{BV}}(i_1) < \eta_{\mathrm{BV}}(i_2)$$

**Physical Role:** Operational axiomatization of an inverse (current-driven) electrochemical activation overpotential law $\eta_{\mathrm{BV}}(i)$: zero net activation drop at exchange equilibrium ($i = 0$) and strict monotonicity across cathodic ($i < 0$) and anodic ($i > 0$) Faradaic currents.

### `def butlerVolmerCurrent` (Lines 18090–18091)

```lean
def butlerVolmerCurrent (I_0 alpha_a alpha_c : F) (exp : F → F) (eta : F) : F :=
  I_0 * (exp (alpha_a * eta) - exp (-(alpha_c * eta)))
```

**Mathematical Definition:**
$$i_{\mathrm{BV}}(I_0, \alpha_a, \alpha_c; \eta) = I_0 \Bigl(\exp(\alpha_a \eta) - \exp(-\alpha_c \eta)\Bigr)$$

**Physical Role:** Full asymmetric **Butler–Volmer Faradaic electrode reaction current** parameterized by exchange current $I_0$, anodic transfer factor $\alpha_a$ ($\alpha_a F / (R T)$), cathodic transfer factor $\alpha_c$ ($\alpha_c F / (R T)$), and an abstract `BoltzmannExpLaw exp`.

### `def symmetricSinhBVCurrent` (Lines 18095–18096)

```lean
def symmetricSinhBVCurrent (I_0 alpha : F) (exp : F → F) (eta : F) : F :=
  I_0 * (exp (alpha * eta) - exp (-(alpha * eta)))
```

**Mathematical Definition:**
$$i_{\mathrm{BV,sym}}(I_0, \alpha; \eta) = I_0 \Bigl(\exp(\alpha \eta) - \exp(-\alpha \eta)\Bigr) = 2 I_0 \sinh(\alpha \eta)$$

**Physical Role:** Symmetric single-electron barrier ($\alpha_a = \alpha_c = \alpha$, charge-transfer symmetry factor $\beta = 1/2$) hyperbolic-sine Butler–Volmer reaction current common in symmetric Li-ion intercalation kinetics.

### `structure IntercalationGibbsLaw` (Lines 18207–18210)

```lean
structure IntercalationGibbsLaw (mu_ocv G_chem : F → F) (mu_sec : F → F → F) : Prop where
  diag_eq     : ∀ q : F, mu_sec q q = mu_ocv q
  strict_mono : ∀ q1 q2 : F, q1 < q2 → mu_ocv q1 < mu_ocv q2
  secant_eq   : ∀ q0 q1 : F, (q1 - q0) * mu_sec q0 q1 = G_chem q1 - G_chem q0
```

**Mathematical Specification:**
$$\bigl(\forall\, q,\; \mu_{\mathrm{sec}}(q, q) = \mu_{\mathrm{ocv}}(q)\bigr) \;\land\; \bigl(\forall\, q_1 < q_2,\; \mu_{\mathrm{ocv}}(q_1) < \mu_{\mathrm{ocv}}(q_2)\bigr) \;\land\; \bigl(\forall\, q_0, q_1,\; (q_1 - q_0)\,\mu_{\mathrm{sec}}(q_0, q_1) = G_{\mathrm{chem}}(q_1) - G_{\mathrm{chem}}(q_0)\bigr)$$

**Physical Role:** Discrete-gradient thermodynamic contract coupling open-circuit Nernst chemical potential $\mu_{\mathrm{ocv}}(q)$, stored intercalation Gibbs free energy $G_{\mathrm{chem}}(q)$, and singularity-free secant potential $\mu_{\mathrm{sec}}(q_0, q_1)$ so discrete time steps conserve chemical free energy with zero truncation drift.

### `def muIntercalation` (Lines 18214–18215)

```lean
def muIntercalation (E0 k1 k3 q : F) : F :=
  E0 + k1 * q + k3 * (q * sq q)
```

**Mathematical Definition:**
$$\mu_{\mathrm{ocv}}(E_0, k_1, k_3; q) = E_0 + k_1 q + k_3 q^3$$

**Physical Role:** Nonlinear intercalation open-circuit Nernst chemical potential (OCV) anchored around nominal voltage plateau $E_0$ (e.g., $3.2\,\mathrm{V}$ for $\mathrm{LiFePO_4}$ or $3.7\,\mathrm{V}$ for NMC), with linear Nernst/pseudocapacitive slope $k_1 > 0$ and cubic end-of-charge/end-of-discharge lattice-filling steepening $k_3 \ge 0$.

### `def muSecIntercalation` (Lines 18219–18220)

```lean
def muSecIntercalation (E0 k1 k3 q0 q1 : F) : F :=
  E0 + (k1 * (q1 + q0)) / 2 + ((k3 * (q1 + q0)) * (sq q1 + sq q0)) / 4
```

**Mathematical Definition:**
$$\mu_{\mathrm{sec}}(E_0, k_1, k_3; q_0, q_1) = E_0 + \frac{k_1(q_1 + q_0)}{2} + \frac{k_3(q_1 + q_0)(q_1^2 + q_0^2)}{4}$$

**Physical Role:** Exact division-by-variable-free polynomial secant open-circuit potential across finite SoC transition $q_0 \to q_1$, satisfying $(q_1 - q_0)\mu_{\mathrm{sec}}(q_0, q_1) = G_{\mathrm{chem}}(q_1) - G_{\mathrm{chem}}(q_0)$ identically even when $q_1 = q_0$.

### `def gIntercalation` (Lines 18224–18225)

```lean
def gIntercalation (E0 k1 k3 q : F) : F :=
  E0 * q + (k1 * sq q) / 2 + (k3 * sq (sq q)) / 4
```

**Mathematical Definition:**
$$G_{\mathrm{chem}}(E_0, k_1, k_3; q) = E_0 q + \frac{k_1 q^2}{2} + \frac{k_3 q^4}{4}$$

**Physical Role:** Stored chemical Gibbs free energy of intercalated charge $q$, whose formal derivative is $\mu_{\mathrm{ocv}}(q) = E_0 + k_1 q + k_3 q^3$.

### `def bregmanIntercalation` (Lines 18557–18559)

```lean
def bregmanIntercalation (E0 k1 k3 q qf : F) : F :=
  (gIntercalation E0 k1 k3 q - gIntercalation E0 k1 k3 qf) -
    muIntercalation E0 k1 k3 qf * (q - qf)
```

**Mathematical Definition:**
$$D_G(q \parallel q_f) = \bigl(G_{\mathrm{chem}}(q) - G_{\mathrm{chem}}(q_f)\bigr) - \mu_{\mathrm{ocv}}(q_f)\,(q - q_f)$$

**Physical Role:** Electrochemical Gibbs Bregman divergence of initial intercalation state $q$ relative to final equilibrium state $q_f$: measures the excess convex chemical free energy above the tangent hyperplane at $q_f$ that *must* be dissipated as irreversible heat during closed-charge SoC equalization.

## Complete Theorem Catalog (31 Theorems: 10 `private theorem` + 21 `theorem` — 100% Coverage)

### 1. `m29_neg_lt_neg` *(private helper theorem)* (Lines 17935–17940)

**Lean 4.15.0 Signature:**
```lean
private theorem m29_neg_lt_neg {a b : F} (h : a < b) : -b < -a
```

**Mathematical Statement:**
$$\forall\, a, b \in F,\quad a < b \implies -b < -a$$

**How It Is Proved:** Applies `lt_of_sub_pos`, simplifies $(-a) - (-b) = b - a$ via `sub_eq_add_neg` and `neg_neg`, and closes with `sub_pos_of_lt h`.

**Physical & Engineering Implications:** Order-reversing negation helper (`private theorem`) used twice in `butler_volmer_is_drift_diffusion_diode` to flip the cathodic argument $-\alpha_c \eta_2 < -\alpha_c \eta_1$ and flip back $-\exp(-\alpha_c \eta_1) < -\exp(-\alpha_c \eta_2)$.

### 2. `m29_add_lt_add` *(private helper theorem)* (Lines 17942–17946)

**Lean 4.15.0 Signature:**
```lean
private theorem m29_add_lt_add {a b c d : F} (hab : a < b) (hcd : c < d) :
    a + c < b + d
```

**Mathematical Statement:**
$$\forall\, a, b, c, d \in F,\quad a < b \land c < d \implies a + c < b + d$$

**How It Is Proved:** Applies `lt_of_sub_pos`, rewrites $(b + d) - (a + c) = (b - a) + (d - c)$ via `← sub_add_sub_comm`, and adds the two positive differences via `add_pos`.

**Physical & Engineering Implications:** Combines strict anodic current growth with strict cathodic current decay (`private theorem`) to establish strict global monotonicity of asymmetric Butler–Volmer kinetics.

### 3. `m29_two_mul` *(private helper theorem)* (Lines 17948–17950)

**Lean 4.15.0 Signature:**
```lean
private theorem m29_two_mul (x : F) : 2 * x = x + x
```

**Mathematical Statement:**
$$\forall\, x \in F,\quad 2 \cdot x = x + x$$

**How It Is Proved:** Unfolds $2$ to $1 + 1$ via `show (1 + 1) * x = x + x` and distributes via `add_mul` and `one_mul`.

**Physical & Engineering Implications:** Local doubling helper (`private theorem`) used in secant diagonal reduction $q + q = 2 q$ and Bregman sum-of-squares algebraic completions.

### 4. `m29_two_mul_two` *(private helper theorem)* (Lines 17952–17954)

**Lean 4.15.0 Signature:**
```lean
private theorem m29_two_mul_two : (2 : F) * 2 = 4
```

**Mathematical Statement:**
$$(2 : F) \cdot 2 = 4$$

**How It Is Proved:** Unfolds $(1 + 1)(1 + 1) = (1 + 1) + (1 + 1)$ and distributes via `mul_add`, `add_mul`, and `one_mul`.

**Physical & Engineering Implications:** Links half-denominators $/ 2$ and quartic Gibbs denominators $/ 4$ (`private theorem`) when clearing $4 = 2 \cdot 2$ in quartic intercalation proofs.

### 5. `m29_diff_sq` *(private helper theorem)* (Lines 17956–17962)

**Lean 4.15.0 Signature:**
```lean
private theorem m29_diff_sq (a b : F) : (a - b) * (a + b) = sq a - sq b
```

**Mathematical Statement:**
$$\forall\, a, b \in F,\quad (a - b)(a + b) = a^2 - b^2$$

**How It Is Proved:** Unfolds `sq`, expands $(a - b)(a + b)$ via `mul_add` and `sub_mul`, commutes $b \cdot a = a \cdot b$, and cancels $\mp a b$ via `sub_add_sub_cancel`.

**Physical & Engineering Implications:** Applied recursively (`private theorem`) both to $(q_1 - q_0)(q_1 + q_0) = q_1^2 - q_0^2$ and to $(q_1^2 - q_0^2)(q_1^2 + q_0^2) = q_1^4 - q_0^4$ to verify the quartic Gibbs secant law.

### 6. `m29_quad_secant_nonneg` *(private helper theorem)* (Lines 17964–18003)

**Lean 4.15.0 Signature:**
```lean
private theorem m29_quad_secant_nonneg (q0 q1 : F) :
    (0 : F) ≤ (sq q1 + q1 * q0) + sq q0
```

**Mathematical Statement:**
$$\forall\, q_0, q_1 \in F,\quad 0 \le q_1^2 + q_1 q_0 + q_0^2$$

**How It Is Proved:** Proves the exact polynomial sum-of-squares certificate $4(q_1^2 + q_1 q_0 + q_0^2) = (2 q_1 + q_0)^2 + 3 q_0^2$, applies `sq_nonneg` and `three_pos` to deduce $0 \le 4(q_1^2 + q_1 q_0 + q_0^2)$, and multiplies by $4^{-1} > 0$ (`inv_pos four_pos`).

**Physical & Engineering Implications:** Certifies non-negativity of the cubic difference quotient $(q_1^3 - q_0^3)/(q_1 - q_0) = q_1^2 + q_1 q_0 + q_0^2 \ge 0$ (`private theorem`), ensuring cubic phase-steepening $k_3 q^3$ never introduces non-monotonic spinodal instability when $k_3 \ge 0$.

### 7. `m29_quartic_bregman_sos` *(private helper theorem)* (Lines 18005–18043)

**Lean 4.15.0 Signature:**
```lean
private theorem m29_quartic_bregman_sos (q qf : F) :
    (sq (sq q) - sq (sq qf)) - 4 * ((qf * sq qf) * (q - qf)) =
      sq (q - qf) * (sq (q + qf) + 2 * sq qf)
```

**Mathematical Statement:**
$$\forall\, q, q_f \in F,\quad (q^4 - q_f^4) - 4 q_f^3 (q - q_f) = (q - q_f)^2 \Bigl((q + q_f)^2 + 2 q_f^2\Bigr)$$

**How It Is Proved:** Factors $q^4 - q_f^4 = (q - q_f)(q + q_f)(q^2 + q_f^2)$ via two applications of `m29_diff_sq`, pulls out $(q - q_f)$ from $(q^4 - q_f^4) - 4 q_f^3(q - q_f)$, decomposes $q^2 + q_f^2 = (q^2 - q_f^2) + 2 q_f^2$, and factors a second $(q - q_f)$ out of $(q + q_f)(q^2 - q_f^2) + ((q + q_f) - 2 q_f)(2 q_f^2)$.

**Physical & Engineering Implications:** **Exact Quartic Bregman Sum-of-Squares Factorization (`private theorem`):** proves without calculus or Taylor remainders that the Bregman divergence of $q^4 / 4$ around *any* state of charge $q_f$ factors cleanly into $(q - q_f)^2 ((q + q_f)^2 + 2 q_f^2) / 4 \ge 0$!

### 8. `m29_finSum_telescope_fwd` *(private helper theorem)* (Lines 18045–18055)

**Lean 4.15.0 Signature:**
```lean
private theorem m29_finSum_telescope_fwd : ∀ (K : Nat) (f : Nat → F),
    finSum K (fun k => f (k.val + 1) - f k.val) = f K - f 0
  | 0, f => (sub_self (f 0)).symm
  | n + 1, f => by
    show finSum n (fun k => f ((castSuccFin k).val + 1) - f (castSuccFin k).val) +
           (f ((lastFin n).val + 1) - f (lastFin n).val) = f (n + 1) - f 0
    have h_head :
        finSum n (fun k => f ((castSuccFin k).val + 1) - f (castSuccFin k).val) =
        finSum n (fun k => f (k.val + 1) - f k.val)
```

**Mathematical Statement:**
$$\forall\, K \in \mathbb{N},\; \forall\, f : \mathbb{N} \to F,\quad \sum_{k=0}^{K-1} \bigl(f(k + 1) - f(k)\bigr) = f(K) - f(0)$$

**How It Is Proved:** Proved by structural induction on `K`: `K = 0` reduces to $0 = f(0) - f(0)$ via `sub_self`, and `n + 1` splits off the `lastFin n` term and telescopes $(f(n+1) - f(n)) + (f(n) - f(0)) = f(n+1) - f(0)$ via `sub_add_sub_cancel`.

**Physical & Engineering Implications:** Forward discrete fundamental theorem of calculus (`private theorem`): telescopes stored chemical Gibbs energy $\sum \Delta G_{\mathrm{chem}} = G_{\mathrm{chem}}(q_K) - G_{\mathrm{chem}}(q_0)$ and total parallel-pack charge $\sum \Delta(q_1 + q_2) = 0$ across arbitrary $K$-step battery trajectories.

### 9. `m29_maxF_pos_neg_decomp` *(private helper theorem)* (Lines 18057–18075)

**Lean 4.15.0 Signature:**
```lean
private theorem m29_maxF_pos_neg_decomp [DecidableRel (fun a b : F => a < b)] (w : F) :
    maxF w 0 - maxF (-w) 0 = w
```

**Mathematical Statement:**
$$\forall\, w \in F,\quad \max(w, 0) - \max(-w, 0) = w$$

**How It Is Proved:** Unfolds `maxF` and case-splits constructively on `OrderedField.lt_trichotomy w 0` ($w < 0$, $w = 0$, $w > 0$), simplifying the conditional branches via `if_pos`, `if_neg`, and `m29_neg_lt_neg`.

**Physical & Engineering Implications:** Splits signed per-step terminal work $w_k = \Delta t_k v_k i_k$ into non-negative charging input work $w_k^+ = \max(w_k, 0)$ minus non-negative recovered discharging work $w_k^- = \max(-w_k, 0)$ (`private theorem`) across arbitrary multi-step load profiles.

### 10. `overpotential_law_strict_pos_heat` (Lines 18101–18106)

**Lean 4.15.0 Signature:**
```lean
theorem overpotential_law_strict_pos_heat {eta_BV : F → F}
    (hbv : IsButlerVolmerOverpotential eta_BV) {i : F} (hi : i ≠ 0) :
    (0 : F) < eta_BV i * i
```

**Mathematical Statement:**
$$\mathrm{IsButlerVolmerOverpotential}(\eta_{\mathrm{BV}}) \land i \neq 0 \implies 0 < \eta_{\mathrm{BV}}(i) \cdot i$$

**How It Is Proved:** Constructs `IsDriftDiffusionDiode eta_BV := ⟨hbv.zero_current, hbv.strict_mono⟩`, commutes $\eta_{\mathrm{BV}}(i) \cdot i = i \cdot \eta_{\mathrm{BV}}(i)$, and invokes `diode_strict_pos_power`.

**Physical & Engineering Implications:** Proves strict Second-Law entropy/heat generation at the electrode-electrolyte interface for *every* non-zero Faradaic current $i \neq 0$, whether charging ($i > 0,\, \eta_{\mathrm{BV}} > 0$) or discharging ($i < 0,\, \eta_{\mathrm{BV}} < 0$).

### 11. `overpotential_law_nonneg_heat` (Lines 18110–18115)

**Lean 4.15.0 Signature:**
```lean
theorem overpotential_law_nonneg_heat {eta_BV : F → F}
    (hbv : IsButlerVolmerOverpotential eta_BV) (i : F) :
    (0 : F) ≤ eta_BV i * i
```

**Mathematical Statement:**
$$\mathrm{IsButlerVolmerOverpotential}(\eta_{\mathrm{BV}}) \implies \forall\, i \in F,\; 0 \le \eta_{\mathrm{BV}}(i) \cdot i$$

**How It Is Proved:** Views `eta_BV` as an `IsDriftDiffusionDiode`, commutes multiplication, and delegates to `diode_nonneg_power`.

**Physical & Engineering Implications:** Guarantees unconditional interfacial passivity ($\eta_{\mathrm{BV}}(i) \cdot i \ge 0$) at all reaction currents including zero-current open-circuit rest.

### 12. `butler_volmer_is_drift_diffusion_diode` (Lines 18123–18146)

**Lean 4.15.0 Signature:**
```lean
theorem butler_volmer_is_drift_diffusion_diode {I_0 alpha_a alpha_c : F} {exp : F → F}
    (hI0 : (0 : F) < I_0) (haa : (0 : F) < alpha_a) (hac : (0 : F) < alpha_c)
    (hexp : BoltzmannExpLaw exp) :
    IsDriftDiffusionDiode (butlerVolmerCurrent I_0 alpha_a alpha_c exp)
```

**Mathematical Statement:**
$$I_0 > 0 \land \alpha_a > 0 \land \alpha_c > 0 \land \mathrm{BoltzmannExpLaw}(\exp) \implies \mathrm{IsDriftDiffusionDiode}\bigl(i_{\mathrm{BV}}(I_0, \alpha_a, \alpha_c; \cdot)\bigr)$$

**How It Is Proved:** Verifies detailed-balance equilibrium $i_{\mathrm{BV}}(0) = I_0(\exp(0) - \exp(0)) = 0$ via `hexp.exp_zero` and `sub_self`. For $\eta_1 < \eta_2$, proves $\exp(\alpha_a \eta_1) < \exp(\alpha_a \eta_2)$ and $-\exp(-\alpha_c \eta_1) < -\exp(-\alpha_c \eta_2)$ via `hexp.strict_mono` and `m29_neg_lt_neg`, sums them via `m29_add_lt_add`, and scales by $I_0 > 0$.

**Physical & Engineering Implications:** Establishes a deep structural isomorphism between semiconductor $p$-$n$ junction drift-diffusion diodes and asymmetric electrochemical Butler–Volmer reaction interfaces—allowing every MNA passivity and Newton uniqueness theorem proved for diodes to apply directly to battery electrodes!

### 13. `butler_volmer_strict_pos_overpotential_heat` (Lines 18152–18156)

**Lean 4.15.0 Signature:**
```lean
theorem butler_volmer_strict_pos_overpotential_heat {I_0 alpha_a alpha_c : F} {exp : F → F}
    (hI0 : (0 : F) < I_0) (haa : (0 : F) < alpha_a) (hac : (0 : F) < alpha_c)
    (hexp : BoltzmannExpLaw exp) {eta : F} (heta : eta ≠ 0) :
    (0 : F) < eta * butlerVolmerCurrent I_0 alpha_a alpha_c exp eta
```

**Mathematical Statement:**
$$I_0, \alpha_a, \alpha_c > 0 \land \mathrm{BoltzmannExpLaw}(\exp) \land \eta \neq 0 \implies 0 < \eta \cdot i_{\mathrm{BV}}(I_0, \alpha_a, \alpha_c; \eta)$$

**How It Is Proved:** Composes `butler_volmer_is_drift_diffusion_diode` directly with `diode_strict_pos_power`.

**Physical & Engineering Implications:** Certifies strictly positive charge-transfer activation heat $\eta \cdot i_{\mathrm{BV}}(\eta) > 0$ across asymmetric Tafel/Butler–Volmer barriers ($\alpha_a \neq \alpha_c$) whenever an electrode is polarized away from equilibrium ($\eta \neq 0$).

### 14. `butler_volmer_nonneg_overpotential_heat` (Lines 18160–18164)

**Lean 4.15.0 Signature:**
```lean
theorem butler_volmer_nonneg_overpotential_heat {I_0 alpha_a alpha_c : F} {exp : F → F}
    (hI0 : (0 : F) < I_0) (haa : (0 : F) < alpha_a) (hac : (0 : F) < alpha_c)
    (hexp : BoltzmannExpLaw exp) (eta : F) :
    (0 : F) ≤ eta * butlerVolmerCurrent I_0 alpha_a alpha_c exp eta
```

**Mathematical Statement:**
$$I_0, \alpha_a, \alpha_c > 0 \land \mathrm{BoltzmannExpLaw}(\exp) \implies \forall\, \eta \in F,\; 0 \le \eta \cdot i_{\mathrm{BV}}(I_0, \alpha_a, \alpha_c; \eta)$$

**How It Is Proved:** Composes `butler_volmer_is_drift_diffusion_diode` directly with `diode_nonneg_power`.

**Physical & Engineering Implications:** Proves global four-quadrant passivity of asymmetric Butler–Volmer kinetics over any ordered field.

### 15. `butler_volmer_anodic_cathodic_reciprocity` (Lines 18170–18175)

**Lean 4.15.0 Signature:**
```lean
theorem butler_volmer_anodic_cathodic_reciprocity
    (I_0 alpha_a alpha_c : F) (exp : F → F) (eta : F) :
    butlerVolmerCurrent I_0 alpha_a alpha_c exp (-eta) =
      -(butlerVolmerCurrent I_0 alpha_c alpha_a exp eta)
```

**Mathematical Statement:**
$$i_{\mathrm{BV}}(I_0, \alpha_a, \alpha_c; -\eta) = -\,i_{\mathrm{BV}}(I_0, \alpha_c, \alpha_a; \eta)$$

**How It Is Proved:** Unfolds `butlerVolmerCurrent`, pushes negation into $\alpha_a(-\eta) = -(\alpha_a \eta)$ and $-(\alpha_c(-\eta)) = \alpha_c \eta$ via `mul_neg` and `neg_neg`, and flips the difference via `← neg_sub` and `mul_neg`—requiring **zero** homomorphism properties of `exp`!

**Physical & Engineering Implications:** Formalizes **anodic–cathodic charge-transfer duality**: reversing overpotential sign ($\eta \mapsto -\eta$, switching from charging to discharging) negates net current while exchanging the roles of the anodic barrier $\alpha_a$ and cathodic barrier $\alpha_c$, explaining asymmetric fast-charge vs. high-rate-discharge Tafel slopes in Li-ion cells.

### 16. `symmetric_sinh_bv_is_butler_volmer` (Lines 18182–18197)

**Lean 4.15.0 Signature:**
```lean
theorem symmetric_sinh_bv_is_butler_volmer {I_0 alpha : F} {exp : F → F}
    (hI0 : (0 : F) < I_0) (ha : (0 : F) < alpha) (hexp : BoltzmannExpLaw exp) :
    (∀ eta : F, symmetricSinhBVCurrent I_0 alpha exp eta =
      butlerVolmerCurrent I_0 alpha alpha exp eta) ∧
    IsDriftDiffusionDiode (symmetricSinhBVCurrent I_0 alpha exp) ∧
    IsButlerVolmerOverpotential (symmetricSinhBVCurrent I_0 alpha exp) ∧
    (∀ eta : F, symmetricSinhBVCurrent I_0 alpha exp (-eta) =
      -(symmetricSinhBVCurrent I_0 alpha exp eta)) ∧
    (∀ eta : F, eta ≠ 0 → (0 : F) < eta * symmetricSinhBVCurrent I_0 alpha exp eta)
```

**Mathematical Statement:**
$$I_0 > 0 \land \alpha > 0 \land \mathrm{BoltzmannExpLaw}(\exp) \implies \bigl(i_{\mathrm{BV,sym}} = i_{\mathrm{BV}}(I_0,\alpha,\alpha)\bigr) \;\land\; \mathrm{IsDriftDiffusionDiode}(i_{\mathrm{BV,sym}}) \;\land\; \mathrm{IsButlerVolmerOverpotential}(i_{\mathrm{BV,sym}}) \;\land\; \bigl(i_{\mathrm{BV,sym}}(-\eta) = -i_{\mathrm{BV,sym}}(\eta)\bigr) \;\land\; \bigl(\eta \neq 0 \implies \eta \cdot i_{\mathrm{BV,sym}}(\eta) > 0\bigr)$$

**How It Is Proved:** Specializes `butler_volmer_is_drift_diffusion_diode` and `butler_volmer_anodic_cathodic_reciprocity` to $\alpha_a = \alpha_c = \alpha$, verifying definitional equality by `rfl`, odd symmetry $i_{\mathrm{BV,sym}}(-\eta) = -i_{\mathrm{BV,sym}}(\eta)$, and strict dissipation via `diode_strict_pos_power`.

**Physical & Engineering Implications:** Certifies the symmetric $2 I_0 \sinh(\alpha \eta)$ single-electron transfer model used in Doyle–Fuller–Newman (DFN) and Single-Particle Model (SPM) lithium-ion battery simulators.

### 17. `m29_muIntercalation_diff_factor` *(private helper theorem)* (Lines 18227–18251)

**Lean 4.15.0 Signature:**
```lean
private theorem m29_muIntercalation_diff_factor (E0 k1 k3 q0 q1 : F) :
    muIntercalation E0 k1 k3 q1 - muIntercalation E0 k1 k3 q0 =
      (q1 - q0) * (k1 + k3 * ((sq q1 + q1 * q0) + sq q0))
```

**Mathematical Statement:**
$$\mu_{\mathrm{ocv}}(E_0, k_1, k_3; q_1) - \mu_{\mathrm{ocv}}(E_0, k_1, k_3; q_0) = (q_1 - q_0)\Bigl(k_1 + k_3(q_1^2 + q_1 q_0 + q_0^2)\Bigr)$$

**How It Is Proved:** Unfolds `muIntercalation`, cancels the constant Nernst plateau $E_0 - E_0 = 0$, factors the cubic difference $q_1^3 - q_0^3 = (q_1 - q_0)(q_1^2 + q_1 q_0 + q_0^2)$ by adding and subtracting intermediate products $q_0 q_1^2$ and $q_0^2 q_1$ (`sub_add_sub_cancel`), and factors $(q_1 - q_0)$ out (`private theorem`).

**Physical & Engineering Implications:** Exact polynomial difference-quotient factorization of the cubic OCV curve, isolating the differential intercalation elastance $k_1 + k_3(q_1^2 + q_1 q_0 + q_0^2)$.

### 18. `muIntercalation_strict_mono` (Lines 18256–18264)

**Lean 4.15.0 Signature:**
```lean
theorem muIntercalation_strict_mono (E0 : F) {k1 k3 : F}
    (hk1 : (0 : F) < k1) (hk3 : (0 : F) ≤ k3) :
    ∀ q1 q2 : F, q1 < q2 → muIntercalation E0 k1 k3 q1 < muIntercalation E0 k1 k3 q2
```

**Mathematical Statement:**
$$k_1 > 0 \land k_3 \ge 0 \implies \forall\, q_1 < q_2,\; \mu_{\mathrm{ocv}}(E_0, k_1, k_3; q_1) < \mu_{\mathrm{ocv}}(E_0, k_1, k_3; q_2)$$

**How It Is Proved:** Factors $\mu_{\mathrm{ocv}}(q_2) - \mu_{\mathrm{ocv}}(q_1)$ via `m29_muIntercalation_diff_factor` and multiplies $q_2 - q_1 > 0$ by $k_1 + k_3(q_2^2 + q_2 q_1 + q_1^2) > 0$ using `hk1 : 0 < k1`, `hk3 : 0 ≤ k3`, and `m29_quad_secant_nonneg`.

**Physical & Engineering Implications:** Proves strict **thermodynamic chemical stability** ($\partial \mu_{\mathrm{ocv}} / \partial q > 0$) across all states of charge: equal open-circuit voltage uniquely identifies equal state of charge, enabling unambiguous OCV-based BMS SoC estimation and forcing parallel cells to equalize to identical SoC.

### 19. `cubic_intercalation_satisfies_gibbs_law` (Lines 18269–18337)

**Lean 4.15.0 Signature:**
```lean
theorem cubic_intercalation_satisfies_gibbs_law (E0 : F) {k1 k3 : F}
    (hk1 : (0 : F) < k1) (hk3 : (0 : F) ≤ k3) :
    IntercalationGibbsLaw
      (muIntercalation E0 k1 k3)
      (gIntercalation E0 k1 k3)
      (muSecIntercalation E0 k1 k3)
```

**Mathematical Statement:**
$$k_1 > 0 \land k_3 \ge 0 \implies \mathrm{IntercalationGibbsLaw}\bigl(\mu_{\mathrm{ocv}}(E_0,k_1,k_3),\; G_{\mathrm{chem}}(E_0,k_1,k_3),\; \mu_{\mathrm{sec}}(E_0,k_1,k_3)\bigr)$$

**How It Is Proved:** Proves diagonal consistency $\mu_{\mathrm{sec}}(q,q) = \mu_{\mathrm{ocv}}(q)$ using $q + q = 2q$ and $2 \cdot 2 = 4$; cites `muIntercalation_strict_mono` for strict monotonicity; and proves the exact discrete Gibbs work law $(q_1 - q_0)\mu_{\mathrm{sec}}(q_0, q_1) = G_{\mathrm{chem}}(q_1) - G_{\mathrm{chem}}(q_0)$ by clearing $/ 4$ (`eq_of_mul_right_cancel four_ne_zero`) and applying `m29_diff_sq` to both $q_1^2 - q_0^2$ and $q_1^4 - q_0^4$.

**Physical & Engineering Implications:** Provides a completely division-by-$\Delta q$-free discrete-gradient battery OCV integrator that preserves stored Gibbs free energy to machine precision across arbitrarily coarse or resting ($q_1 = q_0$) simulation time steps.

### 20. `emergent_battery_step_energy_balance` (Lines 18345–18365)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_battery_step_energy_balance
    {mu_ocv G_chem : F → F} {mu_sec : F → F → F}
    (h_gibbs : IntercalationGibbsLaw mu_ocv G_chem mu_sec)
    {q0 q1 dt i_cell R_el eta_BV v_term : F}
    (h_faraday : q1 - q0 = dt * i_cell)
    (h_vterm : v_term = mu_sec q0 q1 + R_el * i_cell + eta_BV) :
    (G_chem q1 - G_chem q0) + dt * (R_el * sq i_cell + eta_BV * i_cell) =
      dt * (v_term * i_cell)
```

**Mathematical Statement:**
$$q_1 - q_0 = \Delta t \, i_{\mathrm{cell}} \;\land\; v_{\mathrm{term}} = \mu_{\mathrm{sec}}(q_0, q_1) + R_{\mathrm{el}} i_{\mathrm{cell}} + \eta_{\mathrm{BV}} \implies \bigl(G_{\mathrm{chem}}(q_1) - G_{\mathrm{chem}}(q_0)\bigr) + \Delta t\bigl(R_{\mathrm{el}} i_{\mathrm{cell}}^2 + \eta_{\mathrm{BV}} i_{\mathrm{cell}}\bigr) = \Delta t\bigl(v_{\mathrm{term}} i_{\mathrm{cell}}\bigr)$$

**How It Is Proved:** Rewrites $G_{\mathrm{chem}}(q_1) - G_{\mathrm{chem}}(q_0) = (q_1 - q_0)\mu_{\mathrm{sec}}(q_0, q_1)$ via `h_gibbs.secant_eq`, substitutes Faraday charge continuity $q_1 - q_0 = \Delta t \, i_{\mathrm{cell}}$, and collects terms to match $\Delta t (v_{\mathrm{term}} i_{\mathrm{cell}})$.

**Physical & Engineering Implications:** Exact single-step First-Law energy accounting for an electrochemical cell: terminal electrical energy $\Delta t v_{\mathrm{term}} i_{\mathrm{cell}}$ partitions without residual into stored chemical Gibbs free energy $\Delta G_{\mathrm{chem}}$, electrolyte/SEI Ohmic Joule heat $\Delta t R_{\mathrm{el}} i^2$, and interfacial Butler–Volmer reaction heat $\Delta t \eta_{\mathrm{BV}} i$.

### 21. `emergent_battery_step_first_and_second_law` (Lines 18374–18385)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_battery_step_first_and_second_law
    {mu_ocv G_chem : F → F} {mu_sec : F → F → F}
    (h_gibbs : IntercalationGibbsLaw mu_ocv G_chem mu_sec)
    {q0 q1 dt i_cell R_el eta_BV v_term : F}
    (h_faraday : q1 - q0 = dt * i_cell)
    (h_vterm : v_term = mu_sec q0 q1 + R_el * i_cell + eta_BV)
    (hdt : (0 : F) ≤ dt) (hR : (0 : F) ≤ R_el) (hbv : (0 : F) ≤ eta_BV * i_cell) :
    ((G_chem q1 - G_chem q0) + dt * (R_el * sq i_cell + eta_BV * i_cell) =
      dt * (v_term * i_cell)) ∧
    ((0 : F) ≤ dt * (R_el * sq i_cell + eta_BV * i_cell))
```

**Mathematical Statement:**
$$\Delta t \ge 0 \land R_{\mathrm{el}} \ge 0 \land \eta_{\mathrm{BV}} i_{\mathrm{cell}} \ge 0 \implies \Bigl(\Delta G_{\mathrm{chem}} + \Delta t(R_{\mathrm{el}} i_{\mathrm{cell}}^2 + \eta_{\mathrm{BV}} i_{\mathrm{cell}}) = \Delta t(v_{\mathrm{term}} i_{\mathrm{cell}})\Bigr) \;\land\; \Bigl(0 \le \Delta t(R_{\mathrm{el}} i_{\mathrm{cell}}^2 + \eta_{\mathrm{BV}} i_{\mathrm{cell}})\Bigr)$$

**How It Is Proved:** Pairs `emergent_battery_step_energy_balance` with non-negativity of $\Delta t (R_{\mathrm{el}} i_{\mathrm{cell}}^2 + \eta_{\mathrm{BV}} i_{\mathrm{cell}})$ via `mul_nonneg`, `add_nonneg`, and `sq_nonneg`.

**Physical & Engineering Implications:** Simultaneous First- and Second-Law step certificate for battery thermal-electrochemical management systems: guarantees both exact energy conservation and non-negative irreversible cell heating on every step.

### 22. `emergent_battery_roundtrip_efficiency_loss` (Lines 18396–18447)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_battery_roundtrip_efficiency_loss
    {K : Nat} {mu_ocv G_chem : F → F} {mu_sec : F → F → F}
    (h_gibbs : IntercalationGibbsLaw mu_ocv G_chem mu_sec)
    {q : Nat → F} {dt i_cell eta_BV v_term : Fin K → F} {R_el : F}
    (h_faraday : ∀ k : Fin K, q (k.val + 1) - q k.val = dt k * i_cell k)
    (h_vterm : ∀ k : Fin K,
      v_term k = mu_sec (q k.val) (q (k.val + 1)) + R_el * i_cell k + eta_BV k)
    (h_closed : q K = q 0)
    (hR : (0 : F) ≤ R_el)
    (hdt : ∀ k : Fin K, (0 : F) ≤ dt k)
    (hbv_nn : ∀ k : Fin K, (0 : F) ≤ eta_BV k * i_cell k)
    (hbv_pos : ∀ k : Fin K, eta_BV k ≠ 0 → (0 : F) < eta_BV k * i_cell k)
    (k0 : Fin K) (hdt0 : (0 : F) < dt k0) (hi0 : i_cell k0 ≠ 0)
    (h_active : (0 : F) < R_el ∨ eta_BV k0 ≠ 0) :
    let Q_loss
```

**Mathematical Statement:**
$$q(K) = q(0) \land (\exists\, k_0,\; \Delta t_{k_0} > 0 \land i_{k_0} \neq 0 \land (R_{\mathrm{el}} > 0 \lor \eta_{\mathrm{BV},k_0} \neq 0)) \implies W_{\mathrm{net}} := \sum_{k=0}^{K-1} \Delta t_k v_k i_k = Q_{\mathrm{loss}} := \sum_{k=0}^{K-1} \Delta t_k\bigl(R_{\mathrm{el}} i_k^2 + \eta_{\mathrm{BV},k} i_k\bigr) \;\land\; 0 < W_{\mathrm{net}}$$

**How It Is Proved:** Sums `emergent_battery_step_energy_balance` over `Fin K`, telescopes $\sum (G_{\mathrm{chem}}(q_{k+1}) - G_{\mathrm{chem}}(q_k)) = G_{\mathrm{chem}}(q_K) - G_{\mathrm{chem}}(q_0) = 0$ via `m29_finSum_telescope_fwd` and `h_closed : q K = q 0`, and proves $0 < Q_{\mathrm{loss}}$ at active step `k0` via `finSum_pos_of_pos_at`.

**Physical & Engineering Implications:** **Closed-Cycle Battery Round-Trip Efficiency Theorem:** over *any* periodic $K$-step charge/discharge cycle returning to its initial State of Charge ($100\%$ Coulombic efficiency, $q_K = q_0$), conservative Gibbs energy cancels completely, proving that round-trip energy efficiency is strictly $< 100\%$ ($W_{\mathrm{net}} = Q_{\mathrm{loss}} > 0$) whenever any electrolyte resistance or Butler–Volmer activation barrier is traversed.

### 23. `emergent_battery_roundtrip_work_in_gt_work_out` (Lines 18455–18488)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_battery_roundtrip_work_in_gt_work_out
    [DecidableRel (fun a b : F => a < b)]
    {K : Nat} {mu_ocv G_chem : F → F} {mu_sec : F → F → F}
    (h_gibbs : IntercalationGibbsLaw mu_ocv G_chem mu_sec)
    {q : Nat → F} {dt i_cell eta_BV v_term : Fin K → F} {R_el : F}
    (h_faraday : ∀ k : Fin K, q (k.val + 1) - q k.val = dt k * i_cell k)
    (h_vterm : ∀ k : Fin K,
      v_term k = mu_sec (q k.val) (q (k.val + 1)) + R_el * i_cell k + eta_BV k)
    (h_closed : q K = q 0)
    (hR : (0 : F) ≤ R_el)
    (hdt : ∀ k : Fin K, (0 : F) ≤ dt k)
    (hbv_nn : ∀ k : Fin K, (0 : F) ≤ eta_BV k * i_cell k)
    (hbv_pos : ∀ k : Fin K, eta_BV k ≠ 0 → (0 : F) < eta_BV k * i_cell k)
    (k0 : Fin K) (hdt0 : (0 : F) < dt k0) (hi0 : i_cell k0 ≠ 0)
    (h_active : (0 : F) < R_el ∨ eta_BV k0 ≠ 0) :
    let W_in
```

**Mathematical Statement:**
$$q(K) = q(0) \implies W_{\mathrm{in}} - W_{\mathrm{out}} = Q_{\mathrm{loss}} \;\land\; W_{\mathrm{out}} < W_{\mathrm{in}} \quad\text{where } W_{\mathrm{in}} = \sum_{k=0}^{K-1}\max(\Delta t_k v_k i_k, 0),\; W_{\mathrm{out}} = \sum_{k=0}^{K-1}\max(-\Delta t_k v_k i_k, 0)$$

**How It Is Proved:** Applies `m29_maxF_pos_neg_decomp` term-by-term across `finSum K` to rewrite $W_{\mathrm{in}} - W_{\mathrm{out}} = W_{\mathrm{net}}$, substitutes `emergent_battery_roundtrip_efficiency_loss` ($W_{\mathrm{net}} = Q_{\mathrm{loss}} > 0$), and concludes $W_{\mathrm{out}} < W_{\mathrm{in}}$ via `lt_of_sub_pos`.

**Physical & Engineering Implications:** Directly bounds practical grid-storage and EV battery energy efficiency $\eta_{\mathrm{RT}} = W_{\mathrm{out}} / W_{\mathrm{in}} < 1$ across arbitrary dynamic multi-step drive/regen profiles without assuming constant-current cycling.

### 24. `emergent_battery_two_step_charge_discharge_hysteresis` (Lines 18496–18550)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_battery_two_step_charge_discharge_hysteresis
    {mu_ocv G_chem : F → F} {mu_sec : F → F → F}
    (h_gibbs : IntercalationGibbsLaw mu_ocv G_chem mu_sec)
    {q0 q1 dt_chg i_chg eta_chg v_chg dt_dis i_dis eta_dis v_dis R_el : F}
    (h_far_chg : q1 - q0 = dt_chg * i_chg)
    (h_far_dis : q0 - q1 = dt_dis * (-i_dis))
    (h_v_chg : v_chg = mu_sec q0 q1 + R_el * i_chg + eta_chg)
    (h_v_dis : v_dis = mu_sec q1 q0 + R_el * (-i_dis) + eta_dis)
    (hR : (0 : F) ≤ R_el)
    (hdt_chg : (0 : F) < dt_chg) (hdt_dis : (0 : F) ≤ dt_dis)
    (hi_chg : i_chg ≠ 0)
    (hbv_chg : (0 : F) ≤ eta_chg * i_chg)
    (hbv_dis : (0 : F) ≤ eta_dis * (-i_dis))
    (h_active : (0 : F) < R_el ∨ (0 : F) < eta_chg * i_chg) :
    let W_chg
```

**Mathematical Statement:**
$$(q_1 - q_0 = \Delta t_{\mathrm{chg}} i_{\mathrm{chg}}) \land (q_0 - q_1 = -\Delta t_{\mathrm{dis}} i_{\mathrm{dis}}) \implies W_{\mathrm{chg}} - W_{\mathrm{dis}} = \Delta t_{\mathrm{chg}}(R_{\mathrm{el}} i_{\mathrm{chg}}^2 + \eta_{\mathrm{chg}} i_{\mathrm{chg}}) + \Delta t_{\mathrm{dis}}(R_{\mathrm{el}}(-i_{\mathrm{dis}})^2 + \eta_{\mathrm{dis}}(-i_{\mathrm{dis}})) > 0 \;\land\; W_{\mathrm{dis}} < W_{\mathrm{chg}}$$

**How It Is Proved:** Instantiates `emergent_battery_step_energy_balance` on the charging leg ($q_0 \to q_1$, current $+i_{\mathrm{chg}}$) and discharging leg ($q_1 \to q_0$, cell current $-i_{\mathrm{dis}}$), cancels $(G_{\mathrm{chem}}(q_1) - G_{\mathrm{chem}}(q_0)) + (G_{\mathrm{chem}}(q_0) - G_{\mathrm{chem}}(q_1)) = 0$ via `sub_add_sub_cancel`, and proves strict positivity without needing `[DecidableRel]`.

**Physical & Engineering Implications:** Explains the familiar **charge–discharge voltage hysteresis loop** on battery galvanostatic cycling plots ($v_{\mathrm{chg}} > \mu_{\mathrm{sec}} > v_{\mathrm{dis}}$): the area enclosed between the charging and discharging V–Q curves equals the exact two-leg Ohmic + Butler–Volmer heat $W_{\mathrm{chg}} - W_{\mathrm{dis}} > 0$.

### 25. `bregmanIntercalation_plateau_invariance` (Lines 18564–18592)

**Lean 4.15.0 Signature:**
```lean
theorem bregmanIntercalation_plateau_invariance (E0 k1 k3 q qf : F) :
    bregmanIntercalation E0 k1 k3 q qf = bregmanIntercalation 0 k1 k3 q qf
```

**Mathematical Statement:**
$$D_G(E_0, k_1, k_3; q \parallel q_f) = D_G(0, k_1, k_3; q \parallel q_f)$$

**How It Is Proved:** Unfolds `bregmanIntercalation`, `gIntercalation`, and `muIntercalation`, separates the linear plateau terms $(E_0 q - E_0 q_f) = E_0(q - q_f)$ inside $\Delta G_{\mathrm{chem}}$ from the tangent term $E_0(q - q_f)$ inside $\mu_{\mathrm{ocv}}(q_f)(q - q_f)$, and cancels $E_0(q - q_f) - E_0(q - q_f) = 0$ via `sub_self`.

**Physical & Engineering Implications:** **Nernst Plateau Cancellation Law:** proves that a battery chemistry's nominal voltage plateau $E_0$ (whether $2.3\,\mathrm{V}$ LTO, $3.2\,\mathrm{V}$ LFP, or $3.8\,\mathrm{V}$ NMC) contributes **zero** energy to parallel cell-mixing loss—only the curvature/slope $(k_1, k_3)$ of the OCV-vs-SoC curve governs equalization loss!

### 26. `bregmanIntercalation_four_mul_sos` (Lines 18597–18639)

**Lean 4.15.0 Signature:**
```lean
theorem bregmanIntercalation_four_mul_sos (E0 k1 k3 q qf : F) :
    4 * bregmanIntercalation E0 k1 k3 q qf =
      (2 * k1) * sq (q - qf) + k3 * (sq (q - qf) * (sq (q + qf) + 2 * sq qf))
```

**Mathematical Statement:**
$$4 \, D_G(E_0, k_1, k_3; q \parallel q_f) = (2 k_1)(q - q_f)^2 + k_3 (q - q_f)^2 \Bigl((q + q_f)^2 + 2 q_f^2\Bigr)$$

**How It Is Proved:** Eliminates $E_0$ via `bregmanIntercalation_plateau_invariance`, multiplies by $4$ to clear $/ 2$ and $/ 4$, completes the quadratic Bregman square $2 k_1(q^2 - q_f^2) - 4 k_1 q_f(q - q_f) = (2 k_1)(q - q_f)^2$ via `m29_diff_sq`, and factors the quartic Bregman part via `m29_quartic_bregman_sos`.

**Physical & Engineering Implications:** Closed-form sum-of-squares algebraic certificate for the nonlinear intercalation Gibbs Bregman divergence, quantifying exact extra mixing penalty from cubic phase-boundary steepening $k_3 > 0$ at high SoC.

### 27. `bregmanIntercalation_pos` (Lines 18644–18659)

**Lean 4.15.0 Signature:**
```lean
theorem bregmanIntercalation_pos (E0 : F) {k1 k3 : F}
    (hk1 : (0 : F) < k1) (hk3 : (0 : F) ≤ k3) {q qf : F} (hne : q ≠ qf) :
    (0 : F) < bregmanIntercalation E0 k1 k3 q qf
```

**Mathematical Statement:**
$$k_1 > 0 \land k_3 \ge 0 \land q \neq q_f \implies 0 < D_G(E_0, k_1, k_3; q \parallel q_f)$$

**How It Is Proved:** Rewrites $4 D_G(q \parallel q_f)$ via `bregmanIntercalation_four_mul_sos`, observes $(2 k_1)(q - q_f)^2 > 0$ (`sq_pos_of_ne_zero`) and $k_3(q - q_f)^2((q + q_f)^2 + 2 q_f^2) \ge 0$, and multiplies by $4^{-1} > 0$.

**Physical & Engineering Implications:** Proves strict thermodynamic convexity of $G_{\mathrm{chem}}(q)$ across all distinct states of charge $q \neq q_f$.

### 28. `bregmanIntercalation_nonneg` (Lines 18663–18677)

**Lean 4.15.0 Signature:**
```lean
theorem bregmanIntercalation_nonneg (E0 : F) {k1 k3 : F}
    (hk1 : (0 : F) < k1) (hk3 : (0 : F) ≤ k3) (q qf : F) :
    (0 : F) ≤ bregmanIntercalation E0 k1 k3 q qf
```

**Mathematical Statement:**
$$k_1 > 0 \land k_3 \ge 0 \implies \forall\, q, q_f \in F,\; 0 \le D_G(E_0, k_1, k_3; q \parallel q_f)$$

**How It Is Proved:** Case-splits constructively on `OrderedField.lt_trichotomy q qf`: both $q < q_f$ and $q > q_f$ invoke `bregmanIntercalation_pos`, while $q = q_f$ simplifies directly to $0 \le 0$ via `sub_self`.

**Physical & Engineering Implications:** Certifies global non-negativity of the electrochemical Gibbs Bregman divergence as a canonical Lyapunov distance to SoC equilibrium.

### 29. `emergent_two_battery_soc_equalization_bregman_gap` (Lines 18693–18782)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_two_battery_soc_equalization_bregman_gap
    (E0 : F) {k1 k3 q1_0 q2_0 q1_f q2_f : F}
    (hk1 : (0 : F) < k1) (hk3 : (0 : F) ≤ k3)
    (h_distinct : q1_0 ≠ q2_0)
    (h_charge : q1_f + q2_f = q1_0 + q2_0)
    (h_ocv_eq : muIntercalation E0 k1 k3 q1_f = muIntercalation E0 k1 k3 q2_f) :
    let q_f
```

**Mathematical Statement:**
$$k_1 > 0 \land k_3 \ge 0 \land q_{1,0} \neq q_{2,0} \land q_{1,f} + q_{2,f} = q_{1,0} + q_{2,0} \land \mu_{\mathrm{ocv}}(q_{1,f}) = \mu_{\mathrm{ocv}}(q_{2,f}) \implies \text{for } q_f := \frac{q_{1,0} + q_{2,0}}{2}: \begin{cases} q_{1,f} = q_{2,f} = q_f \;\land\; E_0 q_{1,0} + E_0 q_{2,0} = 2 E_0 q_f \\[6pt] \bigl(G_{\mathrm{chem}}(q_{1,0}) + G_{\mathrm{chem}}(q_{2,0})\bigr) - 2 G_{\mathrm{chem}}(q_f) = D_G(q_{1,0} \parallel q_f) + D_G(q_{2,0} \parallel q_f) > 0 \end{cases}$$

**How It Is Proved:** Uses `OrderedField.lt_trichotomy` and `muIntercalation_strict_mono` to force $q_{1,f} = q_{2,f}$, combines with total charge conservation $q_{1,f} + q_{2,f} = q_{1,0} + q_{2,0}$ to prove $q_{1,f} = q_{2,f} = q_f = (q_{1,0} + q_{2,0})/2$, inserts zero as $-\mu_{\mathrm{ocv}}(q_f)((q_{1,0} - q_f) + (q_{2,0} - q_f)) = 0$ to decompose $\Delta G_{\mathrm{mix}}$ into the exact sum of two Bregman divergences, and applies `bregmanIntercalation_pos` to both cells.

**Physical & Engineering Implications:** **The Two-Battery SoC Equalization Bregman Mixing Theorem:** connecting two identical batteries at unequal States of Charge ($q_{1,0} \neq q_{2,0}$) directly in parallel *unavoidably* destroys strictly positive chemical Gibbs free energy $D_G(q_{1,0} \parallel q_f) + D_G(q_{2,0} \parallel q_f) > 0$—explaining why direct parallel contactors without inductive DC–DC active cell balancers suffer irreversible mixing loss and inrush heating!

### 30. `emergent_two_battery_linear_nernst_quarter_gap` (Lines 18789–18845)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_two_battery_linear_nernst_quarter_gap
    (E0 k1 q1_0 q2_0 : F) :
    let q_f
```

**Mathematical Statement:**
$$\text{For } q_f := \frac{q_{1,0} + q_{2,0}}{2},\quad \bigl(G_{\mathrm{chem}}(E_0, k_1, 0; q_{1,0}) + G_{\mathrm{chem}}(E_0, k_1, 0; q_{2,0})\bigr) - 2\,G_{\mathrm{chem}}(E_0, k_1, 0; q_f) = \frac{k_1 (q_{1,0} - q_{2,0})^2}{4}$$

**How It Is Proved:** Decomposes the $k_3 = 0$ Gibbs drop into the sum of two Bregman divergences around $q_f$, multiplies by $4$, applies `bregmanIntercalation_four_mul_sos` with $k_3 = 0$, and substitutes $4(q_{1,0} - q_f)^2 = (q_{1,0} - q_{2,0})^2$ and $(q_{2,0} - q_f)^2 = (q_{1,0} - q_f)^2$.

**Physical & Engineering Implications:** **Exact Pseudocapacitive / Linear-Nernst Dual of the Two-Capacitor Paradox:** setting differential elastance $k_1 = 1/C_{\mathrm{diff}}$ recovers $\Delta G_{\mathrm{mix}} = \frac{(q_{1,0} - q_{2,0})^2}{4 C_{\mathrm{diff}}} = \frac{1}{4} C_{\mathrm{diff}} (\Delta V_{\mathrm{ocv}})^2$, independent of the open-circuit voltage plateau $E_0$!

### 31. `emergent_two_battery_parallel_trajectory_dissipation_invariance` (Lines 18864–18964)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_two_battery_parallel_trajectory_dissipation_invariance
    {K : Nat} (E0 : F) {k1 k3 R_loop : F}
    (hk1 : (0 : F) < k1) (hk3 : (0 : F) ≤ k3)
    {q1 q2 : Nat → F} {dt i_loop eta_1 eta_2 : Fin K → F}
    (h_distinct : q1 0 ≠ q2 0)
    (h_faraday1 : ∀ k : Fin K, q1 (k.val + 1) - q1 k.val = -(dt k * i_loop k))
    (h_faraday2 : ∀ k : Fin K, q2 (k.val + 1) - q2 k.val = dt k * i_loop k)
    (h_kvl : ∀ k : Fin K,
      muSecIntercalation E0 k1 k3 (q1 k.val) (q1 (k.val + 1)) -
        muSecIntercalation E0 k1 k3 (q2 k.val) (q2 (k.val + 1)) =
        R_loop * i_loop k + eta_2 k - eta_1 k)
    (h_ocv_eq : muIntercalation E0 k1 k3 (q1 K) = muIntercalation E0 k1 k3 (q2 K)) :
    let q_f
```

**Mathematical Statement:**
$$q_{1,0} \neq q_{2,0} \land \mu_{\mathrm{ocv}}(q_1(K)) = \mu_{\mathrm{ocv}}(q_2(K)) \implies Q_{\mathrm{total}} := \sum_{k=0}^{K-1} \Delta t_k\Bigl(R_{\mathrm{loop}} i_{\mathrm{loop},k}^2 + \eta_{2,k} i_{\mathrm{loop},k} + \eta_{1,k}(-i_{\mathrm{loop},k})\Bigr) = D_G(q_{1,0} \parallel q_f) + D_G(q_{2,0} \parallel q_f) > 0$$

**How It Is Proved:** Uses `cubic_intercalation_satisfies_gibbs_law` and the loop KVL $\mu_{\mathrm{sec},1} - \mu_{\mathrm{sec},2} = R_{\mathrm{loop}} i_{\mathrm{loop}} + \eta_2 - \eta_1$ to prove that at every step $k$, $\Delta(G_1 + G_2)_k + Q_{\mathrm{step},k} = 0$. Telescopes both total charge $q_1(K) + q_2(K) = q_1(0) + q_2(0)$ and total Gibbs energy across `Fin K` via `m29_finSum_telescope_fwd`, and closes via `emergent_two_battery_soc_equalization_bregman_gap`.

**Physical & Engineering Implications:** **Resistance- & Path-Independent Parallel Pack Equalization Invariance:** proves that whether two parallel battery cells equalize slowly across high interconnect resistance $R_{\mathrm{loop}}$ or rapidly across a superconducting busbar ($R_{\mathrm{loop}} = 0$, damped purely by nonlinear Butler–Volmer reaction overpotentials $\eta_1, \eta_2$ across variable time steps $\Delta t_k$), the cumulative thermal energy dissipated is **100% invariant** to $R_{\mathrm{loop}}$, $I_0$, $\alpha_{a,c}$, $\Delta t_k$, and step count $K$!