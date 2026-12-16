# Module 15: Ferromagnetic Hysteresis, Barkhausen Dry-Friction Play Operator, & Closed-Cycle Loop Area

## Visual Proof & Implication Series (Module 15)

### 1. Labeled Educational Infographic — Nonlinear Convex Co-Energy, Bregman Gaps, Barkhausen Hysteresis & Telegrapher Wavecones (Modules 8–20)
![Module 15 Educational Infographic](../../graphics/infographic_10_bregman_hysteresis_wavecones_m08_m20.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 15 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m15.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 15 Physical Architecture Plate](../../graphics/m11_16_transformer_mmf_barkhausen_pinning.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_15_Ferromagnetic_Hysteresis_Barkhausen_Dry_Friction.lean`](../../lean/modules/Module_15_Ferromagnetic_Hysteresis_Barkhausen_Dry_Friction.lean) (636 lines, **32 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source File**: ``axiomatic_circuits.lean`` (Lines 3632–4267)  
**Lean Section**: `FerromagneticHysteresisModule`  
**Declarations**: 8 Definitions, 0 Structures, 32 Theorems (100% documented below)

![Module 15 Bespoke Hero — Prandtl-Ishlinskii Dry-Friction Play/Stop Sliders & Barkhausen Domain-Wall Pinning](../../graphics/m15_play_stop_barkhausen_hero.jpg)

## Intuitive Visual Walkthrough

A single-valued saturating inductor curve $\Phi(i)$ stores and returns 100% of its magnetic energy over a closed cycle, producing zero B-H loop area. Real ferromagnetic cores exhibit **history-dependent hysteresis** because crystal lattice defects, dislocations, and grain boundaries pin magnetic domain walls until the local magnetic driving stress exceeds a coercive threshold $I_c$. Module 15 formalizes rate-independent ferromagnetic hysteresis constructively over any `OrderedField F` (using zero `Classical.choice` axioms) via the **Barkhausen dry-friction Play Operator**:

1. **Dry-Friction Deadband & Pinning (`playStep`)**: Think of the internal domain-wall state $z$ as a block resting on a rough table pulled by a sliding frame of half-width $I_c$ centered at the winding current $i_1$, so the frame spans $[i_1 - I_c, i_1 + I_c]$. Updating $z_1 = \max(i_1 - I_c, \min(i_1 + I_c, z_0))$ leaves the block completely stationary (**sticking**, $z_1 = z_0$) whenever $z_0$ already lies inside $[i_1 - I_c, i_1 + I_c]$—explaining non-volatile magnetic remanence at $i_1 = 0$.
2. **Coulomb Slip & Irreversible Barkhausen Heat**: Once $i_1$ moves far enough that the frame edge hits $z_0$, the frame drags $z_1$ along the boundary $i_1 \mp I_c$ (**positive or negative slip**). Across all three regimes (sticking, positive slip, negative slip), Theorem `playStep_coulomb_slip_identity` proves the exact variational equality $(i_1 - z_1)(z_1 - z_0) = I_c |z_1 - z_0|$, converting mechanical/magnetic dry-friction work into strictly non-negative Barkhausen heat $Q_{\mathrm{Barkhausen}} = L_p I_c |z_1 - z_0| \ge 0$.
3. **Warburg Closed-Cycle B-H Loop Area**: Over any 2-step or $(N+1)$-step closed cycle returning to $(i_0, z_0)$ after at least one domain-wall jump ($z_{k_0+1} \neq z_{k_0}$), the reversible state function $U_{\mathrm{hyst}}(i, z) = U_{\mathrm{rev}}(i) + \frac{1}{2} L_p z^2$ cancels identically to zero around the loop while cumulative Barkhausen dissipation sums to a strictly positive enclosed B-H loop area.

```mermaid
flowchart LR
    INIT["Prior Domain State (i0, z0) with |i0 - z0| <= Ic"] --> PLAY["Barkhausen Play Operator: z1 = max(i1 - Ic, min(i1 + Ic, z0))"]
    PLAY --> STICK["Sticking Regime (|z0 - i1| < Ic): z1 = z0, Q_Barkhausen = 0"]
    PLAY --> PSLIP["Positive Slip (z0 <= i1 - Ic): z1 = i1 - Ic, i1 - z1 = +Ic"]
    PLAY --> NSLIP["Negative Slip (z0 >= i1 + Ic): z1 = i1 + Ic, i1 - z1 = -Ic"]
    STICK --> COUL["Coulomb Slip Identity: (i1 - z1)*(z1 - z0) = Ic * |z1 - z0|"]
    PSLIP --> COUL
    NSLIP --> COUL
    COUL --> WORK["Step Work Split: iBarHyst * dPhi = dU_hyst + Lp*Ic*|z1 - z0|"]
    WORK --> LOOP["Closed B-H Cycle ((i_N+1, z_N+1) = (i0, z0)): dU_hyst = 0 and Loop Area > 0"]
```

## Foundational Rigor: What Is NOT Assumed vs. Root Axioms Used

- **What Is NOT Assumed**: Zero `Classical.choice` non-constructive axioms, zero postulated Second-Law hysteresis dissipation ($Q_{\mathrm{Barkhausen}} \ge 0$ and Warburg loop area $> 0$ are *proved* algebraically), and zero empirical Steinmetz curve-fitting postulates.
- **Root Axioms & Mechanisms Used**: Constructive Prandtl–Ishlinskii / Barkhausen dry-friction pinning operator `playStep` ($z_1 = \max(i_1 - I_c, \min(i_1 + I_c, z_0))$) over decidably ordered `OrderedField F`, proving exact Coulomb slip identity $(i_1 - z_1)(z_1 - z_0) = I_c |z_1 - z_0|$ across sticking and positive/negative slip regimes.

## Structures & Definitions

### `maxF` (`def`, Lines 3639–3640)

```lean
def maxF [DecidableRel (fun a b : F => a < b)] (a b : F) : F :=
  if a < b then b else a
```

- **Mathematical Formulation**: $$\operatorname{maxF}(a, b) = \begin{cases} b, & a < b \\ a, & a \not< b \end{cases}$$
- **Physical Role**: Constructive decidable maximum operator over `OrderedField F` using `[DecidableRel (<)]` with zero reliance on `Classical.choice`.

### `minF` (`def`, Lines 3643–3644)

```lean
def minF [DecidableRel (fun a b : F => a < b)] (a b : F) : F :=
  if b < a then b else a
```

- **Mathematical Formulation**: $$\operatorname{minF}(a, b) = \begin{cases} b, & b < a \\ a, & b \not< a \end{cases}$$
- **Physical Role**: Constructive decidable minimum operator over `OrderedField F` using `[DecidableRel (<)]`.

### `absF` (`def`, Lines 3647–3648)

```lean
def absF [DecidableRel (fun a b : F => a < b)] (a : F) : F :=
  if a < 0 then -a else a
```

- **Mathematical Formulation**: $$\operatorname{absF}(a) = |a| = \begin{cases} -a, & a < 0 \\ a, & a \not< 0 \end{cases}$$
- **Physical Role**: Constructive decidable absolute value over `OrderedField F`, quantifying irreversible domain-wall displacement $|z_1 - z_0|$.

### `playStep` (`def`, Lines 3652–3653)

```lean
def playStep [DecidableRel (fun a b : F => a < b)] (Ic i1 z0 : F) : F :=
  maxF (i1 - Ic) (minF (i1 + Ic) z0)
```

- **Mathematical Formulation**: $$z_1 = \operatorname{playStep}(I_c, i_1, z_0) = \max\!\left(i_1 - I_c,\; \min(i_1 + I_c, z_0)\right)$$
- **Physical Role**: Rate-independent Krasnosel'skii–Pokrovskii / Prandtl–Ishlinskii **Play Operator** modeling ferromagnetic Barkhausen domain-wall pinning with coercive current threshold $I_c \ge 0$.

### `phiHyst` (`def`, Lines 3923–3925)

```lean
def phiHyst [DecidableRel (fun a b : F => a < b)]
    (Phi_rev : F → F) (Lp Ic : F) (z0 i1 : F) : F :=
  Phi_rev i1 + Lp * playStep Ic i1 z0
```

- **Mathematical Formulation**: $$\Phi_{\mathrm{hyst}}(i_1; z_0) = \Phi_{\mathrm{rev}}(i_1) + L_p \operatorname{playStep}(I_c, i_1, z_0)$$
- **Physical Role**: Total hysteretic inductor flux linkage decomposing magnetic flux into a single-valued anhysteretic reversible curve $\Phi_{\mathrm{rev}}(i_1)$ plus pinned domain-wall inductance $L_p \ge 0$ multiplying $z_1$.

### `uHyst` (`def`, Lines 4028–4029)

```lean
def uHyst (U_rev : F → F) (Lp : F) (i z : F) : F :=
  U_rev i + (Lp * sq z) / 2
```

- **Mathematical Formulation**: $$U_{\mathrm{hyst}}(i, z) = U_{\mathrm{rev}}(i) + \frac{1}{2} L_p z^2$$
- **Physical Role**: Two-state reversible magnetic free energy combining anhysteretic core energy $U_{\mathrm{rev}}(i)$ with pinned-domain quadratic magnetic energy $\frac{1}{2} L_p z^2$.

### `qBarkhausen` (`def`, Lines 4032–4033)

```lean
def qBarkhausen [DecidableRel (fun a b : F => a < b)] (Lp Ic z0 z1 : F) : F :=
  Lp * (Ic * absF (z1 - z0))
```

- **Mathematical Formulation**: $$Q_{\mathrm{Barkhausen}}(z_0, z_1) = L_p I_c |z_1 - z_0|$$
- **Physical Role**: Rate-independent irreversible Barkhausen acoustic/eddy heat released when unpinned domain walls jump from $z_0$ to $z_1$ against coercive pinning threshold $I_c$.

### `iBarHyst` (`def`, Lines 4037–4043)

```lean
def iBarHyst [DecidableRel (fun a b : F => a < b)] [DecidableEq F]
    (Phi_rev U_rev : F → F) (Lp Ic z0 i0 i1 : F) : F :=
  let z1 := playStep Ic i1 z0
  if i1 = i0 then i0
  else
    (((U_rev i1 - U_rev i0) + ((Lp * sq z1) / 2 - (Lp * sq z0) / 2)) + qBarkhausen Lp Ic z0 z1) /
      (phiHyst Phi_rev Lp Ic z0 i1 - (Phi_rev i0 + Lp * z0))
```

- **Mathematical Formulation**: $$\bar{i}_{\mathrm{hyst}}(i_0, i_1; z_0) = \begin{cases} i_0, & i_1 = i_0, \\ \dfrac{\left(U_{\mathrm{rev}}(i_1) - U_{\mathrm{rev}}(i_0)\right) + \left(\frac{1}{2} L_p z_1^2 - \frac{1}{2} L_p z_0^2\right) + Q_{\mathrm{Barkhausen}}(z_0, z_1)}{\Phi_{\mathrm{hyst}}(i_1; z_0) - (\Phi_{\mathrm{rev}}(i_0) + L_p z_0)}, & i_1 \neq i_0 \end{cases}$$
- **Physical Role**: Thermodynamically consistent hysteretic discrete-gradient effective current over `[DecidableEq F]`, dividing total reversible energy increment plus Barkhausen heat by the strictly non-vanishing hysteretic flux change.



## Complete Theorem Reference (100% Coverage — 32/32 Theorems)

### `hyst_sub_nonneg_iff` (Lines 3655–3669)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3655):
```lean
theorem hyst_sub_nonneg_iff {a b : F} : (0 : F) ≤ b - a ↔ a ≤ b
```

**Mathematical Formulation**:
$$0 \le b - a \iff a \le b$$

**How It Is Proved**:
Splits the biconditional via `constructor` and performs disjunctive case analysis on `le_iff_lt_or_eq`: for $(\Rightarrow)$, $0 < b - a$ implies $a < b$ via `lt_of_sub_pos`, while $0 = b - a$ implies $b = a$ via `sub_eq_zero_iff.mp`; for $(\Leftarrow)$, $a < b$ implies $0 < b - a$ via `sub_pos_of_lt`, while $a = b$ gives $b - a = 0 \ge 0$ via `sub_self`.

**Physical & Engineering Implications**:
Translates ordering inequalities $a \le b$ into non-negative difference witnesses $0 \le b - a$, forming the algebraic backbone for proving coercive pinning thresholds and energy dissipation inequalities over an abstract `OrderedField`.

### `hyst_le_trans` (Lines 3671–3674)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3671):
```lean
theorem hyst_le_trans {a b c : F} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c
```

**Mathematical Formulation**:
$$a \le b \;\land\; b \le c \implies a \le c$$

**How It Is Proved**:
Converts $a \le c$ to $0 \le c - a$ via `hyst_sub_nonneg_iff.mp`, rewrites $c - a = (c - b) + (b - a)$ using `← sub_add_sub_cancel c b a`, and applies `add_nonneg` to the two non-negative differences $c - b \ge 0$ and $b - a \ge 0$.

**Physical & Engineering Implications**:
Provides constructive order transitivity across chained domain-wall threshold comparisons ($i_1 - I_c \le z_1 \le i_1 + I_c$).

### `hyst_le_antisymm` (Lines 3676–3683)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3676):
```lean
theorem hyst_le_antisymm {a b : F} (hab : a ≤ b) (hba : b ≤ a) : a = b
```

**Mathematical Formulation**:
$$a \le b \;\land\; b \le a \implies a = b$$

**How It Is Proved**:
Unpacks both `hab` and `hba` via `le_iff_lt_or_eq`. If either holds with equality, the goal closes immediately; if both held strictly ($a < b$ and $b < a$), `OrderedField.lt_trans` would produce $a < a$, which is refuted by `OrderedField.lt_irrefl a`.

**Physical & Engineering Implications**:
Used to collapse boundary cases where upper and lower domain-wall pinning thresholds coincide (e.g., zero-coercivity soft-magnetic limit $I_c = 0$ or exact depinning onset $z_0 = i_1 \pm I_c$).

### `hyst_not_lt_iff_le` (Lines 3685–3701)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3685):
```lean
theorem hyst_not_lt_iff_le {a b : F} : ¬ (a < b) ↔ b ≤ a
```

**Mathematical Formulation**:
$$\neg(a < b) \iff b \le a$$

**How It Is Proved**:
In the forward direction, performs `OrderedField.lt_trichotomy a b`: $a < b$ contradicts `hnot`, $a = b$ gives `le_refl b`, and $b < a$ gives `le_of_lt`. In the reverse direction, unpacks $b \le a$ via `le_iff_lt_or_eq` and refutes $a < b$ using `lt_trans` + `lt_irrefl`.

**Physical & Engineering Implications**:
Bridges failed boolean branch conditions (`if_neg h` where $\neg(a < b)$) in piecewise `maxF`, `minF`, `absF`, and `playStep` definitions directly to constructive non-strict inequalities $b \le a$.

### `hyst_add_le_add` (Lines 3703–3706)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3703):
```lean
theorem hyst_add_le_add {a b c d : F} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d
```

**Mathematical Formulation**:
$$a \le b \;\land\; c \le d \implies a + c \le b + d$$

**How It Is Proved**:
Reduces to $0 \le (b + d) - (a + c)$ via `hyst_sub_nonneg_iff.mp`, regroups into $(b - a) + (d - c)$ using `← sub_add_sub_comm b a d c`, and applies `add_nonneg`.

**Physical & Engineering Implications**:
Guarantees monotone translation of the coercive deadband $[i - I_c, i + I_c]$ as the driving winding current $i$ increases.

### `hyst_neg_le_neg` (Lines 3708–3713)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3708):
```lean
theorem hyst_neg_le_neg {a b : F} (hab : a ≤ b) : -b ≤ -a
```

**Mathematical Formulation**:
$$a \le b \implies -b \le -a$$

**How It Is Proved**:
Reduces $-b \le -a$ to $0 \le (-a) - (-b)$ via `hyst_sub_nonneg_iff.mp`, proves the algebraic identity $(-a) - (-b) = b - a$ using `sub_eq_add_neg` and `neg_neg`, and concludes via `hyst_sub_nonneg_iff.mpr hab`.

**Physical & Engineering Implications**:
Establishes sign-reversal symmetry between positive and negative magnetic saturation branches in symmetric ferromagnetic B-H loops.

### `hyst_le_maxF_left` (Lines 3715–3721)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3715):
```lean
theorem hyst_le_maxF_left [DecidableRel (fun a b : F => a < b)] (a b : F) : a ≤ maxF a b
```

**Mathematical Formulation**:
$$a \le \operatorname{maxF}(a, b)$$

**How It Is Proved**:
Unfolds `maxF` and splits via `by_cases h : a < b`: when $a < b$, `if_pos h` yields $b$ and `le_of_lt h` proves $a \le b$; when $\neg(a < b)$, `if_neg h` yields $a$ and `le_refl a` proves $a \le a$.

**Physical & Engineering Implications**:
Enforces the lower depinning floor $i_1 - I_c \le \operatorname{playStep}(I_c, i_1, z_0)$, preventing the unpinned magnetic coordinate $z_1$ from lagging behind $i_1$ by more than $I_c$.

### `hyst_le_maxF_right` (Lines 3723–3729)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3723):
```lean
theorem hyst_le_maxF_right [DecidableRel (fun a b : F => a < b)] (a b : F) : b ≤ maxF a b
```

**Mathematical Formulation**:
$$b \le \operatorname{maxF}(a, b)$$

**How It Is Proved**:
Unfolds `maxF` and splits via `by_cases h : a < b`: the true branch reduces to `le_refl b`, while the false branch reduces to $b \le a$ via `hyst_not_lt_iff_le.mp h`.

**Physical & Engineering Implications**:
Ensures that `playStep` dominates the upper-clamped state $\min(i_1 + I_c, z_0)$ during monotone current sweeps.

### `hyst_maxF_le` (Lines 3731–3738)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3731):
```lean
theorem hyst_maxF_le [DecidableRel (fun a b : F => a < b)] {a b c : F}
    (ha : a ≤ c) (hb : b ≤ c) : maxF a b ≤ c
```

**Mathematical Formulation**:
$$a \le c \;\land\; b \le c \implies \operatorname{maxF}(a, b) \le c$$

**How It Is Proved**:
Unfolds `maxF` and performs `by_cases h : a < b`, returning hypothesis `hb` ($b \le c$) in the positive branch and `ha` ($a \le c$) in the negative branch.

**Physical & Engineering Implications**:
Least-upper-bound lattice elimination rule used to prove that `playStep` never exceeds the upper coercive threshold $i_1 + I_c$ and preserves current monotonicity.

### `hyst_minF_le_left` (Lines 3740–3746)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3740):
```lean
theorem hyst_minF_le_left [DecidableRel (fun a b : F => a < b)] (a b : F) : minF a b ≤ a
```

**Mathematical Formulation**:
$$\operatorname{minF}(a, b) \le a$$

**How It Is Proved**:
Unfolds `minF` (`if b < a then b else a`) and splits on `b < a`: when $b < a$, `le_of_lt h` gives $b \le a$; otherwise `le_refl a` gives $a \le a$.

**Physical & Engineering Implications**:
Enforces the upper depinning ceiling $\min(i_1 + I_c, z_0) \le i_1 + I_c$ during negative current reversals.

### `hyst_minF_le_right` (Lines 3748–3754)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3748):
```lean
theorem hyst_minF_le_right [DecidableRel (fun a b : F => a < b)] (a b : F) : minF a b ≤ b
```

**Mathematical Formulation**:
$$\operatorname{minF}(a, b) \le b$$

**How It Is Proved**:
Unfolds `minF` and splits on `b < a`: the positive branch closes by `le_refl b`, and the negative branch $\neg(b < a)$ closes by `hyst_not_lt_iff_le.mp h` ($a \le b$).

**Physical & Engineering Implications**:
Bounds the clamped state relative to the prior domain-wall memory state $z_0$.

### `hyst_le_minF` (Lines 3756–3763)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3756):
```lean
theorem hyst_le_minF [DecidableRel (fun a b : F => a < b)] {c a b : F}
    (ha : c ≤ a) (hb : c ≤ b) : c ≤ minF a b
```

**Mathematical Formulation**:
$$c \le a \;\land\; c \le b \implies c \le \operatorname{minF}(a, b)$$

**How It Is Proved**:
Unfolds `minF` and splits via `by_cases h : b < a`, returning `hb` ($c \le b$) when $b < a$ and `ha` ($c \le a$) otherwise.

**Physical & Engineering Implications**:
Greatest-lower-bound lattice introduction rule used to establish monotone dependence of $\min(i + I_c, z_0)$ on the applied current $i$.

### `absF_of_nonneg` (Lines 3765–3768)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3765):
```lean
theorem absF_of_nonneg [DecidableRel (fun a b : F => a < b)] {x : F} (hx : (0 : F) ≤ x) :
    absF x = x
```

**Mathematical Formulation**:
$$0 \le x \implies |x| = x$$

**How It Is Proved**:
Unfolds `absF` and converts $0 \le x$ into $\neg(x < 0)$ via `hyst_not_lt_iff_le.mpr hx`, collapsing `if x < 0 then -x else x` via `if_neg` to $x$.

**Physical & Engineering Implications**:
Evaluates $|z_1 - z_0| = z_1 - z_0$ along positive Barkhausen domain-wall slip ($z_1 \ge z_0$) on the ascending B-H curve.

### `absF_of_nonpos` (Lines 3770–3777)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3770):
```lean
theorem absF_of_nonpos [DecidableRel (fun a b : F => a < b)] {x : F} (hx : x ≤ 0) :
    absF x = -x
```

**Mathematical Formulation**:
$$x \le 0 \implies |x| = -x$$

**How It Is Proved**:
Unfolds `absF` and splits via `by_cases h : x < 0`. When $x < 0$, `if_pos h` immediately yields $-x$; when $\neg(x < 0)$, `hyst_le_antisymm` combines $x \le 0$ and $0 \le x$ to prove $x = 0$, where `neg_zero` gives $0 = -0$.

**Physical & Engineering Implications**:
Evaluates $|z_1 - z_0| = -(z_1 - z_0) = z_0 - z_1$ along negative Barkhausen domain-wall slip ($z_1 \le z_0$) on the descending B-H curve, ensuring positive heat release during demagnetization.

### `absF_nonneg` (Lines 3779–3785)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3779):
```lean
theorem absF_nonneg [DecidableRel (fun a b : F => a < b)] (x : F) : (0 : F) ≤ absF x
```

**Mathematical Formulation**:
$$0 \le |x|$$

**How It Is Proved**:
Unfolds `absF` and splits on `x < 0`: for $x < 0$, `neg_pos_of_neg h` and `le_of_lt` give $0 \le -x$; for $\neg(x < 0)$, `hyst_not_lt_iff_le.mp h` gives $0 \le x$.

**Physical & Engineering Implications**:
Fundamental Second-Law positivity primitive guaranteeing that Barkhausen domain-wall displacement $|z_1 - z_0|$ can never be negative.

### `absF_pos_of_ne_zero` (Lines 3787–3796)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3787):
```lean
theorem absF_pos_of_ne_zero [DecidableRel (fun a b : F => a < b)] {x : F} (hx : x ≠ 0) :
    (0 : F) < absF x
```

**Mathematical Formulation**:
$$x \neq 0 \implies 0 < |x|$$

**How It Is Proved**:
Unfolds `absF` and splits on `x < 0`: if $x < 0$, `neg_pos_of_neg` proves $0 < -x$; if $\neg(x < 0)$, `le_iff_lt_or_eq` splits $0 \le x$ into $0 < x$ (closing the goal) or $0 = x$ (refuted by `hx`).

**Physical & Engineering Implications**:
Certifies that any non-zero irreversible domain-wall jump ($z_1 \neq z_0$) generates strictly positive Barkhausen heat ($Q_{\mathrm{Barkhausen}} > 0$).

### `absF_symm_sub` (Lines 3798–3818)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3798):
```lean
theorem absF_symm_sub [DecidableRel (fun a b : F => a < b)] (a b : F) :
    absF (a - b) = absF (b - a)
```

**Mathematical Formulation**:
$$|a - b| = |b - a|$$

**How It Is Proved**:
Performs three-way trichotomy (`OrderedField.lt_trichotomy (a - b) 0`) on $a - b$: if $a - b < 0$, then $0 < b - a$ and both sides equal $b - a$ via `absF_of_nonpos` and `absF_of_nonneg`; if $a - b = 0$, $a = b$ makes both sides $|a - a|$; if $a - b > 0$, then $b - a \le 0$ and both sides equal $a - b$.

**Physical & Engineering Implications**:
Proves that forward magnetizing slip ($z_0 \to z_1$) and reverse demagnetizing slip ($z_1 \to z_0$) over an equal domain-wall excursion dissipate identical Barkhausen heat $L_p I_c |z_1 - z_0|$.

### `absF_le_iff` (Lines 3820–3851)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3820):
```lean
theorem absF_le_iff [DecidableRel (fun a b : F => a < b)] (x c : F) :
    absF x ≤ c ↔ (-c ≤ x ∧ x ≤ c)
```

**Mathematical Formulation**:
$$|x| \le c \iff (-c \le x \;\land\; x \le c)$$

**How It Is Proved**:
Splits the equivalence via `constructor` and performs `by_cases hlt : x < 0` on unfolded `absF` in both directions. In $(\Rightarrow)$, when $x < 0$, $-x \le c$ negates to $-c \le x$ via `hyst_neg_le_neg`, while $0 \le -x \le c$ chains with $x < 0$ via `hyst_le_trans` to give $x \le c$; when $x \ge 0$, $0 \le x \le c$ implies $-c \le 0 \le x$. In $(\Leftarrow)$, $x < 0$ uses `-c ≤ x` negated to $-x \le c$, and $x \ge 0$ directly uses $x \le c$.

**Physical & Engineering Implications**:
Equates the two-sided defect-pinning deadband $-I_c \le i_1 - z_1 \le I_c$ with the norm-ball yield criterion $|i_1 - z_1| \le I_c$ of rate-independent elasto-plasticity and micromagnetics.

### `playStep_pinning_bound` (Lines 3856–3894)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3856):
```lean
theorem playStep_pinning_bound [DecidableRel (fun a b : F => a < b)]
    {Ic : F} (hIc : (0 : F) ≤ Ic) (i1 z0 : F) :
    -Ic ≤ i1 - playStep Ic i1 z0 ∧ i1 - playStep Ic i1 z0 ≤ Ic
```

**Mathematical Formulation**:
$$0 \le I_c \implies -I_c \le i_1 - \operatorname{playStep}(I_c, i_1, z_0) \;\land\; i_1 - \operatorname{playStep}(I_c, i_1, z_0) \le I_c$$

**How It Is Proved**:
First proves $-I_c \le I_c$ (`h_neg_le`) from $0 \le I_c$, establishing the non-empty coercive band $i_1 - I_c \le i_1 + I_c$ (`h_band`). Then sandwiches $z_1 = \operatorname{playStep}(I_c, i_1, z_0)$ via lattice lemmas: `hyst_le_maxF_left` gives $i_1 - I_c \le z_1$ (`hz1_low`), while `hyst_maxF_le` combined with `h_band` and `hyst_minF_le_left` gives $z_1 \le i_1 + I_c$ (`hz1_high`). Algebraic difference rearrangements via `hyst_sub_nonneg_iff` convert $z_1 \le i_1 + I_c$ into $-I_c \le i_1 - z_1$ and $i_1 - I_c \le z_1$ into $i_1 - z_1 \le I_c$.

**Physical & Engineering Implications**:
Proves the fundamental micromagnetic yield invariant: after every discrete update, the effective local pinning field $i_1 - z_1$ never exceeds the coercive threshold $I_c$, ensuring bounded internal stress across arbitrary current spikes.

### `playStep_pinning_abs_bound` (Lines 3896–3899)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3896):
```lean
theorem playStep_pinning_abs_bound [DecidableRel (fun a b : F => a < b)]
    {Ic : F} (hIc : (0 : F) ≤ Ic) (i1 z0 : F) :
    absF (i1 - playStep Ic i1 z0) ≤ Ic
```

**Mathematical Formulation**:
$$0 \le I_c \implies \left|i_1 - \operatorname{playStep}(I_c, i_1, z_0)\right| \le I_c$$

**How It Is Proved**:
Direct one-line composition applying `(absF_le_iff (i1 - playStep Ic i1 z0) Ic).mpr` to `playStep_pinning_bound hIc i1 z0`.

**Physical & Engineering Implications**:
Compact convex yield-set characterization $i_1 - z_1 \in [-I_c, I_c]$ required for multi-cell Preisach/Prandtl-Ishlinskii hysteresis bank stability.

### `playStep_mono_current` (Lines 3904–3920)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3904):
```lean
theorem playStep_mono_current [DecidableRel (fun a b : F => a < b)]
    {Ic : F} (hIc : (0 : F) ≤ Ic) (z0 : F) {i_a i_b : F} (hab : i_a ≤ i_b) :
    playStep Ic i_a z0 ≤ playStep Ic i_b z0
```

**Mathematical Formulation**:
$$0 \le I_c \;\land\; i_a \le i_b \implies \operatorname{playStep}(I_c, i_a, z_0) \le \operatorname{playStep}(I_c, i_b, z_0)$$

**How It Is Proved**:
Shifts the hypothesis $i_a \le i_b$ by $\pm I_c$ via `hyst_add_le_add` to get $i_a - I_c \le i_b - I_c$ (`h_low`) and $i_a + I_c \le i_b + I_c$ (`h_high`). Applies `hyst_le_minF` and `hyst_le_trans` to lift `h_high` to $\min(i_a + I_c, z_0) \le \min(i_b + I_c, z_0)$ (`h_min`), and applies `hyst_maxF_le` to lift `h_low` and `h_min` across `maxF`.

**Physical & Engineering Implications**:
Guarantees that domain-wall magnetization never moves backward against an increasing applied MMF (absence of negative differential hysteretic susceptibility $\partial z_1 / \partial i_1 \ge 0$).

### `phiHyst_strict_mono` (Lines 3931–3948)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3931):
```lean
theorem phiHyst_strict_mono [DecidableRel (fun a b : F => a < b)]
    {Phi_rev : F → F} {Lp Ic : F}
    (h_mono : ∀ a b : F, a < b → Phi_rev a < Phi_rev b)
    (hLp : (0 : F) ≤ Lp) (hIc : (0 : F) ≤ Ic)
    (z0 : F) {i_a i_b : F} (hab : i_a < i_b) :
    phiHyst Phi_rev Lp Ic z0 i_a < phiHyst Phi_rev Lp Ic z0 i_b
```

**Mathematical Formulation**:
$$\Phi_{\mathrm{rev}} \text{ strictly monotone},\; L_p \ge 0,\; I_c \ge 0,\; i_a < i_b \implies \Phi_{\mathrm{hyst}}(i_a; z_0) < \Phi_{\mathrm{hyst}}(i_b; z_0)$$

**How It Is Proved**:
Applies `lt_of_sub_pos`, unfolds `phiHyst`, and splits the flux difference into $(\Phi_{\mathrm{rev}}(i_b) - \Phi_{\mathrm{rev}}(i_a)) + L_p (\operatorname{playStep}(I_c, i_b, z_0) - \operatorname{playStep}(I_c, i_a, z_0))$. Strict monotonicity of $\Phi_{\mathrm{rev}}$ makes the first term strictly positive (`h_rev_pos`), while `playStep_mono_current` and $L_p \ge 0$ make the second term non-negative (`mul_nonneg hLp h_play_nn`). `add_pos_of_pos_of_nonneg` completes the proof.

**Physical & Engineering Implications**:
Proves that for fixed history $z_0$, the step flux-current map $i_1 \mapsto \Phi_{\mathrm{hyst}}(i_1; z_0)$ is strictly monotone and invertible—even along flat pinned plateaus where $\Delta z = 0$—preventing zero-denominator singularities in `iBarHyst` and guaranteeing unique Newton-Raphson updates in SPICE.

### `playStep_coulomb_slip_identity` (Lines 3955–4000)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3955):
```lean
theorem playStep_coulomb_slip_identity [DecidableRel (fun a b : F => a < b)]
    {Ic : F} (hIc : (0 : F) ≤ Ic) (i1 z0 : F) :
    (i1 - playStep Ic i1 z0) * (playStep Ic i1 z0 - z0) =
      Ic * absF (playStep Ic i1 z0 - z0)
```

**Mathematical Formulation**:
$$0 \le I_c,\; z_1 = \operatorname{playStep}(I_c, i_1, z_0) \implies (i_1 - z_1)(z_1 - z_0) = I_c |z_1 - z_0|$$

**How It Is Proved**:
Unfolds `playStep` and `minF` and performs exhaustive 3-regime piecewise case analysis via `by_cases h_upper : z0 < i1 + Ic` and `by_cases h_lower : i1 - Ic < z0`: (1) **Sticking** ($i_1 - I_c < z_0 < i_1 + I_c$): $z_1 = z_0$, so $z_1 - z_0 = 0$ and both sides evaluate to $0$; (2) **Positive slip** ($z_0 \le i_1 - I_c < i_1 + I_c$): $z_1 = i_1 - I_c$, so $i_1 - z_1 = I_c$ and $z_1 - z_0 \ge 0$, making both sides $I_c (z_1 - z_0)$ via `absF_of_nonneg`; (3) **Negative slip** ($i_1 + I_c \le z_0$): proves $\max(i_1 - I_c, i_1 + I_c) = i_1 + I_c$ using $-I_c \le I_c$, giving $z_1 = i_1 + I_c$, $i_1 - z_1 = -I_c$, and $z_1 - z_0 \le 0$, so `absF_of_nonpos` and `neg_mul`/`mul_neg` equate $(-I_c)(z_1 - z_0) = I_c (-(z_1 - z_0))$.

**Physical & Engineering Implications**:
Establishes the exact rate-independent variational inequality (Principle of Maximum Plastic/Magnetic Dissipation) in discrete time: domain walls remain immobile ($\Delta z = 0$) inside the coercive band, and only slip when the local pinning force $i_1 - z_1 = \pm I_c$ opposes the direction of motion.

### `barkhausen_dissipation_nonneg` (Lines 4002–4005)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4002):
```lean
theorem barkhausen_dissipation_nonneg [DecidableRel (fun a b : F => a < b)]
    {Lp Ic : F} (hLp : (0 : F) ≤ Lp) (hIc : (0 : F) ≤ Ic) (z0 z1 : F) :
    (0 : F) ≤ Lp * (Ic * absF (z1 - z0))
```

**Mathematical Formulation**:
$$0 \le L_p \;\land\; 0 \le I_c \implies 0 \le L_p \left(I_c |z_1 - z_0|\right)$$

**How It Is Proved**:
Direct nested application of `mul_nonneg hLp (mul_nonneg hIc (absF_nonneg (z1 - z0)))`.

**Physical & Engineering Implications**:
Certifies local Second-Law thermodynamic passivity of the Barkhausen domain-wall pinning channel at every time step, regardless of step size $\Delta t$ or waveform shape.

### `barkhausen_dissipation_pos` (Lines 4007–4013)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4007):
```lean
theorem barkhausen_dissipation_pos [DecidableRel (fun a b : F => a < b)]
    {Lp Ic i1 z0 : F} (hLp : (0 : F) < Lp) (hIc : (0 : F) < Ic)
    (h_jump : playStep Ic i1 z0 ≠ z0) :
    (0 : F) < Lp * (Ic * absF (playStep Ic i1 z0 - z0))
```

**Mathematical Formulation**:
$$0 < L_p \;\land\; 0 < I_c \;\land\; \operatorname{playStep}(I_c, i_1, z_0) \neq z_0 \implies 0 < L_p \left(I_c |\operatorname{playStep}(I_c, i_1, z_0) - z_0|\right)$$

**How It Is Proved**:
Converts $z_1 \neq z_0$ into $z_1 - z_0 \neq 0$ via `sub_eq_zero_iff.mp`, applies `absF_pos_of_ne_zero` to obtain $0 < |z_1 - z_0|$, and multiplies twice via `OrderedField.mul_pos hLp (OrderedField.mul_pos hIc ...)`.

**Physical & Engineering Implications**:
Proves strict irreversible thermal loss whenever applied current exceeds the coercive pinning window and triggers an acoustic/electromagnetic Barkhausen jump.

### `barkhausen_dissipation_nonneg_and_pos` (Lines 4019–4025)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4019):
```lean
theorem barkhausen_dissipation_nonneg_and_pos [DecidableRel (fun a b : F => a < b)] :
    (∀ {Lp Ic : F}, (0 : F) ≤ Lp → (0 : F) ≤ Ic → ∀ z0 z1 : F,
      (0 : F) ≤ Lp * (Ic * absF (z1 - z0))) ∧
    (∀ {Lp Ic i1 z0 : F}, (0 : F) < Lp → (0 : F) < Ic → playStep Ic i1 z0 ≠ z0 →
      (0 : F) < Lp * (Ic * absF (playStep Ic i1 z0 - z0)))
```

**Mathematical Formulation**:
$$\left(\forall L_p, I_c \ge 0,\; \forall z_0, z_1,\; 0 \le L_p I_c |z_1 - z_0|\right) \;\land\; \left(\forall L_p, I_c > 0,\; z_1 \neq z_0 \implies 0 < L_p I_c |z_1 - z_0|\right)$$

**How It Is Proved**:
Pairs `barkhausen_dissipation_nonneg` and `barkhausen_dissipation_pos` into a single universally quantified conjunction via anonymous constructor `⟨..., ...⟩`.

**Physical & Engineering Implications**:
Provides a unified non-negativity and strict-dissipation certificate consumed by network-level Lyapunov stability and core-loss theorems in Modules 16, 18, and 20.

### `playStep_sticking_at_init` (Lines 4049–4083)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4049):
```lean
theorem playStep_sticking_at_init [DecidableRel (fun a b : F => a < b)]
    {Ic i0 z0 : F} (h_pin : -Ic ≤ i0 - z0 ∧ i0 - z0 ≤ Ic) :
    playStep Ic i0 z0 = z0
```

**Mathematical Formulation**:
$$-I_c \le i_0 - z_0 \;\land\; i_0 - z_0 \le I_c \implies \operatorname{playStep}(I_c, i_0, z_0) = z_0$$

**How It Is Proved**:
Rearranges $-I_c \le i_0 - z_0$ into $z_0 \le i_0 + I_c$ (`hz_up`) and $i_0 - z_0 \le I_c$ into $i_0 - I_c \le z_0$ (`hz_low`) via `hyst_sub_nonneg_iff`. Unfolding `playStep`, `minF`, and `maxF`, case splits on $z_0 < i_0 + I_c$ (using `hyst_le_antisymm` on equality) to collapse $\min(i_0 + I_c, z_0) = z_0$, and then case splits on $i_0 - I_c < z_0$ to collapse $\max(i_0 - I_c, z_0) = z_0$.

**Physical & Engineering Implications**:
Proves rate-independent static memory consistency (idempotence / non-volatile remanence): holding current constant at $i_0$ (including $i_0 = 0$ at remanent magnetization $|z_0| \le I_c$) causes zero spurious drift of the stored magnetic state.

### `hysteretic_inductor_step_work_identity` (Lines 4092–4143)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4092):
```lean
theorem hysteretic_inductor_step_work_identity
    [DecidableRel (fun a b : F => a < b)] [DecidableEq F]
    {Phi_rev U_rev : F → F} {i_rev_bar : F → F → F} {Lp Ic i0 z0 : F}
    (h_rev : NonlinearIndLaw Phi_rev U_rev i_rev_bar)
    (h_mono : ∀ a b : F, a < b → Phi_rev a < Phi_rev b)
    (hLp : (0 : F) ≤ Lp) (hIc : (0 : F) ≤ Ic)
    (h_pin0 : -Ic ≤ i0 - z0 ∧ i0 - z0 ≤ Ic) (i1 : F) :
    let z1 := playStep Ic i1 z0
    iBarHyst Phi_rev U_rev Lp Ic z0 i0 i1 *
      ((Phi_rev i1 + Lp * z1) - (Phi_rev i0 + Lp * z0)) =
      (uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0) + qBarkhausen Lp Ic z0 z1
```

**Mathematical Formulation**:
$$\bar{i}_{\mathrm{hyst}}(i_0, i_1; z_0)\,\Bigl((\Phi_{\mathrm{rev}}(i_1) + L_p z_1) - (\Phi_{\mathrm{rev}}(i_0) + L_p z_0)\Bigr) = \left(U_{\mathrm{hyst}}(i_1, z_1) - U_{\mathrm{hyst}}(i_0, z_0)\right) + Q_{\mathrm{Barkhausen}}(z_0, z_1)$$

**How It Is Proved**:
Expands $\Delta U_{\mathrm{hyst}} = \Delta U_{\mathrm{rev}} + \Delta(\frac{1}{2} L_p z^2)$ (`hu_diff`), unfolds `iBarHyst`, and splits via `by_cases h_eq : i1 = i0`. When $i_1 = i_0$, `playStep_sticking_at_init h_pin0` gives $z_1 = z_0$, `h_rev.secant_eq` gives $\Delta U_{\mathrm{rev}} = 0$, and both sides collapse to $0$. When $i_1 \neq i_0$, `playStep_sticking_at_init` identifies $\Phi_{\mathrm{rev}}(i_0) + L_p z_0 = \Phi_{\mathrm{hyst}}(i_0; z_0)$, trichotomy on $i_0$ vs. $i_1$ combined with `phiHyst_strict_mono` proves $\Delta \Phi_{\mathrm{hyst}} \neq 0$ (`h_denom_ne`), and `div_mul_cancel _ h_denom_ne` yields exact equality.

**Physical & Engineering Implications**:
Provides an unconditionally energy-consistent discrete-gradient law for hysteretic ferromagnetic inductors, partitioning input electrical work $\bar{i} \Delta \Phi$ cleanly into recoverable stored magnetic energy $\Delta U_{\mathrm{hyst}}$ plus strictly non-negative Barkhausen heat $Q_{\mathrm{Barkhausen}}$.

### `hysteretic_step_work_variational_decomp` (Lines 4148–4178)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4148):
```lean
theorem hysteretic_step_work_variational_decomp [DecidableRel (fun a b : F => a < b)]
    {Phi_rev U_rev : F → F} {i_rev_bar : F → F → F} {Lp Ic : F}
    (h_rev : NonlinearIndLaw Phi_rev U_rev i_rev_bar)
    (hIc : (0 : F) ≤ Ic) (i0 z0 i1 : F) :
    let z1 := playStep Ic i1 z0
    (uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0) + qBarkhausen Lp Ic z0 z1 =
      i_rev_bar i0 i1 * (Phi_rev i1 - Phi_rev i0) +
        ((i1 - z1) + (z1 + z0) / 2) * (Lp * (z1 - z0))
```

**Mathematical Formulation**:
$$\left(U_{\mathrm{hyst}}(i_1, z_1) - U_{\mathrm{hyst}}(i_0, z_0)\right) + Q_{\mathrm{Barkhausen}}(z_0, z_1) = \bar{i}_{\mathrm{rev}}(i_0, i_1)\left(\Phi_{\mathrm{rev}}(i_1) - \Phi_{\mathrm{rev}}(i_0)\right) + \left((i_1 - z_1) + \frac{z_1 + z_0}{2}\right) L_p (z_1 - z_0)$$

**How It Is Proved**:
Rewrites $\Delta U_{\mathrm{rev}}$ using `← h_rev.secant_eq`, rewrites $\frac{1}{2} L_p z_1^2 - \frac{1}{2} L_p z_0^2$ using `midpoint_quadratic_diff Lp z1 z0`, and substitutes `← playStep_coulomb_slip_identity hIc i1 z0` to replace $I_c |z_1 - z_0|$ with $(i_1 - z_1)(z_1 - z_0)$. Factoring $L_p (z_1 - z_0)$ out of the midpoint energy term and Coulomb slip term (`h_pin_term`) yields the division-free variational form.

**Physical & Engineering Implications**:
Shows that when $\Phi_{\mathrm{rev}}(i) = L_{\mathrm{rev}} i$ is linear, the effective current during any active Barkhausen slip simplifies analytically without division, explaining why the dynamic B-H trajectory parallels a shifted linear/anhysteretic curve offset by coercive stress $i_1 - z_1 = \pm I_c$.

### `hysteresis_closed_cycle_area_pos` (Lines 4188–4204)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4188):
```lean
theorem hysteresis_closed_cycle_area_pos [DecidableRel (fun a b : F => a < b)]
    (U_rev : F → F) {Lp Ic : F} (hLp : (0 : F) < Lp) (hIc : (0 : F) < Ic)
    (i0 z0 i1 z1 : F) (h_jump : z1 ≠ z0) :
    (uHyst U_rev Lp i0 z0 - uHyst U_rev Lp i0 z0 = 0 ∧
     (uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0) +
       (uHyst U_rev Lp i0 z0 - uHyst U_rev Lp i1 z1) = 0) ∧
    (0 : F) < qBarkhausen Lp Ic z0 z1 + qBarkhausen Lp Ic z1 z0
```

**Mathematical Formulation**:
$$L_p > 0,\; I_c > 0,\; z_1 \neq z_0 \implies \Delta_{\circlearrowleft} U_{\mathrm{hyst}} = 0 \;\land\; 0 < Q_{\mathrm{Barkhausen}}(z_0, z_1) + Q_{\mathrm{Barkhausen}}(z_1, z_0)$$

**How It Is Proved**:
Proves exact vanishing of cyclic reversible energy via `sub_self` and telescoping `sub_add_sub_cancel`. For the closed-cycle heat sum, proves $z_1 - z_0 \neq 0$, applies `absF_pos_of_ne_zero` and `OrderedField.mul_pos` to establish $Q_{\mathrm{Barkhausen}}(z_0, z_1) > 0$ (`h_q1`), applies `absF_symm_sub z0 z1` to show $Q_{\mathrm{Barkhausen}}(z_1, z_0) = Q_{\mathrm{Barkhausen}}(z_0, z_1) > 0$ (`h_q2`), and sums them via `add_pos h_q1 h_q2`.

**Physical & Engineering Implications**:
Derives Warburg's Law (1881) from discrete micromagnetic axioms: over any closed magnetization cycle returning to $(i_0, z_0)$, reversible magnetic energy integrates to zero while the enclosed B-H hysteresis loop area equals $2 L_p I_c |z_1 - z_0| > 0$.

### `hysteresis_two_step_closed_cycle_work_pos` (Lines 4209–4241)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4209):
```lean
theorem hysteresis_two_step_closed_cycle_work_pos
    [DecidableRel (fun a b : F => a < b)] [DecidableEq F]
    {Phi_rev U_rev : F → F} {i_rev_bar : F → F → F} {Lp Ic i0 z0 i1 : F}
    (h_rev : NonlinearIndLaw Phi_rev U_rev i_rev_bar)
    (h_mono : ∀ a b : F, a < b → Phi_rev a < Phi_rev b)
    (hLp : (0 : F) < Lp) (hIc : (0 : F) < Ic)
    (h_pin0 : -Ic ≤ i0 - z0 ∧ i0 - z0 ≤ Ic)
    (h_return : playStep Ic i0 (playStep Ic i1 z0) = z0)
    (h_jump : playStep Ic i1 z0 ≠ z0) :
    let z1 := playStep Ic i1 z0
    let W1 := iBarHyst Phi_rev U_rev Lp Ic z0 i0 i1 *
                ((Phi_rev i1 + Lp * z1) - (Phi_rev i0 + Lp * z0))
    let W2 := iBarHyst Phi_rev U_rev Lp Ic z1 i1 i0 *
                ((Phi_rev i0 + Lp * z0) - (Phi_rev i1 + Lp * z1))
    W1 + W2 = qBarkhausen Lp Ic z0 z1 + qBarkhausen Lp Ic z1 z0 ∧
    (0 : F) < W1 + W2
```

**Mathematical Formulation**:
$$W_1 + W_2 = \bar{i}_{\mathrm{hyst}}(i_0, i_1; z_0)\Delta \Phi_{0\to 1} + \bar{i}_{\mathrm{hyst}}(i_1, i_0; z_1)\Delta \Phi_{1\to 0} = Q_{\mathrm{Barkhausen}}(z_0, z_1) + Q_{\mathrm{Barkhausen}}(z_1, z_0) > 0$$

**How It Is Proved**:
Applies `hysteretic_inductor_step_work_identity` to Step 1 (`hW1`), invokes `playStep_pinning_bound` to certify that the intermediate state $(i_1, z_1)$ automatically satisfies the pinning precondition `-Ic ≤ i1 - z1 ∧ i1 - z1 ≤ Ic` (`h_pin1`) needed for Step 2, applies `hysteretic_inductor_step_work_identity` to Step 2 (`hW2`) rewritten with `h_return` ($\operatorname{playStep}(I_c, i_0, z_1) = z_0$), cancels the opposite $\pm \Delta U_{\mathrm{hyst}}$ terms via `hysteresis_closed_cycle_area_pos`, and concludes $0 < W_1 + W_2$.

**Physical & Engineering Implications**:
Connects terminal electrical port work $\oint i \, d\Phi$ directly to internal Barkhausen heat across a complete magnetizing/demagnetizing AC half-cycle pair, proving that no closed AC excitation above coercivity can ever extract net energy from a ferromagnetic core.

### `hysteresis_n_step_closed_cycle_area_pos` (Lines 4247–4264)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4247):
```lean
theorem hysteresis_n_step_closed_cycle_area_pos [DecidableRel (fun a b : F => a < b)]
    (U_rev : F → F) {Lp Ic : F} (hLp : (0 : F) < Lp) (hIc : (0 : F) < Ic)
    {N : Nat} (i_traj z_traj : Nat → F)
    (h_closed_i : i_traj (N + 1) = i_traj 0)
    (h_closed_z : z_traj (N + 1) = z_traj 0)
    (k0 : Fin (N + 1)) (h_jump : z_traj (k0.val + 1) ≠ z_traj k0.val) :
    uHyst U_rev Lp (i_traj (N + 1)) (z_traj (N + 1)) -
      uHyst U_rev Lp (i_traj 0) (z_traj 0) = 0 ∧
    (0 : F) < finSum (N + 1) (fun k => qBarkhausen Lp Ic (z_traj k.val) (z_traj (k.val + 1)))
```

**Mathematical Formulation**:
$$(i_{N+1}, z_{N+1}) = (i_0, z_0) \;\land\; \exists k_0 \in \{0, \dots, N\},\; z_{k_0+1} \neq z_{k_0} \implies U_{\mathrm{hyst}}(i_{N+1}, z_{N+1}) - U_{\mathrm{hyst}}(i_0, z_0) = 0 \;\land\; 0 < \sum_{k=0}^{N} Q_{\mathrm{Barkhausen}}(z_k, z_{k+1})$$

**How It Is Proved**:
Substitutes periodic closure hypotheses `h_closed_i` and `h_closed_z` into $U_{\mathrm{hyst}}(i_{N+1}, z_{N+1}) - U_{\mathrm{hyst}}(i_0, z_0)$ to obtain $0$ via `sub_self`. For the $(N+1)$-step loop dissipation sum, invokes `finSum_pos_of_pos_at (N + 1)` using `barkhausen_dissipation_nonneg` for every step $k$ and strict positivity at the witness jump index `k0` via `absF_pos_of_ne_zero`.

**Physical & Engineering Implications**:
Generalizes positive B-H loop area to arbitrary multi-harmonic PWM waveforms, minor hysteresis loops, and asymmetric converter duty cycles with $N+1$ discrete switching intervals.

