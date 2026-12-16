# Module 1: Self-Contained Ordered Field Foundation (`Init`-Only, Zero Global `axiom`)

## Visual Proof & Implication Series (Module 01)

### 1. Labeled Educational Infographic — Topological Cochains, Incidence Orthogonality & Emergent Tellegen Power Balance (Modules 1–5)
![Module 01 Educational Infographic](../../graphics/infographic_09_graph_topology_tellegen_m01_m05.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 01 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m01.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 01 Physical Architecture Plate](../../graphics/m01_05_cochain_tellegen_orthogonality.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_01_Self_Contained_Ordered_Field_Foundation_Init_Onl.lean`](../../lean/modules/Module_01_Self_Contained_Ordered_Field_Foundation_Init_Onl.lean) (366 lines, **66 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


![3D Cochain & Yee Duality](../../graphics/fig_02_maxwell_yee_cochain_lattice.jpg)

- **Source File**: `axiomatic_circuits.lean` (Lines `180–544`)
- **Namespace / Section**: `AxiomaticCircuits` / `section FieldAlgebra`
- **Dependencies**: Stock Lean `4.15.0` `Init` core only (zero `Mathlib`, zero external packages, zero `sorry`, zero custom `axiom`)
- **Declarations**: `1` typeclass (`OrderedField`), `4` numeric literal instances (`0`, `1`, `2`, `4`), `2` algebraic definitions (`sq`, `inv`), and **`66` machine-verified theorems** (100% documented below)

## Big Picture & Intuitive Visual Walkthrough

Every simulation of an electrical circuit, electromagnetic cavity, or semiconductor device rests on arithmetic over physical scalars: charges, fluxes, potentials, currents, geometric lengths, and time steps. Most formalizations import huge external libraries of real analysis, Dedekind cuts, Cauchy completions, and differential calculus—silently bringing hundreds of thousands of lines of uninspected dependencies and opaque automation tactics (`linarith`, `ring`, `norm_num`, `nlinarith`) into the trusted computing base.

**Module 1 takes the exact opposite path.** Starting from nothing beyond Lean 4's minimal `Init` kernel, it defines a completely transparent, constructive typeclass `OrderedField F` (Lines `182–209`) capturing the 23 elementary algebraic and total-order properties of any ordered scalar field $\mathbb{F}$ (such as the exact rationals $\mathbb{Q}$, computable algebraic reals, or the real numbers $\mathbb{R}$). From those 23 typeclass fields alone, Module 1 builds—by explicit, inspectable `calc` chains—every cancellation rule, sign rule, strict square positivity law ($x \neq 0 \implies x^2 > 0$), characteristic-zero scalar witness ($2 > 0$, $4 > 0$, $2 \neq 0$), fraction-clearing equivalence, and finally the **discrete midpoint quadratic difference identity** (`midpoint_quadratic_diff`, Line `520`):

$$\frac{M x_1^2}{2} - \frac{M x_0^2}{2} = M (x_1 - x_0)\left(\frac{x_1 + x_0}{2}\right)$$

Why is that final algebraic identity so profound? Because in physical reality and in unconditional symplectic numerical simulators (Modules 7–60), **calculus is not required to conserve energy exactly**. What continuous textbooks write as the chain rule $\frac{d}{dt}\left(\frac{1}{2} M x^2\right) = M x \dot{x}$ holds *identically at finite step sizes* $\Delta x = x_1 - x_0$ without truncation error, Taylor series, or $\Delta t \to 0$ limits whenever force/voltage is evaluated at the arithmetic midpoint $\bar{x} = \frac{x_1 + x_0}{2}$.

```mermaid
flowchart TD
    A["OrderedField F Typeclass (23 Field & Order Laws, L182-L209)"] --> B["Additive Group & Subtraction Calculus (L230-L326)"]
    A --> C["Multiplicative Ring, Signs & Kronecker Gate mul_ite_zero (L327-L366)"]
    A --> D["Strict Positivity, Squares & Characteristic-Zero Constants 2 > 0, 4 > 0 (L367-L462)"]
    B --> E["Reciprocal Positivity, Fraction Clearing & Domain Integrity (L463-L517)"]
    C --> E
    D --> E
    B --> F["Exact Discrete Chain Rule: midpoint_quadratic_diff (L520-L542)"]
    C --> F
    E --> F
```

## Foundational Rigor: What Is NOT Assumed vs. Root Axioms Used

### Textbook & Library Assumptions Explicitly Excluded
1. **No Calculus, Limits, or Real-Completeness Postulates**: No derivatives, Riemann/Lebesgue integrals, Dedekind completeness, square roots, or transcendental functions are assumed. Every downstream conservation theorem works over *any* `OrderedField F` (including exact arbitrary-precision rationals $\mathbb{Q}$ in digital solvers).
2. **No Global `axiom` Declarations or External Mathlib Tactics**: Zero `axiom` keywords exist anywhere in the file; every single step is checked directly by Lean 4's kernel from `OrderedField` projections.
3. **No Assumed Energy Conservation, Lagrangians, Hamiltonians, KVL, or Tellegen's Theorem**: Module 1 is pure scalar algebra; quadratic forms such as $\frac{1}{2} M x^2$ are treated strictly as algebraic polynomials (`(M * sq x) / 2`) whose physical meaning emerges later from Maxwell/Faraday/Coulomb laws.
4. **No Postulated `L > 0` or Ad-Hoc Circuit Regularizers**: Positivity of loop inductance is *never* assumed here; instead, Module 1 provides `sq_pos_of_ne_zero`, `inv_pos`, and `div_pos`, which Module 3 uses to *prove* $L_{\mathrm{loop}} > 0$ from $\mu_0 > 0$ and electron mass $m_e > 0$.

### Root Mathematical Structure Used (`OrderedField F`)
All theorems in Module 1 are polymorphic over any type `F : Type u` carrying `[OrderedField F]`, defined solely by:
- **Operations & Constants**: `+`, `-`, `Neg.neg`, `*`, `/`, `<`, `≤`, `zero` ($0$), `one` ($1$), and total reciprocal map `inv : F → F`.
- **Definitional Bridges**: `sub_def` ($a - b = a + (-b)$), `div_def` ($a / b = a \cdot \mathrm{inv}(b)$), and `le_def` ($a \le b \leftrightarrow a < b \lor a = b$).
- **Commutative Field Laws**: Associativity, commutativity, identities ($0, 1$), additive inverses (`neg_add_cancel`, `add_neg_cancel`), non-zero multiplicative inverses (`mul_inv_cancel`, `inv_mul_cancel`), and left/right distributivity (`left_distrib`, `right_distrib`).
- **Compatibly Ordered Laws**: Non-triviality `zero_lt_one` ($0 < 1$), irreflexivity `lt_irrefl`, transitivity `lt_trans`, total trichotomy `lt_trichotomy`, translation invariance `add_lt_add_left`, and positive cone closure under multiplication `mul_pos`.

## Core Typeclass, Numeric Instances, and Definitions (Lines `182–225`)

```lean
class OrderedField (F : Type u) extends
    Add F, Sub F, Neg F, Mul F, Div F, LT F, LE F where
  zero : F
  one  : F
  inv  : F → F
  sub_def : ∀ a b : F, a - b = a + (-b)
  div_def : ∀ a b : F, a / b = a * inv b
  le_def  : ∀ a b : F, (a ≤ b) ↔ (a < b ∨ a = b)
  add_assoc : ∀ a b c : F, (a + b) + c = a + (b + c)
  add_comm  : ∀ a b : F, a + b = b + a
  zero_add  : ∀ a : F, zero + a = a
  add_zero  : ∀ a : F, a + zero = a
  neg_add_cancel : ∀ a : F, (-a) + a = zero
  add_neg_cancel : ∀ a : F, a + (-a) = zero
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)
  mul_comm  : ∀ a b : F, a * b = b * a
  one_mul   : ∀ a : F, one * a = a
  mul_one   : ∀ a : F, a * one = a
  mul_inv_cancel : ∀ {a : F}, a ≠ zero → a * inv a = one
  inv_mul_cancel : ∀ {a : F}, a ≠ zero → inv a * a = one
  left_distrib  : ∀ a b c : F, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : F, (a + b) * c = a * c + b * c
  zero_lt_one : zero < one
  lt_irrefl   : ∀ a : F, ¬ (a < a)
  lt_trans    : ∀ {a b c : F}, a < b → b < c → a < c
  lt_trichotomy : ∀ a b : F, a < b ∨ a = b ∨ b < a
  add_lt_add_left : ∀ {a b : F}, a < b → ∀ c : F, c + a < c + b
  mul_pos     : ∀ {a b : F}, zero < a → zero < b → zero < a * b
```

- **Lines `211–221` (`OfNat F` instances)**: Binds literals `0 := OrderedField.zero`, `1 := OrderedField.one`, `2 := 1 + 1`, and `4 := (1 + 1) + (1 + 1)` so standard numerical factors in electrostatic/magnetic quadratic forms ($\frac{1}{2} C v^2$, $\frac{4 L}{\Delta t^2}$) parse natively without external coercions.
- **Line `223` (`def sq`)**: `def sq {F : Type u} [OrderedField F] (x : F) : F := x * x` ($x^2 = x \cdot x$).
- **Line `224` (`def inv`)**: `def inv {F : Type u} [OrderedField F] (x : F) : F := OrderedField.inv x` ($x^{-1}$).

## Complete Theorem Reference (100% Coverage: All 66 Theorems)

All 66 theorems reside inside `section FieldAlgebra` (Line `226`), where `variable {F : Type u} [OrderedField F]` (Line `228`) supplies the ambient ordered field context.

### 1. `sub_eq_add_neg` (Line 230)
```lean
theorem sub_eq_add_neg (a b : F) : a - b = a + (-b)
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad a - b = a + (-b)$.
- **How It Is Proved**: Directly projects the canonical subtraction definition `OrderedField.sub_def a b` onto the `OfNat`-enabled field syntax.
- **Physical & Engineering Implications**: Converts potential differences ($\phi_{\mathrm{src}} - \phi_{\mathrm{dst}}$) and branch current differences ($i_{\mathrm{in}} - i_{\mathrm{out}}$) into associative sums so node/edge cochain sums can be freely rearranged without sign bugs.

### 2. `div_eq_mul_inv` (Line 231)
```lean
theorem div_eq_mul_inv (a b : F) : a / b = a * inv b
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad \frac{a}{b} = a \cdot b^{-1}$.
- **How It Is Proved**: Directly invokes the typeclass projection `OrderedField.div_def a b`.
- **Physical & Engineering Implications**: Reduces physical ratios—such as elastance $q / C$, reluctance $B / \mu_0$, and conductance $1 / R$—to field multiplication so associativity and positivity theorems apply uniformly.

### 3. `le_iff_lt_or_eq` (Line 232)
```lean
theorem le_iff_lt_or_eq (a b : F) : (a ≤ b) ↔ (a < b ∨ a = b)
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad a \le b \iff (a < b \lor a = b)$.
- **How It Is Proved**: Directly projects `OrderedField.le_def a b`.
- **Physical & Engineering Implications**: Distinguishes **strictly dissipative/positive** regimes (e.g., $L_{\mathrm{loop}} > 0$, active Ohmic heating $R i^2 > 0$) from **lossless/superconducting boundary cases** ($R = 0$, $G_{\mathrm{cond}} \ge 0$) via constructive case analysis.

### 4. `add_assoc` (Line 233)
```lean
theorem add_assoc (a b c : F) : (a + b) + c = a + (b + c)
```
- **Mathematical Statement**: $\forall a, b, c \in \mathbb{F},\quad (a + b) + c = a + (b + c)$.
- **How It Is Proved**: Projects `OrderedField.add_assoc a b c`.
- **Physical & Engineering Implications**: Guarantees that grouping multi-physics energy channels—such as $((E_{\mathrm{elec}} + E_{\mathrm{mag}}) + E_{\mathrm{kin}}) + Q_{\mathrm{Joule}}$—is independent of summation parenthesization.

### 5. `add_comm` (Line 234)
```lean
theorem add_comm (a b : F) : a + b = b + a
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad a + b = b + a$.
- **How It Is Proved**: Projects `OrderedField.add_comm a b`.
- **Physical & Engineering Implications**: Ensures physical node current summation (KCL) and parallel branch aggregation are invariant to the arbitrary numbering order of branches in a SPICE netlist.

### 6. `zero_add` (Line 235)
```lean
theorem zero_add (a : F) : 0 + a = a
```
- **Mathematical Statement**: $\forall a \in \mathbb{F},\quad 0 + a = a$.
- **How It Is Proved**: Projects `OrderedField.zero_add a` using the `OfNat F 0` literal instance.
- **Physical & Engineering Implications**: Establishes the base case of empty finite cochain sums (`finSum 0`) and idle circuit branches contributing zero current or zero power.

### 7. `add_zero` (Line 236)
```lean
theorem add_zero (a : F) : a + 0 = a
```
- **Mathematical Statement**: $\forall a \in \mathbb{F},\quad a + 0 = a$.
- **How It Is Proved**: Projects `OrderedField.add_zero a`.
- **Physical & Engineering Implications**: Eliminates vanishing boundary/incidence terms when projecting sparse circuit graphs (where non-incident edges contribute $0$ to a node's divergence).

### 8. `neg_add_cancel` (Line 237)
```lean
theorem neg_add_cancel (a : F) : (-a) + a = 0
```
- **Mathematical Statement**: $\forall a \in \mathbb{F},\quad (-a) + a = 0$.
- **How It Is Proved**: Projects `OrderedField.neg_add_cancel a`.
- **Physical & Engineering Implications**: Formalizes exact pairwise cancellation of equal-and-opposite branch fluxes or currents—the algebraic heart of local-to-global charge conservation when summing across internal graph edges.

### 9. `add_neg_cancel` (Line 238)
```lean
theorem add_neg_cancel (a : F) : a + (-a) = 0
```
- **Mathematical Statement**: $\forall a \in \mathbb{F},\quad a + (-a) = 0$.
- **How It Is Proved**: Projects `OrderedField.add_neg_cancel a`.
- **Physical & Engineering Implications**: Guarantees that a branch leaving node $u$ (`+i_e`) and entering node $v$ (`-i_e`) contributes $i_e + (-i_e) = 0$ to total network charge creation.

### 10. `mul_assoc` (Line 239)
```lean
theorem mul_assoc (a b c : F) : (a * b) * c = a * (b * c)
```
- **Mathematical Statement**: $\forall a, b, c \in \mathbb{F},\quad (a b) c = a (b c)$.
- **How It Is Proved**: Projects `OrderedField.mul_assoc a b c`.
- **Physical & Engineering Implications**: Allows unambiguous regrouping of constitutive products such as $(C \cdot v_C) \cdot \dot{v}_C = v_C \cdot (C \cdot \dot{v}_C) = v_C \cdot i_C$ when deriving power balance from Coulomb's law.

### 11. `mul_comm` (Line 240)
```lean
theorem mul_comm (a b : F) : a * b = b * a
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad a b = b a$.
- **How It Is Proved**: Projects `OrderedField.mul_comm a b`.
- **Physical & Engineering Implications**: Ensures symmetry of inner products $\langle v, i \rangle = \langle i, v \rangle$ and cross-terms $v_1 v_2 = v_2 v_1$ in capacitor quadratic energy expansions and reciprocity theorems.

### 12. `one_mul` (Line 241)
```lean
theorem one_mul (a : F) : 1 * a = a
```
- **Mathematical Statement**: $\forall a \in \mathbb{F},\quad 1 \cdot a = a$.
- **How It Is Proved**: Projects `OrderedField.one_mul a` via `OfNat F 1`.
- **Physical & Engineering Implications**: Enables unit-current normalization (`u`) and fraction cancellation $(a^{-1} a) b = 1 \cdot b = b$ in conductance/inductance inversions.

### 13. `mul_one` (Line 242)
```lean
theorem mul_one (a : F) : a * 1 = a
```
- **Mathematical Statement**: $\forall a \in \mathbb{F},\quad a \cdot 1 = a$.
- **How It Is Proved**: Projects `OrderedField.mul_one a`.
- **Physical & Engineering Implications**: Completes right-side multiplicative normalization in `(a * b) / b = a * (b * inv b) = a * 1 = a`.

### 14. `mul_inv_cancel` (Line 243)
```lean
theorem mul_inv_cancel {a : F} (h : a ≠ 0) : a * inv a = 1
```
- **Mathematical Statement**: $\forall a \in \mathbb{F},\quad a \neq 0 \implies a \cdot a^{-1} = 1$.
- **How It Is Proved**: Projects `OrderedField.mul_inv_cancel h` guarded by an explicit proof `h : a ≠ 0`.
- **Physical & Engineering Implications**: Enforces **zero-division safety at compile time**: in Lean, no solver step or physical equation (such as $\frac{di}{dt} = \frac{v_1 - v_2}{L}$) can cancel $L \cdot L^{-1}$ unless $L \neq 0$ has been rigorously machine-proved!

### 15. `inv_mul_cancel` (Line 244)
```lean
theorem inv_mul_cancel {a : F} (h : a ≠ 0) : inv a * a = 1
```
- **Mathematical Statement**: $\forall a \in \mathbb{F},\quad a \neq 0 \implies a^{-1} \cdot a = 1$.
- **How It Is Proved**: Projects `OrderedField.inv_mul_cancel h`.
- **Physical & Engineering Implications**: Provides left-handed matrix/scalar pivot inversion for Modified Nodal Analysis (MNA) Schur complements and domain-integrity proofs (`mul_ne_zero`).

### 16. `mul_add` (Line 245)
```lean
theorem mul_add (a b c : F) : a * (b + c) = a * b + a * c
```
- **Mathematical Statement**: $\forall a, b, c \in \mathbb{F},\quad a(b + c) = a b + a c$.
- **How It Is Proved**: Projects left distributivity `OrderedField.left_distrib a b c`.
- **Physical & Engineering Implications**: Distributes node voltage $\phi_v$ or branch voltage $v_e$ across parallel physical current channels $v_e (i_C + i_R + i_L) = v_e i_C + v_e i_R + v_e i_L$ to separate stored reactive power from Ohmic dissipation.

### 17. `add_mul` (Line 246)
```lean
theorem add_mul (a b c : F) : (a + b) * c = a * c + b * c
```
- **Mathematical Statement**: $\forall a, b, c \in \mathbb{F},\quad (a + b)c = a c + b c$.
- **How It Is Proved**: Projects right distributivity `OrderedField.right_distrib a b c`.
- **Physical & Engineering Implications**: Expands Ampère-Maxwell total current $(J + \dot{D}) \cdot E = J \cdot E + \dot{D} \cdot E$ in Poynting's theorem (`root_poynting_identity`) into conduction work plus electric displacement power.

### 18. `add_left_cancel` (Line 248)
```lean
theorem add_left_cancel {a b c : F} (h : a + b = a + c) : b = c
```
- **Mathematical Statement**: $\forall a, b, c \in \mathbb{F},\quad a + b = a + c \implies b = c$.
- **How It Is Proved**: Executes a 7-line explicit `calc` proof: writes $b = 0 + b = ((-a) + a) + b = (-a) + (a + b)$, substitutes `h` to obtain $(-a) + (a + c)$, re-associates to $((-a) + a) + c = 0 + c = c$.
- **Physical & Engineering Implications**: Enables exact isolation of an unknown current or power term from a conserved sum (such as isolating $0 \cdot a = 0$ or proving uniqueness of additive inverses).

### 19. `add_right_cancel` (Line 258)
```lean
theorem add_right_cancel {a b c : F} (h : a + c = b + c) : a = b
```
- **Mathematical Statement**: $\forall a, b, c \in \mathbb{F},\quad a + c = b + c \implies a = b$.
- **How It Is Proved**: Commutes both sides via `add_comm c a` and `add_comm b c`, then applies `add_left_cancel (a := c)`.
- **Physical & Engineering Implications**: Allows cancelling common gauge offsets or shared reference energies from both sides of a state-balance equation.

### 20. `eq_neg_of_add_eq_zero` (Line 262)
```lean
theorem eq_neg_of_add_eq_zero {a b : F} (h : a + b = 0) : b = -a
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad a + b = 0 \implies b = -a$.
- **How It Is Proved**: Applies `add_left_cancel (a := a)` to the equality $a + b = 0 = a + (-a)$ obtained via `add_neg_cancel a`.
- **Physical & Engineering Implications**: Converts homogeneous conservation laws of the form $\text{Rate} + \text{Loss} = 0$ directly into exact rate-loss dualities $\text{Loss} = -\text{Rate}$ (used directly in `emergent_faraday_loop_law` and `emergent_passive_decay`).

### 21. `neg_zero` (Line 266)
```lean
theorem neg_zero : -(0 : F) = 0
```
- **Mathematical Statement**: $-0 = 0$.
- **How It Is Proved**: Applies `(eq_neg_of_add_eq_zero (zero_add 0)).symm` to $0 + 0 = 0$.
- **Physical & Engineering Implications**: Ensures sign-reversal of a zero-divergence or zero-current state (`dq_node v = -0 = 0`) leaves equilibrium invariant.

### 22. `neg_neg` (Line 269)
```lean
theorem neg_neg (a : F) : -(-a) = a
```
- **Mathematical Statement**: $\forall a \in \mathbb{F},\quad -(-a) = a$.
- **How It Is Proved**: Applies `(eq_neg_of_add_eq_zero (neg_add_cancel a)).symm` to $(-a) + a = 0$.
- **Physical & Engineering Implications**: Guarantees involutive orientation reversal: flipping a graph edge's reference arrow twice restores the original voltage and current polarity.

### 23. `eq_zero_of_neg_eq_zero` (Line 272)
```lean
theorem eq_zero_of_neg_eq_zero {a : F} (h : -a = 0) : a = 0
```
- **Mathematical Statement**: $\forall a \in \mathbb{F},\quad -a = 0 \implies a = 0$.
- **How It Is Proved**: Uses a 3-step `calc` chain: $a = -(-a) = -0 = 0$ via `neg_neg`, `h`, and `neg_zero`.
- **Physical & Engineering Implications**: Used directly in `emergent_kcl` (Module 4, Line `997`) to deduce $\operatorname{div}_G(i)(v) = 0$ from local charge continuity $\dot{q}_v = -\operatorname{div}_G(i)(v)$ and Gauss conductor neutrality $\dot{q}_v = 0$.

### 24. `sub_zero` (Line 278)
```lean
theorem sub_zero (a : F) : a - 0 = a
```
- **Mathematical Statement**: $\forall a \in \mathbb{F},\quad a - 0 = a$.
- **How It Is Proved**: Rewrites `a - 0` via `sub_eq_add_neg`, `neg_zero`, and `add_zero`.
- **Physical & Engineering Implications**: Simplifies potential differences relative to a grounded reference node ($\phi_v - 0 = \phi_v$) and lossless loop equations when $R \cdot i = 0$.

### 25. `sub_self` (Line 281)
```lean
theorem sub_self (a : F) : a - a = 0
```
- **Mathematical Statement**: $\forall a \in \mathbb{F},\quad a - a = 0$.
- **How It Is Proved**: Rewrites via `sub_eq_add_neg` and `add_neg_cancel`.
- **Physical & Engineering Implications**: Establishes zero voltage across an equipotential node pair ($\phi_v - \phi_v = 0$) and exact cancellation of outbound minus inbound current for every edge in `finSum_divergence_zero`.

### 26. `sub_eq_zero_iff` (Line 284)
```lean
theorem sub_eq_zero_iff {a b : F} : a - b = 0 ↔ a = b
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad a - b = 0 \iff a = b$.
- **How It Is Proved**: Splits the equivalence with `constructor`: forward (`→`) cancels `-b` on the right via `add_right_cancel (c := -b)` against `add_neg_cancel`; reverse (`←`) substitutes `a = b` and applies `sub_self`.
- **Physical & Engineering Implications**: Converts residual-form solver equations $F(x) - b = 0$ into exact physical balance laws $F(x) = b$ (used in `emergent_network_power_balance` and `naive_kvl_contradiction`).

### 27. `add_add_add_comm` (Line 292)
```lean
theorem add_add_add_comm (a b c d : F) : (a + b) + (c + d) = (a + c) + (b + d)
```
- **Mathematical Statement**: $\forall a, b, c, d \in \mathbb{F},\quad (a + b) + (c + d) = (a + c) + (b + d)$.
- **How It Is Proved**: A 5-step `calc` re-association isolating $b + c$ in the middle, applying `add_comm b c`, and restoring outer parentheses via `add_assoc`.
- **Physical & Engineering Implications**: Powers the inductive step of `finSum_add` (linearity of finite cochain sums) and interleaves multi-element polynomial expansions in `exact_two_cap_quadratic_gap`.

### 28. `neg_add` (Line 300)
```lean
theorem neg_add (a b : F) : -(a + b) = (-a) + (-b)
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad -(a + b) = (-a) + (-b)$.
- **How It Is Proved**: Applies `eq_neg_of_add_eq_zero` after pairing $(a + b) + ((-a) + (-b)) = (a + (-a)) + (b + (-b)) = 0 + 0 = 0$ via `add_add_add_comm`.
- **Physical & Engineering Implications**: Distributes sign inversion across multi-branch inflows (`finSum_neg`), ensuring total net outflow equals the negated sum of individual inflows.

### 29. `neg_sub` (Line 308)
```lean
theorem neg_sub (a b : F) : -(a - b) = b - a
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad -(a - b) = b - a$.
- **How It Is Proved**: Expands `sub_eq_add_neg`, distributes `neg_add`, simplifies `-(-b) = b` via `neg_neg`, commutes via `add_comm`, and folds `← sub_eq_add_neg`.
- **Physical & Engineering Implications**: Formalizes antisymmetry of oriented 1-cochains: reversing an edge's orientation negates its coboundary voltage drop $-(\phi_u - \phi_v) = \phi_v - \phi_u$.

### 30. `sub_add_sub_comm` (Line 311)
```lean
theorem sub_add_sub_comm (a b c d : F) : (a - b) + (c - d) = (a + c) - (b + d)
```
- **Mathematical Statement**: $\forall a, b, c, d \in \mathbb{F},\quad (a - b) + (c - d) = (a + c) - (b + d)$.
- **How It Is Proved**: Expands both differences with `sub_eq_add_neg`, regroups via `add_add_add_comm`, factors the minus sign with `← neg_add`, and refolds `← sub_eq_add_neg`.
- **Physical & Engineering Implications**: Drives `finSum_sub` so the sum of branch differences (e.g., source minus sink incidence indicators across all edges) splits cleanly into total source sum minus total sink sum.

### 31. `sub_add_cancel` (Line 314)
```lean
theorem sub_add_cancel (a b : F) : (a - b) + b = a
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad (a - b) + b = a$.
- **How It Is Proved**: Rewrites with `sub_eq_add_neg`, `add_assoc`, `neg_add_cancel`, and `add_zero`.
- **Physical & Engineering Implications**: Crucially cancels the magnetic induction term in `emergent_faraday_tellegen`: $(\langle d^0\phi, i \rangle - \langle \dot{\Phi}, i \rangle) + \langle \dot{\Phi}, i \rangle = \langle d^0\phi, i \rangle = 0$.

### 32. `add_sub_cancel` (Line 317)
```lean
theorem add_sub_cancel (a b : F) : (a + b) - b = a
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad (a + b) - b = a$.
- **How It Is Proved**: Rewrites with `sub_eq_add_neg`, `add_assoc`, `add_neg_cancel`, and `add_zero`.
- **Physical & Engineering Implications**: Isolates transferred kinetic/magnetic + thermal energy by subtracting final electrostatic energy from conserved total energy in `paradox_free_equalization_accounting` (Line `1482`).

### 33. `sub_add_sub_cancel` (Line 320)
```lean
theorem sub_add_sub_cancel (a b c : F) : (a - b) + (b - c) = a - c
```
- **Mathematical Statement**: $\forall a, b, c \in \mathbb{F},\quad (a - b) + (b - c) = a - c$.
- **How It Is Proved**: Uses a 3-step `calc` chain regrouping $((a + (-b)) + b) + (-c) = a + (-c) = a - c$ via `neg_add_cancel b`.
- **Physical & Engineering Implications**: Proves **telescoping path sums**: summing potential drops along consecutive wire segments $(\phi_0 - \phi_1) + (\phi_1 - \phi_2) = \phi_0 - \phi_2$ cancels intermediate node potentials, and cancels cross-terms $(x_1^2 - x_1 x_0) + (x_1 x_0 - x_0^2) = x_1^2 - x_0^2$ in `midpoint_quadratic_diff`.

### 34. `mul_zero` (Line 327)
```lean
theorem mul_zero (a : F) : a * 0 = 0
```
- **Mathematical Statement**: $\forall a \in \mathbb{F},\quad a \cdot 0 = 0$.
- **How It Is Proved**: Exploits additive idempotence $a \cdot 0 + a \cdot 0 = a \cdot (0 + 0) = a \cdot 0 = a \cdot 0 + 0$ via `mul_add`, `zero_add`, and `add_zero`, then cancels `a * 0` on the left via `add_left_cancel`.
- **Physical & Engineering Implications**: Guarantees that open-circuit branches ($i = 0$) dissipate zero Ohmic power ($R \cdot 0 = 0$) and experience zero resistive drop, and that nodes with zero charge divergence contribute zero net boundary work ($\phi_v \cdot 0 = 0$).

### 35. `zero_mul` (Line 334)
```lean
theorem zero_mul (a : F) : 0 * a = 0
```
- **Mathematical Statement**: $\forall a \in \mathbb{F},\quad 0 \cdot a = 0$.
- **How It Is Proved**: Commutes `0 * a` via `mul_comm` and applies `mul_zero`.
- **Physical & Engineering Implications**: Models superconducting or ideal zero-parameter limits ($R = 0 \implies 0 \cdot i = 0$, $L = 0 \implies 0 \cdot \dot{i} = 0$, used in `naive_kvl_contradiction` to expose why $L = R = 0$ breaks physics).

### 36. `mul_neg` (Line 337)
```lean
theorem mul_neg (a b : F) : a * (-b) = -(a * b)
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad a(-b) = -(a b)$.
- **How It Is Proved**: Applies `eq_neg_of_add_eq_zero` to $a b + a(-b) = a(b + (-b)) = a \cdot 0 = 0$ via `← mul_add`, `add_neg_cancel`, and `mul_zero`.
- **Physical & Engineering Implications**: Pulls minus signs cleanly out of Faraday's induction pairing $H_f \cdot (-\dot{B}_f) = -(H_f \dot{B}_f)$ in `root_poynting_identity` (Line `796`) and discharge power $v_1 \cdot (-i) = -(v_1 i)$.

### 37. `neg_mul` (Line 341)
```lean
theorem neg_mul (a b : F) : (-a) * b = -(a * b)
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad (-a)b = -(a b)$.
- **How It Is Proved**: Commutes via `mul_comm (-a) b`, applies `mul_neg`, and commutes back via `mul_comm b a`.
- **Physical & Engineering Implications**: Ensures reversed-polarity voltage times forward current $(-v) \cdot i = -(v i)$ properly represents power delivered *by* rather than absorbed *into* a two-terminal element.

### 38. `neg_mul_neg` (Line 344)
```lean
theorem neg_mul_neg (a b : F) : (-a) * (-b) = a * b
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad (-a)(-b) = a b$.
- **How It Is Proved**: Chains `mul_neg`, `neg_mul`, and double-negation elimination `neg_neg`.
- **Physical & Engineering Implications**: Essential for proving **strict positivity of squares for negative currents and fields** (`sq_pos_of_ne_zero`): when $i < 0$, $(-i) > 0$ so $i^2 = (-i)(-i) > 0$, explaining why Joule heating $R i^2$ and magnetic energy $\frac{1}{2\mu_0} B^2$ are positive regardless of current direction!

### 39. `mul_sub` (Line 347)
```lean
theorem mul_sub (a b c : F) : a * (b - c) = a * b - a * c
```
- **Mathematical Statement**: $\forall a, b, c \in \mathbb{F},\quad a(b - c) = a b - a c$.
- **How It Is Proved**: Rewrites via `sub_eq_add_neg`, distributes `mul_add`, pulls out negation with `mul_neg`, and folds `← sub_eq_add_neg`.
- **Physical & Engineering Implications**: Distributes node potential $\phi_v$ across graph incidence differences $\phi_v (\mathbf{1}_{\mathrm{src}(e)=v} i_e - \mathbf{1}_{\mathrm{dst}(e)=v} i_e)$ in the proof of `discrete_green_gauss`.

### 40. `sub_mul` (Line 350)
```lean
theorem sub_mul (a b c : F) : (a - b) * c = a * c - b * c
```
- **Mathematical Statement**: $\forall a, b, c \in \mathbb{F},\quad (a - b)c = a c - b c$.
- **How It Is Proved**: Rewrites via `sub_eq_add_neg`, distributes `add_mul`, pulls out negation with `neg_mul`, and folds `← sub_eq_add_neg`.
- **Physical & Engineering Implications**: Expands edge coboundary power $(\phi_{\mathrm{src}(e)} - \phi_{\mathrm{dst}(e)}) i_e = \phi_{\mathrm{src}(e)} i_e - \phi_{\mathrm{dst}(e)} i_e$ so node potentials pair up with node divergences across an arbitrary circuit graph.

### 41. `mul_mul_mul_comm` (Line 353)
```lean
theorem mul_mul_mul_comm (a b c d : F) : (a * b) * (c * d) = (a * c) * (b * d)
```
- **Mathematical Statement**: $\forall a, b, c, d \in \mathbb{F},\quad (a b)(c d) = (a c)(b d)$.
- **How It Is Proved**: A 5-step `calc` proof mirroring `add_add_add_comm`, using `mul_assoc` and `mul_comm b c`.
- **Physical & Engineering Implications**: Rearranges squared charge products $(C_1 v_1)(C_1 v_1) = (C_1^2)(v_1^2)$ and cross-capacitance terms $(C_1 v_1)(C_2 v_2) = (C_1 C_2)(v_1 v_2)$ in `exact_two_cap_quadratic_gap`.

### 42. `mul_ite_zero` (Line 361)
```lean
theorem mul_ite_zero (p : Prop) [inst : Decidable p] (c x : F) :
    c * (if p then x else 0) = if p then c * x else 0
```
- **Mathematical Statement**: For any decidable predicate $p$ and $c, x \in \mathbb{F}$, $c \cdot \mathbf{1}_p x = \mathbf{1}_p (c x)$.
- **How It Is Proved**: Case-splits on the decidability witness `inst : Decidable p`: in the `isFalse` branch `c * 0 = 0` holds by `mul_zero c`; in the `isTrue` branch `c * x = c * x` holds definitionally by `rfl`.
- **Physical & Engineering Implications**: Acts as the **sparse incidence matrix scalar gate** in `discrete_green_gauss` (Line `1018`), sliding node potential $\phi_v$ inside the topological Kronecker filter `(if G.src e = v then i e else 0)` without dense matrix algebra.

### 43. `ne_of_gt` (Line 367)
```lean
theorem ne_of_gt {a b : F} (h : b < a) : a ≠ b
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad b < a \implies a \neq b$.
- **How It Is Proved**: Assumes `heq : a = b`, rewrites `h` to `b < b`, and derives `False` from irreflexivity `OrderedField.lt_irrefl b h`.
- **Physical & Engineering Implications**: Bridges **physical positivity proofs** ($L > 0$, $C > 0$, $\Delta t > 0$, $\det M > 0$) to **invertibility hypotheses** ($L \neq 0$, $C \neq 0$, $\det M \neq 0$), guaranteeing unconditional nonsingularity of physical circuit ODEs and MNA solver matrices.

### 44. `le_refl` (Line 372)
```lean
theorem le_refl (a : F) : a ≤ a
```
- **Mathematical Statement**: $\forall a \in \mathbb{F},\quad a \le a$.
- **How It Is Proved**: Injects `Or.inr rfl` ($a = a$) into `(le_iff_lt_or_eq a a).mpr`.
- **Physical & Engineering Implications**: Certifies zero lower bounds ($0 \le 0$) for lossless superconducting wires ($\rho_r = 0$), empty meshes (`finSum_nonneg 0`), and equilibrium rest states ($i = 0 \implies 0 \le i^2$).

### 45. `le_of_lt` (Line 373)
```lean
theorem le_of_lt {a b : F} (h : a < b) : a ≤ b
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad a < b \implies a \le b$.
- **How It Is Proved**: Injects `Or.inl h` ($a < b$) into `(le_iff_lt_or_eq a b).mpr`.
- **Physical & Engineering Implications**: Allows strictly positive geometric/material constants ($dV_f > 0$, $\mu_0^{-1} > 0$, $\ell > 0$, $A^{-1} > 0$) to participate seamlessly in non-negative energy and resistance bounds (`mul_nonneg`).

### 46. `add_pos` (Line 375)
```lean
theorem add_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a + b
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad (0 < a \land 0 < b) \implies 0 < a + b$.
- **How It Is Proved**: Translates `0 < b` by `a` on the left using `OrderedField.add_lt_add_left hb a` to obtain $a + 0 < a + b$, simplifies $a + 0 = a$ via `add_zero`, and chains $0 < a < a + b$ via `OrderedField.lt_trans`.
- **Physical & Engineering Implications**: Proves that combining positive physical parameters—such as total loop inductance $L_{\mathrm{loop}} = L_{\mathrm{mag}} + L_{\mathrm{kin}} > 0$ (`root_loop_inductance_pos`) and parallel capacitance $C_1 + C_2 > 0$—strictly preserves positivity.

### 47. `add_pos_of_pos_of_nonneg` (Line 380)
```lean
theorem add_pos_of_pos_of_nonneg {a b : F} (ha : (0 : F) < a) (hb : (0 : F) ≤ b) :
    (0 : F) < a + b
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad (0 < a \land 0 \le b) \implies 0 < a + b$.
- **How It Is Proved**: Case-splits `hb` via `(le_iff_lt_or_eq 0 b).mp`: if $0 < b$, applies `add_pos ha hlt`; if $0 = b$, rewrites $a + 0 = a$ via `add_zero` and returns `ha`.
- **Physical & Engineering Implications**: Ensures that **one strictly positive witness cell** ($a > 0$) added to arbitrarily many non-negative cell contributions ($b \ge 0$) forces the entire volume integral to be strictly positive—used in `finSum_pos_of_pos_at` and in implicit midpoint denominator nonsingularity ($1 + \frac{\Delta t}{2} G / C > 0$ even when $G = 0$).

### 48. `add_pos_of_nonneg_of_pos` (Line 388)
```lean
theorem add_pos_of_nonneg_of_pos {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) < a + b
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad (0 \le a \land 0 < b) \implies 0 < a + b$.
- **How It Is Proved**: Commutes `a + b` to `b + a` via `add_comm` and applies `add_pos_of_pos_of_nonneg hb ha`.
- **Physical & Engineering Implications**: Covers the symmetric inductive case in `finSum_pos_of_pos_at` where the witnessing non-zero magnetic field cell $B_u(f_0) \neq 0$ sits at the final index `lastFin n` while preceding cells are merely non-negative.

### 49. `add_nonneg` (Line 393)
```lean
theorem add_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a + b
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad (0 \le a \land 0 \le b) \implies 0 \le a + b$.
- **How It Is Proved**: Case-splits `ha` via `le_iff_lt_or_eq`: if $0 < a$, applies `le_of_lt (add_pos_of_pos_of_nonneg hal hb)`; if $0 = a$, simplifies $0 + b = b$ via `zero_add` and returns `hb`.
- **Physical & Engineering Implications**: Guarantees that total network Joule dissipation $\sum_e G_e v_e^2 \ge 0$ and total multi-domain entropy production remain non-negative across arbitrarily large circuit graphs (`finSum_nonneg`).

### 50. `mul_nonneg` (Line 400)
```lean
theorem mul_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad (0 \le a \land 0 \le b) \implies 0 \le a b$.
- **How It Is Proved**: Performs a nested case split on `0 < a ∨ 0 = a` and `0 < b ∨ 0 = b`: the $(>, >)$ quadrant uses `OrderedField.mul_pos`, while the boundary axes use `mul_zero` and `zero_mul` plus `le_refl 0`.
- **Physical & Engineering Implications**: Proves non-negativity of local passive power dissipation $P_e = G_e v_e^2 \ge 0$ whenever conductance $G_e \ge 0$ and $v_e^2 \ge 0$, forming the bedrock of passive Lyapunov stability and the Clausius Second Law.

### 51. `neg_pos_of_neg` (Line 412)
```lean
theorem neg_pos_of_neg {x : F} (hx : x < 0) : (0 : F) < -x
```
- **Mathematical Statement**: $\forall x \in \mathbb{F},\quad x < 0 \implies 0 < -x$.
- **How It Is Proved**: Adds `-x` to both sides of `x < 0` via `OrderedField.add_lt_add_left hx (-x)` and simplifies $(-x) + x = 0$ and $(-x) + 0 = -x$ via `neg_add_cancel` and `add_zero`.
- **Physical & Engineering Implications**: Converts negative field amplitudes, negative currents, or negative reciprocals into strictly positive magnitudes so `OrderedField.mul_pos` can operate on them.

### 52. `sq_pos_of_ne_zero` (Line 417)
```lean
theorem sq_pos_of_ne_zero {x : F} (hx : x ≠ 0) : (0 : F) < sq x
```
- **Mathematical Statement**: $\forall x \in \mathbb{F},\quad x \neq 0 \implies 0 < x^2$.
- **How It Is Proved**: Unfolds `sq` and invokes total order trichotomy `OrderedField.lt_trichotomy 0 x`:
  1. If $0 < x$, `OrderedField.mul_pos hpos hpos` yields $0 < x \cdot x$.
  2. If $0 = x$, `hx heq.symm` yields `False`.
  3. If $x < 0$, `neg_pos_of_neg` yields $0 < -x$, `OrderedField.mul_pos` yields $0 < (-x)(-x)$, and `neg_mul_neg` rewrites $(-x)(-x) = x \cdot x$.
- **Physical & Engineering Implications**: **One of the most important theorems in the entire formalization.** It proves that:
  - Any non-zero Ampère magnetic cell $B_u(f_0) \neq 0$ carries strictly positive magnetic energy density $B_u(f_0)^2 > 0$ (`root_loop_inductance_pos`),
  - Non-zero electron charge $e_{\mathrm{chg}} \neq 0$ yields $e_{\mathrm{chg}}^2 > 0$ regardless of carrier sign (electrons vs. holes!), and
  - Any unequal capacitor voltage $v_1 - v_2 \neq 0$ produces a **strictly positive** electrostatic energy gap $\Delta E_{\mathrm{cap}} \propto (v_1 - v_2)^2 > 0$ (`paradox_free_equalization_accounting`).

### 53. `sq_nonneg` (Line 430)
```lean
theorem sq_nonneg (x : F) : (0 : F) ≤ sq x
```
- **Mathematical Statement**: $\forall x \in \mathbb{F},\quad 0 \le x^2$.
- **How It Is Proved**: Splits via `OrderedField.lt_trichotomy x 0`: for $x < 0$ and $0 < x$, applies `le_of_lt (sq_pos_of_ne_zero ...)`; for $x = 0$, unfolds `sq`, rewrites `0 * 0 = 0` via `mul_zero`, and concludes with `le_refl 0`.
- **Physical & Engineering Implications**: Guarantees that stored quadratic energies ($\frac{1}{2} C v^2 \ge 0$, $\frac{1}{2} L i^2 \ge 0$) and Ohmic heating rates ($G v^2 \ge 0$, $R i^2 \ge 0$) are bounded below by zero for *all* states, ruling out perpetual-motion energy extraction from passive linear elements.

### 54. `nonpos_of_neg_nonneg` (Line 444)
```lean
theorem nonpos_of_neg_nonneg {x : F} (h : (0 : F) ≤ -x) : x ≤ 0
```
- **Mathematical Statement**: $\forall x \in \mathbb{F},\quad 0 \le -x \implies x \le 0$.
- **How It Is Proved**: Splits `0 ≤ -x` via `le_iff_lt_or_eq`: if $0 < -x$, shifts left by `x` (`add_lt_add_left`) to obtain $x < 0$ (`le_of_lt`); if $0 = -x$, deduces $x = 0$ via `eq_zero_of_neg_eq_zero` and applies `le_refl 0`.
- **Physical & Engineering Implications**: Used at the climax of `emergent_passive_decay` (Module 5, Line `1175`): from $-\dot{Q}_{\mathrm{stored}} = P_{\mathrm{Joule}} \ge 0$, it proves $\dot{Q}_{\mathrm{stored}} \le 0$—stored electromagnetic energy in an unforced passive network can never increase!

### 55. `two_pos` (Line 455)
```lean
theorem two_pos : (0 : F) < 2
```
- **Mathematical Statement**: $0 < 2$ in $\mathbb{F}$ (where $2 := 1 + 1$).
- **How It Is Proved**: Applies `add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one`.
- **Physical & Engineering Implications**: Proves that the ordered scalar field has **characteristic zero** at factor $2$, ensuring the $\frac{1}{2}$ factor in kinetic, electrostatic, and magnetic energy ($\frac{1}{2} C v^2$, $\frac{1}{2} L i^2$) and midpoint averages $\frac{x_1 + x_0}{2}$ is strictly positive.

### 56. `four_pos` (Line 458)
```lean
theorem four_pos : (0 : F) < 4
```
- **Mathematical Statement**: $0 < 4$ in $\mathbb{F}$ (where $4 := 2 + 2$).
- **How It Is Proved**: Applies `add_pos two_pos two_pos`.
- **Physical & Engineering Implications**: Certifies positivity of the factor $4$ appearing in implicit trapezoidal/midpoint companion conductances (such as $\frac{4 L}{\Delta t^2}$ and discriminant bounds in RLC damping analyses).

### 57. `two_ne_zero` (Line 461)
```lean
theorem two_ne_zero : (2 : F) ≠ 0
```
- **Mathematical Statement**: $2 \neq 0$ in $\mathbb{F}$.
- **How It Is Proved**: Directly applies `ne_of_gt two_pos`.
- **Physical & Engineering Implications**: Unlocks division by $2$ across the entire formalization—most notably allowing `midpoint_quadratic_diff` and `exact_two_cap_quadratic_gap` to clear factors of $2$ cleanly without division-by-zero side conditions.

### 58. `inv_pos` (Line 463)
```lean
theorem inv_pos {a : F} (ha : (0 : F) < a) : (0 : F) < inv a
```
- **Mathematical Statement**: $\forall a \in \mathbb{F},\quad 0 < a \implies 0 < a^{-1}$.
- **How It Is Proved**: First notes `hne : a ≠ 0` from `ne_of_gt ha`, then splits on `OrderedField.lt_trichotomy 0 (inv a)`:
  1. $0 < a^{-1}$: done immediately.
  2. $0 = a^{-1}$: implies $1 = a \cdot a^{-1} = a \cdot 0 = 0$, contradicting `zero_lt_one`.
  3. $a^{-1} < 0$: implies $0 < -a^{-1}$, so $0 < a(-a^{-1}) = -(a a^{-1}) = -1$; adding $1$ yields $1 < 0$, which chained with $0 < 1$ gives $0 < 0$, contradicting `lt_irrefl 0`.
- **Physical & Engineering Implications**: Guarantees that **inverting positive physical constants preserves strict positivity**: $\mu_0 > 0 \implies \mu_0^{-1} > 0$, $C > 0 \implies C^{-1} > 0$, $L > 0 \implies L^{-1} > 0$, and positive MNA Schur pivots invert to positive effective driving-point conductances.

### 59. `div_pos` (Line 481)
```lean
theorem div_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad (0 < a \land 0 < b) \implies 0 < \frac{a}{b}$.
- **How It Is Proved**: Rewrites `a / b = a * inv b` via `div_eq_mul_inv` and applies `OrderedField.mul_pos ha (inv_pos hb)`.
- **Physical & Engineering Implications**: Directly proves positivity of parallel-plate capacitance $C = \frac{\varepsilon A}{d} > 0$ (`mkPhysicalLoopParams`), London kinetic inductance $L_{\mathrm{kin}} = \frac{m_e \ell}{n_e e^2 A} > 0$ (`root_loop_inductance_pos`), and series reduced capacitance $\frac{C_1 C_2}{2(C_1 + C_2)} > 0$.

### 60. `mul_div_cancel_left` (Line 485)
```lean
theorem mul_div_cancel_left {a : F} (b : F) (ha : a ≠ 0) : a * (b / a) = b
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad a \neq 0 \implies a \cdot \frac{b}{a} = b$.
- **How It Is Proved**: Expands `div_eq_mul_inv`, commutes `b * inv a` to `inv a * b`, re-associates to `(a * inv a) * b`, cancels `a * inv a = 1` via `mul_inv_cancel ha`, and applies `one_mul`.
- **Physical & Engineering Implications**: Verifies exact ODE satisfaction $L \cdot \frac{v_1 - v_2}{L} = v_1 - v_2$ at $t = 0$ in `well_posed_initial_acceleration` (Line `1278`) and reconstructs capacitor charge $q_k = C_k \cdot (q_k / C_k) = C_k v_k$ in `exact_two_cap_quadratic_gap`.

### 61. `div_mul_cancel` (Line 488)
```lean
theorem div_mul_cancel (a : F) {b : F} (hb : b ≠ 0) : (a / b) * b = a
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad b \neq 0 \implies \left(\frac{a}{b}\right) b = a$.
- **How It Is Proved**: Commutes `(a / b) * b` to `b * (a / b)` via `mul_comm` and applies `mul_div_cancel_left a hb`.
- **Physical & Engineering Implications**: Clears denominators when multiplying energy expressions by $2$ or $2(C_1 + C_2)$ in `midpoint_quadratic_diff` and `exact_two_cap_quadratic_gap`.

### 62. `mul_div_cancel_right` (Line 491)
```lean
theorem mul_div_cancel_right (a : F) {b : F} (hb : b ≠ 0) : (a * b) / b = a
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad b \neq 0 \implies \frac{a b}{b} = a$.
- **How It Is Proved**: Rewrites `div_eq_mul_inv`, associates `a * (b * inv b)` via `mul_assoc`, cancels `mul_inv_cancel hb`, and applies `mul_one`.
- **Physical & Engineering Implications**: Enables lossless recovery of state updates from scaled MNA linear systems $(x \cdot k) / k = x$.

### 63. `eq_div_iff_mul_eq` (Line 494)
```lean
theorem eq_div_iff_mul_eq {a b c : F} (hb : b ≠ 0) : a = c / b ↔ b * a = c
```
- **Mathematical Statement**: $\forall a, b, c \in \mathbb{F},\quad b \neq 0 \implies \left(a = \frac{c}{b} \iff b a = c\right)$.
- **How It Is Proved**: Splits with `constructor`: forward substitutes `a = c / b` into `mul_div_cancel_left c hb`; reverse computes $a = (b a) / b = c / b$ via `mul_comm` and `mul_div_cancel_right`.
- **Physical & Engineering Implications**: Proves **uniqueness of implicit linear solver steps**: whenever the system determinant/denominator $b > 0$ ($b \neq 0$), the explicit rational formula $x_{n+1} = c / b$ is the *unique* state satisfying the implicit physical balance law $b \cdot x_{n+1} = c$.

### 64. `eq_of_mul_right_cancel` (Line 504)
```lean
theorem eq_of_mul_right_cancel {a b k : F} (hk : k ≠ 0) (h : a * k = b * k) : a = b
```
- **Mathematical Statement**: $\forall a, b, k \in \mathbb{F},\quad (k \neq 0 \land a k = b k) \implies a = b$.
- **How It Is Proved**: Chains `a = (a * k) / k = (b * k) / k = b` using `mul_div_cancel_right` and `h`.
- **Physical & Engineering Implications**: Allows proving fractional energy identities ($A / D = B / D$) cleanly as division-free polynomial identities ($A \cdot D = B \cdot D$) whenever the physical denominator $D \neq 0$ (e.g., $D = 2$ or $D = 2(C_1 + C_2)$).

### 65. `mul_ne_zero` (Line 510)
```lean
theorem mul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{F},\quad (a \neq 0 \land b \neq 0) \implies a b \neq 0$ (integral domain property: zero divisors do not exist).
- **How It Is Proved**: Assumes `hab : a * b = 0`, derives $b = (a^{-1} a) b = a^{-1} (a b) = a^{-1} \cdot 0 = 0$ via `inv_mul_cancel ha`, `one_mul`, `mul_assoc`, and `mul_zero`, contradicting `hb`.
- **Physical & Engineering Implications**: Certifies that compound denominators such as $2 C_1 \neq 0$, $2 C_2 \neq 0$, and $2(C_1 + C_2) \neq 0$ cannot vanish when each physical factor is non-zero.

### 66. `midpoint_quadratic_diff` (Line 520)
```lean
theorem midpoint_quadratic_diff (M x1 x0 : F) :
    (M * sq x1) / 2 - (M * sq x0) / 2 = M * (x1 - x0) * ((x1 + x0) / 2)
```
- **Mathematical Statement**:
  $$\forall M, x_1, x_0 \in \mathbb{F},\quad \frac{M x_1^2}{2} - \frac{M x_0^2}{2} = M (x_1 - x_0)\left(\frac{x_1 + x_0}{2}\right)$$
- **How It Is Proved**:
  1. Applies `eq_of_mul_right_cancel two_ne_zero` to clear the factor of $\frac{1}{2}$ on both sides by multiplying on the right by $2 \neq 0$.
  2. Simplifies the left-hand side `h_lhs` via `sub_mul`, `div_mul_cancel _ two_ne_zero`, and `← mul_sub` to obtain $M (x_1^2 - x_0^2)$.
  3. Proves the exact difference-of-squares factorization `h_diff_sq`: $(x_1 - x_0)(x_1 + x_0) = (x_1^2 - x_0 x_1) + (x_1 x_0 - x_0^2) = x_1^2 - x_0^2$ using `mul_add`, `sub_mul`, `mul_comm x0 x1`, and telescoping cancellation `sub_add_sub_cancel`.
  4. Simplifies the right-hand side `h_rhs` via `mul_assoc`, `div_mul_cancel (x1 + x0) two_ne_zero`, and `h_diff_sq` to reach the identical polynomial $M(x_1^2 - x_0^2)$, concluding with `h_lhs.trans h_rhs.symm`.
- **Physical & Engineering Implications**: **The algebraic keystone of discrete symplectic circuit simulation.** In standard Backward Euler SPICE integration, numerical damping artificially destroys or creates energy at finite time steps $\Delta t$, causing lossless $LC$ tanks and transmission lines to decay unphysically or ring spuriously. `midpoint_quadratic_diff` proves—without a single derivative or limit—that evaluating branch voltages and currents at the implicit midpoint $\bar{x} = \frac{x_1 + x_0}{2}$ yields **exact machine-precision conservation of energy at any step size $\Delta t > 0$** (`Module 7` onward), whether $M$ represents capacitance $C$, inductance $L$, moment of inertia $J_m$, or transmission-line cell parameters!