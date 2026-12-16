# Module 46: Emergent Symplectic $SL(2, F)$ Structure of ABCD 2-Port Transfer Matrices, Gyrator Anti-Symplectic Parity, & Bloch-Floquet Metamaterial Bragg Band Structure

## Visual Proof & Implication Series (Module 46)

### 1. Labeled Educational Infographic — Solar Bregman MPPT, Heaviside Distortionless Cable & Symplectic Bragg Bands (Modules 41, 43, 46)
![Module 46 Educational Infographic](../../graphics/infographic_06_heaviside_symplectic_solar_m41_m43_m46.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 46 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m46.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 46 Physical Architecture Plate](../../graphics/m37_46_foster_manley_rowe_symplectic_bragg.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_46_Emergent_Symplectic_SL_2_F_Structure_of_ABCD_2_P.lean`](../../lean/modules/Module_46_Emergent_Symplectic_SL_2_F_Structure_of_ABCD_2_P.lean) (1,397 lines, **50 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)

**Source File:** `axiomatic_circuits.lean` (Lines `35508–36903`)  
**Section:** `SymplecticABCDAndBlochFloquetModule`  
**Typeclass Foundation:** `variable {F : Type u} [OrderedField F]` (Stock Lean 4.15.0 `Init`-only, zero Mathlib, zero `Classical.choice`, `#print axioms` clean)  
**Declaration Inventory:** `1` Structure, `18` Definitions, `50` Theorems (`0` `private theorem`s — 100% public & machine-audited)

![Symplectic ABCD & Non-Reciprocal Gyrator Parity](../../graphics/fig_10_hall_gyrator_chiral_circulator.jpg)

---

## 1. Intuitive Visual Walkthrough

When engineers cascade microwave filters, transmission-line segments, transformers, Hall-effect gyrators, and periodic $LC$ metamaterial cells end to end, why do their $2 \times 2$ transmission (ABCD) matrices obey the exact same symplectic group geometry as Hamiltonian mechanics and optical ray tracing?

1. **Symplectic $Sp(2, F) = SL(2, F)$ Group Structure & Rayleigh-Carson Reciprocity (`emergent_abcd_sl2_group_structure`, `emergent_abcd_symplectic_reciprocity_identity`, `emergent_abcd_det_one_iff_reciprocity`)**:  
   An ABCD 2-port chain matrix $T = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$ maps port-2 load observables $(v_2, i_2)$ (with $i_2$ *exiting* port 2 into the next stage) to port-1 input observables $(v_1, i_1)$ (with $i_1$ *entering* port 1):
   $$v_1 = A v_2 + B i_2, \qquad i_1 = C v_2 + D i_2.$$
   Cascading two 2-ports corresponds directly to matrix multiplication $T_1 T_2$ (`emergent_abcd_monoid_and_chain_action`). In 2D voltage-current phase space, the canonical symplectic area 2-form between any two experimental states $\mathcal{A}$ and $\mathcal{B}$ is $\omega\bigl((v_{\mathcal{A}}, i_{\mathcal{A}}), (v_{\mathcal{B}}, i_{\mathcal{B}})\bigr) = v_{\mathcal{A}} i_{\mathcal{B}} - v_{\mathcal{B}} i_{\mathcal{A}}$. Module 46 proves the exact pullback and Rayleigh-Carson cross-work defect identity:
   $$\bigl(v_{1,\mathcal{A}} i_{1,\mathcal{B}} + v_{2,\mathcal{A}} (-i_{2,\mathcal{B}})\bigr) - \bigl(v_{1,\mathcal{B}} i_{1,\mathcal{A}} + v_{2,\mathcal{B}} (-i_{2,\mathcal{A}})\bigr) = (\det T - 1)(v_{2,\mathcal{A}} i_{2,\mathcal{B}} - v_{2,\mathcal{B}} i_{2,\mathcal{A}}).$$
   Consequently, **Rayleigh-Carson 2-port reciprocity holds across all experiments if and only if $\det T = A D - B C = 1$**! Every reciprocal 2-port lives in the Lie group $SL(2, F) = Sp(2, F)$ with explicit symplectic group inverse $T^{-1} = J^{-1} T^\top J = \begin{pmatrix} D & -B \\ -C & A \end{pmatrix}$ and bench-measurable short-circuit ($Y_{12} = Y_{21}$) and open-circuit ($Z_{12} = Z_{21}$) symmetry (`emergent_abcd_open_and_short_circuit_reciprocity`).

2. **Anti-Symplectic Gyrator Parity ($\det = -1$): Two Gyrators Synthesize an Ideal Transformer, While No Reciprocal Cascade Can Ever Build a Gyrator (`emergent_abcd_primitives_symplectic_and_gyrator_antisymplectic`, `emergent_two_gyrators_cascade_to_ideal_transformer`, `emergent_gyrator_impossible_from_reciprocal_cascade`)**:  
   Series impedances $\begin{pmatrix} 1 & Z \\ 0 & 1 \end{pmatrix}$, shunt admittances $\begin{pmatrix} 1 & 0 \\ Y & 1 \end{pmatrix}$, ideal $n:1$ transformers $\begin{pmatrix} n & 0 \\ 0 & 1/n \end{pmatrix}$, and arbitrary $T$- and $\Pi$-sections all satisfy $\det T = +1$. By contrast, a lossless Tellegen / Lorentz-Hall gyrator $G(r) = \begin{pmatrix} 0 & r \\ 1/r & 0 \end{pmatrix}$ ($r \ne 0$) has determinant
   $$\det G(r) = 0 \cdot 0 - r \cdot \frac{1}{r} = -1,$$
   reversing orientation in $(v, i)$ phase space ($\omega_1 = -\omega_2$). Because $\det(T_1 T_2) = (\det T_1)(\det T_2)$, determinant sign acts as a **topological $\mathbb{Z}_2$ parity invariant**:
   - **Double-Gyrator Transformer Synthesis**: Cascading two anti-symplectic gyrators cancels their orientation reversals $(-1)(-1) = +1$ and yields an exact, DC-capable ideal transformer of turns ratio $n = r_1 / r_2$:
     $$G(r_1) G(r_2) = \begin{pmatrix} 0 & r_1 \\ 1/r_1 & 0 \end{pmatrix} \begin{pmatrix} 0 & r_2 \\ 1/r_2 & 0 \end{pmatrix} = \begin{pmatrix} r_1 / r_2 & 0 \\ 0 & r_2 / r_1 \end{pmatrix}, \qquad v_1 i_1 = v_2 i_2.$$
   - **Reciprocal Impossibility Theorem**: Any $N$-stage cascade of reciprocal primitives ($R, L, C$, transformers, $T$/$\Pi$ ladders) has $\det = (+1)^N = +1 \ne -1$, proving topologically that **no passive reciprocal circuit can ever synthesize a gyrator, isolator, or circulator** without breaking time-reversal symmetry (e.g., magnetic bias / Hall effect / active non-reciprocity).

3. **Bloch-Floquet Bragg Cutoff $\omega_c^2 = \frac{4}{L C}$ & Left-Handed CRLH Metamaterial Band Inversion (`emergent_lc_cell_closed_form_and_discriminant` through `emergent_dual_cl_highpass_metamaterial_band_inversion`)**:  
   In real phasor quadrature coordinates $(v_r, i_{\text{im}})$ ($V = v_r$, $I = j i_{\text{im}}$), a symmetric periodic low-pass $LC$ T-cell ($L/2$ — shunt $C$ — $L/2$) is a purely real $SL(2, F)$ matrix $T_{LC}$ with normalized frequency parameter $s = \omega^2 L C$:
   $$A = D = 1 - \frac{s}{2}, \qquad \operatorname{tr}(T_{LC}) = 2 - s, \qquad A^2 - 1 = \frac{s}{4}(s - 4), \qquad Z_{\text{Bloch}}^2 = -\frac{B}{C} = \frac{L}{C}\left(1 - \frac{s}{4}\right).$$
   By the $2 \times 2$ symplectic Cayley-Hamilton theorem $T^2 = \operatorname{tr}(T) T - I$, Bloch eigenvalues solve $\lambda + \lambda^{-1} = \operatorname{tr}(T)$:
   - **Passband ($\omega^2 < \frac{4}{LC} \iff s < 4$)**: $-1 < A < 1$, $A^2 < 1$ (unit-circle propagating waves), and $0 < Z_{\text{Bloch}}^2 < \frac{L}{C}$.
   - **Bragg Cutoff ($\omega^2 = \frac{4}{LC} \iff s = 4$)**: $A = D = -1$, $\operatorname{tr}(T_{LC}) = -2$, $Z_{\text{Bloch}}^2 = 0$, and the 2-cell supercell $T_{LC}^2 = \begin{pmatrix} 1 & 0 \\ -2\omega C & 1 \end{pmatrix}$ forms a non-diagonalizable band-edge Jordan shear block.
   - **Evanescent Bragg Stopband ($\omega^2 > \frac{4}{LC} \iff s > 4$)**: $A < -1$, $\operatorname{tr}(T_{LC}) < -2$, $A^2 - 1 > 0$, $Z_{\text{Bloch}}^2 < 0$ (purely reactive impedance), and real eigenvalues come in reciprocal attenuation pairs $(\lambda, \lambda^{-1})$ with $|\lambda| \ne 1$.
   - **Caloz-Itoh Dual Left-Handed $C$-$L$ Metamaterial**: Swapping inductors and capacitors ($2C$ — shunt $L$ — $2C$) maps $s \mapsto u = 1/s$, inverting the band structure around the dual Bragg cutoff $\omega_{c,\text{LH}}^2 = \frac{1}{4 L C}$ (stopband below $\omega_{c,\text{LH}}$, propagating backward-wave passband above $\omega_{c,\text{LH}}$), with exact cutoff product $\omega_{c,\text{RH}}^2 \cdot \omega_{c,\text{LH}}^2 = \frac{1}{(LC)^2}$.

```mermaid
flowchart TD
    A["2-Port Chain Matrix T = [[A, B], [C, D]] & Associative Cascade Monoid"] --> B["Multiplicative Determinant Homomorphism: det(T1 * T2) = det(T1) * det(T2)"]
    B --> C["Symplectic Pullback & Rayleigh-Carson Cross-Work Defect: (det T - 1) * omega_2"]
    C --> D["Sp(2, F) = SL(2, F) Equivalence: det T = 1 iff Rayleigh-Carson Reciprocity (Z12 = Z21, Y12 = Y21)"]
    B --> E["Z2 Topological Parity: Series/Shunt/Transformer/T/Pi (det = +1) vs. Hall Gyrator (det = -1)"]
    E --> F["G(r1) * G(r2) = Ideal Transformer (n = r1/r2, det = +1) & No-Go Theorem: Cascade(SL2) != Gyrator"]
    D --> G["Periodic LC Quadrature Cell T_LC (s = w^2 L C): A = D = 1 - s/2, Z_B^2 = (L/C)(1 - s/4)"]
    G --> H["Bragg Cutoff w_c^2 = 4/(LC): Passband (s < 4) | Jordan Edge (s = 4) | Evanescent Stopband (s > 4)"]
    G --> I["Dual Left-Handed CL Metamaterial (s -> 1/s): Band Inversion at w_c,LH^2 = 1/(4LC)"]
```

---

## 2. Structures and Definitions

### `ABCDMatrix` (`structure`, Lines `35722–35728`)
```lean
structure ABCDMatrix (F : Type u) where
  A : F
  B : F
  C : F
  D : F
```
- **Mathematical Definition**: $2 \times 2$ transmission matrix $T = \begin{pmatrix} A & B \\ C & D \end{pmatrix} \in M_{2 \times 2}(F)$.
- **Physical & Engineering Role**: Chain representation relating input port $(v_1, i_1)$ to output port $(v_2, i_2)$.

### Core Matrix & Symplectic Operators (`def`s, Lines `35741–35781`)
- **`abcdId`** (Lines `35741–35742`): `def abcdId : ABCDMatrix F := ⟨1, 0, 0, 1⟩` — Direct lossless wire through-connection $I_2 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$.
- **`abcdMul`** (Lines `35745–35749`): `def abcdMul (T1 T2 : ABCDMatrix F) : ABCDMatrix F` — Standard $2 \times 2$ matrix product $T_1 T_2$ implementing series port-to-port 2-port cascading.
- **`abcdDet`** (Lines `35752–35753`): `def abcdDet (T : ABCDMatrix F) : F := T.A * T.D - T.B * T.C` — Symplectic phase-space area Jacobian $\det T = AD - BC$.
- **`abcdTrace`** (Lines `35757–35758`): `def abcdTrace (T : ABCDMatrix F) : F := T.A + T.D` — Matrix trace $\operatorname{tr}(T) = A + D = 2 \cos(k_B a)$ governing Bloch-Floquet dispersion.
- **`abcdSymplecticInv`** (Lines `35762–35763`): `def abcdSymplecticInv (T : ABCDMatrix F) : ABCDMatrix F := ⟨T.D, -T.B, -T.C, T.A⟩` — Symplectic adjugate $J^{-1} T^\top J$, equal to $T^{-1}$ whenever $\det T = 1$.
- **`abcdApplyV`** (Lines `35766–35767`): `def abcdApplyV (T : ABCDMatrix F) (v2 i2 : F) : F := T.A * v2 + T.B * i2` — Induced port-1 voltage $v_1$.
- **`abcdApplyI`** (Lines `35770–35771`): `def abcdApplyI (T : ABCDMatrix F) (v2 i2 : F) : F := T.C * v2 + T.D * i2` — Induced port-1 current $i_1$.
- **`abcdSymplecticForm`** (Lines `35775–35776`): `def abcdSymplecticForm (vA iA vB iB : F) : F := vA * iB - vB * iA` — Canonical bilinear skew 2-form $\omega((v_{\mathcal{A}}, i_{\mathcal{A}}), (v_{\mathcal{B}}, i_{\mathcal{B}}))$ on voltage-current state space.
- **`abcdCascade`** (Lines `35779–35781`): `def abcdCascade : (N : Nat) → (Nat → ABCDMatrix F) → ABCDMatrix F` — Recursive $N$-stage chain product $T_0 T_1 \cdots T_{N-1}$ (empty cascade $= I_2$).

### Circuit 2-Port Primitives & Metamaterial Unit Cells (`def`s, Lines `36089–36302`)
- **`abcdSeries`** (Lines `36089–36090`): `def abcdSeries (Z : F) : ABCDMatrix F := ⟨1, Z, 0, 1⟩` — Series impedance branch $v_1 = v_2 + Z i_2,\; i_1 = i_2$.
- **`abcdShunt`** (Lines `36093–36094`): `def abcdShunt (Y : F) : ABCDMatrix F := ⟨1, 0, Y, 1⟩` — Shunt admittance branch $v_1 = v_2,\; i_1 = Y v_2 + i_2$.
- **`abcdTransformer`** (Lines `36097–36098`): `def abcdTransformer (n : F) : ABCDMatrix F := ⟨n, 0, 0, 1 / n⟩` — Ideal $n:1$ transformer $v_1 = n v_2,\; i_1 = \frac{1}{n} i_2$.
- **`abcdGyrator`** (Lines `36103–36104`): `def abcdGyrator (r : F) : ABCDMatrix F := ⟨0, r, 1 / r, 0⟩` — Lossless Tellegen / Lorentz-Hall gyrator of gyration resistance $r$: $v_1 = r i_2,\; i_1 = \frac{1}{r} v_2$.
- **`abcdTSection`** (Lines `36107–36108`): `def abcdTSection (Z1 Y Z2 : F) : ABCDMatrix F := abcdMul (abcdSeries Z1) (abcdMul (abcdShunt Y) (abcdSeries Z2))` — Three-element `Series Z1 — Shunt Y — Series Z2` T-network.
- **`abcdPiSection`** (Lines `36111–36112`): `def abcdPiSection (Y1 Z Y2 : F) : ABCDMatrix F := abcdMul (abcdShunt Y1) (abcdMul (abcdSeries Z) (abcdShunt Y2))` — Three-element `Shunt Y1 — Series Z — Shunt Y2` $\Pi$-network.
- **`abcdLCCell`** (Lines `36288–36289`): `def abcdLCCell (w L C : F) : ABCDMatrix F := abcdTSection (-((w * L) / 2)) (w * C) (-((w * L) / 2))` — Symmetric right-handed low-pass $LC$ T-cell ($L/2$ — shunt $C$ — $L/2$) in real lossless quadrature basis $(v_r, i_{\text{im}})$.
- **`abcdCLHighPassCell`** (Lines `36296–36297`): `def abcdCLHighPassCell (w L C : F) : ABCDMatrix F := abcdTSection (1 / (2 * (w * C))) (-(1 / (w * L))) (1 / (2 * (w * C)))` — Dual Caloz-Itoh left-handed high-pass $CL$ metamaterial T-cell ($2C$ — shunt $L$ — $2C$) in quadrature basis $(v_r, i_{\text{im}})$.
- **`abcdBlochImpedanceSq`** (Lines `36301–36302`): `def abcdBlochImpedanceSq (T : ABCDMatrix F) : F := -(T.B / T.C)` — Squared characteristic Bloch wave impedance $Z_B^2 = -B / C$ of a symmetric reactive quadrature cell.

---

## 3. Complete Theorem Catalog (50 / 50 Theorems — 100% Coverage)

### Section 46.0: Pure `OrderedField F` Algebraic & Order Helpers

#### 1. `m46_one_ne_zero` (Lines `35516–35517`)
```lean
theorem m46_one_ne_zero : (1 : F) ≠ 0
```
- **LaTeX Statement**: $1 \ne 0$.
- **How It Is Proved**: `ne_of_gt OrderedField.zero_lt_one`.
- **Physical & Engineering Implications**: Separates unit symplectic determinant $\det T = 1$ from degenerate zero-determinant singular 2-ports and rules out $\lambda = 0$ as a Bloch eigenvalue.

#### 2. `m46_one_ne_neg_one` (Lines `35519–35526`)
```lean
theorem m46_one_ne_neg_one : (1 : F) ≠ -1
```
- **LaTeX Statement**: $1 \ne -1$.
- **How It Is Proved**: Assumes $1 = -1$, adds $1$ to get $2 = 1 + 1 = 1 + (-1) = 0$ (`add_neg_cancel`), contradicting `two_ne_zero`.
- **Physical & Engineering Implications**: Separates symplectic reciprocal networks ($\det = +1$) from anti-symplectic gyrators ($\det = -1$) in characteristic zero, powering the single-gyrator impossibility theorem.

#### 3. `m46_neg_one_ne_zero` (Lines `35528–35530`)
```lean
theorem m46_neg_one_ne_zero : (-1 : F) ≠ 0
```
- **LaTeX Statement**: $-1 \ne 0$.
- **How It Is Proved**: Applies `eq_zero_of_neg_eq_zero` and `m46_one_ne_zero`.
- **Physical & Engineering Implications**: Ensures $-1$ is invertible ($1 / (-1) = -1$) at the Bragg band edge $\lambda = -1$.

#### 4. `m46_neg_lt_zero_of_pos` (Lines `35532–35535`)
```lean
theorem m46_neg_lt_zero_of_pos {x : F} (hx : (0 : F) < x) : -x < 0
```
- **LaTeX Statement**: $0 < x \implies -x < 0$.
- **How It Is Proved**: Adds `-x` to both sides of `0 < x` via `OrderedField.add_lt_add_left` and simplifies with `neg_add_cancel`.
- **Physical & Engineering Implications**: Establishes negativity of stopband trace bounds ($-2 < 0$) and reactive squared Bloch impedance ($Z_B^2 < 0$).

#### 5. `m46_two_mul` (Lines `35537–35539`)
```lean
theorem m46_two_mul (a : F) : (2 : F) * a = a + a
```
- **LaTeX Statement**: $2 a = a + a$.
- **How It Is Proved**: Expands `2 = 1 + 1` and rewrites via `add_mul` and `one_mul`.
- **Physical & Engineering Implications**: Doubles shunt admittance $-(2 \omega C)$ in the 2-cell Bragg supercell $T_{LC}^2$.

#### 6. `m46_mul_two` (Lines `35541–35542`)
```lean
theorem m46_mul_two (a : F) : a * (2 : F) = a + a
```
- **LaTeX Statement**: $a \cdot 2 = a + a$.
- **How It Is Proved**: Commutes via `mul_comm` and applies `m46_two_mul`.
- **Physical & Engineering Implications**: Evaluates half-trace $(A + D)/2 = A$ when $A = D$ in symmetric $T$/$\Pi$ unit cells.

#### 7. `m46_two_mul_two` (Lines `35544–35546`)
```lean
theorem m46_two_mul_two : (2 : F) * 2 = 4
```
- **LaTeX Statement**: $2 \cdot 2 = 4$.
- **How It Is Proved**: Rewrites `2 * 2 = 2 + 2` via `m46_two_mul` and closes by `rfl`.
- **Physical & Engineering Implications**: Produces the factor of $4$ in the Bragg cutoff $\omega_c^2 = \frac{4}{L C}$ from the two $L/2$ series half-arms of a symmetric T-cell.

#### 8. `m46_div_self` (Lines `35548–35549`)
```lean
theorem m46_div_self {a : F} (ha : a ≠ 0) : a / a = 1
```
- **LaTeX Statement**: $a \ne 0 \implies \frac{a}{a} = 1$.
- **How It Is Proved**: `rw [div_eq_mul_inv, mul_inv_cancel ha]`.
- **Physical & Engineering Implications**: Cancels frequency $\omega / \omega = 1$ when computing characteristic wave impedance $Z_B^2 = -B/C = \frac{L}{C}(1 - s/4)$.

#### 9. `m46_div_one` (Lines `35551–35554`)
```lean
theorem m46_div_one (a : F) : a / (1 : F) = a
```
- **LaTeX Statement**: $\frac{a}{1} = a$.
- **How It Is Proved**: Rewrites `a = a * 1` and applies `mul_div_cancel_right` with `m46_one_ne_zero`.
- **Physical & Engineering Implications**: Simplifies unit turns ratios in ideal-transformer identities.

#### 10. `m46_div_mul_right` (Lines `35556–35558`)
```lean
theorem m46_div_mul_right (a b c : F) : (a / b) * c = (a * c) / b
```
- **LaTeX Statement**: $\frac{a}{b} \cdot c = \frac{a c}{b}$.
- **How It Is Proved**: Rewrites division as multiplication by `inv b` and commutes `inv b` past `c`.
- **Physical & Engineering Implications**: Combines $\frac{\omega L}{2} \cdot (\omega C) = \frac{\omega^2 L C}{2} = \frac{s}{2}$ in the $LC$ T-cell diagonal entry.

#### 11. `m46_mul_div_assoc` (Lines `35560–35561`)
```lean
theorem m46_mul_div_assoc (a b c : F) : (a * b) / c = a * (b / c)
```
- **LaTeX Statement**: $\frac{a b}{c} = a \cdot \frac{b}{c}$.
- **How It Is Proved**: Reassociates `a * b * inv c` via `div_eq_mul_inv` and `mul_assoc`.
- **Physical & Engineering Implications**: Factors $-\omega L (1 - s/4)$ cleanly out of the $T_{LC}.B$ transfer impedance entry.

#### 12. `m46_inv_ne_zero` (Lines `35563–35567`)
```lean
theorem m46_inv_ne_zero {a : F} (ha : a ≠ 0) : inv a ≠ 0
```
- **LaTeX Statement**: $a \ne 0 \implies a^{-1} \ne 0$.
- **How It Is Proved**: If `inv a = 0`, then `1 = a * inv a = 0`, contradicting `m46_one_ne_zero`.
- **Physical & Engineering Implications**: Preserves non-zeroness of admittances $1 / (\omega L)$ and turns-ratio reciprocals $1 / n$.

#### 13. `m46_div_ne_zero` (Lines `35569–35571`)
```lean
theorem m46_div_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0
```
- **LaTeX Statement**: $a \ne 0 \land b \ne 0 \implies \frac{a}{b} \ne 0$.
- **How It Is Proved**: Combines `mul_ne_zero ha` with `m46_inv_ne_zero hb`.
- **Physical & Engineering Implications**: Guarantees the synthesized double-gyrator transformer ratio $n = r_1 / r_2$ is non-zero whenever $r_1, r_2 \ne 0$.

#### 14. `m46_inv_mul` (Lines `35573–35581`)
```lean
theorem m46_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b
```
- **LaTeX Statement**: $a \ne 0 \land b \ne 0 \implies (a b)^{-1} = a^{-1} b^{-1}$.
- **How It Is Proved**: Cancels `a * b ≠ 0` on the right, regrouping `(inv a * inv b) * (a * b) = (inv a * a) * (inv b * b) = 1` via `mul_mul_mul_comm`.
- **Physical & Engineering Implications**: Multiplicative inversion law underlying fraction multiplication in cascaded impedance/admittance products.

#### 15. `m46_div_mul_div` (Lines `35583–35587`)
```lean
theorem m46_div_mul_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d)
```
- **LaTeX Statement**: $b \ne 0 \land d \ne 0 \implies \frac{a}{b} \cdot \frac{c}{d} = \frac{a c}{b d}$.
- **How It Is Proved**: Expands divisions via `div_eq_mul_inv`, applies `m46_inv_mul`, and permutes factors with `mul_mul_mul_comm`.
- **Physical & Engineering Implications**: Multiplies $(r_1 / r_2)(r_2 / r_1) = 1$ in double-gyrator instantaneous power invariance and $(4/(LC)) \cdot (1/(4LC)) = 1/(LC)^2$ in metamaterial cutoff duality.

#### 16. `m46_one_div_div` (Lines `35589–35593`)
```lean
theorem m46_one_div_div {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (1 : F) / (a / b) = b / a
```
- **LaTeX Statement**: $a \ne 0 \land b \ne 0 \implies \frac{1}{a / b} = \frac{b}{a}$.
- **How It Is Proved**: Multiplies both sides on the right by `a / b ≠ 0` (`m46_div_ne_zero`) and simplifies `(b / a) * (a / b) = 1`.
- **Physical & Engineering Implications**: Converts the transformer $D$-entry $\frac{1}{r_1 / r_2}$ into $\frac{r_2}{r_1}$ and simplifies $\frac{1/(\omega C)}{1/(\omega L)} = \frac{L}{C}$ in the left-handed $CL$ cell.

#### 17. `m46_neg_div` (Lines `35595–35596`)
```lean
theorem m46_neg_div (a b : F) : (-a) / b = -(a / b)
```
- **LaTeX Statement**: $\frac{-a}{b} = -\frac{a}{b}$.
- **How It Is Proved**: `rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]`.
- **Physical & Engineering Implications**: Pulls minus signs out of inductive reactance ratios in Bloch impedance $Z_B^2 = -B / C$.

#### 18. `m46_div_neg` (Lines `35598–35601`)
```lean
theorem m46_div_neg {a b : F} (hb : b ≠ 0) : a / (-b) = -(a / b)
```
- **LaTeX Statement**: $b \ne 0 \implies \frac{a}{-b} = -\frac{a}{b}$.
- **How It Is Proved**: Cancels `-b ≠ 0` on the right using `div_mul_cancel` and `neg_mul_neg`.
- **Physical & Engineering Implications**: Evaluates $-B / C$ when $C = -1/(\omega L)$ is negative (inductive shunt admittance in the high-pass $CL$ metamaterial).

#### 19. `m46_add_div` (Lines `35603–35604`)
```lean
theorem m46_add_div (a b c : F) : (a + b) / c = a / c + b / c
```
- **LaTeX Statement**: $\frac{a + b}{c} = \frac{a}{c} + \frac{b}{c}$.
- **How It Is Proved**: `rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]`.
- **Physical & Engineering Implications**: Sums two series half-capacitors $\frac{1}{2 \omega C} + \frac{1}{2 \omega C} = \frac{1}{\omega C}$ in the $CL$ T-section.

#### 20. `m46_sub_div` (Lines `35606–35607`)
```lean
theorem m46_sub_div (a b c : F) : (a - b) / c = a / c - b / c
```
- **LaTeX Statement**: $\frac{a - b}{c} = \frac{a}{c} - \frac{b}{c}$.
- **How It Is Proved**: `rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]`.
- **Physical & Engineering Implications**: Rewrites $1 - \frac{s}{4} = \frac{4 - s}{4}$ to determine the sign of $Z_{\text{Bloch}}^2$ across passband and stopband.

#### 21. `m46_half_add_half` (Lines `35609–35610`)
```lean
theorem m46_half_add_half (a : F) : a / 2 + a / 2 = a
```
- **LaTeX Statement**: $\frac{a}{2} + \frac{a}{2} = a$.
- **How It Is Proved**: Combines via `m46_add_div`, `m46_mul_two`, and `mul_div_cancel_right a two_ne_zero`.
- **Physical & Engineering Implications**: Sums the two symmetric $L/2$ inductive half-arms and combines $(1 - s/2) + (1 - s/2) = 2 - s$ in $\operatorname{tr}(T_{LC})$.

#### 22. `m46_four_div_two` (Lines `35612–35613`)
```lean
theorem m46_four_div_two : (4 : F) / 2 = 2
```
- **LaTeX Statement**: $\frac{4}{2} = 2$.
- **How It Is Proved**: Rewrites `4 = 2 * 2` (`m46_two_mul_two`) and cancels `2 ≠ 0`.
- **Physical & Engineering Implications**: Evaluates $A = 1 - \frac{s}{2}$ at the Bragg cutoff $s = 4$ to $1 - 2 = -1$.

#### 23. `m46_one_sub_two` (Lines `35615–35619`)
```lean
theorem m46_one_sub_two : (1 : F) - 2 = -1
```
- **LaTeX Statement**: $1 - 2 = -1$.
- **How It Is Proved**: Cancels `+ 2` on the right via `add_right_cancel` and simplifies `(-1) + (1 + 1) = 1`.
- **Physical & Engineering Implications**: Gives the $\pi$-phase-shift transfer entry $A = D = -1$ at the Bragg resonance $s = 4$.

#### 24. `m46_two_sub_four` (Lines `35621–35628`)
```lean
theorem m46_two_sub_four : (2 : F) - 4 = -2
```
- **LaTeX Statement**: $2 - 4 = -2$.
- **How It Is Proved**: Cancels `+ 4` via `add_right_cancel` using `(-2 + 2) + 2 = 2`.
- **Physical & Engineering Implications**: Evaluates the critical Bragg band-edge trace $\operatorname{tr}(T_{LC}) = 2 - 4 = -2$.

#### 25. `m46_sub_sub_self` (Lines `35630–35631`)
```lean
theorem m46_sub_sub_self (a b : F) : a - (a - b) = b
```
- **LaTeX Statement**: $a - (a - b) = b$.
- **How It Is Proved**: Rewrites via `sub_eq_add_neg`, `neg_sub`, and `sub_add_cancel`.
- **Physical & Engineering Implications**: Shows $1 - T_{LC}.A = 1 - (1 - s/2) = s/2 > 0$, proving $T_{LC}.A < 1$ in the passband.

#### 26. `m46_add_sub_add_left` (Lines `35633–35637`)
```lean
theorem m46_add_sub_add_left (x u1 u2 : F) : (x + u1) - (x + u2) = u1 - u2
```
- **LaTeX Statement**: $(x + u_1) - (x + u_2) = u_1 - u_2$.
- **How It Is Proved**: Regroups via `sub_add_sub_comm` and `sub_self x`.
- **Physical & Engineering Implications**: Cancels common diagonal cubic terms $(A_1 C_1)(A_2 B_2)$ when expanding $\det(T_1 T_2)$.

#### 27. `m46_add_sub_add_right` (Lines `35639–35641`)
```lean
theorem m46_add_sub_add_right (v1 v2 y : F) : (v1 + y) - (v2 + y) = v1 - v2
```
- **LaTeX Statement**: $(v_1 + y) - (v_2 + y) = v_1 - v_2$.
- **How It Is Proved**: Commutes `+ y` and invokes `m46_add_sub_add_left`.
- **Physical & Engineering Implications**: Cancels the second pair of common terms $(B_1 D_1)(C_2 D_2)$ in the $2 \times 2$ determinant homomorphism proof.

#### 28. `m46_two_sub_sq_sub_four` (Lines `35643–35659`)
```lean
theorem m46_two_sub_sq_sub_four (u : F) : (2 - u) * (2 - u) - 4 = u * (u - 4)
```
- **LaTeX Statement**: $(2 - u)^2 - 4 = u(u - 4)$.
- **How It Is Proved**: Expands $(2 - u)(2 - u) = u^2 + 4 - 4u$ using `m46_two_mul_two`, cancels $+4 - 4$, and factors $u(u - 4)$.
- **Physical & Engineering Implications**: Exact polynomial factorization of the Bloch-Floquet trace discriminant $\operatorname{tr}(T)^2 - 4 = s(s - 4)$, pinpointing $s = 0$ (DC) and $s = 4$ (Bragg cutoff) as the two band edges.

#### 29. `m46_one_sub_half_discriminant` (Lines `35661–35672`)
```lean
theorem m46_one_sub_half_discriminant (u : F) :
    sq (1 - u / 2) - 1 = (u / 4) * (u - 4)
```
- **LaTeX Statement**: $\left(1 - \frac{u}{2}\right)^2 - 1 = \frac{u}{4}(u - 4)$.
- **How It Is Proved**: Multiplies both sides by `4 ≠ 0`, rewrites `4 * (1 - u/2)^2 = (2 - u)^2`, and applies `m46_two_sub_sq_sub_four`.
- **Physical & Engineering Implications**: Factors the half-trace discriminant $A^2 - 1 = -\sin^2(k_B a) = \frac{s}{4}(s - 4)$ for both the low-pass $LC$ cell ($u = s$) and the dual high-pass $CL$ cell ($u = 1/s$).

#### 30. `m46_lt_of_mul_pos_right` (Lines `35674–35680`)
```lean
theorem m46_lt_of_mul_pos_right {a b c : F} (h : a * c < b * c) (hc : (0 : F) < c) :
    a < b
```
- **LaTeX Statement**: $a c < b c \land 0 < c \implies a < b$.
- **How It Is Proved**: Multiplies on the right by `inv c > 0` (`inv_pos hc`) and simplifies with `mul_div_cancel_right`.
- **Physical & Engineering Implications**: Order-cancellation helper for frequency cutoff inequalities involving $L C > 0$ and $4 L C > 0$.

#### 31. `m46_lt_div_iff_of_pos` (Lines `35682–35693`)
```lean
theorem m46_lt_div_iff_of_pos {a b c : F} (hc : (0 : F) < c) :
    a < b / c ↔ a * c < b
```
- **LaTeX Statement**: For $c > 0$, $a < \frac{b}{c} \iff a c < b$.
- **How It Is Proved**: Forward direction multiplies by `c > 0` (`mul_lt_mul_of_pos_right`); converse cancels `c > 0` via `m46_lt_of_mul_pos_right`.
- **Physical & Engineering Implications**: Translates the physical passband condition $\omega^2 < \frac{4}{L C}$ directly into the dimensionless condition $s = \omega^2 L C < 4$.

#### 32. `m46_div_lt_iff_of_pos` (Lines `35695–35706`)
```lean
theorem m46_div_lt_iff_of_pos {a b c : F} (hc : (0 : F) < c) :
    a / c < b ↔ a < b * c
```
- **LaTeX Statement**: For $c > 0$, $\frac{a}{c} < b \iff a < b c$.
- **How It Is Proved**: Symmetric multiplication/cancellation by `c > 0` using `div_mul_cancel` and `m46_lt_of_mul_pos_right`.
- **Physical & Engineering Implications**: Translates the physical stopband condition $\frac{4}{L C} < \omega^2$ into $4 < s$ (and left-handed passband $\frac{1}{4LC} < \omega^2$ into $u = 1/s < 4$).

#### 33. `m46_mul_neg_of_pos_of_neg` (Lines `35708–35714`)
```lean
theorem m46_mul_neg_of_pos_of_neg {a b : F} (ha : (0 : F) < a) (hb : b < 0) :
    a * b < 0
```
- **LaTeX Statement**: $0 < a \land b < 0 \implies a b < 0$.
- **How It Is Proved**: Multiplies $a > 0$ by $-b > 0$ (`neg_pos_of_neg hb`) and negates via `m46_neg_lt_zero_of_pos`.
- **Physical & Engineering Implications**: Proves $Z_{\text{Bloch}}^2 = \frac{L}{C} \cdot \frac{4 - s}{4} < 0$ in the Bragg stopband ($s > 4$), demonstrating that characteristic wave impedance becomes purely imaginary/reactive so zero real power can propagate.

---

### Section 46.1: ABCD 2-Port Transfer Matrix Algebra & Symplectic `SL(2, F)` Reciprocity

#### 34. `m46_abcd_ext` (Lines `35729–35738`)
```lean
theorem m46_abcd_ext {T1 T2 : ABCDMatrix F}
    (hA : T1.A = T2.A) (hB : T1.B = T2.B) (hC : T1.C = T2.C) (hD : T1.D = T2.D) :
    T1 = T2
```
- **LaTeX Statement**: $(A_1 = A_2 \land B_1 = B_2 \land C_1 = C_2 \land D_1 = D_2) \implies T_1 = T_2$.
- **How It Is Proved**: Destructs `T1`, `T2`, and the four entry equalities by `cases`, closing by `rfl` (even omitting `[OrderedField F]`).
- **Physical & Engineering Implications**: Componentwise extensionality principle used in every $2 \times 2$ matrix identity proof (monoid laws, group inverses, double-gyrator synthesis, Jordan supercell, and Cayley-Hamilton).

#### 35. `emergent_abcd_monoid_and_chain_action` — **Theorem 46.1** (Lines `35787–35861`)
```lean
theorem emergent_abcd_monoid_and_chain_action (T T1 T2 T3 : ABCDMatrix F) (v3 i3 : F) :
    abcdMul abcdId T = T ∧
    abcdMul T abcdId = T ∧
    abcdMul (abcdMul T1 T2) T3 = abcdMul T1 (abcdMul T2 T3) ∧
    (abcdApplyV T1 (abcdApplyV T2 v3 i3) (abcdApplyI T2 v3 i3) =
      abcdApplyV (abcdMul T1 T2) v3 i3) ∧
    (abcdApplyI T1 (abcdApplyV T2 v3 i3) (abcdApplyI T2 v3 i3) =
      abcdApplyI (abcdMul T1 T2) v3 i3)
```
- **LaTeX Statement**:
  $$I_2 T = T I_2 = T, \qquad (T_1 T_2) T_3 = T_1 (T_2 T_3), \qquad T_1 \bigl(T_2 (v_3, i_3)^\top\bigr) = (T_1 T_2)(v_3, i_3)^\top.$$
- **How It Is Proved**: Componentwise verification via `m46_abcd_ext`, ring distributivity (`add_mul`, `mul_add`), associativity (`mul_assoc`), and `add_add_add_comm`.
- **Physical & Engineering Implications**: Validates why ABCD matrices are the universal workhorse of RF/microwave cascade analysis: chaining two 2-ports by tying port 2 of stage 1 to port 1 of stage 2 ($v_{\text{mid}}, i_{\text{mid}}$) acts faithfully as matrix multiplication $T_1 T_2$.

#### 36. `abcdDet_mul` — **Theorem 46.2** (Lines `35865–35899`)
```lean
theorem abcdDet_mul (T1 T2 : ABCDMatrix F) :
    abcdDet (abcdMul T1 T2) = abcdDet T1 * abcdDet T2
```
- **LaTeX Statement**: $\det(T_1 T_2) = (\det T_1)(\det T_2)$.
- **How It Is Proved**: Expands $(A_1 A_2 + B_1 C_2)(C_1 B_2 + D_1 D_2) - (A_1 B_2 + B_1 D_2)(C_1 A_2 + D_1 C_2)$, cancels the two shared outer products $(A_1 C_1)(A_2 B_2)$ and $(B_1 D_1)(C_2 D_2)$ via `m46_add_sub_add_left` and `m46_add_sub_add_right`, and factors $(A_1 D_1 - B_1 C_1)(A_2 D_2 - B_2 C_2)$.
- **Physical & Engineering Implications**: Proves that symplectic area scaling is a multiplicative homomorphism across cascaded 2-ports — the algebraic engine behind both $SL(2, F)$ closure and gyrator $\mathbb{Z}_2$ parity conservation.

#### 37. `emergent_abcd_sl2_group_structure` — **Theorem 46.3** (Lines `35906–35950`)
```lean
theorem emergent_abcd_sl2_group_structure (T T1 T2 : ABCDMatrix F) :
    abcdDet (abcdId (F := F)) = 1 ∧
    (abcdDet T1 = 1 → abcdDet T2 = 1 → abcdDet (abcdMul T1 T2) = 1) ∧
    (abcdDet T = 1 →
      abcdDet (abcdSymplecticInv T) = 1 ∧
      abcdMul T (abcdSymplecticInv T) = abcdId ∧
      abcdMul (abcdSymplecticInv T) T = abcdId)
```
- **LaTeX Statement**: $\det I_2 = 1$; $\det T_1 = 1 \land \det T_2 = 1 \implies \det(T_1 T_2) = 1$; and $\det T = 1 \implies \det(T^{-1}) = 1 \land T T^{-1} = T^{-1} T = I_2$ for $T^{-1} = \begin{pmatrix} D & -B \\ -C & A \end{pmatrix}$.
- **How It Is Proved**: Evaluates $\det I_2 = 1 \cdot 1 - 0 \cdot 0 = 1$, uses `abcdDet_mul` for closure, computes $\det(J^{-1} T^\top J) = DA - (-B)(-C) = AD - BC = 1$, and verifies $T T^{-1} = T^{-1} T = I_2$ entry-by-entry via `m46_abcd_ext`.
- **Physical & Engineering Implications**: Establishes that reciprocal 2-ports form the non-abelian group $SL(2, F)$, enabling exact de-embedding of test fixtures ($T_{\text{DUT}} = T_{\text{left}}^{-1} T_{\text{meas}} T_{\text{right}}^{-1}$) in Vector Network Analyzer (VNA) calibration without division!

#### 38. `emergent_abcd_cascade_sl2_closure` — **Theorem 46.4** (Lines `35956–35965`)
```lean
theorem emergent_abcd_cascade_sl2_closure (N : Nat) (stage : Nat → ABCDMatrix F)
    (h_stages : ∀ k : Nat, k < N → abcdDet (stage k) = 1) :
    abcdDet (abcdCascade N stage) = 1
```
- **LaTeX Statement**: $\bigl(\forall k < N,\; \det T_k = 1\bigr) \implies \det(T_0 T_1 \cdots T_{N-1}) = 1$.
- **How It Is Proved**: Induction on `N` using $\det I_2 = 1$ at $N = 0$ and `abcdDet_mul` + `mul_one` at $N = k + 1$.
- **Physical & Engineering Implications**: Guarantees that any multi-stage ladder filter, stepped-impedance transformer, or arbitrary cascade of $N$ reciprocal 2-ports remains strictly reciprocal ($\det = 1$).

#### 39. `emergent_abcd_cascade_det_one` (Lines `35968–35971`)
```lean
theorem emergent_abcd_cascade_det_one (N : Nat) (stage : Nat → ABCDMatrix F)
    (h_stages : ∀ k : Nat, abcdDet (stage k) = 1) :
    abcdDet (abcdCascade N stage) = 1
```
- **LaTeX Statement**: $\bigl(\forall k \in \mathbb{N},\; \det T_k = 1\bigr) \implies \det(\operatorname{abcdCascade}(N, T)) = 1$.
- **How It Is Proved**: Immediate specialization of `emergent_abcd_cascade_sl2_closure` ignoring the `k < N` bound.
- **Physical & Engineering Implications**: Convenient ergonomics for infinite periodic Bloch-Floquet lattices where every unit cell $k \in \mathbb{N}$ has $\det T_k = 1$.

#### 40. `emergent_abcd_symplectic_reciprocity_identity` — **Theorem 46.5** (Lines `35983–36028`)
```lean
theorem emergent_abcd_symplectic_reciprocity_identity
    (T : ABCDMatrix F) (v2_A i2_A v2_B i2_B : F) :
    let v1_A := abcdApplyV T v2_A i2_A
    let i1_A := abcdApplyI T v2_A i2_A
    let v1_B := abcdApplyV T v2_B i2_B
    let i1_B := abcdApplyI T v2_B i2_B
    (abcdSymplecticForm v1_A i1_A v1_B i1_B =
      abcdDet T * abcdSymplecticForm v2_A i2_A v2_B i2_B) ∧
    ((v1_A * i1_B - v2_A * i2_B) - (v1_B * i1_A - v2_B * i2_A) =
      (abcdDet T - 1) * (v2_A * i2_B - v2_B * i2_A)) ∧
    ((v1_A * i1_B + v2_A * (-i2_B)) - (v1_B * i1_A + v2_B * (-i2_A)) =
      (abcdDet T - 1) * (v2_A * i2_B - v2_B * i2_A))
```
- **LaTeX Statement**:
  $$\omega\bigl((v_{1,\mathcal{A}}, i_{1,\mathcal{A}}), (v_{1,\mathcal{B}}, i_{1,\mathcal{B}})\bigr) = (\det T)\,\omega\bigl((v_{2,\mathcal{A}}, i_{2,\mathcal{A}}), (v_{2,\mathcal{B}}, i_{2,\mathcal{B}})\bigr),$$
  $$\bigl(v_{1,\mathcal{A}} i_{1,\mathcal{B}} + v_{2,\mathcal{A}}(-i_{2,\mathcal{B}})\bigr) - \bigl(v_{1,\mathcal{B}} i_{1,\mathcal{A}} + v_{2,\mathcal{B}}(-i_{2,\mathcal{A}})\bigr) = (\det T - 1)(v_{2,\mathcal{A}} i_{2,\mathcal{B}} - v_{2,\mathcal{B}} i_{2,\mathcal{A}}).$$
- **How It Is Proved**: Packages the two port-2 states as columns of $M = \begin{pmatrix} v_{2,\mathcal{A}} & v_{2,\mathcal{B}} \\ i_{2,\mathcal{A}} & i_{2,\mathcal{B}} \end{pmatrix}$ so $T M = \begin{pmatrix} v_{1,\mathcal{A}} & v_{1,\mathcal{B}} \\ i_{1,\mathcal{A}} & i_{1,\mathcal{B}} \end{pmatrix}$ and $\det M = \omega_2$, $\det(T M) = \omega_1$! Applying `abcdDet_mul T M` yields $\omega_1 = (\det T)\,\omega_2$ in a single line, and rearranging $\omega_1 - \omega_2 = (\det T - 1)\omega_2$ gives both forms of the Rayleigh-Carson reciprocity defect.
- **Physical & Engineering Implications**: Gives an exact quantitative measure of non-reciprocity $(\det T - 1)\omega_2$ valid for *any* 2-port (reciprocal, gyrator, unilateral active amplifier, or attenuator).

#### 41. `emergent_abcd_det_one_iff_reciprocity` — **Theorem 46.6** (Lines `36036–36054`)
```lean
theorem emergent_abcd_det_one_iff_reciprocity (T : ABCDMatrix F) :
    abcdDet T = 1 ↔
      (∀ v2_A i2_A v2_B i2_B : F,
        abcdApplyV T v2_A i2_A * abcdApplyI T v2_B i2_B + v2_A * (-i2_B) =
        abcdApplyV T v2_B i2_B * abcdApplyI T v2_A i2_A + v2_B * (-i2_A))
```
- **LaTeX Statement**: $\det T = 1 \iff \forall (v_{2,\mathcal{A}}, i_{2,\mathcal{A}}), (v_{2,\mathcal{B}}, i_{2,\mathcal{B}}),\; v_{1,\mathcal{A}} i_{1,\mathcal{B}} + v_{2,\mathcal{A}}(-i_{2,\mathcal{B}}) = v_{1,\mathcal{B}} i_{1,\mathcal{A}} + v_{2,\mathcal{B}}(-i_{2,\mathcal{A}})$.
- **How It Is Proved**: `→` substitutes `abcdDet T = 1` into Theorem 46.5 so $(\det T - 1) = 0$; `←` evaluates the universal reciprocity hypothesis on the canonical basis probe $(v_{2,\mathcal{A}}, i_{2,\mathcal{A}}) = (1, 0)$ (open-circuit) and $(v_{2,\mathcal{B}}, i_{2,\mathcal{B}}) = (0, 1)$ (short-circuit), where $\omega_2 = 1 \cdot 1 - 0 \cdot 0 = 1$, forcing $\det T - 1 = 0$.
- **Physical & Engineering Implications**: Proves the deep physical equivalence **Reciprocity $\equiv$ Symplecticity ($Sp(2, F) = SL(2, F)$)**: Lorentz/Rayleigh-Carson electromagnetic reciprocity in 2-port circuits is literally Liouville phase-space area conservation.

#### 42. `emergent_abcd_open_and_short_circuit_reciprocity` — **Theorem 46.7** (Lines `36065–36084`)
```lean
theorem emergent_abcd_open_and_short_circuit_reciprocity
    (T : ABCDMatrix F) (h_det : abcdDet T = 1)
    (v2_A i2_A v2_B i2_B : F) :
    let v1_A := abcdApplyV T v2_A i2_A
    let i1_A := abcdApplyI T v2_A i2_A
    let v1_B := abcdApplyV T v2_B i2_B
    let i1_B := abcdApplyI T v2_B i2_B
    (v2_A = 0 → v1_B = 0 → v1_A * i1_B = v2_B * (-i2_A)) ∧
    (i2_A = 0 → i1_B = 0 → v2_A * (-i2_B) = v1_B * i1_A)
```
- **LaTeX Statement**: Whenever $\det T = 1$:
  1. Short-circuit transfer admittance symmetry ($v_{2,\mathcal{A}} = 0,\; v_{1,\mathcal{B}} = 0$): $v_{1,\mathcal{A}} i_{1,\mathcal{B}} = v_{2,\mathcal{B}}(-i_{2,\mathcal{A}})$ ($Y_{12} = Y_{21}$).
  2. Open-circuit transfer impedance symmetry ($i_{2,\mathcal{A}} = 0,\; i_{1,\mathcal{B}} = 0$): $v_{2,\mathcal{A}}(-i_{2,\mathcal{B}}) = v_{1,\mathcal{B}} i_{1,\mathcal{A}}$ ($Z_{12} = Z_{21}$).
- **How It Is Proved**: Specializes Theorem 46.6 and zeros out the clamped voltage or open-circuit current products.
- **Physical & Engineering Implications**: Connects $\det T = 1$ directly to standard laboratory bench measurements of mutual transadmittance $Y_{12} = Y_{21}$ and mutual transimpedance $Z_{12} = Z_{21}$ (e.g., antenna transmit/receive reciprocity).

---

### Section 46.2: Double-Gyrator Synthesis of an Ideal Transformer & $T$ / $\Pi$ Symplectic Cells

#### 43. `emergent_abcd_primitives_symplectic_and_gyrator_antisymplectic` — **Theorem 46.8** (Lines `36118–36150`)
```lean
theorem emergent_abcd_primitives_symplectic_and_gyrator_antisymplectic
    (Z Y n r : F) (hn : n ≠ 0) (hr : r ≠ 0) :
    abcdDet (abcdSeries Z) = 1 ∧
    abcdDet (abcdShunt Y) = 1 ∧
    abcdDet (abcdTransformer n) = 1 ∧
    abcdDet (abcdGyrator r) = -1 ∧
    (∀ v2_A i2_A v2_B i2_B : F,
      abcdSymplecticForm (abcdApplyV (abcdGyrator r) v2_A i2_A)
                         (abcdApplyI (abcdGyrator r) v2_A i2_A)
                         (abcdApplyV (abcdGyrator r) v2_B i2_B)
                         (abcdApplyI (abcdGyrator r) v2_B i2_B) =
        -(abcdSymplecticForm v2_A i2_A v2_B i2_B))
```
- **LaTeX Statement**: For any $Z, Y \in F$ and $n \ne 0$, $r \ne 0$:
  $$\det(\text{Series } Z) = 1, \quad \det(\text{Shunt } Y) = 1, \quad \det(\text{Transformer } n) = 1, \quad \det(\text{Gyrator } r) = -1,$$
  and $\omega\bigl(G(r)(v_{2,\mathcal{A}}, i_{2,\mathcal{A}}),\, G(r)(v_{2,\mathcal{B}}, i_{2,\mathcal{B}})\bigr) = -\omega\bigl((v_{2,\mathcal{A}}, i_{2,\mathcal{A}}), (v_{2,\mathcal{B}}, i_{2,\mathcal{B}})\bigr)$.
- **How It Is Proved**: Direct determinant computation using `mul_div_cancel_left 1 hn` and `mul_div_cancel_left 1 hr`, followed by substituting $\det G(r) = -1$ into Theorem 46.5's symplectic pullback.
- **Physical & Engineering Implications**: Classifies all fundamental 2-port circuit primitives into orientation-preserving symplectic maps ($\det = +1$) versus orientation-reversing anti-symplectic maps ($\det = -1$, Tellegen/Hall gyrators).

#### 44. `emergent_two_gyrators_cascade_to_ideal_transformer` — **Theorem 46.9** (Lines `36160–36201`)
```lean
theorem emergent_two_gyrators_cascade_to_ideal_transformer
    {r1 r2 : F} (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (v2 i2 : F) :
    abcdMul (abcdGyrator r1) (abcdGyrator r2) = abcdTransformer (r1 / r2) ∧
    abcdDet (abcdMul (abcdGyrator r1) (abcdGyrator r2)) = 1 ∧
    abcdApplyV (abcdMul (abcdGyrator r1) (abcdGyrator r2)) v2 i2 = (r1 / r2) * v2 ∧
    abcdApplyI (abcdMul (abcdGyrator r1) (abcdGyrator r2)) v2 i2 = (r2 / r1) * i2 ∧
    (abcdApplyV (abcdMul (abcdGyrator r1) (abcdGyrator r2)) v2 i2 *
      abcdApplyI (abcdMul (abcdGyrator r1) (abcdGyrator r2)) v2 i2 = v2 * i2)
```
- **LaTeX Statement**: For $r_1 \ne 0$, $r_2 \ne 0$:
  $$G(r_1) G(r_2) = \text{Transformer}(r_1 / r_2), \quad \det\bigl(G(r_1) G(r_2)\bigr) = 1, \quad v_1 = \frac{r_1}{r_2} v_2, \quad i_1 = \frac{r_2}{r_1} i_2, \quad v_1 i_1 = v_2 i_2.$$
- **How It Is Proved**: Multiplies the two off-diagonal gyrator matrices via `m46_abcd_ext` and `m46_one_div_div hr1 hr2`, invokes Theorem 46.8 for $\det = 1$, and cancels $(r_1 / r_2)(r_2 / r_1) = 1$ via `m46_div_mul_div` and `m46_div_self` for instantaneous power conservation $v_1 i_1 = v_2 i_2$.
- **Physical & Engineering Implications**: Formalizes Tellegen's famous synthesis insight: while a magnetic-core transformer fails at DC ($\omega = 0$), cascading two active/Hall gyrators (or piezoelectric-magnetostrictive multiferroic gyrators) synthesizes a true **DC-to-RF lossless ideal transformer** whose turns ratio $r_1 / r_2$ is electronically tunable!

#### 45. `emergent_gyrator_impossible_from_reciprocal_cascade` — **Theorem 46.10** (Lines `36208–36218`)
```lean
theorem emergent_gyrator_impossible_from_reciprocal_cascade
    (N : Nat) (stage : Nat → ABCDMatrix F) {r : F} (hr : r ≠ 0)
    (h_recip : ∀ k : Nat, k < N → abcdDet (stage k) = 1) :
    abcdCascade N stage ≠ abcdGyrator r
```
- **LaTeX Statement**: For any $N \in \mathbb{N}$, $r \ne 0$, and stages with $\det T_k = 1$ ($\forall k < N$):
  $$T_0 T_1 \cdots T_{N-1} \ne G(r).$$
- **How It Is Proved**: Assumes equality, applies Theorem 46.4 ($\det(\text{cascade}) = 1$) and Theorem 46.8 ($\det G(r) = -1$) to derive $1 = -1$, and refutes via `m46_one_ne_neg_one`.
- **Physical & Engineering Implications**: Topological no-go theorem of network synthesis (Tellegen 1948): gyrators are genuinely independent 5th linear passive circuit elements (alongside $R, L, C,$ and ideal transformers) that can never be built from any finite reciprocal ladder or cascade.

#### 46. `emergent_abcd_t_and_pi_section_symplectic` — **Theorem 46.11** (Lines `36224–36279`)
```lean
theorem emergent_abcd_t_and_pi_section_symplectic (Z1 Y Z2 Y1 Z Y2 : F) :
    abcdTSection Z1 Y Z2 = ⟨1 + Z1 * Y, Z1 + Z2 + (Z1 * Y) * Z2, Y, 1 + Y * Z2⟩ ∧
    abcdDet (abcdTSection Z1 Y Z2) = 1 ∧
    (Z1 = Z2 → (abcdTSection Z1 Y Z2).A = (abcdTSection Z1 Y Z2).D) ∧
    abcdPiSection Y1 Z Y2 = ⟨1 + Z * Y2, Z, Y1 + Y2 + (Y1 * Z) * Y2, 1 + Y1 * Z⟩ ∧
    abcdDet (abcdPiSection Y1 Z Y2) = 1 ∧
    (Y1 = Y2 → (abcdPiSection Y1 Z Y2).A = (abcdPiSection Y1 Z Y2).D)
```
- **LaTeX Statement**:
  $$T_{\text{T}}(Z_1, Y, Z_2) = \begin{pmatrix} 1 + Z_1 Y & Z_1 + Z_2 + Z_1 Y Z_2 \\ Y & 1 + Y Z_2 \end{pmatrix}, \quad \det T_{\text{T}} = 1, \quad (Z_1 = Z_2 \implies A = D),$$
  $$T_{\Pi}(Y_1, Z, Y_2) = \begin{pmatrix} 1 + Z Y_2 & Z \\ Y_1 + Y_2 + Y_1 Z Y_2 & 1 + Y_1 Z \end{pmatrix}, \quad \det T_{\Pi} = 1, \quad (Y_1 = Y_2 \implies A = D).$$
- **How It Is Proved**: Expands the 3-matrix products via `m46_abcd_ext`; proves $\det = 1 \cdot 1 \cdot 1 = 1$ without brute-force polynomial expansion by applying `abcdDet_mul` twice to Theorem 46.8's unit determinants; and proves structural port symmetry $A = D$ by `mul_comm`.
- **Physical & Engineering Implications**: Closed-form filter-design tables for all $T$- and $\Pi$-section impedance matchers, attenuators, and periodic ladder unit cells, automatically certifying $SL(2, F)$ reciprocity and $A = D$ port symmetry.

---

### Section 46.3: Periodic LC Ladder Bloch-Floquet Band Structure & Bragg Cutoff (`ω_c² = 4 / (L C)`)

#### 47. `emergent_lc_cell_closed_form_and_discriminant` — **Theorem 46.12** (Lines `36316–36403`)
```lean
theorem emergent_lc_cell_closed_form_and_discriminant (w L C : F) :
    let s := sq w * L * C
    let T_LC := abcdLCCell w L C
    abcdDet T_LC = 1 ∧
    T_LC.A = 1 - s / 2 ∧
    T_LC.D = 1 - s / 2 ∧
    abcdTrace T_LC = 2 - s ∧
    (T_LC.A + T_LC.D) / 2 = 1 - s / 2 ∧
    T_LC.B = -(w * L) * (1 - s / 4) ∧
    T_LC.C = w * C ∧
    sq ((T_LC.A + T_LC.D) / 2) - 1 = (s / 4) * (s - 4) ∧
    sq T_LC.A - 1 = (s / 4) * (s - 4) ∧
    1 - sq T_LC.A = (s / 4) * (4 - s) ∧
    (w ≠ 0 → C ≠ 0 →
      abcdBlochImpedanceSq T_LC = (L / C) * (1 - s / 4) ∧
      abcdBlochImpedanceSq T_LC = L / C - sq (w * L) / 4)
```
- **LaTeX Statement**: For $s = \omega^2 L C$ and $T_{LC} = \operatorname{abcdLCCell}(\omega, L, C)$:
  $$\det T_{LC} = 1, \quad A = D = 1 - \frac{s}{2}, \quad \operatorname{tr}(T_{LC}) = 2 - s, \quad B = -\omega L\left(1 - \frac{s}{4}\right), \quad C_{\text{mat}} = \omega C,$$
  $$A^2 - 1 = \frac{s}{4}(s - 4), \qquad Z_{\text{Bloch}}^2 = \frac{L}{C}\left(1 - \frac{s}{4}\right) = \frac{L}{C} - \frac{(\omega L)^2}{4}.$$
- **How It Is Proved**: Specializes Theorem 46.11 with $Z_1 = Z_2 = -\frac{\omega L}{2}$ and $Y = \omega C$, applies `m46_one_sub_half_discriminant s`, and cancels $\omega \ne 0, C \ne 0$ in $-B / C_{\text{mat}}$ to derive both the dimensionless $(L/C)(1 - s/4)$ and classic lump-discretized telegrapher $\frac{L}{C} - \frac{\omega^2 L^2}{4}$ Bloch impedance formulas.
- **Physical & Engineering Implications**: Shows exactly how a discrete $LC$ artificial transmission line approaches the continuum telegrapher impedance $\sqrt{L/C}$ as $\omega \to 0$ ($s \to 0$), while exhibiting lattice dispersion $-\frac{(\omega L)^2}{4}$ at finite cell spacing.

#### 48. `emergent_bloch_floquet_bragg_passband_stopband` — **Theorem 46.13** (Lines `36420–36576`)
```lean
theorem emergent_bloch_floquet_bragg_passband_stopband
    {w L C : F} (hw : (0 : F) < w) (hL : (0 : F) < L) (hC : (0 : F) < C) :
    let s := sq w * L * C
    let T_LC := abcdLCCell w L C
    let Z_Bloch_sq := abcdBlochImpedanceSq T_LC
    ((sq w < 4 / (L * C) ↔ s < 4) ∧
     (sq w = 4 / (L * C) ↔ s = 4) ∧
     (4 / (L * C) < sq w ↔ 4 < s)) ∧
    (sq w < 4 / (L * C) →
      (-1 : F) < T_LC.A ∧ T_LC.A < 1 ∧ sq T_LC.A < 1 ∧
      (0 : F) < Z_Bloch_sq ∧ Z_Bloch_sq < L / C) ∧
    (sq w = 4 / (L * C) →
      T_LC.A = -1 ∧ T_LC.D = -1 ∧ abcdTrace T_LC = -2 ∧
      sq T_LC.A - 1 = 0 ∧ T_LC.B = 0 ∧ Z_Bloch_sq = 0 ∧
      abcdMul T_LC T_LC = ⟨1, 0, -(2 * (w * C)), 1⟩) ∧
    (4 / (L * C) < sq w →
      T_LC.A < -1 ∧ abcdTrace T_LC < -2 ∧
      (0 : F) < sq T_LC.A - 1 ∧ Z_Bloch_sq < 0)
```
- **LaTeX Statement**: For $\omega, L, C > 0$ and Bragg cutoff $\omega_c^2 = \frac{4}{L C}$:
  1. **Passband ($\omega^2 < \frac{4}{LC} \iff s < 4$)**: $-1 < A < 1$, $A^2 < 1$, and $0 < Z_{\text{Bloch}}^2 < \frac{L}{C}$.
  2. **Bragg Cutoff ($\omega^2 = \frac{4}{LC} \iff s = 4$)**: $A = D = -1$, $\operatorname{tr}(T_{LC}) = -2$, $A^2 - 1 = 0$, $B = 0$, $Z_{\text{Bloch}}^2 = 0$, and $T_{LC}^2 = \begin{pmatrix} 1 & 0 \\ -2\omega C & 1 \end{pmatrix}$.
  3. **Stopband ($\frac{4}{LC} < \omega^2 \iff 4 < s$)**: $A < -1$, $\operatorname{tr}(T_{LC}) < -2$, $A^2 - 1 > 0$, and $Z_{\text{Bloch}}^2 < 0$.
- **How It Is Proved**: Combines Theorem 46.12's closed forms with `m46_lt_div_iff_of_pos`, `m46_div_lt_iff_of_pos`, and sign analysis on $4 - s$ and $s - 4$; at $s = 4$, computes the 2-cell product $T_{LC}^2$ via `m46_abcd_ext`.
- **Physical & Engineering Implications**: Complete calculus-free derivation of Brillouin's periodic-lattice wave filter theory: explains why lump-loaded lines, ladder DAC delay lines, and photonic/phononic analogues cut off sharply at $\omega_c = \frac{2}{\sqrt{LC}}$ (Notice the factor of $2$, twice the single-$LC$ resonant frequency $1/\sqrt{LC}$!), and reveals the secular linear-growth Jordan block $T_{LC}^2 = \begin{pmatrix} 1 & 0 \\ -2\omega C & 1 \end{pmatrix}$ right at the band edge.

#### 49. `emergent_abcd_cayley_hamilton_and_stopband_evanescence` — **Theorem 46.14** (Lines `36588–36687`)
```lean
theorem emergent_abcd_cayley_hamilton_and_stopband_evanescence
    (T : ABCDMatrix F) :
    (abcdMul T T =
      ⟨abcdTrace T * T.A - abcdDet T,
       abcdTrace T * T.B,
       abcdTrace T * T.C,
       abcdTrace T * T.D - abcdDet T⟩) ∧
    (abcdDet T = 1 → ∀ lam : F, sq lam - abcdTrace T * lam + 1 = 0 →
      ∃ _ : lam ≠ 0,
        lam + 1 / lam = abcdTrace T ∧
        sq (1 / lam) - abcdTrace T * (1 / lam) + 1 = 0 ∧
        (abcdTrace T < -2 → lam ≠ 1 ∧ lam ≠ -1))
```
- **LaTeX Statement**:
  1. **Cayley-Hamilton**: $T^2 = \operatorname{tr}(T)\, T - (\det T)\, I_2$.
  2. **Symplectic Eigenvalue Reciprocity**: If $\det T = 1$ and $\lambda^2 - \operatorname{tr}(T)\lambda + 1 = 0$, then $\lambda \ne 0$, $\lambda + \frac{1}{\lambda} = \operatorname{tr}(T)$, and $\left(\frac{1}{\lambda}\right)^2 - \operatorname{tr}(T)\frac{1}{\lambda} + 1 = 0$.
  3. **Stopband Evanescence**: If $\operatorname{tr}(T) < -2$, then $\lambda \ne 1$ and $\lambda \ne -1$.
- **How It Is Proved**: Proves $T^2 = \operatorname{tr}(T)T - (\det T)I_2$ componentwise via `m46_abcd_ext`; rules out $\lambda = 0$ via $1 \ne 0$; divides the characteristic polynomial by $\lambda$ and $\lambda^2$ via `eq_of_mul_right_cancel` to establish $\lambda + 1/\lambda = \operatorname{tr}(T)$ and reciprocal root invariance; and shows $\lambda = 1 \implies \operatorname{tr}(T) = 2$ and $\lambda = -1 \implies \operatorname{tr}(T) = -2$, both contradicting $\operatorname{tr}(T) < -2$.
- **Physical & Engineering Implications**: Explains why evanescent modes in lossless periodic waveguides/filters always come in symmetric spatial decay/growth pairs $(e^{-\alpha a}, e^{+\alpha a})$ without dissipating energy: energy is totally reflected rather than absorbed!

#### 50. `emergent_dual_cl_highpass_metamaterial_band_inversion` — **Theorem 46.15** (Lines `36701–36901`)
```lean
theorem emergent_dual_cl_highpass_metamaterial_band_inversion
    {w L C : F} (hw : (0 : F) < w) (hL : (0 : F) < L) (hC : (0 : F) < C) :
    let s := sq w * L * C
    let u := (1 : F) / s
    let T_CL := abcdCLHighPassCell w L C
    let Z_CL_sq := abcdBlochImpedanceSq T_CL
    abcdDet T_CL = 1 ∧
    T_CL.A = 1 - u / 2 ∧
    T_CL.D = 1 - u / 2 ∧
    Z_CL_sq = (L / C) * (1 - u / 4) ∧
    (4 / (L * C)) * (1 / (4 * (L * C))) = 1 / sq (L * C) ∧
    (sq w < 1 / (4 * (L * C)) →
      T_CL.A < -1 ∧ (0 : F) < sq T_CL.A - 1 ∧ Z_CL_sq < 0) ∧
    (sq w = 1 / (4 * (L * C)) →
      T_CL.A = -1 ∧ sq T_CL.A - 1 = 0 ∧ Z_CL_sq = 0) ∧
    (1 / (4 * (L * C)) < sq w →
      (-1 : F) < T_CL.A ∧ T_CL.A < 1 ∧ sq T_CL.A < 1 ∧ (0 : F) < Z_CL_sq)
```
- **LaTeX Statement**: For $\omega, L, C > 0$, $s = \omega^2 L C$, $u = 1/s$, and $T_{CL} = \operatorname{abcdCLHighPassCell}(\omega, L, C)$:
  $$\det T_{CL} = 1, \quad A = D = 1 - \frac{u}{2}, \quad Z_{CL}^2 = \frac{L}{C}\left(1 - \frac{u}{4}\right), \quad \frac{4}{LC} \cdot \frac{1}{4LC} = \frac{1}{(LC)^2},$$
  - **Low-Frequency Stopband ($\omega^2 < \frac{1}{4LC}$)**: $A < -1$, $A^2 - 1 > 0$, $Z_{CL}^2 < 0$.
  - **Left-Handed Bragg Cutoff ($\omega^2 = \frac{1}{4LC}$)**: $A = -1$, $A^2 - 1 = 0$, $Z_{CL}^2 = 0$.
  - **High-Frequency Left-Handed Passband ($\frac{1}{4LC} < \omega^2$)**: $-1 < A < 1$, $A^2 < 1$, $Z_{CL}^2 > 0$.
- **How It Is Proved**: Evaluates `abcdCLHighPassCell` via Theorem 46.11, proves $(1/(2\omega C))(-1/(\omega L)) = -u/2$ and $-B/C_{\text{mat}} = (L/C)(1 - u/4)$ via `m46_one_div_div`, applies `m46_one_sub_half_discriminant u`, and translates $\omega^2 \lessgtr \frac{1}{4LC}$ into $u \gtrless 4$ via `m46_lt_div_iff_of_pos` and `m46_div_lt_iff_of_pos`.
- **Physical & Engineering Implications**: Formalizes Caloz-Itoh Composite Right/Left-Handed (CRLH) transmission-line metamaterials: inverting $L$ and $C$ creates a negative-index backward-wave passband above $\omega_{c,\text{LH}} = \frac{1}{2\sqrt{LC}}$ whose asymptotic high-frequency impedance $\sqrt{L/C}$ matches the low-frequency impedance of the right-handed $LC$ line — enabling balanced zero-bandgap leaky-wave antennas and negative-refraction microwave lenses.