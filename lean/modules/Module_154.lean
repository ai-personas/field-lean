/-!
================================================================================
MODULE M154: DE RHAM COCHAIN TORSION (`∂₁ ∘ ∂₂* ≠ 0`) & OPEN-BOUNDARY STOKES
APERTURE DEFECTS — BREAKING LOCAL CHARGE CONTINUITY & POYNTING ENERGY BALANCE
================================================================================
Constructed strictly bottom-up from finite cellular cochain incidence matrices,
open-aperture Stokes boundary traces, Proca-London gauge-mass / tunnel-leakage
channels, and Silver-Müller radiative wave ports over an arbitrary `OrderedField F`
(`Init`-only, zero external imports, zero `simp`, zero `funext`, zero `decide`,
zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero `sorryAx`,
zero custom `axiom`, zero new `OfNat` instances, and zero postulated conservation
or No-Go decrees).
================================================================================
-/

section M154DeRhamTorsionAndOpenBoundaryPoyntingBreakingModule

def m154_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m154_natF k + 1

/-- Canonical index `0` of `Fin 1`. -/
def m154_f0 : Fin 1 := lastFin 0

/-- Canonical index `0` of `Fin 2`. -/
def m154_i0 : Fin 2 := castSuccFin (lastFin 0)

/-- Canonical index `1` of `Fin 2`. -/
def m154_i1 : Fin 2 := lastFin 1

/-- Constructive 1-component cochain vector on `Fin 1`. -/
def m154_vec1 {F : Type u} (a : F) : Fin 1 → F :=
  fun _ => a

/-- Constructive 2-component cochain vector on `Fin 2`. -/
def m154_vec2 {F : Type u} (a b : F) : Fin 2 → F :=
  fun i => match i.val with
    | 0 => a
    | _ => b

/-- **Defective / Open-Boundary Cellular Field Complex**:
    Generalizes `ExperimentalFieldComplex F N0 N1 N2` by replacing hard-coded
    cochain nilpotency `divOp (curlStar H) = 0` and closed-boundary curl adjointness
    with two explicit physical operators:
    1. `torsionOp : (Fin N2 → F) → (Fin N0 → F)` satisfying `divOp (curlStar H) v = torsionOp H v`
       (modeling lattice Burgers dislocations, truncated Yee dual boundaries, or
       asynchronous space-time staggering defects where `∂₁ ∘ ∂₂* ≠ 0`),
    2. `boundaryFlux : (Fin N2 → F) → (Fin N1 → F) → F` satisfying
       `dot H (curlOp E) = dot (curlStar H) E - boundaryFlux H E`
       (the inward Stokes Poynting aperture energy flux `-∮_{∂Ω} (E × H) · dS`). -/
structure m154_OpenTorsionFieldComplex (F : Type u) [OrderedField F] (N0 N1 N2 : Nat) where
  divOp        : (Fin N1 → F) → (Fin N0 → F)
  curlOp       : (Fin N1 → F) → (Fin N2 → F)
  curlStar     : (Fin N2 → F) → (Fin N1 → F)
  torsionOp    : (Fin N2 → F) → (Fin N0 → F)
  boundaryFlux : (Fin N2 → F) → (Fin N1 → F) → F
  div_congr            : ∀ x y : Fin N1 → F, (∀ e : Fin N1, x e = y e) →
                           ∀ v : Fin N0, divOp x v = divOp y v
  curlStar_congr       : ∀ H1 H2 : Fin N2 → F, (∀ f : Fin N2, H1 f = H2 f) →
                           ∀ e : Fin N1, curlStar H1 e = curlStar H2 e
  div_add              : ∀ x y : Fin N1 → F, ∀ v : Fin N0,
                           divOp (fun e => x e + y e) v = divOp x v + divOp y v
  curlStar_zero        : ∀ e : Fin N1, curlStar (fun _ => 0) e = 0
  div_curlStar_torsion : ∀ (H : Fin N2 → F) (v : Fin N0), divOp (curlStar H) v = torsionOp H v
  open_curl_adjoint    : ∀ (H : Fin N2 → F) (E : Fin N1 → F),
                           dot H (curlOp E) = dot (curlStar H) E - boundaryFlux H E

/-- Canonical embedding of any closed, torsion-free `ExperimentalFieldComplex` into
    `m154_OpenTorsionFieldComplex` with `torsionOp = 0` and `boundaryFlux = 0`. -/
def m154_fromExperimentalComplex {F : Type u} [OrderedField F] {N0 N1 N2 : Nat}
    (X : ExperimentalFieldComplex F N0 N1 N2) : m154_OpenTorsionFieldComplex F N0 N1 N2 where
  divOp := X.divOp
  curlOp := X.curlOp
  curlStar := X.curlStar
  torsionOp := fun _ _ => 0
  boundaryFlux := fun _ _ => 0
  div_congr := X.div_congr
  curlStar_congr := X.curlStar_congr
  div_add := X.div_add
  curlStar_zero := X.curlStar_zero
  div_curlStar_torsion := X.nilpotent_div_curlStar
  open_curl_adjoint := fun H E => by
    rw [sub_zero]
    exact X.curl_adjoint H E

/-- Canonical projection recovering a closed, nilpotent `ExperimentalFieldComplex`
    whenever cochain torsion and Stokes boundary flux vanish. -/
def m154_toExperimentalComplex {F : Type u} [OrderedField F] {N0 N1 N2 : Nat}
    (Y : m154_OpenTorsionFieldComplex F N0 N1 N2)
    (h_tor : ∀ (H : Fin N2 → F) (v : Fin N0), Y.torsionOp H v = 0)
    (h_bnd : ∀ (H : Fin N2 → F) (E : Fin N1 → F), Y.boundaryFlux H E = 0) :
    ExperimentalFieldComplex F N0 N1 N2 where
  divOp := Y.divOp
  curlOp := Y.curlOp
  curlStar := Y.curlStar
  div_congr := Y.div_congr
  curlStar_congr := Y.curlStar_congr
  div_add := Y.div_add
  curlStar_zero := Y.curlStar_zero
  nilpotent_div_curlStar := fun H v => (Y.div_curlStar_torsion H v).trans (h_tor H v)
  curl_adjoint := fun H E => by
    rw [Y.open_curl_adjoint H E, h_bnd H E, sub_zero]

/-- **Bottom-Up Microscopic Cellular Cochain & Aperture Incidence Complex**:
    Raw finite incidence matrices over `N0` 0-cells, `N1` 1-cells, `N2` 2-cells,
    and `Nb` open boundary aperture ports:
    - `D1 : Fin N0 → Fin N1 → F` (vertex-edge divergence incidence `∂₁`),
    - `D2_star : Fin N1 → Fin N2 → F` (Ampère dual face-edge incidence `∂₂*`),
    - `D2_curl : Fin N2 → Fin N1 → F` (Faraday circulation edge-face incidence `d¹`),
    - `B_H : Fin Nb → Fin N2 → F` (magnetic trace onto open boundary ports),
    - `B_E : Fin Nb → Fin N1 → F` (electric trace onto open boundary ports). -/
structure m154_CellularMatrixComplex (F : Type u) (N0 N1 N2 Nb : Nat) where
  D1      : Fin N0 → Fin N1 → F
  D2_star : Fin N1 → Fin N2 → F
  D2_curl : Fin N2 → Fin N1 → F
  B_H     : Fin Nb → Fin N2 → F
  B_E     : Fin Nb → Fin N1 → F

def m154_matDivOp {F : Type u} [OrderedField F] {N0 N1 N2 Nb : Nat}
    (M : m154_CellularMatrixComplex F N0 N1 N2 Nb) (J : Fin N1 → F) (v : Fin N0) : F :=
  finSum N1 (fun e => M.D1 v e * J e)

def m154_matCurlStar {F : Type u} [OrderedField F] {N0 N1 N2 Nb : Nat}
    (M : m154_CellularMatrixComplex F N0 N1 N2 Nb) (H : Fin N2 → F) (e : Fin N1) : F :=
  finSum N2 (fun f => M.D2_star e f * H f)

def m154_matCurlOp {F : Type u} [OrderedField F] {N0 N1 N2 Nb : Nat}
    (M : m154_CellularMatrixComplex F N0 N1 N2 Nb) (E : Fin N1 → F) (f : Fin N2) : F :=
  finSum N1 (fun e => M.D2_curl f e * E e)

/-- Cochain product matrix `(∂₁ ∘ ∂₂*)_{v, f} = ∑_{e < N1} D1_{v, e} · D2_star_{e, f}`. -/
def m154_torsionMatrix {F : Type u} [OrderedField F] {N0 N1 N2 Nb : Nat}
    (M : m154_CellularMatrixComplex F N0 N1 N2 Nb) (v : Fin N0) (f : Fin N2) : F :=
  finSum N1 (fun e => M.D1 v e * M.D2_star e f)

def m154_matTorsionOp {F : Type u} [OrderedField F] {N0 N1 N2 Nb : Nat}
    (M : m154_CellularMatrixComplex F N0 N1 N2 Nb) (H : Fin N2 → F) (v : Fin N0) : F :=
  finSum N2 (fun f => m154_torsionMatrix M v f * H f)

def m154_traceH {F : Type u} [OrderedField F] {N0 N1 N2 Nb : Nat}
    (M : m154_CellularMatrixComplex F N0 N1 N2 Nb) (H : Fin N2 → F) (b : Fin Nb) : F :=
  finSum N2 (fun f => M.B_H b f * H f)

def m154_traceE {F : Type u} [OrderedField F] {N0 N1 N2 Nb : Nat}
    (M : m154_CellularMatrixComplex F N0 N1 N2 Nb) (E : Fin N1 → F) (b : Fin Nb) : F :=
  finSum N1 (fun e => M.B_E b e * E e)

/-- Outward radiative Stokes Poynting flux `∑_{b < Nb} H_bnd(b) · E_bnd(b)` leaving the domain. -/
def m154_outwardPoyntingFlux {F : Type u} [OrderedField F] {N0 N1 N2 Nb : Nat}
    (M : m154_CellularMatrixComplex F N0 N1 N2 Nb) (H : Fin N2 → F) (E : Fin N1 → F) : F :=
  finSum Nb (fun b => m154_traceH M H b * m154_traceE M E b)

/-- Inward Stokes boundary energy flux `-∑_{b < Nb} H_bnd(b) · E_bnd(b)` entering the domain. -/
def m154_inwardBoundaryFlux {F : Type u} [OrderedField F] {N0 N1 N2 Nb : Nat}
    (M : m154_CellularMatrixComplex F N0 N1 N2 Nb) (H : Fin N2 → F) (E : Fin N1 → F) : F :=
  -(m154_outwardPoyntingFlux M H E)

/-- Discrete midpoint field average `(x₁ + x₀) / 2`. -/
def m154_midpointVec {F : Type u} [OrderedField F] {n : Nat}
    (x1 x0 : Fin n → F) (k : Fin n) : F :=
  (x1 k + x0 k) / 2

/-- Stored electric field energy `U_elec(E) = ∑_{e < N1} (ε_e · E_e²) / 2`. -/
def m154_electricEnergy {F : Type u} [OrderedField F] {N1 : Nat}
    (eps E : Fin N1 → F) : F :=
  finSum N1 (fun e => (eps e * sq (E e)) / 2)

/-- Stored magnetic field energy `U_mag(H) = ∑_{f < N2} (μ_f · H_f²) / 2`. -/
def m154_magneticEnergy {F : Type u} [OrderedField F] {N2 : Nat}
    (mu H : Fin N2 → F) : F :=
  finSum N2 (fun f => (mu f * sq (H f)) / 2)

/-- Total internal electromagnetic energy `U_EM(E, H) = U_elec(E) + U_mag(H)`. -/
def m154_totalEMEnergy {F : Type u} [OrderedField F] {N1 N2 : Nat}
    (eps E : Fin N1 → F) (mu H : Fin N2 → F) : F :=
  m154_electricEnergy eps E + m154_magneticEnergy mu H

/-- Stored Drude-London carrier kinetic energy `U_kin(J) = ∑_{e < N1} (Λ_e · J_e²) / 2`. -/
def m154_carrierKineticEnergy {F : Type u} [OrderedField F] {N1 : Nat}
    (Lambda J : Fin N1 → F) : F :=
  finSum N1 (fun e => (Lambda e * sq (J e)) / 2)

/-- Total internal matter + electromagnetic energy `U_tot = U_EM(E, H) + U_kin(J)`. -/
def m154_totalMatterEMEnergy {F : Type u} [OrderedField F] {N1 N2 : Nat}
    (eps Lambda E J : Fin N1 → F) (mu H : Fin N2 → F) : F :=
  m154_totalEMEnergy eps E mu H + m154_carrierKineticEnergy Lambda J

/-- Internal resistive Ohmic Joule heating rate `P_Joule(J) = ∑_{e < N1} η_e · J_e²`. -/
def m154_joulePower {F : Type u} [OrderedField F] {N1 : Nat}
    (eta J : Fin N1 → F) : F :=
  finSum N1 (fun e => eta e * sq (J e))

/-- Internal dielectric/conductive Ohmic heating rate `P_cond(E) = ∑_{e < N1} σ_e · E_e²`. -/
def m154_dielectricJoulePower {F : Type u} [OrderedField F] {N1 : Nat}
    (sigma E : Fin N1 → F) : F :=
  finSum N1 (fun e => sigma e * sq (E e))

/-- Explicit 2-parameter `(N0=2, N1=2, N2=1, Nb=1)` digon cavity cellular matrix complex
    with Burgers dislocation torsion parameter `tau` and open Stokes aperture parameter `alpha_ap`:
    - `(tau = 0,  alpha_ap = 0)`: standard closed nilpotent cavity (`∂² = 0`, `boundaryFlux = 0`),
    - `(tau ≠ 0,  alpha_ap = 0)`: pure cochain dislocation (`∂² ≠ 0`, `boundaryFlux = 0`),
    - `(tau = 0,  alpha_ap = 1)`: pure open radiation aperture (`∂² = 0`, `boundaryFlux ≠ 0`),
    - `(tau = -1, alpha_ap = 1)`: truncated open-boundary FDTD/PIC Yee cell (`∂² ≠ 0`, `boundaryFlux ≠ 0`). -/
def m154_cavity2CellMatrix {F : Type u} [OrderedField F]
    (tau alpha_ap : F) : m154_CellularMatrixComplex F 2 2 1 1 where
  D1 := fun v _ =>
    match v.val with
    | 0 => 1
    | _ => -(1 : F)
  D2_star := fun e _ =>
    match e.val with
    | 0 => -(1 : F)
    | _ => 1 + tau
  D2_curl := fun _ e =>
    match e.val with
    | 0 => -(1 : F)
    | _ => (1 + tau) + alpha_ap
  B_H := fun _ _ => alpha_ap
  B_E := fun _ e =>
    match e.val with
    | 0 => 0
    | _ => 1

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC & FINITE-SUM HELPERS (0 AXIOMS)
-- ============================================================================

private theorem m154_zero_lt_one {F : Type u} [OrderedField F] : (0 : F) < (1 : F) :=
  OrderedField.zero_lt_one

private theorem m154_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m154_natF (a + b) : F) = m154_natF a + m154_natF b
  | 0 => by
      have h0 : (m154_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m154_natF (a + Nat.succ b) : F) = m154_natF (a + b) + 1 := rfl
      have hsb : (m154_natF (Nat.succ b) : F) = m154_natF b + 1 := rfl
      rw [hs, hsb, m154_natF_add a b, add_assoc]

private theorem m154_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m154_natF (a * b) : F) = m154_natF a * m154_natF b
  | 0 => by
      have h0 : (m154_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m154_natF (a * Nat.succ b) : F) = m154_natF (a * b + a) := rfl
      have hsb : (m154_natF (Nat.succ b) : F) = m154_natF b + 1 := rfl
      rw [hm, m154_natF_add (a * b) a, m154_natF_mul a b, hsb, mul_add, mul_one]

private theorem m154_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m154_natF (Nat.succ k)
  | 0 => by
      have h1 : (m154_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact m154_zero_lt_one
  | Nat.succ k =>
      add_pos (m154_natF_succ_pos k) m154_zero_lt_one

private theorem m154_add_ite_zero {F : Type u} [OrderedField F]
    (p : Prop) [inst : Decidable p] (x y : F) :
    (if p then x + y else (0 : F)) =
      (if p then x else (0 : F)) + (if p then y else (0 : F)) := by
  cases inst with
  | isFalse hnp =>
    rw [if_neg hnp, if_neg hnp, if_neg hnp, add_zero]
  | isTrue hp =>
    rw [if_pos hp, if_pos hp, if_pos hp]

private theorem m154_finSum_mul_right {F : Type u} [OrderedField F]
    (n : Nat) (f : Fin n → F) (c : F) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  calc finSum n (fun i => f i * c)
    _ = finSum n (fun i => c * f i) := finSum_congr (fun i => mul_comm (f i) c)
    _ = c * finSum n f := (mul_finSum n c f).symm
    _ = finSum n f * c := mul_comm c (finSum n f)

private theorem m154_quadratic_storage_diff {F : Type u} [OrderedField F] {n : Nat}
    (w x1 x0 dx : Fin n → F)
    (h_dx : ∀ k : Fin n, dx k = w k * (x1 k - x0 k)) :
    finSum n (fun k => (w k * sq (x1 k)) / 2) -
      finSum n (fun k => (w k * sq (x0 k)) / 2) =
      dot (m154_midpointVec x1 x0) dx := by
  rw [← finSum_sub]
  unfold dot m154_midpointVec
  apply finSum_congr
  intro k
  rw [midpoint_quadratic_diff (w k) (x1 k) (x0 k), ← h_dx k, mul_comm (dx k) ((x1 k + x0 k) / 2)]

private theorem m154_wave_port_diff_sq {F : Type u} [OrderedField F]
    (Z ho hi : F) :
    (ho + hi) * (Z * (ho - hi)) = Z * sq ho - Z * sq hi := by
  have hdiff : (ho + hi) * (ho - hi) = sq ho - sq hi := by
    unfold sq
    calc (ho + hi) * (ho - hi)
      _ = ho * (ho - hi) + hi * (ho - hi) := add_mul ho hi (ho - hi)
      _ = (ho * ho - ho * hi) + (hi * ho - hi * hi) := by rw [mul_sub, mul_sub]
      _ = (ho * ho - ho * hi) + (ho * hi - hi * hi) := by rw [mul_comm hi ho]
      _ = ho * ho - hi * hi := sub_add_sub_cancel (ho * ho) (ho * hi) (hi * hi)
  calc (ho + hi) * (Z * (ho - hi))
    _ = ((ho + hi) * Z) * (ho - hi) := (mul_assoc (ho + hi) Z (ho - hi)).symm
    _ = (Z * (ho + hi)) * (ho - hi) := by rw [mul_comm (ho + hi) Z]
    _ = Z * ((ho + hi) * (ho - hi)) := mul_assoc Z (ho + hi) (ho - hi)
    _ = Z * (sq ho - sq hi) := by rw [hdiff]
    _ = Z * sq ho - Z * sq hi := mul_sub Z (sq ho) (sq hi)

private theorem m154_finSum1_eq {F : Type u} [OrderedField F] (g : Fin 1 → F) :
    finSum 1 g = g m154_f0 := by
  show (0 : F) + g m154_f0 = g m154_f0
  exact zero_add (g m154_f0)

private theorem m154_finSum2_eq {F : Type u} [OrderedField F] (g : Fin 2 → F) :
    finSum 2 g = g m154_i0 + g m154_i1 := by
  show ((0 : F) + g m154_i0) + g m154_i1 = g m154_i0 + g m154_i1
  rw [zero_add]

private theorem m154_forall_fin1 {P : Fin 1 → Prop} (h0 : P m154_f0) :
    ∀ f : Fin 1, P f := by
  intro f
  cases lt_or_eq_of_lt_succ f.isLt with
  | inl hlt => exact False.elim (not_lt_zero hlt)
  | inr heq =>
    have hf : f = m154_f0 := fin_eq_of_val_eq heq
    rw [hf]
    exact h0

private theorem m154_forall_fin2 {P : Fin 2 → Prop}
    (h0 : P m154_i0) (h1 : P m154_i1) :
    ∀ i : Fin 2, P i := by
  intro i
  cases lt_or_eq_of_lt_succ i.isLt with
  | inl hlt1 =>
    cases lt_or_eq_of_lt_succ hlt1 with
    | inl hlt0 => exact False.elim (not_lt_zero hlt0)
    | inr heq0 =>
      have hi0 : i = m154_i0 := fin_eq_of_val_eq heq0
      rw [hi0]
      exact h0
  | inr heq1 =>
    have hi1 : i = m154_i1 := fin_eq_of_val_eq heq1
    rw [hi1]
    exact h1

private theorem m154_cavity2Cell_stokes_decomp {F : Type u} [OrderedField F]
    (tau alpha_ap : F) :
    ∀ (f : Fin 1) (e : Fin 2),
      (m154_cavity2CellMatrix tau alpha_ap).D2_curl f e -
        (m154_cavity2CellMatrix tau alpha_ap).D2_star e f =
      finSum 1 (fun b =>
        (m154_cavity2CellMatrix tau alpha_ap).B_H b f *
          (m154_cavity2CellMatrix tau alpha_ap).B_E b e) := by
  apply m154_forall_fin1
  apply m154_forall_fin2
  · rw [m154_finSum1_eq]
    show (-(1 : F)) - (-(1 : F)) = alpha_ap * 0
    rw [sub_self, mul_zero]
  · rw [m154_finSum1_eq]
    show ((1 + tau) + alpha_ap) - (1 + tau) = alpha_ap * 1
    rw [add_comm (1 + tau) alpha_ap, add_sub_cancel, mul_one]

-- ============================================================================
-- THEOREM 1: MICROSCOPIC CELLULAR COCHAIN TORSION EMERGENCE (`∂₁ ∘ ∂₂* = T`)
-- ============================================================================
/-- From raw finite vertex-edge (`D1`) and face-edge (`D2_star`) incidence matrices alone
    (zero cohomological assumptions!), double-sum Fubini commutation proves that
    `divOp (curlStar H) v` equals the exact cochain torsion operator `T H v`, and `divOp`
    is strictly linear and homogeneous over `OrderedField F`. -/
theorem m154_matrix_cochain_torsion_emergence {F : Type u} [OrderedField F]
    {N0 N1 N2 Nb : Nat} (M : m154_CellularMatrixComplex F N0 N1 N2 Nb) :
    (∀ (H : Fin N2 → F) (v : Fin N0),
      m154_matDivOp M (m154_matCurlStar M H) v = m154_matTorsionOp M H v) ∧
    (∀ (x y : Fin N1 → F) (v : Fin N0),
      m154_matDivOp M (fun e => x e + y e) v = m154_matDivOp M x v + m154_matDivOp M y v) ∧
    (∀ (c : F) (x : Fin N1 → F) (v : Fin N0),
      m154_matDivOp M (fun e => c * x e) v = c * m154_matDivOp M x v) := by
  have hTor : ∀ (H : Fin N2 → F) (v : Fin N0),
      m154_matDivOp M (m154_matCurlStar M H) v = m154_matTorsionOp M H v := by
    intro H v
    unfold m154_matDivOp m154_matCurlStar m154_matTorsionOp m154_torsionMatrix
    calc finSum N1 (fun e => M.D1 v e * finSum N2 (fun f => M.D2_star e f * H f))
      _ = finSum N1 (fun e => finSum N2 (fun f => (M.D1 v e * M.D2_star e f) * H f)) := by
          apply finSum_congr
          intro e
          rw [mul_finSum]
          apply finSum_congr
          intro f
          exact (mul_assoc (M.D1 v e) (M.D2_star e f) (H f)).symm
      _ = finSum N2 (fun f => finSum N1 (fun e => (M.D1 v e * M.D2_star e f) * H f)) :=
          finSum_comm N1 N2 _
      _ = finSum N2 (fun f => finSum N1 (fun e => M.D1 v e * M.D2_star e f) * H f) := by
          apply finSum_congr
          intro f
          exact m154_finSum_mul_right N1 (fun e => M.D1 v e * M.D2_star e f) (H f)
  have hAdd : ∀ (x y : Fin N1 → F) (v : Fin N0),
      m154_matDivOp M (fun e => x e + y e) v = m154_matDivOp M x v + m154_matDivOp M y v := by
    intro x y v
    unfold m154_matDivOp
    calc finSum N1 (fun e => M.D1 v e * (x e + y e))
      _ = finSum N1 (fun e => M.D1 v e * x e + M.D1 v e * y e) :=
          finSum_congr (fun e => mul_add (M.D1 v e) (x e) (y e))
      _ = finSum N1 (fun e => M.D1 v e * x e) + finSum N1 (fun e => M.D1 v e * y e) :=
          finSum_add N1 _ _
  have hScale : ∀ (c : F) (x : Fin N1 → F) (v : Fin N0),
      m154_matDivOp M (fun e => c * x e) v = c * m154_matDivOp M x v := by
    intro c x v
    unfold m154_matDivOp
    rw [mul_finSum]
    apply finSum_congr
    intro e
    rw [← mul_assoc (M.D1 v e) c (x e), mul_comm (M.D1 v e) c, mul_assoc c (M.D1 v e) (x e)]
  exact ⟨hTor, hAdd, hScale⟩

-- ============================================================================
-- THEOREM 2: OPEN-APERTURE DISCRETE STOKES CURL-ADJOINT EMERGENCE
-- ============================================================================
/-- Whenever the circulation matrix `D2_curl` and dual Ampère matrix `D2_star` differ
    by the boundary trace product `∑_{b < Nb} B_H_{b, f} · B_E_{b, e}` across `Nb` open
    apertures, double-sum Fubini commutation proves the exact Open-Boundary Stokes Identity:
    `dot H (curlOp E) = dot (curlStar H) E - inwardBoundaryFlux H E`. -/
theorem m154_matrix_open_stokes_adjoint_emergence {F : Type u} [OrderedField F]
    {N0 N1 N2 Nb : Nat} (M : m154_CellularMatrixComplex F N0 N1 N2 Nb)
    (h_stokes : ∀ (f : Fin N2) (e : Fin N1),
      M.D2_curl f e - M.D2_star e f = finSum Nb (fun b => M.B_H b f * M.B_E b e)) :
    ∀ (H : Fin N2 → F) (E : Fin N1 → F),
      dot H (m154_matCurlOp M E) =
        dot (m154_matCurlStar M H) E - m154_inwardBoundaryFlux M H E := by
  intro H E
  have hCurl : dot H (m154_matCurlOp M E) =
      finSum N2 (fun f => finSum N1 (fun e => (M.D2_curl f e * H f) * E e)) := by
    unfold dot m154_matCurlOp
    apply finSum_congr
    intro f
    rw [mul_finSum]
    apply finSum_congr
    intro e
    rw [← mul_assoc (H f) (M.D2_curl f e) (E e), mul_comm (H f) (M.D2_curl f e)]
  have hStar : dot (m154_matCurlStar M H) E =
      finSum N2 (fun f => finSum N1 (fun e => (M.D2_star e f * H f) * E e)) := by
    unfold dot m154_matCurlStar
    calc finSum N1 (fun e => finSum N2 (fun f => M.D2_star e f * H f) * E e)
      _ = finSum N1 (fun e => finSum N2 (fun f => (M.D2_star e f * H f) * E e)) := by
          apply finSum_congr
          intro e
          exact (m154_finSum_mul_right N2 (fun f => M.D2_star e f * H f) (E e)).symm
      _ = finSum N2 (fun f => finSum N1 (fun e => (M.D2_star e f * H f) * E e)) :=
          finSum_comm N1 N2 _
  have hOut : m154_outwardPoyntingFlux M H E =
      finSum N2 (fun f => finSum N1 (fun e => ((M.D2_curl f e - M.D2_star e f) * H f) * E e)) := by
    unfold m154_outwardPoyntingFlux m154_traceH m154_traceE
    calc finSum Nb (fun b => finSum N2 (fun f => M.B_H b f * H f) * finSum N1 (fun e => M.B_E b e * E e))
      _ = finSum Nb (fun b => finSum N2 (fun f =>
            (M.B_H b f * H f) * finSum N1 (fun e => M.B_E b e * E e))) := by
          apply finSum_congr
          intro b
          exact (m154_finSum_mul_right N2 (fun f => M.B_H b f * H f)
            (finSum N1 (fun e => M.B_E b e * E e))).symm
      _ = finSum N2 (fun f => finSum Nb (fun b =>
            (M.B_H b f * H f) * finSum N1 (fun e => M.B_E b e * E e))) :=
          finSum_comm Nb N2 _
      _ = finSum N2 (fun f => finSum N1 (fun e =>
            finSum Nb (fun b => ((M.B_H b f * M.B_E b e) * H f) * E e))) := by
          apply finSum_congr
          intro f
          calc finSum Nb (fun b => (M.B_H b f * H f) * finSum N1 (fun e => M.B_E b e * E e))
            _ = finSum Nb (fun b => finSum N1 (fun e => ((M.B_H b f * M.B_E b e) * H f) * E e)) := by
                apply finSum_congr
                intro b
                rw [mul_finSum]
                apply finSum_congr
                intro e
                calc (M.B_H b f * H f) * (M.B_E b e * E e)
                  _ = (M.B_H b f * M.B_E b e) * (H f * E e) :=
                      mul_mul_mul_comm (M.B_H b f) (H f) (M.B_E b e) (E e)
                  _ = ((M.B_H b f * M.B_E b e) * H f) * E e :=
                      (mul_assoc (M.B_H b f * M.B_E b e) (H f) (E e)).symm
            _ = finSum N1 (fun e => finSum Nb (fun b => ((M.B_H b f * M.B_E b e) * H f) * E e)) :=
                finSum_comm Nb N1 _
      _ = finSum N2 (fun f => finSum N1 (fun e => ((M.D2_curl f e - M.D2_star e f) * H f) * E e)) := by
          apply finSum_congr
          intro f
          apply finSum_congr
          intro e
          have h1 := m154_finSum_mul_right Nb (fun b => (M.B_H b f * M.B_E b e) * H f) (E e)
          have h2 := m154_finSum_mul_right Nb (fun b => M.B_H b f * M.B_E b e) (H f)
          rw [h1, h2, ← h_stokes f e]
  unfold m154_inwardBoundaryFlux
  rw [sub_eq_add_neg, neg_neg, hCurl, hStar, hOut, ← finSum_add]
  apply finSum_congr
  intro f
  rw [← finSum_add]
  apply finSum_congr
  intro e
  rw [← add_mul, ← add_mul, add_comm (M.D2_star e f) (M.D2_curl f e - M.D2_star e f), sub_add_cancel]

/-- Constructive assembly of an `m154_OpenTorsionFieldComplex` from any microscopic
    `m154_CellularMatrixComplex` satisfying the Stokes boundary-trace decomposition. -/
def m154_mkOpenComplexFromMatrix {F : Type u} [OrderedField F] {N0 N1 N2 Nb : Nat}
    (M : m154_CellularMatrixComplex F N0 N1 N2 Nb)
    (h_stokes : ∀ (f : Fin N2) (e : Fin N1),
      M.D2_curl f e - M.D2_star e f = finSum Nb (fun b => M.B_H b f * M.B_E b e)) :
    m154_OpenTorsionFieldComplex F N0 N1 N2 where
  divOp := m154_matDivOp M
  curlOp := m154_matCurlOp M
  curlStar := m154_matCurlStar M
  torsionOp := m154_matTorsionOp M
  boundaryFlux := m154_inwardBoundaryFlux M
  div_congr := fun x y hxy v => by
    unfold m154_matDivOp
    exact finSum_congr (fun e => by rw [hxy e])
  curlStar_congr := fun H1 H2 hH e => by
    unfold m154_matCurlStar
    exact finSum_congr (fun f => by rw [hH f])
  div_add := (m154_matrix_cochain_torsion_emergence M).2.1
  curlStar_zero := fun e => by
    unfold m154_matCurlStar
    calc finSum N2 (fun f => M.D2_star e f * (0 : F))
      _ = finSum N2 (fun _ => (0 : F)) := finSum_congr (fun f => mul_zero (M.D2_star e f))
      _ = 0 := finSum_zero N2
  div_curlStar_torsion := (m154_matrix_cochain_torsion_emergence M).1
  open_curl_adjoint := m154_matrix_open_stokes_adjoint_emergence M h_stokes

-- ============================================================================
-- THEOREM 3: RECOVERY OF ROOT CONSERVATION WHEN TORSION = 0 & BOUNDARY = 0
-- ============================================================================
/-- Whenever cochain torsion vanishes (`torsionOp = 0`) and Stokes boundary flux vanishes
    (`boundaryFlux = 0`), `m154_OpenTorsionFieldComplex` recovers BOTH Root Theorem 3.1
    (`drho v + divOp J v = 0`) AND Root Theorem 3.2 (closed Poynting energy balance). -/
theorem m154_closed_torsion_free_recovers_root_conservation {F : Type u} [OrderedField F]
    {N0 N1 N2 : Nat} (Y : m154_OpenTorsionFieldComplex F N0 N1 N2)
    (h_tor : ∀ (H : Fin N2 → F) (v : Fin N0), Y.torsionOp H v = 0)
    (h_bnd : ∀ (H : Fin N2 → F) (E : Fin N1 → F), Y.boundaryFlux H E = 0)
    (E J dD dJ eta Lambda : Fin N1 → F) (H dB : Fin N2 → F) (drho : Fin N0 → F)
    (h_faraday : ∀ f : Fin N2, Y.curlOp E f = -(dB f))
    (h_ampere  : ∀ e : Fin N1, Y.curlStar H e = J e + dD e)
    (h_gauss   : ∀ v : Fin N0, Y.divOp dD v = drho v)
    (h_drude   : ∀ e : Fin N1, E e = eta e * J e + Lambda e * dJ e) :
    (∀ v : Fin N0, drho v + Y.divOp J v = 0) ∧
    (((dot E dD + dot H dB) + finSum N1 (fun e => J e * (Lambda e * dJ e))) +
      m154_joulePower eta J = 0) := by
  let X := m154_toExperimentalComplex Y h_tor h_bnd
  have hCont := root_continuity_from_ampere_gauss X H J dD drho h_ampere h_gauss
  have hPoyn := root_poynting_identity X E J dD dJ eta Lambda H dB h_faraday h_ampere h_drude
  exact ⟨hCont, hPoyn⟩

-- ============================================================================
-- THEOREM 4: EXACT CHARGE-CONTINUITY CONSERVATION-BREAKING THEOREM & `iff`
-- ============================================================================
/-- From raw Ampère-Maxwell (`curlStar H e = J e + dD e`) and Gauss rate (`divOp dD v = drho v`)
    on any `m154_OpenTorsionFieldComplex`, local charge continuity obeys
    `drho v + divOp J v = torsionOp H v`. Consequently, local charge conservation
    `drho v + divOp J v = 0` holds at vertex `v` **if and only if** `torsionOp H v = 0`! -/
theorem m154_torsion_charge_continuity_breaking_iff {F : Type u} [OrderedField F]
    {N0 N1 N2 : Nat} (Y : m154_OpenTorsionFieldComplex F N0 N1 N2)
    (H : Fin N2 → F) (J dD : Fin N1 → F) (drho : Fin N0 → F)
    (h_ampere_maxwell : ∀ e : Fin N1, Y.curlStar H e = J e + dD e)
    (h_gauss_rate     : ∀ v : Fin N0, Y.divOp dD v = drho v) :
    (∀ v : Fin N0, drho v + Y.divOp J v = Y.torsionOp H v) ∧
    (∀ v : Fin N0, (drho v + Y.divOp J v = 0 ↔ Y.torsionOp H v = 0)) ∧
    (∀ v : Fin N0, (drho v + Y.divOp J v ≠ 0 ↔ Y.torsionOp H v ≠ 0)) := by
  have hEq : ∀ v : Fin N0, drho v + Y.divOp J v = Y.torsionOp H v := by
    intro v
    calc drho v + Y.divOp J v
      _ = Y.divOp J v + drho v := add_comm (drho v) (Y.divOp J v)
      _ = Y.divOp J v + Y.divOp dD v := by rw [h_gauss_rate v]
      _ = Y.divOp (fun e => J e + dD e) v := (Y.div_add J dD v).symm
      _ = Y.divOp (Y.curlStar H) v :=
          (Y.div_congr (Y.curlStar H) (fun e => J e + dD e) h_ampere_maxwell v).symm
      _ = Y.torsionOp H v := Y.div_curlStar_torsion H v
  have hZeroIff : ∀ v : Fin N0, drho v + Y.divOp J v = 0 ↔ Y.torsionOp H v = 0 := by
    intro v
    rw [hEq v]
  have hNeIff : ∀ v : Fin N0, drho v + Y.divOp J v ≠ 0 ↔ Y.torsionOp H v ≠ 0 := by
    intro v
    rw [hEq v]
  exact ⟨hEq, hZeroIff, hNeIff⟩

-- ============================================================================
-- THEOREM 5: GLOBAL TOTAL-CHARGE NON-CONSERVATION FROM NET VERTEX TORSION
-- ============================================================================
/-- Whenever total conduction-current divergence across all `N0` vertices vanishes
    (`finSum N0 (Y.divOp J) = 0`, as holds for every closed graph divergence), total domain
    charge rate `finSum N0 drho` equals total cochain torsion `finSum N0 (Y.torsionOp H)`,
    breaking global charge conservation **if and only if** `finSum N0 (Y.torsionOp H) ≠ 0`! -/
theorem m154_global_charge_nonconservation_from_vertex_torsion {F : Type u} [OrderedField F]
    {N0 N1 N2 : Nat} (Y : m154_OpenTorsionFieldComplex F N0 N1 N2)
    (H : Fin N2 → F) (J dD : Fin N1 → F) (drho : Fin N0 → F)
    (h_ampere_maxwell : ∀ e : Fin N1, Y.curlStar H e = J e + dD e)
    (h_gauss_rate     : ∀ v : Fin N0, Y.divOp dD v = drho v)
    (h_div_sum_zero   : finSum N0 (Y.divOp J) = 0) :
    finSum N0 drho = finSum N0 (Y.torsionOp H) ∧
    (finSum N0 drho = 0 ↔ finSum N0 (Y.torsionOp H) = 0) ∧
    (finSum N0 drho ≠ 0 ↔ finSum N0 (Y.torsionOp H) ≠ 0) := by
  have hLoc := (m154_torsion_charge_continuity_breaking_iff Y H J dD drho
    h_ampere_maxwell h_gauss_rate).1
  have hSum : finSum N0 drho = finSum N0 (Y.torsionOp H) := by
    calc finSum N0 drho
      _ = finSum N0 drho + 0 := (add_zero (finSum N0 drho)).symm
      _ = finSum N0 drho + finSum N0 (Y.divOp J) := by rw [h_div_sum_zero]
      _ = finSum N0 (fun v => drho v + Y.divOp J v) := (finSum_add N0 drho (Y.divOp J)).symm
      _ = finSum N0 (Y.torsionOp H) := finSum_congr hLoc
  have hIff0 : finSum N0 drho = 0 ↔ finSum N0 (Y.torsionOp H) = 0 := by
    rw [hSum]
  have hIffNe : finSum N0 drho ≠ 0 ↔ finSum N0 (Y.torsionOp H) ≠ 0 := by
    rw [hSum]
  exact ⟨hSum, hIff0, hIffNe⟩

-- ============================================================================
-- THEOREM 6: PROCA-LONDON / AXION-MODIFIED AMPÈRE CONTINUITY BREAKING ON `∂² = 0`
-- ============================================================================
/-- Even on a standard nilpotent `ExperimentalFieldComplex` (`X.divOp (X.curlStar H) v = 0`!),
    adding a Proca photon-mass / London / tunnel-leakage gauge channel `kappa_A * A e` to
    Ampère-Maxwell (`X.curlStar H e = (J e + dD e) + kappa_A * A e`) breaks ordinary
    charge+displacement continuity:
    `drho v + X.divOp J v = -(kappa_A * X.divOp A v)`,
    which is non-zero whenever `kappa_A > 0` and `X.divOp A v ≠ 0` (non-Lorenz gauge)! -/
theorem m154_proca_axion_ampere_continuity_breaking {F : Type u} [OrderedField F]
    {N0 N1 N2 : Nat} (X : ExperimentalFieldComplex F N0 N1 N2)
    (H : Fin N2 → F) (J dD A : Fin N1 → F) (drho : Fin N0 → F) (kappa_A : F)
    (h_div_scale : ∀ (c : F) (x : Fin N1 → F) (v : Fin N0),
      X.divOp (fun e => c * x e) v = c * X.divOp x v)
    (h_proca_ampere : ∀ e : Fin N1, X.curlStar H e = (J e + dD e) + kappa_A * A e)
    (h_gauss_rate   : ∀ v : Fin N0, X.divOp dD v = drho v) :
    (∀ v : Fin N0, drho v + X.divOp J v = -(kappa_A * X.divOp A v)) ∧
    ((0 : F) < kappa_A → ∀ v : Fin N0, (drho v + X.divOp J v = 0 ↔ X.divOp A v = 0)) ∧
    ((0 : F) < kappa_A → ∀ v : Fin N0, X.divOp A v ≠ 0 → drho v + X.divOp J v ≠ 0) := by
  have hLaw : ∀ v : Fin N0, drho v + X.divOp J v = -(kappa_A * X.divOp A v) := by
    intro v
    have h0 : X.divOp (fun e => (J e + dD e) + kappa_A * A e) v = 0 := by
      rw [← X.div_congr (X.curlStar H) (fun e => (J e + dD e) + kappa_A * A e) h_proca_ampere v]
      exact X.nilpotent_div_curlStar H v
    rw [X.div_add (fun e => J e + dD e) (fun e => kappa_A * A e) v,
        X.div_add J dD v, h_gauss_rate v, h_div_scale kappa_A A v,
        add_comm (X.divOp J v) (drho v), add_comm (drho v + X.divOp J v) (kappa_A * X.divOp A v)] at h0
    exact eq_neg_of_add_eq_zero h0
  have hIff : (0 : F) < kappa_A → ∀ v : Fin N0, (drho v + X.divOp J v = 0 ↔ X.divOp A v = 0) := by
    intro hKap v
    rw [hLaw v]
    constructor
    · intro hNeg0
      have hProd0 : kappa_A * X.divOp A v = 0 := eq_zero_of_neg_eq_zero hNeg0
      have hKapNe : kappa_A ≠ 0 := ne_of_gt hKap
      calc X.divOp A v
        _ = (inv kappa_A * kappa_A) * X.divOp A v := by rw [inv_mul_cancel hKapNe, one_mul]
        _ = inv kappa_A * (kappa_A * X.divOp A v) := mul_assoc (inv kappa_A) kappa_A (X.divOp A v)
        _ = 0 := by rw [hProd0, mul_zero]
    · intro hDiv0
      rw [hDiv0, mul_zero, neg_zero]
  have hBreak : (0 : F) < kappa_A → ∀ v : Fin N0, X.divOp A v ≠ 0 → drho v + X.divOp J v ≠ 0 := by
    intro hKap v hDivNe hCont0
    exact hDivNe ((hIff hKap v).mp hCont0)
  exact ⟨hLaw, hIff, hBreak⟩

-- ============================================================================
-- THEOREM 7: UNCONDITIONAL PROCA CONTINUITY BREAKING ON `CircuitGraph`
-- ============================================================================
/-- On any directed `CircuitGraph V E`, vertex `divergence G` is unconditionally homogeneous
    (`divergence G (c · x) v = c · divergence G x v`), so Proca-London modified Ampère
    (`curlStarH e = (J e + dD e) + kappa_A * A e`) with `divergence G curlStarH v = 0`,
    `0 < kappa_A`, and `divergence G A v ≠ 0` unconditionally forces
    `drho v + divergence G J v = -(kappa_A * divergence G A v) ≠ 0`! -/
theorem m154_proca_graph_divergence_unconditional_breaking {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E)
    (curlStarH J dD A : Fin E → F) (drho : Fin V → F) (kappa_A : F)
    (h_nilpotent    : ∀ v : Fin V, divergence G curlStarH v = 0)
    (h_proca_ampere : ∀ e : Fin E, curlStarH e = (J e + dD e) + kappa_A * A e)
    (h_gauss_rate   : ∀ v : Fin V, divergence G dD v = drho v)
    (h_kappa_pos    : (0 : F) < kappa_A) :
    (∀ v : Fin V, drho v + divergence G J v = -(kappa_A * divergence G A v)) ∧
    (∀ v : Fin V, divergence G A v ≠ 0 → drho v + divergence G J v ≠ 0) := by
  have hDivAdd : ∀ (x y : Fin E → F) (v : Fin V),
      divergence G (fun e => x e + y e) v = divergence G x v + divergence G y v := by
    intro x y v
    unfold divergence
    rw [← finSum_add]
    apply finSum_congr
    intro e
    rw [m154_add_ite_zero (G.src e = v) (x e) (y e),
        m154_add_ite_zero (G.dst e = v) (x e) (y e),
        sub_add_sub_comm]
  have hDivScale : ∀ (c : F) (x : Fin E → F) (v : Fin V),
      divergence G (fun e => c * x e) v = c * divergence G x v := by
    intro c x v
    unfold divergence
    rw [mul_finSum]
    apply finSum_congr
    intro e
    rw [mul_sub, mul_ite_zero, mul_ite_zero]
  have hLaw : ∀ v : Fin V, drho v + divergence G J v = -(kappa_A * divergence G A v) := by
    intro v
    have hCongr : divergence G curlStarH v =
        divergence G (fun e => (J e + dD e) + kappa_A * A e) v := by
      unfold divergence
      apply finSum_congr
      intro e
      rw [h_proca_ampere e]
    have h0 : divergence G (fun e => (J e + dD e) + kappa_A * A e) v = 0 :=
      hCongr.symm.trans (h_nilpotent v)
    rw [hDivAdd (fun e => J e + dD e) (fun e => kappa_A * A e) v,
        hDivAdd J dD v, h_gauss_rate v, hDivScale kappa_A A v,
        add_comm (divergence G J v) (drho v),
        add_comm (drho v + divergence G J v) (kappa_A * divergence G A v)] at h0
    exact eq_neg_of_add_eq_zero h0
  have hBreak : ∀ v : Fin V, divergence G A v ≠ 0 → drho v + divergence G J v ≠ 0 := by
    intro v hDivNe hCont0
    rw [hLaw v] at hCont0
    have hProd0 : kappa_A * divergence G A v = 0 := eq_zero_of_neg_eq_zero hCont0
    exact mul_ne_zero (ne_of_gt h_kappa_pos) hDivNe hProd0
  exact ⟨hLaw, hBreak⟩

-- ============================================================================
-- THEOREM 8: OPEN-BOUNDARY CONTINUUM POYNTING ENERGY-BREAKING IDENTITY & `iff`
-- ============================================================================
/-- Generalizing `root_poynting_identity` to `m154_OpenTorsionFieldComplex`: under Faraday
    (`curlOp E = -dB`), Ampère-Maxwell (`curlStar H = J + dD`), and Ohm-Drude-London carrier
    dynamics (`E = η J + Λ dJ`), internal electromagnetic + carrier kinetic power plus
    Joule heating equals `boundaryFlux H E` identically, breaking closed energy balance
    **if and only if** `boundaryFlux H E ≠ 0`! -/
theorem m154_open_boundary_continuum_poynting_breaking_identity {F : Type u} [OrderedField F]
    {N0 N1 N2 : Nat} (Y : m154_OpenTorsionFieldComplex F N0 N1 N2)
    (E J dD dJ eta Lambda : Fin N1 → F) (H dB : Fin N2 → F)
    (h_faraday : ∀ f : Fin N2, Y.curlOp E f = -(dB f))
    (h_ampere  : ∀ e : Fin N1, Y.curlStar H e = J e + dD e)
    (h_drude   : ∀ e : Fin N1, E e = eta e * J e + Lambda e * dJ e) :
    (((dot E dD + dot H dB) + finSum N1 (fun e => J e * (Lambda e * dJ e))) +
      m154_joulePower eta J = Y.boundaryFlux H E) ∧
    ((((dot E dD + dot H dB) + finSum N1 (fun e => J e * (Lambda e * dJ e))) +
      m154_joulePower eta J = 0) ↔ Y.boundaryFlux H E = 0) := by
  have h_adj := Y.open_curl_adjoint H E
  have h_lhs : dot H (Y.curlOp E) = -(dot H dB) := by
    unfold dot
    calc finSum N2 (fun f => H f * Y.curlOp E f)
      _ = finSum N2 (fun f => -(H f * dB f)) :=
          finSum_congr (fun f => by rw [h_faraday f, mul_neg])
      _ = -(finSum N2 (fun f => H f * dB f)) := finSum_neg N2 _
  have h_rhs : dot (Y.curlStar H) E =
      (m154_joulePower eta J + finSum N1 (fun e => J e * (Lambda e * dJ e))) + dot E dD := by
    unfold dot m154_joulePower
    calc finSum N1 (fun e => Y.curlStar H e * E e)
      _ = finSum N1 (fun e => (J e * E e) + (E e * dD e)) := by
          apply finSum_congr
          intro e
          rw [h_ampere e, add_mul, mul_comm (dD e) (E e)]
      _ = finSum N1 (fun e => J e * E e) + finSum N1 (fun e => E e * dD e) := finSum_add N1 _ _
      _ = (finSum N1 (fun e => eta e * sq (J e)) + finSum N1 (fun e => J e * (Lambda e * dJ e))) +
          finSum N1 (fun e => E e * dD e) := by
          have hJ : finSum N1 (fun e => J e * E e) =
              finSum N1 (fun e => eta e * sq (J e)) +
                finSum N1 (fun e => J e * (Lambda e * dJ e)) := by
            rw [← finSum_add]
            apply finSum_congr
            intro e
            unfold sq
            rw [h_drude e, mul_add, ← mul_assoc (J e) (eta e) (J e),
                mul_comm (J e) (eta e), mul_assoc (eta e) (J e) (J e)]
          rw [hJ]
  have h_comb : -(dot H dB) =
      ((m154_joulePower eta J + finSum N1 (fun e => J e * (Lambda e * dJ e))) + dot E dD) -
        Y.boundaryFlux H E :=
    h_lhs.symm.trans (h_adj.trans (by rw [h_rhs]))
  have h_rearr :
      (((m154_joulePower eta J + finSum N1 (fun e => J e * (Lambda e * dJ e))) + dot E dD) +
        dot H dB) = Y.boundaryFlux H E := by
    calc ((m154_joulePower eta J + finSum N1 (fun e => J e * (Lambda e * dJ e))) + dot E dD) +
           dot H dB
      _ = (((m154_joulePower eta J + finSum N1 (fun e => J e * (Lambda e * dJ e))) + dot E dD) -
            Y.boundaryFlux H E + Y.boundaryFlux H E) + dot H dB := by
          rw [sub_add_cancel]
      _ = (-(dot H dB) + Y.boundaryFlux H E) + dot H dB := by rw [← h_comb]
      _ = Y.boundaryFlux H E + ((-(dot H dB)) + dot H dB) := by
          rw [add_comm (-(dot H dB)) (Y.boundaryFlux H E), add_assoc]
      _ = Y.boundaryFlux H E := by rw [neg_add_cancel, add_zero]
  have hMain :
      ((dot E dD + dot H dB) + finSum N1 (fun e => J e * (Lambda e * dJ e))) +
        m154_joulePower eta J = Y.boundaryFlux H E := by
    let A := dot E dD
    let B := dot H dB
    let C := finSum N1 (fun e => J e * (Lambda e * dJ e))
    let D_term := m154_joulePower eta J
    have hPerm : ((A + B) + C) + D_term = ((D_term + C) + A) + B := by
      calc ((A + B) + C) + D_term
        _ = D_term + ((A + B) + C) := add_comm _ D_term
        _ = D_term + (C + (A + B)) := by rw [add_comm (A + B) C]
        _ = (D_term + C) + (A + B) := (add_assoc D_term C (A + B)).symm
        _ = ((D_term + C) + A) + B := (add_assoc (D_term + C) A B).symm
    exact hPerm.trans h_rearr
  have hIff :
      (((dot E dD + dot H dB) + finSum N1 (fun e => J e * (Lambda e * dJ e))) +
        m154_joulePower eta J = 0) ↔ Y.boundaryFlux H E = 0 := by
    rw [hMain]
  exact ⟨hMain, hIff⟩

-- ============================================================================
-- THEOREM 9: DISCRETE MIDPOINT STOKES POYNTING ENERGY-BREAKING LAW (RESISTIVE)
-- ============================================================================
/-- Using discrete midpoint updates `E_bar = (E1 + E0)/2`, `H_bar = (H1 + H0)/2`,
    `dD = eps * (E1 - E0)`, `dB = mu * (H1 - H0)`, Faraday `curlOp E_bar = -dB`,
    Ampère `curlStar H_bar = J + dD`, and resistive Ohmic conduction `E_bar = eta * J`,
    exact discrete electromagnetic + thermal energy conservation obeys
    `(U_EM_1 - U_EM_0) + P_Joule = boundaryFlux H_bar E_bar`,
    breaking internal energy conservation **if and only if** `boundaryFlux H_bar E_bar ≠ 0`! -/
theorem m154_open_boundary_midpoint_discrete_poynting_breaking {F : Type u} [OrderedField F]
    {N0 N1 N2 : Nat} (Y : m154_OpenTorsionFieldComplex F N0 N1 N2)
    (eps E0 E1 J dD eta : Fin N1 → F) (mu H0 H1 dB : Fin N2 → F)
    (h_dD      : ∀ e : Fin N1, dD e = eps e * (E1 e - E0 e))
    (h_dB      : ∀ f : Fin N2, dB f = mu f * (H1 f - H0 f))
    (h_faraday : ∀ f : Fin N2, Y.curlOp (m154_midpointVec E1 E0) f = -(dB f))
    (h_ampere  : ∀ e : Fin N1, Y.curlStar (m154_midpointVec H1 H0) e = J e + dD e)
    (h_ohm     : ∀ e : Fin N1, m154_midpointVec E1 E0 e = eta e * J e) :
    ((m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0) +
      m154_joulePower eta J =
      Y.boundaryFlux (m154_midpointVec H1 H0) (m154_midpointVec E1 E0)) ∧
    (((m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0) +
      m154_joulePower eta J = 0) ↔
      Y.boundaryFlux (m154_midpointVec H1 H0) (m154_midpointVec E1 E0) = 0) ∧
    (((m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0) +
      m154_joulePower eta J ≠ 0) ↔
      Y.boundaryFlux (m154_midpointVec H1 H0) (m154_midpointVec E1 E0) ≠ 0) := by
  have hDrude0 : ∀ e : Fin N1,
      m154_midpointVec E1 E0 e = eta e * J e + (0 : F) * (0 : F) := by
    intro e
    rw [mul_zero, add_zero]
    exact h_ohm e
  have hContPoyn := (m154_open_boundary_continuum_poynting_breaking_identity Y
    (m154_midpointVec E1 E0) J dD (fun _ => 0) eta (fun _ => 0)
    (m154_midpointVec H1 H0) dB h_faraday h_ampere hDrude0).1
  have hKinZero : finSum N1 (fun e => J e * ((0 : F) * (0 : F))) = 0 := by
    calc finSum N1 (fun e => J e * ((0 : F) * (0 : F)))
      _ = finSum N1 (fun _ => (0 : F)) :=
          finSum_congr (fun e => by rw [mul_zero, mul_zero])
      _ = 0 := finSum_zero N1
  rw [hKinZero, add_zero] at hContPoyn
  have hElecDiff : m154_electricEnergy eps E1 - m154_electricEnergy eps E0 =
      dot (m154_midpointVec E1 E0) dD :=
    m154_quadratic_storage_diff eps E1 E0 dD h_dD
  have hMagDiff : m154_magneticEnergy mu H1 - m154_magneticEnergy mu H0 =
      dot (m154_midpointVec H1 H0) dB :=
    m154_quadratic_storage_diff mu H1 H0 dB h_dB
  have hTotDiff : m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0 =
      dot (m154_midpointVec E1 E0) dD + dot (m154_midpointVec H1 H0) dB := by
    unfold m154_totalEMEnergy
    rw [← sub_add_sub_comm, hElecDiff, hMagDiff]
  have hMain : (m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0) +
      m154_joulePower eta J =
      Y.boundaryFlux (m154_midpointVec H1 H0) (m154_midpointVec E1 E0) := by
    rw [hTotDiff]
    exact hContPoyn
  have hZeroIff : ((m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0) +
      m154_joulePower eta J = 0) ↔
      Y.boundaryFlux (m154_midpointVec H1 H0) (m154_midpointVec E1 E0) = 0 := by
    rw [hMain]
  have hNeIff : ((m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0) +
      m154_joulePower eta J ≠ 0) ↔
      Y.boundaryFlux (m154_midpointVec H1 H0) (m154_midpointVec E1 E0) ≠ 0 := by
    rw [hMain]
  exact ⟨hMain, hZeroIff, hNeIff⟩

-- ============================================================================
-- THEOREM 10: DIELECTRIC / WAVEGUIDE CONDUCTIVITY MIDPOINT POYNTING BREAKING
-- ============================================================================
/-- Dual dielectric/cavity conductivity formulation (`J e = sigma e * E_bar e`, allowing
    non-zero oscillating cavity electric fields `E_bar ≠ 0` when `sigma e = 0` in vacuum):
    `(U_EM_1 - U_EM_0) + P_cond(E_bar) = boundaryFlux H_bar E_bar`. -/
theorem m154_open_boundary_dielectric_conductivity_poynting_breaking
    {F : Type u} [OrderedField F] {N0 N1 N2 : Nat}
    (Y : m154_OpenTorsionFieldComplex F N0 N1 N2)
    (eps E0 E1 J dD sigma : Fin N1 → F) (mu H0 H1 dB : Fin N2 → F)
    (h_dD      : ∀ e : Fin N1, dD e = eps e * (E1 e - E0 e))
    (h_dB      : ∀ f : Fin N2, dB f = mu f * (H1 f - H0 f))
    (h_faraday : ∀ f : Fin N2, Y.curlOp (m154_midpointVec E1 E0) f = -(dB f))
    (h_ampere  : ∀ e : Fin N1, Y.curlStar (m154_midpointVec H1 H0) e = J e + dD e)
    (h_cond    : ∀ e : Fin N1, J e = sigma e * m154_midpointVec E1 E0 e) :
    (m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0) +
      m154_dielectricJoulePower sigma (m154_midpointVec E1 E0) =
      Y.boundaryFlux (m154_midpointVec H1 H0) (m154_midpointVec E1 E0) := by
  let E_bar := m154_midpointVec E1 E0
  let H_bar := m154_midpointVec H1 H0
  have hAdj := Y.open_curl_adjoint H_bar E_bar
  have hL : dot H_bar (Y.curlOp E_bar) = -(dot H_bar dB) := by
    unfold dot
    calc finSum N2 (fun f => H_bar f * Y.curlOp E_bar f)
      _ = finSum N2 (fun f => -(H_bar f * dB f)) :=
          finSum_congr (fun f => by rw [h_faraday f, mul_neg])
      _ = -(finSum N2 (fun f => H_bar f * dB f)) := finSum_neg N2 _
  have hR : dot (Y.curlStar H_bar) E_bar =
      m154_dielectricJoulePower sigma E_bar + dot E_bar dD := by
    unfold dot m154_dielectricJoulePower
    calc finSum N1 (fun e => Y.curlStar H_bar e * E_bar e)
      _ = finSum N1 (fun e => (sigma e * sq (E_bar e)) + (E_bar e * dD e)) := by
          apply finSum_congr
          intro e
          unfold sq
          rw [h_ampere e, add_mul, h_cond e, mul_assoc (sigma e) (E_bar e) (E_bar e),
              mul_comm (dD e) (E_bar e)]
      _ = finSum N1 (fun e => sigma e * sq (E_bar e)) +
          finSum N1 (fun e => E_bar e * dD e) := finSum_add N1 _ _
  have hComb : -(dot H_bar dB) =
      (m154_dielectricJoulePower sigma E_bar + dot E_bar dD) - Y.boundaryFlux H_bar E_bar :=
    hL.symm.trans (hAdj.trans (by rw [hR]))
  have hElecDiff : m154_electricEnergy eps E1 - m154_electricEnergy eps E0 = dot E_bar dD :=
    m154_quadratic_storage_diff eps E1 E0 dD h_dD
  have hMagDiff : m154_magneticEnergy mu H1 - m154_magneticEnergy mu H0 = dot H_bar dB :=
    m154_quadratic_storage_diff mu H1 H0 dB h_dB
  unfold m154_totalEMEnergy
  rw [← sub_add_sub_comm, hElecDiff, hMagDiff]
  calc (dot E_bar dD + dot H_bar dB) + m154_dielectricJoulePower sigma E_bar
    _ = ((m154_dielectricJoulePower sigma E_bar + dot E_bar dD) + dot H_bar dB) := by
        rw [add_comm (dot E_bar dD + dot H_bar dB) (m154_dielectricJoulePower sigma E_bar),
            ← add_assoc]
    _ = (((m154_dielectricJoulePower sigma E_bar + dot E_bar dD) - Y.boundaryFlux H_bar E_bar) +
          Y.boundaryFlux H_bar E_bar) + dot H_bar dB := by rw [sub_add_cancel]
    _ = (-(dot H_bar dB) + Y.boundaryFlux H_bar E_bar) + dot H_bar dB := by rw [← hComb]
    _ = Y.boundaryFlux H_bar E_bar + ((-(dot H_bar dB)) + dot H_bar dB) := by
        rw [add_comm (-(dot H_bar dB)) (Y.boundaryFlux H_bar E_bar), add_assoc]
    _ = Y.boundaryFlux H_bar E_bar := by rw [neg_add_cancel, add_zero]

-- ============================================================================
-- THEOREM 11: SILVER-MÜLLER WAVE-PORT INCIDENT VS RADIATED FLUX DECOMPOSITION
-- ============================================================================
/-- When each open aperture port `b : Fin Nb` with radiation impedance `Z_rad b`
    decomposes into outgoing wave `H_out b` and incoming incident wave `H_inc b` via
    Silver-Müller port relations `H_bnd b = H_out b + H_inc b` and
    `E_bnd b = Z_rad b * (H_out b - H_inc b)`, inward Stokes boundary flux splits into
    exact incident minus outgoing wave power:
    `inwardBoundaryFlux M H E = ∑_{b < Nb} (Z_rad b · H_inc(b)² - Z_rad b · H_out(b)²)`. -/
theorem m154_silver_muller_wave_port_flux_decomposition {F : Type u} [OrderedField F]
    {N0 N1 N2 Nb : Nat} (M : m154_CellularMatrixComplex F N0 N1 N2 Nb)
    (H : Fin N2 → F) (E : Fin N1 → F) (Z_rad H_out H_inc : Fin Nb → F)
    (h_H_port : ∀ b : Fin Nb, m154_traceH M H b = H_out b + H_inc b)
    (h_E_port : ∀ b : Fin Nb, m154_traceE M E b = Z_rad b * (H_out b - H_inc b)) :
    m154_inwardBoundaryFlux M H E =
      finSum Nb (fun b => Z_rad b * sq (H_inc b) - Z_rad b * sq (H_out b)) := by
  unfold m154_inwardBoundaryFlux m154_outwardPoyntingFlux
  rw [← finSum_neg]
  apply finSum_congr
  intro b
  rw [h_H_port b, h_E_port b, m154_wave_port_diff_sq (Z_rad b) (H_out b) (H_inc b), neg_sub]

-- ============================================================================
-- THEOREM 12: PASSIVE RADIATIVE LEAKAGE STRICT ENERGY DECAY WITHOUT RESISTORS
-- ============================================================================
/-- **Radiative Damping Dichotomy (Part I)**:
    In a completely lossless vacuum/dielectric cavity (`∀ e, eta e = 0` and `∀ e, J e = 0`,
    zero resistors and zero internal currents!) terminated by passive radiation impedances
    `E_bnd b = Z_rad b * H_bnd b` (`Z_rad b ≥ 0`), if at least one open aperture port `b0`
    radiates (`0 < Z_rad b0` and `H_bnd b0 ≠ 0`), then internal electromagnetic energy
    STRICTLY DECREASES (`U_EM_1 < U_EM_0`) with `P_Joule = 0`! -/
theorem m154_radiative_leakage_strict_energy_decay_without_resistors
    {F : Type u} [OrderedField F] {N0 N1 N2 Nb : Nat}
    (M : m154_CellularMatrixComplex F N0 N1 N2 Nb)
    (h_stokes : ∀ (f : Fin N2) (e : Fin N1),
      M.D2_curl f e - M.D2_star e f = finSum Nb (fun b => M.B_H b f * M.B_E b e))
    (eps E0 E1 J dD eta : Fin N1 → F) (mu H0 H1 dB : Fin N2 → F)
    (Z_rad : Fin Nb → F) (b0 : Fin Nb)
    (h_dD           : ∀ e : Fin N1, dD e = eps e * (E1 e - E0 e))
    (h_dB           : ∀ f : Fin N2, dB f = mu f * (H1 f - H0 f))
    (h_faraday      : ∀ f : Fin N2, m154_matCurlOp M (m154_midpointVec E1 E0) f = -(dB f))
    (h_ampere       : ∀ e : Fin N1, m154_matCurlStar M (m154_midpointVec H1 H0) e = J e + dD e)
    (h_lossless_eta : ∀ e : Fin N1, eta e = 0)
    (h_lossless_J   : ∀ e : Fin N1, J e = 0)
    (h_rad_bc       : ∀ b : Fin Nb,
      m154_traceE M (m154_midpointVec E1 E0) b =
        Z_rad b * m154_traceH M (m154_midpointVec H1 H0) b)
    (h_Z_nn         : ∀ b : Fin Nb, (0 : F) ≤ Z_rad b)
    (h_Z_pos        : (0 : F) < Z_rad b0)
    (h_H_nz         : m154_traceH M (m154_midpointVec H1 H0) b0 ≠ 0) :
    m154_joulePower eta J = 0 ∧
    m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0 =
      -(finSum Nb (fun b => Z_rad b * sq (m154_traceH M (m154_midpointVec H1 H0) b))) ∧
    m154_totalEMEnergy eps E1 mu H1 < m154_totalEMEnergy eps E0 mu H0 := by
  let Y := m154_mkOpenComplexFromMatrix M h_stokes
  have hCond0 : ∀ e : Fin N1, J e = (0 : F) * m154_midpointVec E1 E0 e := by
    intro e
    rw [h_lossless_J e, zero_mul]
  have hStep := m154_open_boundary_dielectric_conductivity_poynting_breaking Y
    eps E0 E1 J dD (fun _ => 0) mu H0 H1 dB h_dD h_dB h_faraday h_ampere hCond0
  have hDiel0 : m154_dielectricJoulePower (fun _ => (0 : F)) (m154_midpointVec E1 E0) = 0 := by
    unfold m154_dielectricJoulePower
    calc finSum N1 (fun e => (0 : F) * sq (m154_midpointVec E1 E0 e))
      _ = finSum N1 (fun _ => (0 : F)) := finSum_congr (fun e => zero_mul _)
      _ = 0 := finSum_zero N1
  have hJoule0 : m154_joulePower eta J = 0 := by
    unfold m154_joulePower
    calc finSum N1 (fun e => eta e * sq (J e))
      _ = finSum N1 (fun _ => (0 : F)) :=
          finSum_congr (fun e => by rw [h_lossless_eta e, zero_mul])
      _ = 0 := finSum_zero N1
  have hFlux : m154_inwardBoundaryFlux M (m154_midpointVec H1 H0) (m154_midpointVec E1 E0) =
      -(finSum Nb (fun b => Z_rad b * sq (m154_traceH M (m154_midpointVec H1 H0) b))) := by
    unfold m154_inwardBoundaryFlux m154_outwardPoyntingFlux
    apply congrArg Neg.neg
    apply finSum_congr
    intro b
    unfold sq
    rw [h_rad_bc b, ← mul_assoc (m154_traceH M (m154_midpointVec H1 H0) b) (Z_rad b) _,
        mul_comm (m154_traceH M (m154_midpointVec H1 H0) b) (Z_rad b), mul_assoc]
  have hDiff : m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0 =
      -(finSum Nb (fun b => Z_rad b * sq (m154_traceH M (m154_midpointVec H1 H0) b))) := by
    rw [hDiel0, add_zero] at hStep
    exact hStep.trans hFlux
  have hRadPos : (0 : F) <
      finSum Nb (fun b => Z_rad b * sq (m154_traceH M (m154_midpointVec H1 H0) b)) :=
    finSum_pos_of_pos_at Nb _
      (fun b => mul_nonneg (h_Z_nn b) (sq_nonneg _))
      b0
      (OrderedField.mul_pos h_Z_pos (sq_pos_of_ne_zero h_H_nz))
  have hSubPos : (0 : F) <
      m154_totalEMEnergy eps E0 mu H0 - m154_totalEMEnergy eps E1 mu H1 := by
    rw [← neg_sub (m154_totalEMEnergy eps E1 mu H1) (m154_totalEMEnergy eps E0 mu H0),
        hDiff, neg_neg]
    exact hRadPos
  exact ⟨hJoule0, hDiff, lt_of_sub_pos hSubPos⟩

-- ============================================================================
-- THEOREM 13: COHERENT APERTURE SUPER-ACCUMULATION ENERGY GROWTH (`U₁ > U₀`)
-- ============================================================================
/-- **Radiative Damping vs Coherent Super-Accumulation Dichotomy (Part II)**:
    Under Silver-Müller incident wave aperture drive in a lossless, source-free cavity
    (`∀ e, eta e = 0`, `∀ e, J e = 0`), whenever `0 ≤ Z_rad b * H_inc(b)² - Z_rad b * H_out(b)²`
    on all ports and at least one port `b0` has `0 < Z_rad b0` and strict incident dominance
    `H_out(b0)² < H_inc(b0)²`, internal electromagnetic energy STRICTLY GROWS (`U_EM_0 < U_EM_1`)
    without any internal current source `J`! -/
theorem m154_coherent_aperture_super_accumulation_energy_growth
    {F : Type u} [OrderedField F] {N0 N1 N2 Nb : Nat}
    (M : m154_CellularMatrixComplex F N0 N1 N2 Nb)
    (h_stokes : ∀ (f : Fin N2) (e : Fin N1),
      M.D2_curl f e - M.D2_star e f = finSum Nb (fun b => M.B_H b f * M.B_E b e))
    (eps E0 E1 J dD eta : Fin N1 → F) (mu H0 H1 dB : Fin N2 → F)
    (Z_rad H_out H_inc : Fin Nb → F) (b0 : Fin Nb)
    (h_dD           : ∀ e : Fin N1, dD e = eps e * (E1 e - E0 e))
    (h_dB           : ∀ f : Fin N2, dB f = mu f * (H1 f - H0 f))
    (h_faraday      : ∀ f : Fin N2, m154_matCurlOp M (m154_midpointVec E1 E0) f = -(dB f))
    (h_ampere       : ∀ e : Fin N1, m154_matCurlStar M (m154_midpointVec H1 H0) e = J e + dD e)
    (h_lossless_eta : ∀ e : Fin N1, eta e = 0)
    (h_lossless_J   : ∀ e : Fin N1, J e = 0)
    (h_H_port       : ∀ b : Fin Nb, m154_traceH M (m154_midpointVec H1 H0) b = H_out b + H_inc b)
    (h_E_port       : ∀ b : Fin Nb,
      m154_traceE M (m154_midpointVec E1 E0) b = Z_rad b * (H_out b - H_inc b))
    (h_net_nn       : ∀ b : Fin Nb, (0 : F) ≤ Z_rad b * sq (H_inc b) - Z_rad b * sq (H_out b))
    (h_Z_pos        : (0 : F) < Z_rad b0)
    (h_inc_dom      : sq (H_out b0) < sq (H_inc b0)) :
    m154_joulePower eta J = 0 ∧
    m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0 =
      finSum Nb (fun b => Z_rad b * sq (H_inc b) - Z_rad b * sq (H_out b)) ∧
    m154_totalEMEnergy eps E0 mu H0 < m154_totalEMEnergy eps E1 mu H1 := by
  let Y := m154_mkOpenComplexFromMatrix M h_stokes
  have hCond0 : ∀ e : Fin N1, J e = (0 : F) * m154_midpointVec E1 E0 e := by
    intro e
    rw [h_lossless_J e, zero_mul]
  have hStep := m154_open_boundary_dielectric_conductivity_poynting_breaking Y
    eps E0 E1 J dD (fun _ => 0) mu H0 H1 dB h_dD h_dB h_faraday h_ampere hCond0
  have hDiel0 : m154_dielectricJoulePower (fun _ => (0 : F)) (m154_midpointVec E1 E0) = 0 := by
    unfold m154_dielectricJoulePower
    calc finSum N1 (fun e => (0 : F) * sq (m154_midpointVec E1 E0 e))
      _ = finSum N1 (fun _ => (0 : F)) := finSum_congr (fun e => zero_mul _)
      _ = 0 := finSum_zero N1
  have hJoule0 : m154_joulePower eta J = 0 := by
    unfold m154_joulePower
    calc finSum N1 (fun e => eta e * sq (J e))
      _ = finSum N1 (fun _ => (0 : F)) :=
          finSum_congr (fun e => by rw [h_lossless_eta e, zero_mul])
      _ = 0 := finSum_zero N1
  have hPortFlux := m154_silver_muller_wave_port_flux_decomposition M
    (m154_midpointVec H1 H0) (m154_midpointVec E1 E0) Z_rad H_out H_inc h_H_port h_E_port
  have hDiff : m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0 =
      finSum Nb (fun b => Z_rad b * sq (H_inc b) - Z_rad b * sq (H_out b)) := by
    rw [hDiel0, add_zero] at hStep
    exact hStep.trans hPortFlux
  have hPort0Pos : (0 : F) < Z_rad b0 * sq (H_inc b0) - Z_rad b0 * sq (H_out b0) := by
    rw [← mul_sub]
    exact OrderedField.mul_pos h_Z_pos (sub_pos_of_lt h_inc_dom)
  have hGainPos : (0 : F) <
      finSum Nb (fun b => Z_rad b * sq (H_inc b) - Z_rad b * sq (H_out b)) :=
    finSum_pos_of_pos_at Nb _ h_net_nn b0 hPort0Pos
  have hSubPos : (0 : F) <
      m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0 := by
    rw [hDiff]
    exact hGainPos
  exact ⟨hJoule0, hDiff, lt_of_sub_pos hSubPos⟩

-- ============================================================================
-- THEOREM 14: MULTI-STEP TRAJECTORY CUMULATIVE STOKES ENERGY NON-CONSERVATION
-- ============================================================================
/-- Over any `K`-step discrete midpoint electromagnetic trajectory `(E k, H k, J k)`,
    total cumulative electromagnetic energy change plus cumulative Joule heating equals
    cumulative Stokes boundary aperture work, breaking global `K`-step conservation
    **if and only if** cumulative boundary flux is non-zero! -/
theorem m154_multistep_open_trajectory_energy_nonconservation {F : Type u} [OrderedField F]
    {N0 N1 N2 : Nat} (Y : m154_OpenTorsionFieldComplex F N0 N1 N2) (K : Nat)
    (eps eta : Fin N1 → F) (mu : Fin N2 → F)
    (E J dD : Nat → Fin N1 → F) (H dB : Nat → Fin N2 → F)
    (h_dD      : ∀ (k : Nat) (e : Fin N1), dD k e = eps e * (E (k + 1) e - E k e))
    (h_dB      : ∀ (k : Nat) (f : Fin N2), dB k f = mu f * (H (k + 1) f - H k f))
    (h_faraday : ∀ (k : Nat) (f : Fin N2),
      Y.curlOp (m154_midpointVec (E (k + 1)) (E k)) f = -(dB k f))
    (h_ampere  : ∀ (k : Nat) (e : Fin N1),
      Y.curlStar (m154_midpointVec (H (k + 1)) (H k)) e = J k e + dD k e)
    (h_ohm     : ∀ (k : Nat) (e : Fin N1),
      m154_midpointVec (E (k + 1)) (E k) e = eta e * J k e) :
    ((m154_totalEMEnergy eps (E K) mu (H K) - m154_totalEMEnergy eps (E 0) mu (H 0)) +
      cumTrajectorySum (fun k => m154_joulePower eta (J k)) K =
      cumTrajectorySum (fun k =>
        Y.boundaryFlux (m154_midpointVec (H (k + 1)) (H k))
          (m154_midpointVec (E (k + 1)) (E k))) K) ∧
    (((m154_totalEMEnergy eps (E K) mu (H K) - m154_totalEMEnergy eps (E 0) mu (H 0)) +
      cumTrajectorySum (fun k => m154_joulePower eta (J k)) K = 0) ↔
      cumTrajectorySum (fun k =>
        Y.boundaryFlux (m154_midpointVec (H (k + 1)) (H k))
          (m154_midpointVec (E (k + 1)) (E k))) K = 0) := by
  have hStep : ∀ k : Nat,
      (m154_totalEMEnergy eps (E (k + 1)) mu (H (k + 1)) -
        m154_totalEMEnergy eps (E k) mu (H k)) + m154_joulePower eta (J k) =
      Y.boundaryFlux (m154_midpointVec (H (k + 1)) (H k))
        (m154_midpointVec (E (k + 1)) (E k)) :=
    fun k => (m154_open_boundary_midpoint_discrete_poynting_breaking Y
      eps (E k) (E (k + 1)) (J k) (dD k) eta mu (H k) (H (k + 1)) (dB k)
      (h_dD k) (h_dB k) (h_faraday k) (h_ampere k) (h_ohm k)).1
  have hTraj := simulator_trajectory_conservation K
    (fun k => m154_totalEMEnergy eps (E k) mu (H k))
    (fun k => m154_joulePower eta (J k))
    (fun k => Y.boundaryFlux (m154_midpointVec (H (k + 1)) (H k))
      (m154_midpointVec (E (k + 1)) (E k)))
    hStep
  have hIff :
      ((m154_totalEMEnergy eps (E K) mu (H K) - m154_totalEMEnergy eps (E 0) mu (H 0)) +
        cumTrajectorySum (fun k => m154_joulePower eta (J k)) K = 0) ↔
      cumTrajectorySum (fun k =>
        Y.boundaryFlux (m154_midpointVec (H (k + 1)) (H k))
          (m154_midpointVec (E (k + 1)) (E k))) K = 0 := by
    rw [hTraj]
  exact ⟨hTraj, hIff⟩

-- ============================================================================
-- THEOREM 15: COHOMOLOGICAL ORTHOGONALITY OF TORSION & STOKES DEFECTS
-- ============================================================================
/-- On the explicit 2-cell digon cavity matrix family `m154_cavity2CellMatrix tau alpha_ap`
    (`N0=2, N1=2, N2=1, Nb=1`), cochain torsion and Stokes boundary flux evaluate in
    closed form to:
    - `torsionOp H 0 = tau * H 0` and `torsionOp H 1 = (-tau) * H 0`,
    - `inwardBoundaryFlux H E = -(alpha_ap * H 0 * E 1)`,
    proving that charge-continuity breaking (`tau ≠ 0`) and Poynting energy-conservation
    breaking (`alpha_ap ≠ 0`) are completely independent cohomological channels realizing
    all four quadrants `(0, 0)`, `(≠ 0, 0)`, `(0, ≠ 0)`, and `(≠ 0, ≠ 0)`. -/
theorem m154_orthogonality_of_torsion_and_stokes_breaking {F : Type u} [OrderedField F]
    (tau alpha_ap : F) (H : Fin 1 → F) (E : Fin 2 → F) :
    let M := m154_cavity2CellMatrix tau alpha_ap
    m154_matDivOp M (m154_matCurlStar M H) m154_i0 = tau * H m154_f0 ∧
    m154_matDivOp M (m154_matCurlStar M H) m154_i1 = (-tau) * H m154_f0 ∧
    m154_inwardBoundaryFlux M H E = -((alpha_ap * H m154_f0) * E m154_i1) ∧
    dot H (m154_matCurlOp M E) =
      dot (m154_matCurlStar M H) E - (-((alpha_ap * H m154_f0) * E m154_i1)) := by
  intro M
  have hTorId := (m154_matrix_cochain_torsion_emergence M).1
  have hT0 : m154_torsionMatrix M m154_i0 m154_f0 = tau := by
    unfold m154_torsionMatrix
    rw [m154_finSum2_eq]
    show (1 : F) * (-(1 : F)) + (1 : F) * (1 + tau) = tau
    rw [one_mul, one_mul, add_comm (-(1 : F)) (1 + tau), add_comm (1 : F) tau,
        add_assoc tau (1 : F) (-(1 : F)), add_neg_cancel, add_zero]
  have hT1 : m154_torsionMatrix M m154_i1 m154_f0 = -tau := by
    unfold m154_torsionMatrix
    rw [m154_finSum2_eq]
    show (-(1 : F)) * (-(1 : F)) + (-(1 : F)) * (1 + tau) = -tau
    rw [neg_mul_neg, one_mul, neg_mul, one_mul, neg_add, ← add_assoc, add_neg_cancel, zero_add]
  have hDiv0 : m154_matDivOp M (m154_matCurlStar M H) m154_i0 = tau * H m154_f0 := by
    rw [hTorId H m154_i0]
    unfold m154_matTorsionOp
    rw [m154_finSum1_eq, hT0]
  have hDiv1 : m154_matDivOp M (m154_matCurlStar M H) m154_i1 = (-tau) * H m154_f0 := by
    rw [hTorId H m154_i1]
    unfold m154_matTorsionOp
    rw [m154_finSum1_eq, hT1]
  have hFlux : m154_inwardBoundaryFlux M H E = -((alpha_ap * H m154_f0) * E m154_i1) := by
    unfold m154_inwardBoundaryFlux m154_outwardPoyntingFlux m154_traceH m154_traceE
    rw [m154_finSum1_eq, m154_finSum1_eq, m154_finSum2_eq]
    show -((alpha_ap * H m154_f0) * ((0 : F) * E m154_i0 + (1 : F) * E m154_i1)) =
      -((alpha_ap * H m154_f0) * E m154_i1)
    rw [zero_mul, zero_add, one_mul]
  have hStokes := m154_matrix_open_stokes_adjoint_emergence M
    (m154_cavity2Cell_stokes_decomp tau alpha_ap) H E
  rw [hFlux] at hStokes
  exact ⟨hDiv0, hDiv1, hFlux, hStokes⟩

-- ============================================================================
-- THEOREM 16: 2-CELL EXPLICIT DISCRETE CAVITY + APERTURE & TORSION MASTER WITNESS
-- ============================================================================
/-- **2-Cell Rational Master Witness (`N0=2, N1=2, N2=1, Nb=1`)** over an arbitrary
    `OrderedField F`, constructively witnessing:
    (a) Exact `∂² = 0` local charge conservation (`drho 0 + divOp J 0 = 0`) AND exact closed
        Poynting energy conservation (`U_EM_1 = U_EM_0 = 3`) when `tau = 0, alpha_ap = 0`,
    (b) Exact cochain-torsion charge-continuity violation (`drho 0 + divOp J 0 = 6 ≠ 0`) when
        dislocation `tau = 3, H = (2)`, AND exact Proca-London violation (`drho 0 + divOp J 0 = -10 ≠ 0`)
        on the standard nilpotent `tau = 0` complex when `kappa_A = 2, A = (2, 3)` (`divOp A 0 = 5 ≠ 0`),
    (c) Exact self-consistent discrete midpoint Maxwell radiative energy decay WITHOUT resistors
        (`eta = 0`, `tau = 0`, `alpha_ap = 1`, `Z_rad = 1`): `(E0=(3,1), H0=(3)) → (E1=(1,3), H1=(1))`
        instantiating Theorem 12 with `U_EM_0 = 19/2`, `U_EM_1 = 11/2`, `U_EM_1 - U_EM_0 = -4`,
        `U_EM_1 < U_EM_0` while local charge conservation STILL holds (`drho v + divOp J v = 0`!),
    (d) Exact self-consistent discrete midpoint Maxwell coherent aperture super-accumulation
        WITHOUT internal sources (`J = 0, eta = 0`, `H_inc = 2, H_out = 0`):
        `(E0=(-1,-3), H0=(1)) → (E1=(-3,-1), H1=(3))` instantiating Theorem 13 with
        `U_EM_0 = 11/2 < 19/2 = U_EM_1` and `U_EM_1 - U_EM_0 = +4`! -/
theorem m154_de_rham_torsion_poynting_breaking_master_witness
    {F : Type u} [OrderedField F] :
    let eps : Fin 2 → F := m154_vec2 1 1
    let mu  : Fin 1 → F := m154_vec1 1
    let eta0 : Fin 2 → F := m154_vec2 0 0
    let J0   : Fin 2 → F := m154_vec2 0 0
    -- (a) Closed torsion-free cavity (`tau = 0, alpha_ap = 0`)
    let M_closed := m154_cavity2CellMatrix (0 : F) 0
    let Y_closed := m154_mkOpenComplexFromMatrix M_closed (m154_cavity2Cell_stokes_decomp 0 0)
    let E0_cl : Fin 2 → F := m154_vec2 1 (-(1 : F))
    let E1_cl : Fin 2 → F := m154_vec2 (-(1 : F)) 1
    let H0_cl : Fin 1 → F := m154_vec1 2
    let H1_cl : Fin 1 → F := m154_vec1 2
    let dD_cl : Fin 2 → F := m154_vec2 (-(2 : F)) 2
    -- (b) Dislocation torsion (`tau = 3`) & Proca-London (`kappa_A = 2, A = (2, 3)`)
    let M_tor := m154_cavity2CellMatrix (3 : F) 0
    let Y_tor := m154_mkOpenComplexFromMatrix M_tor (m154_cavity2Cell_stokes_decomp 3 0)
    let H_tor : Fin 1 → F := m154_vec1 2
    let J_tor : Fin 2 → F := m154_vec2 (-(1 : F)) 3
    let dD_tor : Fin 2 → F := m154_vec2 (-(1 : F)) (m154_natF 5)
    let drho_tor : Fin 2 → F := m154_matDivOp M_tor dD_tor
    let X_nil := m154_toExperimentalComplex Y_closed
      (fun H v => by
        cases lt_or_eq_of_lt_succ v.isLt with
        | inl hlt1 =>
          cases lt_or_eq_of_lt_succ hlt1 with
          | inl hlt0 => exact False.elim (not_lt_zero hlt0)
          | inr heq0 =>
            have hv0 : v = m154_i0 := fin_eq_of_val_eq heq0
            rw [hv0]
            show m154_matTorsionOp M_closed H m154_i0 = 0
            rw [← (m154_matrix_cochain_torsion_emergence M_closed).1 H m154_i0,
                (m154_orthogonality_of_torsion_and_stokes_breaking (0 : F) 0 H E0_cl).1,
                zero_mul]
        | inr heq1 =>
          have hv1 : v = m154_i1 := fin_eq_of_val_eq heq1
          rw [hv1]
          show m154_matTorsionOp M_closed H m154_i1 = 0
          rw [← (m154_matrix_cochain_torsion_emergence M_closed).1 H m154_i1,
              (m154_orthogonality_of_torsion_and_stokes_breaking (0 : F) 0 H E0_cl).2.1,
              neg_zero, zero_mul])
      (fun H E => by
        show m154_inwardBoundaryFlux M_closed H E = 0
        rw [(m154_orthogonality_of_torsion_and_stokes_breaking (0 : F) 0 H E).2.2.1,
            zero_mul, zero_mul, neg_zero])
    let A_proca : Fin 2 → F := m154_vec2 2 3
    let H_proca : Fin 1 → F := m154_vec1 (m154_natF 6)
    let J_proca : Fin 2 → F := m154_vec2 (-(m154_natF 8)) 0
    let dD_proca : Fin 2 → F := m154_vec2 (-(2 : F)) 0
    let drho_proca : Fin 2 → F := X_nil.divOp dD_proca
    -- (c) Open-aperture radiative decay without resistors (`tau = 0, alpha_ap = 1, Z_rad = 1`)
    let M_open := m154_cavity2CellMatrix (0 : F) 1
    let E0_rad : Fin 2 → F := m154_vec2 3 1
    let E1_rad : Fin 2 → F := m154_vec2 1 3
    let H0_rad : Fin 1 → F := m154_vec1 3
    let H1_rad : Fin 1 → F := m154_vec1 1
    let dD_rad : Fin 2 → F := m154_vec2 (-(2 : F)) 2
    let dB_rad : Fin 1 → F := m154_vec1 (-(2 : F))
    -- (d) Coherent aperture super-accumulation without internal sources (`H_inc = 2, H_out = 0`)
    let E0_coh : Fin 2 → F := m154_vec2 (-(1 : F)) (-(3 : F))
    let E1_coh : Fin 2 → F := m154_vec2 (-(3 : F)) (-(1 : F))
    let H0_coh : Fin 1 → F := m154_vec1 1
    let H1_coh : Fin 1 → F := m154_vec1 3
    let dD_coh : Fin 2 → F := m154_vec2 (-(2 : F)) 2
    let dB_coh : Fin 1 → F := m154_vec1 2
    -- Assertions:
    (Y_closed.divOp dD_cl m154_i0 + Y_closed.divOp J0 m154_i0 = 0) ∧
    (m154_totalEMEnergy eps E0_cl mu H0_cl = 3 ∧
      m154_totalEMEnergy eps E1_cl mu H1_cl = 3) ∧
    ((∀ e : Fin 2, Y_tor.curlStar H_tor e = J_tor e + dD_tor e) ∧
      drho_tor m154_i0 + Y_tor.divOp J_tor m154_i0 = m154_natF 6 ∧
      drho_tor m154_i0 + Y_tor.divOp J_tor m154_i0 ≠ 0) ∧
    ((∀ e : Fin 2, X_nil.curlStar H_proca e = (J_proca e + dD_proca e) + 2 * A_proca e) ∧
      drho_proca m154_i0 + X_nil.divOp J_proca m154_i0 = -(m154_natF 10) ∧
      drho_proca m154_i0 + X_nil.divOp J_proca m154_i0 ≠ 0) ∧
    (∀ v : Fin 2, m154_matDivOp M_open dD_rad v + m154_matDivOp M_open J0 v = 0) ∧
    ((∀ f : Fin 1, m154_matCurlOp M_open (m154_midpointVec E1_rad E0_rad) f = -(dB_rad f)) ∧
      m154_totalEMEnergy eps E0_rad mu H0_rad = m154_natF 19 / 2 ∧
      m154_totalEMEnergy eps E1_rad mu H1_rad = m154_natF 11 / 2 ∧
      m154_totalEMEnergy eps E1_rad mu H1_rad - m154_totalEMEnergy eps E0_rad mu H0_rad = -(4 : F) ∧
      m154_joulePower eta0 J0 = 0 ∧
      m154_totalEMEnergy eps E1_rad mu H1_rad < m154_totalEMEnergy eps E0_rad mu H0_rad) ∧
    ((∀ f : Fin 1, m154_matCurlOp M_open (m154_midpointVec E1_coh E0_coh) f = -(dB_coh f)) ∧
      (∀ e : Fin 2, m154_matCurlStar M_open (m154_midpointVec H1_coh H0_coh) e = J0 e + dD_coh e) ∧
      m154_totalEMEnergy eps E0_coh mu H0_coh = m154_natF 11 / 2 ∧
      m154_totalEMEnergy eps E1_coh mu H1_coh = m154_natF 19 / 2 ∧
      m154_totalEMEnergy eps E1_coh mu H1_coh - m154_totalEMEnergy eps E0_coh mu H0_coh = 4 ∧
      m154_totalEMEnergy eps E0_coh mu H0_coh < m154_totalEMEnergy eps E1_coh mu H1_coh) := by
  intro eps mu eta0 J0 M_closed Y_closed E0_cl E1_cl H0_cl H1_cl dD_cl
    M_tor Y_tor H_tor J_tor dD_tor drho_tor X_nil A_proca H_proca J_proca dD_proca drho_proca
    M_open E0_rad E1_rad H0_rad H1_rad dD_rad dB_rad
    E0_coh E1_coh H0_coh H1_coh dD_coh dB_coh
  have h1_nat : (m154_natF 1 : F) = 1 := by
    have h : (m154_natF 1 : F) = 0 + 1 := rfl
    rw [h, zero_add]
  have h2_nat : (m154_natF 2 : F) = 2 := by
    have h : (m154_natF 2 : F) = m154_natF 1 + 1 := rfl
    rw [h, h1_nat]
    rfl
  have h3_nat : (m154_natF 3 : F) = 3 := by
    have h : (m154_natF 3 : F) = m154_natF 2 + 1 := rfl
    rw [h, h2_nat]
    rfl
  have h4_nat : (m154_natF 4 : F) = 4 := by
    have h : (m154_natF 4 : F) = m154_natF 3 + 1 := rfl
    rw [h, h3_nat]
    exact add_assoc ((1 : F) + 1) 1 1
  -- (a) Closed cavity charge & energy conservation
  have hAmpCl : ∀ e : Fin 2, Y_closed.curlStar H0_cl e = J0 e + dD_cl e := by
    apply m154_forall_fin2
    · show finSum 1 (fun f => M_closed.D2_star m154_i0 f * H0_cl f) = 0 + (-(2 : F))
      rw [m154_finSum1_eq]
      show (-(1 : F)) * 2 = 0 + (-(2 : F))
      rw [neg_mul, one_mul, zero_add]
    · show finSum 1 (fun f => M_closed.D2_star m154_i1 f * H0_cl f) = 0 + 2
      rw [m154_finSum1_eq]
      show ((1 : F) + 0) * 2 = 0 + 2
      rw [add_zero, one_mul, zero_add]
  have hClosedCont : Y_closed.divOp dD_cl m154_i0 + Y_closed.divOp J0 m154_i0 = 0 := by
    have h := (m154_torsion_charge_continuity_breaking_iff Y_closed H0_cl J0 dD_cl
      (Y_closed.divOp dD_cl) hAmpCl (fun _ => rfl)).1 m154_i0
    rw [h]
    show m154_matTorsionOp M_closed H0_cl m154_i0 = 0
    rw [← (m154_matrix_cochain_torsion_emergence M_closed).1 H0_cl m154_i0,
        (m154_orthogonality_of_torsion_and_stokes_breaking (0 : F) 0 H0_cl E0_cl).1,
        zero_mul]
  have hSq1 : sq (1 : F) = 1 := mul_one 1
  have hSqNeg1 : sq (-(1 : F)) = 1 := by
    unfold sq
    rw [neg_mul_neg, mul_one]
  have hSq2 : sq (2 : F) = 4 := by
    unfold sq
    rw [← h2_nat, ← m154_natF_mul 2 2, h4_nat]
  have hSq3 : sq (3 : F) = m154_natF 9 := by
    unfold sq
    rw [← h3_nat, ← m154_natF_mul 3 3]
  have hSqNeg3 : sq (-(3 : F)) = m154_natF 9 := by
    unfold sq
    rw [neg_mul_neg]
    exact hSq3
  have hHalfPlusHalf : (1 : F) / 2 + (1 : F) / 2 = 1 := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [add_mul, div_mul_cancel 1 two_ne_zero, one_mul]
    rfl
  have hFourDiv2 : (4 : F) / 2 = 2 := by
    have h4eq : (4 : F) = 2 * 2 := hSq2.symm
    rw [h4eq, mul_div_cancel_right 2 two_ne_zero]
  have hU0_cl : m154_totalEMEnergy eps E0_cl mu H0_cl = 3 := by
    unfold m154_totalEMEnergy m154_electricEnergy m154_magneticEnergy
    rw [m154_finSum2_eq, m154_finSum1_eq]
    show ((1 * sq (1 : F)) / 2 + (1 * sq (-(1 : F))) / 2) + (1 * sq (2 : F)) / 2 = 3
    rw [hSq1, hSqNeg1, hSq2, one_mul, one_mul, hHalfPlusHalf, hFourDiv2, add_comm (1 : F) 2]
    rfl
  have hU1_cl : m154_totalEMEnergy eps E1_cl mu H1_cl = 3 := by
    unfold m154_totalEMEnergy m154_electricEnergy m154_magneticEnergy
    rw [m154_finSum2_eq, m154_finSum1_eq]
    show ((1 * sq (-(1 : F))) / 2 + (1 * sq (1 : F)) / 2) + (1 * sq (2 : F)) / 2 = 3
    rw [hSqNeg1, hSq1, hSq2, one_mul, one_mul, hHalfPlusHalf, hFourDiv2, add_comm (1 : F) 2]
    rfl
  -- (b1) Dislocation torsion charge-continuity breaking (`tau = 3, H = (2) -> 6 ≠ 0`)
  have hAmpTor : ∀ e : Fin 2, Y_tor.curlStar H_tor e = J_tor e + dD_tor e := by
    apply m154_forall_fin2
    · show finSum 1 (fun f => M_tor.D2_star m154_i0 f * H_tor f) = (-(1 : F)) + (-(1 : F))
      rw [m154_finSum1_eq]
      show (-(1 : F)) * 2 = (-(1 : F)) + (-(1 : F))
      rw [neg_mul, one_mul, ← neg_add]
      rfl
    · show finSum 1 (fun f => M_tor.D2_star m154_i1 f * H_tor f) = 3 + m154_natF 5
      rw [m154_finSum1_eq]
      show ((1 : F) + 3) * 2 = 3 + m154_natF 5
      have h1p3 : (1 : F) + 3 = m154_natF 4 := by
        rw [← h1_nat, ← h3_nat, ← m154_natF_add 1 3]
      rw [h1p3, ← h2_nat, ← m154_natF_mul 4 2, ← h3_nat, ← m154_natF_add 3 5]
  have hTorVal : drho_tor m154_i0 + Y_tor.divOp J_tor m154_i0 = m154_natF 6 := by
    have h := (m154_torsion_charge_continuity_breaking_iff Y_tor H_tor J_tor dD_tor drho_tor
      hAmpTor (fun _ => rfl)).1 m154_i0
    rw [h]
    show m154_matTorsionOp M_tor H_tor m154_i0 = m154_natF 6
    rw [← (m154_matrix_cochain_torsion_emergence M_tor).1 H_tor m154_i0,
        (m154_orthogonality_of_torsion_and_stokes_breaking (3 : F) 0 H_tor E0_cl).1]
    show (3 : F) * 2 = m154_natF 6
    rw [← h3_nat, ← h2_nat, ← m154_natF_mul 3 2]
  have hTorNz : drho_tor m154_i0 + Y_tor.divOp J_tor m154_i0 ≠ 0 := by
    rw [hTorVal]
    exact ne_of_gt (m154_natF_succ_pos 5)
  -- (b2) Proca-London continuity breaking on nilpotent `X_nil` (`kappa_A = 2, divOp A 0 = 5 -> -10 ≠ 0`)
  have hProcaAmp : ∀ e : Fin 2, X_nil.curlStar H_proca e = (J_proca e + dD_proca e) + 2 * A_proca e := by
    apply m154_forall_fin2
    · show finSum 1 (fun f => M_closed.D2_star m154_i0 f * H_proca f) =
          ((-(m154_natF 8)) + (-(2 : F))) + 2 * 2
      rw [m154_finSum1_eq]
      show (-(1 : F)) * m154_natF 6 = ((-(m154_natF 8)) + (-(2 : F))) + 2 * 2
      have h8p2 : (m154_natF 8 : F) + 2 = m154_natF 6 + 4 := by
        rw [← h2_nat, ← h4_nat, ← m154_natF_add 8 2, ← m154_natF_add 6 4]
      rw [neg_mul, one_mul, ← neg_add, h8p2, neg_add, ← hSq2]
      unfold sq
      rw [add_assoc, neg_add_cancel, add_zero]
    · show finSum 1 (fun f => M_closed.D2_star m154_i1 f * H_proca f) = ((0 : F) + 0) + 2 * 3
      rw [m154_finSum1_eq]
      show ((1 : F) + 0) * m154_natF 6 = ((0 : F) + 0) + 2 * 3
      rw [add_zero, one_mul, add_zero, zero_add, ← h2_nat, ← h3_nat, ← m154_natF_mul 2 3]
  have hProcaLaw := (m154_proca_axion_ampere_continuity_breaking X_nil
    H_proca J_proca dD_proca A_proca drho_proca 2
    (m154_matrix_cochain_torsion_emergence M_closed).2.2
    hProcaAmp (fun _ => rfl)).1 m154_i0
  have hDivA : X_nil.divOp A_proca m154_i0 = m154_natF 5 := by
    show m154_matDivOp M_closed A_proca m154_i0 = m154_natF 5
    unfold m154_matDivOp
    rw [m154_finSum2_eq]
    show (1 : F) * 2 + (1 : F) * 3 = m154_natF 5
    rw [one_mul, one_mul, ← h2_nat, ← h3_nat, ← m154_natF_add 2 3]
  have hProcaVal : drho_proca m154_i0 + X_nil.divOp J_proca m154_i0 = -(m154_natF 10) := by
    rw [hProcaLaw, hDivA, ← h2_nat, ← m154_natF_mul 2 5]
  have hProcaNz : drho_proca m154_i0 + X_nil.divOp J_proca m154_i0 ≠ 0 := by
    rw [hProcaVal]
    intro h0
    exact ne_of_gt (m154_natF_succ_pos 9) (eq_zero_of_neg_eq_zero h0)
  -- (c) Open-aperture radiative decay without resistors via Theorem 12
  have h1p3_eq_4 : (1 : F) + 3 = 4 := by
    rw [← h1_nat, ← h3_nat, ← m154_natF_add 1 3, h4_nat]
  have h3p1_eq_4 : (3 : F) + 1 = 4 := by
    rw [add_comm (3 : F) 1, h1p3_eq_4]
  have h1m3 : (1 : F) - 3 = -(2 : F) := by
    have h3eq : (3 : F) = 1 + 2 := by
      rw [← h1_nat, ← h2_nat, ← m154_natF_add 1 2, h3_nat]
    rw [h3eq, sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]
  have h3m1 : (3 : F) - 1 = 2 := by
    rw [← neg_sub (1 : F) 3, h1m3, neg_neg]
  have hMidE_rad0 : m154_midpointVec E1_rad E0_rad m154_i0 = 2 := by
    unfold m154_midpointVec
    show ((1 : F) + 3) / 2 = 2
    rw [h1p3_eq_4, hFourDiv2]
  have hMidE_rad1 : m154_midpointVec E1_rad E0_rad m154_i1 = 2 := by
    unfold m154_midpointVec
    show ((3 : F) + 1) / 2 = 2
    rw [h3p1_eq_4, hFourDiv2]
  have hMidH_rad : m154_midpointVec H1_rad H0_rad m154_f0 = 2 := by
    unfold m154_midpointVec
    show ((1 : F) + 3) / 2 = 2
    rw [h1p3_eq_4, hFourDiv2]
  have hdD_rad_ok : ∀ e : Fin 2, dD_rad e = eps e * (E1_rad e - E0_rad e) := by
    apply m154_forall_fin2
    · show -(2 : F) = 1 * ((1 : F) - 3)
      rw [one_mul, h1m3]
    · show (2 : F) = 1 * ((3 : F) - 1)
      rw [one_mul, h3m1]
  have hdB_rad_ok : ∀ f : Fin 1, dB_rad f = mu f * (H1_rad f - H0_rad f) := by
    apply m154_forall_fin1
    show -(2 : F) = 1 * ((1 : F) - 3)
    rw [one_mul, h1m3]
  have hFar_rad : ∀ f : Fin 1, m154_matCurlOp M_open (m154_midpointVec E1_rad E0_rad) f = -(dB_rad f) := by
    apply m154_forall_fin1
    unfold m154_matCurlOp
    rw [m154_finSum2_eq, hMidE_rad0, hMidE_rad1]
    show (-(1 : F)) * 2 + (((1 : F) + 0) + 1) * 2 = -(-(2 : F))
    rw [add_zero, neg_mul, one_mul, add_mul, one_mul, ← add_assoc, neg_add_cancel, zero_add, neg_neg]
  have hAmp_rad : ∀ e : Fin 2, m154_matCurlStar M_open (m154_midpointVec H1_rad H0_rad) e = J0 e + dD_rad e := by
    apply m154_forall_fin2
    · unfold m154_matCurlStar
      rw [m154_finSum1_eq, hMidH_rad]
      show (-(1 : F)) * 2 = 0 + (-(2 : F))
      rw [neg_mul, one_mul, zero_add]
    · unfold m154_matCurlStar
      rw [m154_finSum1_eq, hMidH_rad]
      show ((1 : F) + 0) * 2 = 0 + 2
      rw [add_zero, one_mul, zero_add]
  have hEta0_all : ∀ e : Fin 2, eta0 e = 0 := m154_forall_fin2 rfl rfl
  have hJ0_all : ∀ e : Fin 2, J0 e = 0 := m154_forall_fin2 rfl rfl
  have hTraceH_rad : m154_traceH M_open (m154_midpointVec H1_rad H0_rad) m154_f0 = 2 := by
    unfold m154_traceH
    rw [m154_finSum1_eq, hMidH_rad]
    exact one_mul 2
  have hTraceE_rad : m154_traceE M_open (m154_midpointVec E1_rad E0_rad) m154_f0 = 2 := by
    unfold m154_traceE
    rw [m154_finSum2_eq, hMidE_rad0, hMidE_rad1]
    show (0 : F) * 2 + (1 : F) * 2 = 2
    rw [zero_mul, zero_add, one_mul]
  have hRadBC : ∀ b : Fin 1,
      m154_traceE M_open (m154_midpointVec E1_rad E0_rad) b =
        (m154_vec1 (1 : F) b) * m154_traceH M_open (m154_midpointVec H1_rad H0_rad) b := by
    apply m154_forall_fin1
    rw [hTraceE_rad, hTraceH_rad]
    exact (one_mul (2 : F)).symm
  have hRadThm := m154_radiative_leakage_strict_energy_decay_without_resistors
    M_open (m154_cavity2Cell_stokes_decomp 0 1)
    eps E0_rad E1_rad J0 dD_rad eta0 mu H0_rad H1_rad dB_rad
    (m154_vec1 1) m154_f0
    hdD_rad_ok hdB_rad_ok hFar_rad hAmp_rad hEta0_all hJ0_all hRadBC
    (m154_forall_fin1 (le_of_lt m154_zero_lt_one))
    m154_zero_lt_one
    (by rw [hTraceH_rad]; exact two_ne_zero)
  have hRadDiff : m154_totalEMEnergy eps E1_rad mu H1_rad -
      m154_totalEMEnergy eps E0_rad mu H0_rad = -(4 : F) := by
    rw [hRadThm.2.1, m154_finSum1_eq, hTraceH_rad]
    show -((1 : F) * sq (2 : F)) = -(4 : F)
    rw [one_mul, hSq2]
  have hRadCont : ∀ v : Fin 2, m154_matDivOp M_open dD_rad v + m154_matDivOp M_open J0 v = 0 := by
    apply m154_forall_fin2
    · unfold m154_matDivOp
      rw [m154_finSum2_eq, m154_finSum2_eq]
      show ((1 : F) * (-(2 : F)) + (1 : F) * 2) + ((1 : F) * 0 + (1 : F) * 0) = 0
      rw [one_mul, one_mul, neg_add_cancel, mul_zero, add_zero, add_zero]
    · unfold m154_matDivOp
      rw [m154_finSum2_eq, m154_finSum2_eq]
      show ((-(1 : F)) * (-(2 : F)) + (-(1 : F)) * 2) + ((-(1 : F)) * 0 + (-(1 : F)) * 0) = 0
      rw [neg_mul_neg, one_mul, neg_mul, one_mul, add_neg_cancel, mul_zero, add_zero, add_zero]
  have hAddDiv2 : ∀ (a b : F), a / 2 + b / 2 = (a + b) / 2 := by
    intro a b
    rw [div_eq_mul_inv a 2, div_eq_mul_inv b 2, ← add_mul, ← div_eq_mul_inv]
  have hU0_rad : m154_totalEMEnergy eps E0_rad mu H0_rad = m154_natF 19 / 2 := by
    unfold m154_totalEMEnergy m154_electricEnergy m154_magneticEnergy
    rw [m154_finSum2_eq, m154_finSum1_eq]
    show ((1 * sq (3 : F)) / 2 + (1 * sq (1 : F)) / 2) + (1 * sq (3 : F)) / 2 = m154_natF 19 / 2
    rw [hSq3, hSq1, one_mul, one_mul, hAddDiv2, hAddDiv2, ← h1_nat,
        ← m154_natF_add 9 1, ← m154_natF_add 10 9]
  have hU1_rad : m154_totalEMEnergy eps E1_rad mu H1_rad = m154_natF 11 / 2 := by
    unfold m154_totalEMEnergy m154_electricEnergy m154_magneticEnergy
    rw [m154_finSum2_eq, m154_finSum1_eq]
    show ((1 * sq (1 : F)) / 2 + (1 * sq (3 : F)) / 2) + (1 * sq (1 : F)) / 2 = m154_natF 11 / 2
    rw [hSq1, hSq3, one_mul, one_mul, hAddDiv2, hAddDiv2, ← h1_nat,
        ← m154_natF_add 1 9, ← m154_natF_add 10 1]
  -- (d) Coherent aperture super-accumulation without internal sources via Theorem 13
  have hNeg4Div2 : (-(4 : F)) / 2 = -(2 : F) := by
    rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv, hFourDiv2]
  have hMidE_coh0 : m154_midpointVec E1_coh E0_coh m154_i0 = -(2 : F) := by
    unfold m154_midpointVec
    show ((-(3 : F)) + (-(1 : F))) / 2 = -(2 : F)
    rw [← neg_add, h3p1_eq_4, hNeg4Div2]
  have hMidE_coh1 : m154_midpointVec E1_coh E0_coh m154_i1 = -(2 : F) := by
    unfold m154_midpointVec
    show ((-(1 : F)) + (-(3 : F))) / 2 = -(2 : F)
    rw [← neg_add, h1p3_eq_4, hNeg4Div2]
  have hMidH_coh : m154_midpointVec H1_coh H0_coh m154_f0 = 2 := by
    unfold m154_midpointVec
    show ((3 : F) + 1) / 2 = 2
    rw [h3p1_eq_4, hFourDiv2]
  have hdD_coh_ok : ∀ e : Fin 2, dD_coh e = eps e * (E1_coh e - E0_coh e) := by
    apply m154_forall_fin2
    · show -(2 : F) = 1 * ((-(3 : F)) - (-(1 : F)))
      rw [one_mul, sub_eq_add_neg, neg_neg, add_comm (-(3 : F)) 1, ← sub_eq_add_neg, h1m3]
    · show (2 : F) = 1 * ((-(1 : F)) - (-(3 : F)))
      rw [one_mul, sub_eq_add_neg, neg_neg, add_comm (-(1 : F)) 3, ← sub_eq_add_neg, h3m1]
  have hdB_coh_ok : ∀ f : Fin 1, dB_coh f = mu f * (H1_coh f - H0_coh f) := by
    apply m154_forall_fin1
    show (2 : F) = 1 * ((3 : F) - 1)
    rw [one_mul, h3m1]
  have hFar_coh : ∀ f : Fin 1, m154_matCurlOp M_open (m154_midpointVec E1_coh E0_coh) f = -(dB_coh f) := by
    apply m154_forall_fin1
    unfold m154_matCurlOp
    rw [m154_finSum2_eq, hMidE_coh0, hMidE_coh1]
    show (-(1 : F)) * (-(2 : F)) + (((1 : F) + 0) + 1) * (-(2 : F)) = -(2 : F)
    rw [add_zero, neg_mul_neg, one_mul, add_mul, one_mul, ← add_assoc, add_neg_cancel, zero_add]
  have hAmp_coh : ∀ e : Fin 2, m154_matCurlStar M_open (m154_midpointVec H1_coh H0_coh) e = J0 e + dD_coh e := by
    apply m154_forall_fin2
    · unfold m154_matCurlStar
      rw [m154_finSum1_eq, hMidH_coh]
      show (-(1 : F)) * 2 = 0 + (-(2 : F))
      rw [neg_mul, one_mul, zero_add]
    · unfold m154_matCurlStar
      rw [m154_finSum1_eq, hMidH_coh]
      show ((1 : F) + 0) * 2 = 0 + 2
      rw [add_zero, one_mul, zero_add]
  have hHport_coh : ∀ b : Fin 1,
      m154_traceH M_open (m154_midpointVec H1_coh H0_coh) b =
        m154_vec1 (0 : F) b + m154_vec1 (2 : F) b := by
    apply m154_forall_fin1
    unfold m154_traceH
    rw [m154_finSum1_eq, hMidH_coh]
    show (1 : F) * 2 = 0 + 2
    rw [one_mul, zero_add]
  have hEport_coh : ∀ b : Fin 1,
      m154_traceE M_open (m154_midpointVec E1_coh E0_coh) b =
        m154_vec1 (1 : F) b * (m154_vec1 (0 : F) b - m154_vec1 (2 : F) b) := by
    apply m154_forall_fin1
    unfold m154_traceE
    rw [m154_finSum2_eq, hMidE_coh0, hMidE_coh1]
    show (0 : F) * (-(2 : F)) + (1 : F) * (-(2 : F)) = (1 : F) * ((0 : F) - 2)
    rw [zero_mul, zero_add, sub_eq_add_neg, zero_add]
  have hSq0 : sq (0 : F) = 0 := mul_zero 0
  have hNetNN_coh : ∀ b : Fin 1,
      (0 : F) ≤ m154_vec1 (1 : F) b * sq (m154_vec1 (2 : F) b) -
        m154_vec1 (1 : F) b * sq (m154_vec1 (0 : F) b) := by
    apply m154_forall_fin1
    show (0 : F) ≤ (1 : F) * sq (2 : F) - (1 : F) * sq (0 : F)
    rw [hSq2, hSq0, one_mul, mul_zero, sub_zero]
    exact le_of_lt four_pos
  have hIncDom_coh : sq (m154_vec1 (0 : F) m154_f0) < sq (m154_vec1 (2 : F) m154_f0) := by
    show sq (0 : F) < sq (2 : F)
    rw [hSq0, hSq2]
    exact four_pos
  have hCohThm := m154_coherent_aperture_super_accumulation_energy_growth
    M_open (m154_cavity2Cell_stokes_decomp 0 1)
    eps E0_coh E1_coh J0 dD_coh eta0 mu H0_coh H1_coh dB_coh
    (m154_vec1 1) (m154_vec1 0) (m154_vec1 2) m154_f0
    hdD_coh_ok hdB_coh_ok hFar_coh hAmp_coh hEta0_all hJ0_all
    hHport_coh hEport_coh hNetNN_coh m154_zero_lt_one hIncDom_coh
  have hCohDiff : m154_totalEMEnergy eps E1_coh mu H1_coh -
      m154_totalEMEnergy eps E0_coh mu H0_coh = 4 := by
    rw [hCohThm.2.1, m154_finSum1_eq]
    show (1 : F) * sq (2 : F) - (1 : F) * sq (0 : F) = 4
    rw [hSq2, hSq0, one_mul, mul_zero, sub_zero]
  have hU0_coh : m154_totalEMEnergy eps E0_coh mu H0_coh = m154_natF 11 / 2 := by
    unfold m154_totalEMEnergy m154_electricEnergy m154_magneticEnergy
    rw [m154_finSum2_eq, m154_finSum1_eq]
    show ((1 * sq (-(1 : F))) / 2 + (1 * sq (-(3 : F))) / 2) + (1 * sq (1 : F)) / 2 =
      m154_natF 11 / 2
    rw [hSqNeg1, hSqNeg3, hSq1, one_mul, one_mul, hAddDiv2, hAddDiv2, ← h1_nat,
        ← m154_natF_add 1 9, ← m154_natF_add 10 1]
  have hU1_coh : m154_totalEMEnergy eps E1_coh mu H1_coh = m154_natF 19 / 2 := by
    unfold m154_totalEMEnergy m154_electricEnergy m154_magneticEnergy
    rw [m154_finSum2_eq, m154_finSum1_eq]
    show ((1 * sq (-(3 : F))) / 2 + (1 * sq (-(1 : F))) / 2) + (1 * sq (3 : F)) / 2 =
      m154_natF 19 / 2
    rw [hSqNeg3, hSqNeg1, hSq3, one_mul, one_mul, hAddDiv2, hAddDiv2, ← h1_nat,
        ← m154_natF_add 9 1, ← m154_natF_add 10 9]
  exact ⟨hClosedCont, ⟨hU0_cl, hU1_cl⟩, ⟨hAmpTor, hTorVal, hTorNz⟩,
    ⟨hProcaAmp, hProcaVal, hProcaNz⟩, hRadCont,
    ⟨hFar_rad, hU0_rad, hU1_rad, hRadDiff, hRadThm.1, hRadThm.2.2⟩,
    ⟨hFar_coh, hAmp_coh, hU0_coh, hU1_coh, hCohDiff, hCohThm.2.2⟩⟩

end M154DeRhamTorsionAndOpenBoundaryPoyntingBreakingModule
