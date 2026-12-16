#!/usr/bin/env python3
"""
Turn 7 Analytical Jacobian, Conditioning & Discrete Quantum/MEMS Conservation Oracle Suite
==========================================================================================
Subagent 6: Quantum Josephson & MEMS Electromechanical MNA Jacobian Oracle Auditor

Audits against BOTH an 80-digit `decimal.Decimal` oracle (computed internally at 105-digit
working precision) AND central finite differences (`eps = 1e-7` 2-point central FD in Decimal
and float64 + 6th-order Richardson central FD in pure `float64`) the exact MNA residual
blocks, analytical Jacobians, power-of-two equilibrated LU conditioning (`pow2Scale`),
Schur-complement eliminations, topological C-V loop checks (`validateCircuit`), and
discrete energy conservation laws for:

  1. Cancellation-Free Trigonometric `sinc(u) = sin(u)/u` & `dsinc(u) = d/du[sin(u)/u]`
     + RCSJ Josephson Junction MNA Stamps:
     - Exact 2-zone Maclaurin-Horner / trig evaluation achieving < 5e-16 error globally
       across |u| in [0, 1e4] vs naive `(u*cos(u) - sin(u))/u^2` (100% loss for |u| <= 1e-8).
     - Universal envelope theorem `sinc(u)^2 + dsinc(u)^2 <= 1` for all u in R, proving
       `|G_sc(v_J_bar)| <= (dt / (2 * phi0_red)) * I_c` and unconditional positivity
       `G_CJ + G_N + G_sc > 0` whenever `dt < 2 / omega_p` (`omega_p = sqrt(I_c / (phi0_red * C_J))`).
     - Exact comparison of ALL FOUR RCSJ MNA formulations:
         (A) Zero-extra-row Nodal-Eliminated 2x2 symmetric KCL stamp (`i_J_bar(v_J_bar)`),
         (B) Volt-scaled (n+1)-variable 3x3 stamp:
             `f_phi_volt = (phi0_red / dt) * (varphi_1 - varphi_prev) - (phi_u_bar - phi_v_bar) = 0`,
         (C) Dimensionless-radian (n+1)-variable 3x3 stamp:
             `f_phi_rad  = (varphi_1 - varphi_prev) - (dt / phi0_red) * (phi_u_bar - phi_v_bar) = 0`,
         (D) Parallel-decomposed stamp (`Capacitor(C_J)` + `Resistor(1/G_N)` + pure supercurrent 2x2),
       under BOTH row-first `pow2Scale` (Python `_solve_equilibrated`) AND column-first `pow2Scale`
       (JavaScript `factorEquilibratedLU`), Schur elimination, and topological `validateCircuit`.

  2. Coupled Electrostatic MEMS Variable-Gap Actuator + C^2 Quartic Dielectric Stop-Bumper:
     - Exact division-by-zero-free 4-regime secant force `F_stop_bar(x0, x1)` and derivative
       `dF_stop_bar/dx1` for `U_stop(x) = 0.25 * k_stop * max(0, x - x_stop)^4`, verified across
       free flight, sustained contact (`x1 == x0`), impact threshold crossing (`x0 < x_stop < x1`),
       and rebound release crossing (`x1 < x_stop < x0`), with global C^2 smoothness across `x_stop`.
     - Exact symmetric Itoh-Abe / Gonzalez discrete gradient in charge-position `(q, x)` coordinates
       for `U_elec(q, x) = 0.5 * S(x) * q^2` with `S(x) = (g0 - x) / (eps*A + C_p*(g0 - x))`:
         `v_bar = 0.5 * (S(x0) + S(x1)) * 0.5 * (q0 + q1)`,
         `F_elec_bar = -((S(x1) - S(x0)) / (x1 - x0)) * 0.25 * (q0^2 + q1^2)` (analytic, zero division by `x1 - x0`!).
     - Exact verification of:
         (A) Full 5x5 coupled Jacobian wrt `(phi_u_bar, phi_v_bar, q1, x1, u1)`,
         (B) Kinematically-eliminated 4x4 MNA Jacobian wrt `(phi_u_bar, phi_v_bar, q1, x1)`,
             3x3 branch Jacobian wrt `(v_bar, q1, x1)`, and 2x2 internal Jacobian wrt `(q1, x1)`
             using `u_bar = (x1 - x0) / dt` and `u1(x1) = (2 / dt) * (x1 - x0) - u0`,
         (C) Local 2x2 Schur-eliminated nodal stamp and `pow2Scale` conditioning,
         (D) Dynamic pull-in, snap-down, bumper-impact, hold, and release transient with
             machine-precision electromechanical First-Law energy conservation (< 1e-15 relative).

  3. Combined Multi-Physics Quantum-Electromechanical RLC + Josephson + MEMS MNA System Audit.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from decimal import Decimal, ROUND_HALF_EVEN, getcontext
from typing import Callable, List, Sequence, Tuple

import numpy as np

# Use 105-digit working precision so 80-digit Decimal oracle comparisons have >25 guard digits
getcontext().prec = 105


# =============================================================================
# 0. Exact SI 2019 Physical Constants & 105-Digit Decimal Trigonometric Oracle
# =============================================================================

H_PLANCK_STR = "6.62607015e-34"      # Exact SI 2019 Planck constant [J*s]
E_CHARGE_STR = "1.602176634e-19"     # Exact SI 2019 elementary charge [C]
C_LIGHT_STR = "299792458"            # Exact SI vacuum speed of light [m/s]


def _compute_decimal_pi() -> Decimal:
    """Computes pi to full Decimal context precision (105 digits) via Machin's formula."""
    def _atan_inv(m: int) -> Decimal:
        m_d = Decimal(m)
        m2 = Decimal(m * m)
        term = Decimal(1) / m_d
        total = term
        k = 1
        while True:
            term = -term / m2
            contrib = term / Decimal(2 * k + 1)
            if contrib == 0:
                break
            total += contrib
            k += 1
        return total

    return Decimal(4) * (Decimal(4) * _atan_inv(5) - _atan_inv(239))


DEC_PI: Decimal = _compute_decimal_pi()
DEC_TWO_PI: Decimal = Decimal(2) * DEC_PI
DEC_HALF_PI: Decimal = DEC_PI / Decimal(2)
DEC_QUARTER_PI: Decimal = DEC_PI / Decimal(4)

DEC_H_PLANCK: Decimal = Decimal(H_PLANCK_STR)
DEC_E_CHARGE: Decimal = Decimal(E_CHARGE_STR)
DEC_PHI0_FLUX_QUANTUM: Decimal = DEC_H_PLANCK / (Decimal(2) * DEC_E_CHARGE)          # Phi_0 = h / (2e)
DEC_PHI0_RED: Decimal = DEC_PHI0_FLUX_QUANTUM / DEC_TWO_PI                           # varphi_0 = hbar / (2e)

H_PLANCK: float = float(DEC_H_PLANCK)
E_CHARGE: float = float(DEC_E_CHARGE)
PHI0_FLUX_QUANTUM: float = float(DEC_PHI0_FLUX_QUANTUM)                              # ~2.0678338484619295e-15 Wb
PHI0_RED: float = float(DEC_PHI0_RED)                                                # ~3.291059784754580e-16 Wb/rad
MU_0: float = 4.0e-7 * math.pi
EPS_0: float = 1.0 / (MU_0 * 299_792_458.0 * 299_792_458.0)


def dec_sin_cos(x: Decimal) -> Tuple[Decimal, Decimal]:
    """
    Evaluates (sin(x), cos(x)) to >100 exact decimal digits via exact modular reduction
    to |z| <= pi/4 followed by zero-cancellation Maclaurin series.
    """
    k = (x / DEC_TWO_PI).to_integral_value(rounding=ROUND_HALF_EVEN)
    r = x - k * DEC_TWO_PI  # in [-pi, pi]
    q = int(((r + DEC_QUARTER_PI) // DEC_HALF_PI))
    z = r - Decimal(q) * DEC_HALF_PI  # in [-pi/4, pi/4]

    z2 = z * z
    s_term = z
    sin_z = s_term
    c_term = Decimal(1)
    cos_z = c_term
    n = 1
    while True:
        c_term = -c_term * z2 / Decimal((2 * n - 1) * (2 * n))
        s_term = -s_term * z2 / Decimal((2 * n) * (2 * n + 1))
        cos_z_new = cos_z + c_term
        sin_z_new = sin_z + s_term
        if cos_z_new == cos_z and sin_z_new == sin_z:
            break
        cos_z = cos_z_new
        sin_z = sin_z_new
        n += 1

    q_mod = q % 4
    if q_mod == 0:
        return sin_z, cos_z
    if q_mod == 1:
        return cos_z, -sin_z
    if q_mod == 2:
        return -sin_z, -cos_z
    return -cos_z, sin_z


def dec_sin(x: Decimal) -> Decimal:
    return dec_sin_cos(x)[0]


def dec_cos(x: Decimal) -> Decimal:
    return dec_sin_cos(x)[1]


def oracle_sinc_and_dsinc_decimal(u_val: float | Decimal) -> Tuple[Decimal, Decimal]:
    """
    105-digit Decimal oracle for mathematical unnormalized sinc and its derivative:
        sinc(u)  = sin(u) / u                       (sinc(0) = 1)
        dsinc(u) = (u * cos(u) - sin(u)) / u^2      (dsinc(0) = 0).
    Uses direct alternating Maclaurin series for |u| < 1e-4 to avoid ANY subtraction loss,
    leaving >85 exact decimal digits everywhere on R.
    """
    u = u_val if isinstance(u_val, Decimal) else Decimal(u_val)
    if u == 0:
        return Decimal(1), Decimal(0)
    if abs(u) < Decimal("1e-4"):
        u2 = u * u
        sinc_sum = Decimal(1)
        dsinc_div_u = Decimal(0)
        fact = Decimal(1)
        u2k_abs = Decimal(1)
        k = 1
        while True:
            fact *= Decimal(2 * k) * Decimal(2 * k + 1)
            u2k_prev_abs = u2k_abs
            u2k_abs *= u2
            sgn = Decimal(-1) if (k % 2 == 1) else Decimal(1)
            s_add = sgn * u2k_abs / fact
            d_term = sgn * Decimal(2 * k) * u2k_prev_abs / fact
            sinc_new = sinc_sum + s_add
            dsinc_new = dsinc_div_u + d_term
            if sinc_new == sinc_sum and dsinc_new == dsinc_div_u:
                break
            sinc_sum = sinc_new
            dsinc_div_u = dsinc_new
            k += 1
        return sinc_sum, u * dsinc_div_u

    su, cu = dec_sin_cos(u)
    return su / u, (u * cu - su) / (u * u)


# =============================================================================
# 1. Cancellation-Free float64 `sinc_and_dsinc(u)`
# =============================================================================

_SINC_COEFFS: Tuple[float, ...] = tuple(
    float((Decimal(-1) if (k % 2 == 1) else Decimal(1)) / Decimal(math.factorial(2 * k + 1)))
    for k in range(11)
)
_DSINC_DIV_U_COEFFS: Tuple[float, ...] = tuple(
    float(
        (Decimal(-1) if ((m + 1) % 2 == 1) else Decimal(1))
        * Decimal(2 * m + 2)
        / Decimal(math.factorial(2 * m + 3))
    )
    for m in range(10)
)


def sinc_and_dsinc(u: float, u_tol: float = 1.0) -> Tuple[float, float]:
    """
    Cancellation-free evaluation of mathematical sinc(u) = sin(u)/u and
    dsinc(u) = d/du[sin(u)/u] = (u*cos(u) - sin(u)) / u^2 across all u in R.

    For |u| <= u_tol = 1.0:
      - 11-term Horner polynomial in u^2 for sinc(u) (truncation 1/23! <= 3.9e-23 << eps_mach)
      - 10-term Horner polynomial in u^2 multiplied by u for dsinc(u)
        (truncation 22/23! <= 8.5e-22 << eps_mach), completely eliminating the O(1/u^2)
        catastrophic cancellation of `u*cos(u) - sin(u)` near u = 0!
    For |u| > 1.0:
      - Direct trigonometric ratio `sin(u)/u` and `(u*cos(u) - sin(u))/(u*u)`.
    """
    if abs(u) <= u_tol:
        u2 = u * u
        s_acc = 0.0
        for c in reversed(_SINC_COEFFS):
            s_acc = s_acc * u2 + c
        d_acc = 0.0
        for d in reversed(_DSINC_DIV_U_COEFFS):
            d_acc = d_acc * u2 + d
        return s_acc, u * d_acc

    su = math.sin(u)
    cu = math.cos(u)
    inv_u = 1.0 / u
    return su * inv_u, (u * cu - su) * (inv_u * inv_u)


def naive_sinc_and_dsinc(u: float) -> Tuple[float, float]:
    """Naive textbook formula showing catastrophic cancellation near u -> 0."""
    if u == 0.0:
        return float("nan"), float("nan")
    return math.sin(u) / u, (u * math.cos(u) - math.sin(u)) / (u * u)


# =============================================================================
# 2. Power-of-Two Equilibrated Linear Solvers (Python Row-First & JS Col-First)
# =============================================================================

def pow2_scale_scalar(max_abs: float) -> float:
    """Exact port of JS `pow2Scale(maxAbs)` in `axiomatic_circuit_lab.html`."""
    if not (max_abs > 0.0) or not math.isfinite(max_abs):
        return 1.0
    exp = max(-900, min(900, -math.floor(math.log2(max_abs))))
    return math.ldexp(1.0, exp)


def equilibrate_row_first(A: np.ndarray, b: np.ndarray | None = None) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """
    Python `_solve_equilibrated` convention: row `pow2` scaling FIRST, then column `pow2` scaling.
    Returns `(A_eq, b_eq, r_scale, c_scale)` such that `A_eq = diag(r_scale) @ A @ diag(c_scale)`.
    """
    n = A.shape[0]
    r_scale = np.array([pow2_scale_scalar(float(np.max(np.abs(A[i, :])))) for i in range(n)], dtype=np.float64)
    A_r = A * r_scale[:, None]
    c_scale = np.array([pow2_scale_scalar(float(np.max(np.abs(A_r[:, j])))) for j in range(n)], dtype=np.float64)
    A_rc = A_r * c_scale[None, :]
    b_eq = (b * r_scale) if b is not None else np.zeros(n, dtype=np.float64)
    return A_rc, b_eq, r_scale, c_scale


def equilibrate_col_first(A: np.ndarray, b: np.ndarray | None = None) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """
    JavaScript `factorEquilibratedLU` convention in `axiomatic_circuit_lab.html`:
    column `pow2` scaling FIRST, then row `pow2` scaling.
    Returns `(A_eq, b_eq, r_scale, c_scale)` such that `A_eq = diag(r_scale) @ A @ diag(c_scale)`.
    """
    n = A.shape[0]
    c_scale = np.array([pow2_scale_scalar(float(np.max(np.abs(A[:, j])))) for j in range(n)], dtype=np.float64)
    A_c = A * c_scale[None, :]
    r_scale = np.array([pow2_scale_scalar(float(np.max(np.abs(A_c[i, :])))) for i in range(n)], dtype=np.float64)
    A_rc = A_c * r_scale[:, None]
    b_eq = (b * r_scale) if b is not None else np.zeros(n, dtype=np.float64)
    return A_rc, b_eq, r_scale, c_scale


def solve_pow2_equilibrated(A: np.ndarray, b: np.ndarray, mode: str = "col_first") -> np.ndarray:
    """Solves `A x = b` using exact power-of-two equilibration (`row_first` or `col_first`)."""
    if mode == "row_first":
        A_eq, b_eq, _, c_scale = equilibrate_row_first(A, b)
    elif mode == "col_first":
        A_eq, b_eq, _, c_scale = equilibrate_col_first(A, b)
    else:
        raise ValueError(f"Unknown equilibration mode: {mode}")
    y = np.linalg.solve(A_eq, b_eq)
    return y * c_scale


# =============================================================================
# 3. RCSJ Josephson Junction MNA Stamps (Nodal 2x2 vs Extended 3x3 Volt/Rad/Flux)
# =============================================================================

@dataclass(frozen=True)
class RCSJJosephsonJunction:
    """
    Resistively and Capacitively Shunted Josephson (RCSJ) Tunnel Junction (Stewart-McCumber 1968):
      1. Second Josephson (Aharonov-Bohm / Gauge-Covariant Phase-Voltage) Relation:
           varphi_1 - varphi_prev = (dt / phi0_red) * v_J_bar,   phi0_red = hbar / (2e) = Phi_0 / (2*pi)
      2. First Josephson Discrete-Gradient Cooper-Pair Supercurrent:
           i_sc_bar = I_c * sin(0.5 * (varphi_prev + varphi_1)) * sinc(0.5 * (varphi_1 - varphi_prev))
         satisfying exact discrete energy balance:
           dt * v_J_bar * i_sc_bar == E_J * (1 - cos(varphi_1)) - E_J * (1 - cos(varphi_prev)),  E_J = phi0_red * I_c!
      3. Tunnel-Barrier Displacement Current (Implicit Midpoint):
           i_CJ_bar = (2 * C_J / dt) * (v_J_bar - v_J_prev),   v_J_1 = 2 * v_J_bar - v_J_prev
      4. Normal Quasiparticle Tunneling Current:
           i_qp_bar = G_N * v_J_bar,   G_N = 1 / R_N >= 0.
    """
    name: str
    n_pos: int
    n_neg: int
    i_c: float          # Critical supercurrent I_c [A] (> 0)
    c_j: float          # Barrier capacitance C_J [F] (>= 0)
    g_n: float          # Quasiparticle shunt conductance G_N = 1/R_N [S] (>= 0)
    phi0_red: float = PHI0_RED
    phi0_red_dec: Decimal = DEC_PHI0_RED

    @property
    def e_j(self) -> float:
        """Josephson coupling energy E_J = varphi_0 * I_c [J]."""
        return self.phi0_red * self.i_c

    @property
    def omega_p(self) -> float:
        """Josephson plasma angular frequency omega_p = sqrt(I_c / (varphi_0 * C_J)) [rad/s]."""
        if self.c_j <= 0.0:
            return float("inf")
        return math.sqrt(self.i_c / (self.phi0_red * self.c_j))

    @property
    def beta_c(self) -> float:
        """Stewart-McCumber hysteresis parameter beta_C = (2e/hbar) * I_c * C_J / G_N^2."""
        if self.g_n <= 0.0:
            return float("inf")
        return (self.i_c * self.c_j) / (self.phi0_red * self.g_n * self.g_n)

    def josephson_energy(self, varphi: float) -> float:
        """Cancellation-free stored Cooper-pair phase energy U_J(varphi) = 2 * E_J * sin^2(varphi / 2) >= 0."""
        s = math.sin(0.5 * varphi)
        return 2.0 * self.e_j * (s * s)

    def capacitor_energy(self, v_j: float) -> float:
        return 0.5 * self.c_j * (v_j * v_j)

    def supercurrent_nodal_and_conductance(
        self, v_j_bar: float, varphi_prev: float, dt: float
    ) -> Tuple[float, float, float]:
        """
        Pure Cooper-pair supercurrent `i_sc_bar(v_J_bar)`, exact differential conductance
        `G_sc(v_J_bar) = d(i_sc_bar)/d(v_J_bar)`, and updated phase `varphi_1(v_J_bar)`
        for direct 2x2 nodal stamping (when C_J and G_N are either separate parallel elements
        or combined in `residual_and_jacobian_nodal_2x2`).
        """
        dphi = (dt / self.phi0_red) * v_j_bar
        varphi_1 = varphi_prev + dphi
        varphi_bar = varphi_prev + 0.5 * dphi
        u = 0.5 * dphi
        sinc_u, dsinc_u = sinc_and_dsinc(u)
        sin_bar = math.sin(varphi_bar)
        cos_bar = math.cos(varphi_bar)

        i_sc_bar = self.i_c * sin_bar * sinc_u
        g_sc = (0.5 * dt / self.phi0_red) * self.i_c * (cos_bar * sinc_u + sin_bar * dsinc_u)
        return i_sc_bar, g_sc, varphi_1

    def residual_and_jacobian_nodal_2x2(
        self,
        phi_u_bar: float,
        phi_v_bar: float,
        varphi_prev: float,
        v_j_prev: float,
        dt: float,
    ) -> Tuple[np.ndarray, np.ndarray, float]:
        """
        ZERO-EXTRA-ROW Nodal-Eliminated 2x2 RCSJ Stamp wrt (phi_u_bar, phi_v_bar)!
        Eliminates varphi_1 = varphi_prev + (dt / phi0_red) * (phi_u_bar - phi_v_bar) analytically
        at the element level, stamping a symmetric 2x2 matrix into nodal KCL.
        """
        v_j_bar = phi_u_bar - phi_v_bar
        i_sc, g_sc, varphi_1 = self.supercurrent_nodal_and_conductance(v_j_bar, varphi_prev, dt)
        g_cj = (2.0 * self.c_j) / dt
        i_cj = g_cj * (v_j_bar - v_j_prev)
        i_qp = self.g_n * v_j_bar

        i_tot = i_sc + i_cj + i_qp
        g_tot = g_sc + g_cj + self.g_n

        F = np.array([+i_tot, -i_tot], dtype=np.float64)
        J = np.array([[+g_tot, -g_tot], [-g_tot, +g_tot]], dtype=np.float64)
        return F, J, varphi_1

    def residual_and_jacobian_extended_3x3(
        self,
        phi_u_bar: float,
        phi_v_bar: float,
        varphi_1: float,
        varphi_prev: float,
        v_j_prev: float,
        dt: float,
        row_scaling: str = "volt",
    ) -> Tuple[np.ndarray, np.ndarray]:
        """
        Extended (n+1)-variable 3x3 MNA stamp wrt (phi_u_bar, phi_v_bar, varphi_1)
        supporting all three phase-row scalings:
          - `row_scaling == "volt"`: `(phi0_red / dt) * (varphi_1 - varphi_prev) - v_J_bar = 0` [Volts]
          - `row_scaling == "rad"`:  `(varphi_1 - varphi_prev) - (dt / phi0_red) * v_J_bar = 0` [rad]
          - `row_scaling == "flux"`: `phi0_red * (varphi_1 - varphi_prev) - dt * v_J_bar = 0`   [Wb]
        """
        v_j_bar = phi_u_bar - phi_v_bar
        dphi = varphi_1 - varphi_prev
        varphi_bar = 0.5 * (varphi_prev + varphi_1)
        u = 0.5 * dphi
        sinc_u, dsinc_u = sinc_and_dsinc(u)
        sin_bar = math.sin(varphi_bar)
        cos_bar = math.cos(varphi_bar)

        i_sc = self.i_c * sin_bar * sinc_u
        di_sc_dphi1 = 0.5 * self.i_c * (cos_bar * sinc_u + sin_bar * dsinc_u)

        g_lin = (2.0 * self.c_j) / dt + self.g_n
        i_lin = ((2.0 * self.c_j) / dt) * (v_j_bar - v_j_prev) + self.g_n * v_j_bar
        i_tot = i_sc + i_lin

        if row_scaling == "volt":
            scale_v = -1.0
            scale_phi = self.phi0_red / dt
            f_phi = scale_phi * dphi - v_j_bar
        elif row_scaling == "rad":
            scale_v = -dt / self.phi0_red
            scale_phi = 1.0
            f_phi = dphi - (dt / self.phi0_red) * v_j_bar
        elif row_scaling == "flux":
            scale_v = -dt
            scale_phi = self.phi0_red
            f_phi = self.phi0_red * dphi - dt * v_j_bar
        else:
            raise ValueError(f"Unknown row_scaling: {row_scaling}")

        F = np.array([+i_tot, -i_tot, f_phi], dtype=np.float64)
        J = np.array(
            [
                [+g_lin, -g_lin, +di_sc_dphi1],
                [-g_lin, +g_lin, -di_sc_dphi1],
                [scale_v, -scale_v, scale_phi],
            ],
            dtype=np.float64,
        )
        return F, J

    def oracle_decimal_nodal_2x2(
        self,
        phi_u_f: float | Decimal,
        phi_v_f: float | Decimal,
        varphi_prev_f: float | Decimal,
        v_j_prev_f: float | Decimal,
        dt_f: float | Decimal,
    ) -> Tuple[List[Decimal], List[List[Decimal]], Decimal]:
        pu = phi_u_f if isinstance(phi_u_f, Decimal) else Decimal(phi_u_f)
        pv = phi_v_f if isinstance(phi_v_f, Decimal) else Decimal(phi_v_f)
        vp0 = varphi_prev_f if isinstance(varphi_prev_f, Decimal) else Decimal(varphi_prev_f)
        vj0 = v_j_prev_f if isinstance(v_j_prev_f, Decimal) else Decimal(v_j_prev_f)
        dt = dt_f if isinstance(dt_f, Decimal) else Decimal(dt_f)

        ic = Decimal(self.i_c)
        cj = Decimal(self.c_j)
        gn = Decimal(self.g_n)
        p0 = Decimal(self.phi0_red)

        vj_bar = pu - pv
        dphi = (dt / p0) * vj_bar
        vp1 = vp0 + dphi
        vp_bar = vp0 + Decimal("0.5") * dphi
        u = Decimal("0.5") * dphi

        sinc_u, dsinc_u = oracle_sinc_and_dsinc_decimal(u)
        sin_b, cos_b = dec_sin_cos(vp_bar)

        i_sc = ic * sin_b * sinc_u
        g_sc = (Decimal("0.5") * dt / p0) * ic * (cos_b * sinc_u + sin_b * dsinc_u)
        g_cj = (Decimal(2) * cj) / dt
        i_tot = i_sc + g_cj * (vj_bar - vj0) + gn * vj_bar
        g_tot = g_sc + g_cj + gn

        return [+i_tot, -i_tot], [[+g_tot, -g_tot], [-g_tot, +g_tot]], vp1

    def oracle_decimal_extended_3x3(
        self,
        phi_u_f: float | Decimal,
        phi_v_f: float | Decimal,
        varphi_1_f: float | Decimal,
        varphi_prev_f: float | Decimal,
        v_j_prev_f: float | Decimal,
        dt_f: float | Decimal,
        row_scaling: str = "volt",
    ) -> Tuple[List[Decimal], List[List[Decimal]]]:
        pu = phi_u_f if isinstance(phi_u_f, Decimal) else Decimal(phi_u_f)
        pv = phi_v_f if isinstance(phi_v_f, Decimal) else Decimal(phi_v_f)
        vp1 = varphi_1_f if isinstance(varphi_1_f, Decimal) else Decimal(varphi_1_f)
        vp0 = varphi_prev_f if isinstance(varphi_prev_f, Decimal) else Decimal(varphi_prev_f)
        vj0 = v_j_prev_f if isinstance(v_j_prev_f, Decimal) else Decimal(v_j_prev_f)
        dt = dt_f if isinstance(dt_f, Decimal) else Decimal(dt_f)

        ic = Decimal(self.i_c)
        cj = Decimal(self.c_j)
        gn = Decimal(self.g_n)
        p0 = Decimal(self.phi0_red)

        vj_bar = pu - pv
        dphi = vp1 - vp0
        vp_bar = Decimal("0.5") * (vp0 + vp1)
        u = Decimal("0.5") * dphi

        sinc_u, dsinc_u = oracle_sinc_and_dsinc_decimal(u)
        sin_b, cos_b = dec_sin_cos(vp_bar)

        i_sc = ic * sin_b * sinc_u
        di_sc_dphi1 = Decimal("0.5") * ic * (cos_b * sinc_u + sin_b * dsinc_u)
        g_cj = (Decimal(2) * cj) / dt
        g_lin = g_cj + gn
        i_tot = i_sc + g_cj * (vj_bar - vj0) + gn * vj_bar

        if row_scaling == "volt":
            sv = Decimal(-1)
            sp = p0 / dt
            f_phi = sp * dphi - vj_bar
        elif row_scaling == "rad":
            sv = -(dt / p0)
            sp = Decimal(1)
            f_phi = dphi - (dt / p0) * vj_bar
        elif row_scaling == "flux":
            sv = -dt
            sp = p0
            f_phi = p0 * dphi - dt * vj_bar
        else:
            raise ValueError(row_scaling)

        return (
            [+i_tot, -i_tot, f_phi],
            [
                [+g_lin, -g_lin, +di_sc_dphi1],
                [-g_lin, +g_lin, -di_sc_dphi1],
                [sv, -sv, sp],
            ],
        )


# =============================================================================
# 4. C^2 Quartic Stop-Bumper & Coupled Electrostatic MEMS Variable-Gap Actuator
# =============================================================================

def quartic_bumper_secant_and_deriv(
    x0: float, x1: float, x_stop: float, k_stop: float
) -> Tuple[float, float]:
    """
    Exact discrete-gradient secant restoring force `F_stop_bar(x0, x1)` and partial derivative
    `d(F_stop_bar)/dx1` for the C^3 quartic dielectric stop-bumper potential:
        U_stop(x) = 0.25 * k_stop * max(0, x - x_stop)^4,
        f_stop(x) = U_stop'(x) = k_stop * max(0, x - x_stop)^3  in C^2(R)!

    Guarantees the EXACT algebraic work-energy identity across ALL 4 contact regimes:
        F_stop_bar(x0, x1) * (x1 - x0) === U_stop(x1) - U_stop(x0)
    with ZERO division by zero when x1 == x0, ZERO catastrophic cancellation when x1 -> x0,
    and global C^2 smoothness in x1 across the contact threshold x1 == x_stop (both approaching
    and rebounding!).
    """
    if k_stop == 0.0 or (x0 <= x_stop and x1 <= x_stop):
        return 0.0, 0.0

    if x0 > x_stop and x1 > x_stop:
        xi0 = x0 - x_stop
        xi1 = x1 - x_stop
        xi0_2 = xi0 * xi0
        xi1_2 = xi1 * xi1
        f_bar = 0.25 * k_stop * (xi1 + xi0) * (xi1_2 + xi0_2)
        df_dx1 = 0.25 * k_stop * (3.0 * xi1_2 + 2.0 * xi1 * xi0 + xi0_2)
        return f_bar, df_dx1

    if x1 > x_stop:  # Regime III: x0 <= x_stop < x1
        xi1 = x1 - x_stop
        pre = x_stop - x0  # >= 0
        if pre == 0.0:
            xi1_2 = xi1 * xi1
            return 0.25 * k_stop * (xi1_2 * xi1), 0.75 * k_stop * xi1_2
        dx = xi1 + pre
        xi1_3 = xi1 * xi1 * xi1
        f_bar = (0.25 * k_stop * (xi1_3 * xi1)) / dx
        df_dx1 = (0.25 * k_stop * xi1_3 * (3.0 * xi1 + 4.0 * pre)) / (dx * dx)
        return f_bar, df_dx1

    # Regime IV: x1 <= x_stop < x0
    xi0 = x0 - x_stop
    post = x_stop - x1  # >= 0
    gap_back = xi0 + post
    num = 0.25 * k_stop * (xi0 * xi0) * (xi0 * xi0)
    return num / gap_back, num / (gap_back * gap_back)


def oracle_quartic_bumper_decimal(
    x0_f: float | Decimal, x1_f: float | Decimal, x_stop_f: float | Decimal, k_stop_f: float | Decimal
) -> Tuple[Decimal, Decimal, Decimal, Decimal]:
    """105-digit Decimal oracle for `(U_stop(x0), U_stop(x1), F_stop_bar, dF_stop_bar/dx1)`."""
    x0 = x0_f if isinstance(x0_f, Decimal) else Decimal(x0_f)
    x1 = x1_f if isinstance(x1_f, Decimal) else Decimal(x1_f)
    xs = x_stop_f if isinstance(x_stop_f, Decimal) else Decimal(x_stop_f)
    ks = k_stop_f if isinstance(k_stop_f, Decimal) else Decimal(k_stop_f)
    qtr = Decimal(1) / Decimal(4)

    xi0 = x0 - xs if x0 > xs else Decimal(0)
    xi1 = x1 - xs if x1 > xs else Decimal(0)
    u0 = qtr * ks * (xi0 ** 4)
    u1 = qtr * ks * (xi1 ** 4)

    if ks == 0 or (x0 <= xs and x1 <= xs):
        return u0, u1, Decimal(0), Decimal(0)
    if x0 > xs and x1 > xs:
        f_b = qtr * ks * (xi1 + xi0) * (xi1 * xi1 + xi0 * xi0)
        df_b = qtr * ks * (Decimal(3) * xi1 * xi1 + Decimal(2) * xi1 * xi0 + xi0 * xi0)
        return u0, u1, f_b, df_b
    if x1 > xs:
        pre = xs - x0
        if pre == 0:
            return u0, u1, qtr * ks * (xi1 ** 3), Decimal(3) * qtr * ks * (xi1 ** 2)
        dx = x1 - x0
        f_b = u1 / dx
        df_b = qtr * ks * (xi1 ** 3) * (Decimal(3) * xi1 + Decimal(4) * pre) / (dx * dx)
        return u0, u1, f_b, df_b
    gap_back = x0 - x1
    f_b = u0 / gap_back
    df_b = u0 / (gap_back * gap_back)
    return u0, u1, f_b, df_b


def memsXlim(
    x_new: float,
    x_old: float,
    g0: float,
    min_gap_frac: float = 0.02,
    max_neg_factor: float = 3.0,
) -> float:
    """
    C^1-smooth physical gap-positivity limiter for Newton trial steps on ElectrostaticMEMS
    (mechanical analogue of `thermoTlim` and `pnjlim`).
    """
    x_ceil = g0 * (1.0 - min_gap_frac)
    x_base = min(x_old, x_ceil - 1.0e-15 * g0)
    rem = x_ceil - x_base
    dx = x_new - x_base
    if dx > 0.5 * rem:
        return x_ceil - (0.25 * rem * rem) / dx
    x_floor = -max_neg_factor * g0
    if x_new < x_floor:
        span = g0
        return x_floor - span * math.log1p((x_floor - x_new) / span)
    return x_new


@dataclass(frozen=True)
class ElectrostaticMEMS:
    """
    Coupled Electromechanical Variable-Gap Parallel-Plate Actuator with C^2 Quartic Stop-Bumper.
    """
    name: str
    n_pos: int
    n_neg: int
    eps_area: float
    g0: float
    mass: float
    b_damp: float
    k_spring: float
    x_stop: float
    k_stop: float
    c_p: float = 0.0

    @property
    def c0(self) -> float:
        return self.c_p + self.eps_area / self.g0

    @property
    def pull_in_displacement(self) -> float:
        return self.g0 / 3.0

    @property
    def pull_in_voltage(self) -> float:
        return math.sqrt((8.0 * self.k_spring * (self.g0 ** 3)) / (27.0 * self.eps_area))

    def elastance_and_deriv(self, x: float) -> Tuple[float, float, float]:
        gap = self.g0 - x
        if self.c_p == 0.0:
            inv_ea = 1.0 / self.eps_area
            return gap * inv_ea, -inv_ea, self.eps_area
        D = self.eps_area + self.c_p * gap
        return gap / D, -self.eps_area / (D * D), D

    def capacitance(self, x: float) -> float:
        return self.c_p + self.eps_area / (self.g0 - x)

    def electrical_energy(self, q: float, x: float) -> float:
        s_x, _, _ = self.elastance_and_deriv(x)
        return 0.5 * s_x * (q * q)

    def mechanical_potential_energy(self, x: float) -> float:
        u_sp = 0.5 * self.k_spring * (x * x)
        xi = max(0.0, x - self.x_stop)
        u_st = 0.25 * self.k_stop * (xi * xi) * (xi * xi)
        return u_sp + u_st

    def kinetic_energy(self, u: float) -> float:
        return 0.5 * self.mass * (u * u)

    def total_energy(self, q: float, x: float, u: float) -> float:
        return self.electrical_energy(q, x) + self.mechanical_potential_energy(x) + self.kinetic_energy(u)

    def _elec_coupling_terms(
        self, q0: float, q1: float, x0: float, x1: float
    ) -> Tuple[float, float, float, float, float]:
        s0, _, D0 = self.elastance_and_deriv(x0)
        s1, ds1_dx1, D1 = self.elastance_and_deriv(x1)
        s_bar = 0.5 * (s0 + s1)
        ds_bar_dx1 = 0.5 * ds1_dx1

        if self.c_p == 0.0:
            d_s = 1.0 / self.eps_area
            dd_s_dx1 = 0.0
        else:
            d_s = self.eps_area / (D0 * D1)
            dd_s_dx1 = (self.c_p / D1) * d_s

        q_sq_avg = 0.25 * (q0 * q0 + q1 * q1)
        f_elec = d_s * q_sq_avg
        df_elec_dq1 = 0.5 * d_s * q1
        df_elec_dx1 = dd_s_dx1 * q_sq_avg
        return s_bar, ds_bar_dx1, f_elec, df_elec_dq1, df_elec_dx1

    def residual_and_jacobian_5x5(
        self,
        phi_u_bar: float,
        phi_v_bar: float,
        q1: float,
        x1: float,
        u1: float,
        q0: float,
        x0: float,
        u0: float,
        dt: float,
        f_ext_bar: float = 0.0,
    ) -> Tuple[np.ndarray, np.ndarray]:
        v_bar = phi_u_bar - phi_v_bar
        q_bar = 0.5 * (q0 + q1)
        x_bar = 0.5 * (x0 + x1)
        u_bar = 0.5 * (u0 + u1)
        inv_dt = 1.0 / dt

        s_bar, ds_bar_dx1, f_elec, df_elec_dq1, df_elec_dx1 = self._elec_coupling_terms(q0, q1, x0, x1)
        f_stop, df_stop_dx1 = quartic_bumper_secant_and_deriv(x0, x1, self.x_stop, self.k_stop)

        i_c_bar = (q1 - q0) * inv_dt
        f_q = s_bar * q_bar - v_bar
        f_mech = (
            self.mass * (u1 - u0) * inv_dt
            + self.b_damp * u_bar
            + self.k_spring * x_bar
            + f_stop
            - f_elec
            - f_ext_bar
        )
        f_x = (x1 - x0) * inv_dt - u_bar

        F = np.array([+i_c_bar, -i_c_bar, f_q, f_mech, f_x], dtype=np.float64)

        dfq_dq1 = 0.5 * s_bar
        dfq_dx1 = ds_bar_dx1 * q_bar
        dfm_dq1 = -df_elec_dq1
        dfm_dx1 = 0.5 * self.k_spring + df_stop_dx1 - df_elec_dx1
        dfm_du1 = self.mass * inv_dt + 0.5 * self.b_damp

        J = np.array(
            [
                [0.0, 0.0, +inv_dt, 0.0, 0.0],
                [0.0, 0.0, -inv_dt, 0.0, 0.0],
                [-1.0, +1.0, dfq_dq1, dfq_dx1, 0.0],
                [0.0, 0.0, dfm_dq1, dfm_dx1, dfm_du1],
                [0.0, 0.0, 0.0, inv_dt, -0.5],
            ],
            dtype=np.float64,
        )
        return F, J

    def residual_and_jacobian_4x4(
        self,
        phi_u_bar: float,
        phi_v_bar: float,
        q1: float,
        x1: float,
        q0: float,
        x0: float,
        u0: float,
        dt: float,
        f_ext_bar: float = 0.0,
    ) -> Tuple[np.ndarray, np.ndarray, float]:
        v_bar = phi_u_bar - phi_v_bar
        q_bar = 0.5 * (q0 + q1)
        x_bar = 0.5 * (x0 + x1)
        dx = x1 - x0
        inv_dt = 1.0 / dt
        u_bar = dx * inv_dt
        u1 = 2.0 * u_bar - u0

        s_bar, ds_bar_dx1, f_elec, df_elec_dq1, df_elec_dx1 = self._elec_coupling_terms(q0, q1, x0, x1)
        f_stop, df_stop_dx1 = quartic_bumper_secant_and_deriv(x0, x1, self.x_stop, self.k_stop)

        i_c_bar = (q1 - q0) * inv_dt
        f_q = s_bar * q_bar - v_bar
        f_mech = (
            self.mass * (2.0 * inv_dt * inv_dt * dx - 2.0 * inv_dt * u0)
            + self.b_damp * u_bar
            + self.k_spring * x_bar
            + f_stop
            - f_elec
            - f_ext_bar
        )

        F = np.array([+i_c_bar, -i_c_bar, f_q, f_mech], dtype=np.float64)

        dfq_dq1 = 0.5 * s_bar
        dfq_dx1 = ds_bar_dx1 * q_bar
        dfm_dq1 = -df_elec_dq1
        k_eff = (
            2.0 * self.mass * inv_dt * inv_dt
            + self.b_damp * inv_dt
            + 0.5 * self.k_spring
            + df_stop_dx1
            - df_elec_dx1
        )

        J = np.array(
            [
                [0.0, 0.0, +inv_dt, 0.0],
                [0.0, 0.0, -inv_dt, 0.0],
                [-1.0, +1.0, dfq_dq1, dfq_dx1],
                [0.0, 0.0, dfm_dq1, k_eff],
            ],
            dtype=np.float64,
        )
        return F, J, u1

    def branch_residual_and_jacobian_3x3(
        self,
        v_bar: float,
        q1: float,
        x1: float,
        q0: float,
        x0: float,
        u0: float,
        dt: float,
        f_ext_bar: float = 0.0,
    ) -> Tuple[np.ndarray, np.ndarray]:
        F4, J4, _ = self.residual_and_jacobian_4x4(v_bar, 0.0, q1, x1, q0, x0, u0, dt, f_ext_bar)
        F3 = np.array([F4[0], F4[2], F4[3]], dtype=np.float64)
        J3 = np.array(
            [
                [J4[0, 0], J4[0, 2], J4[0, 3]],
                [J4[2, 0], J4[2, 2], J4[2, 3]],
                [J4[3, 0], J4[3, 2], J4[3, 3]],
            ],
            dtype=np.float64,
        )
        return F3, J3

    def oracle_decimal_5x5_and_4x4(
        self,
        phi_u_f: float | Decimal,
        phi_v_f: float | Decimal,
        q1_f: float | Decimal,
        x1_f: float | Decimal,
        u1_f: float | Decimal,
        q0_f: float | Decimal,
        x0_f: float | Decimal,
        u0_f: float | Decimal,
        dt_f: float | Decimal,
        f_ext_f: float | Decimal = 0.0,
    ) -> Tuple[List[Decimal], List[List[Decimal]], List[Decimal], List[List[Decimal]]]:
        pu = phi_u_f if isinstance(phi_u_f, Decimal) else Decimal(phi_u_f)
        pv = phi_v_f if isinstance(phi_v_f, Decimal) else Decimal(phi_v_f)
        q1 = q1_f if isinstance(q1_f, Decimal) else Decimal(q1_f)
        x1 = x1_f if isinstance(x1_f, Decimal) else Decimal(x1_f)
        u1 = u1_f if isinstance(u1_f, Decimal) else Decimal(u1_f)
        q0 = q0_f if isinstance(q0_f, Decimal) else Decimal(q0_f)
        x0 = x0_f if isinstance(x0_f, Decimal) else Decimal(x0_f)
        u0 = u0_f if isinstance(u0_f, Decimal) else Decimal(u0_f)
        dt = dt_f if isinstance(dt_f, Decimal) else Decimal(dt_f)
        f_ext = f_ext_f if isinstance(f_ext_f, Decimal) else Decimal(f_ext_f)

        ea = Decimal(self.eps_area)
        g0 = Decimal(self.g0)
        m = Decimal(self.mass)
        b = Decimal(self.b_damp)
        ks = Decimal(self.k_spring)
        xs = Decimal(self.x_stop)
        kst = Decimal(self.k_stop)
        cp = Decimal(self.c_p)
        half = Decimal(1) / Decimal(2)
        qtr = Decimal(1) / Decimal(4)

        D0 = ea + cp * (g0 - x0)
        D1 = ea + cp * (g0 - x1)
        s0 = (g0 - x0) / D0
        s1 = (g0 - x1) / D1
        ds1_dx1 = -ea / (D1 * D1)
        s_bar = half * (s0 + s1)
        ds_bar_dx1 = half * ds1_dx1

        d_s = ea / (D0 * D1)
        dd_s_dx1 = (cp / D1) * d_s
        q_sq_avg = qtr * (q0 * q0 + q1 * q1)
        f_elec = d_s * q_sq_avg
        df_elec_dq1 = half * d_s * q1
        df_elec_dx1 = dd_s_dx1 * q_sq_avg

        _, _, f_stop, df_stop_dx1 = oracle_quartic_bumper_decimal(x0, x1, xs, kst)

        v_bar = pu - pv
        q_bar = half * (q0 + q1)
        x_bar = half * (x0 + x1)
        u_bar_5 = half * (u0 + u1)
        inv_dt = Decimal(1) / dt

        ic_bar = (q1 - q0) * inv_dt
        f_q = s_bar * q_bar - v_bar
        f_mech_5 = m * (u1 - u0) * inv_dt + b * u_bar_5 + ks * x_bar + f_stop - f_elec - f_ext
        f_x = (x1 - x0) * inv_dt - u_bar_5

        dfq_dq1 = half * s_bar
        dfq_dx1 = ds_bar_dx1 * q_bar
        dfm_dq1 = -df_elec_dq1
        dfm_dx1_5 = half * ks + df_stop_dx1 - df_elec_dx1
        dfm_du1 = m * inv_dt + half * b

        F5 = [+ic_bar, -ic_bar, f_q, f_mech_5, f_x]
        J5 = [
            [Decimal(0), Decimal(0), +inv_dt, Decimal(0), Decimal(0)],
            [Decimal(0), Decimal(0), -inv_dt, Decimal(0), Decimal(0)],
            [Decimal(-1), Decimal(1), dfq_dq1, dfq_dx1, Decimal(0)],
            [Decimal(0), Decimal(0), dfm_dq1, dfm_dx1_5, dfm_du1],
            [Decimal(0), Decimal(0), Decimal(0), inv_dt, -half],
        ]

        dx = x1 - x0
        u_bar_4 = dx * inv_dt
        f_mech_4 = (
            m * (Decimal(2) * inv_dt * inv_dt * dx - Decimal(2) * inv_dt * u0)
            + b * u_bar_4
            + ks * x_bar
            + f_stop
            - f_elec
            - f_ext
        )
        k_eff = Decimal(2) * m * inv_dt * inv_dt + b * inv_dt + half * ks + df_stop_dx1 - df_elec_dx1

        F4 = [+ic_bar, -ic_bar, f_q, f_mech_4]
        J4 = [
            [Decimal(0), Decimal(0), +inv_dt, Decimal(0)],
            [Decimal(0), Decimal(0), -inv_dt, Decimal(0)],
            [Decimal(-1), Decimal(1), dfq_dq1, dfq_dx1],
            [Decimal(0), Decimal(0), dfm_dq1, k_eff],
        ]
        return F5, J5, F4, J4


# =============================================================================
# 5. Scale-Aware Central Finite-Difference Oracles (Decimal 2-pt, float64 2-pt & 6th-order)
# =============================================================================

def central_fd_2pt_decimal_scaled(
    f_dec_vec: Callable[[Sequence[Decimal]], Sequence[Decimal]],
    x: Sequence[float],
    scales: Sequence[float],
    eps: float = 1.0e-7,
) -> np.ndarray:
    """
    2-point central FD `(f(x + h_j e_j) - f(x - h_j e_j)) / (2 h_j)` with `h_j = eps * scales[j]`
    in 105-digit Decimal, isolating true O(eps^2) ~ 1e-14 analytical derivative accuracy across
    multi-scale quantum/MEMS variables (`q ~ 1e-12 C`, `x ~ 1e-6 m`, `v_J ~ 1e-4 V`).
    """
    x_dec = [Decimal(float(v)) for v in x]
    eps_d = Decimal(str(eps))
    y0 = f_dec_vec(x_dec)
    m = len(y0)
    n = len(x_dec)
    J_fd = np.zeros((m, n), dtype=np.float64)
    for j in range(n):
        hj = eps_d * Decimal(float(scales[j]))
        xp = list(x_dec)
        xm = list(x_dec)
        xp[j] += hj
        xm[j] -= hj
        yp = f_dec_vec(xp)
        ym = f_dec_vec(xm)
        for i in range(m):
            J_fd[i, j] = float((yp[i] - ym[i]) / (Decimal(2) * hj))
    return J_fd


def central_fd_2pt_float64_scaled(
    f_vec: Callable[[np.ndarray], np.ndarray],
    x: np.ndarray,
    scales: Sequence[float],
    eps: float = 1.0e-7,
) -> np.ndarray:
    """Standard float64 2-point central FD with `h_j = eps * scales[j]`."""
    y0 = f_vec(x)
    m = y0.size
    n = x.size
    J_fd = np.zeros((m, n), dtype=np.float64)
    for j in range(n):
        hj = eps * float(scales[j])
        dx = np.zeros(n, dtype=np.float64)
        dx[j] = hj
        J_fd[:, j] = (f_vec(x + dx) - f_vec(x - dx)) / (2.0 * hj)
    return J_fd


def central_fd_6th_float64_scaled(
    f_vec: Callable[[np.ndarray], np.ndarray],
    x: np.ndarray,
    scales: Sequence[float],
    eps: float = 5.0e-4,
) -> np.ndarray:
    """6th-order Richardson central FD in pure IEEE-754 float64 (< 1e-12 error)."""
    y0 = f_vec(x)
    m = y0.size
    n = x.size
    J_fd = np.zeros((m, n), dtype=np.float64)
    for j in range(n):
        hj = eps * float(scales[j])
        dx = np.zeros(n, dtype=np.float64)
        dx[j] = hj
        J_fd[:, j] = (
            f_vec(x + 3.0 * dx)
            - 9.0 * f_vec(x + 2.0 * dx)
            + 45.0 * f_vec(x + dx)
            - 45.0 * f_vec(x - dx)
            + 9.0 * f_vec(x - 2.0 * dx)
            - f_vec(x - 3.0 * dx)
        ) / (60.0 * hj)
    return J_fd


def max_entrywise_rel_err_vs_decimal(
    J_f64: np.ndarray,
    J_dec: Sequence[Sequence[Decimal]],
    entry_floors: Sequence[Sequence[float]] | None = None,
) -> float:
    """
    Strict ENTRYWISE relative error `|J_f64[i,j] - J_dec[i,j]| / max(|J_dec[i,j]|, floor[i,j])`
    for every nonzero entry (and exact zero check for structural zeros) so no small off-diagonal
    entry can hide behind a 1e13 diagonal entry, while avoiding artificial 0/0 amplification at
    trigonometric roots where `cos(varphi_bar) -> 0`.
    """
    m, n = J_f64.shape
    max_err = 0.0
    for i in range(m):
        for j in range(n):
            ref = J_dec[i][j]
            val = Decimal(float(J_f64[i, j]))
            if ref == 0:
                max_err = max(max_err, abs(float(J_f64[i, j])))
            else:
                fl = Decimal(float(entry_floors[i][j])) if entry_floors is not None else Decimal(0)
                denom = max(abs(ref), fl)
                err = float(abs(val - ref) / denom)
                max_err = max(max_err, err)
    return max_err


def max_scaled_fd_err(
    J_an: np.ndarray,
    J_fd: np.ndarray,
    row_scales: Sequence[float],
    col_scales: Sequence[float],
    strict_entrywise: bool = False,
) -> float:
    """
    Dimensionless physically-equilibrated Jacobian discrepancy:
        max_{i,j} |(J_an[i,j] - J_fd[i,j]) * col_scale[j] / row_scale[i]|
    plus (when `strict_entrywise=True`, e.g. 105-digit Decimal central FD free of float64 row-sum
    roundoff) strict entrywise relative error `|J_an[i,j] - J_fd[i,j]| / |J_an[i,j]|` on every
    non-negligible entry (`|J_an[i,j]| * col_scale[j] >= 1e-4 * row_scale[i]`).
    """
    m, n = J_an.shape
    max_err = 0.0
    for i in range(m):
        rs = float(row_scales[i])
        for j in range(n):
            cs = float(col_scales[j])
            diff = abs(float(J_an[i, j] - J_fd[i, j]))
            dimless_err = (diff * cs) / rs
            max_err = max(max_err, dimless_err)
            if strict_entrywise and abs(float(J_an[i, j])) * cs >= 1.0e-4 * rs:
                max_err = max(max_err, diff / abs(float(J_an[i, j])))
    return max_err


# =============================================================================
# 6. Topological C-V Loop & Cutset Validator Check (Josephson C_J & MEMS C(x))
# =============================================================================

def check_cv_loop_nullity(num_nodes: int, cv_edges: Sequence[Tuple[int, int]], svd_tol: float = 1.0e-12) -> int:
    """Exact replica of `field_lean_circuit_simulator.py` SVD check on `A_CV = [B_C, B_CNL, B_CJ(>0), B_MEMS, B_V]`."""
    m_cv = len(cv_edges)
    if m_cv == 0:
        return 0
    if num_nodes == 0:
        return m_cv
    A_cv = np.zeros((num_nodes, m_cv), dtype=np.float64)
    for col, (u, v) in enumerate(cv_edges):
        if u > 0:
            A_cv[u - 1, col] += 1.0
        if v > 0:
            A_cv[v - 1, col] -= 1.0
    _, s_cv, _ = np.linalg.svd(A_cv, full_matrices=True)
    cutoff = svd_tol * max(A_cv.shape) * (float(s_cv[0]) if s_cv.size > 0 else 1.0)
    rank_cv = int(np.sum(s_cv > cutoff))
    return m_cv - rank_cv


# =============================================================================
# 7. Comprehensive Turn 7 Oracle Audit Runner
# =============================================================================

def run_all_audits() -> None:
    print("=" * 92)
    print("TURN 7 QUANTUM JOSEPHSON & ELECTROSTATIC MEMS MNA JACOBIAN & 80-DIGIT ORACLE SUITE")
    print("=" * 92)

    eps_fd = 1.0e-7

    # -------------------------------------------------------------------------
    # AUDIT 1: Cancellation-Free `sinc(u)` & `dsinc(u)` vs 80-Digit Decimal & Central FD
    # -------------------------------------------------------------------------
    u_magnitudes = (
        [0.0, 1e-16, 1e-15, 1e-14, 1e-12, 1e-10, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4, 1e-3, 1e-2, 5e-2]
        + [0.1, 0.25, 0.5, 0.75, 0.999, 1.0, 1.001, 1.5, math.pi / 2, math.pi, 4.493409457909064]
        + [2.0 * math.pi, 10.0, 50.0, 100.0 * math.pi, 1.0e4]
    )
    max_sinc_err_dec = 0.0
    max_dsinc_err_dec = 0.0
    max_dsinc_fd_dec = 0.0
    max_dsinc_fd_6th = 0.0
    max_dsinc_fd_2pt_f64 = 0.0
    naive_worst_rel_err_small = 0.0
    max_envelope_sq = 0.0

    s0, ds0 = sinc_and_dsinc(0.0)
    assert s0 == 1.0 and ds0 == 0.0, f"Exact u=0 failed: got ({s0}, {ds0})"

    u_grid: List[float] = []
    for um in u_magnitudes:
        u_grid.append(um)
        if um > 0.0:
            u_grid.append(-um)
    for k_lin in np.linspace(-25.0, 25.0, 2001):
        u_grid.append(float(k_lin))

    for u in u_grid:
        s_val, ds_val = sinc_and_dsinc(u)
        s_dec, ds_dec = oracle_sinc_and_dsinc_decimal(u)

        max_envelope_sq = max(max_envelope_sq, s_val * s_val + ds_val * ds_val)

        env_s = max(abs(s_dec), Decimal(1) / (Decimal(1) + abs(Decimal(u))))
        env_ds = max(abs(ds_dec), (Decimal(1) / (Decimal(1) + abs(Decimal(u)))) if abs(u) >= 1.0 else abs(ds_dec))
        err_s = float(abs(Decimal(s_val) - s_dec) / env_s)
        err_ds = 0.0 if (u == 0.0 and ds_val == 0.0) else float(abs(Decimal(ds_val) - ds_dec) / env_ds)
        max_sinc_err_dec = max(max_sinc_err_dec, err_s)
        max_dsinc_err_dec = max(max_dsinc_err_dec, err_ds)

        if 0.0 < abs(u) <= 1.0e-7:
            _, ds_naive = naive_sinc_and_dsinc(u)
            naive_rel = float(abs(Decimal(ds_naive) - ds_dec) / abs(ds_dec))
            naive_worst_rel_err_small = max(naive_worst_rel_err_small, naive_rel)

    # Central FD verification on sinc'(u) = dsinc(u) (oscillation period 2*pi => fixed radian phase step!)
    for u in [-100.0, -4.4934, -math.pi, -1.001, -1.0, -0.999, -0.2, -1e-4, -1e-9, 0.0, 1e-11, 1e-5, 0.35, 1.0, 2.7, 15.0]:
        _, ds_val = sinc_and_dsinc(u)
        h_d = Decimal(str(eps_fd))
        sp_d, _ = oracle_sinc_and_dsinc_decimal(Decimal(u) + h_d)
        sm_d, _ = oracle_sinc_and_dsinc_decimal(Decimal(u) - h_d)
        fd_dec = float((sp_d - sm_d) / (Decimal(2) * h_d))
        max_dsinc_fd_dec = max(max_dsinc_fd_dec, abs(ds_val - fd_dec))

        h_f = eps_fd * max(1.0, 1.0e-2 * abs(u))
        fd_2pt = (sinc_and_dsinc(u + h_f)[0] - sinc_and_dsinc(u - h_f)[0]) / (2.0 * h_f)
        max_dsinc_fd_2pt_f64 = max(max_dsinc_fd_2pt_f64, abs(ds_val - fd_2pt))

        h6 = max(1.0e-3, 1.0e-5 * abs(u))
        fd_6 = (
            sinc_and_dsinc(u + 3.0 * h6)[0]
            - 9.0 * sinc_and_dsinc(u + 2.0 * h6)[0]
            + 45.0 * sinc_and_dsinc(u + h6)[0]
            - 45.0 * sinc_and_dsinc(u - h6)[0]
            + 9.0 * sinc_and_dsinc(u - 2.0 * h6)[0]
            - sinc_and_dsinc(u - 3.0 * h6)[0]
        ) / (60.0 * h6)
        max_dsinc_fd_6th = max(max_dsinc_fd_6th, abs(ds_val - fd_6))

    assert max_sinc_err_dec < 5.0e-16, f"sinc Decimal err {max_sinc_err_dec} >= 5e-16"
    assert max_dsinc_err_dec < 5.0e-16, f"dsinc Decimal err {max_dsinc_err_dec} >= 5e-16"
    assert max_dsinc_fd_dec < 1.0e-13 and max_dsinc_fd_6th < 1.0e-12
    assert max_dsinc_fd_2pt_f64 < 5.0e-9
    assert max_envelope_sq <= 1.0 + 1.0e-15, f"Envelope theorem violated: {max_envelope_sq}"
    assert naive_worst_rel_err_small >= 0.99, "Expected naive dsinc to suffer 100% cancellation at |u| <= 1e-8"

    print(
        f"[PASS] 1. Cancellation-Free Trigonometric sinc(u) & dsinc(u) ({len(u_grid)} points, |u| in [0, 1e4]):\n"
        f"          max err vs 80-digit Decimal     : sinc = {max_sinc_err_dec:.3e}, dsinc = {max_dsinc_err_dec:.3e} (< 5e-16)\n"
        f"          naive (u*cos(u)-sin(u))/u^2 err : {naive_worst_rel_err_small:.3f} (100% precision loss at |u|<=1e-8, NaN at 0)\n"
        f"          central FD err (eps=1e-7 2-pt)  : {max_dsinc_fd_dec:.3e} (Decimal), {max_dsinc_fd_2pt_f64:.3e} (f64); "
        f"6th-order f64 = {max_dsinc_fd_6th:.3e}\n"
        f"          universal bound max(sinc^2 + dsinc^2) = {max_envelope_sq:.16f} <= 1 (proves |G_sc| <= dt*I_c/(2*phi0))"
    )

    # -------------------------------------------------------------------------
    # AUDIT 2: RCSJ Josephson Junction 2x2 Nodal & 3x3 (Volt/Rad) Jacobians,
    #          `pow2Scale` Equilibration, Schur Elimination & `validateCircuit`
    # -------------------------------------------------------------------------
    jj = RCSJJosephsonJunction(
        name="JJ1",
        n_pos=1,
        n_neg=2,
        i_c=100.0e-6,     # 100 uA Nb/AlOx/Nb tunnel junction
        c_j=0.5e-12,      # 0.5 pF junction barrier capacitance
        g_n=0.05,         # R_N = 20 Ohm shunt / subgap conductance
    )

    max_jj_2x2_dec = 0.0
    max_jj_3x3_volt_dec = 0.0
    max_jj_3x3_rad_dec = 0.0
    max_jj_2x2_fd_dec = 0.0
    max_jj_2x2_fd_f64 = 0.0
    max_jj_3x3_volt_fd_dec = 0.0
    max_jj_3x3_rad_fd_dec = 0.0
    max_jj_3x3_fd_f64 = 0.0
    max_jj_2x2_fd_6th = 0.0
    max_jj_3x3_fd_6th = 0.0
    max_jj_energy_id_dec = Decimal(0)
    max_jj_energy_id_f64 = 0.0
    min_g_tot_sub_plasma = float("inf")

    dt_plasma_limit = 2.0 / jj.omega_p  # ~3.178e-12 s

    jj_states = [
        # (phi_u_bar, phi_v_bar, dphi_offset_from_exact, varphi_prev, v_j_prev, dt)
        (0.0, 0.0, 0.0, 0.0, 0.0, 0.5e-12),
        (1.2e-4, 1.2e-4, 0.0, math.pi / 3.0, 0.0, 0.5e-12),
        (2.5e-4, 0.5e-4, 0.0, 0.7, 1.5e-4, 0.5e-12),
        (1.0e-4 + 1.0e-15, 1.0e-4, 0.0, 1.57079632679, 1.0e-4, 0.25e-12),
        (-3.4e-4, 1.8e-4, 0.15, math.pi, -2.0e-4, 1.0e-12),    # inverted cos(phi) = -1 + off-manifold varphi_1!
        (1.5e-3, -0.5e-3, -0.4, 25.3, 1.8e-3, 1.5e-12),        # multi-radian AC Shapiro phase slip
        (8.0e-5, 2.0e-5, 0.05, -4.1, 4.0e-5, 2.5e-12),         # near plasma period limit
    ]

    for pu, pv, dphi_off, vp0, vj0, dt in jj_states:
        vj_bar = pu - pv
        vp1_exact = vp0 + (dt / jj.phi0_red) * vj_bar
        vp1 = vp1_exact + dphi_off

        F2, J2, vp1_nodal = jj.residual_and_jacobian_nodal_2x2(pu, pv, vp0, vj0, dt)
        F2_dec, J2_dec, _ = jj.oracle_decimal_nodal_2x2(pu, pv, vp0, vj0, dt)

        assert abs(float(F2[0] + F2[1])) == 0.0
        assert float(np.max(np.abs(J2[0, :] + J2[1, :]))) == 0.0
        assert float(np.max(np.abs(J2[:, 0] + J2[:, 1]))) == 0.0
        if dt < dt_plasma_limit:
            min_g_tot_sub_plasma = min(min_g_tot_sub_plasma, float(J2[0, 0]))

        max_jj_2x2_dec = max(max_jj_2x2_dec, max_entrywise_rel_err_vs_decimal(J2, J2_dec))

        # Verify exact discrete energy identity: dt * v_J_bar * i_J_bar == dE_J + dE_CJ + dt * G_N * v_J_bar^2
        vj1 = 2.0 * vj_bar - vj0
        dE_J = jj.josephson_energy(vp1_nodal) - jj.josephson_energy(vp0)
        dE_CJ = jj.capacitor_energy(vj1) - jj.capacitor_energy(vj0)
        dQ_qp = dt * jj.g_n * (vj_bar * vj_bar)
        W_step = dt * vj_bar * float(F2[0])
        e_scale = max(1.0e-30, jj.e_j, abs(W_step), abs(dE_CJ))
        max_jj_energy_id_f64 = max(max_jj_energy_id_f64, abs((dE_J + dE_CJ + dQ_qp) - W_step) / e_scale)

        # 105-digit Decimal supercurrent discrete gradient identity
        vj_d = Decimal(pu) - Decimal(pv)
        dt_d = Decimal(dt)
        p0_d = Decimal(jj.phi0_red)
        ic_d = Decimal(jj.i_c)
        vp0_d = Decimal(vp0)
        dphi_d = (dt_d / p0_d) * vj_d
        vp1_d = vp0_d + dphi_d
        sc_u, _ = oracle_sinc_and_dsinc_decimal(Decimal("0.5") * dphi_d)
        i_sc_d = ic_d * dec_sin(vp0_d + Decimal("0.5") * dphi_d) * sc_u
        du_j_d = p0_d * ic_d * (dec_cos(vp0_d) - dec_cos(vp1_d))
        max_jj_energy_id_dec = max(max_jj_energy_id_dec, abs(dt_d * vj_d * i_sc_d - du_j_d) / (p0_d * ic_d))

        # Central FD on 2x2 nodal stamp (characteristic quantum voltage scale v_scale = phi0_red / dt)
        v_scale = jj.phi0_red / dt
        v_mag = max(v_scale, abs(pu), abs(pv), abs(vj0))
        i_mag = jj.i_c + ((2.0 * jj.c_j / dt) + jj.g_n) * v_mag
        sc2 = [v_scale, v_scale]
        r_sc2 = [i_mag, i_mag]
        f2_f64 = lambda x: jj.residual_and_jacobian_nodal_2x2(float(x[0]), float(x[1]), vp0, vj0, dt)[0]
        J2_fd_dec = central_fd_2pt_decimal_scaled(
            lambda xd: jj.oracle_decimal_nodal_2x2(xd[0], xd[1], Decimal(vp0), Decimal(vj0), Decimal(dt))[0],
            [pu, pv],
            sc2,
            eps=eps_fd,
        )
        J2_fd_f64 = central_fd_2pt_float64_scaled(f2_f64, np.array([pu, pv], dtype=np.float64), sc2, eps=eps_fd)
        J2_fd_6th = central_fd_6th_float64_scaled(f2_f64, np.array([pu, pv], dtype=np.float64), sc2, eps=5.0e-4)
        max_jj_2x2_fd_dec = max(max_jj_2x2_fd_dec, max_scaled_fd_err(J2, J2_fd_dec, r_sc2, sc2, strict_entrywise=True))
        max_jj_2x2_fd_f64 = max(max_jj_2x2_fd_f64, max_scaled_fd_err(J2, J2_fd_f64, r_sc2, sc2))
        max_jj_2x2_fd_6th = max(max_jj_2x2_fd_6th, max_scaled_fd_err(J2, J2_fd_6th, r_sc2, sc2))

        # Extended 3x3 stamps (Volt-scaled and Rad-scaled; phase period is 2*pi => phase scale = 1.0 rad)
        sc3 = [v_scale, v_scale, 1.0]
        for mode in ("volt", "rad"):
            F3, J3 = jj.residual_and_jacobian_extended_3x3(pu, pv, vp1, vp0, vj0, dt, row_scaling=mode)
            F3_dec, J3_dec = jj.oracle_decimal_extended_3x3(pu, pv, vp1, vp0, vj0, dt, row_scaling=mode)
            floors3 = [
                [0.0, 0.0, 0.5 * jj.i_c],
                [0.0, 0.0, 0.5 * jj.i_c],
                [0.0, 0.0, 0.0],
            ]
            err3_dec = max_entrywise_rel_err_vs_decimal(J3, J3_dec, entry_floors=floors3)

            r_sc3 = [r_sc2[0], r_sc2[1], v_mag if mode == "volt" else max(1.0, abs(vp1), abs(vp0))]
            f3_f64 = lambda x, m=mode: jj.residual_and_jacobian_extended_3x3(
                float(x[0]), float(x[1]), float(x[2]), vp0, vj0, dt, row_scaling=m
            )[0]
            J3_fd_dec = central_fd_2pt_decimal_scaled(
                lambda xd, m=mode: jj.oracle_decimal_extended_3x3(
                    xd[0], xd[1], xd[2], Decimal(vp0), Decimal(vj0), Decimal(dt), row_scaling=m
                )[0],
                [pu, pv, vp1],
                sc3,
                eps=eps_fd,
            )
            J3_fd_f64 = central_fd_2pt_float64_scaled(
                f3_f64, np.array([pu, pv, vp1], dtype=np.float64), sc3, eps=eps_fd
            )
            J3_fd_6th = central_fd_6th_float64_scaled(
                f3_f64, np.array([pu, pv, vp1], dtype=np.float64), sc3, eps=5.0e-4
            )
            err3_fd_dec = max_scaled_fd_err(J3, J3_fd_dec, r_sc3, sc3, strict_entrywise=True)
            err3_fd_f64 = max_scaled_fd_err(J3, J3_fd_f64, r_sc3, sc3)
            err3_fd_6th = max_scaled_fd_err(J3, J3_fd_6th, r_sc3, sc3)

            if mode == "volt":
                max_jj_3x3_volt_dec = max(max_jj_3x3_volt_dec, err3_dec)
                max_jj_3x3_volt_fd_dec = max(max_jj_3x3_volt_fd_dec, err3_fd_dec)
            else:
                max_jj_3x3_rad_dec = max(max_jj_3x3_rad_dec, err3_dec)
                max_jj_3x3_rad_fd_dec = max(max_jj_3x3_rad_fd_dec, err3_fd_dec)
            max_jj_3x3_fd_f64 = max(max_jj_3x3_fd_f64, err3_fd_f64)
            max_jj_3x3_fd_6th = max(max_jj_3x3_fd_6th, err3_fd_6th)

            if dphi_off == 0.0:
                J_schur = J3[:2, :2] - np.outer(J3[:2, 2], J3[2, :2]) / J3[2, 2]
                F_schur = F3[:2] - J3[:2, 2] * (F3[2] / J3[2, 2])
                assert np.allclose(J_schur, J2, rtol=1e-15, atol=1e-15)
                assert np.allclose(F_schur, F2, rtol=1e-15, atol=1e-15)

    assert min_g_tot_sub_plasma > 0.0, f"Expected G_tot > 0 for dt < 2/omega_p, got {min_g_tot_sub_plasma}"
    assert max_jj_2x2_dec < 1.0e-15 and max_jj_3x3_volt_dec < 1.0e-15 and max_jj_3x3_rad_dec < 1.0e-15
    assert max_jj_2x2_fd_dec < 1.0e-12 and max_jj_3x3_volt_fd_dec < 1.0e-12 and max_jj_3x3_rad_fd_dec < 1.0e-12
    assert max_jj_2x2_fd_6th < 1.0e-12 and max_jj_3x3_fd_6th < 1.0e-12
    assert max_jj_2x2_fd_f64 < 5.0e-8 and max_jj_3x3_fd_f64 < 5.0e-8
    assert max_jj_energy_id_dec < Decimal("1e-95") and max_jj_energy_id_f64 < 1.0e-15

    # Conditioning & Schur Equivalence Audit across dt in [1 ps, 1 ns, 1 us]
    # Use an overdamped RSJ/RCSJ setup coupled to external 1 kOhm resistor network to expose macro-dt scaling!
    jj_macro = RCSJJosephsonJunction("JJ_M", 2, 0, i_c=100.0e-6, c_j=0.5e-12, g_n=0.05)
    cond_report = {}
    max_schur_step_diff = 0.0
    for dt_test in (1.0e-12, 1.0e-9, 1.0e-6):
        g_s = 1.0e-3  # 1 kOhm coupling between node 1 and JJ node 2
        g_1 = 1.0e-3
        pu_t = 0.5 * (jj_macro.phi0_red / dt_test) + 1.0e-5
        vp0_t, vj0_t = 0.8, 0.5e-5
        vp1_t = vp0_t + (dt_test / jj_macro.phi0_red) * pu_t + 0.08

        F_n, J_n, _ = jj_macro.residual_and_jacobian_nodal_2x2(pu_t, 0.0, vp0_t, vj0_t, dt_test)
        A_nodal = np.array(
            [
                [g_1 + g_s, -g_s],
                [-g_s, g_s + J_n[0, 0]],
            ],
            dtype=np.float64,
        )
        cond_dt = {
            "nodal_raw": float(np.linalg.cond(A_nodal)),
            "nodal_row_pow2": float(np.linalg.cond(equilibrate_row_first(A_nodal)[0])),
            "nodal_col_pow2": float(np.linalg.cond(equilibrate_col_first(A_nodal)[0])),
        }

        for mode in ("volt", "rad", "flux"):
            F3_m, J3_m = jj_macro.residual_and_jacobian_extended_3x3(
                pu_t, 0.0, vp1_t, vp0_t, vj0_t, dt_test, row_scaling=mode
            )
            A3 = np.array(
                [
                    [g_1 + g_s, -g_s, 0.0],
                    [-g_s, g_s + J3_m[0, 0], J3_m[0, 2]],
                    [0.0, J3_m[2, 0], J3_m[2, 2]],
                ],
                dtype=np.float64,
            )
            b3 = -np.array(
                [g_1 * 0.5e-3 + g_s * (0.5e-3 - pu_t), g_s * (pu_t - 0.5e-3) + F3_m[0], F3_m[2]],
                dtype=np.float64,
            )
            A3_rf, _, _, _ = equilibrate_row_first(A3)
            A3_cf, _, _, _ = equilibrate_col_first(A3)
            cond_dt[f"{mode}_raw"] = float(np.linalg.cond(A3))
            cond_dt[f"{mode}_row_pow2"] = float(np.linalg.cond(A3_rf))
            cond_dt[f"{mode}_col_pow2"] = float(np.linalg.cond(A3_cf))

            dx3_rf = solve_pow2_equilibrated(A3, b3, mode="row_first")
            dx3_cf = solve_pow2_equilibrated(A3, b3, mode="col_first")
            A_schur = A3[:2, :2] - np.outer(A3[:2, 2], A3[2, :2]) / A3[2, 2]
            b_schur = b3[:2] - A3[:2, 2] * (b3[2] / A3[2, 2])
            dx_schur = solve_pow2_equilibrated(A_schur, b_schur, mode="col_first")
            dphi_schur = (b3[2] - float(np.dot(A3[2, :2], dx_schur))) / A3[2, 2]
            dx3_schur = np.array([dx_schur[0], dx_schur[1], dphi_schur], dtype=np.float64)
            if dt_test <= 1.0e-9 and mode in ("volt", "rad"):
                rel_rf = float(np.linalg.norm(dx3_rf - dx3_schur) / np.linalg.norm(dx3_schur))
                rel_cf = float(np.linalg.norm(dx3_cf - dx3_schur) / np.linalg.norm(dx3_schur))
                max_schur_step_diff = max(max_schur_step_diff, rel_rf, rel_cf)

        cond_report[dt_test] = cond_dt

    assert max_schur_step_diff < 1.0e-13, f"Schur vs pow2Scale LU mismatch: {max_schur_step_diff}"

    # Multi-step transient equivalence across ALL FOUR RCSJ formulations
    dt_sim = 0.25e-12
    n_steps_jj = 40
    i_bias = 1.6 * jj.i_c
    traj_modes = {}
    max_jj_traj_energy_err = 0.0

    for form in ("nodal_2x2", "ext_volt", "ext_rad", "parallel_decomposed"):
        vp_c = 0.2
        vj_c = 0.0
        hist_v = []
        hist_phi = []
        cum_q_qp = 0.0
        cum_w_src = 0.0
        e_init = jj.josephson_energy(vp_c) + jj.capacitor_energy(vj_c)

        for step in range(n_steps_jj):
            i_drv = i_bias * (1.0 + 0.25 * math.sin(0.3 * (step + 1)))
            if form in ("nodal_2x2", "parallel_decomposed"):
                vj_bar = vj_c
                for _ in range(25):
                    if form == "nodal_2x2":
                        F_s, J_s, _ = jj.residual_and_jacobian_nodal_2x2(vj_bar, 0.0, vp_c, vj_c, dt_sim)
                        res = float(F_s[0]) - i_drv
                        jac = float(J_s[0, 0])
                    else:
                        i_sc_s, g_sc_s, _ = jj.supercurrent_nodal_and_conductance(vj_bar, vp_c, dt_sim)
                        g_c_lin = (2.0 * jj.c_j) / dt_sim
                        res = (g_c_lin * (vj_bar - vj_c)) + (jj.g_n * vj_bar) + i_sc_s - i_drv
                        jac = g_c_lin + jj.g_n + g_sc_s
                    if abs(res) <= 1.0e-15 * jj.i_c:
                        break
                    vj_bar -= res / jac
                _, _, vp_next = jj.supercurrent_nodal_and_conductance(vj_bar, vp_c, dt_sim)
            else:
                r_mode = "volt" if form == "ext_volt" else "rad"
                z_jj = np.array([vj_c, vp_c + (dt_sim / jj.phi0_red) * vj_c], dtype=np.float64)
                for _ in range(25):
                    F3_s, J3_s = jj.residual_and_jacobian_extended_3x3(
                        float(z_jj[0]), 0.0, float(z_jj[1]), vp_c, vj_c, dt_sim, row_scaling=r_mode
                    )
                    r_vec = np.array([F3_s[0] - i_drv, F3_s[2]], dtype=np.float64)
                    if max(
                        abs(r_vec[0]) / jj.i_c,
                        abs(F3_s[2]) / (1.0 if r_mode == "rad" else (jj.phi0_red / dt_sim)),
                    ) <= 1.0e-15:
                        break
                    J_sub = np.array([[J3_s[0, 0], J3_s[0, 2]], [J3_s[2, 0], J3_s[2, 2]]], dtype=np.float64)
                    dz = solve_pow2_equilibrated(J_sub, -r_vec, mode="col_first")
                    z_jj += dz
                vj_bar = float(z_jj[0])
                vp_next = float(z_jj[1])

            vj_next = 2.0 * vj_bar - vj_c
            cum_q_qp += dt_sim * jj.g_n * (vj_bar * vj_bar)
            cum_w_src += dt_sim * vj_bar * i_drv
            e_now = jj.josephson_energy(vp_next) + jj.capacitor_energy(vj_next)
            max_jj_traj_energy_err = max(
                max_jj_traj_energy_err,
                abs((e_now - e_init + cum_q_qp) - cum_w_src) / max(jj.e_j, abs(cum_w_src)),
            )
            vp_c, vj_c = vp_next, vj_next
            hist_v.append(vj_next)
            hist_phi.append(vp_next)

        traj_modes[form] = (np.array(hist_v), np.array(hist_phi))

    max_form_diff_v = max(
        float(np.max(np.abs(traj_modes["nodal_2x2"][0] - traj_modes[k][0])))
        for k in ("ext_volt", "ext_rad", "parallel_decomposed")
    )
    max_form_diff_phi = max(
        float(np.max(np.abs(traj_modes["nodal_2x2"][1] - traj_modes[k][1])))
        for k in ("ext_volt", "ext_rad", "parallel_decomposed")
    )
    assert max_form_diff_v < 1.0e-16 and max_form_diff_phi < 1.0e-12
    assert max_jj_traj_energy_err < 1.0e-15

    # Topological `validateCircuit` checks on C_J > 0 vs C_J == 0
    assert check_cv_loop_nullity(1, [(1, 0), (1, 0)]) == 1
    assert check_cv_loop_nullity(2, [(1, 0), (2, 0)]) == 0
    assert check_cv_loop_nullity(1, [(1, 0)]) == 0

    print(
        f"[PASS] 2. RCSJ Josephson Stamp (2x2 Nodal-Eliminated vs 3x3 Volt/Rad/Flux + pow2Scale + validateCircuit):\n"
        f"          2x2 Nodal Jacobian err          : Decimal = {max_jj_2x2_dec:.3e} (< 1e-15), "
        f"FD(1e-7) = {max_jj_2x2_fd_dec:.3e} (f64: {max_jj_2x2_fd_f64:.3e}), 6th-FD = {max_jj_2x2_fd_6th:.3e}\n"
        f"          3x3 Volt-row Jacobian err       : Decimal = {max_jj_3x3_volt_dec:.3e} (< 1e-15), "
        f"FD(1e-7) = {max_jj_3x3_volt_fd_dec:.3e}\n"
        f"          3x3 Rad-row  Jacobian err       : Decimal = {max_jj_3x3_rad_dec:.3e} (< 1e-15), "
        f"FD(1e-7) = {max_jj_3x3_rad_fd_dec:.3e} (f64: {max_jj_3x3_fd_f64:.3e}), 6th-FD = {max_jj_3x3_fd_6th:.3e}\n"
        f"          conditioning at dt=1ps (JS col-first / Py row-first): "
        f"nodal_2x2=({cond_report[1e-12]['nodal_col_pow2']:.2f}/{cond_report[1e-12]['nodal_row_pow2']:.2f}), "
        f"volt_3x3=({cond_report[1e-12]['volt_col_pow2']:.2f}/{cond_report[1e-12]['volt_row_pow2']:.2f}), "
        f"rad_3x3=({cond_report[1e-12]['rad_col_pow2']:.2e}/{cond_report[1e-12]['rad_row_pow2']:.2f}), "
        f"raw_flux={cond_report[1e-12]['flux_raw']:.2e}\n"
        f"          conditioning at dt=1ns (JS col-first / Py row-first): "
        f"nodal_2x2=({cond_report[1e-9]['nodal_col_pow2']:.2f}/{cond_report[1e-9]['nodal_row_pow2']:.2f}), "
        f"volt_3x3=({cond_report[1e-9]['volt_col_pow2']:.2f}/{cond_report[1e-9]['volt_row_pow2']:.2f}), "
        f"rad_3x3=({cond_report[1e-9]['rad_col_pow2']:.2e}/{cond_report[1e-9]['rad_row_pow2']:.2f}), "
        f"raw_flux={cond_report[1e-9]['flux_raw']:.2e}\n"
        f"          4-formulation AC Shapiro trajectory equivalence (40 steps): "
        f"max |dv_J| = {max_form_diff_v:.3e} V, max |dphi| = {max_form_diff_phi:.3e} rad\n"
        f"          exact quantum+barrier energy balance: 105-digit Decimal = {float(max_jj_energy_id_dec):.3e}, "
        f"float64 traj = {max_jj_traj_energy_err:.3e}"
    )

    # -------------------------------------------------------------------------
    # AUDIT 3: C^2 Quartic Stop-Bumper Secant `F_stop_bar(x0, x1)` Across All 4 Regimes
    # -------------------------------------------------------------------------
    x_stop_b = 1.6e-6
    k_stop_b = 2.5e19  # N / m^3

    bumper_pairs = [
        (0.0, 0.5e-6),
        (1.2e-6, 1.6e-6),
        (1.6e-6, 1.6e-6),
        (1.50e-6, 1.600000001e-6),
        (1.55e-6, 1.62e-6),
        (1.40e-6, 1.75e-6),
        (1.60e-6, 1.68e-6),
        (1.65e-6, 1.65e-6),
        (1.65e-6, 1.65e-6 + 1.0e-19),
        (1.65e-6, 1.72e-6),
        (1.74e-6, 1.63e-6),
        (1.68e-6, 1.60e-6),
        (1.68e-6, 1.599999999e-6),
        (1.70e-6, 1.45e-6),
    ]

    max_bmp_dec_err = 0.0
    max_bmp_work_dec = Decimal(0)
    max_bmp_work_f64 = 0.0
    max_bmp_fd_dec = 0.0
    max_bmp_fd_f64 = 0.0
    max_bmp_fd_6th = 0.0

    for x0_t, x1_t in bumper_pairs:
        fb, dfb = quartic_bumper_secant_and_deriv(x0_t, x1_t, x_stop_b, k_stop_b)
        u0_d, u1_d, fb_d, dfb_d = oracle_quartic_bumper_decimal(x0_t, x1_t, x_stop_b, k_stop_b)

        dx_d = Decimal(x1_t) - Decimal(x0_t)
        work_scale_d = max(Decimal("1e-40"), abs(u0_d), abs(u1_d))
        max_bmp_work_dec = max(max_bmp_work_dec, abs(fb_d * dx_d - (u1_d - u0_d)) / work_scale_d)

        u0_f = 0.25 * k_stop_b * (max(0.0, x0_t - x_stop_b) ** 4)
        u1_f = 0.25 * k_stop_b * (max(0.0, x1_t - x_stop_b) ** 4)
        work_scale_f = max(1.0e-40, u0_f, u1_f)
        if u0_f > 0.0 or u1_f > 0.0:
            max_bmp_work_f64 = max(max_bmp_work_f64, abs(fb * (x1_t - x0_t) - (u1_f - u0_f)) / work_scale_f)

        if fb_d != 0:
            max_bmp_dec_err = max(max_bmp_dec_err, float(abs(Decimal(fb) - fb_d) / abs(fb_d)))
        else:
            assert fb == 0.0
        if dfb_d != 0:
            max_bmp_dec_err = max(max_bmp_dec_err, float(abs(Decimal(dfb) - dfb_d) / abs(dfb_d)))
        else:
            assert dfb == 0.0

        h_x = eps_fd * 1.0e-7
        _, _, f_p, _ = oracle_quartic_bumper_decimal(Decimal(x0_t), Decimal(x1_t) + Decimal(str(h_x)), x_stop_b, k_stop_b)
        _, _, f_m, _ = oracle_quartic_bumper_decimal(Decimal(x0_t), Decimal(x1_t) - Decimal(str(h_x)), x_stop_b, k_stop_b)
        fd_b_dec = float((f_p - f_m) / (Decimal(2) * Decimal(str(h_x))))
        ref_scale = max(abs(dfb), k_stop_b * ((0.05e-6) ** 2))
        max_bmp_fd_dec = max(max_bmp_fd_dec, abs(dfb - fd_b_dec) / ref_scale)

        fp_f, _ = quartic_bumper_secant_and_deriv(x0_t, x1_t + h_x, x_stop_b, k_stop_b)
        fm_f, _ = quartic_bumper_secant_and_deriv(x0_t, x1_t - h_x, x_stop_b, k_stop_b)
        max_bmp_fd_f64 = max(max_bmp_fd_f64, abs(dfb - (fp_f - fm_f) / (2.0 * h_x)) / ref_scale)

        if abs(x1_t - x_stop_b) > 1.0e-8:
            h6 = 1.0e-10
            fd6_b = (
                quartic_bumper_secant_and_deriv(x0_t, x1_t + 3.0 * h6, x_stop_b, k_stop_b)[0]
                - 9.0 * quartic_bumper_secant_and_deriv(x0_t, x1_t + 2.0 * h6, x_stop_b, k_stop_b)[0]
                + 45.0 * quartic_bumper_secant_and_deriv(x0_t, x1_t + h6, x_stop_b, k_stop_b)[0]
                - 45.0 * quartic_bumper_secant_and_deriv(x0_t, x1_t - h6, x_stop_b, k_stop_b)[0]
                + 9.0 * quartic_bumper_secant_and_deriv(x0_t, x1_t - 2.0 * h6, x_stop_b, k_stop_b)[0]
                - quartic_bumper_secant_and_deriv(x0_t, x1_t - 3.0 * h6, x_stop_b, k_stop_b)[0]
            ) / (60.0 * h6)
            max_bmp_fd_6th = max(max_bmp_fd_6th, abs(dfb - fd6_b) / ref_scale)

    eps_join = 1.0e-15
    for x0_join in (1.45e-6, 1.60e-6, 1.70e-6):
        f_left, df_left = quartic_bumper_secant_and_deriv(x0_join, x_stop_b - eps_join, x_stop_b, k_stop_b)
        f_at, df_at = quartic_bumper_secant_and_deriv(x0_join, x_stop_b, x_stop_b, k_stop_b)
        f_right, df_right = quartic_bumper_secant_and_deriv(x0_join, x_stop_b + eps_join, x_stop_b, k_stop_b)
        scale_f = max(1.0e-30, abs(f_at), k_stop_b * (0.1e-6) ** 3)
        scale_df = max(1.0e-20, abs(df_at), k_stop_b * (0.1e-6) ** 2)
        assert abs(f_right - f_left) / scale_f < 1.0e-8
        assert abs(df_right - df_left) / scale_df < 1.0e-7

    assert max_bmp_dec_err < 1.0e-15
    assert max_bmp_work_dec < Decimal("1e-95") and max_bmp_work_f64 < 1.0e-15
    assert max_bmp_fd_dec < 1.0e-12 and max_bmp_fd_6th < 1.0e-12 and max_bmp_fd_f64 < 5.0e-8

    print(
        f"[PASS] 3. C^2 Quartic Dielectric Stop-Bumper Secant F_stop_bar(x0, x1) (All 4 Contact Regimes):\n"
        f"          max rel err vs 80-digit Decimal = {max_bmp_dec_err:.3e} (< 1e-15)\n"
        f"          exact work identity |F_bar*dx - dU_stop| : Decimal = {float(max_bmp_work_dec):.3e}, "
        f"float64 rel = {max_bmp_work_f64:.3e}\n"
        f"          central FD err (incl. x0 < x_stop < x1 & rebound) : "
        f"Decimal(1e-7) = {max_bmp_fd_dec:.3e} (f64: {max_bmp_fd_f64:.3e}), 6th-FD = {max_bmp_fd_6th:.3e} (< 1e-12)"
    )

    # -------------------------------------------------------------------------
    # AUDIT 4: Coupled `ElectrostaticMEMS` 5x5, 4x4, & 3x3 Jacobians + Pull-In & Bumper Impact Transient
    # -------------------------------------------------------------------------
    mems_pure = ElectrostaticMEMS(
        name="MEMS_RF",
        n_pos=1,
        n_neg=2,
        eps_area=EPS_0 * 1.0e-8,
        g0=2.0e-6,
        mass=2.5e-10,
        b_damp=1.2e-5,
        k_spring=12.0,
        x_stop=1.65e-6,
        k_stop=4.0e19,
        c_p=0.0,
    )
    mems_cp = ElectrostaticMEMS(
        name="MEMS_CP",
        n_pos=1,
        n_neg=2,
        eps_area=EPS_0 * 1.0e-8,
        g0=2.0e-6,
        mass=2.5e-10,
        b_damp=1.2e-5,
        k_spring=12.0,
        x_stop=1.65e-6,
        k_stop=4.0e19,
        c_p=15.0e-15,
    )

    mems_states = [
        (0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 5.0e-8),
        (12.0, 2.0, 5.2e-13, 0.28e-6, 0.0, 4.9e-13, 0.25e-6, 0.55, 5.0e-8),
        (22.0, -3.0, 1.8e-12, 0.95e-6, 0.12, 1.5e-12, 0.67e-6, 4.8, 4.0e-8),
        (25.0, 0.0, 5.5e-12, 1.71e-6, -0.05, 4.2e-12, 1.58e-6, 3.1, 3.0e-8),   # x0 < x_stop < x1!
        (25.0, 0.0, 6.4e-12, 1.72e-6, 0.0, 6.4e-12, 1.72e-6, 0.0, 3.0e-8),     # x1 == x0 > x_stop!
        (24.0, 1.0, 6.6e-12, 1.735e-6, 0.02, 6.3e-12, 1.705e-6, 0.9, 2.5e-8),  # sustained bumper compression
        (0.5, 0.0, 2.0e-13, 1.59e-6, 0.0, 8.0e-13, 1.69e-6, -2.4, 3.0e-8),     # x1 < x_stop < x0 rebound!
    ]

    max_mems_5x5_dec = 0.0
    max_mems_4x4_dec = 0.0
    max_mems_5x5_fd_dec = 0.0
    max_mems_4x4_fd_dec = 0.0
    max_mems_3x3_fd_dec = 0.0
    max_mems_5x5_fd_f64 = 0.0
    max_mems_4x4_fd_f64 = 0.0
    max_mems_5x5_fd_6th = 0.0
    max_mems_4x4_fd_6th = 0.0
    max_mems_energy_id_dec = Decimal(0)
    max_mems_schur_diff = 0.0

    for dev in (mems_pure, mems_cp):
        for pu, pv, q1, x1, u1_off, q0, x0, u0, dt in mems_states:
            u1_kin = (2.0 / dt) * (x1 - x0) - u0
            u1 = u1_kin + u1_off

            F5, J5 = dev.residual_and_jacobian_5x5(pu, pv, q1, x1, u1, q0, x0, u0, dt)
            F4, J4, _ = dev.residual_and_jacobian_4x4(pu, pv, q1, x1, q0, x0, u0, dt)
            F3, J3 = dev.branch_residual_and_jacobian_3x3(pu - pv, q1, x1, q0, x0, u0, dt)
            F5_dec, J5_dec, F4_dec, J4_dec = dev.oracle_decimal_5x5_and_4x4(
                pu, pv, q1, x1, u1, q0, x0, u0, dt
            )

            assert abs(float(F5[0] + F5[1])) == 0.0 and abs(float(F4[0] + F4[1])) == 0.0
            assert float(np.max(np.abs(J5[0, :] + J5[1, :]))) == 0.0
            assert float(np.max(np.abs(J5[:, 0] + J5[:, 1]))) == 0.0
            assert float(np.max(np.abs(J4[:, 0] + J4[:, 1]))) == 0.0

            max_mems_5x5_dec = max(max_mems_5x5_dec, max_entrywise_rel_err_vs_decimal(J5, J5_dec))
            max_mems_4x4_dec = max(max_mems_4x4_dec, max_entrywise_rel_err_vs_decimal(J4, J4_dec))

            J5_schur_u = J5[:4, :4] - np.outer(J5[:4, 4], J5[4, :4]) / J5[4, 4]
            F5_schur_u = F5[:4] - J5[:4, 4] * (F5[4] / J5[4, 4])
            max_mems_schur_diff = max(
                max_mems_schur_diff,
                float(np.max(np.abs(J5_schur_u - J4) / np.maximum(1.0, np.abs(J4)))),
                float(np.max(np.abs(F5_schur_u - F4) / np.maximum(1.0e-20, np.abs(F4)))),
            )

            ea_d, g0_d, cp_d = Decimal(dev.eps_area), Decimal(dev.g0), Decimal(dev.c_p)
            q0_d, q1_d, x0_d, x1_d = Decimal(q0), Decimal(q1), Decimal(x0), Decimal(x1)
            s0_d = (g0_d - x0_d) / (ea_d + cp_d * (g0_d - x0_d))
            s1_d = (g0_d - x1_d) / (ea_d + cp_d * (g0_d - x1_d))
            v_eq_d = Decimal("0.25") * (s0_d + s1_d) * (q0_d + q1_d)
            d_s_d = ea_d / ((ea_d + cp_d * (g0_d - x0_d)) * (ea_d + cp_d * (g0_d - x1_d)))
            f_el_d = d_s_d * Decimal("0.25") * (q0_d * q0_d + q1_d * q1_d)
            du_el_d = Decimal("0.5") * (s1_d * q1_d * q1_d - s0_d * q0_d * q0_d)
            lhs_el_d = v_eq_d * (q1_d - q0_d) - f_el_d * (x1_d - x0_d)
            e_sc_d = max(Decimal("1e-30"), abs(du_el_d), Decimal("0.5") * s1_d * q1_d * q1_d)
            max_mems_energy_id_dec = max(max_mems_energy_id_dec, abs(lhs_el_d - du_el_d) / e_sc_d)

            v_sc = max(20.0, abs(pu), abs(pv))
            q_sc = max(dev.c0 * 20.0, abs(q1))
            x_sc = 0.05 * dev.g0
            u_sc = max(dev.g0 / dt, abs(u1))
            i_sc = q_sc / dt
            f_sc = dev.k_spring * dev.g0

            sc5 = [v_sc, v_sc, q_sc, x_sc, u_sc]
            r_sc5 = [i_sc, i_sc, v_sc, f_sc + (dev.mass / dt) * u_sc, u_sc]
            f5_f64 = lambda x, d=dev: d.residual_and_jacobian_5x5(
                float(x[0]), float(x[1]), float(x[2]), float(x[3]), float(x[4]), q0, x0, u0, dt
            )[0]
            J5_fd_dec = central_fd_2pt_decimal_scaled(
                lambda xd, d=dev: d.oracle_decimal_5x5_and_4x4(
                    xd[0], xd[1], xd[2], xd[3], xd[4], Decimal(q0), Decimal(x0), Decimal(u0), Decimal(dt)
                )[0],
                [pu, pv, q1, x1, u1],
                sc5,
                eps=eps_fd,
            )
            J5_fd_f64 = central_fd_2pt_float64_scaled(
                f5_f64, np.array([pu, pv, q1, x1, u1], dtype=np.float64), sc5, eps=eps_fd
            )
            J5_fd_6th = central_fd_6th_float64_scaled(
                f5_f64, np.array([pu, pv, q1, x1, u1], dtype=np.float64), sc5, eps=5.0e-4
            )
            max_mems_5x5_fd_dec = max(max_mems_5x5_fd_dec, max_scaled_fd_err(J5, J5_fd_dec, r_sc5, sc5, strict_entrywise=True))
            max_mems_5x5_fd_f64 = max(max_mems_5x5_fd_f64, max_scaled_fd_err(J5, J5_fd_f64, r_sc5, sc5))
            max_mems_5x5_fd_6th = max(max_mems_5x5_fd_6th, max_scaled_fd_err(J5, J5_fd_6th, r_sc5, sc5))

            sc4 = [v_sc, v_sc, q_sc, x_sc]
            r_sc4 = [i_sc, i_sc, v_sc, f_sc + (dev.mass / dt) * u_sc + (2.0 * dev.mass / (dt * dt)) * x_sc]
            f4_f64 = lambda x, d=dev: d.residual_and_jacobian_4x4(
                float(x[0]), float(x[1]), float(x[2]), float(x[3]), q0, x0, u0, dt
            )[0]
            J4_fd_dec = central_fd_2pt_decimal_scaled(
                lambda xd, d=dev: d.oracle_decimal_5x5_and_4x4(
                    xd[0], xd[1], xd[2], xd[3], Decimal(0), Decimal(q0), Decimal(x0), Decimal(u0), Decimal(dt)
                )[2],
                [pu, pv, q1, x1],
                sc4,
                eps=eps_fd,
            )
            J4_fd_f64 = central_fd_2pt_float64_scaled(
                f4_f64, np.array([pu, pv, q1, x1], dtype=np.float64), sc4, eps=eps_fd
            )
            J4_fd_6th = central_fd_6th_float64_scaled(
                f4_f64, np.array([pu, pv, q1, x1], dtype=np.float64), sc4, eps=5.0e-4
            )
            max_mems_4x4_fd_dec = max(max_mems_4x4_fd_dec, max_scaled_fd_err(J4, J4_fd_dec, r_sc4, sc4, strict_entrywise=True))
            max_mems_4x4_fd_f64 = max(max_mems_4x4_fd_f64, max_scaled_fd_err(J4, J4_fd_f64, r_sc4, sc4))
            max_mems_4x4_fd_6th = max(max_mems_4x4_fd_6th, max_scaled_fd_err(J4, J4_fd_6th, r_sc4, sc4))

            sc3 = [v_sc, q_sc, x_sc]
            r_sc3 = [i_sc, v_sc, r_sc4[3]]
            J3_fd_dec = central_fd_2pt_decimal_scaled(
                lambda xd, d=dev: [
                    d.oracle_decimal_5x5_and_4x4(
                        xd[0], Decimal(0), xd[1], xd[2], Decimal(0), Decimal(q0), Decimal(x0), Decimal(u0), Decimal(dt)
                    )[2][idx]
                    for idx in (0, 2, 3)
                ],
                [pu - pv, q1, x1],
                sc3,
                eps=eps_fd,
            )
            max_mems_3x3_fd_dec = max(max_mems_3x3_fd_dec, max_scaled_fd_err(J3, J3_fd_dec, r_sc3, sc3, strict_entrywise=True))

    assert max_mems_5x5_dec < 1.0e-15 and max_mems_4x4_dec < 1.0e-15
    assert max_mems_5x5_fd_dec < 1.0e-12 and max_mems_4x4_fd_dec < 1.0e-12 and max_mems_3x3_fd_dec < 1.0e-12
    assert max_mems_5x5_fd_6th < 1.0e-12 and max_mems_4x4_fd_6th < 1.0e-12
    assert max_mems_5x5_fd_f64 < 5.0e-8 and max_mems_4x4_fd_f64 < 5.0e-8
    assert max_mems_energy_id_dec < Decimal("1e-95")
    assert max_mems_schur_diff < 1.0e-15

    # Conditioning check of MEMS MNA under raw solve, row-first pow2Scale, and JS col-first pow2Scale
    g_rs = 1.0e-3
    _, J4_cond, _ = mems_pure.residual_and_jacobian_4x4(
        24.0, 0.0, 5.5e-12, 1.71e-6, 4.2e-12, 1.58e-6, 3.1, 3.0e-8
    )
    A_mems_mna = np.array(
        [
            [g_rs + J4_cond[0, 0], J4_cond[0, 2], J4_cond[0, 3]],
            [J4_cond[2, 0], J4_cond[2, 2], J4_cond[2, 3]],
            [J4_cond[3, 0], J4_cond[3, 2], J4_cond[3, 3]],
        ],
        dtype=np.float64,
    )
    cond_mems_raw = float(np.linalg.cond(A_mems_mna))
    cond_mems_rf = float(np.linalg.cond(equilibrate_row_first(A_mems_mna)[0]))
    cond_mems_cf = float(np.linalg.cond(equilibrate_col_first(A_mems_mna)[0]))
    assert cond_mems_rf < 50.0 and cond_mems_cf < 50.0

    # Full Dynamic Pull-In, Snap-Down, Bumper-Impact, Hold, and Release Transient Audit
    dt_m = 1.0e-7
    n_steps_m = 320
    r_series = 1.0e6
    g_series = 1.0 / r_series

    mems_trajs = {}
    max_mems_traj_energy_rel = 0.0
    max_mems_newton_iters = 0
    crossed_impact = False
    crossed_release = False

    for m_form in ("reduced_4x4", "full_5x5"):
        q_c = 0.0
        x_c = 0.0
        u_c = 0.0
        phi_c = 0.0
        cum_q_res = 0.0
        cum_q_mech = 0.0
        cum_w_vs = 0.0
        e0_mems = mems_cp.total_energy(q_c, x_c, u_c)
        x_hist = []
        q_hist = []

        for step in range(n_steps_m):
            v_src = 26.0 if step < 220 else 0.0
            if m_form == "reduced_4x4":
                z_m = np.array([phi_c, q_c, memsXlim(x_c + dt_m * u_c, x_c, mems_cp.g0)], dtype=np.float64)
                for it in range(30):
                    F4_s, J4_s, _ = mems_cp.residual_and_jacobian_4x4(
                        float(z_m[0]), 0.0, float(z_m[1]), float(z_m[2]), q_c, x_c, u_c, dt_m
                    )
                    i_r = g_series * (float(z_m[0]) - v_src)
                    r_vec = np.array([i_r + F4_s[0], F4_s[2], F4_s[3]], dtype=np.float64)
                    if (
                        abs(r_vec[0]) <= 5.0e-21
                        and abs(r_vec[1]) <= 1.0e-14
                        and abs(r_vec[2]) <= 2.0e-17
                    ):
                        max_mems_newton_iters = max(max_mems_newton_iters, it)
                        break
                    A_s = np.array(
                        [
                            [g_series + J4_s[0, 0], J4_s[0, 2], J4_s[0, 3]],
                            [J4_s[2, 0], J4_s[2, 2], J4_s[2, 3]],
                            [J4_s[3, 0], J4_s[3, 2], J4_s[3, 3]],
                        ],
                        dtype=np.float64,
                    )
                    dz = solve_pow2_equilibrated(A_s, -r_vec, mode="col_first")
                    x_old_it = float(z_m[2])
                    z_m[0] += dz[0]
                    z_m[1] += dz[1]
                    z_m[2] = memsXlim(x_old_it + float(dz[2]), x_old_it, mems_cp.g0)
                phi_bar = float(z_m[0])
                q_next = float(z_m[1])
                x_next = float(z_m[2])
                u_bar = (x_next - x_c) / dt_m
                u_next = 2.0 * u_bar - u_c
            else:
                x_pred = memsXlim(x_c + dt_m * u_c, x_c, mems_cp.g0)
                z_m5 = np.array([phi_c, q_c, x_pred, (2.0 / dt_m) * (x_pred - x_c) - u_c], dtype=np.float64)
                for it in range(30):
                    F5_s, J5_s = mems_cp.residual_and_jacobian_5x5(
                        float(z_m5[0]), 0.0, float(z_m5[1]), float(z_m5[2]), float(z_m5[3]), q_c, x_c, u_c, dt_m
                    )
                    i_r = g_series * (float(z_m5[0]) - v_src)
                    r_vec5 = np.array([i_r + F5_s[0], F5_s[2], F5_s[3], F5_s[4]], dtype=np.float64)
                    if (
                        abs(r_vec5[0]) <= 5.0e-21
                        and abs(r_vec5[1]) <= 1.0e-14
                        and abs(r_vec5[2]) <= 2.0e-17
                        and abs(r_vec5[3]) <= 1.0e-15
                    ):
                        break
                    A_s5 = np.array(
                        [
                            [g_series + J5_s[0, 0], J5_s[0, 2], J5_s[0, 3], J5_s[0, 4]],
                            [J5_s[2, 0], J5_s[2, 2], J5_s[2, 3], J5_s[2, 4]],
                            [J5_s[3, 0], J5_s[3, 2], J5_s[3, 3], J5_s[3, 4]],
                            [J5_s[4, 0], J5_s[4, 2], J5_s[4, 3], J5_s[4, 4]],
                        ],
                        dtype=np.float64,
                    )
                    dz5 = solve_pow2_equilibrated(A_s5, -r_vec5, mode="col_first")
                    x_old_it = float(z_m5[2])
                    x_lim = memsXlim(x_old_it + float(dz5[2]), x_old_it, mems_cp.g0)
                    z_m5[0] += dz5[0]
                    z_m5[1] += dz5[1]
                    z_m5[2] = x_lim
                    z_m5[3] += dz5[3]
                phi_bar = float(z_m5[0])
                q_next = float(z_m5[1])
                x_next = float(z_m5[2])
                u_next = float(z_m5[3])
                u_bar = 0.5 * (u_c + u_next)

            assert x_next < mems_cp.g0
            if x_c < mems_cp.x_stop < x_next:
                crossed_impact = True
            if x_next < mems_cp.x_stop < x_c:
                crossed_release = True

            i_src_out = g_series * (v_src - phi_bar)
            cum_w_vs += dt_m * v_src * i_src_out
            cum_q_res += dt_m * g_series * ((v_src - phi_bar) ** 2)
            cum_q_mech += dt_m * mems_cp.b_damp * (u_bar * u_bar)

            e_now = mems_cp.total_energy(q_next, x_next, u_next)
            e_ref = max(1.0e-18, abs(cum_w_vs), e_now)
            err_e = abs((e_now - e0_mems + cum_q_res + cum_q_mech) - cum_w_vs) / e_ref
            max_mems_traj_energy_rel = max(max_mems_traj_energy_rel, err_e)

            phi_c = 2.0 * phi_bar - phi_c
            q_c, x_c, u_c = q_next, x_next, u_next
            x_hist.append(x_next)
            q_hist.append(q_next)

        mems_trajs[m_form] = (np.array(x_hist), np.array(q_hist))

    assert crossed_impact and crossed_release
    diff_5v4_x = float(np.max(np.abs(mems_trajs["reduced_4x4"][0] - mems_trajs["full_5x5"][0])) / mems_cp.g0)
    diff_5v4_q = float(
        np.max(np.abs(mems_trajs["reduced_4x4"][1] - mems_trajs["full_5x5"][1]))
        / np.max(np.abs(mems_trajs["full_5x5"][1]))
    )
    assert diff_5v4_x < 1.0e-12 and diff_5v4_q < 1.0e-12
    assert max_mems_traj_energy_rel < 1.0e-14

    print(
        f"[PASS] 4. Coupled ElectrostaticMEMS (5x5 Full vs 4x4 u1-Eliminated vs 3x3 Branch + Pull-In/Impact):\n"
        f"          5x5 Jacobian wrt (pu,pv,q1,x1,u1): Decimal = {max_mems_5x5_dec:.3e}, "
        f"FD(1e-7) = {max_mems_5x5_fd_dec:.3e} (f64: {max_mems_5x5_fd_f64:.3e}), 6th-FD = {max_mems_5x5_fd_6th:.3e}\n"
        f"          4x4 Jacobian wrt (pu,pv,q1,x1)   : Decimal = {max_mems_4x4_dec:.3e}, "
        f"FD(1e-7) = {max_mems_4x4_fd_dec:.3e} (f64: {max_mems_4x4_fd_f64:.3e}), 6th-FD = {max_mems_4x4_fd_6th:.3e}\n"
        f"          3x3 Branch Jacobian FD(1e-7)     : {max_mems_3x3_fd_dec:.3e}, "
        f"5x5->4x4 Schur diff = {max_mems_schur_diff:.3e}\n"
        f"          MNA conditioning (raw -> pow2Scale): raw = {cond_mems_raw:.2e} -> "
        f"row-first = {cond_mems_rf:.2f}, JS col-first = {cond_mems_cf:.2f}\n"
        f"          320-step Pull-In + Bumper Impact + Release (V_PI={mems_pure.pull_in_voltage:.3f}V, max_x={np.max(mems_trajs['reduced_4x4'][0])*1e6:.3f}um < g0=2.000um):\n"
        f"            max Newton iters = {max_mems_newton_iters}, 5x5 vs 4x4 rel diff = {max(diff_5v4_x, diff_5v4_q):.3e}, "
        f"1st-Law rel err = {max_mems_traj_energy_rel:.3e}"
    )

    # -------------------------------------------------------------------------
    # AUDIT 5: Combined Multi-Physics Quantum-Electromechanical RLC + JJ + MEMS MNA Audit
    # -------------------------------------------------------------------------
    # Co-simulating a picosecond RCSJ Josephson junction (dt = 0.5 ps) coupled via R-L network
    # to a micrometer ElectrostaticMEMS actuator actively engaged with its C^2 stop-bumper!
    # Uses increment unknowns (dq = q1 - q0, dx = x1 - x0) — whose 4x4 Jacobian is IDENTICAL
    # to dF/d(q1, x1) — avoiding 7-digit float64 subtraction loss in (x1 - x0)/dt at dt = 0.5 ps!
    jj_comb = RCSJJosephsonJunction("JJ_C", 1, 0, i_c=250.0e-6, c_j=2.0e-12, g_n=0.02)
    mems_comb = ElectrostaticMEMS(
        "MEMS_C", 2, 0,
        eps_area=EPS_0 * 2.0e-8, g0=1.5e-6, mass=1.0e-10, b_damp=2.0e-5,
        k_spring=8.0, x_stop=1.25e-6, k_stop=5.0e19, c_p=5.0e-15,
    )
    g_c = 1.0 / 50.0
    l_c = 20.0e-12
    dt_c = 0.5e-12

    vp0_c, vj0_c = 0.85, 1.5e-4
    iL0_c = 80.0e-6
    q0_c, x0_c, u0_c = 1.2e-12, 1.27e-6, 1.5
    i_drv_c = 320.0e-6

    def eval_combined_mna_inc(z: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
        p1, p2, diL_b, dq_m, dx_m = [float(v) for v in z]
        iL_b = iL0_c + diL_b
        q1_m = q0_c + dq_m
        x1_m = x0_c + dx_m

        F_j, J_j, _ = jj_comb.residual_and_jacobian_nodal_2x2(p1, 0.0, vp0_c, vj0_c, dt_c)
        _, J_m, _ = mems_comb.residual_and_jacobian_4x4(p2, 0.0, q1_m, x1_m, q0_c, x0_c, u0_c, dt_c)

        s0_m, _, D0_m = mems_comb.elastance_and_deriv(x0_c)
        s1_m, _, D1_m = mems_comb.elastance_and_deriv(x1_m)
        s_bar_m = 0.5 * (s0_m + s1_m)
        q_bar_m = q0_c + 0.5 * dq_m
        x_bar_m = x0_c + 0.5 * dx_m
        d_s_m = mems_comb.eps_area / (D0_m * D1_m)
        f_el_m = d_s_m * 0.25 * (q0_c * q0_c + q1_m * q1_m)
        f_st_m, _ = quartic_bumper_secant_and_deriv(x0_c, x1_m, mems_comb.x_stop, mems_comb.k_stop)

        ic_m = dq_m / dt_c
        ub_m = dx_m / dt_c
        fq_m = s_bar_m * q_bar_m - p2
        fm_m = (
            mems_comb.mass * (2.0 * (ub_m - u0_c) / dt_c)
            + mems_comb.b_damp * ub_m
            + mems_comb.k_spring * x_bar_m
            + f_st_m
            - f_el_m
        )

        i_rc = g_c * (p1 - p2)
        f_L = (2.0 * l_c / dt_c) * diL_b - (p1 - p2)

        F_all = np.array(
            [F_j[0] + i_rc + iL_b - i_drv_c, ic_m - i_rc - iL_b, f_L, fq_m, fm_m],
            dtype=np.float64,
        )
        J_all = np.array(
            [
                [J_j[0, 0] + g_c, -g_c, +1.0, 0.0, 0.0],
                [-g_c, g_c, -1.0, J_m[0, 2], 0.0],
                [-1.0, +1.0, 2.0 * l_c / dt_c, 0.0, 0.0],
                [0.0, J_m[2, 0], 0.0, J_m[2, 2], J_m[2, 3]],
                [0.0, J_m[3, 0], 0.0, J_m[3, 2], J_m[3, 3]],
            ],
            dtype=np.float64,
        )
        return F_all, J_all

    z_probe = np.array([2.1e-4, 9.5, 15.0e-6, 5.0e-17, 8.0e-13], dtype=np.float64)
    _, J_comb = eval_combined_mna_inc(z_probe)
    sc_comb = [jj_comb.phi0_red / dt_c, 10.0, 1.0e-4, 1.0e-12, 0.02 * mems_comb.g0]
    r_sc_comb = [
        g_c * sc_comb[1] + (2.0 * jj_comb.c_j / dt_c) * sc_comb[0],
        g_c * sc_comb[1] + sc_comb[3] / dt_c,
        10.0 + (2.0 * l_c / dt_c) * sc_comb[2],
        10.0,
        (2.0 * mems_comb.mass / dt_c) * abs(u0_c) + (2.0 * mems_comb.mass / (dt_c * dt_c)) * sc_comb[4],
    ]
    J_comb_fd6 = central_fd_6th_float64_scaled(
        lambda zv: eval_combined_mna_inc(zv)[0], z_probe, sc_comb, eps=5.0e-4
    )
    comb_fd6_err = max_scaled_fd_err(J_comb, J_comb_fd6, r_sc_comb, sc_comb)
    cond_comb_cf = float(np.linalg.cond(equilibrate_col_first(J_comb)[0]))
    assert comb_fd6_err < 1.0e-12

    z_sol = np.array([vj0_c, float(mems_comb.elastance_and_deriv(x0_c)[0] * q0_c), 0.0, 0.0, dt_c * u0_c])
    for _ in range(15):
        Fc, Jc = eval_combined_mna_inc(z_sol)
        dz_c = solve_pow2_equilibrated(Jc, -Fc, mode="col_first")
        z_sol += dz_c
        if float(np.max(np.abs(Fc) / np.array(r_sc_comb))) <= 1.0e-16:
            break

    p1_s, p2_s, diLb_s, dq_s, dx_s = [float(v) for v in z_sol]
    q1_s = q0_c + dq_s
    x1_s = x0_c + dx_s
    _, _, vp1_s = jj_comb.supercurrent_nodal_and_conductance(p1_s, vp0_c, dt_c)
    vj1_s = 2.0 * p1_s - vj0_c
    ub_s = dx_s / dt_c
    du_s = 2.0 * (ub_s - u0_c)

    s0_s, _, D0_s = mems_comb.elastance_and_deriv(x0_c)
    s1_s, _, D1_s = mems_comb.elastance_and_deriv(x1_s)
    f_st_s, _ = quartic_bumper_secant_and_deriv(x0_c, x1_s, mems_comb.x_stop, mems_comb.k_stop)

    dU_JJ = (jj_comb.josephson_energy(vp1_s) - jj_comb.josephson_energy(vp0_c)) + 0.5 * jj_comb.c_j * (
        vj1_s * vj1_s - vj0_c * vj0_c
    )
    dU_L = l_c * (2.0 * diLb_s) * (iL0_c + diLb_s)
    dU_el = 0.5 * (s0_s + s1_s) * (q0_c + 0.5 * dq_s) * dq_s - (
        mems_comb.eps_area / (D0_s * D1_s)
    ) * dx_s * 0.25 * (q0_c * q0_c + q1_s * q1_s)
    dU_mech_pot = mems_comb.k_spring * (x0_c + 0.5 * dx_s) * dx_s + f_st_s * dx_s
    dE_kin = 0.5 * mems_comb.mass * du_s * (2.0 * u0_c + du_s)
    dE_tot = dU_JJ + dU_L + dU_el + dU_mech_pot + dE_kin

    dQ_tot = (
        dt_c * jj_comb.g_n * (p1_s * p1_s)
        + dt_c * g_c * ((p1_s - p2_s) ** 2)
        + dt_c * mems_comb.b_damp * (ub_s * ub_s)
    )
    W_in = dt_c * p1_s * i_drv_c
    comb_energy_err_stored = abs((dE_tot + dQ_tot) - W_in) / mems_comb.total_energy(q1_s, x1_s, u0_c + du_s)
    comb_energy_err_step = abs((dE_tot + dQ_tot) - W_in) / max(abs(W_in), abs(dQ_tot))
    assert comb_energy_err_stored < 1.0e-14 and comb_energy_err_step < 1.0e-12

    print(
        f"[PASS] 5. Combined Multi-Physics Quantum JJ + RLC + ElectrostaticMEMS 5x5 MNA Audit (dt=0.5ps):\n"
        f"          assembled Jacobian 6th-order FD = {comb_fd6_err:.3e} (< 1e-12), "
        f"JS col-first pow2Scale cond = {cond_comb_cf:.2f}\n"
        f"          unified 1st-Law err : vs E_stored = {comb_energy_err_stored:.3e} (< 1e-14), "
        f"vs 0.5ps dQ_step = {comb_energy_err_step:.3e}"
    )
    print("=" * 92)
    print("ALL TURN 7 QUANTUM JOSEPHSON & ELECTROSTATIC MEMS ORACLE AUDITS PASSED WITH ZERO FAILURES.")
    print("=" * 92)


if __name__ == "__main__":
    run_all_audits()
