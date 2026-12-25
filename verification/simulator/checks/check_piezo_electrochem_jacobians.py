#!/usr/bin/env python3
"""
Turn 8 Analytical Jacobian, Conditioning & Discrete Piezo / Electrochemical Conservation Oracle Suite
=====================================================================================================
Subagent 6: Piezoelectric & Nernst-Butler-Volmer MNA Jacobian Oracle Auditor

Audits against BOTH an 80-digit `decimal.Decimal` oracle (computed internally at 110-digit
working precision) AND 6th-order Richardson central finite differences (`< 1e-12` error)
the exact MNA stamps, analytical Jacobians, Schur-complement eliminations, `pow2Scale`
conditioning (Python row-first `_solve_equilibrated` AND JavaScript column-first
`factorEquilibratedLU`), topological C-V loop rules (`validateCircuit`), and discrete
First- and Second-Law conservation identities for:

  1. `PiezoCrystalResonator` (Linear Piezoelectric + Optional Nonlinear Electrostrictive Coupling):
     - Exact linear acoustic impedance elimination `Z_ac(dt) = 2*m_ac/dt + b_ac + 0.5*dt*k_m_E > 0`,
       yielding an exact affine velocity law `u_bar(v_bar)` and a zero-extra-row 2x2 symmetric
       nodal stamp `G_eq(dt) = 2*C_0/dt + K_p^2 / Z_ac(dt) > 0`!
     - Exact Itoh-Abe / Gonzalez discrete-gradient electrostrictive coupling for dielectric
       energy `U_diel(q_d, x) = 0.5 * S(x) * q_d^2` (tested for both Landau linear impermeability
       `S(x) = 1/C_0 - gamma_es * x` and strain-modulated capacitance `S(x) = 1/(C_0 + C_es * x)`),
       comparing:
         (P-A) Zero-extra-row 2x2 linear nodal stamp (`gamma_es = 0`),
         (P-B) Explicit 2-extra-row `(dq_d, dx)` 4x4 MNA stamp,
         (P-C) Compact 1-extra-row `(u_bar)` 3x3 MNA stamp (analytic elimination of `q_d1`),
         (P-D) Local 2x2 Schur-eliminated nonlinear nodal tangent stamp.
     - Verifies `< 1e-15` equivalence across formulations, `validateCircuit` C-V loop
       detection (`C_0 > 0` registers `(u, v)` in BOTH `adj` and `cvComps`), `pow2Scale` O(1)
       conditioning, and `< 1e-18 J` discrete electromechanical energy conservation!

  2. `ElectrochemicalCell` (Coupled Faraday-Nernst-Butler-Volmer + Helmholtz Double Layer `C_dl + R_s`):
     - Cancellation-free Nernst binary-entropy secant `E_ocv_bar(xi0, xi1)` and exact derivative
       `dE_ocv_bar/dxi1` via `atanh` / 29-term Horner series in `w = (xi1 - xi0)/(2*xi_bar)` and
       `w' = (xi1 - xi0)/(2*(1 - xi_bar))` + endpoint-ratio `delta = min(a0, a1)/a_bar` + Knuth
       `TwoSum` complement preservation, verified to `< 5e-16` across `|dxi| in [0, 0.995]`
       against the 110-digit `Decimal` oracle (vs 100% digit loss of naive difference quotients).
     - Cancellation-free overpotential grouping `eta_bar = (v_dl_bar - E_0) - dE_nernst_bar`
       preventing `E_0` exponent absorption before `exp(alpha * eta_bar / V_T)`.
     - Exact comparison of:
         (EC-Amp) 2-internal-variable `(v_dl_bar, dxi)` 4x4 MNA stamp with Volt-scaled double-layer
                  residual and Ampere-scaled Faradaic SOC residual `(Q_cap/dt)*dxi - i_F(eta_bar) = 0`,
         (EC-Dim) 2-internal-variable `(v_dl_bar, dxi)` 4x4 MNA stamp with dimensionless SOC residual
                  `dxi - (dt/Q_cap)*i_F(eta_bar) = 0`,
         (EC-Schur) Cancellation-free 2x2 discrete-Randles Schur-eliminated nodal tangent stamp,
       across `R_s = 0` and `R_s > 0`, symmetric and asymmetric Butler-Volmer transfer coefficients,
       proving `EC-Amp` keeps `pow2Scale` condition number `O(1)` in BOTH Python row-first and JS
       column-first LU across 18 orders of magnitude of `dt / Q_cap` (exposing column-hijacking
       ill-conditioning up to `kappa_2 > 1e6` in `EC-Dim` under JS column-first LU).
     - Verifies `< 1e-18 J` per-step discrete Gibbs + double-layer First-Law conservation and
       strict Second-Law passivity `R_s * i_cell_bar^2 + eta_bar * i_F(eta_bar) >= 0`.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from decimal import Decimal, getcontext
from typing import Callable, Dict, List, Optional, Sequence, Tuple

import numpy as np

# Use 110-digit working precision so 80-digit Decimal oracle comparisons have 30 guard digits
getcontext().prec = 110


# =============================================================================
# 0. Pure 110-Digit Decimal Transcendental Oracle (`exp`, `ln`, `atanh`, `solve`)
# =============================================================================

def dec_exp(x: Decimal) -> Decimal:
    """Evaluates exp(x) to full 110-digit Decimal precision via argument halving + Taylor."""
    if x == 0:
        return Decimal(1)
    k = 0
    z = x
    thresh = Decimal("0.015625")
    while abs(z) > thresh:
        z *= Decimal("0.5")
        k += 1
    term = Decimal(1)
    total = Decimal(1)
    n = 1
    while True:
        term = term * z / Decimal(n)
        new_total = total + term
        if new_total == total:
            break
        total = new_total
        n += 1
    for _ in range(k):
        total = total * total
    return total


def _compute_dec_ln2() -> Decimal:
    """Computes ln(2) = 2 * atanh(1/3) to 110 digits."""
    u = Decimal(1) / Decimal(3)
    u2 = u * u
    term = u
    total = u
    k = 1
    while True:
        term *= u2
        add = term / Decimal(2 * k + 1)
        new_total = total + add
        if new_total == total:
            break
        total = new_total
        k += 1
    return Decimal(2) * total


DEC_LN2: Decimal = _compute_dec_ln2()
DEC_SQRT2: Decimal = Decimal(2).sqrt()
DEC_INV_SQRT2: Decimal = Decimal(1) / DEC_SQRT2


def dec_ln(x: Decimal) -> Decimal:
    """Evaluates ln(x) for x > 0 to 110 digits via power-of-2 reduction + atanh series."""
    if x <= 0:
        raise ValueError(f"dec_ln requires x > 0, got {x}")
    if x == 1:
        return Decimal(0)
    m = x
    k = 0
    while m > DEC_SQRT2:
        m *= Decimal("0.5")
        k += 1
    while m < DEC_INV_SQRT2:
        m *= Decimal(2)
        k -= 1
    y = (m - Decimal(1)) / (m + Decimal(1))
    y2 = y * y
    term = y
    total = y
    n = 1
    while True:
        term *= y2
        add = term / Decimal(2 * n + 1)
        new_total = total + add
        if new_total == total:
            break
        total = new_total
        n += 1
    return Decimal(2) * total + Decimal(k) * DEC_LN2


def dec_atanh(w: Decimal) -> Decimal:
    """Evaluates atanh(w) for |w| < 1 to 110 digits (power series for |w| <= 0.25, log otherwise)."""
    if abs(w) >= 1:
        raise ValueError(f"dec_atanh requires |w| < 1, got {w}")
    if w == 0:
        return Decimal(0)
    if abs(w) <= Decimal("0.25"):
        w2 = w * w
        term = w
        total = w
        k = 1
        while True:
            term *= w2
            add = term / Decimal(2 * k + 1)
            new_total = total + add
            if new_total == total:
                break
            total = new_total
            k += 1
        return total
    return Decimal("0.5") * dec_ln((Decimal(1) + w) / (Decimal(1) - w))


def dec_linear_solve(A_dec: List[List[Decimal]], b_dec: List[Decimal]) -> List[Decimal]:
    """110-digit Decimal Gaussian elimination with partial pivoting."""
    n = len(b_dec)
    M = [row[:] + [b_dec[i]] for i, row in enumerate(A_dec)]
    for k in range(n):
        piv = max(range(k, n), key=lambda r: abs(M[r][k]))
        M[k], M[piv] = M[piv], M[k]
        pk = M[k][k]
        for i in range(k + 1, n):
            fac = M[i][k] / pk
            for j in range(k, n + 1):
                M[i][j] -= fac * M[k][j]
    x = [Decimal(0)] * n
    for i in range(n - 1, -1, -1):
        s = M[i][n] - sum(M[i][j] * x[j] for j in range(i + 1, n))
        x[i] = s / M[i][i]
    return x


# =============================================================================
# 1. Power-of-Two Equilibration & 6th-Order Central Finite Difference Helpers
# =============================================================================

def pow2_scale_scalar(max_abs: float) -> float:
    """Exact port of JS `pow2Scale(maxAbs)` in `axiomatic_circuit_lab.html`."""
    if not (max_abs > 0.0) or not math.isfinite(max_abs):
        return 1.0
    exp = max(-900, min(900, -math.floor(math.log2(max_abs))))
    return math.ldexp(1.0, exp)


def equilibrate_py_row_first(A: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Exact replica of Python `_solve_equilibrated`: row scaling first, then column scaling."""
    row_max = np.max(np.abs(A), axis=1)
    r_exp = np.where(row_max > 0.0, -np.frexp(row_max)[1], 0)
    A_r = np.ldexp(A, r_exp[:, None])

    col_max = np.max(np.abs(A_r), axis=0)
    c_exp = np.where(col_max > 0.0, -np.frexp(col_max)[1], 0)
    A_rc = np.ldexp(A_r, c_exp[None, :])
    return A_rc, np.ldexp(1.0, r_exp), np.ldexp(1.0, c_exp)


def equilibrate_js_col_first(A: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Exact replica of JavaScript `factorEquilibratedLU`: column scaling first, then row scaling."""
    n = A.shape[0]
    LU = A.astype(np.float64, copy=True)
    c_scale = np.ones(n, dtype=np.float64)
    r_scale = np.ones(n, dtype=np.float64)

    for j in range(n):
        c_max = float(np.max(np.abs(LU[:, j])))
        if c_max == 0.0:
            raise ZeroDivisionError(f"Singular Jacobian (zero column {j})")
        cs = pow2_scale_scalar(c_max)
        c_scale[j] = cs
        LU[:, j] *= cs

    for i in range(n):
        r_max = float(np.max(np.abs(LU[i, :])))
        if r_max == 0.0:
            raise ZeroDivisionError(f"Singular Jacobian (zero row {i})")
        rs = pow2_scale_scalar(r_max)
        r_scale[i] = rs
        LU[i, :] *= rs

    return LU, r_scale, c_scale


def solve_py_equilibrated(A: np.ndarray, b: np.ndarray) -> np.ndarray:
    A_rc, r_scale, c_scale = equilibrate_py_row_first(A)
    y = np.linalg.solve(A_rc, b * r_scale)
    return y * c_scale


def solve_js_equilibrated(A: np.ndarray, b: np.ndarray, refine_steps: int = 1) -> np.ndarray:
    """Exact port of JS `factorEquilibratedLU` + CSR iterative refinement pass."""
    LU, r_scale, c_scale = equilibrate_js_col_first(A)
    x = np.linalg.solve(LU, b * r_scale) * c_scale
    for _ in range(refine_steps):
        r = b - A @ x
        if float(np.max(np.abs(r))) == 0.0:
            break
        dx = np.linalg.solve(LU, r * r_scale) * c_scale
        x = x + dx
    return x


def cond2(A: np.ndarray) -> float:
    return float(np.linalg.cond(A, 2))


def richardson_6th_order_jacobian(
    f_fn: Callable[[np.ndarray], np.ndarray],
    x: np.ndarray,
    base_eps: float = 2.0e-4,
    col_scales: Optional[np.ndarray] = None,
) -> np.ndarray:
    """
    6th-order central finite-difference Jacobian in IEEE-754 float64:
        f'(x) approx [45*(f(x+h) - f(x-h)) - 9*(f(x+2h) - f(x-2h)) + (f(x+3h) - f(x-3h))] / (60*h),
    truncation error O(h^6) ~ 6e-23 at base_eps = 2e-4, roundoff ~ eps_mach / h ~ 1e-12.
    """
    x = np.asarray(x, dtype=np.float64)
    f0 = f_fn(x)
    m = f0.shape[0]
    n = x.shape[0]
    J_fd = np.zeros((m, n), dtype=np.float64)
    for j in range(n):
        scale_j = float(col_scales[j]) if col_scales is not None else max(1.0, abs(float(x[j])))
        h = base_eps * scale_j
        x_p1 = x.copy(); x_p1[j] = x[j] + h; h_eff = x_p1[j] - x[j]
        if h_eff == 0.0:
            h_eff = base_eps
        x_p1 = x.copy(); x_p1[j] = x[j] + h_eff
        x_m1 = x.copy(); x_m1[j] = x[j] - h_eff
        x_p2 = x.copy(); x_p2[j] = x[j] + 2.0 * h_eff
        x_m2 = x.copy(); x_m2[j] = x[j] - 2.0 * h_eff
        x_p3 = x.copy(); x_p3[j] = x[j] + 3.0 * h_eff
        x_m3 = x.copy(); x_m3[j] = x[j] - 3.0 * h_eff

        d1 = f_fn(x_p1) - f_fn(x_m1)
        d2 = f_fn(x_p2) - f_fn(x_m2)
        d3 = f_fn(x_p3) - f_fn(x_m3)
        J_fd[:, j] = (45.0 * d1 - 9.0 * d2 + d3) / (60.0 * h_eff)
    return J_fd


def scaled_jacobian_rel_error(
    J_test: np.ndarray,
    J_ref: np.ndarray,
    col_scales: Optional[np.ndarray] = None,
) -> float:
    diff = np.abs(J_test - J_ref)
    if col_scales is not None:
        cs = np.asarray(col_scales, dtype=np.float64)[None, :]
        row_phys_max = np.maximum(np.max(np.abs(J_ref) * cs, axis=1, keepdims=True), 1.0e-30)
        denom = np.maximum(np.abs(J_ref), row_phys_max / cs)
        return float(np.max(diff / denom))

    nonzero = np.abs(J_ref) > 0.0
    err_nz = float(np.max(diff[nonzero] / np.abs(J_ref[nonzero]))) if np.any(nonzero) else 0.0
    err_z = float(np.max(diff[~nonzero])) if np.any(~nonzero) else 0.0
    return max(err_nz, err_z)


# =============================================================================
# 2. Part 1: `PiezoCrystalResonator` (Linear Piezoelectric + Electrostriction)
# =============================================================================

@dataclass(frozen=True)
class PiezoCrystalResonator:
    """
    Piezoelectric Acoustic Crystal Resonator (Butterworth-Van Dyke / Mason Transducer)
    with Optional Itoh-Abe Energy-Conserving Electrostrictive Coupling.
    """
    name: str
    n_pos: int
    n_neg: int
    c0: float
    k_p: float
    m_ac: float
    b_ac: float
    k_m_e: float
    gamma_es: float = 0.0
    c_es: float = 0.0
    es_mode: str = "impermeability"

    def __post_init__(self) -> None:
        if self.c0 <= 0.0 or self.m_ac <= 0.0 or self.b_ac < 0.0 or self.k_m_e <= 0.0:
            raise ValueError("PiezoCrystalResonator requires c0 > 0, m_ac > 0, b_ac >= 0, k_m_e > 0.")
        if self.es_mode not in ("impermeability", "capacitance"):
            raise ValueError(f"Unknown es_mode: {self.es_mode}")

    @property
    def is_linear(self) -> bool:
        if self.es_mode == "impermeability":
            return self.gamma_es == 0.0
        return self.c_es == 0.0

    @property
    def characteristic_es_length(self) -> float:
        if self.es_mode == "impermeability" and self.gamma_es != 0.0:
            return 0.1 / (abs(self.gamma_es) * self.c0)
        if self.es_mode == "capacitance" and self.c_es != 0.0:
            return 0.1 * (self.c0 / abs(self.c_es))
        return max(abs(self.k_p) / self.k_m_e, 1.0e-7)

    @property
    def bvd_motional_params(self) -> Tuple[float, float, float, float, float]:
        kp2 = self.k_p * self.k_p
        l_m = self.m_ac / kp2
        c_m = kp2 / self.k_m_e
        r_m = self.b_ac / kp2
        omega_s = math.sqrt(self.k_m_e / self.m_ac)
        omega_p = math.sqrt((self.k_m_e + kp2 / self.c0) / self.m_ac)
        return l_m, c_m, r_m, omega_s / (2.0 * math.pi), omega_p / (2.0 * math.pi)

    def z_ac(self, dt: float) -> float:
        return (2.0 * self.m_ac) / dt + self.b_ac + 0.5 * dt * self.k_m_e

    def elastance(self, x: float) -> float:
        if self.es_mode == "impermeability":
            s = (1.0 / self.c0) - self.gamma_es * x
        else:
            s = 1.0 / (self.c0 + self.c_es * x)
        if s <= 0.0:
            raise ValueError(f"Non-positive dielectric elastance S(x)={s} at x={x}")
        return s

    def secant_elastance_terms(self, x0: float, dx: float) -> Tuple[float, float, float, float]:
        x1 = x0 + dx
        if self.es_mode == "impermeability":
            inv_c0 = 1.0 / self.c0
            s_bar = inv_c0 - self.gamma_es * (x0 + 0.5 * dx)
            ds_bar_ddx = -0.5 * self.gamma_es
            d_s = self.gamma_es
            dd_s_ddx = 0.0
            return s_bar, ds_bar_ddx, d_s, dd_s_ddx

        c_x0 = self.c0 + self.c_es * x0
        c_x1 = self.c0 + self.c_es * x1
        s0 = 1.0 / c_x0
        s1 = 1.0 / c_x1
        s_bar = 0.5 * (s0 + s1)
        ds_bar_ddx = -0.5 * self.c_es * (s1 * s1)
        d_s = self.c_es * s0 * s1
        dd_s_ddx = -self.c_es * s1 * d_s
        return s_bar, ds_bar_ddx, d_s, dd_s_ddx

    def total_energy(self, q_d: float, x: float, u: float) -> float:
        u_diel = 0.5 * self.elastance(x) * (q_d * q_d)
        u_elas = 0.5 * self.k_m_e * (x * x)
        u_kin = 0.5 * self.m_ac * (u * u)
        return u_diel + u_elas + u_kin

    def linear_nodal_stamp_2x2(
        self, v0: float, x0: float, u0: float, dt: float, f_ext_bar: float = 0.0
    ) -> Tuple[float, float, float]:
        if not self.is_linear:
            raise ValueError("Stamp P-A requires linear PiezoCrystalResonator (gamma_es = c_es = 0).")
        z_ac = self.z_ac(dt)
        f_hist = f_ext_bar + (2.0 * self.m_ac / dt) * u0 - self.k_m_e * x0
        g_c0 = (2.0 * self.c0) / dt
        g_eq = g_c0 + (self.k_p * self.k_p) / z_ac
        i_hist = -g_c0 * v0 + (self.k_p * f_hist) / z_ac
        return g_eq, i_hist, z_ac

    def linear_post_step(
        self, v_bar: float, v0: float, x0: float, u0: float, dt: float, f_ext_bar: float = 0.0
    ) -> Tuple[float, float, float, float, float]:
        z_ac = self.z_ac(dt)
        f_hist = f_ext_bar + (2.0 * self.m_ac / dt) * u0 - self.k_m_e * x0
        u_bar = (self.k_p * v_bar + f_hist) / z_ac
        i_c0 = (2.0 * self.c0 / dt) * (v_bar - v0)
        i_bar = i_c0 + self.k_p * u_bar
        v1 = 2.0 * v_bar - v0
        q_d1 = self.c0 * v1
        x1 = x0 + dt * u_bar
        u1 = 2.0 * u_bar - u0
        return i_bar, v1, q_d1, x1, u1

    def residual_and_jacobian_4x4_dqd_dx(
        self,
        phi_u_bar: float,
        phi_v_bar: float,
        dq_d: float,
        dx: float,
        q_d0: float,
        x0: float,
        u0: float,
        dt: float,
        f_ext_bar: float = 0.0,
    ) -> Tuple[np.ndarray, np.ndarray]:
        v_bar = phi_u_bar - phi_v_bar
        s_bar, ds_bar_ddx, d_s, dd_s_ddx = self.secant_elastance_terms(x0, dx)
        z_ac = self.z_ac(dt)
        f_hist = f_ext_bar + (2.0 * self.m_ac / dt) * u0 - self.k_m_e * x0

        inv_dt = 1.0 / dt
        q_d1 = q_d0 + dq_d
        q_d_bar = q_d0 + 0.5 * dq_d
        q_sq_qtr = 0.25 * (q_d0 * q_d0 + q_d1 * q_d1)
        f_es = d_s * q_sq_qtr

        i_bar = dq_d * inv_dt + (self.k_p * inv_dt) * dx
        f_q = (s_bar * q_d0 - v_bar) + 0.5 * s_bar * dq_d
        f_x = (z_ac * inv_dt) * dx - self.k_p * v_bar - f_es - f_hist

        res = np.array([i_bar, -i_bar, f_q, f_x], dtype=np.float64)
        J = np.array(
            [
                [0.0, 0.0, inv_dt, self.k_p * inv_dt],
                [0.0, 0.0, -inv_dt, -self.k_p * inv_dt],
                [-1.0, 1.0, 0.5 * s_bar, ds_bar_ddx * q_d_bar],
                [-self.k_p, self.k_p, -0.5 * d_s * q_d1, z_ac * inv_dt - dd_s_ddx * q_sq_qtr],
            ],
            dtype=np.float64,
        )
        return res, J

    def residual_and_jacobian_3x3_ubar(
        self,
        phi_u_bar: float,
        phi_v_bar: float,
        u_bar: float,
        q_d0: float,
        x0: float,
        u0: float,
        dt: float,
        f_ext_bar: float = 0.0,
    ) -> Tuple[np.ndarray, np.ndarray]:
        v_bar = phi_u_bar - phi_v_bar
        dx = dt * u_bar
        s_bar, ds_bar_ddx, d_s, dd_s_ddx = self.secant_elastance_terms(x0, dx)
        c_eff = 1.0 / s_bar
        dc_eff_dubar = -dt * (c_eff * c_eff) * ds_bar_ddx

        dq_d = 2.0 * (c_eff * v_bar - q_d0)
        q_d1 = q_d0 + dq_d
        dq1_dv = 2.0 * c_eff
        dq1_du = 2.0 * v_bar * dc_eff_dubar

        z_ac = self.z_ac(dt)
        f_hist = f_ext_bar + (2.0 * self.m_ac / dt) * u0 - self.k_m_e * x0
        q_sq_qtr = 0.25 * (q_d0 * q_d0 + q_d1 * q_d1)
        f_es = d_s * q_sq_qtr

        inv_dt = 1.0 / dt
        i_bar = dq_d * inv_dt + self.k_p * u_bar
        di_dv = dq1_dv * inv_dt
        di_du = self.k_p + dq1_du * inv_dt

        f_u = z_ac * u_bar - self.k_p * v_bar - f_es - f_hist
        dfu_dv = -self.k_p - 0.5 * d_s * q_d1 * dq1_dv
        dfu_du = z_ac - dt * dd_s_ddx * q_sq_qtr - 0.5 * d_s * q_d1 * dq1_du

        res = np.array([i_bar, -i_bar, f_u], dtype=np.float64)
        J = np.array(
            [
                [di_dv, -di_dv, di_du],
                [-di_dv, di_dv, -di_du],
                [dfu_dv, -dfu_dv, dfu_du],
            ],
            dtype=np.float64,
        )
        return res, J

    def schur_nodal_2x2_from_3x3(
        self,
        phi_u_bar: float,
        phi_v_bar: float,
        u_bar: float,
        q_d0: float,
        x0: float,
        u0: float,
        dt: float,
        f_ext_bar: float = 0.0,
    ) -> Tuple[np.ndarray, np.ndarray, float, float]:
        res, J = self.residual_and_jacobian_3x3_ubar(
            phi_u_bar, phi_v_bar, u_bar, q_d0, x0, u0, dt, f_ext_bar
        )
        di_dv = J[0, 0]
        di_du = J[0, 2]
        dfu_dv = J[2, 0]
        dfu_du = J[2, 2]
        f_u = res[2]

        g_eq = di_dv - (di_du * dfu_dv) / dfu_du
        i_eff = res[0] - (di_du * f_u) / dfu_du
        r_eff = np.array([i_eff, -i_eff], dtype=np.float64)
        G_2x2 = np.array([[g_eq, -g_eq], [-g_eq, g_eq]], dtype=np.float64)
        return r_eff, G_2x2, float(g_eq), float(dfu_du)


def oracle_piezo_4x4_and_3x3_decimal(
    comp: PiezoCrystalResonator,
    phi_u_bar: float,
    phi_v_bar: float,
    dq_d: float,
    dx: float,
    q_d0: float,
    x0: float,
    u0: float,
    dt: float,
    f_ext_bar: float = 0.0,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """110-digit `Decimal` oracle for BOTH `Stamp P-B` 4x4 `(dq_d, dx)` and `Stamp P-C` 3x3 `(u_bar)`."""
    D = Decimal
    pu = D(phi_u_bar); pv = D(phi_v_bar)
    dqd_d = D(dq_d); dx_d = D(dx)
    qd0_d = D(q_d0); x0_d = D(x0); u0_d = D(u0)
    dt_d = D(dt); fext_d = D(f_ext_bar)
    qd1_d = qd0_d + dqd_d

    c0_d = D(comp.c0); kp_d = D(comp.k_p)
    m_d = D(comp.m_ac); b_d = D(comp.b_ac); k_d = D(comp.k_m_e)
    gam_d = D(comp.gamma_es); ces_d = D(comp.c_es)

    half = D("0.5"); qtr = D("0.25"); two = D(2)
    z_ac = two * m_d / dt_d + b_d + half * dt_d * k_d
    f_hist = fext_d + (two * m_d / dt_d) * u0_d - k_d * x0_d
    x1_d = x0_d + dx_d

    if comp.es_mode == "impermeability":
        s_bar = (D(1) / c0_d) - gam_d * (x0_d + half * dx_d)
        ds_bar = -half * gam_d
        d_s = gam_d
        dd_s = D(0)
    else:
        cx0 = c0_d + ces_d * x0_d
        cx1 = c0_d + ces_d * x1_d
        s0 = D(1) / cx0
        s1 = D(1) / cx1
        s_bar = half * (s0 + s1)
        ds_bar = -half * ces_d * s1 * s1
        d_s = ces_d * s0 * s1
        dd_s = -ces_d * s1 * d_s

    v_bar = pu - pv
    qd_bar = qd0_d + half * dqd_d
    q_sq_qtr = qtr * (qd0_d * qd0_d + qd1_d * qd1_d)

    i_bar_4 = dqd_d / dt_d + (kp_d / dt_d) * dx_d
    fq_4 = s_bar * qd_bar - v_bar
    fx_4 = (z_ac / dt_d) * dx_d - kp_d * v_bar - d_s * q_sq_qtr - f_hist

    res_4 = np.array([float(i_bar_4), float(-i_bar_4), float(fq_4), float(fx_4)], dtype=np.float64)
    J_4 = np.array(
        [
            [0.0, 0.0, float(D(1) / dt_d), float(kp_d / dt_d)],
            [0.0, 0.0, float(-D(1) / dt_d), float(-kp_d / dt_d)],
            [-1.0, 1.0, float(half * s_bar), float(ds_bar * qd_bar)],
            [
                float(-kp_d),
                float(kp_d),
                float(-half * d_s * qd1_d),
                float(z_ac / dt_d - dd_s * q_sq_qtr),
            ],
        ],
        dtype=np.float64,
    )

    u_bar_d = dx_d / dt_d
    c_eff = D(1) / s_bar
    dc_eff_du = -dt_d * c_eff * c_eff * ds_bar
    dqd_e = two * (c_eff * v_bar - qd0_d)
    qd1_e = qd0_d + dqd_e
    dq1_dv = two * c_eff
    dq1_du = two * v_bar * dc_eff_du
    q_sq_e = qtr * (qd0_d * qd0_d + qd1_e * qd1_e)

    i_bar_3 = dqd_e / dt_d + kp_d * u_bar_d
    di_dv = dq1_dv / dt_d
    di_du = kp_d + dq1_du / dt_d
    fu_3 = z_ac * u_bar_d - kp_d * v_bar - d_s * q_sq_e - f_hist
    dfu_dv = -kp_d - half * d_s * qd1_e * dq1_dv
    dfu_du = z_ac - dt_d * dd_s * q_sq_e - half * d_s * qd1_e * dq1_du

    res_3 = np.array([float(i_bar_3), float(-i_bar_3), float(fu_3)], dtype=np.float64)
    J_3 = np.array(
        [
            [float(di_dv), float(-di_dv), float(di_du)],
            [float(-di_dv), float(di_dv), float(-di_du)],
            [float(dfu_dv), float(-dfu_dv), float(dfu_du)],
        ],
        dtype=np.float64,
    )
    return res_4, J_4, res_3, J_3


# =============================================================================
# 3. Part 2: `ElectrochemicalCell` & Cancellation-Free Nernst Binary-Entropy Secant
# =============================================================================

# 29-term Horner coefficients for |w| <= 0.50:
# 30th term <= 0.50^60 / (60 * 61) ~ 2.37e-22 << IEEE-754 float64 eps_mach!
_PSI_EVEN_COEFFS: Tuple[float, ...] = tuple(
    float(Decimal(1) / Decimal(2 * k * (2 * k + 1))) for k in range(1, 30)
)
_DPSI_DIV_W_COEFFS: Tuple[float, ...] = tuple(
    float(Decimal(1) / Decimal(2 * k + 1)) for k in range(1, 30)
)


def _psi_and_dpsi_branch(
    d_a: float,
    a0: float,
    a1: float,
    a_bar: float,
    w_tol: float = 0.50,
) -> Tuple[float, float]:
    """
    Cancellation-free evaluation of:
        psi(w)  = 1 - atanh(w)/w - 0.5 * ln(1 - w^2) = sum_{k>=1} w^(2k) / (2k*(2k+1)) >= 0,
        psi'(w) = (atanh(w) - w) / w^2               = sum_{k>=1} w^(2k-1) / (2k+1),
    for `w = d_a / (2 * a_bar) in (-1, 1)` where `a0, a1 > 0` and `d_a = a1 - a0`:
      - For `|w| <= 0.50`: 29-term positive-coefficient Horner series in `w^2`
        (truncation < 2.4e-22, ZERO subtractive cancellation!).
      - For `|w| >  0.50`: exact endpoint-ratio identity eliminating BOTH `1 - |w|`
        mantissa loss AND the `+infty - infty` cancellation of `atanh(w)/w + 0.5*ln(1 - w^2)`
        as `|w| -> 1-`:
            Phi(w)   = 1 - psi(w) = [ (2 - delta)*ln(2 - delta) - delta*ln(delta) ] / (2*|w|),
            delta    = min(a0, a1) / a_bar,   2 - delta = max(a0, a1) / a_bar,
            atanh(w) = 0.5 * ln(a1 / a0),     psi'(w) = (0.5 * ln(a1 / a0) - w) / w^2.
    """
    w = d_a / (2.0 * a_bar)
    aw = abs(w)
    if aw <= w_tol:
        w2 = w * w
        p_acc = 0.0
        for c in reversed(_PSI_EVEN_COEFFS):
            p_acc = p_acc * w2 + c
        psi_val = w2 * p_acc

        dp_acc = 0.0
        for d in reversed(_DPSI_DIV_W_COEFFS):
            dp_acc = dp_acc * w2 + d
        dpsi_val = w * dp_acc
        return psi_val, dpsi_val

    a_min = min(a0, a1)
    a_max = max(a0, a1)
    delta = a_min / a_bar
    two_m_delta = a_max / a_bar
    phi_val = (two_m_delta * math.log(two_m_delta) - delta * math.log(delta)) / (2.0 * aw)
    psi_val = 1.0 - phi_val
    atanh_w = 0.5 * math.log(a1 / a0)
    dpsi_val = (atanh_w - w) / (w * w)
    return psi_val, dpsi_val


def nernst_ocv_offset_and_deriv(
    xi0: float,
    dxi: float,
    v_t: float,
    k_reg: float = 0.0,
) -> Tuple[float, float]:
    """
    Returns `(dE_nernst_bar, dE_ocv_bar / dxi1)` WITHOUT adding `E_0`, so overpotential
    `eta_bar = (v_dl_bar - E_0) - dE_nernst_bar` preserves full 53-bit precision near `v_dl_bar ~ E_0`!
    """
    s = xi0 + dxi
    v_ts = s - xi0
    err_sum = (xi0 - (s - v_ts)) + (dxi - v_ts)
    xi1 = s + err_sum
    om_xi0 = 1.0 - xi0
    om_xi1 = (1.0 - s) - err_sum

    if not (0.0 < xi0 < 1.0) or not (0.0 < xi1 < 1.0) or not (0.0 < om_xi1 < 1.0):
        raise ValueError(f"SOC endpoints must lie strictly in (0, 1): xi0={xi0}, xi1={xi1}")

    xi_bar = 0.5 * (xi0 + xi1)
    om_xi_bar = 0.5 * (om_xi0 + om_xi1)

    two_xibar_m1 = (xi0 - 0.5) + ((s - 0.5) + err_sum)
    if abs(two_xibar_m1) <= 0.5:
        logit_bar = 2.0 * math.atanh(two_xibar_m1)
    else:
        logit_bar = math.log(xi_bar) - math.log(om_xi_bar)

    psi_w, dpsi_w = _psi_and_dpsi_branch(dxi, xi0, xi1, xi_bar)
    psi_wp, dpsi_mwp = _psi_and_dpsi_branch(-dxi, om_xi0, om_xi1, om_xi_bar)
    dpsi_wp = -dpsi_mwp

    dh_sec = logit_bar - psi_w + psi_wp
    de_offset_bar = k_reg * (0.5 * two_xibar_m1) + v_t * dh_sec

    ddh_dxi1 = (1.0 - (xi0 / xi_bar) * dpsi_w) / (2.0 * xi_bar) + (1.0 + (om_xi0 / om_xi_bar) * dpsi_wp) / (2.0 * om_xi_bar)
    de_ocv_dxi1 = 0.5 * k_reg + v_t * ddh_dxi1
    return de_offset_bar, de_ocv_dxi1


def nernst_ocv_secant_and_deriv(
    xi0: float,
    dxi: float,
    e0: float,
    v_t: float,
    k_reg: float = 0.0,
) -> Tuple[float, float]:
    """
    Cancellation-free Nernst + Redlich-Kister regular-solution binary-entropy secant OCV
    `E_ocv_bar(xi0, xi1)` and exact derivative `dE_ocv_bar / dxi1`, verified to `< 5e-16`
    across `|dxi| in [0, 0.995]` against 110-digit `Decimal`.
    """
    de_offset_bar, de_ocv_dxi1 = nernst_ocv_offset_and_deriv(xi0, dxi, v_t, k_reg)
    return e0 + de_offset_bar, de_ocv_dxi1


def naive_nernst_ocv_secant_and_deriv(
    xi0: float, dxi: float, e0: float, v_t: float, k_reg: float = 0.0
) -> Tuple[float, float]:
    """Naive difference-quotient formula exhibiting O(1/dxi) and O(1/dxi^2) cancellation."""
    if dxi == 0.0:
        return float("nan"), float("nan")
    xi1 = xi0 + dxi
    h0 = xi0 * math.log(xi0) + (1.0 - xi0) * math.log(1.0 - xi0)
    h1 = xi1 * math.log(xi1) + (1.0 - xi1) * math.log(1.0 - xi1)
    dh1 = math.log(xi1 / (1.0 - xi1))
    sec = (h1 - h0) / dxi
    dsec = (dh1 * dxi - (h1 - h0)) / (dxi * dxi)
    xi_bar = 0.5 * (xi0 + xi1)
    return e0 + k_reg * (xi_bar - 0.5) + v_t * sec, 0.5 * k_reg + v_t * dsec


def oracle_nernst_ocv_secant_decimal(
    xi0_f: float | Decimal,
    dxi_f: float | Decimal,
    e0_f: float | Decimal,
    vt_f: float | Decimal,
    kreg_f: float | Decimal = 0.0,
) -> Tuple[Decimal, Decimal]:
    """110-digit `Decimal` oracle for `(E_ocv_bar(xi0, xi1), dE_ocv_bar/dxi1)`."""
    D = Decimal
    xi0 = xi0_f if isinstance(xi0_f, Decimal) else D(xi0_f)
    dxi = dxi_f if isinstance(dxi_f, Decimal) else D(dxi_f)
    e0 = e0_f if isinstance(e0_f, Decimal) else D(e0_f)
    vt = vt_f if isinstance(vt_f, Decimal) else D(vt_f)
    kreg = kreg_f if isinstance(kreg_f, Decimal) else D(kreg_f)

    half = D("0.5"); one = D(1); two = D(2)
    xi1 = xi0 + dxi
    xi_bar = xi0 + half * dxi
    om_xi0 = one - xi0
    om_xi1 = one - xi1
    om_xi_bar = om_xi0 - half * dxi

    def _dec_psi_and_dpsi(w_d: Decimal) -> Tuple[Decimal, Decimal]:
        if w_d == 0:
            return D(0), D(0)
        if abs(w_d) <= D("0.25"):
            w2 = w_d * w_d
            wk = w2
            p_sum = D(0)
            dp_div_w = D(0)
            k = 1
            while True:
                p_add = wk / D(2 * k * (2 * k + 1))
                dp_add = (wk / w2) / D(2 * k + 1)
                p_new = p_sum + p_add
                dp_new = dp_div_w + dp_add
                if p_new == p_sum and dp_new == dp_div_w:
                    break
                p_sum = p_new
                dp_div_w = dp_new
                wk *= w2
                k += 1
            return p_sum, w_d * dp_div_w
        at_w = dec_atanh(w_d)
        p_val = one - at_w / w_d - half * dec_ln(one - w_d * w_d)
        dp_val = (at_w - w_d) / (w_d * w_d)
        return p_val, dp_val

    if abs(dxi) <= D("1e-3") * min(xi_bar, om_xi_bar):
        w_d = dxi / (two * xi_bar)
        wp_d = dxi / (two * om_xi_bar)
        pw, dpw = _dec_psi_and_dpsi(w_d)
        pwp, dpwp = _dec_psi_and_dpsi(wp_d)
        logit = dec_ln(xi_bar) - dec_ln(om_xi_bar)
        sec_h = logit - pw + pwp
        dsec_h = (one - (xi0 / xi_bar) * dpw) / (two * xi_bar) + (one + (om_xi0 / om_xi_bar) * dpwp) / (two * om_xi_bar)
    else:
        h0 = xi0 * dec_ln(xi0) + om_xi0 * dec_ln(om_xi0)
        h1 = xi1 * dec_ln(xi1) + om_xi1 * dec_ln(om_xi1)
        dh1 = dec_ln(xi1) - dec_ln(om_xi1)
        sec_h = (h1 - h0) / dxi
        dsec_h = (dh1 * dxi - (h1 - h0)) / (dxi * dxi)

    e_bar = e0 + kreg * (xi_bar - half) + vt * sec_h
    de_bar = half * kreg + vt * dsec_h
    return e_bar, de_bar


def soc_xilim(
    dxi_new: float,
    dxi_old: float,
    xi0: float,
    eps_xi: float = 1.0e-12,
) -> float:
    """C^1-smooth physical SOC boundary limiter ensuring `xi1 = xi0 + dxi in (eps_xi, 1 - eps_xi)`."""
    xi_ceil = 1.0 - eps_xi
    xi_floor = eps_xi
    xi_old = min(max(xi0 + dxi_old, xi_floor + 1.0e-15), xi_ceil - 1.0e-15)
    xi_new = xi0 + dxi_new

    step = xi_new - xi_old
    if step > 0.0:
        rem_hi = xi_ceil - xi_old
        if step > 0.5 * rem_hi:
            xi_lim = xi_ceil - (0.25 * rem_hi * rem_hi) / step
            return xi_lim - xi0
    elif step < 0.0:
        rem_lo = xi_old - xi_floor
        back = -step
        if back > 0.5 * rem_lo:
            xi_lim = xi_floor + (0.25 * rem_lo * rem_lo) / back
            return xi_lim - xi0
    return dxi_new


def butler_volmer_current_and_deriv(
    eta: float,
    i_0: float,
    v_t: float,
    alpha_a: float = 0.5,
    u_max: float = 80.0,
) -> Tuple[float, float]:
    """Cancellation-free (`expm1`) and overflow-safe (`u_max=80`) Butler-Volmer Faradaic kinetics."""
    alpha_c = 1.0 - alpha_a
    inv_vt = 1.0 / v_t
    u_a = alpha_a * eta * inv_vt
    u_c = alpha_c * eta * inv_vt

    def _expm1_and_exp_safe(u: float) -> Tuple[float, float]:
        if u > u_max:
            eu = math.exp(u_max)
            du = u - u_max
            return (eu - 1.0) + eu * du, eu
        if u < -u_max:
            eu = math.exp(-u_max)
            du = u + u_max
            return (eu - 1.0) + eu * du, eu
        return math.expm1(u), math.exp(u)

    em1_a, exp_a = _expm1_and_exp_safe(u_a)
    em1_mc, exp_mc = _expm1_and_exp_safe(-u_c)

    i_f = i_0 * (em1_a - em1_mc)
    g_f = (i_0 * inv_vt) * (alpha_a * exp_a + alpha_c * exp_mc)
    return i_f, g_f


@dataclass(frozen=True)
class ElectrochemicalCell:
    """Coupled Faraday-Nernst-Butler-Volmer Electrochemical Cell + Helmholtz Double-Layer `C_dl + R_s`."""
    name: str
    n_pos: int
    n_neg: int
    q_cap: float
    e0: float
    v_t: float
    i_0: float
    c_dl: float
    r_s: float = 0.0
    alpha_a: float = 0.5
    k_reg: float = 0.0

    def __post_init__(self) -> None:
        if (
            self.q_cap <= 0.0
            or self.v_t <= 0.0
            or self.i_0 <= 0.0
            or self.c_dl < 0.0
            or self.r_s < 0.0
            or not (0.0 < self.alpha_a < 1.0)
        ):
            raise ValueError("Invalid ElectrochemicalCell physical parameters.")

    def gibbs_chemical_energy(self, xi: float) -> float:
        if not (0.0 < xi < 1.0):
            raise ValueError(f"SOC xi must lie in (0, 1), got {xi}")
        om_xi = 1.0 - xi
        h_xi = xi * math.log(xi) + om_xi * math.log(om_xi) + math.log(2.0)
        return self.q_cap * (
            self.e0 * xi + self.v_t * h_xi + 0.5 * self.k_reg * ((xi - 0.5) ** 2)
        )

    def total_free_energy(self, v_dl: float, xi: float) -> float:
        return 0.5 * self.c_dl * (v_dl * v_dl) + self.gibbs_chemical_energy(xi)

    def equilibrium_ocv(self, xi: float) -> float:
        om_xi = 1.0 - xi
        return self.e0 + self.k_reg * (xi - 0.5) + self.v_t * (math.log(xi) - math.log(om_xi))

    def residual_and_jacobian_4x4(
        self,
        phi_u_bar: float,
        phi_v_bar: float,
        v_dl_bar: float,
        dxi: float,
        v_dl_0: float,
        xi0: float,
        dt: float,
        soc_scaling: str = "ampere",
    ) -> Tuple[np.ndarray, np.ndarray]:
        v_term_bar = phi_u_bar - phi_v_bar
        g_dl = (2.0 * self.c_dl) / dt
        i_dl_bar = g_dl * (v_dl_bar - v_dl_0)

        # Group (v_dl_bar - E_0) - dE_nernst_bar so E_0 never absorbs mantissa bits of dE_nernst_bar!
        de_offset_bar, de_ocv_dxi1 = nernst_ocv_offset_and_deriv(
            xi0, dxi, self.v_t, self.k_reg
        )
        eta_bar = (v_dl_bar - self.e0) - de_offset_bar
        i_f, g_f = butler_volmer_current_and_deriv(
            eta_bar, self.i_0, self.v_t, self.alpha_a
        )

        i_cell = i_dl_bar + i_f
        di_cell_dvdl = g_dl + g_f
        di_cell_ddxi = -g_f * de_ocv_dxi1

        f_dl = v_dl_bar + self.r_s * i_cell - v_term_bar
        dfdl_dvdl = 1.0 + self.r_s * di_cell_dvdl
        dfdl_ddxi = self.r_s * di_cell_ddxi

        c_xi = self.q_cap / dt
        if soc_scaling == "ampere":
            f_xi = c_xi * dxi - i_f
            dfxi_dvdl = -g_f
            dfxi_ddxi = c_xi + g_f * de_ocv_dxi1
        elif soc_scaling == "dimensionless":
            inv_c_xi = dt / self.q_cap
            f_xi = dxi - inv_c_xi * i_f
            dfxi_dvdl = -inv_c_xi * g_f
            dfxi_ddxi = 1.0 + inv_c_xi * g_f * de_ocv_dxi1
        else:
            raise ValueError(f"Unknown soc_scaling: {soc_scaling}")

        res = np.array([i_cell, -i_cell, f_dl, f_xi], dtype=np.float64)
        J = np.array(
            [
                [0.0, 0.0, di_cell_dvdl, di_cell_ddxi],
                [0.0, 0.0, -di_cell_dvdl, -di_cell_ddxi],
                [-1.0, 1.0, dfdl_dvdl, dfdl_ddxi],
                [0.0, 0.0, dfxi_dvdl, dfxi_ddxi],
            ],
            dtype=np.float64,
        )
        return res, J

    def schur_nodal_2x2(
        self,
        phi_u_bar: float,
        phi_v_bar: float,
        v_dl_bar: float,
        dxi: float,
        v_dl_0: float,
        xi0: float,
        dt: float,
    ) -> Tuple[np.ndarray, np.ndarray, float, float]:
        """
        Cancellation-free discrete-Randles 2x2 Schur-eliminated nodal stamp:
            det_22    = (1 + R_s*G_dl)*(C_xi + g_F*E'_xi1) + R_s*g_F*C_xi > 0,
            g_F_eff   = (g_F * C_xi) / (C_xi + g_F * E'_xi1) > 0,
            G_cell_eq = (G_dl + g_F_eff) / (1 + R_s * (G_dl + g_F_eff)) > 0.
        """
        v_term_bar = phi_u_bar - phi_v_bar
        g_dl = (2.0 * self.c_dl) / dt
        i_dl_bar = g_dl * (v_dl_bar - v_dl_0)

        de_offset_bar, de_ocv_dxi1 = nernst_ocv_offset_and_deriv(xi0, dxi, self.v_t, self.k_reg)
        eta_bar = (v_dl_bar - self.e0) - de_offset_bar
        i_f, g_f = butler_volmer_current_and_deriv(eta_bar, self.i_0, self.v_t, self.alpha_a)

        i_cell = i_dl_bar + i_f
        c_xi = self.q_cap / dt
        f_dl = v_dl_bar + self.r_s * i_cell - v_term_bar
        f_xi = c_xi * dxi - i_f

        denom_xi = c_xi + g_f * de_ocv_dxi1
        g_f_eff = (g_f * c_xi) / denom_xi
        g_int = g_dl + g_f_eff
        denom_randles = 1.0 + self.r_s * g_int
        g_cell_eq = g_int / denom_randles
        det_22 = (1.0 + self.r_s * g_dl) * denom_xi + self.r_s * g_f * c_xi

        # Exact algebraically simplified r_eff:
        # i_eff = i_cell - [ g_int * f_dl - (g_F * E'_xi1 / denom_xi) * f_xi ] / denom_randles
        # Note i_cell - (g_int * R_s * i_cell) / denom_randles = i_cell / denom_randles!
        # Exact cancellation-free Randles effective current (cancels G_dl*v_dl_bar and g_F*E'_xi1*i_F analytically!):
        i_eff = (
            g_dl * (v_term_bar - v_dl_0)
            + (c_xi / denom_xi) * (i_f + g_f * de_ocv_dxi1 * dxi)
            - g_f_eff * (v_dl_bar - v_term_bar)
        ) / denom_randles
        r_eff = np.array([i_eff, -i_eff], dtype=np.float64)
        G_2x2 = np.array([[g_cell_eq, -g_cell_eq], [-g_cell_eq, g_cell_eq]], dtype=np.float64)
        return r_eff, G_2x2, float(g_cell_eq), float(det_22)


def oracle_electrochem_4x4_decimal(
    cell: ElectrochemicalCell,
    phi_u_bar: float,
    phi_v_bar: float,
    v_dl_bar: float,
    dxi: float,
    v_dl_0: float,
    xi0: float,
    dt: float,
    soc_scaling: str = "ampere",
) -> Tuple[np.ndarray, np.ndarray, List[Decimal], List[List[Decimal]]]:
    """110-digit `Decimal` oracle for `ElectrochemicalCell.residual_and_jacobian_4x4`."""
    D = Decimal
    pu = D(phi_u_bar); pv = D(phi_v_bar)
    vdl = D(v_dl_bar); dxi_d = D(dxi)
    vdl0 = D(v_dl_0); xi0_d = D(xi0); dt_d = D(dt)

    qcap = D(cell.q_cap); e0 = D(cell.e0); vt = D(cell.v_t)
    i0 = D(cell.i_0); cdl = D(cell.c_dl); rs = D(cell.r_s)
    aa = D(cell.alpha_a); ac = D(1) - aa; kreg = D(cell.k_reg)

    g_dl = D(2) * cdl / dt_d
    i_dl = g_dl * (vdl - vdl0)
    e_bar, de_bar = oracle_nernst_ocv_secant_decimal(xi0_d, dxi_d, e0, vt, kreg)
    eta = vdl - e_bar

    exp_a = dec_exp(aa * eta / vt)
    exp_mc = dec_exp(-ac * eta / vt)
    i_f = i0 * (exp_a - exp_mc)
    g_f = (i0 / vt) * (aa * exp_a + ac * exp_mc)

    i_cell = i_dl + i_f
    dic_dvdl = g_dl + g_f
    dic_ddxi = -g_f * de_bar

    f_dl = vdl + rs * i_cell - (pu - pv)
    dfdl_dvdl = D(1) + rs * dic_dvdl
    dfdl_ddxi = rs * dic_ddxi

    c_xi = qcap / dt_d
    if soc_scaling == "ampere":
        f_xi = c_xi * dxi_d - i_f
        dfxi_dvdl = -g_f
        dfxi_ddxi = c_xi + g_f * de_bar
    else:
        inv_cxi = dt_d / qcap
        f_xi = dxi_d - inv_cxi * i_f
        dfxi_dvdl = -inv_cxi * g_f
        dfxi_ddxi = D(1) + inv_cxi * g_f * de_bar

    res_dec = [i_cell, -i_cell, f_dl, f_xi]
    J_dec = [
        [D(0), D(0), dic_dvdl, dic_ddxi],
        [D(0), D(0), -dic_dvdl, -dic_ddxi],
        [D(-1), D(1), dfdl_dvdl, dfdl_ddxi],
        [D(0), D(0), dfxi_dvdl, dfxi_ddxi],
    ]
    res = np.array([float(v) for v in res_dec], dtype=np.float64)
    J = np.array([[float(v) for v in row] for row in J_dec], dtype=np.float64)
    return res, J, res_dec, J_dec


# =============================================================================
# 4. Exact Port of JS `validateCircuit` Topological C-V Loop & Ground Connectivity
# =============================================================================

@dataclass(frozen=True)
class BranchSpec:
    comp_id: str
    comp_type: str
    u: int
    v: int
    c0: float = 0.0
    c_dl: float = 0.0
    r_s: float = 0.0
    c_j: float = 0.0


def validate_circuit_topology(num_nodes: int, has_ground: bool, branches: Sequence[BranchSpec]) -> Dict[str, object]:
    if not branches:
        return {"valid": False, "hasCVLoop": False, "offenderIds": [], "reason": "Empty circuit"}
    if not has_ground:
        return {"valid": False, "hasCVLoop": False, "offenderIds": [], "reason": "Missing Ground"}

    adj: List[List[int]] = [[] for _ in range(num_nodes + 1)]
    cv_comps: List[BranchSpec] = []

    for b in branches:
        if b.comp_type != "CurrentSource":
            adj[b.u].append(b.v)
            adj[b.v].append(b.u)

        if b.comp_type in ("Capacitor", "NonlinearCapacitor", "ElectrostaticMEMS", "VoltageSource"):
            cv_comps.append(b)
        elif b.comp_type == "JosephsonJunction" and b.c_j > 0.0:
            cv_comps.append(b)
        elif b.comp_type == "PiezoCrystalResonator" and b.c0 > 0.0:
            cv_comps.append(b)
        elif b.comp_type == "ElectrochemicalCell" and b.r_s <= 0.0 and b.c_dl > 0.0:
            cv_comps.append(b)

    vis = [False] * (num_nodes + 1)
    vis[0] = True
    queue = [0]
    while queue:
        cur = queue.pop(0)
        for nb in adj[cur]:
            if not vis[nb]:
                vis[nb] = True
                queue.append(nb)
    for idx in range(1, num_nodes + 1):
        if not vis[idx]:
            return {"valid": False, "hasCVLoop": False, "offenderIds": [], "reason": f"Floating node {idx}"}

    cv_adj: List[List[Tuple[int, BranchSpec]]] = [[] for _ in range(num_nodes + 1)]
    for cb in cv_comps:
        if cb.u == cb.v:
            if cb.comp_type == "VoltageSource":
                return {"valid": False, "hasCVLoop": True, "offenderIds": [cb.comp_id], "reason": "Shorted VSource"}
            continue
        parent: Dict[int, Tuple[int, BranchSpec]] = {}
        seen = {cb.u}
        bfs = [cb.u]
        found = False
        while bfs:
            cur = bfs.pop(0)
            if cur == cb.v:
                found = True
                break
            for nxt, edge_b in cv_adj[cur]:
                if nxt not in seen:
                    seen.add(nxt)
                    parent[nxt] = (cur, edge_b)
                    bfs.append(nxt)
        if found:
            cycle = [cb]
            walk = cb.v
            while walk != cb.u:
                prev_n, prev_b = parent[walk]
                cycle.append(prev_b)
                walk = prev_n
            if any(x.comp_type == "VoltageSource" for x in cycle):
                return {
                    "valid": False,
                    "hasCVLoop": True,
                    "offenderIds": [x.comp_id for x in cycle],
                    "reason": "Degenerate C-V loop",
                }
        cv_adj[cb.u].append((cb.v, cb))
        cv_adj[cb.v].append((cb.u, cb))

    return {"valid": True, "hasCVLoop": False, "offenderIds": [], "reason": ""}


# =============================================================================
# 5. Audit Suites
# =============================================================================

def audit_part1_piezo_jacobians_and_energy() -> None:
    print("=" * 82)
    print("PART 1: PiezoCrystalResonator Analytical Jacobians, Stamps, pow2Scale & Energy Audit")
    print("=" * 82)

    configs = [
        PiezoCrystalResonator("XTAL_32k_lin", 1, 2, c0=1.5e-12, k_p=1.2e-3, m_ac=1.0e-6, b_ac=2.0e-4, k_m_e=4.238e4),
        PiezoCrystalResonator(
            "XTAL_10M_es_imp", 1, 2, c0=4.0e-12, k_p=4.5e-3, m_ac=2.5e-8, b_ac=1.5e-4, k_m_e=9.87e7,
            gamma_es=1.8e16, es_mode="impermeability",
        ),
        PiezoCrystalResonator(
            "PMNPT_es_cap", 1, 2, c0=2.5e-9, k_p=0.18, m_ac=1.2e-4, b_ac=0.05, k_m_e=3.5e6,
            c_es=4.0e-4, es_mode="capacitance",
        ),
    ]

    test_states = [
        (1.25, -0.35, 2.0e-12, 0.0, 0.0, 0.0, 1.0e-6, 0.0),
        (3.30, 0.10, -1.5e-12, 1.2e-9, -4.0e-4, 1.0e-18, 2.0e-7, 1.5e-5),
        (-2.40, 0.80, 4.2e-12, -3.5e-9, 1.1e-3, -4.7e-10, 5.0e-8, -2.0e-4),
        (12.0, -3.0, 1.8e-8, 2.5e-7, -0.02, 8.4e-8, 1.0e-5, 0.015),
    ]

    max_dec_err_4x4 = 0.0
    max_fd_err_4x4 = 0.0
    max_dec_err_3x3 = 0.0
    max_fd_err_3x3 = 0.0
    max_schur_err = 0.0

    for comp in configs:
        l_es = comp.characteristic_es_length
        for (pu, pv, qd0_raw, x0, u0, dx, dt, fext) in test_states:
            v_scale = max(1.0, abs(pu - pv))
            qd0 = comp.c0 * v_scale * (1.0 if qd0_raw >= 0.0 else -1.0) * 0.65
            dq_d = comp.c0 * (1.45 * (pu - pv)) - 1.25 * qd0

            res4, J4 = comp.residual_and_jacobian_4x4_dqd_dx(pu, pv, dq_d, dx, qd0, x0, u0, dt, fext)
            u_bar = dx / dt
            res3, J3 = comp.residual_and_jacobian_3x3_ubar(pu, pv, u_bar, qd0, x0, u0, dt, fext)

            res4_dec, J4_dec, res3_dec, J3_dec = oracle_piezo_4x4_and_3x3_decimal(
                comp, pu, pv, dq_d, dx, qd0, x0, u0, dt, fext
            )

            scales4 = np.array([v_scale, v_scale, max(comp.c0 * v_scale, abs(dq_d)), max(l_es, abs(dx))], dtype=np.float64)
            scales3 = np.array([v_scale, v_scale, max(l_es / dt, abs(u_bar))], dtype=np.float64)

            r4_scales = np.array([
                max(abs(res4_dec[0]), comp.c0 * v_scale / dt),
                max(abs(res4_dec[1]), comp.c0 * v_scale / dt),
                max(abs(res4_dec[2]), v_scale),
                max(abs(res4_dec[3]), abs(comp.k_p) * v_scale, comp.z_ac(dt) * max(abs(dx), 1.0e-12) / dt),
            ], dtype=np.float64)
            r3_scales = np.array([r4_scales[0], r4_scales[1], r4_scales[3]], dtype=np.float64)

            max_dec_err_4x4 = max(
                max_dec_err_4x4,
                scaled_jacobian_rel_error(J4, J4_dec),
                float(np.max(np.abs(res4 - res4_dec) / r4_scales)),
            )
            max_dec_err_3x3 = max(
                max_dec_err_3x3,
                scaled_jacobian_rel_error(J3, J3_dec),
                float(np.max(np.abs(res3 - res3_dec) / r3_scales)),
            )

            J4_fd = richardson_6th_order_jacobian(
                lambda z: comp.residual_and_jacobian_4x4_dqd_dx(z[0], z[1], z[2], z[3], qd0, x0, u0, dt, fext)[0],
                np.array([pu, pv, dq_d, dx], dtype=np.float64),
                base_eps=5.0e-4,
                col_scales=scales4,
            )
            max_fd_err_4x4 = max(max_fd_err_4x4, scaled_jacobian_rel_error(J4, J4_fd, col_scales=scales4))

            J3_fd = richardson_6th_order_jacobian(
                lambda z: comp.residual_and_jacobian_3x3_ubar(z[0], z[1], z[2], qd0, x0, u0, dt, fext)[0],
                np.array([pu, pv, u_bar], dtype=np.float64),
                base_eps=5.0e-4,
                col_scales=scales3,
            )
            max_fd_err_3x3 = max(max_fd_err_3x3, scaled_jacobian_rel_error(J3, J3_fd, col_scales=scales3))

            r_schur, G_schur, g_eq_nl, _ = comp.schur_nodal_2x2_from_3x3(pu, pv, u_bar, qd0, x0, u0, dt, fext)
            G_ext = np.array([[0.05, 0.0], [0.0, 0.1]], dtype=np.float64)
            J_full = J3.copy()
            J_full[0:2, 0:2] += G_ext
            rhs_full = -res3.copy()
            rhs_full[0:2] -= G_ext @ np.array([pu, pv])
            d_full = solve_js_equilibrated(J_full, rhs_full, refine_steps=2)
            d_nodal = np.linalg.solve(G_ext + G_schur, -(r_schur + G_ext @ np.array([pu, pv])))
            max_schur_err = max(
                max_schur_err,
                float(np.linalg.norm(d_full[0:2] - d_nodal) / max(1.0e-30, np.linalg.norm(d_full[0:2]))),
            )
            if comp.is_linear:
                g_eq_lin, _, _ = comp.linear_nodal_stamp_2x2(qd0 / comp.c0, x0, u0, dt, fext)
                max_schur_err = max(max_schur_err, abs(g_eq_nl - g_eq_lin) / g_eq_lin)

    print(f"  [1.1] Stamp P-B (4x4 dq_d, dx) vs 110-digit Decimal max rel err : {max_dec_err_4x4:.3e}")
    print(f"  [1.1] Stamp P-B (4x4 dq_d, dx) vs 6th-order FD max rel err      : {max_fd_err_4x4:.3e}")
    print(f"  [1.1] Stamp P-C (3x3 u_bar)    vs 110-digit Decimal max rel err : {max_dec_err_3x3:.3e}")
    print(f"  [1.1] Stamp P-C (3x3 u_bar)    vs 6th-order FD max rel err      : {max_fd_err_3x3:.3e}")
    print(f"  [1.1] Stamp P-D (2x2 Schur)    vs 3x3 & P-A linear step err     : {max_schur_err:.3e}")
    assert max_dec_err_4x4 < 1.0e-15, f"4x4 Decimal mismatch: {max_dec_err_4x4}"
    assert max_dec_err_3x3 < 1.0e-15, f"3x3 Decimal mismatch: {max_dec_err_3x3}"
    assert max_fd_err_4x4 < 1.0e-12, f"4x4 FD mismatch: {max_fd_err_4x4}"
    assert max_fd_err_3x3 < 1.0e-12, f"3x3 FD mismatch: {max_fd_err_3x3}"
    assert max_schur_err < 1.0e-15, f"Schur mismatch: {max_schur_err}"

    # 1.2 Linear Piezoelectric Transient: Stamp P-A (0-extra-row 2x2) vs P-B (4x4) vs P-C (3x3)
    piezo_lin = PiezoCrystalResonator(
        "PZT_lin", 1, 0, c0=2.0e-9, k_p=0.05, m_ac=2.5e-5, b_ac=0.012, k_m_e=2.5e5
    )
    l_m, c_m, r_m, f_s, f_p = piezo_lin.bvd_motional_params
    r_drive = 200.0
    g_drive = 1.0 / r_drive
    dt_lin = math.ldexp(1.0, -22)  # ~2.384e-7 s (exact binary float64 step eliminates dx/dt rounding)
    n_steps = 400

    qd0_a = 0.0; v0_a = 0.0; x0_a = 0.0; u0_a = 0.0
    qd0_b = 0.0; x0_b = 0.0; u0_b = 0.0
    qd0_c = 0.0; x0_c = 0.0; u0_c = 0.0

    e_init_lin = piezo_lin.total_energy(0.0, 0.0, 0.0)
    w_elec_lin = 0.0
    q_diss_lin = 0.0
    max_single_step_diff = 0.0
    hist_a: List[Tuple[float, float, float]] = []
    hist_b: List[Tuple[float, float, float]] = []
    hist_c: List[Tuple[float, float, float]] = []
    max_step_energy_err_lin = 0.0

    for step in range(n_steps):
        t_mid = (step + 0.5) * dt_lin
        vs_bar = 2.5 * math.sin(2.0 * math.pi * f_s * t_mid) + 0.8 * math.cos(2.0 * math.pi * f_p * t_mid)
        f_ext_bar = 1.0e-3 * math.sin(2.0 * math.pi * 0.5 * f_s * t_mid)

        g_eq, i_hist, _ = piezo_lin.linear_nodal_stamp_2x2(v0_a, x0_a, u0_a, dt_lin, f_ext_bar)
        phi1_a = (g_drive * vs_bar - i_hist) / (g_drive + g_eq)
        e_prev = piezo_lin.total_energy(qd0_a, x0_a, u0_a)
        i_a, _, _, x1_a, u1_a = piezo_lin.linear_post_step(phi1_a, v0_a, x0_a, u0_a, dt_lin, f_ext_bar)
        qd1_a = qd0_a + 2.0 * (piezo_lin.c0 * phi1_a - qd0_a)
        v1_a = qd1_a / piezo_lin.c0
        u_bar_a = (x1_a - x0_a) / dt_lin
        e_next = piezo_lin.total_energy(qd1_a, x1_a, u1_a)

        step_diss = dt_lin * piezo_lin.b_ac * (u_bar_a * u_bar_a)
        step_work = dt_lin * phi1_a * i_a + dt_lin * f_ext_bar * u_bar_a
        max_step_energy_err_lin = max(max_step_energy_err_lin, abs((e_next - e_prev) + step_diss - step_work))
        w_elec_lin += step_work
        q_diss_lin += step_diss

        r4_ss, J4_ss = piezo_lin.residual_and_jacobian_4x4_dqd_dx(0.0, 0.0, 0.0, 0.0, piezo_lin.c0 * v0_a, x0_a, u0_a, dt_lin, f_ext_bar)
        J_b_ss = np.array(
            [[g_drive + J4_ss[0, 0], J4_ss[0, 2], J4_ss[0, 3]], [J4_ss[2, 0], J4_ss[2, 2], J4_ss[2, 3]], [J4_ss[3, 0], J4_ss[3, 2], J4_ss[3, 3]]],
            dtype=np.float64,
        )
        y_b_ss = solve_js_equilibrated(J_b_ss, -np.array([-g_drive * vs_bar + r4_ss[0], r4_ss[2], r4_ss[3]], dtype=np.float64), refine_steps=2)
        r3_ss, J3_ss = piezo_lin.residual_and_jacobian_3x3_ubar(0.0, 0.0, 0.0, qd0_a, x0_a, u0_a, dt_lin, f_ext_bar)
        J_c_ss = np.array([[g_drive + J3_ss[0, 0], J3_ss[0, 2]], [J3_ss[2, 0], J3_ss[2, 2]]], dtype=np.float64)
        y_c_ss = solve_js_equilibrated(J_c_ss, -np.array([-g_drive * vs_bar + r3_ss[0], r3_ss[2]], dtype=np.float64), refine_steps=2)
        max_single_step_diff = max(
            max_single_step_diff,
            abs(phi1_a - float(y_b_ss[0])) / max(1.0, abs(phi1_a)),
            abs(phi1_a - float(y_c_ss[0])) / max(1.0, abs(phi1_a)),
        )

        # Independent 400-step Stamp P-B evolution (warm-started from previous state + Newton refinement)
        y_b = np.array([qd0_b / piezo_lin.c0, 0.0, dt_lin * u0_b], dtype=np.float64)
        for _ in range(3):
            r4_b, J4 = piezo_lin.residual_and_jacobian_4x4_dqd_dx(y_b[0], 0.0, y_b[1], y_b[2], qd0_b, x0_b, u0_b, dt_lin, f_ext_bar)
            J_b = np.array(
                [[g_drive + J4[0, 0], J4[0, 2], J4[0, 3]], [J4[2, 0], J4[2, 2], J4[2, 3]], [J4[3, 0], J4[3, 2], J4[3, 3]]],
                dtype=np.float64,
            )
            F_b = np.array([g_drive * (y_b[0] - vs_bar) + r4_b[0], r4_b[2], r4_b[3]], dtype=np.float64)
            y_b += solve_js_equilibrated(J_b, -F_b, refine_steps=1)
        phi1_b, dqd_b, dx_b = float(y_b[0]), float(y_b[1]), float(y_b[2])
        qd1_b = qd0_b + dqd_b
        x1_b = x0_b + dx_b
        u1_b = 2.0 * (dx_b / dt_lin) - u0_b

        # Independent 400-step Stamp P-C evolution (warm-started from previous state + Newton refinement)
        y_c = np.array([qd0_c / piezo_lin.c0, u0_c], dtype=np.float64)
        for _ in range(3):
            r3_c, J3 = piezo_lin.residual_and_jacobian_3x3_ubar(y_c[0], 0.0, y_c[1], qd0_c, x0_c, u0_c, dt_lin, f_ext_bar)
            J_c = np.array([[g_drive + J3[0, 0], J3[0, 2]], [J3[2, 0], J3[2, 2]]], dtype=np.float64)
            F_c = np.array([g_drive * (y_c[0] - vs_bar) + r3_c[0], r3_c[2]], dtype=np.float64)
            y_c += solve_js_equilibrated(J_c, -F_c, refine_steps=1)
        phi1_c, ubar_c = float(y_c[0]), float(y_c[1])
        qd1_c = qd0_c + 2.0 * (piezo_lin.c0 * phi1_c - qd0_c)
        x1_c = x0_c + dt_lin * ubar_c
        u1_c = 2.0 * ubar_c - u0_c

        hist_a.append((phi1_a, x1_a, u1_a))
        hist_b.append((phi1_b, x1_b, u1_b))
        hist_c.append((phi1_c, x1_c, u1_c))

        qd0_a, v0_a, x0_a, u0_a = qd1_a, v1_a, x1_a, u1_a
        qd0_b, x0_b, u0_b = qd1_b, x1_b, u1_b
        qd0_c, x0_c, u0_c = qd1_c, x1_c, u1_c

    arr_a = np.array(hist_a)
    arr_b = np.array(hist_b)
    arr_c = np.array(hist_c)
    peaks = np.max(np.abs(arr_a), axis=0)
    max_pa_pb_diff = float(np.max(np.abs(arr_a - arr_b) / peaks))
    max_pa_pc_diff = float(np.max(np.abs(arr_a - arr_c) / peaks))

    e_final_lin = piezo_lin.total_energy(qd0_a, x0_a, u0_a)
    cum_energy_err_lin = abs((e_final_lin - e_init_lin) + q_diss_lin - w_elec_lin)

    print(f"  [1.2] BVD Resonance f_s = {f_s:.2f} Hz, f_p = {f_p:.2f} Hz (L_m={l_m*1e3:.3f} mH, C_m={c_m*1e9:.3f} nF)")
    print(f"  [1.2] Linear Stamp P-A vs P-B & P-C single-step max rel diff    : {max_single_step_diff:.3e} (< 1e-15)")
    print(f"  [1.2] Linear Stamp P-A vs P-B / P-C 400-step high-Q traj diff   : {max_pa_pb_diff:.3e} / {max_pa_pc_diff:.3e}")
    print(f"  [1.2] Linear Piezo discrete energy err (step / 400-step cum)    : {max_step_energy_err_lin:.3e} J / {cum_energy_err_lin:.3e} J")
    assert max_single_step_diff < 1.0e-15, f"Single-step P-A vs P-B/P-C mismatch: {max_single_step_diff}"
    assert max_pa_pb_diff < 5.0e-15 and max_pa_pc_diff < 5.0e-15, f"400-step high-Q drift: {max_pa_pb_diff}, {max_pa_pc_diff}"
    assert max_step_energy_err_lin < 1.0e-18 and cum_energy_err_lin < 1.0e-18, (
        f"Linear piezo energy drift exceeded 1e-18 J: {max_step_energy_err_lin}, {cum_energy_err_lin}"
    )

    # 1.3 Nonlinear Electrostrictive Transient: Stamp P-B (4x4) vs P-C (3x3) vs P-D (2x2 Schur)
    for es_comp in [
        PiezoCrystalResonator(
            "Piezo_ES_imp", 1, 0, c0=2.0e-9, k_p=0.04, m_ac=2.5e-5, b_ac=0.0, k_m_e=2.5e5,
            gamma_es=3.5e13, es_mode="impermeability",
        ),
        PiezoCrystalResonator(
            "Piezo_ES_cap", 1, 0, c0=2.0e-9, k_p=0.04, m_ac=2.5e-5, b_ac=0.008, k_m_e=2.5e5,
            c_es=2.0e-4, es_mode="capacitance",
        ),
    ]:
        qd0_b = 0.0; x0_b = 0.0; u0_b = 0.0
        qd0_c = 0.0; x0_c = 0.0; u0_c = 0.0
        qd0_d = 0.0; x0_d = 0.0; u0_d = 0.0

        e_init_nl = es_comp.total_energy(0.0, 0.0, 0.0)
        w_tot_nl = 0.0
        q_diss_nl = 0.0
        tr_b: List[Tuple[float, float, float]] = []
        tr_c: List[Tuple[float, float, float]] = []
        tr_d: List[Tuple[float, float, float]] = []
        max_ss_nl = 0.0
        max_step_e_nl = 0.0

        for step in range(300):
            t_mid = (step + 0.5) * dt_lin
            vs_bar = 4.0 * math.sin(2.0 * math.pi * 1.5e5 * t_mid)

            yb = np.array([qd0_b * es_comp.elastance(x0_b), 0.0, dt_lin * u0_b], dtype=np.float64)
            for _ in range(15):
                r4, J4 = es_comp.residual_and_jacobian_4x4_dqd_dx(yb[0], 0.0, yb[1], yb[2], qd0_b, x0_b, u0_b, dt_lin)
                Fb = np.array([g_drive * (yb[0] - vs_bar) + r4[0], r4[2], r4[3]], dtype=np.float64)
                Jb = np.array(
                    [
                        [g_drive + J4[0, 0], J4[0, 2], J4[0, 3]],
                        [J4[2, 0], J4[2, 2], J4[2, 3]],
                        [J4[3, 0], J4[3, 2], J4[3, 3]],
                    ],
                    dtype=np.float64,
                )
                dyb = solve_py_equilibrated(Jb, -Fb)
                yb += dyb
                if np.max(np.abs(dyb)) < 1.0e-16:
                    break
            phi1_b, dqd_b, dx_b = float(yb[0]), float(yb[1]), float(yb[2])
            qd1_b = qd0_b + dqd_b
            x1_b = x0_b + dx_b
            u1_b = 2.0 * (dx_b / dt_lin) - u0_b

            yc = np.array([qd0_c * es_comp.elastance(x0_c), u0_c], dtype=np.float64)
            for _ in range(15):
                r3, J3 = es_comp.residual_and_jacobian_3x3_ubar(yc[0], 0.0, yc[1], qd0_c, x0_c, u0_c, dt_lin)
                Fc = np.array([g_drive * (yc[0] - vs_bar) + r3[0], r3[2]], dtype=np.float64)
                Jc = np.array([[g_drive + J3[0, 0], J3[0, 2]], [J3[2, 0], J3[2, 2]]], dtype=np.float64)
                dyc = solve_js_equilibrated(Jc, -Fc)
                yc += dyc
                if np.max(np.abs(dyc)) < 1.0e-16:
                    break
            phi1_c, ubar_c = float(yc[0]), float(yc[1])
            s_bar_c, _, _, _ = es_comp.secant_elastance_terms(x0_c, dt_lin * ubar_c)
            dqd_c = 2.0 * (phi1_c / s_bar_c - qd0_c)
            qd1_c = qd0_c + dqd_c
            x1_c = x0_c + dt_lin * ubar_c
            u1_c = 2.0 * ubar_c - u0_c
            i_bar_c = dqd_c / dt_lin + es_comp.k_p * ubar_c

            phi1_d = qd0_d * es_comp.elastance(x0_d)
            ubar_d = u0_d
            for _ in range(15):
                r_s, _, g_eq_s, dfu_du = es_comp.schur_nodal_2x2_from_3x3(phi1_d, 0.0, ubar_d, qd0_d, x0_d, u0_d, dt_lin)
                r3_d, J3_d = es_comp.residual_and_jacobian_3x3_ubar(phi1_d, 0.0, ubar_d, qd0_d, x0_d, u0_d, dt_lin)
                dphi = -(g_drive * (phi1_d - vs_bar) + r_s[0]) / (g_drive + g_eq_s)
                dubar = -(r3_d[2] + J3_d[2, 0] * dphi) / dfu_du
                phi1_d += dphi
                ubar_d += dubar
                if max(abs(dphi), abs(dubar)) < 1.0e-16:
                    break
            s_bar_d, _, _, _ = es_comp.secant_elastance_terms(x0_d, dt_lin * ubar_d)
            qd1_d = qd0_d + 2.0 * (phi1_d / s_bar_d - qd0_d)
            x1_d = x0_d + dt_lin * ubar_d
            u1_d = 2.0 * ubar_d - u0_d

            e_prev_nl = es_comp.total_energy(qd0_c, x0_c, u0_c)
            e_next_nl = es_comp.total_energy(qd1_c, x1_c, u1_c)
            d_step = dt_lin * es_comp.b_ac * (ubar_c * ubar_c)
            w_step = dt_lin * phi1_c * i_bar_c
            max_step_e_nl = max(max_step_e_nl, abs((e_next_nl - e_prev_nl) + d_step - w_step))
            w_tot_nl += w_step
            q_diss_nl += d_step

            # Single-step P-B vs P-C vs P-D check from common start-of-step state (qd0_c, x0_c, u0_c)
            yb_ss = np.array([phi1_c, dqd_c, dt_lin * ubar_c], dtype=np.float64)
            for _ in range(4):
                r4s, J4s = es_comp.residual_and_jacobian_4x4_dqd_dx(yb_ss[0], 0.0, yb_ss[1], yb_ss[2], qd0_c, x0_c, u0_c, dt_lin)
                Fbs = np.array([g_drive * (yb_ss[0] - vs_bar) + r4s[0], r4s[2], r4s[3]], dtype=np.float64)
                Jbs = np.array([[g_drive + J4s[0, 0], J4s[0, 2], J4s[0, 3]], [J4s[2, 0], J4s[2, 2], J4s[2, 3]], [J4s[3, 0], J4s[3, 2], J4s[3, 3]]], dtype=np.float64)
                yb_ss += solve_py_equilibrated(Jbs, -Fbs)
            max_ss_nl = max(max_ss_nl, abs(float(yb_ss[0]) - phi1_c) / max(1.0, abs(phi1_c)))
            tr_b.append((phi1_b, qd1_b, x1_b))
            tr_c.append((phi1_c, qd1_c, x1_c))
            tr_d.append((phi1_d, qd1_d, x1_d))

            qd0_b, x0_b, u0_b = qd1_b, x1_b, u1_b
            qd0_c, x0_c, u0_c = qd1_c, x1_c, u1_c
            qd0_d, x0_d, u0_d = qd1_d, x1_d, u1_d

        ab_nl = np.array(tr_b); ac_nl = np.array(tr_c); ad_nl = np.array(tr_d)
        pk_nl = np.max(np.abs(ac_nl), axis=0)
        max_pb_pc_nl = float(np.max(np.abs(ab_nl - ac_nl) / pk_nl))
        max_pc_pd_nl = float(np.max(np.abs(ac_nl - ad_nl) / pk_nl))

        e_final_nl = es_comp.total_energy(qd0_c, x0_c, u0_c)
        cum_e_nl = abs((e_final_nl - e_init_nl) + q_diss_nl - w_tot_nl)
        print(
            f"  [1.3] {es_comp.name:12s} single-step={max_ss_nl:.3e}, 300-step P-B/C={max_pb_pc_nl:.3e}, "
            f"P-C/D={max_pc_pd_nl:.3e}, energy err={cum_e_nl:.3e} J"
        )
        assert max_ss_nl < 1.0e-15, f"Nonlinear single-step P-B vs P-C mismatch: {max_ss_nl}"
        assert max_pb_pc_nl < 1.0e-14 and max_pc_pd_nl < 1.0e-14, f"Nonlinear 300-step drift: {max_pb_pc_nl}"
        assert max_step_e_nl < 1.0e-18 and cum_e_nl < 1.0e-18, f"Nonlinear piezo energy drift: {cum_e_nl}"

    # 1.4 pow2Scale Conditioning Comparison across Stamps P-A, P-B, P-C & validateCircuit
    xtal_hiq = PiezoCrystalResonator(
        "XTAL_HiQ", 1, 0, c0=1.5e-12, k_p=1.0e-5, m_ac=1.0e-6, b_ac=1.0e-5, k_m_e=4.2e4,
        gamma_es=1.0e15, es_mode="impermeability",
    )
    max_cond_pc_py = 0.0
    max_cond_pc_js = 0.0
    worst_cond_pb_js = 0.0
    for g_shunt in (0.0, 1.0e-6, 1.0e-3, 1.0):
        for dt_test in (1.0e-9, 1.0e-6, 1.0e-4):
            _, J4 = xtal_hiq.residual_and_jacobian_4x4_dqd_dx(1.5, 0.0, 0.7e-12, 1.0e-11, 1.5e-12, 0.0, 0.0, dt_test)
            _, J3 = xtal_hiq.residual_and_jacobian_3x3_ubar(1.5, 0.0, 1.0e-11 / dt_test, 1.5e-12, 0.0, 0.0, dt_test)
            A_pb = np.array(
                [[g_shunt + J4[0, 0], J4[0, 2], J4[0, 3]], [J4[2, 0], J4[2, 2], J4[2, 3]], [J4[3, 0], J4[3, 2], J4[3, 3]]],
                dtype=np.float64,
            )
            A_pc = np.array(
                [[g_shunt + J3[0, 0], J3[0, 2]], [J3[2, 0], J3[2, 2]]],
                dtype=np.float64,
            )
            worst_cond_pb_js = max(worst_cond_pb_js, cond2(equilibrate_js_col_first(A_pb)[0]))
            max_cond_pc_py = max(max_cond_pc_py, cond2(equilibrate_py_row_first(A_pc)[0]))
            max_cond_pc_js = max(max_cond_pc_js, cond2(equilibrate_js_col_first(A_pc)[0]))

    print(
        f"  [1.4] pow2Scale Hi-Q Quartz: Stamp P-C max kappa_2 (Py={max_cond_pc_py:.2f}, JS={max_cond_pc_js:.2f}) "
        f"vs uneliminated dq_d Stamp P-B worst JS kappa_2={worst_cond_pb_js:.2e}"
    )
    assert max_cond_pc_py < 5.0 and max_cond_pc_js < 5.0

    res_cv_loop = validate_circuit_topology(
        1, True, [BranchSpec("V1", "VoltageSource", 1, 0), BranchSpec("PZ1", "PiezoCrystalResonator", 1, 0, c0=1.5e-12)]
    )
    res_series_r = validate_circuit_topology(
        2, True,
        [
            BranchSpec("V1", "VoltageSource", 1, 0),
            BranchSpec("R1", "Resistor", 1, 2),
            BranchSpec("PZ1", "PiezoCrystalResonator", 2, 0, c0=1.5e-12),
        ],
    )
    res_cap_bridge = validate_circuit_topology(
        2, True,
        [
            BranchSpec("V1", "VoltageSource", 1, 0),
            BranchSpec("C1", "Capacitor", 1, 2),
            BranchSpec("PZ1", "PiezoCrystalResonator", 2, 0, c0=1.5e-12),
        ],
    )
    assert res_cv_loop["hasCVLoop"] is True and res_cv_loop["valid"] is False
    assert res_series_r["valid"] is True and res_series_r["hasCVLoop"] is False
    assert res_cap_bridge["hasCVLoop"] is True and set(res_cap_bridge["offenderIds"]) == {"V1", "C1", "PZ1"}
    print("  [1.4] validateCircuit: PiezoCrystalResonator (C_0 > 0) registered in BOTH adj & cvComps [PASS]")


def audit_part2_electrochemical_nernst_bv() -> None:
    print("\n" + "=" * 82)
    print("PART 2: ElectrochemicalCell Nernst Binary-Entropy Secant, Jacobians, pow2Scale & Gibbs Audit")
    print("=" * 82)

    # 2.1 Cancellation-Free Nernst Binary-Entropy Secant & Derivative vs 110-Digit Decimal Oracle
    e0_vals = [0.0, 3.65]
    vt = 0.02569257
    k_regs = [0.0, 0.12]

    xi0_grid = [1.0e-5, 0.01, 0.15, 0.5, 0.5 + 1.0e-13, 0.85, 0.99, 1.0 - 1.0e-5]
    dxi_magnitudes = [
        0.0, 1.0e-16, 1.0e-14, 1.0e-12, 1.0e-10, 1.0e-8, 1.0e-6,
        1.0e-4, 1.0e-2, 0.05, 0.25, 0.50, 0.80, 0.95, 0.99,
    ]

    max_e_rel_err = 0.0
    max_de_rel_err = 0.0
    naive_worst_de_err = 0.0
    n_pairs_tested = 0

    explicit_pairs: List[Tuple[float, float]] = [
        (0.005, 0.99),
        (0.995, -0.99),
        (0.002, 0.995),
        (0.997, -0.995),
    ]
    for xi0 in xi0_grid:
        for mag in dxi_magnitudes:
            for sgn in (1.0, -1.0):
                dxi = sgn * mag
                xi1 = xi0 + dxi
                if 1.0e-7 < xi1 < 1.0 - 1.0e-7:
                    explicit_pairs.append((xi0, dxi))

    for e0 in e0_vals:
        for kreg in k_regs:
            for (xi0, dxi) in explicit_pairs:
                e_f, de_f = nernst_ocv_secant_and_deriv(xi0, dxi, e0, vt, kreg)
                e_dec, de_dec = oracle_nernst_ocv_secant_decimal(xi0, dxi, e0, vt, kreg)
                e_ref = float(e_dec)
                de_ref = float(de_dec)

                e_denom = max(abs(e_ref), vt)
                e_err = abs(float(Decimal(e_f) - e_dec)) / e_denom
                de_err = abs(float(Decimal(de_f) - de_dec)) / abs(de_ref)

                max_e_rel_err = max(max_e_rel_err, e_err)
                max_de_rel_err = max(max_de_rel_err, de_err)
                assert de_f > 0.0, f"Monotonicity violated: dE/dxi1={de_f}"
                n_pairs_tested += 1

                if 0.0 < abs(dxi) <= 1.0e-8 and e0 == 3.65 and kreg == 0.0:
                    _, de_naive = naive_nernst_ocv_secant_and_deriv(xi0, dxi, e0, vt, kreg)
                    if math.isfinite(de_naive):
                        naive_worst_de_err = max(naive_worst_de_err, abs(de_naive - de_ref) / abs(de_ref))

    print(f"  [2.1] Nernst secant tested across {n_pairs_tested} (xi0, dxi) states (including |dxi|=0.995):")
    print(f"        E_ocv_bar  vs 110-digit Decimal max error : {max_e_rel_err:.3e} (< 5e-16 target)")
    print(f"        dE_bar/dxi vs 110-digit Decimal max error : {max_de_rel_err:.3e} (< 5e-16 target)")
    print(f"        Naive quotient dE_bar/dxi error (|dxi|<=1e-8) : {naive_worst_de_err:.3e} (100% digit loss!)")
    assert max_e_rel_err < 5.0e-16, f"E_ocv_bar exceeded 5e-16: {max_e_rel_err}"
    assert max_de_rel_err < 5.0e-16, f"dE_ocv_bar/dxi1 exceeded 5e-16: {max_de_rel_err}"
    assert naive_worst_de_err > 0.5

    # 2.2 Coupled 4x4 Analytical Jacobians (EC-Amp & EC-Dim, R_s=0 & R_s>0, sym & asym BV)
    cells = [
        ElectrochemicalCell("LiIon_1Ah_Rs50m", 1, 2, q_cap=3600.0, e0=3.70, v_t=0.02569, i_0=2.5, c_dl=15.0, r_s=0.05, alpha_a=0.5, k_reg=0.08),
        ElectrochemicalCell("MicroCell_Rs0_Asym", 1, 2, q_cap=0.05, e0=3.20, v_t=0.026, i_0=0.04, c_dl=2.0e-3, r_s=0.0, alpha_a=0.63, k_reg=0.0),
        ElectrochemicalCell("RedoxFlow_HiRs", 1, 2, q_cap=1.0e4, e0=1.26, v_t=0.0257, i_0=8.0, c_dl=120.0, r_s=0.25, alpha_a=0.42, k_reg=0.04),
    ]
    # Offsets relative to cell.equilibrium_ocv(xi0): (d_vterm, pv, d_eta, dxi, d_vdl0, xi0, dt)
    rel_ec_states = [
        (0.08, 0.05, 0.02, 0.0, 0.0, 0.50, 1.0e-4),
        (0.18, -0.10, 0.09, 1.2e-7, 0.06, 0.88, 1.0e-3),
        (-0.16, 0.20, -0.08, -3.5e-6, -0.04, 0.12, 5.0e-3),
        (1.0e-8, 0.0, 5.0e-9, 1.0e-15, 0.0, 0.50, 1.0e-6),
    ]

    max_ec_dec_amp = 0.0
    max_ec_fd_amp = 0.0
    max_ec_dec_dim = 0.0
    max_ec_fd_dim = 0.0
    max_ec_schur_err = 0.0

    for cell in cells:
        for (dvt, pv, deta, dxi, dv0, xi0, dt) in rel_ec_states:
            e_eq = cell.equilibrium_ocv(xi0)
            pu = pv + e_eq + dvt
            vdl = e_eq + deta
            vdl0 = e_eq + dv0

            for scaling in ("ampere", "dimensionless"):
                res_a, J_a = cell.residual_and_jacobian_4x4(pu, pv, vdl, dxi, vdl0, xi0, dt, soc_scaling=scaling)
                res_d, J_d, res_dec_list, J_dec_list = oracle_electrochem_4x4_decimal(
                    cell, pu, pv, vdl, dxi, vdl0, xi0, dt, soc_scaling=scaling
                )

                r_scales = np.array([
                    max(abs(res_d[0]), cell.i_0),
                    max(abs(res_d[1]), cell.i_0),
                    max(abs(res_d[2]), 1.0),
                    max(abs(res_d[3]), cell.i_0 if scaling == "ampere" else (dt / cell.q_cap) * cell.i_0),
                ], dtype=np.float64)

                dec_err = max(
                    scaled_jacobian_rel_error(J_a, J_d),
                    float(np.max(np.abs(res_a - res_d) / r_scales)),
                )

                x_vec = np.array([pu, pv, vdl, dxi], dtype=np.float64)
                c_scales = np.array([1.0, 1.0, cell.v_t, xi0 * (1.0 - xi0)], dtype=np.float64)
                J_fd = richardson_6th_order_jacobian(
                    lambda z: cell.residual_and_jacobian_4x4(z[0], z[1], z[2], z[3], vdl0, xi0, dt, soc_scaling=scaling)[0],
                    x_vec,
                    base_eps=1.0e-3,
                    col_scales=c_scales,
                )
                fd_err = scaled_jacobian_rel_error(J_a, J_fd, col_scales=c_scales)

                if scaling == "ampere":
                    max_ec_dec_amp = max(max_ec_dec_amp, dec_err)
                    max_ec_fd_amp = max(max_ec_fd_amp, fd_err)

                    # Compare cancellation-free 2x2 discrete-Randles Schur solve against 110-digit Decimal 4x4 solve!
                    r_schur, G_schur, g_cell_eq, det_22 = cell.schur_nodal_2x2(pu, pv, vdl, dxi, vdl0, xi0, dt)
                    assert g_cell_eq > 0.0 and det_22 > 0.0
                    G_ext = np.array([[0.2, 0.0], [0.0, 0.5]], dtype=np.float64)
                    J_dec_ext = [row[:] for row in J_dec_list]
                    J_dec_ext[0][0] += Decimal("0.2")
                    J_dec_ext[1][1] += Decimal("0.5")
                    rhs_dec = [
                        -(res_dec_list[0] + Decimal("0.2") * Decimal(pu)),
                        -(res_dec_list[1] + Decimal("0.5") * Decimal(pv)),
                        -res_dec_list[2],
                        -res_dec_list[3],
                    ]
                    # Exact 110-digit Decimal Schur tangent conductance G_schur_dec check (< 5e-16!)
                    j12_0, j12_1 = J_dec_list[0][2], J_dec_list[0][3]
                    j22_00, j22_01 = J_dec_list[2][2], J_dec_list[2][3]
                    j22_10, j22_11 = J_dec_list[3][2], J_dec_list[3][3]
                    det22_dec = j22_00 * j22_11 - j22_01 * j22_10
                    g_eq_dec = float((j12_0 * j22_11 - j12_1 * j22_10) / det22_dec)
                    max_ec_schur_err = max(max_ec_schur_err, abs(g_cell_eq - g_eq_dec) / abs(g_eq_dec))
                    d_dec_4 = dec_linear_solve(J_dec_ext, rhs_dec)
                    d_ref_2 = np.array([float(d_dec_4[0]), float(d_dec_4[1])], dtype=np.float64)
                    d_nodal = np.linalg.solve(G_ext + G_schur, -(r_schur + G_ext @ np.array([pu, pv])))
                    assert float(np.linalg.norm(d_ref_2 - d_nodal) / max(1.0, np.linalg.norm([pu, pv]))) < 1.0e-14
                else:
                    max_ec_dec_dim = max(max_ec_dec_dim, dec_err)
                    max_ec_fd_dim = max(max_ec_fd_dim, fd_err)

    print(f"  [2.2] EC-Amp (4x4)   vs 110-digit Decimal / 6th-order FD err : {max_ec_dec_amp:.3e} / {max_ec_fd_amp:.3e}")
    print(f"  [2.2] EC-Dim (4x4)   vs 110-digit Decimal / 6th-order FD err : {max_ec_dec_dim:.3e} / {max_ec_fd_dim:.3e}")
    print(f"  [2.2] EC-Schur (2x2) vs 110-digit Decimal 4x4 Randles solve  : {max_ec_schur_err:.3e}")
    assert max_ec_dec_amp < 1.0e-15 and max_ec_dec_dim < 1.0e-15, f"EC Decimal err: {max_ec_dec_amp}"
    assert max_ec_fd_amp < 1.0e-12 and max_ec_fd_dim < 1.0e-12, f"EC FD err: {max_ec_fd_amp}"
    assert max_ec_schur_err < 1.0e-15, f"EC Schur err: {max_ec_schur_err}"

    # 2.3 pow2Scale Conditioning Sweep across 540 Multi-Scale Regimes (1 uC..100 kC, 0.1C..1000C, dt=10ns..20s):
    # Compares EC-Amp, EC-Dim, pow2-row-balanced EC-Bal, and 2x2 discrete-Randles EC-Schur!
    max_amp_macro_py = 0.0; max_amp_macro_js = 0.0
    max_amp_all_py = 0.0;   max_amp_all_js = 0.0
    max_dim_10c_py = 0.0;   max_dim_10c_js = 0.0
    max_dim_all_py = 0.0;   max_dim_all_js = 0.0
    max_bal_10c_py = 0.0;   max_bal_10c_js = 0.0
    max_bal_all_py = 0.0;   max_bal_all_js = 0.0
    worst_raw = 0.0

    for q_cap in (1.0e-6, 1.0e-2, 1.0, 3600.0, 1.0e5):
        for c_rate in (0.1, 10.0, 1000.0):
            i_0_c = max(1.0e-12, q_cap * c_rate / 3600.0)
            c_dl_c = q_cap * 10.0 / 3600.0
            for dt_s in (1.0e-8, 1.0e-4, 1.0, 20.0):
                for r_s in (0.0, 0.05):
                    for g_load in (0.0, 1.0e-4, 1.0):
                        c_test = ElectrochemicalCell(
                            "CondCell", 1, 0, q_cap=q_cap, e0=3.6, v_t=0.0257,
                            i_0=i_0_c, c_dl=c_dl_c, r_s=r_s
                        )
                        _, J_amp4 = c_test.residual_and_jacobian_4x4(3.65, 0.0, 3.62, 0.0, 3.60, 0.5, dt_s, "ampere")
                        _, J_dim4 = c_test.residual_and_jacobian_4x4(3.65, 0.0, 3.62, 0.0, 3.60, 0.5, dt_s, "dimensionless")
                        idx = [0, 2, 3]
                        A_amp = J_amp4[np.ix_(idx, idx)].copy(); A_amp[0, 0] += g_load
                        A_dim = J_dim4[np.ix_(idx, idx)].copy(); A_dim[0, 0] += g_load
                        # Exact power-of-two SOC-row pre-equilibration (`EC-Bal`):
                        A_bal = A_amp.copy()
                        sigma_xi = pow2_scale_scalar(max(abs(A_amp[2, 1]), abs(A_amp[2, 2])))
                        A_bal[2, :] *= sigma_xi

                        worst_raw = max(worst_raw, cond2(A_amp), cond2(A_dim))
                        ka_py = cond2(equilibrate_py_row_first(A_amp)[0])
                        ka_js = cond2(equilibrate_js_col_first(A_amp)[0])
                        kd_py = cond2(equilibrate_py_row_first(A_dim)[0])
                        kd_js = cond2(equilibrate_js_col_first(A_dim)[0])
                        kb_py = cond2(equilibrate_py_row_first(A_bal)[0])
                        kb_js = cond2(equilibrate_js_col_first(A_bal)[0])

                        max_amp_all_py = max(max_amp_all_py, ka_py); max_amp_all_js = max(max_amp_all_js, ka_js)
                        max_dim_all_py = max(max_dim_all_py, kd_py); max_dim_all_js = max(max_dim_all_js, kd_js)
                        max_bal_all_py = max(max_bal_all_py, kb_py); max_bal_all_js = max(max_bal_all_js, kb_js)
                        if q_cap >= 1.0 and c_rate <= 10.0:
                            max_amp_macro_py = max(max_amp_macro_py, ka_py)
                            max_amp_macro_js = max(max_amp_macro_js, ka_js)
                        if c_rate <= 10.0:
                            max_dim_10c_py = max(max_dim_10c_py, kd_py)
                            max_dim_10c_js = max(max_dim_10c_js, kd_js)
                            max_bal_10c_py = max(max_bal_10c_py, kb_py)
                            max_bal_10c_js = max(max_bal_10c_js, kb_js)

    print(f"  [2.3] 540-Regime pow2Scale Conditioning Sweep (worst raw kappa_2 = {worst_raw:.2e}):")
    print(f"        Macro <=10C (Q>=1C): EC-Amp (Py={max_amp_macro_py:.2f}, JS={max_amp_macro_js:.2f}), EC-Dim (Py={max_dim_10c_py:.2f}, JS={max_dim_10c_js:.2f})")
    print(f"        Full 1uC..100kC (0.1C..1000C): EC-Amp JS={max_amp_all_js:.2e} (micro-cell picoamp floor), EC-Dim JS={max_dim_all_js:.2e} (1000C col-hijack)")
    print(f"        pow2-Row-Balanced EC-Bal     : <=10C (Py={max_bal_10c_py:.2f}, JS={max_bal_10c_js:.2f}) | All 540 (Py={max_bal_all_py:.2f}, JS={max_bal_all_js:.2f}) [UNIVERSAL!]")
    assert max_amp_macro_py < 10.0 and max_amp_macro_js < 10.0
    assert max_dim_10c_py < 10.0 and max_dim_10c_js < 10.0
    assert max_bal_10c_py < 10.0 and max_bal_10c_js < 10.0
    assert max_bal_all_py < 100.0 and max_bal_all_js < 100.0

    for dxi_trial in (-50.0, -0.49, 0.0, 0.49, 50.0):
        dxi_lim = soc_xilim(dxi_trial, 0.0, xi0=0.5, eps_xi=1.0e-12)
        assert 1.0e-12 < 0.5 + dxi_lim < 1.0 - 1.0e-12
    xi0_lim = 0.7
    rem_hi = (1.0 - 1.0e-12) - xi0_lim
    h_chk = 1.0e-9
    s_thresh = 0.5 * rem_hi
    slope_left = (soc_xilim(s_thresh, 0.0, xi0_lim) - soc_xilim(s_thresh - h_chk, 0.0, xi0_lim)) / h_chk
    slope_right = (soc_xilim(s_thresh + h_chk, 0.0, xi0_lim) - soc_xilim(s_thresh, 0.0, xi0_lim)) / h_chk
    assert abs(slope_left - 1.0) < 1.0e-6 and abs(slope_right - 1.0) < 1.0e-6

    ec_rs0_cv = validate_circuit_topology(
        1, True, [BranchSpec("V1", "VoltageSource", 1, 0), BranchSpec("EC1", "ElectrochemicalCell", 1, 0, c_dl=5.0, r_s=0.0)]
    )
    ec_rs_pos_ok = validate_circuit_topology(
        1, True, [BranchSpec("V1", "VoltageSource", 1, 0), BranchSpec("EC1", "ElectrochemicalCell", 1, 0, c_dl=5.0, r_s=0.05)]
    )
    assert ec_rs0_cv["hasCVLoop"] is True and ec_rs0_cv["valid"] is False
    assert ec_rs_pos_ok["hasCVLoop"] is False and ec_rs_pos_ok["valid"] is True
    print("  [2.3] socXilim C^1 barrier & validateCircuit (cvComps iff R_s==0 && C_dl>0) [PASS]")

    # 2.4 Combined ElectrochemicalCell + Electrostrictive PiezoCrystalResonator Charge/Rest/Discharge Transient
    micro_cell = ElectrochemicalCell(
        "ThinFilmLi", 1, 0, q_cap=2.0e-4, e0=3.50, v_t=0.02569,
        i_0=1.5e-4, c_dl=2.0e-5, r_s=12.0, alpha_a=0.55, k_reg=0.10
    )
    piezo_load = PiezoCrystalResonator(
        "MEMS_Piezo_Load", 1, 0, c0=5.0e-10, k_p=2.5e-3, m_ac=4.0e-7, b_ac=1.2e-4, k_m_e=1.6e4,
        gamma_es=2.0e12, es_mode="impermeability"
    )

    dt_tr = 5.0e-4
    xi_a = 0.25; vdl_a = micro_cell.equilibrium_ocv(xi_a)
    xi_d = xi_a; vdl_d = vdl_a
    xi_s = xi_a; vdl_s = vdl_a

    qd_pz = piezo_load.c0 * vdl_a; x_pz = 0.0; u_pz = 0.0
    qd_pzd = qd_pz; x_pzd = 0.0; u_pzd = 0.0
    qd_pzs = qd_pz; x_pzs = 0.0; u_pzs = 0.0

    e_sys_init = micro_cell.total_free_energy(vdl_a, xi_a) + piezo_load.total_energy(qd_pz, x_pz, u_pz)
    w_ext_cum = 0.0
    d_tot_cum = 0.0
    max_step_sys_err = 0.0
    max_amp_dim_diff = 0.0
    max_amp_schur_diff = 0.0

    for step in range(240):
        if step < 80:
            i_src_ext = 3.0e-4
            g_load_ext = 0.0
        elif step < 160:
            i_src_ext = 0.0
            g_load_ext = 0.0
        else:
            i_src_ext = 0.0
            g_load_ext = 1.2e-4

        y = np.array([vdl_a, vdl_a, 0.0, u_pz], dtype=np.float64)
        for _ in range(20):
            r_ec, J_ec = micro_cell.residual_and_jacobian_4x4(y[0], 0.0, y[1], y[2], vdl_a, xi_a, dt_tr, "ampere")
            r_pz, J_pz = piezo_load.residual_and_jacobian_3x3_ubar(y[0], 0.0, y[3], qd_pz, x_pz, u_pz, dt_tr)
            F = np.array(
                [
                    g_load_ext * y[0] - i_src_ext + r_ec[0] + r_pz[0],
                    r_ec[2],
                    r_ec[3],
                    r_pz[2],
                ],
                dtype=np.float64,
            )
            J = np.array(
                [
                    [g_load_ext + J_ec[0, 0] + J_pz[0, 0], J_ec[0, 2], J_ec[0, 3], J_pz[0, 2]],
                    [J_ec[2, 0], J_ec[2, 2], J_ec[2, 3], 0.0],
                    [J_ec[3, 0], J_ec[3, 2], J_ec[3, 3], 0.0],
                    [J_pz[2, 0], 0.0, 0.0, J_pz[2, 2]],
                ],
                dtype=np.float64,
            )
            dy = solve_js_equilibrated(J, -F)
            dxi_next = soc_xilim(y[2] + dy[2], y[2], xi_a)
            y[0] += dy[0]
            y[1] += dy[1]
            y[2] = dxi_next
            y[3] += dy[3]
            if np.max(np.abs(dy)) < 1.0e-16:
                break

        phi1, vdl_bar, dxi_bar, ubar_pz = float(y[0]), float(y[1]), float(y[2]), float(y[3])

        yd = np.array([vdl_d, vdl_d, 0.0, u_pzd], dtype=np.float64)
        for _ in range(20):
            r_ecd, J_ecd = micro_cell.residual_and_jacobian_4x4(yd[0], 0.0, yd[1], yd[2], vdl_d, xi_d, dt_tr, "dimensionless")
            r_pzd, J_pzd = piezo_load.residual_and_jacobian_3x3_ubar(yd[0], 0.0, yd[3], qd_pzd, x_pzd, u_pzd, dt_tr)
            Fd = np.array([g_load_ext * yd[0] - i_src_ext + r_ecd[0] + r_pzd[0], r_ecd[2], r_ecd[3], r_pzd[2]], dtype=np.float64)
            Jd = np.array(
                [
                    [g_load_ext + J_ecd[0, 0] + J_pzd[0, 0], J_ecd[0, 2], J_ecd[0, 3], J_pzd[0, 2]],
                    [J_ecd[2, 0], J_ecd[2, 2], J_ecd[2, 3], 0.0],
                    [J_ecd[3, 0], J_ecd[3, 2], J_ecd[3, 3], 0.0],
                    [J_pzd[2, 0], 0.0, 0.0, J_pzd[2, 2]],
                ],
                dtype=np.float64,
            )
            dyd = solve_py_equilibrated(Jd, -Fd)
            yd[0] += dyd[0]; yd[1] += dyd[1]; yd[2] = soc_xilim(yd[2] + dyd[2], yd[2], xi_d); yd[3] += dyd[3]
            if np.max(np.abs(dyd)) < 1.0e-16:
                break

        phi_s, vdl_sb, dxi_sb, ubar_s = vdl_s, vdl_s, 0.0, u_pzs
        for _ in range(20):
            r_ecs, _, g_ecs, _ = micro_cell.schur_nodal_2x2(phi_s, 0.0, vdl_sb, dxi_sb, vdl_s, xi_s, dt_tr)
            r_ec4, J_ec4 = micro_cell.residual_and_jacobian_4x4(phi_s, 0.0, vdl_sb, dxi_sb, vdl_s, xi_s, dt_tr, "ampere")
            r_pzs, _, g_pzs, dfu_du = piezo_load.schur_nodal_2x2_from_3x3(phi_s, 0.0, ubar_s, qd_pzs, x_pzs, u_pzs, dt_tr)
            r_pz3, J_pz3 = piezo_load.residual_and_jacobian_3x3_ubar(phi_s, 0.0, ubar_s, qd_pzs, x_pzs, u_pzs, dt_tr)
            dphi_s = -(g_load_ext * phi_s - i_src_ext + r_ecs[0] + r_pzs[0]) / (g_load_ext + g_ecs + g_pzs)
            d_int_ec = np.linalg.solve(J_ec4[2:4, 2:4], -(r_ec4[2:4] + J_ec4[2:4, 0] * dphi_s))
            dubar_s = -(r_pz3[2] + J_pz3[2, 0] * dphi_s) / dfu_du
            phi_s += dphi_s
            vdl_sb += float(d_int_ec[0])
            dxi_sb = soc_xilim(dxi_sb + float(d_int_ec[1]), dxi_sb, xi_s)
            ubar_s += dubar_s
            if max(abs(dphi_s), float(np.max(np.abs(d_int_ec))), abs(dubar_s)) < 1.0e-16:
                break

        max_amp_dim_diff = max(max_amp_dim_diff, abs(phi1 - float(yd[0])) / max(1.0, abs(phi1)), abs(dxi_bar - float(yd[2])))
        max_amp_schur_diff = max(max_amp_schur_diff, abs(phi1 - phi_s) / max(1.0, abs(phi1)), abs(dxi_bar - dxi_sb))

        e_prev_sys = micro_cell.total_free_energy(vdl_a, xi_a) + piezo_load.total_energy(qd_pz, x_pz, u_pz)

        de_off, _ = nernst_ocv_offset_and_deriv(xi_a, dxi_bar, micro_cell.v_t, micro_cell.k_reg)
        eta_bar = (vdl_bar - micro_cell.e0) - de_off
        i_f_bar, _ = butler_volmer_current_and_deriv(eta_bar, micro_cell.i_0, micro_cell.v_t, micro_cell.alpha_a)
        i_dl_bar = (2.0 * micro_cell.c_dl / dt_tr) * (vdl_bar - vdl_a)
        i_cell_bar = i_dl_bar + i_f_bar

        d_ohm = dt_tr * micro_cell.r_s * (i_cell_bar * i_cell_bar)
        d_bv = dt_tr * eta_bar * i_f_bar
        d_ac = dt_tr * piezo_load.b_ac * (ubar_pz * ubar_pz)
        d_load = dt_tr * g_load_ext * (phi1 * phi1)
        assert d_ohm >= 0.0 and d_bv >= 0.0 and d_ac >= 0.0, "Second-Law dissipation violated!"

        vdl_1 = 2.0 * vdl_bar - vdl_a
        xi_1 = xi_a + dxi_bar
        s_bar_pz, _, _, _ = piezo_load.secant_elastance_terms(x_pz, dt_tr * ubar_pz)
        qd1_pz = qd_pz + 2.0 * (phi1 / s_bar_pz - qd_pz)
        x1_pz = x_pz + dt_tr * ubar_pz
        u1_pz = 2.0 * ubar_pz - u_pz

        e_next_sys = micro_cell.total_free_energy(vdl_1, xi_1) + piezo_load.total_energy(qd1_pz, x1_pz, u1_pz)
        w_ext_step = dt_tr * phi1 * i_src_ext
        d_tot_step = d_ohm + d_bv + d_ac + d_load

        max_step_sys_err = max(max_step_sys_err, abs((e_next_sys - e_prev_sys) + d_tot_step - w_ext_step))
        w_ext_cum += w_ext_step
        d_tot_cum += d_tot_step

        s_bar_pzd, _, _, _ = piezo_load.secant_elastance_terms(x_pzd, dt_tr * float(yd[3]))
        qd_pzd = qd_pzd + 2.0 * (float(yd[0]) / s_bar_pzd - qd_pzd)
        x_pzd = x_pzd + dt_tr * float(yd[3]); u_pzd = 2.0 * float(yd[3]) - u_pzd

        s_bar_pzs, _, _, _ = piezo_load.secant_elastance_terms(x_pzs, dt_tr * ubar_s)
        qd_pzs = qd_pzs + 2.0 * (phi_s / s_bar_pzs - qd_pzs)
        x_pzs = x_pzs + dt_tr * ubar_s; u_pzs = 2.0 * ubar_s - u_pzs

        vdl_a, xi_a = vdl_1, xi_1
        vdl_d, xi_d = 2.0 * float(yd[1]) - vdl_d, xi_d + float(yd[2])
        vdl_s, xi_s = 2.0 * vdl_sb - vdl_s, xi_s + dxi_sb
        qd_pz, x_pz, u_pz = qd1_pz, x1_pz, u1_pz

    e_sys_final = micro_cell.total_free_energy(vdl_a, xi_a) + piezo_load.total_energy(qd_pz, x_pz, u_pz)
    cum_sys_err = abs((e_sys_final - e_sys_init) + d_tot_cum - w_ext_cum)

    print(f"  [2.4] Combined Cell + Electrostrictive Piezo 240-step Charge/Rest/Discharge:")
    print(f"        EC-Amp vs EC-Dim trajectory max diff   : {max_amp_dim_diff:.3e}")
    print(f"        EC-Amp vs EC-Schur trajectory max diff : {max_amp_schur_diff:.3e}")
    print(f"        First-Law Gibbs+DL+Piezo energy err (step / cum) : {max_step_sys_err:.3e} J / {cum_sys_err:.3e} J")
    assert max_amp_dim_diff < 1.0e-15
    assert max_amp_schur_diff < 1.0e-15
    assert max_step_sys_err < 1.0e-18 and cum_sys_err < 1.0e-18, (
        f"Combined Gibbs+Piezo energy drift exceeded 1e-18 J: step={max_step_sys_err}, cum={cum_sys_err}"
    )


def main() -> None:
    audit_part1_piezo_jacobians_and_energy()
    audit_part2_electrochemical_nernst_bv()
    print("\n" + "=" * 82)
    print("ALL TURN 8 PIEZOELECTRIC & NERNST-BUTLER-VOLMER JACOBIAN ORACLE AUDITS PASSED!")
    print("=" * 82)


if __name__ == "__main__":
    main()
