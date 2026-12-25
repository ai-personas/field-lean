"""
check_josephson_math.py

Subagent 1 Verification Suite: First-Principles Operational Quantum Josephson RCSJ &
DC-SQUID Superconducting Loop Fluxoid Conservation Audit.

Foundational Philosophical & Mathematical Discipline:
  - ZERO assumed Josephson cosine Hamiltonian H = -E_J cos(varphi), Lagrangian,
    Gibbs/Helmholtz free energy, naive KVL, or postulated Conservation of Energy!
  - All constitutive updates, emergent Cooper-pair tunneling energy U_J(varphi) = E_J (1 - cos varphi),
    and DC-SQUID fluxoid quantization F_SQUID(t) = -Phi_ext are derived strictly downstream
    from raw experimental quantum-electrodynamic & circuit building-block laws:
      (1) Ginzburg-Landau / Feynman two-level Cooper-pair weak-link tunneling:
            i_sc(varphi) = I_c sin(varphi),   I_c > 0
      (2) Aharonov-Bohm / AC Josephson gauge-invariant voltage-phase precession (Shapiro 1963):
            d(varphi)/dt = (2e / hbar) v_J = (2*pi / Phi_0) v_J = v_J / varphi_0_scale
          with exact 2019 SI constants:
            h = 6.62607015e-34 J*s,   e = 1.602176634e-19 C,
            Phi_0 = h / (2e) = 2.0678338484619295e-15 Wb,
            varphi_0_scale = Phi_0 / (2*pi) = hbar / (2e) = 3.291059784754533e-16 Wb/rad
      (3) Stewart-McCumber parallel oxide displacement capacitance C_J >= 0 (Gauss)
          and normal quasiparticle tunneling conductance G_N = 1/R_N >= 0 (Ohm)
      (4) Franklin local nodal charge continuity B @ i = 0 & single-valued node potentials v = B^T e.
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, getcontext
import math
from typing import Callable, Dict, List, Optional, Sequence, Tuple
import numpy as np


# 100 working digits so 80-digit rounded comparisons are exact to < 1e-80
getcontext().prec = 100


# =============================================================================
# 1. Exact 2019 SI Fundamental Quantum Constants
# =============================================================================

H_PLANCK: float = 6.62607015e-34                      # Exact 2019 SI Planck constant [J * s]
E_CHARGE: float = 1.602176634e-19                     # Exact 2019 SI elementary charge [C]
HBAR: float = H_PLANCK / (2.0 * math.pi)              # Reduced Planck constant [J * s / rad]
PHI_0: float = H_PLANCK / (2.0 * E_CHARGE)            # Superconducting magnetic flux quantum h/(2e) [Wb]
PHI0_RED: float = PHI_0 / (2.0 * math.pi)             # Reduced flux quantum Phi_0/(2*pi) = hbar/(2e) [Wb/rad]
K_JOSEPHSON_HZ_PER_V: float = (2.0 * E_CHARGE) / H_PLANCK       # 2e/h [Hz / V]
K_JOSEPHSON_MHZ_PER_UV: float = K_JOSEPHSON_HZ_PER_V * 1.0e-12  # 2e/h [MHz / uV] = 483.5978484...


# Exact rational Maclaurin coefficients for sinc(u) and dsinc(u)/u:
#   sinc(u)  = sum_{n>=0} (-1)^n / (2n+1)! * u^(2n)
#   dsinc(u) = u * sum_{n>=1} (-1)^n * (2n) / (2n+1)! * u^(2n-2)
_SINC_HORNER_COEFFS: Tuple[float, ...] = tuple(
    ((-1.0) ** n) / float(math.factorial(2 * n + 1)) for n in range(6)
)
_DSINC_OVER_U_HORNER_COEFFS: Tuple[float, ...] = tuple(
    ((-1.0) ** n) * float(2 * n) / float(math.factorial(2 * n + 1)) for n in range(1, 12)
)


# =============================================================================
# 2. Cancellation-Free sinc(u), sinc'(u), & Trigonometric Discrete Gradient
# =============================================================================

def sinc_rad(u: float) -> float:
    """
    Cancellation-free evaluation of unnormalized sinc(u) = sin(u)/u (sinc(0) = 1):
      - For |u| <= 1e-2: 6-term Horner polynomial in s = u^2 (truncation u^12/13! <= 1.6e-34).
      - For |u| >  1e-2: direct math.sin(u) / u (zero subtraction cancellation, <= 1 ULP).
    Achieves < 2e-16 (< 5e-16) uniform error across all u in R.
    """
    if abs(u) <= 1.0e-2:
        s = u * u
        acc = _SINC_HORNER_COEFFS[5]
        for k in range(4, -1, -1):
            acc = _SINC_HORNER_COEFFS[k] + s * acc
        return acc
    return math.sin(u) / u


def dsinc_rad(u: float) -> float:
    """
    Cancellation-free evaluation of sinc'(u) = (u cos(u) - sin(u)) / u^2 (sinc'(0) = 0):
      - Why naive cutoff |u| = 1e-2 loses precision if switched directly to (u*cos(u)-sin(u))/u^2:
        At u = 1.0001e-2, u*cos(u) and sin(u) agree to 4.5 digits (~15 bits), so dividing their
        float64 difference by u^2 = 1e-4 amplifies 1 ULP(1e-2) ~ 1.73e-18 to 4.12e-15 (> 5e-16)!
      - Using the exact 11-term odd Maclaurin Horner polynomial on |u| <= 1e-2 AND across the
        near-origin cancellation zone 1e-2 < |u| <= 0.75 (truncation 24/25! * 0.75^23 < 2.1e-27),
        and (u * math.cos(u) - math.sin(u)) / (u * u) for |u| > 0.75 (portable across Python 3 & JS ES6!)
        eliminates subtraction amplification everywhere and achieves < 2.5e-16 (< 5e-16) uniform accuracy!
    """
    if abs(u) <= 0.75:
        s = u * u
        acc = _DSINC_OVER_U_HORNER_COEFFS[10]
        for k in range(9, -1, -1):
            acc = _DSINC_OVER_U_HORNER_COEFFS[k] + s * acc
        return u * acc
    return (u * math.cos(u) - math.sin(u)) / (u * u)


def sinc_and_dsinc_rad(u: float) -> Tuple[float, float]:
    """Simultaneous cancellation-free evaluation of (sinc(u), sinc'(u))."""
    return sinc_rad(u), dsinc_rad(u)


def two_sum(a: float, b: float) -> Tuple[float, float]:
    """Knuth error-free floating-point transformation s + e = a + b exactly."""
    s = a + b
    v = s - a
    e = (a - (s - v)) + (b - v)
    return s, e


def josephson_tunneling_energy(i_c: float, phi: float, phi_comp: float = 0.0) -> float:
    """
    Emergent Cooper-pair tunneling invariant:
        U_J(varphi) = E_J * (1 - cos(varphi)) = 2 * E_J * sin^2(varphi / 2) in [0, 2 * E_J],
    where E_J = varphi_0_scale * I_c = (Phi_0 * I_c) / (2 * pi) > 0.
    Evaluated via 2 * E_J * sin^2(varphi / 2) after exact modulo-4*pi reduction so small-phase
    plasma oscillations suffer zero (1 - cos varphi) subtraction cancellation.
    """
    e_j = PHI0_RED * i_c
    four_pi = 4.0 * math.pi
    n_wrap = math.floor((phi + phi_comp) / four_pi)
    p_hi = 12.566370614359172
    p_lo = 9.538457722070524e-16
    rem = ((phi - n_wrap * p_hi) + phi_comp) - n_wrap * p_lo
    s_half = math.sin(0.5 * rem)
    return 2.0 * e_j * (s_half * s_half)


def josephson_discrete_supercurrent_and_jacobian(
    i_c: float,
    phi0: float,
    v_j_bar: float,
    dt: float,
    phi0_comp: float = 0.0,
) -> Tuple[float, float, float]:
    """
    Exact Trigonometric Discrete-Gradient Supercurrent & Analytical Midpoint Jacobian:
      Given step-start phase varphi_0 (plus compensated residual phi0_comp) and midpoint voltage v_J_bar:
        Delta_varphi = varphi_1 - varphi_0 = (dt / varphi_0_scale) * v_J_bar,
        u = 0.5 * Delta_varphi,
        varphi_mid = (varphi_0 + phi0_comp) + u,
        i_sc_bar = I_c * sin(varphi_mid) * sinc(u),
        di_sc_bar / dv_J_bar = (dt * I_c / (2 * varphi_0_scale))
                               * [cos(varphi_mid) * sinc(u) + sin(varphi_mid) * sinc'(u)].
    Returns (i_sc_bar, g_sc_jac, dphi).
    """
    dphi = (dt / PHI0_RED) * v_j_bar
    u = 0.5 * dphi
    four_pi = 4.0 * math.pi
    n_wrap = math.floor((phi0 + phi0_comp) / four_pi)
    p_hi = 12.566370614359172
    p_lo = 9.538457722070524e-16
    phi0_mod = ((phi0 - n_wrap * p_hi) + phi0_comp) - n_wrap * p_lo
    phi_mid = phi0_mod + u

    sc, dsc = sinc_and_dsinc_rad(u)
    sin_m = math.sin(phi_mid)
    cos_m = math.cos(phi_mid)
    i_sc_bar = i_c * sin_m * sc
    g_sc = (0.5 * dt * i_c / PHI0_RED) * (cos_m * sc + sin_m * dsc)
    return i_sc_bar, g_sc, dphi


# =============================================================================
# 3. 80-Digit Decimal Reference Functions for Kernel & Identity Verification
# =============================================================================

_DEC_H = Decimal("6.62607015e-34")
_DEC_E = Decimal("1.602176634e-19")
_DEC_PHI0 = _DEC_H / (Decimal(2) * _DEC_E)


def _compute_decimal_pi() -> Decimal:
    """Machin-like high-precision pi in 100-digit Decimal arithmetic."""
    def atan_inv(m: int) -> Decimal:
        m_dec = Decimal(m)
        m2 = m_dec * m_dec
        term = Decimal(1) / m_dec
        total = term
        k = 1
        while True:
            term = -term / m2
            contrib = term / Decimal(2 * k + 1)
            total += contrib
            if abs(contrib) < Decimal("1e-98"):
                break
            k += 1
        return total

    return Decimal(16) * atan_inv(5) - Decimal(4) * atan_inv(239)


_DEC_PI = _compute_decimal_pi()
_DEC_TWO_PI = Decimal(2) * _DEC_PI
_DEC_PHI0_RED = _DEC_PHI0 / _DEC_TWO_PI


_DEC_HALF_PI = _DEC_PI / Decimal(2)


def dec_sin_cos(x: Decimal) -> Tuple[Decimal, Decimal]:
    """100-digit Decimal (sin(x), cos(x)) with exact modulo-(pi/2) quadrant reduction."""
    q = int((x / _DEC_HALF_PI).to_integral_value())
    r = x - Decimal(q) * _DEC_HALF_PI
    r2 = r * r

    s = r
    term_s = r
    k = 1
    while True:
        term_s = -term_s * r2 / Decimal((2 * k) * (2 * k + 1))
        s += term_s
        if abs(term_s) < Decimal("1e-96"):
            break
        k += 1

    c = Decimal(1)
    term_c = Decimal(1)
    k = 1
    while True:
        term_c = -term_c * r2 / Decimal((2 * k - 1) * (2 * k))
        c += term_c
        if abs(term_c) < Decimal("1e-96"):
            break
        k += 1

    q_mod = q & 3
    if q_mod == 0:
        return s, c
    if q_mod == 1:
        return c, -s
    if q_mod == 2:
        return -s, -c
    return -c, s


def dec_sinc_and_dsinc(u_float: float) -> Tuple[Decimal, Decimal]:
    """100-digit Decimal reference for sinc(u) and sinc'(u) at exact float64 input u_float."""
    if u_float == 0.0:
        return Decimal(1), Decimal(0)
    u = Decimal.from_float(u_float)
    if abs(u) < Decimal("1e-20"):
        u2 = u * u
        sc = Decimal(1) - u2 / Decimal(6) + (u2 * u2) / Decimal(120)
        dsc = u * (-Decimal(1) / Decimal(3) + u2 / Decimal(30) - (u2 * u2) / Decimal(840))
        return sc, dsc
    su, cu = dec_sin_cos(u)
    return su / u, (u * cu - su) / (u * u)


def dec_isc_bar(ic_dec: Decimal, phi0_dec: Decimal, vj_dec: Decimal, dt_dec: Decimal) -> Decimal:
    """100-digit Decimal discrete supercurrent reference for central-difference Jacobian checks."""
    phi0_red_f = Decimal.from_float(PHI0_RED)
    dphi = (dt_dec / phi0_red_f) * vj_dec
    u = Decimal("0.5") * dphi
    if abs(u) < Decimal("1e-45"):
        sc = Decimal(1) - (u * u) / Decimal(6)
    else:
        su, _ = dec_sin_cos(u)
        sc = su / u
    sm, _ = dec_sin_cos(phi0_dec + u)
    return ic_dec * sm * sc


# =============================================================================
# 4. Minimal Operational Implicit-Midpoint + Discrete-Gradient RCSJ MNA Solver
# =============================================================================

@dataclass(frozen=True)
class LinearCap:
    name: str
    n_pos: int
    n_neg: int
    c: float
    v0: float = 0.0


@dataclass(frozen=True)
class LinearInd:
    name: str
    n_pos: int
    n_neg: int
    l: float
    i0: float = 0.0


@dataclass(frozen=True)
class LinearRes:
    name: str
    n_pos: int
    n_neg: int
    r: float


@dataclass(frozen=True)
class VoltSrc:
    name: str
    n_pos: int
    n_neg: int
    waveform: Callable[[float], float]


@dataclass(frozen=True)
class CurrSrc:
    name: str
    n_pos: int
    n_neg: int
    waveform: Callable[[float], float]


@dataclass(frozen=True)
class JosephsonRCSJ:
    """
    Operational Stewart-McCumber RCSJ Weak-Link Tunnel Junction:
      i_J = I_c sin(varphi) + G_N v_J + C_J dv_J/dt,
      varphi_0_scale * d(varphi)/dt = v_J.
    """
    name: str
    n_pos: int
    n_neg: int
    i_c: float
    c_j: float = 0.0
    g_n: float = 0.0
    phi0: float = 0.0
    v0: Optional[float] = None


def _solve_equilibrated(A: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Power-of-two exponent equilibration (zero mantissa rounding) + dense LU solve."""
    row_max = np.max(np.abs(A), axis=1)
    r_exp = np.where(row_max > 0.0, -np.frexp(row_max)[1], 0)
    A_r = np.ldexp(A, r_exp[:, None])
    b_r = np.ldexp(b, r_exp)

    col_max = np.max(np.abs(A_r), axis=0)
    c_exp = np.where(col_max > 0.0, -np.frexp(col_max)[1], 0)
    A_rc = np.ldexp(A_r, c_exp[None, :])

    y = np.linalg.solve(A_rc, b_r)
    return np.ldexp(y, c_exp)


def _incidence(branches: Sequence[object], n_nodes: int) -> np.ndarray:
    m = len(branches)
    B = np.zeros((n_nodes, m), dtype=np.float64)
    for j, br in enumerate(branches):
        np_idx = getattr(br, "n_pos")
        nn_idx = getattr(br, "n_neg")
        if np_idx > 0:
            B[np_idx - 1, j] = 1.0
        if nn_idx > 0:
            B[nn_idx - 1, j] = -1.0
    return B


def simulate_josephson_mna(
    n_nodes: int,
    capacitors: Sequence[LinearCap],
    inductors: Sequence[LinearInd],
    resistors: Sequence[LinearRes],
    junctions: Sequence[JosephsonRCSJ],
    v_sources: Sequence[VoltSrc],
    i_sources: Sequence[CurrSrc],
    dt: float,
    num_steps: int,
    t0: float = 0.0,
) -> Dict[str, np.ndarray]:
    """
    Self-contained Operational Implicit-Midpoint + Trigonometric Discrete-Gradient MNA Solver.
    Unknown vector at each step: z = [e_bar (n_nodes), i_L_bar (n_L), i_V_bar (n_V)].
    """
    n_C = len(capacitors)
    n_L = len(inductors)
    n_R = len(resistors)
    n_J = len(junctions)
    n_V = len(v_sources)
    n_I = len(i_sources)

    for jj in junctions:
        if jj.i_c <= 0.0 or jj.c_j < 0.0 or jj.g_n < 0.0:
            raise ValueError(f"JosephsonRCSJ '{jj.name}' requires i_c > 0, c_j >= 0, g_n >= 0.")

    B_C = _incidence(capacitors, n_nodes)
    B_L = _incidence(inductors, n_nodes)
    B_R = _incidence(resistors, n_nodes)
    B_J = _incidence(junctions, n_nodes)
    B_V = _incidence(v_sources, n_nodes)
    B_I = _incidence(i_sources, n_nodes)

    c_vec = np.array([c.c for c in capacitors], dtype=np.float64)
    l_vec = np.array([ind.l for ind in inductors], dtype=np.float64)
    g_vec = np.array([1.0 / r.r for r in resistors], dtype=np.float64)
    ic_vec = np.array([jj.i_c for jj in junctions], dtype=np.float64)
    cj_vec = np.array([jj.c_j for jj in junctions], dtype=np.float64)
    gn_vec = np.array([jj.g_n for jj in junctions], dtype=np.float64)

    cv_cols: List[np.ndarray] = []
    cv_rhs_list: List[float] = []
    for m, c in enumerate(capacitors):
        cv_cols.append(B_C[:, m])
        cv_rhs_list.append(c.v0)
    for m, vs in enumerate(v_sources):
        cv_cols.append(B_V[:, m])
        cv_rhs_list.append(vs.waveform(t0))

    B_cv_cur = np.column_stack(cv_cols) if cv_cols else np.zeros((n_nodes, 0), dtype=np.float64)
    for m, jj in enumerate(junctions):
        if jj.c_j > 0.0:
            b_col = B_J[:, m]
            if B_cv_cur.shape[1] == 0:
                indep = True
            else:
                coef, *_ = np.linalg.lstsq(B_cv_cur, b_col, rcond=None)
                indep = float(np.linalg.norm(B_cv_cur @ coef - b_col)) > 1.0e-11
            if indep:
                cv_cols.append(b_col)
                cv_rhs_list.append(0.0 if jj.v0 is None else float(jj.v0))
                B_cv_cur = np.column_stack(cv_cols)

    m_cv = B_cv_cur.shape[1]
    G0 = np.zeros((n_nodes, n_nodes), dtype=np.float64)
    if n_R > 0:
        G0 += (B_R * g_vec) @ B_R.T
    if n_J > 0 and np.any(gn_vec > 0.0):
        G0 += (B_J * gn_vec) @ B_J.T

    S0 = np.zeros((n_nodes + m_cv, n_nodes + m_cv), dtype=np.float64)
    rhs0 = np.zeros(n_nodes + m_cv, dtype=np.float64)
    S0[:n_nodes, :n_nodes] = G0
    if m_cv > 0:
        S0[:n_nodes, n_nodes:] = B_cv_cur
        S0[n_nodes:, :n_nodes] = B_cv_cur.T
        rhs0[n_nodes:] = np.array(cv_rhs_list, dtype=np.float64)
    if n_L > 0:
        rhs0[:n_nodes] -= B_L @ np.array([ind.i0 for ind in inductors], dtype=np.float64)
    if n_J > 0:
        rhs0[:n_nodes] -= B_J @ np.array([jj.i_c * math.sin(jj.phi0) for jj in junctions], dtype=np.float64)
    if n_I > 0:
        rhs0[:n_nodes] -= B_I @ np.array([cs.waveform(t0) for cs in i_sources], dtype=np.float64)

    try:
        sol0 = _solve_equilibrated(S0, rhs0)
    except np.linalg.LinAlgError:
        sol0, *_ = np.linalg.lstsq(S0, rhs0, rcond=None)
    e_curr = sol0[:n_nodes]

    for m, jj in enumerate(junctions):
        if jj.c_j > 0.0 and jj.v0 is not None:
            vj_init = float(B_J[:, m] @ e_curr)
            if abs(vj_init - jj.v0) > 1.0e-10 * max(1.0, abs(vj_init), abs(jj.v0)):
                raise ValueError(
                    f"JosephsonRCSJ '{jj.name}' v0={jj.v0} contradicts tree potential {vj_init}."
                )

    v_C_curr = (B_C.T @ e_curr) if n_C > 0 else np.zeros(0, dtype=np.float64)
    v_J_curr = (B_J.T @ e_curr) if n_J > 0 else np.zeros(0, dtype=np.float64)
    i_L_curr = np.array([ind.i0 for ind in inductors], dtype=np.float64)
    phi_curr = np.array([jj.phi0 for jj in junctions], dtype=np.float64)
    phi_comp = np.zeros(n_J, dtype=np.float64)

    C_nodal = np.zeros((n_nodes, n_nodes), dtype=np.float64)
    if n_C > 0:
        C_nodal += (B_C * c_vec) @ B_C.T
    if n_J > 0 and np.any(cj_vec > 0.0):
        C_nodal += (B_J * cj_vec) @ B_J.T

    G_fixed = np.zeros((n_nodes, n_nodes), dtype=np.float64)
    if n_R > 0:
        G_fixed += (B_R * g_vec) @ B_R.T
    if n_J > 0 and np.any(gn_vec > 0.0):
        G_fixed += (B_J * gn_vec) @ B_J.T

    A_e_lin = (2.0 / dt) * C_nodal + G_fixed

    off_L = n_nodes
    off_V = off_L + n_L
    dim = off_V + n_V

    t_grid = t0 + dt * np.arange(num_steps + 1, dtype=np.float64)
    e_hist = np.zeros((num_steps + 1, n_nodes), dtype=np.float64)
    e_mid_hist = np.zeros((num_steps, n_nodes), dtype=np.float64)
    v_C_hist = np.zeros((num_steps + 1, n_C), dtype=np.float64)
    v_J_hist = np.zeros((num_steps + 1, n_J), dtype=np.float64)
    v_J_mid_hist = np.zeros((num_steps, n_J), dtype=np.float64)
    i_L_hist = np.zeros((num_steps + 1, n_L), dtype=np.float64)
    i_L_mid_hist = np.zeros((num_steps, n_L), dtype=np.float64)
    i_V_mid_hist = np.zeros((num_steps, n_V), dtype=np.float64)
    phi_hist = np.zeros((num_steps + 1, n_J), dtype=np.float64)
    phi_comp_hist = np.zeros((num_steps + 1, n_J), dtype=np.float64)
    i_sc_mid_hist = np.zeros((num_steps, n_J), dtype=np.float64)
    newton_iters = np.zeros(num_steps, dtype=np.int64)

    e_hist[0] = e_curr
    v_C_hist[0] = v_C_curr
    v_J_hist[0] = v_J_curr
    i_L_hist[0] = i_L_curr
    phi_hist[0] = phi_curr
    phi_comp_hist[0] = phi_comp

    E_stored_hist = np.zeros(num_steps + 1, dtype=np.float64)
    Q_diss_hist = np.zeros(num_steps + 1, dtype=np.float64)
    W_src_hist = np.zeros(num_steps + 1, dtype=np.float64)
    tellegen_hist = np.zeros(num_steps, dtype=np.float64)

    def compute_stored_energy(
        vc: np.ndarray,
        vj: np.ndarray,
        il: np.ndarray,
        ph: np.ndarray,
        ph_c: np.ndarray,
    ) -> float:
        e_cap = 0.5 * float(np.sum(c_vec * vc * vc)) if n_C > 0 else 0.0
        e_cj = 0.5 * float(np.sum(cj_vec * vj * vj)) if n_J > 0 else 0.0
        e_ind = 0.5 * float(np.sum(l_vec * il * il)) if n_L > 0 else 0.0
        e_jos = sum(
            josephson_tunneling_energy(float(ic_vec[m]), float(ph[m]), float(ph_c[m]))
            for m in range(n_J)
        )
        return e_cap + e_cj + e_ind + e_jos

    E_stored_hist[0] = compute_stored_energy(v_C_curr, v_J_curr, i_L_curr, phi_curr, phi_comp)
    Q_cum = 0.0
    W_cum = 0.0

    z = np.zeros(dim, dtype=np.float64)
    z[:n_nodes] = e_curr
    if n_L > 0:
        z[off_L:off_V] = i_L_curr

    for step in range(num_steps):
        t_mid = t0 + (step + 0.5) * dt
        c_rhs = np.zeros(n_nodes, dtype=np.float64)
        if n_C > 0:
            c_rhs += (2.0 / dt) * (B_C @ (c_vec * v_C_curr))
        if n_J > 0 and np.any(cj_vec > 0.0):
            c_rhs += (2.0 / dt) * (B_J @ (cj_vec * v_J_curr))

        u_I = (
            np.array([cs.waveform(t_mid) for cs in i_sources], dtype=np.float64)
            if n_I > 0
            else np.zeros(0, dtype=np.float64)
        )
        i_src_nodal = (B_I @ u_I) if n_I > 0 else np.zeros(n_nodes, dtype=np.float64)
        u_V = (
            np.array([vs.waveform(t_mid) for vs in v_sources], dtype=np.float64)
            if n_V > 0
            else np.zeros(0, dtype=np.float64)
        )

        if n_L > 0:
            z[off_L:off_V] = i_L_curr

        def eval_res_jac(z_vec: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
            eb = z_vec[:n_nodes]
            il_b = z_vec[off_L:off_V]
            iv_b = z_vec[off_V:]

            res = np.zeros(dim, dtype=np.float64)
            J = np.zeros((dim, dim), dtype=np.float64)

            res[:n_nodes] = A_e_lin @ eb - c_rhs + i_src_nodal
            J[:n_nodes, :n_nodes] = A_e_lin.copy()

            if n_J > 0:
                vj_b = B_J.T @ eb
                isc_vec = np.zeros(n_J, dtype=np.float64)
                gsc_vec = np.zeros(n_J, dtype=np.float64)
                for m in range(n_J):
                    isc_m, gsc_m, _ = josephson_discrete_supercurrent_and_jacobian(
                        float(ic_vec[m]),
                        float(phi_curr[m]),
                        float(vj_b[m]),
                        dt,
                        float(phi_comp[m]),
                    )
                    isc_vec[m] = isc_m
                    gsc_vec[m] = gsc_m
                res[:n_nodes] += B_J @ isc_vec
                J[:n_nodes, :n_nodes] += (B_J * gsc_vec) @ B_J.T

            if n_L > 0:
                res[:n_nodes] += B_L @ il_b
                res[off_L:off_V] = (2.0 / dt) * l_vec * (il_b - i_L_curr) - (B_L.T @ eb)
                J[:n_nodes, off_L:off_V] = B_L
                J[off_L:off_V, :n_nodes] = -B_L.T
                J[off_L:off_V, off_L:off_V] = np.diag((2.0 / dt) * l_vec)

            if n_V > 0:
                res[:n_nodes] += B_V @ iv_b
                res[off_V:] = -(B_V.T @ eb) + u_V
                J[:n_nodes, off_V:] = B_V
                J[off_V:, :n_nodes] = -B_V.T

            return res, J

        it_used = 0
        res_tol = 1.0e-15 * max(float(np.max(ic_vec)) if n_J > 0 else 0.0, 1.0e-7) + 1.0e-23
        for it in range(1, 25):
            it_used = it
            res, J = eval_res_jac(z)
            r_norm = float(np.max(np.abs(res)))
            if r_norm <= res_tol:
                break
            dz = _solve_equilibrated(J, -res)
            z_try = z + dz
            res_try, _ = eval_res_jac(z_try)
            r_try = float(np.max(np.abs(res_try)))
            if r_try <= max(r_norm, res_tol):
                z = z_try
                if r_try <= res_tol or float(np.max(np.abs(dz))) <= 1.0e-15 * max(float(np.max(np.abs(z))), 1.0e-12):
                    break
            else:
                alpha = 0.5
                for _ in range(10):
                    z_try = z + alpha * dz
                    res_try, _ = eval_res_jac(z_try)
                    if float(np.max(np.abs(res_try))) < r_norm:
                        z = z_try
                        break
                    alpha *= 0.5
                else:
                    z = z + alpha * dz

        eb = z[:n_nodes].copy()
        il_b = z[off_L:off_V].copy()
        iv_b = z[off_V:].copy()

        e_curr = 2.0 * eb - e_curr
        vc_b = (B_C.T @ eb) if n_C > 0 else np.zeros(0, dtype=np.float64)
        ic_b = ((2.0 / dt) * c_vec * (vc_b - v_C_curr)) if n_C > 0 else np.zeros(0, dtype=np.float64)
        if n_C > 0:
            v_C_curr = 2.0 * vc_b - v_C_curr

        vj_b = (B_J.T @ eb) if n_J > 0 else np.zeros(0, dtype=np.float64)
        icj_b = ((2.0 / dt) * cj_vec * (vj_b - v_J_curr)) if n_J > 0 else np.zeros(0, dtype=np.float64)
        in_b = (gn_vec * vj_b) if n_J > 0 else np.zeros(0, dtype=np.float64)
        isc_b = np.zeros(n_J, dtype=np.float64)
        for m in range(n_J):
            isc_m, _, dphi_m = josephson_discrete_supercurrent_and_jacobian(
                float(ic_vec[m]),
                float(phi_curr[m]),
                float(vj_b[m]),
                dt,
                float(phi_comp[m]),
            )
            isc_b[m] = isc_m
            s_hi, err_lo = two_sum(float(phi_curr[m]), dphi_m)
            phi_curr[m] = s_hi
            phi_comp[m] += err_lo
        if n_J > 0:
            v_J_curr = 2.0 * vj_b - v_J_curr

        if n_L > 0:
            i_L_curr = 2.0 * il_b - i_L_curr

        vr_b = (B_R.T @ eb) if n_R > 0 else np.zeros(0, dtype=np.float64)
        ir_b = (g_vec * vr_b) if n_R > 0 else np.zeros(0, dtype=np.float64)

        dQ_step = dt * (
            (float(np.sum(vr_b * ir_b)) if n_R > 0 else 0.0)
            + (float(np.sum(vj_b * in_b)) if n_J > 0 else 0.0)
        )
        dW_V = -dt * float(np.sum((B_V.T @ eb) * iv_b)) if n_V > 0 else 0.0
        dW_I = -dt * float(np.sum((B_I.T @ eb) * u_I)) if n_I > 0 else 0.0
        Q_cum += dQ_step
        W_cum += dW_V + dW_I

        p_sum = 0.0
        if n_C > 0:
            p_sum += float(np.sum(vc_b * ic_b))
        if n_R > 0:
            p_sum += float(np.sum(vr_b * ir_b))
        if n_L > 0:
            p_sum += float(np.sum((B_L.T @ eb) * il_b))
        if n_J > 0:
            p_sum += float(np.sum(vj_b * (icj_b + in_b + isc_b)))
        if n_V > 0:
            p_sum += float(np.sum((B_V.T @ eb) * iv_b))
        if n_I > 0:
            p_sum += float(np.sum((B_I.T @ eb) * u_I))
        tellegen_hist[step] = dt * p_sum

        e_hist[step + 1] = e_curr
        e_mid_hist[step] = eb
        v_C_hist[step + 1] = v_C_curr
        v_J_hist[step + 1] = v_J_curr
        v_J_mid_hist[step] = vj_b
        i_L_hist[step + 1] = i_L_curr
        i_L_mid_hist[step] = il_b
        i_V_mid_hist[step] = iv_b
        phi_hist[step + 1] = phi_curr
        phi_comp_hist[step + 1] = phi_comp
        i_sc_mid_hist[step] = isc_b
        newton_iters[step] = it_used
        E_stored_hist[step + 1] = compute_stored_energy(
            v_C_curr, v_J_curr, i_L_curr, phi_curr, phi_comp
        )
        Q_diss_hist[step + 1] = Q_cum
        W_src_hist[step + 1] = W_cum

    dE_balance = (E_stored_hist - E_stored_hist[0]) + Q_diss_hist - W_src_hist
    return {
        "t": t_grid,
        "e": e_hist,
        "e_mid": e_mid_hist,
        "v_C": v_C_hist,
        "v_J": v_J_hist,
        "v_J_mid": v_J_mid_hist,
        "i_L": i_L_hist,
        "i_L_mid": i_L_mid_hist,
        "i_V_mid": i_V_mid_hist,
        "phi": phi_hist,
        "phi_comp": phi_comp_hist,
        "i_sc_mid": i_sc_mid_hist,
        "newton_iters": newton_iters,
        "E_stored": E_stored_hist,
        "Q_diss": Q_diss_hist,
        "W_src": W_src_hist,
        "dE_balance": dE_balance,
        "tellegen": tellegen_hist,
    }


# =============================================================================
# 5. Audit Suite: Kernels, Trigonometric Identity, & Benchmarks (a), (b), (c)
# =============================================================================

def audit_1_constants_and_sinc_kernels() -> None:
    print("=" * 78)
    print("AUDIT 1: 2019 SI Quantum Constants & 80-Digit Decimal sinc / sinc' Kernels")
    print("=" * 78)
    phi0_err = abs(Decimal.from_float(PHI_0) - _DEC_PHI0)
    phi0_red_err = abs(Decimal.from_float(PHI0_RED) - _DEC_PHI0_RED)
    kj_dec = (Decimal(2) * _DEC_E / _DEC_H) * Decimal("1e-12")
    kj_err = abs(Decimal.from_float(K_JOSEPHSON_MHZ_PER_UV) - kj_dec)

    print(f"  Phi_0          = {PHI_0:.16e} Wb       (|err vs Decimal| = {phi0_err:.2e})")
    print(f"  varphi_0_scale = {PHI0_RED:.16e} Wb/rad   (|err vs Decimal| = {phi0_red_err:.2e})")
    print(f"  K_J = 2e/h     = {K_JOSEPHSON_MHZ_PER_UV:.10f} MHz/uV (|err vs Decimal| = {kj_err:.2e})")
    assert float(phi0_err / _DEC_PHI0) < 5.0e-16
    assert float(phi0_red_err / _DEC_PHI0_RED) < 5.0e-16
    assert float(kj_err / kj_dec) < 5.0e-16

    u_pos = np.concatenate([
        np.array([0.0, 1e-300, 1e-16, 1e-12, 1e-8, 1e-5, 9.9999e-3, 1.0e-2, 1.0001e-2, 0.75, 0.75001]),
        np.logspace(-15, -2, 400),
        np.logspace(-2, 0, 400),
        np.linspace(1.0, 100.0 * math.pi, 200),
    ])
    u_grid = np.concatenate([-u_pos[::-1], u_pos])

    max_sinc_abs_err = 0.0
    max_dsinc_abs_err = 0.0
    max_symmetry_err = 0.0
    for u in u_grid:
        u_f = float(u)
        sc_f, dsc_f = sinc_and_dsinc_rad(u_f)
        sc_m, dsc_m = sinc_and_dsinc_rad(-u_f)
        max_symmetry_err = max(max_symmetry_err, abs(sc_f - sc_m), abs(dsc_f + dsc_m))

        sc_ref, dsc_ref = dec_sinc_and_dsinc(u_f)
        sc_err = float(abs(Decimal.from_float(sc_f) - sc_ref))
        dsc_err = float(abs(Decimal.from_float(dsc_f) - dsc_ref))
        max_sinc_abs_err = max(max_sinc_abs_err, sc_err)
        max_dsinc_abs_err = max(max_dsinc_abs_err, dsc_err)

    u_probe = 1.0001e-2
    _, dsc_probe_ref = dec_sinc_and_dsinc(u_probe)
    dsc_naive = (u_probe * math.cos(u_probe) - math.sin(u_probe)) / (u_probe * u_probe)
    naive_err = float(abs(Decimal.from_float(dsc_naive) - dsc_probe_ref))

    print(f"  max |sinc(u)  - Decimal_80| across {u_grid.size} points = {max_sinc_abs_err:.3e} (< 5.0e-16)")
    print(f"  max |sinc'(u) - Decimal_80| across {u_grid.size} points = {max_dsinc_abs_err:.3e} (< 5.0e-16)")
    print(f"  parity symmetry error max(|sinc(-u)-sinc(u)|, |sinc'(-u)+sinc'(u)|) = {max_symmetry_err:.3e}")
    print(f"  [Safeguard Note] Naive (u*cos u - sin u)/u^2 at u=1.0001e-2 has err = {naive_err:.3e} (> 5e-16!),")
    print("                   eliminated by 11-term Horner polynomial through |u| <= 0.75 + trig for |u| > 0.75.")
    assert max_sinc_abs_err < 5.0e-16, f"sinc error {max_sinc_abs_err} >= 5e-16"
    assert max_dsinc_abs_err < 5.0e-16, f"dsinc error {max_dsinc_abs_err} >= 5e-16"
    assert max_symmetry_err == 0.0

    i_c = 25.0e-6
    dt = 0.25e-12
    e_j = PHI0_RED * i_c
    ic_dec = Decimal.from_float(i_c)
    dt_dec = Decimal.from_float(dt)
    eps_dec = Decimal("1e-35")

    rng = np.random.default_rng(20261213)
    phi0_samples = rng.uniform(-50.0, 50.0, 200)
    vj_samples = np.concatenate([
        np.array([0.0, 1e-14, -1e-14, 1e-9, 1e-6, 1e-4, 2e-3, -5e-3]),
        rng.uniform(-4.0e-3, 4.0e-3, 192),
    ])
    max_rel_work_err = 0.0
    max_jac_rel_err = 0.0
    for p0, vj in zip(phi0_samples, vj_samples):
        isc, gsc, dphi = josephson_discrete_supercurrent_and_jacobian(i_c, float(p0), float(vj), dt)
        u0 = josephson_tunneling_energy(i_c, float(p0))
        p1, p1_c = two_sum(float(p0), dphi)
        u1 = josephson_tunneling_energy(i_c, p1, p1_c)
        work = dt * float(vj) * isc
        d_uj = u1 - u0
        max_rel_work_err = max(max_rel_work_err, abs(work - d_uj) / e_j)

        p0_dec = Decimal.from_float(float(p0))
        vj_dec = Decimal.from_float(float(vj))
        isc_p = dec_isc_bar(ic_dec, p0_dec, vj_dec + eps_dec, dt_dec)
        isc_m = dec_isc_bar(ic_dec, p0_dec, vj_dec - eps_dec, dt_dec)
        gsc_ref = float((isc_p - isc_m) / (Decimal(2) * eps_dec))
        scale_g = max(abs(gsc_ref), 0.5 * dt * i_c / PHI0_RED)
        max_jac_rel_err = max(max_jac_rel_err, abs(gsc - gsc_ref) / scale_g)

    print(f"  max |dt*v_bar*i_sc_bar - Delta U_J| / E_J    = {max_rel_work_err:.3e}")
    print(f"  max |g_sc_analytical - g_sc_Decimal80| / g0  = {max_jac_rel_err:.3e}")
    assert max_rel_work_err < 1.0e-14
    assert max_jac_rel_err < 5.0e-15
    print("  [PASS] Audit 1 verified.\n")


def audit_2_lossless_two_capacitor_phase_slip_and_plasma() -> None:
    print("=" * 78)
    print("AUDIT 2 / BENCHMARK (a): Lossless (G_N = 0) Two-Capacitor Phase-Slip & Plasma")
    print("=" * 78)
    i_c = 20.0e-6       # 20 uA
    c1 = 1.0e-12        # 1.0 pF initially charged to V_0
    c2 = 1.0e-12        # 1.0 pF initially at 0 V
    c_j = 0.25e-12      # 0.25 pF intrinsic oxide tunnel-barrier capacitance
    e_j = PHI0_RED * i_c
    c_eff = c_j + (c1 * c2) / (c1 + c2)
    v_slip_thresh = math.sqrt(4.0 * e_j / c_eff)

    # Regime A1: Sub-barrier lossless Josephson plasma oscillation (V_0 < V_slip)
    v0_plasma = 80.0e-6
    res_plasma = simulate_josephson_mna(
        n_nodes=2,
        capacitors=[
            LinearCap("C1", 1, 0, c1, v0=v0_plasma),
            LinearCap("C2", 2, 0, c2, v0=0.0),
        ],
        inductors=[],
        resistors=[],
        junctions=[JosephsonRCSJ("JJ", 1, 2, i_c=i_c, c_j=c_j, g_n=0.0, phi0=0.0)],
        v_sources=[],
        i_sources=[],
        dt=0.1e-12,
        num_steps=3000,
    )
    max_dE_plasma = float(np.max(np.abs(res_plasma["dE_balance"])))
    max_phi_plasma = float(np.max(np.abs(res_plasma["phi"][:, 0])))
    q_tot_plasma = c1 * res_plasma["v_C"][:, 0] + c2 * res_plasma["v_C"][:, 1]
    max_dQ_plasma = float(np.max(np.abs(q_tot_plasma - q_tot_plasma[0])))

    omega_p_theory = math.sqrt(i_c / (PHI0_RED * c_eff))
    f_p_theory_ghz = (omega_p_theory / (2.0 * math.pi)) * 1.0e-9

    print(f"  2*E_J barrier = {2.0*e_j:.6e} J | V_slip_threshold = {v_slip_thresh*1e6:.3f} uV | f_p0 = {f_p_theory_ghz:.3f} GHz")
    print(f"  [Sub-Barrier Plasma V0=80 uV]  max|phi| = {max_phi_plasma:.4f} rad (< pi), "
          f"max|Delta Q| = {max_dQ_plasma:.3e} C, max|Delta E| = {max_dE_plasma:.3e} J")
    assert max_phi_plasma < math.pi and max_phi_plasma > 0.5
    assert max_dE_plasma < 1.0e-19

    # Regime A2: Super-barrier lossless quantum phase-slip (V_0 > V_slip) + Biot-Savart lead inductance L_lead
    v0_slip = 400.0e-6
    l_lead = 5.0e-12
    res_slip = simulate_josephson_mna(
        n_nodes=3,
        capacitors=[
            LinearCap("C1", 1, 0, c1, v0=v0_slip),
            LinearCap("C2", 3, 0, c2, v0=0.0),
        ],
        inductors=[LinearInd("L_lead", 1, 2, l_lead, i0=0.0)],
        resistors=[],
        junctions=[JosephsonRCSJ("JJ", 2, 3, i_c=i_c, c_j=c_j, g_n=0.0, phi0=0.0, v0=0.0)],
        v_sources=[],
        i_sources=[],
        dt=0.05e-12,
        num_steps=4000,
    )
    max_dE_slip = float(np.max(np.abs(res_slip["dE_balance"])))
    max_tellegen_slip = float(np.max(np.abs(res_slip["tellegen"])))
    max_phi_slip = float(np.max(np.abs(res_slip["phi"][:, 0])))
    n_slips = int(max_phi_slip // (2.0 * math.pi))
    q_tot_slip = c1 * res_slip["v_C"][:, 0] + c2 * res_slip["v_C"][:, 1]
    max_dQ_slip = float(np.max(np.abs(q_tot_slip - q_tot_slip[0])))

    print(f"  [Super-Barrier Phase-Slip V0=400 uV, L_lead=5 pH] max|phi| = {max_phi_slip:.3f} rad "
          f"({n_slips} full 2*pi phase-slips), max|Delta Q| = {max_dQ_slip:.3e} C")
    print(f"  [Super-Barrier Conservation]   max|Delta E| = {max_dE_slip:.3e} J (< 1.0e-19 J), "
          f"max|Tellegen| = {max_tellegen_slip:.3e} J")
    assert n_slips >= 2, f"Expected >= 2 full 2*pi quantum phase slips, got {n_slips}"
    assert max_dE_slip < 1.0e-19
    assert max_tellegen_slip < 1.0e-19
    print("  [PASS] Benchmark (a) verified.\n")


def audit_3_ac_josephson_voltage_frequency_metrology() -> None:
    print("=" * 78)
    print("AUDIT 3 / BENCHMARK (b): AC Josephson f_J / V_DC = 2e / h = 483.5978484 MHz/uV")
    print("=" * 78)
    i_c = 15.0e-6
    c_j = 0.2e-12
    g_n = 1.0 / 50.0  # R_N = 50 Ohm

    for v_dc_uv in [1.0, 10.0, 50.0, 100.0]:
        v_dc = v_dc_uv * 1.0e-6
        f_expected_hz = K_JOSEPHSON_HZ_PER_V * v_dc
        period_s = 1.0 / f_expected_hz
        steps_per_period = 80
        num_periods = 25
        num_steps = num_periods * steps_per_period
        dt = period_s / float(steps_per_period)

        res = simulate_josephson_mna(
            n_nodes=1,
            capacitors=[],
            inductors=[],
            resistors=[],
            junctions=[JosephsonRCSJ("JJ_AC", 1, 0, i_c=i_c, c_j=c_j, g_n=g_n, phi0=0.0, v0=v_dc)],
            v_sources=[VoltSrc("V_DC", 1, 0, waveform=lambda _t, v=v_dc: v)],
            i_sources=[],
            dt=dt,
            num_steps=num_steps,
        )
        t_arr = res["t"]
        phi_arr = res["phi"][:, 0] + res["phi_comp"][:, 0]
        max_dE = float(np.max(np.abs(res["dE_balance"])))

        f_phase_hz = (phi_arr[-1] - phi_arr[0]) / (2.0 * math.pi * (t_arr[-1] - t_arr[0]))
        crossings: List[float] = []
        target_k = 1
        for k in range(num_steps):
            target_phi = 2.0 * math.pi * target_k
            if phi_arr[k] <= target_phi <= phi_arr[k + 1]:
                frac = (target_phi - phi_arr[k]) / (phi_arr[k + 1] - phi_arr[k])
                crossings.append(float(t_arr[k] + frac * dt))
                target_k += 1
        periods_measured = np.diff(np.array(crossings, dtype=np.float64))
        f_crossing_hz = 1.0 / float(np.mean(periods_measured))

        ratio_mhz_per_uv = (f_crossing_hz * 1.0e-6) / v_dc_uv
        rel_err_phase = abs(f_phase_hz - f_expected_hz) / f_expected_hz
        rel_err_cross = abs(ratio_mhz_per_uv - K_JOSEPHSON_MHZ_PER_UV) / K_JOSEPHSON_MHZ_PER_UV

        print(f"  V_DC = {v_dc_uv:6.1f} uV | f_J = {f_crossing_hz*1e-9:9.6f} GHz | "
              f"f_J/V_DC = {ratio_mhz_per_uv:.10f} MHz/uV | rel_err = {rel_err_cross:.2e} | max|dE| = {max_dE:.2e} J")
        assert rel_err_phase < 1.0e-14
        assert rel_err_cross < 1.0e-13
        assert max_dE < 1.0e-19

    print("  [PASS] Benchmark (b) verified.\n")


def _exact_static_squid_icrit(phi_ext_over_phi0: float, i_c: float, l_loop: float) -> float:
    """
    Exact static Clarke-Tesche DC-SQUID critical current via constrained maximization of
        I_tot = I_c * (sin(phi_a) + sin(phi_b))
    subject to the exact fluxoid invariant:
        varphi_0_scale * (phi_a - phi_b) + L_loop * 0.5 * I_c * (sin(phi_a) - sin(phi_b)) = -Phi_ext.
    """
    phi_ext = phi_ext_over_phi0 * PHI_0
    sigmas = np.linspace(-math.pi, math.pi, 4001)
    best_i = 0.0
    delta_guess = math.pi * phi_ext_over_phi0
    for sig in sigmas:
        cs = math.cos(float(sig))
        ss = math.sin(float(sig))
        d = delta_guess
        for _ in range(25):
            f = 2.0 * PHI0_RED * d + l_loop * i_c * math.sin(d) * cs - phi_ext
            df = 2.0 * PHI0_RED + l_loop * i_c * math.cos(d) * cs
            if abs(df) < 1.0e-30:
                break
            step_d = f / df
            d -= step_d
            if abs(step_d) < 1.0e-15:
                break
        if 2.0 * PHI0_RED + l_loop * i_c * math.cos(d) * cs > 0.0:
            i_val = 2.0 * i_c * ss * math.cos(d)
            if i_val > best_i:
                best_i = i_val
        delta_guess = d
    return best_i


def audit_4_dc_squid_fluxoid_and_quantum_interference() -> None:
    print("=" * 78)
    print("AUDIT 4 / BENCHMARK (c): Lossless DC-SQUID Fluxoid Invariance & Interference")
    print("=" * 78)
    i_c = 10.0e-6       # 10 uA per junction => 2*I_c = 20 uA max constructive supercurrent
    c_j = 0.2e-12       # 0.2 pF per junction
    l_arm = 2.0e-12     # 2.0 pH per arm => L_loop = 2 * L_arm = 4.0 pH
    l_loop = 2.0 * l_arm
    beta_l = (2.0 * l_loop * i_c) / PHI_0

    dt = 0.2e-12        # 0.2 ps step
    num_steps = 6000    # 1.2 ns adiabatic bias ramp from 0 to 24 uA
    t_total = num_steps * dt
    i_ramp_max = 24.0e-6

    flux_biases = [0.0, 0.25, 0.5, 1.0]
    i_crit_map: Dict[float, float] = {}

    print(f"  SQUID Parameters: I_c = {i_c*1e6:.1f} uA (2*I_c = {2*i_c*1e6:.1f} uA), "
          f"C_J = {c_j*1e12:.2f} pF, L_loop = {l_loop*1e12:.1f} pH (beta_L = {beta_l:.4f})")

    for f_ratio in flux_biases:
        phi_ext = f_ratio * PHI_0
        n_flux = round(f_ratio)
        f_red = f_ratio - n_flux
        phi_a0 = -math.pi * f_red
        phi_b0 = 2.0 * math.pi * n_flux + math.pi * f_red
        assert abs((phi_b0 - phi_a0) - (2.0 * math.pi * f_ratio)) < 1.0e-15

        res = simulate_josephson_mna(
            n_nodes=3,
            capacitors=[],
            inductors=[
                LinearInd("L_arm_a", 1, 2, l_arm, i0=0.0),
                LinearInd("L_arm_b", 1, 3, l_arm, i0=0.0),
            ],
            resistors=[],
            junctions=[
                JosephsonRCSJ("JJ_a", 2, 0, i_c=i_c, c_j=c_j, g_n=0.0, phi0=phi_a0, v0=0.0),
                JosephsonRCSJ("JJ_b", 3, 0, i_c=i_c, c_j=c_j, g_n=0.0, phi0=phi_b0, v0=0.0),
            ],
            v_sources=[],
            i_sources=[CurrSrc("I_bias", 0, 1, waveform=lambda t: i_ramp_max * (t / t_total))],
            dt=dt,
            num_steps=num_steps,
        )

        dphi_ab = (res["phi"][:, 0] - res["phi"][:, 1]) + (
            res["phi_comp"][:, 0] - res["phi_comp"][:, 1]
        )
        i_la = res["i_L"][:, 0]
        i_lb = res["i_L"][:, 1]
        i_circ = 0.5 * (i_la - i_lb)

        fluxoid = PHI0_RED * dphi_ab + l_loop * i_circ
        max_fluxoid_err = float(np.max(np.abs(fluxoid - (-phi_ext))))
        max_dE = float(np.max(np.abs(res["dE_balance"])))
        max_tellegen = float(np.max(np.abs(res["tellegen"])))

        phi_mean_shifted = 0.5 * (
            (res["phi"][:, 0] + res["phi"][:, 1]) + (res["phi_comp"][:, 0] + res["phi_comp"][:, 1])
        ) - math.pi * n_flux
        switch_indices = np.where(phi_mean_shifted > math.pi)[0]
        assert switch_indices.size > 0, f"SQUID did not switch for Phi_ext/Phi_0 = {f_ratio}"
        k_sw = int(switch_indices[0])
        frac_sw = (math.pi - phi_mean_shifted[k_sw - 1]) / (
            phi_mean_shifted[k_sw] - phi_mean_shifted[k_sw - 1]
        )
        t_sw = (k_sw - 1 + frac_sw) * dt
        i_crit_dyn = i_ramp_max * (t_sw / t_total)
        i_crit_static = _exact_static_squid_icrit(f_ratio, i_c, l_loop)
        i_crit_map[f_ratio] = float(i_crit_dyn)

        print(
            f"  Phi_ext/Phi_0 = {f_ratio:4.2f} | I_crit(MNA) = {i_crit_dyn*1e6:8.4f} uA "
            f"[Clarke-Tesche static = {i_crit_static*1e6:8.4f} uA] | "
            f"max|F_SQUID + Phi_ext| = {max_fluxoid_err:.3e} Wb | max|dE| = {max_dE:.3e} J"
        )
        assert max_fluxoid_err < 1.0e-27, f"Fluxoid drift {max_fluxoid_err} Wb too large!"
        assert max_dE < 1.0e-19, f"Energy drift {max_dE} J >= 1e-19 J!"
        assert max_tellegen < 1.0e-19

    periodicity_diff = abs(i_crit_map[1.0] - i_crit_map[0.0])
    suppression_ratio = i_crit_map[0.5] / i_crit_map[0.0]
    print(f"  Phi_0-Periodicity |I_crit(1.0*Phi_0) - I_crit(0)| = {periodicity_diff:.3e} A")
    print(f"  Destructive Quantum Interference at 0.5*Phi_0: I_crit(0.5)/I_crit(0) = {suppression_ratio:.4f} "
          f"({(1.0 - suppression_ratio)*100.0:.2f}% suppression)")
    assert periodicity_diff < 1.0e-19, f"Phi_0 periodicity broken: diff = {periodicity_diff} A"
    assert i_crit_map[0.0] > i_crit_map[0.25] > i_crit_map[0.5]
    assert suppression_ratio < 0.08
    print("  [PASS] Benchmark (c) verified.\n")


def main() -> None:
    audit_1_constants_and_sinc_kernels()
    audit_2_lossless_two_capacitor_phase_slip_and_plasma()
    audit_3_ac_josephson_voltage_frequency_metrology()
    audit_4_dc_squid_fluxoid_and_quantum_interference()
    print("ALL QUANTUM JOSEPHSON RCSJ & DC-SQUID FLUXOID AUDITS PASSED.")


if __name__ == "__main__":
    main()
