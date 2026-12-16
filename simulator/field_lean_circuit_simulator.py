"""
field_lean_circuit_simulator.py

First-Principles Linear, Dual-Nonlinear, Multi-Winding Coupled Magnetic, & Barkhausen Hysteretic
Differential-Algebraic Circuit Simulator constructed EXCLUSIVELY from the operational
building-block axioms of classical electrodynamics, semiconductor carrier transport,
paramagnetic/ferromagnetic dipole alignment, and rate-independent domain-wall pinning:
  1. Franklin / Faraday local nodal charge continuity:  B @ i = 0
  2. Gauss electrostatic dielectric & depletion flux:   q_C = q_C(v_C),   dq_C/dt = i_C   (q_C'(v) > 0)
  3. Faraday 1831 induction + Ampère dipole saturation: Phi_L = Phi_L(i_L), dPhi_L/dt = v_L (Phi_L'(i) >= L_inf > 0)
  4. Ampère multi-winding MMF & mutual Faraday linkage: F = sum_w N_w i_w, Phi_w = L_{l,w} i_w + N_w phi_c(F)
  5. Barkhausen / Maxwell-slip / Prandtl-Ishlinskii domain-wall dry-friction pinning:
       z_{1,k} = clip(z_{0,k}, i_1 - I_{c,k}, i_1 + I_{c,k}),   Phi(i, z) = Phi_rev(i) + sum_k L_{p,k} z_k
  6. Ohm collisional drift:                             v_R = R i_R       (R > 0)
  7. Nernst-Planck / Einstein-Smoluchowski p-n transport (Shockley 1949):
       i_D(v_D) = I_s * (exp(v_D / (eta * V_T)) - 1),   V_T = k_B T / q = D / mu > 0
  8. Distributed 1D Maxwell-Telegrapher Waveguide Cells (Heaviside 1876):
       M symmetric T-cells of (L'/2, C', R'/2, G') preserving Biot-Savart port well-posedness
       and exact discrete energy conservation across step-wave propagation & reflections.
  9. Foucault (1855) Lamination Eddy + Bertotti (1988) Statistical Domain-Wall Excess Loss:
       i_loss(v) = g_eddy * v + g_exc * v / (v_ref^2 + v^2)^(1/4),   v * i_loss(v) >= 0.
 10. All-Region Surface-Potential / EKV Symmetric Sheet-Drift MOSFET:
       i_DS(v_G, v_D, v_S) = F_ch(v_G - v_S) - F_ch(v_G - v_D),   (v_D - v_S) * i_DS >= 0.
 11. Chua (1971) / Strukov-Williams (2008) Charge-Controlled Ion-Drift Memristor:
       dq_M/dt = i_M,  Phi_M(q_1) - Phi_M(q_0) = dt * v_bar,  v_bar * i_bar * dt = R_bar * i_bar^2 * dt >= 0.
 12. Coupled Electro-Thermal PTC/NTC Thermistor & Logarithmic-Mean Calorimetry-Fourier Second Law:
       i_bar = v_bar / R(0.5*(T_0 + T_1)),
       C_th (T_1 - T_0) + dt * G_th (T_ln(T_0, T_1) - T_amb) = dt * v_bar * i_bar,
       Delta S_clausius = C_th (T_1 - T_0) / T_ln + Delta Q_sink / T_amb >= 0.
 13. Curie-Weiss Magnetothermal Saturating Inductor & Exact Bilinear Magnetocaloric Discrete Gradient:
       Phi(i, T) = L_inf * i + Phi_sat0 * theta_C(T) * tanh(i / I_sat),
       C_th (T_1 - T_0) + Q_mc + dt * G_th (T_ln(T_0, T_1) - T_amb) = dt * g_eddy * v_bar^2.
 14. Distributed 2D Maxwell-Yee Parallel-Plate Waveguide Cavity Plane & Silver-Muller Radiation:
       N_x x N_y staggered Yee top/return grids with L_sq * C_sq = mu_0 * eps and v_wave = c_0 / sqrt(eps_r).
 15. Josephson (1962) Macroscopic Quantum Phase-Coherent Superconducting Tunnel Junction (RCSJ):
       phi_0_red * (phi_1 - phi_0) = dt * v_bar_J,
       i_bar_sc(phi_0, phi_1) = I_c * sin(0.5*(phi_0 + phi_1)) * sinc(0.5*(phi_1 - phi_0)).
 16. Lorentz / Faraday Electromechanical Moving-Coil Voice-Coil Transducer:
       L_e (i_1 - i_0)/dt + R_e i_bar + K_BL u_bar = v_bar,
       m (u_1 - u_0)/dt + b_visc u_bar + k_spring x_bar - K_BL i_bar = F_ext_bar.
 17. Maxwell-Stress Variable-Gap Electrostatic MEMS Actuator & Quartic Dielectric Contact Bumper:
       v_bar_C = (1 - x_bar/g_0) q_bar / C_0,  F_bar_Maxwell = (q_0^2 + q_1^2) / (4 C_0 g_0) >= 0,
       U_stop(x) = 0.25 * k_stop * max(0, x - x_stop)^4 with exact cancellation-free secant force.
 18. Continuum Curie-Lippmann Piezoelectric & Landau Electrostrictive Acoustic Resonator (BVD):
       i_tot = (q_d1 - q_d0)/dt + K_p u_bar,  v_bar = (1/C_0 - gamma_es x_bar) q_d_bar,
       m_ac (u_1 - u_0)/dt + b_ac u_bar + k_m^E x_bar - K_p v_bar - 0.25 gamma_es (q_d0^2 + q_d1^2) = F_ext.
 19. Faraday-Nernst-Butler-Volmer Electrochemical Intercalation Cell & Helmholtz Double-Layer EDLC:
       v_term_bar = v_dl_bar + R_s i_bar,  i_bar = C_dl (v_dl1 - v_dl0)/dt + i_F_bar,
       Q_cap (xi_1 - xi_0) = dt * i_F_bar,  eta_bar = v_dl_bar - E_ocv_bar(xi_0, xi_1),
       i_F(eta) = I_0 [expm1(alpha_a eta / V_bv) - expm1(-(1 - alpha_a) eta / V_bv)].
 20. Shockley-Queisser / Wurfel Optoelectronic p-n Junction (Solar Cell, LED & Optocoupler):
       v_term_bar = v_j_bar + R_s i_opto_bar,
       i_opto_bar = C_j (v_j1 - v_j0)/dt + G_sh v_j_bar + i_rad(v_j_bar) + i_nr(v_j_bar) - i_ph_tot,
       P_led = eta_eqe v_j_bar i_rad(v_j_bar) (v_j_bar > 0),  P_photo = v_j_bar i_ph_tot.
 21. Lorentz-Hall Non-Reciprocal 2-Port Gyrator & 3-Port Chiral Circulator (Onsager-Casimir):
       Y_gyr(g_H)^T = Y_gyr(-g_H),  i_1 = g_d v_1 + g_H v_2,  i_2 = g_d v_2 - g_H v_1;
       i_p = g_d v_p + g_circ (v_{p+1} - v_{p-1}),  sum_p v_p i_p = g_d sum_p v_p^2 >= 0.
 22. Kelvin-Onsager Seebeck-Peltier-Thomson Thermoelectric Module (TEC Cooler & TEG Harvester):
       v_term_bar = R_e i_te_bar + alpha_bar (T_amb - T_ln),  alpha_bar = alpha_S + 0.5 alpha_tau (T_ln + T_amb),
       C_th (T_1 - T_0)/dt + alpha_bar T_ln i_te_bar - 0.5 R_e i_te_bar^2 + K_th (T_ln - T_amb) = P_heat_ext,
       Delta S_clausius = dt [0.5 R_e i_te_bar^2 (1/T_ln + 1/T_amb) + K_th (T_ln - T_amb)^2 / (T_ln T_amb)] >= 0.

Philosophical & Mathematical Discipline:
  - Conservation of energy, Hamiltonians, Lagrangians, naive KVL, and Tellegen's theorem
    are NEVER assumed or hardcoded into the solver.
  - Nonlinear, coupled multi-winding, and hysteretic reactive branch quantities over [t_k, t_{k+1}]
    are evaluated via exact operational measure-weighted path averages:
        v_bar_C(v_0, v_1) = (int_{v_0}^{v_1} s dq_C(s)) / (q_C(v_1) - q_C(v_0))
        i_bar_L(i_0, i_1) = (int_{i_0}^{i_1} s dPhi_L(s)) / (Phi_L(i_1) - Phi_L(i_0))
        i_bar_tx(i_0, i_1) = 0.5 * (i_0 + i_1) + gamma(F_0, F_1) * (N / L_l)
        i_bar_hyst(i_0, i_1, z_0) = (Delta U_rev + sum_k L_{p,k}[0.5(z_{1,k}^2 - z_{0,k}^2) + I_{c,k}|Delta z_k|]) / Delta Phi,
    using singularity-free rationalizations and overflow-safe Bernoulli/asymptotic expansions.
  - Unphysical zero-inductance, zero-resistance (C, C_nl, V) loops (which violate mu_0 > 0
    and m_e > 0) are detected statically via SVD of [B_C, B_{C,nl}, B_V] before integration.
  - Post-simulation, EmergentConservationObserver independently measures E_C_lin(t), E_C_nl(t),
    E_L_lin(t), E_L_nl(t), E_L_transformer(t), E_L_hyst(t), cumulative Ohmic Joule heat,
    cumulative Shockley junction heat, cumulative Barkhausen pinning heat Q_hyst(t),
    Tellegen step inner products, and cutset charge/flux invariants to verify empirically that
    exact conservation emerges to machine precision (< 1e-12, typically < 1e-15).
"""

from __future__ import annotations

from dataclasses import dataclass, field
import math
from typing import Callable, List, Optional, Sequence, Tuple, Union
import numpy as np


C_LIGHT: float = 299_792_458.0               # Exact SI vacuum speed of light [m / s]
MU_0: float = 4.0e-7 * np.pi                 # Vacuum magnetic permeability [H / m]
EPS_0: float = 1.0 / (MU_0 * C_LIGHT * C_LIGHT)  # Vacuum electric permittivity [F / m]
M_E: float = 9.1093837015e-31                # Electron rest mass [kg]
E_CHARGE: float = 1.602176634e-19            # Elementary charge [C]
K_BOLTZMANN: float = 1.380649e-23            # Boltzmann constant [J / K]
V_THERMAL_300K: float = K_BOLTZMANN * 300.0 / E_CHARGE  # Einstein D/mu at 300 K [V]
N_E_COPPER: float = 8.47e28                  # Copper conduction electron density [m^-3]
H_PLANCK: float = 6.62607015e-34             # Exact 2019 SI Planck constant [J * s]
PHI_0_FLUX_QUANTUM: float = H_PLANCK / (2.0 * E_CHARGE)  # Superconducting flux quantum h/(2e) [Wb]
PHI_0_REDUCED: float = PHI_0_FLUX_QUANTUM / (2.0 * math.pi)  # Reduced flux quantum hbar/(2e) [Wb / rad]
N_AVOGADRO: float = 6.02214076e23            # Exact 2019 SI Avogadro constant [mol^-1]
FARADAY_CONST: float = E_CHARGE * N_AVOGADRO  # Exact 2019 SI Faraday constant e * N_A [C / mol]
R_GAS_CONST: float = K_BOLTZMANN * N_AVOGADRO  # Exact 2019 SI molar gas constant k_B * N_A [J / (mol * K)]
_LN2: float = math.log(2.0)


def _secant_xlogx_minus1_and_deriv(a: float, b: float, log_mid: float) -> Tuple[float, float]:
    """
    Cancellation-free evaluation of:
        sec_m1(a, b) = (b * ln(b) - a * ln(a)) / (b - a) - 1,
        d/db sec_m1(a, b) > 0,
    for a, b > 0 given precomputed log_mid = ln((a + b) / 2).
      - For |u| = |(b - a)/(a + b)| <= 0.05: 12-term strictly positive Maclaurin series
        Phi(u) = sum_{k=1}^{12} u^(2k) / (2k * (2k + 1)) (zero subtractive cancellation).
      - For |u| > 0.05: direct log1p / log ratio evaluation.
    """
    af, bf = float(a), float(b)
    s = af + bf
    diff = bf - af
    u = diff / s
    if abs(u) <= 0.25:
        u2 = u * u
        phi = 0.0
        dphi = 0.0
        for k in range(22, 0, -1):
            c2 = 2 * k
            phi = phi * u2 + 1.0 / (c2 * (c2 + 1))
            dphi = dphi * u2 + 1.0 / (c2 + 1)
        phi *= u2
        dphi *= u
        sec_m1 = float(log_mid) - phi
        dsec_db = (1.0 / s) - dphi * ((2.0 * af) / (s * s))
        return sec_m1, dsec_db
    rel = diff / af
    lr = math.log1p(rel) if abs(rel) <= 0.5 else math.log(bf / af)
    sec_m1 = math.log(af) - 1.0 + (bf / diff) * lr
    dsec_db = (diff - af * lr) / (diff * diff)
    return sec_m1, dsec_db


def _eval_nernst_ocv_secant_and_deriv(
    xi0: float, xi1: float, e0_val: float, v_nernst: float
) -> Tuple[float, float]:
    """
    Cancellation-free discrete-gradient Nernst potential E_ocv_bar(xi0, xi1) and dE_ocv_bar/dxi1
    for xi0, xi1 in (0, 1), satisfying identically:
        U_chem(xi1) - U_chem(xi0) == Q_cap * (xi1 - xi0) * E_ocv_bar(xi0, xi1).
    """
    e0f, vnf = float(e0_val), float(v_nernst)
    if vnf == 0.0:
        return e0f, 0.0
    x0 = min(1.0 - 0.5e-9, max(0.5e-9, float(xi0)))
    x1 = min(1.0 - 0.5e-9, max(0.5e-9, float(xi1)))
    xi_bar = 0.5 * (x0 + x1)
    s1, ds1 = _secant_xlogx_minus1_and_deriv(x0, x1, math.log(xi_bar))
    s2, ds2 = _secant_xlogx_minus1_and_deriv(1.0 - x0, 1.0 - x1, math.log1p(-xi_bar))
    return e0f + vnf * (s1 - s2), vnf * (ds1 + ds2)


def _bv_overpotential_lim(
    eta_new: float, eta_old: float, v_bv: float, alpha_a: float
) -> float:
    """C^1 logarithmic Newton step limiter preventing anodic/cathodic Butler-Volmer overflow."""
    aa = min(0.95, max(0.05, float(alpha_a)))
    vs = max(1.0e-5, float(v_bv))
    d_eta = float(eta_new) - float(eta_old)
    max_an = (2.0 * vs) / aa
    if d_eta > max_an:
        return float(eta_old) + max_an * (1.0 + math.log(d_eta / max_an))
    max_ca = (2.0 * vs) / (1.0 - aa)
    if d_eta < -max_ca:
        return float(eta_old) - max_ca * (1.0 + math.log((-d_eta) / max_ca))
    return float(eta_new)


def _soc_interior_lim(xi_new: float, xi_old: float) -> float:
    """C^1 interior state-of-charge Newton limiter keeping xi strictly inside [1e-9, 1 - 1e-9]."""
    eps = 1.0e-9
    hi = 1.0 - eps
    xo = min(hi, max(eps, float(xi_old)))
    xn = float(xi_new)
    if xn > xo:
        room_hi = hi - xo
        if room_hi <= 0.0:
            return hi
        s = xn - xo
        if s > 0.5 * room_hi:
            return min(hi, hi - (0.25 * room_hi * room_hi) / s)
        return xn
    if xn < xo:
        room_lo = xo - eps
        if room_lo <= 0.0:
            return eps
        s = xo - xn
        if s > 0.5 * room_lo:
            return max(eps, eps + (0.25 * room_lo * room_lo) / s)
        return xn
    return xo


def _sinc_and_deriv(u: float) -> Tuple[float, float]:
    """
    Cancellation-free evaluation of (sinc(u), d/du sinc(u)) where sinc(u) = sin(u) / u:
      - 7-term Maclaurin Horner series for |u| <= 0.25 (truncation <= 2.8e-21 << eps_mach,
        eliminating the (1e-2, 0.25] O(1/u^2) subtractive cancellation band in dsinc(u))
      - Exact (sin(u)/u, (cos(u) - sinc(u))/u) for |u| > 0.25 (< 2.5e-16 uniform error).
    """
    uf = float(u)
    if abs(uf) <= 0.25:
        u2 = uf * uf
        val = 1.0 + u2 * (
            -1.0 / 6.0
            + u2
            * (
                1.0 / 120.0
                + u2
                * (
                    -1.0 / 5040.0
                    + u2 * (1.0 / 362880.0 + u2 * (-1.0 / 39916800.0 + u2 / 6227020800.0))
                )
            )
        )
        dval = uf * (
            -1.0 / 3.0
            + u2
            * (
                1.0 / 30.0
                + u2
                * (
                    -1.0 / 840.0
                    + u2 * (1.0 / 45360.0 + u2 * (-1.0 / 3991680.0 + u2 / 518918400.0))
                )
            )
        )
        return val, dval
    su = math.sin(uf)
    cu = math.cos(uf)
    sinc_val = su / uf
    return sinc_val, (cu - sinc_val) / uf


def _compute_langevin_maclaurin_coeffs(num_terms: int = 18) -> Tuple[float, ...]:
    """
    Cancellation-free convolution recurrence for exact Bernoulli Maclaurin coefficients
    a_n = 2^(2n) B_{2n} / (2n)! of L(x) = coth(x) - 1/x = sum_{n>=1} a_n x^(2n-1):
        a_1 = 1/3,  (2n + 1) a_n = -sum_{k=1}^{n-1} a_k a_{n-k}.
    """
    c = [0.0] * (num_terms + 1)
    c[1] = 1.0 / 3.0
    for n in range(2, num_terms + 1):
        conv = sum(c[k] * c[n - k] for k in range(1, n))
        c[n] = -conv / float(2 * n + 1)
    return tuple(c[1:])


_LANGEVIN_A: Tuple[float, ...] = _compute_langevin_maclaurin_coeffs(18)
_GL8_NODES, _GL8_WEIGHTS = np.polynomial.legendre.leggauss(8)


class UnphysicalLoopError(ValueError):
    """Raised when a circuit posits a closed (C, C_nl, V) loop with zero inductance/resistance."""


class FloatingCutsetError(ValueError):
    """Raised when a node lacks a C/C_nl/R/Switch/Diode/L/L_nl/TX/L_hyst/V reference path to datum node 0."""


@dataclass(frozen=True)
class Capacitor:
    """Linear dielectric capacitor q_C(v) = C * v (C > 0)."""
    name: str
    n_pos: int
    n_neg: int
    capacitance: float
    v0: float = 0.0


@dataclass(frozen=True)
class NonlinearCapacitor:
    """
    Nonlinear Gauss dielectric / space-charge capacitor defined by empirical q_C(v) with
    strictly positive differential capacitance dq_C/dv > 0 and singularity-free charge-weighted
    path average v_bar(v_0, v_1) = (int_{v_0}^{v_1} s dq_C(s)) / (q_C(v_1) - q_C(v_0)).
    """
    name: str
    n_pos: int
    n_neg: int
    q_fn: Callable[[float], float]
    dq_fn: Callable[[float], float]
    u_fn: Callable[[float], float]
    v_bar_fn: Callable[[float, float], float]
    dv_bar_dv1_fn: Callable[[float, float], float]
    v0: float = 0.0
    v_upper_bound: Optional[float] = None

    @classmethod
    def ferroelectric_cubic(
        cls,
        name: str,
        n_pos: int,
        n_neg: int,
        c0: float,
        alpha: float,
        v0: float = 0.0,
    ) -> "NonlinearCapacitor":
        if c0 <= 0.0 or alpha < 0.0:
            raise ValueError(f"NonlinearCapacitor '{name}' requires c0 > 0 and alpha >= 0.")
        c0_f, a_f = float(c0), float(alpha)

        def q_fn(v: float) -> float:
            return v * (c0_f + a_f * v * v)

        def dq_fn(v: float) -> float:
            return c0_f + 3.0 * a_f * v * v

        def u_fn(v: float) -> float:
            v2 = v * v
            return v2 * (0.5 * c0_f + 0.75 * a_f * v2)

        def v_bar_fn(va: float, vb: float) -> float:
            s = vb + va
            sum_sq = vb * vb + va * va
            return (s * (0.5 * c0_f + 0.75 * a_f * sum_sq)) / (c0_f + a_f * (sum_sq + vb * va))

        def dv_bar_dv1_fn(va: float, vb: float) -> float:
            vb2, va2 = vb * vb, va * va
            sum_sq = vb2 + va2
            num = (vb + va) * (0.5 * c0_f + 0.75 * a_f * sum_sq)
            den = c0_f + a_f * (sum_sq + vb * va)
            dnum = 0.5 * c0_f + 0.75 * a_f * (3.0 * vb2 + 2.0 * va * vb + va2)
            dden = a_f * (2.0 * vb + va)
            return (dnum * den - num * dden) / (den * den)

        return cls(name, n_pos, n_neg, q_fn, dq_fn, u_fn, v_bar_fn, dv_bar_dv1_fn, float(v0), None)

    @classmethod
    def pn_depletion_varactor(
        cls,
        name: str,
        n_pos: int,
        n_neg: int,
        cj0: float,
        phi_bi: float = 0.7,
        v0: float = 0.0,
    ) -> "NonlinearCapacitor":
        if cj0 <= 0.0 or phi_bi <= 0.0 or v0 >= phi_bi:
            raise ValueError(f"Varactor '{name}' requires cj0 > 0, phi_bi > 0, and v0 < phi_bi.")
        cj0_f, phi_f = float(cj0), float(phi_bi)

        def _w(v: float) -> float:
            if v >= phi_f:
                raise ValueError(f"Varactor '{name}' voltage {v} >= barrier {phi_f}.")
            return math.sqrt(1.0 - v / phi_f)

        def q_fn(v: float) -> float:
            return (2.0 * cj0_f * v) / (1.0 + _w(v))

        def dq_fn(v: float) -> float:
            return cj0_f / _w(v)

        def u_fn(v: float) -> float:
            w = _w(v)
            den = 1.0 + w
            return (2.0 / 3.0) * cj0_f * (v * v) * (2.0 + w) / (den * den)

        def v_bar_fn(va: float, vb: float) -> float:
            w01 = _w(va) * _w(vb)
            return ((va + vb) * (2.0 + w01) - (va * vb) / phi_f) / (3.0 * (1.0 + w01))

        def dv_bar_dv1_fn(va: float, vb: float) -> float:
            return (1.0 / 3.0) + _w(va) / (6.0 * _w(vb))

        return cls(name, n_pos, n_neg, q_fn, dq_fn, u_fn, v_bar_fn, dv_bar_dv1_fn, float(v0), phi_f)


def _build_dimensionless_dipole_primitives(
    mode: str,
) -> Tuple[
    Callable[[float], float],
    Callable[[float], float],
    Callable[[float], Tuple[float, float, float, float, float]],
]:
    """
    Overflow-safe, cancellation-free dimensionless core primitives (core_val, core_u, core_derivs):
      - mode == 'tanh':     f(x) = tanh(x),            u(x) = x tanh(x) - ln(cosh(x))
      - mode == 'langevin': f(x) = coth(x) - 1/x,      u(x) = x L(x) - ln(sinh(x)/x)
    """
    if mode not in ("tanh", "langevin"):
        raise ValueError(f"Unsupported magnetic core mode '{mode}'.")
    is_lang = mode == "langevin"

    def core_val(x: float) -> float:
        if not is_lang:
            return math.tanh(x)
        ax = abs(x)
        if ax <= 0.75:
            x2 = x * x
            acc = 0.0
            for a in reversed(_LANGEVIN_A):
                acc = acc * x2 + a
            return x * acc
        e2 = math.exp(-2.0 * ax)
        coth_ax = 1.0 + (2.0 * e2) / (1.0 - e2)
        return (coth_ax if x >= 0.0 else -coth_ax) - (1.0 / x)

    def core_u(x: float) -> float:
        ax = abs(x)
        if not is_lang:
            if ax < 1.0e-2:
                x2 = x * x
                return x2 * (0.5 + x2 * (-0.25 + x2 * ((1.0 / 9.0) - (17.0 / 360.0) * x2)))
            if ax <= 1.5:
                sh = math.sinh(ax)
                return ax * math.tanh(ax) - 0.5 * math.log1p(sh * sh)
            if ax > 24.0:
                return _LN2
            e2 = math.exp(-2.0 * ax)
            return _LN2 - (2.0 * ax * e2) / (1.0 + e2) - math.log1p(e2)
        if ax <= 0.55:
            x2 = x * x
            acc = 0.0
            for idx in range(len(_LANGEVIN_A) - 1, -1, -1):
                n = idx + 1
                acc = acc * x2 + _LANGEVIN_A[idx] * (2.0 * n - 1.0) / (2.0 * n)
            return acc * x2
        if ax < 18.0:
            return ax / math.tanh(ax) - 1.0 - math.log(math.sinh(ax) / ax)
        e2 = math.exp(-2.0 * ax)
        if ax > 26.0:
            return math.log(2.0 * ax) - 1.0
        return math.log(2.0 * ax) - 1.0 + (2.0 * ax * e2) / (1.0 - e2) - math.log1p(-e2)

    def core_derivs(x: float) -> Tuple[float, float, float, float, float]:
        ax = abs(x)
        if not is_lang:
            t = math.tanh(x)
            e = math.exp(-ax)
            sech = (2.0 * e) / (1.0 + e * e)
            s = sech * sech
            t2 = t * t
            return (
                s,
                -2.0 * t * s,
                2.0 * s * (3.0 * t2 - 1.0),
                8.0 * t * s * (2.0 - 3.0 * t2),
                8.0 * s * (15.0 * t2 * t2 - 15.0 * t2 + 2.0),
            )
        if ax <= 0.75:
            x2 = x * x
            d1 = d2 = d3 = d4 = d5 = 0.0
            for idx in range(len(_LANGEVIN_A) - 1, -1, -1):
                m = 2 * (idx + 1) - 1
                a = _LANGEVIN_A[idx]
                d1 = d1 * x2 + a * m
                if m >= 3:
                    d2 = d2 * x2 + a * m * (m - 1)
                    d3 = d3 * x2 + a * m * (m - 1) * (m - 2)
                if m >= 5:
                    d4 = d4 * x2 + a * m * (m - 1) * (m - 2) * (m - 3)
                    d5 = d5 * x2 + a * m * (m - 1) * (m - 2) * (m - 3) * (m - 4)
            return d1, x * d2, d3, x * d4, d5
        inv_x = 1.0 / x
        ix2 = inv_x * inv_x
        ix3 = ix2 * inv_x
        ix4 = ix2 * ix2
        ix5 = ix4 * inv_x
        ix6 = ix3 * ix3
        if ax >= 26.0:
            return ix2, -2.0 * ix3, 6.0 * ix4, -24.0 * ix5, 120.0 * ix6
        e2 = math.exp(-2.0 * ax)
        om = 1.0 - e2
        q = (4.0 * e2) / (om * om)
        c_abs = (1.0 + e2) / om
        c = c_abs if x >= 0.0 else -c_abs
        return (
            ix2 - q,
            -2.0 * ix3 + 2.0 * c * q,
            6.0 * ix4 - 2.0 * q * (2.0 + 3.0 * q),
            -24.0 * ix5 + 8.0 * c * q * (1.0 + 3.0 * q),
            120.0 * ix6 - 8.0 * q * (15.0 * q * q + 15.0 * q + 2.0),
        )

    return core_val, core_u, core_derivs


def _build_saturating_inductor_kernels(
    l_inf: float,
    phi_sat: float,
    i_sat: float,
    mode: str,
) -> Tuple[
    Callable[[float], float],
    Callable[[float], float],
    Callable[[float], float],
    Callable[[float, float], float],
    Callable[[float, float], float],
]:
    """
    Builds overflow-safe, cancellation-free (phi, dphi, u, i_bar, di_bar_di1) kernels for:
      - mode == 'tanh':     Phi(i) = L_inf * i + Phi_sat * tanh(i / I_sat)
      - mode == 'langevin': Phi(i) = L_inf * i + Phi_sat * (coth(i / I_sat) - I_sat / i).
    """
    core_val, core_u, core_derivs = _build_dimensionless_dipole_primitives(mode)
    inv_is = 1.0 / i_sat
    inv_is2 = inv_is * inv_is
    inv_is3 = inv_is2 * inv_is
    inv_is4 = inv_is2 * inv_is2
    inv_is5 = inv_is4 * inv_is
    e_sat = phi_sat * i_sat
    sing_tol = 1.0e-4 * i_sat

    def phi_fn(i: float) -> float:
        return l_inf * i + phi_sat * core_val(i * inv_is)

    def dphi_fn(i: float) -> float:
        s1, _, _, _, _ = core_derivs(i * inv_is)
        return l_inf + phi_sat * inv_is * s1

    def u_fn(i: float) -> float:
        return 0.5 * l_inf * (i * i) + e_sat * core_u(i * inv_is)

    def _taylor_mid(i0: float, i1: float) -> Tuple[float, float]:
        delta = i1 - i0
        im = 0.5 * (i0 + i1)
        s1, s2, s3, s4, s5 = core_derivs(im * inv_is)
        p1 = l_inf + phi_sat * inv_is * s1
        p2 = phi_sat * inv_is2 * s2
        p3 = phi_sat * inv_is3 * s3
        p4 = phi_sat * inv_is4 * s4
        p5 = phi_sat * inv_is5 * s5

        ip1 = 1.0 / p1
        ip1_2 = ip1 * ip1
        ip1_3 = ip1_2 * ip1
        A = p2 * ip1
        B = (p4 / 480.0) * ip1 - (p2 * p3 / 288.0) * ip1_2
        dA = p3 * ip1 - A * A
        dB = (
            (p5 / 480.0) * ip1
            - (p2 * p4 / 180.0 + (p3 * p3) / 288.0) * ip1_2
            + (p2 * p2 * p3 / 144.0) * ip1_3
        )
        d2 = delta * delta
        d3 = d2 * delta
        d4 = d2 * d2
        ibar = im + (d2 / 12.0) * A + d4 * B
        dib = 0.5 + (delta / 6.0) * A + (d2 / 24.0) * dA + 4.0 * d3 * B + 0.5 * d4 * dB
        return ibar, dib

    def i_bar_fn(i0: float, i1: float) -> float:
        if abs(i1 - i0) <= sing_tol:
            return _taylor_mid(i0, i1)[0]
        dphi = phi_fn(i1) - phi_fn(i0)
        if dphi == 0.0:
            return _taylor_mid(i0, i1)[0]
        du = 0.5 * l_inf * (i1 - i0) * (i1 + i0) + e_sat * (core_u(i1 * inv_is) - core_u(i0 * inv_is))
        return du / dphi

    def di_bar_di1_fn(i0: float, i1: float) -> float:
        if abs(i1 - i0) <= sing_tol:
            return _taylor_mid(i0, i1)[1]
        dphi = phi_fn(i1) - phi_fn(i0)
        if dphi == 0.0:
            return _taylor_mid(i0, i1)[1]
        ibar = i_bar_fn(i0, i1)
        return dphi_fn(i1) * (i1 - ibar) / dphi

    return phi_fn, dphi_fn, u_fn, i_bar_fn, di_bar_di1_fn


@dataclass(frozen=True)
class NonlinearInductor:
    """
    Saturating ferromagnetic / paramagnetic inductor defined by Faraday flux linkage Phi_L(i_L)
    from Ampère free-current H = N i / ell_c + Biot-Savart vacuum L_inf > 0 + atomic dipole
    magnetization M(H), with flux-weighted path-average current:
        i_bar(i_0, i_1) = (int_{i_0}^{i_1} s Phi_L'(s) ds) / (Phi_L(i_1) - Phi_L(i_0)).
    """
    name: str
    n_pos: int
    n_neg: int
    phi_fn: Callable[[float], float]
    dphi_fn: Callable[[float], float]
    u_fn: Callable[[float], float]
    i_bar_fn: Callable[[float, float], float]
    di_bar_di1_fn: Callable[[float, float], float]
    i0: float = 0.0

    @classmethod
    def tanh_ferromagnetic(
        cls,
        name: str,
        n_pos: int,
        n_neg: int,
        l_inf: float,
        phi_sat: float,
        i_sat: float,
        i0: float = 0.0,
    ) -> "NonlinearInductor":
        """
        Brillouin spin-1/2 / Weiss mean-field anhysteretic core:
            Phi_L(i) = l_inf * i + phi_sat * tanh(i / i_sat),   l_inf > 0, phi_sat >= 0, i_sat > 0
            U_L(i)   = (1/2) l_inf i^2 + phi_sat * i_sat * [x tanh(x) - ln(cosh(x))],  x = i / i_sat.
        """
        if l_inf <= 0.0 or phi_sat < 0.0 or i_sat <= 0.0:
            raise ValueError(f"NonlinearInductor '{name}' requires l_inf > 0, phi_sat >= 0, i_sat > 0.")
        phi_f, dphi_f, u_f, ib_f, dib_f = _build_saturating_inductor_kernels(
            float(l_inf), float(phi_sat), float(i_sat), "tanh"
        )
        return cls(name, n_pos, n_neg, phi_f, dphi_f, u_f, ib_f, dib_f, float(i0))

    @classmethod
    def langevin_ferromagnetic(
        cls,
        name: str,
        n_pos: int,
        n_neg: int,
        l_inf: float,
        phi_sat: float,
        i_sat: float,
        i0: float = 0.0,
    ) -> "NonlinearInductor":
        """
        Classical 3D dipole Langevin (1905) anhysteretic soft-ferrite core:
            Phi_L(i) = l_inf * i + phi_sat * (coth(x) - 1/x),   x = i / i_sat
            U_L(i)   = (1/2) l_inf i^2 + phi_sat * i_sat * [x L(x) - ln(sinh(x)/x)].
        """
        if l_inf <= 0.0 or phi_sat < 0.0 or i_sat <= 0.0:
            raise ValueError(f"NonlinearInductor '{name}' requires l_inf > 0, phi_sat >= 0, i_sat > 0.")
        phi_f, dphi_f, u_f, ib_f, dib_f = _build_saturating_inductor_kernels(
            float(l_inf), float(phi_sat), float(i_sat), "langevin"
        )
        return cls(name, n_pos, n_neg, phi_f, dphi_f, u_f, ib_f, dib_f, float(i0))


@dataclass(frozen=True)
class TransformerWinding:
    """Single winding w of a multi-winding saturating transformer with Biot-Savart leakage L_{l,w} > 0."""
    n_pos: int
    n_neg: int
    turns: float
    l_leak: float
    i0: float = 0.0
    name: str = ""

    @property
    def N(self) -> float:
        return self.turns

    @property
    def L_leak(self) -> float:
        return self.l_leak


def _parse_transformer_windings(
    tx_name: str,
    u1: Optional[Union[int, Sequence[Union[TransformerWinding, Sequence[float]]]]],
    v1: Optional[int],
    u2: Optional[int],
    v2: Optional[int],
    N1: Optional[float],
    N2: Optional[float],
    L_leak1: Optional[float],
    L_leak2: Optional[float],
    i0_1: float,
    i0_2: float,
    windings: Optional[Sequence[Union[TransformerWinding, Sequence[float]]]],
) -> Tuple[TransformerWinding, ...]:
    if windings is None and isinstance(u1, (list, tuple)):
        windings = u1
        u1 = None

    if windings is not None:
        parsed: List[TransformerWinding] = []
        for idx, item in enumerate(windings):
            if isinstance(item, TransformerWinding):
                w_obj = TransformerWinding(
                    int(item.n_pos),
                    int(item.n_neg),
                    float(item.turns),
                    float(item.l_leak),
                    float(item.i0),
                    item.name or f"{tx_name}_W{idx + 1}",
                )
            else:
                seq = list(item)
                if len(seq) == 4:
                    up, vn, nw, llw = seq
                    iw0 = 0.0
                elif len(seq) == 5:
                    up, vn, nw, llw, iw0 = seq
                else:
                    raise ValueError(
                        f"SaturatingTransformer '{tx_name}' winding tuple must have 4 or 5 elements "
                        f"(u_w, v_w, N_w, L_leak_w[, i0_w]), got {len(seq)}."
                    )
                w_obj = TransformerWinding(
                    int(up), int(vn), float(nw), float(llw), float(iw0), f"{tx_name}_W{idx + 1}"
                )
            if w_obj.l_leak <= 0.0:
                raise ValueError(
                    f"SaturatingTransformer '{tx_name}' winding {idx + 1} requires L_leak > 0, got {w_obj.l_leak}."
                )
            if w_obj.turns == 0.0:
                raise ValueError(f"SaturatingTransformer '{tx_name}' winding {idx + 1} requires N_w != 0.")
            parsed.append(w_obj)
        if len(parsed) < 1:
            raise ValueError(f"SaturatingTransformer '{tx_name}' requires at least 1 winding.")
        return tuple(parsed)

    if None in (u1, v1, u2, v2, N1, N2, L_leak1, L_leak2):
        raise ValueError(
            f"SaturatingTransformer '{tx_name}' requires either windings=[...] or 2-winding arguments "
            f"(u1, v1, u2, v2, N1, N2, L_leak1, L_leak2)."
        )
    assert u1 is not None and v1 is not None and u2 is not None and v2 is not None
    assert N1 is not None and N2 is not None and L_leak1 is not None and L_leak2 is not None
    if float(L_leak1) <= 0.0 or float(L_leak2) <= 0.0:
        raise ValueError(f"SaturatingTransformer '{tx_name}' requires L_leak1 > 0 and L_leak2 > 0.")
    if float(N1) == 0.0 or float(N2) == 0.0:
        raise ValueError(f"SaturatingTransformer '{tx_name}' requires N1 != 0 and N2 != 0.")
    return (
        TransformerWinding(int(u1), int(v1), float(N1), float(L_leak1), float(i0_1), f"{tx_name}_W1"),
        TransformerWinding(int(u2), int(v2), float(N2), float(L_leak2), float(i0_2), f"{tx_name}_W2"),
    )


def _build_saturating_transformer_kernels(
    turns_vec: np.ndarray,
    l_leak_vec: np.ndarray,
    p_inf: float,
    phi_sat: float,
    f_sat: float,
    mode: str,
) -> Tuple[
    Callable[[float], float],
    Callable[[float], float],
    Callable[[float], float],
    Callable[[float, float], Tuple[float, float]],
    Callable[[Sequence[float]], np.ndarray],
    Callable[[Sequence[float]], np.ndarray],
    Callable[[Sequence[float]], float],
    Callable[[Sequence[float], Sequence[float]], np.ndarray],
    Callable[[Sequence[float], Sequence[float]], np.ndarray],
]:
    """
    Builds exact singularity-free coupled multi-winding saturating transformer kernels:
      - F = N^T i
      - phi_c(F) = P_inf * F + phi_sat * f(F / F_sat)
      - Phi(i)   = L_l * i + N * phi_c(F)
      - U_tx(i)  = 0.5 * sum_w L_{l,w} i_w^2 + U_c(F)
      - i_bar(i_0, i_1) = 0.5 * (i_0 + i_1) + gamma(F_0, F_1) * (N / L_l)
        where gamma(F_0, F_1) = ((U_c(F_1) - U_c(F_0)) - F_m * Delta_phi_c) / (Delta_F + S * Delta_phi_c),
        S = sum_w N_w^2 / L_{l,w} > 0, satisfying i_bar^T (Phi(i_1) - Phi(i_0)) == U_tx(i_1) - U_tx(i_0)
        identically across all (i_0, i_1) in R^W x R^W with zero denominator singularity even when Delta_F = 0.
    """
    core_val, core_u, core_derivs = _build_dimensionless_dipole_primitives(mode)
    N = np.asarray(turns_vec, dtype=np.float64)
    L_l = np.asarray(l_leak_vec, dtype=np.float64)
    W = N.shape[0]
    v_ratio = N / L_l
    S_coupling = float(np.dot(N, v_ratio))
    NNT = np.outer(N, N)
    vNT = np.outer(v_ratio, N)
    diag_Ll = np.diag(L_l)
    half_I = 0.5 * np.eye(W, dtype=np.float64)

    inv_fs = 1.0 / f_sat
    inv_fs2 = inv_fs * inv_fs
    inv_fs3 = inv_fs2 * inv_fs
    inv_fs4 = inv_fs2 * inv_fs2
    inv_fs5 = inv_fs4 * inv_fs
    e_sat = phi_sat * f_sat
    sing_tol = 1.5e-3 * f_sat
    gl_tol = 0.30 * f_sat

    def phi_c_fn(F: float) -> float:
        return p_inf * F + phi_sat * core_val(F * inv_fs)

    def dphi_c_fn(F: float) -> float:
        s1, _, _, _, _ = core_derivs(F * inv_fs)
        return p_inf + phi_sat * inv_fs * s1

    def u_c_fn(F: float) -> float:
        return 0.5 * p_inf * (F * F) + e_sat * core_u(F * inv_fs)

    def gamma_and_deriv(F0: float, F1: float) -> Tuple[float, float]:
        if phi_sat == 0.0 or S_coupling == 0.0:
            return 0.0, 0.0
        delta = F1 - F0
        if abs(delta) <= sing_tol:
            Fm = 0.5 * (F0 + F1)
            s1, s2, s3, s4, s5 = core_derivs(Fm * inv_fs)
            p1 = p_inf + phi_sat * inv_fs * s1
            p2 = phi_sat * inv_fs2 * s2
            p3 = phi_sat * inv_fs3 * s3
            p4 = phi_sat * inv_fs4 * s4
            p5 = phi_sat * inv_fs5 * s5

            ip1 = 1.0 / p1
            ip1_2 = ip1 * ip1
            ip1_3 = ip1_2 * ip1
            A = p2 * ip1
            B = (p4 / 480.0) * ip1 - (p2 * p3 / 288.0) * ip1_2
            dA = p3 * ip1 - A * A
            dB = (
                (p5 / 480.0) * ip1
                - (p2 * p4 / 180.0 + (p3 * p3) / 288.0) * ip1_2
                + (p2 * p2 * p3 / 144.0) * ip1_3
            )
            d2 = delta * delta
            d3 = d2 * delta
            d4 = d2 * d2
            delta_Fbar = (d2 / 12.0) * A + d4 * B
            d_delta_Fbar = (delta / 6.0) * A + (d2 / 24.0) * dA + 4.0 * d3 * B + 0.5 * d4 * dB

            P_sec = p1 + (p3 / 24.0) * d2 + (p5 / 1920.0) * d4
            dP_sec = 0.5 * p2 + (p3 / 12.0) * delta + (p4 / 48.0) * d2 + (p5 / 480.0) * d3

            denom_r = 1.0 + S_coupling * P_sec
            r = P_sec / denom_r
            dr = dP_sec / (denom_r * denom_r)
            gamma = delta_Fbar * r
            dgamma = d_delta_Fbar * r + delta_Fbar * dr
            return gamma, dgamma

        x0 = F0 * inv_fs
        x1 = F1 * inv_fs
        xm = 0.5 * (x0 + x1)
        dx = x1 - x0
        if abs(delta) <= gl_tol:
            # Cancellation-free 16th-order midpoint Gauss-Legendre integral for O(dx^3) numerator
            h = 0.5 * dx
            s1_q = np.empty(8, dtype=np.float64)
            s2_q = np.empty(8, dtype=np.float64)
            for q in range(8):
                s1_v, s2_v, _, _, _ = core_derivs(xm + h * float(_GL8_NODES[q]))
                s1_q[q] = s1_v
                s2_q[q] = s2_v
            wt = _GL8_WEIGHTS * _GL8_NODES
            df = h * float(np.dot(_GL8_WEIGHTS, s1_q))
            du_minus_xmdf = (h * h) * float(np.dot(wt, s1_q))
            ddf_dx1 = 0.5 * float(np.dot(_GL8_WEIGHTS, s1_q)) + 0.5 * h * float(
                np.dot(_GL8_WEIGHTS * (1.0 + _GL8_NODES), s2_q)
            )
            dnum_dx1 = h * float(np.dot(wt, s1_q)) + 0.5 * (h * h) * float(
                np.dot(wt * (1.0 + _GL8_NODES), s2_q)
            )
            num = e_sat * du_minus_xmdf
            den = delta * (1.0 + S_coupling * p_inf) + S_coupling * phi_sat * df
            gamma = num / den
            dnum = phi_sat * dnum_dx1
            dden = (1.0 + S_coupling * p_inf) + S_coupling * phi_sat * inv_fs * ddf_dx1
            dgamma = (dnum - gamma * dden) / den
            return gamma, dgamma

        df = core_val(x1) - core_val(x0)
        du = core_u(x1) - core_u(x0)
        # Note: quadratic P_inf terms cancel analytically in (Delta U_c - F_m * Delta phi_c)!
        num = e_sat * (du - xm * df)
        den = delta * (1.0 + S_coupling * p_inf) + S_coupling * phi_sat * df
        gamma = num / den
        s1_1, _, _, _, _ = core_derivs(x1)
        dphi_c1 = p_inf + phi_sat * inv_fs * s1_1
        dnum = 0.5 * phi_sat * (dx * s1_1 - df)
        dden = 1.0 + S_coupling * dphi_c1
        dgamma = (dnum - gamma * dden) / den
        return gamma, dgamma

    def phi_fn(i_vec: Sequence[float]) -> np.ndarray:
        iv = np.asarray(i_vec, dtype=np.float64)
        F = float(np.dot(N, iv))
        return L_l * iv + N * phi_c_fn(F)

    def dphi_fn(i_vec: Sequence[float]) -> np.ndarray:
        iv = np.asarray(i_vec, dtype=np.float64)
        F = float(np.dot(N, iv))
        return diag_Ll + dphi_c_fn(F) * NNT

    def u_fn(i_vec: Sequence[float]) -> float:
        iv = np.asarray(i_vec, dtype=np.float64)
        F = float(np.dot(N, iv))
        return 0.5 * float(np.dot(L_l, iv * iv)) + u_c_fn(F)

    def i_bar_fn(i0_vec: Sequence[float], i1_vec: Sequence[float]) -> np.ndarray:
        i0 = np.asarray(i0_vec, dtype=np.float64)
        i1 = np.asarray(i1_vec, dtype=np.float64)
        F0 = float(np.dot(N, i0))
        F1 = float(np.dot(N, i1))
        gamma, _ = gamma_and_deriv(F0, F1)
        return 0.5 * (i0 + i1) + gamma * v_ratio

    def di_bar_di1_fn(i0_vec: Sequence[float], i1_vec: Sequence[float]) -> np.ndarray:
        i0 = np.asarray(i0_vec, dtype=np.float64)
        i1 = np.asarray(i1_vec, dtype=np.float64)
        F0 = float(np.dot(N, i0))
        F1 = float(np.dot(N, i1))
        _, dgamma = gamma_and_deriv(F0, F1)
        return half_I + dgamma * vNT

    return (
        phi_c_fn,
        dphi_c_fn,
        u_c_fn,
        gamma_and_deriv,
        phi_fn,
        dphi_fn,
        u_fn,
        i_bar_fn,
        di_bar_di1_fn,
    )


def _foucault_lamination_conductance(
    sigma: float,
    thickness_m: float,
    area_m2: float,
    n_turns: float,
    length_m: float,
) -> float:
    """
    Foucault (1855) thin-lamination eddy-current equivalent conductance referred to an N-turn winding:
        G_eddy = sigma * d^2 * l_c / (12 * N^2 * A_c)  [S = Ohm^-1],
    so that tau_eddy = L_m * G_eddy = (mu * N^2 * A_c / l_c) * (sigma * d^2 * l_c / (12 * N^2 * A_c))
                     = mu * sigma * d^2 / 12 [s] is strictly geometry-invariant.
    """
    if sigma < 0.0 or thickness_m <= 0.0 or area_m2 <= 0.0 or n_turns == 0.0 or length_m <= 0.0:
        raise ValueError(
            "foucault_conductance requires sigma >= 0, thickness_m > 0, area_m2 > 0, n_turns != 0, length_m > 0."
        )
    return float(sigma * (thickness_m ** 2) * length_m / (12.0 * (n_turns ** 2) * area_m2))


def _bertotti_excess_current_and_deriv(v: float, g_exc: float, v_exc_ref: float) -> Tuple[float, float]:
    """
    Regularized Bertotti (1988) statistical active-correlation-region domain-wall excess loss law:
        i_exc(v)  = g_exc * v / (v_ref^2 + v^2)^0.25
        di_exc(v) = g_exc * (v_ref^2 + 0.5 * v^2) / (v_ref^2 + v^2)^1.25 > 0.
    Evaluated via overflow-safe hypot(v_ref, v) with zero subtraction.
    """
    if g_exc == 0.0:
        return 0.0, 0.0
    r = math.hypot(v_exc_ref, v)
    sqrt_r = math.sqrt(r)
    r2 = r * r
    i_exc = g_exc * v / sqrt_r
    di_exc = g_exc * (0.5 * (v_exc_ref * v_exc_ref + r2)) / (r2 * sqrt_r)
    return i_exc, di_exc


@dataclass(frozen=True)
class SaturatingTransformer:
    """
    Mutually coupled multi-winding saturating ferromagnetic transformer sharing a magnetic core:
      - Total Ampère MMF:          F(i) = sum_{w=1}^W N_w i_w
      - Single-turn core flux:     phi_c(F) = P_inf * F + phi_sat * f(F / F_sat),   P_inf > 0
      - Winding flux linkage:      Phi_w(i) = L_{l,w} i_w + N_w phi_c(F),           L_{l,w} > 0
      - Stored magnetic energy:    U_tx(i) = 0.5 * sum_w L_{l,w} i_w^2 + U_c(F)
      - Coupled path-average:      i_bar(i_0, i_1) = 0.5*(i_0 + i_1) + gamma(F_0, F_1) * (N / L_l).
    """
    name: str
    windings: Tuple[TransformerWinding, ...]
    p_inf: float
    phi_sat: float
    f_sat: float
    phi_c_fn: Callable[[float], float]
    dphi_c_fn: Callable[[float], float]
    u_c_fn: Callable[[float], float]
    gamma_and_deriv_fn: Callable[[float, float], Tuple[float, float]]
    phi_fn: Callable[[Sequence[float]], np.ndarray]
    dphi_fn: Callable[[Sequence[float]], np.ndarray]
    u_fn: Callable[[Sequence[float]], float]
    i_bar_fn: Callable[[Sequence[float], Sequence[float]], np.ndarray]
    di_bar_di1_fn: Callable[[Sequence[float], Sequence[float]], np.ndarray]
    core_mode: str = "tanh"
    g_eddy: float = 0.0
    g_exc: float = 0.0
    v_exc_ref: float = 0.05

    @staticmethod
    def foucault_conductance(
        sigma: float,
        thickness_m: float,
        area_m2: float,
        n_turns: float,
        length_m: float,
    ) -> float:
        return _foucault_lamination_conductance(sigma, thickness_m, area_m2, n_turns, length_m)

    def eddy_current(self, v: float) -> float:
        return self.g_eddy * float(v)

    def excess_current(self, v: float) -> float:
        return _bertotti_excess_current_and_deriv(float(v), self.g_exc, self.v_exc_ref)[0]

    def excess_conductance(self, v: float) -> float:
        return _bertotti_excess_current_and_deriv(float(v), self.g_exc, self.v_exc_ref)[1]

    def core_loss_current(self, v: float) -> float:
        vf = float(v)
        return self.g_eddy * vf + _bertotti_excess_current_and_deriv(vf, self.g_exc, self.v_exc_ref)[0]

    def core_loss_conductance(self, v: float) -> float:
        return self.g_eddy + _bertotti_excess_current_and_deriv(float(v), self.g_exc, self.v_exc_ref)[1]

    def core_loss_current_and_conductance(self, v: float) -> Tuple[float, float]:
        vf = float(v)
        i_ex, g_ex = _bertotti_excess_current_and_deriv(vf, self.g_exc, self.v_exc_ref)
        return self.g_eddy * vf + i_ex, self.g_eddy + g_ex

    @property
    def num_windings(self) -> int:
        return len(self.windings)

    @property
    def turns_vec(self) -> np.ndarray:
        return np.array([w.turns for w in self.windings], dtype=np.float64)

    @property
    def l_leak_vec(self) -> np.ndarray:
        return np.array([w.l_leak for w in self.windings], dtype=np.float64)

    @property
    def i0_vec(self) -> np.ndarray:
        return np.array([w.i0 for w in self.windings], dtype=np.float64)

    def mmf(self, i_vec: Sequence[float]) -> float:
        return float(np.dot(self.turns_vec, np.asarray(i_vec, dtype=np.float64)))

    def gamma_fn(self, F0: float, F1: float) -> float:
        return self.gamma_and_deriv_fn(float(F0), float(F1))[0]

    def dgamma_dF1_fn(self, F0: float, F1: float) -> float:
        return self.gamma_and_deriv_fn(float(F0), float(F1))[1]

    def inductance_matrix(self, i_vec: Sequence[float]) -> np.ndarray:
        return self.dphi_fn(i_vec)

    @classmethod
    def _build(
        cls,
        mode: str,
        name: str,
        u1: Optional[Union[int, Sequence[Union[TransformerWinding, Sequence[float]]]]] = None,
        v1: Optional[int] = None,
        u2: Optional[int] = None,
        v2: Optional[int] = None,
        N1: Optional[float] = None,
        N2: Optional[float] = None,
        L_leak1: Optional[float] = None,
        L_leak2: Optional[float] = None,
        p_inf: Optional[float] = None,
        phi_sat: Optional[float] = None,
        f_sat: Optional[float] = None,
        i0_1: float = 0.0,
        i0_2: float = 0.0,
        *,
        windings: Optional[Sequence[Union[TransformerWinding, Sequence[float]]]] = None,
        P_inf: Optional[float] = None,
        F_sat: Optional[float] = None,
        g_eddy: float = 0.0,
        g_exc: float = 0.0,
        v_exc_ref: float = 0.05,
    ) -> "SaturatingTransformer":
        p_inf_val = P_inf if P_inf is not None else p_inf
        f_sat_val = F_sat if F_sat is not None else f_sat
        if p_inf_val is None or phi_sat is None or f_sat_val is None:
            raise ValueError(
                f"SaturatingTransformer '{name}' requires p_inf (or P_inf), phi_sat, and f_sat (or F_sat)."
            )
        p_f, ps_f, fs_f = float(p_inf_val), float(phi_sat), float(f_sat_val)
        ge_f, gx_f, vr_f = float(g_eddy), float(g_exc), float(v_exc_ref)
        if p_f <= 0.0 or ps_f < 0.0 or fs_f <= 0.0:
            raise ValueError(
                f"SaturatingTransformer '{name}' requires P_inf > 0, phi_sat >= 0, and F_sat > 0."
            )
        if ge_f < 0.0 or gx_f < 0.0 or vr_f <= 0.0:
            raise ValueError(
                f"SaturatingTransformer '{name}' requires g_eddy >= 0, g_exc >= 0, and v_exc_ref > 0."
            )
        w_tuple = _parse_transformer_windings(
            name, u1, v1, u2, v2, N1, N2, L_leak1, L_leak2, i0_1, i0_2, windings
        )
        turns_v = np.array([w.turns for w in w_tuple], dtype=np.float64)
        l_leak_v = np.array([w.l_leak for w in w_tuple], dtype=np.float64)
        (
            phi_c_f,
            dphi_c_f,
            u_c_f,
            gam_f,
            phi_f,
            dphi_f,
            u_f,
            ibar_f,
            dibar_f,
        ) = _build_saturating_transformer_kernels(turns_v, l_leak_v, p_f, ps_f, fs_f, mode)
        return cls(
            name=name,
            windings=w_tuple,
            p_inf=p_f,
            phi_sat=ps_f,
            f_sat=fs_f,
            phi_c_fn=phi_c_f,
            dphi_c_fn=dphi_c_f,
            u_c_fn=u_c_f,
            gamma_and_deriv_fn=gam_f,
            phi_fn=phi_f,
            dphi_fn=dphi_f,
            u_fn=u_f,
            i_bar_fn=ibar_f,
            di_bar_di1_fn=dibar_f,
            core_mode=mode,
            g_eddy=ge_f,
            g_exc=gx_f,
            v_exc_ref=vr_f,
        )

    @classmethod
    def tanh_core(
        cls,
        name: str,
        u1: Optional[Union[int, Sequence[Union[TransformerWinding, Sequence[float]]]]] = None,
        v1: Optional[int] = None,
        u2: Optional[int] = None,
        v2: Optional[int] = None,
        N1: Optional[float] = None,
        N2: Optional[float] = None,
        L_leak1: Optional[float] = None,
        L_leak2: Optional[float] = None,
        p_inf: Optional[float] = None,
        phi_sat: Optional[float] = None,
        f_sat: Optional[float] = None,
        i0_1: float = 0.0,
        i0_2: float = 0.0,
        *,
        windings: Optional[Sequence[Union[TransformerWinding, Sequence[float]]]] = None,
        P_inf: Optional[float] = None,
        F_sat: Optional[float] = None,
        g_eddy: float = 0.0,
        g_exc: float = 0.0,
        v_exc_ref: float = 0.05,
    ) -> "SaturatingTransformer":
        return cls._build(
            "tanh",
            name,
            u1,
            v1,
            u2,
            v2,
            N1,
            N2,
            L_leak1,
            L_leak2,
            p_inf,
            phi_sat,
            f_sat,
            i0_1,
            i0_2,
            windings=windings,
            P_inf=P_inf,
            F_sat=F_sat,
            g_eddy=g_eddy,
            g_exc=g_exc,
            v_exc_ref=v_exc_ref,
        )

    @classmethod
    def langevin_core(
        cls,
        name: str,
        u1: Optional[Union[int, Sequence[Union[TransformerWinding, Sequence[float]]]]] = None,
        v1: Optional[int] = None,
        u2: Optional[int] = None,
        v2: Optional[int] = None,
        N1: Optional[float] = None,
        N2: Optional[float] = None,
        L_leak1: Optional[float] = None,
        L_leak2: Optional[float] = None,
        p_inf: Optional[float] = None,
        phi_sat: Optional[float] = None,
        f_sat: Optional[float] = None,
        i0_1: float = 0.0,
        i0_2: float = 0.0,
        *,
        windings: Optional[Sequence[Union[TransformerWinding, Sequence[float]]]] = None,
        P_inf: Optional[float] = None,
        F_sat: Optional[float] = None,
        g_eddy: float = 0.0,
        g_exc: float = 0.0,
        v_exc_ref: float = 0.05,
    ) -> "SaturatingTransformer":
        return cls._build(
            "langevin",
            name,
            u1,
            v1,
            u2,
            v2,
            N1,
            N2,
            L_leak1,
            L_leak2,
            p_inf,
            phi_sat,
            f_sat,
            i0_1,
            i0_2,
            windings=windings,
            P_inf=P_inf,
            F_sat=F_sat,
            g_eddy=g_eddy,
            g_exc=g_exc,
            v_exc_ref=v_exc_ref,
        )


def _build_hysteretic_inductor_kernels(
    l_inf: float,
    phi_an: float,
    i_sat: float,
    l_p_vec: np.ndarray,
    i_c_vec: np.ndarray,
    mode: str,
) -> Tuple[
    Callable[[float], float],
    Callable[[float], float],
    Callable[[float], float],
    Callable[[float, np.ndarray], np.ndarray],
    Callable[[float, np.ndarray], float],
    Callable[[float, np.ndarray], float],
    Callable[[float, np.ndarray], float],
    Callable[[float, float, np.ndarray], float],
    Callable[[float, float, np.ndarray], float],
    Callable[[float, float, np.ndarray], float],
]:
    """
    Builds exact rate-independent Maxwell-slip / Prandtl-Ishlinskii Barkhausen play-operator kernels:
      - Phi_rev(i) = L_inf * i + Phi_an * f(i / I_sat),   L_inf > 0
      - z_1[k]     = clip(z_0[k], i_1 - I_c[k], i_1 + I_c[k])
      - Phi(i, z)  = Phi_rev(i) + sum_k L_p[k] * z[k]
      - U(i, z)    = U_rev(i) + 0.5 * sum_k L_p[k] * z[k]^2
      - Delta Q_hyst = sum_k L_p[k] * I_c[k] * |z_1[k] - z_0[k]| >= 0
      - i_bar(i_0, i_1, z_0) = (Delta U + Delta Q_hyst) / Delta Phi.
    """
    core_val, core_u, core_derivs = _build_dimensionless_dipole_primitives(mode)
    lp = np.asarray(l_p_vec, dtype=np.float64)
    ic = np.asarray(i_c_vec, dtype=np.float64)

    inv_is = 1.0 / i_sat
    inv_is2 = inv_is * inv_is
    inv_is3 = inv_is2 * inv_is
    inv_is4 = inv_is2 * inv_is2
    inv_is5 = inv_is4 * inv_is
    e_an = phi_an * i_sat
    sing_tol = 1.0e-4 * i_sat

    def phi_rev_fn(i: float) -> float:
        return l_inf * i + phi_an * core_val(i * inv_is)

    def dphi_rev_fn(i: float) -> float:
        s1, _, _, _, _ = core_derivs(i * inv_is)
        return l_inf + phi_an * inv_is * s1

    def u_rev_fn(i: float) -> float:
        return 0.5 * l_inf * (i * i) + e_an * core_u(i * inv_is)

    def _rev_taylor(i0: float, i1: float) -> Tuple[float, float, float, float]:
        """Returns (P_rev_secant, i_bar_rev, (i1 - i_bar_rev)/delta, di_bar_rev_di1) via 5th-order midpoint Taylor."""
        delta = i1 - i0
        im = 0.5 * (i0 + i1)
        s1, s2, s3, s4, s5 = core_derivs(im * inv_is)
        p1 = l_inf + phi_an * inv_is * s1
        p2 = phi_an * inv_is2 * s2
        p3 = phi_an * inv_is3 * s3
        p4 = phi_an * inv_is4 * s4
        p5 = phi_an * inv_is5 * s5

        ip1 = 1.0 / p1
        ip1_2 = ip1 * ip1
        ip1_3 = ip1_2 * ip1
        A = p2 * ip1
        B = (p4 / 480.0) * ip1 - (p2 * p3 / 288.0) * ip1_2
        dA = p3 * ip1 - A * A
        dB = (
            (p5 / 480.0) * ip1
            - (p2 * p4 / 180.0 + (p3 * p3) / 288.0) * ip1_2
            + (p2 * p2 * p3 / 144.0) * ip1_3
        )
        d2 = delta * delta
        d3 = d2 * delta
        d4 = d2 * d2
        P_rev = p1 + (p3 / 24.0) * d2 + (p5 / 1920.0) * d4
        ibar_rev = im + (d2 / 12.0) * A + d4 * B
        tail_rev = 0.5 - (delta / 12.0) * A - d3 * B
        dib_rev = 0.5 + (delta / 6.0) * A + (d2 / 24.0) * dA + 4.0 * d3 * B + 0.5 * d4 * dB
        return P_rev, ibar_rev, tail_rev, dib_rev

    def play_update_fn(i1: float, z0: np.ndarray) -> np.ndarray:
        z0_arr = np.asarray(z0, dtype=np.float64)
        return np.clip(z0_arr, i1 - ic, i1 + ic)

    def _slip_mask(i0: float, i1: float, z0_arr: np.ndarray) -> np.ndarray:
        diff = i1 - z0_arr
        adiff = np.abs(diff)
        outward = (i1 - i0) * diff > 0.0
        return np.where((adiff > ic) | ((adiff == ic) & outward), 1.0, 0.0)

    def phi_state_fn(i: float, z: np.ndarray) -> float:
        return phi_rev_fn(i) + float(np.dot(lp, np.asarray(z, dtype=np.float64)))

    def phi_step_fn(i1: float, z0: np.ndarray) -> float:
        z1 = play_update_fn(i1, z0)
        return phi_rev_fn(i1) + float(np.dot(lp, z1))

    def u_fn(i: float, z: np.ndarray) -> float:
        z_arr = np.asarray(z, dtype=np.float64)
        return u_rev_fn(i) + 0.5 * float(np.dot(lp, z_arr * z_arr))

    def dphi_di1_fn(i0: float, i1: float, z0: np.ndarray) -> float:
        z0_arr = np.asarray(z0, dtype=np.float64)
        sigma = _slip_mask(i0, i1, z0_arr)
        return dphi_rev_fn(i1) + float(np.dot(lp, sigma))

    def i_bar_fn(i0: float, i1: float, z0: np.ndarray) -> float:
        delta = i1 - i0
        if delta == 0.0:
            return float(i0)
        z0_arr = np.asarray(z0, dtype=np.float64)
        z1 = np.clip(z0_arr, i1 - ic, i1 + ic)
        dz = z1 - z0_arr
        if abs(delta) <= sing_tol:
            P_rev, ibar_rev, _, _ = _rev_taylor(i0, i1)
            theta = dz / delta
            w_p = lp * theta
            ibar_p = 0.5 * (z0_arr + z1) + np.where(dz >= 0.0, ic, -ic)
            den_c = P_rev + float(np.sum(w_p))
            num_c = P_rev * ibar_rev + float(np.dot(w_p, ibar_p))
            return num_c / den_c

        du_rev = 0.5 * l_inf * delta * (i1 + i0) + e_an * (core_u(i1 * inv_is) - core_u(i0 * inv_is))
        dw_pin = float(np.sum(lp * (0.5 * dz * (z1 + z0_arr) + ic * np.abs(dz))))
        dphi_rev = phi_rev_fn(i1) - phi_rev_fn(i0)
        dphi_pin = float(np.dot(lp, dz))
        return (du_rev + dw_pin) / (dphi_rev + dphi_pin)

    def di_bar_di1_fn(i0: float, i1: float, z0: np.ndarray) -> float:
        delta = i1 - i0
        if delta == 0.0:
            return 0.5
        z0_arr = np.asarray(z0, dtype=np.float64)
        z1 = np.clip(z0_arr, i1 - ic, i1 + ic)
        dz = z1 - z0_arr
        sigma = _slip_mask(i0, i1, z0_arr)
        dphi1 = dphi_rev_fn(i1) + float(np.dot(lp, sigma))
        if abs(delta) <= sing_tol:
            if not np.any(dz != 0.0) and not np.any(sigma != 0.0):
                return _rev_taylor(i0, i1)[3]
            P_rev, _, tail_rev, _ = _rev_taylor(i0, i1)
            theta = dz / delta
            D_c = P_rev + float(np.dot(lp, theta))
            num_tail = P_rev * tail_rev + 0.5 * float(np.dot(lp, theta * theta))
            return dphi1 * num_tail / (D_c * D_c)

        ibar = i_bar_fn(i0, i1, z0_arr)
        dphi = (phi_rev_fn(i1) - phi_rev_fn(i0)) + float(np.dot(lp, dz))
        return dphi1 * (i1 - ibar) / dphi

    return (
        phi_rev_fn,
        dphi_rev_fn,
        u_rev_fn,
        play_update_fn,
        phi_state_fn,
        phi_step_fn,
        u_fn,
        dphi_di1_fn,
        i_bar_fn,
        di_bar_di1_fn,
    )


@dataclass(frozen=True)
class HystereticInductor:
    """
    Multi-domain Maxwell-slip / Prandtl-Ishlinskii dry-friction Barkhausen hysteretic inductor:
      - Reversible anhysteretic core: Phi_rev(i) = L_inf * i + Phi_an * f(i / I_sat),   L_inf > 0
      - K dry-friction play domains:  z_{1,k} = clip(z_{0,k}, i_1 - I_{c,k}, i_1 + I_{c,k})
      - Total flux linkage:           Phi(i, z) = Phi_rev(i) + sum_{k=1}^K L_{p,k} z_k
      - Stored Helmholtz free energy: U(i, z) = U_rev(i) + 0.5 * sum_{k=1}^K L_{p,k} z_k^2
      - Barkhausen step dissipation:  Delta Q_hyst = sum_{k=1}^K L_{p,k} I_{c,k} |z_{1,k} - z_{0,k}| >= 0.
    """
    name: str
    n_pos: int
    n_neg: int
    l_inf: float
    phi_an: float
    i_sat: float
    l_p: Tuple[float, ...]
    i_c: Tuple[float, ...]
    z0: Tuple[float, ...]
    phi_rev_fn: Callable[[float], float]
    dphi_rev_fn: Callable[[float], float]
    u_rev_fn: Callable[[float], float]
    play_update_fn: Callable[[float, np.ndarray], np.ndarray]
    phi_state_fn: Callable[[float, np.ndarray], float]
    phi_step_fn: Callable[[float, np.ndarray], float]
    u_fn: Callable[[float, np.ndarray], float]
    dphi_di1_fn: Callable[[float, float, np.ndarray], float]
    i_bar_fn: Callable[[float, float, np.ndarray], float]
    di_bar_di1_fn: Callable[[float, float, np.ndarray], float]
    i0: float = 0.0
    core_mode: str = "tanh"
    g_eddy: float = 0.0
    g_exc: float = 0.0
    v_exc_ref: float = 0.05

    @staticmethod
    def foucault_conductance(
        sigma: float,
        thickness_m: float,
        area_m2: float,
        n_turns: float,
        length_m: float,
    ) -> float:
        return _foucault_lamination_conductance(sigma, thickness_m, area_m2, n_turns, length_m)

    def eddy_current(self, v: float) -> float:
        return self.g_eddy * float(v)

    def excess_current(self, v: float) -> float:
        return _bertotti_excess_current_and_deriv(float(v), self.g_exc, self.v_exc_ref)[0]

    def excess_conductance(self, v: float) -> float:
        return _bertotti_excess_current_and_deriv(float(v), self.g_exc, self.v_exc_ref)[1]

    def core_loss_current(self, v: float) -> float:
        vf = float(v)
        return self.g_eddy * vf + _bertotti_excess_current_and_deriv(vf, self.g_exc, self.v_exc_ref)[0]

    def core_loss_conductance(self, v: float) -> float:
        return self.g_eddy + _bertotti_excess_current_and_deriv(float(v), self.g_exc, self.v_exc_ref)[1]

    def core_loss_current_and_conductance(self, v: float) -> Tuple[float, float]:
        vf = float(v)
        i_ex, g_ex = _bertotti_excess_current_and_deriv(vf, self.g_exc, self.v_exc_ref)
        return self.g_eddy * vf + i_ex, self.g_eddy + g_ex

    @property
    def num_domains(self) -> int:
        return len(self.l_p)

    @property
    def l_p_vec(self) -> np.ndarray:
        return np.array(self.l_p, dtype=np.float64)

    @property
    def i_c_vec(self) -> np.ndarray:
        return np.array(self.i_c, dtype=np.float64)

    @property
    def z0_vec(self) -> np.ndarray:
        return np.array(self.z0, dtype=np.float64)

    def play_update(self, i1: float, z0: Sequence[float]) -> np.ndarray:
        return self.play_update_fn(float(i1), np.asarray(z0, dtype=np.float64))

    def step_barkhausen_heat(self, z0: Sequence[float], z1: Sequence[float]) -> float:
        dz = np.abs(np.asarray(z1, dtype=np.float64) - np.asarray(z0, dtype=np.float64))
        return float(np.sum(self.l_p_vec * self.i_c_vec * dz))

    @classmethod
    def _build(
        cls,
        mode: str,
        name: str,
        n_pos: int,
        n_neg: int,
        l_inf: float,
        phi_an: float,
        i_sat: float,
        l_p: Optional[Sequence[float]] = None,
        i_c: Optional[Sequence[float]] = None,
        i0: float = 0.0,
        z0: Optional[Sequence[float]] = None,
        *,
        domains: Optional[Sequence[Tuple[float, float]]] = None,
        g_eddy: float = 0.0,
        g_exc: float = 0.0,
        v_exc_ref: float = 0.05,
    ) -> "HystereticInductor":
        if domains is not None:
            if l_p is not None or i_c is not None:
                raise ValueError(f"HystereticInductor '{name}': specify either (l_p, i_c) or domains=[...], not both.")
            l_p = [d[0] for d in domains]
            i_c = [d[1] for d in domains]
        if l_p is None or i_c is None:
            raise ValueError(f"HystereticInductor '{name}' requires (l_p, i_c) or domains=[(L_pk, I_ck), ...].")

        l_inf_f, phi_an_f, i_sat_f, i0_f = float(l_inf), float(phi_an), float(i_sat), float(i0)
        ge_f, gx_f, vr_f = float(g_eddy), float(g_exc), float(v_exc_ref)
        if l_inf_f <= 0.0 or phi_an_f < 0.0 or i_sat_f <= 0.0:
            raise ValueError(f"HystereticInductor '{name}' requires l_inf > 0, phi_an >= 0, and i_sat > 0.")
        if ge_f < 0.0 or gx_f < 0.0 or vr_f <= 0.0:
            raise ValueError(
                f"HystereticInductor '{name}' requires g_eddy >= 0, g_exc >= 0, and v_exc_ref > 0."
            )

        lp_arr = np.asarray(list(l_p), dtype=np.float64)
        ic_arr = np.asarray(list(i_c), dtype=np.float64)
        if lp_arr.ndim != 1 or ic_arr.ndim != 1 or lp_arr.size == 0 or lp_arr.size != ic_arr.size:
            raise ValueError(f"HystereticInductor '{name}' requires non-empty 1D l_p and i_c of equal length K >= 1.")
        if np.any(lp_arr <= 0.0) or np.any(ic_arr <= 0.0):
            raise ValueError(f"HystereticInductor '{name}' requires L_p[k] > 0 and I_c[k] > 0 for all domains.")

        K = lp_arr.size
        if z0 is None:
            z0_raw = np.zeros(K, dtype=np.float64)
        else:
            z0_raw = np.asarray(list(z0), dtype=np.float64)
            if z0_raw.shape != (K,):
                raise ValueError(f"HystereticInductor '{name}' z0 must have length K={K}.")
        # Clamp initial pinned coordinates to admissible deadband |i0 - z0[k]| <= I_c[k]
        z0_clamped = np.clip(z0_raw, i0_f - ic_arr, i0_f + ic_arr)

        (
            phi_rev_f,
            dphi_rev_f,
            u_rev_f,
            play_f,
            phi_state_f,
            phi_step_f,
            u_f,
            dphi_di1_f,
            ibar_f,
            dibar_di1_f,
        ) = _build_hysteretic_inductor_kernels(l_inf_f, phi_an_f, i_sat_f, lp_arr, ic_arr, mode)

        return cls(
            name=name,
            n_pos=int(n_pos),
            n_neg=int(n_neg),
            l_inf=l_inf_f,
            phi_an=phi_an_f,
            i_sat=i_sat_f,
            l_p=tuple(float(v) for v in lp_arr),
            i_c=tuple(float(v) for v in ic_arr),
            z0=tuple(float(v) for v in z0_clamped),
            phi_rev_fn=phi_rev_f,
            dphi_rev_fn=dphi_rev_f,
            u_rev_fn=u_rev_f,
            play_update_fn=play_f,
            phi_state_fn=phi_state_f,
            phi_step_fn=phi_step_f,
            u_fn=u_f,
            dphi_di1_fn=dphi_di1_f,
            i_bar_fn=ibar_f,
            di_bar_di1_fn=dibar_di1_f,
            i0=i0_f,
            core_mode=mode,
            g_eddy=ge_f,
            g_exc=gx_f,
            v_exc_ref=vr_f,
        )

    @classmethod
    def tanh_barkhausen(
        cls,
        name: str,
        n_pos: int,
        n_neg: int,
        l_inf: float,
        phi_an: float,
        i_sat: float,
        l_p: Optional[Sequence[float]] = None,
        i_c: Optional[Sequence[float]] = None,
        i0: float = 0.0,
        z0: Optional[Sequence[float]] = None,
        *,
        domains: Optional[Sequence[Tuple[float, float]]] = None,
        g_eddy: float = 0.0,
        g_exc: float = 0.0,
        v_exc_ref: float = 0.05,
    ) -> "HystereticInductor":
        return cls._build(
            "tanh",
            name,
            n_pos,
            n_neg,
            l_inf,
            phi_an,
            i_sat,
            l_p,
            i_c,
            i0=i0,
            z0=z0,
            domains=domains,
            g_eddy=g_eddy,
            g_exc=g_exc,
            v_exc_ref=v_exc_ref,
        )

    @classmethod
    def langevin_barkhausen(
        cls,
        name: str,
        n_pos: int,
        n_neg: int,
        l_inf: float,
        phi_an: float,
        i_sat: float,
        l_p: Optional[Sequence[float]] = None,
        i_c: Optional[Sequence[float]] = None,
        i0: float = 0.0,
        z0: Optional[Sequence[float]] = None,
        *,
        domains: Optional[Sequence[Tuple[float, float]]] = None,
        g_eddy: float = 0.0,
        g_exc: float = 0.0,
        v_exc_ref: float = 0.05,
    ) -> "HystereticInductor":
        return cls._build(
            "langevin",
            name,
            n_pos,
            n_neg,
            l_inf,
            phi_an,
            i_sat,
            l_p,
            i_c,
            i0=i0,
            z0=z0,
            domains=domains,
            g_eddy=g_eddy,
            g_exc=g_exc,
            v_exc_ref=v_exc_ref,
        )


def spice_pnjlim(v_new: float, v_old: float, v_te: float, v_crit: float) -> float:
    """SPICE3f5 p-n junction logarithmic voltage-step limiter."""
    if v_new > v_crit and abs(v_new - v_old) > 2.0 * v_te:
        if v_old > 0.0:
            arg = 1.0 + (v_new - v_old) / v_te
            return (v_old + v_te * math.log(arg)) if arg > 0.0 else v_crit
        if v_new > math.e * v_te:
            return v_te * math.log(v_new / v_te)
        return v_old + v_te * math.log(1.0 + (v_new - v_old) / v_te)
    return v_new


@dataclass(frozen=True)
class ShockleyDiode:
    """Nernst-Planck / Einstein-Smoluchowski drift-diffusion p-n junction (Shockley 1949)."""
    name: str
    n_pos: int
    n_neg: int
    i_sat: float = 1e-12
    n_ideality: float = 1.0
    v_thermal: float = V_THERMAL_300K

    def __post_init__(self) -> None:
        if self.i_sat <= 0.0 or self.n_ideality <= 0.0 or self.v_thermal <= 0.0:
            raise ValueError(f"ShockleyDiode '{self.name}' requires i_sat, n_ideality, v_thermal > 0.")

    @property
    def v_te(self) -> float:
        return self.n_ideality * self.v_thermal

    @property
    def v_crit(self) -> float:
        vte = self.v_te
        return vte * math.log(vte / (math.sqrt(2.0) * self.i_sat))

    def current(self, v: float) -> float:
        x = v / self.v_te
        if x <= 500.0:
            return self.i_sat * math.expm1(x)
        e500 = math.exp(500.0)
        return self.i_sat * (e500 * (1.0 + (x - 500.0)) - 1.0)

    def conductance(self, v: float) -> float:
        x = min(500.0, v / self.v_te)
        return (self.i_sat / self.v_te) * math.exp(x)


@dataclass(frozen=True)
class Inductor:
    name: str
    n_pos: int
    n_neg: int
    inductance: float
    i0: float = 0.0


@dataclass(frozen=True)
class Resistor:
    name: str
    n_pos: int
    n_neg: int
    resistance: float
    is_radiation: bool = False


@dataclass(frozen=True)
class TimeVaryingConductance:
    """Physical switch / modulated conductor G(t) in [G_off, G_on] with 0 < G_off <= G_on."""
    name: str
    n_pos: int
    n_neg: int
    g_fn: Callable[[float], float]


@dataclass(frozen=True)
class VoltageSource:
    name: str
    n_pos: int
    n_neg: int
    waveform: Callable[[float], float]


@dataclass(frozen=True)
class CurrentSource:
    name: str
    n_pos: int
    n_neg: int
    waveform: Callable[[float], float]



@dataclass(frozen=True)
class SurfacePotentialMOSFET:
    """
    3-Terminal all-region symmetric sheet-drift / EKV surface-potential MOSFET:
      - Smooth cancellation-free overdrive potential (a = 2 * v_soft > 0, w = u - v_th):
            psi(w) = 0.5 * (w + sqrt(w^2 + a^2))                for w >= 0
                   = 0.5 * a^2 / (sqrt(w^2 + a^2) - w)          for w < 0
      - Forward/reverse channel sheet-drift current functional:
            F_ch(u) = 0.5 * kp * psi(u - v_th)^2,   F_ch'(u) = kp * psi(w)^2 / sqrt(w^2 + a^2) > 0
      - Drain-to-source current (insulated gate i_G = 0, i_D = +i_DS, i_S = -i_DS):
            i_DS(v_G, v_D, v_S) = F_ch(v_G - v_S) - F_ch(v_G - v_D)
      - Strict passivity of channel dissipation:
            P_mos = v_G i_G + v_D i_D + v_S i_S = (v_D - v_S) * i_DS >= 0.
    """
    name: str
    gate: int
    drain: int
    source: int
    kp: float = 2e-2
    v_th: float = 1.2
    v_soft: float = 0.08

    def __post_init__(self) -> None:
        if self.kp <= 0.0 or self.v_soft <= 0.0:
            raise ValueError(f"SurfacePotentialMOSFET '{self.name}' requires kp > 0 and v_soft > 0.")

    @property
    def n_pos(self) -> int:
        return self.drain

    @property
    def n_neg(self) -> int:
        return self.source

    def overdrive_psi(self, u: float) -> Tuple[float, float]:
        """Returns (psi(u - v_th), r = sqrt((u - v_th)^2 + (2 * v_soft)^2)) with zero cancellation."""
        w = float(u) - self.v_th
        a = 2.0 * self.v_soft
        r = math.hypot(w, a)
        if w >= 0.0:
            psi = 0.5 * (w + r)
        else:
            psi = (0.5 * a * a) / (r - w)
        return psi, r

    def f_ch(self, u: float) -> float:
        psi, _ = self.overdrive_psi(u)
        return 0.5 * self.kp * psi * psi

    def g_ch(self, u: float) -> float:
        psi, r = self.overdrive_psi(u)
        return (self.kp * psi * psi) / r

    def f_and_g_ch(self, u: float) -> Tuple[float, float]:
        psi, r = self.overdrive_psi(u)
        kp_psi2 = self.kp * psi * psi
        return 0.5 * kp_psi2, kp_psi2 / r

    def channel_current(self, v_g: float, v_d: float, v_s: float) -> float:
        return self.f_ch(float(v_g) - float(v_s)) - self.f_ch(float(v_g) - float(v_d))

    def jacobian_3x3(self, v_g: float, v_d: float, v_s: float) -> np.ndarray:
        """Exact 3x3 terminal Jacobian d[i_G, i_D, i_S] / d[v_G, v_D, v_S]."""
        g_s = self.g_ch(float(v_g) - float(v_s))
        g_d = self.g_ch(float(v_g) - float(v_d))
        gm_diff = g_s - g_d
        return np.array(
            [
                [0.0, 0.0, 0.0],
                [gm_diff, g_d, -g_s],
                [-gm_diff, -g_d, g_s],
            ],
            dtype=np.float64,
        )


@dataclass(frozen=True)
class IonDriftMemristor:
    """
    Chua (1971) / Strukov-Snider-Stewart-Williams (2008) charge-controlled ion-drift memristor:
      - Vacancy-drift state charge:   dq_M / dt = i_M,   q_M(0) = q0
      - Smooth bounded memristance:   M(q) = R_mid - R_half * tanh(q / q_sat) in [r_on, r_off]
      - Chua flux-charge primitive:   Phi_M(q) = int_0^q M(s) ds,   Phi_M'(q) = M(q) >= r_on > 0
      - Discrete-gradient MNA law:    i_M_bar = (q_1 - q_0) / dt,
                                      (Phi_M(q_1) - Phi_M(q_0)) / dt - v_bar = 0
                                      => v_bar = R_bar_M(q_0, q_1) * i_M_bar,
                                      => v_bar * i_M_bar * dt = R_bar_M * i_M_bar^2 * dt >= 0.
    """
    name: str
    n_pos: int
    n_neg: int
    r_on: float = 100.0
    r_off: float = 16000.0
    q_sat: float = 5e-5
    q0: float = 0.0

    def __post_init__(self) -> None:
        if self.r_on <= 0.0 or self.r_off < self.r_on or self.q_sat <= 0.0:
            raise ValueError(
                f"IonDriftMemristor '{self.name}' requires 0 < r_on <= r_off and q_sat > 0."
            )

    @property
    def r_mid(self) -> float:
        return 0.5 * (self.r_on + self.r_off)

    @property
    def r_half(self) -> float:
        return 0.5 * (self.r_off - self.r_on)

    def memristance(self, q: float) -> float:
        """Subtraction-free evaluation of M(q) in [r_on, r_off]."""
        x = float(q) / self.q_sat
        dr = self.r_off - self.r_on
        if dr == 0.0:
            return self.r_on
        if x >= 0.0:
            if x > 350.0:
                return self.r_on
            e = math.exp(-2.0 * x)
            return self.r_on + (dr * e) / (1.0 + e)
        if x < -350.0:
            return self.r_off
        e = math.exp(2.0 * x)
        return self.r_off - (dr * e) / (1.0 + e)

    def dmemristance_dq(self, q: float) -> float:
        ax = abs(float(q) / self.q_sat)
        if ax > 350.0:
            return 0.0
        e = math.exp(-ax)
        sech = (2.0 * e) / (1.0 + e * e)
        return -(self.r_half / self.q_sat) * (sech * sech)

    def flux_fn(self, q: float) -> float:
        """Overflow-safe, cancellation-free Chua flux integral Phi_M(q) = int_0^q M(s) ds."""
        qf = float(q)
        x = qf / self.q_sat
        ax = abs(x)
        if ax <= 0.5:
            sh = math.sinh(ax)
            lncosh = 0.5 * math.log1p(sh * sh)
            return self.r_mid * qf - self.r_half * self.q_sat * lncosh
        tail = 0.0 if ax > 350.0 else math.log1p(math.exp(-2.0 * ax))
        if qf >= 0.0:
            return self.r_on * qf + self.r_half * self.q_sat * (_LN2 - tail)
        return self.r_off * qf + self.r_half * self.q_sat * (_LN2 - tail)

    def _delta_flux_nonneg_ordered(self, qa: float, qb: float) -> float:
        """Cancellation-free Phi_M(qb) - Phi_M(qa) for 0 <= qa <= qb."""
        dq = qb - qa
        if dq == 0.0:
            return 0.0
        xa = qa / self.q_sat
        delta = dq / self.q_sat
        e2a = 0.0 if xa > 350.0 else math.exp(-2.0 * xa)
        arg = (e2a * math.expm1(-2.0 * delta)) / (1.0 + e2a)
        return self.r_on * dq - self.r_half * self.q_sat * math.log1p(arg)

    def _delta_flux_nonpos_ordered(self, qa: float, qb: float) -> float:
        """Cancellation-free Phi_M(qb) - Phi_M(qa) for qa <= qb <= 0."""
        dq = qb - qa
        if dq == 0.0:
            return 0.0
        ya = -qb / self.q_sat
        delta = dq / self.q_sat
        e2a = 0.0 if ya > 350.0 else math.exp(-2.0 * ya)
        arg = (e2a * math.expm1(-2.0 * delta)) / (1.0 + e2a)
        return self.r_off * dq + self.r_half * self.q_sat * math.log1p(arg)

    def delta_flux_fn(self, q0: float, q1: float) -> float:
        """Overflow-safe, cancellation-free Chua flux increment Phi_M(q_1) - Phi_M(q_0)."""
        q0f, q1f = float(q0), float(q1)
        if q1f == q0f:
            return 0.0
        sign = 1.0
        qa, qb = (q0f, q1f) if q0f <= q1f else (q1f, q0f)
        if q0f > q1f:
            sign = -1.0
        if qa >= 0.0:
            val = self._delta_flux_nonneg_ordered(qa, qb)
        elif qb <= 0.0:
            val = self._delta_flux_nonpos_ordered(qa, qb)
        else:
            val = self._delta_flux_nonpos_ordered(qa, 0.0) + self._delta_flux_nonneg_ordered(0.0, qb)
        return sign * val

    def r_bar_fn(self, q0: float, q1: float) -> float:
        """Singularity-free secant memristance R_bar_M(q_0, q_1) = (Phi_M(q_1) - Phi_M(q_0)) / (q_1 - q_0)."""
        dq = float(q1) - float(q0)
        if dq == 0.0:
            return self.memristance(q0)
        return self.delta_flux_fn(q0, q1) / dq

@dataclass(frozen=True)
class TransmissionLine:
    """
    Distributed 1D Maxwell-Telegrapher M-cell waveguide between (u_in, v_in) and (u_out, v_out),
    compiled into M cascaded symmetric T-cells inside AxiomaticCircuit so both ports remain
    inductively decoupled from external voltage sources and capacitors (ker([B_C, B_Cnl, B_V]) = {0})
    and Implicit Midpoint conserves waveguide electromagnetic energy to machine precision.
    """
    name: str
    u_in: int
    v_in: int
    u_out: int
    v_out: int
    length_m: float
    l_per_m: float
    c_per_m: float
    r_per_m: float = 0.0
    g_per_m: float = 0.0
    num_cells: int = 32
    top_ind_indices: Tuple[int, ...] = ()
    bot_ind_indices: Tuple[int, ...] = ()
    cap_indices: Tuple[int, ...] = ()
    res_indices: Tuple[int, ...] = ()
    top_mid_nodes: Tuple[int, ...] = ()
    bot_mid_nodes: Tuple[int, ...] = ()

    def __post_init__(self) -> None:
        if self.length_m <= 0.0 or self.l_per_m <= 0.0 or self.c_per_m <= 0.0:
            raise ValueError(
                f"TransmissionLine '{self.name}' requires length_m > 0, l_per_m > 0, c_per_m > 0."
            )
        if self.r_per_m < 0.0 or self.g_per_m < 0.0 or self.num_cells < 2:
            raise ValueError(
                f"TransmissionLine '{self.name}' requires r_per_m >= 0, g_per_m >= 0, num_cells >= 2."
            )

    @staticmethod
    def coaxial_parameters(
        inner_radius_m: float,
        outer_radius_m: float,
        eps_r: float = 2.25,
        mu_r: float = 1.0,
    ) -> Tuple[float, float]:
        if inner_radius_m <= 0.0 or outer_radius_m <= inner_radius_m or eps_r <= 0.0 or mu_r <= 0.0:
            raise ValueError(
                "Coaxial waveguide requires 0 < inner_radius_m < outer_radius_m, eps_r > 0, mu_r > 0."
            )
        ln_ba = math.log(float(outer_radius_m) / float(inner_radius_m))
        l_per_m = (MU_0 * float(mu_r) / (2.0 * math.pi)) * ln_ba
        c_per_m = (2.0 * math.pi * EPS_0 * float(eps_r)) / ln_ba
        return float(l_per_m), float(c_per_m)

    @property
    def z0(self) -> float:
        return math.sqrt(self.l_per_m / self.c_per_m)

    @property
    def v_wave(self) -> float:
        return 1.0 / math.sqrt(self.l_per_m * self.c_per_m)

    @property
    def transit_delay(self) -> float:
        return self.length_m * math.sqrt(self.l_per_m * self.c_per_m)

    @property
    def dx(self) -> float:
        return self.length_m / float(self.num_cells)

    @property
    def all_ind_indices(self) -> Tuple[int, ...]:
        return self.top_ind_indices + self.bot_ind_indices

    def cell_positions(self) -> np.ndarray:
        return (np.arange(self.num_cells, dtype=np.float64) + 0.5) * self.dx

    def cell_voltage_profile(self, traj: "SimulationTrajectory") -> np.ndarray:
        return traj.v_C[:, list(self.cap_indices)]

    def cell_current_profile(self, traj: "SimulationTrajectory") -> np.ndarray:
        return traj.i_L[:, list(self.top_ind_indices)]

    def input_current(self, traj: "SimulationTrajectory") -> np.ndarray:
        return traj.i_L[:, self.top_ind_indices[0]]

    def output_current(self, traj: "SimulationTrajectory") -> np.ndarray:
        return traj.i_L[:, self.top_ind_indices[-1]]

    def electric_energy(self, traj: "SimulationTrajectory") -> np.ndarray:
        c_cell = self.c_per_m * self.dx
        v_prof = self.cell_voltage_profile(traj)
        return 0.5 * c_cell * np.sum(v_prof * v_prof, axis=1)

    def magnetic_energy(self, traj: "SimulationTrajectory") -> np.ndarray:
        l_cell = self.l_per_m * self.dx
        has_bot = len(self.bot_ind_indices) > 0
        scale = 0.5 if has_bot else 1.0
        weights = np.full(self.num_cells + 1, scale * l_cell, dtype=np.float64)
        weights[0] *= 0.5
        weights[-1] *= 0.5
        i_top = traj.i_L[:, list(self.top_ind_indices)]
        e_mag = 0.5 * np.sum((i_top * i_top) * weights, axis=1)
        if has_bot:
            i_bot = traj.i_L[:, list(self.bot_ind_indices)]
            e_mag = e_mag + 0.5 * np.sum((i_bot * i_bot) * weights, axis=1)
        return e_mag

    def stored_energy(self, traj: "SimulationTrajectory") -> np.ndarray:
        return self.electric_energy(traj) + self.magnetic_energy(traj)



def _log_mean_temp_and_deriv(t0: float, t1: float) -> Tuple[float, float]:
    """
    Cancellation-free Logarithmic Mean Temperature T_ln(T_0, T_1) and dT_ln / dT_1 for T_0, T_1 > 0:
        T_ln(T_0, T_1) = (T_1 - T_0) / (ln(T_1) - ln(T_0))  for T_1 != T_0,  and T_0 for T_1 == T_0.
    Uses u = (T_1 - T_0) / (T_1 + T_0) in (-1, 1) so T_ln = 0.5*(T_0 + T_1) / (atanh(u)/u):
      - For |u| <= 0.15: strictly positive 12-term series D(u) = sum_{k=0}^{11} u^(2k)/(2k+1) >= 1
        and E(u) = sum_{k=0}^{11} ((2k+2)/(2k+3)) u^(2k), yielding
            T_ln = T_m / D(u),   dT_ln / dT_1 = (1/(1 - u^2) - u * E(u)) / (2 * D(u)^2)
        with zero catastrophic subtraction down to T_1 == T_0.
      - For |u| > 0.15: exact closed-form log ratio with >35% separation.
    """
    t0f, t1f = float(t0), float(t1)
    if t0f <= 0.0 or t1f <= 0.0:
        raise ValueError(f"Logarithmic mean temperature requires T_0 > 0 and T_1 > 0, got ({t0f}, {t1f}).")
    tm = 0.5 * (t0f + t1f)
    u = (t1f - t0f) / (t0f + t1f)
    u2 = u * u
    if abs(u) <= 0.15:
        d_acc = 0.0
        e_acc = 0.0
        for k in range(11, -1, -1):
            d_acc = d_acc * u2 + (1.0 / float(2 * k + 1))
            e_acc = e_acc * u2 + (float(2 * k + 2) / float(2 * k + 3))
        t_ln = tm / d_acc
        dt_ln_dt1 = ((1.0 / (1.0 - u2)) - u * e_acc) / (2.0 * d_acc * d_acc)
        return t_ln, dt_ln_dt1
    dt = t1f - t0f
    log_ratio = math.log(t1f / t0f)
    t_ln = dt / log_ratio
    dt_ln_dt1 = t_ln * (t1f - t_ln) / (t1f * dt)
    return t_ln, dt_ln_dt1


def _thermo_tlim(t_new: float, t_old: float, t_min: float = 5.0) -> float:
    """
    Smooth C^1 temperature positivity & step-size limiter keeping Newton iterates strictly >= t_min > 0:
      - Identity inside [0.5*(t_base + t_min), t_base + delta_max] so local quadratic convergence is untouched.
      - Below t_low = 0.5*(t_base + t_min): exponential C^1 floor into (t_min, t_low].
      - Above t_high = t_base + delta_max: logarithmic C^1 compression matching slope 1 at t_high.
    """
    t_floor = float(t_min)
    if t_floor <= 0.0:
        raise ValueError(f"_thermo_tlim requires t_min > 0, got {t_floor}.")
    t_new_f = float(t_new)
    t_base = max(float(t_old), t_floor + 1.0e-3)
    margin = 0.5 * (t_base - t_floor)
    t_low = t_floor + margin
    if t_new_f < t_low:
        d = t_low - t_new_f
        arg = d / margin
        if arg > 700.0:
            return t_floor
        return max(t_floor, t_floor + margin * math.exp(-arg))
    delta_max = max(500.0, 2.0 * t_base)
    t_high = t_base + delta_max
    if t_new_f > t_high:
        excess = t_new_f - t_high
        return t_high + delta_max * math.log1p(excess / delta_max)
    return t_new_f


def _smooth_exp_and_deriv(x: float, x_clip: float = 500.0) -> Tuple[float, float]:
    """Overflow-safe C^1 exponential exp(x) (linearly C^1-continued above x_clip, floored below -x_clip)."""
    if x <= -x_clip:
        e_lo = math.exp(-x_clip)
        return e_lo, 0.0
    if x <= x_clip:
        ev = math.exp(x)
        return ev, ev
    e_hi = math.exp(x_clip)
    return e_hi * (1.0 + (x - x_clip)), e_hi


_TANH_CORE_VAL, _TANH_CORE_U, _TANH_CORE_DERIVS = _build_dimensionless_dipole_primitives("tanh")


@dataclass(frozen=True)
class ThermoResistor:
    """
    Electro-thermally coupled PTC / NTC thermistor branch governed by:
      - Midpoint electrical Ohm drift:
            i_bar = v_bar / R(T_bar),   T_bar = 0.5 * (T_0 + T_1),   R(T) > 0
      - Discrete Logarithmic-Mean Calorimetry-Fourier First Law:
            C_th * (T_1 - T_0) + dt * G_th * (T_ln(T_0, T_1) - T_amb) = dt * v_bar * i_bar
      - Emergent Clausius Second-Law entropy production per step:
            Delta S = C_th * (T_1 - T_0) / T_ln + Delta Q_sink / T_amb
                    = dt * v_bar^2 / (R(T_bar) * T_ln) + dt * G_th * (T_ln - T_amb)^2 / (T_ln * T_amb) >= 0.
    """
    name: str
    n_pos: int
    n_neg: int
    r_fn: Callable[[float], float]
    dr_dt_fn: Callable[[float], float]
    c_th: float
    g_th: float
    t_amb: float = 300.0
    t0: float = 300.0
    mode: str = "ptc"

    def __post_init__(self) -> None:
        if self.c_th <= 0.0 or self.g_th < 0.0 or self.t_amb <= 0.0 or self.t0 <= 0.0:
            raise ValueError(
                f"ThermoResistor '{self.name}' requires c_th > 0, g_th >= 0, t_amb > 0, and t0 > 0."
            )
        if self.r_fn(self.t0) <= 0.0:
            raise ValueError(f"ThermoResistor '{self.name}' requires R(t0) > 0.")

    def resistance(self, t: float) -> float:
        return float(self.r_fn(float(t)))

    def dresistance_dt(self, t: float) -> float:
        return float(self.dr_dt_fn(float(t)))

    def resistance_and_deriv(self, t: float) -> Tuple[float, float]:
        tf = float(t)
        return float(self.r_fn(tf)), float(self.dr_dt_fn(tf))

    @classmethod
    def ptc(
        cls,
        name: str,
        n_pos: int,
        n_neg: int,
        r_ref: float,
        alpha_tcr: float = 0.02,
        c_th: float = 1.0e-4,
        g_th: float = 2.0e-3,
        t_ref: float = 300.0,
        t_amb: float = 300.0,
        t0: float = 300.0,
        *,
        r_min: float = 0.0,
        r_jump: float = 0.0,
        t_knee: float = 360.0,
        dt_knee: float = 10.0,
    ) -> "ThermoResistor":
        """
        Positive-Temperature-Coefficient (PTC) metallic / polymeric current-limiting thermistor:
            R_ptc(T) = r_min + (r_ref - r_min) * exp(alpha_tcr * (T - t_ref))
                     + r_jump * 0.5 * (1 + tanh((T - t_knee) / dt_knee)),
        strictly positive and smooth for all T > 0 with dR/dT > 0.
        """
        r_ref_f, alpha_f, t_ref_f = float(r_ref), float(alpha_tcr), float(t_ref)
        r_min_f, r_jump_f = float(r_min), float(r_jump)
        t_knee_f, dt_knee_f = float(t_knee), float(dt_knee)
        if r_ref_f <= 0.0 or alpha_f <= 0.0 or t_ref_f <= 0.0:
            raise ValueError(f"PTC ThermoResistor '{name}' requires r_ref > 0, alpha_tcr > 0, t_ref > 0.")
        if r_min_f < 0.0 or r_min_f >= r_ref_f or r_jump_f < 0.0 or dt_knee_f <= 0.0:
            raise ValueError(
                f"PTC ThermoResistor '{name}' requires 0 <= r_min < r_ref, r_jump >= 0, dt_knee > 0."
            )
        r_span = r_ref_f - r_min_f

        def _knee_and_deriv(tf: float) -> Tuple[float, float]:
            if r_jump_f == 0.0:
                return 0.0, 0.0
            y = (tf - t_knee_f) / dt_knee_f
            if y >= 0.0:
                e2 = 0.0 if y > 350.0 else math.exp(-2.0 * y)
                sig = 1.0 / (1.0 + e2)
                sech2_half = (2.0 * e2) / ((1.0 + e2) * (1.0 + e2))
            else:
                e2 = 0.0 if y < -350.0 else math.exp(2.0 * y)
                sig = e2 / (1.0 + e2)
                sech2_half = (2.0 * e2) / ((1.0 + e2) * (1.0 + e2))
            return r_jump_f * sig, r_jump_f * sech2_half / dt_knee_f

        def r_fn(t: float) -> float:
            tf = float(t)
            ev, _ = _smooth_exp_and_deriv(alpha_f * (tf - t_ref_f))
            rk, _ = _knee_and_deriv(tf)
            return r_min_f + r_span * ev + rk

        def dr_dt_fn(t: float) -> float:
            tf = float(t)
            _, dev = _smooth_exp_and_deriv(alpha_f * (tf - t_ref_f))
            _, drk = _knee_and_deriv(tf)
            return r_span * alpha_f * dev + drk

        return cls(
            name=name,
            n_pos=int(n_pos),
            n_neg=int(n_neg),
            r_fn=r_fn,
            dr_dt_fn=dr_dt_fn,
            c_th=float(c_th),
            g_th=float(g_th),
            t_amb=float(t_amb),
            t0=float(t0),
            mode="ptc",
        )

    @classmethod
    def ntc(
        cls,
        name: str,
        n_pos: int,
        n_neg: int,
        r_ref: float,
        b_kelvin: float = 3500.0,
        c_th: float = 1.0e-4,
        g_th: float = 2.0e-3,
        t_ref: float = 300.0,
        t_amb: float = 300.0,
        t0: float = 300.0,
        *,
        r_inf: float = 0.0,
    ) -> "ThermoResistor":
        """
        Negative-Temperature-Coefficient (NTC) semiconductor Arrhenius B-parameter thermistor:
            R_ntc(T) = r_inf + (r_ref - r_inf) * exp(B * (1/T - 1/t_ref)),   T > 0,
        with R_ntc(t_ref) == r_ref and dR_ntc/dT < 0 everywhere on T > 0.
        """
        r_ref_f, b_f, t_ref_f, r_inf_f = float(r_ref), float(b_kelvin), float(t_ref), float(r_inf)
        if r_ref_f <= 0.0 or b_f <= 0.0 or t_ref_f <= 0.0 or r_inf_f < 0.0 or r_inf_f >= r_ref_f:
            raise ValueError(
                f"NTC ThermoResistor '{name}' requires 0 <= r_inf < r_ref, b_kelvin > 0, t_ref > 0."
            )
        r_span = r_ref_f - r_inf_f
        inv_tref = 1.0 / t_ref_f

        def r_fn(t: float) -> float:
            tf = float(t)
            if tf <= 0.0:
                raise ValueError(f"NTC ThermoResistor '{name}' requires T > 0, got {tf}.")
            ev, _ = _smooth_exp_and_deriv(b_f * ((1.0 / tf) - inv_tref))
            return r_inf_f + r_span * ev

        def dr_dt_fn(t: float) -> float:
            tf = float(t)
            if tf <= 0.0:
                raise ValueError(f"NTC ThermoResistor '{name}' requires T > 0, got {tf}.")
            _, dev = _smooth_exp_and_deriv(b_f * ((1.0 / tf) - inv_tref))
            return -r_span * dev * (b_f / (tf * tf))

        return cls(
            name=name,
            n_pos=int(n_pos),
            n_neg=int(n_neg),
            r_fn=r_fn,
            dr_dt_fn=dr_dt_fn,
            c_th=float(c_th),
            g_th=float(g_th),
            t_amb=float(t_amb),
            t0=float(t0),
            mode="ntc",
        )


@dataclass(frozen=True)
class ThermoCurieInductor:
    """
    Curie-Weiss magnetothermal saturating ferromagnetic core with exact bilinear magnetocaloric
    discrete-gradient coupling and Foucault core eddy heating:
      - Curie demagnetization factor:
            theta_C(T) = 0.5 * (1 - tanh((T - T_C) / dT_C)) + theta_min   in [theta_min, 1 + theta_min]
      - Flux linkage & stored magnetic Helmholtz energy (x = i / I_sat, s(x) = tanh(x), g(x) = ln cosh(x)):
            Phi(i, T) = L_inf * i + Phi_sat0 * theta_C(T) * s(x)
            U_L(i, T) = 0.5 * L_inf * i^2 + Phi_sat0 * I_sat * theta_C(T) * u(x),   u(x) = x*s(x) - g(x)
      - Bilinear discrete gradient at theta_bar = 0.5*(theta_0 + theta_1):
            i_bar_L = i_bar_tanh(i_0, i_1; L_inf, Phi_sat0 * theta_bar, I_sat)
            Q_mc    = Phi_sat0 * (I_sat * u_bar - s_bar * i_bar_L) * (theta_1 - theta_0)
                    = Phi_sat0 * (((i*s)_bar - s_bar * i_bar_L) - I_sat * g_bar) * (theta_1 - theta_0),
        which reduces in the continuous limit (i_1 -> i_0) to -Phi_sat0 * I_sat * g(x) * dtheta (giving
        the Landau-Lifshitz positive specific-heat lambda peak at T_C) while satisfying the EXACT
        discrete First-Law identity:
            i_bar_L * (Phi(i_1, T_1) - Phi(i_0, T_0)) + Q_mc == U_L(i_1, T_1) - U_L(i_0, T_0)
        to IEEE-754 machine precision (< 1e-16 J) for all (i_0, i_1, T_0, T_1)!
      - Thermal balance:
            C_th * (T_1 - T_0) + Q_mc + dt * G_th * (T_ln(T_0, T_1) - T_amb) = dt * g_eddy * v_L_bar^2.
    """
    name: str
    n_pos: int
    n_neg: int
    l_inf: float
    phi_sat0: float
    i_sat: float
    t_curie: float = 360.0
    dt_curie: float = 12.0
    c_th: float = 1.0e-4
    g_th: float = 2.0e-3
    t_amb: float = 300.0
    i0: float = 0.0
    t0: float = 300.0
    g_eddy: float = 0.0
    theta_min: float = 1.0e-3

    def __post_init__(self) -> None:
        if (
            self.l_inf <= 0.0
            or self.phi_sat0 < 0.0
            or self.i_sat <= 0.0
            or self.t_curie <= 0.0
            or self.dt_curie <= 0.0
            or self.c_th <= 0.0
            or self.g_th < 0.0
            or self.t_amb <= 0.0
            or self.t0 <= 0.0
            or self.g_eddy < 0.0
            or self.theta_min <= 0.0
        ):
            raise ValueError(
                f"ThermoCurieInductor '{self.name}' requires l_inf > 0, phi_sat0 >= 0, i_sat > 0, "
                f"t_curie > 0, dt_curie > 0, c_th > 0, g_th >= 0, t_amb > 0, t0 > 0, g_eddy >= 0, theta_min > 0."
            )

    def theta_and_deriv(self, t: float) -> Tuple[float, float]:
        """Subtraction-free Curie demagnetization factor theta_C(T) > 0 and dtheta_C/dT <= 0."""
        y = (float(t) - self.t_curie) / self.dt_curie
        if y >= 0.0:
            if y > 350.0:
                return self.theta_min, 0.0
            e2 = math.exp(-2.0 * y)
            sig = e2 / (1.0 + e2)
            dtheta = -(2.0 * sig * (1.0 - sig)) / self.dt_curie
            return sig + self.theta_min, dtheta
        if y < -350.0:
            return 1.0 + self.theta_min, 0.0
        e2 = math.exp(2.0 * y)
        sig_m = e2 / (1.0 + e2)
        dtheta = -(2.0 * sig_m * (1.0 - sig_m)) / self.dt_curie
        return (1.0 - sig_m) + self.theta_min, dtheta

    def theta_c(self, t: float) -> float:
        return self.theta_and_deriv(t)[0]

    def s_and_deriv(self, i: float) -> Tuple[float, float]:
        """Returns (s(i) = tanh(i / I_sat), ds/di = sech^2(i / I_sat) / I_sat)."""
        x = float(i) / self.i_sat
        ax = abs(x)
        s_val = math.tanh(x)
        if ax > 350.0:
            return s_val, 0.0
        e = math.exp(-ax)
        sech = (2.0 * e) / (1.0 + e * e)
        return s_val, (sech * sech) / self.i_sat

    def g_lncosh(self, i: float) -> float:
        """Overflow-safe g(i) = ln(cosh(i / I_sat)) >= 0."""
        ax = abs(float(i) / self.i_sat)
        if ax <= 0.5:
            sh = math.sinh(ax)
            return 0.5 * math.log1p(sh * sh)
        tail = 0.0 if ax > 350.0 else math.log1p(math.exp(-2.0 * ax))
        return ax - _LN2 + tail

    def u_core(self, i: float) -> float:
        """Cancellation-free dimensionless magnetic energy primitive u(x) = x*tanh(x) - ln(cosh(x))."""
        return _TANH_CORE_U(float(i) / self.i_sat)

    def phi_fn(self, i: float, t: float) -> float:
        ifv = float(i)
        return self.l_inf * ifv + self.phi_sat0 * self.theta_c(t) * math.tanh(ifv / self.i_sat)

    def dphi_di_fn(self, i: float, t: float) -> float:
        _, ds_di = self.s_and_deriv(i)
        return self.l_inf + self.phi_sat0 * self.theta_c(t) * ds_di

    def dphi_dt_fn(self, i: float, t: float) -> float:
        _, dth = self.theta_and_deriv(t)
        return self.phi_sat0 * math.tanh(float(i) / self.i_sat) * dth

    def u_mag_fn(self, i: float, t: float) -> float:
        ifv = float(i)
        return 0.5 * self.l_inf * (ifv * ifv) + (self.phi_sat0 * self.i_sat) * self.theta_c(t) * self.u_core(ifv)

    def _ibar_at_thetabar(self, i0: float, i1: float, theta_bar: float) -> Tuple[float, float, float]:
        """
        Evaluates (i_bar_L, di_bar_L / di_1, di_bar_L / dtheta_bar) at fixed midpoint theta_bar > 0
        with 5th-order midpoint Taylor expansion inside |i_1 - i_0| <= 1e-4 * I_sat.
        """
        inv_is = 1.0 / self.i_sat
        delta = i1 - i0
        sing_tol = 1.0e-4 * self.i_sat
        phi_eff = self.phi_sat0 * theta_bar

        if abs(delta) <= sing_tol:
            inv_is2 = inv_is * inv_is
            inv_is3 = inv_is2 * inv_is
            inv_is4 = inv_is2 * inv_is2
            inv_is5 = inv_is4 * inv_is
            im = 0.5 * (i0 + i1)
            s1, s2, s3, s4, s5 = _TANH_CORE_DERIVS(im * inv_is)

            q1 = self.phi_sat0 * inv_is * s1
            q2 = self.phi_sat0 * inv_is2 * s2
            q3 = self.phi_sat0 * inv_is3 * s3
            q4 = self.phi_sat0 * inv_is4 * s4

            p1 = self.l_inf + theta_bar * q1
            p2 = theta_bar * q2
            p3 = theta_bar * q3
            p4 = theta_bar * q4
            p5 = phi_eff * inv_is5 * s5

            ip1 = 1.0 / p1
            ip1_2 = ip1 * ip1
            ip1_3 = ip1_2 * ip1
            A = p2 * ip1
            B = (p4 / 480.0) * ip1 - (p2 * p3 / 288.0) * ip1_2
            dA = p3 * ip1 - A * A
            dB = (
                (p5 / 480.0) * ip1
                - (p2 * p4 / 180.0 + (p3 * p3) / 288.0) * ip1_2
                + (p2 * p2 * p3 / 144.0) * ip1_3
            )
            dA_dth = (self.l_inf * q2) * ip1_2
            dB_dth = (self.l_inf * q4 / 480.0) * ip1_2 - (
                ((q2 * p3 + p2 * q3) * p1 - 2.0 * p2 * p3 * q1) / 288.0
            ) * ip1_3

            d2 = delta * delta
            d3 = d2 * delta
            d4 = d2 * d2
            ibar = im + (d2 / 12.0) * A + d4 * B
            dib_di1 = 0.5 + (delta / 6.0) * A + (d2 / 24.0) * dA + 4.0 * d3 * B + 0.5 * d4 * dB
            dib_dth = (d2 / 12.0) * dA_dth + d4 * dB_dth
            return ibar, dib_di1, dib_dth

        s0 = math.tanh(i0 * inv_is)
        s1_v, ds1_di1 = self.s_and_deriv(i1)
        ds = s1_v - s0
        du = _TANH_CORE_U(i1 * inv_is) - _TANH_CORE_U(i0 * inv_is)
        dphi_th = self.l_inf * delta + phi_eff * ds
        num_u = 0.5 * self.l_inf * delta * (i1 + i0) + (phi_eff * self.i_sat) * du
        ibar = num_u / dphi_th
        dphi1_th = self.l_inf + phi_eff * ds1_di1
        dib_di1 = dphi1_th * (i1 - ibar) / dphi_th
        dib_dth = self.phi_sat0 * (self.i_sat * du - ibar * ds) / dphi_th
        return ibar, dib_di1, dib_dth

    def i_bar_and_derivs(self, i0: float, t0: float, i1: float, t1: float) -> Tuple[float, float, float]:
        """Returns (i_bar_L, di_bar_L / di_1, di_bar_L / dT_1)."""
        th0 = self.theta_c(t0)
        th1, dth1_dt1 = self.theta_and_deriv(t1)
        th_bar = 0.5 * (th0 + th1)
        ibar, dib_di1, dib_dth = self._ibar_at_thetabar(float(i0), float(i1), th_bar)
        return ibar, dib_di1, 0.5 * dth1_dt1 * dib_dth

    def q_mc_and_derivs(
        self, i0: float, t0: float, i1: float, t1: float
    ) -> Tuple[float, float, float, float, float, float]:
        """
        Returns (i_bar_L, di_bar_L/di_1, di_bar_L/dT_1, Q_mc, dQ_mc/di_1, dQ_mc/dT_1).
        """
        i0f, i1f = float(i0), float(i1)
        th0 = self.theta_c(t0)
        th1, dth1_dt1 = self.theta_and_deriv(t1)
        dth = th1 - th0
        th_bar = 0.5 * (th0 + th1)

        ibar, dib_di1, dib_dth = self._ibar_at_thetabar(i0f, i1f, th_bar)
        dib_dt1 = 0.5 * dth1_dt1 * dib_dth

        s0 = math.tanh(i0f / self.i_sat)
        s1_v, ds1_di1 = self.s_and_deriv(i1f)
        s_bar = 0.5 * (s0 + s1_v)
        u_bar = 0.5 * (self.u_core(i0f) + self.u_core(i1f))

        # Exact bilinear magnetocaloric work coefficient M_mc = Phi_sat0 * (I_sat * u_bar - s_bar * i_bar_L)
        coeff = self.i_sat * u_bar - s_bar * ibar
        q_mc = self.phi_sat0 * coeff * dth
        # Note d(I_sat * u(i_1))/di_1 = i_1 * ds(i_1)/di_1
        dcoeff_di1 = 0.5 * ds1_di1 * (i1f - ibar) - s_bar * dib_di1
        dq_mc_di1 = self.phi_sat0 * dth * dcoeff_di1
        dq_mc_dt1 = self.phi_sat0 * (coeff * dth1_dt1 - s_bar * dth * dib_dt1)
        return ibar, dib_di1, dib_dt1, q_mc, dq_mc_di1, dq_mc_dt1


@dataclass(frozen=True)
class MaxwellPlanePort:
    """External circuit port attached to cell (ix, iy) of a 2D Maxwell-Yee parallel-plate cavity."""
    port_name: str
    ix: int
    iy: int
    n_top: int
    n_bot: int


@dataclass(frozen=True)
class MaxwellPlane2D:
    """
    2D N_x x N_y staggered Yee parallel-plate electromagnetic waveguide / PCB power-ground cavity plane:
      - Sheet inductance per square:   L_sq = mu_0 * mu_r * d                  [H]
      - Capacitance per unit area:     C_sq = eps_0 * eps_r / d                [F / m^2]
      - Exact Maxwell identity:        L_sq * C_sq = mu_0 * mu_r * eps_0 * eps_r = (mu_r * eps_r) / c_0^2
      - 2D phase velocity:             v_wave = 1 / sqrt(L_sq * C_sq) = c_0 / sqrt(mu_r * eps_r)
      - Sheet wave impedance:          eta_sheet = sqrt(L_sq / C_sq) = eta_0 * sqrt(mu_r / eps_r) * d  [Ohm * m]
      - Top plate grid + finite-inductance bottom return-plane grid (each carrying 1/2 of L_sq and R_sheet)
        so differential TM_0 cavity waves AND return-path ground-bounce potentials emerge simultaneously,
        with optional displacement-coupled Silver-Muller matched perimeter radiation conductances G_rad
        tracked independently in Q_rad2d.
    """
    name: str
    length_x: float
    length_y: float
    plate_gap_d: float
    eps_r: float = 4.0
    r_sheet: float = 0.0
    nx: int = 8
    ny: int = 8
    ports: Tuple[MaxwellPlanePort, ...] = ()
    radiating_edges: bool = True
    mu_r: float = 1.0
    ac_coupled_radiation: bool = True
    top_nodes: Tuple[Tuple[int, ...], ...] = ()
    bot_nodes: Tuple[Tuple[int, ...], ...] = ()
    cell_cap_indices: Tuple[int, ...] = ()
    aperture_cap_indices: Tuple[int, ...] = ()
    ind_indices: Tuple[int, ...] = ()
    sheet_res_indices: Tuple[int, ...] = ()
    rad_res_indices: Tuple[int, ...] = ()

    def __post_init__(self) -> None:
        if self.length_x <= 0.0 or self.length_y <= 0.0 or self.plate_gap_d <= 0.0:
            raise ValueError(
                f"MaxwellPlane2D '{self.name}' requires length_x > 0, length_y > 0, plate_gap_d > 0."
            )
        if self.eps_r <= 0.0 or self.mu_r <= 0.0 or self.r_sheet < 0.0:
            raise ValueError(
                f"MaxwellPlane2D '{self.name}' requires eps_r > 0, mu_r > 0, r_sheet >= 0."
            )
        if self.nx < 2 or self.ny < 2:
            raise ValueError(f"MaxwellPlane2D '{self.name}' requires nx >= 2 and ny >= 2.")
        for p in self.ports:
            if not (0 <= p.ix < self.nx and 0 <= p.iy < self.ny):
                raise ValueError(
                    f"MaxwellPlane2D '{self.name}' port '{p.port_name}' cell ({p.ix}, {p.iy}) "
                    f"outside ({self.nx}, {self.ny})."
                )

    @property
    def eps(self) -> float:
        return EPS_0 * self.eps_r

    @property
    def mu(self) -> float:
        return MU_0 * self.mu_r

    @property
    def l_sq(self) -> float:
        return self.mu * self.plate_gap_d

    @property
    def L_sq(self) -> float:
        return self.l_sq

    @property
    def c_sq(self) -> float:
        return self.eps / self.plate_gap_d

    @property
    def C_sq(self) -> float:
        return self.c_sq

    @property
    def v_wave(self) -> float:
        return 1.0 / math.sqrt(self.l_sq * self.c_sq)

    @property
    def eta_sheet(self) -> float:
        return math.sqrt(self.l_sq / self.c_sq)

    @property
    def dx(self) -> float:
        return self.length_x / float(self.nx)

    @property
    def dy(self) -> float:
        return self.length_y / float(self.ny)

    @property
    def c_cell(self) -> float:
        return self.c_sq * self.dx * self.dy

    @property
    def lx_cell(self) -> float:
        return self.l_sq * (self.dx / self.dy)

    @property
    def ly_cell(self) -> float:
        return self.l_sq * (self.dy / self.dx)

    def get_port(self, port_name: str) -> MaxwellPlanePort:
        for p in self.ports:
            if p.port_name == port_name:
                return p
        raise KeyError(f"MaxwellPlane2D '{self.name}' has no port named '{port_name}'.")

    def port_distance(self, port_a: str, port_b: str) -> float:
        pa = self.get_port(port_a)
        pb = self.get_port(port_b)
        return math.hypot((pb.ix - pa.ix) * self.dx, (pb.iy - pa.iy) * self.dy)

    def causal_delay(self, port_a: str, port_b: str) -> float:
        return self.port_distance(port_a, port_b) / self.v_wave

    def cavity_voltage_grid(self, traj: "SimulationTrajectory") -> np.ndarray:
        """Returns (num_steps + 1, nx, ny) transverse cavity voltage v_C(t, ix, iy)."""
        v_flat = traj.v_C[:, list(self.cell_cap_indices)]
        return v_flat.reshape(traj.t.shape[0], self.nx, self.ny)

    def bottom_ground_potential_grid(
        self, traj: "SimulationTrajectory", circuit: "AxiomaticCircuit"
    ) -> np.ndarray:
        """Returns (num_steps + 1, nx, ny) bottom return-plane potentials e_bot(t, ix, iy)."""
        nmap = circuit.node_index_map()
        out = np.zeros((traj.t.shape[0], self.nx, self.ny), dtype=np.float64)
        for ix in range(self.nx):
            for iy in range(self.ny):
                nid = self.bot_nodes[ix][iy]
                if nid > 0:
                    out[:, ix, iy] = traj.e[:, nmap[nid]]
        return out

    def port_differential_voltage(
        self, traj: "SimulationTrajectory", circuit: "AxiomaticCircuit", port_name: str
    ) -> np.ndarray:
        p = self.get_port(port_name)
        nmap = circuit.node_index_map()
        v_top = traj.e[:, nmap[p.n_top]] if p.n_top > 0 else np.zeros_like(traj.t)
        v_bot = traj.e[:, nmap[p.n_bot]] if p.n_bot > 0 else np.zeros_like(traj.t)
        return v_top - v_bot

    def port_ground_bounce(
        self, traj: "SimulationTrajectory", circuit: "AxiomaticCircuit", port_name: str
    ) -> np.ndarray:
        p = self.get_port(port_name)
        nmap = circuit.node_index_map()
        if p.n_bot > 0:
            return traj.e[:, nmap[p.n_bot]]
        bot_internal = self.bot_nodes[p.ix][p.iy]
        return traj.e[:, nmap[bot_internal]] if bot_internal > 0 else np.zeros_like(traj.t)

    def electric_energy(self, traj: "SimulationTrajectory", circuit: "AxiomaticCircuit") -> np.ndarray:
        all_caps = list(self.cell_cap_indices) + list(self.aperture_cap_indices)
        if not all_caps:
            return np.zeros_like(traj.t)
        c_vals = np.array([circuit.capacitors[idx].capacitance for idx in all_caps], dtype=np.float64)
        v_vals = traj.v_C[:, all_caps]
        return 0.5 * np.sum((v_vals * v_vals) * c_vals, axis=1)

    def magnetic_energy(self, traj: "SimulationTrajectory", circuit: "AxiomaticCircuit") -> np.ndarray:
        if not self.ind_indices:
            return np.zeros_like(traj.t)
        l_vals = np.array([circuit.inductors[idx].inductance for idx in self.ind_indices], dtype=np.float64)
        i_vals = traj.i_L[:, list(self.ind_indices)]
        return 0.5 * np.sum((i_vals * i_vals) * l_vals, axis=1)

    def stored_energy(self, traj: "SimulationTrajectory", circuit: "AxiomaticCircuit") -> np.ndarray:
        return self.electric_energy(traj, circuit) + self.magnetic_energy(traj, circuit)


@dataclass(frozen=True)
class JosephsonJunction:
    """
    Superconducting RCSJ Josephson Tunnel Junction (Josephson 1962):
      - AC Josephson phase evolution: PHI_0_REDUCED * (phi_1 - phi_0) = dt * v_bar_J
      - Exact trigonometric discrete-gradient supercurrent:
            i_bar_sc(phi_0, phi_1) = I_c * sin(0.5*(phi_0 + phi_1)) * sinc(0.5*(phi_1 - phi_0))
        satisfying dt * v_bar_J * i_bar_sc == U_J(phi_1) - U_J(phi_0) identically for
        U_J(phi) = E_J * (1 - cos(phi)) = 2 * E_J * sin^2(phi / 2), E_J = PHI_0_REDUCED * I_c.
      - Optional tunnel barrier capacitance C_J >= 0 and quasiparticle normal conductance G_N >= 0.
    """
    name: str
    n_pos: int
    n_neg: int
    i_crit: float
    c_j: float = 0.0
    g_n: float = 0.0
    phi0_rad: float = 0.0
    v0: float = 0.0

    def __post_init__(self) -> None:
        if self.i_crit <= 0.0 or self.c_j < 0.0 or self.g_n < 0.0:
            raise ValueError(
                f"JosephsonJunction '{self.name}' requires i_crit > 0, c_j >= 0, g_n >= 0."
            )

    @property
    def e_j(self) -> float:
        return PHI_0_REDUCED * self.i_crit

    @property
    def l_j0(self) -> float:
        return PHI_0_REDUCED / self.i_crit

    def u_fn(self, phi: float) -> float:
        s_half = math.sin(0.5 * float(phi))
        return 2.0 * self.e_j * (s_half * s_half)

    def i_sc_step_and_deriv(self, phi0: float, dphi: float) -> Tuple[float, float]:
        """
        Cancellation-free evaluation of (i_bar_sc, d(i_bar_sc)/d(dphi)) given phi0 and dphi = phi1 - phi0.
        """
        phi_bar = float(phi0) + 0.5 * float(dphi)
        u = 0.5 * float(dphi)
        sinc_u, dsinc_u = _sinc_and_deriv(u)
        sin_b = math.sin(phi_bar)
        cos_b = math.cos(phi_bar)
        i_bar = self.i_crit * sin_b * sinc_u
        di_bar = 0.5 * self.i_crit * (cos_b * sinc_u + sin_b * dsinc_u)
        return i_bar, di_bar

    def i_sc_bar_fn(self, phi0: float, phi1: float) -> float:
        return self.i_sc_step_and_deriv(float(phi0), float(phi1) - float(phi0))[0]

    def di_sc_bar_dphi1_fn(self, phi0: float, phi1: float) -> float:
        return self.i_sc_step_and_deriv(float(phi0), float(phi1) - float(phi0))[1]


@dataclass(frozen=True)
class LorentzVoiceCoil:
    """
    Electromechanical Moving-Coil Lorentz / Faraday Transducer:
      - Electrical branch: L_e * (i_1 - i_0)/dt + R_e * i_bar + K_BL * u_bar = v_bar
      - Mechanical kinematics & Newton-Hooke-Navier dynamics:
            (x_1 - x_0)/dt = u_bar,
            m * (u_1 - u_0)/dt + b_visc * u_bar + k_spring * x_bar - K_BL * i_bar = F_ext(t_mid)
      - Exact skew-symmetric transduction cancellation: (+dt * K_BL * u_bar * i_bar) + (-dt * K_BL * u_bar * i_bar) = 0.
    """
    name: str
    n_pos: int
    n_neg: int
    l_elec: float
    r_elec: float
    k_bl: float
    mass_kg: float
    k_spring: float
    b_visc: float
    x0: float = 0.0
    u0: float = 0.0
    i0: float = 0.0
    f_ext_fn: Optional[Callable[[float], float]] = None

    def __post_init__(self) -> None:
        if (
            self.l_elec <= 0.0
            or self.r_elec < 0.0
            or self.mass_kg <= 0.0
            or self.k_spring < 0.0
            or self.b_visc < 0.0
        ):
            raise ValueError(
                f"LorentzVoiceCoil '{self.name}' requires l_elec > 0, r_elec >= 0, "
                f"mass_kg > 0, k_spring >= 0, b_visc >= 0."
            )

    def f_ext(self, t: float) -> float:
        return 0.0 if self.f_ext_fn is None else float(self.f_ext_fn(float(t)))

    def e_mag_fn(self, i: float) -> float:
        i_f = float(i)
        return 0.5 * self.l_elec * (i_f * i_f)

    def e_mech_fn(self, x: float, u: float) -> float:
        x_f, u_f = float(x), float(u)
        return 0.5 * self.mass_kg * (u_f * u_f) + 0.5 * self.k_spring * (x_f * x_f)


@dataclass(frozen=True)
class ElectrostaticMEMS:
    """
    Variable-Gap Parallel-Plate Electrostatic MEMS Actuator (eps * A = C_0 * g_0) in (q, x, u) coordinates:
      - Electrostatic energy: U_elec(q, x) = (1 - x / g_0) * q^2 / (2 * C_0)
      - Exact polynomial 2D discrete gradient:
            v_bar_C = (1 - x_bar / g_0) * q_bar / C_0,
            F_bar_Maxwell = (q_0^2 + q_1^2) / (4 * C_0 * g_0) >= 0,
        satisfying v_bar_C * (q_1 - q_0) - F_bar_Maxwell * (x_1 - x_0) == U_elec(q_1, x_1) - U_elec(q_0, x_0).
      - Quartic dielectric contact-stop bumper U_stop(x) = 0.25 * k_stop * max(0, x - x_stop)^4
        with exact cancellation-free secant force F_bar_stop(x_0, x_1) preventing x >= g_0 post-pull-in.
    """
    name: str
    n_pos: int
    n_neg: int
    c0: float
    gap0_m: float
    mass_kg: float
    k_spring: float
    b_visc: float
    x_stop_ratio: float = 0.90
    k_stop: Optional[float] = None
    v0: float = 0.0
    x0: float = 0.0
    u0: float = 0.0

    def __post_init__(self) -> None:
        if (
            self.c0 <= 0.0
            or self.gap0_m <= 0.0
            or self.mass_kg <= 0.0
            or self.k_spring <= 0.0
            or self.b_visc < 0.0
            or not (0.0 < self.x_stop_ratio < 1.0)
            or self.x0 >= self.gap0_m
        ):
            raise ValueError(
                f"ElectrostaticMEMS '{self.name}' requires c0 > 0, gap0_m > 0, mass_kg > 0, "
                f"k_spring > 0, b_visc >= 0, 0 < x_stop_ratio < 1, and x0 < gap0_m."
            )
        if self.k_stop is None:
            d_rem = self.gap0_m - (self.x_stop_ratio * self.gap0_m)
            default_ks = 200.0 * self.k_spring * (self.gap0_m ** 3) / (d_rem ** 5)
            object.__setattr__(self, "k_stop", float(default_ks))
        else:
            object.__setattr__(self, "k_stop", float(self.k_stop))
        if float(self.k_stop) <= 0.0:
            raise ValueError(f"ElectrostaticMEMS '{self.name}' requires k_stop > 0.")

    @property
    def x_stop(self) -> float:
        return self.x_stop_ratio * self.gap0_m

    @property
    def eps_area(self) -> float:
        return self.c0 * self.gap0_m

    @property
    def v_pull_in(self) -> float:
        return math.sqrt(8.0 * self.k_spring * (self.gap0_m ** 2) / (27.0 * self.c0))

    @property
    def q0(self) -> float:
        return self.capacitance(self.x0) * self.v0

    def capacitance(self, x: float) -> float:
        return self.c0 / (1.0 - float(x) / self.gap0_m)

    def voltage_fn(self, q: float, x: float) -> float:
        return ((1.0 - float(x) / self.gap0_m) * float(q)) / self.c0

    def u_elec_fn(self, q: float, x: float) -> float:
        qf = float(q)
        return 0.5 * (1.0 - float(x) / self.gap0_m) * (qf * qf) / self.c0

    def u_stop_fn(self, x: float) -> float:
        p = max(0.0, float(x) - self.x_stop)
        p2 = p * p
        return 0.25 * float(self.k_stop) * (p2 * p2)

    def u_mech_fn(self, x: float, u: float) -> float:
        xf, uf = float(x), float(u)
        return 0.5 * self.mass_kg * (uf * uf) + 0.5 * self.k_spring * (xf * xf) + self.u_stop_fn(xf)

    def v_bar_and_derivs(
        self, q0: float, x0: float, q1: float, x1: float
    ) -> Tuple[float, float, float]:
        """Returns (v_bar_C, dv_bar_C/dq_1, dv_bar_C/dx_1)."""
        q_bar = 0.5 * (float(q0) + float(q1))
        x_bar = 0.5 * (float(x0) + float(x1))
        fac = 1.0 - x_bar / self.gap0_m
        v_bar = (fac * q_bar) / self.c0
        dv_dq1 = 0.5 * fac / self.c0
        dv_dx1 = -0.5 * q_bar / (self.c0 * self.gap0_m)
        return v_bar, dv_dq1, dv_dx1

    def f_maxwell_bar_and_deriv(self, q0: float, q1: float) -> Tuple[float, float]:
        """Returns (F_bar_Maxwell, dF_bar_Maxwell/dq_1)."""
        q0f, q1f = float(q0), float(q1)
        denom = 4.0 * self.c0 * self.gap0_m
        return (q0f * q0f + q1f * q1f) / denom, (2.0 * q1f) / denom

    def f_stop_secant_and_deriv(self, x0: float, x1: float) -> Tuple[float, float]:
        """
        Cancellation-free exact secant discrete gradient (F_bar_stop, dF_bar_stop/dx_1)
        satisfying F_bar_stop * (x_1 - x_0) == U_stop(x_1) - U_stop(x_0) everywhere.
        """
        x0f, x1f = float(x0), float(x1)
        xs = self.x_stop
        ks = float(self.k_stop)
        if x0f <= xs and x1f <= xs:
            return 0.0, 0.0
        if x0f >= xs and x1f >= xs:
            p0 = x0f - xs
            p1 = x1f - xs
            f_st = 0.25 * ks * (p1 + p0) * (p1 * p1 + p0 * p0)
            df_dx1 = 0.25 * ks * (3.0 * p1 * p1 + 2.0 * p1 * p0 + p0 * p0)
            return f_st, df_dx1
        if x1f > xs:
            p1 = x1f - xs
            dx = x1f - x0f
            p1_2 = p1 * p1
            p1_3 = p1_2 * p1
            f_st = 0.25 * ks * (p1_3 * p1) / dx
            df_dx1 = 0.25 * ks * p1_3 * (4.0 * dx - p1) / (dx * dx)
            return f_st, df_dx1
        p0 = x0f - xs
        dx_neg = x0f - x1f
        p0_2 = p0 * p0
        p0_4 = p0_2 * p0_2
        f_st = 0.25 * ks * p0_4 / dx_neg
        df_dx1 = 0.25 * ks * p0_4 / (dx_neg * dx_neg)
        return f_st, df_dx1


@dataclass(frozen=True)
class PiezoCrystalResonator:
    """
    Continuum Curie-Lippmann Thickness-Mode Piezoelectric & Electrostrictive Acoustic Resonator:
      - Clamped dielectric + electrostrictive energy:
            U_diel(q_d, x) = 0.5 * (1.0 / C_0 - gamma_es * x) * q_d^2
        with exact 2D polynomial discrete gradient:
            v_bar_d = (1.0 / C_0 - gamma_es * x_bar) * q_d_bar,
            F_bar_es = 0.25 * gamma_es * (q_d0^2 + q_d1^2),
        satisfying v_bar_d * (q_d1 - q_d0) - F_bar_es * (x_1 - x_0) == U_diel(q_d1, x_1) - U_diel(q_d0, x_0).
      - Direct Curie polarization current & Converse Lippmann acoustic stress (flipped to +K_p v by
        Cauchy traction boundary integration by parts):
            i_tot = (q_d1 - q_d0)/dt + K_p * u_bar,
            (x_1 - x_0)/dt = u_bar,
            m_ac * (u_1 - u_0)/dt + b_ac * u_bar + k_m^E * x_bar - K_p * v_bar - F_bar_es = F_ext(t_mid).
      - Emergent Butterworth-Van Dyke (BVD) equivalent parameters (for gamma_es == 0, K_p != 0):
            L_m = m_ac / K_p^2,  C_m = K_p^2 / k_m^E,  R_m = b_ac / K_p^2,
            f_s = sqrt(k_m^E / m_ac) / (2*pi) < f_p = f_s * sqrt(1 + C_m / C_0),
            k_eff^2 = (f_p^2 - f_s^2) / f_p^2 = C_m / (C_0 + C_m) in (0, 1).
    """
    name: str
    n_pos: int
    n_neg: int
    c0: float
    k_piezo: float
    mass_kg: float
    k_mech: float
    b_visc: float
    gamma_es: float = 0.0
    v0: float = 0.0
    x0: float = 0.0
    u0: float = 0.0
    f_ext_fn: Optional[Callable[[float], float]] = None

    def __post_init__(self) -> None:
        if (
            self.c0 <= 0.0
            or self.mass_kg <= 0.0
            or self.k_mech <= 0.0
            or self.b_visc < 0.0
            or (1.0 / self.c0 - self.gamma_es * self.x0) <= 0.0
        ):
            raise ValueError(
                f"PiezoCrystalResonator '{self.name}' requires c0 > 0, mass_kg > 0, "
                f"k_mech > 0, b_visc >= 0, and 1/c0 - gamma_es*x0 > 0."
            )

    @property
    def l_motional(self) -> float:
        kp2 = self.k_piezo * self.k_piezo
        return (self.mass_kg / kp2) if kp2 > 0.0 else math.inf

    @property
    def c_motional(self) -> float:
        return (self.k_piezo * self.k_piezo) / self.k_mech

    @property
    def r_motional(self) -> float:
        kp2 = self.k_piezo * self.k_piezo
        return (self.b_visc / kp2) if kp2 > 0.0 else math.inf

    @property
    def f_series_hz(self) -> float:
        return math.sqrt(self.k_mech / self.mass_kg) / (2.0 * math.pi)

    @property
    def f_parallel_hz(self) -> float:
        kp2 = self.k_piezo * self.k_piezo
        return math.sqrt((self.k_mech + kp2 / self.c0) / self.mass_kg) / (2.0 * math.pi)

    @property
    def k_eff_sq(self) -> float:
        kp2 = self.k_piezo * self.k_piezo
        return kp2 / (self.k_mech * self.c0 + kp2)

    @property
    def q_factor(self) -> float:
        return (math.sqrt(self.mass_kg * self.k_mech) / self.b_visc) if self.b_visc > 0.0 else math.inf

    @property
    def q_d0(self) -> float:
        inv_c_eff = (1.0 / self.c0) - self.gamma_es * self.x0
        return self.v0 / inv_c_eff

    def f_ext(self, t: float) -> float:
        return 0.0 if self.f_ext_fn is None else float(self.f_ext_fn(float(t)))

    def impermeability(self, x: float) -> float:
        return (1.0 / self.c0) - self.gamma_es * float(x)

    def voltage_fn(self, q_d: float, x: float) -> float:
        return self.impermeability(x) * float(q_d)

    def u_diel_fn(self, q_d: float, x: float) -> float:
        qf = float(q_d)
        return 0.5 * self.impermeability(x) * (qf * qf)

    def u_mech_fn(self, x: float, u: float) -> float:
        xf, uf = float(x), float(u)
        return 0.5 * self.mass_kg * (uf * uf) + 0.5 * self.k_mech * (xf * xf)

    def v_d_bar_and_derivs(
        self, q0: float, x0: float, q1: float, x1: float
    ) -> Tuple[float, float, float]:
        """Returns (v_d_bar, dv_d_bar/dq1, dv_d_bar/dx1)."""
        q_bar = 0.5 * (float(q0) + float(q1))
        x_bar = 0.5 * (float(x0) + float(x1))
        imp_bar = (1.0 / self.c0) - self.gamma_es * x_bar
        v_bar = imp_bar * q_bar
        dv_dq1 = 0.5 * imp_bar
        dv_dx1 = -0.5 * self.gamma_es * q_bar
        return v_bar, dv_dq1, dv_dx1

    def f_es_bar_and_deriv(self, q0: float, q1: float) -> Tuple[float, float]:
        """Returns (F_es_bar, dF_es_bar/dq1)."""
        if self.gamma_es == 0.0:
            return 0.0, 0.0
        q0f, q1f = float(q0), float(q1)
        return 0.25 * self.gamma_es * (q0f * q0f + q1f * q1f), 0.5 * self.gamma_es * q1f


@dataclass(frozen=True)
class ElectrochemicalCell:
    """
    Faraday-Nernst-Butler-Volmer Intercalation Cell & Helmholtz Double-Layer Supercapacitor:
      - Stoichiometric Faraday intercalation statexi in (0, 1):
            Q_cap * (xi_1 - xi_0) = dt * i_F_bar
      - Boltzmann lattice-gas Nernst equilibrium potential & configurational chemical energy:
            E_ocv(xi) = E_0 + V_nernst * ln(xi / (1 - xi)),
            U_chem(xi) = Q_cap * [E_0 * xi + V_nernst * (xi * ln(xi) + (1 - xi) * ln(1 - xi) + ln(2))]
      - Eyring / Butler-Volmer charge-transfer activation kinetics (I_0 == 0 -> pure EDLC!):
            i_F(eta) = I_0 * [expm1(alpha_a * eta / V_bv) - expm1(-(1 - alpha_a) * eta / V_bv)],
            eta_bar  = v_dl_bar - E_ocv_bar(xi_0, xi_1)
      - Parallel Helmholtz electric double-layer C_dl > 0 & series electrolyte resistance R_s >= 0:
            v_term_bar = v_dl_bar + R_s * i_cell_bar,
            i_cell_bar = C_dl * (v_dl1 - v_dl0)/dt + i_F_bar.
      - Exact isothermal Second-Law Clausius entropy production at bath T_cell > 0:
            dS_echem = dt * (R_s * i_cell_bar^2 + eta_bar * i_F_bar) / T_cell >= 0.
    """
    name: str
    n_pos: int
    n_neg: int
    q_cap: float
    c_dl: float
    r_s: float = 0.50
    e0_ocv: float = 3.70
    v_nernst: Optional[float] = None
    i0_bv: float = 2.0e-3
    alpha_a: float = 0.50
    v_bv: Optional[float] = None
    soc0: float = 0.50
    t_cell: float = 298.15
    v_dl0: Optional[float] = None

    def __post_init__(self) -> None:
        if (
            self.q_cap <= 0.0
            or self.c_dl <= 0.0
            or self.r_s < 0.0
            or self.i0_bv < 0.0
            or not (0.0 < self.alpha_a < 1.0)
            or not (0.0 < self.soc0 < 1.0)
            or self.t_cell <= 0.0
        ):
            raise ValueError(
                f"ElectrochemicalCell '{self.name}' failed parameter positivity/domain validation."
            )
        vt_cell = (R_GAS_CONST * self.t_cell) / FARADAY_CONST
        vn = (2.0 * vt_cell) if self.v_nernst is None else float(self.v_nernst)
        vb = vt_cell if self.v_bv is None else float(self.v_bv)
        if vn < 0.0 or vb <= 0.0:
            raise ValueError(
                f"ElectrochemicalCell '{self.name}' requires v_nernst >= 0 and v_bv > 0."
            )
        object.__setattr__(self, "v_nernst", vn)
        object.__setattr__(self, "v_bv", vb)
        if self.v_dl0 is None:
            object.__setattr__(self, "v_dl0", float(self.e_ocv_fn(self.soc0)))
        else:
            object.__setattr__(self, "v_dl0", float(self.v_dl0))

    @property
    def is_pure_edlc(self) -> bool:
        return self.i0_bv == 0.0

    @property
    def alpha_c(self) -> float:
        return 1.0 - self.alpha_a

    @property
    def r_ct0(self) -> float:
        return (float(self.v_bv) / self.i0_bv) if self.i0_bv > 0.0 else math.inf

    def e_ocv_fn(self, xi: float) -> float:
        x = min(1.0 - 1.0e-12, max(1.0e-12, float(xi)))
        vn = float(self.v_nernst)
        if vn == 0.0:
            return self.e0_ocv
        return self.e0_ocv + vn * (math.log(x) - math.log1p(-x))

    def u_chem_fn(self, xi: float) -> float:
        x = min(1.0 - 1.0e-12, max(1.0e-12, float(xi)))
        h_mix = x * math.log(x) + (1.0 - x) * math.log1p(-x) + _LN2
        return self.q_cap * (self.e0_ocv * x + float(self.v_nernst) * h_mix)

    def eval_ocv_secant_and_deriv(self, xi0: float, xi1: float) -> Tuple[float, float]:
        return _eval_nernst_ocv_secant_and_deriv(
            float(xi0), float(xi1), self.e0_ocv, float(self.v_nernst)
        )

    def eval_bv_and_deriv(self, eta: float) -> Tuple[float, float]:
        if self.i0_bv == 0.0:
            return 0.0, 0.0
        vb = float(self.v_bv)
        ka = self.alpha_a / vb
        kc = (1.0 - self.alpha_a) / vb
        xa = ka * float(eta)
        xc = -kc * float(eta)
        if xa <= 500.0:
            ta = math.expm1(xa)
            dta = ka * math.exp(xa)
        else:
            e500 = math.exp(500.0)
            ta = e500 * (1.0 + (xa - 500.0)) - 1.0
            dta = ka * e500
        if xc <= 500.0:
            tc = math.expm1(xc)
            dtc = -kc * math.exp(xc)
        else:
            e500 = math.exp(500.0)
            tc = e500 * (1.0 + (xc - 500.0)) - 1.0
            dtc = -kc * e500
        return self.i0_bv * (ta - tc), self.i0_bv * (dta - dtc)


def _safe_pn_expm1_and_deriv(v: float, i_sat: float, v_te: float) -> Tuple[float, float]:
    """Overflow-safe C^1 Shockley exponential i_sat * expm1(v / v_te) linearly continued above x = 500."""
    if i_sat == 0.0:
        return 0.0, 0.0
    x = float(v) / float(v_te)
    if x <= 500.0:
        return i_sat * math.expm1(x), (i_sat / v_te) * math.exp(x)
    e500 = math.exp(500.0)
    return i_sat * (e500 * (1.0 + (x - 500.0)) - 1.0), (i_sat / v_te) * e500


@dataclass(frozen=True)
class OptoelectronicPN:
    """
    Shockley-Queisser / Wurfel Optoelectronic p-n Junction (Photovoltaic Solar Cell, LED & Optocoupler):
      - Radiative band-to-band & SRH non-radiative dark recombination channels:
            V_T = k_B * T_cell / q,
            i_rad(v_j) = I_{s,rad} * expm1(v_j / (eta_rad * V_T)),
            i_nr(v_j)  = I_{s,nr}  * expm1(v_j / (eta_nr  * V_T))
      - External illumination + galvanically isolated LED-to-photodiode optical coupling:
            i_ph_tot = i_ph_ext(t_mid) + opt_ctr * max(0, i_rad_src(v_j_src_bar))
      - Implicit-Midpoint MNA stage laws for (i_opto_bar, v_j_bar):
            v_j_bar + R_s * i_opto_bar - (e_pos - e_neg) = 0,
            (2 * C_j / dt) * (v_j_bar - v_j0) + G_sh * v_j_bar + i_rad(v_j_bar) + i_nr(v_j_bar)
                - i_ph_tot - i_opto_bar = 0
      - Exact discrete First-Law & Wurfel luminescent / thermal recombination split:
            P_led      = eta_eqe * v_j_bar * i_rad(v_j_bar)   if v_j_bar > 0 else 0,
            P_rec_heat = v_j_bar * (i_rad(v_j_bar) + i_nr(v_j_bar)) - P_led >= 0,
            P_photo    = v_j_bar * i_ph_tot,
            dS_opto    = dt * (R_s * i_opto_bar^2 + G_sh * v_j_bar^2 + P_rec_heat) / T_cell >= 0.
    """
    name: str
    n_pos: int
    n_neg: int
    i_s_rad: float = 1e-12
    eta_rad: float = 1.0
    i_s_nr: float = 1e-11
    eta_nr: float = 1.5
    c_j: float = 50e-12
    r_s: float = 0.25
    g_sh: float = 1e-6
    eta_eqe: float = 0.80
    t_cell: float = 300.0
    v_j0: float = 0.0
    i_ph_fn: Optional[Callable[[float], float]] = None
    opt_source_name: Optional[str] = None
    opt_ctr: float = 0.0

    def __post_init__(self) -> None:
        if (
            self.i_s_rad < 0.0
            or self.i_s_nr < 0.0
            or (self.i_s_rad + self.i_s_nr) <= 0.0
            or self.eta_rad <= 0.0
            or self.eta_nr <= 0.0
            or self.c_j < 0.0
            or self.r_s < 0.0
            or self.g_sh < 0.0
            or not (0.0 <= self.eta_eqe <= 1.0)
            or self.t_cell <= 0.0
            or self.opt_ctr < 0.0
        ):
            raise ValueError(
                f"OptoelectronicPN '{self.name}' failed parameter positivity/domain validation."
            )
        if self.opt_source_name is not None and self.opt_source_name == self.name:
            raise ValueError(
                f"OptoelectronicPN '{self.name}' cannot optically self-couple to itself."
            )

    @property
    def v_thermal(self) -> float:
        return (K_BOLTZMANN * self.t_cell) / E_CHARGE

    @property
    def v_te_rad(self) -> float:
        return self.eta_rad * self.v_thermal

    @property
    def v_te_nr(self) -> float:
        return self.eta_nr * self.v_thermal

    @property
    def v_te_lim(self) -> float:
        cands: List[float] = []
        if self.i_s_rad > 0.0:
            cands.append(self.v_te_rad)
        if self.i_s_nr > 0.0:
            cands.append(self.v_te_nr)
        return min(cands)

    @property
    def v_crit_lim(self) -> float:
        cands: List[float] = []
        if self.i_s_rad > 0.0:
            vtr = self.v_te_rad
            cands.append(vtr * math.log(max(1.0e-30, vtr / (math.sqrt(2.0) * self.i_s_rad))))
        if self.i_s_nr > 0.0:
            vtn = self.v_te_nr
            cands.append(vtn * math.log(max(1.0e-30, vtn / (math.sqrt(2.0) * self.i_s_nr))))
        return min(cands)

    def i_ph_ext(self, t: float) -> float:
        return 0.0 if self.i_ph_fn is None else float(self.i_ph_fn(float(t)))

    def eval_rad_and_deriv(self, v_j: float) -> Tuple[float, float]:
        return _safe_pn_expm1_and_deriv(float(v_j), self.i_s_rad, self.v_te_rad)

    def eval_nr_and_deriv(self, v_j: float) -> Tuple[float, float]:
        return _safe_pn_expm1_and_deriv(float(v_j), self.i_s_nr, self.v_te_nr)

    def i_rad(self, v_j: float) -> float:
        return self.eval_rad_and_deriv(v_j)[0]

    def i_nr(self, v_j: float) -> float:
        return self.eval_nr_and_deriv(v_j)[0]

    def small_signal_junc_conductance0(self) -> float:
        _, g_r0 = self.eval_rad_and_deriv(0.0)
        _, g_n0 = self.eval_nr_and_deriv(0.0)
        return self.g_sh + g_r0 + g_n0


@dataclass(frozen=True)
class HallGyrator:
    """
    Non-Reciprocal 2-Port Lorentz-Hall Gyrator (Tellegen 1948 / Onsager-Casimir B -> -B):
        i_1 = g_diag * v_1 + g_hall * v_2,
        i_2 = g_diag * v_2 - g_hall * v_1,
    with skew-symmetric Hall transconductance Y_H(g_hall)^T == Y_H(-g_hall) = -Y_H(g_hall),
    exact passive power p = v_1 * i_1 + v_2 * i_2 = g_diag * (v_1^2 + v_2^2) >= 0,
    and coil-less inductance synthesis L_eff = C_2 / g_hall^2 across Port 1 when Port 2 is
    loaded by capacitor C_2 (with g_diag == 0).
    """
    name: str
    u1: int
    v1: int
    u2: int
    v2: int
    g_hall: float
    g_diag: float = 0.0

    def __post_init__(self) -> None:
        if not math.isfinite(self.g_hall) or not math.isfinite(self.g_diag) or self.g_diag < 0.0:
            raise ValueError(
                f"HallGyrator '{self.name}' requires finite g_hall and finite g_diag >= 0."
            )

    def admittance_matrix_2x2(self) -> np.ndarray:
        return np.array(
            [
                [self.g_diag, self.g_hall],
                [-self.g_hall, self.g_diag],
            ],
            dtype=np.float64,
        )

    def port_currents(self, v1: float, v2: float) -> Tuple[float, float]:
        v1f, v2f = float(v1), float(v2)
        return (
            self.g_diag * v1f + self.g_hall * v2f,
            self.g_diag * v2f - self.g_hall * v1f,
        )

    def synthesized_inductance(self, c_port2: float) -> float:
        if self.g_hall == 0.0:
            return math.inf
        return float(c_port2) / (self.g_hall * self.g_hall)


@dataclass(frozen=True)
class ChiralCirculator3Port:
    """
    Non-Reciprocal 3-Port Chiral Circulator (Quantum-Hall Edge / Magneto-Ferrite Y-Junction):
        g_circ = 1 / r0_port,
        i_1 = g_diag * v_1 + g_circ * (v_2 - v_3),
        i_2 = g_diag * v_2 + g_circ * (v_3 - v_1),
        i_3 = g_diag * v_3 + g_circ * (v_1 - v_2).
    Under characteristic port impedance R_0 = r0_port (with g_diag == 0), its scattering matrix
    is the cyclic permutation S_{21} = S_{32} = S_{13} = 1 (all other S_{ij} == 0), routing
    100% of Port 1 -> Port 2 -> Port 3 -> Port 1 with v_1 i_1 + v_2 i_2 + v_3 i_3 == 0.
    """
    name: str
    u1: int
    v1: int
    u2: int
    v2: int
    u3: int
    v3: int
    r0_port: float = 50.0
    g_diag: float = 0.0

    def __post_init__(self) -> None:
        if (
            not math.isfinite(self.r0_port)
            or self.r0_port <= 0.0
            or not math.isfinite(self.g_diag)
            or self.g_diag < 0.0
        ):
            raise ValueError(
                f"ChiralCirculator3Port '{self.name}' requires r0_port > 0 and g_diag >= 0."
            )

    @property
    def g_circ(self) -> float:
        return 1.0 / self.r0_port

    def admittance_matrix_3x3(self) -> np.ndarray:
        gc = self.g_circ
        gd = self.g_diag
        return np.array(
            [
                [gd, gc, -gc],
                [-gc, gd, gc],
                [gc, -gc, gd],
            ],
            dtype=np.float64,
        )

    def port_currents(self, v1: float, v2: float, v3: float) -> Tuple[float, float, float]:
        v1f, v2f, v3f = float(v1), float(v2), float(v3)
        gc = self.g_circ
        gd = self.g_diag
        return (
            gd * v1f + gc * (v2f - v3f),
            gd * v2f + gc * (v3f - v1f),
            gd * v3f + gc * (v1f - v2f),
        )


@dataclass(frozen=True)
class ThermoelectricTEC:
    """
    Kelvin-Onsager Coupled Seebeck-Peltier-Thomson Thermoelectric Module (TEC Cooler & TEG Generator):
      - Logarithmic-mean junction temperature T_ln = T_ln(T_0, T_1) > 0 and Thomson-averaged Seebeck:
            alpha_bar = alpha_seebeck + 0.5 * alpha_thomson * (T_ln + T_amb),
            v_seebeck = alpha_bar * (T_amb - T_ln)
      - Electrical Ohm-Seebeck KVL & Active-Plate Calorimetry First Law:
            r_elec * i_te_bar + v_seebeck - v_term_bar = 0,
            (c_th / dt) * (T_1 - T_0) + alpha_bar * T_ln * i_te_bar - 0.5 * r_elec * i_te_bar^2
                + k_therm * (T_ln - T_amb) - P_heat_ext(t_mid) = 0
      - Ambient Heat-Sink Rejection & Exact Reversible Entropy Cancellation:
            dQ_sink = dt * (alpha_bar * T_amb * i_te_bar + 0.5 * r_elec * i_te_bar^2
                            + k_therm * (T_ln - T_amb)),
            dS_step = c_th * ln(T_1 / T_0) + dQ_sink / T_amb - dt * P_heat_ext(t_mid) / T_ln
                    = dt * [0.5 * r_elec * i_te_bar^2 * (1/T_ln + 1/T_amb)
                            + k_therm * (T_ln - T_amb)^2 / (T_ln * T_amb)] >= 0.
    """
    name: str
    n_pos: int
    n_neg: int
    alpha_seebeck: float
    r_elec: float
    k_therm: float
    c_th: float
    t_amb: float = 300.0
    t0: float = 300.0
    alpha_thomson: float = 0.0
    p_heat_fn: Optional[Callable[[float], float]] = None

    def __post_init__(self) -> None:
        if (
            not math.isfinite(self.alpha_seebeck)
            or not math.isfinite(self.alpha_thomson)
            or self.r_elec <= 0.0
            or self.k_therm < 0.0
            or self.c_th <= 0.0
            or self.t_amb <= 0.0
            or self.t0 <= 0.0
        ):
            raise ValueError(
                f"ThermoelectricTEC '{self.name}' requires r_elec > 0, k_therm >= 0, "
                f"c_th > 0, t_amb > 0, t0 > 0, and finite Seebeck/Thomson coefficients."
            )

    def alpha_eff(self, t_ln: float) -> float:
        return self.alpha_seebeck + 0.5 * self.alpha_thomson * (float(t_ln) + self.t_amb)

    def p_heat_ext(self, t: float) -> float:
        return 0.0 if self.p_heat_fn is None else float(self.p_heat_fn(float(t)))

    @property
    def z_figure_of_merit_amb(self) -> float:
        if self.k_therm <= 0.0:
            return math.inf
        a_amb = self.alpha_eff(self.t_amb)
        return (a_amb * a_amb) / (self.r_elec * self.k_therm)

    @property
    def zt_ambient(self) -> float:
        return self.z_figure_of_merit_amb * self.t_amb


@dataclass
class AxiomaticCircuit:
    """Directed multigraph of experimental linear, dual-nonlinear, coupled-magnetic, and hysteretic branches."""

    num_nodes: int = 0
    capacitors: List[Capacitor] = field(default_factory=list)
    nonlinear_capacitors: List[NonlinearCapacitor] = field(default_factory=list)
    inductors: List[Inductor] = field(default_factory=list)
    nonlinear_inductors: List[NonlinearInductor] = field(default_factory=list)
    resistors: List[Resistor] = field(default_factory=list)
    switches: List[TimeVaryingConductance] = field(default_factory=list)
    diodes: List[ShockleyDiode] = field(default_factory=list)
    voltage_sources: List[VoltageSource] = field(default_factory=list)
    current_sources: List[CurrentSource] = field(default_factory=list)
    _node_set: set[int] = field(default_factory=set)
    _next_internal_id: int = 1_000_001
    transformers: List[SaturatingTransformer] = field(default_factory=list)
    hysteretic_inductors: List[HystereticInductor] = field(default_factory=list)
    mosfets: List[SurfacePotentialMOSFET] = field(default_factory=list)
    memristors: List[IonDriftMemristor] = field(default_factory=list)
    transmission_lines: List[TransmissionLine] = field(default_factory=list)
    thermo_resistors: List[ThermoResistor] = field(default_factory=list)
    curie_inductors: List[ThermoCurieInductor] = field(default_factory=list)
    maxwell_planes_2d: List[MaxwellPlane2D] = field(default_factory=list)
    josephson_junctions: List[JosephsonJunction] = field(default_factory=list)
    lorentz_coils: List[LorentzVoiceCoil] = field(default_factory=list)
    electrostatic_mems: List[ElectrostaticMEMS] = field(default_factory=list)
    piezo_resonators: List[PiezoCrystalResonator] = field(default_factory=list)
    electrochemical_cells: List[ElectrochemicalCell] = field(default_factory=list)
    optoelectronic_pns: List[OptoelectronicPN] = field(default_factory=list)
    hall_gyrators: List[HallGyrator] = field(default_factory=list)
    chiral_circulators: List[ChiralCirculator3Port] = field(default_factory=list)
    thermoelectric_modules: List[ThermoelectricTEC] = field(default_factory=list)

    def _register_nodes(self, *nodes: int, allow_internal: bool = False) -> None:
        for n in nodes:
            if n < 0:
                raise ValueError(f"Node index must be >= 0 (0 is datum), got {n}.")
            if n > 0:
                self._node_set.add(int(n))
        self.num_nodes = len(self._node_set)

    def allocate_node(self) -> int:
        nid = self._next_internal_id
        self._next_internal_id += 1
        self._node_set.add(nid)
        self.num_nodes = len(self._node_set)
        return nid

    def node_index_map(self) -> dict[int, int]:
        return {nid: idx for idx, nid in enumerate(sorted(self._node_set))}

    def all_transformer_windings(self) -> List[TransformerWinding]:
        return [w for tx in self.transformers for w in tx.windings]

    def add_capacitor(
        self, name: str, n_pos: int, n_neg: int, capacitance: float, v0: float = 0.0
    ) -> Capacitor:
        self._register_nodes(n_pos, n_neg)
        elem = Capacitor(name, n_pos, n_neg, float(capacitance), float(v0))
        self.capacitors.append(elem)
        return elem

    def add_nonlinear_capacitor(self, elem: NonlinearCapacitor) -> NonlinearCapacitor:
        self._register_nodes(elem.n_pos, elem.n_neg)
        self.nonlinear_capacitors.append(elem)
        return elem

    def add_ferroelectric_capacitor(
        self, name: str, n_pos: int, n_neg: int, c0: float, alpha: float, v0: float = 0.0
    ) -> NonlinearCapacitor:
        return self.add_nonlinear_capacitor(
            NonlinearCapacitor.ferroelectric_cubic(name, n_pos, n_neg, c0, alpha, v0=v0)
        )

    def add_varactor(
        self, name: str, n_pos: int, n_neg: int, cj0: float, phi_bi: float = 0.7, v0: float = 0.0
    ) -> NonlinearCapacitor:
        return self.add_nonlinear_capacitor(
            NonlinearCapacitor.pn_depletion_varactor(name, n_pos, n_neg, cj0, phi_bi=phi_bi, v0=v0)
        )

    def add_nonlinear_inductor(self, elem: NonlinearInductor) -> NonlinearInductor:
        self._register_nodes(elem.n_pos, elem.n_neg)
        self.nonlinear_inductors.append(elem)
        return elem

    def add_tanh_inductor(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        l_inf: float,
        phi_sat: float,
        i_sat: float,
        i0: float = 0.0,
    ) -> NonlinearInductor:
        return self.add_nonlinear_inductor(
            NonlinearInductor.tanh_ferromagnetic(name, n_pos, n_neg, l_inf, phi_sat, i_sat, i0=i0)
        )

    def add_langevin_inductor(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        l_inf: float,
        phi_sat: float,
        i_sat: float,
        i0: float = 0.0,
    ) -> NonlinearInductor:
        return self.add_nonlinear_inductor(
            NonlinearInductor.langevin_ferromagnetic(name, n_pos, n_neg, l_inf, phi_sat, i_sat, i0=i0)
        )

    def add_saturating_transformer(self, elem: SaturatingTransformer) -> SaturatingTransformer:
        for w in elem.windings:
            self._register_nodes(w.n_pos, w.n_neg)
        self.transformers.append(elem)
        return elem

    def add_tanh_transformer(self, name: str, *args, **kwargs) -> SaturatingTransformer:
        return self.add_saturating_transformer(SaturatingTransformer.tanh_core(name, *args, **kwargs))

    def add_langevin_transformer(self, name: str, *args, **kwargs) -> SaturatingTransformer:
        return self.add_saturating_transformer(SaturatingTransformer.langevin_core(name, *args, **kwargs))

    def add_hysteretic_inductor(self, elem: HystereticInductor) -> HystereticInductor:
        self._register_nodes(elem.n_pos, elem.n_neg)
        self.hysteretic_inductors.append(elem)
        return elem

    def add_tanh_hysteretic_inductor(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        l_inf: float,
        phi_an: float,
        i_sat: float,
        l_p: Optional[Sequence[float]] = None,
        i_c: Optional[Sequence[float]] = None,
        i0: float = 0.0,
        z0: Optional[Sequence[float]] = None,
        *,
        domains: Optional[Sequence[Tuple[float, float]]] = None,
        g_eddy: float = 0.0,
        g_exc: float = 0.0,
        v_exc_ref: float = 0.05,
    ) -> HystereticInductor:
        return self.add_hysteretic_inductor(
            HystereticInductor.tanh_barkhausen(
                name,
                n_pos,
                n_neg,
                l_inf,
                phi_an,
                i_sat,
                l_p,
                i_c,
                i0=i0,
                z0=z0,
                domains=domains,
                g_eddy=g_eddy,
                g_exc=g_exc,
                v_exc_ref=v_exc_ref,
            )
        )

    def add_langevin_hysteretic_inductor(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        l_inf: float,
        phi_an: float,
        i_sat: float,
        l_p: Optional[Sequence[float]] = None,
        i_c: Optional[Sequence[float]] = None,
        i0: float = 0.0,
        z0: Optional[Sequence[float]] = None,
        *,
        domains: Optional[Sequence[Tuple[float, float]]] = None,
        g_eddy: float = 0.0,
        g_exc: float = 0.0,
        v_exc_ref: float = 0.05,
    ) -> HystereticInductor:
        return self.add_hysteretic_inductor(
            HystereticInductor.langevin_barkhausen(
                name,
                n_pos,
                n_neg,
                l_inf,
                phi_an,
                i_sat,
                l_p,
                i_c,
                i0=i0,
                z0=z0,
                domains=domains,
                g_eddy=g_eddy,
                g_exc=g_exc,
                v_exc_ref=v_exc_ref,
            )
        )

    def add_mosfet(
        self,
        name: str,
        gate: int,
        drain: int,
        source: int,
        kp: float = 2e-2,
        v_th: float = 1.2,
        v_soft: float = 0.08,
    ) -> SurfacePotentialMOSFET:
        self._register_nodes(gate, drain, source)
        elem = SurfacePotentialMOSFET(
            name, int(gate), int(drain), int(source), float(kp), float(v_th), float(v_soft)
        )
        self.mosfets.append(elem)
        return elem

    def add_surface_potential_mosfet(
        self,
        name: str,
        gate: int,
        drain: int,
        source: int,
        kp: float = 2e-2,
        v_th: float = 1.2,
        v_soft: float = 0.08,
    ) -> SurfacePotentialMOSFET:
        return self.add_mosfet(name, gate, drain, source, kp=kp, v_th=v_th, v_soft=v_soft)

    def add_memristor(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        r_on: float = 100.0,
        r_off: float = 16000.0,
        q_sat: float = 5e-5,
        q0: float = 0.0,
    ) -> IonDriftMemristor:
        self._register_nodes(n_pos, n_neg)
        elem = IonDriftMemristor(
            name, int(n_pos), int(n_neg), float(r_on), float(r_off), float(q_sat), float(q0)
        )
        self.memristors.append(elem)
        return elem

    def add_ion_drift_memristor(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        r_on: float = 100.0,
        r_off: float = 16000.0,
        q_sat: float = 5e-5,
        q0: float = 0.0,
    ) -> IonDriftMemristor:
        return self.add_memristor(name, n_pos, n_neg, r_on=r_on, r_off=r_off, q_sat=q_sat, q0=q0)

    def add_transmission_line(
        self,
        name: str,
        u_in: int,
        v_in: int,
        u_out: int,
        v_out: int,
        length_m: float,
        l_per_m: float,
        c_per_m: float,
        r_per_m: float = 0.0,
        g_per_m: float = 0.0,
        num_cells: int = 32,
        v0: float = 0.0,
        i0: float = 0.0,
    ) -> TransmissionLine:
        """
        Compiles an M-cell distributed Maxwell waveguide into M cascaded symmetric T-cells of
        Inductor, Capacitor, and optional series/shunt Resistor branches inside AxiomaticCircuit.
        """
        self._register_nodes(u_in, v_in, u_out, v_out)
        M = int(num_cells)
        # Validate parameters first via prototype instance
        _ = TransmissionLine(
            name,
            int(u_in),
            int(v_in),
            int(u_out),
            int(v_out),
            float(length_m),
            float(l_per_m),
            float(c_per_m),
            float(r_per_m),
            float(g_per_m),
            M,
        )
        dx = float(length_m) / float(M)
        l_cell = float(l_per_m) * dx
        c_cell = float(c_per_m) * dx
        r_cell = float(r_per_m) * dx
        g_cell = float(g_per_m) * dx

        split_return = int(v_in) != int(v_out)
        rail_scale = 0.5 if split_return else 1.0

        top_mids = [self.allocate_node() for _ in range(M)]
        bot_mids = [self.allocate_node() for _ in range(M)] if split_return else [int(v_in)] * M

        top_ind_idx: List[int] = []
        bot_ind_idx: List[int] = []
        cap_idx: List[int] = []
        res_idx: List[int] = []

        def _add_rail_arm(arm_label: str, n_a: int, n_b: int, seg_factor: float, i_init: float, idx_store: List[int]) -> None:
            l_seg = rail_scale * seg_factor * l_cell
            r_seg = rail_scale * seg_factor * r_cell
            if r_seg > 0.0:
                n_internal = self.allocate_node()
                res_idx.append(len(self.resistors))
                self.add_resistor(f"{name}_{arm_label}_R", n_a, n_internal, r_seg)
                idx_store.append(len(self.inductors))
                self.add_inductor(f"{name}_{arm_label}_L", n_internal, n_b, l_seg, i0=i_init)
            else:
                idx_store.append(len(self.inductors))
                self.add_inductor(f"{name}_{arm_label}_L", n_a, n_b, l_seg, i0=i_init)

        # Top signal conductor M+1 symmetric T-cascade arms: [0.5, 1.0, ..., 1.0, 0.5] * rail_scale * L_cell
        top_chain = [int(u_in)] + top_mids + [int(u_out)]
        for k in range(M + 1):
            fac = 0.5 if (k == 0 or k == M) else 1.0
            _add_rail_arm(f"top{k}", top_chain[k], top_chain[k + 1], fac, float(i0), top_ind_idx)

        # Return conductor M+1 symmetric T-cascade arms when v_in != v_out (oriented v_out -> v_in or v_in -> v_out)
        if split_return:
            bot_chain = [int(v_in)] + bot_mids + [int(v_out)]
            for k in range(M + 1):
                fac = 0.5 if (k == 0 or k == M) else 1.0
                _add_rail_arm(f"bot{k}", bot_chain[k], bot_chain[k + 1], fac, -float(i0), bot_ind_idx)

        # M transverse dielectric shunt capacitors (and optional dielectric leakage conductances)
        for m in range(M):
            cap_idx.append(len(self.capacitors))
            self.add_capacitor(f"{name}_C{m}", top_mids[m], bot_mids[m], c_cell, v0=float(v0))
            if g_cell > 0.0:
                res_idx.append(len(self.resistors))
                self.add_resistor(f"{name}_G{m}", top_mids[m], bot_mids[m], 1.0 / g_cell)

        tl = TransmissionLine(
            name=name,
            u_in=int(u_in),
            v_in=int(v_in),
            u_out=int(u_out),
            v_out=int(v_out),
            length_m=float(length_m),
            l_per_m=float(l_per_m),
            c_per_m=float(c_per_m),
            r_per_m=float(r_per_m),
            g_per_m=float(g_per_m),
            num_cells=M,
            top_ind_indices=tuple(top_ind_idx),
            bot_ind_indices=tuple(bot_ind_idx),
            cap_indices=tuple(cap_idx),
            res_indices=tuple(res_idx),
            top_mid_nodes=tuple(top_mids),
            bot_mid_nodes=tuple(bot_mids) if split_return else (),
        )
        self.transmission_lines.append(tl)
        return tl

    def add_coaxial_transmission_line(
        self,
        name: str,
        u_in: int,
        v_in: int,
        u_out: int,
        v_out: int,
        length_m: float,
        inner_radius_m: float,
        outer_radius_m: float,
        eps_r: float = 2.25,
        r_per_m: float = 0.0,
        g_per_m: float = 0.0,
        num_cells: int = 32,
        v0: float = 0.0,
        i0: float = 0.0,
    ) -> TransmissionLine:
        l_per_m, c_per_m = TransmissionLine.coaxial_parameters(
            inner_radius_m=inner_radius_m,
            outer_radius_m=outer_radius_m,
            eps_r=eps_r,
        )
        return self.add_transmission_line(
            name=name,
            u_in=u_in,
            v_in=v_in,
            u_out=u_out,
            v_out=v_out,
            length_m=length_m,
            l_per_m=l_per_m,
            c_per_m=c_per_m,
            r_per_m=r_per_m,
            g_per_m=g_per_m,
            num_cells=num_cells,
            v0=v0,
            i0=i0,
        )

    def add_shockley_diode(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        i_sat: float = 1e-12,
        n_ideality: float = 1.0,
        v_thermal: float = V_THERMAL_300K,
    ) -> ShockleyDiode:
        self._register_nodes(n_pos, n_neg)
        elem = ShockleyDiode(name, n_pos, n_neg, float(i_sat), float(n_ideality), float(v_thermal))
        self.diodes.append(elem)
        return elem

    def add_inductor(
        self, name: str, n_pos: int, n_neg: int, inductance: float, i0: float = 0.0
    ) -> Inductor:
        self._register_nodes(n_pos, n_neg)
        elem = Inductor(name, n_pos, n_neg, float(inductance), float(i0))
        self.inductors.append(elem)
        return elem

    def add_resistor(
        self, name: str, n_pos: int, n_neg: int, resistance: float, *, is_radiation: bool = False
    ) -> Resistor:
        self._register_nodes(n_pos, n_neg)
        elem = Resistor(name, n_pos, n_neg, float(resistance), bool(is_radiation))
        self.resistors.append(elem)
        return elem

    def add_thermo_resistor(self, elem: ThermoResistor) -> ThermoResistor:
        self._register_nodes(elem.n_pos, elem.n_neg)
        self.thermo_resistors.append(elem)
        return elem

    def add_ptc_thermo_resistor(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        r_ref: float,
        alpha_tcr: float = 0.02,
        c_th: float = 1.0e-4,
        g_th: float = 2.0e-3,
        t_ref: float = 300.0,
        t_amb: float = 300.0,
        t0: float = 300.0,
        *,
        r_min: float = 0.0,
        r_jump: float = 0.0,
        t_knee: float = 360.0,
        dt_knee: float = 10.0,
    ) -> ThermoResistor:
        return self.add_thermo_resistor(
            ThermoResistor.ptc(
                name=name,
                n_pos=n_pos,
                n_neg=n_neg,
                r_ref=r_ref,
                alpha_tcr=alpha_tcr,
                c_th=c_th,
                g_th=g_th,
                t_ref=t_ref,
                t_amb=t_amb,
                t0=t0,
                r_min=r_min,
                r_jump=r_jump,
                t_knee=t_knee,
                dt_knee=dt_knee,
            )
        )

    def add_ntc_thermo_resistor(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        r_ref: float,
        b_kelvin: float = 3500.0,
        c_th: float = 1.0e-4,
        g_th: float = 2.0e-3,
        t_ref: float = 300.0,
        t_amb: float = 300.0,
        t0: float = 300.0,
        *,
        r_inf: float = 0.0,
    ) -> ThermoResistor:
        return self.add_thermo_resistor(
            ThermoResistor.ntc(
                name=name,
                n_pos=n_pos,
                n_neg=n_neg,
                r_ref=r_ref,
                b_kelvin=b_kelvin,
                c_th=c_th,
                g_th=g_th,
                t_ref=t_ref,
                t_amb=t_amb,
                t0=t0,
                r_inf=r_inf,
            )
        )

    def add_curie_thermo_inductor(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        l_inf: float,
        phi_sat0: float,
        i_sat: float,
        t_curie: float = 360.0,
        dt_curie: float = 12.0,
        c_th: float = 1.0e-4,
        g_th: float = 2.0e-3,
        t_amb: float = 300.0,
        i0: float = 0.0,
        t0: float = 300.0,
        *,
        g_eddy: float = 0.0,
        theta_min: float = 1.0e-3,
    ) -> ThermoCurieInductor:
        self._register_nodes(n_pos, n_neg)
        elem = ThermoCurieInductor(
            name=name,
            n_pos=int(n_pos),
            n_neg=int(n_neg),
            l_inf=float(l_inf),
            phi_sat0=float(phi_sat0),
            i_sat=float(i_sat),
            t_curie=float(t_curie),
            dt_curie=float(dt_curie),
            c_th=float(c_th),
            g_th=float(g_th),
            t_amb=float(t_amb),
            i0=float(i0),
            t0=float(t0),
            g_eddy=float(g_eddy),
            theta_min=float(theta_min),
        )
        self.curie_inductors.append(elem)
        return elem

    def add_maxwell_plane_2d(
        self,
        name: str,
        length_x: float,
        length_y: float,
        plate_gap_d: float,
        eps_r: float = 4.0,
        r_sheet: float = 0.0,
        nx: int = 8,
        ny: int = 8,
        ports: Sequence[Union[MaxwellPlanePort, Tuple[str, int, int, int, int]]] = (),
        radiating_edges: bool = True,
        *,
        mu_r: float = 1.0,
        v0: float = 0.0,
        ac_coupled_radiation: bool = True,
        aperture_cap_ratio: float = 1.0,
        port_via_inductance: Optional[float] = None,
    ) -> MaxwellPlane2D:
        """
        Compiles a 2D N_x x N_y staggered Yee parallel-plate waveguide / PCB cavity plane with
        top plate grid, finite-inductance bottom return-plane grid, Biot-Savart port vias, and
        optional Silver-Muller matched perimeter radiation conductances tracked in Q_rad2d.
        """
        parsed_ports: List[MaxwellPlanePort] = []
        for item in ports:
            if isinstance(item, MaxwellPlanePort):
                p_obj = MaxwellPlanePort(
                    str(item.port_name), int(item.ix), int(item.iy), int(item.n_top), int(item.n_bot)
                )
            else:
                p_name, p_ix, p_iy, p_top, p_bot = item
                p_obj = MaxwellPlanePort(str(p_name), int(p_ix), int(p_iy), int(p_top), int(p_bot))
            self._register_nodes(p_obj.n_top, p_obj.n_bot)
            parsed_ports.append(p_obj)

        nx_i, ny_i = int(nx), int(ny)
        proto = MaxwellPlane2D(
            name=name,
            length_x=float(length_x),
            length_y=float(length_y),
            plate_gap_d=float(plate_gap_d),
            eps_r=float(eps_r),
            r_sheet=float(r_sheet),
            nx=nx_i,
            ny=ny_i,
            ports=tuple(parsed_ports),
            radiating_edges=bool(radiating_edges),
            mu_r=float(mu_r),
            ac_coupled_radiation=bool(ac_coupled_radiation),
        )
        if aperture_cap_ratio <= 0.0:
            raise ValueError(f"MaxwellPlane2D '{name}' requires aperture_cap_ratio > 0.")

        dx, dy = proto.dx, proto.dy
        l_sq, c_sq, eta = proto.l_sq, proto.c_sq, proto.eta_sheet
        c_cell = proto.c_cell
        lx_cell, ly_cell = proto.lx_cell, proto.ly_cell
        rx_cell = float(r_sheet) * (dx / dy)
        ry_cell = float(r_sheet) * (dy / dx)
        g_rad_x = dy / eta
        g_rad_y = dx / eta

        l_via = (0.20 * l_sq) if port_via_inductance is None else float(port_via_inductance)
        if l_via <= 0.0:
            raise ValueError(f"MaxwellPlane2D '{name}' requires port_via_inductance > 0.")

        top_grid = [[self.allocate_node() for _ in range(ny_i)] for _ in range(nx_i)]
        bot_grid = [[self.allocate_node() for _ in range(ny_i)] for _ in range(nx_i)]

        cell_cap_idx: List[int] = []
        ap_cap_idx: List[int] = []
        ind_idx: List[int] = []
        sheet_res_idx: List[int] = []
        rad_res_idx: List[int] = []

        def _add_sheet_arm(label: str, n_a: int, n_b: int, l_arm: float, r_arm: float) -> None:
            if r_arm > 0.0:
                n_mid = self.allocate_node()
                sheet_res_idx.append(len(self.resistors))
                self.add_resistor(f"{name}_{label}_R", n_a, n_mid, r_arm)
                ind_idx.append(len(self.inductors))
                self.add_inductor(f"{name}_{label}_L", n_mid, n_b, l_arm, i0=0.0)
            else:
                ind_idx.append(len(self.inductors))
                self.add_inductor(f"{name}_{label}_L", n_a, n_b, l_arm, i0=0.0)

        for ix in range(nx_i):
            for iy in range(ny_i):
                cell_cap_idx.append(len(self.capacitors))
                self.add_capacitor(
                    f"{name}_Cc_{ix}_{iy}", top_grid[ix][iy], bot_grid[ix][iy], c_cell, v0=float(v0)
                )
                if ix + 1 < nx_i:
                    _add_sheet_arm(
                        f"tx_{ix}_{iy}", top_grid[ix][iy], top_grid[ix + 1][iy], 0.5 * lx_cell, 0.5 * rx_cell
                    )
                    _add_sheet_arm(
                        f"bx_{ix}_{iy}", bot_grid[ix][iy], bot_grid[ix + 1][iy], 0.5 * lx_cell, 0.5 * rx_cell
                    )
                if iy + 1 < ny_i:
                    _add_sheet_arm(
                        f"ty_{ix}_{iy}", top_grid[ix][iy], top_grid[ix][iy + 1], 0.5 * ly_cell, 0.5 * ry_cell
                    )
                    _add_sheet_arm(
                        f"by_{ix}_{iy}", bot_grid[ix][iy], bot_grid[ix][iy + 1], 0.5 * ly_cell, 0.5 * ry_cell
                    )

                if radiating_edges:
                    g_edge = 0.0
                    if ix == 0 or ix == nx_i - 1:
                        g_edge += g_rad_x
                    if iy == 0 or iy == ny_i - 1:
                        g_edge += g_rad_y
                    if g_edge > 0.0:
                        if ac_coupled_radiation:
                            n_ap = self.allocate_node()
                            ap_cap_idx.append(len(self.capacitors))
                            self.add_capacitor(
                                f"{name}_Cap_{ix}_{iy}",
                                top_grid[ix][iy],
                                n_ap,
                                float(aperture_cap_ratio) * c_cell,
                                v0=float(v0),
                            )
                            rad_res_idx.append(len(self.resistors))
                            self.add_resistor(
                                f"{name}_Rrad_{ix}_{iy}",
                                n_ap,
                                bot_grid[ix][iy],
                                1.0 / g_edge,
                                is_radiation=True,
                            )
                        else:
                            rad_res_idx.append(len(self.resistors))
                            self.add_resistor(
                                f"{name}_Rrad_{ix}_{iy}",
                                top_grid[ix][iy],
                                bot_grid[ix][iy],
                                1.0 / g_edge,
                                is_radiation=True,
                            )

        for p in parsed_ports:
            ind_idx.append(len(self.inductors))
            self.add_inductor(
                f"{name}_{p.port_name}_Ltop", p.n_top, top_grid[p.ix][p.iy], 0.5 * l_via, i0=0.0
            )
            ind_idx.append(len(self.inductors))
            self.add_inductor(
                f"{name}_{p.port_name}_Lbot", bot_grid[p.ix][p.iy], p.n_bot, 0.5 * l_via, i0=0.0
            )

        plane = MaxwellPlane2D(
            name=name,
            length_x=float(length_x),
            length_y=float(length_y),
            plate_gap_d=float(plate_gap_d),
            eps_r=float(eps_r),
            r_sheet=float(r_sheet),
            nx=nx_i,
            ny=ny_i,
            ports=tuple(parsed_ports),
            radiating_edges=bool(radiating_edges),
            mu_r=float(mu_r),
            ac_coupled_radiation=bool(ac_coupled_radiation),
            top_nodes=tuple(tuple(row) for row in top_grid),
            bot_nodes=tuple(tuple(row) for row in bot_grid),
            cell_cap_indices=tuple(cell_cap_idx),
            aperture_cap_indices=tuple(ap_cap_idx),
            ind_indices=tuple(ind_idx),
            sheet_res_indices=tuple(sheet_res_idx),
            rad_res_indices=tuple(rad_res_idx),
        )
        self.maxwell_planes_2d.append(plane)
        return plane

    def add_voltage_source(
        self, name: str, n_pos: int, n_neg: int, waveform: Callable[[float], float]
    ) -> VoltageSource:
        self._register_nodes(n_pos, n_neg)
        elem = VoltageSource(name, n_pos, n_neg, waveform)
        self.voltage_sources.append(elem)
        return elem

    def add_current_source(
        self, name: str, n_pos: int, n_neg: int, waveform: Callable[[float], float]
    ) -> CurrentSource:
        self._register_nodes(n_pos, n_neg)
        elem = CurrentSource(name, n_pos, n_neg, waveform)
        self.current_sources.append(elem)
        return elem

    def add_physical_wire(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        length_m: float,
        radius_m: float,
        resistance: float = 0.0,
        mu_r: float = 1.0,
        carrier_density: float = N_E_COPPER,
        i0: float = 0.0,
    ) -> Tuple[Optional[Resistor], Inductor]:
        self._register_nodes(n_pos, n_neg)
        l_total = AxiomaticLoopValidator.physical_wire_inductance(
            length_m=length_m,
            radius_m=radius_m,
            mu_r=mu_r,
            carrier_density=carrier_density,
        )
        if resistance == 0.0:
            ind = self.add_inductor(f"{name}_L", n_pos, n_neg, l_total, i0=i0)
            return None, ind
        n_mid = self.allocate_node()
        self._register_nodes(n_mid, allow_internal=True)
        res = Resistor(f"{name}_R", n_pos, n_mid, float(resistance))
        self.resistors.append(res)
        ind = Inductor(f"{name}_L", n_mid, n_neg, float(l_total), float(i0))
        self.inductors.append(ind)
        return res, ind

    def add_physical_switch(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        t_close: float,
        r_on: float = 1e-3,
        r_off: float = 1e9,
        tau_transition: float = 1e-8,
        length_m: float = 0.05,
        radius_m: float = 5e-4,
        closed_initially: bool = False,
    ) -> Tuple[TimeVaryingConductance, Inductor]:
        self._register_nodes(n_pos, n_neg)
        n_mid = self.allocate_node()
        g_on, g_off = 1.0 / r_on, 1.0 / r_off

        def g_profile(t: float) -> float:
            s = 0.5 * (1.0 + np.tanh((t - t_close) / tau_transition))
            if closed_initially:
                return float(g_on + (g_off - g_on) * s)
            return float(g_off + (g_on - g_off) * s)

        sw = TimeVaryingConductance(f"{name}_G", n_pos, n_mid, g_profile)
        self.switches.append(sw)
        l_wire = AxiomaticLoopValidator.physical_wire_inductance(length_m, radius_m)
        self._register_nodes(n_mid, allow_internal=True)
        ind = Inductor(f"{name}_L", n_mid, n_neg, float(l_wire), 0.0)
        self.inductors.append(ind)
        return sw, ind

    def add_josephson_junction(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        i_crit: float,
        c_j: float = 0.0,
        g_n: float = 0.0,
        phi0_rad: float = 0.0,
        v0: float = 0.0,
    ) -> JosephsonJunction:
        self._register_nodes(n_pos, n_neg)
        elem = JosephsonJunction(
            name=name,
            n_pos=int(n_pos),
            n_neg=int(n_neg),
            i_crit=float(i_crit),
            c_j=float(c_j),
            g_n=float(g_n),
            phi0_rad=float(phi0_rad),
            v0=float(v0),
        )
        self.josephson_junctions.append(elem)
        return elem

    def add_lorentz_transducer(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        l_elec: float,
        r_elec: float,
        k_bl: float,
        mass_kg: float,
        k_spring: float,
        b_visc: float,
        x0: float = 0.0,
        u0: float = 0.0,
        i0: float = 0.0,
        f_ext_fn: Optional[Callable[[float], float]] = None,
    ) -> LorentzVoiceCoil:
        self._register_nodes(n_pos, n_neg)
        elem = LorentzVoiceCoil(
            name=name,
            n_pos=int(n_pos),
            n_neg=int(n_neg),
            l_elec=float(l_elec),
            r_elec=float(r_elec),
            k_bl=float(k_bl),
            mass_kg=float(mass_kg),
            k_spring=float(k_spring),
            b_visc=float(b_visc),
            x0=float(x0),
            u0=float(u0),
            i0=float(i0),
            f_ext_fn=f_ext_fn,
        )
        self.lorentz_coils.append(elem)
        return elem

    def add_lorentz_voice_coil(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        l_elec: float,
        r_elec: float,
        k_bl: float,
        mass_kg: float,
        k_spring: float,
        b_visc: float,
        x0: float = 0.0,
        u0: float = 0.0,
        i0: float = 0.0,
        f_ext_fn: Optional[Callable[[float], float]] = None,
    ) -> LorentzVoiceCoil:
        return self.add_lorentz_transducer(
            name=name,
            n_pos=n_pos,
            n_neg=n_neg,
            l_elec=l_elec,
            r_elec=r_elec,
            k_bl=k_bl,
            mass_kg=mass_kg,
            k_spring=k_spring,
            b_visc=b_visc,
            x0=x0,
            u0=u0,
            i0=i0,
            f_ext_fn=f_ext_fn,
        )

    def add_electrostatic_mems(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        c0: float,
        gap0_m: float,
        mass_kg: float,
        k_spring: float,
        b_visc: float,
        x_stop_ratio: float = 0.90,
        k_stop: Optional[float] = None,
        v0: float = 0.0,
        x0: float = 0.0,
        u0: float = 0.0,
    ) -> ElectrostaticMEMS:
        self._register_nodes(n_pos, n_neg)
        elem = ElectrostaticMEMS(
            name=name,
            n_pos=int(n_pos),
            n_neg=int(n_neg),
            c0=float(c0),
            gap0_m=float(gap0_m),
            mass_kg=float(mass_kg),
            k_spring=float(k_spring),
            b_visc=float(b_visc),
            x_stop_ratio=float(x_stop_ratio),
            k_stop=k_stop,
            v0=float(v0),
            x0=float(x0),
            u0=float(u0),
        )
        self.electrostatic_mems.append(elem)
        return elem

    def add_piezo_resonator(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        c0: float,
        k_piezo: float,
        mass_kg: float,
        k_mech: float,
        b_visc: float,
        gamma_es: float = 0.0,
        v0: float = 0.0,
        x0: float = 0.0,
        u0: float = 0.0,
        f_ext_fn: Optional[Callable[[float], float]] = None,
    ) -> PiezoCrystalResonator:
        self._register_nodes(n_pos, n_neg)
        elem = PiezoCrystalResonator(
            name=name,
            n_pos=int(n_pos),
            n_neg=int(n_neg),
            c0=float(c0),
            k_piezo=float(k_piezo),
            mass_kg=float(mass_kg),
            k_mech=float(k_mech),
            b_visc=float(b_visc),
            gamma_es=float(gamma_es),
            v0=float(v0),
            x0=float(x0),
            u0=float(u0),
            f_ext_fn=f_ext_fn,
        )
        self.piezo_resonators.append(elem)
        return elem

    def add_electrochemical_cell(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        q_cap: float,
        c_dl: float,
        r_s: float = 0.50,
        e0_ocv: float = 3.70,
        v_nernst: Optional[float] = None,
        i0_bv: float = 2.0e-3,
        alpha_a: float = 0.50,
        v_bv: Optional[float] = None,
        soc0: float = 0.50,
        t_cell: float = 298.15,
        v_dl0: Optional[float] = None,
    ) -> ElectrochemicalCell:
        self._register_nodes(n_pos, n_neg)
        elem = ElectrochemicalCell(
            name=name,
            n_pos=int(n_pos),
            n_neg=int(n_neg),
            q_cap=float(q_cap),
            c_dl=float(c_dl),
            r_s=float(r_s),
            e0_ocv=float(e0_ocv),
            v_nernst=v_nernst,
            i0_bv=float(i0_bv),
            alpha_a=float(alpha_a),
            v_bv=v_bv,
            soc0=float(soc0),
            t_cell=float(t_cell),
            v_dl0=v_dl0,
        )
        self.electrochemical_cells.append(elem)
        return elem

    def add_optoelectronic_diode(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        i_s_rad: float = 1e-12,
        eta_rad: float = 1.0,
        i_s_nr: float = 1e-11,
        eta_nr: float = 1.5,
        c_j: float = 50e-12,
        r_s: float = 0.25,
        g_sh: float = 1e-6,
        eta_eqe: float = 0.80,
        t_cell: float = 300.0,
        v_j0: float = 0.0,
        i_ph_fn: Optional[Callable[[float], float]] = None,
        opt_source_name: Optional[str] = None,
        opt_ctr: float = 0.0,
    ) -> OptoelectronicPN:
        self._register_nodes(n_pos, n_neg)
        elem = OptoelectronicPN(
            name=name,
            n_pos=int(n_pos),
            n_neg=int(n_neg),
            i_s_rad=float(i_s_rad),
            eta_rad=float(eta_rad),
            i_s_nr=float(i_s_nr),
            eta_nr=float(eta_nr),
            c_j=float(c_j),
            r_s=float(r_s),
            g_sh=float(g_sh),
            eta_eqe=float(eta_eqe),
            t_cell=float(t_cell),
            v_j0=float(v_j0),
            i_ph_fn=i_ph_fn,
            opt_source_name=opt_source_name,
            opt_ctr=float(opt_ctr),
        )
        self.optoelectronic_pns.append(elem)
        return elem

    def add_solar_cell(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        i_s_rad: float = 1e-12,
        eta_rad: float = 1.0,
        i_s_nr: float = 1e-11,
        eta_nr: float = 1.5,
        c_j: float = 50e-12,
        r_s: float = 0.25,
        g_sh: float = 1e-6,
        eta_eqe: float = 0.80,
        t_cell: float = 300.0,
        v_j0: float = 0.0,
        i_ph_fn: Optional[Callable[[float], float]] = None,
        opt_source_name: Optional[str] = None,
        opt_ctr: float = 0.0,
    ) -> OptoelectronicPN:
        return self.add_optoelectronic_diode(
            name=name,
            n_pos=n_pos,
            n_neg=n_neg,
            i_s_rad=i_s_rad,
            eta_rad=eta_rad,
            i_s_nr=i_s_nr,
            eta_nr=eta_nr,
            c_j=c_j,
            r_s=r_s,
            g_sh=g_sh,
            eta_eqe=eta_eqe,
            t_cell=t_cell,
            v_j0=v_j0,
            i_ph_fn=i_ph_fn,
            opt_source_name=opt_source_name,
            opt_ctr=opt_ctr,
        )

    def add_hall_gyrator(
        self,
        name: str,
        u1: int,
        v1: int,
        u2: int,
        v2: int,
        g_hall: float,
        g_diag: float = 0.0,
    ) -> HallGyrator:
        self._register_nodes(u1, v1, u2, v2)
        elem = HallGyrator(
            name=name,
            u1=int(u1),
            v1=int(v1),
            u2=int(u2),
            v2=int(v2),
            g_hall=float(g_hall),
            g_diag=float(g_diag),
        )
        self.hall_gyrators.append(elem)
        return elem

    def add_chiral_circulator(
        self,
        name: str,
        u1: int,
        v1: int,
        u2: int,
        v2: int,
        u3: int,
        v3: int,
        r0_port: float = 50.0,
        g_diag: float = 0.0,
    ) -> ChiralCirculator3Port:
        self._register_nodes(u1, v1, u2, v2, u3, v3)
        elem = ChiralCirculator3Port(
            name=name,
            u1=int(u1),
            v1=int(v1),
            u2=int(u2),
            v2=int(v2),
            u3=int(u3),
            v3=int(v3),
            r0_port=float(r0_port),
            g_diag=float(g_diag),
        )
        self.chiral_circulators.append(elem)
        return elem

    def add_thermoelectric_module(
        self,
        name: str,
        n_pos: int,
        n_neg: int,
        alpha_seebeck: float,
        r_elec: float,
        k_therm: float,
        c_th: float,
        t_amb: float = 300.0,
        t0: float = 300.0,
        alpha_thomson: float = 0.0,
        p_heat_fn: Optional[Callable[[float], float]] = None,
    ) -> ThermoelectricTEC:
        self._register_nodes(n_pos, n_neg)
        elem = ThermoelectricTEC(
            name=name,
            n_pos=int(n_pos),
            n_neg=int(n_neg),
            alpha_seebeck=float(alpha_seebeck),
            r_elec=float(r_elec),
            k_therm=float(k_therm),
            c_th=float(c_th),
            t_amb=float(t_amb),
            t0=float(t0),
            alpha_thomson=float(alpha_thomson),
            p_heat_fn=p_heat_fn,
        )
        self.thermoelectric_modules.append(elem)
        return elem


def build_terminal_incidence_matrix(
    branches: Sequence[object],
    attr_name: str,
    num_nodes: int,
    node_map: Optional[dict[int, int]] = None,
) -> np.ndarray:
    """Single-terminal incidence matrix E in {0, +1}^{num_nodes x num_branches} (node 0 = datum)."""
    m = len(branches)
    E = np.zeros((num_nodes, m), dtype=np.float64)
    for k, br in enumerate(branches):
        nid = int(getattr(br, attr_name))
        if nid > 0:
            row = node_map[nid] if node_map is not None else (nid - 1)
            E[row, k] = 1.0
    return E


def build_incidence_matrix(
    branches: Sequence[object],
    num_nodes: int,
    node_map: Optional[dict[int, int]] = None,
) -> np.ndarray:
    """Reduced incidence matrix B in {-1, 0, +1}^{num_nodes x num_branches} (node 0 = datum)."""
    m = len(branches)
    B = np.zeros((num_nodes, m), dtype=np.float64)
    for k, br in enumerate(branches):
        n_pos = getattr(br, "n_pos")
        n_neg = getattr(br, "n_neg")
        if n_pos > 0:
            r_pos = node_map[n_pos] if node_map is not None else (n_pos - 1)
            B[r_pos, k] += 1.0
        if n_neg > 0:
            r_neg = node_map[n_neg] if node_map is not None else (n_neg - 1)
            B[r_neg, k] -= 1.0
    return B


@dataclass(frozen=True)
class ValidationReport:
    num_nodes: int
    cv_branch_count: int
    cv_rank: int
    nullity_cv: int


class AxiomaticLoopValidator:
    """Static Biot-Savart & Topological Well-Posedness Validator."""

    @staticmethod
    def physical_wire_inductance(
        length_m: float,
        radius_m: float,
        mu_r: float = 1.0,
        carrier_density: float = N_E_COPPER,
    ) -> float:
        if length_m <= 0.0 or radius_m <= 0.0 or mu_r <= 0.0:
            raise ValueError("Wire length, radius, and permeability must be strictly positive.")
        log_term = np.log(2.0 * length_m / radius_m) - 0.75
        if log_term <= 0.0:
            raise ValueError("Require 2 * length_m / radius_m > exp(3/4) for straight-wire formula.")
        l_mag = (MU_0 * mu_r * length_m / (2.0 * np.pi)) * log_term
        area = np.pi * (radius_m ** 2)
        l_kin = (M_E * length_m) / (carrier_density * (E_CHARGE ** 2) * area)
        return float(l_mag + l_kin)

    @classmethod
    def validate(cls, circuit: AxiomaticCircuit, svd_tol: float = 1e-12) -> ValidationReport:
        if circuit.num_nodes <= 0:
            raise ValueError("Circuit contains no non-datum nodes.")
        for c in circuit.capacitors:
            if c.capacitance <= 0.0:
                raise ValueError(f"Capacitor '{c.name}' must satisfy C > 0.")
        for cnl in circuit.nonlinear_capacitors:
            if cnl.dq_fn(cnl.v0) <= 0.0:
                raise ValueError(f"NonlinearCapacitor '{cnl.name}' must satisfy dq_C/dv(v0) > 0.")
        for ind in circuit.inductors:
            if ind.inductance <= 0.0:
                raise ValueError(f"Inductor '{ind.name}' must satisfy Biot-Savart positivity L > 0.")
        for lnl in circuit.nonlinear_inductors:
            if lnl.dphi_fn(lnl.i0) <= 0.0:
                raise ValueError(f"NonlinearInductor '{lnl.name}' must satisfy dPhi_L/di(i0) > 0.")
        for tx in circuit.transformers:
            if tx.p_inf <= 0.0 or tx.phi_sat < 0.0 or tx.f_sat <= 0.0:
                raise ValueError(f"SaturatingTransformer '{tx.name}' must satisfy P_inf > 0, phi_sat >= 0, F_sat > 0.")
            for w in tx.windings:
                if w.l_leak <= 0.0:
                    raise ValueError(
                        f"SaturatingTransformer '{tx.name}' winding '{w.name}' must satisfy L_leak > 0."
                    )
        for lh in circuit.hysteretic_inductors:
            if lh.l_inf <= 0.0 or any(lp <= 0.0 for lp in lh.l_p) or any(ic <= 0.0 for ic in lh.i_c):
                raise ValueError(
                    f"HystereticInductor '{lh.name}' must satisfy L_inf > 0, L_p[k] > 0, and I_c[k] > 0."
                )
        for r in circuit.resistors:
            if r.resistance <= 0.0:
                raise ValueError(f"Resistor '{r.name}' must satisfy R > 0.")
        for mos in circuit.mosfets:
            if mos.kp <= 0.0 or mos.v_soft <= 0.0:
                raise ValueError(f"SurfacePotentialMOSFET '{mos.name}' must satisfy kp > 0 and v_soft > 0.")
        for mem in circuit.memristors:
            if mem.r_on <= 0.0 or mem.r_off < mem.r_on or mem.q_sat <= 0.0:
                raise ValueError(f"IonDriftMemristor '{mem.name}' must satisfy 0 < r_on <= r_off and q_sat > 0.")
        for tr in circuit.thermo_resistors:
            if tr.c_th <= 0.0 or tr.g_th < 0.0 or tr.t_amb <= 0.0 or tr.t0 <= 0.0 or tr.resistance(tr.t0) <= 0.0:
                raise ValueError(
                    f"ThermoResistor '{tr.name}' must satisfy c_th > 0, g_th >= 0, t_amb > 0, t0 > 0, R(t0) > 0."
                )
        for cl in circuit.curie_inductors:
            if (
                cl.l_inf <= 0.0
                or cl.phi_sat0 < 0.0
                or cl.i_sat <= 0.0
                or cl.c_th <= 0.0
                or cl.g_th < 0.0
                or cl.t_amb <= 0.0
                or cl.t0 <= 0.0
                or cl.theta_min <= 0.0
            ):
                raise ValueError(f"ThermoCurieInductor '{cl.name}' failed positivity validation.")
        for jj in circuit.josephson_junctions:
            if jj.i_crit <= 0.0 or jj.c_j < 0.0 or jj.g_n < 0.0:
                raise ValueError(f"JosephsonJunction '{jj.name}' failed positivity validation.")
        for lvc in circuit.lorentz_coils:
            if (
                lvc.l_elec <= 0.0
                or lvc.r_elec < 0.0
                or lvc.mass_kg <= 0.0
                or lvc.k_spring < 0.0
                or lvc.b_visc < 0.0
            ):
                raise ValueError(f"LorentzVoiceCoil '{lvc.name}' failed positivity validation.")
        for mems in circuit.electrostatic_mems:
            if (
                mems.c0 <= 0.0
                or mems.gap0_m <= 0.0
                or mems.mass_kg <= 0.0
                or mems.k_spring <= 0.0
                or mems.b_visc < 0.0
                or not (0.0 < mems.x_stop_ratio < 1.0)
                or float(mems.k_stop) <= 0.0
                or mems.x0 >= mems.gap0_m
            ):
                raise ValueError(f"ElectrostaticMEMS '{mems.name}' failed positivity validation.")
        for pz in circuit.piezo_resonators:
            if (
                pz.c0 <= 0.0
                or pz.mass_kg <= 0.0
                or pz.k_mech <= 0.0
                or pz.b_visc < 0.0
                or (1.0 / pz.c0 - pz.gamma_es * pz.x0) <= 0.0
            ):
                raise ValueError(f"PiezoCrystalResonator '{pz.name}' failed positivity validation.")
        for ec in circuit.electrochemical_cells:
            if (
                ec.q_cap <= 0.0
                or ec.c_dl <= 0.0
                or ec.r_s < 0.0
                or ec.i0_bv < 0.0
                or not (0.0 < ec.alpha_a < 1.0)
                or not (0.0 < ec.soc0 < 1.0)
                or ec.t_cell <= 0.0
            ):
                raise ValueError(f"ElectrochemicalCell '{ec.name}' failed positivity validation.")
        opto_name_map = {op.name: idx for idx, op in enumerate(circuit.optoelectronic_pns)}
        if len(opto_name_map) != len(circuit.optoelectronic_pns):
            raise ValueError("Duplicate OptoelectronicPN device names are not permitted.")
        for op in circuit.optoelectronic_pns:
            if (
                op.i_s_rad < 0.0
                or op.i_s_nr < 0.0
                or (op.i_s_rad + op.i_s_nr) <= 0.0
                or op.eta_rad <= 0.0
                or op.eta_nr <= 0.0
                or op.c_j < 0.0
                or op.r_s < 0.0
                or op.g_sh < 0.0
                or not (0.0 <= op.eta_eqe <= 1.0)
                or op.t_cell <= 0.0
                or op.opt_ctr < 0.0
            ):
                raise ValueError(f"OptoelectronicPN '{op.name}' failed positivity validation.")
            if op.opt_source_name is not None:
                if op.opt_source_name not in opto_name_map or op.opt_source_name == op.name:
                    raise ValueError(
                        f"OptoelectronicPN '{op.name}' references invalid opt_source_name "
                        f"'{op.opt_source_name}'."
                    )
        for gyr in circuit.hall_gyrators:
            if not math.isfinite(gyr.g_hall) or not math.isfinite(gyr.g_diag) or gyr.g_diag < 0.0:
                raise ValueError(f"HallGyrator '{gyr.name}' failed positivity validation.")
        for cc in circuit.chiral_circulators:
            if not math.isfinite(cc.r0_port) or cc.r0_port <= 0.0 or cc.g_diag < 0.0:
                raise ValueError(f"ChiralCirculator3Port '{cc.name}' failed positivity validation.")
        for te in circuit.thermoelectric_modules:
            if (
                te.r_elec <= 0.0
                or te.k_therm < 0.0
                or te.c_th <= 0.0
                or te.t_amb <= 0.0
                or te.t0 <= 0.0
            ):
                raise ValueError(f"ThermoelectricTEC '{te.name}' failed positivity validation.")

        nmap = circuit.node_index_map()
        n = len(nmap)
        tx_windings = circuit.all_transformer_windings()
        jj_cap_branches = [jj for jj in circuit.josephson_junctions if jj.c_j > 0.0]
        ec_zero_rs_branches = [ec for ec in circuit.electrochemical_cells if ec.r_s <= 0.0]
        opto_cv_branches = [op for op in circuit.optoelectronic_pns if (op.r_s <= 0.0 and op.c_j > 0.0)]
        B_C = build_incidence_matrix(circuit.capacitors, n, nmap)
        B_CNL = build_incidence_matrix(circuit.nonlinear_capacitors, n, nmap)
        B_G = build_incidence_matrix(circuit.resistors, n, nmap)
        B_SW = build_incidence_matrix(circuit.switches, n, nmap)
        B_D = build_incidence_matrix(circuit.diodes, n, nmap)
        B_L = build_incidence_matrix(circuit.inductors, n, nmap)
        B_LNL = build_incidence_matrix(circuit.nonlinear_inductors, n, nmap)
        B_TX = build_incidence_matrix(tx_windings, n, nmap)
        B_LH = build_incidence_matrix(circuit.hysteretic_inductors, n, nmap)
        B_MOS_DS = build_incidence_matrix(circuit.mosfets, n, nmap)
        B_MEM = build_incidence_matrix(circuit.memristors, n, nmap)
        B_TR = build_incidence_matrix(circuit.thermo_resistors, n, nmap)
        B_CL = build_incidence_matrix(circuit.curie_inductors, n, nmap)
        B_JJ = build_incidence_matrix(circuit.josephson_junctions, n, nmap)
        B_JJ_C = build_incidence_matrix(jj_cap_branches, n, nmap)
        B_LVC = build_incidence_matrix(circuit.lorentz_coils, n, nmap)
        B_MEMS = build_incidence_matrix(circuit.electrostatic_mems, n, nmap)
        B_PZ = build_incidence_matrix(circuit.piezo_resonators, n, nmap)
        B_EC = build_incidence_matrix(circuit.electrochemical_cells, n, nmap)
        B_EC_CV = build_incidence_matrix(ec_zero_rs_branches, n, nmap)
        B_OPTO = build_incidence_matrix(circuit.optoelectronic_pns, n, nmap)
        B_OPTO_CV = build_incidence_matrix(opto_cv_branches, n, nmap)
        B_GYR_P1 = (
            build_terminal_incidence_matrix(circuit.hall_gyrators, "u1", n, nmap)
            - build_terminal_incidence_matrix(circuit.hall_gyrators, "v1", n, nmap)
        )
        B_GYR_P2 = (
            build_terminal_incidence_matrix(circuit.hall_gyrators, "u2", n, nmap)
            - build_terminal_incidence_matrix(circuit.hall_gyrators, "v2", n, nmap)
        )
        B_CIRC_P1 = (
            build_terminal_incidence_matrix(circuit.chiral_circulators, "u1", n, nmap)
            - build_terminal_incidence_matrix(circuit.chiral_circulators, "v1", n, nmap)
        )
        B_CIRC_P2 = (
            build_terminal_incidence_matrix(circuit.chiral_circulators, "u2", n, nmap)
            - build_terminal_incidence_matrix(circuit.chiral_circulators, "v2", n, nmap)
        )
        B_CIRC_P3 = (
            build_terminal_incidence_matrix(circuit.chiral_circulators, "u3", n, nmap)
            - build_terminal_incidence_matrix(circuit.chiral_circulators, "v3", n, nmap)
        )
        B_TE = build_incidence_matrix(circuit.thermoelectric_modules, n, nmap)
        B_V = build_incidence_matrix(circuit.voltage_sources, n, nmap)

        A_CV = np.hstack([B_C, B_CNL, B_JJ_C, B_MEMS, B_PZ, B_EC_CV, B_OPTO_CV, B_V])
        cv_names = (
            [c.name for c in circuit.capacitors]
            + [c.name for c in circuit.nonlinear_capacitors]
            + [jj.name for jj in jj_cap_branches]
            + [m.name for m in circuit.electrostatic_mems]
            + [pz.name for pz in circuit.piezo_resonators]
            + [ec.name for ec in ec_zero_rs_branches]
            + [op.name for op in opto_cv_branches]
            + [v.name for v in circuit.voltage_sources]
        )
        m_cv = A_CV.shape[1]
        if m_cv > 0:
            _, s_cv, vh_cv = np.linalg.svd(A_CV, full_matrices=True)
            cutoff = svd_tol * max(A_CV.shape) * (s_cv[0] if s_cv.size > 0 else 1.0)
            rank_cv = int(np.sum(s_cv > cutoff))
            nullity_cv = m_cv - rank_cv
            if nullity_cv > 0:
                null_vecs = vh_cv[rank_cv:, :]
                offenders = [
                    cv_names[j] for j in range(m_cv) if np.max(np.abs(null_vecs[:, j])) > 1e-8
                ]
                raise UnphysicalLoopError(
                    f"Biot-Savart realizability violated: ker([B_C, B_Cnl, B_V]) has dimension "
                    f"{nullity_cv} != 0 across branches {offenders}. Every physical closed "
                    f"loop has L_loop = L_mag + L_kin > 0 (from mu_0 > 0, m_e > 0)."
                )
        else:
            rank_cv, nullity_cv = 0, 0

        # Transformer windings (L_{l,w} > 0) and hysteretic inductors (L_inf > 0) carry DC current
        # and provide valid inductive reference paths in cutset validation just like linear inductors.
        # MOSFET drain-source channel (g_ds > 0 everywhere) and IonDriftMemristor (M(q) in [r_on, r_off])
        # provide valid DC reference paths between their conducting terminals; MOSFET gate is insulated.
        A_ref = np.hstack([B_C, B_CNL, B_G, B_SW, B_D, B_MOS_DS, B_MEM, B_TR, B_L, B_LNL, B_TX, B_LH, B_CL, B_JJ, B_LVC, B_MEMS, B_PZ, B_EC, B_OPTO, B_GYR_P1, B_GYR_P2, B_CIRC_P1, B_CIRC_P2, B_CIRC_P3, B_TE, B_V])
        if A_ref.shape[1] == 0:
            raise FloatingCutsetError("Circuit has no passive, semiconductor, or voltage branches.")
        _, s_ref, _ = np.linalg.svd(A_ref.T, full_matrices=True)
        cutoff_ref = svd_tol * max(A_ref.shape) * (s_ref[0] if s_ref.size > 0 else 1.0)
        if int(np.sum(s_ref > cutoff_ref)) < n:
            raise FloatingCutsetError("One or more nodes lack a reference path to datum 0.")

        return ValidationReport(n, m_cv, rank_cv, nullity_cv)


def _solve_equilibrated(A: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Power-of-two exponent equilibration (zero IEEE-754 mantissa rounding) + LU solve."""
    row_max = np.max(np.abs(A), axis=1)
    r_exp = np.where(row_max > 0.0, -np.frexp(row_max)[1], 0)
    A_r = np.ldexp(A, r_exp[:, None])
    b_r = np.ldexp(b, r_exp)

    col_max = np.max(np.abs(A_r), axis=0)
    c_exp = np.where(col_max > 0.0, -np.frexp(col_max)[1], 0)
    A_rc = np.ldexp(A_r, c_exp[None, :])

    y = np.linalg.solve(A_rc, b_r)
    return np.ldexp(y, c_exp)


@dataclass(frozen=True)
class SimulationTrajectory:
    t: np.ndarray
    e: np.ndarray                 # Endpoint node potentials (num_steps + 1, n_nodes)
    e_mid: np.ndarray             # Stage effective node potentials (num_steps, n_nodes)
    i_L: np.ndarray               # Linear inductor currents (num_steps + 1, n_L)
    phi_L: np.ndarray             # Linear inductor flux linkages (num_steps + 1, n_L)
    i_L_nl: np.ndarray            # Nonlinear inductor currents (num_steps + 1, n_LNL)
    phi_L_nl: np.ndarray          # Nonlinear inductor flux linkages (num_steps + 1, n_LNL)
    i_L_nl_bar: np.ndarray        # Nonlinear inductor flux-weighted stage currents (num_steps, n_LNL)
    i_V: np.ndarray               # Endpoint voltage-source currents (num_steps + 1, n_V)
    i_V_mid: np.ndarray           # Stage midpoint voltage-source currents (num_steps, n_V)
    v_C: np.ndarray               # Linear capacitor voltages (num_steps + 1, n_C)
    q_C: np.ndarray               # Linear capacitor charges (num_steps + 1, n_C)
    v_C_nl: np.ndarray            # Nonlinear capacitor voltages (num_steps + 1, n_CNL)
    q_C_nl: np.ndarray            # Nonlinear capacitor charges (num_steps + 1, n_CNL)
    v_D_mid: np.ndarray           # Shockley diode stage voltages (num_steps, n_D)
    i_D_mid: np.ndarray           # Shockley diode stage currents (num_steps, n_D)
    newton_iters: np.ndarray      # Newton iterations per step (num_steps,)
    max_newton_residual: float
    i_tx: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    phi_tx: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_tx_bar: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_L_hyst: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    phi_L_hyst: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_L_hyst_bar: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    z_hyst: np.ndarray = field(default_factory=lambda: np.zeros((0, 0, 0), dtype=np.float64))
    v_mos_gs_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_mos_ds_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_mos_ds_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    q_mem: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    phi_mem: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    r_mem: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_mem_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_mem_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    t_thermo_res: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    r_thermo_res: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_thermo_res_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_thermo_res_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_L_curie: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    phi_L_curie: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    t_L_curie: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    theta_L_curie: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_L_curie_bar: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    q_mc_curie_step: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    phi_jj: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_jj: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_jj_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_jj_sc_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_jj_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_lorentz: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_lorentz_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    x_lorentz: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    u_lorentz: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_emf_lorentz_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    q_mems: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_mems: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_mems_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    x_mems: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    u_mems: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    q_piezo: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_piezo: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_piezo_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_piezo_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    x_piezo: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    u_piezo: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    soc_echem: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_dl_echem: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    e_ocv_echem: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_term_echem_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_dl_echem_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    e_ocv_echem_bar: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_echem_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_faradaic_echem_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_j_opto: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_j_opto_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_term_opto_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_opto_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_rad_opto_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_nr_opto_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_ph_opto_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    p_led_opto_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_gyr_ports: np.ndarray = field(default_factory=lambda: np.zeros((0, 0, 2), dtype=np.float64))
    v_gyr_ports_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0, 2), dtype=np.float64))
    i_gyr_ports: np.ndarray = field(default_factory=lambda: np.zeros((0, 0, 2), dtype=np.float64))
    i_gyr_ports_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0, 2), dtype=np.float64))
    v_circ_ports: np.ndarray = field(default_factory=lambda: np.zeros((0, 0, 3), dtype=np.float64))
    v_circ_ports_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0, 3), dtype=np.float64))
    i_circ_ports: np.ndarray = field(default_factory=lambda: np.zeros((0, 0, 3), dtype=np.float64))
    i_circ_ports_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0, 3), dtype=np.float64))
    t_te: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    t_ln_te_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_term_te_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    v_seebeck_te_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))
    i_te_mid: np.ndarray = field(default_factory=lambda: np.zeros((0, 0), dtype=np.float64))


class ImplicitMidpointMNASolver:
    """
    Unified Implicit-Midpoint, Dual Electric-Magnetic Discrete-Gradient, Coupled Multi-Winding,
    and Semi-Smooth Barkhausen Play-Operator MNA Solver.

    Solves the 7-block stage system F(z) = 0 for:
        z = [e_bar (n), v_{C,nl,k+1} (n_CNL), i_{L,nl,k+1} (n_LNL),
             i_{tx,k+1} (n_TXW), i_{L,hyst,k+1} (n_LH), i_{L,lin,bar} (n_L), i_{V,bar} (n_V)].
    """

    def __init__(
        self,
        circuit: AxiomaticCircuit,
        newton_tol: float = 1e-13,
        newton_max_iter: int = 60,
    ) -> None:
        self.validation = AxiomaticLoopValidator.validate(circuit)
        self.circuit = circuit
        self.newton_tol = float(newton_tol)
        self.newton_max_iter = int(newton_max_iter)

        n = circuit.num_nodes
        self.n_nodes = n
        self.n_C = len(circuit.capacitors)
        self.n_CNL = len(circuit.nonlinear_capacitors)
        self.n_G = len(circuit.resistors)
        self.n_SW = len(circuit.switches)
        self.n_D = len(circuit.diodes)
        self.n_L = len(circuit.inductors)
        self.n_LNL = len(circuit.nonlinear_inductors)
        self.n_TX = len(circuit.transformers)
        self.tx_windings = circuit.all_transformer_windings()
        self.n_TXW = len(self.tx_windings)
        self.tx_slices: List[slice] = []
        w_cursor = 0
        for tx in circuit.transformers:
            self.tx_slices.append(slice(w_cursor, w_cursor + tx.num_windings))
            w_cursor += tx.num_windings

        self.n_LH = len(circuit.hysteretic_inductors)
        self.max_K_hyst = max((lh.num_domains for lh in circuit.hysteretic_inductors), default=0)
        self.has_lh_core_loss = any(
            (lh.g_eddy > 0.0 or lh.g_exc > 0.0) for lh in circuit.hysteretic_inductors
        )
        self.has_tx_core_loss = any(
            (tx.g_eddy > 0.0 or tx.g_exc > 0.0) for tx in circuit.transformers
        )
        self.n_MOS = len(circuit.mosfets)
        self.n_MEM = len(circuit.memristors)
        self.n_TR = len(circuit.thermo_resistors)
        self.n_CL = len(circuit.curie_inductors)
        self.n_JJ = len(circuit.josephson_junctions)
        self.n_LVC = len(circuit.lorentz_coils)
        self.n_MEMS = len(circuit.electrostatic_mems)
        self.n_PZ = len(circuit.piezo_resonators)
        self.n_EC = len(circuit.electrochemical_cells)
        self.n_OPTO = len(circuit.optoelectronic_pns)
        self.n_GYR = len(circuit.hall_gyrators)
        self.n_CIRC = len(circuit.chiral_circulators)
        self.n_TE = len(circuit.thermoelectric_modules)
        opto_idx_map = {op.name: idx for idx, op in enumerate(circuit.optoelectronic_pns)}
        self.opto_src_indices: Tuple[int, ...] = tuple(
            (-1 if op.opt_source_name is None else opto_idx_map[op.opt_source_name])
            for op in circuit.optoelectronic_pns
        )
        self.has_turn7 = (
            (self.n_JJ > 0)
            or (self.n_LVC > 0)
            or (self.n_MEMS > 0)
            or (self.n_PZ > 0)
            or (self.n_EC > 0)
            or (self.n_OPTO > 0)
            or (self.n_TE > 0)
        )
        self.n_V = len(circuit.voltage_sources)
        self.n_I = len(circuit.current_sources)
        self.is_nonlinear = (
            (self.n_CNL > 0)
            or (self.n_LNL > 0)
            or (self.n_TXW > 0)
            or (self.n_LH > 0)
            or (self.n_D > 0)
            or (self.n_MOS > 0)
            or (self.n_MEM > 0)
            or (self.n_TR > 0)
            or (self.n_CL > 0)
            or self.has_turn7
        )

        nmap = circuit.node_index_map()
        self.B_C = build_incidence_matrix(circuit.capacitors, n, nmap)
        self.B_CNL = build_incidence_matrix(circuit.nonlinear_capacitors, n, nmap)
        self.B_G = build_incidence_matrix(circuit.resistors, n, nmap)
        self.B_SW = build_incidence_matrix(circuit.switches, n, nmap)
        self.B_D = build_incidence_matrix(circuit.diodes, n, nmap)
        self.B_MOS_G = build_terminal_incidence_matrix(circuit.mosfets, "gate", n, nmap)
        self.B_MOS_D = build_terminal_incidence_matrix(circuit.mosfets, "drain", n, nmap)
        self.B_MOS_S = build_terminal_incidence_matrix(circuit.mosfets, "source", n, nmap)
        self.B_MOS_DS = self.B_MOS_D - self.B_MOS_S
        self.B_MOS_GS = self.B_MOS_G - self.B_MOS_S
        self.B_MOS_DG = self.B_MOS_D - self.B_MOS_G
        self.B_MEM = build_incidence_matrix(circuit.memristors, n, nmap)
        self.B_TR = build_incidence_matrix(circuit.thermo_resistors, n, nmap)
        self.B_CL = build_incidence_matrix(circuit.curie_inductors, n, nmap)
        self.B_JJ = build_incidence_matrix(circuit.josephson_junctions, n, nmap)
        self.B_LVC = build_incidence_matrix(circuit.lorentz_coils, n, nmap)
        self.B_MEMS = build_incidence_matrix(circuit.electrostatic_mems, n, nmap)
        self.B_PZ = build_incidence_matrix(circuit.piezo_resonators, n, nmap)
        self.B_EC = build_incidence_matrix(circuit.electrochemical_cells, n, nmap)
        self.B_OPTO = build_incidence_matrix(circuit.optoelectronic_pns, n, nmap)
        self.B_GYR_P1 = (
            build_terminal_incidence_matrix(circuit.hall_gyrators, "u1", n, nmap)
            - build_terminal_incidence_matrix(circuit.hall_gyrators, "v1", n, nmap)
        )
        self.B_GYR_P2 = (
            build_terminal_incidence_matrix(circuit.hall_gyrators, "u2", n, nmap)
            - build_terminal_incidence_matrix(circuit.hall_gyrators, "v2", n, nmap)
        )
        self.B_CIRC_P1 = (
            build_terminal_incidence_matrix(circuit.chiral_circulators, "u1", n, nmap)
            - build_terminal_incidence_matrix(circuit.chiral_circulators, "v1", n, nmap)
        )
        self.B_CIRC_P2 = (
            build_terminal_incidence_matrix(circuit.chiral_circulators, "u2", n, nmap)
            - build_terminal_incidence_matrix(circuit.chiral_circulators, "v2", n, nmap)
        )
        self.B_CIRC_P3 = (
            build_terminal_incidence_matrix(circuit.chiral_circulators, "u3", n, nmap)
            - build_terminal_incidence_matrix(circuit.chiral_circulators, "v3", n, nmap)
        )
        self.B_TE = build_incidence_matrix(circuit.thermoelectric_modules, n, nmap)
        self.B_L = build_incidence_matrix(circuit.inductors, n, nmap)
        self.B_LNL = build_incidence_matrix(circuit.nonlinear_inductors, n, nmap)
        self.B_TX = build_incidence_matrix(self.tx_windings, n, nmap)
        self.B_LH = build_incidence_matrix(circuit.hysteretic_inductors, n, nmap)
        self.B_V = build_incidence_matrix(circuit.voltage_sources, n, nmap)
        self.B_I = build_incidence_matrix(circuit.current_sources, n, nmap)
        self.jj_c_vec = np.array([jj.c_j for jj in circuit.josephson_junctions], dtype=np.float64)
        self.jj_g_vec = np.array([jj.g_n for jj in circuit.josephson_junctions], dtype=np.float64)

        self.c_vec = np.array([c.capacitance for c in circuit.capacitors], dtype=np.float64)
        self.g_vec = np.array([1.0 / r.resistance for r in circuit.resistors], dtype=np.float64)
        self.l_vec = np.array([ind.inductance for ind in circuit.inductors], dtype=np.float64)

        self.G_fixed = (
            (self.B_G * self.g_vec) @ self.B_G.T
            if self.n_G > 0
            else np.zeros((n, n), dtype=np.float64)
        )
        if self.n_GYR > 0:
            gh_vec = np.array([gyr.g_hall for gyr in circuit.hall_gyrators], dtype=np.float64)
            gd_gyr_vec = np.array([gyr.g_diag for gyr in circuit.hall_gyrators], dtype=np.float64)
            self.G_fixed = self.G_fixed + (
                (self.B_GYR_P1 * gd_gyr_vec) @ self.B_GYR_P1.T
                + (self.B_GYR_P2 * gd_gyr_vec) @ self.B_GYR_P2.T
                + (self.B_GYR_P1 * gh_vec) @ self.B_GYR_P2.T
                - (self.B_GYR_P2 * gh_vec) @ self.B_GYR_P1.T
            )
        if self.n_CIRC > 0:
            gc_vec = np.array([cc.g_circ for cc in circuit.chiral_circulators], dtype=np.float64)
            gd_cc_vec = np.array([cc.g_diag for cc in circuit.chiral_circulators], dtype=np.float64)
            self.G_fixed = self.G_fixed + (
                (self.B_CIRC_P1 * gd_cc_vec) @ self.B_CIRC_P1.T
                + (self.B_CIRC_P2 * gd_cc_vec) @ self.B_CIRC_P2.T
                + (self.B_CIRC_P3 * gd_cc_vec) @ self.B_CIRC_P3.T
                + (self.B_CIRC_P1 * gc_vec) @ (self.B_CIRC_P2 - self.B_CIRC_P3).T
                + (self.B_CIRC_P2 * gc_vec) @ (self.B_CIRC_P3 - self.B_CIRC_P1).T
                + (self.B_CIRC_P3 * gc_vec) @ (self.B_CIRC_P1 - self.B_CIRC_P2).T
            )
        self.C_lin_nodal = (
            (self.B_C * self.c_vec) @ self.B_C.T
            if self.n_C > 0
            else np.zeros((n, n), dtype=np.float64)
        )

    def _G_passive_at(self, t: float) -> np.ndarray:
        if self.n_SW == 0:
            return self.G_fixed
        g_sw = np.array([sw.g_fn(t) for sw in self.circuit.switches], dtype=np.float64)
        return self.G_fixed + (self.B_SW * g_sw) @ self.B_SW.T

    def compute_consistent_initial_potentials(self, t0: float = 0.0) -> Tuple[np.ndarray, np.ndarray]:
        n = self.n_nodes
        v_c0 = np.array([c.v0 for c in self.circuit.capacitors], dtype=np.float64)
        v_cnl0 = np.array([c.v0 for c in self.circuit.nonlinear_capacitors], dtype=np.float64)
        i_l0 = np.array([ind.i0 for ind in self.circuit.inductors], dtype=np.float64)
        i_lnl0 = np.array([ind.i0 for ind in self.circuit.nonlinear_inductors], dtype=np.float64)
        i_tx0 = np.array([w.i0 for w in self.tx_windings], dtype=np.float64)
        i_lh0 = np.array([lh.i0 for lh in self.circuit.hysteretic_inductors], dtype=np.float64)
        i_cl0 = np.array([cl.i0 for cl in self.circuit.curie_inductors], dtype=np.float64)
        jj_cap_cols = [m for m, jj in enumerate(self.circuit.josephson_junctions) if jj.c_j > 0.0]
        B_jj_c = (
            self.B_JJ[:, jj_cap_cols]
            if len(jj_cap_cols) > 0
            else np.zeros((n, 0), dtype=np.float64)
        )
        v_jj_c0 = np.array(
            [self.circuit.josephson_junctions[m].v0 for m in jj_cap_cols], dtype=np.float64
        )
        i_jj_sc0 = np.array(
            [jj.i_crit * math.sin(jj.phi0_rad) for jj in self.circuit.josephson_junctions],
            dtype=np.float64,
        )
        i_lvc0 = np.array([lvc.i0 for lvc in self.circuit.lorentz_coils], dtype=np.float64)
        v_mems0 = np.array([mems.v0 for mems in self.circuit.electrostatic_mems], dtype=np.float64)
        v_pz0 = np.array([pz.v0 for pz in self.circuit.piezo_resonators], dtype=np.float64)
        ec_cv_cols = [m for m, ec in enumerate(self.circuit.electrochemical_cells) if ec.r_s <= 0.0]
        ec_res_cols = [m for m, ec in enumerate(self.circuit.electrochemical_cells) if ec.r_s > 0.0]
        B_ec_cv = (
            self.B_EC[:, ec_cv_cols]
            if len(ec_cv_cols) > 0
            else np.zeros((n, 0), dtype=np.float64)
        )
        v_ec_cv0 = np.array(
            [float(self.circuit.electrochemical_cells[m].v_dl0) for m in ec_cv_cols],
            dtype=np.float64,
        )
        opto_cv_cols = [
            m
            for m, op in enumerate(self.circuit.optoelectronic_pns)
            if (op.r_s <= 0.0 and op.c_j > 0.0)
        ]
        opto_th_cols = [
            m
            for m, op in enumerate(self.circuit.optoelectronic_pns)
            if (op.r_s > 0.0 and op.c_j > 0.0)
        ]
        opto_dc_cols = [
            m for m, op in enumerate(self.circuit.optoelectronic_pns) if op.c_j <= 0.0
        ]
        B_opto_cv = (
            self.B_OPTO[:, opto_cv_cols]
            if len(opto_cv_cols) > 0
            else np.zeros((n, 0), dtype=np.float64)
        )
        v_opto_cv0 = np.array(
            [self.circuit.optoelectronic_pns[m].v_j0 for m in opto_cv_cols], dtype=np.float64
        )
        u_v0 = np.array([vs.waveform(t0) for vs in self.circuit.voltage_sources], dtype=np.float64)
        u_i0 = np.array([cs.waveform(t0) for cs in self.circuit.current_sources], dtype=np.float64)

        B_all_cv = np.hstack(
            [self.B_C, self.B_CNL, B_jj_c, self.B_MEMS, self.B_PZ, B_ec_cv, B_opto_cv, self.B_V]
        )
        rhs_cv = np.concatenate([v_c0, v_cnl0, v_jj_c0, v_mems0, v_pz0, v_ec_cv0, v_opto_cv0, u_v0])
        m_cv = B_all_cv.shape[1]

        G0 = self._G_passive_at(t0).copy()
        if self.n_D > 0:
            g_d0 = np.array([d.conductance(0.0) for d in self.circuit.diodes], dtype=np.float64)
            G0 += (self.B_D * g_d0) @ self.B_D.T
        if self.n_MOS > 0:
            g_mos0 = np.array([mos.g_ch(0.0) for mos in self.circuit.mosfets], dtype=np.float64)
            G0 += (self.B_MOS_DS * g_mos0) @ self.B_MOS_DS.T
        if self.n_MEM > 0:
            g_mem0 = np.array(
                [1.0 / mem.memristance(mem.q0) for mem in self.circuit.memristors], dtype=np.float64
            )
            G0 += (self.B_MEM * g_mem0) @ self.B_MEM.T
        if self.n_TR > 0:
            g_tr0 = np.array(
                [1.0 / tr.resistance(tr.t0) for tr in self.circuit.thermo_resistors], dtype=np.float64
            )
            G0 += (self.B_TR * g_tr0) @ self.B_TR.T
        if self.n_CL > 0:
            g_cl0 = np.array([cl.g_eddy for cl in self.circuit.curie_inductors], dtype=np.float64)
            if np.any(g_cl0 > 0.0):
                G0 += (self.B_CL * g_cl0) @ self.B_CL.T
        if self.has_lh_core_loss:
            g_lh0 = np.array(
                [lh.core_loss_conductance(0.0) for lh in self.circuit.hysteretic_inductors],
                dtype=np.float64,
            )
            G0 += (self.B_LH * g_lh0) @ self.B_LH.T
        if self.has_tx_core_loss:
            for tx_idx, tx in enumerate(self.circuit.transformers):
                if tx.g_eddy > 0.0 or tx.g_exc > 0.0:
                    b0 = self.B_TX[:, self.tx_slices[tx_idx].start]
                    G0 += tx.core_loss_conductance(0.0) * np.outer(b0, b0)

        S = np.zeros((n + m_cv, n + m_cv), dtype=np.float64)
        rhs = np.zeros(n + m_cv, dtype=np.float64)
        S[:n, :n] = G0
        if m_cv > 0:
            S[:n, n:] = B_all_cv
            S[n:, :n] = B_all_cv.T
            rhs[n:] = rhs_cv
        if self.n_L > 0:
            rhs[:n] -= self.B_L @ i_l0
        if self.n_LNL > 0:
            rhs[:n] -= self.B_LNL @ i_lnl0
        if self.n_TXW > 0:
            rhs[:n] -= self.B_TX @ i_tx0
        if self.n_LH > 0:
            rhs[:n] -= self.B_LH @ i_lh0
        if self.n_JJ > 0 and np.any(self.jj_g_vec > 0.0):
            S[:n, :n] += (self.B_JJ * self.jj_g_vec) @ self.B_JJ.T
        if self.n_CL > 0:
            rhs[:n] -= self.B_CL @ i_cl0
        if self.n_JJ > 0:
            rhs[:n] -= self.B_JJ @ i_jj_sc0
        if self.n_LVC > 0:
            rhs[:n] -= self.B_LVC @ i_lvc0
        if len(ec_res_cols) > 0:
            B_ec_res = self.B_EC[:, ec_res_cols]
            g_ec_res = np.array(
                [1.0 / self.circuit.electrochemical_cells[m].r_s for m in ec_res_cols],
                dtype=np.float64,
            )
            v_ec_res_dl0 = np.array(
                [float(self.circuit.electrochemical_cells[m].v_dl0) for m in ec_res_cols],
                dtype=np.float64,
            )
            S[:n, :n] += (B_ec_res * g_ec_res) @ B_ec_res.T
            rhs[:n] += B_ec_res @ (g_ec_res * v_ec_res_dl0)
        if len(opto_th_cols) > 0:
            B_op_th = self.B_OPTO[:, opto_th_cols]
            g_op_th = np.array(
                [1.0 / self.circuit.optoelectronic_pns[m].r_s for m in opto_th_cols],
                dtype=np.float64,
            )
            v_op_th0 = np.array(
                [self.circuit.optoelectronic_pns[m].v_j0 for m in opto_th_cols],
                dtype=np.float64,
            )
            S[:n, :n] += (B_op_th * g_op_th) @ B_op_th.T
            rhs[:n] += B_op_th @ (g_op_th * v_op_th0)
        if len(opto_dc_cols) > 0:
            B_op_dc = self.B_OPTO[:, opto_dc_cols]
            g_op_dc = np.empty(len(opto_dc_cols), dtype=np.float64)
            i_sc_dc = np.empty(len(opto_dc_cols), dtype=np.float64)
            for k_op, m_op in enumerate(opto_dc_cols):
                op_el = self.circuit.optoelectronic_pns[m_op]
                gj0 = op_el.small_signal_junc_conductance0()
                denom = 1.0 + op_el.r_s * gj0
                g_op_dc[k_op] = gj0 / denom
                i_sc_dc[k_op] = op_el.i_ph_ext(t0) / denom
            S[:n, :n] += (B_op_dc * g_op_dc) @ B_op_dc.T
            rhs[:n] += B_op_dc @ i_sc_dc
        if self.n_TE > 0:
            g_te0 = np.array(
                [1.0 / te.r_elec for te in self.circuit.thermoelectric_modules], dtype=np.float64
            )
            v_sb0 = np.array(
                [
                    te.alpha_eff(te.t0) * (te.t_amb - te.t0)
                    for te in self.circuit.thermoelectric_modules
                ],
                dtype=np.float64,
            )
            S[:n, :n] += (self.B_TE * g_te0) @ self.B_TE.T
            rhs[:n] += self.B_TE @ (g_te0 * v_sb0)
        if self.n_I > 0:
            rhs[:n] -= self.B_I @ u_i0

        try:
            sol = _solve_equilibrated(S, rhs)
        except np.linalg.LinAlgError:
            sol, *_ = np.linalg.lstsq(S, rhs, rcond=None)

        e0 = sol[:n]
        n_cv_non_v = (
            self.n_C
            + self.n_CNL
            + len(jj_cap_cols)
            + self.n_MEMS
            + self.n_PZ
            + len(ec_cv_cols)
            + len(opto_cv_cols)
        )
        i_v0 = sol[n + n_cv_non_v :] if self.n_V > 0 else np.zeros(0, dtype=np.float64)
        return e0, i_v0

    def simulate(self, t_end: float, num_steps: int, t0: float = 0.0) -> SimulationTrajectory:
        t_grid = np.linspace(t0, t_end, num_steps + 1, dtype=np.float64)
        dt = float(t_grid[1] - t_grid[0])
        n = self.n_nodes

        e_hist = np.zeros((num_steps + 1, n), dtype=np.float64)
        e_mid_hist = np.zeros((num_steps, n), dtype=np.float64)
        i_L_hist = np.zeros((num_steps + 1, self.n_L), dtype=np.float64)
        i_LNL_hist = np.zeros((num_steps + 1, self.n_LNL), dtype=np.float64)
        phi_LNL_hist = np.zeros((num_steps + 1, self.n_LNL), dtype=np.float64)
        i_LNL_bar_hist = np.zeros((num_steps, self.n_LNL), dtype=np.float64)
        i_TX_hist = np.zeros((num_steps + 1, self.n_TXW), dtype=np.float64)
        phi_TX_hist = np.zeros((num_steps + 1, self.n_TXW), dtype=np.float64)
        i_TX_bar_hist = np.zeros((num_steps, self.n_TXW), dtype=np.float64)
        i_LH_hist = np.zeros((num_steps + 1, self.n_LH), dtype=np.float64)
        phi_LH_hist = np.zeros((num_steps + 1, self.n_LH), dtype=np.float64)
        i_LH_bar_hist = np.zeros((num_steps, self.n_LH), dtype=np.float64)
        z_LH_hist = np.zeros((num_steps + 1, self.n_LH, self.max_K_hyst), dtype=np.float64)
        i_V_hist = np.zeros((num_steps + 1, self.n_V), dtype=np.float64)
        i_V_mid_hist = np.zeros((num_steps, self.n_V), dtype=np.float64)
        v_C_hist = np.zeros((num_steps + 1, self.n_C), dtype=np.float64)
        v_CNL_hist = np.zeros((num_steps + 1, self.n_CNL), dtype=np.float64)
        q_CNL_hist = np.zeros((num_steps + 1, self.n_CNL), dtype=np.float64)
        v_D_mid_hist = np.zeros((num_steps, self.n_D), dtype=np.float64)
        i_D_mid_hist = np.zeros((num_steps, self.n_D), dtype=np.float64)
        v_MOS_gs_mid_hist = np.zeros((num_steps, self.n_MOS), dtype=np.float64)
        v_MOS_ds_mid_hist = np.zeros((num_steps, self.n_MOS), dtype=np.float64)
        i_MOS_ds_mid_hist = np.zeros((num_steps, self.n_MOS), dtype=np.float64)
        q_MEM_hist = np.zeros((num_steps + 1, self.n_MEM), dtype=np.float64)
        phi_MEM_hist = np.zeros((num_steps + 1, self.n_MEM), dtype=np.float64)
        r_MEM_hist = np.zeros((num_steps + 1, self.n_MEM), dtype=np.float64)
        v_MEM_mid_hist = np.zeros((num_steps, self.n_MEM), dtype=np.float64)
        i_MEM_mid_hist = np.zeros((num_steps, self.n_MEM), dtype=np.float64)
        t_TR_hist = np.zeros((num_steps + 1, self.n_TR), dtype=np.float64)
        r_TR_hist = np.zeros((num_steps + 1, self.n_TR), dtype=np.float64)
        v_TR_mid_hist = np.zeros((num_steps, self.n_TR), dtype=np.float64)
        i_TR_mid_hist = np.zeros((num_steps, self.n_TR), dtype=np.float64)
        i_CL_hist = np.zeros((num_steps + 1, self.n_CL), dtype=np.float64)
        phi_CL_hist = np.zeros((num_steps + 1, self.n_CL), dtype=np.float64)
        t_CL_hist = np.zeros((num_steps + 1, self.n_CL), dtype=np.float64)
        theta_CL_hist = np.zeros((num_steps + 1, self.n_CL), dtype=np.float64)
        i_CL_bar_hist = np.zeros((num_steps, self.n_CL), dtype=np.float64)
        q_mc_CL_hist = np.zeros((num_steps, self.n_CL), dtype=np.float64)
        phi_JJ_hist = np.zeros((num_steps + 1, self.n_JJ), dtype=np.float64)
        v_JJ_hist = np.zeros((num_steps + 1, self.n_JJ), dtype=np.float64)
        v_JJ_mid_hist = np.zeros((num_steps, self.n_JJ), dtype=np.float64)
        i_JJ_sc_mid_hist = np.zeros((num_steps, self.n_JJ), dtype=np.float64)
        i_JJ_mid_hist = np.zeros((num_steps, self.n_JJ), dtype=np.float64)
        i_LVC_hist = np.zeros((num_steps + 1, self.n_LVC), dtype=np.float64)
        i_LVC_mid_hist = np.zeros((num_steps, self.n_LVC), dtype=np.float64)
        x_LVC_hist = np.zeros((num_steps + 1, self.n_LVC), dtype=np.float64)
        u_LVC_hist = np.zeros((num_steps + 1, self.n_LVC), dtype=np.float64)
        v_emf_LVC_mid_hist = np.zeros((num_steps, self.n_LVC), dtype=np.float64)
        q_MEMS_hist = np.zeros((num_steps + 1, self.n_MEMS), dtype=np.float64)
        v_MEMS_hist = np.zeros((num_steps + 1, self.n_MEMS), dtype=np.float64)
        v_MEMS_mid_hist = np.zeros((num_steps, self.n_MEMS), dtype=np.float64)
        x_MEMS_hist = np.zeros((num_steps + 1, self.n_MEMS), dtype=np.float64)
        u_MEMS_hist = np.zeros((num_steps + 1, self.n_MEMS), dtype=np.float64)
        q_PZ_hist = np.zeros((num_steps + 1, self.n_PZ), dtype=np.float64)
        v_PZ_hist = np.zeros((num_steps + 1, self.n_PZ), dtype=np.float64)
        v_PZ_mid_hist = np.zeros((num_steps, self.n_PZ), dtype=np.float64)
        i_PZ_mid_hist = np.zeros((num_steps, self.n_PZ), dtype=np.float64)
        x_PZ_hist = np.zeros((num_steps + 1, self.n_PZ), dtype=np.float64)
        u_PZ_hist = np.zeros((num_steps + 1, self.n_PZ), dtype=np.float64)
        soc_EC_hist = np.zeros((num_steps + 1, self.n_EC), dtype=np.float64)
        v_dl_EC_hist = np.zeros((num_steps + 1, self.n_EC), dtype=np.float64)
        e_ocv_EC_hist = np.zeros((num_steps + 1, self.n_EC), dtype=np.float64)
        v_term_EC_mid_hist = np.zeros((num_steps, self.n_EC), dtype=np.float64)
        v_dl_EC_mid_hist = np.zeros((num_steps, self.n_EC), dtype=np.float64)
        e_ocv_EC_bar_hist = np.zeros((num_steps, self.n_EC), dtype=np.float64)
        i_EC_mid_hist = np.zeros((num_steps, self.n_EC), dtype=np.float64)
        i_F_EC_mid_hist = np.zeros((num_steps, self.n_EC), dtype=np.float64)
        v_j_OPTO_hist = np.zeros((num_steps + 1, self.n_OPTO), dtype=np.float64)
        v_j_OPTO_mid_hist = np.zeros((num_steps, self.n_OPTO), dtype=np.float64)
        v_term_OPTO_mid_hist = np.zeros((num_steps, self.n_OPTO), dtype=np.float64)
        i_OPTO_mid_hist = np.zeros((num_steps, self.n_OPTO), dtype=np.float64)
        i_rad_OPTO_mid_hist = np.zeros((num_steps, self.n_OPTO), dtype=np.float64)
        i_nr_OPTO_mid_hist = np.zeros((num_steps, self.n_OPTO), dtype=np.float64)
        i_ph_OPTO_mid_hist = np.zeros((num_steps, self.n_OPTO), dtype=np.float64)
        p_led_OPTO_mid_hist = np.zeros((num_steps, self.n_OPTO), dtype=np.float64)
        t_TE_hist = np.zeros((num_steps + 1, self.n_TE), dtype=np.float64)
        t_ln_TE_mid_hist = np.zeros((num_steps, self.n_TE), dtype=np.float64)
        v_term_TE_mid_hist = np.zeros((num_steps, self.n_TE), dtype=np.float64)
        v_sb_TE_mid_hist = np.zeros((num_steps, self.n_TE), dtype=np.float64)
        i_TE_mid_hist = np.zeros((num_steps, self.n_TE), dtype=np.float64)
        newton_iters = np.zeros(num_steps, dtype=np.int64)

        e0, iv0 = self.compute_consistent_initial_potentials(t0=t0)
        e_curr = e0.copy()
        i_L_curr = np.array([ind.i0 for ind in self.circuit.inductors], dtype=np.float64)
        i_LNL_curr = np.array([ind.i0 for ind in self.circuit.nonlinear_inductors], dtype=np.float64)
        phi_LNL_curr = np.array(
            [ind.phi_fn(float(i_LNL_curr[m])) for m, ind in enumerate(self.circuit.nonlinear_inductors)],
            dtype=np.float64,
        )

        i_TX_curr = np.array([w.i0 for w in self.tx_windings], dtype=np.float64)
        phi_TX_curr = np.zeros(self.n_TXW, dtype=np.float64)
        for tx_idx, tx in enumerate(self.circuit.transformers):
            sl = self.tx_slices[tx_idx]
            phi_TX_curr[sl] = tx.phi_fn(i_TX_curr[sl])

        i_LH_curr = np.array([lh.i0 for lh in self.circuit.hysteretic_inductors], dtype=np.float64)
        z_LH_curr: List[np.ndarray] = [lh.z0_vec.copy() for lh in self.circuit.hysteretic_inductors]
        phi_LH_curr = np.array(
            [
                lh.phi_state_fn(float(i_LH_curr[m]), z_LH_curr[m])
                for m, lh in enumerate(self.circuit.hysteretic_inductors)
            ],
            dtype=np.float64,
        )

        i_V_curr = iv0.copy()
        v_C_curr = np.array([c.v0 for c in self.circuit.capacitors], dtype=np.float64)
        v_CNL_curr = np.array([c.v0 for c in self.circuit.nonlinear_capacitors], dtype=np.float64)
        q_CNL_curr = np.array(
            [c.q_fn(float(v_CNL_curr[m])) for m, c in enumerate(self.circuit.nonlinear_capacitors)],
            dtype=np.float64,
        )
        q_MEM_curr = np.array([mem.q0 for mem in self.circuit.memristors], dtype=np.float64)
        phi_MEM_curr = np.array(
            [mem.flux_fn(float(q_MEM_curr[m])) for m, mem in enumerate(self.circuit.memristors)],
            dtype=np.float64,
        )
        r_MEM_curr = np.array(
            [mem.memristance(float(q_MEM_curr[m])) for m, mem in enumerate(self.circuit.memristors)],
            dtype=np.float64,
        )
        t_TR_curr = np.array([tr.t0 for tr in self.circuit.thermo_resistors], dtype=np.float64)
        r_TR_curr = np.array(
            [tr.resistance(float(t_TR_curr[m])) for m, tr in enumerate(self.circuit.thermo_resistors)],
            dtype=np.float64,
        )
        i_CL_curr = np.array([cl.i0 for cl in self.circuit.curie_inductors], dtype=np.float64)
        t_CL_curr = np.array([cl.t0 for cl in self.circuit.curie_inductors], dtype=np.float64)
        theta_CL_curr = np.array(
            [cl.theta_c(float(t_CL_curr[m])) for m, cl in enumerate(self.circuit.curie_inductors)],
            dtype=np.float64,
        )
        phi_CL_curr = np.array(
            [
                cl.phi_fn(float(i_CL_curr[m]), float(t_CL_curr[m]))
                for m, cl in enumerate(self.circuit.curie_inductors)
            ],
            dtype=np.float64,
        )

        e_hist[0] = e_curr
        i_L_hist[0] = i_L_curr
        i_LNL_hist[0] = i_LNL_curr
        phi_LNL_hist[0] = phi_LNL_curr
        i_TX_hist[0] = i_TX_curr
        phi_TX_hist[0] = phi_TX_curr
        i_LH_hist[0] = i_LH_curr
        phi_LH_hist[0] = phi_LH_curr
        for m, z_vec in enumerate(z_LH_curr):
            z_LH_hist[0, m, : z_vec.size] = z_vec
        i_V_hist[0] = i_V_curr
        v_C_hist[0] = v_C_curr
        v_CNL_hist[0] = v_CNL_curr
        q_CNL_hist[0] = q_CNL_curr
        q_MEM_hist[0] = q_MEM_curr
        phi_MEM_hist[0] = phi_MEM_curr
        r_MEM_hist[0] = r_MEM_curr
        t_TR_hist[0] = t_TR_curr
        r_TR_hist[0] = r_TR_curr
        phi_JJ_curr = np.array(
            [jj.phi0_rad for jj in self.circuit.josephson_junctions], dtype=np.float64
        )
        v_JJ_e0 = (self.B_JJ.T @ e_curr) if self.n_JJ > 0 else np.zeros(0, dtype=np.float64)
        v_JJ_curr = np.array(
            [
                (jj.v0 if jj.c_j > 0.0 else float(v_JJ_e0[m]))
                for m, jj in enumerate(self.circuit.josephson_junctions)
            ],
            dtype=np.float64,
        )
        i_LVC_curr = np.array([lvc.i0 for lvc in self.circuit.lorentz_coils], dtype=np.float64)
        x_LVC_curr = np.array([lvc.x0 for lvc in self.circuit.lorentz_coils], dtype=np.float64)
        u_LVC_curr = np.array([lvc.u0 for lvc in self.circuit.lorentz_coils], dtype=np.float64)
        q_MEMS_curr = np.array([mems.q0 for mems in self.circuit.electrostatic_mems], dtype=np.float64)
        v_MEMS_curr = np.array([mems.v0 for mems in self.circuit.electrostatic_mems], dtype=np.float64)
        x_MEMS_curr = np.array([mems.x0 for mems in self.circuit.electrostatic_mems], dtype=np.float64)
        u_MEMS_curr = np.array([mems.u0 for mems in self.circuit.electrostatic_mems], dtype=np.float64)

        i_CL_hist[0] = i_CL_curr
        phi_CL_hist[0] = phi_CL_curr
        t_CL_hist[0] = t_CL_curr
        theta_CL_hist[0] = theta_CL_curr
        phi_JJ_hist[0] = phi_JJ_curr
        v_JJ_hist[0] = v_JJ_curr
        i_LVC_hist[0] = i_LVC_curr
        x_LVC_hist[0] = x_LVC_curr
        u_LVC_hist[0] = u_LVC_curr
        q_PZ_curr = np.array([pz.q_d0 for pz in self.circuit.piezo_resonators], dtype=np.float64)
        v_PZ_curr = np.array([pz.v0 for pz in self.circuit.piezo_resonators], dtype=np.float64)
        x_PZ_curr = np.array([pz.x0 for pz in self.circuit.piezo_resonators], dtype=np.float64)
        u_PZ_curr = np.array([pz.u0 for pz in self.circuit.piezo_resonators], dtype=np.float64)
        soc_EC_curr = np.array([ec.soc0 for ec in self.circuit.electrochemical_cells], dtype=np.float64)
        v_dl_EC_curr = np.array(
            [float(ec.v_dl0) for ec in self.circuit.electrochemical_cells], dtype=np.float64
        )
        e_ocv_EC_curr = np.array(
            [ec.e_ocv_fn(ec.soc0) for ec in self.circuit.electrochemical_cells], dtype=np.float64
        )
        v_EC_e0 = (self.B_EC.T @ e_curr) if self.n_EC > 0 else np.zeros(0, dtype=np.float64)
        i_F_EC_init = np.array(
            [
                ec.eval_bv_and_deriv(float(v_dl_EC_curr[m] - e_ocv_EC_curr[m]))[0]
                for m, ec in enumerate(self.circuit.electrochemical_cells)
            ],
            dtype=np.float64,
        )
        i_EC_init = np.array(
            [
                (
                    (float(v_EC_e0[m]) - float(v_dl_EC_curr[m])) / ec.r_s
                    if ec.r_s > 0.0
                    else float(i_F_EC_init[m])
                )
                for m, ec in enumerate(self.circuit.electrochemical_cells)
            ],
            dtype=np.float64,
        )

        q_MEMS_hist[0] = q_MEMS_curr
        v_MEMS_hist[0] = v_MEMS_curr
        x_MEMS_hist[0] = x_MEMS_curr
        u_MEMS_hist[0] = u_MEMS_curr
        q_PZ_hist[0] = q_PZ_curr
        v_PZ_hist[0] = v_PZ_curr
        x_PZ_hist[0] = x_PZ_curr
        u_PZ_hist[0] = u_PZ_curr
        soc_EC_hist[0] = soc_EC_curr
        v_dl_EC_hist[0] = v_dl_EC_curr
        e_ocv_EC_hist[0] = e_ocv_EC_curr

        v_j_OPTO_curr = np.array([op.v_j0 for op in self.circuit.optoelectronic_pns], dtype=np.float64)
        v_OPTO_e0 = (self.B_OPTO.T @ e_curr) if self.n_OPTO > 0 else np.zeros(0, dtype=np.float64)
        i_OPTO_init = np.empty(self.n_OPTO, dtype=np.float64)
        for m, op_el in enumerate(self.circuit.optoelectronic_pns):
            if op_el.r_s > 0.0:
                i_OPTO_init[m] = (float(v_OPTO_e0[m]) - float(v_j_OPTO_curr[m])) / op_el.r_s
            else:
                vj0_m = float(v_j_OPTO_curr[m])
                src_i = self.opto_src_indices[m]
                iph_c0 = 0.0
                if src_i >= 0 and op_el.opt_ctr > 0.0 and float(v_j_OPTO_curr[src_i]) > 0.0:
                    iph_c0 = op_el.opt_ctr * max(
                        0.0, self.circuit.optoelectronic_pns[src_i].i_rad(float(v_j_OPTO_curr[src_i]))
                    )
                i_OPTO_init[m] = (
                    op_el.g_sh * vj0_m
                    + op_el.i_rad(vj0_m)
                    + op_el.i_nr(vj0_m)
                    - (op_el.i_ph_ext(t0) + iph_c0)
                )
        v_j_OPTO_hist[0] = v_j_OPTO_curr

        t_TE_curr = np.array([te.t0 for te in self.circuit.thermoelectric_modules], dtype=np.float64)
        v_TE_e0 = (self.B_TE.T @ e_curr) if self.n_TE > 0 else np.zeros(0, dtype=np.float64)
        i_TE_init = np.array(
            [
                (float(v_TE_e0[m]) - te.alpha_eff(te.t0) * (te.t_amb - te.t0)) / te.r_elec
                for m, te in enumerate(self.circuit.thermoelectric_modules)
            ],
            dtype=np.float64,
        )
        t_TE_hist[0] = t_TE_curr

        if not self.is_nonlinear:
            dim = n + self.n_L + self.n_V
            M = np.zeros((dim, dim), dtype=np.float64)
            M[:n, :n] = self.C_lin_nodal
            if self.n_L > 0:
                M[n : n + self.n_L, n : n + self.n_L] = np.diag(self.l_vec)
            two_over_dt_M = (2.0 / dt) * M

            K_base = np.zeros((dim, dim), dtype=np.float64)
            K_base[:n, :n] = self.G_fixed
            if self.n_L > 0:
                K_base[:n, n : n + self.n_L] = self.B_L
                K_base[n : n + self.n_L, :n] = -self.B_L.T
            if self.n_V > 0:
                K_base[:n, n + self.n_L :] = self.B_V
                K_base[n + self.n_L :, :n] = -self.B_V.T

            A_const = (two_over_dt_M + K_base) if self.n_SW == 0 else None
            x = np.concatenate([e_curr, i_L_curr, i_V_curr])

            for step in range(num_steps):
                t_mid = 0.5 * (t_grid[step] + t_grid[step + 1])
                if A_const is not None:
                    A_stage = A_const
                else:
                    A_stage = two_over_dt_M + K_base
                    g_sw = np.array([sw.g_fn(t_mid) for sw in self.circuit.switches], dtype=np.float64)
                    A_stage[:n, :n] += (self.B_SW * g_sw) @ self.B_SW.T

                rhs = two_over_dt_M @ x
                if self.n_I > 0:
                    u_I = np.array([cs.waveform(t_mid) for cs in self.circuit.current_sources], dtype=np.float64)
                    rhs[:n] -= self.B_I @ u_I
                if self.n_V > 0:
                    u_V = np.array([vs.waveform(t_mid) for vs in self.circuit.voltage_sources], dtype=np.float64)
                    rhs[n + self.n_L :] -= u_V

                x_mid = _solve_equilibrated(A_stage, rhs)
                x = 2.0 * x_mid - x

                e_mid_hist[step] = x_mid[:n]
                i_V_mid_hist[step] = x_mid[n + self.n_L :]
                e_hist[step + 1] = x[:n]
                i_L_hist[step + 1] = x[n : n + self.n_L]
                i_V_hist[step + 1] = x[n + self.n_L :]
                newton_iters[step] = 1

            if self.n_C > 0:
                v_C_hist = e_hist @ self.B_C
            max_res = 0.0
        else:
            # 11-Block Unified Electro-Magneto-Thermal Stage Unknown Vector:
            # z = [e_bar (n), v_cnl_1 (n_CNL), i_lnl_1 (n_LNL), i_tx_1 (n_TXW),
            #      i_lh_1 (n_LH), q_mem_1 (n_MEM), t_tr_1 (n_TR),
            #      i_cl_1 (n_CL), t_cl_1 (n_CL), i_L_lin_bar (n_L), i_V_bar (n_V)]
            off_cnl = n
            off_lnl = off_cnl + self.n_CNL
            off_tx = off_lnl + self.n_LNL
            off_lh = off_tx + self.n_TXW
            off_mem = off_lh + self.n_LH
            off_tr = off_mem + self.n_MEM
            off_cl_i = off_tr + self.n_TR
            off_cl_t = off_cl_i + self.n_CL
            off_jj = off_cl_t + self.n_CL
            off_lvc_i = off_jj + self.n_JJ
            off_lvc_x = off_lvc_i + self.n_LVC
            off_lvc_u = off_lvc_x + self.n_LVC
            off_mems_q = off_lvc_u + self.n_LVC
            off_mems_x = off_mems_q + self.n_MEMS
            off_mems_u = off_mems_x + self.n_MEMS
            off_pz_q = off_mems_u + self.n_MEMS
            off_pz_x = off_pz_q + self.n_PZ
            off_pz_u = off_pz_x + self.n_PZ
            off_ec_i = off_pz_u + self.n_PZ
            off_ec_vdl = off_ec_i + self.n_EC
            off_ec_if = off_ec_vdl + self.n_EC
            off_opto_i = off_ec_if + self.n_EC
            off_opto_vj = off_opto_i + self.n_OPTO
            off_te_i = off_opto_vj + self.n_OPTO
            off_te_t = off_te_i + self.n_TE
            off_L = off_te_t + self.n_TE
            off_V = off_L + self.n_L
            dim = off_V + self.n_V

            z = np.zeros(dim, dtype=np.float64)
            z[:n] = e_curr
            if self.n_CNL > 0:
                z[off_cnl:off_lnl] = v_CNL_curr
            if self.n_LNL > 0:
                z[off_lnl:off_tx] = i_LNL_curr
            if self.n_TXW > 0:
                z[off_tx:off_lh] = i_TX_curr
            if self.n_LH > 0:
                z[off_lh:off_mem] = i_LH_curr
            if self.n_MEM > 0:
                z[off_mem:off_tr] = q_MEM_curr
            if self.n_TR > 0:
                z[off_tr:off_cl_i] = t_TR_curr
            if self.n_CL > 0:
                z[off_cl_i:off_cl_t] = i_CL_curr
                z[off_cl_t:off_jj] = t_CL_curr
            if self.n_JJ > 0:
                z[off_jj:off_lvc_i] = (dt / PHI_0_REDUCED) * v_JJ_curr
            if self.n_LVC > 0:
                z[off_lvc_i:off_lvc_x] = i_LVC_curr
                z[off_lvc_x:off_lvc_u] = x_LVC_curr
                z[off_lvc_u:off_mems_q] = u_LVC_curr
            if self.n_MEMS > 0:
                z[off_mems_q:off_mems_x] = q_MEMS_curr
                z[off_mems_x:off_mems_u] = x_MEMS_curr
                z[off_mems_u:off_pz_q] = u_MEMS_curr
            if self.n_PZ > 0:
                z[off_pz_q:off_pz_x] = q_PZ_curr
                z[off_pz_x:off_pz_u] = x_PZ_curr
                z[off_pz_u:off_ec_i] = u_PZ_curr
            if self.n_EC > 0:
                z[off_ec_i:off_ec_vdl] = i_EC_init
                z[off_ec_vdl:off_ec_if] = v_dl_EC_curr
                z[off_ec_if:off_opto_i] = i_F_EC_init
            if self.n_OPTO > 0:
                z[off_opto_i:off_opto_vj] = i_OPTO_init
                z[off_opto_vj:off_te_i] = v_j_OPTO_curr
            if self.n_TE > 0:
                z[off_te_i:off_te_t] = i_TE_init
                z[off_te_t:off_L] = t_TE_curr
            if self.n_L > 0:
                z[off_L:off_V] = i_L_curr
            if self.n_V > 0:
                z[off_V:] = i_V_curr

            z_turn7_floor = np.ones(dim, dtype=np.float64)
            if self.has_turn7:
                v_fl = 1.0e-5 if self.n_JJ > 0 else 1.0e-2
                i_fl = (
                    min(jj.i_crit for jj in self.circuit.josephson_junctions)
                    if self.n_JJ > 0
                    else 1.0e-4
                )
                z_turn7_floor[:n] = v_fl
                if self.n_JJ > 0:
                    z_turn7_floor[off_jj:off_lvc_i] = 1.0e-4
                for m, lvc_el in enumerate(self.circuit.lorentz_coils):
                    z_turn7_floor[off_lvc_i + m] = 1.0e-4
                    z_turn7_floor[off_lvc_x + m] = 1.0e-6
                    z_turn7_floor[off_lvc_u + m] = 1.0e-4
                for m, mems_el in enumerate(self.circuit.electrostatic_mems):
                    z_turn7_floor[off_mems_q + m] = mems_el.c0 * mems_el.v_pull_in
                    z_turn7_floor[off_mems_x + m] = mems_el.gap0_m
                    z_turn7_floor[off_mems_u + m] = mems_el.gap0_m * math.sqrt(
                        mems_el.k_spring / mems_el.mass_kg
                    )
                for m, pz_el in enumerate(self.circuit.piezo_resonators):
                    q_pz_fl = max(1.0e-15, pz_el.c0 * 1.0)
                    x_pz_fl = max(
                        1.0e-12,
                        (abs(pz_el.k_piezo) * 1.0 / pz_el.k_mech)
                        if abs(pz_el.k_piezo) > 0.0
                        else 1.0e-9,
                    )
                    z_turn7_floor[off_pz_q + m] = q_pz_fl
                    z_turn7_floor[off_pz_x + m] = x_pz_fl
                    z_turn7_floor[off_pz_u + m] = x_pz_fl * math.sqrt(
                        pz_el.k_mech / pz_el.mass_kg
                    )
                for m, ec_el in enumerate(self.circuit.electrochemical_cells):
                    i_ec_fl = max(1.0e-6, ec_el.i0_bv if ec_el.i0_bv > 0.0 else 1.0e-4)
                    z_turn7_floor[off_ec_i + m] = i_ec_fl
                    z_turn7_floor[off_ec_vdl + m] = max(1.0e-2, abs(ec_el.e0_ocv))
                    z_turn7_floor[off_ec_if + m] = i_ec_fl
                for m in range(self.n_OPTO):
                    z_turn7_floor[off_opto_i + m] = 1.0e-5
                    z_turn7_floor[off_opto_vj + m] = 1.0e-2
                for m, te_el in enumerate(self.circuit.thermoelectric_modules):
                    z_turn7_floor[off_te_i + m] = 1.0e-4
                    z_turn7_floor[off_te_t + m] = max(1.0, te_el.t_amb)
                if self.n_L > 0:
                    z_turn7_floor[off_L:off_V] = i_fl
                if self.n_V > 0:
                    z_turn7_floor[off_V:] = i_fl

            max_res = 0.0
            for step in range(num_steps):
                t_mid = 0.5 * (t_grid[step] + t_grid[step + 1])
                G_pass = self._G_passive_at(t_mid)
                A_e_lin = (2.0 / dt) * self.C_lin_nodal + G_pass

                c_lin_rhs = (
                    (2.0 / dt) * (self.B_C @ (self.c_vec * v_C_curr))
                    if self.n_C > 0
                    else np.zeros(n, dtype=np.float64)
                )
                u_I = (
                    np.array([cs.waveform(t_mid) for cs in self.circuit.current_sources], dtype=np.float64)
                    if self.n_I > 0
                    else np.zeros(0, dtype=np.float64)
                )
                i_src_nodal = (self.B_I @ u_I) if self.n_I > 0 else np.zeros(n, dtype=np.float64)
                u_V = (
                    np.array([vs.waveform(t_mid) for vs in self.circuit.voltage_sources], dtype=np.float64)
                    if self.n_V > 0
                    else np.zeros(0, dtype=np.float64)
                )

                if self.n_CNL > 0:
                    z[off_cnl:off_lnl] = v_CNL_curr
                if self.n_LNL > 0:
                    z[off_lnl:off_tx] = i_LNL_curr
                if self.n_TXW > 0:
                    z[off_tx:off_lh] = i_TX_curr
                if self.n_LH > 0:
                    z[off_lh:off_mem] = i_LH_curr
                if self.n_MEM > 0:
                    z[off_mem:off_tr] = q_MEM_curr
                if self.n_TR > 0:
                    z[off_tr:off_cl_i] = t_TR_curr
                f_lvc_ext_mid = (
                    np.array([lvc.f_ext(t_mid) for lvc in self.circuit.lorentz_coils], dtype=np.float64)
                    if self.n_LVC > 0
                    else np.zeros(0, dtype=np.float64)
                )

                if self.n_CL > 0:
                    z[off_cl_i:off_cl_t] = i_CL_curr
                    z[off_cl_t:off_jj] = t_CL_curr
                if self.n_JJ > 0:
                    z[off_jj:off_lvc_i] = (dt / PHI_0_REDUCED) * v_JJ_curr
                if self.n_LVC > 0:
                    z[off_lvc_i:off_lvc_x] = i_LVC_curr
                    z[off_lvc_x:off_lvc_u] = x_LVC_curr + 0.5 * dt * u_LVC_curr
                    z[off_lvc_u:off_mems_q] = u_LVC_curr
                f_pz_ext_mid = (
                    np.array([pz.f_ext(t_mid) for pz in self.circuit.piezo_resonators], dtype=np.float64)
                    if self.n_PZ > 0
                    else np.zeros(0, dtype=np.float64)
                )
                if self.n_MEMS > 0:
                    z[off_mems_q:off_mems_x] = q_MEMS_curr
                    z[off_mems_x:off_mems_u] = np.minimum(
                        x_MEMS_curr + dt * u_MEMS_curr,
                        np.array([0.99 * m.gap0_m for m in self.circuit.electrostatic_mems], dtype=np.float64),
                    )
                    z[off_mems_u:off_pz_q] = u_MEMS_curr
                if self.n_PZ > 0:
                    z[off_pz_q:off_pz_x] = q_PZ_curr
                    z[off_pz_x:off_pz_u] = x_PZ_curr + dt * u_PZ_curr
                    z[off_pz_u:off_ec_i] = u_PZ_curr
                if self.n_EC > 0:
                    z[off_ec_vdl:off_ec_if] = v_dl_EC_curr
                    for m_ec, ec_el in enumerate(self.circuit.electrochemical_cells):
                        if ec_el.is_pure_edlc:
                            z[off_ec_if + m_ec] = 0.0
                i_ph_ext_mid = (
                    np.array([op.i_ph_ext(t_mid) for op in self.circuit.optoelectronic_pns], dtype=np.float64)
                    if self.n_OPTO > 0
                    else np.zeros(0, dtype=np.float64)
                )
                if self.n_OPTO > 0:
                    z[off_opto_vj:off_te_i] = v_j_OPTO_curr
                p_te_heat_mid = (
                    np.array([te.p_heat_ext(t_mid) for te in self.circuit.thermoelectric_modules], dtype=np.float64)
                    if self.n_TE > 0
                    else np.zeros(0, dtype=np.float64)
                )
                if self.n_TE > 0:
                    z[off_te_t:off_L] = t_TE_curr
                if self.n_L > 0:
                    z[off_L:off_V] = i_L_curr

                def eval_residual_and_jacobian(
                    z_vec: np.ndarray,
                    build_jac: bool = True,
                    prev_i1_lh: Optional[np.ndarray] = None,
                ) -> Tuple[np.ndarray, Optional[np.ndarray]]:
                    e_b = z_vec[:n]
                    v1_cnl = z_vec[off_cnl:off_lnl]
                    i1_lnl = z_vec[off_lnl:off_tx]
                    i1_tx = z_vec[off_tx:off_lh]
                    i1_lh = z_vec[off_lh:off_mem]
                    q1_mem = z_vec[off_mem:off_tr]
                    t1_tr = z_vec[off_tr:off_cl_i]
                    i1_cl = z_vec[off_cl_i:off_cl_t]
                    t1_cl = z_vec[off_cl_t:off_jj]
                    dphi_jj = z_vec[off_jj:off_lvc_i]
                    i_lvc_b = z_vec[off_lvc_i:off_lvc_x]
                    x_lvc_b = z_vec[off_lvc_x:off_lvc_u]
                    u_lvc_b = z_vec[off_lvc_u:off_mems_q]
                    q1_mems = z_vec[off_mems_q:off_mems_x]
                    x1_mems = z_vec[off_mems_x:off_mems_u]
                    u1_mems = z_vec[off_mems_u:off_pz_q]
                    q1_pz = z_vec[off_pz_q:off_pz_x]
                    x1_pz = z_vec[off_pz_x:off_pz_u]
                    u1_pz = z_vec[off_pz_u:off_ec_i]
                    i_ec_b = z_vec[off_ec_i:off_ec_vdl]
                    vdl_ec_b = z_vec[off_ec_vdl:off_ec_if]
                    if_ec_b = z_vec[off_ec_if:off_opto_i]
                    i_opto_b = z_vec[off_opto_i:off_opto_vj]
                    vj_opto_b = z_vec[off_opto_vj:off_te_i]
                    i_te_b = z_vec[off_te_i:off_te_t]
                    t1_te = z_vec[off_te_t:off_L]
                    iL_b = z_vec[off_L:off_V]
                    iV_b = z_vec[off_V:]

                    F = np.zeros(dim, dtype=np.float64)
                    F[:n] = (A_e_lin @ e_b) - c_lin_rhs + i_src_nodal

                    if self.n_CNL > 0:
                        q1 = np.array(
                            [c.q_fn(float(v1_cnl[m])) for m, c in enumerate(self.circuit.nonlinear_capacitors)],
                            dtype=np.float64,
                        )
                        vbar = np.array(
                            [
                                c.v_bar_fn(float(v_CNL_curr[m]), float(v1_cnl[m]))
                                for m, c in enumerate(self.circuit.nonlinear_capacitors)
                            ],
                            dtype=np.float64,
                        )
                        F[:n] += (1.0 / dt) * (self.B_CNL @ (q1 - q_CNL_curr))
                        F[off_cnl:off_lnl] = vbar - (self.B_CNL.T @ e_b)

                    if self.n_LNL > 0:
                        phi1 = np.array(
                            [
                                ind.phi_fn(float(i1_lnl[m]))
                                for m, ind in enumerate(self.circuit.nonlinear_inductors)
                            ],
                            dtype=np.float64,
                        )
                        ibar_lnl = np.array(
                            [
                                ind.i_bar_fn(float(i_LNL_curr[m]), float(i1_lnl[m]))
                                for m, ind in enumerate(self.circuit.nonlinear_inductors)
                            ],
                            dtype=np.float64,
                        )
                        F[:n] += self.B_LNL @ ibar_lnl
                        F[off_lnl:off_tx] = (1.0 / dt) * (phi1 - phi_LNL_curr) - (self.B_LNL.T @ e_b)

                    if self.n_TXW > 0:
                        phi1_tx = np.zeros(self.n_TXW, dtype=np.float64)
                        ibar_tx = np.zeros(self.n_TXW, dtype=np.float64)
                        v_tx_bar = self.B_TX.T @ e_b
                        for tx_idx, tx in enumerate(self.circuit.transformers):
                            sl = self.tx_slices[tx_idx]
                            phi1_tx[sl] = tx.phi_fn(i1_tx[sl])
                            ibar_tx[sl] = tx.i_bar_fn(i_TX_curr[sl], i1_tx[sl])
                            if tx.g_eddy > 0.0 or tx.g_exc > 0.0:
                                b0 = self.B_TX[:, sl.start]
                                F[:n] += b0 * tx.core_loss_current(float(v_tx_bar[sl.start]))
                        F[:n] += self.B_TX @ ibar_tx
                        F[off_tx:off_lh] = (1.0 / dt) * (phi1_tx - phi_TX_curr) - v_tx_bar
                    else:
                        v_tx_bar = np.zeros(0, dtype=np.float64)

                    if self.n_LH > 0:
                        v_lh_bar = self.B_LH.T @ e_b
                        phi1_lh = np.array(
                            [
                                lh.phi_step_fn(float(i1_lh[m]), z_LH_curr[m])
                                for m, lh in enumerate(self.circuit.hysteretic_inductors)
                            ],
                            dtype=np.float64,
                        )
                        ibar_lh = np.array(
                            [
                                lh.i_bar_fn(float(i_LH_curr[m]), float(i1_lh[m]), z_LH_curr[m])
                                for m, lh in enumerate(self.circuit.hysteretic_inductors)
                            ],
                            dtype=np.float64,
                        )
                        F[:n] += self.B_LH @ ibar_lh
                        if self.has_lh_core_loss:
                            i_lh_loss = np.array(
                                [
                                    lh.core_loss_current(float(v_lh_bar[m]))
                                    for m, lh in enumerate(self.circuit.hysteretic_inductors)
                                ],
                                dtype=np.float64,
                            )
                            F[:n] += self.B_LH @ i_lh_loss
                        F[off_lh:off_mem] = (1.0 / dt) * (phi1_lh - phi_LH_curr) - v_lh_bar
                    else:
                        v_lh_bar = np.zeros(0, dtype=np.float64)

                    if self.n_MEM > 0:
                        i_mem_bar = (1.0 / dt) * (q1_mem - q_MEM_curr)
                        dphi_mem = np.array(
                            [
                                mem.delta_flux_fn(float(q_MEM_curr[m]), float(q1_mem[m]))
                                for m, mem in enumerate(self.circuit.memristors)
                            ],
                            dtype=np.float64,
                        )
                        F[:n] += self.B_MEM @ i_mem_bar
                        F[off_mem:off_tr] = (1.0 / dt) * dphi_mem - (self.B_MEM.T @ e_b)

                    if self.n_TR > 0:
                        v_tr_bar = self.B_TR.T @ e_b
                        i_tr_bar = np.empty(self.n_TR, dtype=np.float64)
                        r_tr_bar = np.empty(self.n_TR, dtype=np.float64)
                        dr_tr_bar = np.empty(self.n_TR, dtype=np.float64)
                        dtln_tr_dt1 = np.empty(self.n_TR, dtype=np.float64)
                        for m, tr_el in enumerate(self.circuit.thermo_resistors):
                            t0_m = float(t_TR_curr[m])
                            t1_m = float(t1_tr[m])
                            t_bar_m = 0.5 * (t0_m + t1_m)
                            rm, drm = tr_el.resistance_and_deriv(t_bar_m)
                            tln_m, dtln_m = _log_mean_temp_and_deriv(t0_m, t1_m)
                            vm = float(v_tr_bar[m])
                            im = vm / rm
                            i_tr_bar[m] = im
                            r_tr_bar[m] = rm
                            dr_tr_bar[m] = drm
                            dtln_tr_dt1[m] = dtln_m
                            F[off_tr + m] = (
                                (tr_el.c_th / dt) * (t1_m - t0_m)
                                + tr_el.g_th * (tln_m - tr_el.t_amb)
                                - vm * im
                            )
                        F[:n] += self.B_TR @ i_tr_bar
                    else:
                        i_tr_bar = np.zeros(0, dtype=np.float64)
                        r_tr_bar = np.zeros(0, dtype=np.float64)
                        dr_tr_bar = np.zeros(0, dtype=np.float64)
                        dtln_tr_dt1 = np.zeros(0, dtype=np.float64)

                    if self.n_CL > 0:
                        v_cl_bar = self.B_CL.T @ e_b
                        i_cl_tot = np.empty(self.n_CL, dtype=np.float64)
                        dib_cl_di1 = np.empty(self.n_CL, dtype=np.float64)
                        dib_cl_dt1 = np.empty(self.n_CL, dtype=np.float64)
                        dphi_cl_di1 = np.empty(self.n_CL, dtype=np.float64)
                        dphi_cl_dt1 = np.empty(self.n_CL, dtype=np.float64)
                        dqmc_cl_di1 = np.empty(self.n_CL, dtype=np.float64)
                        dqmc_cl_dt1 = np.empty(self.n_CL, dtype=np.float64)
                        dtln_cl_dt1 = np.empty(self.n_CL, dtype=np.float64)
                        for m, cl_el in enumerate(self.circuit.curie_inductors):
                            i0_m = float(i_CL_curr[m])
                            t0_m = float(t_CL_curr[m])
                            i1_m = float(i1_cl[m])
                            t1_m = float(t1_cl[m])
                            vm = float(v_cl_bar[m])
                            ibar_m, dib_i, dib_t, q_mc_m, dq_i, dq_t = cl_el.q_mc_and_derivs(
                                i0_m, t0_m, i1_m, t1_m
                            )
                            th1_m, dth1_m = cl_el.theta_and_deriv(t1_m)
                            s1_m, ds1_m = cl_el.s_and_deriv(i1_m)
                            phi1_m = cl_el.l_inf * i1_m + cl_el.phi_sat0 * th1_m * s1_m
                            tln_m, dtln_m = _log_mean_temp_and_deriv(t0_m, t1_m)

                            i_cl_tot[m] = ibar_m + cl_el.g_eddy * vm
                            dib_cl_di1[m] = dib_i
                            dib_cl_dt1[m] = dib_t
                            dphi_cl_di1[m] = cl_el.l_inf + cl_el.phi_sat0 * th1_m * ds1_m
                            dphi_cl_dt1[m] = cl_el.phi_sat0 * s1_m * dth1_m
                            dqmc_cl_di1[m] = dq_i
                            dqmc_cl_dt1[m] = dq_t
                            dtln_cl_dt1[m] = dtln_m

                            F[off_cl_i + m] = (1.0 / dt) * (phi1_m - float(phi_CL_curr[m])) - vm
                            F[off_cl_t + m] = (
                                (cl_el.c_th / dt) * (t1_m - t0_m)
                                + (1.0 / dt) * q_mc_m
                                + cl_el.g_th * (tln_m - cl_el.t_amb)
                                - cl_el.g_eddy * (vm * vm)
                            )
                        F[:n] += self.B_CL @ i_cl_tot
                    else:
                        v_cl_bar = np.zeros(0, dtype=np.float64)
                        dib_cl_di1 = np.zeros(0, dtype=np.float64)
                        dib_cl_dt1 = np.zeros(0, dtype=np.float64)
                        dphi_cl_di1 = np.zeros(0, dtype=np.float64)
                        dphi_cl_dt1 = np.zeros(0, dtype=np.float64)
                        dqmc_cl_di1 = np.zeros(0, dtype=np.float64)
                        dqmc_cl_dt1 = np.zeros(0, dtype=np.float64)
                        dtln_cl_dt1 = np.zeros(0, dtype=np.float64)

                    if self.n_D > 0:
                        v_d = self.B_D.T @ e_b
                        i_d = np.array(
                            [d.current(float(v_d[m])) for m, d in enumerate(self.circuit.diodes)],
                            dtype=np.float64,
                        )
                        F[:n] += self.B_D @ i_d
                    else:
                        v_d = np.zeros(0, dtype=np.float64)

                    if self.n_MOS > 0:
                        v_mos_gs = self.B_MOS_GS.T @ e_b
                        v_mos_gd = -self.B_MOS_DG.T @ e_b
                        i_mos_ds = np.empty(self.n_MOS, dtype=np.float64)
                        g_mos_s = np.empty(self.n_MOS, dtype=np.float64)
                        g_mos_d = np.empty(self.n_MOS, dtype=np.float64)
                        for m, mos in enumerate(self.circuit.mosfets):
                            f_s, gs_v = mos.f_and_g_ch(float(v_mos_gs[m]))
                            f_d, gd_v = mos.f_and_g_ch(float(v_mos_gd[m]))
                            i_mos_ds[m] = f_s - f_d
                            g_mos_s[m] = gs_v
                            g_mos_d[m] = gd_v
                        F[:n] += self.B_MOS_DS @ i_mos_ds
                    else:
                        g_mos_s = np.zeros(0, dtype=np.float64)
                        g_mos_d = np.zeros(0, dtype=np.float64)

                    if self.n_JJ > 0:
                        v_jj_b = self.B_JJ.T @ e_b
                        i_jj_tot = np.empty(self.n_JJ, dtype=np.float64)
                        di_jj_sc_ddphi = np.empty(self.n_JJ, dtype=np.float64)
                        for m, jj_el in enumerate(self.circuit.josephson_junctions):
                            isc_m, disc_m = jj_el.i_sc_step_and_deriv(
                                float(phi_JJ_curr[m]), float(dphi_jj[m])
                            )
                            vm = float(v_jj_b[m])
                            ic_m = (2.0 * jj_el.c_j / dt) * (vm - float(v_JJ_curr[m]))
                            i_jj_tot[m] = isc_m + jj_el.g_n * vm + ic_m
                            di_jj_sc_ddphi[m] = disc_m
                            F[off_jj + m] = (PHI_0_REDUCED / dt) * float(dphi_jj[m]) - vm
                        F[:n] += self.B_JJ @ i_jj_tot
                    else:
                        di_jj_sc_ddphi = np.zeros(0, dtype=np.float64)

                    if self.n_LVC > 0:
                        v_lvc_b = self.B_LVC.T @ e_b
                        F[:n] += self.B_LVC @ i_lvc_b
                        for m, lvc_el in enumerate(self.circuit.lorentz_coils):
                            ib_m = float(i_lvc_b[m])
                            xb_m = float(x_lvc_b[m])
                            ub_m = float(u_lvc_b[m])
                            F[off_lvc_i + m] = (
                                (2.0 * lvc_el.l_elec / dt) * (ib_m - float(i_LVC_curr[m]))
                                + lvc_el.r_elec * ib_m
                                + lvc_el.k_bl * ub_m
                                - float(v_lvc_b[m])
                            )
                            F[off_lvc_x + m] = (2.0 / dt) * (xb_m - float(x_LVC_curr[m])) - ub_m
                            F[off_lvc_u + m] = (
                                (2.0 * lvc_el.mass_kg / dt) * (ub_m - float(u_LVC_curr[m]))
                                + lvc_el.b_visc * ub_m
                                + lvc_el.k_spring * xb_m
                                - lvc_el.k_bl * ib_m
                                - float(f_lvc_ext_mid[m])
                            )

                    if self.n_MEMS > 0:
                        v_mems_term = self.B_MEMS.T @ e_b
                        F[:n] += (1.0 / dt) * (self.B_MEMS @ (q1_mems - q_MEMS_curr))
                        dv_mems_dq1 = np.empty(self.n_MEMS, dtype=np.float64)
                        dv_mems_dx1 = np.empty(self.n_MEMS, dtype=np.float64)
                        df_maxw_dq1 = np.empty(self.n_MEMS, dtype=np.float64)
                        df_stop_dx1 = np.empty(self.n_MEMS, dtype=np.float64)
                        for m, mems_el in enumerate(self.circuit.electrostatic_mems):
                            q0_m = float(q_MEMS_curr[m])
                            x0_m = float(x_MEMS_curr[m])
                            u0_m = float(u_MEMS_curr[m])
                            q1_m = float(q1_mems[m])
                            x1_m = float(x1_mems[m])
                            u1_m = float(u1_mems[m])
                            vc_b, dvc_q, dvc_x = mems_el.v_bar_and_derivs(q0_m, x0_m, q1_m, x1_m)
                            f_mx, dfmx_q = mems_el.f_maxwell_bar_and_deriv(q0_m, q1_m)
                            f_st, dfst_x = mems_el.f_stop_secant_and_deriv(x0_m, x1_m)
                            u_bar_m = 0.5 * (u0_m + u1_m)
                            x_bar_m = 0.5 * (x0_m + x1_m)
                            dv_mems_dq1[m] = dvc_q
                            dv_mems_dx1[m] = dvc_x
                            df_maxw_dq1[m] = dfmx_q
                            df_stop_dx1[m] = dfst_x
                            F[off_mems_q + m] = vc_b - float(v_mems_term[m])
                            F[off_mems_x + m] = (1.0 / dt) * (x1_m - x0_m) - u_bar_m
                            F[off_mems_u + m] = (
                                (mems_el.mass_kg / dt) * (u1_m - u0_m)
                                + mems_el.b_visc * u_bar_m
                                + mems_el.k_spring * x_bar_m
                                + f_st
                                - f_mx
                            )
                    else:
                        dv_mems_dq1 = np.zeros(0, dtype=np.float64)
                        dv_mems_dx1 = np.zeros(0, dtype=np.float64)
                        df_maxw_dq1 = np.zeros(0, dtype=np.float64)
                        df_stop_dx1 = np.zeros(0, dtype=np.float64)

                    if self.n_PZ > 0:
                        v_pz_term = self.B_PZ.T @ e_b
                        i_pz_tot = np.empty(self.n_PZ, dtype=np.float64)
                        dv_pz_dq1 = np.empty(self.n_PZ, dtype=np.float64)
                        dv_pz_dx1 = np.empty(self.n_PZ, dtype=np.float64)
                        df_es_dq1 = np.empty(self.n_PZ, dtype=np.float64)
                        for m, pz_el in enumerate(self.circuit.piezo_resonators):
                            q0_p = float(q_PZ_curr[m])
                            x0_p = float(x_PZ_curr[m])
                            u0_p = float(u_PZ_curr[m])
                            q1_p = float(q1_pz[m])
                            x1_p = float(x1_pz[m])
                            u1_p = float(u1_pz[m])
                            vd_b, dvd_q, dvd_x = pz_el.v_d_bar_and_derivs(q0_p, x0_p, q1_p, x1_p)
                            fes_b, dfes_q = pz_el.f_es_bar_and_deriv(q0_p, q1_p)
                            u_bar_p = 0.5 * (u0_p + u1_p)
                            x_bar_p = 0.5 * (x0_p + x1_p)
                            vt_p = float(v_pz_term[m])
                            i_pz_tot[m] = (q1_p - q0_p) / dt + pz_el.k_piezo * u_bar_p
                            dv_pz_dq1[m] = dvd_q
                            dv_pz_dx1[m] = dvd_x
                            df_es_dq1[m] = dfes_q
                            F[off_pz_q + m] = vd_b - vt_p
                            F[off_pz_x + m] = (x1_p - x0_p) / dt - u_bar_p
                            F[off_pz_u + m] = (
                                (pz_el.mass_kg / dt) * (u1_p - u0_p)
                                + pz_el.b_visc * u_bar_p
                                + pz_el.k_mech * x_bar_p
                                - pz_el.k_piezo * vt_p
                                - fes_b
                                - float(f_pz_ext_mid[m])
                            )
                        F[:n] += self.B_PZ @ i_pz_tot
                    else:
                        dv_pz_dq1 = np.zeros(0, dtype=np.float64)
                        dv_pz_dx1 = np.zeros(0, dtype=np.float64)
                        df_es_dq1 = np.zeros(0, dtype=np.float64)

                    if self.n_EC > 0:
                        v_ec_term = self.B_EC.T @ e_b
                        F[:n] += self.B_EC @ i_ec_b
                        g_bv_vec = np.zeros(self.n_EC, dtype=np.float64)
                        deocv_dxi1_vec = np.zeros(self.n_EC, dtype=np.float64)
                        for m, ec_el in enumerate(self.circuit.electrochemical_cells):
                            ic_m = float(i_ec_b[m])
                            vdl_m = float(vdl_ec_b[m])
                            if_m = float(if_ec_b[m])
                            vt_m = float(v_ec_term[m])
                            i_dl_m = (2.0 * ec_el.c_dl / dt) * (vdl_m - float(v_dl_EC_curr[m]))
                            F[off_ec_i + m] = vdl_m + ec_el.r_s * ic_m - vt_m
                            F[off_ec_vdl + m] = i_dl_m + if_m - ic_m
                            if ec_el.is_pure_edlc:
                                F[off_ec_if + m] = if_m
                            else:
                                xi0_m = float(soc_EC_curr[m])
                                xi1_m = xi0_m + (dt / ec_el.q_cap) * if_m
                                eocv_b, deocv_x1 = ec_el.eval_ocv_secant_and_deriv(xi0_m, xi1_m)
                                eta_b = vdl_m - eocv_b
                                ibv_m, gbv_m = ec_el.eval_bv_and_deriv(eta_b)
                                g_bv_vec[m] = gbv_m
                                deocv_dxi1_vec[m] = deocv_x1
                                F[off_ec_if + m] = if_m - ibv_m
                    else:
                        g_bv_vec = np.zeros(0, dtype=np.float64)
                        deocv_dxi1_vec = np.zeros(0, dtype=np.float64)

                    if self.n_OPTO > 0:
                        v_opto_term = self.B_OPTO.T @ e_b
                        F[:n] += self.B_OPTO @ i_opto_b
                        i_rad_vec = np.empty(self.n_OPTO, dtype=np.float64)
                        g_rad_vec = np.empty(self.n_OPTO, dtype=np.float64)
                        i_nr_vec = np.empty(self.n_OPTO, dtype=np.float64)
                        g_nr_vec = np.empty(self.n_OPTO, dtype=np.float64)
                        for m, op_el in enumerate(self.circuit.optoelectronic_pns):
                            vj_m = float(vj_opto_b[m])
                            ir_m, gr_m = op_el.eval_rad_and_deriv(vj_m)
                            inr_m, gnr_m = op_el.eval_nr_and_deriv(vj_m)
                            i_rad_vec[m] = ir_m
                            g_rad_vec[m] = gr_m
                            i_nr_vec[m] = inr_m
                            g_nr_vec[m] = gnr_m
                        for m, op_el in enumerate(self.circuit.optoelectronic_pns):
                            iop_m = float(i_opto_b[m])
                            vj_m = float(vj_opto_b[m])
                            vt_m = float(v_opto_term[m])
                            iph_tot_m = float(i_ph_ext_mid[m])
                            src_i = self.opto_src_indices[m]
                            if src_i >= 0 and op_el.opt_ctr > 0.0 and float(vj_opto_b[src_i]) > 0.0:
                                iph_tot_m += op_el.opt_ctr * max(0.0, float(i_rad_vec[src_i]))
                            icj_m = (
                                (2.0 * op_el.c_j / dt) * (vj_m - float(v_j_OPTO_curr[m]))
                                if op_el.c_j > 0.0
                                else 0.0
                            )
                            F[off_opto_i + m] = vj_m + op_el.r_s * iop_m - vt_m
                            F[off_opto_vj + m] = (
                                icj_m
                                + op_el.g_sh * vj_m
                                + float(i_rad_vec[m])
                                + float(i_nr_vec[m])
                                - iph_tot_m
                                - iop_m
                            )
                    else:
                        g_rad_vec = np.zeros(0, dtype=np.float64)
                        g_nr_vec = np.zeros(0, dtype=np.float64)

                    if self.n_TE > 0:
                        v_te_term = self.B_TE.T @ e_b
                        F[:n] += self.B_TE @ i_te_b
                        dvsb_dt1_vec = np.empty(self.n_TE, dtype=np.float64)
                        dft_di_vec = np.empty(self.n_TE, dtype=np.float64)
                        dft_dt1_vec = np.empty(self.n_TE, dtype=np.float64)
                        for m, te_el in enumerate(self.circuit.thermoelectric_modules):
                            ite_m = float(i_te_b[m])
                            t0_m = float(t_TE_curr[m])
                            t1_m = float(t1_te[m])
                            vt_m = float(v_te_term[m])
                            tln_m, dtln_m = _log_mean_temp_and_deriv(t0_m, t1_m)
                            alpha_bar_m = te_el.alpha_seebeck + 0.5 * te_el.alpha_thomson * (
                                tln_m + te_el.t_amb
                            )
                            v_sb_m = alpha_bar_m * (te_el.t_amb - tln_m)
                            F[off_te_i + m] = te_el.r_elec * ite_m + v_sb_m - vt_m
                            F[off_te_t + m] = (
                                (te_el.c_th / dt) * (t1_m - t0_m)
                                + alpha_bar_m * tln_m * ite_m
                                - 0.5 * te_el.r_elec * (ite_m * ite_m)
                                + te_el.k_therm * (tln_m - te_el.t_amb)
                                - float(p_te_heat_mid[m])
                            )
                            dvsb_dt1_vec[m] = -(
                                te_el.alpha_seebeck + te_el.alpha_thomson * tln_m
                            ) * dtln_m
                            dft_di_vec[m] = alpha_bar_m * tln_m - te_el.r_elec * ite_m
                            dft_dt1_vec[m] = (te_el.c_th / dt) + (
                                (alpha_bar_m + 0.5 * te_el.alpha_thomson * tln_m) * ite_m
                                + te_el.k_therm
                            ) * dtln_m
                    else:
                        dvsb_dt1_vec = np.zeros(0, dtype=np.float64)
                        dft_di_vec = np.zeros(0, dtype=np.float64)
                        dft_dt1_vec = np.zeros(0, dtype=np.float64)

                    if self.n_L > 0:
                        F[:n] += self.B_L @ iL_b
                        F[off_L:off_V] = (2.0 / dt) * self.l_vec * (iL_b - i_L_curr) - (self.B_L.T @ e_b)

                    if self.n_V > 0:
                        F[:n] += self.B_V @ iV_b
                        F[off_V:] = -(self.B_V.T @ e_b) + u_V

                    if not build_jac:
                        return F, None

                    J = np.zeros((dim, dim), dtype=np.float64)
                    J[:n, :n] = A_e_lin
                    if self.n_D > 0:
                        g_d = np.array(
                            [d.conductance(float(v_d[m])) for m, d in enumerate(self.circuit.diodes)],
                            dtype=np.float64,
                        )
                        J[:n, :n] += (self.B_D * g_d) @ self.B_D.T

                    if self.n_MOS > 0:
                        J[:n, :n] += (
                            (self.B_MOS_DS * g_mos_s) @ self.B_MOS_GS.T
                            + (self.B_MOS_DS * g_mos_d) @ self.B_MOS_DG.T
                        )

                    if self.has_lh_core_loss:
                        g_lh_loss = np.array(
                            [
                                lh.core_loss_conductance(float(v_lh_bar[m]))
                                for m, lh in enumerate(self.circuit.hysteretic_inductors)
                            ],
                            dtype=np.float64,
                        )
                        J[:n, :n] += (self.B_LH * g_lh_loss) @ self.B_LH.T

                    if self.has_tx_core_loss:
                        for tx_idx, tx in enumerate(self.circuit.transformers):
                            if tx.g_eddy > 0.0 or tx.g_exc > 0.0:
                                col0 = self.tx_slices[tx_idx].start
                                b0 = self.B_TX[:, col0]
                                J[:n, :n] += tx.core_loss_conductance(float(v_tx_bar[col0])) * np.outer(b0, b0)

                    if self.n_CNL > 0:
                        dq1 = np.array(
                            [c.dq_fn(float(v1_cnl[m])) for m, c in enumerate(self.circuit.nonlinear_capacitors)],
                            dtype=np.float64,
                        )
                        dvbar1 = np.array(
                            [
                                c.dv_bar_dv1_fn(float(v_CNL_curr[m]), float(v1_cnl[m]))
                                for m, c in enumerate(self.circuit.nonlinear_capacitors)
                            ],
                            dtype=np.float64,
                        )
                        J[:n, off_cnl:off_lnl] = (1.0 / dt) * (self.B_CNL * dq1)
                        J[off_cnl:off_lnl, :n] = -self.B_CNL.T
                        J[off_cnl:off_lnl, off_cnl:off_lnl] = np.diag(dvbar1)

                    if self.n_LNL > 0:
                        dphi1 = np.array(
                            [
                                ind.dphi_fn(float(i1_lnl[m]))
                                for m, ind in enumerate(self.circuit.nonlinear_inductors)
                            ],
                            dtype=np.float64,
                        )
                        dibar1 = np.array(
                            [
                                ind.di_bar_di1_fn(float(i_LNL_curr[m]), float(i1_lnl[m]))
                                for m, ind in enumerate(self.circuit.nonlinear_inductors)
                            ],
                            dtype=np.float64,
                        )
                        J[:n, off_lnl:off_tx] = self.B_LNL * dibar1
                        J[off_lnl:off_tx, :n] = -self.B_LNL.T
                        J[off_lnl:off_tx, off_lnl:off_tx] = np.diag((1.0 / dt) * dphi1)

                    if self.n_TXW > 0:
                        J[off_tx:off_lh, :n] = -self.B_TX.T
                        for tx_idx, tx in enumerate(self.circuit.transformers):
                            sl = self.tx_slices[tx_idx]
                            g_sl = slice(off_tx + sl.start, off_tx + sl.stop)
                            D_phi = tx.dphi_fn(i1_tx[sl])
                            D_ibar = tx.di_bar_di1_fn(i_TX_curr[sl], i1_tx[sl])
                            J[:n, g_sl] = self.B_TX[:, sl] @ D_ibar
                            J[g_sl, g_sl] = (1.0 / dt) * D_phi

                    if self.n_LH > 0:
                        dphi1_lh = np.zeros(self.n_LH, dtype=np.float64)
                        dibar1_lh = np.zeros(self.n_LH, dtype=np.float64)
                        for m, lh in enumerate(self.circuit.hysteretic_inductors):
                            im_curr = float(i1_lh[m])
                            im0 = float(i_LH_curr[m])
                            use_secant = False
                            if prev_i1_lh is not None:
                                im_prev = float(prev_i1_lh[m])
                                di_sec = im_curr - im_prev
                                if abs(di_sec) > 1e-14:
                                    # Use monotone secant slope if pinning state flipped across iterates
                                    d_curr = lh.dphi_di1_fn(im0, im_curr, z_LH_curr[m])
                                    d_prev = lh.dphi_di1_fn(im0, im_prev, z_LH_curr[m])
                                    if abs(d_curr - d_prev) > 1e-12 * max(d_curr, d_prev):
                                        use_secant = True
                                        dphi1_lh[m] = (
                                            lh.phi_step_fn(im_curr, z_LH_curr[m])
                                            - lh.phi_step_fn(im_prev, z_LH_curr[m])
                                        ) / di_sec
                                        dibar1_lh[m] = (
                                            lh.i_bar_fn(im0, im_curr, z_LH_curr[m])
                                            - lh.i_bar_fn(im0, im_prev, z_LH_curr[m])
                                        ) / di_sec
                            if not use_secant:
                                dphi1_lh[m] = lh.dphi_di1_fn(im0, im_curr, z_LH_curr[m])
                                dibar1_lh[m] = lh.di_bar_di1_fn(im0, im_curr, z_LH_curr[m])

                        J[:n, off_lh:off_mem] = self.B_LH * dibar1_lh
                        J[off_lh:off_mem, :n] = -self.B_LH.T
                        J[off_lh:off_mem, off_lh:off_mem] = np.diag((1.0 / dt) * dphi1_lh)

                    if self.n_MEM > 0:
                        m_q1 = np.array(
                            [mem.memristance(float(q1_mem[m])) for m, mem in enumerate(self.circuit.memristors)],
                            dtype=np.float64,
                        )
                        J[:n, off_mem:off_tr] = (1.0 / dt) * self.B_MEM
                        J[off_mem:off_tr, :n] = -self.B_MEM.T
                        J[off_mem:off_tr, off_mem:off_tr] = np.diag((1.0 / dt) * m_q1)

                    if self.n_TR > 0:
                        g_tr_bar = 1.0 / r_tr_bar
                        J[:n, :n] += (self.B_TR * g_tr_bar) @ self.B_TR.T
                        di_tr_dt1 = -0.5 * i_tr_bar * (dr_tr_bar * g_tr_bar)
                        J[:n, off_tr:off_cl_i] = self.B_TR * di_tr_dt1
                        J[off_tr:off_cl_i, :n] = (-2.0 * i_tr_bar)[:, None] * self.B_TR.T
                        diag_tr = np.array(
                            [
                                (tr_el.c_th / dt)
                                + tr_el.g_th * float(dtln_tr_dt1[m])
                                + 0.5 * (float(i_tr_bar[m]) ** 2) * float(dr_tr_bar[m])
                                for m, tr_el in enumerate(self.circuit.thermo_resistors)
                            ],
                            dtype=np.float64,
                        )
                        J[off_tr:off_cl_i, off_tr:off_cl_i] = np.diag(diag_tr)

                    if self.n_CL > 0:
                        g_cl_eddy = np.array(
                            [cl_el.g_eddy for cl_el in self.circuit.curie_inductors], dtype=np.float64
                        )
                        if np.any(g_cl_eddy > 0.0):
                            J[:n, :n] += (self.B_CL * g_cl_eddy) @ self.B_CL.T
                        J[:n, off_cl_i:off_cl_t] = self.B_CL * dib_cl_di1
                        J[:n, off_cl_t:off_jj] = self.B_CL * dib_cl_dt1

                        J[off_cl_i:off_cl_t, :n] = -self.B_CL.T
                        J[off_cl_i:off_cl_t, off_cl_i:off_cl_t] = np.diag((1.0 / dt) * dphi_cl_di1)
                        J[off_cl_i:off_cl_t, off_cl_t:off_jj] = np.diag((1.0 / dt) * dphi_cl_dt1)

                        J[off_cl_t:off_jj, :n] = (-2.0 * g_cl_eddy * v_cl_bar)[:, None] * self.B_CL.T
                        J[off_cl_t:off_jj, off_cl_i:off_cl_t] = np.diag((1.0 / dt) * dqmc_cl_di1)
                        diag_cl_t = np.array(
                            [
                                (cl_el.c_th / dt)
                                + (1.0 / dt) * float(dqmc_cl_dt1[m])
                                + cl_el.g_th * float(dtln_cl_dt1[m])
                                for m, cl_el in enumerate(self.circuit.curie_inductors)
                            ],
                            dtype=np.float64,
                        )
                        J[off_cl_t:off_jj, off_cl_t:off_jj] = np.diag(diag_cl_t)

                    if self.n_JJ > 0:
                        g_jj_eff = self.jj_g_vec + (2.0 / dt) * self.jj_c_vec
                        if np.any(g_jj_eff > 0.0):
                            J[:n, :n] += (self.B_JJ * g_jj_eff) @ self.B_JJ.T
                        J[:n, off_jj:off_lvc_i] = self.B_JJ * di_jj_sc_ddphi
                        J[off_jj:off_lvc_i, :n] = -self.B_JJ.T
                        J[off_jj:off_lvc_i, off_jj:off_lvc_i] = (PHI_0_REDUCED / dt) * np.eye(
                            self.n_JJ, dtype=np.float64
                        )

                    if self.n_LVC > 0:
                        J[:n, off_lvc_i:off_lvc_x] = self.B_LVC
                        J[off_lvc_i:off_lvc_x, :n] = -self.B_LVC.T
                        for m, lvc_el in enumerate(self.circuit.lorentz_coils):
                            J[off_lvc_i + m, off_lvc_i + m] = (2.0 * lvc_el.l_elec / dt) + lvc_el.r_elec
                            J[off_lvc_i + m, off_lvc_u + m] = lvc_el.k_bl
                            J[off_lvc_x + m, off_lvc_x + m] = 2.0 / dt
                            J[off_lvc_x + m, off_lvc_u + m] = -1.0
                            J[off_lvc_u + m, off_lvc_i + m] = -lvc_el.k_bl
                            J[off_lvc_u + m, off_lvc_x + m] = lvc_el.k_spring
                            J[off_lvc_u + m, off_lvc_u + m] = (2.0 * lvc_el.mass_kg / dt) + lvc_el.b_visc

                    if self.n_MEMS > 0:
                        J[:n, off_mems_q:off_mems_x] = (1.0 / dt) * self.B_MEMS
                        J[off_mems_q:off_mems_x, :n] = -self.B_MEMS.T
                        J[off_mems_q:off_mems_x, off_mems_q:off_mems_x] = np.diag(dv_mems_dq1)
                        J[off_mems_q:off_mems_x, off_mems_x:off_mems_u] = np.diag(dv_mems_dx1)
                        for m, mems_el in enumerate(self.circuit.electrostatic_mems):
                            J[off_mems_x + m, off_mems_x + m] = 1.0 / dt
                            J[off_mems_x + m, off_mems_u + m] = -0.5
                            J[off_mems_u + m, off_mems_q + m] = -float(df_maxw_dq1[m])
                            J[off_mems_u + m, off_mems_x + m] = 0.5 * mems_el.k_spring + float(df_stop_dx1[m])
                            J[off_mems_u + m, off_mems_u + m] = (mems_el.mass_kg / dt) + 0.5 * mems_el.b_visc

                    if self.n_PZ > 0:
                        kp_vec = np.array([pz.k_piezo for pz in self.circuit.piezo_resonators], dtype=np.float64)
                        J[:n, off_pz_q:off_pz_x] = (1.0 / dt) * self.B_PZ
                        J[:n, off_pz_u:off_ec_i] = 0.5 * (self.B_PZ * kp_vec)
                        J[off_pz_q:off_pz_x, :n] = -self.B_PZ.T
                        J[off_pz_q:off_pz_x, off_pz_q:off_pz_x] = np.diag(dv_pz_dq1)
                        J[off_pz_q:off_pz_x, off_pz_x:off_pz_u] = np.diag(dv_pz_dx1)
                        J[off_pz_u:off_ec_i, :n] = -(kp_vec[:, None] * self.B_PZ.T)
                        for m, pz_el in enumerate(self.circuit.piezo_resonators):
                            J[off_pz_x + m, off_pz_x + m] = 1.0 / dt
                            J[off_pz_x + m, off_pz_u + m] = -0.5
                            J[off_pz_u + m, off_pz_q + m] = -float(df_es_dq1[m])
                            J[off_pz_u + m, off_pz_x + m] = 0.5 * pz_el.k_mech
                            J[off_pz_u + m, off_pz_u + m] = (pz_el.mass_kg / dt) + 0.5 * pz_el.b_visc

                    if self.n_EC > 0:
                        J[:n, off_ec_i:off_ec_vdl] = self.B_EC
                        J[off_ec_i:off_ec_vdl, :n] = -self.B_EC.T
                        for m, ec_el in enumerate(self.circuit.electrochemical_cells):
                            J[off_ec_i + m, off_ec_i + m] = ec_el.r_s
                            J[off_ec_i + m, off_ec_vdl + m] = 1.0
                            J[off_ec_vdl + m, off_ec_i + m] = -1.0
                            J[off_ec_vdl + m, off_ec_vdl + m] = (2.0 * ec_el.c_dl) / dt
                            J[off_ec_vdl + m, off_ec_if + m] = 1.0
                            if ec_el.is_pure_edlc:
                                J[off_ec_if + m, off_ec_if + m] = 1.0
                            else:
                                gbv_m = float(g_bv_vec[m])
                                deocv_m = float(deocv_dxi1_vec[m])
                                J[off_ec_if + m, off_ec_vdl + m] = -gbv_m
                                J[off_ec_if + m, off_ec_if + m] = 1.0 + gbv_m * deocv_m * (dt / ec_el.q_cap)

                    if self.n_OPTO > 0:
                        J[:n, off_opto_i:off_opto_vj] = self.B_OPTO
                        J[off_opto_i:off_opto_vj, :n] = -self.B_OPTO.T
                        for m, op_el in enumerate(self.circuit.optoelectronic_pns):
                            J[off_opto_i + m, off_opto_i + m] = op_el.r_s
                            J[off_opto_i + m, off_opto_vj + m] = 1.0
                            J[off_opto_vj + m, off_opto_i + m] = -1.0
                            J[off_opto_vj + m, off_opto_vj + m] = (
                                ((2.0 * op_el.c_j) / dt if op_el.c_j > 0.0 else 0.0)
                                + op_el.g_sh
                                + float(g_rad_vec[m])
                                + float(g_nr_vec[m])
                            )
                            src_i = self.opto_src_indices[m]
                            if src_i >= 0 and op_el.opt_ctr > 0.0 and float(vj_opto_b[src_i]) > 0.0:
                                J[off_opto_vj + m, off_opto_vj + src_i] += -op_el.opt_ctr * float(
                                    g_rad_vec[src_i]
                                )

                    if self.n_TE > 0:
                        J[:n, off_te_i:off_te_t] = self.B_TE
                        J[off_te_i:off_te_t, :n] = -self.B_TE.T
                        for m, te_el in enumerate(self.circuit.thermoelectric_modules):
                            J[off_te_i + m, off_te_i + m] = te_el.r_elec
                            J[off_te_i + m, off_te_t + m] = float(dvsb_dt1_vec[m])
                            J[off_te_t + m, off_te_i + m] = float(dft_di_vec[m])
                            J[off_te_t + m, off_te_t + m] = float(dft_dt1_vec[m])

                    if self.n_L > 0:
                        J[:n, off_L:off_V] = self.B_L
                        J[off_L:off_V, :n] = -self.B_L.T
                        J[off_L:off_V, off_L:off_V] = np.diag((2.0 / dt) * self.l_vec)

                    if self.n_V > 0:
                        J[:n, off_V:] = self.B_V
                        J[off_V:, :n] = -self.B_V.T

                    return F, J

                it_used = 0
                res_inf = 0.0
                prev_i1_lh_iter: Optional[np.ndarray] = None
                for it in range(1, self.newton_max_iter + 1):
                    it_used = it
                    secant_arg = prev_i1_lh_iter if (self.n_LH > 0 and it >= 10) else None
                    F_val, J_val = eval_residual_and_jacobian(z, build_jac=True, prev_i1_lh=secant_arg)
                    assert J_val is not None
                    res_inf = float(np.max(np.abs(F_val)))
                    if not self.has_turn7 and res_inf <= self.newton_tol:
                        break
                    if self.has_turn7 and res_inf == 0.0:
                        break

                    try:
                        dz = _solve_equilibrated(J_val, -F_val)
                    except np.linalg.LinAlgError:
                        J_reg = J_val.copy()
                        J_reg[:n, :n] += 1e-14 * np.eye(n)
                        dz = _solve_equilibrated(J_reg, -F_val)

                    if self.has_turn7 and res_inf <= self.newton_tol:
                        rel_dz_pre = float(np.max(np.abs(dz) / np.maximum(np.abs(z), z_turn7_floor)))
                        if rel_dz_pre <= 1e-13:
                            break

                    alpha = 1.0
                    if self.n_CNL > 0:
                        v1_old = z[off_cnl:off_lnl]
                        dv1 = dz[off_cnl:off_lnl]
                        for m, c in enumerate(self.circuit.nonlinear_capacitors):
                            if c.v_upper_bound is not None and dv1[m] > 0.0:
                                max_step = 0.92 * (c.v_upper_bound - float(v1_old[m]))
                                if float(dv1[m]) * alpha > max_step:
                                    alpha = min(alpha, max_step / float(dv1[m]))

                    if self.n_MEMS > 0:
                        x1_old = z[off_mems_x:off_mems_u]
                        dx1 = dz[off_mems_x:off_mems_u]
                        for m, mems_el in enumerate(self.circuit.electrostatic_mems):
                            if float(dx1[m]) > 0.0:
                                x_cap = 0.996 * mems_el.gap0_m
                                if float(x1_old[m]) < x_cap:
                                    max_dx = 0.95 * (x_cap - float(x1_old[m]))
                                    if float(dx1[m]) * alpha > max_dx:
                                        alpha = min(alpha, max_dx / float(dx1[m]))

                    if self.n_PZ > 0:
                        x1_pz_old = z[off_pz_x:off_pz_u]
                        dx1_pz = dz[off_pz_x:off_pz_u]
                        for m, pz_el in enumerate(self.circuit.piezo_resonators):
                            if pz_el.gamma_es > 0.0 and float(dx1_pz[m]) > 0.0:
                                x_es_cap = 0.92 / (pz_el.c0 * pz_el.gamma_es)
                                if float(x1_pz_old[m]) < x_es_cap:
                                    max_dx_es = 0.90 * (x_es_cap - float(x1_pz_old[m]))
                                    if float(dx1_pz[m]) * alpha > max_dx_es:
                                        alpha = min(alpha, max_dx_es / float(dx1_pz[m]))

                    if self.n_EC > 0:
                        for m, ec_el in enumerate(self.circuit.electrochemical_cells):
                            if ec_el.is_pure_edlc:
                                continue
                            dt_over_q = dt / ec_el.q_cap
                            xi0_m = float(soc_EC_curr[m])
                            xi_old_it = xi0_m + dt_over_q * float(z[off_ec_if + m])
                            dxi_m = dt_over_q * float(dz[off_ec_if + m])
                            if abs(dxi_m) > 1.0e-18:
                                xi_trial = xi_old_it + alpha * dxi_m
                                xi_lim = _soc_interior_lim(xi_trial, xi_old_it)
                                if abs(xi_lim - xi_trial) > 1.0e-18:
                                    a_soc = (xi_lim - xi_old_it) / dxi_m
                                    if 0.0 <= a_soc < alpha:
                                        alpha = a_soc
                            eocv_old, deocv_old = ec_el.eval_ocv_secant_and_deriv(xi0_m, xi_old_it)
                            eta_old_it = float(z[off_ec_vdl + m]) - eocv_old
                            d_eta_lin = float(dz[off_ec_vdl + m]) - deocv_old * dxi_m
                            if abs(d_eta_lin) > 1.0e-15:
                                eta_trial = eta_old_it + alpha * d_eta_lin
                                eta_lim = _bv_overpotential_lim(
                                    eta_trial, eta_old_it, float(ec_el.v_bv), ec_el.alpha_a
                                )
                                if abs(eta_lim - eta_trial) > 1.0e-15:
                                    a_bv = (eta_lim - eta_old_it) / d_eta_lin
                                    if 0.0 < a_bv < alpha:
                                        alpha = a_bv

                    if self.n_D > 0:
                        vd_old = self.B_D.T @ z[:n]
                        dvd = self.B_D.T @ dz[:n]
                        for m, d in enumerate(self.circuit.diodes):
                            if abs(float(dvd[m])) > 1e-15:
                                v_trial = float(vd_old[m] + alpha * dvd[m])
                                v_lim = spice_pnjlim(v_trial, float(vd_old[m]), d.v_te, d.v_crit)
                                if abs(v_lim - v_trial) > 1e-15:
                                    a_d = (v_lim - float(vd_old[m])) / float(dvd[m])
                                    if 0.0 < a_d < alpha:
                                        alpha = a_d

                    if self.n_TR > 0:
                        t_old_tr = z[off_tr:off_cl_i]
                        dt_tr = dz[off_tr:off_cl_i]
                        for m in range(self.n_TR):
                            dtm = float(dt_tr[m])
                            if abs(dtm) > 1e-15:
                                t_trial = float(t_old_tr[m]) + alpha * dtm
                                t_lim = _thermo_tlim(t_trial, float(t_old_tr[m]), 5.0)
                                if abs(t_lim - t_trial) > 1e-15:
                                    a_t = (t_lim - float(t_old_tr[m])) / dtm
                                    if 0.0 < a_t < alpha:
                                        alpha = a_t

                    if self.n_CL > 0:
                        t_old_cl = z[off_cl_t:off_jj]
                        dt_cl = dz[off_cl_t:off_jj]
                        for m in range(self.n_CL):
                            dtm = float(dt_cl[m])
                            if abs(dtm) > 1e-15:
                                t_trial = float(t_old_cl[m]) + alpha * dtm
                                t_lim = _thermo_tlim(t_trial, float(t_old_cl[m]), 5.0)
                                if abs(t_lim - t_trial) > 1e-15:
                                    a_t = (t_lim - float(t_old_cl[m])) / dtm
                                    if 0.0 < a_t < alpha:
                                        alpha = a_t

                    if self.n_OPTO > 0:
                        for m, op_el in enumerate(self.circuit.optoelectronic_pns):
                            vj_old_m = float(z[off_opto_vj + m])
                            dvj_m = float(dz[off_opto_vj + m])
                            if abs(dvj_m) > 1.0e-15:
                                v_trial = vj_old_m + alpha * dvj_m
                                v_lim = spice_pnjlim(
                                    v_trial, vj_old_m, op_el.v_te_lim, op_el.v_crit_lim
                                )
                                if abs(v_lim - v_trial) > 1.0e-15:
                                    a_op = (v_lim - vj_old_m) / dvj_m
                                    if 0.0 < a_op < alpha:
                                        alpha = a_op

                    if self.n_TE > 0:
                        t_old_te = z[off_te_t:off_L]
                        dt_te = dz[off_te_t:off_L]
                        for m in range(self.n_TE):
                            dtm = float(dt_te[m])
                            if abs(dtm) > 1.0e-15:
                                t_trial = float(t_old_te[m]) + alpha * dtm
                                t_lim = _thermo_tlim(t_trial, float(t_old_te[m]), 5.0)
                                if abs(t_lim - t_trial) > 1.0e-15:
                                    a_t = (t_lim - float(t_old_te[m])) / dtm
                                    if 0.0 < a_t < alpha:
                                        alpha = a_t

                    norm0 = float(np.linalg.norm(F_val))
                    z_next = z + alpha * dz
                    F_next, _ = eval_residual_and_jacobian(z_next, build_jac=False)

                    # Katzenelson corner-stepping safeguard across Barkhausen dry-friction thresholds
                    if (
                        self.n_LH > 0
                        and float(np.linalg.norm(F_next)) > (1.0 - 1e-4 * alpha) * norm0
                        and float(np.max(np.abs(F_next))) > self.newton_tol
                    ):
                        i_old_lh = z[off_lh:off_mem]
                        di_lh = dz[off_lh:off_mem]
                        corner_alphas: List[float] = []
                        for m, lh in enumerate(self.circuit.hysteretic_inductors):
                            dim_step = float(di_lh[m])
                            if abs(dim_step) > 1e-15:
                                i_start = float(i_old_lh[m])
                                z0_m = z_LH_curr[m]
                                ic_m = lh.i_c_vec
                                for thresh in np.concatenate([z0_m + ic_m, z0_m - ic_m]):
                                    ac = (float(thresh) - i_start) / dim_step
                                    if 1e-11 < ac < alpha - 1e-11:
                                        corner_alphas.append(min(alpha, ac * (1.0 + 1e-9)))
                        best_norm = float(np.linalg.norm(F_next))
                        for ac in sorted(set(corner_alphas)):
                            z_cand = z + ac * dz
                            F_cand, _ = eval_residual_and_jacobian(z_cand, build_jac=False)
                            cand_norm = float(np.linalg.norm(F_cand))
                            if cand_norm < best_norm:
                                best_norm = cand_norm
                                alpha = ac
                                z_next = z_cand
                                F_next = F_cand

                    bt = 0
                    while float(np.linalg.norm(F_next)) > (1.0 - 1e-4 * alpha) * norm0 and bt < 24:
                        if not self.has_turn7 and float(np.max(np.abs(F_next))) <= self.newton_tol:
                            break
                        if self.has_turn7 and float(np.max(np.abs(F_next))) == 0.0:
                            break
                        alpha *= 0.5
                        z_next = z + alpha * dz
                        F_next, _ = eval_residual_and_jacobian(z_next, build_jac=False)
                        bt += 1

                    if self.n_LH > 0:
                        prev_i1_lh_iter = z[off_lh:off_mem].copy()
                    step_delta = np.abs(z_next - z)
                    step_inf = float(np.max(step_delta))
                    z_scale = max(1.0, float(np.max(np.abs(z_next))))
                    z = z_next
                    res_inf = float(np.max(np.abs(F_next)))
                    if self.has_turn7:
                        rel_step_t7 = float(np.max(step_delta / np.maximum(np.abs(z), z_turn7_floor)))
                        if (res_inf == 0.0) or (res_inf <= self.newton_tol and rel_step_t7 <= 1e-14):
                            break
                    elif (
                        res_inf <= self.newton_tol
                        or (
                            (
                                self.n_LH == 0
                                and self.n_TXW == 0
                                and self.n_MOS == 0
                                and self.n_TR == 0
                                and self.n_CL == 0
                            )
                            and step_inf <= 1e-14 * z_scale
                        )
                        or (it >= 24 and step_inf <= 1e-15 * z_scale)
                    ):
                        break

                max_res = max(max_res, res_inf)
                newton_iters[step] = it_used

                e_bar = z[:n].copy()
                v1_cnl = z[off_cnl:off_lnl].copy()
                i1_lnl = z[off_lnl:off_tx].copy()
                i1_tx = z[off_tx:off_lh].copy()
                i1_lh = z[off_lh:off_mem].copy()
                q1_mem = z[off_mem:off_tr].copy()
                t1_tr = z[off_tr:off_cl_i].copy()
                i1_cl = z[off_cl_i:off_cl_t].copy()
                t1_cl = z[off_cl_t:off_jj].copy()
                dphi_jj_sol = z[off_jj:off_lvc_i].copy()
                i_lvc_bar = z[off_lvc_i:off_lvc_x].copy()
                x_lvc_bar = z[off_lvc_x:off_lvc_u].copy()
                u_lvc_bar = z[off_lvc_u:off_mems_q].copy()
                q1_mems_sol = z[off_mems_q:off_mems_x].copy()
                x1_mems_sol = z[off_mems_x:off_mems_u].copy()
                u1_mems_sol = z[off_mems_u:off_pz_q].copy()
                q1_pz_sol = z[off_pz_q:off_pz_x].copy()
                x1_pz_sol = z[off_pz_x:off_pz_u].copy()
                u1_pz_sol = z[off_pz_u:off_ec_i].copy()
                i_ec_bar_sol = z[off_ec_i:off_ec_vdl].copy()
                vdl_ec_bar_sol = z[off_ec_vdl:off_ec_if].copy()
                if_ec_bar_sol = z[off_ec_if:off_opto_i].copy()
                i_opto_bar_sol = z[off_opto_i:off_opto_vj].copy()
                vj_opto_bar_sol = z[off_opto_vj:off_te_i].copy()
                i_te_bar_sol = z[off_te_i:off_te_t].copy()
                t1_te_sol = z[off_te_t:off_L].copy()
                i_L_bar = z[off_L:off_V].copy()
                i_V_bar = z[off_V:].copy()

                if self.n_LNL > 0:
                    i_LNL_bar_hist[step] = np.array(
                        [
                            ind.i_bar_fn(float(i_LNL_curr[m]), float(i1_lnl[m]))
                            for m, ind in enumerate(self.circuit.nonlinear_inductors)
                        ],
                        dtype=np.float64,
                    )

                if self.n_TXW > 0:
                    for tx_idx, tx in enumerate(self.circuit.transformers):
                        sl = self.tx_slices[tx_idx]
                        i_TX_bar_hist[step, sl] = tx.i_bar_fn(i_TX_curr[sl], i1_tx[sl])
                        phi_TX_curr[sl] = tx.phi_fn(i1_tx[sl])
                    i_TX_curr = i1_tx

                if self.n_LH > 0:
                    for m, lh in enumerate(self.circuit.hysteretic_inductors):
                        i_LH_bar_hist[step, m] = lh.i_bar_fn(
                            float(i_LH_curr[m]), float(i1_lh[m]), z_LH_curr[m]
                        )
                        z_LH_curr[m] = lh.play_update(float(i1_lh[m]), z_LH_curr[m])
                        i_LH_curr[m] = float(i1_lh[m])
                        phi_LH_curr[m] = lh.phi_state_fn(float(i_LH_curr[m]), z_LH_curr[m])
                        z_LH_hist[step + 1, m, : lh.num_domains] = z_LH_curr[m]

                e_curr = 2.0 * e_bar - e_curr
                i_L_curr = 2.0 * i_L_bar - i_L_curr
                i_V_curr = 2.0 * i_V_bar - i_V_curr
                v_C_curr = 2.0 * (self.B_C.T @ e_bar) - v_C_curr if self.n_C > 0 else v_C_curr
                v_CNL_curr = v1_cnl
                if self.n_CNL > 0:
                    q_CNL_curr = np.array(
                        [c.q_fn(float(v_CNL_curr[m])) for m, c in enumerate(self.circuit.nonlinear_capacitors)],
                        dtype=np.float64,
                    )
                i_LNL_curr = i1_lnl
                if self.n_LNL > 0:
                    phi_LNL_curr = np.array(
                        [
                            ind.phi_fn(float(i_LNL_curr[m]))
                            for m, ind in enumerate(self.circuit.nonlinear_inductors)
                        ],
                        dtype=np.float64,
                    )

                if self.n_D > 0:
                    vd_m = self.B_D.T @ e_bar
                    id_m = np.array(
                        [d.current(float(vd_m[m])) for m, d in enumerate(self.circuit.diodes)],
                        dtype=np.float64,
                    )
                    v_D_mid_hist[step] = vd_m
                    i_D_mid_hist[step] = id_m

                if self.n_MOS > 0:
                    v_gs_m = self.B_MOS_GS.T @ e_bar
                    v_ds_m = self.B_MOS_DS.T @ e_bar
                    v_gd_m = v_gs_m - v_ds_m
                    i_ds_m = np.array(
                        [
                            mos.f_ch(float(v_gs_m[m])) - mos.f_ch(float(v_gd_m[m]))
                            for m, mos in enumerate(self.circuit.mosfets)
                        ],
                        dtype=np.float64,
                    )
                    v_MOS_gs_mid_hist[step] = v_gs_m
                    v_MOS_ds_mid_hist[step] = v_ds_m
                    i_MOS_ds_mid_hist[step] = i_ds_m

                if self.n_MEM > 0:
                    v_mem_m = self.B_MEM.T @ e_bar
                    i_mem_m = (1.0 / dt) * (q1_mem - q_MEM_curr)
                    q_MEM_curr = q1_mem
                    phi_MEM_curr = np.array(
                        [mem.flux_fn(float(q_MEM_curr[m])) for m, mem in enumerate(self.circuit.memristors)],
                        dtype=np.float64,
                    )
                    r_MEM_curr = np.array(
                        [mem.memristance(float(q_MEM_curr[m])) for m, mem in enumerate(self.circuit.memristors)],
                        dtype=np.float64,
                    )
                    v_MEM_mid_hist[step] = v_mem_m
                    i_MEM_mid_hist[step] = i_mem_m
                    q_MEM_hist[step + 1] = q_MEM_curr
                    phi_MEM_hist[step + 1] = phi_MEM_curr
                    r_MEM_hist[step + 1] = r_MEM_curr

                if self.n_TR > 0:
                    v_tr_m = self.B_TR.T @ e_bar
                    r_tr_m = np.array(
                        [
                            tr_el.resistance(0.5 * (float(t_TR_curr[m]) + float(t1_tr[m])))
                            for m, tr_el in enumerate(self.circuit.thermo_resistors)
                        ],
                        dtype=np.float64,
                    )
                    t_TR_curr = t1_tr
                    r_TR_curr = np.array(
                        [
                            tr_el.resistance(float(t_TR_curr[m]))
                            for m, tr_el in enumerate(self.circuit.thermo_resistors)
                        ],
                        dtype=np.float64,
                    )
                    v_TR_mid_hist[step] = v_tr_m
                    i_TR_mid_hist[step] = v_tr_m / r_tr_m
                    t_TR_hist[step + 1] = t_TR_curr
                    r_TR_hist[step + 1] = r_TR_curr

                if self.n_CL > 0:
                    for m, cl_el in enumerate(self.circuit.curie_inductors):
                        ibar_m, _, _, q_mc_m, _, _ = cl_el.q_mc_and_derivs(
                            float(i_CL_curr[m]),
                            float(t_CL_curr[m]),
                            float(i1_cl[m]),
                            float(t1_cl[m]),
                        )
                        i_CL_bar_hist[step, m] = ibar_m
                        q_mc_CL_hist[step, m] = q_mc_m
                        i_CL_curr[m] = float(i1_cl[m])
                        t_CL_curr[m] = float(t1_cl[m])
                        theta_CL_curr[m] = cl_el.theta_c(float(t_CL_curr[m]))
                        phi_CL_curr[m] = cl_el.phi_fn(float(i_CL_curr[m]), float(t_CL_curr[m]))
                    i_CL_hist[step + 1] = i_CL_curr
                    t_CL_hist[step + 1] = t_CL_curr
                    theta_CL_hist[step + 1] = theta_CL_curr
                    phi_CL_hist[step + 1] = phi_CL_curr

                if self.n_JJ > 0:
                    v_jj_m = self.B_JJ.T @ e_bar
                    i_jj_sc_m = np.empty(self.n_JJ, dtype=np.float64)
                    i_jj_tot_m = np.empty(self.n_JJ, dtype=np.float64)
                    for m, jj_el in enumerate(self.circuit.josephson_junctions):
                        isc_m, _ = jj_el.i_sc_step_and_deriv(
                            float(phi_JJ_curr[m]), float(dphi_jj_sol[m])
                        )
                        vm = float(v_jj_m[m])
                        ic_m = (2.0 * jj_el.c_j / dt) * (vm - float(v_JJ_curr[m]))
                        i_jj_sc_m[m] = isc_m
                        i_jj_tot_m[m] = isc_m + jj_el.g_n * vm + ic_m
                    phi_JJ_curr = phi_JJ_curr + dphi_jj_sol
                    v_JJ_curr = 2.0 * v_jj_m - v_JJ_curr
                    v_JJ_mid_hist[step] = v_jj_m
                    i_JJ_sc_mid_hist[step] = i_jj_sc_m
                    i_JJ_mid_hist[step] = i_jj_tot_m
                    phi_JJ_hist[step + 1] = phi_JJ_curr
                    v_JJ_hist[step + 1] = v_JJ_curr

                if self.n_LVC > 0:
                    k_bl_vec = np.array([lvc.k_bl for lvc in self.circuit.lorentz_coils], dtype=np.float64)
                    i_LVC_curr = 2.0 * i_lvc_bar - i_LVC_curr
                    x_LVC_curr = 2.0 * x_lvc_bar - x_LVC_curr
                    u_LVC_curr = 2.0 * u_lvc_bar - u_LVC_curr
                    i_LVC_mid_hist[step] = i_lvc_bar
                    v_emf_LVC_mid_hist[step] = k_bl_vec * u_lvc_bar
                    i_LVC_hist[step + 1] = i_LVC_curr
                    x_LVC_hist[step + 1] = x_LVC_curr
                    u_LVC_hist[step + 1] = u_LVC_curr

                if self.n_MEMS > 0:
                    v_mems_m = np.array(
                        [
                            mems_el.v_bar_and_derivs(
                                float(q_MEMS_curr[m]),
                                float(x_MEMS_curr[m]),
                                float(q1_mems_sol[m]),
                                float(x1_mems_sol[m]),
                            )[0]
                            for m, mems_el in enumerate(self.circuit.electrostatic_mems)
                        ],
                        dtype=np.float64,
                    )
                    q_MEMS_curr = q1_mems_sol
                    x_MEMS_curr = x1_mems_sol
                    u_MEMS_curr = u1_mems_sol
                    v_MEMS_curr = np.array(
                        [
                            mems_el.voltage_fn(float(q_MEMS_curr[m]), float(x_MEMS_curr[m]))
                            for m, mems_el in enumerate(self.circuit.electrostatic_mems)
                        ],
                        dtype=np.float64,
                    )
                    v_MEMS_mid_hist[step] = v_mems_m
                    q_MEMS_hist[step + 1] = q_MEMS_curr
                    v_MEMS_hist[step + 1] = v_MEMS_curr
                    x_MEMS_hist[step + 1] = x_MEMS_curr
                    u_MEMS_hist[step + 1] = u_MEMS_curr

                if self.n_PZ > 0:
                    v_pz_m = self.B_PZ.T @ e_bar
                    u_pz_m = 0.5 * (u_PZ_curr + u1_pz_sol)
                    kp_vec = np.array([pz.k_piezo for pz in self.circuit.piezo_resonators], dtype=np.float64)
                    i_pz_m = (1.0 / dt) * (q1_pz_sol - q_PZ_curr) + kp_vec * u_pz_m
                    q_PZ_curr = q1_pz_sol
                    x_PZ_curr = x1_pz_sol
                    u_PZ_curr = u1_pz_sol
                    v_PZ_curr = np.array(
                        [
                            pz_el.voltage_fn(float(q_PZ_curr[m]), float(x_PZ_curr[m]))
                            for m, pz_el in enumerate(self.circuit.piezo_resonators)
                        ],
                        dtype=np.float64,
                    )
                    v_PZ_mid_hist[step] = v_pz_m
                    i_PZ_mid_hist[step] = i_pz_m
                    q_PZ_hist[step + 1] = q_PZ_curr
                    v_PZ_hist[step + 1] = v_PZ_curr
                    x_PZ_hist[step + 1] = x_PZ_curr
                    u_PZ_hist[step + 1] = u_PZ_curr

                if self.n_EC > 0:
                    v_ec_term_m = self.B_EC.T @ e_bar
                    eocv_bar_m = np.empty(self.n_EC, dtype=np.float64)
                    for m, ec_el in enumerate(self.circuit.electrochemical_cells):
                        xi0_m = float(soc_EC_curr[m])
                        if ec_el.is_pure_edlc:
                            if_ec_bar_sol[m] = 0.0
                            xi_next_m = xi0_m
                            eocv_bar_m[m] = ec_el.e_ocv_fn(xi0_m)
                        else:
                            xi_next_m = min(
                                1.0 - 0.5e-9,
                                max(0.5e-9, xi0_m + (dt / ec_el.q_cap) * float(if_ec_bar_sol[m])),
                            )
                            eocv_bar_m[m] = ec_el.eval_ocv_secant_and_deriv(xi0_m, xi_next_m)[0]
                        soc_EC_curr[m] = xi_next_m
                        e_ocv_EC_curr[m] = ec_el.e_ocv_fn(xi_next_m)
                    v_dl_EC_curr = 2.0 * vdl_ec_bar_sol - v_dl_EC_curr
                    v_term_EC_mid_hist[step] = v_ec_term_m
                    v_dl_EC_mid_hist[step] = vdl_ec_bar_sol
                    e_ocv_EC_bar_hist[step] = eocv_bar_m
                    i_EC_mid_hist[step] = i_ec_bar_sol
                    i_F_EC_mid_hist[step] = if_ec_bar_sol
                    soc_EC_hist[step + 1] = soc_EC_curr
                    v_dl_EC_hist[step + 1] = v_dl_EC_curr
                    e_ocv_EC_hist[step + 1] = e_ocv_EC_curr

                if self.n_OPTO > 0:
                    v_opto_term_m = self.B_OPTO.T @ e_bar
                    irad_m_vec = np.array(
                        [
                            op_el.i_rad(float(vj_opto_bar_sol[m]))
                            for m, op_el in enumerate(self.circuit.optoelectronic_pns)
                        ],
                        dtype=np.float64,
                    )
                    inr_m_vec = np.array(
                        [
                            op_el.i_nr(float(vj_opto_bar_sol[m]))
                            for m, op_el in enumerate(self.circuit.optoelectronic_pns)
                        ],
                        dtype=np.float64,
                    )
                    iph_tot_vec = np.empty(self.n_OPTO, dtype=np.float64)
                    pled_vec = np.empty(self.n_OPTO, dtype=np.float64)
                    for m, op_el in enumerate(self.circuit.optoelectronic_pns):
                        vj_m = float(vj_opto_bar_sol[m])
                        iph_m = float(i_ph_ext_mid[m])
                        src_i = self.opto_src_indices[m]
                        if src_i >= 0 and op_el.opt_ctr > 0.0 and float(vj_opto_bar_sol[src_i]) > 0.0:
                            iph_m += op_el.opt_ctr * max(0.0, float(irad_m_vec[src_i]))
                        iph_tot_vec[m] = iph_m
                        pled_vec[m] = (
                            (op_el.eta_eqe * vj_m * float(irad_m_vec[m])) if vj_m > 0.0 else 0.0
                        )
                        if op_el.c_j > 0.0:
                            v_j_OPTO_curr[m] = 2.0 * vj_m - float(v_j_OPTO_curr[m])
                        else:
                            v_j_OPTO_curr[m] = vj_m
                    v_j_OPTO_mid_hist[step] = vj_opto_bar_sol
                    v_term_OPTO_mid_hist[step] = v_opto_term_m
                    i_OPTO_mid_hist[step] = i_opto_bar_sol
                    i_rad_OPTO_mid_hist[step] = irad_m_vec
                    i_nr_OPTO_mid_hist[step] = inr_m_vec
                    i_ph_OPTO_mid_hist[step] = iph_tot_vec
                    p_led_OPTO_mid_hist[step] = pled_vec
                    v_j_OPTO_hist[step + 1] = v_j_OPTO_curr

                if self.n_TE > 0:
                    v_te_term_m = self.B_TE.T @ e_bar
                    tln_te_m = np.empty(self.n_TE, dtype=np.float64)
                    vsb_te_m = np.empty(self.n_TE, dtype=np.float64)
                    for m, te_el in enumerate(self.circuit.thermoelectric_modules):
                        t0_m = float(t_TE_curr[m])
                        t1_m = float(t1_te_sol[m])
                        tln_m, _ = _log_mean_temp_and_deriv(t0_m, t1_m)
                        alpha_b = te_el.alpha_eff(tln_m)
                        tln_te_m[m] = tln_m
                        vsb_te_m[m] = alpha_b * (te_el.t_amb - tln_m)
                    t_TE_curr = t1_te_sol
                    t_ln_TE_mid_hist[step] = tln_te_m
                    v_term_TE_mid_hist[step] = v_te_term_m
                    v_sb_TE_mid_hist[step] = vsb_te_m
                    i_TE_mid_hist[step] = i_te_bar_sol
                    t_TE_hist[step + 1] = t_TE_curr

                e_mid_hist[step] = e_bar
                i_V_mid_hist[step] = i_V_bar
                e_hist[step + 1] = e_curr
                i_L_hist[step + 1] = i_L_curr
                i_LNL_hist[step + 1] = i_LNL_curr
                phi_LNL_hist[step + 1] = phi_LNL_curr
                i_TX_hist[step + 1] = i_TX_curr
                phi_TX_hist[step + 1] = phi_TX_curr
                i_LH_hist[step + 1] = i_LH_curr
                phi_LH_hist[step + 1] = phi_LH_curr
                i_V_hist[step + 1] = i_V_curr
                v_C_hist[step + 1] = v_C_curr
                v_CNL_hist[step + 1] = v_CNL_curr
                q_CNL_hist[step + 1] = q_CNL_curr

        q_C_hist = v_C_hist * self.c_vec if self.n_C > 0 else np.zeros((num_steps + 1, 0))
        phi_L_hist = i_L_hist * self.l_vec if self.n_L > 0 else np.zeros((num_steps + 1, 0))

        v_GYR_ports_hist = np.zeros((num_steps + 1, self.n_GYR, 2), dtype=np.float64)
        v_GYR_ports_mid_hist = np.zeros((num_steps, self.n_GYR, 2), dtype=np.float64)
        i_GYR_ports_hist = np.zeros((num_steps + 1, self.n_GYR, 2), dtype=np.float64)
        i_GYR_ports_mid_hist = np.zeros((num_steps, self.n_GYR, 2), dtype=np.float64)
        if self.n_GYR > 0:
            v1_end = e_hist @ self.B_GYR_P1
            v2_end = e_hist @ self.B_GYR_P2
            v1_mid = e_mid_hist @ self.B_GYR_P1
            v2_mid = e_mid_hist @ self.B_GYR_P2
            gh_v = np.array([gyr.g_hall for gyr in self.circuit.hall_gyrators], dtype=np.float64)
            gd_v = np.array([gyr.g_diag for gyr in self.circuit.hall_gyrators], dtype=np.float64)
            v_GYR_ports_hist[:, :, 0] = v1_end
            v_GYR_ports_hist[:, :, 1] = v2_end
            v_GYR_ports_mid_hist[:, :, 0] = v1_mid
            v_GYR_ports_mid_hist[:, :, 1] = v2_mid
            i_GYR_ports_hist[:, :, 0] = v1_end * gd_v + v2_end * gh_v
            i_GYR_ports_hist[:, :, 1] = v2_end * gd_v - v1_end * gh_v
            i_GYR_ports_mid_hist[:, :, 0] = v1_mid * gd_v + v2_mid * gh_v
            i_GYR_ports_mid_hist[:, :, 1] = v2_mid * gd_v - v1_mid * gh_v

        v_CIRC_ports_hist = np.zeros((num_steps + 1, self.n_CIRC, 3), dtype=np.float64)
        v_CIRC_ports_mid_hist = np.zeros((num_steps, self.n_CIRC, 3), dtype=np.float64)
        i_CIRC_ports_hist = np.zeros((num_steps + 1, self.n_CIRC, 3), dtype=np.float64)
        i_CIRC_ports_mid_hist = np.zeros((num_steps, self.n_CIRC, 3), dtype=np.float64)
        if self.n_CIRC > 0:
            vc1_end = e_hist @ self.B_CIRC_P1
            vc2_end = e_hist @ self.B_CIRC_P2
            vc3_end = e_hist @ self.B_CIRC_P3
            vc1_mid = e_mid_hist @ self.B_CIRC_P1
            vc2_mid = e_mid_hist @ self.B_CIRC_P2
            vc3_mid = e_mid_hist @ self.B_CIRC_P3
            gc_v = np.array([cc.g_circ for cc in self.circuit.chiral_circulators], dtype=np.float64)
            gdc_v = np.array([cc.g_diag for cc in self.circuit.chiral_circulators], dtype=np.float64)
            v_CIRC_ports_hist[:, :, 0] = vc1_end
            v_CIRC_ports_hist[:, :, 1] = vc2_end
            v_CIRC_ports_hist[:, :, 2] = vc3_end
            v_CIRC_ports_mid_hist[:, :, 0] = vc1_mid
            v_CIRC_ports_mid_hist[:, :, 1] = vc2_mid
            v_CIRC_ports_mid_hist[:, :, 2] = vc3_mid
            i_CIRC_ports_hist[:, :, 0] = vc1_end * gdc_v + (vc2_end - vc3_end) * gc_v
            i_CIRC_ports_hist[:, :, 1] = vc2_end * gdc_v + (vc3_end - vc1_end) * gc_v
            i_CIRC_ports_hist[:, :, 2] = vc3_end * gdc_v + (vc1_end - vc2_end) * gc_v
            i_CIRC_ports_mid_hist[:, :, 0] = vc1_mid * gdc_v + (vc2_mid - vc3_mid) * gc_v
            i_CIRC_ports_mid_hist[:, :, 1] = vc2_mid * gdc_v + (vc3_mid - vc1_mid) * gc_v
            i_CIRC_ports_mid_hist[:, :, 2] = vc3_mid * gdc_v + (vc1_mid - vc2_mid) * gc_v

        return SimulationTrajectory(
            t=t_grid,
            e=e_hist,
            e_mid=e_mid_hist,
            i_L=i_L_hist,
            phi_L=phi_L_hist,
            i_L_nl=i_LNL_hist,
            phi_L_nl=phi_LNL_hist,
            i_L_nl_bar=i_LNL_bar_hist,
            i_V=i_V_hist,
            i_V_mid=i_V_mid_hist,
            v_C=v_C_hist,
            q_C=q_C_hist,
            v_C_nl=v_CNL_hist,
            q_C_nl=q_CNL_hist,
            v_D_mid=v_D_mid_hist,
            i_D_mid=i_D_mid_hist,
            newton_iters=newton_iters,
            max_newton_residual=max_res,
            i_tx=i_TX_hist,
            phi_tx=phi_TX_hist,
            i_tx_bar=i_TX_bar_hist,
            i_L_hyst=i_LH_hist,
            phi_L_hyst=phi_LH_hist,
            i_L_hyst_bar=i_LH_bar_hist,
            z_hyst=z_LH_hist,
            v_mos_gs_mid=v_MOS_gs_mid_hist,
            v_mos_ds_mid=v_MOS_ds_mid_hist,
            i_mos_ds_mid=i_MOS_ds_mid_hist,
            q_mem=q_MEM_hist,
            phi_mem=phi_MEM_hist,
            r_mem=r_MEM_hist,
            v_mem_mid=v_MEM_mid_hist,
            i_mem_mid=i_MEM_mid_hist,
            t_thermo_res=t_TR_hist,
            r_thermo_res=r_TR_hist,
            v_thermo_res_mid=v_TR_mid_hist,
            i_thermo_res_mid=i_TR_mid_hist,
            i_L_curie=i_CL_hist,
            phi_L_curie=phi_CL_hist,
            t_L_curie=t_CL_hist,
            theta_L_curie=theta_CL_hist,
            i_L_curie_bar=i_CL_bar_hist,
            q_mc_curie_step=q_mc_CL_hist,
            phi_jj=phi_JJ_hist,
            v_jj=v_JJ_hist,
            v_jj_mid=v_JJ_mid_hist,
            i_jj_sc_mid=i_JJ_sc_mid_hist,
            i_jj_mid=i_JJ_mid_hist,
            i_lorentz=i_LVC_hist,
            i_lorentz_mid=i_LVC_mid_hist,
            x_lorentz=x_LVC_hist,
            u_lorentz=u_LVC_hist,
            v_emf_lorentz_mid=v_emf_LVC_mid_hist,
            q_mems=q_MEMS_hist,
            v_mems=v_MEMS_hist,
            v_mems_mid=v_MEMS_mid_hist,
            x_mems=x_MEMS_hist,
            u_mems=u_MEMS_hist,
            q_piezo=q_PZ_hist,
            v_piezo=v_PZ_hist,
            v_piezo_mid=v_PZ_mid_hist,
            i_piezo_mid=i_PZ_mid_hist,
            x_piezo=x_PZ_hist,
            u_piezo=u_PZ_hist,
            soc_echem=soc_EC_hist,
            v_dl_echem=v_dl_EC_hist,
            e_ocv_echem=e_ocv_EC_hist,
            v_term_echem_mid=v_term_EC_mid_hist,
            v_dl_echem_mid=v_dl_EC_mid_hist,
            e_ocv_echem_bar=e_ocv_EC_bar_hist,
            i_echem_mid=i_EC_mid_hist,
            i_faradaic_echem_mid=i_F_EC_mid_hist,
            v_j_opto=v_j_OPTO_hist,
            v_j_opto_mid=v_j_OPTO_mid_hist,
            v_term_opto_mid=v_term_OPTO_mid_hist,
            i_opto_mid=i_OPTO_mid_hist,
            i_rad_opto_mid=i_rad_OPTO_mid_hist,
            i_nr_opto_mid=i_nr_OPTO_mid_hist,
            i_ph_opto_mid=i_ph_OPTO_mid_hist,
            p_led_opto_mid=p_led_OPTO_mid_hist,
            v_gyr_ports=v_GYR_ports_hist,
            v_gyr_ports_mid=v_GYR_ports_mid_hist,
            i_gyr_ports=i_GYR_ports_hist,
            i_gyr_ports_mid=i_GYR_ports_mid_hist,
            v_circ_ports=v_CIRC_ports_hist,
            v_circ_ports_mid=v_CIRC_ports_mid_hist,
            i_circ_ports=i_CIRC_ports_hist,
            i_circ_ports_mid=i_CIRC_ports_mid_hist,
            t_te=t_TE_hist,
            t_ln_te_mid=t_ln_TE_mid_hist,
            v_term_te_mid=v_term_TE_mid_hist,
            v_seebeck_te_mid=v_sb_TE_mid_hist,
            i_te_mid=i_TE_mid_hist,
        )


DiscreteGradientMNASolver = ImplicitMidpointMNASolver


@dataclass(frozen=True)
class ConservationReport:
    E_C: np.ndarray
    E_C_linear: np.ndarray
    E_C_nonlinear: np.ndarray
    E_L: np.ndarray
    E_L_linear: np.ndarray
    E_L_nonlinear: np.ndarray
    Q_joule: np.ndarray
    Q_diode: np.ndarray
    W_source: np.ndarray
    energy_residual: np.ndarray
    max_abs_energy_error: float
    max_rel_energy_error: float
    max_tellegen_error: float
    emerged_within_tol: bool
    E_L_transformer: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    E_L_hyst: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    Q_hyst: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    Q_eddy: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    Q_eddy_foucault: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    Q_excess: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    Q_mosfet: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    Q_memristor: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    E_transmission_line: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    E_L_curie: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    U_thermal: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    Q_ambient_sink: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    S_clausius: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    dS_clausius_step: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    Q_electrothermal_gen: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    Q_magnetocaloric: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    Q_rad2d: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    Q_joule_uncoupled: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    Q_eddy_uncoupled: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    E_maxwell_plane_2d: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    E_josephson: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    Q_josephson_qp: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    E_mech: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    Q_mech_visc: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    W_mech_ext: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    E_chem: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    Q_electrochem_bv: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    Q_opto_led: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    W_opto_photo: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    W_thermal_ext: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    E_total: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))


class EmergentConservationObserver:
    """Independent post-hoc observer verifying dual electric-magnetic & Barkhausen conservation (< 1e-12)."""

    @staticmethod
    def observe(
        circuit: AxiomaticCircuit,
        traj: SimulationTrajectory,
        tol: float = 1e-12,
    ) -> ConservationReport:
        k_len = traj.t.shape[0]
        dt_vec = np.diff(traj.t)
        t_mid_vec = 0.5 * (traj.t[:-1] + traj.t[1:])
        n = circuit.num_nodes

        nmap = circuit.node_index_map()
        tx_windings = circuit.all_transformer_windings()
        B_C = build_incidence_matrix(circuit.capacitors, n, nmap)
        B_CNL = build_incidence_matrix(circuit.nonlinear_capacitors, n, nmap)
        B_G = build_incidence_matrix(circuit.resistors, n, nmap)
        B_SW = build_incidence_matrix(circuit.switches, n, nmap)
        B_L = build_incidence_matrix(circuit.inductors, n, nmap)
        B_LNL = build_incidence_matrix(circuit.nonlinear_inductors, n, nmap)
        B_TX = build_incidence_matrix(tx_windings, n, nmap)
        B_LH = build_incidence_matrix(circuit.hysteretic_inductors, n, nmap)
        B_MOS_G = build_terminal_incidence_matrix(circuit.mosfets, "gate", n, nmap)
        B_MOS_D = build_terminal_incidence_matrix(circuit.mosfets, "drain", n, nmap)
        B_MOS_S = build_terminal_incidence_matrix(circuit.mosfets, "source", n, nmap)
        B_MEM = build_incidence_matrix(circuit.memristors, n, nmap)
        B_TR = build_incidence_matrix(circuit.thermo_resistors, n, nmap)
        B_CL = build_incidence_matrix(circuit.curie_inductors, n, nmap)
        B_JJ = build_incidence_matrix(circuit.josephson_junctions, n, nmap)
        B_LVC = build_incidence_matrix(circuit.lorentz_coils, n, nmap)
        B_MEMS = build_incidence_matrix(circuit.electrostatic_mems, n, nmap)
        B_PZ = build_incidence_matrix(circuit.piezo_resonators, n, nmap)
        B_EC = build_incidence_matrix(circuit.electrochemical_cells, n, nmap)
        B_OPTO = build_incidence_matrix(circuit.optoelectronic_pns, n, nmap)
        B_GYR_P1 = (
            build_terminal_incidence_matrix(circuit.hall_gyrators, "u1", n, nmap)
            - build_terminal_incidence_matrix(circuit.hall_gyrators, "v1", n, nmap)
        )
        B_GYR_P2 = (
            build_terminal_incidence_matrix(circuit.hall_gyrators, "u2", n, nmap)
            - build_terminal_incidence_matrix(circuit.hall_gyrators, "v2", n, nmap)
        )
        B_CIRC_P1 = (
            build_terminal_incidence_matrix(circuit.chiral_circulators, "u1", n, nmap)
            - build_terminal_incidence_matrix(circuit.chiral_circulators, "v1", n, nmap)
        )
        B_CIRC_P2 = (
            build_terminal_incidence_matrix(circuit.chiral_circulators, "u2", n, nmap)
            - build_terminal_incidence_matrix(circuit.chiral_circulators, "v2", n, nmap)
        )
        B_CIRC_P3 = (
            build_terminal_incidence_matrix(circuit.chiral_circulators, "u3", n, nmap)
            - build_terminal_incidence_matrix(circuit.chiral_circulators, "v3", n, nmap)
        )
        B_TE = build_incidence_matrix(circuit.thermoelectric_modules, n, nmap)
        B_I = build_incidence_matrix(circuit.current_sources, n, nmap)

        c_vec = np.array([c.capacitance for c in circuit.capacitors], dtype=np.float64)
        l_vec = np.array([ind.inductance for ind in circuit.inductors], dtype=np.float64)
        g_ohmic_vec = np.array(
            [(0.0 if r.is_radiation else (1.0 / r.resistance)) for r in circuit.resistors],
            dtype=np.float64,
        )
        g_rad2d_vec = np.array(
            [((1.0 / r.resistance) if r.is_radiation else 0.0) for r in circuit.resistors],
            dtype=np.float64,
        )

        E_C_lin = (
            0.5 * np.sum((traj.v_C ** 2) * c_vec, axis=1)
            if len(c_vec) > 0
            else np.zeros(k_len, dtype=np.float64)
        )
        if len(circuit.josephson_junctions) > 0:
            cj_vec = np.array([jj.c_j for jj in circuit.josephson_junctions], dtype=np.float64)
            if np.any(cj_vec > 0.0):
                E_C_lin = E_C_lin + 0.5 * np.sum((traj.v_jj ** 2) * cj_vec, axis=1)
        E_C_nl = np.zeros(k_len, dtype=np.float64)
        for m, cnl in enumerate(circuit.nonlinear_capacitors):
            E_C_nl += np.array([cnl.u_fn(float(v)) for v in traj.v_C_nl[:, m]], dtype=np.float64)
        if len(circuit.electrochemical_cells) > 0:
            cdl_vec = np.array([ec.c_dl for ec in circuit.electrochemical_cells], dtype=np.float64)
            E_C_lin = E_C_lin + 0.5 * np.sum((traj.v_dl_echem ** 2) * cdl_vec, axis=1)
        if len(circuit.optoelectronic_pns) > 0:
            cj_op_vec = np.array([op.c_j for op in circuit.optoelectronic_pns], dtype=np.float64)
            if np.any(cj_op_vec > 0.0):
                E_C_lin = E_C_lin + 0.5 * np.sum((traj.v_j_opto ** 2) * cj_op_vec, axis=1)
        for m, mems_el in enumerate(circuit.electrostatic_mems):
            E_C_nl += np.array(
                [
                    mems_el.u_elec_fn(float(traj.q_mems[s_idx, m]), float(traj.x_mems[s_idx, m]))
                    for s_idx in range(k_len)
                ],
                dtype=np.float64,
            )
        for m, pz_el in enumerate(circuit.piezo_resonators):
            pz_e = np.array(
                [
                    pz_el.u_diel_fn(float(traj.q_piezo[s_idx, m]), float(traj.x_piezo[s_idx, m]))
                    for s_idx in range(k_len)
                ],
                dtype=np.float64,
            )
            if pz_el.gamma_es == 0.0:
                E_C_lin = E_C_lin + pz_e
            else:
                E_C_nl = E_C_nl + pz_e
        E_C = E_C_lin + E_C_nl

        E_L_lin = (
            0.5 * np.sum((traj.i_L ** 2) * l_vec, axis=1)
            if len(l_vec) > 0
            else np.zeros(k_len, dtype=np.float64)
        )
        if len(circuit.lorentz_coils) > 0:
            l_lvc_vec = np.array([lvc.l_elec for lvc in circuit.lorentz_coils], dtype=np.float64)
            E_L_lin = E_L_lin + 0.5 * np.sum((traj.i_lorentz ** 2) * l_lvc_vec, axis=1)
        E_L_nl = np.zeros(k_len, dtype=np.float64)
        for m, lnl in enumerate(circuit.nonlinear_inductors):
            E_L_nl += np.array([lnl.u_fn(float(i)) for i in traj.i_L_nl[:, m]], dtype=np.float64)

        E_L_tx = np.zeros(k_len, dtype=np.float64)
        w_cursor = 0
        for tx in circuit.transformers:
            sl = slice(w_cursor, w_cursor + tx.num_windings)
            w_cursor += tx.num_windings
            E_L_tx += np.array([tx.u_fn(traj.i_tx[s_idx, sl]) for s_idx in range(k_len)], dtype=np.float64)

        E_L_hyst = np.zeros(k_len, dtype=np.float64)
        dq_hyst_step = np.zeros(k_len - 1, dtype=np.float64)
        for m, lh in enumerate(circuit.hysteretic_inductors):
            K_m = lh.num_domains
            z_m = traj.z_hyst[:, m, :K_m]
            E_L_hyst += np.array(
                [lh.u_fn(float(traj.i_L_hyst[s_idx, m]), z_m[s_idx]) for s_idx in range(k_len)],
                dtype=np.float64,
            )
            dz_abs = np.abs(z_m[1:] - z_m[:-1])
            dq_hyst_step += np.sum(dz_abs * (lh.l_p_vec * lh.i_c_vec), axis=1)
        Q_hyst = np.zeros(k_len, dtype=np.float64)
        Q_hyst[1:] = np.cumsum(dq_hyst_step)

        E_L_curie = np.zeros(k_len, dtype=np.float64)
        for m, cl_el in enumerate(circuit.curie_inductors):
            E_L_curie += np.array(
                [
                    cl_el.u_mag_fn(float(traj.i_L_curie[s_idx, m]), float(traj.t_L_curie[s_idx, m]))
                    for s_idx in range(k_len)
                ],
                dtype=np.float64,
            )

        E_L = E_L_lin + E_L_nl + E_L_tx + E_L_hyst + E_L_curie

        e_mid = traj.e_mid
        p_joule_mid = np.zeros(k_len - 1, dtype=np.float64)
        p_rad2d_mid = np.zeros(k_len - 1, dtype=np.float64)
        if len(circuit.resistors) > 0:
            v_R_mid = e_mid @ B_G
            v_R_sq = v_R_mid ** 2
            if np.any(g_ohmic_vec > 0.0):
                p_joule_mid += np.sum(v_R_sq * g_ohmic_vec, axis=1)
            if np.any(g_rad2d_vec > 0.0):
                p_rad2d_mid += np.sum(v_R_sq * g_rad2d_vec, axis=1)
        if len(circuit.switches) > 0:
            v_sw_mid = e_mid @ B_SW
            g_sw_mid = np.array(
                [[sw.g_fn(float(tm)) for sw in circuit.switches] for tm in t_mid_vec],
                dtype=np.float64,
            )
            p_joule_mid += np.sum((v_sw_mid ** 2) * g_sw_mid, axis=1)
        p_lvc_joule_mid = np.zeros(k_len - 1, dtype=np.float64)
        if len(circuit.lorentz_coils) > 0:
            r_lvc_vec = np.array([lvc.r_elec for lvc in circuit.lorentz_coils], dtype=np.float64)
            if np.any(r_lvc_vec > 0.0):
                p_lvc_joule_mid += np.sum((traj.i_lorentz_mid ** 2) * r_lvc_vec, axis=1)
        p_ec_ohm_mid = np.zeros(k_len - 1, dtype=np.float64)
        if len(circuit.electrochemical_cells) > 0:
            r_ec_vec = np.array([ec.r_s for ec in circuit.electrochemical_cells], dtype=np.float64)
            if np.any(r_ec_vec > 0.0):
                p_ec_ohm_mid += np.sum((traj.i_echem_mid ** 2) * r_ec_vec, axis=1)
        p_opto_ohm_mid = np.zeros(k_len - 1, dtype=np.float64)
        if len(circuit.optoelectronic_pns) > 0:
            r_op_vec = np.array([op.r_s for op in circuit.optoelectronic_pns], dtype=np.float64)
            gsh_op_vec = np.array([op.g_sh for op in circuit.optoelectronic_pns], dtype=np.float64)
            if np.any(r_op_vec > 0.0):
                p_opto_ohm_mid += np.sum((traj.i_opto_mid ** 2) * r_op_vec, axis=1)
            if np.any(gsh_op_vec > 0.0):
                p_opto_ohm_mid += np.sum((traj.v_j_opto_mid ** 2) * gsh_op_vec, axis=1)
        if len(circuit.hall_gyrators) > 0:
            v_gyr1_m = e_mid @ B_GYR_P1
            v_gyr2_m = e_mid @ B_GYR_P2
            gd_gyr_v = np.array([gyr.g_diag for gyr in circuit.hall_gyrators], dtype=np.float64)
            if np.any(gd_gyr_v > 0.0):
                p_joule_mid += np.sum(((v_gyr1_m ** 2) + (v_gyr2_m ** 2)) * gd_gyr_v, axis=1)
        if len(circuit.chiral_circulators) > 0:
            v_cc1_m = e_mid @ B_CIRC_P1
            v_cc2_m = e_mid @ B_CIRC_P2
            v_cc3_m = e_mid @ B_CIRC_P3
            gd_cc_v = np.array([cc.g_diag for cc in circuit.chiral_circulators], dtype=np.float64)
            if np.any(gd_cc_v > 0.0):
                p_joule_mid += np.sum(
                    ((v_cc1_m ** 2) + (v_cc2_m ** 2) + (v_cc3_m ** 2)) * gd_cc_v, axis=1
                )
        Q_joule = np.zeros(k_len, dtype=np.float64)
        Q_joule[1:] = np.cumsum(
            (p_joule_mid + p_lvc_joule_mid + p_ec_ohm_mid + p_opto_ohm_mid) * dt_vec
        )
        Q_rad2d = np.zeros(k_len, dtype=np.float64)
        Q_rad2d[1:] = np.cumsum(p_rad2d_mid * dt_vec)

        # Electro-thermal stored internal energy U_thermal, Fourier ambient heat sink Q_ambient_sink,
        # diagnostic generation Q_electrothermal_gen, magnetocaloric work Q_magnetocaloric, and
        # Second-Law Clausius entropy production S_clausius (NOT double-counted in uncoupled Q_joule/Q_eddy!)
        U_thermal = np.zeros(k_len, dtype=np.float64)
        dq_sink_step = np.zeros(k_len - 1, dtype=np.float64)
        dS_clausius_step = np.zeros(k_len - 1, dtype=np.float64)
        p_tr_elec_mid = np.zeros(k_len - 1, dtype=np.float64)
        p_cl_eddy_mid = np.zeros(k_len - 1, dtype=np.float64)
        dq_mc_step = np.zeros(k_len - 1, dtype=np.float64)

        if len(circuit.thermo_resistors) > 0:
            v_tr_m = e_mid @ B_TR
            for m, tr_el in enumerate(circuit.thermo_resistors):
                t_col = traj.t_thermo_res[:, m]
                U_thermal += tr_el.c_th * (t_col - tr_el.t_amb)
                for s_i in range(k_len - 1):
                    t0_m = float(t_col[s_i])
                    t1_m = float(t_col[s_i + 1])
                    dt_s = float(dt_vec[s_i])
                    rm = tr_el.resistance(0.5 * (t0_m + t1_m))
                    vm = float(v_tr_m[s_i, m])
                    p_tr_elec_mid[s_i] += (vm * vm) / rm
                    tln_m, _ = _log_mean_temp_and_deriv(t0_m, t1_m)
                    dq_sink_m = dt_s * tr_el.g_th * (tln_m - tr_el.t_amb)
                    dq_sink_step[s_i] += dq_sink_m
                    dS_clausius_step[s_i] += (
                        tr_el.c_th * (t1_m - t0_m) / tln_m + dq_sink_m / tr_el.t_amb
                    )

        if len(circuit.curie_inductors) > 0:
            v_cl_m = e_mid @ B_CL
            for m, cl_el in enumerate(circuit.curie_inductors):
                t_col = traj.t_L_curie[:, m]
                U_thermal += cl_el.c_th * (t_col - cl_el.t_amb)
                for s_i in range(k_len - 1):
                    t0_m = float(t_col[s_i])
                    t1_m = float(t_col[s_i + 1])
                    dt_s = float(dt_vec[s_i])
                    vm = float(v_cl_m[s_i, m])
                    p_cl_eddy_mid[s_i] += cl_el.g_eddy * (vm * vm)
                    q_mc_m = float(traj.q_mc_curie_step[s_i, m])
                    dq_mc_step[s_i] += q_mc_m
                    tln_m, _ = _log_mean_temp_and_deriv(t0_m, t1_m)
                    dq_sink_m = dt_s * cl_el.g_th * (tln_m - cl_el.t_amb)
                    dq_sink_step[s_i] += dq_sink_m
                    dS_clausius_step[s_i] += (
                        (cl_el.c_th * (t1_m - t0_m) + q_mc_m) / tln_m + dq_sink_m / cl_el.t_amb
                    )

        dw_th_ext_step = np.zeros(k_len - 1, dtype=np.float64)
        if len(circuit.thermoelectric_modules) > 0:
            for m, te_el in enumerate(circuit.thermoelectric_modules):
                t_col = traj.t_te[:, m]
                U_thermal += te_el.c_th * (t_col - te_el.t_amb)
                for s_i in range(k_len - 1):
                    t0_m = float(t_col[s_i])
                    t1_m = float(t_col[s_i + 1])
                    dt_s = float(dt_vec[s_i])
                    ite_s = float(traj.i_te_mid[s_i, m])
                    tln_m, _ = _log_mean_temp_and_deriv(t0_m, t1_m)
                    alpha_b = te_el.alpha_eff(tln_m)
                    dq_sink_te = dt_s * (
                        alpha_b * te_el.t_amb * ite_s
                        + 0.5 * te_el.r_elec * (ite_s * ite_s)
                        + te_el.k_therm * (tln_m - te_el.t_amb)
                    )
                    dw_th_m = dt_s * te_el.p_heat_ext(float(t_mid_vec[s_i]))
                    dq_sink_step[s_i] += dq_sink_te
                    dw_th_ext_step[s_i] += dw_th_m
                    dS_clausius_step[s_i] += (
                        (te_el.c_th * (t1_m - t0_m) - dw_th_m) / tln_m
                        + dq_sink_te / te_el.t_amb
                    )

        Q_ambient_sink = np.zeros(k_len, dtype=np.float64)
        Q_ambient_sink[1:] = np.cumsum(dq_sink_step)
        W_thermal_ext = np.zeros(k_len, dtype=np.float64)
        W_thermal_ext[1:] = np.cumsum(dw_th_ext_step)
        E_chem = np.zeros(k_len, dtype=np.float64)
        p_ec_bv_mid = np.zeros(k_len - 1, dtype=np.float64)
        if len(circuit.electrochemical_cells) > 0:
            for m, ec_el in enumerate(circuit.electrochemical_cells):
                E_chem += np.array(
                    [ec_el.u_chem_fn(float(traj.soc_echem[s_idx, m])) for s_idx in range(k_len)],
                    dtype=np.float64,
                )
                step_q_ohm_m = (ec_el.r_s * (traj.i_echem_mid[:, m] ** 2)) * dt_vec
                if not ec_el.is_pure_edlc:
                    eta_bar_m = traj.v_dl_echem_mid[:, m] - traj.e_ocv_echem_bar[:, m]
                    p_bv_m = np.maximum(0.0, eta_bar_m * traj.i_faradaic_echem_mid[:, m])
                    p_ec_bv_mid += p_bv_m
                    step_q_bv_m = p_bv_m * dt_vec
                else:
                    step_q_bv_m = np.zeros(k_len - 1, dtype=np.float64)
                dS_clausius_step += (step_q_ohm_m + step_q_bv_m) / ec_el.t_cell
        Q_electrochem_bv = np.zeros(k_len, dtype=np.float64)
        Q_electrochem_bv[1:] = np.cumsum(p_ec_bv_mid * dt_vec)

        p_opto_led_mid = np.zeros(k_len - 1, dtype=np.float64)
        p_opto_rec_mid = np.zeros(k_len - 1, dtype=np.float64)
        p_opto_photo_mid = np.zeros(k_len - 1, dtype=np.float64)
        if len(circuit.optoelectronic_pns) > 0:
            opto_idx_map = {op.name: idx for idx, op in enumerate(circuit.optoelectronic_pns)}
            for m, op_el in enumerate(circuit.optoelectronic_pns):
                vj_col = traj.v_j_opto_mid[:, m]
                iop_col = traj.i_opto_mid[:, m]
                irad_col = np.array([op_el.i_rad(float(v)) for v in vj_col], dtype=np.float64)
                inr_col = np.array([op_el.i_nr(float(v)) for v in vj_col], dtype=np.float64)
                iph_col = np.array(
                    [op_el.i_ph_ext(float(tm)) for tm in t_mid_vec], dtype=np.float64
                )
                if op_el.opt_source_name is not None and op_el.opt_ctr > 0.0:
                    s_idx = opto_idx_map[op_el.opt_source_name]
                    src_op = circuit.optoelectronic_pns[s_idx]
                    vj_src_col = traj.v_j_opto_mid[:, s_idx]
                    irad_src_col = np.array(
                        [
                            (max(0.0, src_op.i_rad(float(vs))) if float(vs) > 0.0 else 0.0)
                            for vs in vj_src_col
                        ],
                        dtype=np.float64,
                    )
                    iph_col = iph_col + op_el.opt_ctr * irad_src_col
                p_led_m = np.where(vj_col > 0.0, op_el.eta_eqe * vj_col * irad_col, 0.0)
                p_rec_m = vj_col * (irad_col + inr_col) - p_led_m
                p_ph_m = vj_col * iph_col
                p_ohm_m = op_el.r_s * (iop_col ** 2) + op_el.g_sh * (vj_col ** 2)
                p_opto_led_mid += p_led_m
                p_opto_rec_mid += p_rec_m
                p_opto_photo_mid += p_ph_m
                dS_clausius_step += ((p_ohm_m + p_rec_m) * dt_vec) / op_el.t_cell
        Q_opto_led = np.zeros(k_len, dtype=np.float64)
        Q_opto_led[1:] = np.cumsum(p_opto_led_mid * dt_vec)
        W_opto_photo = np.zeros(k_len, dtype=np.float64)
        W_opto_photo[1:] = np.cumsum(p_opto_photo_mid * dt_vec)

        S_clausius = np.zeros(k_len, dtype=np.float64)
        S_clausius[1:] = np.cumsum(dS_clausius_step)
        Q_electrothermal_gen = np.zeros(k_len, dtype=np.float64)
        Q_electrothermal_gen[1:] = np.cumsum((p_tr_elec_mid + p_cl_eddy_mid) * dt_vec)
        Q_magnetocaloric = np.zeros(k_len, dtype=np.float64)
        Q_magnetocaloric[1:] = np.cumsum(dq_mc_step)

        p_diode_mid = np.zeros(k_len - 1, dtype=np.float64)
        if len(circuit.diodes) > 0:
            p_diode_mid += np.sum(traj.v_D_mid * traj.i_D_mid, axis=1)
        Q_diode = np.zeros(k_len, dtype=np.float64)
        Q_diode[1:] = np.cumsum((p_diode_mid + p_opto_rec_mid) * dt_vec)

        p_foucault_mid = np.zeros(k_len - 1, dtype=np.float64)
        p_excess_mid = np.zeros(k_len - 1, dtype=np.float64)
        if len(circuit.hysteretic_inductors) > 0:
            v_lh_m = e_mid @ B_LH
            for m, lh in enumerate(circuit.hysteretic_inductors):
                if lh.g_eddy > 0.0:
                    p_foucault_mid += lh.g_eddy * (v_lh_m[:, m] ** 2)
                if lh.g_exc > 0.0:
                    vm_col = v_lh_m[:, m]
                    p_excess_mid += np.array(
                        [float(v_val) * lh.excess_current(float(v_val)) for v_val in vm_col],
                        dtype=np.float64,
                    )
        if len(circuit.transformers) > 0:
            v_tx_m = e_mid @ B_TX
            tx_cur = 0
            for tx in circuit.transformers:
                v_w0 = v_tx_m[:, tx_cur]
                tx_cur += tx.num_windings
                if tx.g_eddy > 0.0:
                    p_foucault_mid += tx.g_eddy * (v_w0 ** 2)
                if tx.g_exc > 0.0:
                    p_excess_mid += np.array(
                        [float(v_val) * tx.excess_current(float(v_val)) for v_val in v_w0],
                        dtype=np.float64,
                    )
        p_eddy_mid = p_foucault_mid + p_excess_mid
        Q_eddy_foucault = np.zeros(k_len, dtype=np.float64)
        Q_eddy_foucault[1:] = np.cumsum(p_foucault_mid * dt_vec)
        Q_excess = np.zeros(k_len, dtype=np.float64)
        Q_excess[1:] = np.cumsum(p_excess_mid * dt_vec)
        Q_eddy = np.zeros(k_len, dtype=np.float64)
        Q_eddy[1:] = np.cumsum(p_eddy_mid * dt_vec)

        p_mosfet_mid = np.zeros(k_len - 1, dtype=np.float64)
        if len(circuit.mosfets) > 0:
            vg_m = e_mid @ B_MOS_G
            vd_m = e_mid @ B_MOS_D
            vs_m = e_mid @ B_MOS_S
            for m, mos in enumerate(circuit.mosfets):
                vds_col = vd_m[:, m] - vs_m[:, m]
                ids_col = np.array(
                    [
                        mos.channel_current(float(vg_m[s_i, m]), float(vd_m[s_i, m]), float(vs_m[s_i, m]))
                        for s_i in range(k_len - 1)
                    ],
                    dtype=np.float64,
                )
                p_mosfet_mid += vds_col * ids_col
        Q_mosfet = np.zeros(k_len, dtype=np.float64)
        Q_mosfet[1:] = np.cumsum(p_mosfet_mid * dt_vec)

        p_memristor_mid = np.zeros(k_len - 1, dtype=np.float64)
        if len(circuit.memristors) > 0:
            v_mem_m = e_mid @ B_MEM
            i_mem_m = (traj.q_mem[1:] - traj.q_mem[:-1]) / dt_vec[:, None]
            p_memristor_mid += np.sum(v_mem_m * i_mem_m, axis=1)
        Q_memristor = np.zeros(k_len, dtype=np.float64)
        Q_memristor[1:] = np.cumsum(p_memristor_mid * dt_vec)

        E_tl = np.zeros(k_len, dtype=np.float64)
        for tl in circuit.transmission_lines:
            E_tl += tl.stored_energy(traj)

        E_mp2d = np.zeros(k_len, dtype=np.float64)
        for mp in circuit.maxwell_planes_2d:
            E_mp2d += mp.stored_energy(traj, circuit)

        p_src_mid = np.zeros(k_len - 1, dtype=np.float64)
        if len(circuit.voltage_sources) > 0:
            u_V_mid = np.array(
                [[vs.waveform(float(tm)) for vs in circuit.voltage_sources] for tm in t_mid_vec],
                dtype=np.float64,
            )
            p_src_mid += -np.sum(traj.i_V_mid * u_V_mid, axis=1)
        if len(circuit.current_sources) > 0:
            u_I_mid = np.array(
                [[cs.waveform(float(tm)) for cs in circuit.current_sources] for tm in t_mid_vec],
                dtype=np.float64,
            )
            v_I_mid = e_mid @ B_I
            p_src_mid += -np.sum(v_I_mid * u_I_mid, axis=1)
        W_source = np.zeros(k_len, dtype=np.float64)
        W_source[1:] = np.cumsum(p_src_mid * dt_vec)

        E_josephson = np.zeros(k_len, dtype=np.float64)
        p_jj_qp_mid = np.zeros(k_len - 1, dtype=np.float64)
        if len(circuit.josephson_junctions) > 0:
            v_jj_m = e_mid @ B_JJ
            for m, jj_el in enumerate(circuit.josephson_junctions):
                E_josephson += np.array(
                    [jj_el.u_fn(float(traj.phi_jj[s_idx, m])) for s_idx in range(k_len)],
                    dtype=np.float64,
                )
                if jj_el.g_n > 0.0:
                    p_jj_qp_mid += jj_el.g_n * (v_jj_m[:, m] ** 2)
        Q_josephson_qp = np.zeros(k_len, dtype=np.float64)
        Q_josephson_qp[1:] = np.cumsum(p_jj_qp_mid * dt_vec)

        E_mech = np.zeros(k_len, dtype=np.float64)
        p_mech_visc_mid = np.zeros(k_len - 1, dtype=np.float64)
        p_mech_ext_mid = np.zeros(k_len - 1, dtype=np.float64)
        if len(circuit.lorentz_coils) > 0:
            for m, lvc_el in enumerate(circuit.lorentz_coils):
                E_mech += np.array(
                    [
                        lvc_el.e_mech_fn(float(traj.x_lorentz[s_idx, m]), float(traj.u_lorentz[s_idx, m]))
                        for s_idx in range(k_len)
                    ],
                    dtype=np.float64,
                )
                u_lvc_mid = 0.5 * (traj.u_lorentz[:-1, m] + traj.u_lorentz[1:, m])
                if lvc_el.b_visc > 0.0:
                    p_mech_visc_mid += lvc_el.b_visc * (u_lvc_mid ** 2)
                if lvc_el.f_ext_fn is not None:
                    f_ext_mid = np.array([lvc_el.f_ext(float(tm)) for tm in t_mid_vec], dtype=np.float64)
                    p_mech_ext_mid += f_ext_mid * u_lvc_mid
        if len(circuit.electrostatic_mems) > 0:
            for m, mems_el in enumerate(circuit.electrostatic_mems):
                E_mech += np.array(
                    [
                        mems_el.u_mech_fn(float(traj.x_mems[s_idx, m]), float(traj.u_mems[s_idx, m]))
                        for s_idx in range(k_len)
                    ],
                    dtype=np.float64,
                )
                u_mems_mid = 0.5 * (traj.u_mems[:-1, m] + traj.u_mems[1:, m])
                if mems_el.b_visc > 0.0:
                    p_mech_visc_mid += mems_el.b_visc * (u_mems_mid ** 2)
        if len(circuit.piezo_resonators) > 0:
            for m, pz_el in enumerate(circuit.piezo_resonators):
                E_mech += np.array(
                    [
                        pz_el.u_mech_fn(float(traj.x_piezo[s_idx, m]), float(traj.u_piezo[s_idx, m]))
                        for s_idx in range(k_len)
                    ],
                    dtype=np.float64,
                )
                u_pz_mid = 0.5 * (traj.u_piezo[:-1, m] + traj.u_piezo[1:, m])
                if pz_el.b_visc > 0.0:
                    p_mech_visc_mid += pz_el.b_visc * (u_pz_mid ** 2)
                if pz_el.f_ext_fn is not None:
                    f_pz_ext = np.array([pz_el.f_ext(float(tm)) for tm in t_mid_vec], dtype=np.float64)
                    p_mech_ext_mid += f_pz_ext * u_pz_mid
        Q_mech_visc = np.zeros(k_len, dtype=np.float64)
        Q_mech_visc[1:] = np.cumsum(p_mech_visc_mid * dt_vec)
        W_mech_ext = np.zeros(k_len, dtype=np.float64)
        W_mech_ext[1:] = np.cumsum(p_mech_ext_mid * dt_vec)

        tellegen_work = np.zeros(k_len - 1, dtype=np.float64)
        if len(c_vec) > 0:
            v_C_mid = e_mid @ B_C
            dq_C = (traj.v_C[1:] - traj.v_C[:-1]) * c_vec
            tellegen_work += np.sum(v_C_mid * dq_C, axis=1)
        if len(circuit.nonlinear_capacitors) > 0:
            v_CNL_mid = e_mid @ B_CNL
            dq_CNL = traj.q_C_nl[1:] - traj.q_C_nl[:-1]
            tellegen_work += np.sum(v_CNL_mid * dq_CNL, axis=1)
        if len(l_vec) > 0:
            v_L_mid = e_mid @ B_L
            i_L_mid = 0.5 * (traj.i_L[:-1] + traj.i_L[1:])
            tellegen_work += np.sum(v_L_mid * i_L_mid, axis=1) * dt_vec
        if len(circuit.nonlinear_inductors) > 0:
            v_LNL_mid = e_mid @ B_LNL
            tellegen_work += np.sum(v_LNL_mid * traj.i_L_nl_bar, axis=1) * dt_vec
        if len(tx_windings) > 0:
            v_TX_mid = e_mid @ B_TX
            tellegen_work += np.sum(v_TX_mid * traj.i_tx_bar, axis=1) * dt_vec
        if len(circuit.hysteretic_inductors) > 0:
            v_LH_mid = e_mid @ B_LH
            tellegen_work += np.sum(v_LH_mid * traj.i_L_hyst_bar, axis=1) * dt_vec
        if len(circuit.curie_inductors) > 0:
            v_CL_mid = e_mid @ B_CL
            tellegen_work += np.sum(v_CL_mid * traj.i_L_curie_bar, axis=1) * dt_vec
        if len(circuit.josephson_junctions) > 0:
            v_JJ_mid = e_mid @ B_JJ
            tellegen_work += np.sum(v_JJ_mid * traj.i_jj_mid, axis=1) * dt_vec
        if len(circuit.lorentz_coils) > 0:
            v_LVC_mid = e_mid @ B_LVC
            tellegen_work += np.sum(v_LVC_mid * traj.i_lorentz_mid, axis=1) * dt_vec
        if len(circuit.electrostatic_mems) > 0:
            v_MEMS_mid = e_mid @ B_MEMS
            dq_MEMS = traj.q_mems[1:] - traj.q_mems[:-1]
            tellegen_work += np.sum(v_MEMS_mid * dq_MEMS, axis=1)
        if len(circuit.piezo_resonators) > 0:
            v_PZ_mid = e_mid @ B_PZ
            tellegen_work += np.sum(v_PZ_mid * traj.i_piezo_mid, axis=1) * dt_vec
        if len(circuit.electrochemical_cells) > 0:
            v_EC_mid = e_mid @ B_EC
            tellegen_work += np.sum(v_EC_mid * traj.i_echem_mid, axis=1) * dt_vec
        if len(circuit.optoelectronic_pns) > 0:
            v_OPTO_mid = e_mid @ B_OPTO
            tellegen_work += np.sum(v_OPTO_mid * traj.i_opto_mid, axis=1) * dt_vec
        if len(circuit.thermoelectric_modules) > 0:
            v_TE_mid = e_mid @ B_TE
            tellegen_work += np.sum(v_TE_mid * traj.i_te_mid, axis=1) * dt_vec
        # p_joule_mid already holds g_diag * sum_p v_p_mid^2; add skew-symmetric port inner-product
        # terms explicitly so Tellegen work measures true sum_p (v_p_mid * i_p_mid) * dt_vec:
        if len(circuit.hall_gyrators) > 0:
            gh_obs = np.array([gyr.g_hall for gyr in circuit.hall_gyrators], dtype=np.float64)
            v_g1 = e_mid @ B_GYR_P1
            v_g2 = e_mid @ B_GYR_P2
            tellegen_work += np.sum((v_g1 * (v_g2 * gh_obs)) + (v_g2 * (-v_g1 * gh_obs)), axis=1) * dt_vec
        if len(circuit.chiral_circulators) > 0:
            gc_obs = np.array([cc.g_circ for cc in circuit.chiral_circulators], dtype=np.float64)
            v_c1 = e_mid @ B_CIRC_P1
            v_c2 = e_mid @ B_CIRC_P2
            v_c3 = e_mid @ B_CIRC_P3
            tellegen_work += (
                np.sum(
                    (v_c1 * (v_c2 - v_c3) + v_c2 * (v_c3 - v_c1) + v_c3 * (v_c1 - v_c2)) * gc_obs,
                    axis=1,
                )
                * dt_vec
            )
        tellegen_work += (
            p_joule_mid
            + p_rad2d_mid
            + p_tr_elec_mid
            + p_cl_eddy_mid
            + p_diode_mid
            + p_eddy_mid
            + p_mosfet_mid
            + p_memristor_mid
            - p_src_mid
        ) * dt_vec
        max_tellegen_err = float(np.max(np.abs(tellegen_work))) if k_len > 1 else 0.0

        Q_tot = (
            Q_ambient_sink
            + Q_rad2d
            + Q_joule
            + Q_diode
            + Q_hyst
            + Q_eddy
            + Q_mosfet
            + Q_memristor
            + Q_josephson_qp
            + Q_mech_visc
            + Q_electrochem_bv
            + Q_opto_led
        )
        E_total = (
            E_C
            + E_L
            + E_josephson
            + E_mech
            + E_chem
            + U_thermal
            + Q_tot
            - W_source
            - W_mech_ext
            - W_opto_photo
            - W_thermal_ext
        )
        E0 = float(E_total[0])
        residual = E_total - E0
        max_abs_err = float(np.max(np.abs(residual)))
        energy_scale = max(
            abs(E0),
            float(
                np.max(
                    E_C
                    + E_L
                    + E_josephson
                    + E_mech
                    + np.abs(E_chem - E_chem[0])
                    + np.abs(U_thermal)
                    + np.abs(Q_tot)
                    + np.abs(W_source)
                    + np.abs(W_mech_ext)
                    + np.abs(W_opto_photo)
                    + np.abs(W_thermal_ext)
                )
            ),
            1e-30,
        )
        max_rel_err = max_abs_err / energy_scale
        emerged = (max_rel_err <= tol) and (max_tellegen_err / energy_scale <= tol)

        return ConservationReport(
            E_C=E_C,
            E_C_linear=E_C_lin,
            E_C_nonlinear=E_C_nl,
            E_L=E_L,
            E_L_linear=E_L_lin,
            E_L_nonlinear=E_L_nl,
            Q_joule=Q_joule,
            Q_diode=Q_diode,
            W_source=W_source,
            energy_residual=residual,
            max_abs_energy_error=max_abs_err,
            max_rel_energy_error=max_rel_err,
            max_tellegen_error=max_tellegen_err,
            emerged_within_tol=emerged,
            E_L_transformer=E_L_tx,
            E_L_hyst=E_L_hyst,
            Q_hyst=Q_hyst,
            Q_eddy=Q_eddy,
            Q_eddy_foucault=Q_eddy_foucault,
            Q_excess=Q_excess,
            Q_mosfet=Q_mosfet,
            Q_memristor=Q_memristor,
            E_transmission_line=E_tl,
            E_L_curie=E_L_curie,
            U_thermal=U_thermal,
            Q_ambient_sink=Q_ambient_sink,
            S_clausius=S_clausius,
            dS_clausius_step=dS_clausius_step,
            Q_electrothermal_gen=Q_electrothermal_gen,
            Q_magnetocaloric=Q_magnetocaloric,
            Q_rad2d=Q_rad2d,
            Q_joule_uncoupled=Q_joule,
            Q_eddy_uncoupled=Q_eddy,
            E_maxwell_plane_2d=E_mp2d,
            E_josephson=E_josephson,
            Q_josephson_qp=Q_josephson_qp,
            E_mech=E_mech,
            Q_mech_visc=Q_mech_visc,
            W_mech_ext=W_mech_ext,
            E_chem=E_chem,
            Q_electrochem_bv=Q_electrochem_bv,
            Q_opto_led=Q_opto_led,
            W_opto_photo=W_opto_photo,
            W_thermal_ext=W_thermal_ext,
            E_total=E_total,
        )


def verify_transformer_and_hysteretic_jacobians() -> Tuple[float, float, float, float]:
    """
    Verifies analytical W x W Jacobians (di_bar/di_1, dPhi/di_1) of SaturatingTransformer
    (2-winding & 3-winding, tanh & Langevin, unsaturated/saturated/zero-MMF/near-singular)
    and semi-smooth derivatives of HystereticInductor against 4th-order central finite differences (< 1e-11).
    """
    eps = 2.0e-4
    max_tx_ibar_err = 0.0
    max_tx_phi_err = 0.0
    max_tx_dg_err = 0.0

    tx_models = [
        SaturatingTransformer.tanh_core(
            "TX_tanh_2w", 1, 0, 2, 0, 20.0, 10.0, 2.0e-6, 0.5e-6, 5.0e-9, 6.0e-6, 2.0
        ),
        SaturatingTransformer.langevin_core(
            "TX_lang_3w",
            windings=[(1, 0, 24.0, 3.0e-6, 0.0), (2, 0, -12.0, 0.8e-6, 0.0), (3, 0, 6.0, 0.4e-6, 0.0)],
            p_inf=8.0e-9,
            phi_sat=9.0e-6,
            f_sat=1.5,
        ),
    ]
    rng = np.random.default_rng(42)
    for tx in tx_models:
        W = tx.num_windings
        test_pairs = [
            (np.zeros(W), np.full(W, 1.0e-9)),                                  # Deep Taylor regime
            (np.linspace(-0.3, 0.5, W), np.linspace(-0.3, 0.5, W) + 1.0e-6),   # Near sing_tol boundary
            (np.array([0.1, -0.2] + [0.0] * (W - 2)), np.array([0.2, -0.4] + [0.0] * (W - 2))),  # Exact Delta F = 0!
            (rng.normal(0.0, 0.2, W), rng.normal(0.0, 1.5, W)),                 # Knee -> Saturation
            (rng.normal(0.0, 5.0, W), rng.normal(0.0, 5.0, W)),                 # Deep saturation
        ]
        for i0, i1 in test_pairs:
            J_ibar = tx.di_bar_di1_fn(i0, i1)
            J_phi = tx.dphi_fn(i1)
            FD_ibar = np.zeros((W, W), dtype=np.float64)
            FD_phi = np.zeros((W, W), dtype=np.float64)
            for col in range(W):
                ei = np.zeros(W, dtype=np.float64)
                ei[col] = eps
                FD_ibar[:, col] = (
                    tx.i_bar_fn(i0, i1 + 3.0 * ei)
                    - 9.0 * tx.i_bar_fn(i0, i1 + 2.0 * ei)
                    + 45.0 * tx.i_bar_fn(i0, i1 + ei)
                    - 45.0 * tx.i_bar_fn(i0, i1 - ei)
                    + 9.0 * tx.i_bar_fn(i0, i1 - 2.0 * ei)
                    - tx.i_bar_fn(i0, i1 - 3.0 * ei)
                ) / (60.0 * eps)
                FD_phi[:, col] = (
                    tx.phi_fn(i1 + 3.0 * ei)
                    - 9.0 * tx.phi_fn(i1 + 2.0 * ei)
                    + 45.0 * tx.phi_fn(i1 + ei)
                    - 45.0 * tx.phi_fn(i1 - ei)
                    + 9.0 * tx.phi_fn(i1 - 2.0 * ei)
                    - tx.phi_fn(i1 - 3.0 * ei)
                ) / (60.0 * eps)
            max_tx_ibar_err = max(max_tx_ibar_err, float(np.max(np.abs(J_ibar - FD_ibar))))
            max_tx_phi_err = max(max_tx_phi_err, float(np.max(np.abs(J_phi - FD_phi))))
            dg = abs(
                float(np.dot(tx.i_bar_fn(i0, i1), tx.phi_fn(i1) - tx.phi_fn(i0)))
                - (tx.u_fn(i1) - tx.u_fn(i0))
            )
            max_tx_dg_err = max(max_tx_dg_err, dg)
            assert np.allclose(J_phi, J_phi.T, atol=1e-16, rtol=0.0)

    eps = 1.0e-5
    max_lh_err = 0.0
    for mode_fn in (HystereticInductor.tanh_barkhausen, HystereticInductor.langevin_barkhausen):
        lh = mode_fn(
            "LH_test",
            1,
            0,
            l_inf=15.0e-6,
            phi_an=8.0e-6,
            i_sat=0.30,
            l_p=[20e-6, 25e-6, 18e-6, 12e-6],
            i_c=[0.08, 0.16, 0.28, 0.45],
        )
        z0 = np.array([0.02, -0.04, 0.01, 0.0], dtype=np.float64)
        for i0, i1 in [(0.03, 0.03 + 1e-8), (0.03, 0.07), (0.03, 0.24), (0.24, -0.35)]:
            dib = lh.di_bar_di1_fn(i0, i1, z0)
            dib_fd = (
                -lh.i_bar_fn(i0, i1 + 2.0 * eps, z0)
                + 8.0 * lh.i_bar_fn(i0, i1 + eps, z0)
                - 8.0 * lh.i_bar_fn(i0, i1 - eps, z0)
                + lh.i_bar_fn(i0, i1 - 2.0 * eps, z0)
            ) / (12.0 * eps)
            dph = lh.dphi_di1_fn(i0, i1, z0)
            dph_fd = (
                -lh.phi_step_fn(i1 + 2.0 * eps, z0)
                + 8.0 * lh.phi_step_fn(i1 + eps, z0)
                - 8.0 * lh.phi_step_fn(i1 - eps, z0)
                + lh.phi_step_fn(i1 - 2.0 * eps, z0)
            ) / (12.0 * eps)
            # Normalize dphi error by scale of inductance or check absolute
            max_lh_err = max(max_lh_err, abs(dib - dib_fd), abs(dph - dph_fd))
            z1 = lh.play_update(i1, z0)
            dphi = lh.phi_state_fn(i1, z1) - lh.phi_state_fn(i0, z0)
            dw = (lh.u_fn(i1, z1) - lh.u_fn(i0, z0)) + lh.step_barkhausen_heat(z0, z1)
            assert abs(lh.i_bar_fn(i0, i1, z0) * dphi - dw) < 1e-16

    assert max_tx_ibar_err < 1e-11 and max_tx_phi_err < 1e-11 and max_lh_err < 1e-11
    return max_tx_ibar_err, max_tx_phi_err, max_tx_dg_err, max_lh_err



def verify_turn5_subsystem_jacobians() -> Tuple[float, float, float, float]:
    """
    Verifies analytical derivatives for Turn-5 subsystems against 6th-order central finite differences:
      1. Bertotti excess core-loss conductance di_exc / dv (< 1e-12)
      2. SurfacePotentialMOSFET 3x3 terminal Jacobian across subthreshold, threshold, triode, saturation (< 1e-12)
      3. IonDriftMemristor flux derivative dPhi_M / dq_1 == M(q_1) & discrete-gradient Ohm work identity (< 1e-12).
    """
    eps = 1.0e-4
    lh_exc = HystereticInductor.tanh_barkhausen(
        "LH_exc_jac",
        1,
        0,
        l_inf=10e-6,
        phi_an=5e-6,
        i_sat=0.3,
        l_p=[15e-6],
        i_c=[0.1],
        g_eddy=2.5e-3,
        g_exc=4.0e-3,
        v_exc_ref=0.05,
    )
    max_exc_err = 0.0
    for v_pt in [-4.0, -0.5, -0.05, -1e-4, 0.0, 1e-4, 0.05, 0.7, 5.0]:
        g_an = lh_exc.core_loss_conductance(v_pt)
        g_fd = (
            lh_exc.core_loss_current(v_pt + 3.0 * eps)
            - 9.0 * lh_exc.core_loss_current(v_pt + 2.0 * eps)
            + 45.0 * lh_exc.core_loss_current(v_pt + eps)
            - 45.0 * lh_exc.core_loss_current(v_pt - eps)
            + 9.0 * lh_exc.core_loss_current(v_pt - 2.0 * eps)
            - lh_exc.core_loss_current(v_pt - 3.0 * eps)
        ) / (60.0 * eps)
        max_exc_err = max(max_exc_err, abs(g_an - g_fd))

    mos = SurfacePotentialMOSFET("M_jac", gate=1, drain=2, source=3, kp=3.5e-2, v_th=1.2, v_soft=0.08)
    max_mos_err = 0.0
    mos_pts = [
        (-2.0, 5.0, 0.0),     # Deep subthreshold cutoff
        (1.2, 2.5, 0.0),      # Exact threshold w = 0
        (3.5, 0.4, 0.1),      # Linear triode region
        (4.0, 8.0, 0.2),      # Strong inversion saturation
        (3.2, -0.5, 1.0),     # Reverse drain-source conduction (v_D < v_S)
    ]
    for vg, vd, vs in mos_pts:
        J3 = mos.jacobian_3x3(vg, vd, vs)
        assert abs(float(np.max(np.abs(np.sum(J3, axis=0))))) < 1e-16
        assert abs(float(np.max(np.abs(np.sum(J3, axis=1))))) < 1e-16
        assert (vd - vs) * mos.channel_current(vg, vd, vs) >= 0.0

        def _term_curr(v3: np.ndarray) -> np.ndarray:
            ids = mos.channel_current(float(v3[0]), float(v3[1]), float(v3[2]))
            return np.array([0.0, ids, -ids], dtype=np.float64)

        v_base = np.array([vg, vd, vs], dtype=np.float64)
        FD3 = np.zeros((3, 3), dtype=np.float64)
        for c_idx in range(3):
            ev = np.zeros(3, dtype=np.float64)
            ev[c_idx] = eps
            FD3[:, c_idx] = (
                _term_curr(v_base + 3.0 * ev)
                - 9.0 * _term_curr(v_base + 2.0 * ev)
                + 45.0 * _term_curr(v_base + ev)
                - 45.0 * _term_curr(v_base - ev)
                + 9.0 * _term_curr(v_base - 2.0 * ev)
                - _term_curr(v_base - 3.0 * ev)
            ) / (60.0 * eps)
        max_mos_err = max(max_mos_err, float(np.max(np.abs(J3 - FD3))))

    mem = IonDriftMemristor("Mem_jac", 1, 0, r_on=100.0, r_off=16000.0, q_sat=5e-5, q0=0.0)
    eps_q = 1.0e-7
    max_mem_jac_err = 0.0
    max_mem_dg_err = 0.0
    for q0, q1 in [(-2e-4, -1.5e-4), (-3e-5, 2e-5), (0.0, 1e-12), (1e-5, 1e-5 + 1e-13), (4e-5, 1.8e-4)]:
        m_an = mem.memristance(q1)
        m_fd = (
            mem.delta_flux_fn(q0, q1 + 3.0 * eps_q)
            - 9.0 * mem.delta_flux_fn(q0, q1 + 2.0 * eps_q)
            + 45.0 * mem.delta_flux_fn(q0, q1 + eps_q)
            - 45.0 * mem.delta_flux_fn(q0, q1 - eps_q)
            + 9.0 * mem.delta_flux_fn(q0, q1 - 2.0 * eps_q)
            - mem.delta_flux_fn(q0, q1 - 3.0 * eps_q)
        ) / (60.0 * eps_q)
        rel_m_err = abs(m_an - m_fd) / max(1.0, abs(m_an))
        max_mem_jac_err = max(max_mem_jac_err, rel_m_err)
        dphi = mem.delta_flux_fn(q0, q1)
        r_bar = mem.r_bar_fn(q0, q1)
        dq = q1 - q0
        max_mem_dg_err = max(max_mem_dg_err, abs(dphi - r_bar * dq))

    assert max_exc_err < 1e-12 and max_mos_err < 1e-12 and max_mem_jac_err < 1e-11 and max_mem_dg_err < 1e-16
    return max_exc_err, max_mos_err, max_mem_jac_err, max_mem_dg_err



def verify_turn6_subsystem_jacobians() -> Tuple[float, float, float, float]:
    """
    Verifies Turn-6 analytical derivatives & discrete conservation laws against 6th-order central FD:
      1. Cancellation-free logarithmic mean temperature _log_mean_temp_and_deriv & _thermo_tlim (< 1e-12)
      2. ThermoResistor (PTC & NTC) dR/dT and coupled electro-thermal MNA block Jacobian (< 1e-11)
      3. ThermoCurieInductor 2x2 (i_1, T_1) + KCL Jacobian across Taylor & Curie-knee regimes (< 1e-11)
      4. Bilinear magnetocaloric discrete-gradient identity i_bar*dPhi + Q_mc == dU_L (< 1e-16).
    """
    eps_t = 0.10
    max_tln_err = 0.0
    t_pairs = [
        (300.0, 300.0),
        (300.0, 300.0 + 1.0e-12),
        (300.0, 300.0 - 1.0e-8),
        (300.0, 300.3),
        (300.0, 344.0),  # Near |u| ~ 0.068 (series)
        (300.0, 415.0),  # Near |u| ~ 0.161 (exact log branch)
        (480.0, 210.0),
        (77.0, 850.0),
    ]
    for t0, t1 in t_pairs:
        t_ln, dt_an = _log_mean_temp_and_deriv(t0, t1)
        assert min(t0, t1) - 1e-13 <= t_ln <= 0.5 * (t0 + t1) + 1e-13
        if t1 != t0:
            assert abs((t1 - t0) / t_ln - math.log(t1 / t0)) < 1e-14
        dt_fd = (
            _log_mean_temp_and_deriv(t0, t1 + 3.0 * eps_t)[0]
            - 9.0 * _log_mean_temp_and_deriv(t0, t1 + 2.0 * eps_t)[0]
            + 45.0 * _log_mean_temp_and_deriv(t0, t1 + eps_t)[0]
            - 45.0 * _log_mean_temp_and_deriv(t0, t1 - eps_t)[0]
            + 9.0 * _log_mean_temp_and_deriv(t0, t1 - 2.0 * eps_t)[0]
            - _log_mean_temp_and_deriv(t0, t1 - 3.0 * eps_t)[0]
        ) / (60.0 * eps_t)
        max_tln_err = max(max_tln_err, abs(dt_an - dt_fd))

    # Positivity & C^1 smoothness check on _thermo_tlim
    for t_trial in (-1.0e6, -50.0, 0.0, 4.9, 152.5, 300.0, 900.0, 5.0e4):
        assert _thermo_tlim(t_trial, 300.0, t_min=5.0) >= 5.0
    assert _thermo_tlim(315.0, 300.0, t_min=5.0) == 315.0

    # ThermoResistor PTC & NTC analytical dR/dT + coupled 2x2 (v_bar, T_1) stage Jacobian audit
    ptc_el = ThermoResistor.ptc(
        "PTC_jac", 1, 0, r_ref=5.0, alpha_tcr=0.025, c_th=1e-4, g_th=2e-3, r_jump=60.0, t_knee=355.0, dt_knee=8.0
    )
    ntc_el = ThermoResistor.ntc(
        "NTC_jac", 1, 0, r_ref=50.0, b_kelvin=3400.0, c_th=1e-4, g_th=2e-3, r_inf=0.4
    )
    max_tr_err = 0.0
    dt_step = 5.0e-5
    for el in (ptc_el, ntc_el):
        for t0_m, t1_m, vm in [(300.0, 300.0, 4.0), (300.0, 345.0, 6.5), (355.0, 362.0, -3.2)]:
            dr_an = el.dresistance_dt(t1_m)
            dr_fd = (
                el.resistance(t1_m + 3.0 * eps_t)
                - 9.0 * el.resistance(t1_m + 2.0 * eps_t)
                + 45.0 * el.resistance(t1_m + eps_t)
                - 45.0 * el.resistance(t1_m - eps_t)
                + 9.0 * el.resistance(t1_m - 2.0 * eps_t)
                - el.resistance(t1_m - 3.0 * eps_t)
            ) / (60.0 * eps_t)
            max_tr_err = max(max_tr_err, abs(dr_an - dr_fd) / max(1.0, abs(dr_an)))

            def _tr_stage_f(vec: np.ndarray) -> np.ndarray:
                v_b, t1_v = float(vec[0]), float(vec[1])
                rm_v = el.resistance(0.5 * (t0_m + t1_v))
                tln_v, _ = _log_mean_temp_and_deriv(t0_m, t1_v)
                i_b = v_b / rm_v
                f_th = (el.c_th / dt_step) * (t1_v - t0_m) + el.g_th * (tln_v - el.t_amb) - v_b * i_b
                return np.array([i_b, f_th], dtype=np.float64)

            rm_0, drm_0 = el.resistance_and_deriv(0.5 * (t0_m + t1_m))
            _, dtln_0 = _log_mean_temp_and_deriv(t0_m, t1_m)
            im_0 = vm / rm_0
            J_tr_an = np.array(
                [
                    [1.0 / rm_0, -0.5 * im_0 * drm_0 / rm_0],
                    [-2.0 * im_0, (el.c_th / dt_step) + el.g_th * dtln_0 + 0.5 * (im_0 ** 2) * drm_0],
                ],
                dtype=np.float64,
            )
            J_tr_fd = np.zeros((2, 2), dtype=np.float64)
            base_v = np.array([vm, t1_m], dtype=np.float64)
            for col, h_step in enumerate((1.0e-3, 0.05)):
                ev = np.zeros(2, dtype=np.float64)
                ev[col] = h_step
                J_tr_fd[:, col] = (
                    _tr_stage_f(base_v + 3.0 * ev)
                    - 9.0 * _tr_stage_f(base_v + 2.0 * ev)
                    + 45.0 * _tr_stage_f(base_v + ev)
                    - 45.0 * _tr_stage_f(base_v - ev)
                    + 9.0 * _tr_stage_f(base_v - 2.0 * ev)
                    - _tr_stage_f(base_v - 3.0 * ev)
                ) / (60.0 * h_step)
            scale_j = max(1.0, float(np.max(np.abs(J_tr_an))))
            max_tr_err = max(max_tr_err, float(np.max(np.abs(J_tr_an - J_tr_fd))) / scale_j)

    # ThermoCurieInductor 3x2 (i_bar, Phi_1, Q_mc) wrt (i_1, T_1) Jacobian + discrete-gradient audit
    cl = ThermoCurieInductor(
        "CL_jac",
        1,
        0,
        l_inf=4.0e-6,
        phi_sat0=45.0e-6,
        i_sat=0.40,
        t_curie=350.0,
        dt_curie=10.0,
        c_th=2.0e-5,
        g_th=2.0e-3,
        t_amb=300.0,
        g_eddy=0.05,
    )
    max_cl_jac_err = 0.0
    max_cl_dg_err = 0.0
    cl_states = [
        (0.10, 300.0, 0.10 + 1.0e-9, 300.0, 5.0e-6),   # Deep Taylor current & equal temperature
        (0.25, 342.0, 0.25 + 5.0e-6, 353.0, 5.0e-6),   # Taylor regime right across Curie knee T_C!
        (-0.15, 310.0, 0.65, 355.0, 5.0e-4),           # Large current reversal + Curie demagnetization
        (0.80, 348.0, 1.90, 395.0, 5.0e-4),            # Deep saturation above Curie point
    ]
    for i0_m, t0_m, i1_m, t1_m, hi_step in cl_states:
        assert cl.theta_c(t1_m) >= cl.theta_min > 0.0

        def _cl_kernels(vec: np.ndarray) -> np.ndarray:
            i1_v, t1_v = float(vec[0]), float(vec[1])
            ib_v, _, _, qmc_v, _, _ = cl.q_mc_and_derivs(i0_m, t0_m, i1_v, t1_v)
            phi1_v = cl.phi_fn(i1_v, t1_v)
            return np.array([ib_v, phi1_v, qmc_v], dtype=np.float64)

        ib_an, dib_i, dib_t, qmc_an, dq_i, dq_t = cl.q_mc_and_derivs(i0_m, t0_m, i1_m, t1_m)
        J_cl_an = np.array(
            [
                [dib_i, dib_t],
                [cl.dphi_di_fn(i1_m, t1_m), cl.dphi_dt_fn(i1_m, t1_m)],
                [dq_i, dq_t],
            ],
            dtype=np.float64,
        )
        J_cl_fd = np.zeros((3, 2), dtype=np.float64)
        base_c = np.array([i1_m, t1_m], dtype=np.float64)
        for col, h_step in enumerate((hi_step, 0.05)):
            ev = np.zeros(2, dtype=np.float64)
            ev[col] = h_step
            J_cl_fd[:, col] = (
                _cl_kernels(base_c + 3.0 * ev)
                - 9.0 * _cl_kernels(base_c + 2.0 * ev)
                + 45.0 * _cl_kernels(base_c + ev)
                - 45.0 * _cl_kernels(base_c - ev)
                + 9.0 * _cl_kernels(base_c - 2.0 * ev)
                - _cl_kernels(base_c - 3.0 * ev)
            ) / (60.0 * h_step)
        row_floors = (1.0, cl.phi_sat0, cl.phi_sat0 * cl.i_sat)
        for r_i in range(3):
            r_scale = max(row_floors[r_i], float(np.max(np.abs(J_cl_an[r_i, :]))))
            max_cl_jac_err = max(
                max_cl_jac_err, float(np.max(np.abs(J_cl_an[r_i, :] - J_cl_fd[r_i, :]))) / r_scale
            )

        dphi_tot = cl.phi_fn(i1_m, t1_m) - cl.phi_fn(i0_m, t0_m)
        du_mag = cl.u_mag_fn(i1_m, t1_m) - cl.u_mag_fn(i0_m, t0_m)
        max_cl_dg_err = max(max_cl_dg_err, abs((ib_an * dphi_tot + qmc_an) - du_mag))

    assert (
        max_tln_err < 1e-11
        and max_tr_err < 1e-11
        and max_cl_jac_err < 1e-11
        and max_cl_dg_err < 1e-16
    )
    return max_tln_err, max_tr_err, max_cl_jac_err, max_cl_dg_err


def verify_turn7_subsystem_jacobians() -> Tuple[float, float, float, float]:
    """
    Verifies Turn-7 analytical derivatives & discrete conservation identities against 6th-order central FD:
      1. Cancellation-free _sinc_and_deriv(u) across Maclaurin, 1e-2 crossover, and large-phase regimes (< 1e-13)
      2. JosephsonJunction supercurrent & coupled RCSJ stage Jacobian + quantum phase-slip DG identity (< 1e-12)
      3. LorentzVoiceCoil 4x4 electromechanical stage Jacobian & skew-symmetric power cancellation (< 1e-13)
      4. ElectrostaticMEMS 4x4 (v_bar, q_1, x_1, u_1) stage Jacobian + 2D Maxwell & quartic-bumper DG (< 1e-11).
    """
    # 1. _sinc_and_deriv(u) Maclaurin, crossover, and trigonometric audit
    assert _sinc_and_deriv(0.0) == (1.0, 0.0)
    u_c = 1.0e-2
    s_l, ds_l = _sinc_and_deriv(u_c)
    s_r, ds_r = _sinc_and_deriv(u_c * (1.0 + 1.0e-15))
    assert abs(s_l - s_r) < 1e-15 and abs(ds_l - ds_r) < 1e-14

    h_u = 1.5e-3
    max_sinc_err = 0.0
    for u_pt in [-14.0, -math.pi, -0.4, -2.0e-2, -4.0e-3, -1.0e-9, 0.0, 1.0e-8, 5.0e-3, 2.5e-2, 0.8, 2.0 * math.pi]:
        _, ds_an = _sinc_and_deriv(u_pt)
        ds_fd = (
            _sinc_and_deriv(u_pt + 3.0 * h_u)[0]
            - 9.0 * _sinc_and_deriv(u_pt + 2.0 * h_u)[0]
            + 45.0 * _sinc_and_deriv(u_pt + h_u)[0]
            - 45.0 * _sinc_and_deriv(u_pt - h_u)[0]
            + 9.0 * _sinc_and_deriv(u_pt - 2.0 * h_u)[0]
            - _sinc_and_deriv(u_pt - 3.0 * h_u)[0]
        ) / (60.0 * h_u)
        max_sinc_err = max(max_sinc_err, abs(ds_an - ds_fd))

    # 2. JosephsonJunction RCSJ stage Jacobian & discrete-gradient identity
    jj = JosephsonJunction("JJ_jac", 1, 0, i_crit=15.0e-6, c_j=25.0e-15, g_n=2.0e-3, phi0_rad=0.3)
    dt_jj = 1.0e-13
    v_jj_0 = 40.0e-6
    max_jj_jac_err = 0.0
    max_jj_dg_err = 0.0
    jj_cases = [
        (0.0, 0.0, 0.0),
        (0.25, 1.0e-11, 10.0e-6),
        (0.7, 2.0e-2, 65.0e-6),
        (1.55, 1.85, 300.0e-6),
        (3.14, -7.42, -500.0e-6),
        (62.83, 4.15, 220.0e-6),
    ]
    for phi0_m, dphi_m, vm in jj_cases:
        isc_an, disc_an = jj.i_sc_step_and_deriv(phi0_m, dphi_m)
        du_j = jj.u_fn(phi0_m + dphi_m) - jj.u_fn(phi0_m)
        work_j = (PHI_0_REDUCED * dphi_m) * isc_an
        max_jj_dg_err = max(max_jj_dg_err, abs(work_j - du_j) / jj.e_j)

        def _jj_stage(vec: np.ndarray) -> np.ndarray:
            v_b, dp_v = float(vec[0]), float(vec[1])
            isc_v, _ = jj.i_sc_step_and_deriv(phi0_m, dp_v)
            i_tot_v = isc_v + jj.g_n * v_b + (2.0 * jj.c_j / dt_jj) * (v_b - v_jj_0)
            f_ph = (PHI_0_REDUCED / dt_jj) * dp_v - v_b
            return np.array([i_tot_v, f_ph], dtype=np.float64)

        J_jj_an = np.array(
            [
                [jj.g_n + (2.0 * jj.c_j / dt_jj), disc_an],
                [-1.0, PHI_0_REDUCED / dt_jj],
            ],
            dtype=np.float64,
        )
        J_jj_fd = np.zeros((2, 2), dtype=np.float64)
        base_jj = np.array([vm, dphi_m], dtype=np.float64)
        for col, h_c in enumerate((1.0e-4, 1.0e-3)):
            ev = np.zeros(2, dtype=np.float64)
            ev[col] = h_c
            J_jj_fd[:, col] = (
                _jj_stage(base_jj + 3.0 * ev)
                - 9.0 * _jj_stage(base_jj + 2.0 * ev)
                + 45.0 * _jj_stage(base_jj + ev)
                - 45.0 * _jj_stage(base_jj - ev)
                + 9.0 * _jj_stage(base_jj - 2.0 * ev)
                - _jj_stage(base_jj - 3.0 * ev)
            ) / (60.0 * h_c)
        for r_i, r_fl in enumerate((jj.i_crit, 1.0)):
            sc = max(r_fl, float(np.max(np.abs(J_jj_an[r_i, :]))))
            max_jj_jac_err = max(max_jj_jac_err, float(np.max(np.abs(J_jj_an[r_i, :] - J_jj_fd[r_i, :]))) / sc)

    # 3. LorentzVoiceCoil 4x4 stage Jacobian & exact power cancellation
    lvc = LorentzVoiceCoil(
        "LVC_jac", 1, 0, l_elec=1.5e-3, r_elec=2.4, k_bl=7.5, mass_kg=6.0e-3, k_spring=1800.0, b_visc=0.45
    )
    dt_lvc = 2.0e-5
    i0_l, x0_l, u0_l, f_ext_m = 0.35, 1.2e-4, -0.18, 0.25

    def _lvc_stage(vec: np.ndarray) -> np.ndarray:
        vb, ib, xb, ub = (float(v) for v in vec)
        fi = (2.0 * lvc.l_elec / dt_lvc) * (ib - i0_l) + lvc.r_elec * ib + lvc.k_bl * ub - vb
        fx = (2.0 / dt_lvc) * (xb - x0_l) - ub
        fu = (
            (2.0 * lvc.mass_kg / dt_lvc) * (ub - u0_l)
            + lvc.b_visc * ub
            + lvc.k_spring * xb
            - lvc.k_bl * ib
            - f_ext_m
        )
        return np.array([ib, fi, fx, fu], dtype=np.float64)

    J_lvc_an = np.array(
        [
            [0.0, 1.0, 0.0, 0.0],
            [-1.0, (2.0 * lvc.l_elec / dt_lvc) + lvc.r_elec, 0.0, lvc.k_bl],
            [0.0, 0.0, 2.0 / dt_lvc, -1.0],
            [0.0, -lvc.k_bl, lvc.k_spring, (2.0 * lvc.mass_kg / dt_lvc) + lvc.b_visc],
        ],
        dtype=np.float64,
    )
    base_lvc = np.array([3.2, 0.42, 1.25e-4, -0.11], dtype=np.float64)
    J_lvc_fd = np.zeros((4, 4), dtype=np.float64)
    for col, h_c in enumerate((1e-3, 1e-4, 1e-7, 1e-4)):
        ev = np.zeros(4, dtype=np.float64)
        ev[col] = h_c
        J_lvc_fd[:, col] = (
            _lvc_stage(base_lvc + 3.0 * ev)
            - 9.0 * _lvc_stage(base_lvc + 2.0 * ev)
            + 45.0 * _lvc_stage(base_lvc + ev)
            - 45.0 * _lvc_stage(base_lvc - ev)
            + 9.0 * _lvc_stage(base_lvc - 2.0 * ev)
            - _lvc_stage(base_lvc - 3.0 * ev)
        ) / (60.0 * h_c)
    max_lvc_err = float(np.max(np.abs(J_lvc_an - J_lvc_fd))) / float(np.max(np.abs(J_lvc_an)))

    # 4. ElectrostaticMEMS 4x4 stage Jacobian & 2D (q, x) + quartic bumper discrete-gradient audit
    mems = ElectrostaticMEMS(
        "MEMS_jac", 1, 0, c0=2.0e-12, gap0_m=2.0e-6, mass_kg=2.0e-10, k_spring=20.0, b_visc=4.0e-5, x_stop_ratio=0.90
    )
    dt_ms = 2.0e-8
    g0_m = mems.gap0_m
    xs_m = mems.x_stop
    max_mems_jac_err = 0.0
    max_mems_dg_err = 0.0
    mems_states = [
        (4.0e-12, 0.20 * g0_m, 0.05, 4.5e-12, 0.24 * g0_m, 0.08, 2.0e-10),          # Sub-pull-in free flight
        (1.5e-11, 0.88 * g0_m, 0.60, 2.2e-11, 0.925 * g0_m, 0.10, 2.0e-10),         # Crossing into contact bumper!
        (2.4e-11, 0.930 * g0_m, -0.35, 1.6e-11, 0.875 * g0_m, -0.55, 2.0e-10),      # Rebounding out of bumper!
        (2.5e-11, 0.922 * g0_m, 0.01, 2.5e-11 + 1e-17, 0.922 * g0_m + 1e-16, -0.01, 2.0e-10),  # Near-stationary contact
    ]
    e_ref_mems = 0.5 * mems.k_spring * (g0_m ** 2)
    for q0_s, x0_s, u0_s, q1_s, x1_s, u1_s, hx_step in mems_states:
        vc_b, dvc_q, dvc_x = mems.v_bar_and_derivs(q0_s, x0_s, q1_s, x1_s)
        f_mx, dfmx_q = mems.f_maxwell_bar_and_deriv(q0_s, q1_s)
        f_st, dfst_x = mems.f_stop_secant_and_deriv(x0_s, x1_s)
        du_e = mems.u_elec_fn(q1_s, x1_s) - mems.u_elec_fn(q0_s, x0_s)
        dg_e_err = abs((vc_b * (q1_s - q0_s) - f_mx * (x1_s - x0_s)) - du_e) / e_ref_mems
        du_st = mems.u_stop_fn(x1_s) - mems.u_stop_fn(x0_s)
        dg_st_err = abs(f_st * (x1_s - x0_s) - du_st) / e_ref_mems
        max_mems_dg_err = max(max_mems_dg_err, dg_e_err, dg_st_err)

        def _mems_stage(vec: np.ndarray) -> np.ndarray:
            vt, q1_v, x1_v, u1_v = (float(v) for v in vec)
            vcb_v, _, _ = mems.v_bar_and_derivs(q0_s, x0_s, q1_v, x1_v)
            fmx_v, _ = mems.f_maxwell_bar_and_deriv(q0_s, q1_v)
            fst_v, _ = mems.f_stop_secant_and_deriv(x0_s, x1_v)
            ub_v = 0.5 * (u0_s + u1_v)
            xb_v = 0.5 * (x0_s + x1_v)
            fi_q = (q1_v - q0_s) / dt_ms
            fq = vcb_v - vt
            fx = (x1_v - x0_s) / dt_ms - ub_v
            fu = (
                (mems.mass_kg / dt_ms) * (u1_v - u0_s)
                + mems.b_visc * ub_v
                + mems.k_spring * xb_v
                + fst_v
                - fmx_v
            )
            return np.array([fi_q, fq, fx, fu], dtype=np.float64)

        J_ms_an = np.array(
            [
                [0.0, 1.0 / dt_ms, 0.0, 0.0],
                [-1.0, dvc_q, dvc_x, 0.0],
                [0.0, 0.0, 1.0 / dt_ms, -0.5],
                [
                    0.0,
                    -dfmx_q,
                    0.5 * mems.k_spring + dfst_x,
                    (mems.mass_kg / dt_ms) + 0.5 * mems.b_visc,
                ],
            ],
            dtype=np.float64,
        )
        base_ms = np.array([3.0, q1_s, x1_s, u1_s], dtype=np.float64)
        J_ms_fd = np.zeros((4, 4), dtype=np.float64)
        for col, h_c in enumerate((1.0e-3, 1.0e-13, hx_step, 1.0e-3)):
            ev = np.zeros(4, dtype=np.float64)
            ev[col] = h_c
            J_ms_fd[:, col] = (
                _mems_stage(base_ms + 3.0 * ev)
                - 9.0 * _mems_stage(base_ms + 2.0 * ev)
                + 45.0 * _mems_stage(base_ms + ev)
                - 45.0 * _mems_stage(base_ms - ev)
                + 9.0 * _mems_stage(base_ms - 2.0 * ev)
                - _mems_stage(base_ms - 3.0 * ev)
            ) / (60.0 * h_c)
        for r_i in range(4):
            sc = max(1e-12, float(np.max(np.abs(J_ms_an[r_i, :]))))
            # Compare each column weighted by step scale so cross-unit entries normalize properly
            col_weights = np.array([1.0, 1.0e-11, g0_m, 1.0], dtype=np.float64)
            row_unit = float(np.max(np.abs(J_ms_an[r_i, :]) * col_weights))
            err_unit = float(np.max(np.abs(J_ms_an[r_i, :] - J_ms_fd[r_i, :]) * col_weights))
            max_mems_jac_err = max(max_mems_jac_err, err_unit / max(1e-20, row_unit))

    assert (
        max_sinc_err < 1e-13
        and max_jj_jac_err < 1e-12
        and max_jj_dg_err < 1e-14
        and max_lvc_err < 1e-13
        and max_mems_jac_err < 1e-11
        and max_mems_dg_err < 1e-15
    )
    return max_sinc_err, max_jj_jac_err, max_lvc_err, max_mems_jac_err


def verify_turn8_subsystem_jacobians() -> Tuple[float, float, float, float]:
    """
    Verifies Turn-8 Piezoelectric / Electrostrictive & Nernst-Butler-Volmer analytical Jacobians,
    topological C-V loop invariants, and discrete conservation identities against 6th-order central FD:
      1. Exact 2019 SI Faraday/gas constants & cancellation-free Nernst binary-entropy secant (< 1e-12)
      2. PiezoCrystalResonator 4x4 (v_term, q_d1, x_1, u_1) stage Jacobian (linear + electrostrictive)
         + 2D discrete-gradient identity + BVD k_eff^2 == (f_p^2 - f_s^2)/f_p^2 == C_m/(C_0 + C_m)
      3. ElectrochemicalCell 4x4 (v_term, i_cell_bar, v_dl_bar, i_F_bar) stage Jacobian + pure EDLC limit
      4. AxiomaticLoopValidator topological C-V loop detection for Piezo & R_s=0 vs R_s>0 ElectrochemicalCell.
    """
    assert abs(FARADAY_CONST - 96485.33212331001) < 1.0e-10
    assert abs(R_GAS_CONST - 8.31446261815324) < 1.0e-14

    # 1. Nernst binary-entropy discrete-gradient & 6th-order FD derivative audit
    ec_test = ElectrochemicalCell(
        "EC_jac",
        1,
        0,
        q_cap=1.0e-3,
        c_dl=35.0e-6,
        r_s=0.45,
        e0_ocv=3.70,
        v_nernst=0.051385158,
        i0_bv=2.5e-3,
        alpha_a=0.58,
        v_bv=0.025692579,
        soc0=0.50,
    )
    max_nernst_dg_err = 0.0
    max_nernst_fd_err = 0.0
    h_xi = 2.0e-4
    for xi0_pt in (0.004, 0.12, 0.50, 0.88, 0.996):
        for dxi_pt in (-0.15, -2.0e-3, -1.0e-9, 0.0, 1.0e-11, 5.0e-4, 0.14):
            xi1_pt = min(0.997, max(0.003, xi0_pt + dxi_pt))
            e_bar, de_an = ec_test.eval_ocv_secant_and_deriv(xi0_pt, xi1_pt)
            du_chem = ec_test.u_chem_fn(xi1_pt) - ec_test.u_chem_fn(xi0_pt)
            dg_work = ec_test.q_cap * (xi1_pt - xi0_pt) * e_bar
            max_nernst_dg_err = max(max_nernst_dg_err, abs(dg_work - du_chem))
            h_loc = 2.0e-3 * min(xi1_pt, 1.0 - xi1_pt)
            de_fd = (
                _eval_nernst_ocv_secant_and_deriv(xi0_pt, xi1_pt + 3.0 * h_loc, 0.0, float(ec_test.v_nernst))[0]
                - 9.0 * _eval_nernst_ocv_secant_and_deriv(xi0_pt, xi1_pt + 2.0 * h_loc, 0.0, float(ec_test.v_nernst))[0]
                + 45.0 * _eval_nernst_ocv_secant_and_deriv(xi0_pt, xi1_pt + h_loc, 0.0, float(ec_test.v_nernst))[0]
                - 45.0 * _eval_nernst_ocv_secant_and_deriv(xi0_pt, xi1_pt - h_loc, 0.0, float(ec_test.v_nernst))[0]
                + 9.0 * _eval_nernst_ocv_secant_and_deriv(xi0_pt, xi1_pt - 2.0 * h_loc, 0.0, float(ec_test.v_nernst))[0]
                - _eval_nernst_ocv_secant_and_deriv(xi0_pt, xi1_pt - 3.0 * h_loc, 0.0, float(ec_test.v_nernst))[0]
            ) / (60.0 * h_loc)
            max_nernst_fd_err = max(max_nernst_fd_err, abs(de_an - de_fd) / max(1.0e-9, abs(de_an)))

    # 2. PiezoCrystalResonator (with both linear K_p and nonlinear electrostrictive gamma_es) 4x4 Jacobian
    pz_test = PiezoCrystalResonator(
        "PZ_jac",
        1,
        0,
        c0=10.0e-12,
        k_piezo=1.2e-3,
        mass_kg=2.0e-6,
        k_mech=789568.3520871486,
        b_visc=2.5e-4,
        gamma_es=1.5e15,
    )
    fp2 = pz_test.f_parallel_hz ** 2
    fs2 = pz_test.f_series_hz ** 2
    assert abs(((fp2 - fs2) / fp2) - pz_test.k_eff_sq) < 1.0e-15
    assert abs((pz_test.c_motional / (pz_test.c0 + pz_test.c_motional)) - pz_test.k_eff_sq) < 1.0e-15

    dt_pz = 5.0e-8
    q0_p, x0_p, u0_p = 4.0e-11, 1.2e-8, 0.015
    q1_p, x1_p, u1_p = 5.5e-11, 1.9e-8, -0.011
    vd_b, dvd_q, dvd_x = pz_test.v_d_bar_and_derivs(q0_p, x0_p, q1_p, x1_p)
    fes_b, dfes_q = pz_test.f_es_bar_and_deriv(q0_p, q1_p)
    du_diel = pz_test.u_diel_fn(q1_p, x1_p) - pz_test.u_diel_fn(q0_p, x0_p)
    pz_dg_err = abs((vd_b * (q1_p - q0_p) - fes_b * (x1_p - x0_p)) - du_diel) / max(1e-20, abs(du_diel))

    def _pz_stage(vec: np.ndarray) -> np.ndarray:
        vt, q1_v, x1_v, u1_v = (float(v) for v in vec)
        vdb_v, _, _ = pz_test.v_d_bar_and_derivs(q0_p, x0_p, q1_v, x1_v)
        fes_v, _ = pz_test.f_es_bar_and_deriv(q0_p, q1_v)
        ub_v = 0.5 * (u0_p + u1_v)
        xb_v = 0.5 * (x0_p + x1_v)
        fi = (q1_v - q0_p) / dt_pz + pz_test.k_piezo * ub_v
        fq = vdb_v - vt
        fx = (x1_v - x0_p) / dt_pz - ub_v
        fu = (
            (pz_test.mass_kg / dt_pz) * (u1_v - u0_p)
            + pz_test.b_visc * ub_v
            + pz_test.k_mech * xb_v
            - pz_test.k_piezo * vt
            - fes_v
        )
        return np.array([fi, fq, fx, fu], dtype=np.float64)

    J_pz_an = np.array(
        [
            [0.0, 1.0 / dt_pz, 0.0, 0.5 * pz_test.k_piezo],
            [-1.0, dvd_q, dvd_x, 0.0],
            [0.0, 0.0, 1.0 / dt_pz, -0.5],
            [-pz_test.k_piezo, -dfes_q, 0.5 * pz_test.k_mech, (pz_test.mass_kg / dt_pz) + 0.5 * pz_test.b_visc],
        ],
        dtype=np.float64,
    )
    base_pz = np.array([4.5, q1_p, x1_p, u1_p], dtype=np.float64)
    J_pz_fd = np.zeros((4, 4), dtype=np.float64)
    for col, h_c in enumerate((1.0e-3, 1.0e-13, 1.0e-10, 1.0e-4)):
        ev = np.zeros(4, dtype=np.float64)
        ev[col] = h_c
        J_pz_fd[:, col] = (
            _pz_stage(base_pz + 3.0 * ev)
            - 9.0 * _pz_stage(base_pz + 2.0 * ev)
            + 45.0 * _pz_stage(base_pz + ev)
            - 45.0 * _pz_stage(base_pz - ev)
            + 9.0 * _pz_stage(base_pz - 2.0 * ev)
            - _pz_stage(base_pz - 3.0 * ev)
        ) / (60.0 * h_c)
    pz_weights = np.array([1.0, 1.0e-11, 1.0e-8, 1.0e-2], dtype=np.float64)
    max_pz_jac_err = 0.0
    for r_i in range(4):
        row_sc = float(np.max(np.abs(J_pz_an[r_i, :]) * pz_weights))
        row_err = float(np.max(np.abs(J_pz_an[r_i, :] - J_pz_fd[r_i, :]) * pz_weights))
        max_pz_jac_err = max(max_pz_jac_err, row_err / max(1.0e-20, row_sc))

    # 3. ElectrochemicalCell 4x4 stage Jacobian
    dt_ec = 5.0e-6
    xi0_ec = 0.38
    vdl0_ec = ec_test.e_ocv_fn(xi0_ec)

    def _ec_stage(vec: np.ndarray) -> np.ndarray:
        vt, ic_b, vdl_b, if_b = (float(v) for v in vec)
        xi1_v = xi0_ec + (dt_ec / ec_test.q_cap) * if_b
        eocv_b, _ = ec_test.eval_ocv_secant_and_deriv(xi0_ec, xi1_v)
        ibv_v, _ = ec_test.eval_bv_and_deriv(vdl_b - eocv_b)
        idl_v = (2.0 * ec_test.c_dl / dt_ec) * (vdl_b - vdl0_ec)
        return np.array(
            [ic_b, vdl_b + ec_test.r_s * ic_b - vt, idl_v + if_b - ic_b, if_b - ibv_v],
            dtype=np.float64,
        )

    base_ec = np.array([3.95, 0.045, 3.76, 0.012], dtype=np.float64)
    xi1_b = xi0_ec + (dt_ec / ec_test.q_cap) * float(base_ec[3])
    eocv_b0, deocv_b0 = ec_test.eval_ocv_secant_and_deriv(xi0_ec, xi1_b)
    _, gbv_b0 = ec_test.eval_bv_and_deriv(float(base_ec[2]) - eocv_b0)
    J_ec_an = np.array(
        [
            [0.0, 1.0, 0.0, 0.0],
            [-1.0, ec_test.r_s, 1.0, 0.0],
            [0.0, -1.0, 2.0 * ec_test.c_dl / dt_ec, 1.0],
            [0.0, 0.0, -gbv_b0, 1.0 + gbv_b0 * deocv_b0 * (dt_ec / ec_test.q_cap)],
        ],
        dtype=np.float64,
    )
    J_ec_fd = np.zeros((4, 4), dtype=np.float64)
    for col, h_c in enumerate((1.0e-4, 1.0e-4, 1.0e-4, 1.0e-4)):
        ev = np.zeros(4, dtype=np.float64)
        ev[col] = h_c
        J_ec_fd[:, col] = (
            _ec_stage(base_ec + 3.0 * ev)
            - 9.0 * _ec_stage(base_ec + 2.0 * ev)
            + 45.0 * _ec_stage(base_ec + ev)
            - 45.0 * _ec_stage(base_ec - ev)
            + 9.0 * _ec_stage(base_ec - 2.0 * ev)
            - _ec_stage(base_ec - 3.0 * ev)
        ) / (60.0 * h_c)
    max_ec_jac_err = 0.0
    for r_i in range(4):
        sc = max(1.0e-12, float(np.max(np.abs(J_ec_an[r_i, :]))))
        max_ec_jac_err = max(max_ec_jac_err, float(np.max(np.abs(J_ec_an[r_i, :] - J_ec_fd[r_i, :]))) / sc)

    # 4. Topological C-V loop checks
    ckt_bad_pz = AxiomaticCircuit()
    ckt_bad_pz.add_voltage_source("V_bad", 1, 0, lambda t: 1.0)
    ckt_bad_pz.add_piezo_resonator("PZ_bad", 1, 0, 10e-12, 1e-3, 2e-6, 7.9e5, 2e-4)
    caught_pz_cv = False
    try:
        AxiomaticLoopValidator.validate(ckt_bad_pz)
    except UnphysicalLoopError:
        caught_pz_cv = True

    ckt_bad_ec = AxiomaticCircuit()
    ckt_bad_ec.add_voltage_source("V_bad", 1, 0, lambda t: 3.7)
    ckt_bad_ec.add_electrochemical_cell("EC_r0", 1, 0, q_cap=1e-3, c_dl=35e-6, r_s=0.0)
    caught_ec_cv = False
    try:
        AxiomaticLoopValidator.validate(ckt_bad_ec)
    except UnphysicalLoopError:
        caught_ec_cv = True

    ckt_ok_ec = AxiomaticCircuit()
    ckt_ok_ec.add_voltage_source("V_ok", 1, 0, lambda t: 3.7)
    ckt_ok_ec.add_electrochemical_cell("EC_rs", 1, 0, q_cap=1e-3, c_dl=35e-6, r_s=0.25)
    AxiomaticLoopValidator.validate(ckt_ok_ec)

    assert (
        caught_pz_cv
        and caught_ec_cv
        and max_nernst_dg_err < 1.0e-18
        and max_nernst_fd_err < 1.0e-10
        and pz_dg_err < 1.0e-15
        and max_pz_jac_err < 1.0e-12
        and max_ec_jac_err < 1.0e-11
    )
    return max_nernst_dg_err, max_nernst_fd_err, max_pz_jac_err, max_ec_jac_err


def verify_turn9_subsystem_jacobians() -> Tuple[float, float, float, float]:
    """
    Verifies Turn-9 OptoelectronicPN (including optocoupler cross-Jacobian), Non-Reciprocal
    HallGyrator & ChiralCirculator3Port matrices, and Seebeck-Peltier-Thomson ThermoelectricTEC
    analytical Jacobians, topological C-V loop rules, and discrete First/Second-Law identities
    against 6th-order central finite differences (< 1e-11):
      1. Coupled 2-device OptoelectronicPN (LED -> Photodiode optocoupler) 6x6 stage Jacobian
         in both forward-emitting (v_j_src > 0) and reverse-cutoff (v_j_src < 0) regimes.
      2. HallGyrator & ChiralCirculator3Port nodal KCL matrices vs 6th-order FD + Onsager-Casimir
         field-reversal transpose identity Y_gyr(-g_H) == Y_gyr(+g_H)^T and unitary 3-port S-matrix.
      3. ThermoelectricTEC (with nonzero alpha_thomson & external heat load) 3x3 stage Jacobian
         vs 6th-order FD + exact discrete First-Law & reversible-entropy-cancelled Clausius identity.
    """
    # 1. Coupled LED -> Photodiode OptoelectronicPN 6x6 stage Jacobian (with cross-coupling!)
    led_op = OptoelectronicPN(
        "LED_jac",
        1,
        0,
        i_s_rad=2.5e-12,
        eta_rad=1.05,
        i_s_nr=8.0e-12,
        eta_nr=1.55,
        c_j=45.0e-12,
        r_s=1.20,
        g_sh=2.0e-6,
        eta_eqe=0.82,
        t_cell=305.0,
    )
    pd_op = OptoelectronicPN(
        "PD_jac",
        2,
        0,
        i_s_rad=1.0e-13,
        eta_rad=1.0,
        i_s_nr=4.0e-12,
        eta_nr=1.45,
        c_j=30.0e-12,
        r_s=0.40,
        g_sh=1.5e-6,
        eta_eqe=0.75,
        t_cell=300.0,
        i_ph_fn=lambda t: 1.5e-3,
        opt_source_name="LED_jac",
        opt_ctr=0.48,
    )
    dt_op = 2.0e-8
    vj0_curr = np.array([0.62, 0.35], dtype=np.float64)
    iph_ext0 = np.array([0.0, 1.5e-3], dtype=np.float64)

    def _opto_coupled_stage(vec: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
        e1, e2, i0_b, vj0_b, i1_b, vj1_b = (float(v) for v in vec)
        ir0, gr0 = led_op.eval_rad_and_deriv(vj0_b)
        inr0, gnr0 = led_op.eval_nr_and_deriv(vj0_b)
        ir1, gr1 = pd_op.eval_rad_and_deriv(vj1_b)
        inr1, gnr1 = pd_op.eval_nr_and_deriv(vj1_b)
        iph1 = float(iph_ext0[1]) + (pd_op.opt_ctr * max(0.0, ir0) if vj0_b > 0.0 else 0.0)
        f_vec = np.array(
            [
                i0_b,
                i1_b,
                vj0_b + led_op.r_s * i0_b - e1,
                (2.0 * led_op.c_j / dt_op) * (vj0_b - float(vj0_curr[0]))
                + led_op.g_sh * vj0_b
                + ir0
                + inr0
                - float(iph_ext0[0])
                - i0_b,
                vj1_b + pd_op.r_s * i1_b - e2,
                (2.0 * pd_op.c_j / dt_op) * (vj1_b - float(vj0_curr[1]))
                + pd_op.g_sh * vj1_b
                + ir1
                + inr1
                - iph1
                - i1_b,
            ],
            dtype=np.float64,
        )
        d_cross = (-pd_op.opt_ctr * gr0) if vj0_b > 0.0 else 0.0
        j_mat = np.array(
            [
                [0.0, 0.0, 1.0, 0.0, 0.0, 0.0],
                [0.0, 0.0, 0.0, 0.0, 1.0, 0.0],
                [-1.0, 0.0, led_op.r_s, 1.0, 0.0, 0.0],
                [0.0, 0.0, -1.0, (2.0 * led_op.c_j / dt_op) + led_op.g_sh + gr0 + gnr0, 0.0, 0.0],
                [0.0, -1.0, 0.0, 0.0, pd_op.r_s, 1.0],
                [0.0, 0.0, 0.0, d_cross, -1.0, (2.0 * pd_op.c_j / dt_op) + pd_op.g_sh + gr1 + gnr1],
            ],
            dtype=np.float64,
        )
        return f_vec, j_mat

    max_opto_jac_err = 0.0
    for vj0_test in (0.68, -0.35):
        base_op = np.array([0.85, 0.42, 0.014, vj0_test, -0.002, 0.48], dtype=np.float64)
        _, J_op_an = _opto_coupled_stage(base_op)
        J_op_fd = np.zeros((6, 6), dtype=np.float64)
        for col, h_c in enumerate((1.0e-4, 1.0e-4, 1.0e-4, 8.0e-5, 1.0e-4, 8.0e-5)):
            ev = np.zeros(6, dtype=np.float64)
            ev[col] = h_c
            J_op_fd[:, col] = (
                _opto_coupled_stage(base_op + 3.0 * ev)[0]
                - 9.0 * _opto_coupled_stage(base_op + 2.0 * ev)[0]
                + 45.0 * _opto_coupled_stage(base_op + ev)[0]
                - 45.0 * _opto_coupled_stage(base_op - ev)[0]
                + 9.0 * _opto_coupled_stage(base_op - 2.0 * ev)[0]
                - _opto_coupled_stage(base_op - 3.0 * ev)[0]
            ) / (60.0 * h_c)
        for r_i in range(6):
            sc = max(1.0e-12, float(np.max(np.abs(J_op_an[r_i, :]))))
            max_opto_jac_err = max(
                max_opto_jac_err, float(np.max(np.abs(J_op_an[r_i, :] - J_op_fd[r_i, :]))) / sc
            )

    # 2. Non-Reciprocal HallGyrator & ChiralCirculator3Port Nodal Matrix FD & Onsager-Casimir Audit
    ckt_nr = AxiomaticCircuit()
    gyr_pos = ckt_nr.add_hall_gyrator("GYR_nr", 1, 2, 2, 3, g_hall=0.025, g_diag=0.002)
    circ_nr = ckt_nr.add_chiral_circulator("CIRC_nr", 1, 0, 2, 0, 3, 0, r0_port=50.0, g_diag=0.001)
    gyr_neg = HallGyrator("GYR_neg", 1, 2, 2, 3, g_hall=-0.025, g_diag=0.002)
    assert float(np.max(np.abs(gyr_pos.admittance_matrix_2x2().T - gyr_neg.admittance_matrix_2x2()))) == 0.0
    y_c3 = circ_nr.admittance_matrix_3x3()
    assert float(np.max(np.abs(0.5 * (y_c3 + y_c3.T) - circ_nr.g_diag * np.eye(3)))) == 0.0

    slv_nr = ImplicitMidpointMNASolver(ckt_nr)
    G_nr_an = slv_nr.G_fixed

    def _nr_nodal_kcl(e_vec: np.ndarray) -> np.ndarray:
        nmap = ckt_nr.node_index_map()
        e_node = lambda nid: (0.0 if nid == 0 else float(e_vec[nmap[nid]]))
        out = np.zeros(3, dtype=np.float64)
        ig1, ig2 = gyr_pos.port_currents(e_node(1) - e_node(2), e_node(2) - e_node(3))
        out[nmap[1]] += ig1
        out[nmap[2]] += -ig1 + ig2
        out[nmap[3]] += -ig2
        ic1, ic2, ic3 = circ_nr.port_currents(e_node(1), e_node(2), e_node(3))
        out[nmap[1]] += ic1
        out[nmap[2]] += ic2
        out[nmap[3]] += ic3
        return out

    e_pt = np.array([1.35, -0.72, 0.48], dtype=np.float64)
    G_nr_fd = np.zeros((3, 3), dtype=np.float64)
    for col in range(3):
        h_c = 1.0e-2
        ev = np.zeros(3, dtype=np.float64)
        ev[col] = h_c
        G_nr_fd[:, col] = (
            _nr_nodal_kcl(e_pt + 3.0 * ev)
            - 9.0 * _nr_nodal_kcl(e_pt + 2.0 * ev)
            + 45.0 * _nr_nodal_kcl(e_pt + ev)
            - 45.0 * _nr_nodal_kcl(e_pt - ev)
            + 9.0 * _nr_nodal_kcl(e_pt - 2.0 * ev)
            - _nr_nodal_kcl(e_pt - 3.0 * ev)
        ) / (60.0 * h_c)
    max_nr_jac_err = float(np.max(np.abs(G_nr_an - G_nr_fd))) / max(
        1.0e-12, float(np.max(np.abs(G_nr_an)))
    )

    # 3. ThermoelectricTEC (with nonzero alpha_thomson & heat source) 3x3 Jacobian & 1st/2nd Law Audit
    te_test = ThermoelectricTEC(
        "TEC_jac",
        1,
        0,
        alpha_seebeck=2.20e-4,
        r_elec=0.18,
        k_therm=1.5e-3,
        c_th=4.0e-5,
        t_amb=300.0,
        t0=275.0,
        alpha_thomson=1.4e-7,
        p_heat_fn=lambda t: 0.08,
    )
    dt_te = 2.0e-4
    t0_te = 275.0
    p_ext_te = 0.08

    def _te_stage(vec: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
        vt, ite, t1 = (float(v) for v in vec)
        tln, dtln = _log_mean_temp_and_deriv(t0_te, t1)
        abar = te_test.alpha_seebeck + 0.5 * te_test.alpha_thomson * (tln + te_test.t_amb)
        vsb = abar * (te_test.t_amb - tln)
        f_vec = np.array(
            [
                ite,
                te_test.r_elec * ite + vsb - vt,
                (te_test.c_th / dt_te) * (t1 - t0_te)
                + abar * tln * ite
                - 0.5 * te_test.r_elec * (ite * ite)
                + te_test.k_therm * (tln - te_test.t_amb)
                - p_ext_te,
            ],
            dtype=np.float64,
        )
        dvsb_dt1 = -(te_test.alpha_seebeck + te_test.alpha_thomson * tln) * dtln
        dft_di = abar * tln - te_test.r_elec * ite
        dft_dt1 = (te_test.c_th / dt_te) + (
            (abar + 0.5 * te_test.alpha_thomson * tln) * ite + te_test.k_therm
        ) * dtln
        j_mat = np.array(
            [
                [0.0, 1.0, 0.0],
                [-1.0, te_test.r_elec, dvsb_dt1],
                [0.0, dft_di, dft_dt1],
            ],
            dtype=np.float64,
        )
        return f_vec, j_mat

    base_te = np.array([0.095, 0.42, 268.5], dtype=np.float64)
    _, J_te_an = _te_stage(base_te)
    J_te_fd = np.zeros((3, 3), dtype=np.float64)
    for col, h_c in enumerate((1.0e-4, 1.0e-4, 1.0e-2)):
        ev = np.zeros(3, dtype=np.float64)
        ev[col] = h_c
        J_te_fd[:, col] = (
            _te_stage(base_te + 3.0 * ev)[0]
            - 9.0 * _te_stage(base_te + 2.0 * ev)[0]
            + 45.0 * _te_stage(base_te + ev)[0]
            - 45.0 * _te_stage(base_te - ev)[0]
            + 9.0 * _te_stage(base_te - 2.0 * ev)[0]
            - _te_stage(base_te - 3.0 * ev)[0]
        ) / (60.0 * h_c)
    te_weights = np.array([1.0, 1.0, 100.0], dtype=np.float64)
    max_te_jac_err = 0.0
    for r_i in range(3):
        sc = max(1.0e-12, float(np.max(np.abs(J_te_an[r_i, :]) * te_weights)))
        err_r = float(np.max(np.abs(J_te_an[r_i, :] - J_te_fd[r_i, :]) * te_weights))
        max_te_jac_err = max(max_te_jac_err, err_r / sc)

    # Check exact algebraic First/Second-Law identity on an arbitrary solved TE step
    ite_chk = 0.36
    t1_chk = 264.2
    tln_chk, _ = _log_mean_temp_and_deriv(t0_te, t1_chk)
    abar_chk = te_test.alpha_eff(tln_chk)
    vt_chk = te_test.r_elec * ite_chk + abar_chk * (te_test.t_amb - tln_chk)
    p_ext_chk = (
        (te_test.c_th / dt_te) * (t1_chk - t0_te)
        + abar_chk * tln_chk * ite_chk
        - 0.5 * te_test.r_elec * (ite_chk * ite_chk)
        + te_test.k_therm * (tln_chk - te_test.t_amb)
    )
    du_th_chk = te_test.c_th * (t1_chk - t0_te)
    dq_sink_chk = dt_te * (
        abar_chk * te_test.t_amb * ite_chk
        + 0.5 * te_test.r_elec * (ite_chk * ite_chk)
        + te_test.k_therm * (tln_chk - te_test.t_amb)
    )
    dw_th_chk = dt_te * p_ext_chk
    first_law_te_err = abs((du_th_chk + dq_sink_chk - dw_th_chk) - (vt_chk * ite_chk * dt_te))
    ds_clausius_lhs = (
        te_test.c_th * math.log(t1_chk / t0_te)
        + dq_sink_chk / te_test.t_amb
        - dw_th_chk / tln_chk
    )
    ds_clausius_rhs = dt_te * (
        0.5 * te_test.r_elec * (ite_chk * ite_chk) * (1.0 / tln_chk + 1.0 / te_test.t_amb)
        + te_test.k_therm * ((tln_chk - te_test.t_amb) ** 2) / (tln_chk * te_test.t_amb)
    )
    second_law_te_err = abs(ds_clausius_lhs - ds_clausius_rhs)
    max_thermo_law_err = max(first_law_te_err, second_law_te_err)

    # 4. Topological C-V loop checks for OptoelectronicPN (r_s=0 & c_j>0 rejected; r_s>0 or c_j=0 accepted)
    ckt_bad_op = AxiomaticCircuit()
    ckt_bad_op.add_voltage_source("V_bad_op", 1, 0, lambda t: 0.5)
    ckt_bad_op.add_optoelectronic_diode("OP_r0_cj", 1, 0, r_s=0.0, c_j=50.0e-12)
    caught_op_cv = False
    try:
        AxiomaticLoopValidator.validate(ckt_bad_op)
    except UnphysicalLoopError:
        caught_op_cv = True

    ckt_ok_op1 = AxiomaticCircuit()
    ckt_ok_op1.add_voltage_source("V_ok_op1", 1, 0, lambda t: 0.5)
    ckt_ok_op1.add_optoelectronic_diode("OP_rs_cj", 1, 0, r_s=0.25, c_j=50.0e-12)
    AxiomaticLoopValidator.validate(ckt_ok_op1)

    ckt_ok_op2 = AxiomaticCircuit()
    ckt_ok_op2.add_voltage_source("V_ok_op2", 1, 0, lambda t: 0.5)
    ckt_ok_op2.add_optoelectronic_diode("OP_r0_c0", 1, 0, r_s=0.0, c_j=0.0)
    AxiomaticLoopValidator.validate(ckt_ok_op2)

    assert (
        caught_op_cv
        and max_opto_jac_err < 1.0e-11
        and max_nr_jac_err < 1.0e-12
        and max_te_jac_err < 1.0e-11
        and max_thermo_law_err < 1.0e-16
        and ds_clausius_lhs > 0.0
    )
    return max_opto_jac_err, max_nr_jac_err, max_te_jac_err, max_thermo_law_err


def run_verification_suite() -> None:
    """Runs 36 quantitative linear, nonlinear, transformer, Barkhausen, waveguide, MOSFET, memristor, electro-thermal, 2D Maxwell-Yee, Josephson/SQUID, MEMS/Lorentz, Piezoelectric/Electrostrictive, Nernst-Butler-Volmer, Optoelectronic, Hall/Chiral Non-Reciprocal & Seebeck-Peltier-Thomson benchmarks."""
    print("=== Axiomatic Dual-Nonlinear, Multi-Winding & Barkhausen Circuit Verification Suite ===")

    # 1. Static rejection of unphysical (L=0, R=0) capacitor loop
    bad_ckt = AxiomaticCircuit()
    bad_ckt.add_capacitor("C1", 1, 0, 10e-6, v0=10.0)
    bad_ckt.add_ferroelectric_capacitor("C2_nl", 1, 0, c0=10e-6, alpha=1e-7, v0=0.0)
    try:
        ImplicitMidpointMNASolver(bad_ckt)
        raise AssertionError("Expected UnphysicalLoopError!")
    except UnphysicalLoopError as exc:
        print(f"[PASS] Test 1 (Static Paradox Rejection): {exc}")

    # 2. Physical copper wire Two-Capacitor closure (ell=0.20m, a=0.5mm)
    ckt_cu = AxiomaticCircuit()
    ckt_cu.add_capacitor("C1", 1, 0, 10e-6, v0=10.0)
    ckt_cu.add_capacitor("C2", 2, 0, 10e-6, v0=0.0)
    _, wire_ind = ckt_cu.add_physical_wire(
        "CuWire", 1, 2, length_m=0.20, radius_m=0.5e-3, resistance=0.05
    )
    traj_cu = ImplicitMidpointMNASolver(ckt_cu).simulate(t_end=150e-6, num_steps=6000)
    rep_cu = EmergentConservationObserver.observe(ckt_cu, traj_cu)
    q_tot_drift = float(np.max(np.abs(np.sum(traj_cu.q_C, axis=1) - 100e-6)))
    assert rep_cu.emerged_within_tol and q_tot_drift < 1e-18 and abs(rep_cu.Q_joule[-1] - 250e-6) < 1e-9
    print(
        f"[PASS] Test 2 (Copper Wire RLC Two-Cap, L={wire_ind.inductance*1e9:.3f} nH): "
        f"Q_joule={rep_cu.Q_joule[-1]*1e6:.6f} uJ, max |dE|={rep_cu.max_abs_energy_error:.3e} J"
    )

    # 3. Lossless superconducting Two-Capacitor closure (R = 0, L > 0)
    ckt_sc = AxiomaticCircuit()
    ckt_sc.add_capacitor("C1", 1, 0, 10e-6, v0=10.0)
    ckt_sc.add_capacitor("C2", 2, 0, 10e-6, v0=0.0)
    ckt_sc.add_inductor("L_loop", 1, 2, inductance=1.0e-6, i0=0.0)
    t_quarter = 0.5 * np.pi * np.sqrt(1.0e-6 * 5.0e-6)
    traj_sc = ImplicitMidpointMNASolver(ckt_sc).simulate(t_end=t_quarter, num_steps=4000)
    rep_sc = EmergentConservationObserver.observe(ckt_sc, traj_sc)
    assert rep_sc.emerged_within_tol and abs(rep_sc.E_L[-1] - 250e-6) < 1e-10
    print(f"[PASS] Test 3 (Superconducting R=0, L=1 uH): E_L(t_*)={rep_sc.E_L[-1]*1e6:.6f} uJ")

    # 4. R- and L-Invariance Sweep
    for r_val, l_val in [(0.1, 1e-6), (0.5, 2e-6), (2.0, 0.5e-6)]:
        ckt_sw = AxiomaticCircuit()
        ckt_sw.add_capacitor("C1", 1, 0, 10e-6, v0=10.0)
        ckt_sw.add_capacitor("C2", 3, 0, 10e-6, v0=0.0)
        ckt_sw.add_resistor("R", 1, 2, r_val)
        ckt_sw.add_inductor("L", 2, 3, l_val)
        t_horizon = max(30.0 * (2.0 * l_val / r_val), 30.0 * r_val * 5e-6)
        tr = ImplicitMidpointMNASolver(ckt_sw).simulate(t_end=t_horizon, num_steps=5000)
        rp = EmergentConservationObserver.observe(ckt_sw, tr)
        assert rp.emerged_within_tol and abs(rp.Q_joule[-1] - 250e-6) < 1e-9
    print("[PASS] Test 4 (R, L Invariance Sweep): Total Joule heat = 250.000000 uJ across all (R, L)!")

    # 5. Driven Multi-Loop RLC Bridge + Dynamic Switch
    ckt_br = AxiomaticCircuit()
    ckt_br.add_voltage_source("Vs", 1, 0, lambda t: 12.0 * np.sin(2.0 * np.pi * 5e3 * t))
    ckt_br.add_resistor("R_in", 1, 2, 2.0)
    ckt_br.add_capacitor("C_a", 2, 0, 4.7e-6, v0=8.0)
    ckt_br.add_inductor("L_b", 2, 3, 15e-6, i0=0.0)
    ckt_br.add_capacitor("C_b", 3, 0, 10e-6, v0=-3.0)
    ckt_br.add_physical_switch("SW_bridge", 2, 3, t_close=40e-6, r_on=0.05, r_off=1e7)
    tr_br = ImplicitMidpointMNASolver(ckt_br).simulate(t_end=120e-6, num_steps=4000)
    rp_br = EmergentConservationObserver.observe(ckt_br, tr_br)
    assert rp_br.emerged_within_tol
    print(f"[PASS] Test 5 (Driven RLC Bridge + Switch): max |dE|={rp_br.max_abs_energy_error:.3e} J")

    # 6. Nonlinear Ferroelectric q(v) Two-Capacitor Closure & Bregman Gap
    ckt_fe = AxiomaticCircuit()
    c1_fe = ckt_fe.add_ferroelectric_capacitor("C_fe1", 1, 0, c0=10e-6, alpha=1.5e-7, v0=10.0)
    c2_fe = ckt_fe.add_ferroelectric_capacitor("C_fe2", 2, 0, c0=10e-6, alpha=0.5e-7, v0=0.0)
    ckt_fe.add_physical_wire("CuWire_fe", 1, 2, length_m=0.20, radius_m=0.5e-3, resistance=0.25)
    tr_fe = DiscreteGradientMNASolver(ckt_fe).simulate(t_end=220e-6, num_steps=4500)
    rp_fe = EmergentConservationObserver.observe(ckt_fe, tr_fe)
    vf_fe = float(0.5 * (tr_fe.v_C_nl[-1, 0] + tr_fe.v_C_nl[-1, 1]))
    bregman_gap = (c1_fe.u_fn(10.0) + c2_fe.u_fn(0.0)) - (c1_fe.u_fn(vf_fe) + c2_fe.u_fn(vf_fe))
    assert rp_fe.emerged_within_tol and abs(rp_fe.Q_joule[-1] - bregman_gap) < 1e-9
    print(
        f"[PASS] Test 6 (Ferroelectric q(v) Two-Cap): vf={vf_fe:.6f} V, "
        f"Q_joule={rp_fe.Q_joule[-1]*1e6:.6f} uJ == Bregman gap, rel err={rp_fe.max_rel_energy_error:.3e}"
    )

    # 7. Abrupt p-n Depletion Varactor Two-Capacitor Closure
    ckt_var = AxiomaticCircuit()
    ckt_var.add_varactor("Var1", 1, 0, cj0=20e-9, phi_bi=0.8, v0=-4.0)
    ckt_var.add_varactor("Var2", 2, 0, cj0=20e-9, phi_bi=0.8, v0=0.4)
    ckt_var.add_physical_wire("CuWire_var", 1, 2, length_m=0.15, radius_m=0.5e-3, resistance=2.0)
    tr_var = DiscreteGradientMNASolver(ckt_var).simulate(t_end=5e-6, num_steps=2000)
    rp_var = EmergentConservationObserver.observe(ckt_var, tr_var)
    assert rp_var.emerged_within_tol
    print(f"[PASS] Test 7 (Depletion Varactor Two-Cap): rel err={rp_var.max_rel_energy_error:.3e}")

    # 8. Shockley 4-Diode Bridge Rectifier + Ferroelectric Filter
    ckt_rect = AxiomaticCircuit()
    ckt_rect.add_voltage_source("Vac", 1, 0, lambda t: 8.0 * np.sin(2.0 * np.pi * 20e3 * t))
    ckt_rect.add_resistor("R_src", 1, 2, 1.5)
    ckt_rect.add_shockley_diode("D1", 2, 3, i_sat=2e-12, n_ideality=1.05)
    ckt_rect.add_shockley_diode("D2", 0, 3, i_sat=2e-12, n_ideality=1.05)
    ckt_rect.add_shockley_diode("D3", 4, 2, i_sat=2e-12, n_ideality=1.05)
    ckt_rect.add_shockley_diode("D4", 4, 0, i_sat=2e-12, n_ideality=1.05)
    ckt_rect.add_ferroelectric_capacitor("C_filt", 3, 4, c0=4.7e-6, alpha=2e-8, v0=0.0)
    ckt_rect.add_resistor("R_load", 3, 4, 50.0)
    tr_rect = DiscreteGradientMNASolver(ckt_rect).simulate(t_end=100e-6, num_steps=2500)
    rp_rect = EmergentConservationObserver.observe(ckt_rect, tr_rect)
    assert rp_rect.emerged_within_tol and rp_rect.Q_diode[-1] > 0.0
    print(
        f"[PASS] Test 8 (Shockley 4-Diode Bridge + Ferroelectric Filter): "
        f"V_DC_peak={float(np.max(tr_rect.v_C_nl[:,0])):.4f} V, rel err={rp_rect.max_rel_energy_error:.3e}"
    )

    # 9. Switched Ferroelectric LC + Shockley Clamp
    ckt_nlsw = AxiomaticCircuit()
    ckt_nlsw.add_ferroelectric_capacitor("C_res", 1, 0, c0=4.7e-6, alpha=3e-7, v0=12.0)
    ckt_nlsw.add_physical_switch("SW_trig", 1, 2, t_close=10e-6, r_on=0.02, r_off=1e8)
    ckt_nlsw.add_inductor("L_tank", 2, 3, inductance=8.0e-6, i0=0.0)
    ckt_nlsw.add_ferroelectric_capacitor("C_out", 3, 0, c0=4.7e-6, alpha=1e-7, v0=0.0)
    ckt_nlsw.add_shockley_diode("D_clamp", 0, 3, i_sat=5e-12, n_ideality=1.0)
    tr_nlsw = DiscreteGradientMNASolver(ckt_nlsw).simulate(t_end=80e-6, num_steps=3200)
    rp_nlsw = EmergentConservationObserver.observe(ckt_nlsw, tr_nlsw)
    assert rp_nlsw.emerged_within_tol
    print(f"[PASS] Test 9 (Switched Ferroelectric + Shockley Clamp): rel err={rp_nlsw.max_rel_energy_error:.3e}")

    # 10. Lossless Dual-Nonlinear Saturating tanh Ferromagnetic Core + Ferroelectric q(v) Oscillator (R=0)
    ckt_dual_osc = AxiomaticCircuit()
    ckt_dual_osc.add_ferroelectric_capacitor("C_fe_tank", 1, 0, c0=10e-6, alpha=2.0e-7, v0=10.0)
    ckt_dual_osc.add_tanh_inductor(
        "L_tanh_core", 1, 0, l_inf=2.0e-6, phi_sat=15.0e-6, i_sat=0.30, i0=0.0
    )
    tr_dosc = DiscreteGradientMNASolver(ckt_dual_osc).simulate(t_end=180e-6, num_steps=4000)
    rp_dosc = EmergentConservationObserver.observe(ckt_dual_osc, tr_dosc)
    i_peak = float(np.max(np.abs(tr_dosc.i_L_nl[:, 0])))
    assert rp_dosc.emerged_within_tol and i_peak > 6.0 * 0.30
    print(
        f"[PASS] Test 10 (Lossless Dual-Nonlinear tanh Core + Ferroelectric Tank, 26x L-collapse): "
        f"I_peak={i_peak:.3f} A ({i_peak/0.30:.1f}x I_sat!), "
        f"max |dE|={rp_dosc.max_abs_energy_error:.3e} J, rel err={rp_dosc.max_rel_energy_error:.3e}, "
        f"avg Newton={np.mean(tr_dosc.newton_iters):.2f}"
    )

    # 11. Dual Magnetic Paradox Resolution: Two Langevin 3D-Dipole Saturating Cores Flux-Sharing
    ckt_mag2 = AxiomaticCircuit()
    l1_lg = ckt_mag2.add_langevin_inductor(
        "L_lang1", 0, 1, l_inf=5.0e-6, phi_sat=36.0e-6, i_sat=0.40, i0=3.2
    )
    l2_lg = ckt_mag2.add_langevin_inductor(
        "L_lang2", 1, 0, l_inf=5.0e-6, phi_sat=18.0e-6, i_sat=0.40, i0=0.0
    )
    ckt_mag2.add_resistor("R_comm", 1, 0, 2.5)
    tr_mag2 = DiscreteGradientMNASolver(ckt_mag2).simulate(t_end=200e-6, num_steps=4000)
    rp_mag2 = EmergentConservationObserver.observe(ckt_mag2, tr_mag2)
    phi0_tot = l1_lg.phi_fn(3.2) + l2_lg.phi_fn(0.0)
    flux_drift = float(np.max(np.abs(np.sum(tr_mag2.phi_L_nl, axis=1) - phi0_tot)))
    i_f_mag = float(0.5 * (tr_mag2.i_L_nl[-1, 0] + tr_mag2.i_L_nl[-1, 1]))
    mag_bregman_gap = (
        (l1_lg.u_fn(3.2) - l1_lg.u_fn(i_f_mag) - i_f_mag * (l1_lg.phi_fn(3.2) - l1_lg.phi_fn(i_f_mag)))
        + (l2_lg.u_fn(0.0) - l2_lg.u_fn(i_f_mag) - i_f_mag * (l2_lg.phi_fn(0.0) - l2_lg.phi_fn(i_f_mag)))
    )
    assert rp_mag2.emerged_within_tol and flux_drift < 1e-18 and abs(rp_mag2.Q_joule[-1] - mag_bregman_gap) < 1e-10
    print(
        f"[PASS] Test 11 (Dual Two-Inductor Langevin Flux-Sharing & Magnetic Bregman Gap): "
        f"i_f={i_f_mag:.6f} A (non-1.6A due to saturation!), "
        f"Q_joule={rp_mag2.Q_joule[-1]*1e6:.6f} uJ == Magnetic Bregman {mag_bregman_gap*1e6:.6f} uJ, "
        f"flux drift={flux_drift:.3e} Wb, rel err={rp_mag2.max_rel_energy_error:.3e}"
    )

    # 12. All-Nonlinear Switched Saturating-Core Boost-Flyback Converter
    ckt_fly = AxiomaticCircuit()
    ckt_fly.add_voltage_source("Vin", 1, 0, lambda t: 12.0)
    ckt_fly.add_resistor("R_in", 1, 2, 0.25)
    ckt_fly.add_langevin_inductor(
        "L_fly_core", 2, 3, l_inf=12.0e-6, phi_sat=45.0e-6, i_sat=0.50, i0=0.0
    )
    ckt_fly.add_shockley_diode("D_fly", 3, 4, i_sat=5e-12, n_ideality=1.08)
    ckt_fly.add_ferroelectric_capacitor("C_out_fe", 4, 0, c0=2.2e-6, alpha=5e-8, v0=0.0)
    ckt_fly.add_resistor("R_load", 4, 0, 80.0)
    ckt_fly.add_physical_switch(
        "SW_mosfet", 3, 0, t_close=15e-6, r_on=0.05, r_off=1e6, tau_transition=2e-7, closed_initially=True
    )
    tr_fly = DiscreteGradientMNASolver(ckt_fly).simulate(t_end=60e-6, num_steps=3000)
    rp_fly = EmergentConservationObserver.observe(ckt_fly, tr_fly)
    v_fly_out = float(np.max(tr_fly.v_C_nl[:, 0]))
    i_fly_peak = float(np.max(tr_fly.i_L_nl[:, 0]))
    assert rp_fly.emerged_within_tol and i_fly_peak > 1.5 and v_fly_out > 4.0
    print(
        f"[PASS] Test 12 (All-Nonlinear Saturating-Core Boost-Flyback Converter): "
        f"I_core_peak={i_fly_peak:.3f} A, V_out_peak={v_fly_out:.3f} V, "
        f"max |dE|={rp_fly.max_abs_energy_error:.3e} J, rel err={rp_fly.max_rel_energy_error:.3e}, "
        f"max |Tellegen|={rp_fly.max_tellegen_error:.3e} J"
    )

    # Analytical vs Finite-Difference Jacobian Audit (< 1e-11)
    j_ib_err, j_ph_err, dg_tx_err, j_lh_err = verify_transformer_and_hysteretic_jacobians()
    print(
        f"[PASS] Jacobian & Discrete-Gradient Audit: "
        f"max |J_ibar - FD|={j_ib_err:.3e}, max |J_Phi - FD|={j_ph_err:.3e}, "
        f"max |i_bar^T dPhi - dU_tx|={dg_tx_err:.3e} J, max |J_hyst - FD|={j_lh_err:.3e}"
    )

    # 13. Saturating 2:1 Step-Down Isolation Transformer + Shockley Rectifier + Ferroelectric Filter
    ckt_tx = AxiomaticCircuit()
    ckt_tx.add_voltage_source("Vs_pri", 1, 0, lambda t: 8.0 * np.sin(2.0 * np.pi * 5e3 * t))
    ckt_tx.add_resistor("R_pri", 1, 2, 0.8)
    tx_core = ckt_tx.add_tanh_transformer(
        "TX_2to1",
        2,
        0,
        3,
        5,
        10.0,
        5.0,
        8.0e-6,
        2.0e-6,
        p_inf=15.0e-9,
        phi_sat=12.0e-6,
        f_sat=0.40,
    )
    # Galvanically isolated secondary return (node 5 -> 0 via 100 kOhm) driving Shockley rectifier + ferroelectric filter
    ckt_tx.add_resistor("R_iso", 5, 0, 1.0e5)
    ckt_tx.add_shockley_diode("D_rect", 3, 4, i_sat=5e-12, n_ideality=1.05)
    ckt_tx.add_ferroelectric_capacitor("C_sec_fe", 4, 5, c0=2.2e-6, alpha=5.0e-8, v0=0.0)
    ckt_tx.add_resistor("R_sec_load", 4, 5, 30.0)

    tr_tx = DiscreteGradientMNASolver(ckt_tx).simulate(t_end=300e-6, num_steps=750)
    rp_tx = EmergentConservationObserver.observe(ckt_tx, tr_tx)

    i_pri = tr_tx.i_tx[:, 0]
    i_sec = tr_tx.i_tx[:, 1]
    mmf_hist = 10.0 * i_pri + 5.0 * i_sec
    mmf_peak = float(np.max(np.abs(mmf_hist)))
    i_pri_peak = float(np.max(np.abs(i_pri)))
    i_mag_equiv_peak = mmf_peak / 10.0
    v_sec_dc_peak = float(np.max(tr_tx.v_C_nl[:, 0]))
    max_reciprocity_err = float(
        max(
            abs(tx_core.dphi_fn(tr_tx.i_tx[k])[0, 1] - tx_core.dphi_fn(tr_tx.i_tx[k])[1, 0])
            for k in range(0, tr_tx.t.size, 10)
        )
    )
    assert (
        rp_tx.emerged_within_tol
        and rp_tx.max_abs_energy_error < 1e-15
        and max_reciprocity_err == 0.0
        and mmf_peak > 15.0 * tx_core.f_sat
        and v_sec_dc_peak > 3.0
        and tr_tx.max_newton_residual < 1e-13
    )
    print(
        f"[PASS] Test 13 (Saturating 2:1 Isolation Transformer + Shockley Rectifier + Ferroelectric Filter): "
        f"I_pri_peak={i_pri_peak:.3f} A, I_mag_inrush={i_mag_equiv_peak:.3f} A ({mmf_peak/tx_core.f_sat:.1f}x F_sat!), "
        f"V_sec_DC={v_sec_dc_peak:.4f} V, max |L12-L21|={max_reciprocity_err:.1e} H, "
        f"max |dE|={rp_tx.max_abs_energy_error:.3e} J, max Newton res={tr_tx.max_newton_residual:.2e}"
    )

    # 14. AC-Driven 4-Domain Hysteretic Core tracing Closed Major & Minor Phi-i Hysteresis Loops
    ckt_bh = AxiomaticCircuit()
    T_bh = 400e-6
    omega_bh = 2.0 * np.pi / T_bh
    Phi_maj = 75.0e-6
    Phi_min = 32.0e-6

    def v_bh_drive(t: float) -> float:
        if t <= 1.5 * T_bh:
            return Phi_maj * omega_bh * math.cos(omega_bh * t)
        return 0.5 * Phi_min * omega_bh * math.sin(omega_bh * (t - 1.5 * T_bh))

    ckt_bh.add_voltage_source("Vs_bh", 1, 0, v_bh_drive)
    ckt_bh.add_resistor("R_core_par", 1, 0, 250.0)
    ckt_bh.add_langevin_hysteretic_inductor(
        "L_hyst_4d",
        1,
        0,
        l_inf=15.0e-6,
        phi_an=10.0e-6,
        i_sat=0.25,
        l_p=[25.0e-6, 22.0e-6, 18.0e-6, 15.0e-6],
        i_c=[0.08, 0.18, 0.32, 0.50],
        i0=0.0,
    )
    # 2000 steps over 2.5 T_bh = 1.0 ms -> 800 steps per period T_bh
    tr_bh = DiscreteGradientMNASolver(ckt_bh).simulate(t_end=2.5 * T_bh, num_steps=2000)
    rp_bh = EmergentConservationObserver.observe(ckt_bh, tr_bh)

    i_bh = tr_bh.i_L_hyst[:, 0]
    phi_bh = tr_bh.phi_L_hyst[:, 0]
    ibar_bh = tr_bh.i_L_hyst_bar[:, 0]
    z_bh = tr_bh.z_hyst[:, 0, :]

    idx_maj_start = 200    # t = 0.25 T (+Phi_maj)
    idx_maj_neg = 600      # t = 0.75 T (-Phi_maj)
    idx_maj_end = 1000     # t = 1.25 T (+Phi_maj)
    idx_min_start = 1200   # t = 1.50 T (Psi = 0 on descending branch)
    idx_min_end = 2000     # t = 2.50 T (return to Psi = 0 after +Phi_min minor excursion)

    maj_closure_err = max(
        abs(float(i_bh[idx_maj_end] - i_bh[idx_maj_start])),
        float(np.max(np.abs(z_bh[idx_maj_end] - z_bh[idx_maj_start]))),
    )
    i_desc = i_bh[idx_maj_start : idx_maj_neg + 1]
    phi_desc = phi_bh[idx_maj_start : idx_maj_neg + 1]
    k_rem = int(np.where(i_desc <= 0.0)[0][0]) - 1
    alpha_rem = float(-i_desc[k_rem] / (i_desc[k_rem + 1] - i_desc[k_rem]))
    phi_remanent = float(phi_desc[k_rem] + alpha_rem * (phi_desc[k_rem + 1] - phi_desc[k_rem]))

    i_asc = i_bh[idx_maj_neg : idx_maj_end + 1]
    phi_asc = phi_bh[idx_maj_neg : idx_maj_end + 1]
    k_coerc = int(np.where(phi_asc >= 0.0)[0][0]) - 1
    alpha_coerc = float(-phi_asc[k_coerc] / (phi_asc[k_coerc + 1] - phi_asc[k_coerc]))
    i_coercive = float(i_asc[k_coerc] + alpha_coerc * (i_asc[k_coerc + 1] - i_asc[k_coerc]))

    oint_major = float(
        np.sum(ibar_bh[idx_maj_start:idx_maj_end] * np.diff(phi_bh[idx_maj_start : idx_maj_end + 1]))
    )
    dq_hyst_major = float(rp_bh.Q_hyst[idx_maj_end] - rp_bh.Q_hyst[idx_maj_start])

    min_closure_err = max(
        abs(float(i_bh[idx_min_end] - i_bh[idx_min_start])),
        float(np.max(np.abs(z_bh[idx_min_end] - z_bh[idx_min_start]))),
    )
    oint_minor = float(
        np.sum(ibar_bh[idx_min_start:idx_min_end] * np.diff(phi_bh[idx_min_start : idx_min_end + 1]))
    )
    dq_hyst_minor = float(rp_bh.Q_hyst[idx_min_end] - rp_bh.Q_hyst[idx_min_start])

    assert (
        rp_bh.emerged_within_tol
        and rp_bh.max_abs_energy_error < 1e-15
        and phi_remanent > 15.0e-6
        and i_coercive > 0.15
        and maj_closure_err < 1e-13
        and min_closure_err < 1e-13
        and abs(oint_major - dq_hyst_major) < 1e-15
        and dq_hyst_minor > 0.0
        and abs(oint_minor - dq_hyst_minor) < 1e-15
        and tr_bh.max_newton_residual < 1e-13
    )
    print(
        f"[PASS] Test 14 (4-Domain Barkhausen Core Major & Minor Hysteresis Loops): "
        f"I_c={i_coercive:.4f} A, Phi_r={phi_remanent*1e6:.3f} uWb, "
        f"Major oint i dPhi={oint_major*1e6:.6f} uJ == dQ_hyst {dq_hyst_major*1e6:.6f} uJ "
        f"(diff={abs(oint_major - dq_hyst_major):.2e} J), "
        f"Minor oint i dPhi={oint_minor*1e6:.6f} uJ == dQ_hyst {dq_hyst_minor*1e6:.6f} uJ, "
        f"max |dE|={rp_bh.max_abs_energy_error:.3e} J, max Newton res={tr_bh.max_newton_residual:.2e}"
    )

    # 15. Zero-Resistance (R = 0 Superconducting Wire!) LC Ring-Down into Hysteretic Ferromagnetic Core
    ckt_ring = AxiomaticCircuit()
    ckt_ring.add_capacitor("C_sc_tank", 1, 0, capacitance=10.0e-6, v0=2.0)  # E_0 = 20.0 uJ
    lh_ring = ckt_ring.add_tanh_hysteretic_inductor(
        "L_barkhausen_ring",
        1,
        0,
        l_inf=5.0e-6,
        phi_an=3.0e-6,
        i_sat=0.30,
        l_p=[45.0e-6, 35.0e-6, 25.0e-6, 18.0e-6],
        i_c=[0.08, 0.16, 0.26, 0.38],
        i0=0.0,
    )
    tr_ring = DiscreteGradientMNASolver(ckt_ring).simulate(t_end=800e-6, num_steps=2000)
    rp_ring = EmergentConservationObserver.observe(ckt_ring, tr_ring)

    i_ring = tr_ring.i_L_hyst[:, 0]
    min_ic = min(lh_ring.i_c)
    i_ring_peak_init = float(np.max(np.abs(i_ring[:400])))
    tail_idx = int(0.50 * i_ring.size)
    i_ring_tail_max = float(np.max(np.abs(i_ring[tail_idx:])))
    q_hyst_tail_drift = float(rp_ring.Q_hyst[-1] - rp_ring.Q_hyst[tail_idx])

    assert (
        rp_ring.emerged_within_tol
        and rp_ring.max_abs_energy_error < 1e-16
        and rp_ring.Q_joule[-1] == 0.0
        and rp_ring.Q_diode[-1] == 0.0
        and rp_ring.Q_hyst[-1] > 15.0e-6
        and i_ring_peak_init > 5.0 * min_ic
        and i_ring_tail_max < min_ic
        and i_ring_tail_max > 0.50 * min_ic
        and q_hyst_tail_drift == 0.0
        and tr_ring.max_newton_residual < 1e-13
    )
    print(
        f"[PASS] Test 15 (Zero-Resistance R=0 LC Barkhausen Ring-Down & Deadband Trapping): "
        f"I_init_peak={i_ring_peak_init:.4f} A -> trapped I_tail_max={i_ring_tail_max:.6f} A < min(I_c)={min_ic:.4f} A, "
        f"Q_hyst={rp_ring.Q_hyst[-1]*1e6:.6f} uJ (Q_joule=0, tail dQ_hyst={q_hyst_tail_drift:.1e} J), "
        f"trapped E_LC+E_pin={(rp_ring.E_C[-1]+rp_ring.E_L[-1])*1e6:.6f} uJ, "
        f"max |dE|={rp_ring.max_abs_energy_error:.3e} J, max Newton res={tr_ring.max_newton_residual:.2e}"
    )

    # Turn-5 Subsystem Analytical Jacobian & Passivity Audit
    j_exc_err, j_mos_err, j_mem_err, dg_mem_err = verify_turn5_subsystem_jacobians()
    print(
        f"[PASS] Turn-5 Jacobian & Memristive Discrete-Gradient Audit: "
        f"max |J_exc - FD|={j_exc_err:.3e}, max |J_mos_3x3 - FD|={j_mos_err:.3e}, "
        f"max rel |M(q) - dPhi_M/dq|={j_mem_err:.3e}, max |dPhi_M - R_bar dq|={dg_mem_err:.3e}"
    )

    # 16. Lossless R=0 50-Ohm Coaxial Transmission Line Two-Capacitor Step-Wave Reflection
    ckt_tl = AxiomaticCircuit()
    v0_tl = 5.0
    c_port_tl = 50.0e-9  # Z0 * C = 2.5 us >> transit_delay (~10.01 ns), E_0 = 625 nJ
    ckt_tl.add_capacitor("C_launch", 1, 0, capacitance=c_port_tl, v0=v0_tl)
    ckt_tl.add_capacitor("C_load", 2, 0, capacitance=c_port_tl, v0=0.0)
    a_coax = 1.0e-3
    eps_r_coax = 2.25
    # Exact 50.0 Ohm PTFE coaxial geometry: ln(b/a) = 2*pi*50*sqrt(eps_r) / sqrt(MU_0 / EPS_0)
    b_coax = a_coax * math.exp(2.0 * math.pi * 50.0 * math.sqrt(eps_r_coax) / math.sqrt(MU_0 / EPS_0))
    tl_coax = ckt_tl.add_coaxial_transmission_line(
        "Coax_50Ohm",
        u_in=1,
        v_in=0,
        u_out=2,
        v_out=0,
        length_m=2.0,
        inner_radius_m=a_coax,
        outer_radius_m=b_coax,
        eps_r=eps_r_coax,
        r_per_m=0.0,
        g_per_m=0.0,
        num_cells=64,
    )
    tau_tl = tl_coax.transit_delay
    tr_tl = ImplicitMidpointMNASolver(ckt_tl).simulate(t_end=2.4 * tau_tl, num_steps=2400)
    rp_tl = EmergentConservationObserver.observe(ckt_tl, tr_tl)

    i_in_tl = tl_coax.input_current(tr_tl)
    i_out_tl = tl_coax.output_current(tr_tl)
    i_expected_step = v0_tl / tl_coax.z0  # 5.0 V / 50.0 Ohm = 0.100000 A
    # Sample mid-flight plateau t in [0.40 tau_d, 0.80 tau_d] before reflection from C_load returns
    mask_plateau = (tr_tl.t >= 0.40 * tau_tl) & (tr_tl.t <= 0.80 * tau_tl)
    i_plateau_mean = float(np.mean(i_in_tl[mask_plateau]))
    # Relativistic causality: output current prior to 0.70 * tau_d is negligible
    mask_causal = tr_tl.t <= 0.70 * tau_tl
    i_out_pre_arrival = float(np.max(np.abs(i_out_tl[mask_causal])))
    # After wave hits uncharged C_load (transient short Gamma_L ~ -1), current doubles to ~2 * V0 / Z0
    mask_refl = (tr_tl.t >= 1.25 * tau_tl) & (tr_tl.t <= 1.75 * tau_tl)
    i_out_doubled_mean = float(np.mean(i_out_tl[mask_refl]))
    e_tl_peak = float(np.max(rp_tl.E_transmission_line))

    assert (
        rp_tl.emerged_within_tol
        and rp_tl.max_abs_energy_error < 1e-16
        and rp_tl.Q_joule[-1] == 0.0
        and abs(tl_coax.z0 - 50.0) < 1e-12
        and abs(i_plateau_mean - i_expected_step) / i_expected_step < 0.01
        and i_out_pre_arrival < 5e-4 * i_expected_step
        and abs(i_out_doubled_mean - 2.0 * i_expected_step) / (2.0 * i_expected_step) < 0.015
        and e_tl_peak > 0.0
    )
    print(
        f"[PASS] Test 16 (Lossless R=0 {tl_coax.z0:.2f}-Ohm Coax Transmission Line Two-Cap Step-Wave): "
        f"v_wave={tl_coax.v_wave/1e8:.4f}e8 m/s, tau_d={tau_tl*1e9:.3f} ns, "
        f"I_in(0^+)={i_plateau_mean:.5f} A (~V0/Z0={i_expected_step:.5f} A), "
        f"I_out(refl)={i_out_doubled_mean:.5f} A (~2V0/Z0={2.0*i_expected_step:.5f} A), "
        f"E_wave_peak={e_tl_peak*1e9:.3f} nJ, max |dE|={rp_tl.max_abs_energy_error:.3e} J"
    )

    # 17. Bertotti Core-Loss Triad (Q_hyst ~ f^0, Q_exc ~ f^0.5, Q_eddy ~ f^1 per cycle & |dE| < 1e-16 J)
    g_eddy_lam = HystereticInductor.foucault_conductance(
        sigma=2.0e6,        # Silicon-iron lamination conductivity [S/m]
        thickness_m=0.50e-3,
        area_m2=4.0e-4,
        n_turns=12.0,
        length_m=0.05,
    )
    phi_m_triad = 40.0e-6
    triad_metrics = {}
    for f_hz in (1000.0, 4000.0):
        T_tr = 1.0 / f_hz
        om_tr = 2.0 * math.pi * f_hz
        ckt_bt = AxiomaticCircuit()
        ckt_bt.add_voltage_source("Vs_triad", 1, 0, lambda t, om=om_tr: phi_m_triad * om * math.cos(om * t))
        ckt_bt.add_langevin_hysteretic_inductor(
            "L_bertotti_core",
            1,
            0,
            l_inf=18.0e-6,
            phi_an=8.0e-6,
            i_sat=0.25,
            l_p=[22.0e-6, 18.0e-6, 14.0e-6],
            i_c=[0.06, 0.14, 0.25],
            i0=0.0,
            g_eddy=g_eddy_lam,
            g_exc=1.5e-3,
            v_exc_ref=0.005,
        )
        # Simulate 1.25 periods (1000 steps => 800 steps per cycle, exact quarter-period indices 200..1000)
        tr_bt = DiscreteGradientMNASolver(ckt_bt).simulate(t_end=1.25 * T_tr, num_steps=1000)
        rp_bt = EmergentConservationObserver.observe(ckt_bt, tr_bt)
        assert rp_bt.emerged_within_tol and rp_bt.max_abs_energy_error < 1e-16
        triad_metrics[f_hz] = (
            float(rp_bt.Q_hyst[1000] - rp_bt.Q_hyst[200]),
            float(rp_bt.Q_excess[1000] - rp_bt.Q_excess[200]),
            float(rp_bt.Q_eddy_foucault[1000] - rp_bt.Q_eddy_foucault[200]),
            float(rp_bt.Q_eddy[1000] - rp_bt.Q_eddy[200]),
            rp_bt.max_abs_energy_error,
        )

    qh_1k, qx_1k, qe_1k, qtot_eddy_1k, de_1k = triad_metrics[1000.0]
    qh_4k, qx_4k, qe_4k, qtot_eddy_4k, de_4k = triad_metrics[4000.0]
    ratio_hyst = qh_4k / qh_1k      # Theoretical rate-independent f^0: 1.000
    ratio_exc = qx_4k / qx_1k       # Theoretical Bertotti (4x)^0.5:    2.000
    ratio_eddy = qe_4k / qe_1k      # Theoretical Foucault (4x)^1.0:    4.000
    max_de_bt = max(de_1k, de_4k)

    assert (
        abs(qtot_eddy_1k - (qx_1k + qe_1k)) < 1e-18
        and abs(qtot_eddy_4k - (qx_4k + qe_4k)) < 1e-18
        and abs(ratio_hyst - 1.0) < 1e-3
        and abs(ratio_exc - 2.0) < 0.03
        and abs(ratio_eddy - 4.0) < 1e-3
        and max_de_bt < 1e-16
    )
    print(
        f"[PASS] Test 17 (Bertotti Core-Loss Triad 4x Frequency Scaling, G_foucault={g_eddy_lam*1e3:.4f} mS): "
        f"W_hyst ratio={ratio_hyst:.4f} (f^0=1.00), W_exc ratio={ratio_exc:.4f} (f^0.5=2.00), "
        f"W_eddy ratio={ratio_eddy:.4f} (f^1=4.00), max |dE|={max_de_bt:.3e} J"
    )

    # 18. Autonomous Cross-Coupled MOSFET + Saturating-Transformer Royer Power Oscillator
    #     Pure constant DC supply rail V_DD = 5.0 V (ZERO AC sources, ZERO time-varying switches!)
    ckt_roy = AxiomaticCircuit()
    v_dd_roy = 5.0
    ckt_roy.add_voltage_source("V_dd_dc", 1, 0, lambda t: v_dd_roy)
    ckt_roy.add_resistor("R_supply", 1, 2, 0.5)
    ckt_roy.add_capacitor("C_supply", 2, 0, capacitance=2.0e-6, v0=v_dd_roy)

    # 4-winding center-tapped saturating transformer:
    #   W1 (node 2 -> 3, N=+10): Primary half 1 feeding M1 drain (node 3)
    #   W2 (node 4 -> 2, N=+10): Primary half 2 feeding M2 drain (node 4)
    #   W3 (node 5 -> 7, N=+6):  Regenerative positive-feedback gate winding for M1 gate (node 5)
    #   W4 (node 7 -> 6, N=+6):  Regenerative antiphase gate winding for M2 gate (node 6)
    tx_roy = ckt_roy.add_tanh_transformer(
        "TX_Royer",
        windings=[
            (2, 3, 10.0, 2.0e-6, 0.0),
            (4, 2, 10.0, 2.0e-6, 0.0),
            (5, 7, 6.0, 0.8e-6, 0.0),
            (7, 6, 6.0, 0.8e-6, 0.0),
        ],
        p_inf=10.0e-9,
        phi_sat=5.0e-6,
        f_sat=0.35,
        g_eddy=1.0e-4,
    )
    # DC gate bias divider at node 7 (~2.27 V > V_th=1.2 V) placing cross-coupled pair in active loop gain > 1
    ckt_roy.add_resistor("R_bias_hi", 2, 7, 240.0)
    ckt_roy.add_resistor("R_bias_lo", 7, 0, 200.0)
    v_bias0 = v_dd_roy * (200.0 / 440.0)
    ckt_roy.add_capacitor("C_bias", 7, 0, capacitance=0.5e-6, v0=v_bias0)

    # Cross-coupled N-channel SurfacePotentialMOSFETs with realistic 2.8% manufacturing kp tolerance
    # (even with 100% symmetric capacitor voltages and zero initial winding currents!)
    ckt_roy.add_mosfet("M1_royer", gate=5, drain=3, source=0, kp=0.35, v_th=1.2, v_soft=0.08)
    ckt_roy.add_mosfet("M2_royer", gate=6, drain=4, source=0, kp=0.34, v_th=1.2, v_soft=0.08)

    ckt_roy.add_capacitor("C_gs1", 5, 0, capacitance=1.0e-9, v0=v_bias0)
    ckt_roy.add_capacitor("C_gs2", 6, 0, capacitance=1.0e-9, v0=v_bias0)
    ckt_roy.add_capacitor("C_ds1", 3, 0, capacitance=2.0e-9, v0=v_dd_roy)
    ckt_roy.add_capacitor("C_ds2", 4, 0, capacitance=2.0e-9, v0=v_dd_roy)
    ckt_roy.add_resistor("R_load_pp", 3, 4, 120.0)

    tr_roy = DiscreteGradientMNASolver(ckt_roy).simulate(t_end=150e-6, num_steps=2250)
    rp_roy = EmergentConservationObserver.observe(ckt_roy, tr_roy)

    nmap_roy = ckt_roy.node_index_map()
    v_d1 = tr_roy.e[:, nmap_roy[3]]
    v_d2 = tr_roy.e[:, nmap_roy[4]]
    v_diff_pp = v_d2 - v_d1
    mmf_roy = tr_roy.i_tx @ tx_roy.turns_vec

    # Count push-pull polarity reversals across +/-3.0 V hysteresis band
    state_sign = 0
    half_cycle_flips = 0
    for val in v_diff_pp:
        if val >= 3.0 and state_sign <= 0:
            if state_sign != 0:
                half_cycle_flips += 1
            state_sign = 1
        elif val <= -3.0 and state_sign >= 0:
            if state_sign != 0:
                half_cycle_flips += 1
            state_sign = -1

    steady_idx = int(0.25 * v_diff_pp.size)
    v_pp_swing = float(np.max(v_diff_pp[steady_idx:]) - np.min(v_diff_pp[steady_idx:]))
    mmf_pos_max = float(np.max(mmf_roy[steady_idx:]))
    mmf_neg_min = float(np.min(mmf_roy[steady_idx:]))

    assert (
        rp_roy.emerged_within_tol
        and rp_roy.max_abs_energy_error < 1e-15
        and half_cycle_flips >= 6
        and v_pp_swing > 4.0 * v_dd_roy
        and mmf_pos_max > 5.0 * tx_roy.f_sat
        and mmf_neg_min < -5.0 * tx_roy.f_sat
        and rp_roy.Q_mosfet[-1] > 0.0
        and tr_roy.max_newton_residual < 1e-12
    )
    print(
        f"[PASS] Test 18 (Autonomous Cross-Coupled MOSFET + Saturating-Core Royer Oscillator, DC-only): "
        f"commutations={half_cycle_flips}, V_pp_swing={v_pp_swing:.3f} V, "
        f"MMF_swing=[{mmf_neg_min/tx_roy.f_sat:.1f}x, +{mmf_pos_max/tx_roy.f_sat:.1f}x] F_sat, "
        f"Q_mosfet={rp_roy.Q_mosfet[-1]*1e6:.3f} uJ, max |dE|={rp_roy.max_abs_energy_error:.3e} J, "
        f"max Newton res={tr_roy.max_newton_residual:.2e}"
    )

    # 19. Chua-Strukov Ion-Drift Memristor Pinched (0, 0) I-V Hysteresis Lissajous & Frequency Lobe Collapse
    v_amp_mem = 2.0
    mem_areas = {}
    mem_r_ratios = {}
    mem_pinch_errs = {}
    max_de_mem = 0.0

    for f_mem in (1.0e3, 6.0e3, 40.0e3):
        T_m = 1.0 / f_mem
        om_m = 2.0 * math.pi * f_mem
        ckt_m = AxiomaticCircuit()
        # Cosine voltage drive sweeps flux integral Phi_M(t) ~ (V0/omega)*sin(omega*t) symmetrically across +/-q_max!
        ckt_m.add_voltage_source("Vs_mem", 1, 0, lambda t, om=om_m: v_amp_mem * math.cos(om * t))
        ckt_m.add_resistor("R_lim", 1, 2, 100.0)
        # Fast TiO2-x nanoscale ion-drift cell (r_on=100 Ohm, r_off=16 kOhm, q_sat=50 nC, q0=0)
        mem_dev = ckt_m.add_memristor("M_tio2", 2, 0, r_on=100.0, r_off=16000.0, q_sat=5.0e-8, q0=0.0)

        # Simulate 2 full cycles (1600 steps => 800 steps/cycle):
        #   t in [0.75 T, 1.25 T] (steps 600..1000) traces closed Quadrant-I lobe (0,0) -> (+V,+I) -> (0,0)
        #   t in [1.25 T, 1.75 T] (steps 1000..1400) traces closed Quadrant-III lobe (0,0) -> (-V,-I) -> (0,0)
        tr_m = DiscreteGradientMNASolver(ckt_m).simulate(t_end=2.0 * T_m, num_steps=1600)
        rp_m = EmergentConservationObserver.observe(ckt_m, tr_m)
        assert rp_m.emerged_within_tol and rp_m.max_abs_energy_error < 1e-17 and rp_m.Q_memristor[-1] > 0.0
        max_de_mem = max(max_de_mem, rp_m.max_abs_energy_error)

        vm = tr_m.v_mem_mid[:, 0]
        im = tr_m.i_mem_mid[:, 0]
        rm = tr_m.r_mem[600:1401, 0]
        qm = tr_m.q_mem[:, 0]
        mem_r_ratios[f_mem] = float(np.max(rm) / np.min(rm))

        v_q1, i_q1 = vm[600:1000], im[600:1000]
        v_q3, i_q3 = vm[1000:1400], im[1000:1400]
        area_q1 = 0.5 * abs(float(np.sum(v_q1[:-1] * i_q1[1:] - v_q1[1:] * i_q1[:-1])))
        area_q3 = 0.5 * abs(float(np.sum(v_q3[:-1] * i_q3[1:] - v_q3[1:] * i_q3[:-1])))
        mem_areas[f_mem] = area_q1 + area_q3

        # Pinched (0, 0) invariant: at every stage k, v_bar_k == R_bar_M(q_k, q_{k+1}) * i_bar_k identically
        r_bars = np.array(
            [mem_dev.r_bar_fn(float(qm[k]), float(qm[k + 1])) for k in range(600, 1400)],
            dtype=np.float64,
        )
        mem_pinch_errs[f_mem] = float(np.max(np.abs(im[600:1400] - vm[600:1400] / r_bars)))

    a_low, a_mid, a_hi = mem_areas[1.0e3], mem_areas[6.0e3], mem_areas[40.0e3]
    assert (
        a_low > 5.0 * a_mid
        and a_mid > 5.0 * a_hi
        and mem_r_ratios[1.0e3] > 80.0
        and mem_r_ratios[40.0e3] < 1.15
        and max(mem_pinch_errs.values()) < 1e-15
        and max_de_mem < 1e-17
    )
    print(
        f"[PASS] Test 19 (Chua-Strukov Ion-Drift Memristor Pinched (0,0) Lissajous & Lobe Collapse): "
        f"R_max/R_min(1kHz)={mem_r_ratios[1.0e3]:.1f}x -> (6kHz)={mem_r_ratios[6.0e3]:.2f}x -> (40kHz)={mem_r_ratios[40.0e3]:.3f}x, "
        f"LobeArea: {a_low*1e3:.4f} -> {a_mid*1e3:.4f} -> {a_hi*1e3:.4f} mW, "
        f"pinch err={max(mem_pinch_errs.values()):.2e} A, max |dE|={max_de_mem:.3e} J"
    )

    # Turn-6 Electro-Thermal, Magnetocaloric & Logarithmic-Mean Second-Law Jacobian Audit
    j_tln_err, j_tr_err, j_cl_err, dg_cl_err = verify_turn6_subsystem_jacobians()
    print(
        f"[PASS] Turn-6 Electro-Thermal & Magnetocaloric Jacobian Audit: "
        f"max |dT_ln - FD|={j_tln_err:.3e}, max rel |J_thermo_R - FD|={j_tr_err:.3e}, "
        f"max rel |J_curie_3x3 - FD|={j_cl_err:.3e}, max |i_bar dPhi + Q_mc - dU_L|={dg_cl_err:.3e} J"
    )

    # 20. Electro-Thermal NTC Inrush + PTC Self-Heating Current Limiter & Emergent Clausius Second Law
    ckt_et = AxiomaticCircuit()
    v_bus_et = 6.0
    ckt_et.add_voltage_source("V_bus_et", 1, 0, lambda t: v_bus_et)
    # Leg A: NTC semiconductor inrush current limiter charging C_load + R_load
    ntc_lim = ckt_et.add_ntc_thermo_resistor(
        "NTC_inrush",
        1,
        2,
        r_ref=45.0,
        b_kelvin=3500.0,
        c_th=6.0e-6,
        g_th=1.2e-3,
        t_ref=300.0,
        t_amb=300.0,
        t0=300.0,
        r_inf=0.5,
    )
    ckt_et.add_capacitor("C_ntc_load", 2, 0, capacitance=4.0e-6, v0=0.0)
    ckt_et.add_resistor("R_ntc_load", 2, 0, 10.0)

    # Leg B: Polymeric/ceramic PTC resettable overcurrent limiter protecting low-impedance fault load
    ptc_lim = ckt_et.add_ptc_thermo_resistor(
        "PTC_fault_lim",
        1,
        3,
        r_ref=3.0,
        alpha_tcr=0.025,
        c_th=6.0e-6,
        g_th=1.5e-3,
        t_ref=300.0,
        t_amb=300.0,
        t0=300.0,
        r_jump=75.0,
        t_knee=345.0,
        dt_knee=7.0,
    )
    ckt_et.add_resistor("R_fault_load", 3, 0, 2.0)

    tr_et = DiscreteGradientMNASolver(ckt_et).simulate(t_end=6.0e-3, num_steps=1500)
    rp_et = EmergentConservationObserver.observe(ckt_et, tr_et)

    r_ntc_0 = float(tr_et.r_thermo_res[0, 0])
    r_ntc_end = float(tr_et.r_thermo_res[-1, 0])
    t_ntc_end = float(tr_et.t_thermo_res[-1, 0])
    r_ptc_0 = float(tr_et.r_thermo_res[0, 1])
    r_ptc_end = float(tr_et.r_thermo_res[-1, 1])
    t_ptc_end = float(tr_et.t_thermo_res[-1, 1])
    i_ptc_init = float(tr_et.i_thermo_res_mid[0, 1])
    i_ptc_end = float(tr_et.i_thermo_res_mid[-1, 1])
    min_ds_et = float(np.min(rp_et.dS_clausius_step))
    s_final_et = float(rp_et.S_clausius[-1])
    # Also verify no double-counting: Q_electrothermal_gen == U_thermal + Q_ambient_sink - U_thermal[0]
    et_first_law_split_err = float(
        np.max(
            np.abs(
                rp_et.Q_electrothermal_gen
                - ((rp_et.U_thermal - rp_et.U_thermal[0]) + rp_et.Q_ambient_sink)
            )
        )
    )
    assert (
        rp_et.emerged_within_tol
        and rp_et.max_abs_energy_error < 1e-16
        and et_first_law_split_err < 1e-16
        and r_ntc_end < 0.15 * r_ntc_0
        and r_ptc_end > 12.0 * r_ptc_0
        and i_ptc_end < 0.12 * i_ptc_init
        and min_ds_et > 0.0
        and s_final_et > 0.0
        and tr_et.max_newton_residual < 1e-13
    )
    print(
        f"[PASS] Test 20 (Electro-Thermal NTC Inrush + PTC Current-Limiter & Clausius Second Law): "
        f"R_NTC: {r_ntc_0:.1f}->{r_ntc_end:.2f} Ohm (T={t_ntc_end:.1f} K), "
        f"R_PTC: {r_ptc_0:.2f}->{r_ptc_end:.1f} Ohm (I_PTC: {i_ptc_init:.3f}->{i_ptc_end:.4f} A, T={t_ptc_end:.1f} K), "
        f"min(dS_step)={min_ds_et:.3e} J/K > 0, S_clausius={s_final_et*1e6:.3f} uJ/K, "
        f"max |dE|={rp_et.max_abs_energy_error:.3e} J"
    )

    # 21. Curie-Weiss Magnetothermal Core Demagnetization & Magnetocaloric Surge under AC Drive
    ckt_cw = AxiomaticCircuit()
    f_cw = 25.0e3
    T_cw = 1.0 / f_cw
    om_cw = 2.0 * math.pi * f_cw
    v_ac_cw = 3.5  # Peak AC flux V0/omega ~ 22.28 uWb < cold Phi_sat0 = 48 uWb!
    ckt_cw.add_voltage_source("Vs_curie_ac", 1, 0, lambda t: v_ac_cw * math.cos(om_cw * t))
    ckt_cw.add_resistor("R_winding_cw", 1, 2, 0.35)
    cl_core = ckt_cw.add_curie_thermo_inductor(
        "L_curie_core",
        2,
        0,
        l_inf=4.0e-6,
        phi_sat0=48.0e-6,
        i_sat=0.60,
        t_curie=345.0,
        dt_curie=9.0,
        c_th=2.2e-6,
        g_th=1.8e-3,
        t_amb=300.0,
        i0=0.0,
        t0=300.0,
        g_eddy=0.085,
        theta_min=1.0e-3,
    )
    # Simulate 12 AC periods (480 us, 1920 steps => 160 steps/cycle)
    tr_cw = DiscreteGradientMNASolver(ckt_cw).simulate(t_end=12.0 * T_cw, num_steps=1920)
    rp_cw = EmergentConservationObserver.observe(ckt_cw, tr_cw)

    i_cw = tr_cw.i_L_curie[:, 0]
    t_cw_hist = tr_cw.t_L_curie[:, 0]
    th_cw_hist = tr_cw.theta_L_curie[:, 0]
    l_diff_cold = cl_core.dphi_di_fn(0.0, float(t_cw_hist[0]))
    l_diff_hot = cl_core.dphi_di_fn(0.0, float(t_cw_hist[-1]))
    l_collapse_ratio = l_diff_cold / l_diff_hot
    theta_collapse_ratio = float(th_cw_hist[0] / th_cw_hist[-1])
    i_peak_cycle1 = float(np.max(np.abs(i_cw[:160])))
    i_peak_final = float(np.max(np.abs(i_cw[-320:])))
    i_surge_ratio = i_peak_final / i_peak_cycle1
    q_mc_peak = float(np.max(np.abs(rp_cw.Q_magnetocaloric)))

    assert (
        rp_cw.emerged_within_tol
        and rp_cw.max_abs_energy_error < 1e-16
        and float(t_cw_hist[-1]) > cl_core.t_curie + 20.0
        and l_collapse_ratio > 4.0
        and theta_collapse_ratio > 4.0
        and i_surge_ratio > 4.0
        and q_mc_peak > 0.0
        and float(np.min(rp_cw.dS_clausius_step)) > 0.0
        and tr_cw.max_newton_residual < 1e-12
    )
    print(
        f"[PASS] Test 21 (Curie-Weiss Magnetothermal Core Demagnetization under AC Drive): "
        f"T: {t_cw_hist[0]:.1f}->{t_cw_hist[-1]:.1f} K (T_C={cl_core.t_curie:.1f} K), "
        f"L_diff(0): {l_diff_cold*1e6:.2f}->{l_diff_hot*1e6:.2f} uH ({l_collapse_ratio:.1f}x collapse!), "
        f"I_peak: {i_peak_cycle1:.3f}->{i_peak_final:.3f} A ({i_surge_ratio:.1f}x surge!), "
        f"max |Q_mc|={q_mc_peak*1e6:.3f} uJ, max |dE|={rp_cw.max_abs_energy_error:.3e} J"
    )

    # 22. Lossless R_s=0 2D Maxwell Yee Plane Two-Capacitor Radial Wave & Silver-Muller Radiation Damping
    ckt_p2d = AxiomaticCircuit()
    c_ext_2d = 150.0e-12
    v0_2d = 10.0
    # C1(10 V) at differential port P1 (nodes 1, 2) and C2(0 V) at differential port P2 (nodes 3, 4),
    # with single-point reference ground 0 at P1 bottom pin so no unphysical zero-inductance bypass shorts the return plane!
    ckt_p2d.add_capacitor("C1_2d", 1, 0, capacitance=c_ext_2d, v0=v0_2d)
    ckt_p2d.add_capacitor("C2_2d", 3, 4, capacitance=c_ext_2d, v0=0.0)
    plane_2d = ckt_p2d.add_maxwell_plane_2d(
        "YeePlane_8x8",
        length_x=0.08,
        length_y=0.08,
        plate_gap_d=1.0e-3,
        eps_r=4.0,
        r_sheet=0.0,
        nx=8,
        ny=8,
        ports=[
            ("P1_launch", 1, 1, 1, 0),
            ("P2_recv", 6, 6, 3, 4),
        ],
        radiating_edges=True,
        ac_coupled_radiation=True,
        aperture_cap_ratio=4.0,
    )
    v_wave_expected = C_LIGHT / math.sqrt(4.0)
    lc_sq_expected = MU_0 * EPS_0 * 4.0
    tr_p2d = ImplicitMidpointMNASolver(ckt_p2d).simulate(t_end=150.0e-9, num_steps=1800)
    rp_p2d = EmergentConservationObserver.observe(ckt_p2d, tr_p2d)

    vc1_end = float(tr_p2d.v_C[-1, 0])
    vc2_end = float(tr_p2d.v_C[-1, 1])
    q_total_2d = np.sum(tr_p2d.q_C, axis=1)
    q_drift_2d = float(np.max(np.abs(q_total_2d - q_total_2d[0])))
    tau_2d_p12 = plane_2d.causal_delay("P1_launch", "P2_recv")
    mask_pre_2d = tr_p2d.t <= 0.40 * tau_2d_p12
    vc2_pre = float(np.max(np.abs(tr_p2d.v_C[mask_pre_2d, 1])))
    bregman_2d = float(rp_p2d.E_C[0] - rp_p2d.E_C[-1])

    assert (
        rp_p2d.emerged_within_tol
        and rp_p2d.max_abs_energy_error < 1e-16
        and abs(plane_2d.v_wave - v_wave_expected) / v_wave_expected < 1e-15
        and abs(plane_2d.l_sq * plane_2d.c_sq - lc_sq_expected) / lc_sq_expected < 1e-15
        and rp_p2d.Q_joule[-1] == 0.0
        and rp_p2d.Q_rad2d[-1] > 5.0e-9
        and abs(rp_p2d.Q_rad2d[-1] - bregman_2d) < 1e-12
        and vc1_end > 1.5
        and abs(vc1_end - vc2_end) < 1.0e-3
        and q_drift_2d < 1e-20
        and vc2_pre < 1.0e-4
    )
    print(
        f"[PASS] Test 22 (Lossless R_s=0 8x8 2D Maxwell-Yee Plane Two-Cap Radial Wave & Radiation): "
        f"v_wave={plane_2d.v_wave/1e8:.4f}e8 m/s (c_0/sqrt(eps_r)), "
        f"V_C1={vc1_end:.5f} V == V_C2={vc2_end:.5f} V (|dV|={abs(vc1_end-vc2_end):.2e} V), "
        f"Q_rad2d={rp_p2d.Q_rad2d[-1]*1e9:.4f} nJ == Bregman gap (Q_joule={rp_p2d.Q_joule[-1]:.1f} J), "
        f"charge drift={q_drift_2d:.2e} C, max |dE|={rp_p2d.max_abs_energy_error:.3e} J"
    )

    # 23. High-Speed MOSFET Switching Return-Path Ground-Bounce on 2D PCB Yee Cavity Plane
    ckt_gb = AxiomaticCircuit()
    v_dd_pcb = 3.3
    # VRM DC power rail anchored at corner (0, 0) with single-point chassis ground datum 0
    ckt_gb.add_voltage_source("V_vrm_dc", 1, 0, lambda t: v_dd_pcb)
    ckt_gb.add_resistor("R_vrm", 1, 2, 0.10)
    ckt_gb.add_inductor("L_vrm_feed", 2, 3, inductance=5.0e-9, i0=0.0)
    ckt_gb.add_capacitor("C_vrm_bulk", 3, 0, capacitance=2.0e-9, v0=v_dd_pcb)

    pcb_plane = ckt_gb.add_maxwell_plane_2d(
        "PCB_Cavity_6x6",
        length_x=0.08,
        length_y=0.08,
        plate_gap_d=0.6e-3,
        eps_r=4.0,
        r_sheet=0.0,
        nx=6,
        ny=6,
        ports=[
            ("VRM", 0, 0, 3, 0),
            ("Aggressor", 1, 1, 10, 11),
            ("Victim", 5, 5, 20, 21),
        ],
        radiating_edges=True,
        v0=v_dd_pcb,
        ac_coupled_radiation=True,
        aperture_cap_ratio=2.0,
    )
    # Local IC package pad capacitances initialized at quiescent DC rail V_DD = 3.3 V
    ckt_gb.add_capacitor("C_aggr_pad", 10, 11, capacitance=10.0e-12, v0=v_dd_pcb)
    ckt_gb.add_capacitor("C_vic_pad", 20, 21, capacitance=5.0e-12, v0=v_dd_pcb)
    ckt_gb.add_resistor("R_victim_ic", 20, 21, 5.0e3)

    # Aggressor active MOSFET driver at cell (1, 1) referenced to local ground pad 11
    t_sw_on = 0.30e-9
    tau_edge = 0.04e-9
    tanh_off0 = math.tanh(-t_sw_on / tau_edge)
    ckt_gb.add_voltage_source(
        "V_gate_pulse",
        12,
        11,
        lambda t: 0.5 * v_dd_pcb * (math.tanh((t - t_sw_on) / tau_edge) - tanh_off0),
    )
    ckt_gb.add_resistor("R_gate_drv", 12, 13, 4.0)
    ckt_gb.add_capacitor("C_gate_in", 13, 11, capacitance=1.5e-12, v0=0.0)
    ckt_gb.add_mosfet("M_aggressor", gate=13, drain=14, source=11, kp=0.45, v_th=1.1, v_soft=0.06)
    ckt_gb.add_resistor("R_pull_load", 10, 14, 3.0)
    ckt_gb.add_capacitor("C_sw_node", 14, 11, capacitance=12.0e-12, v0=v_dd_pcb)

    tau_aggr_vic = pcb_plane.causal_delay("Aggressor", "Victim")
    tr_gb = DiscreteGradientMNASolver(ckt_gb).simulate(t_end=2.5e-9, num_steps=350)
    rp_gb = EmergentConservationObserver.observe(ckt_gb, tr_gb)

    v_vic_diff = pcb_plane.port_differential_voltage(tr_gb, ckt_gb, "Victim")
    v_vic_droop = np.abs(v_vic_diff - v_dd_pcb)
    v_gb_aggr = pcb_plane.port_ground_bounce(tr_gb, ckt_gb, "Aggressor")
    v_gb_vic = pcb_plane.port_ground_bounce(tr_gb, ckt_gb, "Victim")

    # Causality check: prior to t_sw_on + 0.45 * tau_aggr_vic, victim droop is < 1% of peak wave arrival
    mask_pre_gb = tr_gb.t <= (t_sw_on + 0.45 * tau_aggr_vic)
    vic_droop_pre = float(np.max(v_vic_droop[mask_pre_gb]))
    vic_droop_peak = float(np.max(v_vic_droop))
    gb_aggr_peak = float(np.max(np.abs(v_gb_aggr)))
    gb_vic_peak = float(np.max(np.abs(v_gb_vic)))
    idx_arrival = int(np.where(v_vic_droop >= 0.15 * vic_droop_peak)[0][0])
    t_arrival_measured = float(tr_gb.t[idx_arrival] - t_sw_on)

    assert (
        rp_gb.emerged_within_tol
        and rp_gb.max_abs_energy_error < 1e-16
        and vic_droop_pre < 0.01 * vic_droop_peak
        and vic_droop_peak > 30.0e-3
        and gb_aggr_peak > 60.0e-3
        and gb_vic_peak > 30.0e-3
        and t_arrival_measured >= 1.0 * tau_aggr_vic
        and rp_gb.Q_mosfet[-1] > 0.0
        and rp_gb.Q_rad2d[-1] > 0.0
        and tr_gb.max_newton_residual < 1e-12
    )
    print(
        f"[PASS] Test 23 (High-Speed MOSFET Switching Return-Path Ground-Bounce on 2D PCB Yee Plane): "
        f"tau_2D={tau_aggr_vic*1e12:.1f} ps (arrival={t_arrival_measured*1e12:.1f} ps, pre={vic_droop_pre*1e3:.3f} mV), "
        f"Aggr V_gnd_bounce={gb_aggr_peak*1e3:.1f} mV, Victim V_gnd_bounce={gb_vic_peak*1e3:.1f} mV, "
        f"Victim V_dd_droop={vic_droop_peak*1e3:.1f} mV, max |dE|={rp_gb.max_abs_energy_error:.3e} J"
    )

    # Turn-7 Quantum Superconducting (Josephson/SQUID) & Electromechanical (Lorentz/MEMS) Jacobian Audit
    j_sinc_err, j_jj_err, j_lvc_err, j_mems_err = verify_turn7_subsystem_jacobians()
    print(
        f"[PASS] Turn-7 Josephson, Lorentz & Electrostatic-MEMS Jacobian Audit: "
        f"max |dsinc - FD|={j_sinc_err:.3e}, max rel |J_JJ - FD|={j_jj_err:.3e}, "
        f"max rel |J_LVC - FD|={j_lvc_err:.3e}, max rel |J_MEMS - FD|={j_mems_err:.3e}"
    )

    # 24. Superconducting Lossless Two-Capacitor Josephson Quantum Phase-Slip & AC Josephson Metrology
    # Part A: Lossless (R=0, G_N=0) two-capacitor discharge across a superconducting Josephson tunnel junction
    ckt_jj2c = AxiomaticCircuit()
    c_jj_port = 2.0e-12
    v0_jj2c = 250.0e-6
    i_crit_24 = 10.0e-6
    ckt_jj2c.add_capacitor("C1_sc_jj", 1, 0, capacitance=c_jj_port, v0=v0_jj2c)
    ckt_jj2c.add_capacitor("C2_sc_jj", 2, 0, capacitance=c_jj_port, v0=0.0)
    ckt_jj2c.add_inductor("L_sc_lead", 1, 3, inductance=5.0e-12, i0=0.0)
    jj_slip = ckt_jj2c.add_josephson_junction(
        "JJ_bridge", 3, 2, i_crit=i_crit_24, c_j=50.0e-15, g_n=0.0, phi0_rad=0.0, v0=0.0
    )
    tr_jj2c = DiscreteGradientMNASolver(ckt_jj2c).simulate(t_end=120.0e-12, num_steps=2400)
    rp_jj2c = EmergentConservationObserver.observe(ckt_jj2c, tr_jj2c)
    phi_slip_max = float(np.max(np.abs(tr_jj2c.phi_jj[:, 0])))
    n_slips_2pi = phi_slip_max / (2.0 * math.pi)
    q_sc_tot = np.sum(tr_jj2c.q_C, axis=1)
    q_sc_drift = float(np.max(np.abs(q_sc_tot - q_sc_tot[0])))

    # Part B: AC Josephson voltage-to-frequency metrology under exact DC bias V_DC (f_J = (2e/h) * V_DC)
    ckt_acj = AxiomaticCircuit()
    v_dc_metro = 100.0e-6
    f_j_exact = (2.0 * E_CHARGE / H_PLANCK) * v_dc_metro  # ~48.35978484 GHz
    T_j_exact = 1.0 / f_j_exact
    ckt_acj.add_voltage_source("V_dc_josephson", 1, 0, lambda t: v_dc_metro)
    ckt_acj.add_josephson_junction(
        "JJ_metrology", 1, 0, i_crit=i_crit_24, c_j=0.0, g_n=0.0, phi0_rad=0.0, v0=v_dc_metro
    )
    tr_acj = DiscreteGradientMNASolver(ckt_acj).simulate(t_end=20.0 * T_j_exact, num_steps=2000)
    rp_acj = EmergentConservationObserver.observe(ckt_acj, tr_acj)
    t_mid_acj = 0.5 * (tr_acj.t[:-1] + tr_acj.t[1:])
    isc_acj = tr_acj.i_jj_sc_mid[:, 0]
    rising_zeros: List[float] = []
    for k_z in range(isc_acj.size - 1):
        if isc_acj[k_z] < 0.0 and isc_acj[k_z + 1] >= 0.0:
            frac = float(-isc_acj[k_z] / (isc_acj[k_z + 1] - isc_acj[k_z]))
            rising_zeros.append(float(t_mid_acj[k_z] + frac * (t_mid_acj[k_z + 1] - t_mid_acj[k_z])))
    periods_meas = np.diff(np.array(rising_zeros, dtype=np.float64))
    f_j_meas = 1.0 / float(np.mean(periods_meas))
    f_j_rel_err = abs(f_j_meas - f_j_exact) / f_j_exact
    max_de_24 = max(rp_jj2c.max_abs_energy_error, rp_acj.max_abs_energy_error)

    assert (
        rp_jj2c.emerged_within_tol
        and rp_acj.emerged_within_tol
        and max_de_24 < 1e-17
        and rp_jj2c.Q_joule[-1] == 0.0
        and rp_jj2c.Q_josephson_qp[-1] == 0.0
        and n_slips_2pi >= 5.0
        and q_sc_drift < 1e-27
        and len(rising_zeros) >= 18
        and f_j_rel_err < 1.0e-3
        and abs(PHI_0_FLUX_QUANTUM - 2.0678338484619295e-15) < 1e-30
    )
    print(
        f"[PASS] Test 24 (Lossless Two-Cap Josephson Phase-Slip & AC Josephson Metrology): "
        f"phase_excursion={n_slips_2pi:.2f}x 2pi (E_J={jj_slip.e_j:.3e} J, q_drift={q_sc_drift:.2e} C), "
        f"f_J={f_j_meas*1e-9:.6f} GHz vs (2e/h)V_DC={f_j_exact*1e-9:.6f} GHz (err={f_j_rel_err*100.0:.4e}%), "
        f"max |dE|={max_de_24:.3e} J"
    )

    # 25. Quantum DC-SQUID 2-Junction Superconducting Magnetic Flux Interferometer
    i_crit_sq = 10.0e-6
    l_arm_sq = 2.0e-12
    c_j_sq = 20.0e-15
    g_n_sq = 0.10  # RCSJ normal quasiparticle shunt conductance (R_N = 20 Ohm)
    c_read_sq = 0.10e-12
    t_end_sq = 80.0e-12
    i_ramp_max = 2.30 * i_crit_sq

    def _solve_squid_initial_state(phi_ext_wb: float) -> Tuple[float, float, float]:
        """Exact zero-bias stationary SQUID loop state satisfying F_SQUID(0) == phi_ext_wb."""
        if abs(phi_ext_wb) == 0.0:
            return 0.0, 0.0, 0.0
        if abs(phi_ext_wb - PHI_0_FLUX_QUANTUM) < 1e-30:
            return 2.0 * math.pi, 0.0, 0.0
        phi_eq = 0.5 * phi_ext_wb / PHI_0_REDUCED
        for _ in range(12):
            f_v = 2.0 * l_arm_sq * i_crit_sq * math.sin(phi_eq) + 2.0 * PHI_0_REDUCED * phi_eq - phi_ext_wb
            df_v = 2.0 * l_arm_sq * i_crit_sq * math.cos(phi_eq) + 2.0 * PHI_0_REDUCED
            phi_eq -= f_v / df_v
        i_circ = i_crit_sq * math.sin(phi_eq)
        return phi_eq, -phi_eq, i_circ

    squid_ic_meas = {}
    squid_v_mean = {}
    max_fluxoid_drift = 0.0
    max_de_squid = 0.0

    for flux_ratio in (0.0, 0.5, 1.0):
        phi_ext = flux_ratio * PHI_0_FLUX_QUANTUM
        phi1_0, phi2_0, i_circ_0 = _solve_squid_initial_state(phi_ext)

        ckt_sq = AxiomaticCircuit()
        ckt_sq.add_current_source("I_bias_squid", 0, 1, lambda t, tm=t_end_sq: i_ramp_max * (t / tm))
        ckt_sq.add_capacitor("C_squid_shunt", 1, 0, capacitance=c_read_sq, v0=0.0)
        ckt_sq.add_inductor("L_squid_arm1", 1, 2, inductance=l_arm_sq, i0=i_circ_0)
        ckt_sq.add_josephson_junction(
            "JJ_squid_1", 2, 0, i_crit=i_crit_sq, c_j=c_j_sq, g_n=g_n_sq, phi0_rad=phi1_0, v0=0.0
        )
        ckt_sq.add_inductor("L_squid_arm2", 1, 3, inductance=l_arm_sq, i0=-i_circ_0)
        ckt_sq.add_josephson_junction(
            "JJ_squid_2", 3, 0, i_crit=i_crit_sq, c_j=c_j_sq, g_n=g_n_sq, phi0_rad=phi2_0, v0=0.0
        )

        tr_sq = DiscreteGradientMNASolver(ckt_sq).simulate(t_end=t_end_sq, num_steps=1600)
        rp_sq = EmergentConservationObserver.observe(ckt_sq, tr_sq)
        assert rp_sq.emerged_within_tol and rp_sq.Q_josephson_qp[-1] > 0.0

        fluxoid_t = l_arm_sq * (tr_sq.i_L[:, 0] - tr_sq.i_L[:, 1]) + PHI_0_REDUCED * (
            tr_sq.phi_jj[:, 0] - tr_sq.phi_jj[:, 1]
        )
        f_drift = float(np.max(np.abs(fluxoid_t - fluxoid_t[0])))
        max_fluxoid_drift = max(max_fluxoid_drift, f_drift)
        max_de_squid = max(max_de_squid, rp_sq.max_abs_energy_error)

        nmap_sq = ckt_sq.node_index_map()
        v_sq = tr_sq.e[:, nmap_sq[1]]
        i_bias_t = i_ramp_max * (tr_sq.t / t_end_sq)
        sw_indices = np.where(v_sq >= 10.0e-6)[0]
        ic_sw = float(i_bias_t[int(sw_indices[0])]) if sw_indices.size > 0 else i_ramp_max
        squid_ic_meas[flux_ratio] = ic_sw
        squid_v_mean[flux_ratio] = float(np.mean(v_sq))

    ic_0 = squid_ic_meas[0.0]
    ic_half = squid_ic_meas[0.5]
    ic_1 = squid_ic_meas[1.0]
    assert (
        max_fluxoid_drift < 1.0e-29
        and max_de_squid < 1.0e-17
        and abs(ic_0 - ic_1) / ic_0 < 1.0e-12
        and abs(squid_v_mean[0.0] - squid_v_mean[1.0]) < 1.0e-15
        and ic_0 > 1.80 * i_crit_sq
        and ic_half < 0.15 * ic_0
        and squid_v_mean[0.5] > 5.0 * squid_v_mean[0.0]
    )
    print(
        f"[PASS] Test 25 (Quantum DC-SQUID 2-Junction Magnetic Flux Interferometer): "
        f"I_c(0)={ic_0*1e6:.3f} uA == I_c(Phi_0)={ic_1*1e6:.3f} uA vs destructive I_c(0.5 Phi_0)={ic_half*1e6:.3f} uA "
        f"({(1.0 - ic_half/ic_0)*100.0:.1f}% collapse!), fluxoid drift={max_fluxoid_drift:.3e} Wb, max |dE|={max_de_squid:.3e} J"
    )

    # 26. Electromechanical Lorentz Moving-Coil Micro-Loudspeaker & Motional Back-EMF Regeneration
    ckt_lvc = AxiomaticCircuit()
    c_bank_lvc = 20.0e-6
    v0_lvc = 3.0  # E_0 = 90.0 uJ
    ckt_lvc.add_capacitor("C_bank", 1, 0, capacitance=c_bank_lvc, v0=v0_lvc)
    coil = ckt_lvc.add_lorentz_transducer(
        "MicroSpeaker_1p2Tm",
        1,
        0,
        l_elec=50.0e-6,
        r_elec=0.25,
        k_bl=1.2,
        mass_kg=5.0e-5,
        k_spring=400.0,
        b_visc=2.0e-3,
        x0=0.0,
        u0=0.0,
        i0=0.0,
    )
    tr_lvc = DiscreteGradientMNASolver(ckt_lvc).simulate(t_end=6.0e-3, num_steps=2400)
    rp_lvc = EmergentConservationObserver.observe(ckt_lvc, tr_lvc)

    e_elec_lvc = rp_lvc.E_C + rp_lvc.E_L
    e_elec_running_min = np.minimum.accumulate(e_elec_lvc)
    e_elec_regen_gain = float(np.max(e_elec_lvc - e_elec_running_min))
    u_lvc_mid = 0.5 * (tr_lvc.u_lorentz[:-1, 0] + tr_lvc.u_lorentz[1:, 0])
    p_regen_peak = float(np.max(-coil.k_bl * u_lvc_mid * tr_lvc.i_lorentz_mid[:, 0]))
    e_mech_peak = float(np.max(rp_lvc.E_mech))
    x_peak_um = float(np.max(np.abs(tr_lvc.x_lorentz[:, 0]))) * 1e6
    v_emf_peak = float(np.max(np.abs(tr_lvc.v_emf_lorentz_mid[:, 0])))

    assert (
        rp_lvc.emerged_within_tol
        and rp_lvc.max_abs_energy_error < 1.0e-17
        and e_mech_peak > 20.0e-6
        and e_elec_regen_gain > 10.0e-6
        and p_regen_peak > 10.0e-3
        and v_emf_peak > 0.30
        and rp_lvc.Q_mech_visc[-1] > 0.0
        and rp_lvc.Q_joule[-1] > 0.0
    )
    print(
        f"[PASS] Test 26 (Lorentz Moving-Coil Loudspeaker & Motional Back-EMF Regeneration): "
        f"x_peak={x_peak_um:.2f} um, E_mech_peak={e_mech_peak*1e6:.3f} uJ, "
        f"V_emf_peak={v_emf_peak:.3f} V, E_elec_regen=+{e_elec_regen_gain*1e6:.3f} uJ (P_regen_peak={p_regen_peak*1e3:.2f} mW), "
        f"max |dE|={rp_lvc.max_abs_energy_error:.3e} J"
    )

    # 27. Electrostatic Variable-Gap MEMS Actuator Saddle-Node Pull-In Instability & Contact Bounce
    c0_mems = 2.0e-12
    g0_mems = 2.0e-6
    m_mems = 2.0e-10
    k_sp_mems = 20.0
    b_visc_mems = 2.0 * 0.35 * math.sqrt(k_sp_mems * m_mems)
    v_pi_analytic = math.sqrt(8.0 * k_sp_mems * (g0_mems ** 2) / (27.0 * c0_mems))

    def _run_mems_bias(v_ratio: float) -> Tuple[ElectrostaticMEMS, SimulationTrajectory, ConservationReport]:
        v_bias = v_ratio * v_pi_analytic
        ckt_ms = AxiomaticCircuit()
        ckt_ms.add_voltage_source("V_mems_dc", 1, 0, lambda t, vb=v_bias: vb)
        ckt_ms.add_resistor("R_mems_lead", 1, 2, 100.0)
        dev = ckt_ms.add_electrostatic_mems(
            "MEMS_plate",
            2,
            0,
            c0=c0_mems,
            gap0_m=g0_mems,
            mass_kg=m_mems,
            k_spring=k_sp_mems,
            b_visc=b_visc_mems,
            x_stop_ratio=0.90,
            v0=0.0,
            x0=0.0,
            u0=0.0,
        )
        tr_ms = DiscreteGradientMNASolver(ckt_ms).simulate(t_end=60.0e-6, num_steps=3000)
        rp_ms = EmergentConservationObserver.observe(ckt_ms, tr_ms)
        return dev, tr_ms, rp_ms

    mems_sub, tr_sub, rp_sub = _run_mems_bias(0.92)
    mems_sup, tr_sup, rp_sup = _run_mems_bias(1.08)

    x_sub = tr_sub.x_mems[:, 0]
    x_sub_max = float(np.max(x_sub))
    x_sub_eq = float(np.max(x_sub[1500:]))

    x_sup = tr_sup.x_mems[:, 0]
    u_sup = tr_sup.u_mems[:, 0]
    x_sup_max = float(np.max(x_sup))
    contact_steps = np.where(x_sup >= mems_sup.x_stop)[0]
    first_hit_idx = int(contact_steps[0])
    u_rebound_min = float(np.min(u_sup[first_hit_idx : first_hit_idx + 400]))
    x_rebound_min = float(np.min(x_sup[first_hit_idx : first_hit_idx + 400]))
    max_de_mems = max(rp_sub.max_abs_energy_error, rp_sup.max_abs_energy_error)

    assert (
        abs(mems_sub.v_pull_in - v_pi_analytic) < 1e-15
        and rp_sub.emerged_within_tol
        and rp_sup.emerged_within_tol
        and max_de_mems < 1.0e-16
        and x_sub_max < g0_mems / 3.0
        and x_sub_eq < g0_mems / 3.0
        and contact_steps.size > 0
        and x_sup_max >= mems_sup.x_stop
        and x_sup_max < g0_mems
        and u_rebound_min < -0.20
        and x_rebound_min < mems_sup.x_stop
    )
    print(
        f"[PASS] Test 27 (Electrostatic Variable-Gap MEMS Pull-In Instability & Contact Bounce, V_PI={mems_sub.v_pull_in:.4f} V): "
        f"0.92 V_PI stable x_eq={x_sub_eq/g0_mems:.4f} g0 (x_max={x_sub_max/g0_mems:.4f} g0 < 1/3 g0), "
        f"1.08 V_PI snap-down x_max={x_sup_max/g0_mems:.4f} g0 (>=0.90 g0, <g0) -> rebound x={x_rebound_min/g0_mems:.4f} g0 "
        f"(u_reb={u_rebound_min:.3f} m/s), max |dE|={max_de_mems:.3e} J"
    )

    # Turn-8 Piezoelectric / Electrostrictive & Nernst-Butler-Volmer Jacobian Audit
    j_nernst_dg, j_nernst_fd, j_pz_err, j_ec_err = verify_turn8_subsystem_jacobians()
    print(
        f"[PASS] Turn-8 Piezo/Electrostrictive & Nernst-Butler-Volmer Jacobian Audit: "
        f"max |Nernst_DG|={j_nernst_dg:.3e} J, max rel |dE_ocv - FD|={j_nernst_fd:.3e}, "
        f"max rel |J_Piezo - FD|={j_pz_err:.3e}, max rel |J_EChem - FD|={j_ec_err:.3e}"
    )

    # 28. High-Q Piezoelectric Quartz Crystal BVD Equivalence & DC-Biased Electrostrictive BAW Tuning
    # Part A: Exact time-domain trajectory equivalence between PiezoCrystalResonator and passive 4-element BVD
    #         C_0 || (L_m + C_m + R_m), plus series resonance f_s vs parallel anti-resonance f_p admittance ratio
    c0_q = 10.0e-12
    kp_q = 1.2e-3
    m_q = 2.0e-6
    km_q = 789568.3520871486  # f_s = 100.000 kHz
    b_q = 2.5e-4

    def _run_quartz_drive(freq_hz: float, also_bvd: bool = False) -> Tuple[
        PiezoCrystalResonator, SimulationTrajectory, ConservationReport, float
    ]:
        ckt_pz = AxiomaticCircuit()
        ckt_pz.add_voltage_source("V_rf", 1, 0, lambda t, fh=freq_hz: 5.0 * math.sin(2.0 * math.pi * fh * t))
        ckt_pz.add_resistor("R_sense", 1, 2, 150.0)
        pz_dev = ckt_pz.add_piezo_resonator(
            "XTAL_100kHz", 2, 0, c0=c0_q, k_piezo=kp_q, mass_kg=m_q, k_mech=km_q, b_visc=b_q
        )
        tr_pz = DiscreteGradientMNASolver(ckt_pz).simulate(t_end=200.0e-6, num_steps=3200)
        rp_pz = EmergentConservationObserver.observe(ckt_pz, tr_pz)
        bvd_diff = 0.0
        if also_bvd:
            ckt_bvd = AxiomaticCircuit()
            ckt_bvd.add_voltage_source("V_rf", 1, 0, lambda t, fh=freq_hz: 5.0 * math.sin(2.0 * math.pi * fh * t))
            ckt_bvd.add_resistor("R_sense", 1, 2, 150.0)
            ckt_bvd.add_capacitor("C0_shunt", 2, 0, capacitance=c0_q, v0=0.0)
            ckt_bvd.add_inductor("L_m", 2, 3, inductance=pz_dev.l_motional, i0=0.0)
            ckt_bvd.add_capacitor("C_m", 3, 4, capacitance=pz_dev.c_motional, v0=0.0)
            ckt_bvd.add_resistor("R_m", 4, 0, pz_dev.r_motional)
            tr_bvd = DiscreteGradientMNASolver(ckt_bvd).simulate(t_end=200.0e-6, num_steps=3200)
            nmap_pz = ckt_pz.node_index_map()
            nmap_bvd = ckt_bvd.node_index_map()
            bvd_diff = float(np.max(np.abs(tr_pz.e[:, nmap_pz[2]] - tr_bvd.e[:, nmap_bvd[2]])))
        return pz_dev, tr_pz, rp_pz, bvd_diff

    xtal_s, tr_qs, rp_qs, bvd_v_err = _run_quartz_drive(100000.0, also_bvd=True)
    _, tr_qp, rp_qp, _ = _run_quartz_drive(xtal_s.f_parallel_hz, also_bvd=False)
    i_rms_fs = float(np.sqrt(np.mean(tr_qs.i_piezo_mid[2400:, 0] ** 2)))
    i_rms_fp = float(np.sqrt(np.mean(tr_qp.i_piezo_mid[2400:, 0] ** 2)))
    adm_ratio = i_rms_fs / max(1.0e-18, i_rms_fp)

    # Part B: Centrosymmetric Electrostrictive BAW Resonator (K_p = 0, gamma_es > 0) under V_DC = 0 V vs 15 V
    def _run_electrostrictive(v_dc_bias: float) -> Tuple[SimulationTrajectory, ConservationReport]:
        ckt_es = AxiomaticCircuit()
        ckt_es.add_voltage_source(
            "V_es",
            1,
            0,
            lambda t, vdc=v_dc_bias: vdc + 1.5 * math.sin(2.0 * math.pi * 100000.0 * t),
        )
        ckt_es.add_resistor("R_es", 1, 2, 200.0)
        ckt_es.add_piezo_resonator(
            "BST_ES",
            2,
            0,
            c0=50.0e-12,
            k_piezo=0.0,
            mass_kg=2.0e-6,
            k_mech=km_q,
            b_visc=1.0e-3,
            gamma_es=1.2e16,
            v0=v_dc_bias,
            x0=0.0,
            u0=0.0,
        )
        tr_es = DiscreteGradientMNASolver(ckt_es).simulate(t_end=80.0e-6, num_steps=1600)
        rp_es = EmergentConservationObserver.observe(ckt_es, tr_es)
        return tr_es, rp_es

    tr_es0, rp_es0 = _run_electrostrictive(0.0)
    tr_es15, rp_es15 = _run_electrostrictive(15.0)
    x_es0_pk = float(np.max(np.abs(tr_es0.x_piezo[:, 0])))
    x_es15_pk = float(np.max(np.abs(tr_es15.x_piezo[:, 0])))
    max_de_28 = max(
        rp_qs.max_abs_energy_error,
        rp_qp.max_abs_energy_error,
        rp_es0.max_abs_energy_error,
        rp_es15.max_abs_energy_error,
    )

    assert (
        rp_qs.emerged_within_tol
        and rp_qp.emerged_within_tol
        and rp_es0.emerged_within_tol
        and rp_es15.emerged_within_tol
        and max_de_28 < 1.0e-17
        and bvd_v_err < 1.0e-11
        and adm_ratio > 8.0
        and x_es15_pk > 20.0 * x_es0_pk
    )
    print(
        f"[PASS] Test 28 (High-Q Quartz Crystal BVD Equivalence & DC-Biased Electrostrictive BAW Resonator): "
        f"f_s={xtal_s.f_series_hz*1e-3:.3f} kHz < f_p={xtal_s.f_parallel_hz*1e-3:.3f} kHz (k_eff^2={xtal_s.k_eff_sq:.4f}, "
        f"I_rms(f_s)/I_rms(f_p)={adm_ratio:.1f}x, max |V_piezo - V_BVD|={bvd_v_err:.2e} V), "
        f"BST electrostriction x_pk(15V)/x_pk(0V)={x_es15_pk/max(1e-30, x_es0_pk):.1f}x, max |dE|={max_de_28:.3e} J"
    )

    # 29. Ultrasonic Piezoelectric Vibration Energy Harvester + 4-Diode Shockley Full-Wave Bridge Rectifier
    ckt_harv = AxiomaticCircuit()
    f_harv_hz = 40000.0
    km_harv = 1.0e-4 * ((2.0 * math.pi * f_harv_hz) ** 2)
    ckt_harv.add_piezo_resonator(
        "PZT_Harvester",
        1,
        0,
        c0=15.0e-9,
        k_piezo=0.045,
        mass_kg=1.0e-4,
        k_mech=km_harv,
        b_visc=0.80,
        f_ext_fn=lambda t: 1.80 * math.sin(2.0 * math.pi * f_harv_hz * t),
    )
    # Full-wave 4-diode Shockley bridge between AC port (1, 0) and floating DC rail (pos=2, neg=3)
    ckt_harv.add_shockley_diode("D1_harv", 1, 2, i_sat=5.0e-12, n_ideality=1.05)
    ckt_harv.add_shockley_diode("D2_harv", 0, 2, i_sat=5.0e-12, n_ideality=1.05)
    ckt_harv.add_shockley_diode("D3_harv", 3, 1, i_sat=5.0e-12, n_ideality=1.05)
    ckt_harv.add_shockley_diode("D4_harv", 3, 0, i_sat=5.0e-12, n_ideality=1.05)
    ckt_harv.add_capacitor("C_store", 2, 3, capacitance=68.0e-9, v0=0.0)
    ckt_harv.add_resistor("R_load", 2, 3, 2400.0)

    tr_harv = DiscreteGradientMNASolver(ckt_harv).simulate(t_end=150.0e-6, num_steps=1800)
    rp_harv = EmergentConservationObserver.observe(ckt_harv, tr_harv)
    v_dc_store_end = float(tr_harv.v_C[-1, 0])
    e_harvested_dc = float(0.5 * 68.0e-9 * (v_dc_store_end ** 2) + rp_harv.Q_joule[-1])
    w_mech_in = float(rp_harv.W_mech_ext[-1])
    eta_harv_pct = 100.0 * e_harvested_dc / max(1.0e-30, w_mech_in)

    assert (
        rp_harv.emerged_within_tol
        and rp_harv.max_abs_energy_error < 1.0e-17
        and rp_harv.W_source[-1] == 0.0
        and w_mech_in > 1.0e-6
        and v_dc_store_end > 3.5
        and rp_harv.Q_diode[-1] > 0.0
    )
    print(
        f"[PASS] Test 29 (Ultrasonic Piezo Vibration Energy Harvester + 4-Diode Shockley Bridge): "
        f"V_DC(C_store)={v_dc_store_end:.3f} V, W_mech_in={w_mech_in*1e6:.2f} uJ -> "
        f"E_DC_harvested={e_harvested_dc*1e6:.2f} uJ ({eta_harv_pct:.1f}% rectified), "
        f"max |dE|={rp_harv.max_abs_energy_error:.3e} J"
    )

    # 30. Electrochemical Nernst-Butler-Volmer Intercalation Cell Charge -> Relax -> Discharge Cycle
    ckt_bat = AxiomaticCircuit()
    ckt_bat.add_voltage_source("V_chg", 1, 0, lambda t: 4.35)
    ckt_bat.add_resistor("R_chg", 1, 2, 4.0)
    # SW_chg closed for t < 3.0 ms, opens at 3.0 ms
    ckt_bat.add_physical_switch("SW_chg", 2, 3, t_close=3.0e-3, r_on=0.05, r_off=1.0e8, tau_transition=5.0e-6, closed_initially=True)
    bat = ckt_bat.add_electrochemical_cell(
        "NMC_Cell",
        3,
        0,
        q_cap=1.0e-3,
        c_dl=35.0e-6,
        r_s=0.60,
        e0_ocv=3.70,
        v_nernst=0.051385158,
        i0_bv=2.2e-3,
        alpha_a=0.50,
        v_bv=0.025692579,
        soc0=0.30,
        t_cell=298.15,
    )
    # SW_dis open initially, closes at 5.5 ms into R_load = 32 Ohm
    ckt_bat.add_physical_switch("SW_dis", 3, 4, t_close=5.5e-3, r_on=0.05, r_off=1.0e8, tau_transition=5.0e-6, closed_initially=False)
    ckt_bat.add_resistor("R_load_bat", 4, 0, 32.0)

    tr_bat = DiscreteGradientMNASolver(ckt_bat).simulate(t_end=9.0e-3, num_steps=1800)
    rp_bat = EmergentConservationObserver.observe(ckt_bat, tr_bat)
    soc_tr = tr_bat.soc_echem[:, 0]
    vdl_tr = tr_bat.v_dl_echem[:, 0]
    eocv_tr = tr_bat.e_ocv_echem[:, 0]
    idx_3ms = 600
    idx_5p5ms = 1100
    soc_start = float(soc_tr[0])
    soc_chg_end = float(soc_tr[idx_3ms])
    soc_relax_end = float(soc_tr[idx_5p5ms])
    soc_final = float(soc_tr[-1])
    eta_relax_drop = abs(float(vdl_tr[idx_3ms] - eocv_tr[idx_3ms])) - abs(
        float(vdl_tr[idx_5p5ms] - eocv_tr[idx_5p5ms])
    )
    min_ds_bat = float(np.min(rp_bat.dS_clausius_step))

    assert (
        rp_bat.emerged_within_tol
        and rp_bat.max_abs_energy_error < 1.0e-16
        and soc_chg_end > soc_start + 0.25
        and abs(soc_relax_end - soc_chg_end) < 1.0e-2
        and eta_relax_drop > 0.08
        and soc_final < soc_relax_end - 0.15
        and rp_bat.Q_electrochem_bv[-1] > 0.0
        and min_ds_bat >= 0.0
        and rp_bat.S_clausius[-1] > 0.0
    )
    print(
        f"[PASS] Test 30 (Nernst-Butler-Volmer Intercalation Charge -> Relax -> Discharge Cycle): "
        f"SOC {soc_start*100:.1f}% -> {soc_chg_end*100:.1f}% (chg) -> {soc_relax_end*100:.1f}% (OCV relax, "
        f"|eta| drop={eta_relax_drop*1e3:.1f} mV) -> {soc_final*100:.1f}% (dis), "
        f"Q_BV={rp_bat.Q_electrochem_bv[-1]*1e6:.2f} uJ, min(dS)={min_ds_bat:.2e} J/K, "
        f"max |dE|={rp_bat.max_abs_energy_error:.3e} J"
    )

    # 31. Hybrid Nernst-Butler-Volmer Battery + Helmholtz Supercapacitor (I_0 = 0 EDLC) Pulse Load Sharing
    def _run_pulse_bus(with_edlc: bool) -> Tuple[AxiomaticCircuit, SimulationTrajectory, ConservationReport]:
        ckt_hyb = AxiomaticCircuit()
        bat_m = ckt_hyb.add_electrochemical_cell(
            "BAT_main",
            1,
            0,
            q_cap=2.5e-3,
            c_dl=15.0e-6,
            r_s=2.40,
            e0_ocv=3.70,
            v_nernst=0.051385158,
            i0_bv=3.0e-3,
            alpha_a=0.50,
            v_bv=0.025692579,
            soc0=0.50,
            t_cell=298.15,
        )
        if with_edlc:
            ckt_hyb.add_electrochemical_cell(
                "EDLC_aux",
                1,
                0,
                q_cap=1.0e-3,
                c_dl=180.0e-6,
                r_s=0.18,
                e0_ocv=0.0,
                v_nernst=0.0,
                i0_bv=0.0,
                alpha_a=0.50,
                v_bv=0.025692579,
                soc0=0.50,
                t_cell=298.15,
                v_dl0=bat_m.e_ocv_fn(0.50),
            )
        ckt_hyb.add_resistor("R_idle", 1, 0, 180.0)
        ckt_hyb.add_physical_switch("SW_pulse", 1, 2, t_close=0.6e-3, r_on=0.05, r_off=1.0e8, tau_transition=2.0e-6, closed_initially=False)
        ckt_hyb.add_resistor("R_pulse", 2, 0, 5.5)
        tr_hyb = DiscreteGradientMNASolver(ckt_hyb).simulate(t_end=2.0e-3, num_steps=1600)
        rp_hyb = EmergentConservationObserver.observe(ckt_hyb, tr_hyb)
        return ckt_hyb, tr_hyb, rp_hyb

    ckt_solo, tr_solo, rp_solo = _run_pulse_bus(with_edlc=False)
    ckt_hyb, tr_hyb, rp_hyb = _run_pulse_bus(with_edlc=True)
    v_bus_solo = tr_solo.e[:, ckt_solo.node_index_map()[1]]
    v_bus_hyb = tr_hyb.e[:, ckt_hyb.node_index_map()[1]]
    # Compare initial 60 us burst droop right after SW_pulse closes at t = 0.600 ms (pre-ramp step 460 -> burst [480:528])
    v_pre_solo = float(v_bus_solo[460])
    v_pre_hyb = float(v_bus_hyb[460])
    droop_solo_burst = v_pre_solo - float(np.min(v_bus_solo[480:528]))
    droop_hyb_burst = v_pre_hyb - float(np.min(v_bus_hyb[480:528]))
    droop_reduction = droop_solo_burst / max(1.0e-12, droop_hyb_burst)

    i_bat_burst = float(np.mean(-tr_hyb.i_echem_mid[482:528, 0]))
    i_edlc_burst = float(np.mean(-tr_hyb.i_echem_mid[482:528, 1]))
    edlc_share_pct = 100.0 * i_edlc_burst / max(1.0e-12, i_bat_burst + i_edlc_burst)
    edlc_soc_drift = float(np.max(np.abs(tr_hyb.soc_echem[:, 1] - tr_hyb.soc_echem[0, 1])))
    edlc_if_max = float(np.max(np.abs(tr_hyb.i_faradaic_echem_mid[:, 1])))
    min_ds_hyb = min(float(np.min(rp_solo.dS_clausius_step)), float(np.min(rp_hyb.dS_clausius_step)))
    max_de_31 = max(rp_solo.max_abs_energy_error, rp_hyb.max_abs_energy_error)

    assert (
        rp_solo.emerged_within_tol
        and rp_hyb.emerged_within_tol
        and max_de_31 < 5.0e-17
        and edlc_soc_drift == 0.0
        and edlc_if_max == 0.0
        and edlc_share_pct > 80.0
        and droop_reduction > 3.5
        and min_ds_hyb >= 0.0
    )
    print(
        f"[PASS] Test 31 (Hybrid Nernst-BV Battery + Pure Helmholtz Supercapacitor EDLC Pulse Sharing): "
        f"EDLC burst share={edlc_share_pct:.1f}% (I_F_EDLC={edlc_if_max:.1e} A, dSOC_EDLC={edlc_soc_drift:.1e}), "
        f"60us bus droop {droop_solo_burst:.3f} V -> {droop_hyb_burst:.3f} V ({droop_reduction:.2f}x reduction!), "
        f"min(dS)={min_ds_hyb:.2e} J/K, max |dE|={max_de_31:.3e} J"
    )

    # Turn-9 Optoelectronic, Non-Reciprocal Hall/Chiral & Seebeck-Peltier-Thomson Jacobian Audit
    j_opto_err, j_nr_err, j_te_err, j_te_law_err = verify_turn9_subsystem_jacobians()
    print(
        f"[PASS] Turn-9 Optoelectronic, Hall/Chiral & Seebeck-Peltier-Thomson Jacobian Audit: "
        f"max rel |J_Opto - FD|={j_opto_err:.3e}, max rel |J_NonRecip - FD|={j_nr_err:.3e}, "
        f"max rel |J_TEC - FD|={j_te_err:.3e}, max |1st/2nd Law Err|={j_te_law_err:.3e}"
    )

    # 32. Solar Cell Shockley-Queisser I-V / Maximum-Power-Point Harvesting & Isolated Optocoupler Link
    # Part A: Solar Cell Shockley-Queisser I-V Sweep (I_sc, V_oc, P_mpp, Fill Factor FF > 0.78) + Dynamic MPP Buffer
    iph_sun = 0.040  # 40 mA 1-sun short-circuit photocurrent

    def _eval_solar_load(r_load: float) -> Tuple[float, float, float, ConservationReport]:
        ckt_pv = AxiomaticCircuit()
        ckt_pv.add_solar_cell(
            "PV_Cell",
            1,
            0,
            i_s_rad=1.0e-14,
            eta_rad=1.0,
            i_s_nr=2.0e-12,
            eta_nr=1.5,
            c_j=80.0e-12,
            r_s=0.08,
            g_sh=1.0e-6,
            eta_eqe=0.85,
            t_cell=300.0,
            v_j0=0.0,
            i_ph_fn=lambda t: iph_sun,
        )
        ckt_pv.add_capacitor("C_mpp_buf", 1, 0, capacitance=2.0e-9, v0=0.0)
        ckt_pv.add_resistor("R_pv_load", 1, 0, r_load)
        tr_pv = DiscreteGradientMNASolver(ckt_pv).simulate(t_end=4.0e-6, num_steps=400)
        rp_pv = EmergentConservationObserver.observe(ckt_pv, tr_pv)
        v_ss = float(tr_pv.v_term_opto_mid[-1, 0])
        i_ss = float(-tr_pv.i_opto_mid[-1, 0])
        return v_ss, i_ss, v_ss * i_ss, rp_pv

    _, i_sc_pv, _, rp_pv_sc = _eval_solar_load(1.0e-4)
    v_oc_pv, _, _, rp_pv_oc = _eval_solar_load(1.0e8)
    pv_load_grid = (8.0, 12.0, 15.0, 16.5, 17.2, 17.8, 18.5, 20.0, 25.0)
    pv_sweep = [_eval_solar_load(rl) for rl in pv_load_grid]
    v_mpp, i_mpp, p_mpp, rp_pv_mpp = max(pv_sweep, key=lambda item: item[2])
    ff_pv = p_mpp / (v_oc_pv * i_sc_pv)

    # Part B: Galvanically Isolated LED-to-Photodiode Optocoupler Link + Zero Reverse Crosstalk Audit
    def _v_led_pulse(t: float) -> float:
        if 0.4e-6 <= t < 1.4e-6:
            return 1.85
        if 1.8e-6 <= t < 2.6e-6:
            return -1.20  # Reverse bias interval: LED must emit zero photons!
        if 3.0e-6 <= t < 3.8e-6:
            return 1.85
        return 0.0

    ckt_opt = AxiomaticCircuit()
    # Primary LED drive loop (nodes 1, 2 -> datum 0)
    ckt_opt.add_voltage_source("V_tx_pulse", 1, 0, _v_led_pulse)
    ckt_opt.add_resistor("R_tx_lim", 1, 2, 35.0)
    ckt_opt.add_optoelectronic_diode(
        "LED_tx",
        2,
        0,
        i_s_rad=2.0e-12,
        eta_rad=1.05,
        i_s_nr=6.0e-12,
        eta_nr=1.50,
        c_j=35.0e-12,
        r_s=0.80,
        g_sh=1.0e-6,
        eta_eqe=0.84,
        t_cell=300.0,
    )
    # Galvanically isolated secondary photodiode receiver loop (floating return rail node 4 referenced via 100 MOhm)
    ckt_opt.add_resistor("R_iso_barrier", 4, 0, 1.0e8)
    ckt_opt.add_optoelectronic_diode(
        "PD_rx",
        3,
        4,
        i_s_rad=5.0e-13,
        eta_rad=1.0,
        i_s_nr=3.0e-12,
        eta_nr=1.45,
        c_j=25.0e-12,
        r_s=0.50,
        g_sh=1.0e-6,
        eta_eqe=0.75,
        t_cell=300.0,
        opt_source_name="LED_tx",
        opt_ctr=0.50,
    )
    ckt_opt.add_resistor("R_rx_load", 3, 4, 1200.0)
    ckt_opt.add_capacitor("C_rx_filt", 3, 4, capacitance=20.0e-12, v0=0.0)
    tr_opt = DiscreteGradientMNASolver(ckt_opt).simulate(t_end=4.4e-6, num_steps=880)
    rp_opt = EmergentConservationObserver.observe(ckt_opt, tr_opt)
    nmap_opt = ckt_opt.node_index_map()
    v_rx_diff = tr_opt.e[:, nmap_opt[3]] - tr_opt.e[:, nmap_opt[4]]
    v_rx_on_pk = float(np.max(v_rx_diff[120:280]))
    iph_rev_leak = float(np.max(np.abs(tr_opt.i_ph_opto_mid[370:510, 1])))

    # Reverse-crosstalk check: drive secondary receiver side with 1.5 V AC while primary V_tx == 0 V
    ckt_rev = AxiomaticCircuit()
    ckt_rev.add_resistor("R_tx_quiet", 1, 0, 50.0)
    ckt_rev.add_optoelectronic_diode("LED_quiet", 1, 0, c_j=35.0e-12, r_s=0.80, eta_eqe=0.84)
    ckt_rev.add_resistor("R_iso_rev", 3, 0, 1.0e8)
    ckt_rev.add_voltage_source("V_sec_aggr", 2, 3, lambda t: 1.5 * math.sin(2.0 * math.pi * 1.0e6 * t))
    ckt_rev.add_resistor("R_sec_aggr", 2, 4, 100.0)
    ckt_rev.add_optoelectronic_diode(
        "PD_aggr", 4, 3, c_j=25.0e-12, r_s=0.50, opt_source_name="LED_quiet", opt_ctr=0.50
    )
    tr_rev = DiscreteGradientMNASolver(ckt_rev).simulate(t_end=2.0e-6, num_steps=200)
    rp_rev = EmergentConservationObserver.observe(ckt_rev, tr_rev)
    v_pri_xtalk = float(np.max(np.abs(tr_rev.e[:, ckt_rev.node_index_map()[1]])))

    max_de_32 = max(
        rp_pv_sc.max_abs_energy_error,
        rp_pv_oc.max_abs_energy_error,
        rp_pv_mpp.max_abs_energy_error,
        *(item[3].max_abs_energy_error for item in pv_sweep),
        rp_opt.max_abs_energy_error,
        rp_rev.max_abs_energy_error,
    )
    min_ds_pv = float(np.min(rp_pv_mpp.dS_clausius_step))
    min_ds_opt = float(np.min(rp_opt.dS_clausius_step))
    assert (
        rp_pv_mpp.emerged_within_tol
        and rp_opt.emerged_within_tol
        and rp_rev.emerged_within_tol
        and max_de_32 < 1.0e-17
        and ff_pv > 0.78
        and p_mpp > 0.024
        and rp_opt.Q_opto_led[-1] > 1.0e-9
        and rp_opt.W_opto_photo[-1] > 1.0e-10
        and v_rx_on_pk > 0.45
        and iph_rev_leak == 0.0
        and v_pri_xtalk < 1.0e-18
        and min_ds_pv > 0.0
        and min_ds_opt >= 0.0
        and rp_opt.S_clausius[-1] > 0.0
    )
    print(
        f"[PASS] Test 32 (Solar Cell Shockley-Queisser MPPT & Isolated LED-Photodiode Optocoupler): "
        f"V_oc={v_oc_pv:.3f} V, I_sc={i_sc_pv*1e3:.2f} mA, P_mpp={p_mpp*1e3:.2f} mW (FF={ff_pv:.4f} > 0.78), "
        f"Q_LED={rp_opt.Q_opto_led[-1]*1e9:.2f} nJ -> V_rx_iso={v_rx_on_pk:.3f} V "
        f"(rev xtalk={v_pri_xtalk:.1e} V), max |dE|={max_de_32:.3e} J"
    )

    # 33. Lossless Lorentz-Hall Gyrator Coil-less LC Synthesis L_eff = C_2 / g_H^2 & Onsager-Casimir Reversal
    c1_gyr = 2.0e-9
    c2_gyr = 5.0e-9
    gh_gyr = 1.0e-3  # 1.0 mS Hall conductance -> synthesized L_eff = 5.0 mH, f_0 = 50.3292 kHz!
    v0_gyr = 2.0

    def _run_hall_resonator(g_hall_signed: float) -> Tuple[
        HallGyrator, AxiomaticCircuit, SimulationTrajectory, ConservationReport
    ]:
        ckt_g = AxiomaticCircuit()
        ckt_g.add_capacitor("C1_tank", 1, 0, capacitance=c1_gyr, v0=v0_gyr)
        ckt_g.add_capacitor("C2_dual", 2, 0, capacitance=c2_gyr, v0=0.0)
        gyr_el = ckt_g.add_hall_gyrator("Hall_Gyr", 1, 0, 2, 0, g_hall=g_hall_signed, g_diag=0.0)
        tr_g = DiscreteGradientMNASolver(ckt_g).simulate(t_end=80.0e-6, num_steps=1600)
        rp_g = EmergentConservationObserver.observe(ckt_g, tr_g)
        return gyr_el, ckt_g, tr_g, rp_g

    gyr_plus, ckt_gp, tr_gp, rp_gp = _run_hall_resonator(+gh_gyr)
    _, ckt_gm, tr_gm, rp_gm = _run_hall_resonator(-gh_gyr)
    assert len(ckt_gp.inductors) == 0 and len(ckt_gm.inductors) == 0

    l_eff_gyr = gyr_plus.synthesized_inductance(c2_gyr)
    ckt_lc_ref = AxiomaticCircuit()
    ckt_lc_ref.add_capacitor("C1_ref", 1, 0, capacitance=c1_gyr, v0=v0_gyr)
    ckt_lc_ref.add_inductor("L_eff_ref", 1, 0, inductance=l_eff_gyr, i0=0.0)
    tr_lc_ref = DiscreteGradientMNASolver(ckt_lc_ref).simulate(t_end=80.0e-6, num_steps=1600)
    rp_lc_ref = EmergentConservationObserver.observe(ckt_lc_ref, tr_lc_ref)

    v1_gp = tr_gp.v_C[:, 0]
    v2_gp = tr_gp.v_C[:, 1]
    v1_gm = tr_gm.v_C[:, 0]
    v2_gm = tr_gm.v_C[:, 1]
    v1_lc = tr_lc_ref.v_C[:, 0]
    gyr_vs_lc_err = float(np.max(np.abs(v1_gp - v1_lc)))
    gyr_curr_vs_il_err = float(np.max(np.abs(tr_gp.i_gyr_ports[:, 0, 0] - tr_lc_ref.i_L[:, 0])))
    onsager_even_err = float(np.max(np.abs(v1_gp - v1_gm)))
    onsager_odd_err = float(np.max(np.abs(v2_gp + v2_gm)))

    # Measure emergent resonance frequency from rising zero-crossings of v1_gp
    zc_times_33: List[float] = []
    for k_z in range(len(v1_gp) - 1):
        if v1_gp[k_z] <= 0.0 < v1_gp[k_z + 1]:
            frac = float(-v1_gp[k_z] / (v1_gp[k_z + 1] - v1_gp[k_z]))
            zc_times_33.append(float(tr_gp.t[k_z] + frac * (tr_gp.t[k_z + 1] - tr_gp.t[k_z])))
    f0_analytic_33 = 1.0 / (2.0 * math.pi * math.sqrt(l_eff_gyr * c1_gyr))
    f0_meas_33 = (len(zc_times_33) - 1) / (zc_times_33[-1] - zc_times_33[0])
    freq_rel_err_33 = abs(f0_meas_33 - f0_analytic_33) / f0_analytic_33
    max_de_33 = max(rp_gp.max_abs_energy_error, rp_gm.max_abs_energy_error, rp_lc_ref.max_abs_energy_error)

    assert (
        rp_gp.emerged_within_tol
        and rp_gm.emerged_within_tol
        and rp_gp.Q_joule[-1] == 0.0
        and rp_gm.Q_joule[-1] == 0.0
        and gyr_vs_lc_err < 1.0e-13
        and gyr_curr_vs_il_err < 1.0e-15
        and onsager_even_err < 1.0e-14
        and onsager_odd_err < 1.0e-14
        and freq_rel_err_33 < 1.0e-4
        and max_de_33 < 1.0e-19
    )
    print(
        f"[PASS] Test 33 (Lossless Lorentz-Hall Gyrator Coil-less LC Synthesis & Onsager-Casimir Reversal): "
        f"L_eff={l_eff_gyr*1e3:.2f} mH (0 inductors!), f_0={f0_meas_33*1e-3:.4f} kHz "
        f"(rel err={freq_rel_err_33:.2e}), max |V_gyr - V_LC|={gyr_vs_lc_err:.2e} V, "
        f"Onsager |V1(+B)-V1(-B)|={onsager_even_err:.1e} V / |V2(+B)+V2(-B)|={onsager_odd_err:.1e} V, "
        f"Q_joule={rp_gp.Q_joule[-1]:.1e} J, max |dE|={max_de_33:.3e} J"
    )

    # 34. 3-Port Chiral Circulator Unitary Wave Routing & >280 dB Port-3 Isolation
    r0_circ = 50.0
    f_circ = 10.0e6
    vs_pk_circ = 0.20

    # Case A: Matched 50 Ohm terminations on all 3 ports -> 100% Port 1 -> Port 2, 0% Port 3
    ckt_c_mat = AxiomaticCircuit()
    ckt_c_mat.add_voltage_source(
        "Vs_port1", 1, 0, lambda t: vs_pk_circ * math.sin(2.0 * math.pi * f_circ * t)
    )
    ckt_c_mat.add_resistor("Rs_port1", 1, 2, r0_circ)
    ckt_c_mat.add_chiral_circulator("Circ_3P", 2, 0, 3, 0, 4, 0, r0_port=r0_circ, g_diag=0.0)
    ckt_c_mat.add_resistor("RL_port2", 3, 0, r0_circ)
    ckt_c_mat.add_resistor("RL_port3", 4, 0, r0_circ)
    tr_c_mat = DiscreteGradientMNASolver(ckt_c_mat).simulate(t_end=300.0e-9, num_steps=1200)
    rp_c_mat = EmergentConservationObserver.observe(ckt_c_mat, tr_c_mat)

    t_mid_cm = 0.5 * (tr_c_mat.t[:-1] + tr_c_mat.t[1:])
    vs_mid_cm = np.array([vs_pk_circ * math.sin(2.0 * math.pi * f_circ * float(tm)) for tm in t_mid_cm])
    vp1_mat = tr_c_mat.v_circ_ports_mid[:, 0, 0]
    vp2_mat = tr_c_mat.v_circ_ports_mid[:, 0, 1]
    vp3_mat = tr_c_mat.v_circ_ports_mid[:, 0, 2]
    iso_ratio_32 = float(np.max(np.abs(vp3_mat)) / np.max(np.abs(vp2_mat)))
    iso_db_32 = -20.0 * math.log10(max(1.0e-30, iso_ratio_32))
    p2_fwd_err = float(
        np.max(np.abs((vp2_mat ** 2) / r0_circ - (vs_mid_cm ** 2) / (4.0 * r0_circ)))
    ) / ((vs_pk_circ ** 2) / (4.0 * r0_circ))

    # Case B: Reactive RC mismatch at Port 2 -> reflected wave b_2 routed 100% to Port 3, zero return to Port 1!
    ckt_c_ref = AxiomaticCircuit()
    ckt_c_ref.add_voltage_source(
        "Vs_port1_r", 1, 0, lambda t: vs_pk_circ * math.sin(2.0 * math.pi * f_circ * t)
    )
    ckt_c_ref.add_resistor("Rs_port1_r", 1, 2, r0_circ)
    ckt_c_ref.add_chiral_circulator("Circ_3P_r", 2, 0, 3, 0, 4, 0, r0_port=r0_circ, g_diag=0.0)
    ckt_c_ref.add_resistor("R_mis_port2", 3, 0, 200.0)
    ckt_c_ref.add_capacitor("C_mis_port2", 3, 0, capacitance=320.0e-12, v0=0.0)
    ckt_c_ref.add_resistor("RL_port3_r", 4, 0, r0_circ)
    tr_c_ref = DiscreteGradientMNASolver(ckt_c_ref).simulate(t_end=300.0e-9, num_steps=1200)
    rp_c_ref = EmergentConservationObserver.observe(ckt_c_ref, tr_c_ref)

    vp1_ref = tr_c_ref.v_circ_ports_mid[:, 0, 0]
    vp2_ref = tr_c_ref.v_circ_ports_mid[:, 0, 1]
    vp3_ref = tr_c_ref.v_circ_ports_mid[:, 0, 2]
    ip1_ref = tr_c_ref.i_circ_ports_mid[:, 0, 0]
    ip2_ref = tr_c_ref.i_circ_ports_mid[:, 0, 1]
    b1_back_err = float(np.max(np.abs(0.5 * (vp1_ref - r0_circ * ip1_ref))))
    b2_reflected = 0.5 * (vp2_ref + r0_circ * ip2_ref)
    p3_routing_err = float(np.max(np.abs(vp3_ref - b2_reflected)))
    vp3_ref_pk = float(np.max(np.abs(vp3_ref)))
    max_de_34 = max(rp_c_mat.max_abs_energy_error, rp_c_ref.max_abs_energy_error)

    assert (
        rp_c_mat.emerged_within_tol
        and rp_c_ref.emerged_within_tol
        and iso_ratio_32 < 1.0e-14
        and iso_db_32 > 280.0
        and p2_fwd_err < 1.0e-13
        and b1_back_err < 1.0e-15
        and p3_routing_err < 1.0e-15
        and vp3_ref_pk > 0.05
        and max_de_34 < 1.0e-18
    )
    print(
        f"[PASS] Test 34 (3-Port Chiral Circulator Unitary Wave Routing & Port-3 Isolation): "
        f"|V_3/V_2|={iso_ratio_32:.2e} ({iso_db_32:.1f} dB > 280 dB isolation!), "
        f"P_2 match err={p2_fwd_err:.2e}, RC-mismatch V_3_pk={vp3_ref_pk*1e3:.2f} mV "
        f"(|V_3 - b_2|={p3_routing_err:.1e} V, Port-1 back-refl={b1_back_err:.1e} V), "
        f"max |dE|={max_de_34:.3e} J"
    )

    # 35. Sub-Ambient Peltier-Thomson Thermoelectric Cooler (T_cold < 265 K) & Reversible Entropy Cancellation
    ckt_tec = AxiomaticCircuit()
    # Optimal Ioffe current drive for Bi2Te3 micro-TEC (alpha_S = 220 uV/K, alpha_thomson = 1.2e-7 V/K^2)
    ckt_tec.add_voltage_source("V_tec_drv", 1, 0, lambda t: 0.092)
    ckt_tec.add_resistor("R_tec_lead", 1, 2, 0.04)
    tec_mod = ckt_tec.add_thermoelectric_module(
        "Bi2Te3_TEC",
        2,
        0,
        alpha_seebeck=220.0e-6,
        r_elec=0.15,
        k_therm=1.25e-4,
        c_th=4.0e-7,
        t_amb=300.0,
        t0=300.0,
        alpha_thomson=1.2e-7,
    )
    tr_tec = DiscreteGradientMNASolver(ckt_tec).simulate(t_end=16.0e-3, num_steps=1600)
    rp_tec = EmergentConservationObserver.observe(ckt_tec, tr_tec)

    t_cold_end = float(tr_tec.t_te[-1, 0])
    dt_chill = tec_mod.t_amb - t_cold_end
    u_th_end_tec = float(rp_tec.U_thermal[-1])
    min_ds_tec = float(np.min(rp_tec.dS_clausius_step))

    assert (
        rp_tec.emerged_within_tol
        and rp_tec.max_abs_energy_error < 1.0e-17
        and t_cold_end < 265.0
        and dt_chill > 35.0
        and u_th_end_tec < 0.0
        and min_ds_tec > 0.0
        and rp_tec.S_clausius[-1] > 0.0
    )
    print(
        f"[PASS] Test 35 (Sub-Ambient Peltier-Thomson Thermoelectric Cooler & Clausius Positivity): "
        f"T_cold={t_cold_end:.2f} K (chilled -{dt_chill:.2f} K below T_amb={tec_mod.t_amb:.1f} K!), "
        f"U_thermal={u_th_end_tec*1e6:.2f} uJ < 0, min(dS_step)={min_ds_tec:.3e} J/K > 0, "
        f"max |dE|={rp_tec.max_abs_energy_error:.3e} J"
    )

    # 36. Seebeck Thermoelectric Generator Waste-Heat Harvesting (P_heat = 2.5 W) & Carnot Bound
    p_waste_heat = 2.50  # 2.5 W continuous thermal heat source
    r_teg_load = 2.80
    ckt_teg = AxiomaticCircuit()
    # Connect n_pos=0, n_neg=1 so hot-side Seebeck EMF charges node 1 positively!
    teg_mod = ckt_teg.add_thermoelectric_module(
        "Bi2Te3_TEG_64",
        0,
        1,
        alpha_seebeck=0.014,
        r_elec=2.40,
        k_therm=0.012,
        c_th=2.5e-7,
        t_amb=300.0,
        t0=300.0,
        alpha_thomson=5.0e-6,
        p_heat_fn=lambda t: p_waste_heat,
    )
    ckt_teg.add_capacitor("C_teg_smooth", 1, 0, capacitance=1.0e-6, v0=0.0)
    ckt_teg.add_resistor("R_teg_load", 1, 0, r_teg_load)

    tr_teg = DiscreteGradientMNASolver(ckt_teg).simulate(t_end=200.0e-6, num_steps=800)
    rp_teg = EmergentConservationObserver.observe(ckt_teg, tr_teg)

    t_hot_ss = float(tr_teg.t_te[-1, 0])
    v_dc_teg = float(tr_teg.v_C[-1, 0])
    p_dc_harv = (v_dc_teg * v_dc_teg) / r_teg_load
    eta_teg = p_dc_harv / p_waste_heat
    eta_carnot = (t_hot_ss - teg_mod.t_amb) / t_hot_ss
    min_ds_teg = float(np.min(rp_teg.dS_clausius_step))

    assert (
        rp_teg.emerged_within_tol
        and rp_teg.max_abs_energy_error < 1.0e-17
        and rp_teg.W_source[-1] == 0.0
        and abs(rp_teg.W_thermal_ext[-1] - p_waste_heat * 200.0e-6) < 1.0e-16
        and t_hot_ss > 380.0
        and v_dc_teg > 0.65
        and p_dc_harv > 0.15
        and 0.0 < eta_teg < eta_carnot
        and min_ds_teg > 0.0
    )
    print(
        f"[PASS] Test 36 (Seebeck Thermoelectric Waste-Heat Generator & Carnot Efficiency Bound): "
        f"P_heat={p_waste_heat:.2f} W -> T_hot={t_hot_ss:.2f} K, V_DC={v_dc_teg:.4f} V, "
        f"P_DC={p_dc_harv*1e3:.2f} mW (eta_TEG={eta_teg*100:.2f}% < eta_Carnot={eta_carnot*100:.2f}%), "
        f"min(dS_step)={min_ds_teg:.3e} J/K > 0, max |dE|={rp_teg.max_abs_energy_error:.3e} J"
    )




if __name__ == "__main__":
    run_verification_suite()
