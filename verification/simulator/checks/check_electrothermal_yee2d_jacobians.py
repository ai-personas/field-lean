#!/usr/bin/env python3
"""
Turn 6 Analytical Jacobian & Discrete Thermodynamic Conservation Oracle Suite
=============================================================================
Subagent 6: Coupled Electro-Thermal + 2D Yee MNA Residual & Analytical Jacobian Oracle Architect

Audits against BOTH an 80-digit `decimal.Decimal` oracle AND central finite differences
(`eps = 1e-7` 2-point central FD + 6th-order Richardson central FD in pure `float64`)
the exact coupled Implicit-Midpoint / Discrete-Gradient Newton-Raphson MNA equations
and analytical Jacobians for:

  1. Cancellation-Free Logarithmic Mean Temperature T_ln(T0, T1) & d(T_ln)/dT1:
     - Exact hyperbolic-artanh variable u = (T1 - T0) / (T1 + T0) in (-1, 1)
     - Division-by-zero-free series T_ln = (T0 + T1) / (2 * S(u)) and derivative
       d(T_ln)/dT1 = ((1 - u^2)^(-1) - S'(u)) / (2 * S(u)^2)
     - Exact symmetric positive-argument log1p evaluation for larger |u|
     - Verified < 1e-15 relative error vs 80-digit Decimal across |T1 - T0| in [0, 500 K]
     - Discrete Clausius-Duhem Second Law entropy production verification

  2. Positivity Limiter `thermoTlim(T_new, T_old, T_min=5.0)` & Coupled Electro-Thermal Stamps:
     - `thermoTlim`: C^1-smooth rational cryogenic floor barrier + logarithmic upward step limiter
       guaranteeing T_lim > T_min = 5.0 K > 0 for all trial steps while preserving exact Newton
       quadratic convergence near the root.
     - `ThermoResistor` (PTC metallic / BaTiO3 polymeric switch & NTC Arrhenius thermistor):
       Exact 3x3 coupled MNA residual and Jacobian wrt (phi_u_bar, phi_v_bar, T1), verified to
       < 1e-15 vs 80-digit Decimal and < 1e-12 vs central FD.
     - `ThermoCurieInductor` (Brillouin-Weiss tanh core with Curie transition theta_C(T)):
       Legendre magnetic stored energy U_mag(i, T) = 0.5*L_inf*i^2 + E0*theta_C(T)*g(i) with
       g(i) = (i/I_sat)*tanh(i/I_sat) - ln(cosh(i/I_sat)) (proven vs co-energy ln(cosh)),
       2-zone globally cancellation-free discrete gradient i_bar(i0, i1; theta_bar) and partial
       derivatives di_bar/di1 and di_bar/d(theta_bar), exact magnetocaloric term
       Q_mc = (E0*g_bar - Phi0*s_bar*i_bar)*(theta_C(T1) - theta_C(T0)), exact 2x2 internal
       Jacobian wrt (i1, T1) and full 4x4 coupled MNA Jacobian wrt (phi_u_bar, phi_v_bar, i1, T1).

  3. Coupled 2D TM_z Yee Electromagnetic Waveguide Grid + Electro-Thermal MNA System:
     - Exact staggered (E_z, H_x, H_y) LC-incidence MNA formulation coupled at an interior port
       to `ThermoResistor` + `ThermoCurieInductor`.
     - Full assembled MNA Jacobian verified (< 1e-12 vs central FD), damped Newton convergence
       to ||F||_inf < 1e-14, and exact Discrete Poynting + Magnetocaloric + Thermal First-Law
       Energy Conservation (< 1e-15 J float64).
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from decimal import Decimal, getcontext
from typing import Callable, Sequence, Tuple

import numpy as np

# Configure 80-digit Decimal precision for the exact arithmetic oracle
getcontext().prec = 80


# =============================================================================
# 0. Precomputed High-Precision Taylor Coefficients (for h - tanh(h))
# =============================================================================

def _compute_h_minus_tanh_coeffs(num_terms: int = 16) -> Tuple[float, ...]:
    """
    Computes exact float64 Maclaurin coefficients for:
        h - tanh(h) = h^3 * sum_{k=0}^{num_terms-1} c_k * h^{2k}
    using 80-digit Decimal Cauchy product recurrence from tanh'(h) = 1 - tanh^2(h).
    """
    c = {1: Decimal(1)}
    for k in range(1, num_terms + 1):
        acc = sum(c[2 * j - 1] * c[2 * k - 2 * j + 1] for j in range(1, k + 1))
        c[2 * k + 1] = -acc / Decimal(2 * k + 1)
    return tuple(float(-c[2 * k + 1]) for k in range(1, num_terms + 1))


_H_MINUS_TANH_COEFFS: Tuple[float, ...] = _compute_h_minus_tanh_coeffs(16)
_TLN_INV_ODD: Tuple[float, ...] = tuple(1.0 / (2 * k + 1) for k in range(17))
_TLN_DERIV_COEFFS: Tuple[float, ...] = tuple((2.0 * k) / (2 * k + 1) for k in range(1, 17))


# =============================================================================
# 1. Cancellation-Free Logarithmic Mean Temperature T_ln(T0, T1) & Derivatives
# =============================================================================

def log_mean_temp_and_deriv(
    T0: float,
    T1: float,
    u_tol_T: float = 1.0e-3,
    u_tol_dT: float = 0.20,
) -> Tuple[float, float]:
    """
    Evaluates the logarithmic mean temperature T_ln(T0, T1) and its exact partial
    derivative d(T_ln)/dT1 for T0 > 0, T1 > 0 with < 1e-15 relative error globally.

    Mathematical Formulation:
      Let u = (T1 - T0) / (T1 + T0) in (-1, 1), and S(u) = sum_{k=0}^inf u^{2k} / (2k + 1).
      Since ln(T1 / T0) = ln((1 + u)/(1 - u)) = 2 * u * S(u):
          T_ln(T0, T1) = (T0 + T1) / (2 * S(u))    [100% division-by-zero-free at u = 0!]

      Differentiating wrt T1 using du/dT1 = (1 - u) / (T0 + T1) and the exact identity
      S(u) + u * S'(u) = (u * S(u))' = (artanh(u))' = 1 / (1 - u^2):
          d(T_ln)/dT1 = [ S(u) - (1 - u) * S'(u) ] / (2 * S(u)^2)
                      = [ 1 / (1 - u^2) - S'(u) ] / (2 * S(u)^2)

      For large |u|:
          L = log1p((T1 - T0)/T0)          if T1 >= T0
              -log1p((T0 - T1)/T1)         if T1 <  T0   [strictly positive argument!]
          T_ln        = (T1 - T0) / L
          d(T_ln)/dT1 = (T1 * L - (T1 - T0)) / (T1 * L^2)

    Conditioning Note:
      - T_ln switches from series to symmetric positive-argument log1p at |u| = u_tol_T (1e-3).
      - In float64, (T1 * L - dT) / (T1 * L^2) amplifies the 0.5-ULP rounding of L by
        kappa = 1 / (2*|u|) (~500x at |u| = 1e-3, giving ~2.4e-13). Using the 16-term series
        up to |u| < u_tol_dT = 0.20 (where 0.20^34 / 35 = 4.9e-26 << eps_mach) yields
        < 4.5e-16 (< 2 ULPs) relative error across ALL (T0, T1)!
    """
    if T0 <= 0.0 or T1 <= 0.0:
        raise ValueError(f"Temperatures must be strictly positive (got T0={T0}, T1={T1}).")

    sT = T0 + T1
    dT = T1 - T0
    u = dT / sT
    au = abs(u)

    if au < max(u_tol_T, u_tol_dT):
        u2 = u * u
        S = 0.0
        for c in reversed(_TLN_INV_ODD):
            S = S * u2 + c
    else:
        u2 = 0.0
        S = 1.0

    if au >= min(u_tol_T, u_tol_dT):
        L = math.log1p(dT / T0) if dT >= 0.0 else -math.log1p((-dT) / T1)
    else:
        L = 0.0

    if au < u_tol_T:
        t_ln = 0.5 * sT / S
    else:
        t_ln = dT / L

    if au < u_tol_dT:
        sp_div_u = 0.0
        for c in reversed(_TLN_DERIV_COEFFS):
            sp_div_u = sp_div_u * u2 + c
        sp = u * sp_div_u
        dt_ln_dT1 = (1.0 / (1.0 - u2) - sp) / (2.0 * S * S)
    else:
        dt_ln_dT1 = (T1 * L - dT) / (T1 * L * L)

    return t_ln, dt_ln_dT1


def oracle_log_mean_temp_and_deriv_decimal(
    T0_val: float | Decimal, T1_val: float | Decimal
) -> Tuple[Decimal, Decimal]:
    """80-digit Decimal reference oracle for T_ln(T0, T1) and d(T_ln)/dT1."""
    T0 = T0_val if isinstance(T0_val, Decimal) else Decimal(T0_val)
    T1 = T1_val if isinstance(T1_val, Decimal) else Decimal(T1_val)
    if T0 == T1:
        return T0, Decimal(1) / Decimal(2)
    u = (T1 - T0) / (T1 + T0)
    if abs(u) < Decimal("1e-8"):
        u2 = u * u
        S = Decimal(0)
        Sp_div_u = Decimal(0)
        u2k = Decimal(1)
        for k in range(50):
            S += u2k / Decimal(2 * k + 1)
            if k >= 1:
                Sp_div_u += (Decimal(2 * k) / Decimal(2 * k + 1)) * (u2k / u2)
            u2k *= u2
        Sp = u * Sp_div_u
        t_ln = (T0 + T1) / (Decimal(2) * S)
        dt1 = (Decimal(1) / (Decimal(1) - u2) - Sp) / (Decimal(2) * S * S)
        return t_ln, dt1
    L = (T1 / T0).ln()
    t_ln = (T1 - T0) / L
    dt1 = (T1 * L - (T1 - T0)) / (T1 * L * L)
    return t_ln, dt1


# =============================================================================
# 2. Cryogenic Positivity & Runaway Step Limiter `thermoTlim`
# =============================================================================

def thermoTlim(
    T_new: float,
    T_old: float,
    T_min: float = 5.0,
    max_up_factor: float = 1.5,
    min_up_span: float = 100.0,
) -> float:
    """
    C^1-smooth electro-thermal Newton step limiter (thermal analogue of SPICE3f5 `pnjlim`):
      1. Strict positivity / cryogenic floor (T_lim > T_min > 0 ALWAYS):
         Let delta_floor = max(T_old - T_min, 1e-12).
         If T_new - T_old < -0.5 * delta_floor:
             T_lim = T_min + 0.25 * delta_floor^2 / (T_old - T_new)
         Joins T_lim = T_new with exact C^0 value AND exact C^1 slope 1 at
         T_new = T_min + 0.5 * delta_floor, while staying strictly > T_min for all T_new -> -inf!
      2. Smooth logarithmic upward runaway limiter (prevents NTC exponential overshoot):
         Let dT_up = max(min_up_span, max_up_factor * T_old).
         If T_new - T_old > dT_up:
             T_lim = T_old + dT_up * (1 + log1p((T_new - T_old - dT_up) / dT_up))
         Joins T_lim = T_new with exact C^0 value AND exact C^1 slope 1 at T_new = T_old + dT_up.
      3. Exact identity T_lim == T_new on [-0.5 * delta_floor, +dT_up], preserving full
         quadratic Newton-Raphson convergence in the neighborhood of the solution.
    """
    if T_min <= 0.0:
        raise ValueError("T_min must be strictly positive.")
    t_base = max(T_old, T_min + 1.0e-9)
    delta_floor = t_base - T_min
    dT = T_new - t_base

    if dT < -0.5 * delta_floor:
        return T_min + (0.25 * delta_floor * delta_floor) / (-dT)

    dT_up = max(min_up_span, max_up_factor * t_base)
    if dT > dT_up:
        return t_base + dT_up * (1.0 + math.log1p((dT - dT_up) / dT_up))

    return T_new


# =============================================================================
# 3. Coupled Electro-Thermal `ThermoResistor` (PTC & NTC) MNA Stamp & 3x3 Jacobian
# =============================================================================

@dataclass(frozen=True)
class ThermoResistor:
    """
    Coupled 2-terminal + 1-thermal-state electro-thermal resistor between nodes (n_pos, n_neg).

    State / MNA Unknowns:
      x = (phi_u_bar, phi_v_bar, T1),  v_bar = phi_u_bar - phi_v_bar,  T_bar = 0.5 * (T0 + T1).

    Coupled MNA Residual Equations:
      F_u(phi_u_bar, phi_v_bar, T1) = +G(T_bar) * v_bar
      F_v(phi_u_bar, phi_v_bar, T1) = -G(T_bar) * v_bar
      f_T(phi_u_bar, phi_v_bar, T1) = C_th * (T1 - T0)
                                      + dt * G_th * (T_ln(T0, T1) - T_amb)
                                      - dt * G(T_bar) * v_bar^2  = 0
    where G(T) = 1 / R(T) > 0 and dG(T_bar)/dT1 = -0.5 * R'(T_bar) / R(T_bar)^2.
    """
    name: str
    n_pos: int
    n_neg: int
    c_th: float
    g_th: float
    t_amb: float
    r_and_dr_fn: Callable[[float], Tuple[float, float]]
    r_and_dr_dec_fn: Callable[[Decimal], Tuple[Decimal, Decimal]]

    @classmethod
    def ptc_metallic(
        cls,
        name: str,
        n_pos: int,
        n_neg: int,
        r0: float,
        t_ref: float,
        alpha: float,
        c_th: float,
        g_th: float,
        t_amb: float,
        r_floor: float = 1.0e-3,
        t_switch: float | None = None,
        r_jump: float = 0.0,
        dt_switch: float = 15.0,
    ) -> "ThermoResistor":
        """
        Positive Temperature Coefficient (PTC) resistor supporting both metallic RTD conduction
        and optional BaTiO3 / polymeric resettable-fuse Curie resistance jump:
            R(T) = r_floor + r0 * exp(alpha * (T - T_ref))
                   + 0.5 * r_jump * (1 + tanh((T - T_switch) / dt_switch)).
        Strictly positive R(T) > 0 and R'(T) > 0 for ALL T > 0!
        """
        def r_and_dr(T: float) -> Tuple[float, float]:
            arg = alpha * (T - t_ref)
            e_part = r0 * math.exp(min(arg, 500.0))
            r_val = r_floor + e_part
            dr_val = alpha * e_part
            if t_switch is not None and r_jump > 0.0:
                x = (T - t_switch) / dt_switch
                ax = abs(x)
                em = math.exp(-ax) if ax < 350.0 else 0.0
                sech = (2.0 * em) / (1.0 + em * em)
                r_val += 0.5 * r_jump * (1.0 + math.tanh(x))
                dr_val += (0.5 * r_jump / dt_switch) * (sech * sech)
            return r_val, dr_val

        def r_and_dr_dec(T: Decimal) -> Tuple[Decimal, Decimal]:
            r0_d, tref_d, a_d, rf_d = Decimal(r0), Decimal(t_ref), Decimal(alpha), Decimal(r_floor)
            e_part = r0_d * (a_d * (T - tref_d)).exp()
            r_val = rf_d + e_part
            dr_val = a_d * e_part
            if t_switch is not None and r_jump > 0.0:
                ts_d, rj_d, dts_d = Decimal(t_switch), Decimal(r_jump), Decimal(dt_switch)
                x = (T - ts_d) / dts_d
                e2 = (-Decimal(2) * abs(x)).exp()
                th = (Decimal(1) - e2) / (Decimal(1) + e2)
                if x < 0:
                    th = -th
                em = (-abs(x)).exp()
                sech = (Decimal(2) * em) / (Decimal(1) + em * em)
                r_val += Decimal("0.5") * rj_d * (Decimal(1) + th)
                dr_val += (Decimal("0.5") * rj_d / dts_d) * (sech * sech)
            return r_val, dr_val

        return cls(name, n_pos, n_neg, c_th, g_th, t_amb, r_and_dr, r_and_dr_dec)

    @classmethod
    def ntc_arrhenius(
        cls,
        name: str,
        n_pos: int,
        n_neg: int,
        r0: float,
        t_ref: float,
        b_param: float,
        c_th: float,
        g_th: float,
        t_amb: float,
        r_inf: float = 0.05,
    ) -> "ThermoResistor":
        """
        Negative Temperature Coefficient (NTC) semiconductor thermistor (Arrhenius / B-parameter):
            R(T)  = R_inf + R0 * exp(B * (1/T - 1/T_ref))
            R'(T) = -(B / T^2) * R0 * exp(B * (1/T - 1/T_ref)) < 0.
        """
        def r_and_dr(T: float) -> Tuple[float, float]:
            arg = b_param * ((1.0 / T) - (1.0 / t_ref))
            therm = r0 * math.exp(min(arg, 500.0))
            return r_inf + therm, -(b_param / (T * T)) * therm

        def r_and_dr_dec(T: Decimal) -> Tuple[Decimal, Decimal]:
            r0_d, tref_d, b_d, rinf_d = Decimal(r0), Decimal(t_ref), Decimal(b_param), Decimal(r_inf)
            therm = r0_d * (b_d * (Decimal(1) / T - Decimal(1) / tref_d)).exp()
            return rinf_d + therm, -(b_d / (T * T)) * therm

        return cls(name, n_pos, n_neg, c_th, g_th, t_amb, r_and_dr, r_and_dr_dec)

    def conductance_and_dT(self, T_bar: float) -> Tuple[float, float]:
        """Returns (G(T_bar), G'(T_bar)) where G(T) = 1 / R(T) and G'(T) = -R'(T) / R(T)^2."""
        r_val, dr_val = self.r_and_dr_fn(T_bar)
        g_val = 1.0 / r_val
        dg_dT = -dr_val * (g_val * g_val)
        return g_val, dg_dT

    def residual_and_jacobian_3x3(
        self,
        phi_u: float,
        phi_v: float,
        T1: float,
        T0: float,
        dt: float,
    ) -> Tuple[np.ndarray, np.ndarray]:
        """
        Evaluates F = [F_u, F_v, f_T]^T and its exact 3x3 analytical Jacobian wrt (phi_u, phi_v, T1).
        """
        v_bar = phi_u - phi_v
        T_bar = 0.5 * (T0 + T1)
        g_val, dg_dTbar = self.conductance_and_dT(T_bar)
        dg_dT1 = 0.5 * dg_dTbar
        t_ln, dt_ln_dT1 = log_mean_temp_and_deriv(T0, T1)

        i_bar = g_val * v_bar
        f_T = (
            self.c_th * (T1 - T0)
            + dt * self.g_th * (t_ln - self.t_amb)
            - dt * g_val * (v_bar * v_bar)
        )
        F = np.array([i_bar, -i_bar, f_T], dtype=np.float64)

        di_dT1 = dg_dT1 * v_bar
        dfT_dv = -2.0 * dt * i_bar
        dfT_dT1 = self.c_th + dt * self.g_th * dt_ln_dT1 - dt * dg_dT1 * (v_bar * v_bar)

        J = np.array(
            [
                [+g_val, -g_val, +di_dT1],
                [-g_val, +g_val, -di_dT1],
                [dfT_dv, -dfT_dv, dfT_dT1],
            ],
            dtype=np.float64,
        )
        return F, J

    def oracle_decimal_3x3(
        self,
        phi_u_f: float | Decimal,
        phi_v_f: float | Decimal,
        T1_f: float | Decimal,
        T0_f: float | Decimal,
        dt_f: float | Decimal,
    ) -> Tuple[list[Decimal], list[list[Decimal]]]:
        """80-digit Decimal exact residual and analytical Jacobian oracle."""
        pu = phi_u_f if isinstance(phi_u_f, Decimal) else Decimal(phi_u_f)
        pv = phi_v_f if isinstance(phi_v_f, Decimal) else Decimal(phi_v_f)
        T1 = T1_f if isinstance(T1_f, Decimal) else Decimal(T1_f)
        T0 = T0_f if isinstance(T0_f, Decimal) else Decimal(T0_f)
        dt = dt_f if isinstance(dt_f, Decimal) else Decimal(dt_f)
        c_th, g_th, t_amb = Decimal(self.c_th), Decimal(self.g_th), Decimal(self.t_amb)

        v_bar = pu - pv
        T_bar = Decimal("0.5") * (T0 + T1)
        r_val, dr_val = self.r_and_dr_dec_fn(T_bar)
        g_val = Decimal(1) / r_val
        dg_dT1 = -Decimal("0.5") * dr_val * g_val * g_val
        t_ln, dt_ln_dT1 = oracle_log_mean_temp_and_deriv_decimal(T0, T1)

        i_bar = g_val * v_bar
        f_T = c_th * (T1 - T0) + dt * g_th * (t_ln - t_amb) - dt * g_val * v_bar * v_bar
        F_dec = [i_bar, -i_bar, f_T]

        di_dT1 = dg_dT1 * v_bar
        dfT_dv = -Decimal(2) * dt * i_bar
        dfT_dT1 = c_th + dt * g_th * dt_ln_dT1 - dt * dg_dT1 * v_bar * v_bar
        J_dec = [
            [+g_val, -g_val, +di_dT1],
            [-g_val, +g_val, -di_dT1],
            [dfT_dv, -dfT_dv, dfT_dT1],
        ]
        return F_dec, J_dec


# =============================================================================
# 4. Coupled Magnetocaloric `ThermoCurieInductor` MNA Stamp & 2x2 / 4x4 Jacobians
# =============================================================================

def _core_u_tanh(x: float) -> float:
    """
    Overflow-safe, cancellation-free Legendre magnetic dipole energy density:
        g_core(x) = x * tanh(x) - ln(cosh(x)) >= 0,
    satisfying g_core'(x) = x * sech^2(x).
    """
    ax = abs(x)
    if ax < 1.0e-2:
        x2 = x * x
        return x2 * (0.5 + x2 * (-0.25 + x2 * ((1.0 / 9.0) - (17.0 / 360.0) * x2 + (31.0 / 1260.0) * x2 * x2)))
    if ax <= 1.5:
        sh = math.sinh(ax)
        return ax * math.tanh(ax) - 0.5 * math.log1p(sh * sh)
    if ax > 26.0:
        return math.log(2.0)
    e2 = math.exp(-2.0 * ax)
    return math.log(2.0) - (2.0 * ax * e2) / (1.0 + e2) - math.log1p(e2)


def _h_minus_tanh(h: float) -> float:
    """Evaluates h - tanh(h) with < 2-ULP relative accuracy across all h in R."""
    if abs(h) <= 0.25:
        h2 = h * h
        acc = 0.0
        for c in reversed(_H_MINUS_TANH_COEFFS):
            acc = acc * h2 + c
        return (h * h2) * acc
    return h - math.tanh(h)


def _artanh_over_z_minus_1_small(z: float) -> float:
    """Evaluates artanh(z)/z - 1 = sum_{k=1}^{16} z^{2k}/(2k+1) for |z| < 0.25."""
    z2 = z * z
    acc = 0.0
    for k in range(16, 0, -1):
        acc = acc * z2 + 1.0 / (2 * k + 1)
    return z2 * acc


def tanh_curie_discrete_grad_and_partials(
    i0: float,
    i1: float,
    theta_bar: float,
    l_inf: float,
    phi_sat_0: float,
    i_sat: float,
) -> Tuple[float, float, float]:
    """
    Globally cancellation-free 2-zone hyperbolic decomposition for the fixed-theta_bar
    discrete-gradient current and BOTH partial derivatives (di_bar/di1, di_bar/dtheta_bar):

      Phi(i, theta) = L_inf * i + Phi_0 * theta * tanh(i / I_sat)
      U(i, theta)   = 0.5 * L_inf * i^2 + E_0 * theta * [x * tanh(x) - ln(cosh(x))],  E_0 = Phi_0 * I_sat
      i_bar(i0, i1; theta_bar) = [U(i1, theta_bar) - U(i0, theta_bar)]
                                 / [Phi(i1, theta_bar) - Phi(i0, theta_bar)].
    """
    di = i1 - i0
    im = 0.5 * (i0 + i1)
    if di == 0.0:
        return i0, 0.5, 0.0

    inv_is = 1.0 / i_sat
    e0 = phi_sat_0 * i_sat
    xm = im * inv_is
    h = 0.5 * di * inv_is

    axm = abs(xm)
    atm = math.tanh(axm)
    em = math.exp(-axm) if axm < 350.0 else 0.0
    sech_m = (2.0 * em) / (1.0 + em * em)
    sig_m = sech_m * sech_m

    th_h = math.tanh(h)
    th_h2 = th_h * th_h
    ah = abs(h)
    eh = math.exp(-ah) if ah < 350.0 else 0.0
    sech_h = (2.0 * eh) / (1.0 + eh * eh)
    sig_h = sech_h * sech_h

    D = sig_h + sig_m * th_h2
    ds = (2.0 * sig_m * th_h) / D
    dphi = l_inf * di + (phi_sat_0 * theta_bar) * ds

    if xm == 0.0 or sig_m == 0.0:
        R = 0.0
    elif axm <= 1.0:
        tm = atm if xm >= 0.0 else -atm
        w = tm * th_h
        aw = abs(w)
        if aw < 0.25:
            sm1_w = _artanh_over_z_minus_1_small(w)
        else:
            art_aw = 0.5 * math.log1p((2.0 * aw) / (1.0 - aw))
            sm1_w = (art_aw / aw) - 1.0
        R = 2.0 * e0 * tm * (_h_minus_tanh(h) - (h * sig_m * th_h2) / D - th_h * sm1_w)
    else:
        one_p_tm = 1.0 + atm
        P = one_p_tm * sig_h + sig_m * th_h2
        Q = P + atm * sig_m * th_h2
        h_mt = _h_minus_tanh(h)
        hP_m_sig_th = sig_h * one_p_tm * (h_mt + atm * th_h) + sig_m * th_h2 * h_mt
        bracket = -(h_mt * P + atm * th_h2 * hP_m_sig_th) / (P * Q)
        z = (sig_m * th_h) / P
        az = abs(z)
        if az < 0.25:
            z_sm1 = z * _artanh_over_z_minus_1_small(z)
        else:
            ath = abs(th_h)
            p_minus_num = sig_h * (one_p_tm - (sig_m * ath) / (1.0 + ath))
            art_az = 0.5 * math.log1p((2.0 * sig_m * ath) / p_minus_num)
            z_sm1 = (art_az - az) if z >= 0.0 else -(art_az - az)
        hs_minus_art = sig_m * bracket + z_sm1
        if xm < 0.0:
            hs_minus_art = -hs_minus_art
        R = 2.0 * e0 * hs_minus_art

    ibar_corr = (theta_bar * R) / dphi
    ibar = im + ibar_corr

    ax1 = abs(i1 * inv_is)
    e1 = math.exp(-ax1) if ax1 < 350.0 else 0.0
    sech1 = (2.0 * e1) / (1.0 + e1 * e1)
    dphi1 = l_inf + (phi_sat_0 * theta_bar * inv_is) * (sech1 * sech1)

    dib_di1 = dphi1 * (0.5 * di - ibar_corr) / dphi
    dib_dtheta = (l_inf * di * R) / (dphi * dphi)
    return ibar, dib_di1, dib_dtheta


@dataclass(frozen=True)
class ThermoCurieInductor:
    """
    Coupled Ferromagnetic Curie-Transition Inductor with Exact Bilinear Magnetocaloric Coupling.

    Constitutive Laws:
      Phi(i, T)   = L_inf * i + Phi_sat_0 * theta_C(T) * tanh(i / I_sat)
      U_mag(i, T) = 0.5 * L_inf * i^2 + Phi_sat_0 * I_sat * theta_C(T) * g(i / I_sat)
    where g(x) = x * tanh(x) - ln(cosh(x)) is the Legendre magnetic dipole energy density
    (matching Lean `uTanh` and Python `core_u`), NOT magnetic co-energy ln(cosh(x)).
    """
    name: str
    n_pos: int
    n_neg: int
    l_inf: float
    phi_sat_0: float
    i_sat: float
    t_curie: float
    dt_curie: float
    c_th: float
    g_th: float
    t_amb: float
    g_eddy: float = 0.0
    theta_min: float = 0.0

    def theta_and_deriv(self, T: float) -> Tuple[float, float]:
        z = (2.0 * (T - self.t_curie)) / self.dt_curie
        if z >= 0.0:
            ez = math.exp(-z) if z < 700.0 else 0.0
            sig = ez / (1.0 + ez)
        else:
            ez = math.exp(z) if z > -700.0 else 0.0
            sig = 1.0 / (1.0 + ez)
        span = 1.0 - self.theta_min
        theta = self.theta_min + span * sig
        dtheta = -span * (2.0 / self.dt_curie) * sig * (1.0 - sig)
        return theta, dtheta

    def theta_and_deriv_decimal(self, T: Decimal) -> Tuple[Decimal, Decimal]:
        tc = Decimal(self.t_curie)
        dtc = Decimal(self.dt_curie)
        tmin = Decimal(self.theta_min)
        z = (Decimal(2) * (T - tc)) / dtc
        if z >= 0:
            ez = (-z).exp()
            sig = ez / (Decimal(1) + ez)
        else:
            ez = z.exp()
            sig = Decimal(1) / (Decimal(1) + ez)
        span = Decimal(1) - tmin
        theta = tmin + span * sig
        dtheta = -span * (Decimal(2) / dtc) * sig * (Decimal(1) - sig)
        return theta, dtheta

    def flux(self, i: float, T: float) -> float:
        th, _ = self.theta_and_deriv(T)
        return self.l_inf * i + self.phi_sat_0 * th * math.tanh(i / self.i_sat)

    def magnetic_energy(self, i: float, T: float) -> float:
        th, _ = self.theta_and_deriv(T)
        e0 = self.phi_sat_0 * self.i_sat
        return 0.5 * self.l_inf * (i * i) + e0 * th * _core_u_tanh(i / self.i_sat)

    def magnetocaloric_heat(self, i0: float, i1: float, T0: float, T1: float) -> Tuple[float, float]:
        th0, _ = self.theta_and_deriv(T0)
        th1, _ = self.theta_and_deriv(T1)
        th_bar = 0.5 * (th0 + th1)
        i_bar, _, _ = tanh_curie_discrete_grad_and_partials(
            i0, i1, th_bar, self.l_inf, self.phi_sat_0, self.i_sat
        )
        inv_is = 1.0 / self.i_sat
        s_bar = 0.5 * (math.tanh(i0 * inv_is) + math.tanh(i1 * inv_is))
        g_bar = 0.5 * (_core_u_tanh(i0 * inv_is) + _core_u_tanh(i1 * inv_is))
        e0 = self.phi_sat_0 * self.i_sat
        q_mc = (e0 * g_bar - self.phi_sat_0 * s_bar * i_bar) * (th1 - th0)
        return i_bar, q_mc

    def residual_and_jacobian_4x4(
        self,
        phi_u: float,
        phi_v: float,
        i1: float,
        T1: float,
        i0: float,
        T0: float,
        dt: float,
    ) -> Tuple[np.ndarray, np.ndarray]:
        v_bar = phi_u - phi_v
        inv_is = 1.0 / self.i_sat
        e0 = self.phi_sat_0 * self.i_sat

        th0, _ = self.theta_and_deriv(T0)
        th1, dth1_dT1 = self.theta_and_deriv(T1)
        th_bar = 0.5 * (th0 + th1)
        dth_step = th1 - th0

        x0 = i0 * inv_is
        x1 = i1 * inv_is
        s0 = math.tanh(x0)
        s1 = math.tanh(x1)
        ax1 = abs(x1)
        e1 = math.exp(-ax1) if ax1 < 350.0 else 0.0
        sech1 = (2.0 * e1) / (1.0 + e1 * e1)
        ds1_di1 = inv_is * (sech1 * sech1)

        g0 = _core_u_tanh(x0)
        g1 = _core_u_tanh(x1)
        s_bar = 0.5 * (s0 + s1)
        g_bar = 0.5 * (g0 + g1)

        i_bar, dib_di1, dib_dthbar = tanh_curie_discrete_grad_and_partials(
            i0, i1, th_bar, self.l_inf, self.phi_sat_0, self.i_sat
        )
        dib_dT1 = 0.5 * dth1_dT1 * dib_dthbar

        phi0_flux = self.l_inf * i0 + self.phi_sat_0 * th0 * s0
        phi1_flux = self.l_inf * i1 + self.phi_sat_0 * th1 * s1

        psi_mc = e0 * g_bar - self.phi_sat_0 * s_bar * i_bar
        q_mc = psi_mc * dth_step

        dpsi_di1 = 0.5 * self.phi_sat_0 * ds1_di1 * (i1 - i_bar) - self.phi_sat_0 * s_bar * dib_di1
        dqmc_di1 = dpsi_di1 * dth_step
        dqmc_dT1 = (psi_mc - 0.5 * self.phi_sat_0 * s_bar * dth_step * dib_dthbar) * dth1_dT1

        t_ln, dt_ln_dT1 = log_mean_temp_and_deriv(T0, T1)

        i_eddy = self.g_eddy * v_bar
        q_eddy = dt * self.g_eddy * (v_bar * v_bar)

        i_tot = i_bar + i_eddy
        f_phi = (phi1_flux - phi0_flux) / dt - v_bar
        f_T = (
            self.c_th * (T1 - T0)
            + q_mc
            + dt * self.g_th * (t_ln - self.t_amb)
            - q_eddy
        )
        F = np.array([i_tot, -i_tot, f_phi, f_T], dtype=np.float64)

        dphi1_di1 = self.l_inf + self.phi_sat_0 * th1 * ds1_di1
        dphi1_dT1 = self.phi_sat_0 * s1 * dth1_dT1
        dq_eddy_dv = 2.0 * dt * self.g_eddy * v_bar

        J = np.array(
            [
                [+self.g_eddy, -self.g_eddy, +dib_di1, +dib_dT1],
                [-self.g_eddy, +self.g_eddy, -dib_di1, -dib_dT1],
                [-1.0, +1.0, dphi1_di1 / dt, dphi1_dT1 / dt],
                [
                    -dq_eddy_dv,
                    +dq_eddy_dv,
                    dqmc_di1,
                    self.c_th + dqmc_dT1 + dt * self.g_th * dt_ln_dT1,
                ],
            ],
            dtype=np.float64,
        )
        return F, J

    def branch_residual_and_jacobian_2x2(
        self,
        v_bar: float,
        i1: float,
        T1: float,
        i0: float,
        T0: float,
        dt: float,
    ) -> Tuple[np.ndarray, np.ndarray]:
        F4, J4 = self.residual_and_jacobian_4x4(v_bar, 0.0, i1, T1, i0, T0, dt)
        return F4[2:], J4[2:, 2:]

    def oracle_decimal_4x4(
        self,
        phi_u_f: float | Decimal,
        phi_v_f: float | Decimal,
        i1_f: float | Decimal,
        T1_f: float | Decimal,
        i0_f: float | Decimal,
        T0_f: float | Decimal,
        dt_f: float | Decimal,
    ) -> Tuple[list[Decimal], list[list[Decimal]], Decimal]:
        def dec_tanh(x: Decimal) -> Decimal:
            if abs(x) > Decimal(110):
                return Decimal(1) if x > 0 else Decimal(-1)
            e2 = (-Decimal(2) * abs(x)).exp()
            t = (Decimal(1) - e2) / (Decimal(1) + e2)
            return t if x >= 0 else -t

        def dec_core_u(x: Decimal) -> Decimal:
            ax = abs(x)
            if ax == 0:
                return Decimal(0)
            e2 = (-Decimal(2) * ax).exp()
            ln2 = Decimal(2).ln()
            return ln2 - (Decimal(2) * ax * e2) / (Decimal(1) + e2) - (Decimal(1) + e2).ln()

        pu = phi_u_f if isinstance(phi_u_f, Decimal) else Decimal(phi_u_f)
        pv = phi_v_f if isinstance(phi_v_f, Decimal) else Decimal(phi_v_f)
        i1 = i1_f if isinstance(i1_f, Decimal) else Decimal(i1_f)
        T1 = T1_f if isinstance(T1_f, Decimal) else Decimal(T1_f)
        i0 = i0_f if isinstance(i0_f, Decimal) else Decimal(i0_f)
        T0 = T0_f if isinstance(T0_f, Decimal) else Decimal(T0_f)
        dt = dt_f if isinstance(dt_f, Decimal) else Decimal(dt_f)

        L = Decimal(self.l_inf)
        P0 = Decimal(self.phi_sat_0)
        Is = Decimal(self.i_sat)
        E0 = P0 * Is
        c_th = Decimal(self.c_th)
        g_th = Decimal(self.g_th)
        t_amb = Decimal(self.t_amb)
        g_eddy = Decimal(self.g_eddy)

        v_bar = pu - pv
        th0, _ = self.theta_and_deriv_decimal(T0)
        th1, dth1_dT1 = self.theta_and_deriv_decimal(T1)
        th_bar = Decimal("0.5") * (th0 + th1)
        dth_step = th1 - th0

        x0, x1 = i0 / Is, i1 / Is
        s0, s1 = dec_tanh(x0), dec_tanh(x1)
        g0, g1 = dec_core_u(x0), dec_core_u(x1)
        s_bar = Decimal("0.5") * (s0 + s1)
        g_bar = Decimal("0.5") * (g0 + g1)

        e1 = (-abs(x1)).exp()
        sech1 = (Decimal(2) * e1) / (Decimal(1) + e1 * e1)
        ds1_di1 = (sech1 * sech1) / Is

        if i1 == i0:
            i_bar = i0
            dib_di1 = Decimal("0.5")
            dib_dthbar = Decimal(0)
        else:
            dphi_th = L * (i1 - i0) + P0 * th_bar * (s1 - s0)
            du_th = Decimal("0.5") * L * (i1 - i0) * (i1 + i0) + E0 * th_bar * (g1 - g0)
            i_bar = du_th / dphi_th
            dphi1_th = L + P0 * th_bar * ds1_di1
            dib_di1 = dphi1_th * (i1 - i_bar) / dphi_th
            dib_dthbar = (E0 * (g1 - g0) - P0 * (s1 - s0) * i_bar) / dphi_th

        dib_dT1 = Decimal("0.5") * dth1_dT1 * dib_dthbar

        phi0_flux = L * i0 + P0 * th0 * s0
        phi1_flux = L * i1 + P0 * th1 * s1
        u_mag0 = Decimal("0.5") * L * i0 * i0 + E0 * th0 * g0
        u_mag1 = Decimal("0.5") * L * i1 * i1 + E0 * th1 * g1

        psi_mc = E0 * g_bar - P0 * s_bar * i_bar
        q_mc = psi_mc * dth_step

        identity_err = (u_mag1 - u_mag0) - i_bar * (phi1_flux - phi0_flux) - q_mc

        dpsi_di1 = Decimal("0.5") * P0 * ds1_di1 * (i1 - i_bar) - P0 * s_bar * dib_di1
        dqmc_di1 = dpsi_di1 * dth_step
        dqmc_dT1 = (psi_mc - Decimal("0.5") * P0 * s_bar * dth_step * dib_dthbar) * dth1_dT1

        t_ln, dt_ln_dT1 = oracle_log_mean_temp_and_deriv_decimal(T0, T1)

        i_eddy = g_eddy * v_bar
        q_eddy = dt * g_eddy * v_bar * v_bar
        i_tot = i_bar + i_eddy
        f_phi = (phi1_flux - phi0_flux) / dt - v_bar
        f_T = c_th * (T1 - T0) + q_mc + dt * g_th * (t_ln - t_amb) - q_eddy

        dphi1_di1 = L + P0 * th1 * ds1_di1
        dphi1_dT1 = P0 * s1 * dth1_dT1
        dq_eddy_dv = Decimal(2) * dt * g_eddy * v_bar

        F_dec = [i_tot, -i_tot, f_phi, f_T]
        J_dec = [
            [+g_eddy, -g_eddy, +dib_di1, +dib_dT1],
            [-g_eddy, +g_eddy, -dib_di1, -dib_dT1],
            [-Decimal(1), +Decimal(1), dphi1_di1 / dt, dphi1_dT1 / dt],
            [-dq_eddy_dv, +dq_eddy_dv, dqmc_di1, c_th + dqmc_dT1 + dt * g_th * dt_ln_dT1],
        ]
        return F_dec, J_dec, identity_err


# =============================================================================
# 5. Coupled 2D TM_z Yee Electromagnetic Waveguide + Electro-Thermal MNA System
# =============================================================================

class Coupled2DYeeElectroThermalMNA:
    """
    2D TM_z Yee staggered grid (Nx x Ny electric potential nodes phi_{p,q} = E_{z,p,q} * d,
    (Nx-1)*Ny x-directed magnetic branches I_x = -H_y * dy, Nx*(Ny-1) y-directed magnetic
    branches I_y = +H_x * dx) coupled at port nodes to both a `ThermoResistor` AND a
    `ThermoCurieInductor`.
    """

    def __init__(
        self,
        nx: int,
        ny: int,
        dx: float,
        dy: float,
        d_height: float,
        eps_r: float,
        mu_r: float,
        thermo_res: ThermoResistor,
        curie_ind: ThermoCurieInductor,
        src_node: int = 0,
    ) -> None:
        self.nx = nx
        self.ny = ny
        self.n_nodes = nx * ny
        eps0 = 8.8541878128e-12
        mu0 = 4.0e-7 * math.pi

        self.c_cell = (eps0 * eps_r * dx * dy) / d_height
        self.lx_link = (mu0 * mu_r * d_height * dx) / dy
        self.ly_link = (mu0 * mu_r * d_height * dy) / dx

        links: list[Tuple[int, int, float]] = []
        for p in range(nx - 1):
            for q in range(ny):
                links.append((p * ny + q, (p + 1) * ny + q, self.lx_link))
        for p in range(nx):
            for q in range(ny - 1):
                links.append((p * ny + q, p * ny + (q + 1), self.ly_link))

        self.n_links = len(links)
        self.B_yee = np.zeros((self.n_nodes, self.n_links), dtype=np.float64)
        self.l_yee = np.zeros(self.n_links, dtype=np.float64)
        for k, (u, v, l_val) in enumerate(links):
            self.B_yee[u, k] = +1.0
            self.B_yee[v, k] = -1.0
            self.l_yee[k] = l_val

        self.thermo_res = thermo_res
        self.curie_ind = curie_ind
        self.src_node = src_node

        self.off_yee = self.n_nodes
        self.idx_tr_T = self.n_nodes + self.n_links
        self.idx_tci_i = self.idx_tr_T + 1
        self.idx_tci_T = self.idx_tr_T + 2
        self.dim = self.idx_tr_T + 3

    def eval_residual_and_jacobian(
        self,
        z: np.ndarray,
        phi0: np.ndarray,
        i_yee0: np.ndarray,
        T0_R: float,
        i0_L: float,
        T0_L: float,
        i_src_bar: float,
        dt: float,
    ) -> Tuple[np.ndarray, np.ndarray]:
        n = self.n_nodes
        m = self.n_links
        phi_bar = z[:n]
        i_yee_bar = z[n : n + m]
        T1_R = float(z[self.idx_tr_T])
        i1_L = float(z[self.idx_tci_i])
        T1_L = float(z[self.idx_tci_T])

        F = np.zeros(self.dim, dtype=np.float64)
        J = np.zeros((self.dim, self.dim), dtype=np.float64)

        g_cap = (2.0 * self.c_cell) / dt
        F[:n] += g_cap * (phi_bar - phi0)
        J[:n, :n] += g_cap * np.eye(n, dtype=np.float64)
        F[self.src_node] -= i_src_bar

        F[:n] += self.B_yee @ i_yee_bar
        F[n : n + m] = (2.0 / dt) * self.l_yee * (i_yee_bar - i_yee0) - (self.B_yee.T @ phi_bar)
        J[:n, n : n + m] = self.B_yee
        J[n : n + m, :n] = -self.B_yee.T
        J[n : n + m, n : n + m] = np.diag((2.0 / dt) * self.l_yee)

        tr = self.thermo_res
        pu_r = float(phi_bar[tr.n_pos]) if tr.n_pos >= 0 else 0.0
        pv_r = float(phi_bar[tr.n_neg]) if tr.n_neg >= 0 else 0.0
        F_tr, J_tr = tr.residual_and_jacobian_3x3(pu_r, pv_r, T1_R, T0_R, dt)
        tr_idx = [tr.n_pos, tr.n_neg, self.idx_tr_T]
        for r_loc, r_glb in enumerate(tr_idx):
            if r_glb >= 0:
                F[r_glb] += F_tr[r_loc]
                for c_loc, c_glb in enumerate(tr_idx):
                    if c_glb >= 0:
                        J[r_glb, c_glb] += J_tr[r_loc, c_loc]

        tci = self.curie_ind
        pu_l = float(phi_bar[tci.n_pos]) if tci.n_pos >= 0 else 0.0
        pv_l = float(phi_bar[tci.n_neg]) if tci.n_neg >= 0 else 0.0
        F_tci, J_tci = tci.residual_and_jacobian_4x4(pu_l, pv_l, i1_L, T1_L, i0_L, T0_L, dt)
        tci_idx = [tci.n_pos, tci.n_neg, self.idx_tci_i, self.idx_tci_T]
        for r_loc, r_glb in enumerate(tci_idx):
            if r_glb >= 0:
                F[r_glb] += F_tci[r_loc]
                for c_loc, c_glb in enumerate(tci_idx):
                    if c_glb >= 0:
                        J[r_glb, c_glb] += J_tci[r_loc, c_loc]

        return F, J

    def solve_step(
        self,
        phi0: np.ndarray,
        i_yee0: np.ndarray,
        T0_R: float,
        i0_L: float,
        T0_L: float,
        i_src_bar: float,
        dt: float,
        z_init: np.ndarray | None = None,
        tol: float = 1.0e-13,
        max_iter: int = 30,
    ) -> Tuple[np.ndarray, int, float]:
        if z_init is None:
            z = np.zeros(self.dim, dtype=np.float64)
            z[: self.n_nodes] = phi0
            z[self.n_nodes : self.n_nodes + self.n_links] = i_yee0
            z[self.idx_tr_T] = T0_R
            z[self.idx_tci_i] = i0_L
            z[self.idx_tci_T] = T0_L
        else:
            z = z_init.copy()

        res_inf = 0.0
        it_used = 0
        for it in range(1, max_iter + 1):
            it_used = it
            F, J = self.eval_residual_and_jacobian(z, phi0, i_yee0, T0_R, i0_L, T0_L, i_src_bar, dt)
            res_inf = float(np.max(np.abs(F)))
            if res_inf <= tol:
                break

            r_scale = np.max(np.abs(J), axis=1)
            r_scale[r_scale == 0.0] = 1.0
            J_r = J / r_scale[:, None]
            F_r = F / r_scale
            c_scale = np.max(np.abs(J_r), axis=0)
            c_scale[c_scale == 0.0] = 1.0
            dz = np.linalg.solve(J_r / c_scale[None, :], -F_r) / c_scale

            alpha = 1.0
            for t_idx in (self.idx_tr_T, self.idx_tci_T):
                dT_step = float(dz[t_idx])
                if abs(dT_step) > 1.0e-15:
                    T_old = float(z[t_idx])
                    T_trial = T_old + alpha * dT_step
                    T_lim = thermoTlim(T_trial, T_old, T_min=5.0)
                    if abs(T_lim - T_trial) > 1.0e-15:
                        a_t = (T_lim - T_old) / dT_step
                        if 0.0 < a_t < alpha:
                            alpha = a_t

            norm0 = float(np.linalg.norm(F / r_scale))
            z_next = z + alpha * dz
            F_next, _ = self.eval_residual_and_jacobian(
                z_next, phi0, i_yee0, T0_R, i0_L, T0_L, i_src_bar, dt
            )
            bt = 0
            while float(np.linalg.norm(F_next / r_scale)) > (1.0 - 1.0e-4 * alpha) * norm0 and bt < 20:
                if float(np.max(np.abs(F_next))) <= tol:
                    break
                alpha *= 0.5
                z_next = z + alpha * dz
                F_next, _ = self.eval_residual_and_jacobian(
                    z_next, phi0, i_yee0, T0_R, i0_L, T0_L, i_src_bar, dt
                )
                bt += 1

            z = z_next
            res_inf = float(np.max(np.abs(F_next)))
            if res_inf <= tol:
                break

        return z, it_used, res_inf


# =============================================================================
# 6. Central Finite-Difference Oracles (`eps = 1e-7` & 6th-order Richardson)
# =============================================================================

def central_fd_2pt_decimal(
    f_dec_vec: Callable[[Sequence[Decimal]], Sequence[Decimal]],
    x: Sequence[float],
    eps: float = 1.0e-7,
) -> np.ndarray:
    """
    Exact 2-point central finite difference (f(x + eps*e_j) - f(x - eps*e_j)) / (2*eps)
    evaluated in 80-digit Decimal so `float64` catastrophic subtraction noise (eps_mach / (2*eps)
    ~ 1.1e-9) is eliminated, isolating true O(eps^2) ~ 1e-14 analytical derivative fidelity!
    """
    x_dec = [Decimal(float(v)) for v in x]
    h = Decimal(str(eps))
    y0 = f_dec_vec(x_dec)
    m = len(y0)
    n = len(x_dec)
    J_fd = np.zeros((m, n), dtype=np.float64)
    for j in range(n):
        xp = list(x_dec)
        xm = list(x_dec)
        hj = h * max(Decimal(1), abs(x_dec[j]))
        xp[j] += hj
        xm[j] -= hj
        yp = f_dec_vec(xp)
        ym = f_dec_vec(xm)
        for i in range(m):
            J_fd[i, j] = float((yp[i] - ym[i]) / (Decimal(2) * hj))
    return J_fd


def central_fd_2pt_float64(
    f_vec: Callable[[np.ndarray], np.ndarray],
    x: np.ndarray,
    eps: float = 1.0e-7,
) -> np.ndarray:
    """Standard float64 2-point central FD with h_j = eps * max(1.0, |x_j|) (theoretical floor ~1.1e-9)."""
    y0 = f_vec(x)
    m = y0.size
    n = x.size
    J_fd = np.zeros((m, n), dtype=np.float64)
    for j in range(n):
        hj = eps * max(1.0, abs(float(x[j])))
        dx = np.zeros(n, dtype=np.float64)
        dx[j] = hj
        J_fd[:, j] = (f_vec(x + dx) - f_vec(x - dx)) / (2.0 * hj)
    return J_fd


def central_fd_6th_float64(
    f_vec: Callable[[np.ndarray], np.ndarray],
    x: np.ndarray,
    eps: float = 5.0e-4,
    min_h: float = 3.0e-3,
) -> np.ndarray:
    """
    6th-order central Richardson finite difference in pure float64 (matching
    `verify_turn5_subsystem_jacobians` in `field_lean_circuit_simulator.py`), achieving < 1e-12
    directly in IEEE-754 float64!
    """
    y0 = f_vec(x)
    m = y0.size
    n = x.size
    J_fd = np.zeros((m, n), dtype=np.float64)
    for j in range(n):
        hj = max(min_h, eps * abs(float(x[j])))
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


# =============================================================================
# 7. Comprehensive Oracle Audit Runner
# =============================================================================

def run_all_audits() -> None:
    print("=" * 88)
    print("TURN 6 ANALYTICAL JACOBIAN & 80-DIGIT DECIMAL ORACLE VERIFICATION SUITE")
    print("=" * 88)

    eps_fd = 1.0e-7

    # -------------------------------------------------------------------------
    # AUDIT 1: Logarithmic Mean Temperature T_ln(T0, T1) & d(T_ln)/dT1
    # -------------------------------------------------------------------------
    max_tln_dec_rel = 0.0
    max_dtln_dec_rel = 0.0
    max_dtln_fd_2pt_dec = 0.0
    max_dtln_fd_2pt_f64 = 0.0
    max_dtln_fd_6th_f64 = 0.0
    max_sym_err = 0.0
    max_homog_err = 0.0

    t0_grid = [5.0, 12.0, 77.0, 250.0, 300.0, 450.0, 800.0]
    dt_magnitudes = (
        [0.0, 1e-15, 1e-14, 1e-13, 1e-12, 1e-10, 1e-8, 1e-6, 1e-5, 1e-4, 5e-4, 1e-3, 2e-3, 1e-2, 5e-2]
        + [0.1, 0.5, 0.599, 0.600, 0.601, 1.0, 5.0, 20.0, 75.0, 119.9, 120.1, 200.0, 350.0, 500.0]
    )
    num_tln_pts = 0
    for T0 in t0_grid:
        for d_mag in dt_magnitudes:
            for sgn in (+1.0, -1.0):
                T1 = T0 + sgn * d_mag
                if T1 < 5.0:
                    continue
                num_tln_pts += 1
                t_val, dt1_val = log_mean_temp_and_deriv(T0, T1)
                t_rev, dt0_val = log_mean_temp_and_deriv(T1, T0)
                t_oracle, dt1_oracle = oracle_log_mean_temp_and_deriv_decimal(T0, T1)

                rel_t = float(abs(Decimal(t_val) - t_oracle) / t_oracle)
                rel_dt = float(abs(Decimal(dt1_val) - dt1_oracle) / dt1_oracle)
                max_tln_dec_rel = max(max_tln_dec_rel, rel_t)
                max_dtln_dec_rel = max(max_dtln_dec_rel, rel_dt)

                max_sym_err = max(max_sym_err, abs(t_val - t_rev) / t_val)
                homog = (T0 * dt0_val + T1 * dt1_val - t_val) / t_val
                max_homog_err = max(max_homog_err, abs(homog))

                # 2-pt central FD (eps = 1e-7 * T1) in Decimal & float64, plus 6th-order float64 FD
                h_2pt = eps_fd * max(1.0, T1)
                if T1 - h_2pt > 0.0:
                    tp, _ = log_mean_temp_and_deriv(T0, T1 + h_2pt)
                    tm, _ = log_mean_temp_and_deriv(T0, T1 - h_2pt)
                    max_dtln_fd_2pt_f64 = max(max_dtln_fd_2pt_f64, abs(dt1_val - (tp - tm) / (2.0 * h_2pt)))

                    h_dec = Decimal(str(eps_fd)) * Decimal(T1)
                    tp_d, _ = oracle_log_mean_temp_and_deriv_decimal(Decimal(T0), Decimal(T1) + h_dec)
                    tm_d, _ = oracle_log_mean_temp_and_deriv_decimal(Decimal(T0), Decimal(T1) - h_dec)
                    fd_dec = float((tp_d - tm_d) / (Decimal(2) * h_dec))
                    max_dtln_fd_2pt_dec = max(max_dtln_fd_2pt_dec, abs(dt1_val - fd_dec))

                h_6th = 1.0e-3 * T1
                if T1 - 3.0 * h_6th > 0.0:
                    fd6 = (
                        log_mean_temp_and_deriv(T0, T1 + 3.0 * h_6th)[0]
                        - 9.0 * log_mean_temp_and_deriv(T0, T1 + 2.0 * h_6th)[0]
                        + 45.0 * log_mean_temp_and_deriv(T0, T1 + h_6th)[0]
                        - 45.0 * log_mean_temp_and_deriv(T0, T1 - h_6th)[0]
                        + 9.0 * log_mean_temp_and_deriv(T0, T1 - 2.0 * h_6th)[0]
                        - log_mean_temp_and_deriv(T0, T1 - 3.0 * h_6th)[0]
                    ) / (60.0 * h_6th)
                    max_dtln_fd_6th_f64 = max(max_dtln_fd_6th_f64, abs(dt1_val - fd6))

    assert max_tln_dec_rel < 1.0e-15, f"T_ln Decimal rel err {max_tln_dec_rel} >= 1e-15"
    assert max_dtln_dec_rel < 1.0e-15, f"dT_ln/dT1 Decimal rel err {max_dtln_dec_rel} >= 1e-15"
    assert max_dtln_fd_2pt_dec < 1.0e-13 and max_dtln_fd_6th_f64 < 1.0e-12
    assert max_dtln_fd_2pt_f64 < 5.0e-9
    assert max_sym_err < 1.0e-15 and max_homog_err < 1.0e-15

    print(
        f"[PASS] 1. Log-Mean Temp T_ln & dT_ln/dT1 ({num_tln_pts} states, |dT| in [0, 500 K]):\n"
        f"          max rel err vs 80-digit Decimal : T_ln = {max_tln_dec_rel:.3e}, "
        f"dT_ln/dT1 = {max_dtln_dec_rel:.3e} (< 1e-15)\n"
        f"          central FD err (eps=1e-7 2-pt)  : {max_dtln_fd_2pt_dec:.3e} (exact), "
        f"{max_dtln_fd_2pt_f64:.3e} (f64); 6th-order f64 = {max_dtln_fd_6th_f64:.3e}\n"
        f"          symmetry err = {max_sym_err:.3e}, Euler homogeneity err = {max_homog_err:.3e}"
    )

    # -------------------------------------------------------------------------
    # AUDIT 2: `thermoTlim` Cryogenic Floor & Smooth C^1 Damping Audit
    # -------------------------------------------------------------------------
    for T_old in [5.001, 6.0, 25.0, 300.0, 750.0]:
        prev_lim = -1.0
        for T_trial in [-1.0e6, -500.0, 0.0, 4.99, 5.0, T_old - 0.6 * (T_old - 5.0), T_old, T_old + 10.0, 1.0e5]:
            t_lim = thermoTlim(T_trial, T_old, T_min=5.0)
            assert t_lim > 5.0, f"Positivity violated: thermoTlim({T_trial}, {T_old}) = {t_lim} <= 5.0"
            assert t_lim > prev_lim, "Strict monotonicity of thermoTlim violated!"
            prev_lim = t_lim
        assert thermoTlim(T_old + 1.0e-4, T_old, T_min=5.0) == T_old + 1.0e-4
        t_low_join = 5.0 + 0.5 * (T_old - 5.0)
        h_low = 1.0e-7 * (T_old - 5.0)
        slope_low = (
            thermoTlim(t_low_join + h_low, T_old, 5.0) - thermoTlim(t_low_join - h_low, T_old, 5.0)
        ) / (2.0 * h_low)
        t_up_join = T_old + max(100.0, 1.5 * T_old)
        h_up = 1.0e-7 * t_up_join
        slope_up = (
            thermoTlim(t_up_join + h_up, T_old, 5.0) - thermoTlim(t_up_join - h_up, T_old, 5.0)
        ) / (2.0 * h_up)
        assert abs(slope_low - 1.0) < 1e-6 and abs(slope_up - 1.0) < 1e-6

    print(
        "[PASS] 2. Positivity Limiter thermoTlim(T_new, T_old, T_min=5.0):\n"
        "          T_lim > 5.0 K strictly for all T_new in [-1e6, +1e5] K, C^1-continuous (slope=1.000000 at joins)"
    )

    # -------------------------------------------------------------------------
    # AUDIT 3: `ThermoResistor` (PTC & NTC) 3x3 Jacobian, 80-digit Decimal, FD & 1st/2nd Laws
    # -------------------------------------------------------------------------
    tr_ptc = ThermoResistor.ptc_metallic(
        "R_PTC",
        1,
        2,
        r0=10.0,
        t_ref=300.0,
        alpha=3.9e-3,
        c_th=0.08,
        g_th=0.15,
        t_amb=300.0,
        r_floor=0.05,
        t_switch=390.0,
        r_jump=250.0,
        dt_switch=12.0,
    )
    tr_ntc = ThermoResistor.ntc_arrhenius(
        "R_NTC",
        1,
        2,
        r0=50.0,
        t_ref=300.0,
        b_param=3450.0,
        c_th=0.05,
        g_th=0.12,
        t_amb=298.15,
        r_inf=0.1,
    )

    max_tr_dec_err = 0.0
    max_tr_fd_2pt_dec = 0.0
    max_tr_fd_2pt_f64 = 0.0
    max_tr_fd_6th_f64 = 0.0
    max_tr_first_law = 0.0
    min_tr_entropy = float("inf")

    tr_states = [
        (0.0, 0.0, 300.0, 300.0, 1.0e-3),
        (12.5, -3.2, 300.0 + 1e-13, 300.0, 2.0e-3),
        (-8.0, 4.5, 388.5, 375.0, 5.0e-3),
        (24.0, 0.0, 420.0, 310.0, 1.0e-2),
        (3.3, 1.1, 85.0, 140.0, 4.0e-3),
        (18.0, -6.0, 520.0, 295.0, 2.5e-3),
    ]

    for dev in (tr_ptc, tr_ntc):
        for pu, pv, T1, T0, dt in tr_states:
            F_an, J_an = dev.residual_and_jacobian_3x3(pu, pv, T1, T0, dt)
            F_dec, J_dec = dev.oracle_decimal_3x3(pu, pv, T1, T0, dt)

            assert abs(float(F_an[0] + F_an[1])) == 0.0
            assert float(np.max(np.abs(J_an[0, :] + J_an[1, :]))) == 0.0
            assert float(np.max(np.abs(J_an[:, 0] + J_an[:, 1]))) == 0.0

            for r in range(3):
                for c in range(3):
                    ref = J_dec[r][c]
                    scale = max(Decimal(1), abs(ref))
                    err_dc = float(abs(Decimal(float(J_an[r, c])) - ref) / scale)
                    max_tr_dec_err = max(max_tr_dec_err, err_dc)

            x0 = np.array([pu, pv, T1], dtype=np.float64)
            f_tr = lambda x: dev.residual_and_jacobian_3x3(float(x[0]), float(x[1]), float(x[2]), T0, dt)[0]
            J_fd_2pt_f64 = central_fd_2pt_float64(f_tr, x0, eps=eps_fd)
            J_fd_6th_f64 = central_fd_6th_float64(f_tr, x0, eps=5.0e-4)
            J_fd_2pt_dec = central_fd_2pt_decimal(
                lambda xd: dev.oracle_decimal_3x3(xd[0], xd[1], xd[2], Decimal(T0), Decimal(dt))[0],
                [pu, pv, T1],
                eps=eps_fd,
            )

            denom = np.maximum(1.0, np.max(np.abs(J_an), axis=1))[:, None]
            max_tr_fd_2pt_f64 = max(max_tr_fd_2pt_f64, float(np.max(np.abs(J_an - J_fd_2pt_f64) / denom)))
            max_tr_fd_6th_f64 = max(max_tr_fd_6th_f64, float(np.max(np.abs(J_an - J_fd_6th_f64) / denom)))
            max_tr_fd_2pt_dec = max(max_tr_fd_2pt_dec, float(np.max(np.abs(J_an - J_fd_2pt_dec) / denom)))

            T_sol = T0
            for _ in range(25):
                F_s, J_s = dev.residual_and_jacobian_3x3(pu, pv, T_sol, T0, dt)
                if abs(float(F_s[2])) <= 1e-16:
                    break
                T_trial = T_sol - float(F_s[2]) / float(J_s[2, 2])
                T_sol = thermoTlim(T_trial, T_sol, T_min=5.0)
            F_s, _ = dev.residual_and_jacobian_3x3(pu, pv, T_sol, T0, dt)
            t_ln_s, _ = log_mean_temp_and_deriv(T0, T_sol)
            dU_th = dev.c_th * (T_sol - T0)
            dQ_sink = dt * dev.g_th * (t_ln_s - dev.t_amb)
            W_elec = dt * (pu - pv) * float(F_s[0])
            max_tr_first_law = max(max_tr_first_law, abs((dU_th + dQ_sink) - W_elec))
            dS_tot = dev.c_th * math.log1p((T_sol - T0) / T0) + dQ_sink / dev.t_amb
            min_tr_entropy = min(min_tr_entropy, dS_tot)

    assert max_tr_dec_err < 1.0e-15, f"ThermoResistor Decimal err {max_tr_dec_err} >= 1e-15"
    assert max_tr_fd_2pt_dec < 1.0e-12 and max_tr_fd_6th_f64 < 1.0e-12
    assert max_tr_fd_2pt_f64 < 5.0e-9
    assert max_tr_first_law < 5.0e-15 and min_tr_entropy >= 0.0

    print(
        f"[PASS] 3. ThermoResistor (PTC Metallic/Switch + NTC Arrhenius) 3x3 Coupled Jacobian:\n"
        f"          max rel err vs 80-digit Decimal = {max_tr_dec_err:.3e} (< 1e-15)\n"
        f"          central FD (eps=1e-7 2-pt)      = {max_tr_fd_2pt_dec:.3e} (< 1e-12 exact), "
        f"{max_tr_fd_2pt_f64:.3e} (f64); 6th-order f64 = {max_tr_fd_6th_f64:.3e} (< 1e-12)\n"
        f"          1st-Law |dU_th + dQ_sink - W|   = {max_tr_first_law:.3e} J, "
        f"2nd-Law min(dS_tot) = {min_tr_entropy:.3e} J/K >= 0"
    )

    # -------------------------------------------------------------------------
    # AUDIT 4: `ThermoCurieInductor` Exact Magnetocaloric Identity & 2x2 / 4x4 Jacobians
    # -------------------------------------------------------------------------
    tci = ThermoCurieInductor(
        name="L_Curie",
        n_pos=1,
        n_neg=2,
        l_inf=15.0e-6,
        phi_sat_0=4.5e-4,
        i_sat=0.4,
        t_curie=410.0,
        dt_curie=25.0,
        c_th=0.06,
        g_th=0.10,
        t_amb=300.0,
        g_eddy=2.5e-3,
        theta_min=0.02,
    )

    max_id_dec = Decimal(0)
    max_id_f64 = 0.0
    id_count = 0
    for i0 in [-8.0, -0.4, 0.0, 1e-7, 0.25, 1.5, 12.0]:
        for di in [0.0, 1e-14, 1e-9, 1e-5, 1e-3, 0.08, 0.7, 5.0]:
            i1 = i0 + di
            for T0 in [80.0, 300.0, 405.0, 450.0]:
                for dT in [0.0, 1e-13, -1e-4, 0.5, 25.0, -60.0]:
                    T1 = T0 + dT
                    if T1 < 5.0:
                        continue
                    id_count += 1
                    _, _, id_err_dec = tci.oracle_decimal_4x4(2.0, 0.5, i1, T1, i0, T0, 1.0e-4)
                    if abs(id_err_dec) > max_id_dec:
                        max_id_dec = abs(id_err_dec)

                    ib, q_mc = tci.magnetocaloric_heat(i0, i1, T0, T1)
                    dU_mag = tci.magnetic_energy(i1, T1) - tci.magnetic_energy(i0, T0)
                    dPhi = tci.flux(i1, T1) - tci.flux(i0, T0)
                    scale = max(1.0e-18, tci.magnetic_energy(i0, T0), tci.magnetic_energy(i1, T1), abs(ib * dPhi), abs(q_mc))
                    err_f64 = abs(dU_mag - ib * dPhi - q_mc) / scale
                    max_id_f64 = max(max_id_f64, err_f64)

    assert max_id_dec < Decimal("1e-75"), f"Decimal bilinear identity err {max_id_dec}"
    assert max_id_f64 < 1.0e-14, f"float64 bilinear identity rel err {max_id_f64}"

    max_tci_2x2_dec = 0.0
    max_tci_4x4_dec = 0.0
    max_tci_2x2_fd_dec = 0.0
    max_tci_4x4_fd_dec = 0.0
    max_tci_2x2_fd_6th = 0.0
    max_tci_4x4_fd_6th = 0.0
    max_tci_4x4_fd_2pt_f64 = 0.0

    tci_states = [
        (0.0, 0.0, 0.0, 300.0, 0.0, 300.0, 1.0e-4),
        (3.5, 1.0, 0.4, 410.0, 0.4, 410.0, 1.0e-4),
        (4.2, -1.8, 0.4 + 1.0e-12, 410.0 + 1.0e-11, 0.4, 410.0, 2.0e-4),
        (6.0, 0.5, 0.4 + 1.0e-5, 412.5, 0.4, 405.0, 2.5e-4),
        (-5.0, 2.0, -1.1, 425.0, 0.6, 395.0, 5.0e-4),
        (12.0, -3.0, 8.5, 480.0, 7.9, 350.0, 1.0e-3),
        (1.5, 0.2, 0.12, 90.0, 0.35, 290.0, 5.0e-4),
    ]

    for pu, pv, i1, T1, i0, T0, dt in tci_states:
        F4, J4 = tci.residual_and_jacobian_4x4(pu, pv, i1, T1, i0, T0, dt)
        F2, J2 = tci.branch_residual_and_jacobian_2x2(pu - pv, i1, T1, i0, T0, dt)
        F4_dec, J4_dec, _ = tci.oracle_decimal_4x4(pu, pv, i1, T1, i0, T0, dt)

        assert np.allclose(J2, J4[2:, 2:], rtol=0.0, atol=0.0)
        assert abs(float(F4[0] + F4[1])) == 0.0
        assert float(np.max(np.abs(J4[0, :] + J4[1, :]))) == 0.0
        assert float(np.max(np.abs(J4[:, 0] + J4[:, 1]))) == 0.0
        if i1 == i0 and i0 != 0.0:
            assert float(J2[1, 1]) > tci.c_th, "Magnetocaloric heat-capacity positivity failed!"

        for r in range(4):
            for c in range(4):
                ref = J4_dec[r][c]
                scale = max(Decimal(1), abs(ref))
                err_d = float(abs(Decimal(float(J4[r, c])) - ref) / scale)
                max_tci_4x4_dec = max(max_tci_4x4_dec, err_d)
                if r >= 2 and c >= 2:
                    max_tci_2x2_dec = max(max_tci_2x2_dec, err_d)

        x2 = np.array([i1, T1], dtype=np.float64)
        J2_fd6 = central_fd_6th_float64(
            lambda x: tci.branch_residual_and_jacobian_2x2(pu - pv, float(x[0]), float(x[1]), i0, T0, dt)[0],
            x2,
            eps=5.0e-4,
        )
        J2_fd_dec = central_fd_2pt_decimal(
            lambda xd: tci.oracle_decimal_4x4(
                Decimal(pu), Decimal(pv), xd[0], xd[1], Decimal(i0), Decimal(T0), Decimal(dt)
            )[0][2:],
            [i1, T1],
            eps=eps_fd,
        )
        d2 = np.maximum(1.0, np.max(np.abs(J2), axis=1))[:, None]
        max_tci_2x2_fd_6th = max(max_tci_2x2_fd_6th, float(np.max(np.abs(J2 - J2_fd6) / d2)))
        max_tci_2x2_fd_dec = max(max_tci_2x2_fd_dec, float(np.max(np.abs(J2 - J2_fd_dec) / d2)))

        x4 = np.array([pu, pv, i1, T1], dtype=np.float64)
        f4_fn = lambda x: tci.residual_and_jacobian_4x4(
            float(x[0]), float(x[1]), float(x[2]), float(x[3]), i0, T0, dt
        )[0]
        J4_fd6 = central_fd_6th_float64(f4_fn, x4, eps=5.0e-4)
        J4_fd2_f64 = central_fd_2pt_float64(f4_fn, x4, eps=eps_fd)
        J4_fd_dec = central_fd_2pt_decimal(
            lambda xd: tci.oracle_decimal_4x4(xd[0], xd[1], xd[2], xd[3], Decimal(i0), Decimal(T0), Decimal(dt))[0],
            [pu, pv, i1, T1],
            eps=eps_fd,
        )
        d4 = np.maximum(1.0, np.max(np.abs(J4), axis=1))[:, None]
        max_tci_4x4_fd_6th = max(max_tci_4x4_fd_6th, float(np.max(np.abs(J4 - J4_fd6) / d4)))
        max_tci_4x4_fd_2pt_f64 = max(max_tci_4x4_fd_2pt_f64, float(np.max(np.abs(J4 - J4_fd2_f64) / d4)))
        max_tci_4x4_fd_dec = max(max_tci_4x4_fd_dec, float(np.max(np.abs(J4 - J4_fd_dec) / d4)))

    assert max_tci_2x2_dec < 1.0e-14 and max_tci_4x4_dec < 1.0e-14
    assert max_tci_2x2_fd_dec < 1.0e-12 and max_tci_4x4_fd_dec < 1.0e-12
    assert max_tci_2x2_fd_6th < 1.0e-12 and max_tci_4x4_fd_6th < 1.0e-12
    assert max_tci_4x4_fd_2pt_f64 < 5.0e-8

    print(
        f"[PASS] 4. ThermoCurieInductor Bilinear Magnetocaloric Identity & 2x2 / 4x4 Jacobians:\n"
        f"          exact identity |dU_mag - i_bar*dPhi - Q_mc| ({id_count} states):\n"
        f"            80-digit Decimal = {float(max_id_dec):.3e} J, float64 rel = {max_id_f64:.3e}\n"
        f"          2x2 Jacobian wrt (i1, T1)     : Decimal = {max_tci_2x2_dec:.3e}, "
        f"FD(eps=1e-7) = {max_tci_2x2_fd_dec:.3e}, 6th-order f64 = {max_tci_2x2_fd_6th:.3e} (< 1e-12)\n"
        f"          4x4 Jacobian wrt (pu,pv,i1,T1): Decimal = {max_tci_4x4_dec:.3e}, "
        f"FD(eps=1e-7) = {max_tci_4x4_fd_dec:.3e} (f64 2-pt: {max_tci_4x4_fd_2pt_f64:.3e}), "
        f"6th-order f64 = {max_tci_4x4_fd_6th:.3e} (< 1e-12)"
    )

    # -------------------------------------------------------------------------
    # AUDIT 5: Coupled 2D TM_z Yee Grid + ThermoResistor + ThermoCurieInductor MNA
    # -------------------------------------------------------------------------
    tr_load = ThermoResistor.ntc_arrhenius(
        "R_Yee_NTC",
        n_pos=4,
        n_neg=-1,
        r0=25.0,
        t_ref=300.0,
        b_param=3100.0,
        c_th=1.0e-5,
        g_th=2.0e-3,
        t_amb=300.0,
        r_inf=0.5,
    )
    tci_load = ThermoCurieInductor(
        "L_Yee_Curie",
        n_pos=4,
        n_neg=8,
        l_inf=5.0e-8,
        phi_sat_0=2.0e-6,
        i_sat=0.25,
        t_curie=340.0,
        dt_curie=15.0,
        c_th=1.0e-5,
        g_th=1.5e-3,
        t_amb=300.0,
        g_eddy=1.0e-3,
        theta_min=0.05,
    )
    yee_sys = Coupled2DYeeElectroThermalMNA(
        nx=3,
        ny=3,
        dx=0.02,
        dy=0.02,
        d_height=0.002,
        eps_r=4.2,
        mu_r=1.0,
        thermo_res=tr_load,
        curie_ind=tci_load,
        src_node=0,
    )

    rng = np.random.default_rng(42)
    phi0 = rng.normal(0.0, 2.0, size=yee_sys.n_nodes)
    i_yee0 = rng.normal(0.0, 0.15, size=yee_sys.n_links)
    T0_R = 315.0
    i0_L = 0.22
    T0_L = 336.0
    dt_yee = 2.0e-9
    i_src_bar = 1.8

    z_probe = np.zeros(yee_sys.dim, dtype=np.float64)
    z_probe[: yee_sys.n_nodes] = phi0 + rng.normal(0.0, 0.5, size=yee_sys.n_nodes)
    z_probe[yee_sys.n_nodes : yee_sys.n_nodes + yee_sys.n_links] = i_yee0 + rng.normal(
        0.0, 0.05, size=yee_sys.n_links
    )
    z_probe[yee_sys.idx_tr_T] = 328.4
    z_probe[yee_sys.idx_tci_i] = 0.31
    z_probe[yee_sys.idx_tci_T] = 342.7

    _, J_sys = yee_sys.eval_residual_and_jacobian(
        z_probe, phi0, i_yee0, T0_R, i0_L, T0_L, i_src_bar, dt_yee
    )
    f_yee = lambda zv: yee_sys.eval_residual_and_jacobian(
        zv, phi0, i_yee0, T0_R, i0_L, T0_L, i_src_bar, dt_yee
    )[0]
    J_sys_fd6 = central_fd_6th_float64(f_yee, z_probe, eps=2.0e-4, min_h=5.0e-4)
    J_sys_fd2 = central_fd_2pt_float64(f_yee, z_probe, eps=eps_fd)
    row_norms = np.maximum(1.0, np.max(np.abs(J_sys), axis=1))[:, None]
    yee_jac_fd6_err = float(np.max(np.abs(J_sys - J_sys_fd6) / row_norms))
    yee_jac_fd2_err = float(np.max(np.abs(J_sys - J_sys_fd2) / row_norms))
    assert yee_jac_fd6_err < 1.0e-12, f"Coupled 2D Yee + ElectroThermal 6th-FD err {yee_jac_fd6_err} >= 1e-12"
    assert yee_jac_fd2_err < 5.0e-8

    max_step_energy_err = 0.0
    max_iters = 0
    max_res = 0.0
    phi_c = phi0.copy()
    iy_c = i_yee0.copy()
    TR_c = T0_R
    iL_c = i0_L
    TL_c = T0_L

    for step in range(10):
        i_drive = 2.5 * math.sin(0.6 * (step + 1))
        z_guess = None
        if step == 0:
            z_guess = np.zeros(yee_sys.dim, dtype=np.float64)
            z_guess[: yee_sys.n_nodes] = phi_c
            z_guess[yee_sys.n_nodes : yee_sys.n_nodes + yee_sys.n_links] = iy_c
            z_guess[yee_sys.idx_tr_T] = 6.0
            z_guess[yee_sys.idx_tci_i] = -1.5
            z_guess[yee_sys.idx_tci_T] = 6.0

        z_sol, it_used, res_inf = yee_sys.solve_step(
            phi_c, iy_c, TR_c, iL_c, TL_c, i_drive, dt_yee, z_init=z_guess, tol=1.0e-12
        )
        max_iters = max(max_iters, it_used)
        max_res = max(max_res, res_inf)

        phi_bar = z_sol[: yee_sys.n_nodes]
        iy_bar = z_sol[yee_sys.n_nodes : yee_sys.n_nodes + yee_sys.n_links]
        phi_next = 2.0 * phi_bar - phi_c
        iy_next = 2.0 * iy_bar - iy_c
        TR_next = float(z_sol[yee_sys.idx_tr_T])
        iL_next = float(z_sol[yee_sys.idx_tci_i])
        TL_next = float(z_sol[yee_sys.idx_tci_T])

        assert TR_next > 5.0 and TL_next > 5.0

        dU_E = 0.5 * yee_sys.c_cell * float(np.sum(phi_next**2 - phi_c**2))
        dU_M = 0.5 * float(np.sum(yee_sys.l_yee * (iy_next**2 - iy_c**2)))
        dU_curie = tci_load.magnetic_energy(iL_next, TL_next) - tci_load.magnetic_energy(iL_c, TL_c)
        dU_th_R = tr_load.c_th * (TR_next - TR_c)
        dU_th_L = tci_load.c_th * (TL_next - TL_c)

        tln_R, _ = log_mean_temp_and_deriv(TR_c, TR_next)
        tln_L, _ = log_mean_temp_and_deriv(TL_c, TL_next)
        dQ_sink_R = dt_yee * tr_load.g_th * (tln_R - tr_load.t_amb)
        dQ_sink_L = dt_yee * tci_load.g_th * (tln_L - tci_load.t_amb)

        W_source = dt_yee * float(phi_bar[yee_sys.src_node]) * i_drive
        dE_balance = (dU_E + dU_M + dU_curie + dU_th_R + dU_th_L + dQ_sink_R + dQ_sink_L) - W_source
        max_step_energy_err = max(max_step_energy_err, abs(dE_balance))

        phi_c, iy_c, TR_c, iL_c, TL_c = phi_next, iy_next, TR_next, iL_next, TL_next

    assert max_res <= 1.0e-12, f"Newton residual {max_res} > 1e-12"  # 1-ULP floor of (2*L/dt)*i at dt=2ns
    assert max_step_energy_err < 1.0e-15, f"Coupled Poynting+ElectroThermal energy err {max_step_energy_err}"

    print(
        f"[PASS] 5. Coupled 2D TM_z Yee Grid ({yee_sys.nx}x{yee_sys.ny} nodes, {yee_sys.n_links} H-links) + "
        f"NTC + Curie Inductor ({yee_sys.dim}x{yee_sys.dim} MNA):\n"
        f"          assembled 24x24 Jacobian FD err : 6th-order f64 = {yee_jac_fd6_err:.3e} (< 1e-12), "
        f"2-pt (eps=1e-7) f64 = {yee_jac_fd2_err:.3e}\n"
        f"          damped Newton max iters (incl. 6K stress init)  = {max_iters}, max ||F||_inf = {max_res:.3e}\n"
        f"          exact 2D Poynting + Magnetocaloric + Thermal First-Law |dE - W_src| = {max_step_energy_err:.3e} J"
    )
    print("=" * 88)
    print("ALL TURN 6 ORACLE & CENTRAL FINITE-DIFFERENCE AUDITS PASSED WITH ZERO FAILURES.")
    print("=" * 88)


if __name__ == "__main__":
    run_all_audits()
