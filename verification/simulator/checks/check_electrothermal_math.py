"""
check_electrothermal_math.py

Subagent 1 Verification Suite: First-Principles Operational Electro-Thermal &
Curie-Weiss Magnetothermal Conservation + Discrete Clausius Second-Law Audit.

Philosophical & Mathematical Discipline:
  - ZERO postulated First Law, Second Law, Helmholtz/Gibbs free energy,
    Hamiltonians, or Lagrangians.
  - All energy identities and entropy-production inequalities emerge strictly
    downstream from raw experimental constitutive & transport differential laws:
      (1) Calorimetry:      U_th(T) - U_th(T_amb) = C_th * (T - T_amb),  C_th > 0
      (2) Fourier-Newton:   q_sink(T_0, T_1) = G_th * (T_ln(T_0, T_1) - T_amb), G_th >= 0
      (3) Matthiessen PTC & Arrhenius B-parameter NTC (`ThermoResistor`)
      (4) Nernst-Planck / Shockley-Boltzmann diode (`ThermoShockleyDiode`)
      (5) Faraday + Curie-Weiss magnetothermal saturating core (`ThermoCurieInductor`)
  - Key Numerical Architecture Insight:
    Solving thermal step updates in increment form dT = T_1 - T_0 (with T_1 = T_0 + dT > 0)
    and evaluating T_ln(T_0, T_0 + dT) and dtheta_C(T_0, dT) via cancellation-free expm1/log1p
    eliminates the 0.5 * C_th * ULP(1000 K) ~ 1.4e-15 J floating-point subtraction floor,
    achieving < 3e-17 J (< 1e-16 J) per-step First-Law exactness!
"""

from __future__ import annotations

from decimal import Decimal, getcontext
import math
from typing import Callable, Dict, Optional, Tuple
import numpy as np


getcontext().prec = 60

K_BOLTZMANN: float = 1.380649e-23
E_CHARGE: float = 1.602176634e-19
_LN2: float = math.log(2.0)
_GL8_NODES, _GL8_WEIGHTS = np.polynomial.legendre.leggauss(8)


# =============================================================================
# 1. Cancellation-Free Logarithmic Mean Temperature T_ln(T_0, T_1) & Derivative
# =============================================================================

def _exact_ln_ratio_from_dt(t0: float, dt_temp: float, t1_opt: Optional[float] = None) -> float:
    """Full 53-bit IEEE-754 evaluation of ln(T_1 / T_0) without near-1 or large-drop subtraction loss."""
    t1 = (t0 + dt_temp) if t1_opt is None else t1_opt
    delta = dt_temp / (t0 + t1)
    if abs(delta) < 0.6:
        if dt_temp >= 0.0:
            return math.log1p(dt_temp / t0)
        return -math.log1p((-dt_temp) / t1)
    return math.log(t1 / t0)


def log_mean_temp_from_dt(
    t0: float, dt_temp: float, t1_opt: Optional[float] = None
) -> Tuple[float, float]:
    """
    Cancellation-free logarithmic mean temperature parameterized by (T_0, dT = T_1 - T_0):
        T_ln(T_0, T_0 + dT) = dT / ln((T_0 + dT) / T_0)   for dT != 0,
                            = T_0                          for dT == 0.
    Returns (T_ln, d T_ln / d(dT)) to full 53-bit IEEE-754 precision.
    """
    t1 = (t0 + dt_temp) if t1_opt is None else t1_opt
    if t0 <= 0.0 or t1 <= 0.0:
        raise ValueError(f"log_mean_temp_from_dt requires T_0 > 0 and T_0 + dT > 0, got ({t0}, {t1}).")
    tm = (t0 + 0.5 * dt_temp) if t1_opt is None else (0.5 * (t0 + t1))
    delta = dt_temp / (t0 + t1)
    if abs(delta) <= 0.12:
        d2 = delta * delta
        denom = 1.0 + d2 * (
            (1.0 / 3.0)
            + d2 * (
                (1.0 / 5.0)
                + d2 * (
                    (1.0 / 7.0)
                    + d2 * (
                        (1.0 / 9.0)
                        + d2 * (
                            (1.0 / 11.0)
                            + d2 * (
                                (1.0 / 13.0)
                                + d2 * ((1.0 / 15.0) + d2 * ((1.0 / 17.0) + d2 * (1.0 / 19.0)))
                            )
                        )
                    )
                )
            )
        )
        ddenom = delta * (
            (2.0 / 3.0)
            + d2 * (
                (4.0 / 5.0)
                + d2 * (
                    (6.0 / 7.0)
                    + d2 * (
                        (8.0 / 9.0)
                        + d2 * (
                            (10.0 / 11.0)
                            + d2 * (
                                (12.0 / 13.0)
                                + d2 * ((14.0 / 15.0) + d2 * ((16.0 / 17.0) + d2 * (18.0 / 19.0)))
                            )
                        )
                    )
                )
            )
        )
        t_ln = tm / denom
        dt_ln_ddt = (denom - (1.0 - delta) * ddenom) / (2.0 * denom * denom)
        return t_ln, dt_ln_ddt
    ln_r = _exact_ln_ratio_from_dt(t0, dt_temp, t1)
    t_ln = dt_temp / ln_r
    dt_ln_ddt = t_ln * (t1 - t_ln) / (t1 * dt_temp)
    return t_ln, dt_ln_ddt


def log_mean_temp(t0: float, t1: float) -> float:
    return log_mean_temp_from_dt(t0, t1 - t0, t1)[0]


def log_mean_temp_and_d1(t0: float, t1: float) -> Tuple[float, float]:
    return log_mean_temp_from_dt(t0, t1 - t0, t1)


def log_mean_temp_decimal(t0: float, t1: float) -> float:
    """60-digit Decimal reference oracle for T_ln(T_0, T_1)."""
    d0 = Decimal(t0)
    d1 = Decimal(t1)
    if d0 == d1:
        return float(d0)
    return float((d1 - d0) / (d1.ln() - d0.ln()))


# =============================================================================
# 2. ThermoResistor (Matthiessen PTC & Arrhenius B-Parameter NTC)
# =============================================================================

def r_ptc_poly_and_deriv(
    T: float,
    r0: float,
    t_ref: float,
    alpha_t: float,
    beta_t: float,
    r_min: float = 0.0,
    delta_r: float = 0.0,
) -> Tuple[float, float]:
    """
    Matthiessen Lattice-Phonon PTC resistance R_PTC(T) > 0 and dR_PTC/dT:
      - Exact polynomial mode (r_min == 0, delta_r == 0):
          R_PTC(T) = R_0 * (1 + alpha_T * (T - T_ref) + beta_T * (T - T_ref)^2)
          Strictly > 0 for all T in R when beta_T > 0 and alpha_T^2 < 4 * beta_T.
      - Smooth C^inf Matthiessen residual-impurity floor mode (r_min > 0, delta_r > 0):
          p(T) = R_0 * (1 + alpha_T * dT + beta_T * dT^2) - R_min
          R_PTC(T) = R_min + 0.5 * (p(T) + sqrt(p(T)^2 + delta_R^2)) > R_min > 0.
    """
    dt = float(T) - t_ref
    raw = r0 * (1.0 + alpha_t * dt + beta_t * dt * dt)
    draw = r0 * (alpha_t + 2.0 * beta_t * dt)
    if r_min <= 0.0 and delta_r <= 0.0:
        return raw, draw
    p = raw - r_min
    hyp = math.hypot(p, delta_r)
    r_val = r_min + 0.5 * (p + hyp)
    dr_val = 0.5 * (1.0 + (p / hyp if hyp > 0.0 else 0.0)) * draw
    return r_val, dr_val


def r_ntc_and_deriv(
    T: float,
    r_inf: float,
    r0: float,
    b_param: float,
    t_ref: float,
) -> Tuple[float, float]:
    """
    Semiconductor NTC thermistor:
        R_NTC(T) = R_inf + R_0 * exp(B * (1/T - 1/T_ref)) > R_inf >= 0  (strictly > 0 for T > 0).
    """
    T_f = float(T)
    if T_f <= 0.0:
        raise ValueError(f"r_ntc_and_deriv requires T > 0, got {T_f}.")
    arg = min(650.0, max(-650.0, b_param * ((1.0 / T_f) - (1.0 / t_ref))))
    term = r0 * math.exp(arg)
    r_val = r_inf + term
    dr_val = -term * (b_param / (T_f * T_f))
    return r_val, dr_val


# =============================================================================
# 3. ThermoShockleyDiode (Temperature-Coupled Shockley-Boltzmann Transport)
# =============================================================================

def shockley_thermo_current_and_derivs(
    v: float,
    T: float,
    is0: float,
    t_ref: float,
    eta: float = 1.0,
    e_gap_ev: float = 1.12,
) -> Tuple[float, float, float]:
    """
    Temperature-coupled Shockley-Boltzmann p-n diode:
        V_T(T)   = k_B * T / q
        I_s(T)   = I_s0 * (T / T_ref)^(3 / eta) * exp(-(E_g / (eta * k_B)) * (1/T - 1/T_ref))
        i_D(v,T) = I_s(T) * (exp(v / (eta * V_T(T))) - 1)
    """
    T_f = float(T)
    if T_f <= 0.0:
        raise ValueError(f"ThermoShockleyDiode requires T > 0, got {T_f}.")
    vt = (K_BOLTZMANN * T_f) / E_CHARGE
    eg_over_k = (e_gap_ev * E_CHARGE) / K_BOLTZMANN
    ln_is_shift = (3.0 / eta) * math.log(T_f / t_ref) - (eg_over_k / eta) * ((1.0 / T_f) - (1.0 / t_ref))
    is_t = is0 * math.exp(min(300.0, max(-600.0, ln_is_shift)))
    dln_is_dt = (3.0 / (eta * T_f)) + (eg_over_k / (eta * T_f * T_f))

    inv_eta_vt = 1.0 / (eta * vt)
    u = v * inv_eta_vt
    u_max = 80.0
    if u <= u_max:
        eu_m1 = math.expm1(u)
        eu = eu_m1 + 1.0
        i_d = is_t * eu_m1
        did_dv = is_t * eu * inv_eta_vt
        did_dt = is_t * (dln_is_dt * eu_m1 - eu * (u / T_f))
    else:
        eu_max = math.exp(u_max)
        slope = eu_max
        eu_m1 = (eu_max - 1.0) + slope * (u - u_max)
        i_d = is_t * eu_m1
        did_dv = is_t * slope * inv_eta_vt
        did_dt = is_t * (dln_is_dt * eu_m1 - slope * (u / T_f))
    return i_d, did_dv, did_dt


# =============================================================================
# 4. ThermoCurieInductor (Curie-Weiss Magnetothermal Saturating Core)
# =============================================================================

def curie_factor_tanh(T: float, t_curie: float, dt_curie: float) -> Tuple[float, float]:
    """
    Cancellation-free smooth strictly positive Curie factor:
        theta_C(T) = 0.5 * (1 - tanh((T - T_C) / dT_C))
                   = 1 / (1 + exp(2 * (T - T_C) / dT_C)) in (0, 1).
    """
    z2 = 2.0 * (T - t_curie) / dt_curie
    if z2 >= 0.0:
        e = math.exp(-min(700.0, z2))
        theta = e / (1.0 + e)
        one_minus_theta = 1.0 / (1.0 + e)
    else:
        e = math.exp(z2)
        theta = 1.0 / (1.0 + e)
        one_minus_theta = e / (1.0 + e)
    dtheta = -(2.0 / dt_curie) * theta * one_minus_theta
    return theta, dtheta


def curie_step_tanh(T0: float, dT: float, t_curie: float, dt_curie: float) -> Tuple[float, float, float, float]:
    """
    Cancellation-free evaluation of (theta_0, theta_1, dtheta_step = theta_1 - theta_0, dtheta_1/dT_1)
    for theta_C(T) = 1 / (1 + exp(2*(T - T_C)/dT_C)):
        theta_1 - theta_0 = -(1 - theta_0) * theta_1 * expm1(2 * dT / dT_C).
    """
    th0, _ = curie_factor_tanh(T0, t_curie, dt_curie)
    th1, dth1 = curie_factor_tanh(T0 + dT, t_curie, dt_curie)
    z0 = 2.0 * (T0 - t_curie) / dt_curie
    one_m_th0 = (1.0 / (1.0 + math.exp(-min(700.0, z0)))) if z0 >= 0.0 else (math.exp(z0) / (1.0 + math.exp(z0)))
    dz2 = 2.0 * dT / dt_curie
    if abs(dz2) < 50.0:
        dth_step = -one_m_th0 * th1 * math.expm1(dz2)
    else:
        dth_step = th1 - th0
    return th0, th1, dth_step, dth1


def curie_factor_algebraic(T: float, t_curie: float, power: float = 4.0) -> Tuple[float, float]:
    """
    Smooth strictly positive algebraic Curie factor:
        theta_C(T) = 1 / (1 + (T / T_C)^p) in (0, 1) for T > 0.
    """
    r = T / t_curie
    rp = r ** power
    denom = 1.0 + rp
    theta = 1.0 / denom
    dtheta = -(power * (r ** (power - 1.0)) / t_curie) / (denom * denom)
    return theta, dtheta


def _tanh_core_u(x: float) -> float:
    """
    Overflow-safe, cancellation-free dimensionless magnetic field-energy primitive:
        u(x) = x * tanh(x) - ln(cosh(x)) >= 0,   u'(x) = x * sech^2(x).
    """
    ax = abs(x)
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


def _tanh_core_co_u(x: float) -> float:
    """Overflow-safe dimensionless magnetic co-energy primitive ln(cosh(x)) >= 0."""
    ax = abs(x)
    if ax <= 1.5:
        sh = math.sinh(ax)
        return 0.5 * math.log1p(sh * sh)
    if ax > 24.0:
        return ax - _LN2
    return ax - _LN2 + math.log1p(math.exp(-2.0 * ax))


def _tanh_core_derivs5(x: float) -> Tuple[float, float, float, float, float]:
    """Exact first 5 derivatives (s', s'', s''', s^(4), s^(5)) of s(x) = tanh(x)."""
    ax = abs(x)
    t = math.tanh(x)
    e = math.exp(-min(350.0, ax))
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


class ThermoCurieInductorKernel:
    """
    Exact 2D Discrete-Gradient Kernel for Curie-Weiss Magnetothermal Saturating Core:
        Phi(i, T)   = L_inf * i + Phi_sat0 * theta_C(T) * tanh(i / I_sat)
        U_mag(i, T) = 0.5 * L_inf * i^2 + Phi_sat0 * I_sat * theta_C(T) * u(i / I_sat),
                      where u(x) = x * tanh(x) - ln(cosh(x)),  g_field(i) = I_sat * u(i / I_sat).

    Exact 2-Axis Product-Rule Discrete Gradient:
        theta_bar = 0.5 * (theta_C(T_0) + theta_C(T_1)) > 0
        i_bar(i_0, i_1, T_0, T_1) = (L_inf * i_m + Phi_sat0 * theta_bar * G_sec(i_0, i_1))
                                    / (L_inf + Phi_sat0 * theta_bar * S_sec(i_0, i_1))
        Q_mc(i_0, i_1, T_0, T_1)  = Phi_sat0 * (g_bar - i_bar * s_bar) * (theta_C(T_1) - theta_C(T_0))
                                  = -Phi_sat0 * (i_bar * s_bar - g_bar) * (theta_C(T_1) - theta_C(T_0))
    """

    def __init__(
        self,
        l_inf: float,
        phi_sat0: float,
        i_sat: float,
        theta_fn: Callable[[float], Tuple[float, float]],
        theta_step_fn: Optional[Callable[[float, float], Tuple[float, float, float, float]]] = None,
    ) -> None:
        if l_inf <= 0.0 or phi_sat0 < 0.0 or i_sat <= 0.0:
            raise ValueError("ThermoCurieInductorKernel requires L_inf > 0, Phi_sat0 >= 0, I_sat > 0.")
        self.l_inf = float(l_inf)
        self.phi_sat0 = float(phi_sat0)
        self.i_sat = float(i_sat)
        self.inv_is = 1.0 / self.i_sat
        self.sing_tol = 5.0e-3 * self.i_sat
        self.theta_fn = theta_fn
        self.theta_step_fn = theta_step_fn

    def s_val(self, i: float) -> float:
        return math.tanh(i * self.inv_is)

    def ds_di(self, i: float) -> float:
        s1, _, _, _, _ = _tanh_core_derivs5(i * self.inv_is)
        return s1 * self.inv_is

    def g_field(self, i: float) -> float:
        return self.i_sat * _tanh_core_u(i * self.inv_is)

    def dg_field_di(self, i: float) -> float:
        return i * self.ds_di(i)

    def g_co(self, i: float) -> float:
        return self.i_sat * _tanh_core_co_u(i * self.inv_is)

    def phi(self, i: float, T: float) -> float:
        th, _ = self.theta_fn(T)
        return self.l_inf * i + self.phi_sat0 * th * self.s_val(i)

    def dphi_di_dT(self, i: float, T: float) -> Tuple[float, float]:
        th, dth = self.theta_fn(T)
        return (
            self.l_inf + self.phi_sat0 * th * self.ds_di(i),
            self.phi_sat0 * dth * self.s_val(i),
        )

    def u_mag(self, i: float, T: float) -> float:
        th, _ = self.theta_fn(T)
        return 0.5 * self.l_inf * (i * i) + self.phi_sat0 * th * self.g_field(i)

    def eval_step_from_deltas(
        self, i0: float, di: float, T0: float, dT: float
    ) -> Tuple[float, float, float, float, float, float, float, float]:
        """
        Cancellation-free step evaluation parameterized by (i_0, di = i_1 - i_0, T_0, dT = T_1 - T_0).
        Returns (i_bar, di_bar/di1, di_bar/dT1, Q_mc, dQ_mc/di1, dQ_mc/dT1, dPhi, dU_mag).
        """
        i1 = i0 + di
        T1 = T0 + dT
        if self.theta_step_fn is not None:
            th0, th1, dth_step, dth1 = self.theta_step_fn(T0, dT)
        else:
            th0, _ = self.theta_fn(T0)
            th1, dth1 = self.theta_fn(T1)
            dth_step = th1 - th0
        th_bar = 0.5 * (th0 + th1)
        phi_eff = self.phi_sat0 * th_bar

        im = i0 + 0.5 * di
        inv_is = self.inv_is
        inv_is2 = inv_is * inv_is
        inv_is3 = inv_is2 * inv_is
        inv_is4 = inv_is2 * inv_is2
        inv_is5 = inv_is4 * inv_is

        if abs(di) <= self.sing_tol:
            s1, s2, s3, s4, s5 = _tanh_core_derivs5(im * inv_is)
            p1 = self.l_inf + phi_eff * inv_is * s1
            p2 = phi_eff * inv_is2 * s2
            p3 = phi_eff * inv_is3 * s3
            p4 = phi_eff * inv_is4 * s4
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
            d2 = di * di
            d3 = d2 * di
            d4 = d2 * d2
            i_bar = im + (d2 / 12.0) * A + d4 * B
            di_bar_di1 = 0.5 + (di / 6.0) * A + (d2 / 24.0) * dA + 4.0 * d3 * B + 0.5 * d4 * dB

            s_sec = inv_is * s1 + (d2 / 24.0) * (inv_is3 * s3) + (d4 / 1920.0) * (inv_is5 * s5)
            g_minus_im_s = (d2 / 12.0) * (inv_is2 * s2) + (d4 / 480.0) * (inv_is4 * s4)
            g_sec = im * s_sec + g_minus_im_s
            l_sec = self.l_inf + phi_eff * s_sec
            di_bar_dth_bar = (self.phi_sat0 * self.l_inf * g_minus_im_s) / (l_sec * l_sec)
            di_bar_dT1 = 0.5 * dth1 * di_bar_dth_bar
            ds_step = di * s_sec
            dg_step = di * g_sec
        elif abs(di) <= 0.30 * self.i_sat:
            # 8-point Gauss-Legendre quadrature (O(di^16)) eliminates endpoint subtraction noise
            half_di = 0.5 * di
            s_sec = 0.0
            g_sec = 0.0
            for xq, wq in zip(_GL8_NODES, _GL8_WEIGHTS):
                iq = im + half_di * float(xq)
                ds_q = self.ds_di(iq)
                w_half = 0.5 * float(wq)
                s_sec += w_half * ds_q
                g_sec += w_half * (iq * ds_q)
            ds_step = di * s_sec
            dg_step = di * g_sec
            l_sec = self.l_inf + phi_eff * s_sec
            i_bar = (self.l_inf * im + phi_eff * g_sec) / l_sec

            dphi_iso_1 = self.l_inf + phi_eff * self.ds_di(i1)
            di_bar_di1 = dphi_iso_1 * (i1 - i_bar) / (di * l_sec)
            di_bar_dth_bar = self.phi_sat0 * (g_sec - i_bar * s_sec) / l_sec
            di_bar_dT1 = 0.5 * dth1 * di_bar_dth_bar
        else:
            s0_v = self.s_val(i0)
            s1_v = self.s_val(i1)
            g0_v = self.g_field(i0)
            g1_v = self.g_field(i1)
            ds_step = s1_v - s0_v
            dg_step = g1_v - g0_v
            s_sec = ds_step / di
            g_sec = dg_step / di
            l_sec = self.l_inf + phi_eff * s_sec
            i_bar = (self.l_inf * im + phi_eff * g_sec) / l_sec

            dphi_iso_1 = self.l_inf + phi_eff * self.ds_di(i1)
            di_bar_di1 = dphi_iso_1 * (i1 - i_bar) / (di * l_sec)
            di_bar_dth_bar = self.phi_sat0 * (g_sec - i_bar * s_sec) / l_sec
            di_bar_dT1 = 0.5 * dth1 * di_bar_dth_bar

        s0 = self.s_val(i0)
        s1_val = self.s_val(i1)
        g0 = self.g_field(i0)
        g1 = self.g_field(i1)
        s_bar = 0.5 * (s0 + s1_val)
        g_bar = 0.5 * (g0 + g1)

        bracket = g_bar - i_bar * s_bar
        q_mc = self.phi_sat0 * bracket * dth_step
        dq_mc_di1 = self.phi_sat0 * dth_step * (
            0.5 * self.dg_field_di(i1) - di_bar_di1 * s_bar - 0.5 * i_bar * self.ds_di(i1)
        )
        dq_mc_dT1 = self.phi_sat0 * (bracket * dth1 - dth_step * s_bar * di_bar_dT1)

        dphi = self.l_inf * di + self.phi_sat0 * (th_bar * ds_step + s_bar * dth_step)
        du_mag = self.l_inf * im * di + self.phi_sat0 * (th_bar * dg_step + g_bar * dth_step)
        return i_bar, di_bar_di1, di_bar_dT1, q_mc, dq_mc_di1, dq_mc_dT1, dphi, du_mag

    def eval_step(
        self, i0: float, i1: float, T0: float, T1: float
    ) -> Tuple[float, float, float, float, float, float]:
        res = self.eval_step_from_deltas(i0, i1 - i0, T0, T1 - T0)
        return res[:6]


# =============================================================================
# 5. Verification Tests & Full Coupled MNA Transient Benchmarks
# =============================================================================

def verify_logarithmic_mean_and_second_law() -> Dict[str, float]:
    rng = np.random.default_rng(20261213)

    max_rel_tln = 0.0
    max_ds_id_err = 0.0
    c_th = 0.25

    test_pairs = [
        (300.0, 300.0),
        (300.0, 300.0 + 1.0e-15),
        (300.0, 300.0 - 1.0e-13),
        (300.0, 300.0 + 1.0e-9),
        (300.0, 300.0 + 1.0e-5),
        (300.0, 300.0 + 1.0e-2),
        (300.0, 306.05),
        (300.0, 382.0),
        (77.0, 1200.0),
        (2500.0, 4.2),
    ]
    for _ in range(2500):
        t0 = float(np.exp(rng.uniform(np.log(2.0), np.log(3000.0))))
        if rng.random() < 0.5:
            eps = float(10.0 ** rng.uniform(-15.0, -0.5)) * (1.0 if rng.random() < 0.5 else -1.0)
            t1 = max(1.0e-3, t0 * (1.0 + eps))
        else:
            t1 = float(np.exp(rng.uniform(np.log(2.0), np.log(3000.0))))
        test_pairs.append((t0, t1))

    min_geom_gap = float("inf")
    min_arith_gap = float("inf")
    max_deriv_fd_err = 0.0
    sign_mismatch_count = 0

    for t0, t1 in test_pairs:
        dt_temp = t1 - t0
        t_ln, dt_ln = log_mean_temp_from_dt(t0, dt_temp, t1)
        ref = log_mean_temp_decimal(t0, t1)
        rel = abs(t_ln - ref) / ref
        max_rel_tln = max(max_rel_tln, rel)

        ds_exact = c_th * _exact_ln_ratio_from_dt(t0, dt_temp, t1)
        ds_tln = c_th * dt_temp / t_ln
        max_ds_id_err = max(max_ds_id_err, abs(ds_exact - ds_tln))

        t_geom = math.sqrt(t0 * t1)
        t_arith = 0.5 * (t0 + t1)
        min_geom_gap = min(min_geom_gap, (t_ln - t_geom) / t_arith)
        min_arith_gap = min(min_arith_gap, (t_arith - t_ln) / t_arith)

        h = 1.0e-7 * max(1.0, t1)
        fd = (log_mean_temp(t0, t1 + h) - log_mean_temp(t0, t1 - h)) / (2.0 * h)
        max_deriv_fd_err = max(max_deriv_fd_err, abs(dt_ln - fd) / max(1.0, abs(dt_ln)))

        if abs(t1 - t0) > 1.0:
            t_amb_mid = 0.5 * (t_ln + t_arith)
            if (t_arith - t_amb_mid) * (t_ln - t_amb_mid) < 0.0:
                sign_mismatch_count += 1

    assert max_rel_tln < 5.0e-16, f"T_ln precision degraded: {max_rel_tln}"
    assert max_ds_id_err < 1.0e-15, f"Delta S_th identity error too large: {max_ds_id_err}"
    assert min_geom_gap >= -5.0e-16, f"Geometric bound violated: {min_geom_gap}"
    assert min_arith_gap >= -5.0e-16, f"Arithmetic bound violated: {min_arith_gap}"
    assert max_deriv_fd_err < 1.0e-8, f"dT_ln/dT_1 FD mismatch: {max_deriv_fd_err}"
    assert sign_mismatch_count > 0, "Expected T_ln < T_amb < T_bar counterexamples!"

    # Explicit Dynamical Counterexample: Arithmetic-Mean vs Logarithmic-Mean Passive Cooling
    t0_ce, t_amb_ce = 900.0, 300.0
    c_ce, g_ce = 1.0, 1.0
    dt_ce = 5.6  # alpha = 2.8
    alpha_ce = 0.5 * dt_ce * g_ce / c_ce
    t1_arith = t_amb_ce + ((1.0 - alpha_ce) / (1.0 + alpha_ce)) * (t0_ce - t_amb_ce)
    tbar_arith = 0.5 * (t0_ce + t1_arith)
    tln_of_arith = log_mean_temp(t0_ce, t1_arith)
    q_sink_arith = dt_ce * g_ce * (tbar_arith - t_amb_ce)
    ds_tot_arith = c_ce * math.log(t1_arith / t0_ce) + q_sink_arith / t_amb_ce

    dt_neg = 8.0
    alpha_neg = 0.5 * dt_neg * g_ce / c_ce
    t1_arith_neg = t_amb_ce + ((1.0 - alpha_neg) / (1.0 + alpha_neg)) * (t0_ce - t_amb_ce)

    def solve_passive_log_mean(t_start: float, dt_step: float) -> Tuple[float, float, float]:
        tau1 = math.log(t_amb_ce)
        for _ in range(40):
            t1 = math.exp(tau1)
            dt_t = t1 - t_start
            t_ln_v, dt_ln_v = log_mean_temp_from_dt(t_start, dt_t)
            res = c_ce * dt_t + dt_step * g_ce * (t_ln_v - t_amb_ce)
            if abs(res) < 1.0e-14:
                break
            jac_tau = t1 * (c_ce + dt_step * g_ce * dt_ln_v)
            tau1 += max(-2.0, min(2.0, -res / jac_tau))
        t1 = math.exp(tau1)
        dt_t = t1 - t_start
        t_ln_v, _ = log_mean_temp_from_dt(t_start, dt_t)
        q_sink = dt_step * g_ce * (t_ln_v - t_amb_ce)
        ds_tot = c_ce * math.log(t1 / t_start) + q_sink / t_amb_ce
        first_law_err = abs(c_ce * dt_t + q_sink)
        return t1, ds_tot, first_law_err

    t1_ln_56, ds_tot_ln_56, fl_ln_56 = solve_passive_log_mean(t0_ce, dt_ce)
    t1_ln_80, ds_tot_ln_80, fl_ln_80 = solve_passive_log_mean(t0_ce, dt_neg)

    assert ds_tot_arith < -1.0, f"Expected arithmetic-mean Second-Law violation, got {ds_tot_arith}"
    assert t1_arith_neg < 0.0, f"Expected arithmetic-mean negative Kelvin T_1, got {t1_arith_neg}"
    assert t1_ln_56 > 0.0 and ds_tot_ln_56 > 0.0 and fl_ln_56 < 1.0e-12
    assert t1_ln_80 > 0.0 and ds_tot_ln_80 > 0.0 and fl_ln_80 < 1.0e-12

    min_log_mean_s_prod = float("inf")
    max_clausius_formula_diff = 0.0
    for _ in range(10000):
        t0 = float(np.exp(rng.uniform(-1.0, 8.0)))
        t1 = float(np.exp(rng.uniform(-1.0, 8.0)))
        t_amb = float(np.exp(rng.uniform(-1.0, 8.0)))
        p_diss = float(rng.uniform(0.0, 50.0))
        g_th = float(rng.uniform(0.0, 10.0))
        dt = float(10.0 ** rng.uniform(-6.0, 2.0))
        t_ln = log_mean_temp(t0, t1)
        q_sink = dt * g_th * (t_ln - t_amb)
        du_th = dt * p_diss - q_sink
        ds_th = du_th / t_ln
        ds_tot = ds_th + q_sink / t_amb
        ds_closed = (dt * p_diss) / t_ln + dt * g_th * ((t_ln - t_amb) ** 2) / (t_ln * t_amb)
        min_log_mean_s_prod = min(min_log_mean_s_prod, ds_tot)
        max_clausius_formula_diff = max(
            max_clausius_formula_diff, abs(ds_tot - ds_closed) / max(1.0, abs(ds_closed))
        )

    assert min_log_mean_s_prod >= 0.0
    assert max_clausius_formula_diff < 1.0e-14

    return {
        "max_rel_tln_err": max_rel_tln,
        "max_ds_id_err": max_ds_id_err,
        "min_geom_gap": min_geom_gap,
        "min_arith_gap": min_arith_gap,
        "max_tln_deriv_fd_err": max_deriv_fd_err,
        "arith_counterexample_t1_K": t1_arith,
        "arith_counterexample_tbar_K": tbar_arith,
        "arith_counterexample_tln_K": tln_of_arith,
        "arith_counterexample_ds_tot_J_per_K": ds_tot_arith,
        "arith_neg_kelvin_t1_K": t1_arith_neg,
        "logmean_same_step_t1_K": t1_ln_56,
        "logmean_same_step_ds_tot_J_per_K": ds_tot_ln_56,
        "logmean_dt8_t1_K": t1_ln_80,
        "logmean_dt8_ds_tot_J_per_K": ds_tot_ln_80,
    }


def verify_thermo_resistor_and_diode() -> Dict[str, float]:
    rng = np.random.default_rng(20261214)

    v_supply = 12.0
    c_th_ptc = 0.025     # J / K
    g_th_ptc = 0.015     # W / K
    t_amb = 300.0
    r0_ptc = 2.0         # Ohm at 300 K
    alpha_ptc = 4.5e-3   # K^-1
    beta_ptc = 6.0e-7    # K^-2
    r_min_ptc = 0.15     # Matthiessen impurity floor [Ohm]
    delta_r_ptc = 0.02   # Smooth C^inf transition width [Ohm]

    min_r_ptc = min(
        r_ptc_poly_and_deriv(T, r0_ptc, t_amb, alpha_ptc, beta_ptc, r_min_ptc, delta_r_ptc)[0]
        for T in np.geomspace(1.0e-2, 5000.0, 2000)
    )
    min_r_ntc = min(
        r_ntc_and_deriv(T, 0.5, 50.0, 3500.0, t_amb)[0]
        for T in np.geomspace(1.0, 2000.0, 2000)
    )
    assert min_r_ptc > r_min_ptc
    assert min_r_ntc > 0.5

    # Solve PTC transient in step increment dT = T_1 - T_0 (zero subtraction floor!)
    dt = 2.0e-3
    theta_curr = 0.0  # T_curr - T_amb
    cum_w_elec = 0.0
    cum_q_sink = 0.0
    max_step_fl_ptc = 0.0
    min_step_ds_ptc = float("inf")
    i_peak_ptc = 0.0
    i_steady_ptc = 0.0

    for step in range(250):
        t_curr = t_amb + theta_curr
        d_temp = 0.0
        for _ in range(30):
            t_bar = t_curr + 0.5 * d_temp
            r_val, dr_dt = r_ptc_poly_and_deriv(
                t_bar, r0_ptc, t_amb, alpha_ptc, beta_ptc, r_min_ptc, delta_r_ptc
            )
            t_ln, dt_ln = log_mean_temp_from_dt(t_curr, d_temp)
            i_bar = v_supply / r_val
            res = c_th_ptc * d_temp + dt * g_th_ptc * (t_ln - t_amb) - dt * (v_supply * i_bar)
            if abs(res) <= 1.0e-18:
                break
            jac = (
                c_th_ptc
                + dt * g_th_ptc * dt_ln
                + dt * (v_supply * v_supply) * (0.5 * dr_dt) / (r_val * r_val)
            )
            corr = -res / jac
            while t_curr + d_temp + corr <= 0.0:
                corr *= 0.5
            d_temp += corr
            if abs(corr) <= 1.0e-16 * max(1.0, abs(d_temp)):
                break

        t_bar = t_curr + 0.5 * d_temp
        r_val, _ = r_ptc_poly_and_deriv(
            t_bar, r0_ptc, t_amb, alpha_ptc, beta_ptc, r_min_ptc, delta_r_ptc
        )
        t_ln, _ = log_mean_temp_from_dt(t_curr, d_temp)
        i_bar = v_supply / r_val
        w_step = dt * v_supply * i_bar
        du_step = c_th_ptc * d_temp
        dq_step = dt * g_th_ptc * (t_ln - t_amb)
        ds_step = c_th_ptc * _exact_ln_ratio_from_dt(t_curr, d_temp) + dq_step / t_amb

        max_step_fl_ptc = max(max_step_fl_ptc, abs(du_step + dq_step - w_step))
        min_step_ds_ptc = min(min_step_ds_ptc, ds_step)
        cum_w_elec += w_step
        cum_q_sink += dq_step
        if step == 0:
            i_peak_ptc = i_bar
        i_steady_ptc = i_bar
        theta_curr += d_temp

    t_ptc_final = t_amb + theta_curr
    cum_fl_ptc = abs(c_th_ptc * theta_curr + cum_q_sink - cum_w_elec)
    assert max_step_fl_ptc < 1.0e-16, f"PTC step First-Law residual: {max_step_fl_ptc}"
    assert min_step_ds_ptc > 0.0, f"PTC Second-Law violated: {min_step_ds_ptc}"

    # NTC soft-start series surge limiter charging R_load = 4 Ohm under 24 V
    r_load = 4.0
    v_bus = 24.0
    c_th_ntc = 0.08
    g_th_ntc = 0.04
    r_inf_ntc, r0_ntc, b_ntc = 0.2, 20.0, 3200.0
    theta_ntc = 0.0
    max_step_fl_ntc = 0.0
    min_step_ds_ntc = float("inf")
    i_start_ntc = 0.0
    i_hot_ntc = 0.0

    for step in range(250):
        t_ntc = t_amb + theta_ntc
        d_temp = 0.0
        for _ in range(30):
            t_bar = t_ntc + 0.5 * d_temp
            r_n, dr_n = r_ntc_and_deriv(t_bar, r_inf_ntc, r0_ntc, b_ntc, t_amb)
            t_ln, dt_ln = log_mean_temp_from_dt(t_ntc, d_temp)
            r_tot = r_n + r_load
            i_bar = v_bus / r_tot
            p_ntc = r_n * i_bar * i_bar
            dp_dt1 = 0.5 * dr_n * (v_bus * v_bus) * (r_load - r_n) / (r_tot ** 3)
            res = c_th_ntc * d_temp + dt * g_th_ntc * (t_ln - t_amb) - dt * p_ntc
            if abs(res) <= 1.0e-18:
                break
            jac = c_th_ntc + dt * g_th_ntc * dt_ln - dt * dp_dt1
            corr = -res / jac
            while t_ntc + d_temp + corr <= 0.0:
                corr *= 0.5
            d_temp += corr
            if abs(corr) <= 1.0e-16 * max(1.0, abs(d_temp)):
                break

        t_bar = t_ntc + 0.5 * d_temp
        r_n, _ = r_ntc_and_deriv(t_bar, r_inf_ntc, r0_ntc, b_ntc, t_amb)
        t_ln, _ = log_mean_temp_from_dt(t_ntc, d_temp)
        i_bar = v_bus / (r_n + r_load)
        v_ntc = r_n * i_bar
        w_ntc = dt * v_ntc * i_bar
        du_ntc = c_th_ntc * d_temp
        dq_ntc = dt * g_th_ntc * (t_ln - t_amb)
        ds_ntc = c_th_ntc * _exact_ln_ratio_from_dt(t_ntc, d_temp) + dq_ntc / t_amb
        max_step_fl_ntc = max(max_step_fl_ntc, abs(du_ntc + dq_ntc - w_ntc))
        min_step_ds_ntc = min(min_step_ds_ntc, ds_ntc)
        if step == 0:
            i_start_ntc = i_bar
        i_hot_ntc = i_bar
        theta_ntc += d_temp

    t_ntc_final = t_amb + theta_ntc
    assert max_step_fl_ntc < 1.0e-16, f"NTC step First-Law residual: {max_step_fl_ntc}"
    assert min_step_ds_ntc > 0.0

    # ThermoShockleyDiode passivity, Jacobian FD, & coupled MNA in increment form (dv, dT)
    min_diode_power = float("inf")
    max_diode_jac_err = 0.0
    for _ in range(5000):
        v_test = float(rng.uniform(-40.0, 0.95))
        t_test = float(rng.uniform(50.0, 600.0))
        i_d, did_dv, did_dt = shockley_thermo_current_and_derivs(v_test, t_test, 1.0e-12, 300.0, 1.0, 1.12)
        min_diode_power = min(min_diode_power, v_test * i_d)
        if -5.0 <= v_test <= 0.85 and 200.0 <= t_test <= 500.0:
            hv = 1.0e-7
            ht = 1.0e-5
            ip_v, _, _ = shockley_thermo_current_and_derivs(v_test + hv, t_test, 1.0e-12, 300.0, 1.0, 1.12)
            im_v, _, _ = shockley_thermo_current_and_derivs(v_test - hv, t_test, 1.0e-12, 300.0, 1.0, 1.12)
            ip_t, _, _ = shockley_thermo_current_and_derivs(v_test, t_test + ht, 1.0e-12, 300.0, 1.0, 1.12)
            im_t, _, _ = shockley_thermo_current_and_derivs(v_test, t_test - ht, 1.0e-12, 300.0, 1.0, 1.12)
            fd_v = (ip_v - im_v) / (2.0 * hv)
            fd_t = (ip_t - im_t) / (2.0 * ht)
            err_v = abs(did_dv - fd_v) / max(abs(i_d), abs(did_dv), 1.0e-12)
            err_t = abs(did_dt - fd_t) / max(abs(i_d), abs(did_dt), 1.0e-12)
            max_diode_jac_err = max(max_diode_jac_err, err_v, err_t)

    i_zero, _, _ = shockley_thermo_current_and_derivs(0.0, 350.0, 1.0e-12, 300.0, 1.0, 1.12)
    assert i_zero == 0.0
    assert min_diode_power >= 0.0
    assert max_diode_jac_err < 1.0e-8

    v_src = 5.0
    r_ser = 10.0
    c_par = 5.0e-4
    c_th_d = 0.004
    g_th_d = 0.008
    v_d0 = 0.0
    theta_d0 = 0.0
    dt_d = 5.0e-4
    max_step_fl_diode = 0.0
    min_step_ds_diode = float("inf")
    v_d_initial_on = 0.0

    for step in range(300):
        t_d0 = t_amb + theta_d0
        # Warm-start midpoint voltage clamped below 0.75 V so trial i_D never starts at 10^10 A
        dv_s = 2.0 * (min(v_d0, 0.70) - v_d0)
        dt_s = 0.0
        for _ in range(60):
            v_bar = v_d0 + 0.5 * dv_s
            t_bar = t_d0 + 0.5 * dt_s
            i_d, did_dv, did_dt = shockley_thermo_current_and_derivs(v_bar, t_bar, 1.0e-12, 300.0, 1.0, 1.12)
            t_ln, dt_ln = log_mean_temp_from_dt(t_d0, dt_s)
            i_c = c_par * dv_s / dt_d
            i_r = (v_bar - v_src) / r_ser

            f1 = i_c + i_r + i_d
            f2 = c_th_d * dt_s + dt_d * g_th_d * (t_ln - t_amb) - dt_d * (v_bar * i_d)
            if max(abs(f1), abs(f2)) <= 1.0e-18:
                break

            j11 = (c_par / dt_d) + (0.5 / r_ser) + 0.5 * did_dv
            j12 = 0.5 * did_dt
            j21 = -dt_d * (0.5 * i_d + 0.5 * v_bar * did_dv)
            j22 = c_th_d + dt_d * g_th_d * dt_ln - dt_d * (0.5 * v_bar * did_dt)

            det = j11 * j22 - j12 * j21
            cdv = (-f1 * j22 + f2 * j12) / det
            cdt = (-j11 * f2 + j21 * f1) / det
            # Standard Shockley thermal-voltage step limiting (|0.5*delta_v| <= 0.15 V) + positive T guard
            alpha_ls = min(1.0, 0.20 / max(1.0e-12, abs(cdv)), 25.0 / max(1.0e-12, abs(cdt)))
            while t_d0 + dt_s + alpha_ls * cdt <= 0.1 * t_d0:
                alpha_ls *= 0.5
            dv_s += alpha_ls * cdv
            dt_s += alpha_ls * cdt
            if max(abs(cdv), abs(cdt)) <= 1.0e-16:
                break

        v_bar = v_d0 + 0.5 * dv_s
        t_bar = t_d0 + 0.5 * dt_s
        i_d, _, _ = shockley_thermo_current_and_derivs(v_bar, t_bar, 1.0e-12, 300.0, 1.0, 1.12)
        t_ln, _ = log_mean_temp_from_dt(t_d0, dt_s)
        du_c = c_par * v_bar * dv_s
        q_r = dt_d * ((v_bar - v_src) ** 2) / r_ser
        du_th = c_th_d * dt_s
        q_sink = dt_d * g_th_d * (t_ln - t_amb)
        w_src = dt_d * v_src * ((v_src - v_bar) / r_ser)

        fl_tot = abs((du_c + q_r + du_th + q_sink) - w_src)
        fl_loc = abs((du_th + q_sink) - dt_d * v_bar * i_d)
        ds_diode = c_th_d * _exact_ln_ratio_from_dt(t_d0, dt_s) + q_sink / t_amb

        max_step_fl_diode = max(max_step_fl_diode, fl_tot, fl_loc)
        min_step_ds_diode = min(min_step_ds_diode, ds_diode)
        v_d0 += dv_s
        theta_d0 += dt_s
        if step == 40:
            v_d_initial_on = v_d0

    t_d_final = t_amb + theta_d0
    assert max_step_fl_diode < 1.0e-16, f"Diode First-Law residual: {max_step_fl_diode}"
    assert min_step_ds_diode >= 0.0, f"Diode Second-Law violated: {min_step_ds_diode}"
    assert v_d0 < v_d_initial_on, "Expected negative dV_F/dT self-heating voltage drop!"

    return {
        "ptc_i_peak_A": i_peak_ptc,
        "ptc_i_steady_A": i_steady_ptc,
        "ptc_T_final_K": t_ptc_final,
        "ptc_max_step_fl_J": max_step_fl_ptc,
        "ptc_cum_fl_J": cum_fl_ptc,
        "ptc_min_step_ds_J_per_K": min_step_ds_ptc,
        "ntc_i_start_A": i_start_ntc,
        "ntc_i_hot_A": i_hot_ntc,
        "ntc_T_final_K": t_ntc_final,
        "ntc_max_step_fl_J": max_step_fl_ntc,
        "diode_max_jac_rel_err": max_diode_jac_err,
        "diode_vf_step5_V": v_d_initial_on,
        "diode_vf_final_V": v_d0,
        "diode_T_final_K": t_d_final,
        "diode_max_step_fl_J": max_step_fl_diode,
        "diode_min_step_ds_J_per_K": min_step_ds_diode,
    }


def verify_thermo_curie_inductor() -> Dict[str, float]:
    rng = np.random.default_rng(20261215)

    l_inf = 1.0e-3
    phi_sat0 = 0.05
    i_sat = 1.0
    t_curie = 400.0
    dt_curie = 30.0

    kernel_tanh = ThermoCurieInductorKernel(
        l_inf=l_inf,
        phi_sat0=phi_sat0,
        i_sat=i_sat,
        theta_fn=lambda T: curie_factor_tanh(T, t_curie, dt_curie),
        theta_step_fn=lambda T0, dT: curie_step_tanh(T0, dT, t_curie, dt_curie),
    )
    kernel_alg = ThermoCurieInductorKernel(
        l_inf=l_inf,
        phi_sat0=phi_sat0,
        i_sat=i_sat,
        theta_fn=lambda T: curie_factor_algebraic(T, t_curie, 4.0),
    )

    i_test_dc = 5.0
    t_test_dc = 300.0
    th_dc, _ = curie_factor_tanh(t_test_dc, t_curie, dt_curie)
    wrong_coenergy_ibar_at_5A = (
        l_inf * i_test_dc + phi_sat0 * th_dc * math.tanh(i_test_dc / i_sat)
    ) / (l_inf + phi_sat0 * th_dc * kernel_tanh.ds_di(i_test_dc))
    true_field_ibar_at_5A, _, _, _, _, _ = kernel_tanh.eval_step(
        i_test_dc, i_test_dc, t_test_dc, 350.0
    )
    assert abs(true_field_ibar_at_5A - i_test_dc) == 0.0

    max_2d_dg_err = 0.0
    max_isoflux_dphi = 0.0
    max_isoflux_dg_err = 0.0
    max_jac_rel_err = 0.0

    for kern in (kernel_tanh, kernel_alg):
        for i_tie in (-20.0, -1.5, 0.0, 0.7, 12.0):
            i_bar, _, _, q_mc, _, _, dphi, du = kern.eval_step_from_deltas(i_tie, 0.0, 290.0, 150.0)
            err = abs(du - (i_bar * dphi + q_mc))
            max_2d_dg_err = max(max_2d_dg_err, err)

        for i0_iso, t0_iso, t1_iso in [
            (1.8, 310.0, 430.0),
            (-2.5, 350.0, 420.0),
            (0.4, 280.0, 460.0),
            (6.0, 320.0, 500.0),
        ]:
            target_phi = kern.phi(i0_iso, t0_iso)
            i1_iso = i0_iso
            for _ in range(40):
                f_val = kern.phi(i1_iso, t1_iso) - target_phi
                if abs(f_val) < 1.0e-16:
                    break
                df_di, _ = kern.dphi_di_dT(i1_iso, t1_iso)
                i1_iso -= f_val / df_di
            i_bar, _, _, q_mc, _, _, dphi_iso, du_iso = kern.eval_step_from_deltas(
                i0_iso, i1_iso - i0_iso, t0_iso, t1_iso - t0_iso
            )
            assert math.isfinite(i_bar) and math.isfinite(q_mc)
            err_iso = abs(du_iso - (i_bar * dphi_iso + q_mc))
            max_isoflux_dphi = max(max_isoflux_dphi, abs(dphi_iso))
            max_isoflux_dg_err = max(max_isoflux_dg_err, err_iso)

        for k in range(3000):
            i0 = float(rng.uniform(-15.0, 15.0))
            if k % 3 == 0:
                di = float(10.0 ** rng.uniform(-15.0, -3.5)) * (1.0 if rng.random() < 0.5 else -1.0)
            else:
                di = float(rng.uniform(-15.0, 15.0)) - i0
            t0 = float(rng.uniform(250.0, 550.0))
            dT = float(rng.uniform(250.0, 550.0)) - t0

            i_bar, dib_di1, dib_dt1, q_mc, dq_di1, dq_dt1, dphi, du = kern.eval_step_from_deltas(
                i0, di, t0, dT
            )
            max_2d_dg_err = max(max_2d_dg_err, abs(du - (i_bar * dphi + q_mc)) / max(1.0, abs(du)))

            # Also verify consistency between direct state difference and product-rule dU_mag, dPhi
            du_state = kern.u_mag(i0 + di, t0 + dT) - kern.u_mag(i0, t0)
            dphi_state = kern.phi(i0 + di, t0 + dT) - kern.phi(i0, t0)
            assert abs(du - du_state) < 1.0e-14 and abs(dphi - dphi_state) < 1.0e-14

            if k < 400:
                hi = 2.0e-6 * max(1.0, abs(i0 + di))
                ht = 1.0e-5 * max(1.0, abs(t0 + dT))
                ib_pi, _, _, q_pi, _, _, _, _ = kern.eval_step_from_deltas(i0, di + hi, t0, dT)
                ib_mi, _, _, q_mi, _, _, _, _ = kern.eval_step_from_deltas(i0, di - hi, t0, dT)
                ib_pt, _, _, q_pt, _, _, _, _ = kern.eval_step_from_deltas(i0, di, t0, dT + ht)
                ib_mt, _, _, q_mt, _, _, _, _ = kern.eval_step_from_deltas(i0, di, t0, dT - ht)

                fd_ib_i = (ib_pi - ib_mi) / (2.0 * hi)
                fd_ib_t = (ib_pt - ib_mt) / (2.0 * ht)
                fd_q_i = (q_pi - q_mi) / (2.0 * hi)
                fd_q_t = (q_pt - q_mt) / (2.0 * ht)

                max_jac_rel_err = max(
                    max_jac_rel_err,
                    abs(dib_di1 - fd_ib_i) / max(1.0, abs(dib_di1)),
                    abs(dib_dt1 - fd_ib_t) / max(1.0, abs(dib_dt1)),
                    abs(dq_di1 - fd_q_i) / max(1.0, abs(dq_di1)),
                    abs(dq_dt1 - fd_q_t) / max(1.0, abs(dq_dt1)),
                )

    assert max_2d_dg_err < 5.0e-16, f"2D discrete-gradient error too high: {max_2d_dg_err}"
    assert max_isoflux_dg_err < 3.0e-16, f"Iso-flux discrete-gradient error: {max_isoflux_dg_err}"
    assert max_jac_rel_err < 5.0e-8, f"Curie Jacobian FD mismatch: {max_jac_rel_err}"

    # Full Coupled AC Magnetothermal Circuit Simulation in increment unknowns (dv, di, dT):
    t_c_sim = 360.0
    dt_c_sim = 15.0
    sim_kern = ThermoCurieInductorKernel(
        l_inf=2.0e-3,
        phi_sat0=0.04,
        i_sat=0.8,
        theta_fn=lambda T: curie_factor_tanh(T, t_c_sim, dt_c_sim),
        theta_step_fn=lambda T0, dT: curie_step_tanh(T0, dT, t_c_sim, dt_c_sim),
    )
    t_amb = 300.0
    c_th_core = 0.030
    g_th_core = 0.010
    g_eddy = 0.12
    r_series = 1.5
    v_amp = 28.0
    freq = 60.0
    dt = 2.0e-4
    n_steps = 800

    v0 = 0.0
    i0 = 0.0
    theta_0 = 0.0

    u_mag_init = sim_kern.u_mag(i0, t_amb + theta_0)
    cum_w_src = 0.0
    cum_q_rser = 0.0
    cum_q_sink = 0.0
    max_step_core_fl = 0.0
    max_step_net_fl = 0.0
    l_diff_initial = sim_kern.dphi_di_dT(0.0, t_amb)[0]

    for step in range(n_steps):
        T0 = t_amb + theta_0
        t_mid = (step + 0.5) * dt
        v_src_mid = v_amp * math.sin(2.0 * math.pi * freq * t_mid)

        dv_s, di_s, dT_s = 0.0, 0.0, 0.0
        for _ in range(40):
            v_bar = v0 + 0.5 * dv_s
            i_bar, dib_di1, dib_dt1, q_mc, dq_di1, dq_dt1, dphi, _ = sim_kern.eval_step_from_deltas(
                i0, di_s, T0, dT_s
            )
            t_ln, dt_ln = log_mean_temp_from_dt(T0, dT_s)
            dphi_di1, dphi_dt1 = sim_kern.dphi_di_dT(i0 + di_s, T0 + dT_s)

            i_eddy = g_eddy * v_bar
            q_eddy = dt * g_eddy * (v_bar * v_bar)

            f_kcl = ((v_bar - v_src_mid) / r_series) + i_eddy + i_bar
            f_phi = dphi - dt * v_bar
            f_th = c_th_core * dT_s + q_mc + dt * g_th_core * (t_ln - t_amb) - q_eddy

            if max(abs(f_kcl), abs(f_phi), abs(f_th)) <= 1.0e-18:
                break

            J = np.array(
                [
                    [0.5 * ((1.0 / r_series) + g_eddy), dib_di1, dib_dt1],
                    [-0.5 * dt, dphi_di1, dphi_dt1],
                    [-dt * g_eddy * v_bar, dq_di1, c_th_core + dq_dt1 + dt * g_th_core * dt_ln],
                ],
                dtype=np.float64,
            )
            rhs = -np.array([f_kcl, f_phi, f_th], dtype=np.float64)
            delta_vec = np.linalg.solve(J, rhs)
            alpha_ls = 1.0
            while T0 + dT_s + alpha_ls * float(delta_vec[2]) <= 0.0:
                alpha_ls *= 0.5
            dv_s += alpha_ls * float(delta_vec[0])
            di_s += alpha_ls * float(delta_vec[1])
            dT_s += alpha_ls * float(delta_vec[2])
            if float(np.max(np.abs(delta_vec))) <= 1.0e-16:
                break

        v_bar = v0 + 0.5 * dv_s
        i_bar, _, _, q_mc, _, _, dphi, du_mag = sim_kern.eval_step_from_deltas(i0, di_s, T0, dT_s)
        t_ln, _ = log_mean_temp_from_dt(T0, dT_s)

        du_th = c_th_core * dT_s
        dq_sink = dt * g_th_core * (t_ln - t_amb)
        dq_eddy = dt * g_eddy * (v_bar * v_bar)

        step_core_fl = abs((du_mag + du_th + dq_sink) - (dt * v_bar * i_bar + dq_eddy))
        max_step_core_fl = max(max_step_core_fl, step_core_fl)

        i_src = (v_src_mid - v_bar) / r_series
        w_src = dt * v_src_mid * i_src
        dq_rser = dt * ((v_src_mid - v_bar) ** 2) / r_series
        step_net_fl = abs((du_mag + du_th + dq_sink + dq_rser) - w_src)
        max_step_net_fl = max(max_step_net_fl, step_net_fl)

        cum_w_src += w_src
        cum_q_rser += dq_rser
        cum_q_sink += dq_sink
        v0 += dv_s
        i0 += di_s
        theta_0 += dT_s

    T_final = t_amb + theta_0
    l_diff_final = sim_kern.dphi_di_dT(0.0, T_final)[0]
    u_mag_final = sim_kern.u_mag(i0, T_final)
    u_th_final = c_th_core * theta_0
    cum_net_fl = abs(((u_mag_final - u_mag_init) + u_th_final + cum_q_sink + cum_q_rser) - cum_w_src)

    assert max_step_core_fl < 1.0e-16, f"Curie step First-Law residual: {max_step_core_fl}"
    assert max_step_net_fl < 1.0e-16, f"Network step First-Law residual: {max_step_net_fl}"
    assert T_final > t_c_sim, f"Expected core to self-heat above Curie point {t_c_sim} K, got {T_final} K"
    assert l_diff_final < 0.2 * l_diff_initial, "Expected >5x Curie inductance collapse!"

    return {
        "wrong_coenergy_ibar_at_5A": wrong_coenergy_ibar_at_5A,
        "true_field_ibar_at_5A": true_field_ibar_at_5A,
        "max_2d_dg_err_J": max_2d_dg_err,
        "max_isoflux_dphi_Wb": max_isoflux_dphi,
        "max_isoflux_dg_err_J": max_isoflux_dg_err,
        "max_jac_rel_err": max_jac_rel_err,
        "curie_sim_T_final_K": T_final,
        "curie_sim_L0_initial_H": l_diff_initial,
        "curie_sim_L0_final_H": l_diff_final,
        "curie_sim_max_step_core_fl_J": max_step_core_fl,
        "curie_sim_max_step_net_fl_J": max_step_net_fl,
        "curie_sim_cum_net_fl_J": cum_net_fl,
    }


def main() -> None:
    print("=" * 78)
    print("SUBAGENT 1: FIRST-PRINCIPLES ELECTRO-THERMAL & MAGNETOTHERMAL VERIFICATION")
    print("=" * 78)

    sec2 = verify_logarithmic_mean_and_second_law()
    print("\n[1] Logarithmic Mean T_ln & Emergent Discrete Clausius Second Law:")
    for k, v in sec2.items():
        print(f"    {k:42s} = {v:.6e}" if (abs(v) < 1e-2 or abs(v) > 1e4) and v != 0.0 else f"    {k:42s} = {v:.8f}")

    res_d = verify_thermo_resistor_and_diode()
    print("\n[2] ThermoResistor (Matthiessen PTC + Arrhenius NTC) & ThermoShockleyDiode:")
    for k, v in res_d.items():
        print(f"    {k:42s} = {v:.6e}" if (abs(v) < 1e-2 or abs(v) > 1e4) and v != 0.0 else f"    {k:42s} = {v:.8f}")

    curie = verify_thermo_curie_inductor()
    print("\n[3] ThermoCurieInductor (2D Discrete Gradient, Iso-Flux Safety, & AC Curie Collapse):")
    for k, v in curie.items():
        print(f"    {k:42s} = {v:.6e}" if (abs(v) < 1e-2 or abs(v) > 1e4) and v != 0.0 else f"    {k:42s} = {v:.8f}")

    print("\nALL ELECTRO-THERMAL & MAGNETOTHERMAL FIRST/SECOND-LAW CHECKS PASSED!")


if __name__ == "__main__":
    main()
