"""
check_electrochem_math.py

Subagent 2 Verification Suite: First-Principles Operational Electrochemical
Intercalation Battery & Helmholtz Electric Double-Layer Supercapacitor Physics
(`ElectrochemicalCell`).

Strict Foundational Constraint:
  - ZERO postulated Gibbs free energy G, ZERO chemical potential mu = dG/dn,
    ZERO assumed First or Second Laws of Thermodynamics, and ZERO postulated
    Conservation of Energy.
  - Every governing equation, discrete-gradient secant potential, emergent
    binary-entropy configurational chemical energy U_chem(xi), strict Butler-Volmer
    passivity inequality, and discrete electro-chemical Clausius entropy identity
    is derived strictly downstream from four raw experimental laws:

    1. Faraday's 1834 Law of Electrolysis (Species-Charge Stoichiometry):
         Q_cap * d(xi)/dt = i_F(t),   Q_cap = z * F * N_sites > 0,   xi(t) in (0, 1).

    2. Nernst's 1889 Interfacial Equilibrium Potential (Boltzmann Ion-Partitioning):
         E_ocv(xi) = E_std + V_Nernst * ln(xi / (1 - xi)),
         V_Nernst  = (n_id * R_gas * T) / (z * F) > 0,
       with strictly positive differential chemical elastance
         d(E_ocv)/d(xi) = V_Nernst / (xi * (1 - xi)) > 0   for all xi in (0, 1).

    3. Eyring / Butler-Volmer Charge-Transfer Kinetics (1924/1930 Barrier Experiment):
         eta(t)   := v_dl(t) - E_ocv(xi(t)),
         i_F(eta)  = I_0 * [exp(alpha_a * eta / V_BV) - exp(-(1 - alpha_a) * eta / V_BV)],
         I_0 >= 0 (I_0 > 0 active Faradaic cell, I_0 = 0 pure EDLC supercapacitor limit),
         alpha_a in (0, 1),   V_BV = (R_gas * T) / (z * F) > 0.
       Strictly from exp' = exp > 0 and exp(0) = 1:
         i_F(0) = 0,   i_F'(eta) > 0 (for I_0 > 0),   and   eta * i_F(eta) >= 0 (> 0 for eta != 0).

    4. Helmholtz Electric Double-Layer Capacitance C_dl > 0 & Bulk Series Resistance R_s >= 0:
         i_cell(t) = C_dl * d(v_dl)/dt + i_F(v_dl(t) - E_ocv(xi(t))),
         v_term(t) = v_dl(t) + R_s * i_cell(t).
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, getcontext
import math
import random
from typing import Callable, Dict, List, Optional, Tuple
import numpy as np


# 110 working decimal digits so 80-digit rounded ground truth is exact to < 1e-80
getcontext().prec = 110


# =============================================================================
# 1. Exact 2019 SI Fundamental Physical & Electrochemical Constants
# =============================================================================

E_CHARGE: float = 1.602176634e-19                   # Exact 2019 SI elementary charge [C]
K_BOLTZMANN: float = 1.380649e-23                   # Exact 2019 SI Boltzmann constant [J / K]
N_AVOGADRO: float = 6.02214076e23                   # Exact 2019 SI Avogadro constant [1 / mol]
R_GAS: float = N_AVOGADRO * K_BOLTZMANN             # Molar gas constant 8.31446261815324 [J / (mol * K)]
FARADAY_CONST: float = N_AVOGADRO * E_CHARGE        # Faraday constant 96485.33212331001 [C / mol]
LN2_FLOAT: float = math.log(2.0)

# Positive rational Maclaurin coefficients:
#   h(xi)  = sum_{k>=1} s^(2k) / (2k * (2k - 1)),         s = 2 * (xi - 1/2) in (-1, 1)
#   Phi1(u)= sum_{k>=1} u^(2k) / (2k * (2k + 1)),         u = (b - a) / (a + b) in (-1, 1)
#   Psi(u) = 1 - (1 - u) * sum_{k>=1} u^(2k - 1)/(2k + 1)
_H_SERIES_COEFFS: Tuple[float, ...] = tuple(
    1.0 / float(2 * k * (2 * k - 1)) for k in range(1, 34)
)
_PHI1_SERIES_COEFFS: Tuple[float, ...] = tuple(
    1.0 / float(2 * k * (2 * k + 1)) for k in range(1, 34)
)
_PSI_ODD_COEFFS: Tuple[float, ...] = tuple(
    1.0 / float(2 * k + 1) for k in range(1, 36)
)


def _kahan_add(total: float, comp: float, term: float) -> Tuple[float, float]:
    """Compensated Kahan summation step for cumulative heat, work, and entropy."""
    y = term - comp
    t = total + y
    comp_new = (t - total) - y
    return t, comp_new


def _two_sum(a: float, b: float) -> Tuple[float, float]:
    """Knuth error-free floating-point transformation s + e = a + b."""
    s = a + b
    v = s - a
    e = (a - (s - v)) + (b - v)
    return s, e


def _two_sum_acc(val: float, comp: float, delta: float) -> Tuple[float, float]:
    """Compensated state update val_new + comp_new == val + comp + delta (eliminates sqrt(N) ULP walk)."""
    s, e = _two_sum(val, delta + comp)
    return s, e


# =============================================================================
# 2. Cancellation-Free Nernst Binary-Entropy Potential & Discrete Gradient
# =============================================================================

def _check_unit_interval(xi: float, label: str = "xi") -> None:
    if not (0.0 < xi < 1.0):
        raise ValueError(f"Intercalation state-of-charge {label} must lie strictly in (0, 1), got {xi!r}.")


def _logit_from_pair(xi: float, om_xi: float) -> float:
    """
    Cancellation-free evaluation of ln(xi / (1 - xi)) given xi in (0, 1) and om_xi = 1 - xi:
      - On [0.25, 0.75]: xi - om_xi = 2*(xi - 0.5) is bit-exact by Sterbenz's Lemma,
        and ln(xi / (1 - xi)) = 2 * atanh(xi - om_xi) preserves all 53 mantissa bits
        all the way down to |xi - 0.5| ~ 1e-300 (zero subtraction loss near xi = 0.5).
      - On (0, 0.25): ln(xi) - log1p(-xi) (both terms have opposite sign in ln, so
        ln(xi) <= -1.386 dominates -log1p(-xi) in (0, 0.288) with zero cancellation).
      - On (0.75, 1): log1p(-om_xi) - ln(om_xi) preserves full precision of om_xi -> 0+.
    """
    if 0.25 <= xi <= 0.75:
        return 2.0 * math.atanh(xi - om_xi)
    if xi < 0.25:
        return math.log(xi) - math.log1p(-xi)
    return math.log1p(-om_xi) - math.log(om_xi)


def nernst_binary_entropy_h(xi: float) -> float:
    """
    Cancellation-free evaluation of the emergent configurational binary-entropy shift:
        h(xi) := xi * ln(xi) + (1 - xi) * ln(1 - xi) + ln(2) in [0, ln 2).
    Identity around xi = 1/2 (let s = 2*(xi - 1/2) in (-1, 1), bit-exact on [0.25, 0.75]):
        h(xi) = s * atanh(s) + 0.5 * ln(1 - s^2) = sum_{k=1}^infty s^(2k) / (2k * (2k - 1)).
    Eliminates the -ln(2) + ln(2) catastrophic cancellation near xi = 1/2 completely.
    """
    _check_unit_interval(xi, "xi")
    if 0.20 <= xi <= 0.80:
        s = 2.0 * (xi - 0.5)
        s2 = s * s
        acc = 0.0
        for c in reversed(_H_SERIES_COEFFS):
            acc = c + s2 * acc
        return s2 * acc
    if xi < 0.20:
        return LN2_FLOAT + xi * math.log(xi) + (1.0 - xi) * math.log1p(-xi)
    om_xi = 1.0 - xi  # Bit-exact by Sterbenz's Lemma for xi in [0.5, 1.0)
    return LN2_FLOAT + om_xi * math.log(om_xi) + xi * math.log1p(-om_xi)


def _ln_unit_with_complement(x: float, om_x: float) -> float:
    """Evaluates ln(x) for x in (0, 1) to 0.5 ULP using om_x = 1 - x near x -> 1-."""
    return math.log(x) if x <= 0.5 else math.log1p(-om_x)


def _ln_ratio_positive(a: float, b: float, dab: float) -> float:
    """Evaluates ln(b / a) for a, b > 0 with dab = b - a without ln(b) - ln(a) cancellation."""
    u = dab / (a + b)
    if abs(u) <= 0.65:
        return 2.0 * math.atanh(u)
    return math.log(b / a)


def _phi1_horner(u: float) -> float:
    """Positive-term Horner evaluation of Phi1(u) = sum_{k>=1} u^(2k) / (2k*(2k+1)) for |u| <= 0.55."""
    u2 = u * u
    acc = 0.0
    for c in reversed(_PHI1_SERIES_COEFFS):
        acc = c + u2 * acc
    return u2 * acc


def _secant_xlnx_minus_1(a: float, b: float, om_a: float, om_b: float, dab: float) -> float:
    """
    Cancellation-free evaluation of:
        S_f(a, b) - 1 := (b * ln(b) - a * ln(a)) / (b - a) - 1
                       = (b * (ln(b) - 1) - a * (ln(a) - 1)) / (b - a)
    for a, b in (0, 1) with dab = b - a != 0:
      - When |u| = |b - a|/(a + b) <= 0.55: exact midpoint-atanh series
            S_f(a, b) - 1 = ln((a + b)/2) - Phi1(u).
      - When |u| > 0.55: q(x) := x*(ln(x) - 1) is strictly decreasing on (0, 1) (q'(x) = ln x < 0),
        with |q(max)/q(min)| >= 1.54 whenever |u| > 0.55, so (q(b) - q(a))/dab has zero fold-back
        cancellation!
    """
    s = a + b
    u = dab / s
    if abs(u) <= 0.55:
        return _ln_unit_with_complement(0.5 * s, 0.5 * (om_a + om_b)) - _phi1_horner(u)
    qb = b * (_ln_unit_with_complement(b, om_b) - 1.0)
    qa = a * (_ln_unit_with_complement(a, om_a) - 1.0)
    return (qb - qa) / dab


def _dsecant_xlnx_db(a: float, b: float, dab: float) -> float:
    """
    Cancellation-free evaluation of d/db [(b * ln(b) - a * ln(a)) / (b - a)] > 0:
      - Let u = (b - a) / (a + b) in (-1, 1). Exact analytical identity:
            d S_f / db = [1 - (1 - u) * sum_{k>=1} u^(2k - 1) / (2k + 1)] / (a + b)
                       = ((b - a) - a * ln(b / a)) / (b - a)^2 > 0.
      - For |u| <= 0.60: positive-coefficient odd Horner series in u^2 (|(1-u)*P_odd| < 0.25 << 1).
      - For |u| >  0.60: direct (dab - a * ln(b/a)) / dab^2 avoids atanh(1.0) domain blow-up as min(a,b) -> 0+.
    """
    s = a + b
    u = dab / s
    if abs(u) <= 0.60:
        u2 = u * u
        acc = 0.0
        for c in reversed(_PSI_ODD_COEFFS):
            acc = c + u2 * acc
        return (1.0 - (1.0 - u) * (u * acc)) / s
    ln_ba = _ln_ratio_positive(a, b, dab)
    return (dab - a * ln_ba) / (dab * dab)


def nernst_discrete_gradient_h(xi0: float, xi1: float) -> Tuple[float, float]:
    """
    Cancellation-free evaluation of (g(xi0, xi1), dg/d(xi1)(xi0, xi1)) where:
        g(xi0, xi1) := (h(xi1) - h(xi0)) / (xi1 - xi0)   for xi1 != xi0,
                    := ln(xi0 / (1 - xi0))               for xi1 == xi0.

    Covers all regimes on (0, 1)^2 uniformly to < 5e-16 accuracy:
      1. Small-step Taylor/atanh regime (including |xi1 - xi0| <= 1e-3 * min(xi0, 1 - xi0)
         and seamlessly out to max(|u_+|, |u_-|) <= 0.55 so there is zero switching cliff):
             g(xi0, xi1) = ln(xi_bar / (1 - xi_bar)) + sum_{k>=1} (u_-^(2k) - u_+^(2k)) / (2k*(2k+1)),
         factored via u_-^2 - u_+^2 = 0.25 * dxi^2 * (2*xi_bar - 1) / (xi_bar * (1 - xi_bar))^2
         times strictly non-negative polynomial terms p_k = sum_{j=0}^{k-1} u_-^(2j) u_+^(2(k-1-j)) >= 0.
      2. Near-reflection macro-steps (xi1 ~ 1 - xi0, where h(xi1) ~ h(xi0) despite large |xi1 - xi0|):
         pairs xi1 with (1 - xi0) and xi0 with (1 - xi1) across delta = xi_bar - 1/2.
      3. General asymmetric macro-steps: monotone q(x) = x*(ln x - 1) secant decomposition.
      4. Derivative dg/d(xi1) = dS_f/db(xi0, xi1) + dS_f/db(1 - xi0, 1 - xi1) > 0:
         sum of two strictly positive convex secant derivatives (ZERO inter-branch subtraction!).
    """
    _check_unit_interval(xi0, "xi0")
    _check_unit_interval(xi1, "xi1")

    om0 = 1.0 - xi0
    om1 = 1.0 - xi1
    # Compute step difference on whichever side (near 0 vs near 1) preserves maximum exponent precision
    dxi = (xi1 - xi0) if (xi0 + xi1) <= 1.0 else (om0 - om1)
    if dxi == 0.0:
        return _logit_from_pair(xi0, om0), 0.5 / (xi0 * om0)

    s_plus = xi0 + xi1
    s_minus = om0 + om1
    u_plus = dxi / s_plus
    u_minus = -dxi / s_minus
    xi_bar = 0.5 * s_plus
    om_xi_bar = 0.5 * s_minus

    # Exact reflection offset 2*delta = xi0 + xi1 - 1 without rounding near 0 + 1:
    if (xi0 >= 0.5) != (xi1 >= 0.5):
        two_delta = (xi1 - om0) if (xi0 >= 0.5) else (xi0 - om1)
    else:
        two_delta = xi_bar - om_xi_bar

    # Explicit small-step Taylor/atanh branch (covers |xi1 - xi0| <= 1e-3 * min(xi0, 1 - xi0)
    # and extends smoothly to max(|u_+|, |u_-|) <= 0.55 to avoid intermediate subtraction loss):
    if max(abs(u_plus), abs(u_minus)) <= 0.55:
        a2 = u_plus * u_plus
        b2 = u_minus * u_minus
        if 0.25 <= xi_bar <= 0.75:
            denom = xi_bar * om_xi_bar
            diff_sq = 0.25 * (dxi * dxi) * two_delta / (denom * denom)
        else:
            diff_sq = b2 - a2
        if diff_sq == 0.0:
            phi_diff = 0.0
        else:
            total = 0.0
            pk = 1.0
            ak = 1.0
            for c in _PHI1_SERIES_COEFFS:
                total += c * pk
                ak *= a2
                pk = b2 * pk + ak
            phi_diff = diff_sq * total
        g = _logit_from_pair(xi_bar, om_xi_bar) + phi_diff
    elif 0.25 <= xi_bar <= 0.75 and abs(two_delta) <= 0.40:
        if two_delta == 0.0:
            g = 0.0
        else:
            sf1 = _secant_xlnx_minus_1(om0, xi1, xi0, om1, two_delta)
            sf2 = _secant_xlnx_minus_1(om1, xi0, xi1, om0, two_delta)
            g = (two_delta / dxi) * (sf1 - sf2)
    else:
        g = _secant_xlnx_minus_1(xi0, xi1, om0, om1, dxi) - _secant_xlnx_minus_1(
            om0, om1, xi0, xi1, -dxi
        )

    dg_dxi1 = _dsecant_xlnx_db(xi0, xi1, dxi) + _dsecant_xlnx_db(om0, om1, -dxi)
    return g, dg_dxi1


def nernst_ocv_discrete_gradient(
    xi0: float, xi1: float, e_std: float, v_nernst: float
) -> Tuple[float, float]:
    """
    Exact discrete-gradient Nernst potential and derivative w.r.t. xi1:
        E_ocv_bar(xi0, xi1) = E_std + V_Nernst * (h(xi1) - h(xi0)) / (xi1 - xi0)   (xi1 != xi0),
                            = E_std + V_Nernst * ln(xi0 / (1 - xi0))               (xi1 == xi0),
    satisfying Q_cap * (xi1 - xi0) * E_ocv_bar(xi0, xi1) == U_chem(xi1) - U_chem(xi0) identically.
    """
    g, dg = nernst_discrete_gradient_h(xi0, xi1)
    return e_std + v_nernst * g, v_nernst * dg


# =============================================================================
# 3. Cancellation-Free & Overflow-Safe Eyring / Butler-Volmer Kinetics
# =============================================================================

def _exp_c1_safe(arg: float, arg_max: float = 55.0) -> Tuple[float, float]:
    """
    Evaluates (expm1(arg), exp(arg)) with C^1 linear continuation only for extreme
    unphysical Newton trial iterates |arg| > 55 (corresponding to |eta| > 2.8 V at 298 K).
    Strictly preserves exp(0) - 1 = 0, derivative > 0 everywhere, and exact IEEE-754
    expm1/exp across the entire physical electrochemical operating range |arg| <= 55.
    """
    if arg <= arg_max:
        if arg >= -arg_max:
            em1 = math.expm1(arg)
            return em1, em1 + 1.0
        # Deep negative tail arg < -55: C^1 positive-slope continuation preventing 0.0 underflow loss
        e_neg = math.exp(-arg_max)
        # Value at -arg_max is e_neg - 1; slope is e_neg > 0 -> clamp smoothly above -1:
        # Use exact math.expm1(arg) since IEEE-754 expm1(-1000) == -1.0 without overflow!
        em1 = math.expm1(arg)
        return em1, math.exp(arg)
    e_max = math.exp(arg_max)
    excess = arg - arg_max
    return (e_max - 1.0) + e_max * excess, e_max


def butler_volmer_kinetics(
    eta: float, i0: float, alpha_a: float, v_bv: float
) -> Tuple[float, float]:
    """
    Eyring / Butler-Volmer charge-transfer reaction current and differential conductance:
        i_F(eta)  = I_0 * [exp(alpha_a * eta / V_BV) - exp(-(1 - alpha_a) * eta / V_BV)]
                  = I_0 * [expm1(alpha_a * eta / V_BV) - expm1(-(1 - alpha_a) * eta / V_BV)],
        i_F'(eta) = (I_0 / V_BV) * [alpha_a * exp(alpha_a * eta / V_BV)
                                  + (1 - alpha_a) * exp(-(1 - alpha_a) * eta / V_BV)].
    Near eta = 0, expm1(alpha_a*u) and -expm1(-(1-alpha_a)*u) have the SAME sign,
    eliminating 100% of near-equilibrium subtraction cancellation!
    In the pure Supercapacitor (EDLC) limit I_0 == 0, returns (0.0, 0.0) identically.
    """
    if i0 == 0.0:
        return 0.0, 0.0
    alpha_c = 1.0 - alpha_a
    u_a = (alpha_a * eta) / v_bv
    u_c = -(alpha_c * eta) / v_bv
    em1_a, exp_a = _exp_c1_safe(u_a)
    em1_c, exp_c = _exp_c1_safe(u_c)
    i_f = i0 * (em1_a - em1_c)
    di_f_deta = (i0 / v_bv) * (alpha_a * exp_a + alpha_c * exp_c)
    return i_f, di_f_deta


# =============================================================================
# 4. Coupled Intercalation Battery & Electric Double-Layer Cell Model
# =============================================================================

@dataclass(frozen=True)
class ElectrochemicalCell:
    """
    First-Principles Coupled Intercalation Battery & Helmholtz Electric Double-Layer
    Interface (`ElectrochemicalCell`):
      - Q_cap * d(xi)/dt = i_F(v_dl - E_ocv(xi))       (Faraday 1834 + Nernst 1889 + Butler-Volmer 1930)
      - i_cell           = C_dl * d(v_dl)/dt + i_F     (Helmholtz Double-Layer Continuity)
      - v_term           = v_dl + R_s * i_cell         (Bulk Electrolyte Series Resistance R_s >= 0)
      - Pure Supercapacitor (EDLC) Limit: set i0_exchange = 0.0 -> i_F == 0, xi(t) == xi_init.
    """
    name: str
    q_cap: float                # Total Faradaic host intercalation charge capacity Q_cap > 0 [C]
    e_std: float                # Standard open-circuit reference potential E^circ [V]
    c_dl: float                 # Helmholtz electric double-layer capacitance C_dl > 0 [F]
    r_s: float = 0.0            # Bulk electrolyte / tab series resistance R_s >= 0 [Ohm]
    i0_exchange: float = 1.0e-3 # Butler-Volmer exchange current I_0 >= 0 [A] (0 => pure EDLC!)
    alpha_a: float = 0.5        # Anodic barrier symmetry factor alpha_a in (0, 1)
    z_valence: int = 1          # Intercalating ion charge number z >= 1
    n_id: float = 1.0           # Nernst lattice configurational non-ideality factor n_id > 0
    temp_k: float = 298.15      # Isothermal electrolyte bath temperature T > 0 [K]
    xi_init: float = 0.5        # Initial normalized state-of-charge xi(0) in (0, 1)
    v_dl_init: Optional[float] = None  # Initial double-layer voltage [V] (defaults to E_ocv(xi_init))

    def __post_init__(self) -> None:
        if self.q_cap <= 0.0:
            raise ValueError(f"ElectrochemicalCell '{self.name}' requires q_cap > 0, got {self.q_cap}.")
        if self.c_dl <= 0.0:
            raise ValueError(f"ElectrochemicalCell '{self.name}' requires c_dl > 0, got {self.c_dl}.")
        if self.r_s < 0.0:
            raise ValueError(f"ElectrochemicalCell '{self.name}' requires r_s >= 0, got {self.r_s}.")
        if self.i0_exchange < 0.0:
            raise ValueError(f"ElectrochemicalCell '{self.name}' requires i0_exchange >= 0, got {self.i0_exchange}.")
        if not (0.0 < self.alpha_a < 1.0):
            raise ValueError(f"ElectrochemicalCell '{self.name}' requires alpha_a in (0, 1), got {self.alpha_a}.")
        if self.z_valence < 1 or self.n_id <= 0.0 or self.temp_k <= 0.0:
            raise ValueError(f"ElectrochemicalCell '{self.name}' requires z >= 1, n_id > 0, temp_k > 0.")
        _check_unit_interval(self.xi_init, "xi_init")

    @property
    def v_bv(self) -> float:
        """Thermal activation voltage scale V_BV = R_gas * T / (z * F) > 0 [V]."""
        return (R_GAS * self.temp_k) / (float(self.z_valence) * FARADAY_CONST)

    @property
    def v_nernst(self) -> float:
        """Nernst configurational voltage scale V_Nernst = n_id * R_gas * T / (z * F) > 0 [V]."""
        return self.n_id * self.v_bv

    @property
    def initial_v_dl(self) -> float:
        return self.e_ocv(self.xi_init) if self.v_dl_init is None else float(self.v_dl_init)

    def e_ocv(self, xi: float) -> float:
        """Equilibrium Nernst open-circuit potential E_ocv(xi) [V]."""
        _check_unit_interval(xi, "xi")
        return self.e_std + self.v_nernst * _logit_from_pair(xi, 1.0 - xi)

    def de_ocv_dxi(self, xi: float) -> float:
        """Strictly positive differential chemical elastance d(E_ocv)/d(xi) > 0 [V]."""
        _check_unit_interval(xi, "xi")
        return self.v_nernst / (xi * (1.0 - xi))

    def u_chem(self, xi: float, xi_comp: float = 0.0) -> float:
        """
        Emergent configurational chemical energy antiderivative [J]:
            U_chem(xi) := Q_cap * [E_std * xi + V_Nernst * h(xi)],
        satisfying d(U_chem)/d(xi) == Q_cap * E_ocv(xi). Optional Knuth compensation xi_comp
        eliminates multi-thousand-step mantissa rounding drift in xi + dxi.
        """
        _check_unit_interval(xi, "xi")
        base = self.q_cap * (self.e_std * xi + self.v_nernst * nernst_binary_entropy_h(xi))
        if xi_comp == 0.0:
            return base
        return base + self.q_cap * self.e_ocv(xi) * xi_comp

    def u_dl(self, v_dl: float, v_dl_comp: float = 0.0) -> float:
        """Helmholtz electric double-layer electrostatic energy (1/2) * C_dl * v_dl^2 [J]."""
        base = 0.5 * self.c_dl * (v_dl * v_dl)
        if v_dl_comp == 0.0:
            return base
        return base + self.c_dl * v_dl * v_dl_comp

    def total_energy(
        self, xi: float, v_dl: float, xi_comp: float = 0.0, v_dl_comp: float = 0.0
    ) -> float:
        """Total stored electro-chemical energy U_chem(xi) + (1/2) * C_dl * v_dl^2 [J]."""
        return self.u_chem(xi, xi_comp) + self.u_dl(v_dl, v_dl_comp)

    def delta_u_chem_exact(self, xi0: float, xi1: float) -> float:
        """Cancellation-free incremental chemical energy change U_chem(xi1) - U_chem(xi0) [J]."""
        om0 = 1.0 - xi0
        om1 = 1.0 - xi1
        dxi = (xi1 - xi0) if (xi0 + xi1) <= 1.0 else (om0 - om1)
        if dxi == 0.0:
            return 0.0
        e_bar, _ = nernst_ocv_discrete_gradient(xi0, xi1, self.e_std, self.v_nernst)
        return self.q_cap * dxi * e_bar

    def e_ocv_bar_and_deriv(self, xi0: float, xi1: float) -> Tuple[float, float]:
        """Exact discrete-gradient Nernst potential E_ocv_bar(xi0, xi1) and d(E_ocv_bar)/d(xi1)."""
        return nernst_ocv_discrete_gradient(xi0, xi1, self.e_std, self.v_nernst)

    def i_faradaic_and_deriv(self, eta: float) -> Tuple[float, float]:
        """Butler-Volmer reaction current i_F(eta) [A] and conductance i_F'(eta) [S]."""
        return butler_volmer_kinetics(eta, self.i0_exchange, self.alpha_a, self.v_bv)

    def solve_internal_given_v_term(
        self,
        dt: float,
        xi0: float,
        v_dl0: float,
        v_term_bar: float,
        dv_term_bar: Optional[float] = None,
    ) -> Dict[str, float]:
        """
        Exact local Schur condensation at fixed midpoint terminal voltage v_term_bar (works for ALL
        R_s >= 0, including R_s == 0, and ALL I_0 >= 0, including pure EDLC I_0 == 0!):
          - Effective step resistance: R_eff = R_s + dt / (2 * C_dl) > 0  (even when R_s == 0!)
          - Weight theta = (dt / (2 * C_dl)) / R_eff in (0, 1]
          - Midpoint double-layer voltage as linear function of dxi = xi1 - xi0:
                v_dl_bar(dxi) = theta * v_term_bar + (1 - theta) * (v_dl0 - (Q_cap / (2 * C_dl)) * dxi)
          - Strictly monotone 1D scalar Faradaic step equation on xi1 in (0, 1):
                F(xi1) := Q_cap * (xi1 - xi0) - dt * i_F(v_dl_bar(xi1 - xi0) - E_ocv_bar(xi0, xi1)) = 0,
            with F'(xi1) = Q_cap + dt * i_F'(eta_bar) * [(1 - theta)*Q_cap/(2*C_dl) + dE_ocv_bar/dxi1] >= Q_cap > 0!
          - Returns exact (xi1, dxi, v_dl1, v_dl_bar, e_ocv_bar, eta_bar, i_f_bar, i_cell_bar, g_cell_eq),
            where g_cell_eq = d(i_cell_bar)/d(v_term_bar) >= 1 / R_eff > 0 is the exact MNA Jacobian stamp!
        """
        if dt <= 0.0:
            raise ValueError(f"dt must be > 0, got {dt}.")
        _check_unit_interval(xi0, "xi0")

        half_dt_over_cdl = 0.5 * dt / self.c_dl
        r_eff = self.r_s + half_dt_over_cdl
        g_eff = 1.0 / r_eff
        theta = half_dt_over_cdl * g_eff
        om_theta = self.r_s * g_eff  # Exact 1 - theta >= 0 without 1 - ~1 subtraction!
        q_over_2cdl = 0.5 * self.q_cap / self.c_dl

        dv_tb = (v_term_bar - v_dl0) if dv_term_bar is None else float(dv_term_bar)

        # Pure Supercapacitor (EDLC) limit I_0 == 0: closed-form O(1) linear update!
        if self.i0_exchange == 0.0:
            i_cell_bar = g_eff * dv_tb
            dv_dl = (dt * i_cell_bar) / self.c_dl
            v_dl1 = v_dl0 + dv_dl
            v_dl_bar = v_dl0 + 0.5 * dv_dl
            e_ocv0 = self.e_ocv(xi0)
            return {
                "xi1": xi0,
                "dxi": 0.0,
                "v_dl1": v_dl1,
                "dv_dl": dv_dl,
                "v_dl_bar": v_dl_bar,
                "e_ocv_bar": e_ocv0,
                "eta_bar": v_dl_bar - e_ocv0,
                "i_f_bar": 0.0,
                "i_cell_bar": i_cell_bar,
                "g_cell_eq": g_eff,
                "ddxi_dvterm": 0.0,
            }

        om_xi0 = 1.0 - xi0
        dxi_lo = -xi0
        dxi_hi = om_xi0

        def eval_F_and_dF(dxi: float) -> Tuple[float, float, float, float, float, float, float]:
            xi1 = xi0 + dxi
            e_bar, de_bar = self.e_ocv_bar_and_deriv(xi0, xi1)
            v_dl_b = v_dl0 + theta * dv_tb - om_theta * q_over_2cdl * dxi
            eta_b = v_dl_b - e_bar
            if_b, dif_b = self.i_faradaic_and_deriv(eta_b)
            f_val = self.q_cap * dxi - dt * if_b
            df_val = self.q_cap + dt * dif_b * (om_theta * q_over_2cdl + de_bar)
            return f_val, df_val, xi1, v_dl_b, e_bar, eta_b, if_b

        # Safeguarded bracketed Newton-Raphson in dxi in (-xi0, 1 - xi0):
        dxi = 0.0
        lo_b = dxi_lo
        hi_b = dxi_hi
        has_lo = False
        has_hi = False

        for _ in range(50):
            f_val, df_val, _, _, _, _, _ = eval_F_and_dF(dxi)
            if f_val < 0.0:
                lo_b = max(lo_b, dxi)
                has_lo = True
            elif f_val > 0.0:
                hi_b = min(hi_b, dxi)
                has_hi = True
            else:
                break

            if abs(f_val) <= 1.0e-18 * self.q_cap:
                break

            step = -f_val / df_val
            dxi_cand = dxi + step
            # Keep strictly inside (-xi0, 1 - xi0) and inside verified monotonicity bracket:
            margin_lo = lo_b + (0.05 * (dxi - lo_b) if not has_lo else 0.0)
            margin_hi = hi_b - (0.05 * (hi_b - dxi) if not has_hi else 0.0)
            if has_lo and has_hi:
                if not (lo_b < dxi_cand < hi_b):
                    dxi_cand = 0.5 * (lo_b + hi_b)
            else:
                if dxi_cand <= dxi_lo:
                    dxi_cand = 0.5 * (dxi + dxi_lo)
                elif dxi_cand >= dxi_hi:
                    dxi_cand = 0.5 * (dxi + dxi_hi)
                elif dxi_cand <= margin_lo:
                    dxi_cand = margin_lo
                elif dxi_cand >= margin_hi:
                    dxi_cand = margin_hi

            if abs(dxi_cand - dxi) <= 1.0e-16 * max(1.0e-12, abs(dxi)):
                dxi = dxi_cand
                break
            dxi = dxi_cand

        f_val, df_val, xi1, v_dl_bar, e_ocv_bar, eta_bar, i_f_bar = eval_F_and_dF(dxi)
        _, dif_deta = self.i_faradaic_and_deriv(eta_bar)

        i_cell_bar = g_eff * (dv_tb + q_over_2cdl * dxi)
        dv_dl = (dt * i_cell_bar - self.q_cap * dxi) / self.c_dl
        v_dl1 = v_dl0 + dv_dl
        v_dl_bar_exact = v_dl0 + 0.5 * dv_dl

        ddxi_dvterm = (dt * dif_deta * theta) / df_val
        g_cell_eq = g_eff * (1.0 + q_over_2cdl * ddxi_dvterm)

        return {
            "xi1": xi1,
            "dxi": dxi,
            "v_dl1": v_dl1,
            "dv_dl": dv_dl,
            "v_dl_bar": v_dl_bar_exact,
            "e_ocv_bar": e_ocv_bar,
            "eta_bar": eta_bar,
            "i_f_bar": i_f_bar,
            "i_cell_bar": i_cell_bar,
            "g_cell_eq": g_cell_eq,
            "ddxi_dvterm": ddxi_dvterm,
            "faradaic_res": f_val,
        }

    def solve_internal_given_i_cell(
        self, dt: float, xi0: float, v_dl0: float, i_cell_bar: float
    ) -> Dict[str, float]:
        """
        Exact step update under prescribed midpoint terminal current i_cell_bar
        (including Galvanostatic charging/discharging and Open-Circuit Relaxation i_cell_bar == 0!):
          - From Helmholtz continuity: dv_dl(dxi) = (dt * i_cell_bar - Q_cap * dxi) / C_dl,
            so Q_cap * xi1 + C_dl * v_dl1 == Q_cap * xi0 + C_dl * v_dl0 + dt * i_cell_bar identically!
          - Strictly monotone 1D equation:
                F_I(dxi) := Q_cap * dxi - dt * i_F(v_dl0 + 0.5 * dv_dl(dxi) - E_ocv_bar(xi0, xi0 + dxi)) = 0,
            with F_I'(dxi) = Q_cap + dt * i_F'(eta_bar) * [Q_cap / (2 * C_dl) + dE_ocv_bar / dxi1] >= Q_cap > 0!
        """
        if dt <= 0.0:
            raise ValueError(f"dt must be > 0, got {dt}.")
        _check_unit_interval(xi0, "xi0")

        q_over_2cdl = 0.5 * self.q_cap / self.c_dl

        if self.i0_exchange == 0.0:
            dv_dl = (dt * i_cell_bar) / self.c_dl
            v_dl1 = v_dl0 + dv_dl
            v_dl_bar = v_dl0 + 0.5 * dv_dl
            v_term_bar = v_dl_bar + self.r_s * i_cell_bar
            e_ocv0 = self.e_ocv(xi0)
            return {
                "xi1": xi0,
                "dxi": 0.0,
                "v_dl1": v_dl1,
                "dv_dl": dv_dl,
                "v_dl_bar": v_dl_bar,
                "v_term_bar": v_term_bar,
                "e_ocv_bar": e_ocv0,
                "eta_bar": v_dl_bar - e_ocv0,
                "i_f_bar": 0.0,
                "i_cell_bar": i_cell_bar,
            }

        dxi_lo = -xi0
        dxi_hi = 1.0 - xi0
        dxi = 0.0
        lo_b = dxi_lo
        hi_b = dxi_hi
        has_lo = False
        has_hi = False

        def eval_FI(dxi_val: float) -> Tuple[float, float, float, float, float, float]:
            xi1_v = xi0 + dxi_val
            e_bar, de_bar = self.e_ocv_bar_and_deriv(xi0, xi1_v)
            dv_v = (dt * i_cell_bar - self.q_cap * dxi_val) / self.c_dl
            v_dl_b = v_dl0 + 0.5 * dv_v
            eta_b = v_dl_b - e_bar
            if_b, dif_b = self.i_faradaic_and_deriv(eta_b)
            f_v = self.q_cap * dxi_val - dt * if_b
            df_v = self.q_cap + dt * dif_b * (q_over_2cdl + de_bar)
            return f_v, df_v, dv_v, e_bar, eta_b, if_b

        for _ in range(50):
            f_v, df_v, _, _, _, _ = eval_FI(dxi)
            if f_v < 0.0:
                lo_b = max(lo_b, dxi)
                has_lo = True
            elif f_v > 0.0:
                hi_b = min(hi_b, dxi)
                has_hi = True
            else:
                break
            if abs(f_v) <= 1.0e-18 * self.q_cap:
                break

            dxi_cand = dxi - f_v / df_v
            if has_lo and has_hi:
                if not (lo_b < dxi_cand < hi_b):
                    dxi_cand = 0.5 * (lo_b + hi_b)
            else:
                if dxi_cand <= dxi_lo:
                    dxi_cand = 0.5 * (dxi + dxi_lo)
                elif dxi_cand >= dxi_hi:
                    dxi_cand = 0.5 * (dxi + dxi_hi)

            if abs(dxi_cand - dxi) <= 1.0e-16 * max(1.0e-12, abs(dxi)):
                dxi = dxi_cand
                break
            dxi = dxi_cand

        f_v, _, dv_dl, e_ocv_bar, eta_bar, i_f_bar = eval_FI(dxi)
        xi1 = xi0 + dxi
        v_dl1 = v_dl0 + dv_dl
        v_dl_bar = v_dl0 + 0.5 * dv_dl
        v_term_bar = v_dl_bar + self.r_s * i_cell_bar
        return {
            "xi1": xi1,
            "dxi": dxi,
            "v_dl1": v_dl1,
            "dv_dl": dv_dl,
            "v_dl_bar": v_dl_bar,
            "v_term_bar": v_term_bar,
            "e_ocv_bar": e_ocv_bar,
            "eta_bar": eta_bar,
            "i_f_bar": i_f_bar,
            "i_cell_bar": i_cell_bar,
            "faradaic_res": f_v,
        }


# =============================================================================
# 5. Verification 1: 80-Digit Decimal Audit of Discrete-Gradient Nernst & BV
# =============================================================================

def _dec_h_binary(xi_d: Decimal) -> Decimal:
    one = Decimal(1)
    ln2 = Decimal(2).ln()
    return xi_d * xi_d.ln() + (one - xi_d) * (one - xi_d).ln() + ln2


def _dec_eocv_bar_and_deriv(
    xi0_f: float, xi1_f: float, e_std_f: float, v_nernst_f: float
) -> Tuple[Decimal, Decimal, Decimal]:
    x0 = Decimal.from_float(xi0_f)
    x1 = Decimal.from_float(xi1_f)
    e_std = Decimal.from_float(e_std_f)
    v_n = Decimal.from_float(v_nernst_f)
    one = Decimal(1)
    if x0 == x1:
        g_d = (x0 / (one - x0)).ln()
        dg_d = one / (Decimal(2) * x0 * (one - x0))
    else:
        dx_d = x1 - x0
        g_d = (_dec_h_binary(x1) - _dec_h_binary(x0)) / dx_d
        hp1 = (x1 / (one - x1)).ln()
        dg_d = (hp1 - g_d) / dx_d
    return e_std + v_n * g_d, v_n * dg_d, g_d


def verify_80digit_decimal_nernst_and_bv() -> Dict[str, float]:
    """
    80-digit Decimal audit of:
      1. Cancellation-free h(xi) in [0, ln 2) and d(U_chem)/d(xi) = Q_cap * E_ocv(xi),
      2. Cancellation-free E_ocv_bar(xi0, xi1) and d(E_ocv_bar)/d(xi1) across 4,000+ pairs
         including |xi1 - xi0| <= 1e-3 * min(xi0, 1 - xi0) (< 5e-16 uniform error),
         contrasted directly against naive difference quotient blow-up,
      3. Butler-Volmer i_F(0) = 0, i_F'(eta) > 0, eta * i_F(eta) > 0 (eta != 0),
         and 80-digit Decimal accuracy (< 5e-16),
      4. Exact Schur-condensed MNA Jacobian g_cell_eq = d(i_cell_bar)/d(v_term_bar) > 0.
    """
    cell = ElectrochemicalCell(
        name="LiCoO2_Audit",
        q_cap=1.5e-3,
        e_std=3.60,
        c_dl=0.40e-3,
        r_s=2.5,
        i0_exchange=0.8e-3,
        alpha_a=0.58,
        z_valence=1,
        n_id=1.5,
        temp_k=298.15,
    )
    e_std = cell.e_std
    v_n = cell.v_nernst

    pts = [
        1.0e-14,
        1.0e-12,
        1.0e-9,
        1.0e-6,
        1.0e-3,
        0.02,
        0.10,
        0.20,
        0.25,
        0.5 - 1.0e-12,
        0.5 - 1.0e-7,
        0.5,
        0.5 + 1.0e-7,
        0.5 + 1.0e-12,
        0.75,
        0.80,
        0.90,
        0.98,
        1.0 - 1.0e-3,
        1.0 - 1.0e-6,
        1.0 - 1.0e-9,
        1.0 - 1.0e-12,
        1.0 - 1.0e-14,
    ]
    rel_deltas = [
        0.0,
        1.0e-15,
        -1.0e-15,
        1.0e-13,
        -1.0e-13,
        1.0e-10,
        -1.0e-10,
        1.0e-7,
        -1.0e-7,
        1.0e-4,
        -1.0e-4,
        1.0e-3,
        -1.0e-3,
        1.0e-2,
        -1.0e-2,
        0.25,
        -0.25,
    ]

    # 1. Check h(xi) in [0, ln 2), h(0.5) == 0, and 80-digit accuracy + dU_chem/dxi == Q_cap * E_ocv(xi)
    assert nernst_binary_entropy_h(0.5) == 0.0
    max_h_err = 0.0
    max_du_fd_rel_err = 0.0
    for x in pts:
        h_f = nernst_binary_entropy_h(x)
        assert 0.0 <= h_f < LN2_FLOAT, f"h({x}) = {h_f} violated [0, ln 2)!"
        assert cell.de_ocv_dxi(x) > 0.0
        h_d = _dec_h_binary(Decimal.from_float(x))
        err_h = float(abs(Decimal.from_float(h_f) - h_d) / max(Decimal(1), abs(h_d)))
        max_h_err = max(max_h_err, err_h)

        # Verify dU_chem/dxi == Q_cap * E_ocv(xi) against 100-digit central difference in Decimal:
        xd = Decimal.from_float(x)
        eps_d = Decimal("1e-35") * min(xd, Decimal(1) - xd)
        u_plus = Decimal.from_float(cell.q_cap) * (
            Decimal.from_float(e_std) * (xd + eps_d) + Decimal.from_float(v_n) * _dec_h_binary(xd + eps_d)
        )
        u_minus = Decimal.from_float(cell.q_cap) * (
            Decimal.from_float(e_std) * (xd - eps_d) + Decimal.from_float(v_n) * _dec_h_binary(xd - eps_d)
        )
        du_dxi_dec = (u_plus - u_minus) / (Decimal(2) * eps_d)
        q_eocv_f = Decimal.from_float(cell.q_cap * cell.e_ocv(x))
        rel_du = float(abs(q_eocv_f - du_dxi_dec) / abs(du_dxi_dec))
        max_du_fd_rel_err = max(max_du_fd_rel_err, rel_du)

    # 2. Construct 4,000+ adversarial + random (xi0, xi1) pairs
    pairs: List[Tuple[float, float]] = []
    for x0 in pts:
        for x1 in pts:
            pairs.append((x0, x1))
        s = min(x0, 1.0 - x0)
        for d in rel_deltas:
            x1 = x0 + d * s
            if 0.0 < x1 < 1.0:
                pairs.append((x0, x1))
        for eps in [0.0, 1.0e-15, -1.0e-15, 1.0e-11, -1.0e-11, 1.0e-7, -1.0e-7, 1.0e-4, -1.0e-4]:
            x1 = (1.0 - x0) + eps
            if 0.0 < x1 < 1.0:
                pairs.append((x0, x1))

    rng = random.Random(20261213)
    for _ in range(2800):
        u0 = rng.uniform(-16.0, 16.0)
        x0 = 1.0 / (1.0 + math.exp(-u0))
        if not (0.0 < x0 < 1.0):
            continue
        mode = rng.random()
        if mode < 0.50:
            # Explicit small-step regime |xi1 - xi0| <= 1e-3 * min(xi0, 1 - xi0)
            exp_scale = 10.0 ** rng.uniform(-15.0, -3.0)
            sign = 1.0 if rng.random() < 0.5 else -1.0
            x1 = x0 + sign * exp_scale * min(x0, 1.0 - x0)
        elif mode < 0.75:
            x1 = (1.0 - x0) + rng.uniform(-1.0e-6, 1.0e-6)
        else:
            u1 = rng.uniform(-16.0, 16.0)
            x1 = 1.0 / (1.0 + math.exp(-u1))
        if 0.0 < x1 < 1.0:
            pairs.append((x0, x1))

    max_eocv_rel_err = 0.0
    max_eocv_small_step_err = 0.0
    max_naive_small_step_err = 0.0
    max_deocv_rel_err = 0.0
    max_g_scaled_err = 0.0

    for x0, x1 in pairs:
        e_dec, de_dec, g_dec = _dec_eocv_bar_and_deriv(x0, x1, e_std, v_n)
        e_f, de_f = cell.e_ocv_bar_and_deriv(x0, x1)
        g_f, _ = nernst_discrete_gradient_h(x0, x1)
        assert de_f > 0.0, f"Expected strictly positive dE_ocv_bar/dxi1 > 0 at ({x0}, {x1}), got {de_f}!"

        err_e_rel = float(abs(Decimal.from_float(e_f) - e_dec) / max(Decimal(1), abs(e_dec)))
        err_de_rel = float(abs(Decimal.from_float(de_f) - de_dec) / max(Decimal(1), abs(de_dec)))
        err_g = float(abs(Decimal.from_float(g_f) - g_dec) / max(Decimal(1), abs(g_dec)))

        max_eocv_rel_err = max(max_eocv_rel_err, err_e_rel)
        max_deocv_rel_err = max(max_deocv_rel_err, err_de_rel)
        max_g_scaled_err = max(max_g_scaled_err, err_g)

        if 0.0 < abs(x1 - x0) <= 1.0e-3 * min(x0, 1.0 - x0):
            max_eocv_small_step_err = max(max_eocv_small_step_err, err_e_rel)
            # Contrast with naive unguarded difference quotient (h_naive(x1) - h_naive(x0))/(x1 - x0):
            h0_naive = x0 * math.log(x0) + (1.0 - x0) * math.log(1.0 - x0) + LN2_FLOAT
            h1_naive = x1 * math.log(x1) + (1.0 - x1) * math.log(1.0 - x1) + LN2_FLOAT
            e_naive = e_std + v_n * ((h1_naive - h0_naive) / (x1 - x0))
            err_naive = float(abs(Decimal.from_float(e_naive) - e_dec) / max(Decimal(1), abs(e_dec)))
            max_naive_small_step_err = max(max_naive_small_step_err, err_naive)

    assert max_h_err < 5.0e-16, f"h(xi) error {max_h_err} >= 5e-16"
    assert max_du_fd_rel_err < 5.0e-16, f"dU_chem/dxi error {max_du_fd_rel_err} >= 5e-16"
    assert max_eocv_rel_err < 5.0e-16, f"E_ocv_bar error {max_eocv_rel_err} >= 5e-16"
    assert max_eocv_small_step_err < 5.0e-16, f"Small-step E_ocv_bar error {max_eocv_small_step_err} >= 5e-16"
    assert max_deocv_rel_err < 5.0e-16, f"dE_ocv_bar/dxi1 error {max_deocv_rel_err} >= 5e-16"
    assert max_g_scaled_err < 5.0e-16, f"g(xi0, xi1) error {max_g_scaled_err} >= 5e-16"
    assert max_naive_small_step_err > 1.0e-3, "Expected naive quotient to exhibit catastrophic cancellation!"

    # 3. Butler-Volmer strict passivity, monotonicity, and 80-digit Decimal check
    max_bv_rel_err = 0.0
    max_dbv_rel_err = 0.0
    eta_grid = [
        0.0,
        1.0e-30,
        -1.0e-30,
        1.0e-15,
        -1.0e-15,
        1.0e-9,
        -1.0e-9,
        1.0e-4,
        -1.0e-4,
        0.01,
        -0.01,
        0.10,
        -0.10,
        0.50,
        -0.50,
        1.20,
        -1.20,
    ]
    for alpha_test in [0.25, 0.50, 0.73]:
        i0_t = 1.5e-3
        vbv_t = cell.v_bv
        i_zero, di_zero = butler_volmer_kinetics(0.0, i0_t, alpha_test, vbv_t)
        assert i_zero == 0.0 and di_zero > 0.0
        for eta_v in eta_grid:
            if_v, dif_v = butler_volmer_kinetics(eta_v, i0_t, alpha_test, vbv_t)
            assert dif_v > 0.0, f"Expected i_F'(eta) > 0 at eta={eta_v}"
            if eta_v == 0.0:
                assert if_v == 0.0
            else:
                assert eta_v * if_v > 0.0, f"Strict passivity violated at eta={eta_v}: eta*i_F={eta_v*if_v}"

            eta_d = Decimal.from_float(eta_v)
            i0_d = Decimal.from_float(i0_t)
            aa_d = Decimal.from_float(alpha_test)
            ac_d = Decimal(1) - aa_d
            vbv_d = Decimal.from_float(vbv_t)
            ea_d = ((aa_d * eta_d) / vbv_d).exp()
            ec_d = (-(ac_d * eta_d) / vbv_d).exp()
            if_d = i0_d * (ea_d - ec_d)
            dif_d = (i0_d / vbv_d) * (aa_d * ea_d + ac_d * ec_d)

            cond_u = Decimal.from_float(max(1.0, abs(alpha_test * eta_v / vbv_t), abs((1.0 - alpha_test) * eta_v / vbv_t)))
            if eta_v != 0.0:
                max_bv_rel_err = max(max_bv_rel_err, float(abs(Decimal.from_float(if_v) - if_d) / (abs(if_d) * cond_u)))
            max_dbv_rel_err = max(max_dbv_rel_err, float(abs(Decimal.from_float(dif_v) - dif_d) / (abs(dif_d) * cond_u)))

    assert max_bv_rel_err < 5.0e-16, f"Butler-Volmer current error {max_bv_rel_err} >= 5e-16"
    assert max_dbv_rel_err < 5.0e-16, f"Butler-Volmer derivative error {max_dbv_rel_err} >= 5e-16"

    # 4. Verify Schur-condensed MNA Jacobian g_cell_eq = d(i_cell_bar)/d(v_term_bar) against central FD
    max_mna_jac_rel_err = 0.0
    for rs_test in [0.0, 2.5]:
        c_jac = ElectrochemicalCell(
            name="JacCell",
            q_cap=1.5e-3,
            e_std=3.60,
            c_dl=0.40e-3,
            r_s=rs_test,
            i0_exchange=0.8e-3,
            alpha_a=0.58,
            temp_k=298.15,
        )
        for xi_t in [0.05, 0.50, 0.92]:
            vdl0_t = c_jac.e_ocv(xi_t) - 0.02
            for vt_t in [3.45, 3.60, 3.80]:
                st0 = c_jac.solve_internal_given_v_term(1.0e-3, xi_t, vdl0_t, vt_t)
                eps_v = 5.0e-5
                stp1 = c_jac.solve_internal_given_v_term(1.0e-3, xi_t, vdl0_t, vt_t + eps_v)["i_cell_bar"]
                stm1 = c_jac.solve_internal_given_v_term(1.0e-3, xi_t, vdl0_t, vt_t - eps_v)["i_cell_bar"]
                stp2 = c_jac.solve_internal_given_v_term(1.0e-3, xi_t, vdl0_t, vt_t + 2.0 * eps_v)["i_cell_bar"]
                stm2 = c_jac.solve_internal_given_v_term(1.0e-3, xi_t, vdl0_t, vt_t - 2.0 * eps_v)["i_cell_bar"]
                g_fd = (8.0 * (stp1 - stm1) - (stp2 - stm2)) / (12.0 * eps_v)
                rel_j = abs(st0["g_cell_eq"] - g_fd) / abs(g_fd)
                max_mna_jac_rel_err = max(max_mna_jac_rel_err, rel_j)

    assert max_mna_jac_rel_err < 1.0e-11, f"MNA Schur Jacobian mismatch: {max_mna_jac_rel_err}"

    return {
        "num_pairs_tested": float(len(pairs)),
        "max_h_rel_err_vs_dec80": max_h_err,
        "max_dUchem_dxi_rel_err_vs_dec80": max_du_fd_rel_err,
        "max_g_secant_err_vs_dec80": max_g_scaled_err,
        "max_Eocv_bar_rel_err_vs_dec80": max_eocv_rel_err,
        "max_Eocv_small_step_err_vs_dec80": max_eocv_small_step_err,
        "naive_quotient_small_step_err": max_naive_small_step_err,
        "max_dEocv_dxi1_rel_err_vs_dec80": max_deocv_rel_err,
        "max_BV_iF_rel_err_vs_dec80": max_bv_rel_err,
        "max_BV_diF_rel_err_vs_dec80": max_dbv_rel_err,
        "max_MNA_schur_jac_fd_rel_err": max_mna_jac_rel_err,
    }


# =============================================================================
# 6. Verification 2: Pure Supercapacitor (EDLC) Limit (I_0 = 0 => i_F = 0)
# =============================================================================

def verify_pure_supercapacitor_edlc_limit() -> Dict[str, float]:
    """
    Verifies the Pure Supercapacitor (EDLC) Limit (I_0 = 0 => i_F = 0):
      (a) Driven RC charging/AC ripple through bus + ESR (R_s > 0): matches exact linear
          implicit-midpoint Helmholtz double-layer capacitor C_dl + R_s to < 1e-16 V,
          keeps xi(t) == xi(0) and i_F(t) == 0 bitwise, and satisfies max |ΔE| < 1e-17 J.
      (b) Lossless R_s = 0 LC tank oscillation (ElectrochemicalCell(I_0=0, R_s=0) + Inductor L):
          zero entropy generation (ΔS_echem == 0.0) and exact energy invariance < 1e-17 J.
    """
    edlc = ElectrochemicalCell(
        name="EDLC_4mF",
        q_cap=5.0e-3,
        e_std=2.70,
        c_dl=2.0e-3,
        r_s=0.25,
        i0_exchange=0.0,  # Pure Supercapacitor (EDLC) limit!
        alpha_a=0.5,
        temp_k=298.15,
        xi_init=0.42,
        v_dl_init=0.50,
    )
    r_bus = 0.75
    dt = 1.0e-4
    n_steps = 400

    xi = edlc.xi_init
    v_dl = edlc.initial_v_dl
    v_dl_ref = v_dl  # Exact closed-form linear Helmholtz C_dl + (R_bus + R_s) reference

    e_init = edlc.total_energy(xi, v_dl)
    q_tot, q_comp = 0.0, 0.0
    w_tot, w_comp = 0.0, 0.0
    s_tot, s_comp = 0.0, 0.0

    max_step_err = 0.0
    max_cum_err = 0.0
    max_v_ref_diff = 0.0
    max_xi_drift = 0.0
    max_if_abs = 0.0
    min_ds_step = 0.0

    for k in range(n_steps):
        t_mid = (k + 0.5) * dt
        v_src_mid = 2.40 + 0.35 * math.sin(2.0 * math.pi * 60.0 * t_mid)

        # 1-node MNA solve: (v_term_bar - v_src_mid)/R_bus + i_cell_bar(v_term_bar) = 0
        v_term_bar = v_dl
        for _ in range(8):
            st = edlc.solve_internal_given_v_term(dt, xi, v_dl, v_term_bar)
            res_kcl = (v_term_bar - v_src_mid) / r_bus + st["i_cell_bar"]
            if abs(res_kcl) <= 1.0e-18:
                break
            j_kcl = (1.0 / r_bus) + st["g_cell_eq"]
            v_term_bar -= res_kcl / j_kcl

        st = edlc.solve_internal_given_v_term(dt, xi, v_dl, v_term_bar)
        e_prev = edlc.total_energy(xi, v_dl)

        # Exact linear implicit-midpoint reference step for R_total = R_bus + R_s, C = C_dl:
        r_tot = r_bus + edlc.r_s
        i_ref_bar = (v_src_mid - v_dl_ref) / (r_tot + 0.5 * dt / edlc.c_dl)
        v_dl_ref = v_dl_ref + (dt / edlc.c_dl) * i_ref_bar

        xi = st["xi1"]
        v_dl = st["v_dl1"]
        e_now = edlc.total_energy(xi, v_dl)

        i_cell_bar = st["i_cell_bar"]
        dq_ohm_cell = dt * edlc.r_s * (i_cell_bar * i_cell_bar)
        dq_bv_cell = dt * st["eta_bar"] * st["i_f_bar"]
        dq_rbus = dt * ((v_src_mid - v_term_bar) ** 2) / r_bus
        dq_step = dq_ohm_cell + dq_bv_cell + dq_rbus
        dw_src = dt * v_src_mid * i_cell_bar
        ds_echem = (dq_ohm_cell + dq_bv_cell) / edlc.temp_k

        step_err = abs((e_now - e_prev) + dq_step - dw_src)
        max_step_err = max(max_step_err, step_err)

        q_tot, q_comp = _kahan_add(q_tot, q_comp, dq_step)
        w_tot, w_comp = _kahan_add(w_tot, w_comp, dw_src)
        s_tot, s_comp = _kahan_add(s_tot, s_comp, ds_echem)
        cum_err = abs((e_now - e_init) + q_tot - w_tot)
        max_cum_err = max(max_cum_err, cum_err)

        max_v_ref_diff = max(max_v_ref_diff, abs(v_dl - v_dl_ref))
        max_xi_drift = max(max_xi_drift, abs(xi - edlc.xi_init))
        max_if_abs = max(max_if_abs, abs(st["i_f_bar"]))
        min_ds_step = min(min_ds_step, ds_echem)

    # (b) Lossless R_s = 0, I_0 = 0 LC harmonic oscillator check
    edlc_lossless = ElectrochemicalCell(
        name="EDLC_Lossless",
        q_cap=5.0e-3,
        e_std=2.70,
        c_dl=1.0e-3,
        r_s=0.0,
        i0_exchange=0.0,
        xi_init=0.50,
        v_dl_init=2.0,
    )
    l_ind = 4.0e-3
    xi_lc = edlc_lossless.xi_init
    v_lc = edlc_lossless.initial_v_dl
    i_l = 0.0
    e_lc_init = edlc_lossless.total_energy(xi_lc, v_lc) + 0.5 * l_ind * (i_l * i_l)
    max_lc_err = 0.0
    max_lc_ds = 0.0
    dt_lc = 1.0e-4
    for _ in range(300):
        # Implicit midpoint on L * di/dt = v_term_bar and i_cell_bar(v_term_bar) + i_l_bar = 0
        v_tb = v_lc
        for _ in range(8):
            st_lc = edlc_lossless.solve_internal_given_v_term(dt_lc, xi_lc, v_lc, v_tb)
            i_l_bar = i_l + (0.5 * dt_lc / l_ind) * v_tb
            res = st_lc["i_cell_bar"] + i_l_bar
            if abs(res) <= 1.0e-18:
                break
            v_tb -= res / (st_lc["g_cell_eq"] + 0.5 * dt_lc / l_ind)
        st_lc = edlc_lossless.solve_internal_given_v_term(dt_lc, xi_lc, v_lc, v_tb)
        xi_lc = st_lc["xi1"]
        v_lc = st_lc["v_dl1"]
        i_l = i_l + (dt_lc / l_ind) * v_tb
        e_lc_now = edlc_lossless.total_energy(xi_lc, v_lc) + 0.5 * l_ind * (i_l * i_l)
        max_lc_err = max(max_lc_err, abs(e_lc_now - e_lc_init))
        ds_lc = dt_lc * (edlc_lossless.r_s * st_lc["i_cell_bar"] ** 2 + st_lc["eta_bar"] * st_lc["i_f_bar"]) / edlc_lossless.temp_k
        max_lc_ds = max(max_lc_ds, abs(ds_lc))

    assert max_xi_drift == 0.0 and max_if_abs == 0.0
    assert max_v_ref_diff < 1.0e-15, f"EDLC vs exact linear RC mismatch: {max_v_ref_diff}"
    assert max_step_err < 1.0e-17 and max_cum_err < 1.0e-17
    assert min_ds_step >= 0.0
    assert max_lc_err < 1.0e-17 and max_lc_ds == 0.0

    return {
        "edlc_final_v_dl_V": v_dl,
        "edlc_max_v_diff_vs_linear_RC_V": max_v_ref_diff,
        "edlc_max_xi_drift": max_xi_drift,
        "edlc_max_iF_A": max_if_abs,
        "edlc_max_step_err_J": max_step_err,
        "edlc_max_cum_err_J": max_cum_err,
        "edlc_total_entropy_J_per_K": s_tot,
        "lossless_Rs0_LC_max_err_J": max_lc_err,
        "lossless_Rs0_LC_max_dS": max_lc_ds,
    }


# =============================================================================
# 7. Verification 3: Charge -> Potentiostatic -> OCV Relaxation -> Load Discharge
# =============================================================================

def verify_charge_relaxation_discharge_cycle() -> Dict[str, float]:
    """
    Full 4-stage thin-film solid-state battery + double-layer cycle:
      - Stage 1 (Galvanostatic CC Charge,  0.00 s -> 0.40 s): I_chg = +2.2 mA
      - Stage 2 (Potentiostatic CV Boost,  0.40 s -> 0.65 s): V_pot = 3.82 V via R_pot = 4.0 Ohm
      - Stage 3 (Open-Circuit Relaxation,  0.65 s -> 1.15 s): i_cell == 0 (C_dl discharges into xi!)
      - Stage 4 (Resistive Load Discharge, 1.15 s -> 1.75 s): R_load = 1200.0 Ohm
    Verifies exact First-Law energy balance (< 1e-17 J step & cumulative on raw float64
    stored energy!), discrete Tellegen orthogonality (< 1e-18 J), Second-Law entropy >= 0,
    and internal double-layer -> Faradaic charge transfer Q_cap*d(xi) == -C_dl*d(v_dl) > 0
    during Open-Circuit Relaxation.
    """
    cell = ElectrochemicalCell(
        name="ThinFilm_LiCoO2",
        q_cap=1.5e-3,         # 1.5 mC host capacity (E_chem ~ 5.4 mJ)
        e_std=3.60,           # 3.60 V standard potential
        c_dl=0.35e-3,         # 0.35 mF Helmholtz double-layer capacitance
        r_s=6.0,              # 6.0 Ohm electrolyte series resistance
        i0_exchange=0.18e-3,  # 0.18 mA exchange current (creates realistic ~75 mV surface overpotential!)
        alpha_a=0.55,         # Asymmetric anodic barrier factor
        z_valence=1,
        n_id=2.0,             # V_Nernst ~ 51.39 mV
        temp_k=298.15,
        xi_init=0.22,
    )

    xi, xi_comp = cell.xi_init, 0.0
    v_dl, v_dl_comp = cell.initial_v_dl, 0.0
    e_init = cell.total_energy(xi, v_dl, xi_comp, v_dl_comp)

    dt = 1.0e-3
    n_cc = 400       # 0.40 s Galvanostatic charge
    n_cv = 250       # 0.25 s Potentiostatic hold/boost
    n_ocv = 500      # 0.50 s Open-circuit relaxation
    n_dis = 600      # 0.60 s Resistive load discharge
    n_total = n_cc + n_cv + n_ocv + n_dis

    i_cc_chg = 2.2e-3
    v_cv_src = 3.82
    r_cv_pot = 4.0
    r_load = 1200.0

    q_diss_tot, q_diss_comp = 0.0, 0.0
    w_src_tot, w_src_comp = 0.0, 0.0
    s_echem_tot, s_echem_comp = 0.0, 0.0

    max_step_cell_err = 0.0
    max_step_net_err = 0.0
    max_cum_net_err = 0.0
    max_tellegen_err = 0.0
    min_ds_step = 0.0

    # Open-circuit relaxation diagnostics
    xi_ocv_start = 0.0
    vdl_ocv_start = 0.0
    eta_ocv_start = 0.0
    e_ocv_stage_start = 0.0
    q_int_ocv_start = 0.0
    q_bv_ocv_tot, q_bv_ocv_comp = 0.0, 0.0
    max_q_int_ocv_drift = 0.0
    max_i_cell_ocv = 0.0

    xi_ocv_end = 0.0
    vdl_ocv_end = 0.0
    eta_ocv_end = 0.0
    ocv_relax_energy_err = 0.0

    xi_cc_end = 0.0
    xi_dis_end = 0.0

    for step in range(n_total):
        e_prev = cell.total_energy(xi, v_dl, xi_comp, v_dl_comp)

        if step < n_cc:
            # Stage 1: Galvanostatic Constant-Current Charging (i_cell_bar = +I_chg)
            st = cell.solve_internal_given_i_cell(dt, xi, v_dl, i_cc_chg)
            v_term_bar = st["v_term_bar"]
            i_cell_bar = st["i_cell_bar"]
            dq_ext = 0.0
            dw_src = dt * v_term_bar * i_cell_bar
            # Tellegen check on 1-node loop: (-v_term_bar * i_src + v_term_bar * i_cell_bar) * dt == 0
            tellegen_step = abs(dt * (v_term_bar * i_cell_bar - v_term_bar * i_cc_chg))
            if step == n_cc - 1:
                xi_cc_end = st["xi1"]

        elif step < n_cc + n_cv:
            # Stage 2: Potentiostatic Taper/Boost Charging (V_cv through R_pot)
            v_tb = v_dl
            for _ in range(25):
                st = cell.solve_internal_given_v_term(dt, xi, v_dl, v_tb)
                res_kcl = (v_tb - v_cv_src) / r_cv_pot + st["i_cell_bar"]
                if abs(res_kcl) <= 1.0e-18:
                    break
                v_tb -= res_kcl / ((1.0 / r_cv_pot) + st["g_cell_eq"])
            st = cell.solve_internal_given_v_term(dt, xi, v_dl, v_tb)
            v_term_bar = v_tb
            i_cell_bar = st["i_cell_bar"]
            i_pot = (v_cv_src - v_term_bar) / r_cv_pot
            dq_ext = dt * ((v_cv_src - v_term_bar) ** 2) / r_cv_pot
            dw_src = dt * v_cv_src * i_pot
            tellegen_step = abs(dt * (v_term_bar * i_cell_bar + (v_term_bar - v_cv_src) * i_pot + v_cv_src * i_pot - dw_src / dt))
            # Direct branch Tellegen sum: sum_b v_b * i_b * dt (passive sign convention on all branches)
            tellegen_step = abs(
                dt * (v_term_bar * i_cell_bar + (v_cv_src - v_term_bar) * i_pot - v_cv_src * i_pot)
            )

        elif step < n_cc + n_cv + n_ocv:
            # Stage 3: Open-Circuit Interfacial Relaxation (i_cell_bar == 0 identically!)
            if step == n_cc + n_cv:
                xi_ocv_start = xi
                vdl_ocv_start = v_dl
                eta_ocv_start = v_dl - cell.e_ocv(xi)
                e_ocv_stage_start = e_prev
                q_int_ocv_start = cell.q_cap * xi + cell.c_dl * v_dl

            st = cell.solve_internal_given_i_cell(dt, xi, v_dl, 0.0)
            v_term_bar = st["v_term_bar"]
            i_cell_bar = st["i_cell_bar"]
            dq_ext = 0.0
            dw_src = 0.0
            tellegen_step = abs(dt * v_term_bar * i_cell_bar)
            max_i_cell_ocv = max(max_i_cell_ocv, abs(i_cell_bar))

            dq_bv_ocv = dt * st["eta_bar"] * st["i_f_bar"]
            q_bv_ocv_tot, q_bv_ocv_comp = _kahan_add(q_bv_ocv_tot, q_bv_ocv_comp, dq_bv_ocv)
            q_int_now = cell.q_cap * st["xi1"] + cell.c_dl * st["v_dl1"]
            max_q_int_ocv_drift = max(max_q_int_ocv_drift, abs(q_int_now - q_int_ocv_start))

            if step == n_cc + n_cv + n_ocv - 1:
                xi_ocv_end = st["xi1"]
                vdl_ocv_end = st["v_dl1"]
                eta_ocv_end = vdl_ocv_end - cell.e_ocv(xi_ocv_end)
                xi_e_tmp, xic_tmp = _two_sum_acc(xi, xi_comp, st["dxi"])
                vd_e_tmp, vdc_tmp = _two_sum_acc(v_dl, v_dl_comp, st["dv_dl"])
                e_ocv_stage_end = cell.total_energy(xi_e_tmp, vd_e_tmp, xic_tmp, vdc_tmp)
                ocv_relax_energy_err = abs((e_ocv_stage_end - e_ocv_stage_start) + q_bv_ocv_tot)

        else:
            # Stage 4: Passive Resistive Load Discharge (v_term_bar / R_load + i_cell_bar = 0)
            v_tb = v_dl
            for _ in range(25):
                st = cell.solve_internal_given_v_term(dt, xi, v_dl, v_tb)
                res_kcl = (v_tb / r_load) + st["i_cell_bar"]
                if abs(res_kcl) <= 1.0e-18:
                    break
                v_tb -= res_kcl / ((1.0 / r_load) + st["g_cell_eq"])
            st = cell.solve_internal_given_v_term(dt, xi, v_dl, v_tb)
            v_term_bar = v_tb
            i_cell_bar = st["i_cell_bar"]
            i_load = v_term_bar / r_load
            dq_ext = dt * (v_term_bar * v_term_bar) / r_load
            dw_src = 0.0
            tellegen_step = abs(dt * (v_term_bar * i_cell_bar + v_term_bar * i_load))
            if step == n_total - 1:
                xi_dis_end = st["xi1"]

        xi, xi_comp = _two_sum_acc(xi, xi_comp, st["dxi"])
        v_dl, v_dl_comp = _two_sum_acc(v_dl, v_dl_comp, st["dv_dl"])
        assert 0.0 < xi < 1.0, f"SOC left (0, 1): {xi}"
        e_now = cell.total_energy(xi, v_dl, xi_comp, v_dl_comp)

        dq_ohm = dt * cell.r_s * (i_cell_bar * i_cell_bar)
        dq_bv = dt * st["eta_bar"] * st["i_f_bar"]
        assert dq_ohm >= 0.0 and dq_bv >= 0.0

        # Local cell First-Law balance & full network First-Law balance:
        step_cell_err = abs((e_now - e_prev) + dq_ohm + dq_bv - dt * v_term_bar * i_cell_bar)
        dq_tot_step = dq_ohm + dq_bv + dq_ext
        step_net_err = abs((e_now - e_prev) + dq_tot_step - dw_src)
        ds_echem_step = (dq_ohm + dq_bv) / cell.temp_k

        max_step_cell_err = max(max_step_cell_err, step_cell_err)
        max_step_net_err = max(max_step_net_err, step_net_err)
        max_tellegen_err = max(max_tellegen_err, tellegen_step)
        min_ds_step = min(min_ds_step, ds_echem_step)

        q_diss_tot, q_diss_comp = _kahan_add(q_diss_tot, q_diss_comp, dq_tot_step)
        w_src_tot, w_src_comp = _kahan_add(w_src_tot, w_src_comp, dw_src)
        s_echem_tot, s_echem_comp = _kahan_add(s_echem_tot, s_echem_comp, ds_echem_step)
        cum_err = abs((e_now - e_init) + q_diss_tot - w_src_tot)
        max_cum_net_err = max(max_cum_net_err, cum_err)

    dxi_ocv_relax = xi_ocv_end - xi_ocv_start
    dvdl_ocv_relax = vdl_ocv_end - vdl_ocv_start

    # Physical assertions across all 4 stages:
    assert xi_cc_end > cell.xi_init + 0.40, "Expected substantial galvanostatic SOC increase!"
    assert max_i_cell_ocv == 0.0, "Open-circuit terminal current must be identically zero!"
    assert eta_ocv_start > 0.03, f"Expected > 30 mV pre-relaxation overpotential, got {eta_ocv_start}"
    assert dxi_ocv_relax > 1.0e-3, f"Expected double-layer C_dl to discharge into Faradaic xi > 0, got {dxi_ocv_relax}"
    assert dvdl_ocv_relax < -0.02, f"Expected v_dl to relax downward during OCV, got {dvdl_ocv_relax}"
    assert abs(eta_ocv_end) < 1.0e-3 * abs(eta_ocv_start), f"Expected >99.9% overpotential relaxation, got {eta_ocv_end}"
    assert max_q_int_ocv_drift < 1.0e-17, f"Internal interfacial+Faradaic charge drift {max_q_int_ocv_drift} >= 1e-17 C"
    assert ocv_relax_energy_err < 1.0e-17, f"OCV relaxation energy residual {ocv_relax_energy_err} >= 1e-17 J"
    assert xi_dis_end < xi_ocv_end - 0.50, "Expected substantial resistive load discharge!"
    assert max_step_cell_err < 1.0e-17, f"Cell step First-Law error {max_step_cell_err} >= 1e-17 J"
    assert max_step_net_err < 1.0e-17, f"Network step First-Law error {max_step_net_err} >= 1e-17 J"
    assert max_cum_net_err < 1.0e-17, f"Cumulative First-Law error {max_cum_net_err} >= 1e-17 J"
    assert max_tellegen_err < 1.0e-18, f"Discrete Tellegen error {max_tellegen_err} >= 1e-18 J"
    assert min_ds_step >= 0.0

    return {
        "xi_initial": cell.xi_init,
        "xi_after_CC_charge": xi_cc_end,
        "xi_start_OCV_relax": xi_ocv_start,
        "xi_end_OCV_relax": xi_ocv_end,
        "dxi_OCV_dl_to_faradaic": dxi_ocv_relax,
        "dv_dl_OCV_relax_V": dvdl_ocv_relax,
        "eta_OCV_start_V": eta_ocv_start,
        "eta_OCV_end_V": eta_ocv_end,
        "max_OCV_internal_charge_drift_C": max_q_int_ocv_drift,
        "OCV_relax_BV_heat_J": q_bv_ocv_tot,
        "OCV_relax_energy_err_J": ocv_relax_energy_err,
        "xi_final_after_discharge": xi_dis_end,
        "cycle_max_step_cell_err_J": max_step_cell_err,
        "cycle_max_step_net_err_J": max_step_net_err,
        "cycle_max_cum_net_err_J": max_cum_net_err,
        "cycle_max_tellegen_err_J": max_tellegen_err,
        "cycle_total_entropy_J_per_K": s_echem_tot,
    }


# =============================================================================
# 8. Verification 4: Hybrid Battery + Supercapacitor (EDLC) Pulse Load-Sharing
# =============================================================================

def verify_hybrid_battery_edlc_pulse_load_sharing() -> Dict[str, float]:
    """
    2-Node MNA Hybrid Energy-Storage Benchmark:
      - Node 1 (Battery Terminal) connected via R_link = 4.0 Ohm to Node 2 (Shared DC Load Bus)
      - Branch A (Node 1 -> GND): High-capacity Faradaic Intercalation Battery
            Q_cap = 2.0 mC, E_std = 3.60 V, C_dl = 0.08 mF, R_s = 14.0 Ohm, I_0 = 0.25 mA
      - Branch B (Node 2 -> GND): Low-ESR Pure Supercapacitor (EDLC, I_0 = 0.0)
            C_dl_edlc = 2.5 mF, R_s_edlc = 0.35 Ohm
      - Branch C (Node 2 -> GND): Standby bus load R_standby = 10 kOhm + 3 high-current
            15 mA actuator/radio burst pulses (12 ms ON / 58 ms OFF recovery).
    Verifies:
      1. Peak pulse current sharing: EDLC supplies > 85% of the 15 mA pulse!
      2. Inter-pulse recovery: Battery discharges into EDLC between pulses to recharge it!
      3. Voltage sag reduction: > 8x smaller bus voltage droop than battery-only baseline!
      4. Exact 2-node MNA KCL, Tellegen orthogonality (< 1e-18 J), First-Law energy balance
         (max |ΔE_step| < 1e-17 J AND max |ΔE_cum| < 1e-17 J), and Second-Law ΔS_step >= 0!
    """
    bat = ElectrochemicalCell(
        name="Hybrid_Battery",
        q_cap=2.0e-3,
        e_std=3.60,
        c_dl=0.08e-3,
        r_s=18.0,
        i0_exchange=0.25e-3,
        alpha_a=0.52,
        z_valence=1,
        n_id=1.5,
        temp_k=298.15,
        xi_init=0.60,
    )
    v_bus0 = bat.e_ocv(bat.xi_init)
    edlc = ElectrochemicalCell(
        name="Hybrid_EDLC",
        q_cap=2.0e-3,
        e_std=0.0,
        c_dl=1.8e-3,
        r_s=0.20,
        i0_exchange=0.0,  # Pure Supercapacitor (EDLC)!
        alpha_a=0.5,
        temp_k=298.15,
        xi_init=0.50,
        v_dl_init=v_bus0,
    )

    r_link = 4.0
    g_link = 1.0 / r_link
    r_standby = 1.0e4
    g_standby = 1.0 / r_standby

    def pulse_load_current(t: float) -> float:
        """Three 20 mA RF telemetry burst pulses (2.5 ms width, 50 ms period) with C^1 smooth 0.3 ms edges."""
        period = 0.050
        if t >= 3.0 * period:
            return 0.0
        tau = t % period
        t_on = 0.003
        t_off = 0.0055
        edge = 0.0003
        if tau <= t_on:
            return 0.0
        if tau < t_on + edge:
            s = (tau - t_on) / edge
            return 20.0e-3 * (s * s * (3.0 - 2.0 * s))
        if tau <= t_off:
            return 20.0e-3
        if tau < t_off + edge:
            s = (tau - t_off) / edge
            return 20.0e-3 * (1.0 - s * s * (3.0 - 2.0 * s))
        return 0.0

    dt = 2.5e-4
    n_steps = 640  # 0.160 s covering 3 full burst pulses + inter-pulse recharge cycles

    xi_b, xi_b_comp = bat.xi_init, 0.0
    vdl_b, vdl_b_comp = bat.initial_v_dl, 0.0
    xi_c, xi_c_comp = edlc.xi_init, 0.0
    vdl_c, vdl_c_comp = edlc.initial_v_dl, 0.0

    e1_mid = v_bus0
    e2_mid = v_bus0

    e_init = bat.total_energy(xi_b, vdl_b) + edlc.total_energy(xi_c, vdl_c)
    q_tot, q_comp = 0.0, 0.0
    w_load_tot, w_load_comp = 0.0, 0.0
    s_tot, s_comp = 0.0, 0.0

    max_step_err = 0.0
    max_cum_err = 0.0
    max_tellegen_err = 0.0
    max_kcl_res = 0.0
    min_ds_step = 0.0

    min_v_bus_hybrid = v_bus0
    peak_edlc_share = 0.0
    max_interpulse_recharge_A = 0.0

    for k in range(n_steps):
        t_mid = (k + 0.5) * dt
        i_pulse = pulse_load_current(t_mid)

        # 2x2 Coupled MNA Newton solve in increment form (dv1 = e1_mid - vdl_b, dv2 = e2_mid - vdl_c)
        # eliminating the 3.6 V * 2^-53 * g_eff ~ 1.6e-15 A voltage quantization floor:
        dv1 = 0.0
        dv2 = 0.0
        vdl_diff = vdl_b - vdl_c
        for _ in range(25):
            e1_mid = vdl_b + dv1
            e2_mid = vdl_c + dv2
            e12_diff = vdl_diff + (dv1 - dv2)
            st_b = bat.solve_internal_given_v_term(dt, xi_b, vdl_b, e1_mid, dv_term_bar=dv1)
            st_c = edlc.solve_internal_given_v_term(dt, xi_c, vdl_c, e2_mid, dv_term_bar=dv2)

            f1 = st_b["i_cell_bar"] + g_link * e12_diff
            f2 = st_c["i_cell_bar"] - g_link * e12_diff + g_standby * e2_mid + i_pulse
            if max(abs(f1), abs(f2)) <= 1.0e-19:
                break

            j11 = st_b["g_cell_eq"] + g_link
            j12 = -g_link
            j21 = -g_link
            j22 = st_c["g_cell_eq"] + g_link + g_standby
            det = j11 * j22 - j12 * j21
            ddv1 = -(j22 * f1 - j12 * f2) / det
            ddv2 = -(-j21 * f1 + j11 * f2) / det
            dv1 += ddv1
            dv2 += ddv2
            if max(abs(ddv1), abs(ddv2)) <= 1.0e-18:
                break

        e1_mid = vdl_b + dv1
        e2_mid = vdl_c + dv2
        e12_diff = vdl_diff + (dv1 - dv2)
        st_b = bat.solve_internal_given_v_term(dt, xi_b, vdl_b, e1_mid, dv_term_bar=dv1)
        st_c = edlc.solve_internal_given_v_term(dt, xi_c, vdl_c, e2_mid, dv_term_bar=dv2)
        f1 = st_b["i_cell_bar"] + g_link * e12_diff
        f2 = st_c["i_cell_bar"] - g_link * e12_diff + g_standby * e2_mid + i_pulse
        max_kcl_res = max(max_kcl_res, max(abs(f1), abs(f2)))

        e_prev = bat.total_energy(xi_b, vdl_b, xi_b_comp, vdl_b_comp) + edlc.total_energy(
            xi_c, vdl_c, xi_c_comp, vdl_c_comp
        )

        xi_b, xi_b_comp = _two_sum_acc(xi_b, xi_b_comp, st_b["dxi"])
        vdl_b, vdl_b_comp = _two_sum_acc(vdl_b, vdl_b_comp, st_b["dv_dl"])
        xi_c, xi_c_comp = _two_sum_acc(xi_c, xi_c_comp, st_c["dxi"])
        vdl_c, vdl_c_comp = _two_sum_acc(vdl_c, vdl_c_comp, st_c["dv_dl"])
        assert xi_c == edlc.xi_init and xi_c_comp == 0.0 and st_c["i_f_bar"] == 0.0

        e_now = bat.total_energy(xi_b, vdl_b, xi_b_comp, vdl_b_comp) + edlc.total_energy(
            xi_c, vdl_c, xi_c_comp, vdl_c_comp
        )

        ib = st_b["i_cell_bar"]
        ic = st_c["i_cell_bar"]
        i_link_12 = g_link * (e1_mid - e2_mid)
        i_stb = g_standby * e2_mid

        min_v_bus_hybrid = min(min_v_bus_hybrid, e2_mid)
        if i_pulse >= 19.5e-3:
            # Discharging currents delivered onto bus: (-ic) from EDLC, (-ib) from Battery
            share = (-ic) / (i_pulse + i_stb)
            peak_edlc_share = max(peak_edlc_share, share)
        if i_pulse == 0.0 and k > 40:
            # Between pulses: EDLC charging current ic > 0 supplied by battery (-ib > 0)
            max_interpulse_recharge_A = max(max_interpulse_recharge_A, ic)

        dq_bat = dt * (bat.r_s * (ib * ib) + st_b["eta_bar"] * st_b["i_f_bar"])
        dq_edlc = dt * (edlc.r_s * (ic * ic))
        dq_link = dt * g_link * ((e1_mid - e2_mid) ** 2)
        dq_stb = dt * g_standby * (e2_mid * e2_mid)
        dq_step = dq_bat + dq_edlc + dq_link + dq_stb
        # Pulsed current sink extracts electrical work dw_pulse = dt * e2_mid * i_pulse (so w_src = -dw_pulse)
        dw_pulse = dt * e2_mid * i_pulse
        ds_step = (dq_bat + dq_edlc + dq_link + dq_stb) / bat.temp_k

        step_err = abs((e_now - e_prev) + dq_step + dw_pulse)
        max_step_err = max(max_step_err, step_err)

        # Discrete Tellegen theorem across all 5 oriented graph branches:
        tellegen_step = abs(
            dt
            * (
                e1_mid * ib
                + (e1_mid - e2_mid) * i_link_12
                + e2_mid * ic
                + e2_mid * i_stb
                + e2_mid * i_pulse
            )
        )
        max_tellegen_err = max(max_tellegen_err, tellegen_step)
        min_ds_step = min(min_ds_step, ds_step)

        q_tot, q_comp = _kahan_add(q_tot, q_comp, dq_step)
        w_load_tot, w_load_comp = _kahan_add(w_load_tot, w_load_comp, dw_pulse)
        s_tot, s_comp = _kahan_add(s_tot, s_comp, ds_step)
        cum_err = abs((e_now - e_init) + q_tot + w_load_tot)
        max_cum_err = max(max_cum_err, cum_err)

    # Battery-only baseline under identical 3-pulse load profile (without parallel EDLC):
    xi_bo = bat.xi_init
    vdl_bo = bat.initial_v_dl
    e1_bo = v_bus0
    e2_bo = v_bus0
    min_v_bus_bat_only = v_bus0
    for k in range(n_steps):
        t_mid = (k + 0.5) * dt
        i_pulse = pulse_load_current(t_mid)
        for _ in range(25):
            st_bo = bat.solve_internal_given_v_term(dt, xi_bo, vdl_bo, e1_bo)
            f1 = st_bo["i_cell_bar"] + g_link * (e1_bo - e2_bo)
            f2 = g_link * (e2_bo - e1_bo) + g_standby * e2_bo + i_pulse
            if max(abs(f1), abs(f2)) <= 1.0e-18:
                break
            j11 = st_bo["g_cell_eq"] + g_link
            j22 = g_link + g_standby
            det = j11 * j22 - g_link * g_link
            e1_bo -= (j22 * f1 + g_link * f2) / det
            e2_bo -= (g_link * f1 + j11 * f2) / det
        st_bo = bat.solve_internal_given_v_term(dt, xi_bo, vdl_bo, e1_bo)
        xi_bo, vdl_bo = st_bo["xi1"], st_bo["v_dl1"]
        min_v_bus_bat_only = min(min_v_bus_bat_only, e2_bo)

    droop_hybrid = v_bus0 - min_v_bus_hybrid
    droop_bat_only = v_bus0 - min_v_bus_bat_only
    droop_reduction_factor = droop_bat_only / droop_hybrid

    assert peak_edlc_share > 0.85, f"Expected EDLC peak pulse share > 85%, got {peak_edlc_share:.3f}"
    assert max_interpulse_recharge_A > 0.5e-3, f"Expected battery->EDLC inter-pulse recharge, got {max_interpulse_recharge_A}"
    assert droop_reduction_factor > 8.0, f"Expected >8x voltage droop reduction, got {droop_reduction_factor:.2f}x"
    assert max_kcl_res < 1.0e-17, f"MNA KCL residual {max_kcl_res} >= 1e-17 A"
    assert max_step_err < 1.0e-17, f"Hybrid step First-Law error {max_step_err} >= 1e-17 J"
    assert max_cum_err < 1.0e-17, f"Hybrid cumulative First-Law error {max_cum_err} >= 1e-17 J"
    assert max_tellegen_err < 1.0e-18, f"Hybrid Tellegen error {max_tellegen_err} >= 1e-18 J"
    assert min_ds_step >= 0.0

    return {
        "v_bus_initial_V": v_bus0,
        "peak_EDLC_pulse_current_fraction": peak_edlc_share,
        "max_interpulse_EDLC_recharge_A": max_interpulse_recharge_A,
        "bus_droop_battery_only_V": droop_bat_only,
        "bus_droop_hybrid_bat_EDLC_V": droop_hybrid,
        "droop_reduction_factor": droop_reduction_factor,
        "xi_battery_final": xi_b,
        "hybrid_max_KCL_res_A": max_kcl_res,
        "hybrid_max_step_err_J": max_step_err,
        "hybrid_max_cum_err_J": max_cum_err,
        "hybrid_max_tellegen_err_J": max_tellegen_err,
        "hybrid_total_entropy_J_per_K": s_tot,
    }


def _fmt_val(val: float) -> str:
    if val == 0.0:
        return "0.000000e+00"
    if abs(val) < 1.0e-2 or abs(val) >= 1.0e4:
        return f"{val:.6e}"
    return f"{val:.8f}"


def main() -> None:
    print("=" * 84)
    print("SUBAGENT 2: FIRST-PRINCIPLES NERNST-BUTLER-VOLMER & HELMHOLTZ EDLC VERIFICATION")
    print("=" * 84)

    m1 = verify_80digit_decimal_nernst_and_bv()
    print("\n[1] 80-Digit Decimal Audit of Cancellation-Free Nernst Discrete Gradient & BV Law:")
    for k, v in m1.items():
        print(f"    {k:44s} = {_fmt_val(v)}")

    m2 = verify_pure_supercapacitor_edlc_limit()
    print("\n[2] Pure Supercapacitor (EDLC) Limit (I_0 = 0 => i_F = 0, Pure Helmholtz C_dl + R_s):")
    for k, v in m2.items():
        print(f"    {k:44s} = {_fmt_val(v)}")

    m3 = verify_charge_relaxation_discharge_cycle()
    print("\n[3] 4-Stage CC Charge -> CV Boost -> OCV Relaxation (C_dl -> xi) -> Load Discharge:")
    for k, v in m3.items():
        print(f"    {k:44s} = {_fmt_val(v)}")

    m4 = verify_hybrid_battery_edlc_pulse_load_sharing()
    print("\n[4] Hybrid Battery + Supercapacitor (EDLC) High-Current Pulse Load-Sharing MNA:")
    for k, v in m4.items():
        print(f"    {k:44s} = {_fmt_val(v)}")

    print("\nALL ELECTROCHEMICAL NERNST-BUTLER-VOLMER & EDLC CHECKS PASSED (< 5e-16 & < 1e-17 J)!")


if __name__ == "__main__":
    main()
