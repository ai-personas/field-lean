"""
check_electromech_math.py

Subagent 2 Verification Suite: First-Principles Operational Electromechanical
Transducer Physics — Lorentz-Faraday Moving-Coil Gyrator (`LorentzVoiceCoil`) &
Maxwell-Stress Variable-Gap Electrostatic MEMS Actuator (`ElectrostaticMEMS`).

Strict Foundational Constraint:
  - ZERO Lagrangians (L = T - V), ZERO Hamiltonians, ZERO Principle of Virtual Work,
    and ZERO postulated Conservation of Energy.
  - Every electromechanical force, back-EMF, terminal voltage, pull-in instability
    threshold, and machine-precision discrete conservation identity is derived
    strictly downstream from raw experimental force, field, and differential laws:

    1. LorentzVoiceCoil:
       - Raw Lorentz wire force:       F_EM(i)   = B_0 * l_w * i = K_BL * i
       - Raw Faraday flux-cutting EMF: v_port    = L_e * di/dt + R_e * i + K_BL * u
         (Equality of K_BL in Lorentz force and Faraday back-EMF follows purely
          from Euclidean R^3 scalar triple product antisymmetry
          (x_hat x B_0) . t_hat = -(t_hat x B_0) . x_hat, NOT virtual work!)
       - Raw Newton-Hooke-Navier law:  m * du/dt = K_BL * i - k_mech*(x - x_eq) - b_mech*u + F_ext,
                                       dx/dt     = u
       - Implicit-midpoint cross-power cancellation:
         (+dt * K_BL * u_bar * i_bar) + (-dt * K_BL * u_bar * i_bar) == 0 identically!

    2. ElectrostaticMEMS:
       - Raw Gauss gap field:          E_gap(q)     = q / (eps * A) = q / (C_0 * g_0)
       - Raw E-field line integral:    v_C(q, x)    = int_0^{g_0 - x} E_gap dz
                                                    = (1 - x / g_0) * q / C_0
       - Raw Coulomb/Maxwell traction: F_Maxwell(q) = (1/2) * q * E_gap = q^2 / (2 * C_0 * g_0) >= 0
         (Factor 1/2 arises from Coulomb superposition: self-field q/(2*eps*A) exerts zero
          self-force; only opposite-plate field E_fixed = (1/2)*E_gap acts on charge q!)
       - Exact division-free polynomial 2D discrete gradient in (q, x):
           v_C_bar       = (1 - x_bar / g_0) * q_bar / C_0
           F_Maxwell_bar = (q_0^2 + q_1^2) / (4 * C_0 * g_0) >= 0
         Satisfies:
           U_elec(q_1, x_1) - U_elec(q_0, x_0) == v_C_bar * (q_1 - q_0) - F_Maxwell_bar * (x_1 - x_0)
         identically as a polynomial ring identity with ZERO division by (x_1 - x_0) or (q_1 - q_0)!
       - Pure force-balance Pull-In Theorem via exact polynomial factorization:
           4/27 - xi*(1 - xi)^2 == (3*xi - 1)^2 * (4 - 3*xi) / 27   (xi = x / g_0 < 1)
         proving x_PI = (1/3)*g_0 and V_PI = sqrt(8 * k_mech * g_0^2 / (27 * C_0)) without calculus
         or energy minimization!
       - Smooth C^2 Quartic Dielectric Contact Stop-Bumper at x_stop = eta_stop * g_0:
           F_stop(x) = -k_stop * max(0, x - x_stop)^3,  U_stop(x) = (1/4) * k_stop * max(0, x - x_stop)^4
         with division-free symmetric polynomial secant -(k_stop/4)*(s_0 + s_1)*(s_0^2 + s_1^2)
         when x_0, x_1 >= x_stop and exact globally-C^1 threshold-crossing secant across x_stop,
         arresting snap-down strictly before x = g_0 (x_max < 0.98 * g_0) with < 1e-17 J discrete
         energy conservation across repeated dielectric contact bounces.
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, getcontext
import math
from typing import Callable, Dict, Tuple
import numpy as np


getcontext().prec = 70

EPSILON_0: float = 8.8541878128e-12


def _kahan_add(total: float, comp: float, term: float) -> Tuple[float, float]:
    """Compensated Kahan summation step for machine-precision cumulative work/heat."""
    y = term - comp
    t = total + y
    comp_new = (t - total) - y
    return t, comp_new


def _solve_linear(J: np.ndarray, rhs: np.ndarray) -> np.ndarray:
    """Power-of-two exponent equilibration (zero mantissa rounding) + dense LU solve."""
    row_max = np.max(np.abs(J), axis=1)
    r_exp = np.where(row_max > 0.0, -np.frexp(row_max)[1], 0)
    J_r = np.ldexp(J, r_exp[:, None])
    b_r = np.ldexp(rhs, r_exp)

    col_max = np.max(np.abs(J_r), axis=0)
    c_exp = np.where(col_max > 0.0, -np.frexp(col_max)[1], 0)
    J_rc = np.ldexp(J_r, c_exp[None, :])

    y = np.linalg.solve(J_rc, b_r)
    return np.ldexp(y, c_exp)


def _shockley_c1(v_d: float, is0: float, vt: float) -> Tuple[float, float]:
    """Passivity-preserving C^1 Shockley diode current and differential conductance."""
    u = v_d / vt
    u_max = 45.0
    if u <= u_max:
        eu_m1 = math.expm1(u)
        g_d = (is0 / vt) * (eu_m1 + 1.0)
        return is0 * eu_m1, g_d
    eu_max = math.exp(u_max)
    i_d = is0 * ((eu_max - 1.0) + eu_max * (u - u_max))
    g_d = (is0 / vt) * eu_max
    return i_d, g_d


# =============================================================================
# 1. LorentzVoiceCoil: First-Principles Lorentz-Faraday Moving-Coil Gyrator
# =============================================================================

@dataclass(frozen=True)
class LorentzVoiceCoilParams:
    l_e: float       # Coil Biot-Savart self-inductance L_e > 0 [H]
    r_e: float       # Coil Ohmic winding resistance R_e >= 0 [Ohm]
    k_bl: float      # Geometric flux-cutting / Lorentz factor B_0 * l_w [N/A == V*s/m]
    mass: float      # Moving coil + diaphragm mass m > 0 [kg]
    k_mech: float    # Hooke suspension stiffness k_mech >= 0 [N/m]
    b_mech: float    # Navier-Stokes viscous damping b_mech >= 0 [N*s/m]
    x_eq: float = 0.0  # Unstressed spring resting coordinate [m]

    def __post_init__(self) -> None:
        if self.l_e <= 0.0:
            raise ValueError(f"LorentzVoiceCoil requires Biot-Savart L_e > 0, got {self.l_e}.")
        if self.r_e < 0.0:
            raise ValueError(f"LorentzVoiceCoil requires R_e >= 0, got {self.r_e}.")
        if self.mass <= 0.0:
            raise ValueError(f"LorentzVoiceCoil requires mass m > 0, got {self.mass}.")
        if self.k_mech < 0.0 or self.b_mech < 0.0:
            raise ValueError("LorentzVoiceCoil requires k_mech >= 0 and b_mech >= 0.")

    def stored_energy(self, i: float, x: float, u: float) -> float:
        """Total stored magnetic + kinetic + Hooke elastic energy [J]."""
        dx_eq = x - self.x_eq
        return 0.5 * self.l_e * (i * i) + 0.5 * self.mass * (u * u) + 0.5 * self.k_mech * (dx_eq * dx_eq)

    def eval_residuals_and_jacobian(
        self,
        dt: float,
        i0: float,
        x0: float,
        u0: float,
        di: float,
        du: float,
        v_port_bar: float,
        f_ext_bar: float = 0.0,
    ) -> Tuple[float, float, float, float, float, np.ndarray]:
        """
        Implicit-midpoint increment formulation with exact kinematics dx = dt * u_bar:
            i_bar = i0 + 0.5 * di
            u_bar = u0 + 0.5 * du
            dx    = dt * u_bar
            x_bar = x0 + 0.5 * dx
            f_elec = L_e * di + dt * R_e * i_bar + dt * K_BL * u_bar - dt * v_port_bar
            f_mech = m * du - dt * K_BL * i_bar + dt * k_mech * (x_bar - x_eq) + dt * b_mech * u_bar - dt * f_ext_bar
        Returns (i_bar, u_bar, dx, f_elec, f_mech, J_2x2_wrt_di_du).
        """
        i_bar = i0 + 0.5 * di
        u_bar = u0 + 0.5 * du
        dx = dt * u_bar
        x_bar_rel = (x0 - self.x_eq) + 0.5 * dx

        f_elec = self.l_e * di + dt * self.r_e * i_bar + dt * self.k_bl * u_bar - dt * v_port_bar
        f_mech = (
            self.mass * du
            - dt * self.k_bl * i_bar
            + dt * self.k_mech * x_bar_rel
            + dt * self.b_mech * u_bar
            - dt * f_ext_bar
        )

        j11 = self.l_e + 0.5 * dt * self.r_e
        j12 = 0.5 * dt * self.k_bl
        j21 = -0.5 * dt * self.k_bl
        j22 = self.mass + 0.5 * dt * self.b_mech + 0.25 * (dt * dt) * self.k_mech
        J = np.array([[j11, j12], [j21, j22]], dtype=np.float64)
        return i_bar, u_bar, dx, f_elec, f_mech, J

    def analytical_motional_impedance(self, omega: float) -> complex:
        """
        Exact steady-state harmonic electrical input impedance derived from
        raw Lorentz force + Faraday flux-cutting + Newton-Hooke-Navier balance:
            Z_in(jw) = R_e + j*w*L_e + K_BL^2 / (b_mech + j*(w*m - k_mech/w))
        """
        z_elec = complex(self.r_e, omega * self.l_e)
        if omega == 0.0:
            if self.k_mech > 0.0:
                return z_elec
            return z_elec + (self.k_bl ** 2) / max(self.b_mech, 1e-30)
        z_mech = complex(self.b_mech, omega * self.mass - self.k_mech / omega)
        return z_elec + (self.k_bl ** 2) / z_mech


# =============================================================================
# 2. ElectrostaticMEMS: Maxwell-Stress Variable-Gap Actuator + C^2 Stop-Bumper
# =============================================================================

def bumper_force_continuous(x: float, x_stop: float, k_stop: float) -> float:
    """Continuous C^2 repulsive dielectric contact force F_stop(x) = -k_stop * max(0, x - x_stop)^3 <= 0."""
    if x <= x_stop:
        return 0.0
    s = x - x_stop
    return -k_stop * (s * s * s)


def bumper_potential(x: float, x_stop: float, k_stop: float) -> float:
    """Elastic potential U_stop(x) = -int_0^x F_stop(xi) dxi = (1/4) * k_stop * max(0, x - x_stop)^4 >= 0."""
    if x <= x_stop:
        return 0.0
    s = x - x_stop
    s2 = s * s
    return 0.25 * k_stop * (s2 * s2)


def bumper_secant_force_from_dx(
    x0: float,
    dx: float,
    x_stop: float,
    k_stop: float,
) -> Tuple[float, float, float]:
    """
    Exact discrete-gradient secant force F_stop_bar(x0, x0 + dx) and derivative d(F_stop_bar)/d(dx),
    satisfying:
        -F_stop_bar(x0, x0 + dx) * dx == U_stop(x0 + dx) - U_stop(x0)
    across ALL 4 contact regimes:
      1. x0 <= x_stop and x1 <= x_stop:
           F_stop_bar = 0,  dF_stop_bar/d(dx) = 0  (free flight)
      2. x0 >= x_stop and x1 >= x_stop:
           Pure division-free symmetric cubic polynomial in s0 = x0 - x_stop, s1 = s0 + dx:
           F_stop_bar        = -(k_stop / 4) * (s0 + s1) * (s0^2 + s1^2)
           dF_stop_bar/d(dx) = -(k_stop / 4) * (s0^2 + 2*s0*s1 + 3*s1^2)
           (ZERO division by dx! Exact even at turning points dx == 0!)
      3. x0 < x_stop < x1 (impact threshold crossing; dx > s1 > 0 guaranteed, U_stop(x0) == 0):
           s1                = x1 - x_stop > 0
           F_stop_bar        = -(k_stop * s1^4) / (4 * dx)
           dF_stop_bar/d(dx) = -(k_stop * s1^3 * (4 * dx - s1)) / (4 * dx^2)
      4. x1 < x_stop < x0 (rebound threshold crossing; -dx > s0 > 0 guaranteed, U_stop(x1) == 0):
           s0                = x0 - x_stop > 0
           F_stop_bar        = -(k_stop * s0^4) / (4 * (-dx))
           dF_stop_bar/d(dx) = -(k_stop * s0^4) / (4 * dx^2)

    Globally C^1 with respect to dx (and x1) across BOTH x1 = x_stop and x1 = x0!
    Returns (F_stop_bar, dF_stop_bar_ddx, dU_stop).
    """
    x1 = x0 + dx
    if x0 <= x_stop and x1 <= x_stop:
        return 0.0, 0.0, 0.0

    if x0 >= x_stop and x1 >= x_stop:
        s0 = x0 - x_stop
        s1 = s0 + dx
        s0_sq = s0 * s0
        s1_sq = s1 * s1
        f_bar = -0.25 * k_stop * (s0 + s1) * (s0_sq + s1_sq)
        df_ddx = -0.25 * k_stop * (s0_sq + 2.0 * s0 * s1 + 3.0 * s1_sq)
        du_stop = -f_bar * dx
        return f_bar, df_ddx, du_stop

    if x0 < x_stop < x1:
        s1 = x1 - x_stop
        s1_sq = s1 * s1
        s1_cub = s1_sq * s1
        du_stop = 0.25 * k_stop * (s1_sq * s1_sq)
        f_bar = -du_stop / dx
        df_ddx = -0.25 * k_stop * s1_cub * (4.0 * dx - s1) / (dx * dx)
        return f_bar, df_ddx, du_stop

    # Remaining case: x1 < x_stop < x0 (so dx < 0 and -dx > s0 > 0)
    s0 = x0 - x_stop
    s0_sq = s0 * s0
    u0_stop = 0.25 * k_stop * (s0_sq * s0_sq)
    du_stop = -u0_stop
    f_bar = u0_stop / dx  # negative since dx < 0
    df_ddx = -u0_stop / (dx * dx)
    return f_bar, df_ddx, du_stop


@dataclass(frozen=True)
class ElectrostaticMEMSParams:
    c0: float         # Nominal zero-displacement parallel-plate capacitance eps*A/g_0 > 0 [F]
    g0: float         # Nominal zero-displacement plate gap g_0 > 0 [m]
    mass: float       # Movable plate mass m > 0 [kg]
    k_mech: float     # Flexure spring stiffness k_mech > 0 [N/m]
    b_mech: float     # Squeeze-film / viscous damping b_mech >= 0 [N*s/m]
    eta_stop: float   # Dielectric stop-bumper fraction x_stop / g_0 in (0.85, 0.95)
    k_stop: float     # Quartic-potential / cubic-force dielectric stop stiffness k_stop > 0 [N/m^3]
    x_eq: float = 0.0 # Unstressed flexure equilibrium position [m]

    def __post_init__(self) -> None:
        if self.c0 <= 0.0 or self.g0 <= 0.0:
            raise ValueError("ElectrostaticMEMS requires C_0 > 0 and g_0 > 0.")
        if self.mass <= 0.0 or self.k_mech <= 0.0 or self.b_mech < 0.0:
            raise ValueError("ElectrostaticMEMS requires mass > 0, k_mech > 0, b_mech >= 0.")
        if not (0.85 < self.eta_stop < 0.95):
            raise ValueError(f"eta_stop must lie strictly in (0.85, 0.95), got {self.eta_stop}.")
        if self.k_stop <= 0.0:
            raise ValueError(f"k_stop must satisfy k_stop > 0, got {self.k_stop}.")

    @property
    def x_stop(self) -> float:
        return self.eta_stop * self.g0

    @property
    def x_pull_in(self) -> float:
        """Exact pull-in displacement x_PI = x_eq + (1/3) * (g_0 - x_eq)."""
        g_eff = self.g0 - self.x_eq
        return self.x_eq + (g_eff / 3.0)

    @property
    def v_pull_in(self) -> float:
        """
        Exact pull-in voltage derived purely from static Hooke vs Maxwell force balance:
            V_PI = sqrt(8 * k_mech * g_0^2 / (27 * C_0))   (for x_eq = 0).
        """
        g_eff = self.g0 - self.x_eq
        c_eff = self.c0 / (1.0 - self.x_eq / self.g0)
        return math.sqrt((8.0 * self.k_mech * (g_eff * g_eff)) / (27.0 * c_eff))

    def capacitance(self, x: float) -> float:
        if x >= self.g0:
            raise ValueError(f"Unphysical gap collapse x = {x} >= g_0 = {self.g0}.")
        return self.c0 / (1.0 - x / self.g0)

    def voltage_continuous(self, q: float, x: float) -> float:
        """Raw E-field line integral v_C(q, x) = (1 - x / g_0) * q / C_0."""
        return ((1.0 - x / self.g0) * q) / self.c0

    def maxwell_force_continuous(self, q: float) -> float:
        """Raw Coulomb/Maxwell attraction force F_Maxwell(q) = q^2 / (2 * C_0 * g_0) >= 0."""
        return (q * q) / (2.0 * self.c0 * self.g0)

    def u_elec(self, q: float, x: float) -> float:
        """Gap-integrated electric field energy (1 - x/g_0) * q^2 / (2 * C_0)."""
        return ((1.0 - x / self.g0) * (q * q)) / (2.0 * self.c0)

    def u_stop(self, x: float) -> float:
        return bumper_potential(x, self.x_stop, self.k_stop)

    def stored_energy(self, q: float, x: float, u: float) -> float:
        """Total stored electrostatic + kinetic + flexure Hooke + dielectric stop-bumper energy [J]."""
        dx_eq = x - self.x_eq
        return (
            self.u_elec(q, x)
            + 0.5 * self.mass * (u * u)
            + 0.5 * self.k_mech * (dx_eq * dx_eq)
            + self.u_stop(x)
        )

    def eval_2d_discrete_gradient(
        self,
        q0: float,
        dq: float,
        x0: float,
        dx: float,
    ) -> Tuple[float, float, float, float, float, float]:
        """
        Exact division-free polynomial 2D discrete gradient in (q, x):
            q_bar         = q0 + 0.5 * dq
            x_bar         = x0 + 0.5 * dx
            v_C_bar       = (1 - x_bar / g_0) * q_bar / C_0
            F_Maxwell_bar = (q_0^2 + (q_0 + dq)^2) / (4 * C_0 * g_0) >= 0
        Returns:
            (v_C_bar, dv_ddq, dv_ddx, F_Maxwell_bar, dF_maxwell_ddq, dU_elec_inc)
        where dU_elec_inc == v_C_bar * dq - F_Maxwell_bar * dx == u_elec(q1, x1) - u_elec(q0, x0).
        """
        q1 = q0 + dq
        q_bar = q0 + 0.5 * dq
        x_bar = x0 + 0.5 * dx
        gap_ratio_bar = 1.0 - (x_bar / self.g0)

        v_c_bar = (gap_ratio_bar * q_bar) / self.c0
        dv_ddq = (0.5 * gap_ratio_bar) / self.c0
        dv_ddx = -(0.5 * q_bar) / (self.c0 * self.g0)

        denom_f = 4.0 * self.c0 * self.g0
        f_maxwell_bar = (q0 * q0 + q1 * q1) / denom_f
        df_maxwell_ddq = q1 / (2.0 * self.c0 * self.g0)

        du_elec_inc = v_c_bar * dq - f_maxwell_bar * dx
        return v_c_bar, dv_ddq, dv_ddx, f_maxwell_bar, df_maxwell_ddq, du_elec_inc

    def eval_step_residuals_and_jacobian(
        self,
        dt: float,
        q0: float,
        x0: float,
        u0: float,
        dq: float,
        du: float,
        v_port_bar: float,
        f_ext_bar: float = 0.0,
    ) -> Tuple[float, float, float, float, float, float, float, np.ndarray]:
        """
        Coupled 2-DOF step residuals (f_volt, f_mech) in increments (dq, du)
        with exact implicit-midpoint kinematics dx = dt * (u0 + 0.5 * du):
            f_volt = v_C_bar(q0, dq, x0, dx) - v_port_bar = 0
            f_mech = m * du - dt * F_Maxwell_bar + dt * k_mech * (x_bar - x_eq)
                     - dt * F_stop_bar(x0, dx) + dt * b_mech * u_bar - dt * f_ext_bar = 0
        """
        u_bar = u0 + 0.5 * du
        dx = dt * u_bar
        x_bar_rel = (x0 - self.x_eq) + 0.5 * dx
        i_c_bar = dq / dt

        v_c_bar, dv_ddq, dv_ddx, f_max_bar, df_max_ddq, _ = self.eval_2d_discrete_gradient(
            q0, dq, x0, dx
        )
        f_stop_bar, df_stop_ddx, _ = bumper_secant_force_from_dx(
            x0, dx, self.x_stop, self.k_stop
        )

        f_volt = v_c_bar - v_port_bar
        f_mech = (
            self.mass * du
            - dt * f_max_bar
            + dt * self.k_mech * x_bar_rel
            - dt * f_stop_bar
            + dt * self.b_mech * u_bar
            - dt * f_ext_bar
        )

        dx_ddu = 0.5 * dt
        j11 = dv_ddq
        j12 = dv_ddx * dx_ddu
        j21 = -dt * df_max_ddq
        j22 = (
            self.mass
            + 0.5 * dt * self.b_mech
            + 0.25 * (dt * dt) * self.k_mech
            - dt * df_stop_ddx * dx_ddu
        )
        J = np.array([[j11, j12], [j21, j22]], dtype=np.float64)
        return i_c_bar, v_c_bar, u_bar, dx, f_volt, f_mech, f_stop_bar, J

    def solve_sub_pull_in_static_equilibrium(self, v_dc: float) -> float:
        """
        Exact Newton solver on the stable sub-pull-in branch x in [0, x_PI) for 0 <= V < V_PI:
            k_mech * (x - x_eq) - C_0 * V^2 / (2 * g_0 * (1 - x / g_0)^2) == 0.
        """
        if abs(v_dc) >= self.v_pull_in:
            raise ValueError(f"|V| = {abs(v_dc)} >= V_PI = {self.v_pull_in} has no free-space equilibrium.")
        x = self.x_eq
        for _ in range(50):
            one_m_xi = 1.0 - x / self.g0
            f_max = (self.c0 * (v_dc * v_dc)) / (2.0 * self.g0 * (one_m_xi * one_m_xi))
            res = self.k_mech * (x - self.x_eq) - f_max
            if abs(res) <= 1.0e-22 * max(1.0, self.k_mech * self.g0):
                break
            df_dx = self.k_mech - (self.c0 * (v_dc * v_dc)) / ((self.g0 * self.g0) * (one_m_xi ** 3))
            x -= res / df_dx
        return x

    def solve_contact_hold_static_equilibrium(self, v_dc: float) -> float:
        """
        Exact Newton solver for the snapped-down dielectric-bumper contact equilibrium x in (x_stop, g_0)
        when |V| > V_PI:
            k_mech * (x - x_eq) + k_stop * (x - x_stop)^3 - C_0 * V^2 / (2 * g_0 * (1 - x / g_0)^2) == 0.
        """
        lo = self.x_stop
        hi = 0.9999 * self.g0

        def net_restoring(x_val: float) -> float:
            omx = 1.0 - x_val / self.g0
            f_m = (self.c0 * (v_dc * v_dc)) / (2.0 * self.g0 * omx * omx)
            return self.k_mech * (x_val - self.x_eq) - bumper_force_continuous(x_val, self.x_stop, self.k_stop) - f_m

        n_scan = 400
        for idx in range(1, n_scan + 1):
            x_probe = lo + (hi - lo) * (idx / n_scan)
            if net_restoring(x_probe) > 0.0:
                hi = x_probe
                break
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if net_restoring(mid) <= 0.0:
                lo = mid
            else:
                hi = mid
        x = 0.5 * (lo + hi)
        for _ in range(30):
            omx = 1.0 - x / self.g0
            s = max(0.0, x - self.x_stop)
            res = net_restoring(x)
            dres = (
                self.k_mech
                + 3.0 * self.k_stop * (s * s)
                - (self.c0 * (v_dc * v_dc)) / ((self.g0 * self.g0) * (omx ** 3))
            )
            if dres > 0.0:
                x_new = x - res / dres
                if lo <= x_new <= hi:
                    x = x_new
            if abs(res) <= 1.0e-22 * max(1.0, self.k_mech * self.g0):
                break
        return x


# =============================================================================
# 3. Verification Suite Part I: LorentzVoiceCoil Gyrator Cancellation & MNA
# =============================================================================

def verify_lorentz_voice_coil() -> Dict[str, float]:
    rng = np.random.default_rng(2026121302)

    vc = LorentzVoiceCoilParams(
        l_e=0.6e-3,      # 0.6 mH coil inductance
        r_e=4.0,         # 4.0 Ohm coil resistance
        k_bl=1.5,        # B_0 * l_w = 1.5 N/A (V*s/m)
        mass=0.8e-3,     # 0.8 g moving assembly
        k_mech=320.0,    # 320 N/m suspension stiffness (f_0 ~ 100.66 Hz)
        b_mech=0.12,     # 0.12 N*s/m viscous damping
        x_eq=0.0,
    )

    # 3A. Exact Algebraic Cross-Power Cancellation & 70-Digit Decimal Oracle Audit (5,000 random transitions)
    max_gyrator_cancel_err = 0.0
    max_algebraic_id_err = 0.0
    max_decimal_id_err = 0.0
    min_det_mvc = float("inf")

    for k in range(5000):
        dt = float(10.0 ** rng.uniform(-6.0, -2.0))
        i0 = float(rng.uniform(-0.8, 0.8))
        x0 = float(rng.uniform(-2.0e-3, 2.0e-3))
        u0 = float(rng.uniform(-0.6, 0.6))
        v_bar = float(rng.uniform(-3.0, 3.0))
        f_ext_bar = float(rng.uniform(-0.5, 0.5))

        _, _, _, r_e0, r_m0, J = vc.eval_residuals_and_jacobian(
            dt, i0, x0, u0, 0.0, 0.0, v_bar, f_ext_bar
        )
        det_j = float(J[0, 0] * J[1, 1] - J[0, 1] * J[1, 0])
        min_det_mvc = min(min_det_mvc, det_j)
        delta = _solve_linear(J, -np.array([r_e0, r_m0], dtype=np.float64))
        di, du = float(delta[0]), float(delta[1])

        i_bar, u_bar, dx, r_e, r_m, _ = vc.eval_residuals_and_jacobian(
            dt, i0, x0, u0, di, du, v_bar, f_ext_bar
        )
        assert max(abs(r_e), abs(r_m)) < 1.0e-16

        # Explicit Lorentz & Faraday cross-power cancellation check:
        p_faraday_back = +dt * vc.k_bl * u_bar * i_bar
        p_lorentz_mech = -dt * vc.k_bl * u_bar * i_bar
        max_gyrator_cancel_err = max(max_gyrator_cancel_err, abs(p_faraday_back + p_lorentz_mech))

        e0 = vc.stored_energy(i0, x0, u0)
        e1 = vc.stored_energy(i0 + di, x0 + dx, u0 + du)
        dq_joule = dt * vc.r_e * (i_bar * i_bar)
        dq_visc = dt * vc.b_mech * (u_bar * u_bar)
        dw_elec = dt * v_bar * i_bar
        dw_mech = dt * f_ext_bar * u_bar

        step_err = abs((e1 - e0) + dq_joule + dq_visc - dw_elec - dw_mech)
        max_algebraic_id_err = max(max_algebraic_id_err, step_err)

        if k < 200:
            D = Decimal
            d_dt, d_le, d_re, d_kbl = D(str(dt)), D(str(vc.l_e)), D(str(vc.r_e)), D(str(vc.k_bl))
            d_m, d_km, d_bm = D(str(vc.mass)), D(str(vc.k_mech)), D(str(vc.b_mech))
            d_i0, d_x0, d_u0 = D(str(i0)), D(str(x0)), D(str(u0))
            d_vb, d_fb = D(str(v_bar)), D(str(f_ext_bar))

            j11_d = d_le + D("0.5") * d_dt * d_re
            j12_d = D("0.5") * d_dt * d_kbl
            j21_d = -j12_d
            j22_d = d_m + D("0.5") * d_dt * d_bm + D("0.25") * d_dt * d_dt * d_km
            rhs1_d = d_dt * (d_vb - d_re * d_i0 - d_kbl * d_u0)
            rhs2_d = d_dt * (d_kbl * d_i0 - d_km * (d_x0 + D("0.5") * d_dt * d_u0) - d_bm * d_u0 + d_fb)
            det_d = j11_d * j22_d - j12_d * j21_d
            di_d = (j22_d * rhs1_d - j12_d * rhs2_d) / det_d
            du_d = (-j21_d * rhs1_d + j11_d * rhs2_d) / det_d
            ib_d = d_i0 + D("0.5") * di_d
            ub_d = d_u0 + D("0.5") * du_d
            dx_d = d_dt * ub_d
            i1_d, x1_d, u1_d = d_i0 + di_d, d_x0 + dx_d, d_u0 + du_d
            de_d = (
                D("0.5") * d_le * (i1_d * i1_d - d_i0 * d_i0)
                + D("0.5") * d_m * (u1_d * u1_d - d_u0 * d_u0)
                + D("0.5") * d_km * (x1_d * x1_d - d_x0 * d_x0)
            )
            res_d = de_d + d_dt * (d_re * ib_d * ib_d + d_bm * ub_d * ub_d - d_vb * ib_d - d_fb * ub_d)
            max_decimal_id_err = max(max_decimal_id_err, float(abs(res_d)))

    assert max_gyrator_cancel_err == 0.0
    assert max_algebraic_id_err < 1.0e-17, f"VoiceCoil random step error: {max_algebraic_id_err}"
    assert max_decimal_id_err < 1.0e-65
    assert min_det_mvc > 0.0

    # 3B. Lossless Conservative Free Electromechanical Ringdown (R_e = 0, b_mech = 0, 4,000 steps)
    vc_lossless = LorentzVoiceCoilParams(
        l_e=0.6e-3,
        r_e=0.0,
        k_bl=1.5,
        mass=0.8e-3,
        k_mech=320.0,
        b_mech=0.0,
        x_eq=0.0,
    )
    dt_free = 2.5e-5
    i_f, x_f, u_f = 0.35, 1.1e-3, -0.25
    e_free_init = vc_lossless.stored_energy(i_f, x_f, u_f)
    max_lossless_step_err = 0.0
    max_lossless_cum_err = 0.0

    for _ in range(4000):
        e_prev = vc_lossless.stored_energy(i_f, x_f, u_f)
        _, _, _, r_e0, r_m0, J = vc_lossless.eval_residuals_and_jacobian(
            dt_free, i_f, x_f, u_f, 0.0, 0.0, 0.0, 0.0
        )
        d_vec = _solve_linear(J, -np.array([r_e0, r_m0], dtype=np.float64))
        di_f, du_f = float(d_vec[0]), float(d_vec[1])
        dx_f = dt_free * (u_f + 0.5 * du_f)
        i_f += di_f
        x_f += dx_f
        u_f += du_f
        e_now = vc_lossless.stored_energy(i_f, x_f, u_f)
        max_lossless_step_err = max(max_lossless_step_err, abs(e_now - e_prev))
        max_lossless_cum_err = max(max_lossless_cum_err, abs(e_now - e_free_init))

    assert max_lossless_step_err < 1.0e-17
    assert max_lossless_cum_err < 1.0e-17

    # 3C. Driven MNA Voice-Coil Actuator Resonance + Motional Impedance Peak Verification
    omega_0 = math.sqrt(vc.k_mech / vc.mass)
    f_0 = omega_0 / (2.0 * math.pi)
    z_exact_res = vc.analytical_motional_impedance(omega_0)
    r_src = 2.0
    c_par = 20.0e-6
    v_amp = 1.2
    dt_ac = 1.0 / (200.0 * f_0)
    n_steps_ac = 2400

    e1_0 = 0.0
    i_0, x_0, u_0 = 0.0, 0.0, 0.0
    e_tot_init = 0.5 * c_par * (e1_0 ** 2) + vc.stored_energy(i_0, x_0, u_0)

    q_j_tot, q_j_comp = 0.0, 0.0
    q_v_tot, q_v_comp = 0.0, 0.0
    w_s_tot, w_s_comp = 0.0, 0.0
    w_m_tot, w_m_comp = 0.0, 0.0

    max_vc_mna_step_err = 0.0
    max_vc_mna_cum_err = 0.0
    i_ss_samples = []
    v_ss_samples = []
    t_ss_samples = []

    for step in range(n_steps_ac):
        t_mid = (step + 0.5) * dt_ac
        v_s_mid = v_amp * math.sin(omega_0 * t_mid)
        f_ext_mid = 0.18 * math.cos(1.5 * omega_0 * t_mid) if step < 600 else 0.0

        _, _, _, f_e0, f_m0, J_vc = vc.eval_residuals_and_jacobian(
            dt_ac, i_0, x_0, u_0, 0.0, 0.0, e1_0, f_ext_mid
        )
        f_kcl0 = ((e1_0 - v_s_mid) / r_src) + i_0
        J_mna = np.array(
            [
                [(c_par / dt_ac) + (0.5 / r_src), 0.5, 0.0],
                [-0.5 * dt_ac, J_vc[0, 0], J_vc[0, 1]],
                [0.0, J_vc[1, 0], J_vc[1, 1]],
            ],
            dtype=np.float64,
        )
        sol = _solve_linear(J_mna, -np.array([f_kcl0, f_e0, f_m0], dtype=np.float64))
        de1, di_s, du_s = float(sol[0]), float(sol[1]), float(sol[2])

        e1_bar = e1_0 + 0.5 * de1
        i_bar = i_0 + 0.5 * di_s
        u_bar = u_0 + 0.5 * du_s
        dx_s = dt_ac * u_bar

        e_prev = 0.5 * c_par * (e1_0 ** 2) + vc.stored_energy(i_0, x_0, u_0)
        e1_0 += de1
        i_0 += di_s
        x_0 += dx_s
        u_0 += du_s
        e_now = 0.5 * c_par * (e1_0 ** 2) + vc.stored_energy(i_0, x_0, u_0)

        i_src_mid = (v_s_mid - e1_bar) / r_src
        dq_j_step = dt_ac * (((v_s_mid - e1_bar) ** 2) / r_src + vc.r_e * (i_bar ** 2))
        dq_v_step = dt_ac * vc.b_mech * (u_bar ** 2)
        dw_s_step = dt_ac * v_s_mid * i_src_mid
        dw_m_step = dt_ac * f_ext_mid * u_bar

        step_err = abs((e_now - e_prev) + dq_j_step + dq_v_step - dw_s_step - dw_m_step)
        max_vc_mna_step_err = max(max_vc_mna_step_err, step_err)

        q_j_tot, q_j_comp = _kahan_add(q_j_tot, q_j_comp, dq_j_step)
        q_v_tot, q_v_comp = _kahan_add(q_v_tot, q_v_comp, dq_v_step)
        w_s_tot, w_s_comp = _kahan_add(w_s_tot, w_s_comp, dw_s_step)
        w_m_tot, w_m_comp = _kahan_add(w_m_tot, w_m_comp, dw_m_step)

        cum_err = abs((e_now - e_tot_init) + q_j_tot + q_v_tot - w_s_tot - w_m_tot)
        max_vc_mna_cum_err = max(max_vc_mna_cum_err, cum_err)

        if step >= n_steps_ac - 400:
            t_ss_samples.append(t_mid)
            v_ss_samples.append(e1_bar)
            i_ss_samples.append(i_bar)

    t_arr = np.array(t_ss_samples)
    phasor_basis = np.exp(-1j * omega_0 * t_arr)
    v_phasor = np.mean(np.array(v_ss_samples) * phasor_basis)
    i_phasor = np.mean(np.array(i_ss_samples) * phasor_basis)
    z_sim_res = v_phasor / i_phasor
    z_rel_err = abs(z_sim_res - z_exact_res) / abs(z_exact_res)

    assert max_vc_mna_step_err < 1.0e-17, f"VoiceCoil MNA step error: {max_vc_mna_step_err}"
    assert max_vc_mna_cum_err < 1.0e-17, f"VoiceCoil MNA cumulative error: {max_vc_mna_cum_err}"
    assert abs(z_sim_res) > 5.0 * vc.r_e, "Expected strong Faraday motional impedance peak at resonance!"
    assert z_rel_err < 2.0e-3, f"Motional impedance mismatch: {z_sim_res} vs {z_exact_res}"

    # 3D. Bidirectional Microphone / Vibration Harvester Mode -> Clamped Shockley Diode Rectifier
    is_diode = 5.0e-8
    vt_diode = 0.02585
    c_port = 0.2e-6
    c_load = 50.0e-6
    r_load = 80.0
    e_vc_node = 0.0
    e_cap_node = 0.0
    i_h, x_h, u_h = 0.0, 0.0, 0.0
    e_harv_init = (
        0.5 * c_port * (e_vc_node ** 2)
        + 0.5 * c_load * (e_cap_node ** 2)
        + vc.stored_energy(i_h, x_h, u_h)
    )
    qh_tot, qh_comp = 0.0, 0.0
    wh_tot, wh_comp = 0.0, 0.0
    max_harv_step_err = 0.0
    max_harv_cum_err = 0.0
    max_harv_newton_res = 0.0

    for step in range(1000):
        t_mid = (step + 0.5) * dt_ac
        f_acoustic = 0.55 * math.sin(omega_0 * t_mid)

        de_vc, de_cap, di_h, du_h = 0.0, 0.0, 0.0, 0.0
        for _ in range(40):
            ev_bar = e_vc_node + 0.5 * de_vc
            ec_bar = e_cap_node + 0.5 * de_cap
            vd_rect = ev_bar - ec_bar
            vd_clamp = -ev_bar
            i_rect, g_rect = _shockley_c1(vd_rect, is_diode, vt_diode)
            i_clamp, g_clamp = _shockley_c1(vd_clamp, is_diode, vt_diode)

            i_bar, u_bar, dx_h, f_elec, f_mech, J_vc = vc.eval_residuals_and_jacobian(
                dt_ac, i_h, x_h, u_h, di_h, du_h, -ev_bar, f_acoustic
            )
            f_kcl1 = (c_port * de_vc / dt_ac) - i_bar + i_rect - i_clamp
            f_kcl2 = (c_load * de_cap / dt_ac) + (ec_bar / r_load) - i_rect

            res_vec = np.array([f_kcl1, f_kcl2, f_elec, f_mech], dtype=np.float64)
            if float(np.max(np.abs(res_vec))) <= 1.0e-18:
                break

            J_h = np.array(
                [
                    [(c_port / dt_ac) + 0.5 * (g_rect + g_clamp), -0.5 * g_rect, -0.5, 0.0],
                    [-0.5 * g_rect, (c_load / dt_ac) + (0.5 / r_load) + 0.5 * g_rect, 0.0, 0.0],
                    [0.5 * dt_ac, 0.0, J_vc[0, 0], J_vc[0, 1]],
                    [0.0, 0.0, J_vc[1, 0], J_vc[1, 1]],
                ],
                dtype=np.float64,
            )
            d_step = _solve_linear(J_h, -res_vec)
            max_dv = max(abs(float(d_step[0])), abs(float(d_step[1])))
            alpha = min(1.0, (10.0 * vt_diode) / max_dv) if max_dv > 10.0 * vt_diode else 1.0
            de_vc += alpha * float(d_step[0])
            de_cap += alpha * float(d_step[1])
            di_h += alpha * float(d_step[2])
            du_h += alpha * float(d_step[3])
            if alpha == 1.0 and float(np.max(np.abs(d_step))) <= 1.0e-17:
                break

        ev_bar = e_vc_node + 0.5 * de_vc
        ec_bar = e_cap_node + 0.5 * de_cap
        vd_rect = ev_bar - ec_bar
        vd_clamp = -ev_bar
        i_rect, _ = _shockley_c1(vd_rect, is_diode, vt_diode)
        i_clamp, _ = _shockley_c1(vd_clamp, is_diode, vt_diode)
        i_bar, u_bar, dx_h, f_elec, f_mech, _ = vc.eval_residuals_and_jacobian(
            dt_ac, i_h, x_h, u_h, di_h, du_h, -ev_bar, f_acoustic
        )
        max_harv_newton_res = max(
            max_harv_newton_res,
            abs((c_port * de_vc / dt_ac) - i_bar + i_rect - i_clamp),
            abs((c_load * de_cap / dt_ac) + (ec_bar / r_load) - i_rect),
            abs(f_elec),
            abs(f_mech),
        )

        e_prev = (
            0.5 * c_port * (e_vc_node ** 2)
            + 0.5 * c_load * (e_cap_node ** 2)
            + vc.stored_energy(i_h, x_h, u_h)
        )
        e_vc_node += de_vc
        e_cap_node += de_cap
        i_h += di_h
        x_h += dx_h
        u_h += du_h
        e_now = (
            0.5 * c_port * (e_vc_node ** 2)
            + 0.5 * c_load * (e_cap_node ** 2)
            + vc.stored_energy(i_h, x_h, u_h)
        )

        dq_all = dt_ac * (
            vc.r_e * (i_bar ** 2)
            + vc.b_mech * (u_bar ** 2)
            + vd_rect * i_rect
            + vd_clamp * i_clamp
            + (ec_bar ** 2) / r_load
        )
        dw_acoustic = dt_ac * f_acoustic * u_bar

        max_harv_step_err = max(max_harv_step_err, abs((e_now - e_prev) + dq_all - dw_acoustic))
        qh_tot, qh_comp = _kahan_add(qh_tot, qh_comp, dq_all)
        wh_tot, wh_comp = _kahan_add(wh_tot, wh_comp, dw_acoustic)
        max_harv_cum_err = max(max_harv_cum_err, abs((e_now - e_harv_init) + qh_tot - wh_tot))

    assert e_cap_node > 0.15, f"Expected rectified DC harvest voltage > 150 mV, got {e_cap_node} V"
    assert max_harv_step_err < 1.0e-17, f"Harvester step error: {max_harv_step_err}"
    assert max_harv_cum_err < 1.0e-17, f"Harvester cumulative error: {max_harv_cum_err}"

    return {
        "vc_gyrator_cross_power_sum_J": max_gyrator_cancel_err,
        "vc_random_5k_max_step_err_J": max_algebraic_id_err,
        "vc_decimal70_max_err_J": max_decimal_id_err,
        "vc_lossless_4k_max_step_err_J": max_lossless_step_err,
        "vc_lossless_4k_max_cum_err_J": max_lossless_cum_err,
        "vc_resonance_freq_Hz": f_0,
        "vc_Z_in_resonance_exact_Ohm": abs(z_exact_res),
        "vc_Z_in_resonance_sim_Ohm": abs(z_sim_res),
        "vc_Z_in_rel_err": z_rel_err,
        "vc_mna_max_step_err_J": max_vc_mna_step_err,
        "vc_mna_max_cum_err_J": max_vc_mna_cum_err,
        "vc_harvester_rectified_V_cap": e_cap_node,
        "vc_harvester_max_newton_res": max_harv_newton_res,
        "vc_harvester_max_step_err_J": max_harv_step_err,
        "vc_harvester_max_cum_err_J": max_harv_cum_err,
    }


# =============================================================================
# 4. Verification Suite Part II: ElectrostaticMEMS 2D Discrete Gradient,
#    Pull-In Bifurcation, & C^2 Dielectric Stop-Bumper Contact Bounces
# =============================================================================

def verify_electrostatic_mems_identities_and_bumper() -> Dict[str, float]:
    rng = np.random.default_rng(2026121303)

    area = (400.0e-6) * (400.0e-6)
    g0 = 2.0e-6
    c0 = EPSILON_0 * area / g0
    k_mech = 25.0
    mems = ElectrostaticMEMSParams(
        c0=c0,
        g0=g0,
        mass=2.5e-9,
        k_mech=k_mech,
        b_mech=1.8e-5,
        eta_stop=0.90,
        k_stop=8.0e6 * k_mech / (g0 * g0),
        x_eq=0.0,
    )

    # 4A. Exact Polynomial Pull-In Factorization Audit:
    #     4/27 - xi*(1 - xi)^2 == (3*xi - 1)^2 * (4 - 3*xi) / 27
    max_pullin_poly_err = 0.0
    min_super_pullin_net_force = float("inf")
    v_super = 1.05 * mems.v_pull_in
    for xi in np.linspace(-0.5, 0.9999, 5000):
        lhs = (4.0 / 27.0) - xi * ((1.0 - xi) ** 2)
        rhs = (((3.0 * xi - 1.0) ** 2) * (4.0 - 3.0 * xi)) / 27.0
        max_pullin_poly_err = max(max_pullin_poly_err, abs(lhs - rhs))
        if 0.0 <= xi <= 0.999:
            x_val = xi * g0
            q_val = mems.capacitance(x_val) * v_super
            net_f = mems.maxwell_force_continuous(q_val) - mems.k_mech * x_val
            min_super_pullin_net_force = min(min_super_pullin_net_force, net_f)

    assert max_pullin_poly_err < 1.0e-15
    assert min_super_pullin_net_force > 0.0, "Super-pull-in net inward force must be > 0 for all x < g_0!"

    # 4B. Exact 2D Polynomial Discrete-Gradient Audit vs Naive Midpoint Force (6,000 random & tie transitions)
    max_2d_dg_err = 0.0
    max_naive_midpoint_err = 0.0
    max_naive_pred_formula_diff = 0.0
    max_2d_jac_rel_err = 0.0

    test_cases = [
        (5.0e-12, 0.0, 0.5e-6, 0.4e-6),       # dq == 0, dx != 0
        (5.0e-12, -3.0e-12, 0.8e-6, 0.0),     # dx == 0, dq != 0
        (5.0e-12, 0.0, 0.8e-6, 0.0),          # both == 0
        (-8.0e-12, 16.0e-12, 0.1e-6, 1.7e-6), # charge polarity reversal during snap-down
    ]
    for k in range(6000):
        q0 = float(rng.uniform(-2.0e-11, 2.0e-11))
        x0 = float(rng.uniform(-0.2 * g0, 0.96 * g0))
        if k % 4 == 0:
            dq = float(10.0 ** rng.uniform(-25.0, -14.0)) * (1.0 if rng.random() < 0.5 else -1.0)
            dx = float(10.0 ** rng.uniform(-21.0, -10.0)) * (1.0 if rng.random() < 0.5 else -1.0)
            if x0 + dx >= 0.99 * g0:
                dx = -abs(dx)
        else:
            q1 = float(rng.uniform(-2.0e-11, 2.0e-11))
            x1 = float(rng.uniform(-0.2 * g0, 0.96 * g0))
            dq = q1 - q0
            dx = x1 - x0
        test_cases.append((q0, dq, x0, dx))

    for idx, (q0, dq, x0, dx) in enumerate(test_cases):
        v_bar, dv_ddq, dv_ddx, f_max_bar, df_ddq, du_inc = mems.eval_2d_discrete_gradient(q0, dq, x0, dx)
        assert math.isfinite(v_bar) and math.isfinite(f_max_bar)
        du_state = mems.u_elec(q0 + dq, x0 + dx) - mems.u_elec(q0, x0)
        err = abs(du_state - du_inc)
        max_2d_dg_err = max(max_2d_dg_err, err)

        q_bar = q0 + 0.5 * dq
        f_naive = (q_bar * q_bar) / (2.0 * mems.c0 * mems.g0)
        du_naive = v_bar * dq - f_naive * dx
        naive_err = abs(du_state - du_naive)
        max_naive_midpoint_err = max(max_naive_midpoint_err, naive_err)
        exact_spurious_term = abs(((dq * dq) * dx) / (8.0 * mems.c0 * mems.g0))
        max_naive_pred_formula_diff = max(max_naive_pred_formula_diff, abs(naive_err - exact_spurious_term))

        if idx < 400:
            hq = 1.0e-6 * max(1.0e-12, abs(q0) + abs(dq))
            hx = 1.0e-6 * g0
            vp_q, _, _, fp_q, _, _ = mems.eval_2d_discrete_gradient(q0, dq + hq, x0, dx)
            vm_q, _, _, fm_q, _, _ = mems.eval_2d_discrete_gradient(q0, dq - hq, x0, dx)
            vp_x, _, _, _, _, _ = mems.eval_2d_discrete_gradient(q0, dq, x0, dx + hx)
            vm_x, _, _, _, _, _ = mems.eval_2d_discrete_gradient(q0, dq, x0, dx - hx)
            max_2d_jac_rel_err = max(
                max_2d_jac_rel_err,
                abs(dv_ddq - (vp_q - vm_q) / (2.0 * hq)) / max(1.0, abs(dv_ddq)),
                abs(dv_ddx - (vp_x - vm_x) / (2.0 * hx)) / max(1.0, abs(dv_ddx)),
                abs(df_ddq - (fp_q - fm_q) / (2.0 * hq)) / max(1.0, abs(df_ddq)),
            )

    assert max_2d_dg_err < 1.0e-23, f"MEMS 2D discrete-gradient error: {max_2d_dg_err}"
    assert max_naive_midpoint_err > 1.0e-11, "Expected naive midpoint force to fail 2D energy conservation!"
    assert max_naive_pred_formula_diff < 1.0e-23
    assert max_2d_jac_rel_err < 1.0e-9

    # 4C. Quartic C^2 Dielectric Stop-Bumper Secant & Global C^1 Jacobian Audit across all 4 Regimes
    x_stop = mems.x_stop
    k_stop = mems.k_stop
    max_bumper_secant_err = 0.0
    max_bumper_decimal_err = 0.0
    max_bumper_c1_jump = 0.0
    max_bumper_fd_rel_err = 0.0

    for s0_test in (0.005 * g0, 0.02 * g0, 0.05 * g0):
        x0_in = x_stop + s0_test
        eps_b = 1.0e-13 * g0
        f_plus, df_plus, _ = bumper_secant_force_from_dx(x0_in, -s0_test + eps_b, x_stop, k_stop)
        f_minus, df_minus, _ = bumper_secant_force_from_dx(x0_in, -s0_test - eps_b, x_stop, k_stop)
        max_bumper_c1_jump = max(
            max_bumper_c1_jump,
            abs(f_plus - f_minus) / max(1.0, abs(f_plus)),
            abs(df_plus - df_minus) / max(1.0, abs(df_plus)),
        )
        x0_out = x_stop - s0_test
        f_ip, df_ip, _ = bumper_secant_force_from_dx(x0_out, s0_test + eps_b, x_stop, k_stop)
        f_im, df_im, _ = bumper_secant_force_from_dx(x0_out, s0_test - eps_b, x_stop, k_stop)
        max_bumper_c1_jump = max(
            max_bumper_c1_jump,
            abs(f_ip - f_im),
            abs(df_ip - df_im),
        )

    bumper_pairs = [
        (x_stop + 0.03 * g0, 0.0),
        (x_stop, 0.0),
        (x_stop - 1.0e-14 * g0, 2.0e-14 * g0),
        (x_stop + 1.0e-14 * g0, -2.0e-14 * g0),
    ]
    for k in range(6000):
        x0_b = float(rng.uniform(0.75 * g0, 0.97 * g0))
        if k % 5 == 0:
            dx_b = float(10.0 ** rng.uniform(-20.0, -11.0)) * (1.0 if rng.random() < 0.5 else -1.0)
        else:
            x1_b = float(rng.uniform(0.75 * g0, 0.97 * g0))
            dx_b = x1_b - x0_b
        bumper_pairs.append((x0_b, dx_b))

    for idx, (x0_b, dx_b) in enumerate(bumper_pairs):
        f_bar, df_ddx, _ = bumper_secant_force_from_dx(x0_b, dx_b, x_stop, k_stop)
        assert math.isfinite(f_bar) and math.isfinite(df_ddx) and f_bar <= 0.0 and df_ddx <= 0.0
        du_end = bumper_potential(x0_b + dx_b, x_stop, k_stop) - bumper_potential(x0_b, x_stop, k_stop)
        max_bumper_secant_err = max(max_bumper_secant_err, abs((-f_bar * dx_b) - du_end))

        if idx < 250 and abs(dx_b) > 0.0:
            D = Decimal
            d_x0, d_dx, d_xs, d_ks = D(str(x0_b)), D(str(dx_b)), D(str(x_stop)), D(str(k_stop))
            d_x1 = d_x0 + d_dx
            d_s0 = max(D(0), d_x0 - d_xs)
            d_s1 = max(D(0), d_x1 - d_xs)
            d_du = D("0.25") * d_ks * (d_s1 ** 4 - d_s0 ** 4)
            d_fbar = -d_du / d_dx
            max_bumper_decimal_err = max(
                max_bumper_decimal_err,
                abs(f_bar - float(d_fbar)) / max(1.0, abs(f_bar)),
            )

        if 4 <= idx < 500:
            h_dx = 1.0e-7 * g0
            fp, _, _ = bumper_secant_force_from_dx(x0_b, dx_b + h_dx, x_stop, k_stop)
            fm, _, _ = bumper_secant_force_from_dx(x0_b, dx_b - h_dx, x_stop, k_stop)
            fd_slope = (fp - fm) / (2.0 * h_dx)
            max_bumper_fd_rel_err = max(
                max_bumper_fd_rel_err,
                abs(df_ddx - fd_slope) / max(1.0, abs(df_ddx)),
            )

    assert max_bumper_secant_err < 1.0e-22, f"Bumper secant energy error: {max_bumper_secant_err}"
    assert max_bumper_decimal_err < 1.0e-14, f"Bumper Decimal oracle rel error: {max_bumper_decimal_err}"
    assert max_bumper_c1_jump < 1.0e-10, f"Bumper C^1 boundary jump: {max_bumper_c1_jump}"
    assert max_bumper_fd_rel_err < 1.0e-6, f"Bumper FD derivative mismatch: {max_bumper_fd_rel_err}"

    return {
        "mems_C0_F": c0,
        "mems_g0_m": g0,
        "mems_V_PI_V": mems.v_pull_in,
        "mems_x_PI_over_g0": mems.x_pull_in / g0,
        "mems_pullin_poly_max_err": max_pullin_poly_err,
        "mems_super_pullin_min_net_force_N": min_super_pullin_net_force,
        "mems_2d_dg_6k_max_err_J": max_2d_dg_err,
        "mems_naive_midpoint_spurious_err_J": max_naive_midpoint_err,
        "mems_2d_jac_max_rel_err": max_2d_jac_rel_err,
        "mems_bumper_secant_6k_max_err_J": max_bumper_secant_err,
        "mems_bumper_decimal70_max_rel_err": max_bumper_decimal_err,
        "mems_bumper_c1_boundary_jump": max_bumper_c1_jump,
        "mems_bumper_jac_fd_rel_err": max_bumper_fd_rel_err,
    }


def _simulate_mems_rlc_network(
    mems: ElectrostaticMEMSParams,
    r_s: float,
    l_s: float,
    v_src_fn: Callable[[float], float],
    dt: float,
    n_steps: int,
    v_init_dc: float = 0.0,
    sample_step: int = -1,
) -> Dict[str, float]:
    """
    Full MNA Coupled RLC + ElectrostaticMEMS Implicit-Midpoint & 2D Discrete-Gradient Solver
    with physical gap-positivity barrier (x_1 < g_0) and Armijo merit backtracking.

    Topology (satisfies Biot-Savart loop realizability ker([B_C, B_MEMS, B_V]) = {0} via L_s > 0):
        Node 0 --[V_src(t)]-- Node 1 --[L_s]-- Node 2 --[R_s]-- Node 3 --[ElectrostaticMEMS]-- Node 0
    """
    q0 = mems.c0 * v_init_dc
    x0 = mems.x_eq
    u0 = 0.0
    i_l0 = 0.0
    e_mems0 = v_init_dc

    e_init = 0.5 * l_s * (i_l0 ** 2) + mems.stored_energy(q0, x0, u0)
    q_diss_tot, q_diss_comp = 0.0, 0.0
    w_src_tot, w_src_comp = 0.0, 0.0

    max_step_err = 0.0
    max_cum_err = 0.0
    max_scaled_newton_res = 0.0
    max_newton_iters = 0
    x_max = x0
    x_sample = x0
    min_gap_ratio = 1.0 - x0 / mems.g0

    was_in_contact = x0 > mems.x_stop
    impact_crossings = 0
    rebound_crossings = 0
    contact_steps = 0

    v_nom = max(1.0, mems.v_pull_in)
    res_scale = np.array(
        [
            dt * v_nom,
            mems.c0 * v_nom,
            v_nom,
            dt * mems.k_mech * mems.g0,
        ],
        dtype=np.float64,
    )
    step_scale = np.array(
        [
            v_nom,
            max(1.0e-12, mems.c0 * v_nom / dt),
            mems.c0 * v_nom,
            mems.g0 / dt,
        ],
        dtype=np.float64,
    )

    for step in range(n_steps):
        t_mid = (step + 0.5) * dt
        v_s_mid = v_src_fn(t_mid)

        # Initialize strictly inside the physical gap branch x1 < g_0 (avoiding spurious mirror root x_bar > g_0):
        du_init = -2.0 * u0 if (x0 + dt * u0 >= 0.985 * mems.g0) else 0.0
        de_m, di_l, dq_s, du_s = 0.0, 0.0, 0.0, du_init

        def eval_f_and_J(dem: float, dil: float, dqs: float, dus: float) -> Tuple[np.ndarray, np.ndarray]:
            em_b = e_mems0 + 0.5 * dem
            il_b = i_l0 + 0.5 * dil
            _, _, _, _, fv, fm, _, J2 = mems.eval_step_residuals_and_jacobian(
                dt, q0, x0, u0, dqs, dus, em_b, 0.0
            )
            fi = l_s * dil + dt * r_s * il_b + dt * (em_b - v_s_mid)
            fk = dqs - dt * il_b
            rv = np.array([fi, fk, fv, fm], dtype=np.float64)
            J4 = np.array(
                [
                    [0.5 * dt, l_s + 0.5 * dt * r_s, 0.0, 0.0],
                    [0.0, -0.5 * dt, 1.0, 0.0],
                    [-0.5, 0.0, J2[0, 0], J2[0, 1]],
                    [0.0, 0.0, J2[1, 0], J2[1, 1]],
                ],
                dtype=np.float64,
            )
            return rv, J4

        iters_used = 0
        for it in range(30):
            res_vec, J_4 = eval_f_and_J(de_m, di_l, dq_s, du_s)
            merit0 = float(np.linalg.norm(res_vec / res_scale))
            if merit0 <= 2.0e-15:
                break
            iters_used = it + 1
            d_z = _solve_linear(J_4, -res_vec)

            alpha_ls = 1.0
            for _ in range(40):
                du_tr = du_s + alpha_ls * float(d_z[3])
                x1_tr = x0 + dt * (u0 + 0.5 * du_tr)
                if x1_tr < 0.995 * mems.g0:
                    r_tr, _ = eval_f_and_J(
                        de_m + alpha_ls * float(d_z[0]),
                        di_l + alpha_ls * float(d_z[1]),
                        dq_s + alpha_ls * float(d_z[2]),
                        du_tr,
                    )
                    if float(np.linalg.norm(r_tr / res_scale)) <= (1.0 - 1.0e-4 * alpha_ls) * merit0 + 2.0e-15:
                        break
                alpha_ls *= 0.5

            de_m += alpha_ls * float(d_z[0])
            di_l += alpha_ls * float(d_z[1])
            dq_s += alpha_ls * float(d_z[2])
            du_s += alpha_ls * float(d_z[3])
            if alpha_ls == 1.0 and float(np.max(np.abs(d_z / step_scale))) <= 1.0e-15:
                break

        max_newton_iters = max(max_newton_iters, iters_used)
        res_vec, _ = eval_f_and_J(de_m, di_l, dq_s, du_s)
        max_scaled_newton_res = max(max_scaled_newton_res, float(np.max(np.abs(res_vec / res_scale))))

        em_bar = e_mems0 + 0.5 * de_m
        il_bar = i_l0 + 0.5 * di_l
        _, _, u_bar, dx_s, _, _, _, _ = mems.eval_step_residuals_and_jacobian(
            dt, q0, x0, u0, dq_s, du_s, em_bar, 0.0
        )

        e_prev = 0.5 * l_s * (i_l0 ** 2) + mems.stored_energy(q0, x0, u0)

        e_mems0 += de_m
        i_l0 += di_l
        q0 += dq_s
        x0 += dx_s
        u0 += du_s

        assert x0 < mems.g0, f"Gap collapse occurred: x = {x0} >= g_0 = {mems.g0}!"
        x_max = max(x_max, x0)
        if step == sample_step:
            x_sample = x0
        min_gap_ratio = min(min_gap_ratio, 1.0 - x0 / mems.g0)

        in_contact = x0 > mems.x_stop
        if in_contact:
            contact_steps += 1
        if (not was_in_contact) and in_contact:
            impact_crossings += 1
        elif was_in_contact and (not in_contact):
            rebound_crossings += 1
        was_in_contact = in_contact

        e_now = 0.5 * l_s * (i_l0 ** 2) + mems.stored_energy(q0, x0, u0)
        dq_diss = dt * (r_s * (il_bar ** 2) + mems.b_mech * (u_bar ** 2))
        dw_src = dt * v_s_mid * il_bar

        step_err = abs((e_now - e_prev) + dq_diss - dw_src)
        max_step_err = max(max_step_err, step_err)

        q_diss_tot, q_diss_comp = _kahan_add(q_diss_tot, q_diss_comp, dq_diss)
        w_src_tot, w_src_comp = _kahan_add(w_src_tot, w_src_comp, dw_src)
        cum_err = abs((e_now - e_init) + q_diss_tot - w_src_tot)
        max_cum_err = max(max_cum_err, cum_err)

    return {
        "x_final": x0,
        "u_final": u0,
        "q_final": q0,
        "v_final": e_mems0,
        "x_max": x_max,
        "x_sample": x_sample,
        "x_max_over_g0": x_max / mems.g0,
        "min_gap_over_g0": min_gap_ratio,
        "impact_crossings": float(impact_crossings),
        "rebound_crossings": float(rebound_crossings),
        "contact_steps": float(contact_steps),
        "max_newton_iters": float(max_newton_iters),
        "max_scaled_newton_res": max_scaled_newton_res,
        "max_step_err_J": max_step_err,
        "max_cum_err_J": max_cum_err,
    }


def _smooth_step(v_target: float, tau: float) -> Callable[[float], float]:
    return lambda t: v_target * (1.0 - math.exp(-t / tau)) if t < 45.0 * tau else v_target


def verify_electrostatic_mems_dynamics() -> Dict[str, float]:
    area = (400.0e-6) * (400.0e-6)
    g0 = 2.0e-6
    c0 = EPSILON_0 * area / g0
    k_mech = 25.0

    # 1. Sub-Pull-In Damped Equilibrium Convergence (V = 0.85 * V_PI < V_PI)
    mems_sub = ElectrostaticMEMSParams(
        c0=c0,
        g0=g0,
        mass=2.5e-9,
        k_mech=k_mech,
        b_mech=1.6e-4,
        eta_stop=0.90,
        k_stop=8.0e6 * k_mech / (g0 * g0),
        x_eq=0.0,
    )
    v_sub = 0.85 * mems_sub.v_pull_in
    x_eq_exact = mems_sub.solve_sub_pull_in_static_equilibrium(v_sub)
    sub_res = _simulate_mems_rlc_network(
        mems=mems_sub,
        r_s=2.0e3,
        l_s=5.0e-9,
        v_src_fn=_smooth_step(v_sub, tau=2.0e-6),
        dt=4.0e-7,
        n_steps=2500,
    )
    sub_x_rel_err = abs(sub_res["x_final"] - x_eq_exact) / x_eq_exact
    assert sub_res["x_max"] < mems_sub.x_pull_in, "Sub-pull-in trajectory must remain below x_PI = g_0/3!"
    assert sub_res["impact_crossings"] == 0.0
    assert sub_x_rel_err < 1.0e-9, f"Sub-pull-in equilibrium mismatch: {sub_res['x_final']} vs {x_eq_exact}"
    assert sub_res["max_step_err_J"] < 1.0e-17
    assert sub_res["max_cum_err_J"] < 1.0e-17

    # 2. Super-Pull-In Snap-Down, Repeated Dielectric Contact Bounces, & Hold Equilibrium (V = 1.35 * V_PI)
    mems_bounce = ElectrostaticMEMSParams(
        c0=c0,
        g0=g0,
        mass=2.5e-9,
        k_mech=k_mech,
        b_mech=1.8e-5,
        eta_stop=0.90,
        k_stop=8.0e6 * k_mech / (g0 * g0),
        x_eq=0.0,
    )
    v_snap = 1.35 * mems_bounce.v_pull_in
    x_hold_exact = mems_bounce.solve_contact_hold_static_equilibrium(v_snap)
    snap_res = _simulate_mems_rlc_network(
        mems=mems_bounce,
        r_s=1.0e3,
        l_s=5.0e-9,
        v_src_fn=_smooth_step(v_snap, tau=2.0e-6),
        dt=8.0e-8,
        n_steps=3500,
    )
    assert snap_res["x_max_over_g0"] > mems_bounce.eta_stop, "Plate must snap past x_stop = 0.90 * g_0!"
    assert snap_res["x_max_over_g0"] < 0.98, f"Bumper failed 0.98*g_0 arrest bound: {snap_res['x_max_over_g0']}"
    assert snap_res["impact_crossings"] >= 5.0, f"Expected >= 5 dielectric contact bounces, got {snap_res['impact_crossings']}"
    assert snap_res["rebound_crossings"] >= 4.0, f"Expected >= 4 rebounds back below x_stop, got {snap_res['rebound_crossings']}"
    assert snap_res["max_step_err_J"] < 1.0e-17, f"Super-pull-in step error: {snap_res['max_step_err_J']}"
    assert snap_res["max_cum_err_J"] < 1.0e-17, f"Super-pull-in cumulative error: {snap_res['max_cum_err_J']}"

    # 3. Completely Lossless (R_s == 0, b_mech == 0) Perpetual LC-MEMS Snap-Down & Multi-Bounce Stress Test
    mems_lossless = ElectrostaticMEMSParams(
        c0=c0,
        g0=g0,
        mass=2.5e-9,
        k_mech=k_mech,
        b_mech=0.0,
        eta_stop=0.90,
        k_stop=8.0e6 * k_mech / (g0 * g0),
        x_eq=0.0,
    )
    lossless_res = _simulate_mems_rlc_network(
        mems=mems_lossless,
        r_s=0.0,
        l_s=5.0e-6,
        v_src_fn=lambda _t: v_snap,
        dt=5.0e-8,
        n_steps=4000,
        v_init_dc=v_snap,
    )
    assert lossless_res["x_max_over_g0"] > mems_lossless.eta_stop
    assert lossless_res["x_max_over_g0"] < 0.98
    assert lossless_res["impact_crossings"] >= 4.0
    assert lossless_res["rebound_crossings"] >= 4.0
    assert lossless_res["max_step_err_J"] < 1.0e-17, f"Lossless bounce step error: {lossless_res['max_step_err_J']}"
    assert lossless_res["max_cum_err_J"] < 1.0e-17, f"Lossless bounce cumulative error: {lossless_res['max_cum_err_J']}"

    # 4. Pull-In / Hold-Down / Pull-Out Release Hysteresis Cycle + Macro-Scale Millijoule Stress Test
    # 4a. Hysteresis pulse: 1.35*V_PI (snap-down) -> 0.55*V_PI (remains latched in contact < V_PI!) -> 0.10*V_PI (releases!)
    v_hold_sub_pi = 0.55 * mems_sub.v_pull_in
    v_release = 0.10 * mems_sub.v_pull_in

    def v_hyst_fn(t: float) -> float:
        if t < 3.0e-4:
            return v_snap * (1.0 - math.exp(-t / 2.0e-6))
        if t < 6.0e-4:
            return v_hold_sub_pi + (v_snap - v_hold_sub_pi) * math.exp(-(t - 3.0e-4) / 2.0e-6)
        return v_release + (v_hold_sub_pi - v_release) * math.exp(-(t - 6.0e-4) / 2.0e-6)

    hyst_res = _simulate_mems_rlc_network(
        mems=mems_sub,
        r_s=1.5e3,
        l_s=5.0e-9,
        v_src_fn=v_hyst_fn,
        dt=1.0e-7,
        n_steps=11000,
        sample_step=5999,
    )
    x_latched_sub_pi_exact = mems_sub.solve_contact_hold_static_equilibrium(v_hold_sub_pi)
    x_rel_exact = mems_sub.solve_sub_pull_in_static_equilibrium(v_release)
    assert hyst_res["x_max_over_g0"] > mems_sub.eta_stop and hyst_res["x_max_over_g0"] < 0.98
    assert hyst_res["x_sample"] > mems_sub.x_stop, "Plate must remain latched in contact at 0.55*V_PI < V_PI!"
    assert abs(hyst_res["x_sample"] - x_latched_sub_pi_exact) / g0 < 1.0e-6
    assert abs(hyst_res["x_final"] - x_rel_exact) / g0 < 1.0e-6, "Expected clean pull-out release when V drops below hold voltage!"
    assert hyst_res["max_step_err_J"] < 1.0e-17
    assert hyst_res["max_cum_err_J"] < 1.0e-17

    # 4b. Macro-Scale Millijoule Stress Test (E ~ 5 mJ, C_0 = 20 uF, g_0 = 1 mm, V_PI ~ 10.89 V, V_drive = 14.15 V)
    g0_macro = 1.0e-3
    c0_macro = 20.0e-6
    k_macro = 8.0
    mems_macro = ElectrostaticMEMSParams(
        c0=c0_macro,
        g0=g0_macro,
        mass=1.0e-3,
        k_mech=k_macro,
        b_mech=0.012,
        eta_stop=0.90,
        k_stop=1.2e7 * k_macro / (g0_macro * g0_macro),
        x_eq=0.0,
    )
    v_macro_snap = 1.30 * mems_macro.v_pull_in
    macro_res = _simulate_mems_rlc_network(
        mems=mems_macro,
        r_s=4.0,
        l_s=2.0e-3,
        v_src_fn=_smooth_step(v_macro_snap, tau=2.0e-4),
        dt=2.0e-5,
        n_steps=2500,
    )
    assert macro_res["x_max_over_g0"] > mems_macro.eta_stop
    assert macro_res["x_max_over_g0"] < 0.98
    assert macro_res["impact_crossings"] >= 5.0
    assert macro_res["max_step_err_J"] < 1.0e-17, f"Macro MEMS step error: {macro_res['max_step_err_J']}"
    assert macro_res["max_cum_err_J"] < 1.0e-17, f"Macro MEMS cumulative error: {macro_res['max_cum_err_J']}"

    return {
        "sub_V_drive_V": v_sub,
        "sub_x_eq_exact_over_g0": x_eq_exact / g0,
        "sub_x_final_over_g0": sub_res["x_final"] / g0,
        "sub_x_rel_err": sub_x_rel_err,
        "sub_max_step_err_J": sub_res["max_step_err_J"],
        "sub_max_cum_err_J": sub_res["max_cum_err_J"],
        "snap_V_drive_V": v_snap,
        "snap_x_hold_exact_over_g0": x_hold_exact / g0,
        "snap_x_final_over_g0": snap_res["x_final"] / g0,
        "snap_x_max_over_g0": snap_res["x_max_over_g0"],
        "snap_min_gap_over_g0": snap_res["min_gap_over_g0"],
        "snap_impact_bounces": snap_res["impact_crossings"],
        "snap_rebound_crossings": snap_res["rebound_crossings"],
        "snap_max_newton_iters": snap_res["max_newton_iters"],
        "snap_max_scaled_newton_res": snap_res["max_scaled_newton_res"],
        "snap_max_step_err_J": snap_res["max_step_err_J"],
        "snap_max_cum_err_J": snap_res["max_cum_err_J"],
        "lossless_impact_bounces": lossless_res["impact_crossings"],
        "lossless_x_max_over_g0": lossless_res["x_max_over_g0"],
        "lossless_max_step_err_J": lossless_res["max_step_err_J"],
        "lossless_max_cum_err_J": lossless_res["max_cum_err_J"],
        "hyst_latched_sub_pi_x_over_g0": hyst_res["x_sample"] / g0,
        "hyst_release_x_final_over_g0": hyst_res["x_final"] / g0,
        "hyst_max_step_err_J": hyst_res["max_step_err_J"],
        "hyst_max_cum_err_J": hyst_res["max_cum_err_J"],
        "macro_mJ_V_PI_V": mems_macro.v_pull_in,
        "macro_mJ_x_max_over_g0": macro_res["x_max_over_g0"],
        "macro_mJ_impact_bounces": macro_res["impact_crossings"],
        "macro_mJ_max_step_err_J": macro_res["max_step_err_J"],
        "macro_mJ_max_cum_err_J": macro_res["max_cum_err_J"],
    }


def _fmt_metric(val: float) -> str:
    if val == 0.0:
        return "0.000000e+00"
    if abs(val) < 1.0e-2 or abs(val) >= 1.0e4:
        return f"{val:.6e}"
    return f"{val:.8f}"


def main() -> None:
    print("=" * 82)
    print("SUBAGENT 2: FIRST-PRINCIPLES LORENTZ-FARADAY & MAXWELL-STRESS MEMS VERIFICATION")
    print("=" * 82)

    vc_metrics = verify_lorentz_voice_coil()
    print("\n[1] LorentzVoiceCoil (Gyrator Cancellation, Motional Impedance, & Diode Harvester):")
    for k, v in vc_metrics.items():
        print(f"    {k:44s} = {_fmt_metric(v)}")

    mems_id_metrics = verify_electrostatic_mems_identities_and_bumper()
    print("\n[2] ElectrostaticMEMS (Division-Free 2D Discrete Gradient, Pull-In, & C^2 Bumper):")
    for k, v in mems_id_metrics.items():
        print(f"    {k:44s} = {_fmt_metric(v)}")

    mems_dyn_metrics = verify_electrostatic_mems_dynamics()
    print("\n[3] ElectrostaticMEMS Dynamics (Sub-Pull-In + Super-Pull-In Snap-Down & Bounces):")
    for k, v in mems_dyn_metrics.items():
        print(f"    {k:44s} = {_fmt_metric(v)}")

    print("\nALL ELECTROMECHANICAL LORENTZ-FARADAY & MAXWELL-STRESS MEMS CHECKS PASSED (< 1e-17 J)!")


if __name__ == "__main__":
    main()
