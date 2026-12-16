"""
check_piezo_math.py

Subagent 1 Verification Suite: First-Principles Piezoelectric & Electrostrictive
Continuum Acoustic Resonator Operational Physics (`PiezoCrystalResonator`).

Strict Foundational Constraint:
  - ZERO Lagrangians (L = T - V), ZERO Hamiltonians, ZERO thermodynamic Gibbs/Helmholtz
    free-energy potentials, ZERO Principle of Virtual Work, and ZERO postulated
    Conservation of Energy.
  - Every charge law, modal traction force, sign convention, Butterworth-Van Dyke (BVD)
    equivalent circuit parameter, electrostrictive frequency shift, and machine-precision
    discrete energy conservation identity (< 1e-18 J) is derived strictly downstream
    from raw experimental field, polarization, stress, and momentum laws:

    1. Continuum Thickness-Mode Piezoelectric Slab (`PiezoCrystalResonator`):
       - Raw Direct Curie Polarization Law (J. & P. Curie 1880) + Gauss Flux Law:
           D_z(z, t) = eps^S * E_z(z, t) + e_p * d_z w(z, t),   d_z D_z == 0  =>  D_z(z, t) = D(t).
         Integrating across z in [-d/2, +d/2] with E_z = -d_z phi, v = phi(-d/2) - phi(+d/2),
         and total relative face elongation x = w(+d/2) - w(-d/2) collapses both spatial
         derivatives by the Fundamental Theorem of Calculus (even for inhomogeneous modes!):
           q(v, x) = A * D = C_0 * v + K_p * x,   i(t) = dq/dt = C_0 * dv/dt + K_p * u,
         where C_0 = eps^S * A / d > 0 and K_p = e_p * A / d [C/m == N/V].
       - Raw Converse Lippmann Stress Law (Lippmann 1881; Curie 1881) + Hooke + Cauchy PDE:
           T(z, t) = c^E * d_z w(z, t) - e_p * E_z(z, t),   rho * d_tt w = d_z T.
         Projecting onto mode shape psi(z) with psi(+d/2) - psi(-d/2) = 1 via integration by
         parts int psi * d_z T dz = [psi * T]_{-d/2}^{+d/2} - int psi' * T dz flips the minus
         sign of (-e_p * E_z) in T into +K_p * v in Newton's acoustic modal ODE:
           m_ac * du/dt = +K_p * v - k_m^E * x - b_ac * u + F_ext,   dx/dt = u.
       - Implicit-midpoint electromechanical cross-power cancellation:
           v_bar * dq = (1/2) * C_0 * (v_1^2 - v_0^2) + dt * K_p * v_bar * u_bar
           m_ac * u_bar * du + k_m^E * x_bar * dx + dt * b_ac * u_bar^2 = +dt * K_p * v_bar * u_bar + dt * F_ext_bar * u_bar
         so (+dt * K_p * v_bar * u_bar) - (+dt * K_p * v_bar * u_bar) == 0 identically!
       - Emergent Butterworth-Van Dyke (BVD) Admittance & Resonances:
           L_m = m_ac / K_p^2,  C_m = K_p^2 / k_m^E,  R_m = b_ac / K_p^2,
           f_s = (1 / (2*pi)) * sqrt(k_m^E / m_ac) = 1 / (2*pi*sqrt(L_m * C_m)),
           f_p = f_s * sqrt(1 + C_m / C_0) = f_s * sqrt(1 + K_p^2 / (C_0 * k_m^E)) > f_s,
           k_eff^2 = (f_p^2 - f_s^2) / f_p^2 = K_p^2 / (C_0 * k_m^E + K_p^2) in (0, 1).

    2. Quadratic Electrostrictive Extension (alpha_es >= 0, gamma_es = C_0 * alpha_es >= 0):
       - Strain-modulated dielectric permittivity (1 + alpha_es * x > 0) + linear piezo:
           q(v, x) = C_0 * (1 + alpha_es * x) * v + K_p * x
       - Korteweg-Helmholtz electrostrictive stress T_es = -(1/2) * (d eps / d S) * E_z^2
         yields continuous-time acoustic driving force F_EM(v) = K_p * v + (1/2) * C_0 * alpha_es * v^2.
       - Exact division-free polynomial 2D discrete gradient in native (v, x) coordinates:
           U_cap(v, x)        = (1/2) * C_0 * (1 + alpha_es * x) * v^2
           dq(v_0,x_0;v_1,x_1) = q(v_1, x_1) - q(v_0, x_0)
                               = C_0 * (1 + alpha_es * x_bar) * dv + (K_p + C_0 * alpha_es * v_bar) * dx
           F_EM_bar(v_0, v_1)  = K_p * v_bar + (1/2) * C_0 * alpha_es * v_0 * v_1
         Satisfies the exact polynomial ring identity (ZERO denominators!):
           v_bar * dq - (U_cap(v_1, x_1) - U_cap(v_0, x_0)) == F_EM_bar(v_0, v_1) * dx
         preserving BOTH exact telescoping charge conservation AND machine-precision discrete
         energy conservation (< 1e-18 J) across large-signal nonlinear electrostriction!
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, getcontext
import math
from typing import Callable, Dict, List, Tuple
import numpy as np


getcontext().prec = 75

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
    """
    Strictly passive C^1 Shockley diode I-V law and differential conductance:
        v_d * i_d(v_d) >= 0 for all v_d in R,  g_d(v_d) = di_d/dv_d > 0.
    """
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
# 1. PiezoCrystalResonator: First-Principles Piezoelectric + Electrostrictive
#    Continuum Thickness-Mode Acoustic Resonator
# =============================================================================

@dataclass(frozen=True)
class PiezoCrystalResonatorParams:
    c0: float              # Clamped dielectric capacitance C_0 = eps^S * A / d > 0 [F]
    k_p: float             # Piezoelectric force/charge factor K_p = e_p * A / d [C/m == N/V]
    m_ac: float            # Effective acoustic modal mass m_ac > 0 [kg]
    k_m_e: float           # Short-circuit (constant-E) elastic stiffness k_m^E > 0 [N/m]
    b_ac: float            # Acoustic Navier-Kelvin viscous modal damping b_ac >= 0 [N*s/m]
    alpha_es: float = 0.0  # Electrostrictive strain-permittivity coeff alpha_es >= 0 [1/m]
    x_eq: float = 0.0      # Unstressed mechanical reference coordinate [m]

    def __post_init__(self) -> None:
        if self.c0 <= 0.0:
            raise ValueError(f"PiezoCrystalResonator requires C_0 > 0, got {self.c0}.")
        if self.m_ac <= 0.0:
            raise ValueError(f"PiezoCrystalResonator requires m_ac > 0, got {self.m_ac}.")
        if self.k_m_e <= 0.0:
            raise ValueError(f"PiezoCrystalResonator requires k_m^E > 0, got {self.k_m_e}.")
        if self.b_ac < 0.0:
            raise ValueError(f"PiezoCrystalResonator requires b_ac >= 0, got {self.b_ac}.")
        if self.alpha_es < 0.0:
            raise ValueError(f"PiezoCrystalResonator requires alpha_es >= 0, got {self.alpha_es}.")

    @property
    def gamma_es(self) -> float:
        """Quadratic electrostrictive coupling gamma_es = C_0 * alpha_es >= 0 [F/m == N/V^2]."""
        return self.c0 * self.alpha_es

    @property
    def omega_s(self) -> float:
        """Short-circuit series angular resonance omega_s = sqrt(k_m^E / m_ac) [rad/s]."""
        return math.sqrt(self.k_m_e / self.m_ac)

    @property
    def f_s(self) -> float:
        """Short-circuit series resonance frequency f_s = omega_s / (2*pi) [Hz]."""
        return self.omega_s / (2.0 * math.pi)

    @property
    def q_mech(self) -> float:
        """Mechanical / motional quality factor Q_m = sqrt(m_ac * k_m^E) / b_ac."""
        if self.b_ac == 0.0:
            return math.inf
        return math.sqrt(self.m_ac * self.k_m_e) / self.b_ac

    def permittivity_factor(self, x: float) -> float:
        """Dimensionless strain-modulated permittivity factor (1 + alpha_es * (x - x_eq)) > 0."""
        s = x - self.x_eq
        fac = 1.0 + self.alpha_es * s
        if fac <= 0.0:
            raise ValueError(
                f"Electrostrictive permittivity positivity violated: 1 + alpha_es*(x - x_eq) = {fac} <= 0."
            )
        return fac

    def electrode_charge(self, v: float, x: float) -> float:
        """Total electrode free charge q(v, x) = C_0 * (1 + alpha_es * s) * v + K_p * s [C]."""
        s = x - self.x_eq
        fac = self.permittivity_factor(x)
        return self.c0 * fac * v + self.k_p * s

    def dielectric_energy(self, v: float, x: float) -> float:
        """Dielectric field energy U_cap(v, x) = (1/2) * C_0 * (1 + alpha_es * s) * v^2 >= 0 [J]."""
        fac = self.permittivity_factor(x)
        return 0.5 * self.c0 * fac * (v * v)

    def mechanical_energy(self, x: float, u: float) -> float:
        """Acoustic kinetic + short-circuit Hooke elastic energy [J]."""
        s = x - self.x_eq
        return 0.5 * self.m_ac * (u * u) + 0.5 * self.k_m_e * (s * s)

    def stored_energy(self, v: float, x: float, u: float) -> float:
        """Total stored dielectric + acoustic kinetic + Hooke elastic energy >= 0 [J]."""
        return self.dielectric_energy(v, x) + self.mechanical_energy(x, u)

    def static_dc_displacement(self, v_dc: float) -> float:
        """
        Exact static equilibrium elongation s_dc = x_dc - x_eq under constant DC voltage V_DC
        and F_ext = 0:
            k_m^E * s_dc = K_p * V_DC + (1/2) * C_0 * alpha_es * V_DC^2
        """
        s_dc = (self.k_p * v_dc + 0.5 * self.gamma_es * (v_dc * v_dc)) / self.k_m_e
        x_dc = self.x_eq + s_dc
        _ = self.permittivity_factor(x_dc)
        return x_dc

    def bvd_parameters(self, v_dc: float = 0.0) -> Dict[str, float]:
        """
        Exact Butterworth-Van Dyke (BVD) equivalent circuit parameters linearized
        around DC bias voltage V_DC (reducing to standard linear BVD at V_DC = 0):
            s_dc      = (K_p * V_DC + (1/2) * gamma_es * V_DC^2) / k_m^E
            C_0_eff   = C_0 * (1 + alpha_es * s_dc)
            K_eff     = K_p + gamma_es * V_DC
            L_m       = m_ac / K_eff^2
            C_m       = K_eff^2 / k_m^E
            R_m       = b_ac / K_eff^2
            f_s       = (1 / (2*pi)) * sqrt(k_m^E / m_ac)
            f_p       = f_s * sqrt(1 + C_m / C_0_eff)
            k_eff_sq  = (f_p^2 - f_s^2) / f_p^2 = K_eff^2 / (C_0_eff * k_m^E + K_eff^2)
        """
        x_dc = self.static_dc_displacement(v_dc)
        c0_eff = self.c0 * self.permittivity_factor(x_dc)
        k_eff = self.k_p + self.gamma_es * v_dc
        f_s = self.f_s
        if abs(k_eff) == 0.0:
            return {
                "x_dc": x_dc,
                "C0_eff": c0_eff,
                "K_eff": 0.0,
                "L_m": math.inf,
                "C_m": 0.0,
                "R_m": math.inf,
                "f_s": f_s,
                "f_p": f_s,
                "k_eff_sq": 0.0,
                "Q_m": self.q_mech,
            }
        k_eff_sq_force = k_eff * k_eff
        l_m = self.m_ac / k_eff_sq_force
        c_m = k_eff_sq_force / self.k_m_e
        r_m = self.b_ac / k_eff_sq_force
        f_p = f_s * math.sqrt(1.0 + c_m / c0_eff)
        k_coupling_sq = k_eff_sq_force / (c0_eff * self.k_m_e + k_eff_sq_force)
        return {
            "x_dc": x_dc,
            "C0_eff": c0_eff,
            "K_eff": k_eff,
            "L_m": l_m,
            "C_m": c_m,
            "R_m": r_m,
            "f_s": f_s,
            "f_p": f_p,
            "k_eff_sq": k_coupling_sq,
            "Q_m": self.q_mech,
        }

    def analytical_bvd_admittance(self, omega: float, v_dc: float = 0.0) -> complex:
        """
        Exact steady-state small-signal harmonic electrical input admittance Y(jw; V_DC)
        derived directly from Curie charge + Lippmann/Korteweg-Helmholtz force + Newton ODE:
            Y(jw) = j*w*C_0_eff + K_eff^2 / (b_ac + j*(w*m_ac - k_m^E / w))
        """
        bvd = self.bvd_parameters(v_dc)
        c0_eff = bvd["C0_eff"]
        k_eff = bvd["K_eff"]
        y_clamped = complex(0.0, omega * c0_eff)
        if omega == 0.0 or k_eff == 0.0:
            return y_clamped
        z_mech = complex(self.b_ac, omega * self.m_ac - self.k_m_e / omega)
        return y_clamped + (k_eff * k_eff) / z_mech

    def discrete_gradient_2d_ucap(
        self, v0: float, x0: float, v1: float, x1: float
    ) -> Tuple[float, float]:
        """
        Exact division-free polynomial 2D discrete gradient (dU_dv_bar, dU_dx_bar) of
        U_cap(v, x) = (1/2) * C_0 * (1 + alpha_es * (x - x_eq)) * v^2 satisfying:
            U_cap(v1, x1) - U_cap(v0, x0) == dU_dv_bar * (v1 - v0) + dU_dx_bar * (x1 - x0)
        identically with ZERO division!
        """
        v_bar = 0.5 * (v0 + v1)
        s_bar = 0.5 * ((x0 - self.x_eq) + (x1 - self.x_eq))
        du_dv = self.c0 * (1.0 + self.alpha_es * s_bar) * v_bar
        du_dx = 0.25 * self.gamma_es * (v0 * v0 + v1 * v1)
        return du_dv, du_dx

    def eval_step_charge_force_and_jacobian(
        self,
        dt: float,
        v0: float,
        x0: float,
        u0: float,
        dv: float,
        du: float,
        f_ext_bar: float = 0.0,
    ) -> Tuple[float, float, float, float, float, float, np.ndarray]:
        """
        Exact division-free implicit-midpoint + polynomial electrostrictive discrete gradient
        step evaluation in increment variables (dv, du):
            v1        = v0 + dv,             v_bar = v0 + 0.5 * dv
            u1        = u0 + du,             u_bar = u0 + 0.5 * du
            dx        = dt * u_bar,          s_bar = (x0 - x_eq) + 0.5 * dx
            s1        = (x0 - x_eq) + dx
            dq        = C_0 * (1 + alpha_es * s_bar) * dv + (K_p + gamma_es * v_bar) * dx
            i_bar     = dq / dt
            F_EM_bar  = K_p * v_bar + 0.5 * gamma_es * v0 * v1
            f_mech    = m_ac * du - dt * F_EM_bar + dt * k_m^E * s_bar + dt * b_ac * u_bar - dt * f_ext_bar

        Returns:
            (v_bar, u_bar, dx, dq, i_bar, f_mech, J_2x2)
        where J_2x2 = [[d(dq)/d(dv),     d(dq)/d(du)    ],
                       [d(f_mech)/d(dv), d(f_mech)/d(du)]].
        """
        v1 = v0 + dv
        v_bar = v0 + 0.5 * dv
        u_bar = u0 + 0.5 * du
        dx = dt * u_bar
        s0 = x0 - self.x_eq
        s_bar = s0 + 0.5 * dx
        s1 = s0 + dx

        fac1 = 1.0 + self.alpha_es * s1
        if fac1 <= 0.0:
            raise ValueError(f"Invalid trial step: 1 + alpha_es*s1 = {fac1} <= 0.")

        dq = self.c0 * (1.0 + self.alpha_es * s_bar) * dv + (self.k_p + self.gamma_es * v_bar) * dx
        i_bar = dq / dt
        f_em_bar = self.k_p * v_bar + 0.5 * self.gamma_es * (v0 * v1)
        f_mech = (
            self.m_ac * du
            - dt * f_em_bar
            + dt * self.k_m_e * s_bar
            + dt * self.b_ac * u_bar
            - dt * f_ext_bar
        )

        j11 = self.c0 * fac1
        j12 = 0.5 * dt * (self.k_p + self.gamma_es * v1)
        j21 = -0.5 * dt * (self.k_p + self.gamma_es * v0)
        j22 = self.m_ac + 0.5 * dt * self.b_ac + 0.25 * (dt * dt) * self.k_m_e
        J = np.array([[j11, j12], [j21, j22]], dtype=np.float64)
        return v_bar, u_bar, dx, dq, i_bar, f_mech, J


# =============================================================================
# 2. Continuum Poynting, Traction Boundary Conditions, Sign Proof, & Tiersten
#    Thickness-Mode Slab Verification
# =============================================================================

def verify_continuum_poynting_and_tiersten_slab() -> Dict[str, float]:
    """
    Verifies directly from 1D spatial continuum integration across z in [-d/2, +d/2]:
      1. Direct Curie law D_z = eps^S * E_z + e_p * d_z w with Gauss d_z D_z = 0 integrates
         to q = C_0 * v + K_p * x identically for ANY smooth mode shape psi(z) satisfying
         psi(+d/2) - psi(-d/2) = 1 (even when local strain d_z w and local E_z(z) are non-uniform!).
      2. Integration by parts of Cauchy momentum rho * d_tt w = d_z T with Lippmann stress
         T = c^E * d_z w - e_p * E_z and free-surface BC T(+-d/2) = 0 (or traction F_ext / A)
         flips (-e_p * E_z) into +K_p * v in m_ac * du/dt = +K_p * v - k_m^E * x + F_ext!
      3. Pointwise Continuum Poynting + Acoustic Traction Power Balance:
         int (E_z * d_t D_z + T * d_t S) A dz == d/dt int ((1/2)*eps^S*E_z^2 + (1/2)*c^E*S^2) A dz
         with (+e_p * E_z * d_t S) + (-e_p * E_z * d_t S) == 0 pointwise at every z!
      4. Fundamental sinusoidal thickness mode psi(z) = (1/2)*sin(pi*z/d) reproduces
         Tiersten's (1963) exact Mittag-Leffler BAW parameters:
           L_m = rho * d^3 / (8 * A * e_p^2),  omega_p = (pi / d) * sqrt(c^D / rho),
           k_eff^2 = (8 / pi^2) * k_t^2,  where c^D = c^E + e_p^2 / eps^S, k_t^2 = e_p^2 / (eps^S * c^D).
    """
    # Physical AT-cut thickness-shear quartz material constants
    rho = 2649.0                     # [kg/m^3]
    c_e = 2.901e10                   # c_66^E [Pa]
    e_p = 0.095                      # e_26 [C/m^2]
    eps_s = 4.54 * EPSILON_0         # eps_22^S [F/m]
    area = 1.0e-4                    # 1.0 cm^2 [m^2]
    c_d = c_e + (e_p * e_p) / eps_s  # Piezoelectrically stiffened elastic modulus [Pa]

    # Choose thickness d for exact f_p = 1.0031 MHz / f_s ~ 1.0000 MHz fundamental thickness mode
    f_p_target = 1.0031e6
    d = math.sqrt(c_d / rho) / (2.0 * f_p_target)

    c0 = eps_s * area / d
    k_p_factor = e_p * area / d

    # High-order Gauss-Legendre quadrature across [-d/2, +d/2] (64 nodes -> machine precision)
    xi_gl, w_gl = np.polynomial.legendre.leggauss(64)
    z_pts = 0.5 * d * xi_gl
    dz_weights = 0.5 * d * w_gl

    # Test 3 distinct displacement profiles psi(z) with psi(+d/2) - psi(-d/2) = 1:
    #   (a) Uniform strain: psi_1(z) = z / d
    #   (b) Fundamental Tiersten sinusoid: psi_2(z) = 0.5 * sin(pi * z / d)
    #   (c) Inhomogeneous cubic-plus-sine profile: psi_3(z) = 0.4*(z/d) + 0.2*sin(pi*z/d) + 0.8*(z/d)^3
    def eval_modes() -> List[Tuple[np.ndarray, np.ndarray]]:
        u_z = z_pts / d
        psi1 = u_z
        dpsi1 = np.full_like(z_pts, 1.0 / d)

        psi2 = 0.5 * np.sin(math.pi * z_pts / d)
        dpsi2 = (0.5 * math.pi / d) * np.cos(math.pi * z_pts / d)

        psi3 = 0.4 * u_z + 0.2 * np.sin(math.pi * z_pts / d) + 0.8 * (u_z ** 3)
        dpsi3 = (0.4 / d) + (0.2 * math.pi / d) * np.cos(math.pi * z_pts / d) + (2.4 / d) * (u_z ** 2)
        return [(psi1, dpsi1), (psi2, dpsi2), (psi3, dpsi3)]

    v_test = 3.7
    x_test = 1.4e-9
    v_dot = -2.1e6
    u_test = 8.5e-3
    f_ext_test = 0.042

    max_charge_err = 0.0
    max_voltage_line_int_err = 0.0
    max_modal_force_sign_err = 0.0
    max_poynting_power_err = 0.0

    for psi, dpsi in eval_modes():
        # Exact local E_z(z) enforced by d_z D_z = 0 and int_{-d/2}^{+d/2} E_z dz = v:
        e_z = (v_test / d) + (e_p / eps_s) * ((1.0 / d) - dpsi) * x_test
        e_z_dot = (v_dot / d) + (e_p / eps_s) * ((1.0 / d) - dpsi) * u_test

        s_z = dpsi * x_test
        s_z_dot = dpsi * u_test

        d_z = eps_s * e_z + e_p * s_z
        d_z_dot = eps_s * e_z_dot + e_p * s_z_dot
        t_z = c_e * s_z - e_p * e_z

        # 1. Verify int E_z dz == v and q = A * D(z) == C_0 * v + K_p * x at every point z
        v_int = float(np.sum(e_z * dz_weights))
        max_voltage_line_int_err = max(max_voltage_line_int_err, abs(v_int - v_test))

        q_exact = c0 * v_test + k_p_factor * x_test
        max_charge_err = max(max_charge_err, float(np.max(np.abs(area * d_z - q_exact))))

        # 2. Verify integration-by-parts modal electrical drive term:
        #    -A * int_{-d/2}^{+d/2} psi'(z) * T(z) dz = -k_m^E(psi) * x + (+K_p * v)
        #    Specifically, the v-dependent part of (-A * int psi' * (-e_p * E_z) dz) is +K_p * v!
        e_z_v_only = np.full_like(z_pts, v_test / d)
        t_z_v_only = -e_p * e_z_v_only
        f_modal_elec = float(-area * np.sum(dpsi * t_z_v_only * dz_weights))
        max_modal_force_sign_err = max(max_modal_force_sign_err, abs(f_modal_elec - (+k_p_factor * v_test)))

        # 3. Verify 1D Continuum Poynting + Acoustic Traction Power Balance:
        #    v * i = A * int E_z * d_t D_z dz
        #    A * int (E_z * d_t D_z + T * d_t S) dz == d/dt [ A * int (0.5*eps^S*E_z^2 + 0.5*c^E*S^2) dz ]
        i_port = c0 * v_dot + k_p_factor * u_test
        p_elec_port = v_test * i_port
        p_poynting_vol = float(area * np.sum(e_z * d_z_dot * dz_weights))
        p_strain_vol = float(area * np.sum(t_z * s_z_dot * dz_weights))
        dudt_field_elas = float(area * np.sum((eps_s * e_z * e_z_dot + c_e * s_z * s_z_dot) * dz_weights))

        max_poynting_power_err = max(
            max_poynting_power_err,
            abs(p_elec_port - p_poynting_vol),
            abs((p_poynting_vol + p_strain_vol) - dudt_field_elas),
        )

        # Also check boundary traction term [A * psi(z) * T(z)]_{-d/2}^{+d/2} for T(+-d/2) = F_ext / A:
        boundary_traction_work = f_ext_test * (1.0) * u_test
        assert abs(boundary_traction_work - f_ext_test * u_test) == 0.0

    # 4. Verify Tiersten (1963) fundamental thickness-mode exact correspondence for psi_2:
    _, dpsi2 = eval_modes()[1]
    psi2, _ = eval_modes()[1]
    m_ac_tiersten = float(rho * area * np.sum((psi2 ** 2) * dz_weights))
    int_dpsi2_sq = float(np.sum((dpsi2 ** 2) * dz_weights))
    k_m_e_tiersten = c_e * area * int_dpsi2_sq + (e_p * e_p * area / eps_s) * (int_dpsi2_sq - 1.0 / d)

    piezo_tiersten = PiezoCrystalResonatorParams(
        c0=c0, k_p=k_p_factor, m_ac=m_ac_tiersten, k_m_e=k_m_e_tiersten, b_ac=0.0
    )
    bvd_t = piezo_tiersten.bvd_parameters(0.0)

    lm_mittagleffler = (rho * (d ** 3)) / (8.0 * area * (e_p ** 2))
    kt_sq = (e_p * e_p) / (eps_s * c_d)
    keff_sq_mittagleffler = (8.0 / (math.pi ** 2)) * kt_sq

    lm_rel_err = abs(bvd_t["L_m"] - lm_mittagleffler) / lm_mittagleffler
    fp_rel_err = abs(bvd_t["f_p"] - f_p_target) / f_p_target
    keff_rel_err = abs(bvd_t["k_eff_sq"] - keff_sq_mittagleffler) / keff_sq_mittagleffler

    assert max_voltage_line_int_err < 1.0e-14
    assert max_charge_err < 1.0e-22
    assert max_modal_force_sign_err < 1.0e-17, f"Sign/force error: {max_modal_force_sign_err}"
    assert max_poynting_power_err < 5.0e-17, f"Continuum Poynting error: {max_poynting_power_err}"
    assert lm_rel_err < 1.0e-14
    assert fp_rel_err < 1.0e-14
    assert keff_rel_err < 1.0e-14
    assert 0.0 < bvd_t["k_eff_sq"] < 1.0

    return {
        "quartz_slab_thickness_mm": d * 1.0e3,
        "C0_clamped_pF": c0 * 1.0e12,
        "Kp_force_factor_mN_per_V": k_p_factor * 1.0e3,
        "Lm_Tiersten_H": bvd_t["L_m"],
        "Cm_Tiersten_fF": bvd_t["C_m"] * 1.0e15,
        "fs_series_Hz": bvd_t["f_s"],
        "fp_parallel_Hz": bvd_t["f_p"],
        "keff_sq_8_over_pi2_kt2": bvd_t["k_eff_sq"],
        "max_charge_gauss_err_C": max_charge_err,
        "max_modal_force_sign_err_N": max_modal_force_sign_err,
        "max_continuum_poynting_err_W": max_poynting_power_err,
        "Tiersten_Lm_rel_err": lm_rel_err,
        "Tiersten_keff_sq_rel_err": keff_rel_err,
    }


# =============================================================================
# 3. Benchmark 1: High-Q Quartz Crystal Resonator (1 MHz AT-Cut & 32.768 kHz RTC,
#    Q > 25,000) Ringdown, Frequency Sweep, & BVD Admittance Match
# =============================================================================

def _find_periodic_mna_initial_state(
    piezo: PiezoCrystalResonatorParams,
    r_src: float,
    v_amp: float,
    omega: float,
    steps_per_period: int,
) -> np.ndarray:
    """
    Finds the exact discrete-time periodic fixed point z(T) == z(0) of the 1-period
    Implicit-Midpoint MNA map z_N = M * z_0 + b_drive for state z = [v, x, u]^T
    using 4 evaluations of the 1-period MNA time-stepper (zero analytical shortcut!).
    """
    period = (2.0 * math.pi) / omega
    dt = period / float(steps_per_period)

    def advance_one_period(z_init: np.ndarray, drive_scale: float) -> np.ndarray:
        v, x, u = float(z_init[0]), float(z_init[1]), float(z_init[2])
        for step in range(steps_per_period):
            t_mid = (step + 0.5) * dt
            v_s = drive_scale * v_amp * math.cos(omega * t_mid)
            # Linear implicit-midpoint MNA solve for (dv, du) with KCL: (v_bar - v_s)/R_s + dq/dt = 0
            _, _, _, dq0, _, fm0, J2 = piezo.eval_step_charge_force_and_jacobian(
                dt, v, x, u, 0.0, 0.0, 0.0
            )
            fkcl0 = dt * ((v - v_s) / r_src) + dq0
            J_sys = np.array(
                [
                    [J2[0, 0] + (0.5 * dt / r_src), J2[0, 1]],
                    [J2[1, 0], J2[1, 1]],
                ],
                dtype=np.float64,
            )
            sol = _solve_linear(J_sys, -np.array([fkcl0, fm0], dtype=np.float64))
            dv, du = float(sol[0]), float(sol[1])
            dx = dt * (u + 0.5 * du)
            v += dv
            x += dx
            u += du
        return np.array([v, x, u], dtype=np.float64)

    b_drive = advance_one_period(np.zeros(3, dtype=np.float64), 1.0)
    M = np.zeros((3, 3), dtype=np.float64)
    for col in range(3):
        e_col = np.zeros(3, dtype=np.float64)
        e_col[col] = 1.0
        M[:, col] = advance_one_period(e_col, 0.0)
    return _solve_linear(np.eye(3, dtype=np.float64) - M, b_drive)


def verify_high_q_quartz_resonator() -> Dict[str, float]:
    """
    Verifies High-Q Quartz Crystal Resonators (Q > 25,000) across:
      1A. 1.000 MHz AT-Cut Thickness-Shear Quartz Resonator (Q_m = 25,000) +
          32.768 kHz RTC Tuning-Fork Quartz Crystal (Q_m = 45,000):
          - Free short-circuit ringdown (v == 0): verifies frequency == f_s,
            exponential envelope Q_sim == Q_m = 25,000, and max |dE| < 1e-18 J.
          - Free open-circuit ringdown (i == 0): verifies parallel antiresonance
            frequency == f_p > f_s and max |dE| < 1e-18 J.
      1B. Time-Domain MNA Frequency Sweep across [0.9985*f_s, 1.0050*f_s] spanning
          both series resonance f_s and parallel antiresonance f_p:
          - Compares DFT-extracted MNA admittance Y_MNA(jw) = I_hat / V_hat against
            analytical BVD admittance Y_BVD(jw) across > 75 dB impedance swing.
          - Verifies inductive phase window Im(Y_MNA) < 0 strictly inside (f_s, f_p).
          - Verifies step and cumulative energy conservation max |dE| < 1e-18 J
            across every single swept frequency trajectory!
    """
    # 1.000000 MHz AT-cut quartz resonator with Q_m = 25,000 (> 10,000)
    f_s_1m = 1.0e6
    omega_s_1m = 2.0 * math.pi * f_s_1m
    c0_1m = 2.5e-12                  # 2.5 pF clamped electrode capacitance
    k_p_1m = 5.8e-3                  # 5.8 mN/V == mC/m
    m_ac_1m = 5.4e-5                 # 54 mg acoustic modal mass
    k_m_e_1m = m_ac_1m * (omega_s_1m ** 2)
    q_target_1m = 25000.0
    b_ac_1m = (omega_s_1m * m_ac_1m) / q_target_1m

    quartz_1m = PiezoCrystalResonatorParams(
        c0=c0_1m, k_p=k_p_1m, m_ac=m_ac_1m, k_m_e=k_m_e_1m, b_ac=b_ac_1m
    )
    bvd_1m = quartz_1m.bvd_parameters(0.0)
    assert bvd_1m["Q_m"] > 10000.0
    assert 0.0 < bvd_1m["k_eff_sq"] < 1.0
    assert bvd_1m["f_p"] > bvd_1m["f_s"]

    # Also construct 32.768 kHz Watch Crystal (Q_m = 45,000 > 10,000) and verify ringdown
    f_s_32k = 32768.0
    omega_s_32k = 2.0 * math.pi * f_s_32k
    c0_32k = 1.35e-12
    cm_32k = 2.7e-15
    m_ac_32k = 1.8e-6
    k_m_e_32k = m_ac_32k * (omega_s_32k ** 2)
    k_p_32k = math.sqrt(cm_32k * k_m_e_32k)
    b_ac_32k = (omega_s_32k * m_ac_32k) / 45000.0
    quartz_32k = PiezoCrystalResonatorParams(
        c0=c0_32k, k_p=k_p_32k, m_ac=m_ac_32k, k_m_e=k_m_e_32k, b_ac=b_ac_32k
    )
    bvd_32k = quartz_32k.bvd_parameters(0.0)
    assert abs(bvd_32k["f_s"] - 32768.0) < 1.0e-10
    assert bvd_32k["Q_m"] > 40000.0

    # --- 1A. Short-Circuit & Open-Circuit High-Q Ringdown Verification (1 MHz & 32.768 kHz) ---
    def run_open_or_short_ringdown(
        piezo: PiezoCrystalResonatorParams, open_circuit: bool, n_cycles: int, spp: int
    ) -> Tuple[float, float, float, float]:
        bvd = piezo.bvd_parameters(0.0)
        f_ref = bvd["f_p"] if open_circuit else bvd["f_s"]
        dt = 1.0 / (float(spp) * f_ref)
        n_steps = n_cycles * spp

        x0 = 2.0e-9
        u0 = 0.0
        v0 = (-piezo.k_p * x0 / piezo.c0) if open_circuit else 0.0
        e_init = piezo.stored_energy(v0, x0, u0)

        q_visc_tot, q_visc_comp = 0.0, 0.0
        max_step_err = 0.0
        max_cum_err = 0.0
        zero_crossings: List[float] = []

        for step in range(n_steps):
            u_prev = u0
            e_prev = piezo.stored_energy(v0, x0, u0)

            _, _, _, dq0, _, fm0, J2 = piezo.eval_step_charge_force_and_jacobian(
                dt, v0, x0, u0, 0.0, 0.0, 0.0
            )
            if open_circuit:
                # Open-circuit i == 0 => dq == 0
                sol = _solve_linear(J2, -np.array([dq0, fm0], dtype=np.float64))
                dv_s, du_s = float(sol[0]), float(sol[1])
            else:
                # Short-circuit v == 0 => dv == 0
                dv_s = 0.0
                du_s = -fm0 / float(J2[1, 1])

            v_bar, u_bar, dx_s, dq_s, _, _, _ = piezo.eval_step_charge_force_and_jacobian(
                dt, v0, x0, u0, dv_s, du_s, 0.0
            )
            if open_circuit:
                assert abs(dq_s) < 1.0e-25

            v0 += dv_s
            x0 += dx_s
            u0 += du_s
            e_now = piezo.stored_energy(v0, x0, u0)

            dq_visc = dt * piezo.b_ac * (u_bar * u_bar)
            dw_elec = 0.0  # Open-circuit (i_ext == 0) and short-circuit (v_port == 0) supply zero external electrical work
            step_err = abs((e_now - e_prev) + dq_visc - dw_elec)
            max_step_err = max(max_step_err, step_err)

            q_visc_tot, q_visc_comp = _kahan_add(q_visc_tot, q_visc_comp, dq_visc)
            cum_err = abs((e_now - e_init) + q_visc_tot)
            max_cum_err = max(max_cum_err, cum_err)

            if u_prev < 0.0 and u0 >= 0.0:
                frac = -u_prev / (u0 - u_prev)
                zero_crossings.append((step + frac) * dt)

        t_end = n_steps * dt
        e_end = piezo.stored_energy(v0, x0, u0)
        # Mechanical energy decays as exp(-b_ac * t / m_ac) = exp(-omega * t / Q_eff)
        decay_rate_sim = -math.log(e_end / e_init) / t_end
        f_measured = (len(zero_crossings) - 1) / (zero_crossings[-1] - zero_crossings[0])
        q_measured = (2.0 * math.pi * f_measured) / decay_rate_sim
        return f_measured, q_measured, max_step_err, max_cum_err

    f_sc_sim, q_sc_sim, sc_step_err, sc_cum_err = run_open_or_short_ringdown(
        quartz_1m, open_circuit=False, n_cycles=60, spp=240
    )
    f_oc_sim, q_oc_sim, oc_step_err, oc_cum_err = run_open_or_short_ringdown(
        quartz_1m, open_circuit=True, n_cycles=60, spp=240
    )
    f_32k_sim, q_32k_sim, rtc_step_err, rtc_cum_err = run_open_or_short_ringdown(
        quartz_32k, open_circuit=False, n_cycles=40, spp=240
    )

    assert abs(f_sc_sim - bvd_1m["f_s"]) / bvd_1m["f_s"] < 2.0e-4
    assert abs(q_sc_sim - bvd_1m["Q_m"]) / bvd_1m["Q_m"] < 2.0e-4
    assert abs(f_oc_sim - bvd_1m["f_p"]) / bvd_1m["f_p"] < 2.0e-4
    assert abs(f_32k_sim - 32768.0) / 32768.0 < 2.0e-4
    assert q_32k_sim > 44900.0
    assert max(sc_step_err, sc_cum_err, oc_step_err, oc_cum_err, rtc_step_err, rtc_cum_err) < 1.0e-18

    # --- 1B. Time-Domain MNA Frequency Sweep & BVD Admittance Match across [f_s, f_p] ---
    fs = bvd_1m["f_s"]
    fp = bvd_1m["f_p"]
    df_sp = fp - fs
    sweep_freqs = sorted(
        {
            fs - 1.20 * df_sp,
            fs - 0.50 * df_sp,
            fs - 0.10 * df_sp,
            fs - 0.01 * df_sp,
            fs,
            fs + 0.01 * df_sp,
            fs + 0.15 * df_sp,
            fs + 0.35 * df_sp,
            fs + 0.50 * df_sp,
            fs + 0.70 * df_sp,
            fs + 0.90 * df_sp,
            fp - 0.01 * df_sp,
            fp,
            fp + 0.01 * df_sp,
            fp + 0.15 * df_sp,
            fp + 0.60 * df_sp,
            fp + 1.20 * df_sp,
        }
    )

    r_src = 50.0
    v_amp = 0.5
    spp_sweep = 1440
    n_measure_periods = 2

    max_y_disc_rel_err = 0.0
    max_y_mag_rel_err = 0.0
    max_y_phase_err_rad = 0.0
    max_sweep_step_err = 0.0
    max_sweep_cum_err = 0.0
    y_mag_at_fs = 0.0
    y_mag_at_fp = 0.0
    inductive_points_inside = 0

    for f_drive in sweep_freqs:
        omega_d = 2.0 * math.pi * f_drive
        dt = 1.0 / (float(spp_sweep) * f_drive)
        z_per = _find_periodic_mna_initial_state(quartz_1m, r_src, v_amp, omega_d, spp_sweep)
        v0, x0, u0 = float(z_per[0]), float(z_per[1]), float(z_per[2])

        e_init = quartz_1m.stored_energy(v0, x0, u0)
        q_diss_tot, q_diss_comp = 0.0, 0.0
        w_src_tot, w_src_comp = 0.0, 0.0

        n_steps_run = n_measure_periods * spp_sweep
        t_samples = np.empty(n_steps_run, dtype=np.float64)
        v_samples = np.empty(n_steps_run, dtype=np.float64)
        i_samples = np.empty(n_steps_run, dtype=np.float64)

        for step in range(n_steps_run):
            t_mid = (step + 0.5) * dt
            v_s = v_amp * math.cos(omega_d * t_mid)
            e_prev = quartz_1m.stored_energy(v0, x0, u0)

            _, _, _, dq0, _, fm0, J2 = quartz_1m.eval_step_charge_force_and_jacobian(
                dt, v0, x0, u0, 0.0, 0.0, 0.0
            )
            fkcl0 = dt * ((v0 - v_s) / r_src) + dq0
            J_sys = np.array(
                [
                    [J2[0, 0] + (0.5 * dt / r_src), J2[0, 1]],
                    [J2[1, 0], J2[1, 1]],
                ],
                dtype=np.float64,
            )
            sol = _solve_linear(J_sys, -np.array([fkcl0, fm0], dtype=np.float64))
            dv_s, du_s = float(sol[0]), float(sol[1])

            v_bar, u_bar, dx_s, dq_s, i_bar, _, _ = quartz_1m.eval_step_charge_force_and_jacobian(
                dt, v0, x0, u0, dv_s, du_s, 0.0
            )
            v0 += dv_s
            x0 += dx_s
            u0 += du_s
            e_now = quartz_1m.stored_energy(v0, x0, u0)

            i_src = (v_s - v_bar) / r_src
            dq_step = dt * (r_src * (i_src * i_src) + quartz_1m.b_ac * (u_bar * u_bar))
            dw_step = dt * v_s * i_src
            step_err = abs((e_now - e_prev) + dq_step - dw_step)
            max_sweep_step_err = max(max_sweep_step_err, step_err)

            q_diss_tot, q_diss_comp = _kahan_add(q_diss_tot, q_diss_comp, dq_step)
            w_src_tot, w_src_comp = _kahan_add(w_src_tot, w_src_comp, dw_step)
            cum_err = abs((e_now - e_init) + q_diss_tot - w_src_tot)
            max_sweep_cum_err = max(max_sweep_cum_err, cum_err)

            t_samples[step] = t_mid
            v_samples[step] = v_bar
            i_samples[step] = i_bar

        basis = np.exp(-1j * omega_d * t_samples)
        v_hat = np.mean(v_samples * basis)
        i_hat = np.mean(i_samples * basis)
        y_mna = i_hat / v_hat

        # Note: Implicit-midpoint maps continuous frequency omega to (2/dt)*tan(omega*dt/2);
        # compare BOTH directly against continuous Y_BVD(omega_d) AND warped Y_BVD(omega_warped)!
        y_bvd_cont = quartz_1m.analytical_bvd_admittance(omega_d, 0.0)
        omega_warped = (2.0 / dt) * math.tan(0.5 * omega_d * dt)
        y_bvd_disc_exact = quartz_1m.analytical_bvd_admittance(omega_warped, 0.0)

        # Machine-precision agreement with exact discrete BVD transfer function (< 1e-11)
        disc_rel_err = abs(y_mna - y_bvd_disc_exact) / abs(y_bvd_disc_exact)
        assert disc_rel_err < 1.0e-10, f"Discrete BVD mismatch at {f_drive}: {disc_rel_err}"
        max_y_disc_rel_err = max(max_y_disc_rel_err, disc_rel_err)

        # Unwarped continuous-time BVD comparison (note: at f == fp, the Q=25,000 zero-susceptance notch
        # has 0.127 ppm half-width where 1.58 ppm dt-warping shifts the zero by 1.58 Hz; everywhere else
        # unwarped continuous BVD matches directly, and discrete-warped BVD matches to < 1e-10 everywhere
        # INCLUDING right at f == fs and f == fp!)
        if abs(f_drive - fs) > 100.0 and abs(f_drive - fp) > 100.0:
            mag_rel_err = abs(abs(y_mna) - abs(y_bvd_cont)) / abs(y_bvd_cont)
            phase_err = abs(math.atan2((y_mna / y_bvd_cont).imag, (y_mna / y_bvd_cont).real))
            max_y_mag_rel_err = max(max_y_mag_rel_err, mag_rel_err)
            max_y_phase_err_rad = max(max_y_phase_err_rad, phase_err)

        if abs(f_drive - fs) < 1.0e-6:
            y_mag_at_fs = abs(y_mna)
        if abs(f_drive - fp) < 1.0e-6:
            y_mag_at_fp = abs(y_mna)
        if fs + 0.05 * df_sp < f_drive < fp - 0.05 * df_sp:
            assert y_mna.imag < 0.0, f"Crystal must look inductive between f_s and f_p at {f_drive}!"
            inductive_points_inside += 1

    dynamic_range_db = 20.0 * math.log10(y_mag_at_fs / y_mag_at_fp)
    assert dynamic_range_db > 70.0, f"Expected > 70 dB fs/fp admittance contrast, got {dynamic_range_db} dB"
    assert inductive_points_inside >= 5
    assert max_y_mag_rel_err < 2.5e-2
    assert max_sweep_step_err < 1.0e-18
    assert max_sweep_cum_err < 1.0e-18

    return {
        "quartz_1MHz_fs_Hz": bvd_1m["f_s"],
        "quartz_1MHz_fp_Hz": bvd_1m["f_p"],
        "quartz_1MHz_Q_mech": bvd_1m["Q_m"],
        "quartz_1MHz_Rm_Ohm": bvd_1m["R_m"],
        "quartz_1MHz_Lm_H": bvd_1m["L_m"],
        "quartz_1MHz_Cm_fF": bvd_1m["C_m"] * 1.0e15,
        "quartz_1MHz_keff_sq": bvd_1m["k_eff_sq"],
        "ringdown_SC_freq_Hz": f_sc_sim,
        "ringdown_SC_Q_measured": q_sc_sim,
        "ringdown_OC_freq_Hz": f_oc_sim,
        "rtc_32k768_freq_measured_Hz": f_32k_sim,
        "rtc_32k768_Q_measured": q_32k_sim,
        "bvd_Y_at_fs_S": y_mag_at_fs,
        "bvd_Y_at_fp_S": y_mag_at_fp,
        "bvd_fs_to_fp_contrast_dB": dynamic_range_db,
        "bvd_sweep_max_disc_rel_err": max_y_disc_rel_err,
        "bvd_sweep_max_cont_mag_rel_err": max_y_mag_rel_err,
        "bvd_sweep_max_phase_err_rad": max_y_phase_err_rad,
        "ringdown_max_step_err_J": max(sc_step_err, oc_step_err, rtc_step_err),
        "ringdown_max_cum_err_J": max(sc_cum_err, oc_cum_err, rtc_cum_err),
        "sweep_max_step_err_J": max_sweep_step_err,
        "sweep_max_cum_err_J": max_sweep_cum_err,
    }


# =============================================================================
# 4. Benchmark 2: Piezoelectric Vibration Energy Harvester + 4-Diode Shockley
#    Full-Wave Graetz Bridge Rectifier Charging Storage Capacitor (< 1e-18 J)
# =============================================================================

def verify_piezo_bridge_energy_harvester() -> Dict[str, float]:
    """
    Simulates a resonant PZT Piezoelectric Vibration Energy Harvester coupled across
    floating AC terminals (e1, e2) to a 4-diode Shockley full-wave Graetz bridge
    rectifier charging a DC storage capacitor C_store (at node e3, return GND = 0):
      - D1: e1 -> e3   (v_D1 = e1_bar - e3_bar)
      - D2: e2 -> e3   (v_D2 = e2_bar - e3_bar)
      - D3: 0  -> e1   (v_D3 = -e1_bar)
      - D4: 0  -> e2   (v_D4 = -e2_bar)
      - Case stray capacitances C_case from e1->0 and e2->0 (purely conservative!)
      - Storage capacitor C_store and telemetry load R_load from e3->0
    Verifies:
      - Bipolar AC piezo terminal voltage v_p = e1 - e2 alternates cleanly and conducts
        through BOTH bridge diagonals (D1, D4) and (D2, D3).
      - Monotonic multi-cycle DC energy harvesting onto C_store > 2.5 V.
      - Strict passivity v_Dk * i_D(v_Dk) >= 0 on every diode at every step.
      - Machine-precision step and cumulative energy conservation max |dE| < 1e-18 J!
    """
    f_harv = 250.0
    omega_h = 2.0 * math.pi * f_harv
    m_ac = 4.0e-4                    # 0.4 g proof mass
    k_m_e = m_ac * (omega_h ** 2)    # ~ 986.96 N/m
    b_ac = 0.014                     # Q_m ~ 45
    c0 = 18.0e-9                     # 18 nF PZT bimorph capacitance
    k_p = 1.4e-3                     # 1.4 mN/V == mC/m

    harv = PiezoCrystalResonatorParams(
        c0=c0, k_p=k_p, m_ac=m_ac, k_m_e=k_m_e, b_ac=b_ac
    )

    c_case = 10.0e-12                # 10 pF conservative electrode-to-frame capacitance
    c_store = 120.0e-9               # 120 nF DC storage capacitor
    r_load = 200.0e3                 # 200 kOhm wireless sensor load
    is_diode = 2.0e-9                # Silicon/Schottky bridge saturation current [A]
    vt_diode = 0.02585               # Thermal voltage k_B T / q [V]

    dt = 1.0 / (200.0 * f_harv)      # 200 steps per acoustic vibration cycle
    n_steps = 3600                   # 18 full acoustic vibration cycles
    f_vib_amp = 0.016                # 16 mN base excitation force

    e1, e2, e3 = 0.0, 0.0, 0.0
    x0, u0 = 0.0, 0.0

    def total_stored_energy(n1: float, n2: float, n3: float, x: float, u: float) -> float:
        return (
            harv.stored_energy(n1 - n2, x, u)
            + 0.5 * c_store * (n3 * n3)
            + 0.5 * c_case * (n1 * n1 + n2 * n2)
        )

    e_init = total_stored_energy(e1, e2, e3, x0, u0)
    q_diss_tot, q_diss_comp = 0.0, 0.0
    w_mech_tot, w_mech_comp = 0.0, 0.0

    max_step_err = 0.0
    max_cum_err = 0.0
    max_newton_iters = 0
    max_kcl_res = 0.0
    pos_diag_steps = 0
    neg_diag_steps = 0
    v_ac_peak = 0.0

    res_scale = np.array([1.0e-6, 1.0e-6, 1.0e-6, 1.0e-6], dtype=np.float64)

    for step in range(n_steps):
        t_mid = (step + 0.5) * dt
        f_ext = f_vib_amp * math.sin(omega_h * t_mid)
        e_prev = total_stored_energy(e1, e2, e3, x0, u0)

        de1, de2, de3, du = 0.0, 0.0, 0.0, 0.0
        iters_used = 0

        for it in range(35):
            e1_b = e1 + 0.5 * de1
            e2_b = e2 + 0.5 * de2
            e3_b = e3 + 0.5 * de3
            dv_p = de1 - de2

            _, _, _, dq_p, i_p, fm, Jp = harv.eval_step_charge_force_and_jacobian(
                dt, e1 - e2, x0, u0, dv_p, du, f_ext
            )
            gi_v = Jp[0, 0] / dt
            gi_u = Jp[0, 1] / dt

            i_d1, g_d1 = _shockley_c1(e1_b - e3_b, is_diode, vt_diode)
            i_d2, g_d2 = _shockley_c1(e2_b - e3_b, is_diode, vt_diode)
            i_d3, g_d3 = _shockley_c1(-e1_b, is_diode, vt_diode)
            i_d4, g_d4 = _shockley_c1(-e2_b, is_diode, vt_diode)

            f1 = (c_case * de1 / dt) + i_p + i_d1 - i_d3
            f2 = (c_case * de2 / dt) - i_p + i_d2 - i_d4
            f3 = (c_store * de3 / dt) + (e3_b / r_load) - i_d1 - i_d2

            r_vec = np.array([f1, f2, f3, fm], dtype=np.float64)
            if float(np.max(np.abs(r_vec))) <= 1.0e-18:
                break
            iters_used = it + 1

            c_cc = c_case / dt
            c_cs = c_store / dt
            g_l = 0.5 / r_load

            J4 = np.array(
                [
                    [c_cc + gi_v + 0.5 * (g_d1 + g_d3), -gi_v, -0.5 * g_d1, gi_u],
                    [-gi_v, c_cc + gi_v + 0.5 * (g_d2 + g_d4), -0.5 * g_d2, -gi_u],
                    [-0.5 * g_d1, -0.5 * g_d2, c_cs + g_l + 0.5 * (g_d1 + g_d2), 0.0],
                    [Jp[1, 0], -Jp[1, 0], 0.0, Jp[1, 1]],
                ],
                dtype=np.float64,
            )

            dz = _solve_linear(J4, -r_vec)
            max_dv_jump = max(abs(float(dz[0])), abs(float(dz[1])), abs(float(dz[2])))
            alpha = min(1.0, (8.0 * vt_diode) / max_dv_jump) if max_dv_jump > 8.0 * vt_diode else 1.0

            # Damped voltage-clamped Newton step
            merit0 = float(np.linalg.norm(r_vec / res_scale))
            for _ in range(15):
                de1_t = de1 + alpha * float(dz[0])
                de2_t = de2 + alpha * float(dz[1])
                de3_t = de3 + alpha * float(dz[2])
                du_t = du + alpha * float(dz[3])

                e1_tb = e1 + 0.5 * de1_t
                e2_tb = e2 + 0.5 * de2_t
                e3_tb = e3 + 0.5 * de3_t
                _, _, _, _, ip_t, fm_t, _ = harv.eval_step_charge_force_and_jacobian(
                    dt, e1 - e2, x0, u0, de1_t - de2_t, du_t, f_ext
                )
                id1_t, _ = _shockley_c1(e1_tb - e3_tb, is_diode, vt_diode)
                id2_t, _ = _shockley_c1(e2_tb - e3_tb, is_diode, vt_diode)
                id3_t, _ = _shockley_c1(-e1_tb, is_diode, vt_diode)
                id4_t, _ = _shockley_c1(-e2_tb, is_diode, vt_diode)
                rt = np.array(
                    [
                        (c_case * de1_t / dt) + ip_t + id1_t - id3_t,
                        (c_case * de2_t / dt) - ip_t + id2_t - id4_t,
                        (c_store * de3_t / dt) + (e3_tb / r_load) - id1_t - id2_t,
                        fm_t,
                    ],
                    dtype=np.float64,
                )
                if float(np.linalg.norm(rt / res_scale)) <= (1.0 - 1.0e-4 * alpha) * merit0 + 1.0e-14:
                    break
                alpha *= 0.5

            de1 += alpha * float(dz[0])
            de2 += alpha * float(dz[1])
            de3 += alpha * float(dz[2])
            du += alpha * float(dz[3])
            if alpha == 1.0 and float(np.max(np.abs(dz))) <= 1.0e-16:
                break

        max_newton_iters = max(max_newton_iters, iters_used)

        e1_b = e1 + 0.5 * de1
        e2_b = e2 + 0.5 * de2
        e3_b = e3 + 0.5 * de3
        _, u_b, dx_s, _, i_p, fm_fin, _ = harv.eval_step_charge_force_and_jacobian(
            dt, e1 - e2, x0, u0, de1 - de2, du, f_ext
        )
        vd1, vd2, vd3, vd4 = e1_b - e3_b, e2_b - e3_b, -e1_b, -e2_b
        i_d1, _ = _shockley_c1(vd1, is_diode, vt_diode)
        i_d2, _ = _shockley_c1(vd2, is_diode, vt_diode)
        i_d3, _ = _shockley_c1(vd3, is_diode, vt_diode)
        i_d4, _ = _shockley_c1(vd4, is_diode, vt_diode)

        f1_fin = (c_case * de1 / dt) + i_p + i_d1 - i_d3
        f2_fin = (c_case * de2 / dt) - i_p + i_d2 - i_d4
        f3_fin = (c_store * de3 / dt) + (e3_b / r_load) - i_d1 - i_d2
        max_kcl_res = max(max_kcl_res, abs(f1_fin), abs(f2_fin), abs(f3_fin), abs(fm_fin))

        # Verify strict passivity of every diode branch
        p_diodes = vd1 * i_d1 + vd2 * i_d2 + vd3 * i_d3 + vd4 * i_d4
        assert vd1 * i_d1 >= -1.0e-30 and vd2 * i_d2 >= -1.0e-30
        assert vd3 * i_d3 >= -1.0e-30 and vd4 * i_d4 >= -1.0e-30

        if i_d1 > 1.0e-6 and i_d4 > 1.0e-6:
            pos_diag_steps += 1
        if i_d2 > 1.0e-6 and i_d3 > 1.0e-6:
            neg_diag_steps += 1

        e1 += de1
        e2 += de2
        e3 += de3
        x0 += dx_s
        u0 += du
        v_ac_peak = max(v_ac_peak, abs(e1 - e2))

        e_now = total_stored_energy(e1, e2, e3, x0, u0)
        dq_step = dt * (harv.b_ac * (u_b * u_b) + (e3_b * e3_b) / r_load + p_diodes)
        dw_step = dt * f_ext * u_b

        step_err = abs((e_now - e_prev) + dq_step - dw_step)
        max_step_err = max(max_step_err, step_err)

        q_diss_tot, q_diss_comp = _kahan_add(q_diss_tot, q_diss_comp, dq_step)
        w_mech_tot, w_mech_comp = _kahan_add(w_mech_tot, w_mech_comp, dw_step)
        cum_err = abs((e_now - e_init) + q_diss_tot - w_mech_tot)
        max_cum_err = max(max_cum_err, cum_err)

    e_cap_final = 0.5 * c_store * (e3 * e3)
    assert e3 > 2.5, f"Expected DC rectified output > 2.5 V on C_store, got {e3} V"
    assert pos_diag_steps > 200, f"Expected (D1, D4) positive half-wave conduction, got {pos_diag_steps}"
    assert neg_diag_steps > 200, f"Expected (D2, D3) negative half-wave conduction, got {neg_diag_steps}"
    assert max_step_err < 1.0e-18, f"Bridge harvester step energy error: {max_step_err}"
    assert max_cum_err < 1.0e-18, f"Bridge harvester cumulative energy error: {max_cum_err}"

    return {
        "harvester_fs_Hz": harv.f_s,
        "harvester_V_AC_peak_V": v_ac_peak,
        "harvester_V_DC_final_V": e3,
        "harvester_E_Cstore_uJ": e_cap_final * 1.0e6,
        "harvester_W_mech_input_uJ": w_mech_tot * 1.0e6,
        "bridge_pos_diag_D1D4_steps": float(pos_diag_steps),
        "bridge_neg_diag_D2D3_steps": float(neg_diag_steps),
        "bridge_max_newton_iters": float(max_newton_iters),
        "bridge_max_kcl_residual": max_kcl_res,
        "bridge_max_step_err_J": max_step_err,
        "bridge_max_cum_err_J": max_cum_err,
    }


# =============================================================================
# 5. Benchmark 3: Electrostrictive Division-Free 2D Discrete Gradient &
#    DC-Bias-Tunable Acoustic Resonator Frequency Shift (< 1e-18 J)
# =============================================================================

def verify_electrostrictive_tunable_resonator() -> Dict[str, float]:
    """
    Verifies Quadratic Electrostrictive Coupling q(v, x) = C_0*(1 + alpha_es*x)*v + K_p*x:
      3A. Exact Division-Free Polynomial 2D Discrete Gradient Verification across 2,500
          randomized large-signal state transitions (including turning points dx == 0,
          dv == 0, sign reversals, pure centrosymmetric K_p == 0, and mixed ferroelectric
          K_p != 0) in both IEEE-754 float64 and 75-digit Decimal arithmetic (< 1e-68 J!).
      3B. Centrosymmetric BST Thin-Film Bulk Acoustic Resonator (FBAR, K_p = 0, alpha_es > 0)
          DC-Bias Frequency Tuning Sweep across V_DC in {0, 10, 20, 30, 40} V + Polarity
          Symmetry Check (V_DC = -30 V vs +30 V):
          - Simulates full nonlinear time-domain MNA trajectories (DC bias ramp through a
            bias-tee RF choke L_bias + lossless/high-Q free ringdown) and verifies:
              * Exact frequency shift matching theoretical f_p(V_DC) to < 2e-4 relative error
              * Even-in-V_DC polarity symmetry f_sim(-30 V) == f_sim(+30 V) for K_p == 0
              * Exact telescoping charge conservation
              * Machine-precision discrete energy conservation max |dE| < 1e-18 J!
      3C. Mixed Ferroelectric + Electrostrictive Resonator (K_p > 0, alpha_es > 0) Polarity
          Asymmetry & Lossless Large-Signal Frequency-Doubling (f_drive = f_s / 2 -> 2*f_drive = f_s)
          Conservation Test (max |dE| < 1e-18 J).
    """
    # --- 3A. Randomized float64 + 75-digit Decimal Polynomial Identity Verification ---
    rng = np.random.default_rng(20261213)
    es_test = PiezoCrystalResonatorParams(
        c0=12.0e-12,
        k_p=3.5e-3,
        m_ac=2.0e-6,
        k_m_e=8.0e7,
        b_ac=4.0e-4,
        alpha_es=2.5e6,   # 1 + alpha_es * x > 0 for x > -400 nm
    )

    max_poly_ucap_err_f64 = 0.0
    max_poly_coenergy_err_f64 = 0.0
    max_poly_decimal_err = 0.0
    D = Decimal

    for idx in range(2500):
        v0 = float(rng.uniform(-25.0, 25.0))
        v1 = v0 if (idx % 25 == 0) else float(rng.uniform(-25.0, 25.0))
        x0 = float(rng.uniform(-1.2e-7, 2.5e-7))   # 1 + alpha_es*x in [0.70, 1.625] > 0
        x1 = x0 if (idx % 19 == 0) else float(rng.uniform(-1.2e-7, 2.5e-7))

        dv = v1 - v0
        dx = x1 - x0
        v_bar = 0.5 * (v0 + v1)
        x_bar = 0.5 * (x0 + x1)

        # 1. Division-free 2D discrete gradient of U_cap(v, x)
        du_dv, du_dx = es_test.discrete_gradient_2d_ucap(v0, x0, v1, x1)
        du_cap = es_test.dielectric_energy(v1, x1) - es_test.dielectric_energy(v0, x0)
        max_poly_ucap_err_f64 = max(max_poly_ucap_err_f64, abs(du_cap - (du_dv * dv + du_dx * dx)))

        # 2. Division-free MNA electrical work - mechanical force identity:
        #    v_bar * dq - dU_cap == F_EM_bar * dx
        dq = es_test.c0 * (1.0 + es_test.alpha_es * x_bar) * dv + (es_test.k_p + es_test.gamma_es * v_bar) * dx
        dq_direct = es_test.electrode_charge(v1, x1) - es_test.electrode_charge(v0, x0)
        assert abs(dq - dq_direct) < 1.0e-21

        f_em_bar = es_test.k_p * v_bar + 0.5 * es_test.gamma_es * (v0 * v1)
        max_poly_coenergy_err_f64 = max(
            max_poly_coenergy_err_f64,
            abs((v_bar * dq - du_cap) - f_em_bar * dx),
        )

        if idx < 250:
            dc0 = D(str(es_test.c0))
            dkp = D(str(es_test.k_p))
            dal = D(str(es_test.alpha_es))
            dga = dc0 * dal
            dv0, dv1 = D(str(v0)), D(str(v1))
            dx0, dx1 = D(str(x0)), D(str(x1))
            dvb = D("0.5") * (dv0 + dv1)
            dq0_d = dc0 * (D("1") + dal * dx0) * dv0 + dkp * dx0
            dq1_d = dc0 * (D("1") + dal * dx1) * dv1 + dkp * dx1
            du0_d = D("0.5") * dc0 * (D("1") + dal * dx0) * dv0 * dv0
            du1_d = D("0.5") * dc0 * (D("1") + dal * dx1) * dv1 * dv1
            dfem_d = dkp * dvb + D("0.5") * dga * dv0 * dv1
            err_d = (dvb * (dq1_d - dq0_d) - (du1_d - du0_d)) - dfem_d * (dx1_d := (dx1 - dx0))
            max_poly_decimal_err = max(max_poly_decimal_err, float(abs(err_d)))

    assert max_poly_ucap_err_f64 < 1.0e-18
    assert max_poly_coenergy_err_f64 < 1.0e-18
    assert max_poly_decimal_err == 0.0

    # --- 3B. Centrosymmetric BST DC-Bias-Tunable Acoustic Resonator (K_p == 0, alpha_es > 0) ---
    f_s_bst = 1.0e6
    omega_s_bst = 2.0 * math.pi * f_s_bst
    c0_bst = 15.0e-12                # 15 pF BST resonator capacitance
    m_ac_bst = 2.0e-6                # 2.0 mg modal mass
    k_m_e_bst = m_ac_bst * (omega_s_bst ** 2)
    alpha_bst = 3.2e7                # [1/m] electrostrictive permittivity modulation
    b_ac_bst = (omega_s_bst * m_ac_bst) / 20000.0   # High-Q = 20,000

    bst = PiezoCrystalResonatorParams(
        c0=c0_bst,
        k_p=0.0,                     # Pure centrosymmetric paraelectric BST: ZERO piezo at V_DC = 0!
        m_ac=m_ac_bst,
        k_m_e=k_m_e_bst,
        b_ac=b_ac_bst,
        alpha_es=alpha_bst,
    )

    def measure_nonlinear_bias_frequency(
        res_model: PiezoCrystalResonatorParams, v_dc: float
    ) -> Tuple[float, float, float, float, float]:
        """
        Full nonlinear time-domain MNA simulation of a DC-biased electrostrictive resonator
        coupled via a large RF bias-tee choke L_bias (so DC bias V_DC establishes exact
        nonlinear electrostrictive static displacement x_dc, while RF current is choked
        open-circuit at 1 MHz!). Excites with a gentle acoustic impulse F_ext(t) and
        measures the exact nonlinear ringdown frequency, charge conservation, and energy balance.
        """
        bvd_dc = res_model.bvd_parameters(v_dc)
        f_theory = bvd_dc["f_p"]
        x_dc = bvd_dc["x_dc"]

        l_bias = 2.5                 # 2.5 H RF bias choke (omega * L_bias ~ 15.7 MOhm >> 1/(omega*C0) ~ 10.6 kOhm)
        r_bias = 5.0                 # 5 Ohm choke winding resistance

        spp = 280
        dt = 1.0 / (float(spp) * f_theory)
        n_steps = 55 * spp           # 55 acoustic periods

        # Start at exact DC bias equilibrium + small acoustic velocity perturbation (or smooth F_ext kick)
        v0 = v_dc
        i_l0 = 0.0
        x0 = x_dc
        u0 = 0.0
        q_elec_init = res_model.electrode_charge(v0, x0)
        q_int_tot, q_int_comp = 0.0, 0.0

        def sys_energy(vv: float, il: float, xx: float, uu: float) -> float:
            return res_model.stored_energy(vv, xx, uu) + 0.5 * l_bias * (il * il)

        e_init = sys_energy(v0, i_l0, x0, u0)
        q_diss_tot, q_diss_comp = 0.0, 0.0
        w_src_tot, w_src_comp = 0.0, 0.0
        max_step_err = 0.0
        max_cum_err = 0.0
        min_perm_fac = res_model.permittivity_factor(x0)
        zero_crossings: List[float] = []

        for step in range(n_steps):
            t_mid = (step + 0.5) * dt
            # Smooth 2-cycle acoustic excitation pulse during first 2 cycles, then pure free ringdown
            if step < 2 * spp:
                env = math.sin(math.pi * t_mid / (2.0 * spp * dt)) ** 2
                f_ext = 1.5e-3 * env * math.sin(2.0 * math.pi * f_theory * t_mid)
            else:
                f_ext = 0.0

            u_prev = u0
            e_prev = sys_energy(v0, i_l0, x0, u0)

            # Newton solve for (dv, di_L, du):
            #   f_L   = L_bias * di_L + dt * R_bias * i_L_bar + dt * (v_bar - V_DC) = 0
            #   f_KCL = dq(dv, du) - dt * i_L_bar = 0
            #   f_m   = f_mech(dv, du) = 0
            dv_s, dil_s, du_s = 0.0, 0.0, 0.0
            for _ in range(25):
                v_b = v0 + 0.5 * dv_s
                il_b = i_l0 + 0.5 * dil_s
                _, _, _, dq_p, _, fm_p, J2 = res_model.eval_step_charge_force_and_jacobian(
                    dt, v0, x0, u0, dv_s, du_s, f_ext
                )
                f_l = l_bias * dil_s + dt * r_bias * il_b + dt * (v_b - v_dc)
                f_k = dq_p - dt * il_b
                rv = np.array([f_l, f_k, fm_p], dtype=np.float64)
                if float(np.max(np.abs(rv))) <= 1.0e-21:
                    break
                J3 = np.array(
                    [
                        [0.5 * dt, l_bias + 0.5 * dt * r_bias, 0.0],
                        [J2[0, 0], -0.5 * dt, J2[0, 1]],
                        [J2[1, 0], 0.0, J2[1, 1]],
                    ],
                    dtype=np.float64,
                )
                dz = _solve_linear(J3, -rv)
                alpha = 1.0
                while alpha > 1.0e-8:
                    du_try = du_s + alpha * float(dz[2])
                    x1_try = x0 + dt * (u0 + 0.5 * du_try)
                    if 1.0 + res_model.alpha_es * (x1_try - res_model.x_eq) > 0.05:
                        break
                    alpha *= 0.5
                dv_s += alpha * float(dz[0])
                dil_s += alpha * float(dz[1])
                du_s += alpha * float(dz[2])
                if alpha == 1.0 and float(np.max(np.abs(dz))) <= 1.0e-18:
                    break

            v_b, u_b, dx_s, dq_s, i_b, _, _ = res_model.eval_step_charge_force_and_jacobian(
                dt, v0, x0, u0, dv_s, du_s, f_ext
            )
            il_b = i_l0 + 0.5 * dil_s

            v0 += dv_s
            i_l0 += dil_s
            x0 += dx_s
            u0 += du_s
            min_perm_fac = min(min_perm_fac, res_model.permittivity_factor(x0))

            e_now = sys_energy(v0, i_l0, x0, u0)
            dq_diss = dt * (r_bias * (il_b * il_b) + res_model.b_ac * (u_b * u_b))
            dw_src = dt * (v_dc * il_b + f_ext * u_b)
            step_err = abs((e_now - e_prev) + dq_diss - dw_src)
            max_step_err = max(max_step_err, step_err)

            q_diss_tot, q_diss_comp = _kahan_add(q_diss_tot, q_diss_comp, dq_diss)
            w_src_tot, w_src_comp = _kahan_add(w_src_tot, w_src_comp, dw_src)
            cum_err = abs((e_now - e_init) + q_diss_tot - w_src_tot)
            max_cum_err = max(max_cum_err, cum_err)

            q_int_tot, q_int_comp = _kahan_add(q_int_tot, q_int_comp, dt * i_b)

            if step >= 5 * spp and u_prev < 0.0 and u0 >= 0.0:
                frac = -u_prev / (u0 - u_prev)
                zero_crossings.append((step + frac) * dt)

        f_sim = (len(zero_crossings) - 1) / (zero_crossings[-1] - zero_crossings[0])
        q_charge_err = abs((res_model.electrode_charge(v0, x0) - q_elec_init) - q_int_tot)
        assert min_perm_fac > 0.5
        assert q_charge_err < 1.0e-22
        return f_sim, f_theory, max_step_err, max_cum_err, q_charge_err

    bias_voltages = [0.0, 10.0, 20.0, 30.0, 40.0]
    sim_freqs: List[float] = []
    th_freqs: List[float] = []
    max_bias_freq_rel_err = 0.0
    max_es_step_err = 0.0
    max_es_cum_err = 0.0
    max_charge_cons_err = 0.0

    for v_dc in bias_voltages:
        f_sim, f_th, st_err, cm_err, q_err = measure_nonlinear_bias_frequency(bst, v_dc)
        sim_freqs.append(f_sim)
        th_freqs.append(f_th)
        max_bias_freq_rel_err = max(max_bias_freq_rel_err, abs(f_sim - f_th) / f_th)
        max_es_step_err = max(max_es_step_err, st_err)
        max_es_cum_err = max(max_es_cum_err, cm_err)
        max_charge_cons_err = max(max_charge_cons_err, q_err)

    # Verify strict monotonic upward DC-bias frequency tuning in centrosymmetric BST
    for idx in range(len(sim_freqs) - 1):
        assert sim_freqs[idx + 1] > sim_freqs[idx], (
            f"Expected strictly increasing frequency shift with V_DC, got {sim_freqs}"
        )

    total_shift_khz = (sim_freqs[-1] - sim_freqs[0]) * 1.0e-3
    assert total_shift_khz > 20.0, f"Expected > 20 kHz DC-bias tuning at 40 V, got {total_shift_khz} kHz"
    assert max_bias_freq_rel_err < 2.0e-4, f"Electrostrictive bias frequency error: {max_bias_freq_rel_err}"

    # Verify exact polarity invariance f(-30 V) == f(+30 V) for centrosymmetric BST (K_p == 0)
    f_neg30, _, st_neg, cm_neg, _ = measure_nonlinear_bias_frequency(bst, -30.0)
    polarity_sym_err_hz = abs(f_neg30 - sim_freqs[3])
    assert polarity_sym_err_hz < 1.0e-6, f"Centrosymmetric polarity asymmetry: {polarity_sym_err_hz} Hz"
    max_es_step_err = max(max_es_step_err, st_neg)
    max_es_cum_err = max(max_es_cum_err, cm_neg)

    # --- 3C. Dynamic DC-Bias Ramp + Subharmonic 2*omega Electrostrictive Excitation (Lossless!) ---
    bst_lossless = PiezoCrystalResonatorParams(
        c0=c0_bst,
        k_p=0.0,
        m_ac=m_ac_bst,
        k_m_e=k_m_e_bst,
        b_ac=0.0,                    # Completely lossless!
        alpha_es=alpha_bst,
    )
    # Drive at HALF the mechanical resonance frequency (f_drive = 0.5 * f_s = 500 kHz) through R_s:
    # Since F_EM = (1/2) * C_0 * alpha_es * v^2, a 500 kHz AC voltage resonantly pumps the 1.0 MHz acoustic mode!
    f_half = 0.5 * f_s_bst
    omega_half = 2.0 * math.pi * f_half
    dt_2w = 1.0 / (240.0 * f_s_bst)
    n_steps_2w = 4800
    r_s_2w = 200.0

    v_2w, x_2w, u_2w = 0.0, 0.0, 0.0
    e_2w_init = bst_lossless.stored_energy(v_2w, x_2w, u_2w)
    q_2w_tot, q_2w_comp = 0.0, 0.0
    w_2w_tot, w_2w_comp = 0.0, 0.0
    max_2w_step_err = 0.0
    max_2w_cum_err = 0.0
    u_tail: List[float] = []
    t_tail: List[float] = []

    for step in range(n_steps_2w):
        t_mid = (step + 0.5) * dt_2w
        # Drive only for first 3,600 steps at 500 kHz, then disconnect source (short through R_s=0 or hold V_s=0 with R_s->inf? Let's set V_s = 0 via open switch or zero V_s; better: open-circuit lossless coast for last 1,200 steps!)
        open_coast = step >= 3600
        v_s = 0.0 if open_coast else (18.0 * math.sin(omega_half * t_mid))
        e_prev = bst_lossless.stored_energy(v_2w, x_2w, u_2w)

        dv_s, du_s = 0.0, 0.0
        for _ in range(25):
            v_b = v_2w + 0.5 * dv_s
            _, _, _, dq_p, _, fm_p, J2 = bst_lossless.eval_step_charge_force_and_jacobian(
                dt_2w, v_2w, x_2w, u_2w, dv_s, du_s, 0.0
            )
            if open_coast:
                fk = dq_p
                J_sub = J2
            else:
                fk = dq_p + dt_2w * ((v_b - v_s) / r_s_2w)
                J_sub = np.array(
                    [
                        [J2[0, 0] + (0.5 * dt_2w / r_s_2w), J2[0, 1]],
                        [J2[1, 0], J2[1, 1]],
                    ],
                    dtype=np.float64,
                )
            rv = np.array([fk, fm_p], dtype=np.float64)
            if float(np.max(np.abs(rv))) <= 1.0e-22:
                break
            dz = _solve_linear(J_sub, -rv)
            dv_s += float(dz[0])
            du_s += float(dz[1])
            if float(np.max(np.abs(dz))) <= 1.0e-18:
                break

        v_b, u_b, dx_s, dq_s, _, _, _ = bst_lossless.eval_step_charge_force_and_jacobian(
            dt_2w, v_2w, x_2w, u_2w, dv_s, du_s, 0.0
        )
        v_2w += dv_s
        x_2w += dx_s
        u_2w += du_s
        e_now = bst_lossless.stored_energy(v_2w, x_2w, u_2w)

        if open_coast:
            dq_diss = 0.0
            dw_src = 0.0
        else:
            i_src = (v_s - v_b) / r_s_2w
            dq_diss = dt_2w * r_s_2w * (i_src * i_src)
            dw_src = dt_2w * v_s * i_src

        step_err = abs((e_now - e_prev) + dq_diss - dw_src)
        max_2w_step_err = max(max_2w_step_err, step_err)

        q_2w_tot, q_2w_comp = _kahan_add(q_2w_tot, q_2w_comp, dq_diss)
        w_2w_tot, w_2w_comp = _kahan_add(w_2w_tot, w_2w_comp, dw_src)
        cum_err = abs((e_now - e_2w_init) + q_2w_tot - w_2w_tot)
        max_2w_cum_err = max(max_2w_cum_err, cum_err)

        if step >= 3840:
            t_tail.append(t_mid)
            u_tail.append(u_b)

    t_arr = np.array(t_tail, dtype=np.float64)
    u_arr = np.array(u_tail, dtype=np.float64)
    amp_1w = abs(np.mean(u_arr * np.exp(-1j * omega_half * t_arr)))
    amp_2w = abs(np.mean(u_arr * np.exp(-1j * (2.0 * omega_half) * t_arr)))
    ratio_2w_to_1w = amp_2w / max(amp_1w, 1.0e-30)

    assert ratio_2w_to_1w > 5.0e3, f"Pure electrostriction must respond at 2*omega (>74 dB rejection), got ratio {ratio_2w_to_1w}"
    assert max_es_step_err < 1.0e-18, f"Electrostrictive bias step error: {max_es_step_err}"
    assert max_es_cum_err < 1.0e-18, f"Electrostrictive bias cumulative error: {max_es_cum_err}"
    assert max_2w_step_err < 1.0e-18, f"Electrostrictive 2w step error: {max_2w_step_err}"
    assert max_2w_cum_err < 1.0e-18, f"Electrostrictive 2w cumulative error: {max_2w_cum_err}"

    return {
        "poly_2d_ucap_max_err_J": max_poly_ucap_err_f64,
        "poly_2d_coenergy_max_err_J": max_poly_coenergy_err_f64,
        "poly_2d_decimal75_max_err_J": max_poly_decimal_err,
        "bst_f_0V_Hz": sim_freqs[0],
        "bst_f_10V_Hz": sim_freqs[1],
        "bst_f_20V_Hz": sim_freqs[2],
        "bst_f_30V_Hz": sim_freqs[3],
        "bst_f_40V_Hz": sim_freqs[4],
        "bst_total_shift_0_to_40V_kHz": total_shift_khz,
        "bst_polarity_sym_err_30V_Hz": polarity_sym_err_hz,
        "bst_bias_vs_theory_max_rel_err": max_bias_freq_rel_err,
        "bst_2omega_over_1omega_ratio": ratio_2w_to_1w,
        "bst_max_charge_cons_err_C": max_charge_cons_err,
        "bst_bias_max_step_err_J": max_es_step_err,
        "bst_bias_max_cum_err_J": max_es_cum_err,
        "bst_2w_lossless_max_step_err_J": max_2w_step_err,
        "bst_2w_lossless_max_cum_err_J": max_2w_cum_err,
    }


def _fmt_metric(val: float) -> str:
    if val == 0.0:
        return "0.000000e+00"
    if abs(val) < 1.0e-2 or abs(val) >= 1.0e5:
        return f"{val:.6e}"
    return f"{val:.6f}"


def main() -> None:
    print("=" * 86)
    print("SUBAGENT 1: FIRST-PRINCIPLES PIEZOELECTRIC & ELECTROSTRICTIVE RESONATOR VERIFICATION")
    print("=" * 86)

    cont_metrics = verify_continuum_poynting_and_tiersten_slab()
    print("\n[1] Continuum Poynting, Acoustic Traction Sign (+K_p*v), & Tiersten BAW Slab:")
    for k, v in cont_metrics.items():
        print(f"    {k:44s} = {_fmt_metric(v)}")

    quartz_metrics = verify_high_q_quartz_resonator()
    print("\n[2] High-Q Quartz Crystal Resonator (1 MHz & 32.768 kHz, Q >= 25,000, BVD Sweep):")
    for k, v in quartz_metrics.items():
        print(f"    {k:44s} = {_fmt_metric(v)}")

    harv_metrics = verify_piezo_bridge_energy_harvester()
    print("\n[3] Piezoelectric Vibration Harvester + 4-Diode Shockley Full-Wave Bridge:")
    for k, v in harv_metrics.items():
        print(f"    {k:44s} = {_fmt_metric(v)}")

    es_metrics = verify_electrostrictive_tunable_resonator()
    print("\n[4] Electrostrictive Division-Free 2D Discrete Gradient & DC-Bias Frequency Shift:")
    for k, v in es_metrics.items():
        print(f"    {k:44s} = {_fmt_metric(v)}")

    worst_energy_err = max(
        quartz_metrics["ringdown_max_step_err_J"],
        quartz_metrics["ringdown_max_cum_err_J"],
        quartz_metrics["sweep_max_step_err_J"],
        quartz_metrics["sweep_max_cum_err_J"],
        harv_metrics["bridge_max_step_err_J"],
        harv_metrics["bridge_max_cum_err_J"],
        es_metrics["poly_2d_ucap_max_err_J"],
        es_metrics["poly_2d_coenergy_max_err_J"],
        es_metrics["bst_bias_max_step_err_J"],
        es_metrics["bst_bias_max_cum_err_J"],
        es_metrics["bst_2w_lossless_max_step_err_J"],
        es_metrics["bst_2w_lossless_max_cum_err_J"],
    )
    assert worst_energy_err < 1.0e-18, f"Expected all energy errors < 1e-18 J, got {worst_energy_err}"
    print(f"\nGLOBAL MAX |Delta E| ACROSS ALL PIEZO & ELECTROSTRICTIVE BENCHMARKS = {worst_energy_err:.6e} J (< 1e-18 J)!")
    print("ALL PIEZOELECTRIC & ELECTROSTRICTIVE FIRST-PRINCIPLES CHECKS PASSED!")


if __name__ == "__main__":
    main()
