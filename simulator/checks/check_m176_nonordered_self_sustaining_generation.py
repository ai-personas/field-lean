#!/usr/bin/env python3
"""Module 176 Exact ComplexExt(Fraction) + GF5 + SciPy DOP853 Verification Oracle.

Self-contained pytest-compatible verification suite for AxiomaticCircuits v176
("Emergent Non-Ordered Field Self-Sustaining Oscillation & Ambient-Coupled
Energy Generation"), cross-checking every emergent algebraic and physical
theorem via BOTH exact arbitrary-precision `fractions.Fraction` / `GF5`
arithmetic AND high-order `scipy.integrate.solve_ivp(..., method="DOP853",
rtol=1e-12, atol=1e-14)` ODE integration.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
import sys
from typing import Sequence

import numpy as np
import pytest
from scipy.integrate import solve_ivp


Scalar = int | Fraction


def _to_frac(x: Scalar) -> Fraction:
    return x if isinstance(x, Fraction) else Fraction(x)


@dataclass(frozen=True)
class ComplexExt:
    """Constructive quadratic extension Q(i) = Q[i] / (i^2 + 1) over Fraction.

    Mirrors Lean 4 `AxiomaticCircuits.ComplexExt F` with total branch-free
    division-by-normSq multiplicative inverse (`inv(0) == 0`).
    """

    re: Fraction
    im: Fraction = Fraction(0)

    def __init__(self, re: Scalar, im: Scalar = 0) -> None:
        object.__setattr__(self, "re", _to_frac(re))
        object.__setattr__(self, "im", _to_frac(im))

    @classmethod
    def zero(cls) -> ComplexExt:
        return cls(0, 0)

    @classmethod
    def one(cls) -> ComplexExt:
        return cls(1, 0)

    @classmethod
    def I(cls) -> ComplexExt:
        return cls(0, 1)

    @classmethod
    def of_real(cls, x: Scalar) -> ComplexExt:
        return cls(x, 0)

    def conj(self) -> ComplexExt:
        return ComplexExt(self.re, -self.im)

    def norm_sq(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def __add__(self, other: ComplexExt) -> ComplexExt:
        return ComplexExt(self.re + other.re, self.im + other.im)

    def __sub__(self, other: ComplexExt) -> ComplexExt:
        return ComplexExt(self.re - other.re, self.im - other.im)

    def __neg__(self) -> ComplexExt:
        return ComplexExt(-self.re, -self.im)

    def __mul__(self, other: ComplexExt) -> ComplexExt:
        return ComplexExt(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def smul(self, c: Scalar) -> ComplexExt:
        cf = _to_frac(c)
        return ComplexExt(cf * self.re, cf * self.im)

    def inv(self) -> ComplexExt:
        nsq = self.norm_sq()
        if nsq == 0:
            return ComplexExt(0, 0)
        return ComplexExt(self.re / nsq, (-self.im) / nsq)

    def __truediv__(self, other: ComplexExt) -> ComplexExt:
        return self * other.inv()

    def to_complex128(self) -> np.complex128:
        return np.complex128(complex(float(self.re), float(self.im)))


@dataclass(frozen=True)
class GF5:
    """Prime Galois field F_5 = {0, 1, 2, 3, 4} mod 5 (`NonOrderedField GF5`)."""

    val: int

    def __init__(self, val: int) -> None:
        object.__setattr__(self, "val", int(val) % 5)

    def __add__(self, other: GF5) -> GF5:
        return GF5(self.val + other.val)

    def __sub__(self, other: GF5) -> GF5:
        return GF5(self.val - other.val)

    def __neg__(self) -> GF5:
        return GF5(-self.val)

    def __mul__(self, other: GF5) -> GF5:
        return GF5(self.val * other.val)

    def inv(self) -> GF5:
        table = {0: 0, 1: 1, 2: 3, 3: 2, 4: 4}
        return GF5(table[self.val])

    def __truediv__(self, other: GF5) -> GF5:
        return self * other.inv()

    def pow(self, n: int) -> GF5:
        acc = GF5(1)
        base = self
        exp = n
        while exp > 0:
            if exp & 1:
                acc = acc * base
            base = base * base
            exp >>= 1
        return acc


CZERO = ComplexExt.zero()
CONE = ComplexExt.one()
CI = ComplexExt.I()
GF5_ELEMENTS = tuple(GF5(k) for k in range(5))


def param_current(g: Scalar, b: Scalar, eta: Scalar, v: ComplexExt) -> ComplexExt:
    """Antilinear 2*omega_0 parametric tank current I(V) = (G + iB)V - i*eta*conj(V)."""
    return ComplexExt(g, b) * v - ComplexExt(0, eta) * v.conj()


def param_absorbed_power(g: Scalar, b: Scalar, eta: Scalar, v: ComplexExt) -> Fraction:
    return (v.conj() * param_current(g, b, eta, v)).re


def param_generated_power(g: Scalar, b: Scalar, eta: Scalar, v: ComplexExt) -> Fraction:
    return -param_absorbed_power(g, b, eta, v)


def riccati_envelope_step(gamma: Fraction, r_star: Fraction, r_cur: Fraction) -> Fraction:
    return ((Fraction(1) + gamma * r_star) * r_cur) / (Fraction(1) + gamma * r_cur)


def kurokawa_gamma_pw(z_load: ComplexExt, z_src: ComplexExt) -> ComplexExt:
    return (z_load - z_src.conj()) / (z_load + z_src)


def harvested_load_power(v_src: ComplexExt, z_src: ComplexExt, z_load: ComplexExt) -> Fraction:
    return (z_load.re * v_src.norm_sq()) / (z_src + z_load).norm_sq()


# ---------------------------------------------------------------------------
# 1-3. OrderedField(Fraction) Extinction, Period-2 Trap, RC 1/9 Decay & Sym2
# ---------------------------------------------------------------------------


def test_01_ordered_field_multi_branch_ohmic_extinction_and_null_cone() -> None:
    """Verify multi-branch positive ohmic dissipation > 0 and trivial real null cone."""
    conductances = [Fraction(2), Fraction(5, 3), Fraction(7, 2), Fraction(11, 4)]
    nonzero_states = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(-3, 5), Fraction(0), Fraction(0)],
        [Fraction(3), Fraction(-4), Fraction(1, 2), Fraction(-7, 3)],
    ]
    for state in nonzero_states:
        p_ohmic = sum(
            (g * v * v for g, v in zip(conductances, state, strict=True)),
            Fraction(0),
        )
        assert p_ohmic > Fraction(0)

    # Zero state is the unique zero-dissipation equilibrium; x^2 + 1 != 0; x^2 + y^2 = 0 => x = y = 0
    for q in [Fraction(-5), Fraction(-3, 2), Fraction(0), Fraction(1), Fraction(7, 4)]:
        assert q * q + Fraction(1) > Fraction(0)
        assert q * q + Fraction(1) != Fraction(0)
        for r in [Fraction(-2), Fraction(0), Fraction(4, 3)]:
            assert (q * q + r * r == Fraction(0)) == (q == 0 and r == 0)


def test_02_ordered_field_1d_unit_norm_period2_trap_and_rc_midpoint_collapse() -> None:
    """Verify 1D r^2=1 period-2 trap and RC midpoint 1/9 step energy collapse + DOP853 RC check."""
    # 1D unit-norm rigidity: r^2 == 1 => r in {+1, -1}, so x_{n+2} == x_n
    for r in [Fraction(-3), Fraction(-1), Fraction(-1, 3), Fraction(0), Fraction(1, 3), Fraction(1), Fraction(2)]:
        assert (r * r == Fraction(1)) == (r in (Fraction(1), Fraction(-1)))
    for r_unit in (Fraction(1), Fraction(-1)):
        x0 = Fraction(7, 3)
        orbit = [x0 * (r_unit**n) for n in range(12)]
        for n in range(10):
            assert orbit[n + 2] == orbit[n]

    # RC midpoint step at alpha = 1/2: r_rc = (1 - 1/2)/(1 + 1/2) = 1/3, energy ratio = 1/9
    alpha = Fraction(1, 2)
    r_rc = (Fraction(1) - alpha) / (Fraction(1) + alpha)
    assert r_rc == Fraction(1, 3)
    assert r_rc * r_rc == Fraction(1, 9) < Fraction(1)
    assert (r_rc * r_rc) ** 2 == Fraction(1, 81) < Fraction(1, 9) < Fraction(1)

    c_cap = Fraction(2)
    x = Fraction(9)
    e0 = Fraction(1, 2) * c_cap * x * x
    cum_heat = Fraction(0)
    for _ in range(40):
        x_next = r_rc * x
        e_cur = Fraction(1, 2) * c_cap * x * x
        e_next = Fraction(1, 2) * c_cap * x_next * x_next
        assert e_next == Fraction(1, 9) * e_cur < e_cur
        # Midpoint discrete Joule dissipation: 2 * alpha * C * ((x_next + x)/2)^2 == e_cur - e_next
        x_mid = (x_next + x) / Fraction(2)
        step_heat = (Fraction(2) * alpha * c_cap) * (x_mid * x_mid)
        assert step_heat == e_cur - e_next > Fraction(0)
        cum_heat += step_heat
        x = x_next
    e_final = Fraction(1, 2) * c_cap * x * x
    assert (e0 - e_final) == cum_heat

    # Continuous RC ODE dx/dt = -x (tau = 1, dt = 1 =>alpha = dt/(2*tau) = 1/2) via DOP853
    sol = solve_ivp(
        lambda _t, y: [-y[0]],
        (0.0, 10.0),
        [9.0],
        method="DOP853",
        rtol=1e-12,
        atol=1e-14,
    )
    assert sol.success
    assert np.isclose(sol.y[0, -1], 9.0 * math.exp(-10.0), rtol=1e-11, atol=1e-13)


def test_03_real_symmetric_2x2_nonnegative_discriminant_no_complex_eigenfrequency() -> None:
    """Verify 2x2 real-symmetric characteristic discriminant (a-d)^2 + 4c^2 >= 0 over Q."""
    grid = [Fraction(-5), Fraction(-3, 2), Fraction(0), Fraction(4, 3), Fraction(7)]
    for a in grid:
        for c in grid:
            for d in grid:
                tr = a + d
                det = a * d - c * c
                disc = tr * tr - Fraction(4) * det
                sos = (a - d) * (a - d) + Fraction(4) * (c * c)
                assert disc == sos >= Fraction(0)
                assert (disc == Fraction(0)) == (a == d and c == Fraction(0))


# ---------------------------------------------------------------------------
# 4-6. GF5 Galois Field Non-Orderability, Isotropic Resistors & Period-4 Rotor
# ---------------------------------------------------------------------------


def test_04_gf5_field_axioms_non_orderability_and_square_roots_of_minus_one() -> None:
    """Exhaustively verify GF5 field axioms, 2^2 = 3^2 = -1, and non-orderability."""
    z0, z1 = GF5(0), GF5(1)
    assert z0 != z1
    assert z0.inv() == z0

    # Characteristic 5 & square roots of -1 (4 == -1 mod 5)
    assert z1 + z1 + z1 + z1 + z1 == z0
    assert GF5(2) * GF5(2) == GF5(4) == -z1
    assert GF5(3) * GF5(3) == GF5(4) == -z1

    for a in GF5_ELEMENTS:
        assert a + z0 == a
        assert a * z1 == a
        assert a + (-a) == z0
        if a != z0:
            assert a * a.inv() == z1
            assert a.inv() * a == z1
        for b in GF5_ELEMENTS:
            assert a + b == b + a
            assert a * b == b * a
            for c in GF5_ELEMENTS:
                assert (a + b) + c == a + (b + c)
                assert (a * b) * c == a * (b * c)
                assert a * (b + c) == a * b + a * c

    # Constructive proof that NO subset P subseteq GF5\{0} can form an OrderedField positive cone:
    # In any OrderedField positive cone P: 1 = 1^2 in P, P + P subseteq P => 1, 2, 3, 4, 5=0 in P, contradiction!
    for mask in range(1, 32):
        pos_cone = {GF5(k) for k in range(5) if (mask >> k) & 1}
        trichotomy_ok = (z0 not in pos_cone) and all(
            (x in pos_cone) ^ ((-x) in pos_cone) for x in GF5_ELEMENTS if x != z0
        )
        add_closed = all((x + y) in pos_cone for x in pos_cone for y in pos_cone)
        mul_closed = all((x * y) in pos_cone for x in pos_cone for y in pos_cone)
        assert not (trichotomy_ok and add_closed and mul_closed)


def test_05_gf5_zero_dissipation_isotropic_resistor_modes_2branch_and_5branch() -> None:
    """Verify 2-branch (1,2) and 5-branch (1,1,1,1,1) zero-dissipation resistor modes in GF5."""
    # 2-branch unit-conductance isotropic modes: G1*v1^2 + G2*v2^2 == 0 with v != (0, 0)
    v_2branch = (GF5(1), GF5(2))
    assert v_2branch != (GF5(0), GF5(0))
    assert v_2branch[0] * v_2branch[0] + v_2branch[1] * v_2branch[1] == GF5(0)

    all_iso_2 = [
        (a, b)
        for a in GF5_ELEMENTS
        for b in GF5_ELEMENTS
        if (a, b) != (GF5(0), GF5(0)) and a * a + b * b == GF5(0)
    ]
    # 8 nonzero isotropic vectors: a in {1,2,3,4}, b = +-2a
    assert len(all_iso_2) == 8
    assert (GF5(1), GF5(2)) in all_iso_2 and (GF5(1), GF5(3)) in all_iso_2

    # 5-branch uniform loop current (1, 1, 1, 1, 1) on a 5-cycle graph: KCL divergence == 0 & Ohmic sum == 0
    i_loop = [GF5(1)] * 5
    for v_node in range(5):
        div_v = i_loop[v_node] - i_loop[(v_node - 1) % 5]
        assert div_v == GF5(0)
    ohmic_5 = GF5(0)
    for cur in i_loop:
        ohmic_5 = ohmic_5 + GF5(1) * cur * cur
    assert ohmic_5 == GF5(0)


def test_06_gf5_period4_drift_free_autonomous_oscillator_1000_steps() -> None:
    """Verify x_{n+1} = 2 x_n in GF5 has minimal period 4 and zero drift over 1,000 steps."""
    x = GF5(1)
    expected_cycle = [GF5(1), GF5(2), GF5(4), GF5(3)]
    q, p = GF5(1), GF5(0)
    e0 = q * q + p * p

    for step in range(1001):
        assert x == expected_cycle[step % 4]
        assert x != GF5(0)
        assert q * q + p * p == e0 == GF5(1)
        if step < 1000:
            x = GF5(2) * x
            q, p = -p, q

    assert x == GF5(1)  # 1000 % 4 == 0
    assert (q, p) == (GF5(1), GF5(0))


# ---------------------------------------------------------------------------
# 7. Exact ComplexExt(Fraction) (3/5, 4/5) Cayley Rotor over 500 Steps
# ---------------------------------------------------------------------------


def test_07_complex_ext_cayley_rotor_3_5_4_5_exact_500_step_unit_norm() -> None:
    """Verify (3/5, 4/5) Cayley rotor conserves normSq == Fraction(1, 1) over 500 exact steps."""
    lam = ComplexExt(1, Fraction(1, 2)) / ComplexExt(1, Fraction(-1, 2))
    assert lam == ComplexExt(Fraction(3, 5), Fraction(4, 5))
    assert lam.norm_sq() == Fraction(1, 1)
    assert lam * lam == ComplexExt(Fraction(-7, 25), Fraction(24, 25))
    assert lam != CONE and lam != -CONE

    state = CONE
    z0 = ComplexExt(3, 4)  # normSq == 25
    for step in range(500):
        state = state * lam
        assert state.norm_sq() == Fraction(1, 1)
        assert (state * z0).norm_sq() == Fraction(25, 1)
        if step < 20:
            assert state != CONE  # Non-periodic infinite-order Pythagorean rotation!
    assert state.re.denominator == 5**500


# ---------------------------------------------------------------------------
# 8-11. PT-Symmetric Gain-Load Wireless Harvester Dimer (Exact + DOP853)
# ---------------------------------------------------------------------------


def test_08_pt_symmetric_dimer_unbroken_exact_eigenmodes_and_75w_load_power() -> None:
    """Verify unbroken PT dimer (G=3, Omega=4, kappa=5, omega_0=10) eigenmodes and P_load=75."""
    w0, g, omega_split, kappa = Fraction(10), Fraction(3), Fraction(4), Fraction(5)
    assert g * g + omega_split * omega_split == kappa * kappa == Fraction(25)

    h11 = ComplexExt(w0, -g)
    h12 = ComplexExt(kappa, 0)
    h22 = ComplexExt(w0, g)

    # Upper eigenmode at omega_+ = 14: (z1, z2) = (5, 4 + 3i)
    z1_p, z2_p = ComplexExt(5, 0), ComplexExt(4, 3)
    w_plus = ComplexExt.of_real(w0 + omega_split)
    assert w_plus == ComplexExt(14, 0)
    assert h11 * z1_p + h12 * z2_p == w_plus * z1_p
    assert h12 * z1_p + h22 * z2_p == w_plus * z2_p

    # Lower eigenmode at omega_- = 6: (z1, z2) = (5, -4 + 3i)
    z1_m, z2_m = ComplexExt(5, 0), ComplexExt(-4, 3)
    w_minus = ComplexExt.of_real(w0 - omega_split)
    assert w_minus == ComplexExt(6, 0)
    assert h11 * z1_m + h12 * z2_m == w_minus * z1_m
    assert h12 * z1_m + h22 * z2_m == w_minus * z2_m

    # PT symmetry invariance up to global unit-modulus phase & equal tank energy 25 == 25, P_load == 75
    for z1, z2 in ((z1_p, z2_p), (z1_m, z2_m)):
        assert z1.norm_sq() == z2.norm_sq() == Fraction(25)
        p_gain = g * z1.norm_sq()
        p_load = g * z2.norm_sq()
        assert p_gain == p_load == Fraction(75) > Fraction(0)


def test_09_pt_symmetric_dimer_dop853_unbroken_oscillation_conservation() -> None:
    """Integrate unbroken PT dimer i dz/dt = H z via DOP853 and verify |z1|^2=|z2|^2=25, P_load=75."""
    w0, g, kappa = 10.0, 3.0, 5.0
    # i * dz/dt = H z  <=>  dz/dt = -i H z:
    # dz1/dt = (-i*w0 - g) z1 - i*kappa z2
    # dz2/dt = -i*kappa z1 + (-i*w0 + g) z2
    # Wait: check H11 = 10 - 3i => -i * (10 - 3i) = -10i - 3 (loss tank 1), H22 = 10 + 3i => -10i + 3 (gain tank 2)!
    def pt_rhs(_t: float, y: np.ndarray) -> np.ndarray:
        z1 = y[0] + 1j * y[1]
        z2 = y[2] + 1j * y[3]
        dz1 = (-3.0 - 1j * w0) * z1 - 1j * kappa * z2
        dz2 = -1j * kappa * z1 + (3.0 - 1j * w0) * z2
        return np.array([dz1.real, dz1.imag, dz2.real, dz2.imag], dtype=np.float64)

    t_eval = np.linspace(0.0, 12.0, 241)
    y0 = np.array([5.0, 0.0, 4.0, 3.0], dtype=np.float64)
    sol = solve_ivp(pt_rhs, (0.0, 12.0), y0, t_eval=t_eval, method="DOP853", rtol=1e-12, atol=1e-14)
    assert sol.success

    z1_t = sol.y[0] + 1j * sol.y[1]
    z2_t = sol.y[2] + 1j * sol.y[3]
    e1_t = np.abs(z1_t) ** 2
    e2_t = np.abs(z2_t) ** 2
    p_load_t = g * e1_t

    assert np.allclose(e1_t, 25.0, rtol=0, atol=1e-9)
    assert np.allclose(e2_t, 25.0, rtol=0, atol=1e-9)
    assert np.allclose(p_load_t, 75.0, rtol=0, atol=1e-9)
    assert np.allclose(z1_t, 5.0 * np.exp(-1j * 14.0 * t_eval), rtol=0, atol=1e-9)


def test_10_pt_symmetric_exceptional_point_null_cone_and_dop853_secular_growth() -> None:
    """Verify Exceptional Point kappa=G=5 isotropic null-cone z1^2 + z2^2 = 0 & Jordan growth."""
    h11_ep = ComplexExt(10, -5)
    h12_ep = ComplexExt(5, 0)
    h22_ep = ComplexExt(10, 5)
    z1_ep = ComplexExt(5, 0)
    z2_ep = ComplexExt(0, 5)
    w_ep = ComplexExt(10, 0)

    assert h11_ep * z1_ep + h12_ep * z2_ep == w_ep * z1_ep
    assert h12_ep * z1_ep + h22_ep * z2_ep == w_ep * z2_ep
    # Non-ordered complex isotropic null cone z1^2 + z2^2 == 0 with positive total energy 50!
    assert z1_ep * z1_ep + z2_ep * z2_ep == CZERO
    assert z1_ep.norm_sq() + z2_ep.norm_sq() == Fraction(50) > Fraction(0)

    def ep_rhs(_t: float, y: np.ndarray) -> np.ndarray:
        z1 = y[0] + 1j * y[1]
        z2 = y[2] + 1j * y[3]
        dz1 = (-5.0 - 10.0j) * z1 - 5.0j * z2
        dz2 = -5.0j * z1 + (5.0 - 10.0j) * z2
        return np.array([dz1.real, dz1.imag, dz2.real, dz2.imag], dtype=np.float64)

    # 1) On coalesced EP eigenvector (5, 5i), energy stays constant at 50
    sol_eig = solve_ivp(
        ep_rhs,
        (0.0, 4.0),
        np.array([5.0, 0.0, 0.0, 5.0]),
        method="DOP853",
        rtol=1e-12,
        atol=1e-14,
    )
    assert sol_eig.success
    e_end = abs(sol_eig.y[0, -1] + 1j * sol_eig.y[1, -1]) ** 2 + abs(sol_eig.y[2, -1] + 1j * sol_eig.y[3, -1]) ** 2
    assert np.isclose(e_end, 50.0, atol=1e-9)

    # 2) Off the coalesced eigenvector (1, 0), Jordan block produces exact linear-in-t amplitude growth!
    # At EP: z1(t) = (1 - 5 t) e^{-10 i t}, z2(t) = (-5 i t) e^{-10 i t}
    t_pts = np.array([0.0, 0.5, 1.0, 2.0])
    sol_jor = solve_ivp(
        ep_rhs,
        (0.0, 2.0),
        np.array([1.0, 0.0, 0.0, 0.0]),
        t_eval=t_pts,
        method="DOP853",
        rtol=1e-12,
        atol=1e-14,
    )
    assert sol_jor.success
    z1_num = sol_jor.y[0] + 1j * sol_jor.y[1]
    z2_num = sol_jor.y[2] + 1j * sol_jor.y[3]
    assert np.allclose(z1_num, (1.0 - 5.0 * t_pts) * np.exp(-10.0j * t_pts), atol=1e-10)
    assert np.allclose(z2_num, (-5.0j * t_pts) * np.exp(-10.0j * t_pts), atol=1e-10)


def test_11_pt_symmetric_broken_regime_dop853_exponential_self_start() -> None:
    """Verify broken-PT dimer (G=5, kappa=3, gamma=4) exact growing eigenmode & DOP853 self-start."""
    w0, g, kappa, gamma = Fraction(10), Fraction(5), Fraction(3), Fraction(4)
    assert g * g - kappa * kappa == gamma * gamma == Fraction(16)

    # Exact complex-conjugate eigenvalue pair 10 + 4i (growing under -i H: rate +4) and 10 - 4i (decaying: rate -4)
    h11 = ComplexExt(w0, -g)
    h12 = ComplexExt(kappa, 0)
    h22 = ComplexExt(w0, g)
    lam_grow = ComplexExt(w0, gamma)  # 10 + 4i => -i * lam_grow = +4 - 10i
    v1_grow, v2_grow = ComplexExt(1, 0), ComplexExt(0, 3)
    assert h11 * v1_grow + h12 * v2_grow == lam_grow * v1_grow
    assert h12 * v1_grow + h22 * v2_grow == lam_grow * v2_grow

    def broken_rhs(_t: float, y: np.ndarray) -> np.ndarray:
        z1 = y[0] + 1j * y[1]
        z2 = y[2] + 1j * y[3]
        dz1 = (-5.0 - 10.0j) * z1 - 3.0j * z2
        dz2 = -3.0j * z1 + (5.0 - 10.0j) * z2
        return np.array([dz1.real, dz1.imag, dz2.real, dz2.imag], dtype=np.float64)

    seed = 1e-3
    t_end = 1.5
    sol = solve_ivp(
        broken_rhs,
        (0.0, t_end),
        np.array([seed, 0.0, 0.0, 3.0 * seed]),
        method="DOP853",
        rtol=1e-12,
        atol=1e-14,
    )
    assert sol.success
    e0 = 10.0 * (seed**2)
    e_final = abs(sol.y[0, -1] + 1j * sol.y[1, -1]) ** 2 + abs(sol.y[2, -1] + 1j * sol.y[3, -1]) ** 2
    assert np.isclose(e_final, e0 * math.exp(2.0 * 4.0 * t_end), rtol=1e-10, atol=1e-12)
    assert e_final > 1e5 * e0


# ---------------------------------------------------------------------------
# 12-14. Saturating Stuart-Landau / Van der Pol Harvester & Riccati Contraction
# ---------------------------------------------------------------------------


def test_12_stuart_landau_bjt_harvester_dop853_micro_seed_and_overshoot_lock() -> None:
    """Verify DOP853 convergence from 1e-3 micro-seed AND 5.0 overshoot onto |z_*|^2=4, P_load=16 mW."""
    g0, g_coil, g_load, beta, w0 = 10.0, 2.0, 4.0, 1.0, 15.0
    r_star = (g0 - g_coil - g_load) / beta
    assert r_star == 4.0

    # dz/dt = (0.5 * (G0 - G_coil - G_load - beta * |z|^2) + i * w0) * z
    # => d(|z|^2)/dt = (G0 - G_coil - G_load - beta * |z|^2) * |z|^2
    def sl_rhs(_t: float, y: np.ndarray) -> np.ndarray:
        z = y[0] + 1j * y[1]
        r_sq = y[0] * y[0] + y[1] * y[1]
        g_net = g0 - g_coil - g_load - beta * r_sq
        dz = (0.5 * g_net + 1j * w0) * z
        return np.array([dz.real, dz.imag], dtype=np.float64)

    for init_amp in (1e-3, 5.0):
        sol = solve_ivp(
            sl_rhs,
            (0.0, 12.0),
            np.array([init_amp, 0.0], dtype=np.float64),
            method="DOP853",
            rtol=1e-12,
            atol=1e-14,
        )
        assert sol.success
        r_final = float(sol.y[0, -1] ** 2 + sol.y[1, -1] ** 2)
        p_load_final = g_load * r_final
        assert np.isclose(r_final, 4.0, rtol=0, atol=1e-10)
        assert np.isclose(p_load_final, 16.0, rtol=0, atol=1e-10)


def test_13_stuart_landau_optimal_load_16mw_and_riccati_envelope_contraction() -> None:
    """Verify G_load_opt = 4 mS peak 16 mW optimality and exact discrete Riccati contraction."""
    g0, g_coil, beta = Fraction(10), Fraction(2), Fraction(1)
    g_opt = (g0 - g_coil) / Fraction(2)
    assert g_opt == Fraction(4)

    def steady_power(g_l: Fraction) -> Fraction:
        r_eq = (g0 - g_coil - g_l) / beta
        return g_l * r_eq

    assert steady_power(g_opt) == Fraction(16)
    assert steady_power(Fraction(2)) == Fraction(12) < Fraction(16)
    assert steady_power(Fraction(6)) == Fraction(12) < Fraction(16)
    for g_l in [Fraction(1, 2), Fraction(2), Fraction(7, 2), Fraction(4), Fraction(9, 2), Fraction(7)]:
        assert Fraction(16) - steady_power(g_l) == (g_l - Fraction(4)) ** 2 >= Fraction(0)

    # Exact discrete Riccati envelope map R_{n+1} = ((1 + gamma*R_*) R_n) / (1 + gamma*R_n)
    gamma = Fraction(1, 2)
    r_star = Fraction(4)
    factor = Fraction(1) + gamma * r_star  # 1 + 2 = 3

    # Micro-seed R_0 = 1/1000000 (< R_*) monotonically increases toward R_* = 4
    r_up = Fraction(1, 1_000_000)
    r_up_0 = r_up
    for n in range(1, 45):
        r_next = riccati_envelope_step(gamma, r_star, r_up)
        assert Fraction(0) < r_up < r_next < r_star
        assert Fraction(1) / r_next - Fraction(1) / r_star == (
            Fraction(1) / r_up_0 - Fraction(1) / r_star
        ) / (factor**n)
        r_up = r_next
    assert abs(float(r_up - r_star)) < 1e-13

    # Overshoot R_0 = 25 (> R_*) monotonically decreases toward R_* = 4
    r_dn = Fraction(25)
    r_dn_0 = r_dn
    for n in range(1, 35):
        r_next = riccati_envelope_step(gamma, r_star, r_dn)
        assert r_star < r_next < r_dn
        assert Fraction(1) / r_next - Fraction(1) / r_star == (
            Fraction(1) / r_dn_0 - Fraction(1) / r_star
        ) / (factor**n)
        r_dn = r_next
    assert abs(float(r_dn - r_star)) < 1e-13


def test_14_physical_van_der_pol_lc_bjt_tank_dop853_limit_cycle_crosscheck() -> None:
    """Cross-check physical 2nd-order LC + cubic BJT transconductance oscillator via DOP853."""
    # C dv/dt = -i_L + g_net * v - (beta_cubic / 3) * v^3,  L di_L/dt = v
    # For weak nonlinearity (C=1, L=1, w0=1), steady limit-cycle amplitude of v(t) ~ A cos(t)
    # satisfies g_net - (beta_cubic / 4) * A^2 = 0 => A^2 = 4 * g_net / beta_cubic = 4.0 (A = 2.0)
    g_net = 0.25
    beta_cubic = 0.25

    def vdp_rhs(_t: float, y: np.ndarray) -> np.ndarray:
        v, i_l = y[0], y[1]
        dv = -i_l + g_net * v - (beta_cubic / 3.0) * (v**3)
        di = v
        return np.array([dv, di], dtype=np.float64)

    for v0 in (1e-2, 4.5):
        sol = solve_ivp(
            vdp_rhs,
            (0.0, 140.0),
            np.array([v0, 0.0]),
            t_eval=np.linspace(120.0, 140.0, 800),
            method="DOP853",
            rtol=1e-12,
            atol=1e-14,
        )
        assert sol.success
        peak_v = float(np.max(np.abs(sol.y[0])))
        assert 1.98 < peak_v < 2.03


# ---------------------------------------------------------------------------
# 15-17. Galois-Conjugate 2*omega_0 Parametric Varactor Harvester & Gain
# ---------------------------------------------------------------------------


def test_15_galois_conjugate_2w0_parametric_squeezed_quadratures_and_iff() -> None:
    """Verify exact squeezed-quadrature decomposition, 3-regime trichotomy, and B176_06 power."""
    assert CI.conj() == -CI and CI.conj() != CI

    # B176_06 bench witness: G = 2, eta = 5 on V_+ = (1, 1) and V_- = (1, -1)
    v_plus = ComplexExt(1, 1)
    v_minus = ComplexExt(1, -1)
    assert param_current(2, 0, 5, v_plus) == ComplexExt(-3, -3)
    assert param_absorbed_power(2, 0, 5, v_plus) == Fraction(-6) < Fraction(0)
    assert param_generated_power(2, 0, 5, v_plus) == Fraction(6) > Fraction(0)

    assert param_current(2, 0, 5, v_minus) == ComplexExt(7, -7)
    assert param_absorbed_power(2, 0, 5, v_minus) == Fraction(14) > Fraction(0)

    # Verify detuning invariance and master squeezed-quadrature identity across arbitrary V, B
    samples = [
        ComplexExt(1, 1),
        ComplexExt(1, -1),
        ComplexExt(3, 4),
        ComplexExt(Fraction(-5, 2), Fraction(7, 3)),
    ]
    for g, eta in [(Fraction(5), Fraction(2)), (Fraction(4), Fraction(4)), (Fraction(2), Fraction(5))]:
        for b in [Fraction(0), Fraction(-3), Fraction(11, 4)]:
            for v in samples:
                p_abs = param_absorbed_power(g, b, eta, v)
                assert p_abs == param_absorbed_power(g, 0, eta, v)
                assert p_abs == g * v.norm_sq() - 2 * eta * (v.re * v.im)
                assert (
                    2 * p_abs
                    == (g - eta) * ((v.re + v.im) ** 2) + (g + eta) * ((v.re - v.im) ** 2)
                )
                if eta < g:
                    assert p_abs > Fraction(0)
                elif eta == g:
                    assert p_abs == g * ((v.re - v.im) ** 2) >= Fraction(0)
                    assert (p_abs == Fraction(0)) == (v.re == v.im)


def test_16_parametric_arnold_tongue_stationary_mode_and_dop853_subharmonic_dynamics() -> None:
    """Verify Arnold-tongue boundary eta^2 = G^2 + B^2 stationary mode <B+eta, G> & DOP853 ODE."""
    g, b, eta = Fraction(3), Fraction(4), Fraction(5)
    assert g * g + b * b - eta * eta == Fraction(0)

    v_osc = ComplexExt(b + eta, g)  # <9, 3>
    assert v_osc == ComplexExt(9, 3) != CZERO
    assert param_current(g, b, eta, v_osc) == CZERO
    assert 2 * eta * (v_osc.re * v_osc.im) == g * v_osc.norm_sq() == Fraction(270)
    assert param_absorbed_power(g, b, eta, v_osc) == Fraction(0)

    # Rotating-frame parametric envelope ODE: dV/dt = -paramCurrent(G, B, eta, V)
    def make_env_rhs(eta_val: float):
        def rhs(_t: float, y: np.ndarray) -> np.ndarray:
            vx, vy = y[0], y[1]
            # paramCurrent = <G*vx - (B+eta)*vy, (B-eta)*vx + G*vy>
            ix = 3.0 * vx - (4.0 + eta_val) * vy
            iy = (4.0 - eta_val) * vx + 3.0 * vy
            return np.array([-ix, -iy], dtype=np.float64)

        return rhs

    # 1) Sub-threshold inside Arnold stability region (eta = 4 < 5): decays to 0
    sol_sub = solve_ivp(make_env_rhs(4.0), (0.0, 5.0), np.array([9.0, 3.0]), method="DOP853", rtol=1e-12, atol=1e-14)
    assert sol_sub.success and np.linalg.norm(sol_sub.y[:, -1]) < 5e-4

    # 2) Exactly on Arnold-tongue boundary (eta = 5): V_osc = (9, 3) is an exact stationary equilibrium!
    sol_bnd = solve_ivp(make_env_rhs(5.0), (0.0, 5.0), np.array([9.0, 3.0]), method="DOP853", rtol=1e-12, atol=1e-14)
    assert sol_bnd.success and np.allclose(sol_bnd.y[:, -1], [9.0, 3.0], atol=1e-12)

    # 3) Inside Arnold instability tongue (eta = 6 > 5): unstable eigenvalue lambda_+ = sqrt(eta^2 - B^2) - G = sqrt(20) - 3 > 0!
    lam_arnold = math.sqrt(6.0**2 - 4.0**2) - 3.0
    v_eig_plus = np.array([4.0 + 6.0, math.sqrt(20.0)], dtype=np.float64)
    y0_sup = 1e-3 * (v_eig_plus / np.linalg.norm(v_eig_plus))
    sol_sup = solve_ivp(make_env_rhs(6.0), (0.0, 6.0), y0_sup, method="DOP853", rtol=1e-12, atol=1e-14)
    assert sol_sup.success
    assert np.isclose(np.linalg.norm(sol_sup.y[:, -1]), 1e-3 * math.exp(lam_arnold * 6.0), rtol=1e-10, atol=1e-12)
    assert np.linalg.norm(sol_sup.y[:, -1]) > 5.0


def test_17_parametric_phase_conjugate_scattering_bogoliubov_and_9x_reflection_gain() -> None:
    """Verify phase-conjugate scattering (S11, S_PC), SU(1,1) unitarity, and Gamma_+^2 = 9 > 1."""
    # 1) Lossless Bogoliubov SU(1,1) unitarity (G = 0, G0 = 5, eta = 3): |S11|^2 - |S_PC|^2 == 1
    g0_u, eta_u = Fraction(5), Fraction(3)
    d_u = g0_u * g0_u - eta_u * eta_u
    s11_u = ComplexExt((g0_u * g0_u + eta_u * eta_u) / d_u, 0)
    spc_u = ComplexExt(0, (2 * g0_u * eta_u) / d_u)
    assert s11_u.norm_sq() - spc_u.norm_sq() == Fraction(1)
    assert s11_u.norm_sq() == Fraction(289, 64) > Fraction(1)

    # 2) B176_06 over-unity reflection witness: G0 = 6, G = 2, eta = 5 => Gamma_+ = 3, Gamma_+^2 = 9 > 1
    g0, g, eta = Fraction(6), Fraction(2), Fraction(5)
    denom = (g0 + g) ** 2 - eta * eta  # 64 - 25 = 39
    s11 = ComplexExt((g0 * g0 - g * g + eta * eta) / denom, 0)  # 57/39 = 19/13
    spc = ComplexExt(0, (2 * g0 * eta) / denom)  # 60/39 i = 20/13 i
    gamma_plus = (g0 + (eta - g)) / (g0 - (eta - g))
    gamma_minus = (g0 - (g + eta)) / (g0 + (g + eta))
    assert gamma_plus == Fraction(3) and gamma_plus * gamma_plus == Fraction(9) > Fraction(1)
    assert gamma_minus == Fraction(-1, 13) and gamma_minus * gamma_minus == Fraction(1, 169) < Fraction(1)

    a_plus = ComplexExt(1, 1)
    b_plus = s11 * a_plus + spc * a_plus.conj()
    assert b_plus == ComplexExt.of_real(gamma_plus) * a_plus == ComplexExt(3, 3)
    assert ComplexExt.of_real(g0) * (a_plus - b_plus) == param_current(g, 0, eta, a_plus + b_plus)
    assert b_plus.norm_sq() == 9 * a_plus.norm_sq()
    assert g0 * (b_plus.norm_sq() - a_plus.norm_sq()) == param_generated_power(g, 0, eta, a_plus + b_plus) == Fraction(96)

    # 3) Part 6 integer-wave witness: G0 = 5, G = 1, eta = 3, a_in = <3, 3> => b_out = <7, 7>, P_gen = 400
    a_p6 = ComplexExt(3, 3)
    b_p6 = ComplexExt(7, 7)
    assert ComplexExt.of_real(5) * (a_p6 - b_p6) == param_current(1, 0, 3, a_p6 + b_p6)
    assert a_p6.norm_sq() == Fraction(18) and b_p6.norm_sq() == Fraction(98)
    assert Fraction(5) * (b_p6.norm_sq() - a_p6.norm_sq()) == param_generated_power(1, 0, 3, a_p6 + b_p6) == Fraction(400)


# ---------------------------------------------------------------------------
# 18-19. Inductorless Chiral Gyrator-C Quadrature Ring (DOP853 + Exact)
# ---------------------------------------------------------------------------


def test_18_chiral_gyrator_c_synthetic_inductance_and_dop853_quadrature_ring() -> None:
    """Verify inductorless gyrator-C (omega_0=g_m/C, L_eff=C/g_m^2) zero-ripple 2-phase vs 1-phase dropout."""
    gm = Fraction(2)
    c_val = Fraction(1)
    l_eff = c_val / (gm * gm)
    w0 = gm / c_val
    assert l_eff == Fraction(1, 4) > Fraction(0)
    assert w0 == Fraction(2) > Fraction(0)
    assert l_eff * c_val * (w0 * w0) == Fraction(1)

    for v1, v2 in [(Fraction(3), Fraction(4)), (Fraction(-7, 2), Fraction(5, 3))]:
        assert v1 * (gm * v2) + v2 * (-(gm * v1)) == Fraction(0)

    # Integrate stabilized inductorless gyrator-C quadrature ring via DOP853:
    # C dv1/dt = -gm * v2 + 0.5 * (G0 - G_load - beta*(v1^2 + v2^2)) * v1
    # C dv2/dt = +gm * v1 + 0.5 * (G0 - G_load - beta*(v1^2 + v2^2)) * v2
    # with gm=2, C=1, G_load=2, G0=27, beta=1 => r_*^2 = 25, polyphase P_load = G_load * r_*^2 = 50!
    g_load = 2.0
    g0_ring = 27.0
    beta_ring = 1.0

    def gyrator_rhs(_t: float, y: np.ndarray) -> np.ndarray:
        v1, v2 = y[0], y[1]
        r_sq = v1 * v1 + v2 * v2
        gain = 0.5 * (g0_ring - g_load - beta_ring * r_sq)
        dv1 = -2.0 * v2 + gain * v1
        dv2 = 2.0 * v1 + gain * v2
        return np.array([dv1, dv2], dtype=np.float64)

    t_eval = np.linspace(4.0, 4.0 + 2.0 * math.pi, 1000)
    sol = solve_ivp(
        gyrator_rhs,
        (0.0, 4.0 + 2.0 * math.pi),
        np.array([0.2, 0.0], dtype=np.float64),
        t_eval=t_eval,
        method="DOP853",
        rtol=1e-12,
        atol=1e-14,
    )
    assert sol.success

    v1_t, v2_t = sol.y[0], sol.y[1]
    p_2phase = g_load * (v1_t**2 + v2_t**2)
    p_1phase = g_load * (v1_t**2)

    # Zero-ripple constant polyphase power == 50.0, while single-phase drops to ~0 twice per cycle!
    assert np.allclose(p_2phase, 50.0, rtol=0, atol=1e-9)
    assert float(np.max(p_2phase) - np.min(p_2phase)) < 1e-9
    assert float(np.min(p_1phase)) < 1e-3
    assert float(np.max(p_1phase)) > 49.99


def test_19_gyrator_quadrature_four_phase_discrete_orbit_closure() -> None:
    """Verify exact 4-phase I-rotation orbit closure <3,4> -> <-4,3> -> <-3,-4> -> <4,-3> -> <3,4>."""
    g_load = Fraction(2)
    q0 = ComplexExt(3, 4)
    q1 = CI * q0
    q2 = CI * q1
    q3 = CI * q2
    assert (q1, q2, q3, CI * q3) == (
        ComplexExt(-4, 3),
        ComplexExt(-3, -4),
        ComplexExt(4, -3),
        q0,
    )
    for q in (q0, q1, q2, q3):
        assert q.norm_sq() == Fraction(25)
        assert g_load * q.norm_sq() == Fraction(50)

    # Equal-energy axis-aligned orbit exhibits 100% single-phase dropout 50 -> 0 -> 50 -> 0
    s0 = ComplexExt(5, 0)
    s_orbit = [s0, CI * s0, CI * CI * s0, CI * CI * CI * s0]
    p_single = [g_load * (s.re * s.re) for s in s_orbit]
    assert p_single == [Fraction(50), Fraction(0), Fraction(50), Fraction(0)]


# ---------------------------------------------------------------------------
# 20-21. First-Law Coupled Reservoir + Tank Telescoping Accounting
# ---------------------------------------------------------------------------


def test_20_first_law_sealed_closed_box_energy_ceiling_accounting() -> None:
    """Verify P_amb = 0 sealed closed-box ceiling W_load(N) <= E_tank(0) + E_res(0) = 10 mJ."""
    e_tank = Fraction(4)
    e_res = Fraction(6)
    e_init = e_tank + e_res
    assert e_init == Fraction(10)

    g_coil, g_load = Fraction(2), Fraction(4)
    w_coil, w_load = Fraction(0), Fraction(0)

    # Run 1000 sealed steps (P_amb = 0) draining onboard reservoir and then decaying tank passively
    for step in range(1000):
        # Pump draws at most half of remaining reservoir per step
        d_pump = e_res * Fraction(1, 20)
        e_avail = e_tank + d_pump
        # Passive fraction dissipated into coil + load
        d_loss = e_avail * Fraction(1, 10)
        d_coil = d_loss * (g_coil / (g_coil + g_load))
        d_load = d_loss * (g_load / (g_coil + g_load))

        e_res_next = e_res - d_pump
        e_tank_next = e_tank + d_pump - (d_coil + d_load)
        assert e_res_next >= Fraction(0) and e_tank_next >= Fraction(0)

        w_coil += d_coil
        w_load += d_load
        e_res, e_tank = e_res_next, e_tank_next

        # Exact First-Law telescoping balance at every step
        assert ((e_tank + e_res) - e_init) + (w_coil + w_load) == Fraction(0)
        assert w_load <= e_init == Fraction(10)

    assert w_load < Fraction(10) < Fraction(16000)


def test_21_first_law_open_ambient_replenished_homeostasis_1600x_overtake() -> None:
    """Verify open ambient-replenished homeostasis delivers W_load(1000) = 1600 * E_init > E_init."""
    z = ComplexExt(2, 0)  # |z|^2 = 4 => E_tank = 4 mJ
    lam = ComplexExt(Fraction(3, 5), Fraction(4, 5))
    e_res = Fraction(6)  # E_init = 4 + 6 = 10 mJ
    e_init = z.norm_sq() + e_res
    e_seed = Fraction(1, 100)
    assert e_init == Fraction(10)

    g_coil, g_load = Fraction(2), Fraction(4)
    p_amb = Fraction(24)  # Replenishes (G_coil + G_load) * |z_*|^2 = 6 * 4 = 24 mW
    w_coil, w_load, w_amb = Fraction(0), Fraction(0), Fraction(0)

    for _ in range(1000):
        z_next = lam * z
        assert z_next.norm_sq() == Fraction(4)
        d_coil = g_coil * z.norm_sq()  # 8 mJ
        d_load = g_load * z.norm_sq()  # 16 mJ
        d_pump = (z_next.norm_sq() - z.norm_sq()) + d_coil + d_load  # 24 mJ
        e_res_next = e_res + p_amb - d_pump

        w_coil += d_coil
        w_load += d_load
        w_amb += p_amb
        z, e_res = z_next, e_res_next

        # Homeostasis & exact open First-Law conservation
        assert z.norm_sq() == Fraction(4) and e_res == Fraction(6)
        assert ((z.norm_sq() + e_res) - e_init) + (w_coil + w_load) == w_amb

    assert w_load == Fraction(16000)
    assert w_load == 1600 * e_init > e_init
    assert w_load == 1_600_000 * e_seed > e_seed


# ---------------------------------------------------------------------------
# 22-24. High-Q Conjugate-Matched Rectenna (26x & 9/5x Boosts + Kurokawa)
# ---------------------------------------------------------------------------


def test_22_high_q10_conjugate_rectenna_26x_power_multiplication_and_kurokawa_match() -> None:
    """Verify Q_s = 10 reactive source (Z_s = 5 + 50i) 26x conjugate boost and Gamma_pw == 0."""
    z_s = ComplexExt(5, 50)
    v_s = ComplexExt(10, 0)
    q_s = z_s.im / z_s.re
    assert q_s == Fraction(10)

    z_res = ComplexExt(5, 0)
    z_conj = z_s.conj()  # 5 - 50i

    p_res = harvested_load_power(v_s, z_s, z_res)
    p_conj = harvested_load_power(v_s, z_s, z_conj)
    assert p_res == Fraction(5, 26)
    assert p_conj == Fraction(5)
    assert p_conj == 26 * p_res == (1 + (q_s * q_s) / Fraction(4)) * p_res
    assert kurokawa_gamma_pw(z_conj, z_s) == CZERO


def test_23_pythagorean_5_12_13_rectenna_9_over_5_boost_over_all_real_resistors() -> None:
    """Verify Z_s = 5 + 12i conjugate load (9 W) beats optimal real R_L = |Z_s| = 13 Ohm (5 W) by 9/5x."""
    z_s = ComplexExt(5, 12)
    v_s = ComplexExt(12, 6)
    assert z_s.norm_sq() == Fraction(13) ** 2 == Fraction(169)
    assert v_s.norm_sq() == Fraction(180)

    z_conj = z_s.conj()  # 5 - 12i
    assert kurokawa_gamma_pw(z_conj, z_s) == CZERO

    p_conj = harvested_load_power(v_s, z_s, z_conj)
    p_real_opt = harvested_load_power(v_s, z_s, ComplexExt.of_real(13))
    assert p_conj == Fraction(9)
    assert p_real_opt == Fraction(5)
    assert p_conj / p_real_opt == Fraction(9, 5) == (Fraction(13) + z_s.re) / (2 * z_s.re)

    # Every real resistor R in Q satisfies P_real(R) <= 5 < 9, with equality uniquely at R = 13
    for r_val in [
        Fraction(0),
        Fraction(1),
        Fraction(5),
        Fraction(25, 2),
        Fraction(13),
        Fraction(27, 2),
        Fraction(50),
        Fraction(500),
    ]:
        p_r = harvested_load_power(v_s, z_s, ComplexExt.of_real(r_val))
        assert p_r <= Fraction(5) < p_conj
        assert (p_r == Fraction(5)) == (r_val == Fraction(13))


def test_24_kurokawa_power_wave_identity_one_minus_gamma_sq() -> None:
    """Verify universal Kurokawa identity P_load / P_avail == 1 - |Gamma_pw|^2 across complex loads."""
    z_s = ComplexExt(5, 12)
    v_s = ComplexExt(12, 6)
    p_avail = v_s.norm_sq() / (4 * z_s.re)
    assert p_avail == Fraction(9)

    loads = [
        z_s.conj(),  # Conjugate match: Gamma_pw = 0
        ComplexExt(13, 0),  # Best real resistor
        ComplexExt(5, 0),  # R_s resistive load
        ComplexExt(0, -12),  # Lossless reactive load: |Gamma_pw|^2 = 1 => P_load = 0
        ComplexExt(20, -7),  # General passive load
        ComplexExt(-2, -12),  # Active negative-R load: |Gamma_pw|^2 > 1 => P_load < 0
    ]
    for z_l in loads:
        g_pw = kurokawa_gamma_pw(z_l, z_s)
        p_l = harvested_load_power(v_s, z_s, z_l)
        assert p_l / p_avail == Fraction(1) - g_pw.norm_sq()
        assert (g_pw.norm_sq() < Fraction(1)) == (z_l.re > Fraction(0))
        assert (g_pw.norm_sq() == Fraction(1)) == (z_l.re == Fraction(0))


if __name__ == "__main__":
    raise SystemExit(pytest.main(["-v", __file__, *sys.argv[1:]]))
