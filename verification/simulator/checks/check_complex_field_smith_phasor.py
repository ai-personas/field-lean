#!/usr/bin/env python3
"""Module 175 Exact Gaussian-Rational Q(i) & Complex Phasor / Smith-Chart Oracle.

Self-contained pytest-compatible verification suite for AxiomaticCircuits v175
(`NonOrderedField K` & `ComplexExt F`), combining exact arbitrary-precision
rational arithmetic over Q(i) (`fractions.Fraction`) with `numpy.complex128`
numerical cross-checks across all algebraic, cohomological, immittance,
Boucherot gyrator, and RF Smith-chart scattering theorems.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import sys
from typing import Sequence

import numpy as np
import pytest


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
        """Total constructive multiplicative inverse: inv(0) == 0 without branching."""
        nsq = self.norm_sq()
        if nsq == 0:
            # In Lean's total OrderedField division where 0 / 0 = 0 * inv(0) = 0,
            # ⟨0 / 0, (-0) / 0⟩ evaluates identically to ⟨0, 0⟩.
            return ComplexExt(0, 0)
        return ComplexExt(self.re / nsq, (-self.im) / nsq)

    def __truediv__(self, other: ComplexExt) -> ComplexExt:
        return self * other.inv()

    def to_complex128(self) -> np.complex128:
        return np.complex128(complex(float(self.re), float(self.im)))


ZERO = ComplexExt.zero()
ONE = ComplexExt.one()
IMAG = ComplexExt.I()


def csum(items: Sequence[ComplexExt]) -> ComplexExt:
    acc = ZERO
    for item in items:
        acc = acc + item
    return acc


def cramer_solve_2x2(
    a11: ComplexExt,
    a12: ComplexExt,
    a21: ComplexExt,
    a22: ComplexExt,
    b1: ComplexExt,
    b2: ComplexExt,
) -> tuple[ComplexExt, ComplexExt, ComplexExt]:
    """Exact 2x2 Cramer solver over ComplexExt(Fraction)."""
    det = a11 * a22 - a12 * a21
    assert det != ZERO, "Singular 2x2 matrix over Q(i)"
    x1 = (b1 * a22 - a12 * b2) / det
    x2 = (a11 * b2 - b1 * a21) / det
    return det, x1, x2


def mobius_eval(
    mat: tuple[ComplexExt, ComplexExt, ComplexExt, ComplexExt],
    z: ComplexExt,
) -> ComplexExt:
    a, b, c, d = mat
    den = c * z + d
    assert den != ZERO
    return (a * z + b) / den


def mat2_mul(
    m1: tuple[ComplexExt, ComplexExt, ComplexExt, ComplexExt],
    m2: tuple[ComplexExt, ComplexExt, ComplexExt, ComplexExt],
) -> tuple[ComplexExt, ComplexExt, ComplexExt, ComplexExt]:
    a1, b1, c1, d1 = m1
    a2, b2, c2, d2 = m2
    return (
        a1 * a2 + b1 * c2,
        a1 * b2 + b1 * d2,
        c1 * a2 + d1 * c2,
        c1 * b2 + d1 * d2,
    )


def mat2_det(
    m: tuple[ComplexExt, ComplexExt, ComplexExt, ComplexExt],
) -> ComplexExt:
    a, b, c, d = m
    return a * d - b * c


def smith_gamma(z: ComplexExt, z0: Scalar) -> ComplexExt:
    z0_c = ComplexExt.of_real(z0)
    return (z - z0_c) / (z + z0_c)


def inverse_cayley_impedance(gamma: ComplexExt, z0: Scalar) -> ComplexExt:
    return ComplexExt.of_real(z0) * ((ONE + gamma) / (ONE - gamma))


def parallel_impedance(z1: ComplexExt, z2: ComplexExt) -> ComplexExt:
    return (z1.inv() + z2.inv()).inv()


# ---------------------------------------------------------------------------
# 1. Ring Laws, Conjugation Automorphism & Universal Impossibility of Ordering
# ---------------------------------------------------------------------------


def test_01_complex_ext_ring_conj_automorphism_and_no_ordering() -> None:
    """Verify Q(i) commutative ring laws, I^2 = -1, conj automorphism, and no Q-ordering."""
    assert IMAG * IMAG == -ONE
    assert IMAG * IMAG * IMAG == -IMAG
    assert IMAG * IMAG * IMAG * IMAG == ONE

    samples = [
        ComplexExt(0, 0),
        ComplexExt(1, 0),
        ComplexExt(0, 1),
        ComplexExt(3, 4),
        ComplexExt(-5, 12),
        ComplexExt(Fraction(7, 3), Fraction(-11, 5)),
        ComplexExt(Fraction(-2, 9), Fraction(-4, 7)),
    ]
    for z in samples:
        assert z + ZERO == z
        assert z * ONE == z
        assert z + (-z) == ZERO
        assert z.conj().conj() == z
        assert z * z.conj() == ComplexExt.of_real(z.norm_sq())
        # Ordered base field Q has sq(q) >= 0, so q^2 != -1 for every rational q
        assert z.re * z.re != Fraction(-1)
        assert z.re * z.re + z.im * z.im >= 0
        for w in samples:
            assert z + w == w + z
            assert z * w == w * z
            assert (z + w).conj() == z.conj() + w.conj()
            assert (z * w).conj() == z.conj() * w.conj()
            for u in samples[:4]:
                assert (z + w) + u == z + (w + u)
                assert (z * w) * u == z * (w * u)
                assert z * (w + u) == z * w + z * u


# ---------------------------------------------------------------------------
# 2. Total Division-by-normSq Multiplicative Inverse & Pythagorean Witnesses
# ---------------------------------------------------------------------------


def test_02_total_division_by_normsq_pythagorean_inverses_and_inv_zero() -> None:
    """Verify total inverse inv(0)=0 and Pythagorean (3,4,5), (1,1), (5,12,13) witnesses."""
    assert ZERO.inv() == ZERO
    assert ONE.inv() == ONE
    assert IMAG.inv() == -IMAG

    # Theorem 10.1 exact witnesses
    z34 = ComplexExt(3, 4)
    assert z34.norm_sq() == Fraction(25)
    assert z34.inv() == ComplexExt(Fraction(3, 25), Fraction(-4, 25))
    assert z34 * z34.inv() == ONE
    assert z34.inv() * z34 == ONE
    assert z34.inv().norm_sq() == Fraction(1, 25)

    z11 = ComplexExt(1, 1)
    assert z11.norm_sq() == Fraction(2)
    assert z11.inv() == ComplexExt(Fraction(1, 2), Fraction(-1, 2))
    assert z11 * z11.inv() == ONE
    assert z11.inv() * z11 == ONE
    assert z11.inv().norm_sq() == Fraction(1, 2)

    z5_12 = ComplexExt(5, 12)
    assert z5_12.norm_sq() == Fraction(169)
    assert z5_12.inv() == ComplexExt(Fraction(5, 169), Fraction(-12, 169))
    assert z5_12 * z5_12.inv() == ONE
    assert z5_12.inv() * z5_12 == ONE
    assert z5_12.inv().norm_sq() == Fraction(1, 169)

    z8_15 = ComplexExt(8, -15)
    assert z8_15.norm_sq() == Fraction(289)
    assert z8_15.inv() == ComplexExt(Fraction(8, 289), Fraction(15, 289))
    assert z8_15 * z8_15.inv() == ONE

    for z in (z34, z11, z5_12, z8_15):
        assert np.isclose(z.inv().to_complex128(), 1.0 / z.to_complex128(), rtol=0, atol=1e-15)


# ---------------------------------------------------------------------------
# 3. Brahmagupta-Fibonacci Norm Multiplicativity & NonOrderedField Identities
# ---------------------------------------------------------------------------


def test_03_brahmagupta_fibonacci_multiplicative_normsq_and_field_axioms() -> None:
    """Verify |z*w|^2 = |z|^2 * |w|^2, inv(z*w) = inv(w)*inv(z), and conj(inv(z)) = inv(conj(z))."""
    nonzero_pts = [
        ComplexExt(3, 4),
        ComplexExt(1, 1),
        ComplexExt(5, 12),
        ComplexExt(-2, 7),
        ComplexExt(Fraction(3, 5), Fraction(-4, 5)),
        ComplexExt(Fraction(-11, 4), Fraction(5, 6)),
    ]
    for z in nonzero_pts:
        assert z.inv().inv() == z
        assert z.conj().inv() == z.inv().conj()
        assert z.inv().norm_sq() == Fraction(1, 1) / z.norm_sq()
        for w in nonzero_pts:
            prod = z * w
            quot = z / w
            assert prod.norm_sq() == z.norm_sq() * w.norm_sq()
            assert quot.norm_sq() == z.norm_sq() / w.norm_sq()
            assert prod.inv() == w.inv() * z.inv()
            assert quot * w == z
            assert np.isclose(quot.to_complex128(), z.to_complex128() / w.to_complex128(), atol=1e-14)


# ---------------------------------------------------------------------------
# 4. 2x2 Cramer Unique Solvability over ComplexExt(Fraction)
# ---------------------------------------------------------------------------


def test_04_cramer_2x2_unique_solvability_over_gaussian_rationals() -> None:
    """Verify exact 2x2 Cramer linear system solve and uniqueness over Q(i) vs numpy.linalg.solve."""
    systems = [
        (
            ComplexExt(4, 3),
            ComplexExt(-1, 2),
            ComplexExt(-1, -2),
            ComplexExt(5, -1),
            ComplexExt(10, 5),
            ComplexExt(-3, 8),
        ),
        (
            ComplexExt(Fraction(5, 2), Fraction(3, 4)),
            ComplexExt(Fraction(-2, 3), Fraction(1, 2)),
            ComplexExt(Fraction(1, 3), Fraction(-7, 5)),
            ComplexExt(Fraction(4, 3), Fraction(9, 2)),
            ComplexExt(7, -4),
            ComplexExt(Fraction(11, 2), Fraction(5, 3)),
        ),
    ]
    for a11, a12, a21, a22, b1, b2 in systems:
        det, x1, x2 = cramer_solve_2x2(a11, a12, a21, a22, b1, b2)
        assert det != ZERO
        # Direct residual check A x == b
        assert a11 * x1 + a12 * x2 == b1
        assert a21 * x1 + a22 * x2 == b2

        # Left-inverse uniqueness check: if A y == b then y == (x1, x2)
        inv11, inv12 = a22 / det, (-a12) / det
        inv21, inv22 = (-a21) / det, a11 / det
        assert inv11 * a11 + inv12 * a21 == ONE
        assert inv11 * a12 + inv12 * a22 == ZERO
        assert inv21 * a11 + inv22 * a21 == ZERO
        assert inv21 * a12 + inv22 * a22 == ONE
        assert inv11 * b1 + inv12 * b2 == x1
        assert inv21 * b1 + inv22 * b2 == x2

        # Cross-check with numpy.linalg.solve
        mat_np = np.array(
            [[a11.to_complex128(), a12.to_complex128()], [a21.to_complex128(), a22.to_complex128()]],
            dtype=np.complex128,
        )
        rhs_np = np.array([b1.to_complex128(), b2.to_complex128()], dtype=np.complex128)
        sol_np = np.linalg.solve(mat_np, rhs_np)
        assert np.allclose(sol_np, [x1.to_complex128(), x2.to_complex128()], atol=1e-13)


# ---------------------------------------------------------------------------
# 5. GL(2, Q(i)) Mobius Composition Closure & Adjugate Inversion
# ---------------------------------------------------------------------------


def test_05_gl2_mobius_fractional_linear_composition_and_inversion() -> None:
    """Verify GL(2, Q(i)) Mobius composition M_A(M_B(z)) == M_{AB}(z) and inverse recovery."""
    m_a = (
        ComplexExt(2, 1),
        ComplexExt(3, -1),
        ComplexExt(1, -1),
        ComplexExt(4, 2),
    )
    m_b = (
        ComplexExt(1, 2),
        ComplexExt(-2, 3),
        ComplexExt(Fraction(1, 2), Fraction(1, 3)),
        ComplexExt(3, -2),
    )
    assert mat2_det(m_a) != ZERO
    assert mat2_det(m_b) != ZERO

    m_ab = mat2_mul(m_a, m_b)
    assert mat2_det(m_ab) == mat2_det(m_a) * mat2_det(m_b)

    # Adjugate of m_a induces the exact inverse Mobius transformation
    adj_a = (m_a[3], -m_a[1], -m_a[2], m_a[0])

    test_points = [
        ComplexExt(0, 0),
        ComplexExt(1, 0),
        ComplexExt(0, 1),
        ComplexExt(3, -4),
        ComplexExt(Fraction(5, 7), Fraction(9, 4)),
    ]
    for z in test_points:
        w_b = mobius_eval(m_b, z)
        lhs = mobius_eval(m_a, w_b)
        rhs = mobius_eval(m_ab, z)
        assert lhs == rhs
        assert mobius_eval(adj_a, mobius_eval(m_a, z)) == z

        # Numpy 2x2 matrix product cross-check
        ma_np = np.array(
            [[m_a[0].to_complex128(), m_a[1].to_complex128()], [m_a[2].to_complex128(), m_a[3].to_complex128()]]
        )
        mb_np = np.array(
            [[m_b[0].to_complex128(), m_b[1].to_complex128()], [m_b[2].to_complex128(), m_b[3].to_complex128()]]
        )
        mab_np = ma_np @ mb_np
        num_np = mab_np[0, 0] * z.to_complex128() + mab_np[0, 1]
        den_np = mab_np[1, 0] * z.to_complex128() + mab_np[1, 1]
        assert np.isclose(rhs.to_complex128(), num_np / den_np, atol=1e-13)


# ---------------------------------------------------------------------------
# 6 & 7. Underdamped RLC Conjugate Poles, Vieta Relations & Resolvent Partial Fractions
# ---------------------------------------------------------------------------


def test_06_underdamped_rlc_conjugate_poles_and_vieta_identities() -> None:
    """Verify P(s) = s^2 + 6s + 25 has no real roots, poles s_+- = -3 +- 4i, Vieta & Q/zeta laws."""
    alpha = Fraction(3)
    omega_d = Fraction(4)
    omega_0 = Fraction(5)
    assert omega_0 * omega_0 == alpha * alpha + omega_d * omega_d

    def p_real(x: Fraction) -> Fraction:
        return x * x + 2 * alpha * x + (alpha * alpha + omega_d * omega_d)

    def p_complex(s: ComplexExt) -> ComplexExt:
        return (
            s * s
            + ComplexExt.of_real(2 * alpha) * s
            + ComplexExt.of_real(alpha * alpha + omega_d * omega_d)
        )

    # Strictly positive and root-free across real/rational axis; negative discriminant -64 < 0
    disc = (2 * alpha) ** 2 - 4 * (alpha * alpha + omega_d * omega_d)
    assert disc == -4 * (omega_d * omega_d) == Fraction(-64) < 0
    for q in [Fraction(-10), Fraction(-3), Fraction(-7, 2), Fraction(0), Fraction(5, 3), Fraction(12)]:
        assert p_real(q) == (q + alpha) ** 2 + omega_d**2 >= Fraction(16) > 0
        assert p_complex(ComplexExt.of_real(q)) == ComplexExt.of_real(p_real(q)) != ZERO

    s_plus = ComplexExt(-alpha, omega_d)  # -3 + 4i
    s_minus = ComplexExt(-alpha, -omega_d)  # -3 - 4i
    assert s_plus == ComplexExt(-3, 4)
    assert s_minus == ComplexExt(-3, -4)
    assert s_plus.conj() == s_minus
    assert p_complex(s_plus) == ZERO
    assert p_complex(s_minus) == ZERO

    # Vieta pole sum, product, and imaginary pole separation
    assert s_plus + s_minus == ComplexExt.of_real(-(2 * alpha)) == ComplexExt(-6, 0)
    assert s_plus * s_minus == ComplexExt.of_real(omega_0 * omega_0) == ComplexExt(25, 0)
    assert s_plus - s_minus == ComplexExt.of_real(2 * omega_d) * IMAG == ComplexExt(0, 8)

    # Exact factorization across arbitrary complex frequencies s
    for s in [ComplexExt(0, 0), ComplexExt(0, 5), ComplexExt(-1, 2), ComplexExt(Fraction(4, 3), Fraction(-7, 5))]:
        assert p_complex(s) == (s - s_plus) * (s - s_minus)

    # Quality-factor & pole-angle unit-circle invariants
    zeta = alpha / omega_0  # 3/5
    q_factor = omega_0 / (2 * alpha)  # 5/6
    assert s_plus.norm_sq() == s_minus.norm_sq() == omega_0 * omega_0 == Fraction(25)
    assert zeta * zeta + (omega_d / omega_0) ** 2 == Fraction(1)
    assert Fraction(0) < zeta and zeta * zeta < Fraction(1)
    assert (2 * zeta) * q_factor == Fraction(1)


def test_07_underdamped_rlc_resolvent_partial_fraction_decomposition() -> None:
    """Verify exact partial-fraction decomposition of (s^2 + 6s + 25)^-1 over Q(i) and complex128."""
    s_plus = ComplexExt(-3, 4)
    s_minus = ComplexExt(-3, -4)
    diff = s_plus - s_minus
    assert diff == ComplexExt(0, 8)
    assert diff != ZERO
    assert diff.inv() == ComplexExt(0, Fraction(-1, 8))

    probe_s = [
        ComplexExt(0, 0),
        ComplexExt(0, 4),
        ComplexExt(0, -5),
        ComplexExt(-1, 3),
        ComplexExt(2, -7),
        ComplexExt(Fraction(-5, 2), Fraction(11, 3)),
    ]
    for s in probe_s:
        assert s != s_plus and s != s_minus
        # Partition-of-unity numerator identity
        num_diff = (s - s_minus) - (s - s_plus)
        assert num_diff == diff
        assert diff.inv() * num_diff == ONE

        poly_s = s * s + ComplexExt.of_real(6) * s + ComplexExt.of_real(25)
        assert poly_s != ZERO
        resolvent = poly_s.inv()
        pfd = diff.inv() * ((s - s_plus).inv() - (s - s_minus).inv())
        assert resolvent == pfd

        s_np = s.to_complex128()
        res_np = 1.0 / (s_np**2 + 6.0 * s_np + 25.0)
        assert np.isclose(pfd.to_complex128(), res_np, atol=1e-14)


# ---------------------------------------------------------------------------
# 8 & 9. Sesquilinear Complex Tellegen & Complex Poynting Active/Reactive Balance
# ---------------------------------------------------------------------------


def test_08_complex_tellegen_and_poynting_three_node_bench_witness() -> None:
    """Verify Theorem 10.5 exact 3-node, 4-branch AC phasor bench witness (20 W + 10j VAR)."""
    phi_0 = ComplexExt(0, 0)
    phi_1 = ComplexExt(10, 0)
    phi_2 = ComplexExt(4, -2)

    v_01 = phi_0 - phi_1  # -10 + 0i (source branch 0 -> 1)
    v_12 = phi_1 - phi_2  # 6 + 2i
    v_20 = phi_2 - phi_0  # 4 - 2i
    assert v_01 == ComplexExt(-10, 0)
    assert v_12 == ComplexExt(6, 2)
    assert v_20 == ComplexExt(4, -2)
    assert v_01 + v_12 + v_20 == ZERO

    z_12 = ComplexExt(2, 2)
    z_a = ComplexExt(1, -3)
    z_b = ComplexExt(Fraction(8, 5), Fraction(6, 5))

    i_01 = ComplexExt(2, -1)
    i_12 = ComplexExt(2, -1)
    i_a = ComplexExt(1, 1)
    i_b = ComplexExt(1, -2)

    # KCL at all 3 nodes (node 0, node 1, node 2)
    assert i_01 - (i_a + i_b) == ZERO
    assert i_12 - i_01 == ZERO
    assert (i_a + i_b) - i_12 == ZERO

    # Complex Ohm's law on all 3 passive branches
    assert z_12 * i_12 == v_12
    assert z_a * i_a == v_20
    assert z_b * i_b == v_20

    # Individual branch complex powers V_e * conj(I_e)
    s_01 = v_01 * i_01.conj()
    s_12 = v_12 * i_12.conj()
    s_a = v_20 * i_a.conj()
    s_b = v_20 * i_b.conj()
    assert s_01 == ComplexExt(-20, -10)
    assert s_12 == ComplexExt(10, 10)
    assert s_a == ComplexExt(2, -6)
    assert s_b == ComplexExt(8, 6)

    # Exact Sesquilinear Complex Tellegen theorem: sum_e V_e * conj(I_e) == 0
    assert s_01 + s_12 + s_a + s_b == ZERO

    # Complex Poynting theorem: delivered source power = 20 W + 10j VAR
    s_delivered = phi_1 * i_01.conj()
    assert s_delivered == ComplexExt(20, 10)
    assert s_12 + s_a + s_b == s_delivered

    p_joule = z_12.re * i_12.norm_sq() + z_a.re * i_a.norm_sq() + z_b.re * i_b.norm_sq()
    q_react = z_12.im * i_12.norm_sq() + z_a.im * i_a.norm_sq() + z_b.im * i_b.norm_sq()
    assert p_joule == Fraction(20) == s_delivered.re
    assert q_react == Fraction(10) == s_delivered.im


def test_09_multi_node_graph_sesquilinear_tellegen_and_poynting_cohomology() -> None:
    """Verify multi-node (5-node, 8-edge bridged network) sesquilinear Tellegen & Poynting balance."""
    num_nodes = 5
    # Directed edges (src, dst): edge 0 and edge 1 are independent feeds from node 0; edges 2..7 passive mesh
    edges = [
        (0, 1),  # e0: source 1
        (0, 2),  # e1: source 2
        (1, 2),  # e2: bridge tie
        (1, 3),  # e3
        (2, 3),  # e4
        (2, 4),  # e5
        (3, 4),  # e6
        (4, 0),  # e7: return leg to reference node 0
    ]

    # Solve an actual 5-node passive complex admittance network (Phi_0 = 0, Phi_1..4 prescribed or nodal-solved)
    phi = [
        ComplexExt(0, 0),
        ComplexExt(12, 4),
        ComplexExt(8, -2),
        ComplexExt(5, 1),
        ComplexExt(3, -1),
    ]
    z_passive = {
        2: ComplexExt(2, 1),
        3: ComplexExt(3, -2),
        4: ComplexExt(1, 4),
        5: ComplexExt(4, -1),
        6: ComplexExt(2, 2),
        7: ComplexExt(1, 1),
    }

    v_edges = [phi[u] - phi[w] for (u, w) in edges]
    currents: dict[int, ComplexExt] = {}
    for e_idx in range(2, 8):
        currents[e_idx] = v_edges[e_idx] / z_passive[e_idx]

    # Compute source currents i_0 (0->1) and i_1 (0->2)? Wait: KCL at nodes 3 and 4 must hold!
    # Instead of arbitrary potentials at internal nodes 3 and 4, solve exact nodal KCL at nodes 3 and 4!
    y2, y3, y4, y5, y6, y7 = (z_passive[k].inv() for k in range(2, 8))
    # Node 3 KCL: y3*(Phi_3 - Phi_1) + y4*(Phi_3 - Phi_2) + y6*(Phi_3 - Phi_4) = 0
    # Node 4 KCL: y5*(Phi_4 - Phi_2) + y6*(Phi_4 - Phi_3) + y7*(Phi_4 - 0) = 0
    a11 = y3 + y4 + y6
    a12 = -y6
    a21 = -y6
    a22 = y5 + y6 + y7
    rhs1 = y3 * phi[1] + y4 * phi[2]
    rhs2 = y5 * phi[2]
    _, phi3_exact, phi4_exact = cramer_solve_2x2(a11, a12, a21, a22, rhs1, rhs2)
    phi[3] = phi3_exact
    phi[4] = phi4_exact

    v_edges = [phi[u] - phi[w] for (u, w) in edges]
    for e_idx in range(2, 8):
        currents[e_idx] = v_edges[e_idx] * z_passive[e_idx].inv()
    # KCL at node 1: -i_0 + i_2 + i_3 = 0 => i_0 = i_2 + i_3
    currents[0] = currents[2] + currents[3]
    # KCL at node 2: -i_1 - i_2 + i_4 + i_5 = 0 => i_1 = i_4 + i_5 - i_2
    currents[1] = currents[4] + currents[5] - currents[2]
    i_edges = [currents[k] for k in range(8)]

    # Verify exact KCL divergence == 0 at EVERY node 0..4
    for node in range(num_nodes):
        div_node = ZERO
        for e_idx, (u, w) in enumerate(edges):
            if u == node:
                div_node = div_node + i_edges[e_idx]
            if w == node:
                div_node = div_node - i_edges[e_idx]
        assert div_node == ZERO

    # 1) Exact Sesquilinear Tellegen orthogonality: sum_e V_e * conj(I_e) == 0
    tellegen_self = csum([v_edges[e] * i_edges[e].conj() for e in range(8)])
    assert tellegen_self == ZERO

    # 2) Cross-state Sesquilinear Tellegen orthogonality against an independent arbitrary potential field Psi
    psi = [
        ComplexExt(7, -3),
        ComplexExt(-4, 9),
        ComplexExt(Fraction(11, 3), Fraction(-5, 2)),
        ComplexExt(2, 6),
        ComplexExt(-8, -1),
    ]
    v_psi = [psi[u] - psi[w] for (u, w) in edges]
    assert csum([v_psi[e] * i_edges[e].conj() for e in range(8)]) == ZERO

    # 3) Complex Poynting active & reactive conservation across the 2 sources and 6 passive branches
    s_sources = (-v_edges[0]) * i_edges[0].conj() + (-v_edges[1]) * i_edges[1].conj()
    p_passive = sum((z_passive[e].re * i_edges[e].norm_sq() for e in range(2, 8)), Fraction(0))
    q_passive = sum((z_passive[e].im * i_edges[e].norm_sq() for e in range(2, 8)), Fraction(0))
    assert s_sources == ComplexExt(p_passive, q_passive)
    assert p_passive > 0

    # Numpy complex128 incidence-matrix cross-check
    b_mat = np.zeros((num_nodes, len(edges)), dtype=np.complex128)
    for e_idx, (u, w) in enumerate(edges):
        b_mat[u, e_idx] += 1.0
        b_mat[w, e_idx] -= 1.0
    i_np = np.array([x.to_complex128() for x in i_edges])
    v_np = np.array([x.to_complex128() for x in v_edges])
    assert np.allclose(b_mat @ i_np, 0.0, atol=1e-13)
    assert np.isclose(np.vdot(i_np, v_np), 0.0, atol=1e-13)


# ---------------------------------------------------------------------------
# 10, 11, 12. Brune Passivity, Matched Zobel RL||RC, and Boucherot LCL Gyrator
# ---------------------------------------------------------------------------


def test_10_brune_positive_real_passivity_and_reactance_susceptance_inversion() -> None:
    """Verify unconditional Brune Re(Z) > 0 <-> Re(Z^-1) > 0, sign reversal, and parallel closure."""
    impedances = [
        ComplexExt(0, 0),
        ComplexExt(0, 50),
        ComplexExt(0, -25),
        ComplexExt(50, 0),
        ComplexExt(50, 100),
        ComplexExt(3, -4),
        ComplexExt(-25, 0),
        ComplexExt(-7, 24),
        ComplexExt(Fraction(13, 7), Fraction(-19, 5)),
    ]
    for z in impedances:
        y = z.inv()
        # Unconditional equivalence (holds even at z = 0!)
        assert (z.re > 0) == (y.re > 0)
        if z != ZERO:
            assert (z.re >= 0) == (y.re >= 0)
            assert (z.re == 0) == (y.re == 0)
            assert (z.im == 0) == (y.im == 0)
            assert (z.im > 0) == (y.im < 0)
            assert (z.im < 0) == (y.im > 0)

    passive_list = [z for z in impedances if z.re > 0]
    for z1 in passive_list:
        for z2 in passive_list:
            y_sum = z1.inv() + z2.inv()
            assert y_sum != ZERO
            z_par = y_sum.inv()
            assert z_par.re > 0
            assert z_par == (z1 * z2) / (z1 + z2)


def test_11_matched_zobel_rl_rc_all_frequency_50ohm_invariance() -> None:
    """Verify matched Zobel RL || RC all-frequency 50 Ohm invariance and reactive power cancellation."""
    r0 = Fraction(50)
    c0 = Fraction(1, 2500)  # e.g., normalized C so L = R^2 * C = 1
    l0 = r0 * r0 * c0

    # 1) Theorem 10.4 concrete bench witness (X_L = 100, X_C = 25, V_src = 50 V)
    z_rl_bench = ComplexExt(50, 100)
    z_rc_bench = ComplexExt(50, -25)
    v_src = ComplexExt(50, 0)
    assert z_rl_bench.inv() + z_rc_bench.inv() == ComplexExt(Fraction(1, 50), 0)
    assert parallel_impedance(z_rl_bench, z_rc_bench) == ComplexExt(50, 0)

    i_rl = v_src / z_rl_bench
    i_rc = v_src / z_rc_bench
    s_rl = v_src * i_rl.conj()
    s_rc = v_src * i_rc.conj()
    assert i_rl + i_rc == ONE
    assert s_rl == ComplexExt(10, 20)
    assert s_rc == ComplexExt(40, -20)
    assert s_rl + s_rc == ComplexExt(50, 0) == v_src * (i_rl + i_rc).conj()

    # 2) All-frequency invariance sweep across 7 orders of magnitude of angular frequency omega > 0
    omegas = [
        Fraction(1, 1000),
        Fraction(1, 37),
        Fraction(1, 2),
        Fraction(1),
        Fraction(25, 4),
        Fraction(100),
        Fraction(12345, 7),
    ]
    for omega in omegas:
        z_rl = ComplexExt(r0, omega * l0)
        z_rc = ComplexExt(r0, -Fraction(1, 1) / (omega * c0))
        y_tot = z_rl.inv() + z_rc.inv()
        z_in = y_tot.inv()
        assert y_tot == ComplexExt(Fraction(1, 1) / r0, 0)
        assert z_in == ComplexExt(r0, 0)

        # Numpy cross-check
        z_rl_np = z_rl.to_complex128()
        z_rc_np = z_rc.to_complex128()
        z_in_np = 1.0 / (1.0 / z_rl_np + 1.0 / z_rc_np)
        assert np.isclose(z_in_np, 50.0 + 0.0j, atol=1e-13)


def test_12_boucherot_lcl_resonant_constant_current_and_gyrator_including_dead_short() -> None:
    """Verify Boucherot resonant L-C-L load-independent constant current across arbitrary loads & dead short."""
    omega = Fraction(100)
    l_arm = Fraction(1, 2)  # X = omega * L = 50 Ohm
    c_shunt = Fraction(1, 5000)  # omega^2 * L * C = 10000 * (1/2) * (1/5000) = 1
    assert (omega * omega) * (l_arm * c_shunt) == Fraction(1)

    x_react = omega * l_arm  # 50 Ohm
    assert Fraction(1, 1) / (omega * c_shunt) == x_react

    z_l = ComplexExt(0, x_react)
    z_c = ComplexExt(0, -x_react)
    v_in = ComplexExt(100, -50)
    expected_i_load = ComplexExt.of_real(-Fraction(1, 1) / x_react) * IMAG * v_in  # (-j / 50) * (100 - 50j) = -1 - 2j
    assert expected_i_load == ComplexExt(-1, -2)

    loads = [
        ComplexExt(0, 0),  # Dead short Z_load = 0!
        ComplexExt(50, 0),  # Matched resistive load
        ComplexExt(30, 40),  # Inductive complex load
        ComplexExt(15, -80),  # Capacitive complex load
        ComplexExt(0, 120),  # Purely reactive load
        ComplexExt(Fraction(17, 3), Fraction(-29, 7)),  # Arbitrary rational load
    ]
    for z_load in loads:
        # Solve the T-network 2-loop KVL/KCL system directly via 2x2 Cramer!
        # Loop 1: (Z_L + Z_C) I_in - Z_C I_load = V_in
        # Loop 2: -Z_C I_in + (Z_C + Z_L + Z_load) I_load = 0
        _, i_in, i_load = cramer_solve_2x2(
            z_l + z_c,
            -z_c,
            -z_c,
            z_c + z_l + z_load,
            v_in,
            ZERO,
        )
        v_mid = (z_l + z_load) * i_load

        # Check all three KVL/KCL branch equations from Theorem 8.12 / 8.13
        assert v_in == z_l * i_in + v_mid
        assert v_mid == z_c * (i_in - i_load)
        assert v_mid == (z_l + z_load) * i_load

        # Load current is 100% independent of Z_load!
        assert i_load == expected_i_load
        assert i_in == (z_load * v_in) / ComplexExt.of_real(x_react * x_react)

        if z_load == ZERO:
            assert i_in == ZERO
        else:
            z_in = v_in / i_in
            assert z_in == ComplexExt.of_real(x_react * x_react) / z_load
            if z_load.re > 0:
                assert z_in.re > 0


# ---------------------------------------------------------------------------
# 13, 14, 15, 16. Smith-Chart Master Identity, 5 Regimes, Max-Power & Resonance
# ---------------------------------------------------------------------------


def test_13_smith_chart_master_power_identity_and_admittance_duality() -> None:
    """Verify 1 - |Gamma|^2 = 4 Z0 Re(Z) / |Z + Z0|^2 and Gamma_Y = -Gamma_Z."""
    z0 = Fraction(50)
    y0 = Fraction(1, 50)
    test_impedances = [
        ComplexExt(50, 0),
        ComplexExt(0, 50),
        ComplexExt(0, -120),
        ComplexExt(150, 0),
        ComplexExt(50, 100),
        ComplexExt(10, -35),
        ComplexExt(-25, 0),
        ComplexExt(-15, 40),
        ComplexExt(Fraction(73, 3), Fraction(-41, 5)),
    ]
    for z in test_impedances:
        denom = (z + ComplexExt.of_real(z0)).norm_sq()
        assert denom > 0
        gamma_z = smith_gamma(z, z0)
        lhs = Fraction(1) - gamma_z.norm_sq()
        rhs = (4 * z0 * z.re) / denom
        assert lhs == rhs

        # Trichotomy equivalence between Re(Z) and unit disk |Gamma|^2
        assert (gamma_z.norm_sq() < 1) == (z.re > 0)
        assert (gamma_z.norm_sq() == 1) == (z.re == 0)
        assert (gamma_z.norm_sq() > 1) == (z.re < 0)

        # Admittance reflection duality Gamma_Y == -Gamma_Z
        if z != ZERO:
            y = z.inv()
            gamma_y = smith_gamma(y, y0)
            assert gamma_y == -gamma_z


def test_14_smith_chart_50ohm_five_regimes_and_inverse_cayley_reconstruction() -> None:
    """Verify Theorem 10.2 all 5 50-Ohm Smith-chart regimes and inverse Cayley reconstruction."""
    z0 = Fraction(50)

    # 1. Matched 50 Ohm
    z_match = ComplexExt(50, 0)
    g_match = smith_gamma(z_match, z0)
    assert g_match == ZERO and g_match.norm_sq() == 0 < 1

    # 2. Lossless inductive +j50 Ohm
    z_ind = ComplexExt(0, 50)
    g_ind = smith_gamma(z_ind, z0)
    assert g_ind == IMAG and g_ind.norm_sq() == 1

    # 3. Lossy resistive 150 Ohm (3:1 VSWR)
    z_res = ComplexExt(150, 0)
    g_res = smith_gamma(z_res, z0)
    assert g_res == ComplexExt(Fraction(1, 2), 0) and g_res.norm_sq() == Fraction(1, 4) < 1

    # 4. Reactive mismatch 50 + j100 Ohm (3 dB return loss)
    z_react = ComplexExt(50, 100)
    g_react = smith_gamma(z_react, z0)
    assert g_react == ComplexExt(Fraction(1, 2), Fraction(1, 2))
    assert g_react.norm_sq() == Fraction(1, 2) < 1

    # 5. Active Linvill NIC -25 Ohm (|Gamma|^2 = 9 > 1, 9x reflected power gain)
    z_nic = ComplexExt(-25, 0)
    g_nic = smith_gamma(z_nic, z0)
    assert g_nic == ComplexExt(-3, 0) and g_nic.norm_sq() == Fraction(9) > 1

    for z, g in [(z_match, g_match), (z_ind, g_ind), (z_res, g_res), (z_react, g_react), (z_nic, g_nic)]:
        assert g != ONE
        assert inverse_cayley_impedance(g, z0) == z
        g_np = (z.to_complex128() - 50.0) / (z.to_complex128() + 50.0)
        assert np.isclose(g.to_complex128(), g_np, atol=1e-15)


def test_15_conjugate_impedance_maximum_power_transfer_theorem_and_witness() -> None:
    """Verify Theorem 10.6 conjugate max-power transfer (1875 W > 1575 W > 675 W) & defect law."""
    v_oc = ComplexExt(150, 0)
    z_src = ComplexExt(3, 4)
    z_match = z_src.conj()  # 3 - 4i
    z_over = ComplexExt(7, -4)  # Reactance cancelled, R mismatched
    z_same = ComplexExt(3, 4)  # Unconjugated identical impedance

    def load_power(z_load: ComplexExt) -> tuple[ComplexExt, Fraction]:
        curr = v_oc / (z_src + z_load)
        s_load = (z_load * curr) * curr.conj()
        assert s_load.re == z_load.re * curr.norm_sq()
        return curr, s_load.re

    i_match, p_match = load_power(z_match)
    i_over, p_over = load_power(z_over)
    i_same, p_same = load_power(z_same)

    assert i_match == ComplexExt(25, 0)
    assert i_over == ComplexExt(15, 0)
    assert i_same == ComplexExt(9, -12)

    p_max_formula = v_oc.norm_sq() / (4 * z_src.re)
    assert p_match == p_max_formula == Fraction(1875)
    assert p_over == Fraction(1575)
    assert p_same == Fraction(675)
    assert p_match > p_over > p_same

    # Verify exact quadratic power-defect identity across passive complex loads
    for r_l in [Fraction(1, 2), Fraction(3), Fraction(7), Fraction(15)]:
        for x_l in [Fraction(-10), Fraction(-4), Fraction(0), Fraction(4), Fraction(9)]:
            z_l = ComplexExt(r_l, x_l)
            _, p_l = load_power(z_l)
            denom = 4 * z_src.re * ((z_src.re + r_l) ** 2 + (z_src.im + x_l) ** 2)
            defect = v_oc.norm_sq() * ((r_l - z_src.re) ** 2 + (x_l + z_src.im) ** 2) / denom
            assert p_match - p_l == defect >= 0
            if z_l != z_match:
                assert p_l < p_match


def test_16_series_and_parallel_rlc_resonance_antiresonance_duality() -> None:
    """Verify series RLC resonance Z_ser = R and parallel RLC tank antiresonance Y_tank^-1 = R."""
    r_val = Fraction(50)
    l_val = Fraction(2, 5)
    c_val = Fraction(1, 10)
    # Resonance: omega^2 * L * C = omega^2 * (1/25) = 1 => omega = 5
    omega_res = Fraction(5)
    assert (omega_res * omega_res) * (l_val * c_val) == Fraction(1)

    for omega in [Fraction(2), Fraction(5), Fraction(10)]:
        z_ser = ComplexExt(r_val, omega * l_val - Fraction(1, 1) / (omega * c_val))
        y_tank = (
            ComplexExt.of_real(r_val).inv()
            + ComplexExt(0, omega * l_val).inv()
            + ComplexExt(0, -Fraction(1, 1) / (omega * c_val)).inv()
        )
        assert y_tank == ComplexExt(Fraction(1, 1) / r_val, omega * c_val - Fraction(1, 1) / (omega * l_val))
        is_resonant = (omega * omega) * (l_val * c_val) == Fraction(1)
        assert (z_ser.im == 0) == is_resonant
        assert (y_tank.im == 0) == is_resonant
        if is_resonant:
            assert z_ser == ComplexExt.of_real(r_val)
            assert y_tank.inv() == ComplexExt.of_real(r_val)


if __name__ == "__main__":
    raise SystemExit(pytest.main(["-v", __file__, *sys.argv[1:]]))
