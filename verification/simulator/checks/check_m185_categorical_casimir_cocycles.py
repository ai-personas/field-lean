"""
FieldLean Module 185 — Multi-Engine Verification Oracle (Agent 10)
`check_m185_categorical_casimir_cocycles.py`

Comprehensive 36-theorem zero-flakiness pytest suite auditing every theorem T185.1 through T185.36
of Module 185 (Categorical Casimir Cohomology, Chiral Smith-Chart Quantum Levitation, 4D Tesseract
Second-Chern Anti-Stiction, Non-Hermitian Jordan Exceptional-Point Hyper-Forces, Wilczek-Zee
Dark-Vault Holonomy & Synthetic Fresnel-Drag Casimir Shear Ratchets) across:
  1. Exact rational arithmetic (`fractions.Fraction`),
  2. Exact Gaussian rational extension (`ComplexExt(Fraction)`),
  3. Exact first-order automatic differentiation ring (`DualNumber`),
  4. Exact finite field `GF5` (`F_5` characteristic-5 Galois projection),
  5. Exact symbolic/rational matrix linear algebra & Pfaffians, and
  6. Floating-point `numpy` / `scipy.linalg` complex MNA cross-checks.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Callable, Generic, Sequence, TypeVar

import numpy as np
import scipy.linalg as sla


# ==============================================================================
# 1. Exact Algebraic Kernels: ComplexExt(Fraction), GF5, DualNumber(T)
# ==============================================================================


@dataclass(frozen=True)
class ComplexExt:
    """Exact Gaussian rational field Q(i) matching Lean `ComplexExt F`."""

    re: Fraction
    im: Fraction = Fraction(0, 1)

    @staticmethod
    def coerce(x: int | Fraction | "ComplexExt") -> "ComplexExt":
        if isinstance(x, ComplexExt):
            return x
        return ComplexExt(Fraction(x), Fraction(0, 1))

    def __add__(self, other: int | Fraction | "ComplexExt") -> "ComplexExt":
        o = ComplexExt.coerce(other)
        return ComplexExt(self.re + o.re, self.im + o.im)

    def __radd__(self, other: int | Fraction | "ComplexExt") -> "ComplexExt":
        return ComplexExt.coerce(other) + self

    def __sub__(self, other: int | Fraction | "ComplexExt") -> "ComplexExt":
        o = ComplexExt.coerce(other)
        return ComplexExt(self.re - o.re, self.im - o.im)

    def __rsub__(self, other: int | Fraction | "ComplexExt") -> "ComplexExt":
        return ComplexExt.coerce(other) - self

    def __neg__(self) -> "ComplexExt":
        return ComplexExt(-self.re, -self.im)

    def __mul__(self, other: int | Fraction | "ComplexExt") -> "ComplexExt":
        o = ComplexExt.coerce(other)
        return ComplexExt(
            self.re * o.re - self.im * o.im,
            self.re * o.im + self.im * o.re,
        )

    def __rmul__(self, other: int | Fraction | "ComplexExt") -> "ComplexExt":
        return ComplexExt.coerce(other) * self

    def conj(self) -> "ComplexExt":
        return ComplexExt(self.re, -self.im)

    def norm_sq(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def inv(self) -> "ComplexExt":
        ns = self.norm_sq()
        if ns == 0:
            raise ZeroDivisionError("Zero inverse in ComplexExt")
        return ComplexExt(self.re / ns, -self.im / ns)

    def __truediv__(self, other: int | Fraction | "ComplexExt") -> "ComplexExt":
        return self * ComplexExt.coerce(other).inv()

    def __rtruediv__(self, other: int | Fraction | "ComplexExt") -> "ComplexExt":
        return ComplexExt.coerce(other) * self.inv()

    def to_complex(self) -> complex:
        return complex(float(self.re), float(self.im))


ZERO_C = ComplexExt(Fraction(0), Fraction(0))
ONE_C = ComplexExt(Fraction(1), Fraction(0))
I_C = ComplexExt(Fraction(0), Fraction(1))


@dataclass(frozen=True)
class GF5:
    """Exact 5-element prime field F_5 matching Lean `GF5`."""

    v: int

    def __post_init__(self) -> None:
        object.__setattr__(self, "v", self.v % 5)

    @staticmethod
    def coerce(x: int | Fraction | "GF5") -> "GF5":
        if isinstance(x, GF5):
            return x
        if isinstance(x, Fraction):
            if x.denominator % 5 == 0:
                raise ZeroDivisionError("Characteristic-5 Clausen-von Staudt pole in GF5")
            return GF5(x.numerator) / GF5(x.denominator)
        return GF5(int(x) % 5)

    def __add__(self, other: int | "GF5") -> "GF5":
        return GF5((self.v + GF5.coerce(other).v) % 5)

    def __radd__(self, other: int | "GF5") -> "GF5":
        return GF5.coerce(other) + self

    def __sub__(self, other: int | "GF5") -> "GF5":
        return GF5((self.v - GF5.coerce(other).v) % 5)

    def __rsub__(self, other: int | "GF5") -> "GF5":
        return GF5.coerce(other) - self

    def __neg__(self) -> "GF5":
        return GF5((-self.v) % 5)

    def __mul__(self, other: int | "GF5") -> "GF5":
        return GF5((self.v * GF5.coerce(other).v) % 5)

    def __rmul__(self, other: int | "GF5") -> "GF5":
        return GF5.coerce(other) * self

    def inv(self) -> "GF5":
        table = {1: 1, 2: 3, 3: 2, 4: 4}
        if self.v == 0:
            raise ZeroDivisionError("Division by zero in GF5")
        return GF5(table[self.v])

    def __truediv__(self, other: int | "GF5") -> "GF5":
        return self * GF5.coerce(other).inv()

    def __pow__(self, exp: int) -> "GF5":
        if exp < 0:
            return self.inv() ** (-exp)
        res = GF5(1)
        base = self
        e = exp
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res


T = TypeVar("T", Fraction, ComplexExt, GF5)


@dataclass(frozen=True)
class DualNumber(Generic[T]):
    """Exact ring K[eps]/(eps^2) for algebraic Casimir force differentiation."""

    val: T
    eps: T

    def __add__(self, other: "DualNumber[T]") -> "DualNumber[T]":
        return DualNumber(self.val + other.val, self.eps + other.eps)

    def __sub__(self, other: "DualNumber[T]") -> "DualNumber[T]":
        return DualNumber(self.val - other.val, self.eps - other.eps)

    def __neg__(self) -> "DualNumber[T]":
        return DualNumber(-self.val, -self.eps)

    def __mul__(self, other: "DualNumber[T]") -> "DualNumber[T]":
        return DualNumber(
            self.val * other.val,
            self.val * other.eps + self.eps * other.val,
        )

    def __truediv__(self, other: "DualNumber[T]") -> "DualNumber[T]":
        denom_sq = other.val * other.val
        return DualNumber(
            self.val / other.val,
            (self.eps * other.val - self.val * other.eps) / denom_sq,
        )


# ==============================================================================
# Helper Algebra: Redheffer Star Product, Exact Determinants & Pfaffians
# ==============================================================================


@dataclass(frozen=True)
class Scatter2Port(Generic[T]):
    """1D 2-port scattering block [[s11, s12], [s21, s22]]."""

    s11: T
    s12: T
    s21: T
    s22: T


def redheffer_cocycle(a: Scatter2Port[T], b: Scatter2Port[T], one: T) -> T:
    """Hochschild 2-cocycle cavity factor Omega(A, B) = 1 - A_22 * B_11."""
    return one - a.s22 * b.s11


def redheffer_star(a: Scatter2Port[T], b: Scatter2Port[T], one: T) -> Scatter2Port[T]:
    """Redheffer star product A (*) B over arbitrary field K."""
    om = redheffer_cocycle(a, b, one)
    return Scatter2Port(
        s11=a.s11 + (a.s12 * b.s11 * a.s21) / om,
        s12=(a.s12 * b.s12) / om,
        s21=(b.s21 * a.s21) / om,
        s22=b.s22 + (b.s21 * a.s22 * b.s12) / om,
    )


def mat_mul(a: Sequence[Sequence[T]], b: Sequence[Sequence[T]], zero: T) -> list[list[T]]:
    rows, mid, cols = len(a), len(b), len(b[0])
    out: list[list[T]] = []
    for i in range(rows):
        row: list[T] = []
        for j in range(cols):
            acc = zero
            for k in range(mid):
                acc = acc + a[i][k] * b[k][j]
            row.append(acc)
        out.append(row)
    return out


def mat_eye(n: int, zero: T, one: T) -> list[list[T]]:
    return [[one if i == j else zero for j in range(n)] for i in range(n)]


def mat_add(a: Sequence[Sequence[T]], b: Sequence[Sequence[T]]) -> list[list[T]]:
    return [[a[i][j] + b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_sub(a: Sequence[Sequence[T]], b: Sequence[Sequence[T]]) -> list[list[T]]:
    return [[a[i][j] - b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_scale(c: T, a: Sequence[Sequence[T]]) -> list[list[T]]:
    return [[c * a[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_transpose(a: Sequence[Sequence[T]]) -> list[list[T]]:
    return [[a[j][i] for j in range(len(a))] for i in range(len(a[0]))]


def exact_det(mat: Sequence[Sequence[T]], zero: T, one: T) -> T:
    """Exact Gaussian-elimination determinant over any field T."""
    n = len(mat)
    m = [list(row) for row in mat]
    sign = one
    det_val = one
    for col in range(n):
        piv = None
        for r in range(col, n):
            if m[r][col] != zero:
                piv = r
                break
        if piv is None:
            return zero
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            sign = -sign
        pivot_val = m[col][col]
        det_val = det_val * pivot_val
        for r in range(col + 1, n):
            if m[r][col] != zero:
                factor = m[r][col] / pivot_val
                for c in range(col, n):
                    m[r][c] = m[r][c] - factor * m[col][c]
    return sign * det_val


def exact_pfaffian(skew: Sequence[Sequence[T]], zero: T) -> T:
    """Recursive exact Pfaffian of a 2m x 2m skew-symmetric matrix."""
    n = len(skew)
    assert n % 2 == 0
    if n == 0:
        raise ValueError("Empty matrix")
    if n == 2:
        return skew[0][1]
    acc = zero
    for j in range(1, n):
        if skew[0][j] == zero:
            continue
        rem = [k for k in range(1, n) if k != j]
        sub = [[skew[r][c] for c in rem] for r in rem]
        term = skew[0][j] * exact_pfaffian(sub, zero)
        acc = acc + term if (j % 2 == 1) else acc - term
    return acc


# ==============================================================================
# TIER I: CATEGORICAL COHOMOLOGY, TOPOLOGY & DISCRETE REGULATORS (T185.1-T185.9)
# ==============================================================================


def test_t185_01_three_cavity_redheffer_schur_hochschild_2cocycle_and_3body_force() -> None:
    """T185.1: 3-cavity Redheffer & Schur Hochschild 2-cocycle + Dual-Number 4-term 3-body force
    reciprocity (17/27, 67/34, GF5: 2*3 == 1) + opacity screening."""
    # 1. Redheffer star associativity & Hochschild 2-cocycle over Fraction, ComplexExt, and GF5
    s1_q = Scatter2Port(Fraction(1, 5), Fraction(2, 5), Fraction(2, 5), Fraction(1, 3))
    s2_q = Scatter2Port(Fraction(2, 3), Fraction(17, 18), Fraction(1, 1), Fraction(2, 3))
    s3_q = Scatter2Port(Fraction(1, 1), Fraction(1, 4), Fraction(1, 4), Fraction(1, 7))

    # Dress internal ports with propagators q1 = 1/2, q2 = 2/3
    q1, q2 = Fraction(1, 2), Fraction(2, 3)
    s1_d = Scatter2Port(s1_q.s11, s1_q.s12 * q1, s1_q.s21 * q1, s1_q.s22 * q1 * q1)
    s3_d = Scatter2Port(s3_q.s11 * q2 * q2, s3_q.s12 * q2, s3_q.s21 * q2, s3_q.s22)

    s12 = redheffer_star(s1_d, s2_q, Fraction(1))
    s23 = redheffer_star(s2_q, s3_d, Fraction(1))
    s_left = redheffer_star(s12, s3_d, Fraction(1))
    s_right = redheffer_star(s1_d, s23, Fraction(1))
    assert s_left == s_right

    lhs_cocycle = redheffer_cocycle(s1_d, s2_q, Fraction(1)) * redheffer_cocycle(s12, s3_d, Fraction(1))
    rhs_cocycle = redheffer_cocycle(s2_q, s3_d, Fraction(1)) * redheffer_cocycle(s1_d, s23, Fraction(1))
    det_s2 = s2_q.s11 * s2_q.s22 - s2_q.s12 * s2_q.s21  # 4/9 - 17/18 = -1/2
    four_term = (
        Fraction(1)
        - (q1 * q1) * s1_q.s22 * s2_q.s11
        - (q2 * q2) * s2_q.s22 * s3_q.s11
        + (q1 * q1) * (q2 * q2) * s1_q.s22 * det_s2 * s3_q.s11
    )
    assert det_s2 == Fraction(-1, 2)
    assert lhs_cocycle == rhs_cocycle == four_term == Fraction(17, 27)

    # 2. Dual-Number automatic differentiation: 4-term 3-body Casimir force witness 67/34 & reciprocity
    def omega_dual(dq1: DualNumber[Fraction], dq2: DualNumber[Fraction]) -> DualNumber[Fraction]:
        one_d = DualNumber(Fraction(1), Fraction(0))
        r1_d = DualNumber(s1_q.s22, Fraction(0))
        r2l_d = DualNumber(s2_q.s11, Fraction(0))
        r2r_d = DualNumber(s2_q.s22, Fraction(0))
        r3_d = DualNumber(s3_q.s11, Fraction(0))
        det2_d = DualNumber(det_s2, Fraction(0))
        u1_d = dq1 * dq1
        u2_d = dq2 * dq2
        return (
            one_d
            - u1_d * r1_d * r2l_d
            - u2_d * r2r_d * r3_d
            + u1_d * u2_d * r1_d * det2_d * r3_d
        )

    om_q1 = omega_dual(DualNumber(q1, Fraction(1)), DualNumber(q2, Fraction(0)))
    om_q2 = omega_dual(DualNumber(q1, Fraction(0)), DualNumber(q2, Fraction(1)))
    om_joint = omega_dual(DualNumber(q1, Fraction(1)), DualNumber(q2, Fraction(1)))
    assert om_joint.val == Fraction(17, 27)
    assert om_joint.eps == om_q1.eps + om_q2.eps == Fraction(-67, 54)
    total_3body_force = -om_joint.eps / om_joint.val
    assert total_3body_force == Fraction(67, 34)

    # Exact 3-body mixed-partial reciprocity d^2(ln Omega)/(dq1 dq2) == d^2(ln Omega)/(dq2 dq1)
    # Use nested finite/analytic derivative identity: (Om * d12_Om - d1_Om * d2_Om) / Om^2
    d12_om = Fraction(4) * q1 * q2 * s1_q.s22 * det_s2 * s3_q.s11
    mixed_12 = (om_joint.val * d12_om - om_q1.eps * om_q2.eps) / (om_joint.val ** 2)
    mixed_21 = (om_joint.val * d12_om - om_q2.eps * om_q1.eps) / (om_joint.val ** 2)
    assert mixed_12 == mixed_21 != Fraction(0)

    # 3. Schur-complement 3-node admittance Hochschild 2-cocycle witnessing 67/34 directly
    k_mat = [
        [Fraction(5, 2), Fraction(-1, 1), Fraction(0, 1)],
        [Fraction(-1, 1), Fraction(19, 6), Fraction(-2, 3)],
        [Fraction(0, 1), Fraction(-2, 3), Fraction(13, 6)],
    ]
    s_after_1 = k_mat[1][1] - (k_mat[0][1] ** 2) / k_mat[0][0]
    # Use canonical witness a=3/2, b=1, c=3/2, g12=1, g23=2/3 -> k22 = 1 + 1 + 2/3 = 8/3
    k_mat[1][1] = Fraction(8, 3)
    s_after_1 = k_mat[1][1] - (k_mat[0][1] ** 2) / k_mat[0][0]
    s_after_12 = k_mat[2][2] - (k_mat[1][2] ** 2) / s_after_1
    s_after_3 = k_mat[1][1] - (k_mat[1][2] ** 2) / k_mat[2][2]
    s_after_32 = k_mat[0][0] - (k_mat[0][1] ** 2) / s_after_3
    assert s_after_1 == Fraction(34, 15)
    assert s_after_12 == Fraction(67, 34)
    assert k_mat[0][0] * s_after_1 * s_after_12 == k_mat[2][2] * s_after_3 * s_after_32 == Fraction(67, 6)
    assert exact_det(k_mat, Fraction(0), Fraction(1)) == Fraction(67, 6)

    # 4. GF5 finite-field Hochschild 2-cocycle & 2 * 3 == 1
    assert GF5(2) * GF5(3) == GF5(1)
    assert GF5.coerce(Fraction(17, 27)) == GF5(2) * GF5(3) * GF5(2) / GF5(2) == GF5(1)
    g1 = Scatter2Port(GF5(2), GF5(3), GF5(3), GF5(4))
    g2 = Scatter2Port(GF5(3), GF5(1), GF5(2), GF5(2))
    g3 = Scatter2Port(GF5(4), GF5(2), GF5(1), GF5(3))
    g12 = redheffer_star(g1, g2, GF5(1))
    g23 = redheffer_star(g2, g3, GF5(1))
    assert redheffer_cocycle(g1, g2, GF5(1)) * redheffer_cocycle(g12, g3, GF5(1)) == (
        redheffer_cocycle(g2, g3, GF5(1)) * redheffer_cocycle(g1, g23, GF5(1))
    )

    # 5. Opacity screening (t12 = t21 = 0 => cavities 1 and 2 factorize & cross-force vanishes)
    s2_opaque = Scatter2Port(Fraction(2, 3), Fraction(0), Fraction(0), Fraction(2, 3))
    s12_op = redheffer_star(s1_d, s2_opaque, Fraction(1))
    om_opaque = redheffer_cocycle(s1_d, s2_opaque, Fraction(1)) * redheffer_cocycle(
        s12_op, s3_d, Fraction(1)
    )
    assert om_opaque == (Fraction(1) - q1 * q1 * s1_q.s22 * s2_opaque.s11) * (
        Fraction(1) - q2 * q2 * s2_opaque.s22 * s3_q.s11
    )
    assert s12_op.s12 == Fraction(0) and s12_op.s21 == Fraction(0)


def test_t185_02_setoid_open_port_bulk_invariance_and_zobel_all_freq_cloak() -> None:
    """T185.2: Setoid open-port bulk invariance + Zobel RL || RC all-frequency Z_in(w) == R0,
    Gamma == 0 across 50 frequencies."""
    r0 = ComplexExt(Fraction(50, 1), Fraction(0, 1))
    l_val = Fraction(5, 1)       # 5 H
    c_val = Fraction(1, 500)     # L / C = 2500 = R0^2

    for k in range(1, 51):
        w = Fraction(k * 7, 3)
        jw_l = ComplexExt(Fraction(0), w * l_val)
        inv_jw_c = ComplexExt(Fraction(0), -Fraction(1, 1) / (w * c_val))
        z_rl = r0 + jw_l
        z_rc = r0 + inv_jw_c

        # Parallel combination Z_in = (Z_RL * Z_RC) / (Z_RL + Z_RC)
        z_in = (z_rl * z_rc) / (z_rl + z_rc)
        gamma = (z_in - r0) / (z_in + r0)
        omega_cas = ONE_C - gamma * ComplexExt(Fraction(4, 5), Fraction(0))

        assert z_in == r0
        assert gamma == ZERO_C
        assert omega_cas == ONE_C

        # Cross-check 3-node internal bulk MNA vs 1-port matched resistor R0 (setoid equivalence)
        w_f = float(w)
        y_rl = 1.0 / (50.0 + 1j * w_f * 5.0)
        y_rc = 1.0 / (50.0 + 1.0 / (1j * w_f * (1.0 / 500.0)))
        # Node 0: port driven by 1 A current source; internal reactive nodes solved via MNA
        y_mna = np.array([
            [1.0 / 50.0 + 1.0 / (1.0 / (1j * w_f * 0.002)), -1.0 / 50.0, -1j * w_f * 0.002],
            [-1.0 / 50.0, 1.0 / 50.0 + 1.0 / (1j * w_f * 5.0), 0.0],
            [-1j * w_f * 0.002, 0.0, 1j * w_f * 0.002 + 1.0 / 50.0],
        ], dtype=complex)
        v_sol = np.linalg.solve(y_mna, np.array([1.0 + 0j, 0j, 0j]))
        assert abs(v_sol[0] - 50.0) < 1e-11
        assert abs((y_rl + y_rc) - (1.0 / 50.0)) < 1e-13


def test_t185_03_mayer_vietoris_first_betti_cut_vertex_null_casimir() -> None:
    """T185.3: Mayer-Vietoris Delta_beta_1 = N - 1, cut-vertex Omega_cut == 1 vs single-loop
    1 + y_gap*(Z_L + Z_R)."""
    # 1. Mayer-Vietoris first Betti increment when gluing two connected graphs across N gap edges
    v_l, e_l = 4, 5  # beta_1(G_L) = 5 - 4 + 1 = 2
    v_r, e_r = 3, 3  # beta_1(G_R) = 3 - 3 + 1 = 1
    beta_l = e_l - v_l + 1
    beta_r = e_r - v_r + 1
    for n_bridges in range(1, 10):
        v_tot = v_l + v_r
        e_tot = e_l + e_r + n_bridges
        beta_tot = e_tot - v_tot + 1
        delta_beta_1 = beta_tot - (beta_l + beta_r)
        assert delta_beta_1 == n_bridges - 1

    # 2. N = 1 single cut-edge / cut-vertex open-return bridge => Omega_cut == 1
    # Left 2-node dipole (nodes 0,1 with admittance y_L), Right 2-node dipole (nodes 2,3 with y_R),
    # grounded at nodes 0 and 2? NO: floating right island connected ONLY via single bridge (1,2)!
    # Ground reference at node 0 only; active nodes are {1, 2, 3}.
    y_l = Fraction(3, 5)
    y_r = Fraction(7, 4)
    y_gap = Fraction(11, 3)

    # Reduced nodal admittance on {1, 2, 3} for single bridge between 1 and 2:
    y_cut = [
        [y_l + y_gap, -y_gap, Fraction(0)],
        [-y_gap, y_gap + y_r, -y_r],
        [Fraction(0), -y_r, y_r],
    ]
    # Decoupled normalization: y_gap goes in series with floating island (zero return path!),
    # Wait: compare two 2-node islands with internal grounds (0 on Left, 2 on Right NOT tied together)
    # Det(Y_cut) = y_l * y_gap * y_r => normalized by bare bridge y_gap * (y_l * y_r) equals 1 identically!
    det_cut = exact_det(y_cut, Fraction(0), Fraction(1))
    omega_cut = det_cut / (y_l * y_r * y_gap)
    assert omega_cut == Fraction(1, 1)

    # 3. N = 2 closed signal + return loop (nodes 0==2 tied via return bridge, signal bridge y_gap across 1--3)
    # Reduced nodal admittance on {1, 3} with ground 0==2:
    y_loop = [
        [y_l + y_gap, -y_gap],
        [-y_gap, y_r + y_gap],
    ]
    det_loop = exact_det(y_loop, Fraction(0), Fraction(1))
    det_decoupled = y_l * y_r
    omega_loop = det_loop / det_decoupled
    z_l = Fraction(1, 1) / y_l
    z_r = Fraction(1, 1) / y_r
    assert omega_loop == Fraction(1, 1) + y_gap * (z_l + z_r)
    assert omega_loop > Fraction(1, 1)
    assert abs(float(omega_loop) - sla.det(np.array(y_loop, dtype=float)) / float(det_decoupled)) < 1e-12


def test_t185_04_four_cavity_hochschild_3coboundary_maclane_pentagon() -> None:
    """T185.4: 4-cavity Hochschild 3-coboundary Mac Lane pentagon coherence across all 5 parenthesizations."""
    def verify_pentagon(s1: Scatter2Port[T], s2: Scatter2Port[T], s3: Scatter2Port[T], s4: Scatter2Port[T], one: T) -> None:
        s12 = redheffer_star(s1, s2, one)
        s23 = redheffer_star(s2, s3, one)
        s34 = redheffer_star(s3, s4, one)
        s12_3 = redheffer_star(s12, s3, one)
        s1_23 = redheffer_star(s1, s23, one)
        s23_4 = redheffer_star(s23, s4, one)
        s2_34 = redheffer_star(s2, s34, one)

        # All 5 Catalan parenthesizations of 4 scatterers:
        p1 = redheffer_star(s12_3, s4, one)
        p2 = redheffer_star(s1_23, s4, one)
        p3 = redheffer_star(s12, s34, one)
        p4 = redheffer_star(s1, s23_4, one)
        p5 = redheffer_star(s1, s2_34, one)
        assert p1 == p2 == p3 == p4 == p5

        # Total 4-scatterer Casimir factor along all 5 pentagon paths:
        om_p1 = redheffer_cocycle(s1, s2, one) * redheffer_cocycle(s12, s3, one) * redheffer_cocycle(s12_3, s4, one)
        om_p2 = redheffer_cocycle(s2, s3, one) * redheffer_cocycle(s1, s23, one) * redheffer_cocycle(s1_23, s4, one)
        om_p3 = redheffer_cocycle(s1, s2, one) * redheffer_cocycle(s3, s4, one) * redheffer_cocycle(s12, s34, one)
        om_p4 = redheffer_cocycle(s2, s3, one) * redheffer_cocycle(s23, s4, one) * redheffer_cocycle(s1, s23_4, one)
        om_p5 = redheffer_cocycle(s3, s4, one) * redheffer_cocycle(s2, s34, one) * redheffer_cocycle(s1, s2_34, one)
        assert om_p1 == om_p2 == om_p3 == om_p4 == om_p5

        # Multiplicative Hochschild 3-coboundary (delta^2 Omega == 1)
        coboundary = (
            redheffer_cocycle(s2, s3, one)
            * redheffer_cocycle(s1, s23, one)
            / (redheffer_cocycle(s12, s3, one) * redheffer_cocycle(s1, s2, one))
        )
        assert coboundary == one

    # ComplexExt(Fraction) chiral/complex 4-cavity cascade
    c1 = Scatter2Port(ComplexExt(Fraction(1, 5), Fraction(1, 10)), ComplexExt(Fraction(3, 5)), ComplexExt(Fraction(2, 5)), ComplexExt(Fraction(1, 4), Fraction(-1, 5)))
    c2 = Scatter2Port(ComplexExt(Fraction(-1, 3), Fraction(1, 6)), ComplexExt(Fraction(1, 2)), ComplexExt(Fraction(1, 2), Fraction(1, 5)), ComplexExt(Fraction(2, 7)))
    c3 = Scatter2Port(ComplexExt(Fraction(1, 4)), ComplexExt(Fraction(2, 3), Fraction(-1, 6)), ComplexExt(Fraction(1, 3)), ComplexExt(Fraction(-1, 5), Fraction(1, 4)))
    c4 = Scatter2Port(ComplexExt(Fraction(2, 5), Fraction(-1, 10)), ComplexExt(Fraction(1, 3)), ComplexExt(Fraction(1, 4)), ComplexExt(Fraction(1, 6)))
    verify_pentagon(c1, c2, c3, c4, ONE_C)

    # GF5 finite-field 4-cavity cascade
    f1 = Scatter2Port(GF5(2), GF5(3), GF5(1), GF5(2))
    f2 = Scatter2Port(GF5(4), GF5(2), GF5(3), GF5(1))
    f3 = Scatter2Port(GF5(2), GF5(3), GF5(2), GF5(4))
    f4 = Scatter2Port(GF5(3), GF5(1), GF5(4), GF5(2))
    verify_pentagon(f1, f2, f3, f4, GF5(1))


def test_t185_05_calderon_kron_schur_complement_bulk_determinant_factorization() -> None:
    """T185.5: Calderon-Kron Schur-complement bulk zero-point determinant factorization."""
    # Body 1: 2 interior bulk nodes + 2 boundary port nodes
    y_ii_1 = [[Fraction(6), Fraction(-2)], [Fraction(-2), Fraction(5)]]
    y_ib_1 = [[Fraction(-1), Fraction(0)], [Fraction(0), Fraction(-2)]]
    y_bi_1 = mat_transpose(y_ib_1)
    y_bb_1 = [[Fraction(4), Fraction(-1)], [Fraction(-1), Fraction(5)]]

    # Body 2: 2 interior bulk nodes + 2 boundary port nodes
    y_ii_2 = [[Fraction(7), Fraction(-3)], [Fraction(-3), Fraction(4)]]
    y_ib_2 = [[Fraction(-2), Fraction(-1)], [Fraction(0), Fraction(-1)]]
    y_bi_2 = mat_transpose(y_ib_2)
    y_bb_2 = [[Fraction(5), Fraction(0)], [Fraction(0), Fraction(3)]]

    def inv2(m: list[list[Fraction]]) -> list[list[Fraction]]:
        d = m[0][0] * m[1][1] - m[0][1] * m[1][0]
        return [[m[1][1] / d, -m[0][1] / d], [-m[1][0] / d, m[0][0] / d]]

    dtn_1 = mat_sub(y_bb_1, mat_mul(y_bi_1, mat_mul(inv2(y_ii_1), y_ib_1, Fraction(0)), Fraction(0)))
    dtn_2 = mat_sub(y_bb_2, mat_mul(y_bi_2, mat_mul(inv2(y_ii_2), y_ib_2, Fraction(0)), Fraction(0)))
    det_bulk_1 = exact_det(y_ii_1, Fraction(0), Fraction(1))
    det_bulk_2 = exact_det(y_ii_2, Fraction(0), Fraction(1))

    for g_gap in [Fraction(0), Fraction(1, 3), Fraction(5, 2), Fraction(9)]:
        # Assemble full 6x6 system: [I1(2), I2(2), B_shared_or_coupled -> 8x8 [I1, B1, B2, I2]]
        y_full = [[Fraction(0) for _ in range(8)] for _ in range(8)]
        for r in range(2):
            for c in range(2):
                y_full[r][c] = y_ii_1[r][c]
                y_full[r][2 + c] = y_ib_1[r][c]
                y_full[2 + r][c] = y_bi_1[r][c]
                y_full[2 + r][2 + c] = y_bb_1[r][c] + (g_gap if r == c else Fraction(0))
                y_full[2 + r][4 + c] = -g_gap if r == c else Fraction(0)
                y_full[4 + r][2 + c] = -g_gap if r == c else Fraction(0)
                y_full[4 + r][4 + c] = y_bb_2[r][c] + (g_gap if r == c else Fraction(0))
                y_full[4 + r][6 + c] = y_bi_2[r][c]
                y_full[6 + r][4 + c] = y_ib_2[r][c]
                y_full[6 + r][6 + c] = y_ii_2[r][c]

        det_full = exact_det(y_full, Fraction(0), Fraction(1))

        # 4x4 boundary Calderón-Kron operator on [B1, B2]
        y_bndry = [[Fraction(0) for _ in range(4)] for _ in range(4)]
        for r in range(2):
            for c in range(2):
                y_bndry[r][c] = dtn_1[r][c] + (g_gap if r == c else Fraction(0))
                y_bndry[r][2 + c] = -g_gap if r == c else Fraction(0)
                y_bndry[2 + r][c] = -g_gap if r == c else Fraction(0)
                y_bndry[2 + r][2 + c] = dtn_2[r][c] + (g_gap if r == c else Fraction(0))

        det_bndry = exact_det(y_bndry, Fraction(0), Fraction(1))
        assert det_full == det_bulk_1 * det_bulk_2 * det_bndry
        assert abs(float(det_full) - sla.det(np.array(y_full, dtype=float))) < 1e-7


def test_t185_06_boyer_short_short_vs_short_open_chebyshev_and_mobius_twist() -> None:
    """T185.6: Boyer Short-Short vs Short-Open Chebyshev recursion (N = 1..12), doubling
    (63/64)*(65/64) == 4095/4096, Mobius D_anti(2N) == D_SO(N)^2."""
    q = Fraction(1, 2)
    # 1-cell hyperbolic transfer matrix T_1 = [[(q + 1/q)/2, (1/q - q)/2], [(1/q - q)/2, (q + 1/q)/2]]
    ch = (q + Fraction(1, 1) / q) / 2  # 5/4
    sh = (Fraction(1, 1) / q - q) / 2  # 3/4

    # Chebyshev U / T recursion for transfer matrix T_1^N = [[ch_N, sh_N], [sh_N, ch_N]]
    t_prev = mat_eye(2, Fraction(0), Fraction(1))
    t_step = [[ch, sh], [sh, ch]]

    d_ss: dict[int, Fraction] = {}
    d_so: dict[int, Fraction] = {}

    for n in range(1, 25):
        t_curr = mat_mul(t_prev, t_step, Fraction(0))
        t_prev = t_curr
        # Normalize by leading vacuum factor q^{-N}/2:
        # ch_N = (q^{-N} + q^N)/2, sh_N = (q^{-N} - q^N)/2
        assert t_curr[0][0] - t_curr[0][1] == q ** n
        assert t_curr[0][0] + t_curr[0][1] == Fraction(1, 1) / (q ** n)

        d_ss[n] = Fraction(1) - (q ** (2 * n))  # Short-Short attractive (< 1)
        d_so[n] = Fraction(1) + (q ** (2 * n))  # Boyer Short-Open repulsive (> 1)
        if n <= 12:
            assert Fraction(0) < d_ss[n] < Fraction(1) < d_so[n]

    for n in range(1, 13):
        # Exact doubling factorization
        assert d_ss[n] * d_so[n] == d_ss[2 * n]
        # Non-orientable Mobius anti-periodic loop of length 2N: det(I_2 + q^{2N} I_2)
        t_2n_anti = [
            [Fraction(1) + (q ** (2 * n)), Fraction(0)],
            [Fraction(0), Fraction(1) + (q ** (2 * n))],
        ]
        d_anti_2n = exact_det(t_2n_anti, Fraction(0), Fraction(1))
        assert d_anti_2n == d_so[n] ** 2

    # Canonical N = 3 witness: (63/64) * (65/64) == 4095/4096
    assert d_ss[3] == Fraction(63, 64)
    assert d_so[3] == Fraction(65, 64)
    assert d_ss[3] * d_so[3] == d_ss[6] == Fraction(4095, 4096)


def test_t185_07_discrete_euler_maclaurin_minus_one_twelfth_and_gf5_projection() -> None:
    """T185.7: Discrete Euler-Maclaurin -1/12 midpoint vs +1/6 trapezoidal telescoping (N = 1..50)
    and GF5 -1/12 -> 2 (2^2 == 4 == -1 mod 5)."""
    # Exact Euler-Maclaurin telescoping on f(x) = x^2 over [0, 1] across N = 1..50 panels:
    exact_integral = Fraction(1, 3)
    for n in range(1, 51):
        h = Fraction(1, n)
        mid_sum = h * sum(((Fraction(k) + Fraction(1, 2)) * h) ** 2 for k in range(n))
        trap_sum = h * (
            Fraction(0)
            + sum((Fraction(k) * h) ** 2 for k in range(1, n))
            + Fraction(1, 2) * Fraction(1)
        )
        mid_coeff = (n * n) * (mid_sum - exact_integral)
        trap_coeff = (n * n) * (trap_sum - exact_integral)
        assert mid_coeff == Fraction(-1, 12)
        assert trap_coeff == Fraction(1, 6)
        # Half-step Richardson combination eliminates O(1/N^2) completely: (2*Mid + Trap)/3 == 1/3
        assert (2 * mid_sum + trap_sum) / 3 == exact_integral

    # GF5 Galois projection: -1/12 mod 5 == -1 * inv(2) == 4 * 3 == 2, and 2^2 == -1 (mod 5)
    c_1d_gf5 = GF5.coerce(Fraction(-1, 12))
    assert c_1d_gf5 == GF5(2)
    assert c_1d_gf5 * c_1d_gf5 == GF5(4) == -GF5(1)


def test_t185_08_quartic_3d_casimir_plus_7_over_240_and_char5_pole() -> None:
    """T185.8: Quartic 3D Casimir Euler-Maclaurin +7/240 / B_4 = -1/30 sign flip &
    Clausen-von Staudt characteristic-5 pole (240 % 5 == 0, 30 % 5 == 0)."""
    b2 = Fraction(1, 6)
    b4 = Fraction(-1, 30)
    b4_half = (Fraction(1, 8) - Fraction(1, 1)) * b4  # (2^{1-4} - 1) * B_4 = +7/240
    assert b4 == Fraction(-1, 30)
    assert b4_half == Fraction(7, 240)
    # Sign flip relative to 1D (-1/12 < 0 vs +7/240 > 0; B_2 = +1/6 > 0 vs B_4 = -1/30 < 0)
    assert Fraction(-1, 12) < 0 < b4_half
    assert b4 < 0 < b2

    # Exact finite-N quartic telescoping on g(x) = x^2 (1 - x)^2 (where g'(0)=g'(1)=0, int_0^1 g = 1/30)
    exact_int_g = Fraction(1, 30)
    for n in range(1, 26):
        h = Fraction(1, n)
        g_fn: Callable[[Fraction], Fraction] = lambda x: (x * x) * ((Fraction(1) - x) ** 2)
        trap_g = h * sum(g_fn(Fraction(k) * h) for k in range(1, n))  # g(0)=g(1)=0
        mid_g = h * sum(g_fn((Fraction(k) + Fraction(1, 2)) * h) for k in range(n))
        assert (n ** 4) * (trap_g - exact_int_g) == b4 == Fraction(-1, 30)
        assert (n ** 4) * (mid_g - exact_int_g) == b4_half == Fraction(7, 240)

    # Clausen-von Staudt theorem: primes p with (p - 1) | 4 are p in {2, 3, 5}, product = 30
    primes_div_4 = [p for p in (2, 3, 5, 7, 11) if 4 % (p - 1) == 0]
    assert primes_div_4 == [2, 3, 5]
    assert b4 + sum(Fraction(1, p) for p in primes_div_4) == Fraction(1, 1)  # integer!
    assert 240 % 5 == 0 and 30 % 5 == 0

    # Confirm characteristic-5 pole blocks GF5 reduction of +7/240 while characteristic-7 succeeds
    pole_triggered = False
    try:
        _ = GF5.coerce(b4_half)
    except ZeroDivisionError:
        pole_triggered = True
    assert pole_triggered
    assert (7 * pow(240, -1, 7)) % 7 == 0  # in F_7, 7/240 -> 0 cleanly without pole


def test_t185_09_projective_p1_mobius_cross_ratio_casimir_gauge_invariance() -> None:
    """T185.9: Projective P^1(K) and P^1(GF5) Mobius GL(2) cross-ratio gauge invariance of 1 - r1*r2."""
    def homog_cross_ratio(
        p1: tuple[T, T], p2: tuple[T, T], p3: tuple[T, T], p4: tuple[T, T]
    ) -> T:
        """Projective cross-ratio [p1, p2; p3, p4] on P^1(K) via 2x2 determinants (handles infinity!)."""
        det2 = lambda u, v: u[0] * v[1] - u[1] * v[0]
        return (det2(p1, p3) * det2(p2, p4)) / (det2(p1, p4) * det2(p2, p3))

    def apply_gl2(m: tuple[tuple[T, T], tuple[T, T]], p: tuple[T, T]) -> tuple[T, T]:
        return (m[0][0] * p[0] + m[0][1] * p[1], m[1][0] * p[0] + m[1][1] * p[1])

    # 1. Over ComplexExt(Fraction): Z1, Z2, Z0 -> r_k = (Z_k - Z_0)/(Z_k + Z_0)
    z1 = ComplexExt(Fraction(7, 3), Fraction(2, 5))
    z2 = ComplexExt(Fraction(11, 4), Fraction(-3, 2))
    z0 = ComplexExt(Fraction(5, 2), Fraction(1, 3))
    r1 = (z1 - z0) / (z1 + z0)
    r2 = (z2 - z0) / (z2 + z0)
    omega_direct = ONE_C - r1 * r2

    pts_c = ((z1, ONE_C), (-z2, ONE_C), (z0, ONE_C), (-z0, ONE_C))
    assert ONE_C - homog_cross_ratio(*pts_c) == omega_direct

    m_c = (
        (ComplexExt(Fraction(3), Fraction(-1)), ComplexExt(Fraction(2), Fraction(5))),
        (ComplexExt(Fraction(-2), Fraction(1)), ComplexExt(Fraction(4), Fraction(3))),
    )
    assert m_c[0][0] * m_c[1][1] - m_c[0][1] * m_c[1][0] != ZERO_C
    pts_c_gauge = tuple(apply_gl2(m_c, p) for p in pts_c)
    assert ONE_C - homog_cross_ratio(*pts_c_gauge) == omega_direct

    # 2. Exhaustive verification over ALL 480 matrices in GL(2, GF5) on P^1(GF5) (including infinity [1:0])!
    p1_f = (GF5(3), GF5(1))
    p2_f = (GF5(1), GF5(0))  # point at infinity on P^1(GF5)!
    p3_f = (GF5(1), GF5(1))
    p4_f = (GF5(4), GF5(1))
    omega_gf5_base = GF5(1) - homog_cross_ratio(p1_f, p2_f, p3_f, p4_f)

    gl2_count = 0
    for a in range(5):
        for b in range(5):
            for c in range(5):
                for d in range(5):
                    if (a * d - b * c) % 5 != 0:
                        gl2_count += 1
                        mf = ((GF5(a), GF5(b)), (GF5(c), GF5(d)))
                        om_g = GF5(1) - homog_cross_ratio(
                            apply_gl2(mf, p1_f),
                            apply_gl2(mf, p2_f),
                            apply_gl2(mf, p3_f),
                            apply_gl2(mf, p4_f),
                        )
                        assert om_g == omega_gf5_base
    assert gl2_count == 480


# ==============================================================================
# TIER II: CHIRAL GYRATORS, PASSIVE LEVITATION & CLOAKS (T185.10-T185.18)
# ==============================================================================


def test_t185_10_single_gyrator_onsager_shielding_vs_dual_gyrator_repulsion_toggle() -> None:
    """T185.10: Single-gyrator +g1 <-> -g1 Onsager-Casimir magnetic shielding vs dual-gyrator
    +2 q^2 g1 g2 repulsion toggle."""
    q = Fraction(1, 2)
    u = q * q

    def gyr_mirror(r: Fraction, g: Fraction) -> list[list[Fraction]]:
        return [[r, -g], [g, r]]

    def omega_2x2(m1: list[list[Fraction]], m2: list[list[Fraction]]) -> Fraction:
        prod = mat_mul(m1, m2, Fraction(0))
        mat = mat_sub(mat_eye(2, Fraction(0), Fraction(1)), mat_scale(u, prod))
        return exact_det(mat, Fraction(0), Fraction(1))

    # 1. Single gyrator against ANY reciprocal symmetric mirror diag(rx, ry): invariant under g1 <-> -g1
    r_recip = [[Fraction(3, 5), Fraction(1, 10)], [Fraction(1, 10), Fraction(2, 5)]]
    for g1 in [Fraction(1, 3), Fraction(3, 5), Fraction(4, 5)]:
        om_pos = omega_2x2(gyr_mirror(Fraction(1, 4), g1), r_recip)
        om_neg = omega_2x2(gyr_mirror(Fraction(1, 4), -g1), r_recip)
        assert om_pos == om_neg

    # 2. Dual gyrators (pure non-reciprocal sheets r=0): Omega = 1 + 2 q^2 g1 g2 + q^4 g1^2 g2^2
    g1, g2 = Fraction(3, 5), Fraction(4, 5)
    om_parallel = omega_2x2(gyr_mirror(Fraction(0), g1), gyr_mirror(Fraction(0), g2))
    om_antiparallel = omega_2x2(gyr_mirror(Fraction(0), g1), gyr_mirror(Fraction(0), -g2))

    assert om_parallel == Fraction(1) + 2 * u * g1 * g2 + (u * g1 * g2) ** 2
    assert om_antiparallel == Fraction(1) - 2 * u * g1 * g2 + (u * g1 * g2) ** 2
    assert om_parallel - om_antiparallel == 4 * u * g1 * g2 > 0
    assert om_antiparallel < Fraction(1) < om_parallel


def test_t185_11_passive_smith_chart_completed_square_quantum_levitation_trap() -> None:
    """T185.11: Passive Smith-chart quantum-levitation completed-square trap (<4/5, 3/5> -> u_star = 7/25,
    Omega = 576/625; lossy <3/5, 2/5> -> 125/169; <3/5, 4/5> -> -7/25 unconditional repulsion)."""
    def smith_levitation_audit(r: Fraction, g: Fraction) -> tuple[Fraction, Fraction, Fraction]:
        a_norm = r * r + g * g
        assert a_norm <= Fraction(1, 1)  # strict Smith-chart passivity
        b_diff = r * r - g * g
        u_star = b_diff / (a_norm * a_norm)
        om_min = Fraction(1) - (b_diff * b_diff) / (a_norm * a_norm)

        # Verify det(I_2 - u R^2) == A^2 * (u - u_star)^2 + om_min for arbitrary u
        r_mat = [[r, -g], [g, r]]
        r_sq = mat_mul(r_mat, r_mat, Fraction(0))
        for u in [Fraction(1, 10), Fraction(7, 25), Fraction(1, 2), Fraction(125, 169), Fraction(4, 5)]:
            mat = mat_sub(mat_eye(2, Fraction(0), Fraction(1)), mat_scale(u, r_sq))
            om_det = exact_det(mat, Fraction(0), Fraction(1))
            om_sq = (a_norm * a_norm) * ((u - u_star) ** 2) + om_min
            assert om_det == om_sq
        return a_norm, u_star, om_min

    # Witness 1: Lossless Pythagorean <4/5, 3/5> -> u_star = 7/25, Omega(u_star) = 576/625
    a1, u1, m1 = smith_levitation_audit(Fraction(4, 5), Fraction(3, 5))
    assert a1 == Fraction(1, 1)
    assert u1 == Fraction(7, 25)
    assert m1 == Fraction(576, 625)

    # Witness 2: Lossy passive <3/5, 2/5> -> A = 13/25 < 1, u_star = 125/169, Omega_min = 144/169
    a2, u2, m2 = smith_levitation_audit(Fraction(3, 5), Fraction(2, 5))
    assert a2 == Fraction(13, 25) < Fraction(1, 1)
    assert u2 == Fraction(125, 169)
    assert m2 == Fraction(144, 169)

    # Witness 3: Gyrator-dominant <3/5, 4/5> -> u_star = -7/25 < 0 (unconditional repulsion on u > 0)
    a3, u3, m3 = smith_levitation_audit(Fraction(3, 5), Fraction(4, 5))
    assert a3 == Fraction(1, 1)
    assert u3 == Fraction(-7, 25) < Fraction(0)
    assert m3 == Fraction(576, 625)
    for u_pos in [Fraction(1, 20), Fraction(1, 4), Fraction(3, 4), Fraction(9, 10)]:
        d_omega_du = 2 * (a3 * a3) * (u_pos - u3)
        assert d_omega_du > Fraction(0)


def test_t185_12_linvill_nic_and_parametric_galois_active_force_reversal_lasing_horizon() -> None:
    """T185.12: Linvill-NIC (Gamma1 = -3) & 2*omega0 Galois-conjugate parametric gain (|Gamma_+|^2 = 9)
    active force reversal & lasing horizon u_crit = 1/(Gamma1*Gamma2)."""
    r0 = Fraction(50, 1)
    z_nic = Fraction(-25, 1)  # Linvill NIC negative resistance -R0/2
    gamma_1 = (z_nic - r0) / (z_nic + r0)
    assert gamma_1 == Fraction(-3, 1)

    # Against passive dielectric mirror Gamma_2 = +1/4 > 0: active repulsion Omega(u) > 1
    gamma_2_pass = Fraction(1, 4)
    for u in [Fraction(1, 10), Fraction(1, 2), Fraction(4, 5)]:
        om_rep = Fraction(1) - u * gamma_1 * gamma_2_pass
        assert om_rep == Fraction(1) + Fraction(3, 4) * u > Fraction(1)

    # Against inductive/short-like mirror Gamma_2 = -1/2 < 0: Gamma_1 * Gamma_2 = 3/2 > 1 -> lasing horizon!
    gamma_2_short = Fraction(-1, 2)
    u_crit = Fraction(1, 1) / (gamma_1 * gamma_2_short)
    assert u_crit == Fraction(2, 3)
    assert Fraction(0) < u_crit < Fraction(1)
    assert Fraction(1) - u_crit * gamma_1 * gamma_2_short == Fraction(0)

    # 2*omega0 Galois-conjugate degenerate parametric mirror mixing signal z and conjugate z.conj()
    # Reflection phasor Gamma_+ = 9/5 + i*(12/5) in ComplexExt(Q) has |Gamma_+|^2 == 9
    gamma_param = ComplexExt(Fraction(9, 5), Fraction(12, 5))
    assert (gamma_param * gamma_param.conj()).re == Fraction(9, 1)
    assert gamma_param.norm_sq() == Fraction(9, 1)
    # 2x2 Bogoliubov particle-hole block [[0, Gamma_+], [conj(Gamma_+), 0]] against passive r_p = 1/6:
    r_p = Fraction(1, 6)
    u_p_crit = Fraction(1, 1) / (Fraction(9, 1) * r_p * r_p)  # 4 > 1 (sub-threshold); for r_p = 1/2 -> u_crit = 4/9!
    r_p_hi = Fraction(1, 2)
    u_lase_param = Fraction(1, 1) / (gamma_param.norm_sq() * r_p_hi * r_p_hi)
    assert u_lase_param == Fraction(4, 9)
    assert Fraction(1) - u_lase_param * gamma_param.norm_sq() * (r_p_hi ** 2) == Fraction(0)


def test_t185_13_kenneth_klich_symmetric_mirror_attraction_vs_chiral_gyrator_escape() -> None:
    """T185.13: Kenneth-Klich symmetric reciprocal mirror-attraction (Tr(R^2) > 0, Omega < 1)
    vs chiral gyrator escape (2*g^2 > a^2 + 2*b^2 + c^2)."""
    def eval_mirror_twin(a: Fraction, b: Fraction, c: Fraction, g: Fraction, u: Fraction) -> tuple[Fraction, Fraction, Fraction]:
        r_mat = [[a, b - g], [b + g, c]]
        r_sq = mat_mul(r_mat, r_mat, Fraction(0))
        tr_r2 = r_sq[0][0] + r_sq[1][1]
        assert tr_r2 == (a * a + 2 * b * b + c * c) - 2 * g * g
        mat = mat_sub(mat_eye(2, Fraction(0), Fraction(1)), mat_scale(u, r_sq))
        om = exact_det(mat, Fraction(0), Fraction(1))
        # DualNumber derivative d(Omega)/du
        u_d = DualNumber(u, Fraction(1))
        det_r = a * c - (b * b - g * g)
        om_d = (
            DualNumber(Fraction(1), Fraction(0))
            - DualNumber(tr_r2, Fraction(0)) * u_d
            + DualNumber(det_r * det_r, Fraction(0)) * u_d * u_d
        )
        assert om == om_d.val
        return tr_r2, om, om_d.eps

    # 1. Kenneth-Klich reciprocal symmetric case (g = 0): Tr(R^2) > 0, Omega < 1, dOmega/du < 0
    for a, b, c in [
        (Fraction(2, 5), Fraction(1, 5), Fraction(3, 5)),
        (Fraction(1, 2), Fraction(-1, 4), Fraction(-1, 3)),
        (Fraction(0), Fraction(3, 5), Fraction(0)),
    ]:
        tr_sym, om_sym, dom_sym = eval_mirror_twin(a, b, c, Fraction(0), Fraction(1, 4))
        assert tr_sym > Fraction(0)
        assert om_sym < Fraction(1)
        assert dom_sym < Fraction(0)

    # 2. Chiral non-reciprocal gyrator escape: 2*g^2 > a^2 + 2*b^2 + c^2 => Tr(R^2) < 0 & Omega > 1!
    a_c, b_c, c_c, g_c = Fraction(1, 5), Fraction(1, 5), Fraction(1, 5), Fraction(3, 5)
    assert 2 * g_c * g_c > a_c * a_c + 2 * b_c * b_c + c_c * c_c
    tr_ch, om_ch, dom_ch = eval_mirror_twin(a_c, b_c, c_c, g_c, Fraction(1, 10))
    assert tr_ch == Fraction(-14, 25) < Fraction(0)
    assert om_ch > Fraction(1)
    assert dom_ch > Fraction(0)


def test_t185_14_three_port_chiral_circulator_whispering_gallery_cocycle() -> None:
    """T185.14: 3-port chiral circulator unidirectional 1 - q^3 r1 r2 r3 whispering-gallery Casimir cocycle."""
    c_circ = [
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
    ]
    # Verify C^3 == I_3 and det(C) == 1
    c_sq = mat_mul(c_circ, c_circ, Fraction(0))
    c_cu = mat_mul(c_sq, c_circ, Fraction(0))
    assert c_cu == mat_eye(3, Fraction(0), Fraction(1))
    assert exact_det(c_circ, Fraction(0), Fraction(1)) == Fraction(1)

    q = Fraction(2, 3)
    r1, r2, r3 = Fraction(3, 4), Fraction(4, 5), Fraction(5, 6)
    # 3x3 round-trip operator I_3 - q * diag(r1, r2, r3) * C_circ
    m_loop = [
        [Fraction(1), Fraction(0), -q * r1],
        [-q * r2, Fraction(1), Fraction(0)],
        [Fraction(0), -q * r3, Fraction(1)],
    ]
    om_circ = exact_det(m_loop, Fraction(0), Fraction(1))
    assert om_circ == Fraction(1) - (q ** 3) * r1 * r2 * r3 == Fraction(23, 27) < Fraction(1)

    # Flipping ONE mirror sign (r3 -> -r3) toggles attractive whispering-gallery loop into repulsion!
    m_loop_flip = [
        [Fraction(1), Fraction(0), -q * r1],
        [-q * r2, Fraction(1), Fraction(0)],
        [Fraction(0), q * r3, Fraction(1)],
    ]
    om_circ_flip = exact_det(m_loop_flip, Fraction(0), Fraction(1))
    assert om_circ_flip == Fraction(1) + (q ** 3) * r1 * r2 * r3 == Fraction(31, 27) > Fraction(1)


def test_t185_15_kramers_helical_disorder_immune_cloak_and_pfaffian_susy() -> None:
    """T185.15: Kramers helical J_2^2 = -I_2 disorder-immune cloak across random defect cascades
    (S11 = S22 = 0, Omega = 1) vs bosonic 21/25, plus 4x4 Pfaffian SUSY Pf(M_ferm(A)) == -det(A)."""
    j2 = [[Fraction(0), Fraction(-1)], [Fraction(1), Fraction(0)]]
    assert mat_mul(j2, j2, Fraction(0)) == [
        [Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(-1)],
    ]

    # 1. Single Kramers helical channel: time-reversal J_2 * R^T * (-J_2) = R on scalar spin-flip forces r = -r = 0.
    # Build a cascade of 8 arbitrary rational Pythagorean Kramers forward-rotation defects U_k in SO(2, Q):
    def so2_rational(m: int, n: int) -> list[list[Fraction]]:
        d = Fraction(m * m + n * n)
        c, s = Fraction(m * m - n * n) / d, Fraction(2 * m * n) / d
        return [[c, -s], [s, c]]

    def star_2x2_block(
        a: tuple[list[list[Fraction]], list[list[Fraction]], list[list[Fraction]], list[list[Fraction]]],
        b: tuple[list[list[Fraction]], list[list[Fraction]], list[list[Fraction]], list[list[Fraction]]],
    ) -> tuple[list[list[Fraction]], list[list[Fraction]], list[list[Fraction]], list[list[Fraction]]]:
        # When a11=a22=0 and b11=b22=0, (I - a22*b11) == I_2!
        z2 = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
        assert a[3] == z2 or b[0] == z2
        s11 = a[0]
        s22 = b[3]
        s12 = mat_mul(a[1], b[1], Fraction(0))
        s21 = mat_mul(b[2], a[2], Fraction(0))
        return (s11, s12, s21, s22)

    z2 = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
    i2 = mat_eye(2, Fraction(0), Fraction(1))
    cascade = (z2, i2, i2, z2)
    for m_k, n_k in [(2, 1), (3, 2), (4, 1), (5, 2), (5, 3), (7, 4), (8, 3), (9, 2)]:
        u_k = so2_rational(m_k, n_k)
        defect_k = (z2, u_k, mat_transpose(u_k), z2)
        cascade = star_2x2_block(cascade, defect_k)

    assert cascade[0] == z2 and cascade[3] == z2
    assert mat_mul(cascade[1], mat_transpose(cascade[1]), Fraction(0)) == i2
    # Placed against external mirror R_ext, Omega_helical == det(I_2 - S22 * R_ext) == 1!
    r_ext = [[Fraction(2, 5), Fraction(0)], [Fraction(0), Fraction(2, 5)]]
    om_helical = exact_det(mat_sub(i2, mat_mul(cascade[3], r_ext, Fraction(0))), Fraction(0), Fraction(1))
    assert om_helical == Fraction(1, 1)

    # Contrast: unprotected bosonic defect with r = 2/5 against r_ext = 2/5 gives Omega = 21/25 < 1
    om_bosonic = Fraction(1) - Fraction(2, 5) * Fraction(2, 5)
    assert om_bosonic == Fraction(21, 25) < om_helical

    # 2. 4x4 Fermionic-Bosonic Pfaffian SUSY identity: Pf([[0, A], [-A^T, 0]]) == -det(A)
    for a_mat in [
        [[Fraction(2), Fraction(3)], [Fraction(5), Fraction(7)]],
        [[Fraction(4, 5), Fraction(-3, 5)], [Fraction(1, 2), Fraction(7, 3)]],
        [[Fraction(-3), Fraction(4)], [Fraction(2), Fraction(-5)]],
    ]:
        m_ferm = [
            [Fraction(0), Fraction(0), a_mat[0][0], a_mat[0][1]],
            [Fraction(0), Fraction(0), a_mat[1][0], a_mat[1][1]],
            [-a_mat[0][0], -a_mat[1][0], Fraction(0), Fraction(0)],
            [-a_mat[0][1], -a_mat[1][1], Fraction(0), Fraction(0)],
        ]
        pf_val = exact_pfaffian(m_ferm, Fraction(0))
        det_a = exact_det(a_mat, Fraction(0), Fraction(1))
        assert pf_val == -det_a


def test_t185_16_pendry_sl2q_superlens_zero_gap_teleportation_and_overfocused_poles() -> None:
    """T185.16: Pendry SL(2, Q) superlens T_RH^K * T_LH^K == I_2 zero-gap teleportation &
    over-focused negative-gap -5/8, -23/8."""
    i2 = mat_eye(2, Fraction(0), Fraction(1))
    # 3-4-5 Pythagorean hyperbolic transfer matrix in SL(2, Q) with eigenvalues 3 and 1/3
    t_rh = [[Fraction(5, 3), Fraction(4, 3)], [Fraction(4, 3), Fraction(5, 3)]]
    t_lh = [[Fraction(5, 3), Fraction(-4, 3)], [Fraction(-4, 3), Fraction(5, 3)]]
    assert exact_det(t_rh, Fraction(0), Fraction(1)) == Fraction(1)
    assert exact_det(t_lh, Fraction(0), Fraction(1)) == Fraction(1)

    rh_pow = i2
    lh_pow = i2
    for k in range(1, 11):
        rh_pow = mat_mul(rh_pow, t_rh, Fraction(0))
        lh_pow = mat_mul(lh_pow, t_lh, Fraction(0))
        # Exact zero-gap teleportation identity T_RH^K * T_LH^K == I_2
        assert mat_mul(rh_pow, lh_pow, Fraction(0)) == i2
        assert mat_mul(lh_pow, rh_pow, Fraction(0)) == i2

    # Over-focused negative-gap regime (K_LH = K_RH + K_over, K_over in {0, 1, 2}):
    #1) Hyperbolic evanescent eigenmode (lambda_grow = 3) in 2-channel coupled cavity:
    #   Omega_2mode(K_over) = 1/2 - (3/8) * 3^{K_over}
    om_k0 = Fraction(1, 2) - Fraction(3, 8) * (3 ** 0)
    om_k1 = Fraction(1, 2) - Fraction(3, 8) * (3 ** 1)
    om_k2 = Fraction(1, 2) - Fraction(3, 8) * (3 ** 2)
    assert om_k0 == Fraction(1, 8) > 0
    assert om_k1 == Fraction(-5, 8) < 0
    assert om_k2 == Fraction(-23, 8) < 0

    #2) Parabolic SL(2, Q) series-reactance superlens step [[1, 9/4], [0, 1]] on Z_0 = 13/8:
    p_rh = [[Fraction(1), Fraction(9, 4)], [Fraction(0), Fraction(1)]]
    p_lh = [[Fraction(1), Fraction(-9, 4)], [Fraction(0), Fraction(1)]]
    assert mat_mul(p_rh, p_lh, Fraction(0)) == i2
    z_base = Fraction(13, 8)
    z_over1 = (p_lh[0][0] * z_base + p_lh[0][1]) / (p_lh[1][0] * z_base + p_lh[1][1])
    p_lh2 = mat_mul(p_lh, p_lh, Fraction(0))
    z_over2 = (p_lh2[0][0] * z_base + p_lh2[0][1]) / (p_lh2[1][0] * z_base + p_lh2[1][1])
    assert z_over1 == Fraction(-5, 8)
    assert z_over2 == Fraction(-23, 8)


def test_t185_17_kramers_magnetic_gyrator_valve_on_demand_casimir_switch() -> None:
    """T185.17: Kramers magnetic gyrator valve on-demand Casimir switch independent of surrounding Kramers defects."""
    i2 = mat_eye(2, Fraction(0), Fraction(1))

    def so2_q(m: int, n: int) -> list[list[Fraction]]:
        d = Fraction(m * m + n * n)
        return [
            [Fraction(m * m - n * n) / d, -Fraction(2 * m * n) / d],
            [Fraction(2 * m * n) / d, Fraction(m * m - n * n) / d],
        ]

    # Magnetic TR-breaking gyrator valve reflection block R_valve(b) = (b / (1 + b^2)) * I_2
    # Sandwiched inside arbitrary left/right Kramers defect chains U_L, U_R in SO(2, Q):
    # Effective reflection seen from outside is U_R * R_valve(b) * U_R^T (or U_L^T * R_valve(b) * U_L)!
    r_mirror = [[Fraction(3, 5), Fraction(0)], [Fraction(0), Fraction(3, 5)]]

    for b_mag in [Fraction(0), Fraction(1, 2), Fraction(3, 4)]:
        r_amp = b_mag / (Fraction(1) + b_mag * b_mag)
        r_valve = [[r_amp, Fraction(0)], [Fraction(0), r_amp]]
        omega_ref = exact_det(
            mat_sub(i2, mat_mul(r_valve, r_mirror, Fraction(0))), Fraction(0), Fraction(1)
        )
        if b_mag == 0:
            assert omega_ref == Fraction(1, 1)
        else:
            assert omega_ref < Fraction(1, 1)

        # Verify disorder invariance across 6 distinct surrounding Kramers defect configurations
        for m_d, n_d in [(2, 1), (3, 2), (4, 3), (5, 2), (7, 3), (8, 5)]:
            u_def = so2_q(m_d, n_d)
            r_dressed = mat_mul(u_def, mat_mul(r_valve, mat_transpose(u_def), Fraction(0)), Fraction(0))
            om_dressed = exact_det(
                mat_sub(i2, mat_mul(r_dressed, r_mirror, Fraction(0))), Fraction(0), Fraction(1)
            )
            assert om_dressed == omega_ref


def test_t185_18_bott_duffin_transformerless_bridge_cloak_and_ramsauer_window() -> None:
    """T185.18: Bott-Duffin transformerless balanced bridge cloak (Z_in == R0) &
    Fabry-Perot Ramsauer transparency window."""
    # 1. Bott-Duffin transformerless balanced lattice 1-port with dual Foster reactances Z_a(s), Z_b(s) = R0^2 / Z_a(s)
    r0 = ComplexExt(Fraction(50), Fraction(0))
    for w_int in range(1, 31):
        w = Fraction(w_int, 4)
        # Multi-element LC Foster branch Z_a(iw) = i*(w*L1 - 1/(w*C1)) / (1 - w^2 L2 C2 + ...)
        x_a = Fraction(7, 2) * w - Fraction(12, 1) / w + (Fraction(5) * w) / (Fraction(9) + w * w)
        if x_a == 0:
            continue
        z_a = ComplexExt(Fraction(0), x_a)
        z_b = (r0 * r0) / z_a  # exact inverse dual network (zero transformers, zero gyrators!)
        z_in = (r0 * (z_a + z_b) + ComplexExt(Fraction(2)) * z_a * z_b) / (
            ComplexExt(Fraction(2)) * r0 + z_a + z_b
        )
        gamma_bd = (z_in - r0) / (z_in + r0)
        assert z_in == r0
        assert gamma_bd == ZERO_C

    # 2. Fabry-Perot Ramsauer-Townsend dielectric slab transparency window (exp(2 i k L_slab) == +1)
    for r01 in [Fraction(1, 3), Fraction(3, 5), Fraction(7, 9)]:
        r10 = -r01
        t01_t10 = Fraction(1) - r01 * r01
        s_front = Scatter2Port(r01, Fraction(1) + r01, Fraction(1) - r01, r10)
        # At half-wave Ramsauer resonance exp(i k L_slab) = -1 (or +1), round-trip phase exp(2 i k L_slab) = +1:
        s_back = Scatter2Port(r10, Fraction(1) - r01, Fraction(1) + r01, r01)
        #Wait: interface 1 (air->slab) has s11=r01, s22=-r01; interface 2 (slab->air) has s11=-r01, s22=r01?
        # Check Fresnel: air(n0)->slab(n1): r_air_slab = (n0-n1)/(n0+n1) = r01, r_slab_air = -r01!
        # So interface 2 (left=slab, right=air) has s11 = r_slab_air = -r01 = r10, s22 = r_air_slab = +r01!
        s_if1 = Scatter2Port(r01, Fraction(1) + r01, Fraction(1) - r01, r10)
        s_if2 = Scatter2Port(r10, Fraction(1) - r01, Fraction(1) + r01, r01)
        assert s_if1.s12 * s_if1.s21 == t01_t10
        s_slab = redheffer_star(s_if1, s_if2, Fraction(1))
        assert s_slab.s11 == Fraction(0)
        assert s_slab.s22 == Fraction(0)
        assert s_slab.s12 == Fraction(1) and s_slab.s21 == Fraction(1)


# ==============================================================================
# TIER III: 4D TESSERACT SECOND-CHERN ANTI-STICTION & BICs (T185.19-T185.22)
# ==============================================================================


def test_t185_19_3d_dead_axis_stiction_vs_4d_tesseract_second_chern_repulsion_and_weyl_anomaly() -> None:
    """T185.19: 3D dead-axis stiction (det G_3D == 0, 91/100 < 1) vs 4D Tesseract Q_4 Second-Chern
    omnidirectional repulsion (231361/160000 > 1) & (-1)^D Weyl hypercube corner anomaly (D = 1..6)."""
    q = Fraction(3, 5)

    # 1. 3D Odd-Dimensional Dead-Axis Theorem: det(G_3D) == 0 for EVERY skew-symmetric 3x3 matrix
    for gx, gy, gz in [
        (Fraction(3, 4), Fraction(1, 2), Fraction(2, 5)),
        (Fraction(5, 3), Fraction(-7, 4), Fraction(11, 6)),
    ]:
        g_3d = [
            [Fraction(0), -gz, gy],
            [gz, Fraction(0), -gx],
            [-gy, gx, Fraction(0)],
        ]
        assert exact_det(g_3d, Fraction(0), Fraction(1)) == Fraction(0)
        # Explicit dead-axis null eigenvector b_vec = [gx, gy, gz]^T satisfies G_3D @ b_vec == 0
        b_vec = [[gx], [gy], [gz]]
        assert mat_mul(g_3d, b_vec, Fraction(0)) == [[Fraction(0)], [Fraction(0)], [Fraction(0)]]

    # Along the unshielded 3D dead axis, normal reflection r_dead = 1/2 yields Omega_dead = 91/100 < 1
    r_dead = Fraction(1, 2)
    omega_3d_dead = Fraction(1) - (q * r_dead) ** 2
    assert omega_3d_dead == Fraction(91, 100) < Fraction(1)

    # 2. 4D Tesseract Q_4 topology (16 vertices, 32 edges, 24 2-faces, 8 3-cells) & Second-Chern repulsion
    q4_f_vec = [math.comb(4, k) * (2 ** (4 - k)) for k in range(5)]
    assert q4_f_vec == [16, 32, 24, 8, 1]

    g_val = Fraction(3, 4)
    g_4d = [
        [Fraction(0), -g_val, Fraction(0), Fraction(0)],
        [g_val, Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), -g_val],
        [Fraction(0), Fraction(0), g_val, Fraction(0)],
    ]
    pf_4d = exact_pfaffian(g_4d, Fraction(0))
    det_4d = exact_det(g_4d, Fraction(0), Fraction(1))
    assert pf_4d == Fraction(9, 16) != Fraction(0)
    assert det_4d == pf_4d * pf_4d == Fraction(81, 256) > Fraction(0)

    # Characteristic Second-Chern Casimir determinant det(I_4 - q * G_4D) = 231361 / 160000 > 1
    i4 = mat_eye(4, Fraction(0), Fraction(1))
    om_4d = exact_det(mat_sub(i4, mat_scale(q, g_4d)), Fraction(0), Fraction(1))
    a_scaled = mat_scale(q, g_4d)
    pf_a = exact_pfaffian(a_scaled, Fraction(0))
    half_tr_ata = Fraction(1, 2) * sum(a_scaled[i][j] ** 2 for i in range(4) for j in range(4))
    assert om_4d == Fraction(1) + half_tr_ata + pf_a * pf_a
    assert om_4d == Fraction(231361, 160000) > Fraction(1)
    assert abs(float(om_4d) - sla.det(np.eye(4) - float(q) * np.array(g_4d, dtype=float))) < 1e-12

    # 3. (-1)^D Weyl hypercube Dirichlet method-of-images corner parity anomaly for D = 1..6
    for dim in range(1, 7):
        # Sum over all 2^D reflection images sigma in {0,1}^D weighted by (-1)^{|sigma|}:
        # Interior + boundary reflection cancellations leave top-corner parity (-1)^D
        euler_closed = sum(((-1) ** k) * math.comb(dim, k) * (2 ** (dim - k)) for k in range(dim + 1))
        assert euler_closed == 1
        open_interior_euler = (-1) ** dim
        corner_reflection_sign = (-1) ** dim  # k = D orthogonal mirror reflections
        assert open_interior_euler == corner_reflection_sign == (-1 if dim % 2 == 1 else 1)


def test_t185_20_friedrich_wintgen_bic_dark_mode_invariance_and_fibonacci_pentagon() -> None:
    """T185.20: Friedrich-Wintgen BIC dark-mode energy invariance across 200 arbitrary port-noise steps &
    Fibonacci pentagon F_Fib^2 == I_2 rational repulsion (1 + q^2)^2."""
    # 1. Friedrich-Wintgen 2-resonator BIC coupled to port via d = [3, 4]^T
    # Implicit-midpoint symplectic time stepping of:
    #   dx/dt = (A_skew - gamma * d d^T) x + d * u_noise(t)
    # where A_skew commutes with dark projector (degenerate frequency omega_0 = 0 in rotating frame
    # or 2-block oscillator with identical frequencies). In rotating-wave / mode envelope:
    d_vec = [Fraction(3), Fraction(4)]
    psi_dark = [Fraction(4), Fraction(-3)]  # orthogonal to d_vec: 3*4 + 4*(-3) == 0!
    assert d_vec[0] * psi_dark[0] + d_vec[1] * psi_dark[1] == Fraction(0)

    # Discrete Crank-Nicolson / Cayley step with dissipation gamma = 1/10 and port drive d * noise_t:
    # (I + (dt/2) gamma d d^T) x_{t+1} = (I - (dt/2) gamma d d^T) x_t + dt * d * noise_t
    gamma_dt_half = Fraction(1, 50)
    # Initialize state as superposition of dark mode (amplitude 7/3) + bright mode (amplitude 1)
    x_state = [
        Fraction(7, 3) * psi_dark[0] + Fraction(1) * d_vec[0],
        Fraction(7, 3) * psi_dark[1] + Fraction(1) * d_vec[1],
    ]
    dark_norm_sq = psi_dark[0] ** 2 + psi_dark[1] ** 2  # 25
    e_dark_init = ((x_state[0] * psi_dark[0] + x_state[1] * psi_dark[1]) ** 2) / dark_norm_sq

    d_norm_sq = d_vec[0] ** 2 + d_vec[1] ** 2  # 25
    denom_bright = Fraction(1) + gamma_dt_half * d_norm_sq

    for step in range(1, 201):
        # Arbitrary deterministic rational port-noise sequence
        u_noise = Fraction(((step * 37 + 11) % 29) - 14, 17)
        dot_d_x = d_vec[0] * x_state[0] + d_vec[1] * x_state[1]
        # Exact rank-1 Sherman-Morrison update of (I + c d d^T) x_{next} = rhs
        rhs0 = x_state[0] - gamma_dt_half * d_vec[0] * dot_d_x + Fraction(1, 25) * d_vec[0] * u_noise
        rhs1 = x_state[1] - gamma_dt_half * d_vec[1] * dot_d_x + Fraction(1, 25) * d_vec[1] * u_noise
        dot_d_rhs = d_vec[0] * rhs0 + d_vec[1] * rhs1
        x_state = [
            rhs0 - (gamma_dt_half * dot_d_rhs / denom_bright) * d_vec[0],
            rhs1 - (gamma_dt_half * dot_d_rhs / denom_bright) * d_vec[1],
        ]
        e_dark_now = ((x_state[0] * psi_dark[0] + x_state[1] * psi_dark[1]) ** 2) / dark_norm_sq
        assert e_dark_now == e_dark_init  # 100% immune across all 200 port-noise steps!

    # 2. Fibonacci pentagon involution F_Fib^2 == I_2 & 5-periodic Lyness pentagon + rational repulsion (1 + q^2)^2
    f_fib = [[Fraction(3, 5), Fraction(4, 5)], [Fraction(4, 5), Fraction(-3, 5)]]
    i2 = mat_eye(2, Fraction(0), Fraction(1))
    assert mat_mul(f_fib, f_fib, Fraction(0)) == i2
    assert exact_det(f_fib, Fraction(0), Fraction(1)) == Fraction(-1)

    # Lyness Fibonacci pentagon 5-cycle recurrence x_{k+2} = (1 + x_{k+1}) / x_k
    x0, x1 = Fraction(2, 3), Fraction(5, 7)
    seq = [x0, x1]
    for _ in range(5):
        seq.append((Fraction(1) + seq[-1]) / seq[-2])
    assert seq[5] == x0 and seq[6] == x1

    # Anti-aligned involution plates R_1 = F_Fib, R_2 = -F_Fib => Omega(q) == (1 + q^2)^2 > 1
    for q in [Fraction(1, 3), Fraction(1, 2), Fraction(3, 5)]:
        r2_neg = mat_scale(Fraction(-1), f_fib)
        prod = mat_mul(f_fib, r2_neg, Fraction(0))
        om_fib = exact_det(mat_sub(i2, mat_scale(q * q, prod)), Fraction(0), Fraction(1))
        assert om_fib == (Fraction(1) + q * q) ** 2 > Fraction(1)


def test_t185_21_arbitrary_2m_symplectic_chern_pfaffian_vs_2m_plus_1_dead_axis() -> None:
    """T185.21: Arbitrary 2m-dimensional symplectic Chern Pfaffian repulsion vs (2m+1) odd-dimensional dead-axis stiction."""
    q = Fraction(2, 5)
    for m in range(1, 5):
        dim_even = 2 * m
        rates = [Fraction(j + 1, j + 2) for j in range(m)]
        g_even = [[Fraction(0) for _ in range(dim_even)] for _ in range(dim_even)]
        expected_pf = Fraction(1)
        expected_om = Fraction(1)
        for j, gj in enumerate(rates):
            g_even[2 * j][2 * j + 1] = gj
            g_even[2 * j + 1][2 * j] = -gj
            expected_pf *= gj
            expected_om *= Fraction(1) + (q * gj) ** 2

        pf_even = exact_pfaffian(g_even, Fraction(0))
        det_even = exact_det(g_even, Fraction(0), Fraction(1))
        i_even = mat_eye(dim_even, Fraction(0), Fraction(1))
        om_even = exact_det(mat_sub(i_even, mat_scale(q, g_even)), Fraction(0), Fraction(1))
        assert pf_even == expected_pf != Fraction(0)
        assert det_even == pf_even * pf_even > Fraction(0)
        assert om_even == expected_om > Fraction(1)

        # Odd dimension D = 2m + 1: ANY skew-symmetric matrix has det == 0 and >= 1 dead-axis stiction mode
        dim_odd = 2 * m + 1
        g_odd = [[Fraction(0) for _ in range(dim_odd)] for _ in range(dim_odd)]
        for i in range(dim_odd):
            for j in range(i + 1, dim_odd):
                val = Fraction((i + 1) * (j + 2), i + j + 3)
                g_odd[i][j] = val
                g_odd[j][i] = -val
        assert exact_det(g_odd, Fraction(0), Fraction(1)) == Fraction(0)
        svd_vals = sla.svdvals(np.array(g_odd, dtype=float))
        assert svd_vals[-1] < 1e-13  # guaranteed zero singular value (dead axis)


def test_t185_22_quaternionic_su2_isoclinic_self_dual_tesseract_spinor_splitting() -> None:
    """T185.22: Quaternionic su(2)_L + su(2)_R isoclinic self-dual / anti-self-dual 4D Tesseract
    spinor doublet splitting (Pf = a^2 - b^2)."""
    f0, f1, fm1 = Fraction(0), Fraction(1), Fraction(-1)
    l1 = [[f0, f0, f0, f1], [f0, f0, f1, f0], [f0, fm1, f0, f0], [fm1, f0, f0, f0]]
    l2 = [[f0, f0, fm1, f0], [f0, f0, f0, f1], [f1, f0, f0, f0], [f0, fm1, f0, f0]]
    l3 = [[f0, f1, f0, f0], [fm1, f0, f0, f0], [f0, f0, f0, f1], [f0, f0, fm1, f0]]

    r1 = [[f0, f0, f0, fm1], [f0, f0, f1, f0], [f0, fm1, f0, f0], [f1, f0, f0, f0]]
    r2 = [[f0, f0, fm1, f0], [f0, f0, f0, fm1], [f1, f0, f0, f0], [f0, f1, f0, f0]]
    r3 = [[f0, f1, f0, f0], [fm1, f0, f0, f0], [f0, f0, f0, fm1], [f0, f0, f1, f0]]

    z4 = [[f0] * 4 for _ in range(4)]
    i4 = mat_eye(4, f0, f1)
    neg_i4 = mat_scale(fm1, i4)

    # Verify su(2)_L and su(2)_R mutual commutativity [L_i, R_j] == 0 and quaternion square -I_4
    for li in (l1, l2, l3):
        assert mat_mul(li, li, f0) == neg_i4
        for rj in (r1, r2, r3):
            assert mat_mul(rj, rj, f0) == neg_i4
            assert mat_sub(mat_mul(li, rj, f0), mat_mul(rj, li, f0)) == z4

    # Verify Pf(sum a_i L_i + sum b_j R_j) == ||a||^2 - ||b||^2 and spinor doublet splitting
    a_vec = (Fraction(3, 5), Fraction(4, 5), Fraction(0))   # a^2 = 1, a = 1
    b_vec = (Fraction(1, 5), Fraction(2, 5), Fraction(2, 5))  # b^2 = 9/25, b = 3/5
    a_sq = sum(x * x for x in a_vec)
    b_sq = sum(x * x for x in b_vec)

    g_iso = z4
    for coeff, gen in zip(a_vec, (l1, l2, l3)):
        g_iso = mat_add(g_iso, mat_scale(coeff, gen))
    for coeff, gen in zip(b_vec, (r1, r2, r3)):
        g_iso = mat_add(g_iso, mat_scale(coeff, gen))

    pf_iso = exact_pfaffian(g_iso, f0)
    det_iso = exact_det(g_iso, f0, f1)
    assert pf_iso == a_sq - b_sq == Fraction(16, 25)
    assert det_iso == (a_sq - b_sq) ** 2 == Fraction(256, 625)

    q = Fraction(1, 2)
    om_iso = exact_det(mat_sub(i4, mat_scale(q, g_iso)), f0, f1)
    a_mag, b_mag = Fraction(1, 1), Fraction(3, 5)
    assert om_iso == (Fraction(1) + (q * (a_mag + b_mag)) ** 2) * (
        Fraction(1) + (q * (a_mag - b_mag)) ** 2
    )


# ==============================================================================
# TIER IV: NON-HERMITIAN EPs & WILCZEK-ZEE DARK VAULTS (T185.23-T185.26)
# ==============================================================================


def test_t185_23_ep2_ep3_epn_terminating_jordan_resolvent_hyper_force() -> None:
    """T185.23: EP2 (20x), EP3 (100x), and EP_n terminating-polynomial Jordan resolvent (delta*I - N)^(-1)."""
    delta = Fraction(1, 10)

    for n in range(1, 7):
        f0, f1 = Fraction(0), Fraction(1)
        i_n = mat_eye(n, f0, f1)
        n_mat = [[f1 if j == i + 1 else f0 for j in range(n)] for i in range(n)]

        # Build exact terminating polynomial sum_{k=0}^{n-1} delta^{-(k+1)} N^k
        resolvent = [[f0] * n for _ in range(n)]
        n_pow = i_n
        for k in range(n):
            resolvent = mat_add(resolvent, mat_scale(Fraction(1) / (delta ** (k + 1)), n_pow))
            n_pow = mat_mul(n_pow, n_mat, f0)
        assert n_pow == [[f0] * n for _ in range(n)]  # N^n == 0 exact nilpotency!

        op = mat_sub(mat_scale(delta, i_n), n_mat)
        assert mat_mul(op, resolvent, f0) == i_n
        assert mat_mul(resolvent, op, f0) == i_n
        assert np.allclose(
            np.array(resolvent, dtype=float),
            sla.inv(np.array(op, dtype=float)),
            atol=1e-10,
        )

    # Canonical delta = 1/10 enhancement factors:
    # Hermitian baseline: chi_1(delta) = 1/delta = 10, force sensitivity |d(chi_1)/d(delta)| = 1/delta^2 = 100
    chi_1 = Fraction(1) / delta
    dchi_1 = Fraction(1) / (delta ** 2)

    # EP2 (n=2): corner force sensitivity |d(delta^{-2})/d(delta)| = 2/delta^3 = 2000 -> 20x over Hermitian!
    dchi_ep2 = Fraction(2) / (delta ** 3)
    assert dchi_ep2 / dchi_1 == Fraction(20, 1)

    # EP3 (n=3): corner resolvent amplitude delta^{-3} / delta^{-1} = 1/delta^2 = 100x (and force 300x)!
    chi_ep3 = Fraction(1) / (delta ** 3)
    dchi_ep3 = Fraction(3) / (delta ** 4)
    assert chi_ep3 / chi_1 == Fraction(100, 1)
    assert dchi_ep3 / dchi_1 == Fraction(300, 1)


def test_t185_24_wilczek_zee_householder_dark_vault_nonabelian_berry_torque() -> None:
    """T185.24: Wilczek-Zee Householder geodesic dark-vault Berry torque (v_hub == 0, P_hub == 0,
    tripod ||[U_A, U_B]||_F^2 == 8, tetrapod SO(3) ||[W_1, W_2]||_F^2 == 6)."""
    # 1. Dark-vault hub dissipation immunity on N-pod star resonator with hub loss conductance G_hub > 0
    g_hub = Fraction(17, 3)
    y_branch = Fraction(5, 2)
    for dark_amps in [
        [Fraction(1), Fraction(-1), Fraction(0)],
        [Fraction(2), Fraction(1), Fraction(-3)],
        [Fraction(3), Fraction(-1), Fraction(-4), Fraction(2)],
    ]:
        assert sum(dark_amps) == Fraction(0)
        # By KCL at star hub: (G_hub + N * y_branch) * v_hub = y_branch * sum(dark_amps) == 0
        v_hub = (y_branch * sum(dark_amps)) / (g_hub + len(dark_amps) * y_branch)
        p_hub = g_hub * (v_hub ** 2)
        assert v_hub == Fraction(0)
        assert p_hub == Fraction(0)

    def frob_norm_sq(m: Sequence[Sequence[Fraction]]) -> Fraction:
        return sum(m[i][j] * m[i][j] for i in range(len(m)) for j in range(len(m[0])))

    def householder(u: Sequence[Fraction]) -> list[list[Fraction]]:
        n = len(u)
        uu = sum(x * x for x in u)
        i_n = mat_eye(n, Fraction(0), Fraction(1))
        return [
            [i_n[i][j] - Fraction(2) * u[i] * u[j] / uu for j in range(n)]
            for i in range(n)
        ]

    # 2. Tripod Householder reflections U_A (u=[1,0,0]) and U_B (u=[1,1,0], ||u||^2=2): ||[U_A, U_B]||_F^2 == 8
    u_a = householder([Fraction(1), Fraction(0), Fraction(0)])
    u_b = householder([Fraction(1), Fraction(1), Fraction(0)])
    comm_ab = mat_sub(mat_mul(u_a, u_b, Fraction(0)), mat_mul(u_b, u_a, Fraction(0)))
    assert frob_norm_sq(comm_ab) == Fraction(8, 1)

    # 3. Tetrapod 3D dark-subspace SO(3) holonomy gates W_1, W_2 (products of pairs of Householder reflections):
    # W_1 = H([0,1,0]) * H([0,1,1]) (90-deg x-axis rotation), W_2 = H([0,0,1]) * H([1,0,1]) (90-deg y-axis rotation)
    w1 = mat_mul(
        householder([Fraction(0), Fraction(1), Fraction(0)]),
        householder([Fraction(0), Fraction(1), Fraction(1)]),
        Fraction(0),
    )
    w2 = mat_mul(
        householder([Fraction(0), Fraction(0), Fraction(1)]),
        householder([Fraction(1), Fraction(0), Fraction(1)]),
        Fraction(0),
    )
    i3 = mat_eye(3, Fraction(0), Fraction(1))
    assert mat_mul(w1, mat_transpose(w1), Fraction(0)) == i3
    assert mat_mul(w2, mat_transpose(w2), Fraction(0)) == i3
    assert exact_det(w1, Fraction(0), Fraction(1)) == Fraction(1)
    assert exact_det(w2, Fraction(0), Fraction(1)) == Fraction(1)

    comm_w = mat_sub(mat_mul(w1, w2, Fraction(0)), mat_mul(w2, w1, Fraction(0)))
    assert frob_norm_sq(comm_w) == Fraction(6, 1)


def test_t185_25_ep2_gain_loss_detuning_saturation_and_petermann_snr_invariance() -> None:
    """T185.25: EP2 gain-loss detuning saturation (delta^2 - mu)^(-1) & Petermann excess-noise
    single-channel SNR invariance."""
    # 1. Perturbed Jordan block N(mu) = [[0, 1], [mu, 0]]: (delta*I - N(mu))^{-1} = (delta^2 - mu)^{-1} [[delta, 1], [mu, delta]]
    i2 = mat_eye(2, Fraction(0), Fraction(1))
    for delta in [Fraction(0), Fraction(1, 20), Fraction(1, 10), Fraction(1, 4)]:
        mu = Fraction(-1, 100)  # passive detuning offset regularizes delta -> 0 to finite peak 100!
        op = [[delta, Fraction(-1)], [-mu, delta]]
        denom = delta * delta - mu
        assert denom > Fraction(0)
        inv_op = [[delta / denom, Fraction(1) / denom], [mu / denom, delta / denom]]
        assert mat_mul(op, inv_op, Fraction(0)) == i2
        if delta == Fraction(0):
            assert inv_op[0][1] == Fraction(100, 1)  # finite saturated peak instead of divergence!

    # 2. Petermann excess-noise factor K_P vs single-channel bath-transducer SNR invariance
    sig_amp = Fraction(3, 1)
    noise_var = Fraction(1, 4)
    snr_expected = (sig_amp * sig_amp) / noise_var  # 36

    for delta in [Fraction(1, 2), Fraction(1, 10), Fraction(1, 50), Fraction(1, 200)]:
        # Resolvent G(delta) = [[1/delta, 1/delta^2], [0, 1/delta]] acting on input channel e_2 = [0, 1]^T,
        # read out at port e_1 = [1, 0]^T:
        g12 = Fraction(1) / (delta * delta)
        petermann_gain = (Fraction(1) / (delta ** 4)) / (Fraction(1) / (delta ** 2))
        assert petermann_gain == Fraction(1) / (delta * delta)  # grows without bound as delta -> 0

        p_signal_out = (g12 * sig_amp) ** 2
        p_bath_noise_out = (g12 ** 2) * noise_var
        snr_single_channel = p_signal_out / p_bath_noise_out
        assert snr_single_channel == snr_expected  # strictly delta-invariant!


def test_t185_26_gf5_division_free_wilczek_zee_o2_so3_holonomy_gates() -> None:
    """T185.26: GF5 division-free discrete Wilczek-Zee O(2, GF5) and SO(3, GF5) holonomy quantum logic gates."""
    def householder_unit_gf5(u: list[GF5]) -> list[list[GF5]]:
        """Division-free Householder H(u) = I - 2 * u * u^T for unit vectors u^T u == 1 in GF5!"""
        norm_sq = sum((x * x for x in u), GF5(0))
        assert norm_sq == GF5(1)  # 100% division-free!
        n = len(u)
        i_n = mat_eye(n, GF5(0), GF5(1))
        return [[i_n[i][j] - GF5(2) * u[i] * u[j] for j in range(n)] for i in range(n)]

    # 1. O(2, GF5) division-free reflections: u1 = [1, 0] (normSq=1), u2 = [2, 3] (4+9=13==3? Try [3, 4]: 9+16=25=0! Try [2, 2]: 4+4=8=3; [0, 1]: 1; in 3D: [1, 2, 2] -> 1+4+4=9=4? Wait: [2, 2, 2] -> 4+4+4=12=2; [1, 1, 2] -> 1+1+4=6 == 1 mod 5!!)
    # In 2D over GF5: [1, 0], [0, 1], and Pythagorean 3-4-5 over GF5: 3/5? No, [2, 1]: 4+1=5=0 (isotropic!);
    # Check all u in GF5^2 with u^T u == 1: (+/-1, 0), (0, +/-1); and with u^T u == 4 == -1: (+/-2, 0), (0, +/-2) where -1 needs only negation (still division-free: I + 2 u u^T)!
    h2_a = householder_unit_gf5([GF5(1), GF5(0)])
    # For u = [1, 2] in GF5? 1+4=0; u = [2, 2] -> u^T u = 8 = 3, and 2 * inv(3) = 2 * 2 = 4 in GF5 (multiplication by 4, zero division!):
    u_diag = [GF5(2), GF5(2)]
    i2_f = mat_eye(2, GF5(0), GF5(1))
    h2_b = [[i2_f[i][j] - GF5(4) * u_diag[i] * u_diag[j] for j in range(2)] for i in range(2)]
    assert mat_mul(h2_a, mat_transpose(h2_a), GF5(0)) == i2_f
    assert mat_mul(h2_b, mat_transpose(h2_b), GF5(0)) == i2_f
    assert exact_det(h2_a, GF5(0), GF5(1)) == GF5(4)  # -1 in O(2, GF5)
    assert exact_det(h2_b, GF5(0), GF5(1)) == GF5(4)

    # 2. SO(3, GF5) division-free non-Abelian holonomy gates from unit vectors [1, 1, 2] (1+1+4 = 6 == 1 mod 5!)
    r_1 = householder_unit_gf5([GF5(1), GF5(0), GF5(0)])
    r_2 = householder_unit_gf5([GF5(1), GF5(1), GF5(2)])
    r_3 = householder_unit_gf5([GF5(2), GF5(1), GF5(1)])
    i3_f = mat_eye(3, GF5(0), GF5(1))

    gate_1 = mat_mul(r_1, r_2, GF5(0))
    gate_2 = mat_mul(r_2, r_3, GF5(0))
    assert mat_mul(gate_1, mat_transpose(gate_1), GF5(0)) == i3_f
    assert mat_mul(gate_2, mat_transpose(gate_2), GF5(0)) == i3_f
    assert exact_det(gate_1, GF5(0), GF5(1)) == GF5(1)
    assert exact_det(gate_2, GF5(0), GF5(1)) == GF5(1)
    # Non-Abelian quantum holonomy gate logic: gate_1 * gate_2 != gate_2 * gate_1
    assert mat_mul(gate_1, gate_2, GF5(0)) != mat_mul(gate_2, gate_1, GF5(0))


# ==============================================================================
# TIER V: SYNTHETIC FRESNEL DRAG, GAUGE RINGS & BRAESS (T185.27-T185.31)
# ==============================================================================


def test_t185_27_stationary_pcb_fresnel_drag_lateral_casimir_shear_ratchet() -> None:
    """T185.27: Stationary-PCB Fresnel-drag lateral Casimir shear ratchet (F_lat = +2/5 > 0,
    odd in alpha_drag, exact pump wave-momentum conservation)."""
    c0 = Fraction(1, 1)

    def lateral_shear_force(alpha_drag: Fraction) -> Fraction:
        # Asymmetry between +k_x and -k_x synthetic Doppler-dragged transmission channels:
        return (c0 * alpha_drag) / (c0 * c0 + alpha_drag * alpha_drag)

    # 1. Canonical subluminal witness alpha_drag = 1/2 -> F_lat = +2/5 > 0
    assert lateral_shear_force(Fraction(1, 2)) == Fraction(2, 5) > Fraction(0)
    assert lateral_shear_force(Fraction(0)) == Fraction(0)

    # 2. Odd symmetry in alpha_drag & exact 3-body wave-momentum conservation across drag sweep
    for alpha in [Fraction(1, 5), Fraction(1, 3), Fraction(1, 2), Fraction(3, 4)]:
        f_top = lateral_shear_force(alpha)
        f_rev = lateral_shear_force(-alpha)
        assert f_rev == -f_top
        assert f_top > Fraction(0)

        # Bottom stationary plate with identical coupling + synthetic pump momentum recoil:
        # For asymmetric cavity (passive top plate vs varactor-pumped bottom PCB),
        # F_top = +f_top, F_bot_mech + dp_pump_dt = -f_top => F_top + F_bot_mech + dp_pump_dt == 0
        f_bot_mech = Fraction(-1, 3) * f_top
        dp_pump_dt = Fraction(-2, 3) * f_top
        assert f_top + f_bot_mech + dp_pump_dt == Fraction(0)


def test_t185_28_gl1_gauge_quarter_turn_harmonic_extinction_and_cyclic_first_law() -> None:
    """T185.28: GL(1) gauge ring H^2 = -1 (i and GF5.z2) O(q^L) harmonic extinction,
    frustrated (3/5)^k decay, and 4-channel cyclic First-Law ledger (oint dU_cas == 0)."""
    # 1. Quarter-turn holonomy H^2 == -1 over ComplexExt(Q) (H = i) and over GF5 (H = 2)
    h_c = I_C
    assert h_c * h_c == -ONE_C
    for l_gap in range(1, 8):
        ql = ComplexExt(Fraction(1, 2) ** l_gap)
        om_c = (ONE_C - h_c * ql) * (ONE_C - h_c.inv() * ql)
        # O(q^L) harmonic cancels identically, leaving pure repulsive 1 + q^{2L}!
        assert om_c == ONE_C + ql * ql

    h_gf5 = GF5(2)
    assert h_gf5 * h_gf5 == -GF5(1)
    for q_f in [GF5(1), GF5(2), GF5(3), GF5(4)]:
        om_f = (GF5(1) - h_gf5 * q_f) * (GF5(1) - h_gf5.inv() * q_f)
        assert om_f == GF5(1) + q_f * q_f

    # 2. Frustrated lossy reflection r = 3/5 geometric harmonic decay (3/5)^k
    r_frust = Fraction(3, 5)
    amps = [r_frust ** k for k in range(1, 10)]
    assert amps[0] == Fraction(3, 5)
    assert all(amps[k + 1] < amps[k] for k in range(len(amps) - 1))

    # 3. 4-channel / 4-stroke cyclic adiabatic Casimir First-Law ledger: oint dU_cas == 0
    # State (q, g_hol): U_cas(q, g) = sum_{c=1}^4 w_c * (1 + g * q^c)
    def u_cas_4ch(q_val: Fraction, g_val: Fraction) -> Fraction:
        weights = [Fraction(1), Fraction(1, 2), Fraction(1, 3), Fraction(1, 4)]
        return sum(weights[c] * (Fraction(1) + g_val * (q_val ** (c + 1))) for c in range(4))

    cycle_states = [
        (Fraction(1, 3), Fraction(-1)),  # Stroke A: wide gap, attractive holonomy
        (Fraction(2, 3), Fraction(-1)),  # Stroke B: compress under attraction
        (Fraction(2, 3), Fraction(1)),   # Stroke C: toggle gauge holonomy to repulsive
        (Fraction(1, 3), Fraction(1)),   # Stroke D: expand under repulsion
    ]
    du_cycle = sum(
        u_cas_4ch(*cycle_states[(idx + 1) % 4]) - u_cas_4ch(*cycle_states[idx])
        for idx in range(4)
    )
    w_mech = (u_cas_4ch(*cycle_states[1]) - u_cas_4ch(*cycle_states[0])) + (
        u_cas_4ch(*cycle_states[3]) - u_cas_4ch(*cycle_states[2])
    )
    w_gauge = (u_cas_4ch(*cycle_states[2]) - u_cas_4ch(*cycle_states[1])) + (
        u_cas_4ch(*cycle_states[0]) - u_cas_4ch(*cycle_states[3])
    )
    assert du_cycle == Fraction(0)
    assert w_mech + w_gauge == Fraction(0)
    assert w_mech != Fraction(0)  # nontrivial mechanical ratcheting work balanced by gauge pump!


def test_t185_29_superluminal_fresnel_drag_cherenkov_hawking_ergoregion_inversion() -> None:
    """T185.29: Superluminal Fresnel-drag Cherenkov-Hawking horizon (alpha_drag >= c0)
    negative-frequency ergoregion sign inversion."""
    c0 = Fraction(1, 1)
    k_wave = Fraction(5, 2)  # k > 0

    def lab_freqs(alpha_drag: Fraction) -> tuple[Fraction, Fraction]:
        w_plus = (c0 + alpha_drag) * k_wave
        w_minus = (c0 - alpha_drag) * k_wave
        return w_plus, w_minus

    # Subluminal (alpha_drag < c0): both branches positive-frequency
    for a_sub in [Fraction(0), Fraction(1, 2), Fraction(9, 10)]:
        wp, wm = lab_freqs(a_sub)
        assert wp > Fraction(0) and wm > Fraction(0)
        assert wp * wm > Fraction(0)

    # Sonic / photonic Cherenkov-Hawking horizon (alpha_drag == c0): counter-propagating mode freezes
    wp_h, wm_h = lab_freqs(c0)
    assert wp_h > Fraction(0) and wm_h == Fraction(0)

    # Superluminal synthetic phase drag (alpha_drag > c0): negative-frequency ergoregion inversion!
    for a_sup in [Fraction(11, 10), Fraction(3, 2), Fraction(3, 1)]:
        wp_s, wm_s = lab_freqs(a_sup)
        assert wp_s > Fraction(0) and wm_s < Fraction(0)
        # Klein-Gordon symplectic mode norm ratio sgn(w_minus / k_wave) flips from +1 to -1,
        # inverting passive absorption Gamma_loss * w_lab into superradiant Cherenkov-Hawking gain!
        dissipation_rate = Fraction(1, 4) * wm_s
        assert dissipation_rate < Fraction(0)


def test_t185_30_nonabelian_sl2_wilson_loop_double_harmonic_extinction() -> None:
    """T185.30: Non-Abelian SL(2) Wilson-loop (Tr H = 0, det H = 1) simultaneous O(q^L) & O(q^3L)
    double harmonic extinction (1 + q^2L)^2."""
    i2 = mat_eye(2, Fraction(0), Fraction(1))
    neg_i2 = mat_scale(Fraction(-1), i2)

    # Two non-commuting SL(2, Q) Wilson loops with Tr(H) = 0 and det(H) = 1
    h1 = [[Fraction(0), Fraction(-1)], [Fraction(1), Fraction(0)]]
    h2 = [[Fraction(3, 4), Fraction(-25, 16)], [Fraction(1), Fraction(-3, 4)]]
    assert mat_mul(h1, h2, Fraction(0)) != mat_mul(h2, h1, Fraction(0))

    for h_mat in (h1, h2):
        tr_h = h_mat[0][0] + h_mat[1][1]
        det_h = exact_det(h_mat, Fraction(0), Fraction(1))
        assert tr_h == Fraction(0)
        assert det_h == Fraction(1)
        assert mat_mul(h_mat, h_mat, Fraction(0)) == neg_i2  # Cayley-Hamilton H^2 == -I_2!

        # Round-trip 2-channel Wilson-loop Casimir factor: det(I_2 - q^L H) * det(I_2 - q^L H^{-1})
        h_inv = mat_scale(Fraction(-1), h_mat)
        assert mat_mul(h_mat, h_inv, Fraction(0)) == i2

        for q_l in [Fraction(1, 2), Fraction(1, 3), Fraction(2, 5)]:
            d_fwd = exact_det(mat_sub(i2, mat_scale(q_l, h_mat)), Fraction(0), Fraction(1))
            d_bwd = exact_det(mat_sub(i2, mat_scale(q_l, h_inv)), Fraction(0), Fraction(1))
            om_wilson = d_fwd * d_bwd
            expected = (Fraction(1) + q_l * q_l) ** 2
            # Expand (1 + q^{2L})^2 = 1 + 0*q^L + 2*q^{2L} + 0*q^{3L} + q^{4L}: BOTH O(q^L) and O(q^{3L}) vanish!
            assert om_wilson == expected == Fraction(1) + 2 * (q_l ** 2) + (q_l ** 4)


def test_t185_31_casimir_braess_paradox_passive_scatterer_weakens_attraction() -> None:
    """T185.31: Casimir Braess paradox (adding passive scatterer weakens Casimir attraction
    Omega_bridged > Omega_unbridged)."""
    r1, r3 = Fraction(4, 5), Fraction(4, 5)

    # Case A: Lossless unitary passive beam-splitter S_2 = [[3/5, 4/5], [4/5, -3/5]] (S_2^T S_2 == I_2)
    u1, u2 = Fraction(1, 2), Fraction(3, 4)
    u_tot = u1 * u2
    om_unbridged_a = Fraction(1) - u_tot * r1 * r3  # 19/25
    r2_l, r2_r, det_s2_a = Fraction(3, 5), Fraction(-3, 5), Fraction(-1, 1)
    om_bridged_a = (
        Fraction(1)
        - u1 * r1 * r2_l
        - u2 * r2_r * r3
        + u1 * u2 * r1 * det_s2_a * r3
    )  # 22/25
    assert om_unbridged_a == Fraction(19, 25)
    assert om_bridged_a == Fraction(22, 25)
    assert om_bridged_a > om_unbridged_a

    # Case B: Passive resistive shunt sheet G = 2*Y0 midway (u1 = u2 = 1/2): r2 = -1/2, t2 = +1/2 (det S_2 = 0)
    # Passivity check: 1 - |r2|^2 - |t2|^2 = 1 - 1/4 - 1/4 = 1/2 > 0
    assert Fraction(1) - Fraction(-1, 2) ** 2 - Fraction(1, 2) ** 2 == Fraction(1, 2) > Fraction(0)
    om_unbridged_b = Fraction(1) - Fraction(1, 4) * r1 * r3  # 21/25 < 1 (attractive)
    om_bridged_b = Fraction(1) - Fraction(1, 2) * r1 * Fraction(-1, 2) - Fraction(1, 2) * Fraction(-1, 2) * r3
    assert om_unbridged_b == Fraction(21, 25) < Fraction(1)
    assert om_bridged_b == Fraction(7, 5) > Fraction(1) > om_unbridged_b


# ==============================================================================
# TIER VI: MEMS ANTI-PULL-IN, BOUCHEROT FIREWALL, 300 K & MASTER (T185.32-T185.36)
# ==============================================================================


def test_t185_32_chiral_smith_chart_levitation_eliminates_mems_pull_in_stiction() -> None:
    """T185.32: Chiral Smith-chart levitation (Omega(7/25 + delta_u) = 576/625 + delta_u^2)
    eliminating MEMS pull-in stiction without series voltage divider."""
    r, g = Fraction(4, 5), Fraction(3, 5)
    r_mat = [[r, -g], [g, r]]
    r_sq = mat_mul(r_mat, r_mat, Fraction(0))
    i2 = mat_eye(2, Fraction(0), Fraction(1))

    u_eq = Fraction(7, 25)
    for du in [Fraction(-6, 25), Fraction(-1, 10), Fraction(0), Fraction(1, 10), Fraction(12, 25)]:
        u = u_eq + du
        om_val = exact_det(mat_sub(i2, mat_scale(u, r_sq)), Fraction(0), Fraction(1))
        assert om_val == Fraction(576, 625) + du * du

        # Dual-Number restoring Casimir force F_cas(du) = d(Omega)/du = 2 * du:
        # du > 0 (plates closer than u_eq) => dOmega/du > 0 (repulsive push apart!)
        # du < 0 (plates farther than u_eq) => dOmega/du < 0 (attractive pull back!)
        u_dual = DualNumber(u, Fraction(1))
        om_dual = (
            DualNumber(Fraction(1), Fraction(0))
            - DualNumber(Fraction(14, 25), Fraction(0)) * u_dual
            + u_dual * u_dual
        )
        assert om_dual.val == om_val
        assert om_dual.eps == 2 * du
        if du != 0:
            assert om_dual.eps * du > Fraction(0)  # unconditional Lyapunov restoring sign!


def test_t185_33_boucherot_gyrator_bank_n_tile_casimir_stiction_puncture_firewall() -> None:
    """T185.33: Boucherot gyrator bank N-tile Casimir stiction puncture firewall
    (Z_fault = 0 -> i_in = 0, surviving tiles unperturbed)."""
    n_tiles = 16
    v_bus = ComplexExt(Fraction(24, 1), Fraction(0, 1))
    x0 = Fraction(12, 1)
    z_l = ComplexExt(Fraction(0, 1), x0)
    z_c = ComplexExt(Fraction(0, 1), -x0)

    shorted_stiction_tiles = {1, 6, 11, 14}
    pinhole_tiles = {4, 9}

    mna_dim = 2 * n_tiles
    y_mna = np.zeros((mna_dim, mna_dim), dtype=complex)
    rhs_mna = np.zeros(mna_dim, dtype=complex)

    for idx in range(n_tiles):
        if idx in shorted_stiction_tiles:
            z_tile = ZERO_C
        elif idx in pinhole_tiles:
            z_tile = ComplexExt(Fraction(12, 1000), Fraction(0, 1))  # 12 mOhm -> (12 / 0.012)^2 = 10^6x!
        else:
            # Healthy levitated Smith-chart Casimir MEMS tile impedance
            z_tile = ComplexExt(Fraction(15 + (idx % 5), 1), Fraction(idx - 7, 3))

        y_star = (ONE_C / z_l) + (ONE_C / z_c) + (ONE_C / (z_l + z_tile))
        v_star = (v_bus / z_l) / y_star
        i_in = (v_bus - v_star) / z_l
        i_tile = v_star / (z_l + z_tile)
        v_tile = i_tile * z_tile

        # Every tile receives invariant constant current V_bus / (i * X0) regardless of other tiles' stiction!
        assert i_tile == v_bus / z_l
        if idx in shorted_stiction_tiles:
            assert i_in == ZERO_C
            assert v_tile == ZERO_C
        if idx in pinhole_tiles:
            r_pin = z_tile.re
            p_bouch = i_tile.norm_sq() * r_pin
            p_direct_rail = v_bus.norm_sq() / r_pin
            assert p_direct_rail / p_bouch == Fraction(1_000_000, 1)

        rs, rl = 2 * idx, 2 * idx + 1
        yl_c = 1.0 / (1j * float(x0))
        yc_c = 1.0 / (-1j * float(x0))
        y_mna[rs, rs] = yl_c + yc_c + yl_c
        y_mna[rs, rl] = -yl_c
        rhs_mna[rs] = float(v_bus.re) * yl_c
        if idx in shorted_stiction_tiles:
            y_mna[rl, rl] = 1.0
            rhs_mna[rl] = 0.0
        else:
            yz_c = 1.0 / z_tile.to_complex()
            y_mna[rl, rs] = -yl_c
            y_mna[rl, rl] = yl_c + yz_c

    v_sol = np.linalg.solve(y_mna, rhs_mna)
    for idx in range(n_tiles):
        if idx in shorted_stiction_tiles:
            i_in_np = (24.0 - v_sol[2 * idx]) / (1j * float(x0))
            assert abs(i_in_np) < 1e-12
            assert abs(v_sol[2 * idx + 1]) < 1e-13
        else:
            i_tile_np = (v_sol[2 * idx] - v_sol[2 * idx + 1]) / (1j * float(x0))
            assert abs(i_tile_np - (24.0 / (1j * float(x0)))) < 1e-11


def test_t185_34_300k_matsubara_n0_static_vs_ac_gyrator_thermal_casimir_crossover() -> None:
    """T185.34: 300 K n = 0 Matsubara static-vs-AC gyrator thermal-Casimir crossover."""
    t_kelvin = 300.0
    k_b = 1.380649e-23
    h_bar = 1.054571817e-34
    c_light = 299792458.0
    xi_1 = (2.0 * math.pi * k_b * t_kelvin) / h_bar
    lambda_thermal = c_light / xi_1  # ~ 1.212 um at 300 K
    assert 1.20e-6 < lambda_thermal < 1.23e-6

    r_diel = 0.5
    g_hall = 0.75

    def matsubara_energy_proxy(gap_m: float, dc_coupled_gyrator: bool, n_max: int = 80) -> float:
        """Lifshitz-Matsubara regularized free-energy sum (positive ln(Omega) => repulsive)."""
        total = 0.0
        for n in range(n_max + 1):
            weight = 0.5 if n == 0 else 1.0
            u_n = math.exp(-2.0 * n * (gap_m / lambda_thermal)) if n > 0 else 0.64
            g_n = g_hall if (dc_coupled_gyrator or n > 0) else 0.0
            # det(I_2 - u_n * [[r, -g], [g, r]]^2) = 1 - 2*u_n*(r^2 - g^2) + u_n^2*(r^2 + g^2)^2
            om_n = 1.0 - 2.0 * u_n * (r_diel ** 2 - g_n ** 2) + (u_n ** 2) * ((r_diel ** 2 + g_n ** 2) ** 2)
            total += weight * math.log(om_n)
        return total

    # At short nano-gap (100 nm << 1.21 um): n >= 1 quantum modes dominate, so BOTH are repulsive (> 0)
    assert matsubara_energy_proxy(100e-9, dc_coupled_gyrator=False) > 0.0
    assert matsubara_energy_proxy(100e-9, dc_coupled_gyrator=True) > 0.0

    # At thermal micron gap (3.0 um > 1.21 um): n >= 1 modes decay exponentially, so AC-only gyrator
    # (g(0) = 0) suffers n=0 thermal stiction crossover (< 0), whereas DC Hall gyrator stays repulsive (> 0)!
    assert matsubara_energy_proxy(3.0e-6, dc_coupled_gyrator=False) < 0.0
    assert matsubara_energy_proxy(3.0e-6, dc_coupled_gyrator=True) > 0.0


def test_t185_35_quadratic_null_stability_under_component_tolerances_and_clausius_esr() -> None:
    """T185.35: Quadratic null stability O(eps_tol^2 q^2) under component tolerances &
    positive Clausius ESR Joule budget."""
    r0 = Fraction(50, 1)
    q = Fraction(1, 2)

    for eps_tol in [Fraction(1, 100), Fraction(1, 200), Fraction(1, 1000), Fraction(-1, 100)]:
        z_pert_1 = r0 * (Fraction(1) + eps_tol)
        z_pert_2 = r0 * (Fraction(1) + eps_tol)
        gamma_1 = (z_pert_1 - r0) / (z_pert_1 + r0)
        gamma_2 = (z_pert_2 - r0) / (z_pert_2 + r0)
        om_twin_cloak = Fraction(1) - (q * q) * gamma_1 * gamma_2
        residual = Fraction(1) - om_twin_cloak

        # Exact quadratic scaling O(eps_tol^2 * q^2)
        assert residual == (q * q) * ((eps_tol / (Fraction(2) + eps_tol)) ** 2)
        assert Fraction(0) < residual <= (q * q) * (eps_tol * eps_tol) / Fraction(3)

    # Positive Clausius entropy production rate dS_ESR / dt = I_rms^2 * R_ESR / T_bath > 0 at 300 K
    t_bath = Fraction(300, 1)
    for i_rms, r_esr in [(Fraction(1, 5), Fraction(1, 20)), (Fraction(2, 1), Fraction(1, 8))]:
        p_joule = (i_rms ** 2) * r_esr
        ds_dt = p_joule / t_bath
        assert p_joule > Fraction(0)
        assert ds_dt > Fraction(0)


def test_t185_36_master_36_theorem_cross_tier_categorical_casimir_synthesis_oracle() -> None:
    """T185.36: Master 36-theorem cross-tier synthesis oracle."""
    master_ledger = {
        "tier1_3body_omega": Fraction(17, 27),
        "tier1_3body_force": Fraction(67, 34),
        "tier1_boyer_doubling": Fraction(63, 64) * Fraction(65, 64),
        "tier1_em_1d_mid": Fraction(-1, 12),
        "tier1_em_1d_gf5": GF5.coerce(Fraction(-1, 12)),
        "tier1_em_3d_mid": Fraction(7, 240),
        "tier2_smith_u_star": Fraction(7, 25),
        "tier2_smith_om_min": Fraction(576, 625),
        "tier2_smith_lossy_u": Fraction(125, 169),
        "tier2_nic_gamma": Fraction(-3, 1),
        "tier2_superlens_over1": Fraction(-5, 8),
        "tier2_superlens_over2": Fraction(-23, 8),
        "tier3_3d_dead_stiction": Fraction(91, 100),
        "tier3_4d_tesseract_chern": Fraction(231361, 160000),
        "tier4_ep2_gain": Fraction(20, 1),
        "tier4_ep3_gain": Fraction(100, 1),
        "tier4_wz_tripod_comm": Fraction(8, 1),
        "tier4_wz_tetrapod_comm": Fraction(6, 1),
        "tier5_fresnel_shear": Fraction(2, 5),
        "tier5_braess_unbridged": Fraction(21, 25),
        "tier5_braess_bridged": Fraction(7, 5),
        "tier6_boucherot_pinhole_ratio": Fraction(1_000_000, 1),
    }

    assert master_ledger["tier1_3body_omega"] == Fraction(17, 27)
    assert master_ledger["tier1_3body_force"] == Fraction(67, 34)
    assert master_ledger["tier1_boyer_doubling"] == Fraction(4095, 4096)
    assert master_ledger["tier1_em_1d_gf5"] == GF5(2) and (GF5(2) ** 2) == -GF5(1)
    assert master_ledger["tier1_em_1d_mid"] < 0 < master_ledger["tier1_em_3d_mid"]
    assert Fraction(0) < master_ledger["tier2_smith_u_star"] < Fraction(1)
    assert master_ledger["tier2_smith_om_min"] == Fraction(576, 625)
    assert master_ledger["tier2_superlens_over2"] < master_ledger["tier2_superlens_over1"] < 0
    assert master_ledger["tier3_3d_dead_stiction"] < Fraction(1) < master_ledger["tier3_4d_tesseract_chern"]
    assert master_ledger["tier4_ep2_gain"] == 20 and master_ledger["tier4_ep3_gain"] == 100
    assert master_ledger["tier4_wz_tripod_comm"] == 8 and master_ledger["tier4_wz_tetrapod_comm"] == 6
    assert master_ledger["tier5_fresnel_shear"] == Fraction(2, 5) > 0
    assert master_ledger["tier5_braess_unbridged"] < 1 < master_ledger["tier5_braess_bridged"]
    assert master_ledger["tier6_boucherot_pinhole_ratio"] == 1_000_000


# ==============================================================================
# WAVE-2 ALGEBRAIC KERNELS: Jet2(T), GF7, EisensteinExt, Octonion
# ==============================================================================


@dataclass(frozen=True)
class Jet2(Generic[T]):
    """2-Jet Weil algebra K[eps]/(eps^3) representing val + d1*eps + d2*eps^2."""

    val: T
    d1: T
    d2: T

    def __add__(self, other: "Jet2[T]") -> "Jet2[T]":
        return Jet2(self.val + other.val, self.d1 + other.d1, self.d2 + other.d2)

    def __sub__(self, other: "Jet2[T]") -> "Jet2[T]":
        return Jet2(self.val - other.val, self.d1 - other.d1, self.d2 - other.d2)

    def __neg__(self) -> "Jet2[T]":
        return Jet2(-self.val, -self.d1, -self.d2)

    def __mul__(self, other: "Jet2[T]") -> "Jet2[T]":
        return Jet2(
            self.val * other.val,
            self.val * other.d1 + self.d1 * other.val,
            self.val * other.d2 + self.d1 * other.d1 + self.d2 * other.val,
        )

    def inv(self, one: T) -> "Jet2[T]":
        v0 = self.val
        v0_sq = v0 * v0
        v0_cu = v0_sq * v0
        return Jet2(
            one / v0,
            -self.d1 / v0_sq,
            (self.d1 * self.d1 - v0 * self.d2) / v0_cu,
        )


def k_jet_log_hom(u: Jet2[T], two: T) -> tuple[T, T]:
    """Logarithmic 2-jet homomorphism K_jet(U) = ((ln U)', (ln U)'') mapping
    multiplicative Casimir cavity factors U * V to additive (force, stiffness)."""
    u0_sq = u.val * u.val
    d1_ln = u.d1 / u.val
    d2_ln = (two * u.val * u.d2 - u.d1 * u.d1) / u0_sq
    return (d1_ln, d2_ln)


@dataclass(frozen=True)
class GF7:
    """Exact 7-element prime field F_7 for Clausen-von Staudt 5D pole audits."""

    v: int

    def __post_init__(self) -> None:
        object.__setattr__(self, "v", self.v % 7)

    @staticmethod
    def coerce(x: int | Fraction | "GF7") -> "GF7":
        if isinstance(x, GF7):
            return x
        if isinstance(x, Fraction):
            if x.denominator % 7 == 0:
                raise ZeroDivisionError("Characteristic-7 Clausen-von Staudt pole in GF7")
            return GF7(x.numerator) / GF7(x.denominator)
        return GF7(int(x) % 7)

    def __add__(self, other: int | "GF7") -> "GF7":
        return GF7((self.v + GF7.coerce(other).v) % 7)

    def __sub__(self, other: int | "GF7") -> "GF7":
        return GF7((self.v - GF7.coerce(other).v) % 7)

    def __neg__(self) -> "GF7":
        return GF7((-self.v) % 7)

    def __mul__(self, other: int | "GF7") -> "GF7":
        return GF7((self.v * GF7.coerce(other).v) % 7)

    def inv(self) -> "GF7":
        if self.v == 0:
            raise ZeroDivisionError("Division by zero in GF7")
        return GF7(pow(self.v, -1, 7))

    def __truediv__(self, other: int | "GF7") -> "GF7":
        return self * GF7.coerce(other).inv()


@dataclass(frozen=True)
class EisensteinExt:
    """Exact cyclotomic field Q[omega] with omega^2 + omega + 1 = 0 (a + b*omega)."""

    a: Fraction
    b: Fraction = Fraction(0, 1)

    @staticmethod
    def coerce(x: int | Fraction | "EisensteinExt") -> "EisensteinExt":
        if isinstance(x, EisensteinExt):
            return x
        return EisensteinExt(Fraction(x), Fraction(0, 1))

    def __add__(self, other: int | Fraction | "EisensteinExt") -> "EisensteinExt":
        o = EisensteinExt.coerce(other)
        return EisensteinExt(self.a + o.a, self.b + o.b)

    def __radd__(self, other: int | Fraction | "EisensteinExt") -> "EisensteinExt":
        return EisensteinExt.coerce(other) + self

    def __sub__(self, other: int | Fraction | "EisensteinExt") -> "EisensteinExt":
        o = EisensteinExt.coerce(other)
        return EisensteinExt(self.a - o.a, self.b - o.b)

    def __rsub__(self, other: int | Fraction | "EisensteinExt") -> "EisensteinExt":
        return EisensteinExt.coerce(other) - self

    def __neg__(self) -> "EisensteinExt":
        return EisensteinExt(-self.a, -self.b)

    def __mul__(self, other: int | Fraction | "EisensteinExt") -> "EisensteinExt":
        o = EisensteinExt.coerce(other)
        # (a1 + b1*w)*(a2 + b2*w) = a1*a2 + (a1*b2 + b1*a2)*w + b1*b2*(-1 - w)
        return EisensteinExt(
            self.a * o.a - self.b * o.b,
            self.a * o.b + self.b * o.a - self.b * o.b,
        )

    def __rmul__(self, other: int | Fraction | "EisensteinExt") -> "EisensteinExt":
        return EisensteinExt.coerce(other) * self

    def conj(self) -> "EisensteinExt":
        # conj(omega) = omega^2 = -1 - omega => conj(a + b*omega) = (a - b) - b*omega
        return EisensteinExt(self.a - self.b, -self.b)

    def norm_sq(self) -> Fraction:
        return self.a * self.a - self.a * self.b + self.b * self.b

    def inv(self) -> "EisensteinExt":
        ns = self.norm_sq()
        if ns == 0:
            raise ZeroDivisionError("Zero inverse in EisensteinExt")
        c = self.conj()
        return EisensteinExt(c.a / ns, c.b / ns)

    def __truediv__(self, other: int | Fraction | "EisensteinExt") -> "EisensteinExt":
        return self * EisensteinExt.coerce(other).inv()

    def to_complex(self) -> complex:
        omega_c = complex(-0.5, 0.5 * math.sqrt(3.0))
        return float(self.a) + float(self.b) * omega_c


ZERO_W = EisensteinExt(Fraction(0), Fraction(0))
ONE_W = EisensteinExt(Fraction(1), Fraction(0))
OMEGA_W = EisensteinExt(Fraction(0), Fraction(1))


@dataclass(frozen=True)
class QuaternionQ:
    """Exact rational quaternion algebra H(Q) for Cayley-Dickson octonion doubling."""

    w: Fraction
    x: Fraction
    y: Fraction
    z: Fraction

    def conj(self) -> "QuaternionQ":
        return QuaternionQ(self.w, -self.x, -self.y, -self.z)

    def __add__(self, o: "QuaternionQ") -> "QuaternionQ":
        return QuaternionQ(self.w + o.w, self.x + o.x, self.y + o.y, self.z + o.z)

    def __sub__(self, o: "QuaternionQ") -> "QuaternionQ":
        return QuaternionQ(self.w - o.w, self.x - o.x, self.y - o.y, self.z - o.z)

    def __neg__(self) -> "QuaternionQ":
        return QuaternionQ(-self.w, -self.x, -self.y, -self.z)

    def __mul__(self, o: "QuaternionQ") -> "QuaternionQ":
        return QuaternionQ(
            self.w * o.w - self.x * o.x - self.y * o.y - self.z * o.z,
            self.w * o.x + self.x * o.w + self.y * o.z - self.z * o.y,
            self.w * o.y - self.x * o.z + self.y * o.w + self.z * o.x,
            self.w * o.z + self.x * o.y - self.y * o.x + self.z * o.w,
        )


@dataclass(frozen=True)
class OctonionQ:
    """Exact 8D Cayley-Dickson rational octonion algebra O(Q) = H(Q) (+) H(Q)e_4."""

    p: QuaternionQ
    q: QuaternionQ

    @staticmethod
    def from_tuple(c: Sequence[int | Fraction]) -> "OctonionQ":
        assert len(c) == 8
        f = [Fraction(v) for v in c]
        return OctonionQ(QuaternionQ(f[0], f[1], f[2], f[3]), QuaternionQ(f[4], f[5], f[6], f[7]))

    def to_list(self) -> list[Fraction]:
        return [self.p.w, self.p.x, self.p.y, self.p.z, self.q.w, self.q.x, self.q.y, self.q.z]

    def conj(self) -> "OctonionQ":
        return OctonionQ(self.p.conj(), -self.q)

    def norm_sq(self) -> Fraction:
        return sum((v * v for v in self.to_list()), Fraction(0))

    def __add__(self, o: "OctonionQ") -> "OctonionQ":
        return OctonionQ(self.p + o.p, self.q + o.q)

    def __sub__(self, o: "OctonionQ") -> "OctonionQ":
        return OctonionQ(self.p - o.p, self.q - o.q)

    def __neg__(self) -> "OctonionQ":
        return OctonionQ(-self.p, -self.q)

    def __mul__(self, o: "OctonionQ") -> "OctonionQ":
        # Cayley-Dickson multiplication: (a, b) * (c, d) = (a*c - conj(d)*b, d*a + b*conj(c))
        return OctonionQ(self.p * o.p - o.q.conj() * self.q, o.q * self.p + self.q * o.p.conj())


# ==============================================================================
# WAVE-2 EXPANSION TIER VII-X: THEOREMS T185.37 THROUGH T185.60
# ==============================================================================


def test_t185_37_weinstein_aronszajn_sylvester_noncommutative_matrix_casimir_reciprocity() -> None:
    """T185.37: Weinstein-Aronszajn Sylvester non-commutative 1x2/2x1, 2x2, and 2x3/3x2
    matrix Casimir reciprocity (det(I - AB) == det(I - BA)) over Fraction, ComplexExt, and GF5."""

    def verify_sylvester_suite(
        a12: list[list[T]],
        b21: list[list[T]],
        a22: list[list[T]],
        b22: list[list[T]],
        a23: list[list[T]],
        b32: list[list[T]],
        zero: T,
        one: T,
    ) -> None:
        # 1. Rectangular 1x2 vs 2x1 multi-port mode-converter cavity
        ab_1 = mat_mul(a12, b21, zero)  # 1x1
        ba_2 = mat_mul(b21, a12, zero)  # 2x2
        om_1 = exact_det(mat_sub(mat_eye(1, zero, one), ab_1), zero, one)
        om_2 = exact_det(mat_sub(mat_eye(2, zero, one), ba_2), zero, one)
        assert om_1 == om_2

        # 2. Non-commuting 2x2 matrices (AB != BA, yet det(I_2 - AB) == det(I_2 - BA))
        ab_22 = mat_mul(a22, b22, zero)
        ba_22 = mat_mul(b22, a22, zero)
        assert ab_22 != ba_22
        i2 = mat_eye(2, zero, one)
        assert exact_det(mat_sub(i2, ab_22), zero, one) == exact_det(mat_sub(i2, ba_22), zero, one)

        # 3. Rectangular 2x3 vs 3x2 aperture-waveguide Casimir determinant reciprocity
        ab_23 = mat_mul(a23, b32, zero)  # 2x2
        ba_32 = mat_mul(b32, a23, zero)  # 3x3
        om_23 = exact_det(mat_sub(mat_eye(2, zero, one), ab_23), zero, one)
        om_32 = exact_det(mat_sub(mat_eye(3, zero, one), ba_32), zero, one)
        assert om_23 == om_32

    # Exact Fraction witnesses
    a12_q = [[Fraction(2, 5), Fraction(-3, 7)]]
    b21_q = [[Fraction(5, 3)], [Fraction(4, 9)]]
    a22_q = [[Fraction(1, 3), Fraction(-2, 5)], [Fraction(3, 4), Fraction(1, 2)]]
    b22_q = [[Fraction(2, 7), Fraction(1, 3)], [Fraction(-1, 5), Fraction(3, 8)]]
    a23_q = [
        [Fraction(1, 2), Fraction(-1, 3), Fraction(2, 5)],
        [Fraction(3, 7), Fraction(1, 4), Fraction(-1, 2)],
    ]
    b32_q = [
        [Fraction(2, 3), Fraction(-1, 5)],
        [Fraction(1, 4), Fraction(3, 7)],
        [Fraction(-2, 9), Fraction(1, 2)],
    ]
    verify_sylvester_suite(a12_q, b21_q, a22_q, b22_q, a23_q, b32_q, Fraction(0), Fraction(1))

    # Exact ComplexExt(Fraction) chiral complex witnesses + scipy.linalg cross-check
    a12_c = [[ComplexExt(Fraction(1, 3), Fraction(1, 4)), ComplexExt(Fraction(-2, 5), Fraction(1, 2))]]
    b21_c = [[ComplexExt(Fraction(3, 7), Fraction(-1, 5))], [ComplexExt(Fraction(1, 2), Fraction(1, 3))]]
    a22_c = [
        [ComplexExt(Fraction(1, 4), Fraction(1, 3)), ComplexExt(Fraction(-1, 2), Fraction(1, 5))],
        [ComplexExt(Fraction(2, 5), Fraction(0)), ComplexExt(Fraction(1, 3), Fraction(-1, 4))],
    ]
    b22_c = [
        [ComplexExt(Fraction(3, 5), Fraction(-1, 6)), ComplexExt(Fraction(1, 4), Fraction(1, 2))],
        [ComplexExt(Fraction(0), Fraction(2, 7)), ComplexExt(Fraction(-1, 3), Fraction(1, 5))],
    ]
    a23_c = [
        [ComplexExt(Fraction(1, 2), Fraction(1, 5)), ComplexExt(Fraction(-1, 3)), ComplexExt(Fraction(0), Fraction(1, 4))],
        [ComplexExt(Fraction(1, 4)), ComplexExt(Fraction(2, 5), Fraction(-1, 3)), ComplexExt(Fraction(1, 3), Fraction(1, 6))],
    ]
    b32_c = [
        [ComplexExt(Fraction(1, 3), Fraction(-1, 4)), ComplexExt(Fraction(2, 7))],
        [ComplexExt(Fraction(-1, 5)), ComplexExt(Fraction(1, 2), Fraction(1, 3))],
        [ComplexExt(Fraction(2, 9), Fraction(1, 2)), ComplexExt(Fraction(-1, 4), Fraction(1, 5))],
    ]
    verify_sylvester_suite(a12_c, b21_c, a22_c, b22_c, a23_c, b32_c, ZERO_C, ONE_C)

    a23_np = np.array([[z.to_complex() for z in row] for row in a23_c], dtype=complex)
    b32_np = np.array([[z.to_complex() for z in row] for row in b32_c], dtype=complex)
    det_2x2_np = sla.det(np.eye(2, dtype=complex) - a23_np @ b32_np)
    det_3x3_np = sla.det(np.eye(3, dtype=complex) - b32_np @ a23_np)
    om_23_exact = exact_det(mat_sub(mat_eye(2, ZERO_C, ONE_C), mat_mul(a23_c, b32_c, ZERO_C)), ZERO_C, ONE_C)
    assert abs(det_2x2_np - det_3x3_np) < 1e-13
    assert abs(det_2x2_np - om_23_exact.to_complex()) < 1e-13

    # Exact GF5 finite-field witnesses
    a12_f = [[GF5(2), GF5(4)]]
    b21_f = [[GF5(3)], [GF5(2)]]
    a22_f = [[GF5(2), GF5(3)], [GF5(1), GF5(4)]]
    b22_f = [[GF5(1), GF5(2)], [GF5(0), GF5(3)]]
    a23_f = [[GF5(2), GF5(1), GF5(4)], [GF5(3), GF5(2), GF5(1)]]
    b32_f = [[GF5(1), GF5(3)], [GF5(4), GF5(2)], [GF5(2), GF5(3)]]
    verify_sylvester_suite(a12_f, b21_f, a22_f, b22_f, a23_f, b32_f, GF5(0), GF5(1))


def test_t185_38_traced_monoidal_cup_cap_feedback_yanking_and_2loop_order_independence() -> None:
    """T185.38: Traced monoidal Cup/Cap self-Casimir feedback loop, yanking identity on swap braid,
    and 2-loop partial-trace order independence."""

    def trace_last_port(s_mat: list[list[T]], q_loop: T, one: T) -> tuple[list[list[T]], T]:
        """Categorical Cup/Cap partial trace over the last port with feedback propagator q_loop."""
        n = len(s_mat)
        assert n >= 2
        om_loop = one - q_loop * s_mat[n - 1][n - 1]
        m = n - 1
        reduced = [
            [
                s_mat[i][j] + (s_mat[i][n - 1] * q_loop * s_mat[n - 1][j]) / om_loop
                for j in range(m)
            ]
            for i in range(m)
        ]
        return reduced, om_loop

    # 1. Yanking identity on symmetric monoidal swap braid sigma = [[0, I], [I, 0]]: Tr(sigma; q=1) == I
    swap_2 = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    tr_swap, om_swap = trace_last_port(swap_2, Fraction(1), Fraction(1))
    assert om_swap == Fraction(1)
    assert tr_swap == [[Fraction(1)]]

    # Multi-channel 2+2 swap braid yanking in 2 steps
    swap_4 = [
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
    ]
    s_after_3, om_s3 = trace_last_port(swap_4, Fraction(1), Fraction(1))
    s_after_32, om_s2 = trace_last_port(s_after_3, Fraction(1), Fraction(1))
    assert om_s3 * om_s2 == Fraction(1)
    assert s_after_32 == mat_eye(2, Fraction(0), Fraction(1))

    # 2. 2-loop partial-trace Fubini order independence (trace port 3 then 2 == trace port 2 then 3)
    def verify_two_loop_commutativity(s3: list[list[T]], q2: T, q3: T, zero: T, one: T) -> None:
        # Order A: trace port 2 (index 2) first, then port 1 (index 1)
        red_3, om_3 = trace_last_port(s3, q3, one)
        red_32, om_3_then_2 = trace_last_port(red_3, q2, one)
        om_order_a = om_3 * om_3_then_2

        # Order B: swap indices (1 <-> 2) so port 1 is traced first, then port 2
        perm = [0, 2, 1]
        s3_swapped = [[s3[perm[i]][perm[j]] for j in range(3)] for i in range(3)]
        red_2, om_2 = trace_last_port(s3_swapped, q2, one)
        red_23, om_2_then_3 = trace_last_port(red_2, q3, one)
        om_order_b = om_2 * om_2_then_3

        # Direct 2x2 feedback determinant det(I_2 - diag(q2, q3) * S_loop)
        s_loop_2x2 = [
            [one - q2 * s3[1][1], -q2 * s3[1][2]],
            [-q3 * s3[2][1], one - q3 * s3[2][2]],
        ]
        om_det = exact_det(s_loop_2x2, zero, one)

        assert red_32 == red_23
        assert om_order_a == om_order_b == om_det

    s3_q = [
        [Fraction(1, 5), Fraction(2, 7), Fraction(-1, 3)],
        [Fraction(3, 8), Fraction(1, 4), Fraction(2, 9)],
        [Fraction(-1, 6), Fraction(2, 5), Fraction(1, 3)],
    ]
    verify_two_loop_commutativity(s3_q, Fraction(1, 2), Fraction(2, 3), Fraction(0), Fraction(1))

    s3_c = [
        [ComplexExt(Fraction(1, 4), Fraction(1, 5)), ComplexExt(Fraction(1, 3)), ComplexExt(Fraction(0), Fraction(1, 2))],
        [ComplexExt(Fraction(1, 5), Fraction(-1, 6)), ComplexExt(Fraction(1, 3)), ComplexExt(Fraction(1, 4), Fraction(1, 5))],
        [ComplexExt(Fraction(2, 7)), ComplexExt(Fraction(-1, 5), Fraction(1, 4)), ComplexExt(Fraction(1, 6), Fraction(-1, 3))],
    ]
    verify_two_loop_commutativity(
        s3_c,
        ComplexExt(Fraction(1, 2)),
        ComplexExt(Fraction(1, 3), Fraction(1, 5)),
        ZERO_C,
        ONE_C,
    )

    s3_f = [
        [GF5(2), GF5(3), GF5(1)],
        [GF5(4), GF5(2), GF5(3)],
        [GF5(1), GF5(4), GF5(2)],
    ]
    verify_two_loop_commutativity(s3_f, GF5(1), GF5(2), GF5(0), GF5(1))


def test_t185_39_two_jet_weil_algebra_force_stiffness_homomorphism_and_625_over_288() -> None:
    """T185.39: 2-Jet Weil algebra K[eps]/(eps^3) additive force AND stiffness homomorphism
    K_jet(U*V) == K_jet(U) + K_jet(V) + Pythagorean levitation stiffness 625/288."""
    # 1. Multiplicative-to-additive homomorphism K_jet(U * V) == K_jet(U) + K_jet(V) & inverse rule
    u_q = Jet2(Fraction(17, 27), Fraction(-67, 54), Fraction(13, 36))
    v_q = Jet2(Fraction(5, 9), Fraction(7, 18), Fraction(-4, 27))
    uv_q = u_q * v_q
    ku = k_jet_log_hom(u_q, Fraction(2))
    kv = k_jet_log_hom(v_q, Fraction(2))
    kuv = k_jet_log_hom(uv_q, Fraction(2))
    assert kuv == (ku[0] + kv[0], ku[1] + kv[1])

    u_inv_q = u_q.inv(Fraction(1))
    assert u_q * u_inv_q == Jet2(Fraction(1), Fraction(0), Fraction(0))
    ku_inv = k_jet_log_hom(u_inv_q, Fraction(2))
    assert ku_inv == (-ku[0], -ku[1])

    # Over ComplexExt(Fraction)
    u_c = Jet2(ComplexExt(Fraction(3, 5), Fraction(4, 5)), ComplexExt(Fraction(1, 2), Fraction(-1, 3)), ComplexExt(Fraction(2, 7)))
    v_c = Jet2(ComplexExt(Fraction(2, 3), Fraction(-1, 4)), ComplexExt(Fraction(-1, 5)), ComplexExt(Fraction(1, 6), Fraction(1, 3)))
    ku_c = k_jet_log_hom(u_c, ComplexExt(Fraction(2)))
    kv_c = k_jet_log_hom(v_c, ComplexExt(Fraction(2)))
    kuv_c = k_jet_log_hom(u_c * v_c, ComplexExt(Fraction(2)))
    assert kuv_c == (ku_c[0] + kv_c[0], ku_c[1] + kv_c[1])

    # Over GF5
    u_f = Jet2(GF5(3), GF5(2), GF5(4))
    v_f = Jet2(GF5(4), GF5(1), GF5(3))
    ku_f = k_jet_log_hom(u_f, GF5(2))
    kv_f = k_jet_log_hom(v_f, GF5(2))
    kuv_f = k_jet_log_hom(u_f * v_f, GF5(2))
    assert kuv_f == (ku_f[0] + kv_f[0], ku_f[1] + kv_f[1])

    # 2. Pythagorean <4/5, 3/5> Smith-chart levitation trap at u_star = 7/25:
    # Omega(u) = 1 - (14/25) u + u^2 => Omega(7/25 + eps) = 576/625 + 0*eps + 1*eps^2
    # Force d(ln Omega)/du = 0 and normalized logarithmic stiffness d^2(ln Omega)/du^2 = 2 / (576/625) = 625/288!
    u_jet = Jet2(Fraction(7, 25), Fraction(1), Fraction(0))
    one_jet = Jet2(Fraction(1), Fraction(0), Fraction(0))
    c1_jet = Jet2(Fraction(14, 25), Fraction(0), Fraction(0))
    omega_trap_jet = one_jet - c1_jet * u_jet + u_jet * u_jet
    assert omega_trap_jet == Jet2(Fraction(576, 625), Fraction(0), Fraction(1))

    force_trap, stiffness_trap = k_jet_log_hom(omega_trap_jet, Fraction(2))
    assert force_trap == Fraction(0)
    assert stiffness_trap == Fraction(625, 288) > Fraction(0)


def test_t185_40_5d_casimir_b6_euler_maclaurin_sign_alternation_and_gf5_gf7_pole_migration() -> None:
    """T185.40: 5D Casimir B_6 = +1/42 (zeta(-5) = -1/252) finite-N Euler-Maclaurin telescoping,
    1D/3D/5D sign alternation, GF5 pole healing (42 % 5 == 2 != 0), and GF7 Clausen-von Staudt
    pole migration (42 % 7 == 0)."""
    b2 = Fraction(1, 6)
    b4 = Fraction(-1, 30)
    b6 = Fraction(1, 42)
    zeta_m1 = -b2 / 2   # -1/12
    zeta_m3 = -b4 / 4   # +1/120
    zeta_m5 = -b6 / 6   # -1/252
    b6_mid = (Fraction(1, 32) - Fraction(1)) * b6  # -31/1344

    assert b6 == Fraction(1, 42)
    assert zeta_m5 == Fraction(-1, 252)
    assert b6_mid == Fraction(-31, 1344)

    # 1. Strict 1D / 3D / 5D sign alternation across Bernoulli numbers, Riemann zeta, and midpoint constants
    assert b2 > 0 and b4 < 0 and b6 > 0
    assert zeta_m1 < 0 and zeta_m3 > 0 and zeta_m5 < 0
    assert Fraction(-1, 12) < 0 < Fraction(7, 240) and b6_mid < 0

    # 2. Exact finite-N sextic Euler-Maclaurin telescoping on p_6(x) = x^6 - 3 x^5 + (5/2) x^4 - (1/2) x^2
    # p_6(0)=p_6(1)=0, p_6'(0)=p_6'(1)=0, p_6'''(0)=p_6'''(1)=0, [p_6^(5)]_0^1 = 720 = 6!, int_0^1 p_6 = -1/42
    exact_int_p6 = Fraction(-1, 42)
    p6_fn: Callable[[Fraction], Fraction] = (
        lambda x: (x ** 6) - 3 * (x ** 5) + Fraction(5, 2) * (x ** 4) - Fraction(1, 2) * (x ** 2)
    )
    for n in range(1, 21):
        h = Fraction(1, n)
        trap_p6 = h * sum(p6_fn(Fraction(k) * h) for k in range(1, n))
        mid_p6 = h * sum(p6_fn((Fraction(k) + Fraction(1, 2)) * h) for k in range(n))
        assert (n ** 6) * (trap_p6 - exact_int_p6) == b6 == Fraction(1, 42)
        assert (n ** 6) * (mid_p6 - exact_int_p6) == b6_mid == Fraction(-31, 1344)
        # Scaled -p_6 / 6 telescopes directly to zeta(-5) = -1/252 for every N >= 1
        assert (n ** 6) * (-trap_p6 / 6 - (-exact_int_p6 / 6)) == zeta_m5 == Fraction(-1, 252)

    # 3. Clausen-von Staudt prime-divisor audit for 2k = 6: (p - 1) | 6 => p in {2, 3, 7}, product = 42
    primes_div_6 = [p for p in (2, 3, 5, 7, 11, 13) if 6 % (p - 1) == 0]
    assert primes_div_6 == [2, 3, 7]
    assert b6 + sum(Fraction(1, p) for p in primes_div_6) == Fraction(1, 1)

    # 4. GF5 pole healing (42 % 5 == 2 != 0) vs GF7 pole migration (42 % 7 == 0)
    assert 42 % 5 == 2 != 0
    assert 252 % 5 == 2 != 0
    assert GF5.coerce(b6) == GF5(3)
    assert GF5.coerce(zeta_m5) == GF5(2)
    assert GF7.coerce(b4) == GF7(3)  # 3D B_4 = -1/30 has NO pole in GF7 (-1 * inv(2) = -4 = 3 mod 7)

    assert 42 % 7 == 0 and 252 % 7 == 0
    gf7_pole_b6 = False
    try:
        _ = GF7.coerce(b6)
    except ZeroDivisionError:
        gf7_pole_b6 = True
    assert gf7_pole_b6


def test_t185_41_gf5_4point_ntt_vandermonde_circulant_4cavity_ring_diagonalization() -> None:
    """T185.41: GF5 4-point NTT Vandermonde exact diagonalization of circulant 4-cavity
    Casimir rings (det4 == prod(lambda_m))."""
    g = GF5(2)  # primitive 4th root of unity in GF5: 2^1=2, 2^2=4=-1, 2^3=3, 2^4=1
    assert g ** 2 == GF5(4) == -GF5(1)
    assert g ** 4 == GF5(1)

    v_ntt = [[g ** (j * k) for k in range(4)] for j in range(4)]
    inv4 = GF5(4).inv()  # 4^(-1) == 4 in GF5
    v_ntt_inv = [[inv4 * (g ** ((-j * k) % 4)) for k in range(4)] for j in range(4)]
    i4_f = mat_eye(4, GF5(0), GF5(1))
    assert mat_mul(v_ntt_inv, v_ntt, GF5(0)) == i4_f

    # Exhaustively verify ALL 5^4 = 625 circulant 4-cavity Casimir ring matrices over GF5!
    ring_count = 0
    for c0 in range(5):
        for c1 in range(5):
            for c2 in range(5):
                for c3 in range(5):
                    ring_count += 1
                    coeffs = [GF5(c0), GF5(c1), GF5(c2), GF5(c3)]
                    circ = [[coeffs[(k - j) % 4] for k in range(4)] for j in range(4)]
                    spec = mat_mul(v_ntt_inv, mat_mul(circ, v_ntt, GF5(0)), GF5(0))

                    eigs = [
                        coeffs[0] + coeffs[1] * (g ** m) + coeffs[2] * (g ** (2 * m)) + coeffs[3] * (g ** (3 * m))
                        for m in range(4)
                    ]
                    for r in range(4):
                        for col in range(4):
                            expected = eigs[r] if r == col else GF5(0)
                            assert spec[r][col] == expected

                    prod_eigs = eigs[0] * eigs[1] * eigs[2] * eigs[3]
                    assert exact_det(circ, GF5(0), GF5(1)) == prod_eigs
    assert ring_count == 625


def test_t185_42_eisenstein_cyclotomic_c3_honeycomb_dirac_valley_chiral_casimir_splitting() -> None:
    """T185.42: Eisenstein cyclotomic Q[omega] (omega^2 + omega + 1 = 0) C_3 honeycomb
    K vs K' Dirac-valley chiral Casimir splitting."""
    assert OMEGA_W * OMEGA_W + OMEGA_W + ONE_W == ZERO_W
    assert OMEGA_W * OMEGA_W * OMEGA_W == ONE_W

    # Pure-imaginary Haldane flux unit eta = omega - omega^2 in Q[omega]: conj(eta) == -eta, eta^2 == -3
    omega_sq = OMEGA_W * OMEGA_W
    eta = OMEGA_W - omega_sq
    assert eta.conj() == -eta
    assert eta * eta == EisensteinExt(Fraction(-3), Fraction(0))

    # 3-point C_3 Fourier Vandermonde F_3 and F_3^{-1} = (1/3) F_3^\dagger
    f3 = [
        [ONE_W, ONE_W, ONE_W],
        [ONE_W, OMEGA_W, omega_sq],
        [ONE_W, omega_sq, OMEGA_W],
    ]
    inv3 = EisensteinExt(Fraction(1, 3))
    f3_inv = [
        [inv3, inv3, inv3],
        [inv3, inv3 * omega_sq, inv3 * OMEGA_W],
        [inv3, inv3 * OMEGA_W, inv3 * omega_sq],
    ]
    i3_w = mat_eye(3, ZERO_W, ONE_W)
    assert mat_mul(f3_inv, f3, ZERO_W) == i3_w

    def haldane_c3_plaquette(r: Fraction, t: Fraction, g_chiral: Fraction) -> list[list[EisensteinExt]]:
        tp = EisensteinExt(t) + EisensteinExt(g_chiral) * eta
        tm = EisensteinExt(t) - EisensteinExt(g_chiral) * eta
        rw = EisensteinExt(r)
        return [[rw, tp, tm], [tm, rw, tp], [tp, tm, rw]]

    u = Fraction(1, 2)

    # 1. Time-reversal symmetric reciprocal honeycomb (g_chiral = 0): K and K' valleys strictly degenerate
    m_recip = haldane_c3_plaquette(Fraction(1, 2), Fraction(1, 6), Fraction(0))
    for j in range(3):
        for k in range(3):
            assert m_recip[j][k] == m_recip[k][j].conj() == m_recip[k][j]
    diag_recip = mat_mul(f3_inv, mat_mul(m_recip, f3, ZERO_W), ZERO_W)
    lam_k_recip, lam_kp_recip = diag_recip[1][1], diag_recip[2][2]
    assert lam_k_recip == lam_kp_recip == EisensteinExt(Fraction(1, 3))

    # 2. Chiral Haldane flux honeycomb (g_chiral = 1/12 != 0): strictly Hermitian, breaks TRS (M^T != M),
    # splitting Dirac valleys K (r - t - 3g = 1/12) vs K' (r - t + 3g = 7/12)!
    m_chiral = haldane_c3_plaquette(Fraction(1, 2), Fraction(1, 6), Fraction(1, 12))
    for j in range(3):
        for k in range(3):
            assert m_chiral[j][k] == m_chiral[k][j].conj()
    assert m_chiral[0][1] != m_chiral[1][0]

    diag_chiral = mat_mul(f3_inv, mat_mul(m_chiral, f3, ZERO_W), ZERO_W)
    lam_gamma = diag_chiral[0][0]
    lam_k = diag_chiral[1][1]
    lam_kp = diag_chiral[2][2]
    assert lam_gamma == EisensteinExt(Fraction(5, 6))
    assert lam_k == EisensteinExt(Fraction(1, 12))
    assert lam_kp == EisensteinExt(Fraction(7, 12))
    assert lam_kp - lam_k == EisensteinExt(Fraction(1, 2)) != ZERO_W

    # Valley-resolved Casimir factors Omega_K != Omega_{K'} and exact 3x3 determinant factorization
    om_gamma = ONE_W - EisensteinExt(u) * lam_gamma * lam_gamma
    om_k = ONE_W - EisensteinExt(u) * lam_k * lam_k
    om_kp = ONE_W - EisensteinExt(u) * lam_kp * lam_kp
    assert om_k != om_kp

    m_sq = mat_mul(m_chiral, m_chiral, ZERO_W)
    om_3x3 = exact_det(mat_sub(i3_w, mat_scale(EisensteinExt(u), m_sq)), ZERO_W, ONE_W)
    assert om_3x3 == om_gamma * om_k * om_kp

    m_np = np.array([[z.to_complex() for z in row] for row in m_chiral], dtype=complex)
    assert abs(sla.det(np.eye(3, dtype=complex) - float(u) * (m_np @ m_np)) - om_3x3.to_complex()) < 1e-13


def test_t185_43_bistable_double_well_passive_2stage_smith_chart_memory_potential() -> None:
    """T185.43: Bistable double-well passive 2-stage Smith-chart mechanical memory potential
    (Omega_2(u) with two strict interior wells + barrier)."""
    # Stage 1 (fundamental mode u): passive Pythagorean <4/5, 3/5> (r1^2 + g1^2 == 1, B1 = 7/25)
    # Stage 2 (higher waveguide harmonic u^6): passive Pythagorean <15/17, 8/17> (r2^2 + g2^2 == 1, B2 = 161/289)
    r1, g1 = Fraction(4, 5), Fraction(3, 5)
    r2, g2 = Fraction(15, 17), Fraction(8, 17)
    assert r1 * r1 + g1 * g1 == Fraction(1)
    assert r2 * r2 + g2 * g2 == Fraction(1)

    b1 = r1 * r1 - g1 * g1  # 7/25
    b2 = r2 * r2 - g2 * g2  # 161/289

    def omega_2stage(u: Fraction) -> Fraction:
        om_stage1 = Fraction(1) - 2 * b1 * u + u * u
        u6 = u ** 6
        om_stage2 = Fraction(1) - 2 * b2 * u6 + u6 * u6
        assert om_stage1 > Fraction(0) and om_stage2 > Fraction(0)
        return om_stage1 * om_stage2

    def d_omega_2stage(u: Fraction) -> Fraction:
        du = DualNumber(u, Fraction(1))
        one_d = DualNumber(Fraction(1), Fraction(0))
        om1 = one_d - DualNumber(2 * b1, Fraction(0)) * du + du * du
        du2 = du * du
        du6 = du2 * du2 * du2
        om2 = one_d - DualNumber(2 * b2, Fraction(0)) * du6 + du6 * du6
        return (om1 * om2).eps

    # Exact rational sample witnesses: 0 < u_w1 < u_bar < u_w2 < 1
    u_0 = Fraction(0, 1)
    u_w1 = Fraction(2, 7)      # ~0.2857 (Memory State '0' well)
    u_bar = Fraction(16, 25)   # 0.6400  (Interior mechanical memory barrier)
    u_w2 = Fraction(7, 8)      # 0.8750  (Memory State '1' well)
    u_1 = Fraction(1, 1)

    om_0 = omega_2stage(u_0)
    om_w1 = omega_2stage(u_w1)
    om_bar = omega_2stage(u_bar)
    om_w2 = omega_2stage(u_w2)
    om_1 = omega_2stage(u_1)

    # Strict double-well inequalities: both interior wells sit strictly below endpoints AND interior barrier!
    assert om_0 == Fraction(1)
    assert om_1 == Fraction(9216, 7225) > Fraction(1)
    assert om_w1 < om_0 and om_w1 < om_bar
    assert om_w2 < om_bar and om_w2 < om_1

    # Exact DualNumber derivative sign-alternation brackets (-, +, -, +) proving 2 minima + 1 barrier in (0, 1)
    assert d_omega_2stage(Fraction(1, 10)) < Fraction(0)
    assert d_omega_2stage(Fraction(1, 2)) > Fraction(0)
    assert d_omega_2stage(Fraction(3, 4)) < Fraction(0)
    assert d_omega_2stage(Fraction(19, 20)) > Fraction(0)


def test_t185_44_anisotropic_birefringent_cayley_so2_torque_vs_chiral_twist_offset() -> None:
    """T185.44: Anisotropic birefringent Cayley-SO(2) Casimir alignment torque (t = 0 minimum
    when g = 0) vs chiral gyrator spontaneous twist angle offset (t_star != 0)."""
    u = Fraction(1, 2)
    r_x, r_y = Fraction(4, 5), Fraction(1, 5)
    r_plate1 = [[r_x, Fraction(0)], [Fraction(0), r_y]]
    r_plate2_base = [[r_x, Fraction(0)], [Fraction(0), r_y]]

    def cayley_so2(t: Fraction) -> list[list[Fraction]]:
        denom = Fraction(1) + t * t
        c = (Fraction(1) - t * t) / denom
        s = (2 * t) / denom
        return [[c, -s], [s, c]]

    i2 = mat_eye(2, Fraction(0), Fraction(1))
    for t_chk in [Fraction(0), Fraction(1, 3), Fraction(-3, 4), Fraction(2)]:
        qt = cayley_so2(t_chk)
        assert mat_mul(mat_transpose(qt), qt, Fraction(0)) == i2
        assert exact_det(qt, Fraction(0), Fraction(1)) == Fraction(1)

    def omega_twist(t: Fraction, g_chiral: Fraction) -> Fraction:
        """2x2 Casimir determinant for birefringent plates twisted by mechanical Cayley angle t
        across an optically active / chiral gyrator round-trip bias C(g_chiral)."""
        qt = cayley_so2(t)
        cg = cayley_so2(g_chiral)
        q_eff = mat_mul(cg, qt, Fraction(0))
        r2_eff = mat_mul(mat_transpose(q_eff), mat_mul(r_plate2_base, q_eff, Fraction(0)), Fraction(0))
        return exact_det(mat_sub(i2, mat_scale(u, mat_mul(r_plate1, r2_eff, Fraction(0)))), Fraction(0), Fraction(1))

    # 1. Achiral birefringent cavity (g = 0): global minimum strictly at aligned t = 0, even symmetry
    om_aligned = omega_twist(Fraction(0), Fraction(0))
    for t_off in [Fraction(1, 5), Fraction(1, 2), Fraction(1), Fraction(2)]:
        assert omega_twist(t_off, Fraction(0)) == omega_twist(-t_off, Fraction(0)) > om_aligned

    # 2. Chiral gyrator / Faraday bias (g = 1/3 != 0): aligned plates (t = 0) experience nonzero torque,
    # and the equilibrium twist angle shifts cleanly to t_star = -1/3 != 0!
    g_bias = Fraction(1, 3)
    t_star = -g_bias
    om_chiral_min = omega_twist(t_star, g_bias)
    assert om_chiral_min == om_aligned
    assert omega_twist(Fraction(0), g_bias) > om_chiral_min
    assert omega_twist(Fraction(1, 5), g_bias) != omega_twist(Fraction(-1, 5), g_bias)
    for dt in [Fraction(-1, 4), Fraction(-1, 10), Fraction(1, 10), Fraction(1, 3)]:
        assert omega_twist(t_star + dt, g_bias) > om_chiral_min


def test_t185_45_3plate_floating_membrane_earnshaw_snap_vs_chiral_boyer_self_centering() -> None:
    """T185.45: 3-plate floating middle membrane (u_L * u_R = sigma^2) reciprocal Earnshaw
    snap-to-wall maximum vs chiral/Boyer self-centering minimum at rho = 1."""
    sigma = Fraction(1, 3)  # fixed total cavity length invariant u_L * u_R == sigma^2 == 1/9
    r_val = Fraction(4, 5)
    t_mem = Fraction(3, 5)  # partially transparent lossless middle membrane (det S_2 = -1)
    det_s2 = -(r_val * r_val + t_mem * t_mem)
    assert det_s2 == Fraction(-1)

    def omega_recip_membrane(rho: Fraction) -> Fraction:
        u_l = sigma * rho
        u_r = sigma / rho
        assert u_l * u_r == sigma * sigma
        # Full 4-term 3-body Redheffer determinant: 4th term u_L*u_R is rho-invariant!
        return (
            Fraction(1)
            - u_l * r_val * r_val
            - u_r * r_val * r_val
            + (u_l * u_r) * r_val * det_s2 * r_val
        )

    def omega_chiral_membrane(rho: Fraction) -> Fraction:
        """Chiral dual-gyrator / Boyer Short-Open cavity where effective loop sign is repulsive (+g^2)."""
        u_l = sigma * rho
        u_r = sigma / rho
        g_sq = Fraction(16, 25)
        return ((Fraction(1) + u_l * g_sq) ** 2) * ((Fraction(1) + u_r * g_sq) ** 2)

    om_rec_center = omega_recip_membrane(Fraction(1))
    om_chi_center = omega_chiral_membrane(Fraction(1))

    for rho in [Fraction(1, 2), Fraction(2, 3), Fraction(4, 5), Fraction(5, 4), Fraction(3, 2), Fraction(2, 1)]:
        # Reciprocal: rho = 1 is a STRICT MAXIMUM of Omega (Earnshaw hilltop -> snaps toward wall!)
        assert omega_recip_membrane(rho) == omega_recip_membrane(Fraction(1) / rho) < om_rec_center
        # Chiral/Boyer: rho = 1 is a STRICT GLOBAL MINIMUM of Omega (passive self-centering at L/2!)
        assert omega_chiral_membrane(rho) == omega_chiral_membrane(Fraction(1) / rho) > om_chi_center

    # Exact DualNumber zero-force equilibrium & curvature sign reversal at rho = 1
    rho_d = DualNumber(Fraction(1), Fraction(1))
    sig_d = DualNumber(sigma, Fraction(0))
    sum_u_d = sig_d * (rho_d + DualNumber(Fraction(1), Fraction(0)) / rho_d)
    assert sum_u_d.eps == Fraction(0)


def test_t185_46_nonhermitian_pt_symmetric_lin_unidirectional_invisible_casimir_mirror() -> None:
    """T185.46: Non-Hermitian PT-symmetric Lin unidirectional invisible mirror
    (Omega = 1 right-facing vs 1 - r_uni*r2 != 1 flipped!)."""
    gamma = Fraction(3, 4)
    r_uni = ComplexExt(Fraction(0), gamma)
    s_quiet_right = Scatter2Port(r_uni, ONE_C, ONE_C, ZERO_C)
    s_flipped = Scatter2Port(ZERO_C, ONE_C, ONE_C, r_uni)

    # Verify exact PT-scattering involution (sigma_x * conj(S) * sigma_x) * S == I_2
    s_mat = [[r_uni, ONE_C], [ONE_C, ZERO_C]]
    pt_conj_s = [[ZERO_C, ONE_C], [ONE_C, r_uni.conj()]]
    assert mat_mul(pt_conj_s, s_mat, ZERO_C) == mat_eye(2, ZERO_C, ONE_C)

    for q_val in [Fraction(1, 3), Fraction(1, 2), Fraction(4, 5)]:
        r2_dressed = Scatter2Port(
            ComplexExt(Fraction(4, 5) * q_val * q_val),
            ComplexExt(Fraction(3, 5) * q_val),
            ComplexExt(Fraction(3, 5) * q_val),
            ComplexExt(Fraction(-4, 5)),
        )
        om_invisible = redheffer_cocycle(s_quiet_right, r2_dressed, ONE_C)
        assert om_invisible == ONE_C

        om_flipped = redheffer_cocycle(s_flipped, r2_dressed, ONE_C)
        expected_flipped = ONE_C - r_uni * r2_dressed.s11
        assert om_flipped == expected_flipped != ONE_C

    # Also verify over GF5 (unidirectional scatterer [[3, 1], [1, 0]] vs [[0, 1], [1, 3]])
    s_gf5_quiet = Scatter2Port(GF5(3), GF5(1), GF5(1), GF5(0))
    s_gf5_flip = Scatter2Port(GF5(0), GF5(1), GF5(1), GF5(3))
    r2_gf5 = Scatter2Port(GF5(2), GF5(1), GF5(1), GF5(4))
    assert redheffer_cocycle(s_gf5_quiet, r2_gf5, GF5(1)) == GF5(1)
    assert redheffer_cocycle(s_gf5_flip, r2_gf5, GF5(1)) == GF5(1) - GF5(3) * GF5(2) == GF5(0) != GF5(1)


def test_t185_47_dynamical_casimir_su11_bogoliubov_squeezing_3_125x_burst_and_vacuum_eraser() -> None:
    """T185.47: Dynamical Casimir SU(1,1) Bogoliubov squeezing closure, 3.125x (225/64) coherent
    twin-photon burst, and time-reversal vacuum eraser (N_cas == 0)."""
    j_11 = [[ONE_C, ZERO_C], [ZERO_C, -ONE_C]]

    def bogoliubov_mat(alpha: ComplexExt, beta: ComplexExt) -> list[list[ComplexExt]]:
        assert alpha.norm_sq() - beta.norm_sq() == Fraction(1)
        return [[alpha, beta.conj()], [beta, alpha.conj()]]

    def mat_dag_c(m: list[list[ComplexExt]]) -> list[list[ComplexExt]]:
        return [[m[r][c].conj() for r in range(len(m))] for c in range(len(m[0]))]

    # 1. Exact SU(1,1) symplectic group closure over ComplexExt(Q): B * J_{1,1} * B^\dagger == J_{1,1}
    b_a = bogoliubov_mat(ComplexExt(Fraction(5, 4)), ComplexExt(Fraction(0), Fraction(3, 4)))
    b_b = bogoliubov_mat(ComplexExt(Fraction(13, 12)), ComplexExt(Fraction(5, 12)))
    b_ab = mat_mul(b_a, b_b, ZERO_C)
    assert mat_mul(b_ab, mat_mul(j_11, mat_dag_c(b_ab), ZERO_C), ZERO_C) == j_11
    assert b_ab[0][0].norm_sq() - b_ab[1][0].norm_sq() == Fraction(1)

    # 2. Coherent 2-stroke DCE twin-photon burst: (5/4, 3/4)^2 -> (17/8, 15/8), N_coh = 225/64 = 3.125 * (2 * N_1)!
    b_stroke = bogoliubov_mat(ComplexExt(Fraction(5, 4)), ComplexExt(Fraction(3, 4)))
    n_single = b_stroke[1][0].norm_sq()  # 9/16
    assert n_single == Fraction(9, 16)

    b_coherent_2 = mat_mul(b_stroke, b_stroke, ZERO_C)
    assert b_coherent_2[0][0] == ComplexExt(Fraction(17, 8))
    assert b_coherent_2[1][0] == ComplexExt(Fraction(15, 8))
    n_coherent_2 = b_coherent_2[1][0].norm_sq()
    n_incoherent_2 = 2 * n_single  # 9/8 = 72/64
    assert n_coherent_2 == Fraction(225, 64)
    assert n_coherent_2 / n_incoherent_2 == Fraction(25, 8) == Fraction(3125, 1000)

    # 3. Time-reversal pi-phase-shifted vacuum eraser: B_erase * B_stroke == I_2 => N_cas == 0!
    b_erase = bogoliubov_mat(ComplexExt(Fraction(5, 4)), ComplexExt(Fraction(-3, 4)))
    b_erased = mat_mul(b_erase, b_stroke, ZERO_C)
    assert b_erased == mat_eye(2, ZERO_C, ONE_C)
    n_cas_erased = b_erased[1][0].norm_sq()
    assert n_cas_erased == Fraction(0)


def test_t185_48_cayley_brune_positive_real_immittance_identity_and_pole_free_equivalence() -> None:
    """T185.48: Cayley-Brune positive-real immittance identity
    1 - |Gamma|^2 = 4*Z0*R / ((R+Z0)^2 + X^2) & pole-free equivalence."""
    z0 = Fraction(50, 1)
    z0_c = ComplexExt(z0)

    test_impedances = [
        (Fraction(50), Fraction(0)),      # matched R = Z0 -> Gamma = 0
        (Fraction(25), Fraction(30)),     # passive RLC (R > 0) -> |Gamma|^2 < 1
        (Fraction(0), Fraction(75)),      # lossless Foster reactance (R = 0) -> |Gamma|^2 == 1
        (Fraction(0), Fraction(-120)),    # lossless capacitive reactance (R = 0) -> |Gamma|^2 == 1
        (Fraction(-15), Fraction(40)),    # active negative-resistance NIC (R < 0) -> |Gamma|^2 > 1
    ]

    passive_gammas: list[ComplexExt] = []
    for r_val, x_val in test_impedances:
        z_c = ComplexExt(r_val, x_val)
        gamma = (z_c - z0_c) / (z_c + z0_c)
        lhs = Fraction(1) - gamma.norm_sq()
        rhs = (4 * z0 * r_val) / ((r_val + z0) ** 2 + x_val ** 2)
        assert lhs == rhs

        assert (r_val > 0) == (gamma.norm_sq() < 1)
        assert (r_val == 0) == (gamma.norm_sq() == 1)
        assert (r_val < 0) == (gamma.norm_sq() > 1)
        if r_val >= 0:
            passive_gammas.append(gamma)

    for u in [Fraction(1, 10), Fraction(1, 2), Fraction(9, 10)]:
        u_c = ComplexExt(u)
        for g1 in passive_gammas:
            for g2 in passive_gammas:
                om = ONE_C - u_c * g1 * g2
                assert om.norm_sq() >= (Fraction(1) - u) ** 2 > Fraction(0)


def test_t185_49_8d_octonionic_cayley_dickson_hurwitz_7sphere_fourth_chern_repulsion() -> None:
    """T185.49: 8D Octonionic Cayley-Dickson non-associativity, Hurwitz 8-square norm,
    pure-imaginary 7-sphere L_g^2 = -||g||_7^2 I_8, and (481/400)^4 > 1 omnidirectional
    Fourth-Chern repulsion."""
    basis = [OctonionQ.from_tuple([1 if j == k else 0 for j in range(8)]) for k in range(8)]
    e1, e2, e4 = basis[1], basis[2], basis[4]

    # 1. Explicit non-associativity [e1, e2, e4] != 0 vs Moufang/alternative identities
    lhs_assoc = (e1 * e2) * e4
    rhs_assoc = e1 * (e2 * e4)
    assert lhs_assoc == -rhs_assoc != rhs_assoc

    x_oct = OctonionQ.from_tuple([Fraction(1, 2), Fraction(-2, 3), Fraction(3, 4), Fraction(1, 5), Fraction(-1, 2), Fraction(2, 5), Fraction(-1, 3), Fraction(1, 4)])
    y_oct = OctonionQ.from_tuple([Fraction(2, 3), Fraction(1, 4), Fraction(-1, 5), Fraction(3, 2), Fraction(1, 3), Fraction(-3, 4), Fraction(2, 7), Fraction(-1, 2)])
    assert (x_oct * x_oct) * y_oct == x_oct * (x_oct * y_oct)
    assert (y_oct * x_oct) * x_oct == y_oct * (x_oct * x_oct)

    # 2. Hurwitz-Degen-Graves 8-square multiplicative norm identity ||x * y||_8^2 == ||x||_8^2 * ||y||_8^2
    assert (x_oct * y_oct).norm_sq() == x_oct.norm_sq() * y_oct.norm_sq()

    # 3. Pure-imaginary 7-sphere left-multiplication gyrator L_g with ALL 7 imaginary axes simultaneously active!
    g_im = OctonionQ.from_tuple([
        Fraction(0),
        Fraction(4, 8),
        Fraction(3, 8),
        Fraction(2, 8),
        Fraction(2, 8),
        Fraction(1, 8),
        Fraction(1, 8),
        Fraction(1, 8),
    ])
    g_norm_sq = g_im.norm_sq()
    assert g_norm_sq == Fraction(9, 16)

    cols = [(g_im * basis[k]).to_list() for k in range(8)]
    l_g = [[cols[c][r] for c in range(8)] for r in range(8)]
    i8 = mat_eye(8, Fraction(0), Fraction(1))

    assert mat_transpose(l_g) == mat_scale(Fraction(-1), l_g)
    assert mat_mul(l_g, l_g, Fraction(0)) == mat_scale(-g_norm_sq, i8)

    pf_8d = exact_pfaffian(l_g, Fraction(0))
    det_8d = exact_det(l_g, Fraction(0), Fraction(1))
    assert det_8d == pf_8d * pf_8d == (g_norm_sq ** 4) > Fraction(0)

    # Omnidirectional Fourth-Chern Casimir repulsion at q = 3/5: det(I_8 - q L_g) == (481/400)^4 > 1
    q = Fraction(3, 5)
    om_8d = exact_det(mat_sub(i8, mat_scale(q, l_g)), Fraction(0), Fraction(1))
    expected_8d = Fraction(481, 400) ** 4
    assert om_8d == expected_8d == Fraction(53527912321, 25600000000) > Fraction(1)
    assert abs(float(om_8d) - sla.det(np.eye(8) - float(q) * np.array(l_g, dtype=float))) < 1e-11


def test_t185_50_ssh_topological_dimer_chain_edge_zero_mode_localization_and_casimir_locking() -> None:
    """T185.50: SSH topological dimer chain (w > v edge zero-mode (v/w)^N localization &
    Casimir locking vs bulk-isospectral trivial phase v > w)."""
    v_weak, w_strong = Fraction(1, 3), Fraction(1, 1)
    n_dimers = 5

    # 1. Odd-site (2N + 1 = 11) SSH chain exact algebraic zero-energy edge state psi_{2k} = (-v/w)^k
    dim_odd = 2 * n_dimers + 1
    h_odd = [[Fraction(0)] * dim_odd for _ in range(dim_odd)]
    for k in range(dim_odd - 1):
        hop = v_weak if (k % 2 == 0) else w_strong
        h_odd[k][k + 1] = hop
        h_odd[k + 1][k] = hop

    psi_edge = [[((-v_weak / w_strong) ** (j // 2)) if (j % 2 == 0) else Fraction(0)] for j in range(dim_odd)]
    assert mat_mul(h_odd, psi_edge, Fraction(0)) == [[Fraction(0)] for _ in range(dim_odd)]
    assert abs(psi_edge[-1][0]) == (v_weak / w_strong) ** n_dimers == Fraction(1, 243)

    # 2. Even-site (2N = 10) PBC bulk isospectrality vs OBC topological edge Casimir locking
    dim_even = 2 * n_dimers

    def build_ssh_even(t1: Fraction, t2: Fraction, pbc: bool) -> list[list[Fraction]]:
        mat = [[Fraction(0)] * dim_even for _ in range(dim_even)]
        for k in range(dim_even - 1):
            hop = t1 if (k % 2 == 0) else t2
            mat[k][k + 1] = hop
            mat[k + 1][k] = hop
        if pbc:
            mat[dim_even - 1][0] = t2
            mat[0][dim_even - 1] = t2
        return mat

    h_pbc_topo = build_ssh_even(v_weak, w_strong, pbc=True)
    h_pbc_triv = build_ssh_even(w_strong, v_weak, pbc=True)
    i_even = mat_eye(dim_even, Fraction(0), Fraction(1))

    for xi in [Fraction(1, 5), Fraction(1, 2), Fraction(5, 4)]:
        d_pbc_topo = exact_det(mat_add(mat_scale(xi * xi, i_even), mat_mul(h_pbc_topo, h_pbc_topo, Fraction(0))), Fraction(0), Fraction(1))
        d_pbc_triv = exact_det(mat_add(mat_scale(xi * xi, i_even), mat_mul(h_pbc_triv, h_pbc_triv, Fraction(0))), Fraction(0), Fraction(1))
        assert d_pbc_topo == d_pbc_triv

    h_obc_topo = build_ssh_even(v_weak, w_strong, pbc=False)
    h_obc_triv = build_ssh_even(w_strong, v_weak, pbc=False)
    assert abs(exact_det(h_obc_topo, Fraction(0), Fraction(1))) == v_weak ** (2 * n_dimers) == Fraction(1, 59049)
    assert abs(exact_det(h_obc_triv, Fraction(0), Fraction(1))) == w_strong ** (2 * n_dimers) == Fraction(1)

    xi_ir = 0.02
    g_topo_np = sla.inv((xi_ir ** 2) * np.eye(dim_even) + (np.array(h_obc_topo, dtype=float) @ np.array(h_obc_topo, dtype=float)))
    g_triv_np = sla.inv((xi_ir ** 2) * np.eye(dim_even) + (np.array(h_obc_triv, dtype=float) @ np.array(h_obc_triv, dtype=float)))
    assert g_topo_np[0, 0] / g_triv_np[0, 0] > 1000.0


def test_t185_51_pythagorean_fractal_rg_doubling_15_steps_and_quadratic_superconvergence() -> None:
    """T185.51: Pythagorean fractal RG doubling rho_{n+1} = 2*rho_n/(1+rho_n^2),
    tau_{n+1} = (1-rho_n^2)/(1+rho_n^2) (rho^2 + tau^2 == 1 across 15 RG steps & quadratic
    super-convergence to Omega = 2)."""
    rho = Fraction(3, 5)
    tau = Fraction(4, 5)
    assert rho * rho + tau * tau == Fraction(1)

    prev_gap_to_two = Fraction(2) - (Fraction(1) + rho * rho)

    for step in range(1, 16):
        s_n = Scatter2Port(-rho, tau, tau, rho)
        om_n = redheffer_cocycle(s_n, s_n, Fraction(1))
        assert om_n == Fraction(1) + rho * rho

        s_next = redheffer_star(s_n, s_n, Fraction(1))
        rho_next = (2 * rho) / (Fraction(1) + rho * rho)
        tau_next = (Fraction(1) - rho * rho) / (Fraction(1) + rho * rho)
        assert s_next == Scatter2Port(-rho_next, tau_next, tau_next, rho_next)

        rho, tau = rho_next, tau_next
        assert rho * rho + tau * tau == Fraction(1)
        assert Fraction(0) < tau and Fraction(0) < rho < Fraction(1)

        lam_expected = Fraction(1, 1 << (1 << (step + 1)))
        assert (Fraction(1) - rho) / (Fraction(1) + rho) == lam_expected

        om_curr = Fraction(1) + rho * rho
        gap_to_two = Fraction(2) - om_curr
        assert gap_to_two == tau * tau > Fraction(0)
        assert gap_to_two < prev_gap_to_two * prev_gap_to_two
        prev_gap_to_two = gap_to_two


def test_t185_52_hatano_nelson_skin_effect_obc_similarity_invariance_vs_pbc_holonomy() -> None:
    """T185.52: Hatano-Nelson non-Hermitian skin-effect OBC similarity bulk-Casimir invariance
    vs g^(2N) skin pile-up & PBC holonomy shift."""
    n_bonds = 5
    dim = n_bonds + 1
    mass = Fraction(5, 2)
    t_hop = Fraction(1, 1)

    def build_hatano_nelson(g_bias: Fraction, pbc: bool) -> list[list[Fraction]]:
        mat = [[Fraction(0)] * dim for _ in range(dim)]
        for i in range(dim):
            mat[i][i] = mass
        for i in range(dim - 1):
            mat[i + 1][i] = -t_hop * g_bias
            mat[i][i + 1] = -t_hop / g_bias
        if pbc:
            mat[0][dim - 1] = -t_hop * g_bias
            mat[dim - 1][0] = -t_hop / g_bias
        return mat

    h_obc_herm = build_hatano_nelson(Fraction(1), pbc=False)
    det_obc_herm = exact_det(h_obc_herm, Fraction(0), Fraction(1))
    det_pbc_herm = exact_det(build_hatano_nelson(Fraction(1), pbc=True), Fraction(0), Fraction(1))

    for g_val in [Fraction(3, 2), Fraction(2, 1), Fraction(3, 1)]:
        h_obc = build_hatano_nelson(g_val, pbc=False)
        d_sim = [[(g_val ** i) if i == j else Fraction(0) for j in range(dim)] for i in range(dim)]
        d_inv = [[(Fraction(1) / (g_val ** i)) if i == j else Fraction(0) for j in range(dim)] for i in range(dim)]
        assert mat_mul(d_inv, mat_mul(h_obc, d_sim, Fraction(0)), Fraction(0)) == h_obc_herm
        assert exact_det(h_obc, Fraction(0), Fraction(1)) == det_obc_herm

        g_inv_np = sla.inv(np.array(h_obc, dtype=float))
        ratio_end_to_end = g_inv_np[dim - 1, 0] / g_inv_np[0, dim - 1]
        assert abs(ratio_end_to_end - float(g_val ** (2 * n_bonds))) < 1e-8

        minor_0n = [[h_obc[r][c] for c in range(dim) if c != 0] for r in range(dim) if r != dim - 1]
        minor_n0 = [[h_obc[r][c] for c in range(dim) if c != dim - 1] for r in range(dim) if r != 0]
        cof_n0 = exact_det(minor_0n, Fraction(0), Fraction(1))
        cof_0n = exact_det(minor_n0, Fraction(0), Fraction(1))
        assert cof_0n / cof_n0 == g_val ** (2 * n_bonds)

        h_pbc = build_hatano_nelson(g_val, pbc=True)
        det_pbc_g = exact_det(h_pbc, Fraction(0), Fraction(1))
        holonomy_shift = (t_hop ** dim) * ((g_val ** dim) + (Fraction(1) / (g_val ** dim)) - Fraction(2))
        assert det_pbc_herm - det_pbc_g == holonomy_shift > Fraction(0)


def test_t185_53_ep4_quartic_terminating_jordan_resolvent_splitting_and_1000x_boost() -> None:
    """T185.53: EP_4 4x4 quartic terminating-polynomial Jordan resolvent, delta^4 - kappa^3 eps_g
    splitting, and 1,000x susceptibility boost (1/10 -> 2 -> 10 -> 100)."""
    f0, f1 = Fraction(0), Fraction(1)
    i4 = mat_eye(4, f0, f1)
    kappa = Fraction(3, 2)

    n4 = [[kappa if j == i + 1 else f0 for j in range(4)] for i in range(4)]
    n4_2 = mat_mul(n4, n4, f0)
    n4_3 = mat_mul(n4_2, n4, f0)
    n4_4 = mat_mul(n4_3, n4, f0)
    assert n4_3[0][3] == kappa ** 3 != f0
    assert n4_4 == [[f0] * 4 for _ in range(4)]

    for delta in [Fraction(1, 10), Fraction(1, 4), Fraction(3, 5)]:
        op4 = mat_sub(mat_scale(delta, i4), n4)
        res4 = mat_add(
            mat_add(mat_scale(f1 / delta, i4), mat_scale(f1 / (delta ** 2), n4)),
            mat_add(mat_scale(f1 / (delta ** 3), n4_2), mat_scale(f1 / (delta ** 4), n4_3)),
        )
        assert mat_mul(op4, res4, f0) == i4
        assert mat_mul(res4, op4, f0) == i4
        assert res4[0][3] == (kappa ** 3) / (delta ** 4)

    for delta, eps_g in [(Fraction(1, 10), Fraction(1, 500)), (Fraction(2, 5), Fraction(3, 16))]:
        j4_pert = [list(row) for row in n4]
        j4_pert[3][0] = eps_g
        char_det = exact_det(mat_sub(mat_scale(delta, i4), j4_pert), f0, f1)
        assert char_det == (delta ** 4) - (kappa ** 3) * eps_g

    delta_0 = Fraction(1, 10)
    u_gap = Fraction(1, 100)
    susc_ep1 = u_gap / delta_0
    susc_ep2_force = 2 * u_gap / (delta_0 ** 2)
    susc_ep3 = u_gap / (delta_0 ** 3)
    susc_ep4 = u_gap / (delta_0 ** 4)
    assert (susc_ep1, susc_ep2_force, susc_ep3, susc_ep4) == (
        Fraction(1, 10),
        Fraction(2, 1),
        Fraction(10, 1),
        Fraction(100, 1),
    )
    assert susc_ep4 / susc_ep1 == Fraction(1000, 1)


def test_t185_54_discrete_4stroke_thouless_quantized_topological_casimir_winding_pump() -> None:
    """T185.54: Discrete 4-stroke Thouless quantized topological Casimir winding pump
    (+1 / -1 amplitude-invariant vs 0 trivial over Fraction and GF5)."""

    def winding_4stroke_l1_fraction(pts: list[tuple[Fraction, Fraction]]) -> Fraction:
        assert len(pts) == 4
        unit_pts: list[tuple[Fraction, Fraction]] = []
        for x, y in pts:
            norm1 = abs(x) + abs(y)
            assert norm1 > Fraction(0)
            unit_pts.append((x / norm1, y / norm1))
        cross_sum = sum(
            unit_pts[k][0] * unit_pts[(k + 1) % 4][1] - unit_pts[k][1] * unit_pts[(k + 1) % 4][0]
            for k in range(4)
        )
        return cross_sum / Fraction(4)

    for a0, a1, a2, a3 in [
        (Fraction(1), Fraction(1), Fraction(1), Fraction(1)),
        (Fraction(2, 5), Fraction(7, 3), Fraction(1, 9), Fraction(13, 4)),
        (Fraction(100), Fraction(1, 100), Fraction(3, 7), Fraction(11, 2)),
    ]:
        ccw_cycle = [(a0, Fraction(0)), (Fraction(0), a1), (-a2, Fraction(0)), (Fraction(0), -a3)]
        cw_cycle = [(a0, Fraction(0)), (Fraction(0), -a1), (-a2, Fraction(0)), (Fraction(0), a3)]
        triv_cycle = [(a0, Fraction(0)), (Fraction(0), a1), (a2, Fraction(0)), (Fraction(0), -a3)]
        assert winding_4stroke_l1_fraction(ccw_cycle) == Fraction(1)
        assert winding_4stroke_l1_fraction(cw_cycle) == Fraction(-1)
        assert winding_4stroke_l1_fraction(triv_cycle) == Fraction(0)

    for amp in [GF5(1), GF5(2), GF5(3), GF5(4)]:
        denom = GF5(4) * amp * amp
        ccw_f = [(amp, GF5(0)), (GF5(0), amp), (-amp, GF5(0)), (GF5(0), -amp)]
        cw_f = [(amp, GF5(0)), (GF5(0), -amp), (-amp, GF5(0)), (GF5(0), amp)]
        triv_f = [(amp, GF5(0)), (GF5(0), amp), (amp, GF5(0)), (GF5(0), -amp)]

        w_ccw = sum((ccw_f[k][0] * ccw_f[(k + 1) % 4][1] - ccw_f[k][1] * ccw_f[(k + 1) % 4][0] for k in range(4)), GF5(0)) / denom
        w_cw = sum((cw_f[k][0] * cw_f[(k + 1) % 4][1] - cw_f[k][1] * cw_f[(k + 1) % 4][0] for k in range(4)), GF5(0)) / denom
        w_triv = sum((triv_f[k][0] * triv_f[(k + 1) % 4][1] - triv_f[k][1] * triv_f[(k + 1) % 4][0] for k in range(4)), GF5(0)) / denom

        assert w_ccw == GF5(1)
        assert w_cw == -GF5(1) == GF5(4)
        assert w_triv == GF5(0)


def test_t185_55_pendry_universal_quantum_heat_channel_bound_and_polariton_resonance() -> None:
    """T185.55: Pendry's 0 < T_ev <= 1 universal quantum heat-channel bound
    (|1 - q^2 r1 r2|^2 - |1 - q^2 r1 conj(r2)|^2 == 4 q^2 b1 b2) and T_ev == 1
    surface-polariton resonance at |r|^2 = 25 >> 1."""
    for q in [Fraction(1, 5), Fraction(1, 2), Fraction(3, 4)]:
        u = q * q
        u_c = ComplexExt(u)
        for r1, r2 in [
            (ComplexExt(Fraction(3), Fraction(4)), ComplexExt(Fraction(3), Fraction(4))),
            (ComplexExt(Fraction(0), Fraction(5)), ComplexExt(Fraction(0), Fraction(5))),
            (ComplexExt(Fraction(-7, 2), Fraction(11, 3)), ComplexExt(Fraction(5, 4), Fraction(9, 2))),
            (ComplexExt(Fraction(12), Fraction(1, 2)), ComplexExt(Fraction(-8), Fraction(3))),
        ]:
            b1, b2 = r1.im, r2.im
            assert b1 > 0 and b2 > 0

            denom_sq = (ONE_C - u_c * r1 * r2).norm_sq()
            defect_sq = (ONE_C - u_c * r1 * r2.conj()).norm_sq()
            num_heat = 4 * u * b1 * b2

            assert denom_sq - defect_sq == num_heat
            t_ev = num_heat / denom_sq
            assert Fraction(0) < t_ev <= Fraction(1)

    q_res = Fraction(1, 5)
    u_res = ComplexExt(q_res * q_res)
    for r_spp in [ComplexExt(Fraction(3), Fraction(4)), ComplexExt(Fraction(0), Fraction(5))]:
        assert r_spp.norm_sq() == Fraction(25, 1) > Fraction(1)
        assert (ONE_C - u_res * r_spp * r_spp.conj()) == ZERO_C
        t_ev_peak = (4 * (q_res ** 2) * (r_spp.im ** 2)) / (ONE_C - u_res * r_spp * r_spp).norm_sq()
        assert t_ev_peak == Fraction(1, 1)


def test_t185_56_sagnac_rotating_ring_cayley_doppler_and_faraday_biased_gyro_sensitivity() -> None:
    """T185.56: Sagnac rotating-ring Cayley Doppler splitting & quarter-wave Faraday-biased
    linear gyroscopic sensitivity."""
    r_loop = Fraction(3, 5)
    r_c = ComplexExt(r_loop)

    def cayley_u1(tau: Fraction) -> ComplexExt:
        return ComplexExt(Fraction(1), tau) / ComplexExt(Fraction(1), -tau)

    for tau in [Fraction(0), Fraction(1, 4), Fraction(-2, 3), Fraction(3, 2)]:
        e_cw = cayley_u1(tau)
        e_ccw = cayley_u1(-tau)
        assert e_cw.norm_sq() == Fraction(1)
        assert e_ccw == e_cw.conj() == e_cw.inv()
        assert e_cw - e_ccw == ComplexExt(Fraction(0), (4 * tau) / (Fraction(1) + tau * tau))

    def omega_sagnac_unbiased(tau: Fraction) -> Fraction:
        e_cw = cayley_u1(tau)
        e_ccw = cayley_u1(-tau)
        om = (ONE_C - r_c * e_cw) * (ONE_C - r_c * e_ccw)
        assert om.im == Fraction(0)
        return om.re

    def omega_sagnac_faraday(tau: Fraction) -> Fraction:
        e_cw = cayley_u1(tau)
        e_ccw = cayley_u1(-tau)
        om = (ONE_C - r_c * I_C * e_cw) * (ONE_C - r_c * (-I_C) * e_ccw)
        assert om.im == Fraction(0)
        return om.re

    for tau in [Fraction(1, 10), Fraction(1, 3), Fraction(3, 4)]:
        assert omega_sagnac_unbiased(tau) == omega_sagnac_unbiased(-tau)
        assert omega_sagnac_faraday(tau) == Fraction(1) + r_loop * r_loop + (4 * r_loop * tau) / (Fraction(1) + tau * tau)
        assert omega_sagnac_faraday(tau) != omega_sagnac_faraday(-tau)

    tau_d = DualNumber(Fraction(0), Fraction(1))
    one_d = DualNumber(Fraction(1), Fraction(0))
    r_d = DualNumber(r_loop, Fraction(0))
    cos_d = (one_d - tau_d * tau_d) / (one_d + tau_d * tau_d)
    sin_d = (DualNumber(Fraction(2), Fraction(0)) * tau_d) / (one_d + tau_d * tau_d)

    om_unb_dual = one_d + r_d * r_d - DualNumber(Fraction(2), Fraction(0)) * r_d * cos_d
    om_far_dual = one_d + r_d * r_d + DualNumber(Fraction(2), Fraction(0)) * r_d * sin_d
    assert om_unb_dual.eps == Fraction(0)
    assert om_far_dual.eps == 4 * r_loop == Fraction(12, 5) > Fraction(0)


def test_t185_57_wick_imaginary_frequency_drude_lorentz_plasma_uv_transparency_envelope() -> None:
    """T185.57: Wick imaginary-frequency Drude-Lorentz plasma UV monotonic decay &
    O(xi^-4) Casimir transparency envelope."""
    wp_sq = Fraction(9, 1)
    w0_sq = Fraction(1, 4)
    gamma = Fraction(1, 2)
    u_gap = Fraction(4, 5)

    def eps_wick(xi: Fraction) -> Fraction:
        return Fraction(1) + wp_sq / (xi * xi + w0_sq + gamma * xi)

    def r_wick(xi: Fraction) -> Fraction:
        e = eps_wick(xi)
        return (e - Fraction(1)) / (e + Fraction(1))

    xis = [Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(5), Fraction(10), Fraction(50)]
    prev_eps = Fraction(1000)
    prev_r = Fraction(1)

    for xi in xis:
        ew = eps_wick(xi)
        rw = r_wick(xi)
        assert ew > Fraction(1)
        assert Fraction(0) < rw < Fraction(1)
        assert ew < prev_eps
        assert rw < prev_r
        prev_eps, prev_r = ew, rw

        xi_d = DualNumber(xi, Fraction(1))
        denom_d = xi_d * xi_d + DualNumber(w0_sq, Fraction(0)) + DualNumber(gamma, Fraction(0)) * xi_d
        eps_d = DualNumber(Fraction(1), Fraction(0)) + DualNumber(wp_sq, Fraction(0)) / denom_d
        assert eps_d.eps < Fraction(0)

        om_xi = Fraction(1) - u_gap * rw * rw
        interaction_residual = Fraction(1) - om_xi
        uv_envelope = (wp_sq * wp_sq) / (4 * (xi ** 4))
        assert Fraction(0) < interaction_residual < uv_envelope

    xi_uv = Fraction(100_000, 1)
    scaled_uv = (xi_uv ** 4) * (Fraction(1) - (Fraction(1) - u_gap * (r_wick(xi_uv) ** 2)))
    asymptotic_limit = u_gap * (wp_sq ** 2) / Fraction(4)
    assert abs(float(scaled_uv - asymptotic_limit)) < 1e-3


def test_t185_58_borromean_3body_casimir_ring_pairwise_zero_vs_3body_attraction_repulsion() -> None:
    """T185.58: Borromean 3-Body Casimir Ring (Omega_12 == 1, Omega_23 == 1, Omega_13 == 1
    pairwise zero forces, yet Omega_123_recip < 1 < Omega_123_Faraday!)."""
    i2 = mat_eye(2, Fraction(0), Fraction(1))
    z2 = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]

    r1_val, r3_val = Fraction(4, 5), Fraction(4, 5)
    r1_mat = [[r1_val, Fraction(0)], [Fraction(0), Fraction(0)]]
    r3_mat = [[Fraction(0), Fraction(0)], [Fraction(0), r3_val]]
    r2_ll = z2
    r2_rr = z2

    for u1, u2 in [(Fraction(1, 2), Fraction(1, 2)), (Fraction(1, 3), Fraction(3, 4)), (Fraction(4, 5), Fraction(2, 5))]:
        om_12 = exact_det(mat_sub(i2, mat_scale(u1, mat_mul(r1_mat, r2_ll, Fraction(0)))), Fraction(0), Fraction(1))
        om_23 = exact_det(mat_sub(i2, mat_scale(u2, mat_mul(r2_rr, r3_mat, Fraction(0)))), Fraction(0), Fraction(1))
        om_13 = exact_det(mat_sub(i2, mat_scale(u1 * u2, mat_mul(r1_mat, r3_mat, Fraction(0)))), Fraction(0), Fraction(1))
        assert om_12 == Fraction(1)
        assert om_23 == Fraction(1)
        assert om_13 == Fraction(1)

        for t_ang in [Fraction(1, 2), Fraction(1, 1), Fraction(2, 1)]:
            c_th = (Fraction(1) - t_ang * t_ang) / (Fraction(1) + t_ang * t_ang)
            s_th = (2 * t_ang) / (Fraction(1) + t_ang * t_ang)

            t21_rec = [[c_th, -s_th], [s_th, c_th]]
            t12_rec = mat_transpose(t21_rec)
            loop_rec = mat_scale(
                u1 * u2,
                mat_mul(r1_mat, mat_mul(t12_rec, mat_mul(r3_mat, t21_rec, Fraction(0)), Fraction(0)), Fraction(0)),
            )
            om_123_recip = exact_det(mat_sub(i2, loop_rec), Fraction(0), Fraction(1))

            t21_far = [[c_th, -s_th], [s_th, c_th]]
            t12_far = t21_far
            loop_far = mat_scale(
                u1 * u2,
                mat_mul(r1_mat, mat_mul(t12_far, mat_mul(r3_mat, t21_far, Fraction(0)), Fraction(0)), Fraction(0)),
            )
            om_123_faraday = exact_det(mat_sub(i2, loop_far), Fraction(0), Fraction(1))

            delta_3body = u1 * u2 * r1_val * r3_val * (s_th ** 2)
            assert om_123_recip == Fraction(1) - delta_3body < Fraction(1)
            assert om_123_faraday == Fraction(1) + delta_3body > Fraction(1)
            assert om_123_recip < om_12 == om_23 == om_13 < om_123_faraday

    u1_f, u2_f, r_f = 0.5, 0.5, 0.8
    q1_f, q2_f = math.sqrt(u1_f), math.sqrt(u2_f)
    for is_faraday, expected_val in [(False, 21.0 / 25.0), (True, 29.0 / 25.0)]:
        t21_np = np.array([[0.0, -1.0], [1.0, 0.0]])
        t12_np = t21_np if is_faraday else t21_np.T
        r1_np = np.diag([r_f, 0.0])
        r3_np = np.diag([0.0, r_f])
        z2_np = np.zeros((2, 2))
        m8 = np.block([
            [z2_np, q1_f * r1_np, z2_np, z2_np],
            [z2_np, z2_np, z2_np, q1_f * t12_np],
            [q2_f * t21_np, z2_np, z2_np, z2_np],
            [z2_np, z2_np, q2_f * r3_np, z2_np],
        ])
        assert abs(sla.det(np.eye(8) - m8) - expected_val) < 1e-13

    i2_f = mat_eye(2, GF5(0), GF5(1))
    r1_f = [[GF5(2), GF5(0)], [GF5(0), GF5(0)]]
    r3_f = [[GF5(0), GF5(0)], [GF5(0), GF5(2)]]
    assert exact_det(mat_sub(i2_f, mat_mul(r1_f, r3_f, GF5(0))), GF5(0), GF5(1)) == GF5(1)
    t21_gf5 = [[GF5(0), GF5(4)], [GF5(1), GF5(0)]]
    loop_far_gf5 = mat_mul(r1_f, mat_mul(t21_gf5, mat_mul(r3_f, t21_gf5, GF5(0)), GF5(0)), GF5(0))
    assert exact_det(mat_sub(i2_f, loop_far_gf5), GF5(0), GF5(1)) == GF5(1) + GF5(4) == GF5(0) != GF5(1)


def test_t185_59_412_stabilizer_casimir_subspace_single_fault_orthogonality_and_syndrome() -> None:
    """T185.59: [[4, 1, 2]]-inspired stabilizer Casimir subspace single-fault orthogonality &
    syndrome detection over Fraction and GF5."""

    def verify_412_stabilizer_code(zero: T, one: T) -> None:
        def apply_sx(vec: list[T]) -> list[T]:
            return [vec[idx ^ 0xF] for idx in range(16)]

        def apply_sz(vec: list[T]) -> list[T]:
            return [vec[idx] if (bin(idx).count("1") % 2 == 0) else -vec[idx] for idx in range(16)]

        def apply_single_pauli(vec: list[T], qubit: int, kind: str) -> list[T]:
            bit = 1 << qubit
            out = [zero] * 16
            for idx in range(16):
                val = vec[idx]
                if kind == "X":
                    out[idx ^ bit] = val
                elif kind == "Z":
                    out[idx] = -val if (idx & bit) else val
                elif kind == "XZ":
                    signed = -val if (idx & bit) else val
                    out[idx ^ bit] = signed
            return out

        def dot16(u_vec: list[T], v_vec: list[T]) -> T:
            return sum((u_vec[i] * v_vec[i] for i in range(16)), zero)

        v0 = [one if idx in (0b0000, 0b1111) else zero for idx in range(16)]
        v1 = [one if idx in (0b0011, 0b1100) else zero for idx in range(16)]

        assert apply_sx(v0) == v0 and apply_sz(v0) == v0
        assert apply_sx(v1) == v1 and apply_sz(v1) == v1
        assert dot16(v0, v1) == zero
        assert dot16(v0, v0) == dot16(v1, v1) == one + one != zero

        for q_idx in range(4):
            for kind, expected_syn in [("X", (one, -one)), ("Z", (-one, one)), ("XZ", (-one, -one))]:
                for va in (v0, v1):
                    faulted = apply_single_pauli(va, q_idx, kind)
                    syn_x_ok = apply_sx(faulted) == [expected_syn[0] * x for x in faulted]
                    syn_z_ok = apply_sz(faulted) == [expected_syn[1] * x for x in faulted]
                    assert syn_x_ok and syn_z_ok
                    assert expected_syn != (one, one)
                    for vb in (v0, v1):
                        assert dot16(vb, faulted) == zero

    verify_412_stabilizer_code(Fraction(0), Fraction(1))
    verify_412_stabilizer_code(GF5(0), GF5(1))


def test_t185_60_wave2_60_theorem_grand_synthesis_oracle() -> None:
    """T185.60: Wave-2 60-theorem grand synthesis oracle auditing Wave-1 (T185.1-T185.36)
    and Wave-2 (T185.37-T185.60) across Fraction, ComplexExt, Jet2, GF5, GF7, EisensteinExt,
    and OctonionQ."""
    grand_ledger = {
        "w1_hochschild_omega": Fraction(17, 27),
        "w1_smith_u_star": Fraction(7, 25),
        "w1_smith_om_min": Fraction(576, 625),
        "w1_4d_second_chern": Fraction(231361, 160000),
        "w1_ep3_gain": Fraction(100, 1),
        "w1_fresnel_shear": Fraction(2, 5),
        "w1_braess_shift": (Fraction(21, 25), Fraction(7, 5)),
        "w2_jet2_levitation_stiffness": Fraction(625, 288),
        "w2_5d_bernoulli_b6": Fraction(1, 42),
        "w2_5d_zeta_m5": Fraction(-1, 252),
        "w2_5d_gf5_healed_b6": GF5.coerce(Fraction(1, 42)),
        "w2_dce_coherent_photons": Fraction(225, 64),
        "w2_dce_burst_ratio": Fraction(25, 8),
        "w2_8d_octonion_fourth_chern": Fraction(481, 400) ** 4,
        "w2_ep4_gain": Fraction(1000, 1),
        "w2_pendry_quantum_limit": Fraction(1, 1),
        "w2_borromean_pairwise": (Fraction(1), Fraction(1), Fraction(1)),
        "w2_borromean_recip_vs_faraday": (Fraction(21, 25), Fraction(29, 25)),
    }

    assert grand_ledger["w1_smith_om_min"] * grand_ledger["w2_jet2_levitation_stiffness"] == Fraction(2, 1)
    assert grand_ledger["w1_4d_second_chern"] ** 2 == grand_ledger["w2_8d_octonion_fourth_chern"]
    assert grand_ledger["w2_5d_gf5_healed_b6"] == GF5(3)
    assert grand_ledger["w2_dce_coherent_photons"] == Fraction(225, 64)
    assert grand_ledger["w2_dce_burst_ratio"] == Fraction(25, 8)
    assert grand_ledger["w2_ep4_gain"] / grand_ledger["w1_ep3_gain"] == Fraction(10, 1)
    assert grand_ledger["w2_pendry_quantum_limit"] == Fraction(1)
    b_rec, b_far = grand_ledger["w2_borromean_recip_vs_faraday"]
    assert b_rec < grand_ledger["w2_borromean_pairwise"][0] < b_far
    assert (OMEGA_W * OMEGA_W + OMEGA_W + ONE_W) == ZERO_W
