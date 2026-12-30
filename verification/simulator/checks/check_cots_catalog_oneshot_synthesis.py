"""
FieldLean Module 186 (`v2.0.11`) — 50-Theorem Multi-Field Python Algebraic & MNA Circuit Oracle
`simulator/checks/check_cots_catalog_oneshot_synthesis.py` (`Theorems T186.1–T186.50`)

Zero-flakiness 50-theorem pytest verification suite auditing all 10 sections (`Parts A–J`,
`Theorems T186.1–T186.50`) of `Module 186` (Categorical COTS-Stock One-Shot Circuit Synthesis
& Zero-Iteration Compiler) across:
  1. Exact rational field `Q` (`fractions.Fraction`) + exact arbitrary-field Gaussian elimination,
  2. Exact Gaussian rational extension `ComplexExt(Fraction)` (`Q(i)`, matching Lean `ComplexExt F`),
  3. Exact second-order Weil jet ring `WeilJet2(T)` (`K[eps]/(eps^3)`, matching Lean `cotsJet_Jet2 K`),
  4. Exact 5-element finite prime field `GF5` (`F_5`, matching Lean `GF5`),
  5. Exact Tropical `(min, +)` BOM cost semiring (`TropicalCost`, matching Lean `cotsCost_Tropical F`),
  6. Floating-point `numpy` / `scipy.linalg` complex & real Modified Nodal Analysis (MNA) cross-checks.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Generic, Sequence, TypeVar

import numpy as np
import scipy.linalg as sla


# ==============================================================================
# 1. Exact Algebraic Kernels: ComplexExt(Fraction), GF5, WeilJet2(T), TropicalCost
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
                raise ZeroDivisionError("Characteristic-5 denominator pole in GF5")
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

    def __rtruediv__(self, other: int | "GF5") -> "GF5":
        return GF5.coerce(other) * self.inv()


T = TypeVar("T", Fraction, ComplexExt, GF5)


@dataclass(frozen=True)
class WeilJet2(Generic[T]):
    """Exact second-order Weil jet ring K[eps]/(eps^3) matching Lean `cotsJet_Jet2 K`."""

    val: T
    d1: T
    d2: T

    @staticmethod
    def zero(z: T) -> "WeilJet2[T]":
        return WeilJet2(z, z, z)

    @staticmethod
    def one(z: T, o: T) -> "WeilJet2[T]":
        return WeilJet2(o, z, z)

    @staticmethod
    def const(c: T, z: T) -> "WeilJet2[T]":
        return WeilJet2(c, z, z)

    @staticmethod
    def var(c: T, z: T, o: T) -> "WeilJet2[T]":
        return WeilJet2(c, o, z)

    def __add__(self, other: "WeilJet2[T]") -> "WeilJet2[T]":
        return WeilJet2(self.val + other.val, self.d1 + other.d1, self.d2 + other.d2)

    def __sub__(self, other: "WeilJet2[T]") -> "WeilJet2[T]":
        return WeilJet2(self.val - other.val, self.d1 - other.d1, self.d2 - other.d2)

    def __neg__(self) -> "WeilJet2[T]":
        return WeilJet2(-self.val, -self.d1, -self.d2)

    def __mul__(self, other: "WeilJet2[T]") -> "WeilJet2[T]":
        return WeilJet2(
            self.val * other.val,
            self.val * other.d1 + self.d1 * other.val,
            (self.val * other.d2 + self.d1 * other.d1) + self.d2 * other.val,
        )

    def sq(self) -> "WeilJet2[T]":
        return self * self

    def inv(self, one: T) -> "WeilJet2[T]":
        a0_sq = self.val * self.val
        a0_cube = a0_sq * self.val
        return WeilJet2(
            one / self.val,
            (-self.d1) / a0_sq,
            (self.d1 * self.d1 - self.val * self.d2) / a0_cube,
        )

    def div(self, other: "WeilJet2[T]", one: T) -> "WeilJet2[T]":
        return self * other.inv(one)


@dataclass(frozen=True)
class TropicalCost:
    """Exact Tropical `(min, +)` BOM cost semiring matching Lean `cotsCost_Tropical F`."""

    value: Fraction | None  # None represents InfCost (+infinity)

    @staticmethod
    def inf_cost() -> "TropicalCost":
        return TropicalCost(None)

    @staticmethod
    def fin_cost(c: int | Fraction) -> "TropicalCost":
        return TropicalCost(Fraction(c))

    @property
    def is_inf(self) -> bool:
        return self.value is None

    def trop_min(self, other: "TropicalCost") -> "TropicalCost":
        """Tropical addition `a (+) b = min(a, b)` matching `cotsCost_tropMin`."""
        if self.value is None:
            return other
        if other.value is None:
            return self
        return TropicalCost(self.value if self.value <= other.value else other.value)

    def trop_add(self, other: "TropicalCost") -> "TropicalCost":
        """Tropical multiplication `a (*) b = a + b` matching `cotsCost_tropAdd`."""
        if self.value is None or other.value is None:
            return TropicalCost(None)
        return TropicalCost(self.value + other.value)


# ==============================================================================
# 2. Shared Exact Linear-Algebra, Redheffer, ABCD & Cauer Synthesis Helpers
# ==============================================================================


def exact_solve(mat: Sequence[Sequence[T]], rhs: Sequence[T], zero: T) -> list[T]:
    """Exact Gauss-Jordan linear system solver A x = b over Fraction, ComplexExt, or GF5."""
    n = len(mat)
    aug = [list(mat[r]) + [rhs[r]] for r in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != zero:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix in exact_solve")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        piv_val = aug[col][col]
        for c in range(col, n + 1):
            aug[col][c] = aug[col][c] / piv_val
        for r in range(n):
            if r != col and aug[r][col] != zero:
                factor = aug[r][col]
                for c in range(col, n + 1):
                    aug[r][c] = aug[r][c] - factor * aug[col][c]
    return [aug[r][n] for r in range(n)]


@dataclass(frozen=True)
class Scatter2Port(Generic[T]):
    """2-port scattering matrix matching Lean `cotsCat_Scattering2Port K`."""

    s11: T
    s12: T
    s21: T
    s22: T

    @staticmethod
    def identity(zero: T, one: T) -> "Scatter2Port[T]":
        return Scatter2Port(zero, one, one, zero)

    def is_image_matched(self, zero: T) -> bool:
        return self.s11 == zero and self.s22 == zero


def redheffer_denom(s1: Scatter2Port[T], s2: Scatter2Port[T], one: T) -> T:
    return one - s1.s22 * s2.s11


def redheffer_star(s1: Scatter2Port[T], s2: Scatter2Port[T], one: T) -> Scatter2Port[T]:
    d = redheffer_denom(s1, s2, one)
    return Scatter2Port(
        s11=s1.s11 + (s1.s12 * s2.s11 * s1.s21) / d,
        s12=(s1.s12 * s2.s12) / d,
        s21=(s2.s21 * s1.s21) / d,
        s22=s2.s22 + (s2.s21 * s1.s22 * s2.s12) / d,
    )


def cascade_scattering_n(
    stages: Sequence[Scatter2Port[T]], zero: T, one: T
) -> Scatter2Port[T]:
    acc = Scatter2Port.identity(zero, one)
    for st in stages:
        acc = redheffer_star(acc, st, one)
    return acc


@dataclass(frozen=True)
class ABCD2x2(Generic[T]):
    """2x2 ABCD transmission chain matrix matching Lean `cotsZob_ABCD2x2 K`."""

    a: T
    b: T
    c: T
    d_mat: T

    @staticmethod
    def identity(zero: T, one: T) -> "ABCD2x2[T]":
        return ABCD2x2(one, zero, zero, one)

    def mul(self, other: "ABCD2x2[T]") -> "ABCD2x2[T]":
        return ABCD2x2(
            a=self.a * other.a + self.b * other.c,
            b=self.a * other.b + self.b * other.d_mat,
            c=self.c * other.a + self.d_mat * other.c,
            d_mat=self.c * other.b + self.d_mat * other.d_mat,
        )

    def transfer(self, r_s: T, r_l: T) -> T:
        return r_l / ((self.a * r_l + self.b) + r_s * (self.c * r_l + self.d_mat))

    def input_impedance(self, r_l: T) -> T:
        return (self.a * r_l + self.b) / (self.c * r_l + self.d_mat)


def euclidean_cf_coeffs(p: int, q: int) -> list[int]:
    """Positive continued-fraction coefficients for p/q >= 1 (with all a_i >= 1)."""
    assert p > 0 and q > 0
    coeffs: list[int] = []
    while q != 0:
        a, r = divmod(p, q)
        coeffs.append(a)
        p, q = q, r
    return coeffs


def cauer_ladder_aux(r_stock: Fraction, is_ser: bool, coeffs: Sequence[int]) -> Fraction:
    """Exact mirror of Lean `cotsCauer_cauerLadderAux`."""
    if not coeffs:
        return Fraction(0)
    a = coeffs[0]
    tail = coeffs[1:]
    if not tail:
        return Fraction(a) * r_stock if is_ser else r_stock / Fraction(a)
    if is_ser:
        z_sub = cauer_ladder_aux(r_stock, False, tail)
        return Fraction(a) * r_stock + z_sub
    z_sub = cauer_ladder_aux(r_stock, True, tail)
    return (r_stock * z_sub) / (r_stock + Fraction(a) * z_sub)


def cauer_rat_pair(coeffs: Sequence[int]) -> tuple[int, int]:
    """Exact mirror of Lean `cotsCauer_cauerRatPair`."""
    if not coeffs:
        return (0, 1)
    a = coeffs[0]
    tail = coeffs[1:]
    if not tail:
        return (a, 1)
    p1, q1 = cauer_rat_pair(tail)
    return (a * p1 + q1, p1)


# ==============================================================================
# PART A (`T186.1–T186.5`): CATEGORICAL STOCK EMBEDDING & ZERO-LOADING GLUING
# ==============================================================================


def test_t186_01_cots_stock_catalog_monoidal_embedding_functor() -> None:
    """T186.1: COTS stock catalog E-functoriality, faithfulness, isomorphism lifting,
    parallel monoidal part/BOM additivity, and series/shunt stock composition."""

    @dataclass(frozen=True)
    class StockCatalog:
        vals: tuple[Fraction, ...]
        costs: tuple[int, ...]

    @dataclass(frozen=True)
    class StockExpr:
        kind: str  # 'wire', 'series', 'shunt', 'cascade', 'tensor'
        ports: tuple[int, int]
        arg1: object = None
        arg2: object = None

    def part_count(e: StockExpr) -> int:
        if e.kind == "wire":
            return 0
        if e.kind in ("series", "shunt"):
            return 1
        return part_count(e.arg1) + part_count(e.arg2)  # type: ignore[arg-type]

    def bom_cost(cat: StockCatalog, e: StockExpr) -> int:
        if e.kind == "wire":
            return 0
        if e.kind in ("series", "shunt"):
            return cat.costs[int(e.arg1)]  # type: ignore[arg-type]
        return bom_cost(cat, e.arg1) + bom_cost(cat, e.arg2)  # type: ignore[arg-type]

    def realize_1port_abcd(cat: StockCatalog, e: StockExpr) -> ABCD2x2[Fraction]:
        """Exact 1->1 open-port realization matching `cotsCat_realizeStockPort`."""
        assert e.ports == (1, 1)
        if e.kind == "wire":
            return ABCD2x2.identity(Fraction(0), Fraction(1))
        if e.kind == "series":
            z = cat.vals[int(e.arg1)]  # type: ignore[arg-type]
            return ABCD2x2(Fraction(1), z, Fraction(0), Fraction(1))
        if e.kind == "shunt":
            z = cat.vals[int(e.arg1)]  # type: ignore[arg-type]
            return ABCD2x2(Fraction(1), Fraction(0), Fraction(1) / z, Fraction(1))
        assert e.kind == "cascade"
        return realize_1port_abcd(cat, e.arg1).mul(realize_1port_abcd(cat, e.arg2))  # type: ignore[arg-type]

    cat_unit = StockCatalog(
        vals=(Fraction(100), Fraction(300), Fraction(600), Fraction(-100)),
        costs=(1, 1, 1, 1),
    )
    w1 = StockExpr("wire", (1, 1), 1)
    s0 = StockExpr("series", (1, 1), 0)
    s1 = StockExpr("series", (1, 1), 1)
    s_neg0 = StockExpr("series", (1, 1), 3)
    p1 = StockExpr("shunt", (1, 1), 1)
    p2 = StockExpr("shunt", (1, 1), 2)

    # 1. Identity & sequential cascade functoriality
    assert realize_1port_abcd(cat_unit, w1) == ABCD2x2.identity(Fraction(0), Fraction(1))
    e_casc = StockExpr("cascade", (1, 1), s0, p1)
    assert realize_1port_abcd(cat_unit, e_casc) == (
        realize_1port_abcd(cat_unit, s0).mul(realize_1port_abcd(cat_unit, p1))
    )
    assert realize_1port_abcd(cat_unit, StockExpr("cascade", (1, 1), w1, e_casc)) == (
        realize_1port_abcd(cat_unit, e_casc)
    )

    # 2. EIso preservation: (+100 ohm series) o (-100 ohm active series) == wire(1)
    iso_fwd_bwd = StockExpr("cascade", (1, 1), s0, s_neg0)
    iso_bwd_fwd = StockExpr("cascade", (1, 1), s_neg0, s0)
    assert realize_1port_abcd(cat_unit, iso_fwd_bwd) == realize_1port_abcd(cat_unit, w1)
    assert realize_1port_abcd(cat_unit, iso_bwd_fwd) == realize_1port_abcd(cat_unit, w1)

    # 3. Series stock addition & shunt stock parallel product-over-sum
    ser_01 = StockExpr("cascade", (1, 1), s0, s1)
    assert part_count(ser_01) == 2
    assert realize_1port_abcd(cat_unit, ser_01) == ABCD2x2(
        Fraction(1), Fraction(100) + Fraction(300), Fraction(0), Fraction(1)
    )
    shunt_12 = StockExpr("cascade", (1, 1), p1, p2)
    z_par_12 = (Fraction(300) * Fraction(600)) / (Fraction(300) + Fraction(600))
    assert z_par_12 == Fraction(200)
    assert realize_1port_abcd(cat_unit, shunt_12) == ABCD2x2(
        Fraction(1), Fraction(0), Fraction(1) / z_par_12, Fraction(1)
    )

    # 4. Parallel monoidal tensor part-count & unit-BOM equality + block MNA verification
    par_bus = StockExpr("tensor", (2, 2), ser_01, shunt_12)
    assert part_count(par_bus) == part_count(ser_01) + part_count(shunt_12) == 4
    assert bom_cost(cat_unit, par_bus) == part_count(par_bus) == 4

    # GF5 discrete field series/shunt check
    z_i_gf5, z_j_gf5 = GF5(2), GF5(4)  # 2 + 4 = 1 != 0 in GF5
    m_shunt_gf5 = ABCD2x2(GF5(1), GF5(0), GF5(1) / z_i_gf5, GF5(1)).mul(
        ABCD2x2(GF5(1), GF5(0), GF5(1) / z_j_gf5, GF5(1))
    )
    z_par_gf5 = (z_i_gf5 * z_j_gf5) / (z_i_gf5 + z_j_gf5)
    assert m_shunt_gf5 == ABCD2x2(GF5(1), GF5(0), GF5(1) / z_par_gf5, GF5(1))


def test_t186_02_matched_scattering_redheffer_zero_backaction_monoid_hom() -> None:
    """T186.2: Image-matched Redheffer 2-port zero-back-action monoid homomorphism
    across 5 heterogeneous stages in Fraction, ComplexExt(Fraction), and GF5."""
    # 1. 5-stage cascade in Fraction
    stages_q = [
        Scatter2Port(Fraction(0), Fraction(1, 2), Fraction(2, 3), Fraction(0)),
        Scatter2Port(Fraction(0), Fraction(3, 5), Fraction(5, 7), Fraction(0)),
        Scatter2Port(Fraction(0), Fraction(7, 11), Fraction(3, 4), Fraction(0)),
        Scatter2Port(Fraction(0), Fraction(4, 9), Fraction(7, 8), Fraction(0)),
        Scatter2Port(Fraction(0), Fraction(9, 13), Fraction(4, 5), Fraction(0)),
    ]
    for k in range(len(stages_q) - 1):
        assert redheffer_denom(stages_q[k], stages_q[k + 1], Fraction(1)) == Fraction(1)

    total_q = cascade_scattering_n(stages_q, Fraction(0), Fraction(1))
    assert total_q.is_image_matched(Fraction(0))
    prod_s21_q = Fraction(1)
    prod_s12_q = Fraction(1)
    for st in stages_q:
        prod_s21_q *= st.s21
        prod_s12_q *= st.s12
    assert total_q.s21 == prod_s21_q == Fraction(1, 4)
    assert total_q.s12 == prod_s12_q == Fraction(42, 715)

    # Monoid identity & associativity
    id_q = Scatter2Port.identity(Fraction(0), Fraction(1))
    assert redheffer_star(id_q, stages_q[0], Fraction(1)) == stages_q[0]
    assert redheffer_star(stages_q[0], id_q, Fraction(1)) == stages_q[0]
    lhs_assoc = redheffer_star(
        redheffer_star(stages_q[0], stages_q[1], Fraction(1)), stages_q[2], Fraction(1)
    )
    rhs_assoc = redheffer_star(
        stages_q[0], redheffer_star(stages_q[1], stages_q[2], Fraction(1)), Fraction(1)
    )
    assert lhs_assoc == rhs_assoc

    # 2. 5-stage chiral/complex cascade in ComplexExt(Fraction)
    stages_c = [
        Scatter2Port(ZERO_C, ComplexExt(Fraction(3, 5), Fraction(4, 5)), ComplexExt(Fraction(1, 2), Fraction(1, 3)), ZERO_C),
        Scatter2Port(ZERO_C, ComplexExt(Fraction(1, 2), Fraction(-1, 2)), ComplexExt(Fraction(2, 5), Fraction(1, 5)), ZERO_C),
        Scatter2Port(ZERO_C, ComplexExt(Fraction(4, 5), Fraction(-3, 5)), ComplexExt(Fraction(3, 4), Fraction(-1, 4)), ZERO_C),
        Scatter2Port(ZERO_C, ComplexExt(Fraction(2, 3), Fraction(1, 3)), ComplexExt(Fraction(5, 13), Fraction(12, 13)), ZERO_C),
        Scatter2Port(ZERO_C, ComplexExt(Fraction(1, 1), Fraction(0, 1)), ComplexExt(Fraction(7, 25), Fraction(-24, 25)), ZERO_C),
    ]
    total_c = cascade_scattering_n(stages_c, ZERO_C, ONE_C)
    assert total_c.is_image_matched(ZERO_C)
    prod_s21_c = ONE_C
    prod_s12_c = ONE_C
    for stc in stages_c:
        prod_s21_c = prod_s21_c * stc.s21
        prod_s12_c = prod_s12_c * stc.s12
    assert total_c.s21 == prod_s21_c
    assert total_c.s12 == prod_s12_c

    # 3. 5-stage cascade in GF5
    stages_g = [
        Scatter2Port(GF5(0), GF5(2), GF5(3), GF5(0)),
        Scatter2Port(GF5(0), GF5(4), GF5(2), GF5(0)),
        Scatter2Port(GF5(0), GF5(3), GF5(4), GF5(0)),
        Scatter2Port(GF5(0), GF5(1), GF5(3), GF5(0)),
        Scatter2Port(GF5(0), GF5(2), GF5(2), GF5(0)),
    ]
    total_g = cascade_scattering_n(stages_g, GF5(0), GF5(1))
    assert total_g.is_image_matched(GF5(0))
    assert total_g.s21 == GF5(3) * GF5(2) * GF5(4) * GF5(3) * GF5(2) == GF5(4)
    assert total_g.s12 == GF5(2) * GF5(4) * GF5(3) * GF5(1) * GF5(2) == GF5(3)


def test_t186_03_zobel_bridged_t_constant_resistance_oneshot_attenuator_and_filter() -> None:
    """T186.3: Zobel Bridged-T nodal determinant factorization, constant input impedance
    Z_in == R0, zero right-arm current iRight == 0, V_out/V_in == R0/(R0+Z1), and N-stage MNA."""

    def bridged_t_nodal_denom(r0: T, z1: T, z2: T, two: T, three: T) -> T:
        return r0 * r0 + two * (r0 * z1) + two * (r0 * z2) + three * (z1 * z2)

    # 1. Single-stage exact Fraction & ComplexExt + GF5 checks
    r0_q = Fraction(50)
    for z1_q in [Fraction(25), Fraction(50), Fraction(100), Fraction(150)]:
        z2_q = (r0_q * r0_q) / z1_q
        assert bridged_t_nodal_denom(r0_q, z1_q, z2_q, Fraction(2), Fraction(3)) == (
            Fraction(2) * (r0_q + z1_q) * (r0_q + z2_q)
        )

    # GF5 Bridged-T check: R0 = 2, Z1 = 3 -> R0^2 = 4, Z2 = 4 / 3 = 4 * 2 = 3 -> Z1*Z2 = 9 = 4
    r0_g, z1_g, z2_g = GF5(2), GF5(3), GF5(3)
    assert z1_g * z2_g == r0_g * r0_g == GF5(4)
    assert bridged_t_nodal_denom(r0_g, z1_g, z2_g, GF5(2), GF5(3)) == (
        GF5(2) * (r0_g + z1_g) * (r0_g + z2_g)
    )

    # 2. Full 3-stage complex reactive Bridged-T MNA cross-check (Exact ComplexExt & scipy.linalg)
    r0_c = ComplexExt(Fraction(50), Fraction(0))
    z1_stages = [
        ComplexExt(Fraction(25), Fraction(40)),
        ComplexExt(Fraction(75), Fraction(-30)),
        ComplexExt(Fraction(50), Fraction(100)),
    ]
    z2_stages = [(r0_c * r0_c) / z1 for z1 in z1_stages]

    # Build 7-node MNA system for 3 cascaded Bridged-T cells driven by v0 = 1 V:
    # Nodes: 0 (input, fixed v0=1), 1 (mid_0), 2 (out_0=in_1), 3 (mid_1), 4 (out_1=in_2), 5 (mid_2), 6 (out_2)
    # Unknowns: v1..v6 (6 complex nodal potentials)
    y_mat = np.zeros((6, 6), dtype=np.complex128)
    rhs_vec = np.zeros(6, dtype=np.complex128)

    def stamp_admittance(n_a: int, n_b: int, y_val: complex) -> None:
        if n_a > 0:
            y_mat[n_a - 1, n_a - 1] += y_val
            if n_b > 0:
                y_mat[n_a - 1, n_b - 1] -= y_val
            elif n_b == 0:
                rhs_vec[n_a - 1] += y_val * 1.0  # v0 = 1.0
        if n_b > 0:
            y_mat[n_b - 1, n_b - 1] += y_val
            if n_a > 0:
                y_mat[n_b - 1, n_a - 1] -= y_val
            elif n_a == 0:
                rhs_vec[n_b - 1] += y_val * 1.0

    y_r0 = 1.0 / r0_c.to_complex()
    for k in range(3):
        n_in = 2 * k
        n_mid = 2 * k + 1
        n_out = 2 * k + 2
        stamp_admittance(n_in, n_mid, y_r0)  # Left R0 arm
        stamp_admittance(n_mid, n_out, y_r0)  # Right R0 arm
        stamp_admittance(n_in, n_out, 1.0 / z1_stages[k].to_complex())  # Bridge Z1
        stamp_admittance(n_mid, -1, 1.0 / z2_stages[k].to_complex())  # Shunt Z2 to GND (-1)
    stamp_admittance(6, -1, y_r0)  # Final R0 load termination at node 6

    v_sol = sla.solve(y_mat, rhs_vec)
    v_nodes = [1.0 + 0.0j] + list(v_sol)

    # Check microscopic Bridged-T theorems on every single stage k = 0, 1, 2!
    expected_gain_c = ONE_C
    for k in range(3):
        v_in_k = v_nodes[2 * k]
        v_mid_k = v_nodes[2 * k + 1]
        v_out_k = v_nodes[2 * k + 2]
        i_right_k = (v_mid_k - v_out_k) * y_r0
        i_in_k = (v_in_k - v_mid_k) * y_r0 + (v_in_k - v_out_k) / z1_stages[k].to_complex()
        z_in_k = v_in_k / i_in_k
        stage_h = r0_c / (r0_c + z1_stages[k])
        expected_gain_c = expected_gain_c * stage_h

        assert abs(i_right_k) < 1e-13
        assert abs(v_mid_k - v_out_k) < 1e-13
        assert abs(z_in_k - 50.0) < 1e-12
        assert abs((v_out_k / v_in_k) - stage_h.to_complex()) < 1e-13

    assert abs(v_nodes[6] - expected_gain_c.to_complex()) < 1e-13


def test_t186_04_symmetric_lattice_bartlett_constant_impedance_allpass_synthesis() -> None:
    """T186.4: Symmetric Lattice (X-Bridge) constant input impedance Z_in == R0,
    transfer (R0 - Za)/(R0 + Za), and unit-magnitude all-pass normSq == 1 across 15 reactances."""
    r0 = Fraction(50)
    reactances = [
        Fraction(0),
        Fraction(5),
        Fraction(12),
        Fraction(25),
        Fraction(37, 3),
        Fraction(50),
        Fraction(75),
        Fraction(120),
        Fraction(250),
        Fraction(-10),
        Fraction(-33, 2),
        Fraction(-50),
        Fraction(-80),
        Fraction(-175),
        Fraction(777, 11),
    ]
    r0_c = ComplexExt.coerce(r0)

    for x_val in reactances:
        za = I_C * ComplexExt.coerce(x_val)
        assert r0_c + za != ZERO_C
        h_allpass = (r0_c - za) / (r0_c + za)
        assert h_allpass.norm_sq() == Fraction(1, 1)

        if x_val != 0:
            zb = (r0_c * r0_c) / za
            assert za * zb == r0_c * r0_c

            # Solve balanced 4-terminal MNA (v1p = +0.5 V, v1m = -0.5 V; center-tapped load R0/2 + R0/2)
            # non-singular at EVERY reactance X including common-mode resonance X = +-R0 (ya + yb = 0)!
            ya = 1.0 / za.to_complex()
            yb = 1.0 / zb.to_complex()
            y0 = 1.0 / float(r0)
            m_bal = np.array(
                [[ya + yb + 2.0 * y0, 0.0], [0.0, ya + yb + 2.0 * y0]],
                dtype=np.complex128,
            )
            b_bal = np.array([0.5 * (ya - yb), -0.5 * (ya - yb)], dtype=np.complex128)
            v2p, v2m = sla.solve(m_bal, b_bal)
            i_top = (0.5 - v2p) * ya
            i_bot = (-0.5 - v2m) * ya
            i_cross1 = (0.5 - v2m) * yb
            i_cross2 = (-0.5 - v2p) * yb
            i_in = i_top + i_cross1
            i_load = (v2p - v2m) * y0
            assert abs((i_bot + i_cross2) - (-i_in)) < 1e-13
            assert abs((i_top + i_cross2) - i_load) < 1e-13
            z_in = 1.0 / i_in
            v_diff_out = v2p - v2m
            assert abs(z_in - float(r0)) < 1e-12
            assert abs(v_diff_out - h_allpass.to_complex()) < 1e-13
            assert abs(abs(v_diff_out) - 1.0) < 1e-13

            # Also cross-check ungrounded asymmetric-excitation floating MNA whenever X != +-R0
            if abs(x_val) != r0:
                m_flt = np.array(
                    [[ya + yb + y0, -y0], [-y0, ya + yb + y0]], dtype=np.complex128
                )
                v2p_f, v2m_f = sla.solve(
                    m_flt, np.array([ya, yb], dtype=np.complex128)
                )
                i_in_f = (1.0 - v2p_f) * ya + (1.0 - v2m_f) * yb
                assert abs((1.0 / i_in_f) - float(r0)) < 1e-12
                assert abs((v2p_f - v2m_f) - h_allpass.to_complex()) < 1e-13

    # GF5 Lattice algebraic check: R0 = 2, Za = 1 -> Zb = 4; R0 + Za = 3 != 0
    r0_g, za_g, zb_g = GF5(2), GF5(1), GF5(4)
    assert za_g * zb_g == r0_g * r0_g
    h_g = (r0_g - za_g) / (r0_g + za_g)
    assert h_g == GF5(1) / GF5(3) == GF5(2)


def test_t186_05_loading_error_naive_cascade_vs_zobel_zero_perturbation_dichotomy() -> None:
    """T186.5: Naive resistive divider loading error (R1 * R2^2)/((R1+R2)*(R1*R2+R1*Rload+R2*Rload)) > 0
    vs. Zobel Bridged-T zero inter-stage loading shift (0 identically)."""
    test_cases = [
        (Fraction(1000), Fraction(1000), Fraction(2000)),
        (Fraction(470), Fraction(1500), Fraction(1000)),
        (Fraction(2200), Fraction(3300), Fraction(500)),
        (Fraction(100), Fraction(900), Fraction(10000)),
    ]
    for r1, r2, r_load in test_cases:
        g_ideal = r2 / (r1 + r2)
        g_loaded = (r2 * r_load) / (r1 * r2 + r1 * r_load + r2 * r_load)
        expected_drop = (r1 * r2 * r2) / (
            (r1 + r2) * (r1 * r2 + r1 * r_load + r2 * r_load)
        )
        assert g_ideal - g_loaded == expected_drop
        assert expected_drop > Fraction(0)
        assert g_loaded < g_ideal

        # Direct KCL solve for loaded divider: (vOut - vIn)/R1 + vOut/R2 + vOut/Rload = 0
        v_in = Fraction(12)
        v_out_kcl = exact_solve(
            [[Fraction(1) / r1 + Fraction(1) / r2 + Fraction(1) / r_load]],
            [v_in / r1],
            Fraction(0),
        )[0]
        assert v_out_kcl == g_loaded * v_in

    # Zobel Bridged-T contrast: loading with any R0-input downstream stage gives 0 perturbation
    r0 = Fraction(50)
    z1 = Fraction(75)
    z2 = (r0 * r0) / z1  # 100/3
    # Nodal equations at vMid (node 1) and vOut (node 2) with vIn = 10:
    # (vMid - vIn)/R0 + vMid/Z2 + (vMid - vOut)/R0 = 0
    # (vOut - vMid)/R0 + (vOut - vIn)/Z1 + vOut/R0 = 0
    v_in = Fraction(10)
    a_bt = [
        [Fraction(2) / r0 + Fraction(1) / z2, -Fraction(1) / r0],
        [-Fraction(1) / r0, Fraction(2) / r0 + Fraction(1) / z1],
    ]
    b_bt = [v_in / r0, v_in / z1]
    v_mid, v_out = exact_solve(a_bt, b_bt, Fraction(0))
    assert v_mid == v_out
    assert v_out / v_in - r0 / (r0 + z1) == Fraction(0)


# ==============================================================================
# PART B (`T186.6–T186.10`): EUCLIDEAN CAUER UNIT-STOCK SYNTHESIS
# ==============================================================================


def test_t186_06_cauer_continued_fraction_unit_stock_step_and_exact_rational_synthesis() -> None:
    """T186.6: Euclidean Cauer single-SKU continued-fraction synthesis across 20 rational
    targets (including 8/5, 13/8, 21/13, 37/23, 34/21, 55/34) with zero quantization error."""
    r_stock = Fraction(1000)  # Single 1 kOhm stock SKU

    rational_targets = [
        Fraction(8, 5),
        Fraction(13, 8),
        Fraction(21, 13),
        Fraction(37, 23),
        Fraction(34, 21),
        Fraction(55, 34),
        Fraction(1, 1),
        Fraction(3, 2),
        Fraction(5, 3),
        Fraction(7, 4),
        Fraction(11, 7),
        Fraction(17, 12),
        Fraction(19, 11),
        Fraction(29, 17),
        Fraction(41, 29),
        Fraction(47, 18),
        Fraction(5, 8),
        Fraction(8, 13),
        Fraction(13, 21),
        Fraction(23, 37),
    ]
    assert len(rational_targets) == 20

    for target in rational_targets:
        if target >= Fraction(1):
            coeffs = euclidean_cf_coeffs(target.numerator, target.denominator)
            assert all(a >= 1 for a in coeffs)
            p_pair, q_pair = cauer_rat_pair(coeffs)
            assert Fraction(p_pair, q_pair) == target

            z_ser = cauer_ladder_aux(r_stock, True, coeffs)
            z_dual = cauer_ladder_aux(r_stock, False, coeffs)
            assert z_ser == target * r_stock
            assert z_dual == (Fraction(1) / target) * r_stock
            assert (r_stock * r_stock) / z_ser == z_dual
        else:
            # Reciprocal target < 1 synthesized directly by dual parallel-first Cauer ladder
            inv_target = Fraction(1) / target
            coeffs = euclidean_cf_coeffs(inv_target.numerator, inv_target.denominator)
            assert all(a >= 1 for a in coeffs)
            z_dual = cauer_ladder_aux(r_stock, False, coeffs)
            assert z_dual == target * r_stock

    # Explicit Lean T186.6 Fibonacci unit-count certificates
    assert cauer_ladder_aux(r_stock, True, [1, 1, 1, 1, 1]) == Fraction(8, 5) * r_stock
    assert sum([1, 1, 1, 1, 1]) == 5
    assert cauer_ladder_aux(r_stock, True, [1, 1, 1, 1, 1, 1]) == Fraction(13, 8) * r_stock
    assert sum([1, 1, 1, 1, 1, 1]) == 6
    assert cauer_ladder_aux(r_stock, True, [1] * 8) == Fraction(34, 21) * r_stock
    assert cauer_ladder_aux(r_stock, True, [1] * 9) == Fraction(55, 34) * r_stock

    # Cross-check 37/23 = [1; 1, 1, 1, 1, 4] via grounded 4-node MNA ladder
    cf_37_23 = euclidean_cf_coeffs(37, 23)
    assert cf_37_23 == [1, 1, 1, 1, 1, 4]
    assert sum(cf_37_23) == 9
    assert cauer_ladder_aux(r_stock, True, cf_37_23) == Fraction(37, 23) * r_stock

    g0 = 1.0 / float(r_stock)
    y_cauer = np.zeros((4, 4), dtype=np.float64)

    def add_g(u: int, v: int, g_val: float) -> None:
        y_cauer[u, u] += g_val
        if v >= 0:
            y_cauer[v, v] += g_val
            y_cauer[u, v] -= g_val
            y_cauer[v, u] -= g_val

    add_g(0, 1, g0 / 1.0)      # a0 = 1 series R_stock
    add_g(1, -1, 1.0 * g0)     # a1 = 1 parallel R_stock to GND
    add_g(1, 2, g0 / 1.0)      # a2 = 1 series R_stock
    add_g(2, -1, 1.0 * g0)     # a3 = 1 parallel R_stock to GND
    add_g(2, 3, g0 / 1.0)      # a4 = 1 series R_stock
    add_g(3, -1, 4.0 * g0)     # a5 = 4 parallel R_stock to GND

    v_cauer = sla.solve(y_cauer, np.array([1.0, 0.0, 0.0, 0.0]))
    assert abs(v_cauer[0] - float(Fraction(37, 23) * r_stock)) < 1e-11


def test_t186_07_stern_brocot_mediant_monotonicity_and_determinant_unimodularity() -> None:
    """T186.7: Stern-Brocot mediant strict bracketing a/b < (a+c)/(b+d) < c/d,
    determinant invariance, width decomposition, and unimodular tree search."""
    bracket_pairs = [
        (Fraction(1), Fraction(1), Fraction(2), Fraction(1)),
        (Fraction(3), Fraction(2), Fraction(8), Fraction(5)),
        (Fraction(7), Fraction(11), Fraction(5), Fraction(7)),
        (Fraction(0), Fraction(1), Fraction(1), Fraction(1)),
    ]
    for a, b, c, d in bracket_pairs:
        assert b > 0 and d > 0 and a * d < b * c
        det = b * c - a * d
        med = (a + c) / (b + d)
        assert a / b < med < c / d
        assert b * (a + c) - a * (b + d) == det
        assert (b + d) * c - (a + c) * d == det
        assert med - a / b == det / (b * (b + d))
        assert c / d - med == det / ((b + d) * d)

    # Full unimodular Stern-Brocot binary search to target 37/23 starting from 1/1..2/1
    a_n, b_n = 1, 1  # 1/1
    c_n, d_n = 2, 1  # 2/1
    target = Fraction(37, 23)
    while True:
        assert b_n * c_n - a_n * d_n == 1
        m_num, m_den = a_n + c_n, b_n + d_n
        med_q = Fraction(m_num, m_den)
        assert Fraction(a_n, b_n) < med_q < Fraction(c_n, d_n)
        if med_q == target:
            assert m_num == 37 and m_den == 23
            break
        if target < med_q:
            c_n, d_n = m_num, m_den
        else:
            a_n, b_n = m_num, m_den


def test_t186_08_three_part_vernier_stock_cell_closed_form_synthesis_and_sensitivity_shielding() -> None:
    """T186.8: 3-part Vernier cell Ra + (Rb || Rc), squared leverage shielding (Rb/(Rb+Rc))^2,
    and 10:1 cell 10% Rc error -> 1/1100 linearized & 1/1199 exact (< 0.1%) shift."""

    def vernier_cell(ra: Fraction, rb: Fraction, rc: Fraction) -> Fraction:
        return ra + (rb * rc) / (rb + rc)

    ra, rb, rc, delta = Fraction(900), Fraction(100), Fraction(900), Fraction(1, 10)
    z_nom = vernier_cell(ra, rb, rc)
    assert z_nom == (ra * rb + ra * rc + rb * rc) / (rb + rc) == Fraction(990)
    assert Fraction(0) < ra < z_nom < ra + rb

    # Exact finite perturbation & squared leverage factorization
    z_pert = vernier_cell(ra, rb, rc * (Fraction(1) + delta))
    diff = z_pert - z_nom
    assert diff == (rb * rb * rc * delta) / (
        (rb + rc) * (rb + rc * (Fraction(1) + delta))
    )
    leverage_sq = (rb / (rb + rc)) ** 2
    assert leverage_sq == Fraction(1, 100)
    assert diff == leverage_sq * ((rc * (rb + rc)) / (rb + rc * (Fraction(1) + delta))) * delta

    # Linearized vs. exact relative shift certificates: 9/9900 == 1/1100 and 1/1199
    lin_rel_shift = (leverage_sq * (rc * delta)) / z_nom
    exact_rel_shift = diff / z_nom
    assert lin_rel_shift == Fraction(9, 9900) == Fraction(1, 1100)
    assert exact_rel_shift == Fraction(1, 1199)
    assert Fraction(1, 1199) < Fraction(1, 1100) < Fraction(1, 1000)


def test_t186_09_capacitor_inductor_dual_unit_stock_cauer_isomorphism() -> None:
    """T186.9: Capacitor-inductor dual unit-stock Cauer isomorphism preserving resonant
    frequency omega0^2 = 1/(L_stock * C_stock) while scaling L_eq/C_eq by (p/q)^2."""

    def z_ind(omega: Fraction, l_val: Fraction) -> ComplexExt:
        return I_C * ComplexExt.coerce(omega * l_val)

    def z_cap(omega: Fraction, c_val: Fraction) -> ComplexExt:
        return ONE_C / (I_C * ComplexExt.coerce(omega * c_val))

    def z_par(z1: ComplexExt, z2: ComplexExt) -> ComplexExt:
        return (z1 * z2) / (z1 + z2)

    l_stock = Fraction(1, 4)   # 0.25 H
    c_stock = Fraction(1, 9)   # 1/9 F -> L_stock * C_stock = 1/36 -> omega_0 = 6 rad/s
    omega_res = Fraction(6, 1)
    assert omega_res * omega_res == Fraction(1) / (l_stock * c_stock)

    for p, q in [(8, 5), (13, 8), (21, 13), (37, 23)]:
        pq = Fraction(p, q)
        qp = Fraction(q, p)
        l_eq = pq * l_stock
        c_eq = qp * c_stock

        for omega in [Fraction(2), Fraction(6), Fraction(15)]:
            assert z_ind(omega, l_eq) == ComplexExt.coerce(pq) * z_ind(omega, l_stock)
            assert z_cap(omega, pq * c_stock) == ComplexExt.coerce(qp) * z_cap(omega, c_stock)

            # Series/parallel homomorphisms
            l1, l2 = Fraction(2, 5), Fraction(3, 7)
            assert z_ind(omega, l1) + z_ind(omega, l2) == z_ind(omega, l1 + l2)
            assert z_par(z_ind(omega, l1), z_ind(omega, l2)) == z_ind(
                omega, (l1 * l2) / (l1 + l2)
            )
            c1, c2 = Fraction(1, 5), Fraction(2, 7)
            assert z_par(z_cap(omega, c1), z_cap(omega, c2)) == z_cap(omega, c1 + c2)
            assert z_cap(omega, c1) + z_cap(omega, c2) == z_cap(
                omega, (c1 * c2) / (c1 + c2)
            )

        # Invariant LC product, resonant tank zero, and (p/q)^2 characteristic ratio scaling
        assert l_eq * c_eq == l_stock * c_stock
        assert Fraction(1) / (l_eq * c_eq) == omega_res * omega_res
        assert z_ind(omega_res, l_eq) + z_cap(omega_res, c_eq) == ZERO_C
        assert (l_eq / c_eq) == (pq * pq) * (l_stock / c_stock)


def test_t186_10_r2r_ladder_single_ratio_stock_dac_exact_binary_superposition() -> None:
    """T186.10: N-bit R-2R single-SKU ladder (3N+1 unit resistors) constant Thevenin
    resistance R_th == R_stock, binary superposition, GF5 check, and full nodal MNA."""
    r_stock = Fraction(10000)

    # 1. Recursive R_th(N) == R_stock for N = 0..8
    r_th = r_stock
    for _ in range(8):
        r_left = r_th + r_stock
        r_bit = r_stock + r_stock
        r_th = (r_left * r_bit) / (r_left + r_bit)
        assert r_th == r_stock

    # 2. Full (2N + 1)-node MNA verification of 3N + 1 single-SKU unit-resistor R-2R ladder (N = 6)
    n_bits = 6
    v_ref = Fraction(5)
    bits = [1, 0, 1, 1, 0, 1]  # b0..b5 -> (1 + 0 + 4 + 8 + 0 + 32)/64 = 45/64
    u_vals = [Fraction(b) * v_ref for b in bits]

    # Recursive Thevenin voltage vs closed-form binary superposition
    v_th_rec = Fraction(0)
    for k in range(n_bits):
        v_th_rec = (v_th_rec + u_vals[k]) / Fraction(2)
    v_th_sum = sum(
        (u_vals[k] / Fraction(2 ** (n_bits - k)) for k in range(n_bits)), Fraction(0)
    )
    assert v_th_rec == v_th_sum == Fraction(45, 64) * v_ref

    # Solve coupled nodal KCL system with non-zero external load current I_load = 1/5000 A
    # Nodes: V_node[0..N] (N+1 ladder spine nodes) and V_bmid[0..N-1] (N bit-leg midpoints)
    # Total unknowns = 2*N + 1 = 13, built ONLY from single unit resistor R_stock!
    num_vars = 2 * n_bits + 1
    g_mna = np.zeros((num_vars, num_vars), dtype=np.float64)
    rhs_mna = np.zeros(num_vars, dtype=np.float64)
    g_u = 1.0 / float(r_stock)

    def stamp_r(idx_a: int, idx_b: int) -> None:
        g_mna[idx_a, idx_a] += g_u
        if idx_b >= 0:
            g_mna[idx_b, idx_b] += g_u
            g_mna[idx_a, idx_b] -= g_u
            g_mna[idx_b, idx_a] -= g_u

    # Termination R_stock from V_node[0] to GND (-1)
    stamp_r(0, -1)
    for k in range(n_bits):
        # Series rung R_stock between V_node[k] and V_node[k + 1]
        stamp_r(k, k + 1)
        bmid_idx = (n_bits + 1) + k
        # Upper bit leg R_stock between V_bmid[k] and V_node[k + 1]
        stamp_r(bmid_idx, k + 1)
        # Lower bit leg R_stock from voltage source u_vals[k] into V_bmid[k]
        g_mna[bmid_idx, bmid_idx] += g_u
        rhs_mna[bmid_idx] += g_u * float(u_vals[k])

    i_load = Fraction(1, 5000)
    rhs_mna[n_bits] -= float(i_load)  # Extract I_out(N) = I_load from output node N
    v_mna = sla.solve(g_mna, rhs_mna)
    expected_v_out = v_th_sum - r_stock * i_load
    assert abs(v_mna[n_bits] - float(expected_v_out)) < 1e-11

    # 3. Exhaustive 16-code 4-bit DAC check + GF5 R-2R check
    for code in range(16):
        b0, b1, b2, b3 = (code >> 0) & 1, (code >> 1) & 1, (code >> 2) & 1, (code >> 3) & 1
        u4 = [Fraction(b0) * v_ref, Fraction(b1) * v_ref, Fraction(b2) * v_ref, Fraction(b3) * v_ref]
        v4 = sum((u4[k] / Fraction(2 ** (4 - k)) for k in range(4)), Fraction(0))
        assert v4 == (Fraction(b0 + 2 * b1 + 4 * b2 + 8 * b3, 16)) * v_ref

    # GF5 R-2R invariance (2 != 0 in GF5)
    r_g = GF5(3)
    r_left_g = r_g + r_g
    r_bit_g = r_g + r_g
    assert (r_left_g * r_bit_g) / (r_left_g + r_bit_g) == r_g


# ==============================================================================
# PART C (`T186.11–T186.15`): PARASITIC PRE-ABSORPTION & KELVIN INVARIANCE
# ==============================================================================


def test_t186_11_lossy_lc_esr_preabsorption_all_frequency_exact_zobel_tank() -> None:
    """T186.11: All-frequency lossy-LC ESR/DCR pre-absorption (ZL * ZC)/(ZL + ZC) == R0
    across 15 frequencies in ComplexExt(Fraction) + complex MNA cross-check."""
    r0 = Fraction(50)
    c_val = Fraction(1, 1000)  # 1 mF -> L = R0^2 * C = 2.5 H
    l_val = r0 * r0 * c_val
    r_l = Fraction(7, 2)       # 3.5 Ohm inductor DCR
    r_c = Fraction(6, 5)       # 1.2 Ohm capacitor ESR

    r_pad_l = r0 - r_l
    r_pad_c = r0 - r_c
    assert r_pad_l >= Fraction(0) and r_pad_c >= Fraction(0)

    omegas = [
        Fraction(1, 10),
        Fraction(1, 2),
        Fraction(1),
        Fraction(3, 2),
        Fraction(5),
        Fraction(10),
        Fraction(20),  # Near tank resonance omega_0 = 1/sqrt(2.5e-3) = 20 rad/s!
        Fraction(25),
        Fraction(50),
        Fraction(100),
        Fraction(250),
        Fraction(1000),
        Fraction(5000),
        Fraction(-20),
        Fraction(73, 7),
    ]
    assert len(omegas) == 15

    r0_c = ComplexExt.coerce(r0)
    for w in omegas:
        z_l = ComplexExt.coerce(r_l + r_pad_l) + I_C * ComplexExt.coerce(w * l_val)
        z_c = ComplexExt.coerce(r_c + r_pad_c) - I_C * ComplexExt.coerce(
            Fraction(1) / (w * c_val)
        )
        assert z_l + z_c != ZERO_C
        assert z_l * z_c == r0_c * (z_l + z_c)
        z_in = (z_l * z_c) / (z_l + z_c)
        assert z_in == r0_c
        assert z_in.re == r0 and z_in.im == Fraction(0)

        # 3-node complex MNA cross-check (node 0: input port I=1A; node 1: between RpadL+rL and j*w*L;
        # node 2: between RpadC+rC and -j/(w*C))
        g_rl = 1.0 / float(r_l + r_pad_l)
        g_xl = 1.0 / (1j * float(w * l_val))
        g_rc = 1.0 / float(r_c + r_pad_c)
        g_xc = 1.0 / (-1j / float(w * c_val))
        y_tank = np.array(
            [
                [g_rl + g_rc, -g_rl, -g_rc],
                [-g_rl, g_rl + g_xl, 0.0],
                [-g_rc, 0.0, g_rc + g_xc],
            ],
            dtype=np.complex128,
        )
        v_tank = sla.solve(y_tank, np.array([1.0 + 0.0j, 0.0j, 0.0j]))
        assert abs(v_tank[0].real - 50.0) < 1e-11
        assert abs(v_tank[0].imag) < 1e-11


def test_t186_12_darlington_uniform_dissipation_prewarped_pole_shift_compensation() -> None:
    """T186.12: Darlington uniform-dissipation ladder H_lossy(s) == H_ideal(s + d),
    Z_in_lossy(s) == Z_in_ideal(s + d), and pre-warped Hurwitz pole cancellation."""
    d_loss = ComplexExt(Fraction(1, 5), Fraction(0))  # Uniform dissipation d = 0.2

    # 4-stage ladder: (series L1, shunt C2, const 2-port transformer, series L3)
    l1, c2, l3 = ComplexExt.coerce(2), ComplexExt.coerce(Fraction(3, 4)), ComplexExt.coerce(Fraction(5, 2))
    r1, g2, r3 = d_loss * l1, d_loss * c2, d_loss * l3
    m_const = ABCD2x2(ComplexExt.coerce(2), ZERO_C, ZERO_C, ComplexExt.coerce(Fraction(1, 2)))

    def ladder_lossy(s: ComplexExt) -> ABCD2x2[ComplexExt]:
        st1 = ABCD2x2(ONE_C, s * l1 + r1, ZERO_C, ONE_C)
        st2 = ABCD2x2(ONE_C, ZERO_C, s * c2 + g2, ONE_C)
        st4 = ABCD2x2(ONE_C, s * l3 + r3, ZERO_C, ONE_C)
        return st1.mul(st2).mul(m_const).mul(st4)

    def ladder_ideal(s: ComplexExt) -> ABCD2x2[ComplexExt]:
        st1 = ABCD2x2(ONE_C, s * l1, ZERO_C, ONE_C)
        st2 = ABCD2x2(ONE_C, ZERO_C, s * c2, ONE_C)
        st4 = ABCD2x2(ONE_C, s * l3, ZERO_C, ONE_C)
        return st1.mul(st2).mul(m_const).mul(st4)

    r_s = ComplexExt.coerce(1)
    r_l = ComplexExt.coerce(2)

    s_points = [
        ComplexExt(Fraction(0), Fraction(1)),
        ComplexExt(Fraction(0), Fraction(5, 2)),
        ComplexExt(Fraction(-1, 10), Fraction(3)),
        ComplexExt(Fraction(1, 2), Fraction(-7, 4)),
    ]
    for s_val in s_points:
        m_lossy = ladder_lossy(s_val)
        m_ideal_shift = ladder_ideal(s_val + d_loss)
        assert m_lossy == m_ideal_shift
        assert m_lossy.transfer(r_s, r_l) == m_ideal_shift.transfer(r_s, r_l)
        assert m_lossy.input_impedance(r_l) == m_ideal_shift.input_impedance(r_l)

        # Pre-warped frequency s_proto = s_target - d
        s_proto = s_val - d_loss
        assert ladder_lossy(s_proto).transfer(r_s, r_l) == ladder_ideal(s_val).transfer(
            r_s, r_l
        )

    # Multi-pole Hurwitz pre-warping p_proto,m = p_m - d cancels uniform Q-loss identically
    target_poles = [
        ComplexExt(Fraction(1, 2), Fraction(1)),
        ComplexExt(Fraction(1, 2), Fraction(-1)),
        ComplexExt(Fraction(1), Fraction(0)),
    ]
    proto_poles = [p - d_loss for p in target_poles]
    gain = ComplexExt.coerce(5)

    def rational_pole_transfer(poles: Sequence[ComplexExt], s: ComplexExt) -> ComplexExt:
        denom = ONE_C
        for p in poles:
            denom = denom * (s + p)
        return gain / denom

    for s_target in s_points:
        assert rational_pole_transfer(proto_poles, s_target + d_loss) == (
            rational_pole_transfer(target_poles, s_target)
        )


def test_t186_13_compensated_attenuator_probe_rc_time_constant_all_frequency_flatness() -> None:
    """T186.13: 10:1 compensated oscilloscope probe R1*C1 == R2*C2 all-frequency flatness
    (zero phase shift, zero amplitude droop) vs. uncompensated high-frequency droop."""
    r1 = Fraction(9_000_000)          # 9 MOhm probe tip
    r2 = Fraction(1_000_000)          # 1 MOhm scope input
    c2 = Fraction(18, 1_000_000_000)  # 18 nF scaled rational witness (exact scale-free)
    c1 = (r2 * c2) / r1               # 2 nF exact compensation cap

    assert c1 > Fraction(0)
    assert r1 * c1 == r2 * c2
    dc_gain = r2 / (r1 + r2)
    assert dc_gain == Fraction(1, 10)

    def parallel_rc_z(r: Fraction, c: Fraction, omega: Fraction) -> ComplexExt:
        y = ComplexExt.coerce(Fraction(1) / r) + I_C * ComplexExt.coerce(omega * c)
        return ONE_C / y

    for omega in [Fraction(0), Fraction(1), Fraction(10), Fraction(100), Fraction(2500), Fraction(100_000)]:
        z1 = parallel_rc_z(r1, c1, omega)
        z2 = parallel_rc_z(r2, c2, omega)
        assert z1 + z2 != ZERO_C
        h_comp = z2 / (z1 + z2)
        assert h_comp == ComplexExt.coerce(dc_gain)
        assert h_comp.re == dc_gain and h_comp.im == Fraction(0)
        assert h_comp.norm_sq() == dc_gain * dc_gain

        if omega != 0:
            z1_naive = parallel_rc_z(r1, Fraction(0), omega)
            h_naive = z2 / (z1_naive + z2)
            assert h_naive.im != Fraction(0)
            assert h_naive.norm_sq() < dc_gain * dc_gain


def test_t186_14_kelvin_four_wire_sense_annihilates_arbitrary_lead_and_contact_resistance() -> None:
    """T186.14: 4-wire Kelvin sense on 6-node graph annihilates arbitrary unknown lead/contact
    resistances + closed-form one-shot pre-compensation R_stock_comp for finite sense R_in."""
    r_ref = Fraction(1, 10)   # 100 mOhm current-sense shunt
    i_load = Fraction(25, 1)  # 25 A load current

    # Sweep wildly asymmetric unknown lead/contact resistances (exceeding R_ref itself!)
    lead_profiles = [
        (Fraction(3, 10), Fraction(2, 5), Fraction(1, 2), Fraction(7, 10)),
        (Fraction(5), Fraction(11, 3), Fraction(13, 4), Fraction(9, 2)),
        (Fraction(1, 100), Fraction(99, 100), Fraction(4), Fraction(0)),
    ]

    for r_fhi, r_flo, r_shi, r_slo in lead_profiles:
        # (a) High-Z differential sense (i_sense = 0), grounded at vForceLo = 0:
        v_flo = Fraction(0)
        v_klo = v_flo + r_flo * i_load
        v_khi = v_klo + r_ref * i_load
        v_fhi = v_khi + r_fhi * i_load
        v_shi = v_khi - r_shi * Fraction(0)
        v_slo = v_klo + r_slo * Fraction(0)

        assert v_shi - v_slo == r_ref * i_load
        assert (v_fhi - v_flo) - r_ref * i_load == (r_fhi + r_flo) * i_load > Fraction(0)

        # (b) Finite differential sense input resistance R_in = 100 Ohm (> R_ref) via full 5-node MNA
        r_in = Fraction(100)
        r_stock_comp = (r_ref * (r_in + r_shi + r_slo)) / (r_in - r_ref)
        assert r_stock_comp > Fraction(0)
        r_direct = (r_ref * r_in) / (r_in - r_ref)
        assert (r_direct * r_in) / (r_direct + r_in) == r_ref

        # Solve 5-node MNA (unknowns: vForceHi, vKelvinHi, vKelvinLo, vSenseHi, vSenseLo; vForceLo = 0)
        # Current source I_load injected into vForceHi (idx 0)
        y_k = [[Fraction(0) for _ in range(5)] for _ in range(5)]

        def stamp_q(u: int, v: int, r_branch: Fraction) -> None:
            if r_branch == 0:
                return
            g_b = Fraction(1) / r_branch
            y_k[u][u] += g_b
            if v >= 0:
                y_k[v][v] += g_b
                y_k[u][v] -= g_b
                y_k[v][u] -= g_b

        # Ensure r_slo > 0 for conductance MNA (use 1/5 when 0 in profile)
        r_slo_mna = r_slo if r_slo > 0 else Fraction(1, 5)
        r_comp_mna = (r_ref * (r_in + r_shi + r_slo_mna)) / (r_in - r_ref)
        stamp_q(0, 1, r_fhi)       # Force_Hi -> Kelvin_Hi
        stamp_q(1, 2, r_comp_mna)  # Kelvin_Hi -> Kelvin_Lo (pre-compensated stock shunt!)
        stamp_q(2, -1, r_flo)      # Kelvin_Lo -> Force_Lo (GND)
        stamp_q(1, 3, r_shi)       # Kelvin_Hi -> Sense_Hi
        stamp_q(3, 4, r_in)        # Sense_Hi -> Sense_Lo (finite R_in!)
        stamp_q(4, 2, r_slo_mna)   # Sense_Lo -> Kelvin_Lo

        phi_sol = exact_solve(
            y_k, [i_load, Fraction(0), Fraction(0), Fraction(0), Fraction(0)], Fraction(0)
        )
        v_sense_diff = phi_sol[3] - phi_sol[4]
        assert v_sense_diff == r_ref * i_load


def test_t186_15_symmetric_differential_pair_common_mode_parasitic_and_supply_rejection() -> None:
    """T186.15: Balanced differential pair common-mode ripple/thermal/trace annihilation
    and exact bilinear trace/current mismatch identities."""

    def rail_pot(
        v_sig: Fraction, dv_sup: Fraction, dv_th: Fraction, r_rail: Fraction, i_rail: Fraction
    ) -> Fraction:
        return ((v_sig + dv_sup) + dv_th) - r_rail * i_rail

    # 1. Exact matched common-mode cancellation & pure differential response
    v_sp, v_sm = Fraction(7, 4), Fraction(-7, 4)
    dv_sup, dv_th = Fraction(19, 3), Fraction(-11, 7)
    r_tr, i_cm, i_dm = Fraction(2, 5), Fraction(13, 2), Fraction(3, 8)

    assert rail_pot(Fraction(3), dv_sup, dv_th, r_tr, i_cm) - rail_pot(
        Fraction(3), dv_sup, dv_th, r_tr, i_cm
    ) == Fraction(0)
    assert rail_pot(v_sp, dv_sup, dv_th, r_tr, i_cm + i_dm) - rail_pot(
        v_sm, dv_sup, dv_th, r_tr, i_cm - i_dm
    ) == (v_sp - v_sm) - (Fraction(2) * r_tr) * i_dm

    # 2. Exact bilinear mismatch residual identities
    r_p, r_m = Fraction(43, 100), Fraction(39, 100)
    i_p, i_m = Fraction(27, 4), Fraction(23, 4)
    dv_sup_p, dv_sup_m = Fraction(51, 10), Fraction(49, 10)
    dv_th_p, dv_th_m = Fraction(-3, 20), Fraction(-1, 10)

    drop_diff = r_p * i_p - r_m * i_m
    assert drop_diff == (
        r_m * (i_p - i_m)
        + ((r_p - r_m) * (i_p - i_m)) / Fraction(2)
        + ((r_p - r_m) * (i_p + i_m)) / Fraction(2)
    )
    assert drop_diff == (
        ((r_p + r_m) / Fraction(2)) * (i_p - i_m)
        + (r_p - r_m) * ((i_p + i_m) / Fraction(2))
    )
    assert r_p * i_p + r_m * i_m == (
        ((r_p + r_m) * (i_p + i_m)) / Fraction(2)
        + ((r_p - r_m) * (i_p - i_m)) / Fraction(2)
    )

    vp = rail_pot(v_sp, dv_sup_p, dv_th_p, r_p, i_p)
    vm = rail_pot(v_sm, dv_sup_m, dv_th_m, r_m, i_m)
    assert (vp - vm) - ((v_sp - v_sm) - r_m * (i_p - i_m)) == (
        (dv_sup_p - dv_sup_m)
        + (dv_th_p - dv_th_m)
        - (
            ((r_p - r_m) * (i_p - i_m)) / Fraction(2)
            + ((r_p - r_m) * (i_p + i_m)) / Fraction(2)
        )
    )


# ==============================================================================
# PART D (`T186.16–T186.20`): WEIL 2-JETS & ZERO-SENSITIVITY TOLERANCE SHIELDING
# ==============================================================================


def test_t186_16_weil_2jet_ring_homomorphism_and_stationary_point_zero_first_order_sensitivity() -> None:
    """T186.16: Weil 2-jet ring laws, unit inverse, splitting augmentation homomorphism,
    and matched power transfer jet f(1 + eps) == (1, 0, -1/4) over Fraction, ComplexExt, and GF5."""

    def matched_power_jet(u: WeilJet2[T], z: T, o: T, four: T) -> WeilJet2[T]:
        num = WeilJet2.const(four, z) * u
        den = (WeilJet2.one(z, o) + u).sq()
        return num.div(den, o)

    # 1. Exact Fraction WeilJet2 checks
    a = WeilJet2(Fraction(3, 2), Fraction(-2, 5), Fraction(7, 3))
    b = WeilJet2(Fraction(4, 3), Fraction(5, 2), Fraction(-1, 4))
    c = WeilJet2(Fraction(-5, 7), Fraction(1, 3), Fraction(2, 9))
    z_q, o_q = Fraction(0), Fraction(1)

    assert (a + b) + c == a + (b + c)
    assert a + b == b + a
    assert WeilJet2.zero(z_q) + a == a and a + (-a) == WeilJet2.zero(z_q)
    assert (a * b) * c == a * (b * c)
    assert a * b == b * a
    assert WeilJet2.one(z_q, o_q) * a == a == a * WeilJet2.one(z_q, o_q)
    assert a * (b + c) == a * b + a * c
    assert a * a.inv(o_q) == WeilJet2.one(z_q, o_q)
    assert WeilJet2.const(Fraction(17, 5), z_q).val == Fraction(17, 5)

    # Canonical perturbation u = 1 + eps -> (1, 0, -1/4)
    u_var_q = WeilJet2.var(o_q, z_q, o_q)
    assert matched_power_jet(u_var_q, z_q, o_q, Fraction(4)) == WeilJet2(
        Fraction(1), Fraction(0), Fraction(-1, 4)
    )
    # Arbitrary 2nd-order drift trajectory u = (1, d1, d2) -> (1, 0, -d1^2 / 4)
    for d1, d2 in [(Fraction(3, 7), Fraction(19, 5)), (Fraction(-5, 3), Fraction(-100))]:
        assert matched_power_jet(WeilJet2(o_q, d1, d2), z_q, o_q, Fraction(4)) == WeilJet2(
            Fraction(1), Fraction(0), -(d1 * d1) / Fraction(4)
        )

    # 2. ComplexExt(Fraction) WeilJet2 checks
    u_c = WeilJet2(ONE_C, ComplexExt(Fraction(2, 3), Fraction(-1, 2)), ComplexExt(Fraction(5), Fraction(7)))
    assert u_c * u_c.inv(ONE_C) == WeilJet2.one(ZERO_C, ONE_C)
    assert matched_power_jet(u_c, ZERO_C, ONE_C, ComplexExt.coerce(4)) == WeilJet2(
        ONE_C, ZERO_C, -(u_c.d1 * u_c.d1) / ComplexExt.coerce(4)
    )

    # 3. GF5 WeilJet2 checks: -1/4 in GF5 is -4 = 1!
    z_g, o_g = GF5(0), GF5(1)
    u_g = WeilJet2(GF5(1), GF5(1), GF5(0))
    assert u_g * u_g.inv(o_g) == WeilJet2.one(z_g, o_g)
    assert matched_power_jet(u_g, z_g, o_g, GF5(4)) == WeilJet2(
        GF5(1), GF5(0), -(GF5(1) / GF5(4))
    ) == WeilJet2(GF5(1), GF5(0), GF5(1))


def test_t186_17_finite_tolerance_quadratic_power_shielding_84x_cheap_stock_theorem() -> None:
    """T186.17: Exact finite-tolerance power transfer shielding:
    +-5% -> 1/1681 (84.05x suppression) and +-10% -> 1/441 (44.1x suppression)."""

    def delivered_power(vs: Fraction, rs: Fraction, rl: Fraction) -> Fraction:
        i = vs / (rs + rl)
        return (i * rl) * i

    def max_power(vs: Fraction, rs: Fraction) -> Fraction:
        return (vs * vs) / (Fraction(4) * rs)

    def power_loss_ratio(delta: Fraction) -> Fraction:
        return (delta * delta) / ((Fraction(2) + delta) ** 2)

    vs, rs = Fraction(12), Fraction(50)
    p_max = max_power(vs, rs)
    assert delivered_power(vs, rs, rs) == p_max

    for delta in [Fraction(1, 20), Fraction(-1, 20), Fraction(1, 10), Fraction(-1, 10), Fraction(0), Fraction(1, 3)]:
        rl = rs * (Fraction(1) + delta)
        p_del = delivered_power(vs, rs, rl)
        assert p_del / p_max == (Fraction(4) * (Fraction(1) + delta)) / (
            (Fraction(2) + delta) ** 2
        )
        assert p_del / p_max == Fraction(1) - power_loss_ratio(delta)
        assert p_del <= p_max
        assert (p_del == p_max) == (delta == Fraction(0))

    # Exact +5% (delta = 1/20) and +10% (delta = 1/10) COTS-stock certificates
    loss_5pct = power_loss_ratio(Fraction(1, 20))
    assert 1681 == 84 * 20 + 1
    assert loss_5pct == Fraction(1, 1681) < Fraction(1, 1600)
    assert Fraction(1, 20) / loss_5pct == Fraction(84) + Fraction(1, 20) == Fraction(1681, 20)

    loss_10pct = power_loss_ratio(Fraction(1, 10))
    assert 441 == 44 * 10 + 1
    assert loss_10pct == Fraction(1, 441) < Fraction(23, 10000)
    assert Fraction(1, 10) / loss_10pct == Fraction(44) + Fraction(1, 10) == Fraction(441, 10)


def test_t186_18_homogeneous_ratio_stock_exact_global_thermal_and_lot_drift_invariance() -> None:
    """T186.18: Exact global 0-drift scaling invariance of homogeneous degree-0 stock
    networks across Fraction, ComplexExt, and GF5 + differential TCR mismatch formula."""
    # 1. Arbitrary N-element homogeneous linear ratio over Fraction, ComplexExt, and GF5
    a_q = [Fraction(2), Fraction(-1, 3), Fraction(5, 4), Fraction(7, 2)]
    b_q = [Fraction(1), Fraction(2), Fraction(3), Fraction(4)]
    r_q = [Fraction(100), Fraction(220), Fraction(470), Fraction(1000)]

    def hom_ratio(a: Sequence[T], b: Sequence[T], r: Sequence[T], zero: T) -> T:
        num = zero
        den = zero
        for ai, bi, ri in zip(a, b, r):
            num = num + ai * ri
            den = den + bi * ri
        return num / den

    base_hr = hom_ratio(a_q, b_q, r_q, Fraction(0))
    for alpha in [Fraction(103, 100), Fraction(7, 3), Fraction(-5, 2)]:
        assert hom_ratio(a_q, b_q, [alpha * x for x in r_q], Fraction(0)) == base_hr
        # Divider, op-amp gains, and 4-arm bridge
        r1, r2, r3, r4 = r_q
        assert (alpha * r2) / (alpha * r1 + alpha * r2) == r2 / (r1 + r2)
        assert -((alpha * r2) / (alpha * r1)) == -(r2 / r1)
        assert Fraction(1) + (alpha * r2) / (alpha * r1) == Fraction(1) + r2 / r1
        assert (
            (alpha * r2) / (alpha * r1 + alpha * r2)
            - (alpha * r4) / (alpha * r3 + alpha * r4)
        ) == (r2 / (r1 + r2) - r4 / (r3 + r4))

    # ComplexExt & GF5 invariance
    alpha_c = ComplexExt(Fraction(5, 4), Fraction(-3, 7))
    r1_c, r2_c = ComplexExt(Fraction(100), Fraction(15)), ComplexExt(Fraction(300), Fraction(-40))
    assert (alpha_c * r2_c) / (alpha_c * r1_c + alpha_c * r2_c) == r2_c / (r1_c + r2_c)

    alpha_g = GF5(4)
    r1_g, r2_g = GF5(2), GF5(1)
    assert (alpha_g * r2_g) / (alpha_g * r1_g + alpha_g * r2_g) == r2_g / (r1_g + r2_g)

    # 2. Differential TCR mismatch exact non-asymptotic shift
    r1, r2 = Fraction(1000), Fraction(3000)
    e1, e2 = Fraction(1, 500), Fraction(-3, 1000)
    shifted = (r2 * (Fraction(1) + e2)) / (
        r1 * (Fraction(1) + e1) + r2 * (Fraction(1) + e2)
    )
    nominal = r2 / (r1 + r2)
    assert shifted - nominal == (r1 * r2 * (e2 - e1)) / (
        (r1 + r2) * (r1 * (Fraction(1) + e1) + r2 * (Fraction(1) + e2))
    )
    # Equal TCR e1 == e2 => exact 0 shift
    shifted_eq = (r2 * (Fraction(1) + e1)) / (
        r1 * (Fraction(1) + e1) + r2 * (Fraction(1) + e1)
    )
    assert shifted_eq - nominal == Fraction(0)


def test_t186_19_parallel_ensemble_variance_reduction_and_worst_case_convex_hull_bound() -> None:
    """T186.19: N x N parallel-series stock cell convex-hull enclosure [-d_max, +d_max],
    parallelogram variance bound, and constructive 1/N orthogonal variance compression."""
    g0 = Fraction(1, 100)
    d_max = Fraction(1, 20)  # 5% stock tolerance band
    deltas = [
        Fraction(1, 20),
        Fraction(-3, 100),
        Fraction(1, 50),
        Fraction(-1, 20),
        Fraction(7, 200),
        Fraction(-1, 100),
    ]
    n_cnt = len(deltas)
    mean_d = sum(deltas, Fraction(0)) / Fraction(n_cnt)
    g_cell = sum((g0 * (Fraction(1) + d) for d in deltas), Fraction(0)) / Fraction(n_cnt)

    assert g_cell == g0 * (Fraction(1) + mean_d)
    assert -d_max <= mean_d <= d_max

    # Parallelogram identities
    d1, d2 = Fraction(3, 50), Fraction(-1, 25)
    assert (d1 + d2) ** 2 + (d1 - d2) ** 2 == Fraction(2) * (d1 * d1 + d2 * d2)
    assert ((d1 + d2) / Fraction(2)) ** 2 == (
        (d1 * d1 + d2 * d2) / Fraction(2) - ((d1 - d2) / Fraction(2)) ** 2
    )
    assert ((d1 + d2) / Fraction(2)) ** 2 <= (d1 * d1 + d2 * d2) / Fraction(2)
    assert ((d1 + d2) / Fraction(2)) ** 2 == (
        (d1 * d1 + d2 * d2) / Fraction(4) + (d1 * d2) / Fraction(2)
    )

    # Constructive 1/N orthogonal ensemble variance compression (N = 4 Hadamard-orthogonal profiles in Q^4)
    amp = Fraction(1, 20)
    v_profiles = [
        [amp, amp, amp, amp],
        [amp, -amp, amp, -amp],
        [amp, amp, -amp, -amp],
        [amp, -amp, -amp, amp],
    ]
    v0 = Fraction(4) * amp * amp  # Uniform variance V0 = 1/100
    for j in range(4):
        for k in range(4):
            ip = sum((v_profiles[j][m] * v_profiles[k][m] for m in range(4)), Fraction(0))
            if j == k:
                assert ip == v0
            else:
                assert ip == Fraction(0)

    v_avg = [
        sum((v_profiles[k][m] for k in range(4)), Fraction(0)) / Fraction(4)
        for m in range(4)
    ]
    var_avg = sum((x * x for x in v_avg), Fraction(0))
    assert var_avg == v0 / Fraction(4)


def test_t186_20_self_dual_wheatstone_and_gyrator_resonant_notch_quadratic_null_stability() -> None:
    """T186.20: Self-dual Wheatstone bridge & gyrator-capacitor resonant trap all-order
    tracking null invariance + anti-symmetric mismatch quadratic leakage <= delta^2 / 4."""

    def bridge_diff(z1: Fraction, z2: Fraction, z3: Fraction, z4: Fraction) -> Fraction:
        return z2 / (z1 + z2) - z4 / (z3 + z4)

    def gyrator_ind_x(rg: Fraction, x_c1: Fraction) -> Fraction:
        return -(rg * rg) / x_c1

    # 1. All-order symmetric tracking null invariance (for arbitrarily large finite delta != -1)
    z1, z2, z3, z4 = Fraction(100), Fraction(250), Fraction(300), Fraction(750)
    assert z1 * z4 == z2 * z3
    rg, x_c1 = Fraction(50), Fraction(-25)
    x_c2 = -gyrator_ind_x(rg, x_c1)  # x_c1 < 0 => gyrator_ind_x = +100 => x_c2 = -100

    for delta in [Fraction(-1, 2), Fraction(-1, 10), Fraction(1, 20), Fraction(3, 4), Fraction(5)]:
        s = Fraction(1) + delta
        assert (z1 * s) * (z4 * s) == (z2 * s) * (z3 * s)
        assert bridge_diff(z1 * s, z2 * s, z3 * s, z4 * s) == Fraction(0)
        assert Fraction(100) * s + Fraction(-100) * s == Fraction(0)
        assert gyrator_ind_x(rg * s, x_c1 * s) + x_c2 * s == Fraction(0)

    # 2. Anti-symmetric opposite-sign mismatch (1 + delta vs. 1 - delta) quadratic power leakage
    z0 = Fraction(1000)
    x0 = Fraction(50)
    for delta in [Fraction(1, 100), Fraction(1, 20), Fraction(1, 10), Fraction(-1, 10), Fraction(1, 2)]:
        # Push-pull arm
        v_pp = bridge_diff(z0 * (Fraction(1) - delta), z0 * (Fraction(1) + delta), z0, z0)
        assert v_pp == delta / Fraction(2)
        assert v_pp * v_pp == (delta * delta) / Fraction(4)

        # Diagonal self-dual bridge: first-order shifts cancel, V_null/V_in = delta^2 / (4 - delta^2)!
        v_diag = bridge_diff(z0 * (Fraction(1) + delta), z0, z0, z0 * (Fraction(1) - delta))
        assert v_diag == (delta * delta) / (Fraction(4) - delta * delta)
        assert v_diag * v_diag <= (delta * delta) / Fraction(4)

        # Resonant LC notch trap across 4*X0 line
        x_trap = x0 * (Fraction(1) + delta) + (-x0) * (Fraction(1) - delta)
        p_leak = (x_trap * x_trap) / ((Fraction(4) * x0) ** 2 + x_trap * x_trap)
        assert p_leak == (delta * delta) / (Fraction(4) + delta * delta)
        assert p_leak <= (delta * delta) / Fraction(4)


# ==============================================================================
# PART E (`T186.21–T186.25`): COST MONOIDAL CATEGORY, TROPICAL DP & KRON COMPRESSION
# ==============================================================================


def test_t186_21_cost_graded_open_port_monoidal_functor_and_bellman_optimality() -> None:
    """T186.21: Cost-graded open-port monoidal functoriality, ledger associativity,
    and Bellman Principle of Categorical Cost Optimality for cascade & parallel tensor."""

    @dataclass(frozen=True)
    class CostOpenPort:
        abcd: tuple[ABCD2x2[Fraction], ...]  # Parallel channels representing m -> m port
        bom_cost: Fraction
        part_count: int

        def __post_init__(self) -> None:
            assert self.bom_cost >= Fraction(0)

    def cost_id(n: int) -> CostOpenPort:
        return CostOpenPort(
            tuple(ABCD2x2.identity(Fraction(0), Fraction(1)) for _ in range(n)),
            Fraction(0),
            0,
        )

    def cost_comp(m1: CostOpenPort, m2: CostOpenPort) -> CostOpenPort:
        assert len(m1.abcd) == len(m2.abcd)
        return CostOpenPort(
            tuple(a.mul(b) for a, b in zip(m1.abcd, m2.abcd)),
            m1.bom_cost + m2.bom_cost,
            m1.part_count + m2.part_count,
        )

    def cost_tensor(ma: CostOpenPort, mb: CostOpenPort) -> CostOpenPort:
        return CostOpenPort(
            ma.abcd + mb.abcd,
            ma.bom_cost + mb.bom_cost,
            ma.part_count + mb.part_count,
        )

    # Equivalence class [R1]: 200 Ohm series impedance (3 competing stock realizations)
    r1_target = (ABCD2x2(Fraction(1), Fraction(200), Fraction(0), Fraction(1)),)
    class_r1 = [
        CostOpenPort(r1_target, Fraction(3, 100), 2),   # Optimal: two 100-Ohm bulk parts ($0.03)
        CostOpenPort(r1_target, Fraction(8, 100), 1),   # Custom 200-Ohm precision SKU ($0.08)
        CostOpenPort(r1_target, Fraction(12, 100), 4),  # Four 50-Ohm parts ($0.12)
    ]
    # Equivalence class [R2]: 1/300 S shunt admittance (3 competing stock realizations)
    r2_target = (ABCD2x2(Fraction(1), Fraction(0), Fraction(1, 300), Fraction(1)),)
    class_r2 = [
        CostOpenPort(r2_target, Fraction(4, 100), 2),   # Optimal: two 600-Ohm parallel bulk parts ($0.04)
        CostOpenPort(r2_target, Fraction(9, 100), 1),   # Custom 300-Ohm precision SKU ($0.09)
        CostOpenPort(r2_target, Fraction(15, 100), 3),  # Three 900-Ohm parallel parts ($0.15)
    ]
    r3_target = (ABCD2x2(Fraction(1), Fraction(50), Fraction(0), Fraction(1)),)
    m3 = CostOpenPort(r3_target, Fraction(2, 100), 1)

    m1_opt, m2_opt = class_r1[0], class_r2[0]

    # 1. Associativity, non-negativity, unit laws, and forgetful functoriality
    assert cost_comp(cost_id(1), m1_opt) == m1_opt == cost_comp(m1_opt, cost_id(1))
    assert cost_comp(cost_comp(m1_opt, m2_opt), m3) == cost_comp(
        m1_opt, cost_comp(m2_opt, m3)
    )
    assert cost_tensor(cost_tensor(m1_opt, m2_opt), m3) == cost_tensor(
        m1_opt, cost_tensor(m2_opt, m3)
    )

    # 2. Bellman Principle of Categorical Cost Optimality across all 3 x 3 = 9 factored candidates
    opt_cascade = cost_comp(m1_opt, m2_opt)
    opt_tensor = cost_tensor(m1_opt, m2_opt)
    for m1_cand in class_r1:
        for m2_cand in class_r2:
            cand_cascade = cost_comp(m1_cand, m2_cand)
            cand_tensor = cost_tensor(m1_cand, m2_cand)
            assert cand_cascade.abcd == opt_cascade.abcd
            assert opt_cascade.bom_cost <= cand_cascade.bom_cost
            assert cand_tensor.abcd == opt_tensor.abcd
            assert opt_tensor.bom_cost <= cand_tensor.bom_cost


def test_t186_22_tropical_min_plus_semiring_shortest_path_synthesis_algebra() -> None:
    """T186.22: Tropical (min, +) BOM cost semiring axioms (commutativity, associativity,
    InfCost identity/absorption, FinCost(0) unit, idempotence, left/right distributivity)
    and one-pass multi-stage DAG dynamic programming vs. exhaustive path enumeration."""
    inf_c = TropicalCost.inf_cost()
    zero_c = TropicalCost.fin_cost(0)
    elems = [
        inf_c,
        zero_c,
        TropicalCost.fin_cost(Fraction(3, 100)),
        TropicalCost.fin_cost(Fraction(7, 100)),
        TropicalCost.fin_cost(Fraction(12, 100)),
        TropicalCost.fin_cost(Fraction(1, 4)),
    ]

    for a in elems:
        assert inf_c.trop_min(a) == a == a.trop_min(inf_c)
        assert a.trop_min(a) == a
        assert zero_c.trop_add(a) == a == a.trop_add(zero_c)
        assert inf_c.trop_add(a) == inf_c == a.trop_add(inf_c)
        for b in elems:
            assert a.trop_min(b) == b.trop_min(a)
            assert a.trop_add(b) == b.trop_add(a)
            for c in elems:
                assert a.trop_min(b).trop_min(c) == a.trop_min(b.trop_min(c))
                assert a.trop_add(b).trop_add(c) == a.trop_add(b.trop_add(c))
                # Exact left & right distributivity
                assert a.trop_add(b.trop_min(c)) == a.trop_add(b).trop_min(a.trop_add(c))
                assert a.trop_min(b).trop_add(c) == a.trop_add(c).trop_min(b.trop_add(c))

    # 3-stage stock synthesis DAG shortest-path DP via Tropical matrix multiplication
    stage1 = [
        [TropicalCost.fin_cost(Fraction(4, 100)), TropicalCost.fin_cost(Fraction(9, 100)), inf_c],
    ]  # 1 x 3
    stage2 = [
        [TropicalCost.fin_cost(Fraction(6, 100)), TropicalCost.fin_cost(Fraction(8, 100))],
        [TropicalCost.fin_cost(Fraction(2, 100)), inf_c],
        [TropicalCost.fin_cost(Fraction(1, 100)), TropicalCost.fin_cost(Fraction(1, 100))],
    ]  # 3 x 2
    stage3 = [
        [TropicalCost.fin_cost(Fraction(5, 100))],
        [TropicalCost.fin_cost(Fraction(3, 100))],
    ]  # 2 x 1

    def trop_mat_mul(
        m1: Sequence[Sequence[TropicalCost]], m2: Sequence[Sequence[TropicalCost]]
    ) -> list[list[TropicalCost]]:
        r_cnt, k_cnt, c_cnt = len(m1), len(m2), len(m2[0])
        out: list[list[TropicalCost]] = []
        for i in range(r_cnt):
            row: list[TropicalCost] = []
            for j in range(c_cnt):
                acc = TropicalCost.inf_cost()
                for k in range(k_cnt):
                    acc = acc.trop_min(m1[i][k].trop_add(m2[k][j]))
                row.append(acc)
            out.append(row)
        return out

    dp_opt = trop_mat_mul(trop_mat_mul(stage1, stage2), stage3)[0][0]
    dp_opt_assoc = trop_mat_mul(stage1, trop_mat_mul(stage2, stage3))[0][0]
    # Brute-force over all 3 x 2 = 6 architecture paths
    brute = TropicalCost.inf_cost()
    for i in range(3):
        for j in range(2):
            brute = brute.trop_min(
                stage1[0][i].trop_add(stage2[i][j]).trop_add(stage3[j][0])
            )
    assert dp_opt == dp_opt_assoc == brute == TropicalCost.fin_cost(Fraction(15, 100))


def test_t186_23_kron_clique_to_star_quadratic_to_linear_bom_cost_compression() -> None:
    """T186.23: Kron N-pin Clique-to-Star (N = 4, 6, 10, 20) exact boundary current,
    Dirichlet power, scipy.linalg Schur DtN MNA equivalence, and (N-1)/2 x BOM compression."""
    c_unit = Fraction(2, 100)  # $0.02 per unit COTS resistor

    expected_ratios = {
        4: (6, 4, Fraction(3, 2)),     # 1.5x
        6: (15, 6, Fraction(5, 2)),    # 2.5x
        10: (45, 10, Fraction(9, 2)),  # 4.5x
        20: (190, 20, Fraction(19, 2)),  # 9.5x
    }

    for n_pins, (clq_parts, star_parts, ratio) in expected_ratios.items():
        # Part count & BOM cost compression laws
        assert (n_pins * (n_pins - 1)) // 2 == clq_parts
        assert star_parts == n_pins
        assert star_parts < clq_parts
        assert 2 * n_pins < n_pins * (n_pins - 1)
        clique_cost = Fraction(clq_parts) * c_unit
        star_cost = Fraction(star_parts) * c_unit
        assert star_cost < clique_cost
        assert clique_cost / star_cost == ratio == Fraction(n_pins - 1, 2)

        # Exact rational Star vs. Kron all-pairs Delta-Clique equivalence
        g_pins = [Fraction(k + 2, k + 1) for k in range(n_pins)]
        v_pins = [Fraction((3 * k * k - 5 * k + 7) % 19 - 9, 4) for k in range(n_pins)]
        g_sum = sum(g_pins, Fraction(0))
        assert g_sum != Fraction(0)

        v_hub = sum((g_pins[a] * v_pins[a] for a in range(n_pins)), Fraction(0)) / g_sum
        # 1. Exact interior hub KCL == 0
        hub_kcl = sum((g_pins[a] * (v_pins[a] - v_hub) for a in range(n_pins)), Fraction(0))
        assert hub_kcl == Fraction(0)

        # 2. 100% identical exterior boundary currents
        i_star = [g_pins[a] * (v_pins[a] - v_hub) for a in range(n_pins)]
        i_clique = [
            sum(
                (((g_pins[a] * g_pins[b]) / g_sum) * (v_pins[a] - v_pins[b]) for b in range(n_pins)),
                Fraction(0),
            )
            for a in range(n_pins)
        ]
        assert i_star == i_clique

        # 3. 100% identical exterior Dirichlet power dissipation
        p_star = sum((v_pins[a] * i_star[a] for a in range(n_pins)), Fraction(0))
        p_dirichlet = (Fraction(1) / (Fraction(2) * g_sum)) * sum(
            (
                g_pins[a] * g_pins[b] * ((v_pins[a] - v_pins[b]) ** 2)
                for a in range(n_pins)
                for b in range(n_pins)
            ),
            Fraction(0),
        )
        assert p_star == p_dirichlet

        # 4. scipy.linalg Schur-complement Dirichlet-to-Neumann (DtN) MNA cross-check
        g_f = np.array([float(x) for x in g_pins], dtype=np.float64)
        v_f = np.array([float(x) for x in v_pins], dtype=np.float64)
        y_bb = np.diag(g_f)
        y_bi = -g_f.reshape(n_pins, 1)
        y_ii = np.array([[np.sum(g_f)]], dtype=np.float64)
        dtn_star = y_bb - y_bi @ sla.solve(y_ii, y_bi.T)

        g_ab = np.outer(g_f, g_f) / np.sum(g_f)
        np.fill_diagonal(g_ab, 0.0)
        dtn_clique = np.diag(np.sum(g_ab, axis=1)) - g_ab

        assert np.max(np.abs(dtn_star - dtn_clique)) < 1e-13
        assert np.max(np.abs(dtn_star @ v_f - np.array([float(x) for x in i_star]))) < 1e-12


def test_t186_24_three_terminal_delta_to_wye_closed_form_oneshot_cost_neutral_inversion() -> None:
    """T186.24: Closed-form 3-terminal Delta -> Y inversion, two-pin open-circuit equivalence,
    Y -> Delta exact recovery, and >= 3x total resistance sum (IC silicon area) reduction."""
    delta_triples = [
        (Fraction(300), Fraction(300), Fraction(300)),    # Symmetric -> exact 3x reduction!
        (Fraction(100), Fraction(200), Fraction(300)),    # Asymmetric -> > 3x reduction!
        (Fraction(50), Fraction(470), Fraction(1000)),    # High-skew -> >> 3x reduction!
        (Fraction(75, 2), Fraction(125, 3), Fraction(90)),
    ]

    for r12, r23, r31 in delta_triples:
        s = r12 + r23 + r31
        r1 = (r12 * r31) / s
        r2 = (r12 * r23) / s
        r3 = (r23 * r31) / s

        # (a) Strict positivity
        assert r1 > Fraction(0) and r2 > Fraction(0) and r3 > Fraction(0)

        # (b) Exact two-pin open-circuit driving-point equivalence + Y -> Delta inversion
        assert r1 + r2 == (r12 * (r23 + r31)) / s
        assert r2 + r3 == (r23 * (r12 + r31)) / s
        assert r3 + r1 == (r31 * (r12 + r23)) / s

        prod_sum = r1 * r2 + r2 * r3 + r3 * r1
        assert prod_sum / r3 == r12
        assert prod_sum / r1 == r23
        assert prod_sum / r2 == r31

        # (c) Constructive sum-of-squares >= 3x total resistance sum reduction
        sos = (r12 - r23) ** 2 + (r23 - r31) ** 2 + (r31 - r12) ** 2
        assert sos >= Fraction(0)
        assert Fraction(3) * (r1 + r2 + r3) <= s
        assert r1 + r2 + r3 <= s / Fraction(3)
        if r12 == r23 == r31:
            assert Fraction(3) * (r1 + r2 + r3) == s
        else:
            assert Fraction(3) * (r1 + r2 + r3) < s

        # 3-terminal MNA DtN cross-check (Y 4-node Schur complement vs. Delta 3-node Laplacian)
        g1, g2, g3 = 1.0 / float(r1), 1.0 / float(r2), 1.0 / float(r3)
        g_vec = np.array([g1, g2, g3])
        y_wye_dtn = np.diag(g_vec) - np.outer(g_vec, g_vec) / np.sum(g_vec)

        g12, g23, g31 = 1.0 / float(r12), 1.0 / float(r23), 1.0 / float(r31)
        y_delta = np.array(
            [
                [g12 + g31, -g12, -g31],
                [-g12, g12 + g23, -g23],
                [-g31, -g23, g23 + g31],
            ],
            dtype=np.float64,
        )
        assert np.max(np.abs(y_wye_dtn - y_delta)) < 1e-14


def test_t186_25_bulk_reel_single_sku_volume_discount_vs_multi_sku_cost_crossover() -> None:
    """T186.25: SMT pick-and-place feeder setup + BOM assembly economics crossover:
    single bulk reel SKU (C_feeder + N_unit * c_bulk) vs. M custom precision SKUs."""

    def single_sku_cost(c_feeder: Fraction, n_unit: Fraction, c_bulk: Fraction) -> Fraction:
        return c_feeder + n_unit * c_bulk

    def multi_sku_cost(m_skus: Fraction, c_feeder: Fraction, c_prec: Fraction) -> Fraction:
        return m_skus * c_feeder + m_skus * c_prec

    # Realistic PCB assembly parameters:
    # C_feeder = $2.00 per SMT feeder slot setup, c_bulk = $0.001 (10k reel), c_prec = $0.04 (cut-tape E192)
    c_feeder = Fraction(2, 1)
    c_bulk = Fraction(1, 1000)
    c_prec = Fraction(4, 100)
    m_skus = Fraction(8, 1)

    n_max_threshold = ((m_skus - Fraction(1)) * c_feeder + m_skus * c_prec) / c_bulk
    assert n_max_threshold == Fraction(14320, 1)  # Up to 14,319 unit resistors still cheaper!

    for n_unit in [Fraction(30), Fraction(100), Fraction(320), Fraction(5000), Fraction(14319), Fraction(14320), Fraction(15000)]:
        c_single = single_sku_cost(c_feeder, n_unit, c_bulk)
        c_multi = multi_sku_cost(m_skus, c_feeder, c_prec)

        # 1. Exact net savings decomposition
        assert c_multi - c_single == (
            (m_skus - Fraction(1)) * c_feeder - (n_unit * c_bulk - m_skus * c_prec)
        )

        # 2. Exact bidirectional crossover criteria
        win = c_single < c_multi
        assert win == ((n_unit * c_bulk - m_skus * c_prec) < (m_skus - Fraction(1)) * c_feeder)
        assert win == (n_unit < n_max_threshold)
        assert win == (
            (n_unit * c_bulk - m_skus * c_prec) / (m_skus - Fraction(1)) < c_feeder
        )

        # 3. Unconditional win whenever bulk reel discount dominates (N_unit * c_bulk <= M * c_prec)
        if n_unit * c_bulk <= m_skus * c_prec:
            assert win is True

    # End-to-end Cauer synthesis BOM check: synthesize M = 8 distinct rational targets from 1 bulk SKU
    eight_targets = [
        Fraction(8, 5),
        Fraction(13, 8),
        Fraction(21, 13),
        Fraction(37, 23),
        Fraction(3, 2),
        Fraction(7, 4),
        Fraction(11, 7),
        Fraction(17, 12),
    ]
    total_cauer_units = sum(
        sum(euclidean_cf_coeffs(t.numerator, t.denominator)) for t in eight_targets
    )
    assert total_cauer_units == 48  # 48 bulk resistors total across all 8 synthesized values!
    c_cauer_total = single_sku_cost(c_feeder, Fraction(total_cauer_units), c_bulk)
    c_custom_total = multi_sku_cost(Fraction(len(eight_targets)), c_feeder, c_prec)
    assert c_cauer_total == Fraction(2048, 1000)   # $2.048 total BOM + feeder cost
    assert c_custom_total == Fraction(1632, 100)   # $16.32 total BOM + feeder cost
    assert c_cauer_total < c_custom_total

# ==============================================================================
# PART 2: THEOREMS T186.26 - T186.50 (PARTS F - J)
# ==============================================================================

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Callable, Generic, TypeVar

import numpy as np
import scipy.linalg as sla


_p2_T = TypeVar("_p2_T")


# =============================================================================
# 1. Exact Multi-Field Algebraic Primitives (`_p2_` Namespace)
# =============================================================================


@dataclass(frozen=True)
class _p2_ComplexExt(Generic[_p2_T]):
    """Exact quadratic extension `F[i] / (i^2 + 1)` mirroring Lean `ComplexExt F`."""

    re: _p2_T
    im: _p2_T

    @staticmethod
    def of_real(x: _p2_T, zero: _p2_T) -> "_p2_ComplexExt[_p2_T]":
        return _p2_ComplexExt(x, zero)

    def conj(self) -> "_p2_ComplexExt[_p2_T]":
        return _p2_ComplexExt(self.re, -self.im)  # type: ignore[operator]

    def norm_sq(self) -> _p2_T:
        return self.re * self.re + self.im * self.im  # type: ignore[operator]

    def __add__(self, other: "_p2_ComplexExt[_p2_T]") -> "_p2_ComplexExt[_p2_T]":
        return _p2_ComplexExt(self.re + other.re, self.im + other.im)  # type: ignore[operator]

    def __sub__(self, other: "_p2_ComplexExt[_p2_T]") -> "_p2_ComplexExt[_p2_T]":
        return _p2_ComplexExt(self.re - other.re, self.im - other.im)  # type: ignore[operator]

    def __neg__(self) -> "_p2_ComplexExt[_p2_T]":
        return _p2_ComplexExt(-self.re, -self.im)  # type: ignore[operator]

    def __mul__(self, other: "_p2_ComplexExt[_p2_T]") -> "_p2_ComplexExt[_p2_T]":
        return _p2_ComplexExt(
            self.re * other.re - self.im * other.im,  # type: ignore[operator]
            self.re * other.im + self.im * other.re,  # type: ignore[operator]
        )

    def __truediv__(self, other: "_p2_ComplexExt[_p2_T]") -> "_p2_ComplexExt[_p2_T]":
        ns = other.norm_sq()
        if ns == 0:
            raise ZeroDivisionError("_p2_ComplexExt division by zero")
        num = self * other.conj()
        return _p2_ComplexExt(num.re / ns, num.im / ns)  # type: ignore[operator]


_p2_ZERO_C = _p2_ComplexExt(Fraction(0), Fraction(0))
_p2_ONE_C = _p2_ComplexExt(Fraction(1), Fraction(0))
_p2_I_C = _p2_ComplexExt(Fraction(0), Fraction(1))


def _p2_c_rat(re: int | Fraction, im: int | Fraction = 0) -> _p2_ComplexExt[Fraction]:
    return _p2_ComplexExt(Fraction(re), Fraction(im))


@dataclass(frozen=True)
class _p2_GF5:
    """Exact prime finite field `𝔽₅ = ℤ/5ℤ` mirroring Lean `GF5`."""

    val: int

    def __post_init__(self) -> None:
        object.__setattr__(self, "val", self.val % 5)

    @staticmethod
    def coerce(q: Fraction | int) -> "_p2_GF5":
        if isinstance(q, int):
            return _p2_GF5(q)
        if q.denominator % 5 == 0:
            raise ZeroDivisionError(f"Denominator of {q} divisible by 5 in GF(5)")
        return _p2_GF5(q.numerator) / _p2_GF5(q.denominator)

    def __add__(self, other: "_p2_GF5") -> "_p2_GF5":
        return _p2_GF5(self.val + other.val)

    def __sub__(self, other: "_p2_GF5") -> "_p2_GF5":
        return _p2_GF5(self.val - other.val)

    def __neg__(self) -> "_p2_GF5":
        return _p2_GF5(-self.val)

    def __mul__(self, other: "_p2_GF5") -> "_p2_GF5":
        return _p2_GF5(self.val * other.val)

    def inv(self) -> "_p2_GF5":
        if self.val == 0:
            raise ZeroDivisionError("_p2_GF5 inverse of zero")
        return _p2_GF5(pow(self.val, 3, 5))

    def __truediv__(self, other: "_p2_GF5") -> "_p2_GF5":
        return self * other.inv()

    def __pow__(self, exp: int) -> "_p2_GF5":
        if exp < 0:
            return self.inv() ** (-exp)
        out = _p2_GF5(1)
        base = self
        e = exp
        while e > 0:
            if e & 1:
                out = out * base
            base = base * base
            e >>= 1
        return out


@dataclass(frozen=True)
class _p2_DualNumber(Generic[_p2_T]):
    """Exact dual number `a + b*ε` (`ε² = 0`) for exact algebraic derivative audits."""

    val: _p2_T
    eps: _p2_T

    @staticmethod
    def const(x: _p2_T, zero: _p2_T) -> "_p2_DualNumber[_p2_T]":
        return _p2_DualNumber(x, zero)

    @staticmethod
    def var(x: _p2_T, one: _p2_T) -> "_p2_DualNumber[_p2_T]":
        return _p2_DualNumber(x, one)

    def __add__(self, other: "_p2_DualNumber[_p2_T]") -> "_p2_DualNumber[_p2_T]":
        return _p2_DualNumber(self.val + other.val, self.eps + other.eps)  # type: ignore[operator]

    def __sub__(self, other: "_p2_DualNumber[_p2_T]") -> "_p2_DualNumber[_p2_T]":
        return _p2_DualNumber(self.val - other.val, self.eps - other.eps)  # type: ignore[operator]

    def __neg__(self) -> "_p2_DualNumber[_p2_T]":
        return _p2_DualNumber(-self.val, -self.eps)  # type: ignore[operator]

    def __mul__(self, other: "_p2_DualNumber[_p2_T]") -> "_p2_DualNumber[_p2_T]":
        return _p2_DualNumber(
            self.val * other.val,  # type: ignore[operator]
            self.val * other.eps + self.eps * other.val,  # type: ignore[operator]
        )

    def __truediv__(self, other: "_p2_DualNumber[_p2_T]") -> "_p2_DualNumber[_p2_T]":
        if other.val == 0:
            raise ZeroDivisionError("_p2_DualNumber division by zero")
        denom = other.val * other.val  # type: ignore[operator]
        return _p2_DualNumber(
            self.val / other.val,  # type: ignore[operator]
            (self.eps * other.val - self.val * other.eps) / denom,  # type: ignore[operator]
        )


def _p2_solve_exact_linear(
    mat: list[list[_p2_T]], rhs: list[_p2_T], zero: _p2_T
) -> list[_p2_T]:
    """Exact Gauss-Jordan linear solver over any exact field (`Fraction`, `_p2_ComplexExt`, `_p2_GF5`)."""
    n = len(rhs)
    aug = [list(mat[r]) + [rhs[r]] for r in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != zero:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular linear system in _p2_solve_exact_linear")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        piv_val = aug[col][col]
        for c in range(col, n + 1):
            aug[col][c] = aug[col][c] / piv_val  # type: ignore[operator]
        for r in range(n):
            if r != col and aug[r][col] != zero:
                factor = aug[r][col]
                for c in range(col, n + 1):
                    aug[r][c] = aug[r][c] - factor * aug[col][c]  # type: ignore[operator]
    return [aug[r][n] for r in range(n)]


@dataclass(frozen=True)
class _p2_Scatter2Port(Generic[_p2_T]):
    """Exact 2-port scattering matrix mirroring Lean `Scatter2Port K`."""

    s11: _p2_T
    s12: _p2_T
    s21: _p2_T
    s22: _p2_T


def _p2_scatter_id(zero: _p2_T, one: _p2_T) -> _p2_Scatter2Port[_p2_T]:
    return _p2_Scatter2Port(zero, one, one, zero)


def _p2_redheffer_star(
    a: _p2_Scatter2Port[_p2_T],
    b: _p2_Scatter2Port[_p2_T],
    one: _p2_T,
) -> _p2_Scatter2Port[_p2_T]:
    """Exact Redheffer star product `A ⋆ B` mirroring Lean `redhefferStar`."""
    denom = one - a.s22 * b.s11  # type: ignore[operator]
    if denom == one - one:  # type: ignore[operator]
        raise ZeroDivisionError("Singular Redheffer loop denominator 1 - s22*s11 = 0")
    s11 = a.s11 + (a.s12 * b.s11 * a.s21) / denom  # type: ignore[operator]
    s12 = (a.s12 * b.s12) / denom  # type: ignore[operator]
    s21 = (b.s21 * a.s21) / denom  # type: ignore[operator]
    s22 = b.s22 + (b.s21 * a.s22 * b.s12) / denom  # type: ignore[operator]
    return _p2_Scatter2Port(s11, s12, s21, s22)


@dataclass(frozen=True)
class _p2_PassiveStockTree:
    """Recursive series/parallel passive 1-port COTS stock network tree (`T186.31`)."""

    kind: str  # "leaf", "series", "parallel"
    z_leaf: _p2_ComplexExt[Fraction] | None = None
    left: "_p2_PassiveStockTree | None" = None
    right: "_p2_PassiveStockTree | None" = None


def _p2_eval_passive_tree(tree: _p2_PassiveStockTree) -> _p2_ComplexExt[Fraction]:
    if tree.kind == "leaf":
        assert tree.z_leaf is not None
        return tree.z_leaf
    assert tree.left is not None and tree.right is not None
    z1 = _p2_eval_passive_tree(tree.left)
    z2 = _p2_eval_passive_tree(tree.right)
    if tree.kind == "series":
        return z1 + z2
    if tree.kind == "parallel":
        return (z1 * z2) / (z1 + z2)
    raise ValueError(f"Unknown tree kind: {tree.kind}")


@dataclass(frozen=True)
class _p2_SpecHom:
    """Declarative circuit specification morphism `(gain, bom_budget)` (`T186.46`)."""

    gain: Fraction
    bom_budget: Fraction


@dataclass(frozen=True)
class _p2_StockNetHom:
    """Compiled matched stock 2-port morphism `(s_mat, z_bridge, z_shunt, bom_cost)` (`T186.46`)."""

    s_mat: _p2_Scatter2Port[Fraction]
    z_bridge: Fraction
    z_shunt: Fraction
    bom_cost: Fraction


def _p2_spec_comp(f: _p2_SpecHom, g: _p2_SpecHom) -> _p2_SpecHom:
    return _p2_SpecHom(g.gain * f.gain, f.bom_budget + g.bom_budget)


def _p2_stock_net_comp(a: _p2_StockNetHom, b: _p2_StockNetHom) -> _p2_StockNetHom:
    return _p2_StockNetHom(
        s_mat=_p2_redheffer_star(a.s_mat, b.s_mat, Fraction(1)),
        z_bridge=a.z_bridge + b.z_bridge,
        z_shunt=a.z_shunt + b.z_shunt,
        bom_cost=a.bom_cost + b.bom_cost,
    )


def _p2_compile_stock_map(r0: Fraction, f: _p2_SpecHom) -> _p2_StockNetHom:
    """One-shot Bridged-T stock compiler functor action on morphisms (`cotsComp_compileStockMap`)."""
    z1 = (r0 * (Fraction(1) - f.gain)) / f.gain
    z2 = Fraction(0) if z1 == 0 else (r0 * r0) / z1
    s_mat = _p2_Scatter2Port(Fraction(0), f.gain, f.gain, Fraction(0))
    return _p2_StockNetHom(s_mat=s_mat, z_bridge=z1, z_shunt=z2, bom_cost=f.bom_budget)


def _p2_bridged_t_node_expr(r0: _p2_T, z1: _p2_T, z2: _p2_T) -> _p2_T:
    """Nodal Bridged-T denominator `3*R0² + 2*R0*(Z1 + Z2) + Z1*Z2` (`cotsComp_bridgedTNodeExpr`)."""
    sq_r0 = r0 * r0  # type: ignore[operator]
    three_sq_r0 = sq_r0 + sq_r0 + sq_r0  # type: ignore[operator]
    two_r0 = r0 + r0  # type: ignore[operator]
    return three_sq_r0 + two_r0 * (z1 + z2) + z1 * z2  # type: ignore[operator]


def _p2_nof_bridged_t_zin(r0: _p2_T, z1: _p2_T, z2: _p2_T) -> _p2_T:
    """Exact terminated Bridged-T driving-point input impedance (`cotsComp_nofBridgedTZin`)."""
    sq_r0 = r0 * r0  # type: ignore[operator]
    two_r0 = r0 + r0  # type: ignore[operator]
    z12 = z1 * z2  # type: ignore[operator]
    three_z12 = z12 + z12 + z12  # type: ignore[operator]
    num = r0 * (sq_r0 + two_r0 * (z1 + z2) + three_z12)  # type: ignore[operator]
    den = _p2_bridged_t_node_expr(r0, z1, z2)
    return num / den  # type: ignore[operator]


# =============================================================================
# Part F (`T186.26–T186.30`): Transformerless Stock Gyrators & BJT Compensation
# =============================================================================


def test_t186_26_active_bjt_mlcc_gyrator_inductance_synthesis_and_bom_cost_dominance() -> None:
    """T186.26: Active dual-transconductance BJT+MLCC stock gyrator synthesizes exact
    driving-point impedance `Z_in(ω) = Rg1*Rg2*G_leak + j*ω*(Rg1*Rg2*C_stock)` (`L_eq = 100 mH`
    from `1 kΩ + 100 nF`), quality factor `Q = (ω*C_stock)/G_leak`, lossless `j*ω*L_eq` at
    `G_leak = 0`, strictly lower BOM cost than wound magnetics, and zero DC core saturation."""
    rg1 = Fraction(1000, 1)
    rg2 = Fraction(1000, 1)
    c_stock = Fraction(1, 10_000_000)  # 100 nF
    l_eq = rg1 * rg2 * c_stock
    assert l_eq == Fraction(1, 10)  # Exact 100 mH!

    for rg1_q, rg2_q in [(rg1, rg2), (Fraction(470), Fraction(2200))]:
        for g_leak in [Fraction(0), Fraction(1, 1_000_000), Fraction(5, 100_000)]:
            for omega in [Fraction(1000), Fraction(6283), Fraction(50_000)]:
                i_ext = _p2_c_rat(Fraction(3, 2), Fraction(-1, 4))
                y_mlcc = _p2_ComplexExt(g_leak, omega * c_stock)
                inv_rg1 = _p2_c_rat(Fraction(1) / rg1_q)
                inv_rg2 = _p2_c_rat(Fraction(1) / rg2_q)

                mna_mat = [
                    [_p2_ZERO_C, inv_rg2],
                    [-inv_rg1, y_mlcc],
                ]
                v1, v2 = _p2_solve_exact_linear(mna_mat, [i_ext, _p2_ZERO_C], _p2_ZERO_C)

                i1 = v2 * inv_rg2
                i2 = -(v1 * inv_rg1)
                assert i1 == i_ext
                assert i2 == -(y_mlcc * v2)

                l_synth = rg1_q * rg2_q * c_stock
                r_synth = rg1_q * rg2_q * g_leak
                z_in = v1 / i1
                assert z_in == _p2_ComplexExt(r_synth, omega * l_synth)

                if g_leak == 0:
                    assert z_in.re == Fraction(0)
                    assert z_in == _p2_I_C * _p2_c_rat(omega * l_synth)
                else:
                    q_ind = (omega * l_synth) / r_synth
                    q_cap = (omega * c_stock) / g_leak
                    assert q_ind == q_cap > 0

                a_np = np.array(
                    [
                        [0.0 + 0.0j, float(1 / rg2_q)],
                        [-float(1 / rg1_q), complex(float(g_leak), float(omega * c_stock))],
                    ],
                    dtype=np.complex128,
                )
                b_np = np.array([complex(float(i_ext.re), float(i_ext.im)), 0.0j])
                v_np = sla.solve(a_np, b_np)
                z_np = v_np[0] / b_np[0]
                assert abs(z_np - complex(float(r_synth), float(omega * l_synth))) < 1e-11

    c_q = Fraction(15, 1000)
    c_r = Fraction(4, 1000)
    c_c = Fraction(12, 1000)
    c_wound = Fraction(950, 1000)
    c_gyr = 2 * c_q + 2 * c_r + c_c
    assert c_gyr == Fraction(50, 1000) < c_wound

    i_sat = Fraction(1, 20)
    for i_dc in [Fraction(1, 50), Fraction(1, 10), Fraction(-3, 20)]:
        l_wound_biased = l_eq / (Fraction(1) + (i_dc / i_sat) ** 2)
        assert Fraction(0) < l_wound_biased < l_eq


def test_t186_27_antoniou_gyrator_floating_inductor_back_to_back_exact_equivalence() -> None:
    """T186.27: Back-to-back stock gyrators sandwiching grounded capacitor `Y_C` achieve
    exact floating 2-terminal KCL `iA + iB = 0` (zero ground leakage) and exact exterior
    floating branch law `vA - vB = (Rg² * Y_C) * iA` over `Fraction`, `ComplexExt(Fraction)`,
    and `GF5`, indistinguishable from a true floating inductor in full circuit MNA."""

    def verify_antoniou_over_field(
        rg: _p2_T,
        y_c: _p2_T,
        va: _p2_T,
        vb: _p2_T,
        v_cm: _p2_T,
        zero: _p2_T,
        one: _p2_T,
    ) -> None:
        inv_rg = one / rg  # type: ignore[operator]
        mat = [
            [one, zero, zero, zero, -inv_rg],
            [zero, one, zero, zero, inv_rg],
            [zero, zero, one, zero, zero],
            [zero, zero, zero, one, zero],
            [zero, zero, one, one, y_c],
        ]
        rhs = [zero, zero, -(va * inv_rg), vb * inv_rg, zero]  # type: ignore[operator]
        ia, ib, _im1, _im2, v_mid = _p2_solve_exact_linear(mat, rhs, zero)

        assert ia + ib == zero  # type: ignore[operator]
        z_float = (rg * rg) * y_c  # type: ignore[operator]
        assert va - vb == z_float * ia  # type: ignore[operator]
        assert v_mid == (va - vb) / (rg * y_c)  # type: ignore[operator]

        rhs_cm = [
            zero,
            zero,
            -((va + v_cm) * inv_rg),  # type: ignore[operator]
            (vb + v_cm) * inv_rg,  # type: ignore[operator]
            zero,
        ]
        ia_cm, ib_cm, _, _, v_mid_cm = _p2_solve_exact_linear(mat, rhs_cm, zero)
        assert (ia_cm, ib_cm, v_mid_cm) == (ia, ib, v_mid)

    verify_antoniou_over_field(
        Fraction(1000),
        Fraction(1, 500),
        Fraction(17, 3),
        Fraction(5, 6),
        Fraction(12),
        Fraction(0),
        Fraction(1),
    )

    verify_antoniou_over_field(
        _p2_c_rat(1000),
        _p2_c_rat(Fraction(1, 100_000), Fraction(1, 200)),
        _p2_c_rat(5, -2),
        _p2_c_rat(1, 3),
        _p2_c_rat(9, -4),
        _p2_ZERO_C,
        _p2_ONE_C,
    )

    for rg_i in range(1, 5):
        for yc_i in range(1, 5):
            for va_i in range(5):
                for vb_i in range(5):
                    verify_antoniou_over_field(
                        _p2_GF5(rg_i),
                        _p2_GF5(yc_i),
                        _p2_GF5(va_i),
                        _p2_GF5(vb_i),
                        _p2_GF5(3),
                        _p2_GF5(0),
                        _p2_GF5(1),
                    )

    v_src = 10.0 + 2.0j
    r_src = 600.0
    r_load = 1200.0
    rg_f = 1000.0
    y_c_f = 1e-6 + 1j * (2.0 * math.pi * 1591.55 * 100e-9)
    z_l_f = (rg_f ** 2) * y_c_f

    g_src = 1.0 / r_src
    g_load = 1.0 / r_load
    g_rg = 1.0 / rg_f
    mna_ant = np.array(
        [
            [g_src, 0.0, g_rg],
            [0.0, g_load, -g_rg],
            [-g_rg, g_rg, y_c_f],
        ],
        dtype=np.complex128,
    )
    va_ant, vb_ant, _vmid_ant = sla.solve(mna_ant, np.array([v_src * g_src, 0.0j, 0.0j]))

    y_l_f = 1.0 / z_l_f
    mna_true = np.array(
        [
            [g_src + y_l_f, -y_l_f],
            [-y_l_f, g_load + y_l_f],
        ],
        dtype=np.complex128,
    )
    va_true, vb_true = sla.solve(mna_true, np.array([v_src * g_src, 0.0j]))
    assert abs(va_ant - va_true) < 1e-12
    assert abs(vb_ant - vb_true) < 1e-12


def test_t186_28_complementary_diode_bjt_vbe_offset_and_thermal_drift_exact_cancellation() -> None:
    """T186.28: Complementary diode/PNP (`1N4148`/`2N3906`) + NPN (`2N3904`) Diamond follower
    cancels both `0.65 V` DC `V_BE0` offset and `-2 mV/K` thermal drift identically across all
    temperatures `T` under matched stock, and satisfies exact non-iterative mismatch bounds."""
    t0 = Fraction(25, 1)
    v_be0 = Fraction(650, 1000)
    alpha_t = Fraction(2, 1000)

    def pn_drop(v0: _p2_T, alpha: _p2_T, temp: _p2_T, temp0: _p2_T) -> _p2_T:
        return v0 - alpha * (temp - temp0)  # type: ignore[operator]

    for temp_c in range(-55, 155, 15):
        t_q = Fraction(temp_c, 1)
        for v_in_mv in (-3300, -500, 0, 1250, 5000):
            v_in = Fraction(v_in_mv, 1000)
            v_mid_hi = v_in + pn_drop(v_be0, alpha_t, t_q, t0)
            v_out = v_mid_hi - pn_drop(v_be0, alpha_t, t_q, t0)
            assert v_out == v_in

            t_dual = _p2_DualNumber.var(t_q, Fraction(1))
            t0_dual = _p2_DualNumber.const(t0, Fraction(0))
            vin_dual = _p2_DualNumber.const(v_in, Fraction(0))
            v0_dual = _p2_DualNumber.const(v_be0, Fraction(0))
            alp_dual = _p2_DualNumber.const(alpha_t, Fraction(0))
            vmid_dual = vin_dual + pn_drop(v0_dual, alp_dual, t_dual, t0_dual)
            vout_dual = vmid_dual - pn_drop(v0_dual, alp_dual, t_dual, t0_dual)
            assert vout_dual.val == v_in
            assert vout_dual.eps == Fraction(0)

    t_cold, t_hot = Fraction(-40), Fraction(125)
    v_single_cold = Fraction(0) - pn_drop(v_be0, alpha_t, t_cold, t0)
    v_single_hot = Fraction(0) - pn_drop(v_be0, alpha_t, t_hot, t0)
    assert v_single_hot - v_single_cold == alpha_t * (t_hot - t_cold) == Fraction(330, 1000)

    eps_v = Fraction(15, 1000)
    eps_alpha = Fraction(1, 10_000)
    dt_max = Fraction(100, 1)
    max_budget = eps_v + eps_alpha * dt_max

    for dv0 in (-eps_v, Fraction(-7, 1000), Fraction(0), Fraction(11, 1000), eps_v):
        for d_alp in (-eps_alpha, Fraction(0), Fraction(6, 100_000), eps_alpha):
            for dt in (-dt_max, Fraction(-65), Fraction(0), Fraction(85), dt_max):
                t_cur = t0 + dt
                v_in = Fraction(7, 4)
                v_d = pn_drop(v_be0 + dv0, alpha_t + d_alp, t_cur, t0)
                v_q = pn_drop(v_be0, alpha_t, t_cur, t0)
                v_out = (v_in + v_d) - v_q
                residual = v_out - v_in
                assert residual == dv0 - d_alp * dt
                assert abs(residual) <= eps_v + eps_alpha * abs(dt) <= max_budget


def test_t186_29_emitter_degeneration_and_precompensated_stock_resistor_beta_immunity() -> None:
    """T186.29: Emitter-degenerated BJT amplifier (`I_C = β*I_B`, `I_E = (β+1)*I_B`) has exact
    gain `A_v(β) = -(β/(β+1))*(R_C/R_E)` (`1/(β+1) < 0.5%` error at `β = 200`), and one-shot
    `β_nom = 150` resistor pre-compensation `R_C_pre = R_C*((β_nom+1)/β_nom)` achieves `0` error
    at `β = 150` and `< 1/300` (`0.333%`) error across the entire `3:1` spread `β ∈ [100, 300]`."""
    r_c = Fraction(10_000, 1)
    r_e = Fraction(1_000, 1)
    a_ideal = -(r_c / r_e)

    def solve_bjt_stage_gain(beta_val: Fraction, rc_val: Fraction, re_val: Fraction) -> Fraction:
        mat = [
            [Fraction(-1), Fraction(-1), Fraction(1), Fraction(0)],
            [-beta_val, Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(0), re_val, Fraction(0)],
            [Fraction(0), rc_val, Fraction(0), Fraction(1)],
        ]
        _ib, _ic, _ie, v_out = _p2_solve_exact_linear(
            mat, [Fraction(0), Fraction(0), Fraction(1), Fraction(0)], Fraction(0)
        )
        return v_out

    for beta_int in (50, 100, 150, 200, 300):
        b_q = Fraction(beta_int, 1)
        a_v = solve_bjt_stage_gain(b_q, r_c, r_e)
        assert a_v == -(b_q / (b_q + 1)) * (r_c / r_e)
        rel_err = (a_ideal - a_v) / a_ideal
        assert rel_err == Fraction(1) / (b_q + 1)

    err_200 = (a_ideal - solve_bjt_stage_gain(Fraction(200), r_c, r_e)) / a_ideal
    assert err_200 == Fraction(1, 201) < Fraction(1, 200)

    beta_nom = Fraction(150, 1)
    r_c_pre = r_c * ((beta_nom + 1) / beta_nom)

    assert solve_bjt_stage_gain(beta_nom, r_c_pre, r_e) == a_ideal

    for two_beta in range(200, 601, 5):
        b_q = Fraction(two_beta, 2)
        a_v_pre = solve_bjt_stage_gain(b_q, r_c_pre, r_e)
        rel_drift = (a_v_pre - a_ideal) / a_ideal
        assert rel_drift == (b_q - beta_nom) / (beta_nom * (b_q + 1))
        assert abs(rel_drift) < Fraction(1, 300)

    drift_100 = abs((solve_bjt_stage_gain(Fraction(100), r_c_pre, r_e) - a_ideal) / a_ideal)
    drift_300 = abs((solve_bjt_stage_gain(Fraction(300), r_c_pre, r_e) - a_ideal) / a_ideal)
    assert drift_100 == Fraction(1, 303) < Fraction(1, 300)
    assert drift_300 == Fraction(1, 301) < Fraction(1, 300)


def test_t186_30_wilson_beta_helper_current_mirror_quadratic_beta_error_suppression() -> None:
    """T186.30: Constructive KCL nodal comparison between naive 2-BJT mirror (`β/(β+2)`,
    error `2/(β+2)`) and 3-BJT Wilson/Beta-Helper mirror (`(β²+2β)/(β²+2β+2)`, error
    `2/(β²+2β+2)`), achieving `< 0.02%` error and `> 100×` suppression at `β = 100`."""
    i_ref = Fraction(1, 1000)

    for beta_int in (20, 50, 100, 150, 250):
        b = Fraction(beta_int, 1)

        mat_naive = [
            [Fraction(2), Fraction(1), Fraction(0)],
            [-b, Fraction(1), Fraction(0)],
            [-b, Fraction(0), Fraction(1)],
        ]
        _ib_n, _ic1_n, i_out_naive = _p2_solve_exact_linear(
            mat_naive, [i_ref, Fraction(0), Fraction(0)], Fraction(0)
        )
        ratio_naive = i_out_naive / i_ref
        err_naive = Fraction(1) - ratio_naive
        assert ratio_naive == b / (b + 2)
        assert err_naive == Fraction(2) / (b + 2)

        z = Fraction(0)
        mat_wilson = [
            [z, Fraction(1), z, Fraction(1), z, z],
            [Fraction(-2), z, Fraction(-1), z, Fraction(1), z],
            [-b, Fraction(1), z, z, z, z],
            [-b, z, Fraction(1), z, z, z],
            [z, z, z, -(b + 1), Fraction(1), z],
            [z, z, z, -b, z, Fraction(1)],
        ]
        _ib12, _ic1, _ic2, _ib3, _ie3, i_out_wilson = _p2_solve_exact_linear(
            mat_wilson, [i_ref, z, z, z, z, z], z
        )
        ratio_wilson = i_out_wilson / i_ref
        err_wilson = Fraction(1) - ratio_wilson
        denom_w = b * b + 2 * b + 2

        assert ratio_wilson == (b * b + 2 * b) / denom_w
        assert err_wilson == Fraction(2) / denom_w
        assert Fraction(0) < err_wilson < err_naive
        assert b * err_wilson < err_naive

    err_n100 = Fraction(2, 102)
    err_w100 = Fraction(2, 10202)
    assert err_w100 < Fraction(2, 10_000)
    assert Fraction(100) * err_w100 < err_n100


# =============================================================================
# Part G (`T186.31–T186.35`): Passivity, Critical Damping, CPL Zobel & Snubbers
# =============================================================================


def test_t186_31_brune_cayley_passive_stock_scattering_contraction_unconditional_stability() -> None:
    """T186.31: Brune-Cayley reflection `Γ = (Z - R0)/(Z + R0)` over `ComplexExt(Fraction)` maps
    passive impedances (`Z.re >= 0`, `R0 > 0`) into the closed unit disk `normSq(Γ) <= 1`
    (`< 1 <-> Z.re > 0`, `== 1 <-> Z.re == 0`), preserves passivity across arbitrary series/parallel
    stock trees, and guarantees `1 - Γ_net * Γ_load != 0` against oscillation."""
    r0 = Fraction(50, 1)
    r0_c = _p2_c_rat(r0)

    def cayley_gamma(z_val: _p2_ComplexExt[Fraction]) -> _p2_ComplexExt[Fraction]:
        assert z_val + r0_c != _p2_ZERO_C
        return (z_val - r0_c) / (z_val + r0_c)

    passive_samples = [
        _p2_c_rat(0, 0),
        _p2_c_rat(0, 75),
        _p2_c_rat(0, -120),
        _p2_c_rat(50, 0),
        _p2_c_rat(12, -35),
        _p2_c_rat(150, 200),
    ]
    for z_val in passive_samples:
        assert z_val.re >= 0
        assert (z_val + r0_c).norm_sq() - (z_val - r0_c).norm_sq() == 4 * r0 * z_val.re
        g_val = cayley_gamma(z_val)
        ns = g_val.norm_sq()
        assert ns <= Fraction(1)
        assert (ns < Fraction(1)) == (z_val.re > Fraction(0))
        assert (ns == Fraction(1)) == (z_val.re == Fraction(0))

    z_a = _p2_c_rat(10, 40)
    z_b = _p2_c_rat(25, -60)
    z_par = (z_a * z_b) / (z_a + z_b)
    expected_par_re = (
        z_a.norm_sq() * z_b.re + z_b.norm_sq() * z_a.re
    ) / (z_a + z_b).norm_sq()
    assert z_par.re == expected_par_re > 0

    stock_tree = _p2_PassiveStockTree(
        kind="series",
        left=_p2_PassiveStockTree(
            kind="parallel",
            left=_p2_PassiveStockTree(kind="leaf", z_leaf=_p2_c_rat(Fraction(1, 2), 30)),
            right=_p2_PassiveStockTree(kind="leaf", z_leaf=_p2_c_rat(0, -45)),
        ),
        right=_p2_PassiveStockTree(
            kind="parallel",
            left=_p2_PassiveStockTree(kind="leaf", z_leaf=_p2_c_rat(100, 0)),
            right=_p2_PassiveStockTree(kind="leaf", z_leaf=_p2_c_rat(2, -80)),
        ),
    )
    z_net = _p2_eval_passive_tree(stock_tree)
    assert z_net.re > 0
    g_net = cayley_gamma(z_net)
    assert g_net.norm_sq() < Fraction(1)

    for z_load in passive_samples:
        g_load = cayley_gamma(z_load)
        assert g_load.norm_sq() <= Fraction(1)
        assert (g_net * g_load).norm_sq() < Fraction(1)
        assert _p2_ONE_C - g_net * g_load != _p2_ZERO_C


def test_t186_32_rlc_critical_damping_discriminant_zeroing_oneshot_no_overshoot() -> None:
    """T186.32: One-shot stock series damper `R_damp = 2*R0 - R_esr` for `L = R0² * C` sets
    total `R = 2*R0`, zeroes discriminant `Δ = R² - 4*(L/C) = 0`, collapses characteristic
    polynomial to repeated negative real pole `L*(s + 1/(R0*C))²`, obeys exact damping
    trichotomy, and has zero closed-RHP roots."""
    r0 = Fraction(50, 1)
    c_val = Fraction(1, 1_000_000)
    l_val = (r0 * r0) * c_val
    r_esr = Fraction(3, 2)
    r_damp = 2 * r0 - r_esr
    assert r_damp > 0

    r_tot = r_esr + r_damp
    assert r_tot == 2 * r0
    disc_crit = r_tot * r_tot - 4 * (l_val / c_val)
    assert disc_crit == Fraction(0)

    s_pole = -Fraction(1) / (r0 * c_val)
    assert s_pole < 0

    def rlc_poly_real(r_param: Fraction, s_val: Fraction) -> Fraction:
        return l_val * s_val * s_val + r_param * s_val + Fraction(1) / c_val

    for s_probe in (Fraction(-50_000), s_pole, Fraction(-1_000), Fraction(0), Fraction(7_500)):
        assert rlc_poly_real(r_tot, s_probe) == l_val * (s_probe - s_pole) ** 2
    assert rlc_poly_real(r_tot, s_pole) == Fraction(0)

    r_under = Fraction(60, 1)
    r_over = Fraction(125, 1)
    disc_under = r_under * r_under - 4 * (l_val / c_val)
    disc_over = r_over * r_over - 4 * (l_val / c_val)
    assert disc_under == Fraction(-6400) < 0
    assert disc_over == Fraction(5625) > 0
    assert rlc_poly_real(r_over, -r_over / (2 * l_val)) < 0
    assert rlc_poly_real(r_under, -r_under / (2 * l_val)) > 0

    omega_d = Fraction(80, 1) / (2 * l_val)
    sigma = -r_under / (2 * l_val)
    root_p = _p2_ComplexExt(sigma, omega_d)
    root_m = _p2_ComplexExt(sigma, -omega_d)
    for z_test in [_p2_c_rat(0, 0), _p2_c_rat(1000, 2500), root_p, root_m]:
        p_under_c = (
            _p2_c_rat(l_val) * (z_test * z_test)
            + _p2_c_rat(r_under) * z_test
            + _p2_c_rat(Fraction(1) / c_val)
        )
        factored_c = _p2_c_rat(l_val) * (z_test - root_p) * (z_test - root_m)
        assert p_under_c == factored_c

    for re_i in (0, 1, 500, 10_000):
        for im_i in (-25_000, -100, 0, 100, 25_000):
            z_rhp = _p2_c_rat(re_i, im_i)
            p_crit_c = (
                _p2_c_rat(l_val) * (z_rhp * z_rhp)
                + _p2_c_rat(r_tot) * z_rhp
                + _p2_c_rat(Fraction(1) / c_val)
            )
            assert p_crit_c != _p2_ZERO_C


def test_t186_33_constant_power_load_negative_resistance_zobel_snubber_stabilization() -> None:
    """T186.33: Constant-Power Load (`-G_neg = -P_cpl / V_bus²`) destabilizing an LC input
    filter is stabilized in one shot by stock RC Zobel damper `(R_d, C_d)` with `R_d*G_neg < 1`
    and `C_d > C_d_min`, satisfying Routh-Hurwitz `a1*a2 - a0*a3 > 0`, zero closed-RHP roots,
    and exact `0 W` DC steady-state Zobel power loss."""
    v_bus = Fraction(48, 1)
    p_cpl = Fraction(240, 1)
    g_neg = p_cpl / (v_bus * v_bus)
    r_s = Fraction(1, 5)
    l_f = Fraction(1, 1_000)
    c_bus = Fraction(1, 20_000)
    r_d = Fraction(4, 1)

    assert r_s * g_neg < 1
    assert r_d * g_neg < 1

    a1_bare = r_s * c_bus - l_f * g_neg
    assert a1_bare < 0
    bare_roots = np.roots([float(l_f * c_bus), float(r_s * c_bus - l_f * g_neg), float(1 - r_s * g_neg)])
    assert np.max(bare_roots.real) > 0.0

    alpha = Fraction(1) - r_d * g_neg
    a0 = Fraction(1) - r_s * g_neg
    k2 = l_f * alpha + r_s * c_bus * r_d
    k1 = r_d + r_s * alpha
    c_d_min = (l_f * g_neg + (a0 * l_f * c_bus * r_d) / k2) / k1
    assert c_d_min > 0

    c_d = Fraction(150, 1_000_000)
    assert c_d > c_d_min

    a3 = l_f * c_bus * r_d * c_d
    a2 = l_f * (c_bus + c_d * alpha) + r_s * c_bus * r_d * c_d
    a1 = r_s * c_bus + c_d * k1 - l_f * g_neg

    for s_val in (Fraction(0), Fraction(1), Fraction(-250), Fraction(1200)):
        raw_poly = (r_d * c_d * s_val + 1) + (l_f * s_val + r_s) * (
            (c_bus * s_val - g_neg) * (r_d * c_d * s_val + 1) + c_d * s_val
        )
        expanded = a3 * (s_val ** 3) + a2 * (s_val ** 2) + a1 * s_val + a0
        assert raw_poly == expanded

    assert a3 > 0 and a2 > 0 and a1 > 0 and a0 > 0
    routh_margin = a1 * a2 - a0 * a3
    assert routh_margin > 0

    for re_s in (Fraction(0), Fraction(1, 10), Fraction(50), Fraction(5000)):
        for im_s in (Fraction(-8000), Fraction(-200), Fraction(0), Fraction(200), Fraction(8000)):
            z = _p2_ComplexExt(re_s, im_s)
            p_z = (
                _p2_c_rat(a3) * (z * z * z)
                + _p2_c_rat(a2) * (z * z)
                + _p2_c_rat(a1) * z
                + _p2_c_rat(a0)
            )
            assert p_z != _p2_ZERO_C

    stabilized_roots = np.roots([float(a3), float(a2), float(a1), float(a0)])
    assert np.max(stabilized_roots.real) < -100.0

    s_dc = Fraction(0)
    i_zobel_dc = (c_d * s_dc * v_bus) / (r_d * c_d * s_dc + 1)
    p_zobel_dc = r_d * (i_zobel_dc ** 2)
    assert i_zobel_dc == Fraction(0) and p_zobel_dc == Fraction(0)


def test_t186_34_adiabatic_k_step_stock_rail_precharger_inrush_and_loss_compression() -> None:
    """T186.34: Charging load capacitor `C` to `V_dd` via an `N`-step equal stock voltage
    staircase compresses total resistive heat loss to `E_1step / N` (`(1/2)*C*V_dd² / N`),
    compresses peak switch inrush current to `(V_dd / R) / N`, and globally minimizes loss
    over all arbitrary non-uniform `N`-step schedules."""
    c_load = Fraction(1, 1_000)
    v_dd = Fraction(12, 1)
    r_sw = Fraction(1, 2)
    e_1step = Fraction(1, 2) * c_load * (v_dd ** 2)

    for v_prev, v_next in [(Fraction(0), Fraction(5)), (Fraction(3), Fraction(12)), (Fraction(7, 2), Fraction(19, 2))]:
        dq = c_load * (v_next - v_prev)
        w_rail = dq * v_next
        du_cap = Fraction(1, 2) * c_load * (v_next ** 2 - v_prev ** 2)
        e_step = Fraction(1, 2) * c_load * ((v_next - v_prev) ** 2)
        assert w_rail - du_cap == dq * ((v_next - v_prev) / 2) == e_step

    def schedule_loss(sched: list[Fraction]) -> Fraction:
        return sum(
            (Fraction(1, 2) * c_load * ((sched[k + 1] - sched[k]) ** 2) for k in range(len(sched) - 1)),
            Fraction(0),
        )

    for n_steps in range(1, 11):
        eq_sched = [Fraction(k, n_steps) * v_dd for k in range(n_steps + 1)]
        assert eq_sched[0] == Fraction(0) and eq_sched[-1] == v_dd
        loss_eq = schedule_loss(eq_sched)
        assert loss_eq == e_1step / n_steps

        for k in range(n_steps):
            i_pk_step = (eq_sched[k + 1] - eq_sched[k]) / r_sw
            assert i_pk_step == (v_dd / r_sw) / n_steps

        if n_steps == 2:
            assert eq_sched[1] == v_dd / 2
            assert loss_eq == Fraction(1, 4) * c_load * (v_dd ** 2) == e_1step / 2 < e_1step

        if n_steps >= 2:
            quad_sched = [Fraction(k * k, n_steps * n_steps) * v_dd for k in range(n_steps + 1)]
            assert schedule_loss(quad_sched) > loss_eq


def test_t186_35_flyback_inductive_turnoff_rcd_clamp_exact_peak_voltage_ceiling() -> None:
    """T186.35: One-shot stock clamp sizing `C_min = (L * I_pk²) / (V_max² - V_rail²)` bounds
    lossless turn-off peak voltage to `V_peak <= V_max` (`==` iff `C_clamp == C_min`), while
    damped RCD / series-resistor snubbing (`R_clamp > 0`) dissipates `E_R > 0` and enforces
    strict avalanche margin `V_peak < V_max`."""
    l_leak = Fraction(20, 1_000_000)
    i_pk = Fraction(5, 1)
    v_rail = Fraction(48, 1)
    v_max = Fraction(80, 1)

    sq_diff = v_max ** 2 - v_rail ** 2
    c_min = (l_leak * (i_pk ** 2)) / sq_diff
    assert sq_diff == Fraction(4096) > 0
    assert c_min == Fraction(500, 1_000_000 * 4096) > 0

    sq_vpeak_boundary = (v_rail ** 2) + (l_leak * (i_pk ** 2)) / c_min
    assert sq_vpeak_boundary == v_max ** 2

    c_clamp = Fraction(150, 1_000_000_000)
    assert c_clamp > c_min
    sq_vpeak_lossless = (v_rail ** 2) + (l_leak * (i_pk ** 2)) / c_clamp
    assert sq_vpeak_lossless < v_max ** 2
    assert math.sqrt(float(sq_vpeak_lossless)) < float(v_max)

    r_clamp = Fraction(22, 10)
    i_trace = [Fraction(5), Fraction(4), Fraction(2), Fraction(1), Fraction(0)]
    dt_trace = [Fraction(15, 1_000_000_000)] * 5
    e_l = Fraction(1, 2) * l_leak * (i_pk ** 2)
    e_r = sum(
        (r_clamp * (i_trace[k] ** 2) * dt_trace[k] for k in range(len(i_trace))),
        Fraction(0),
    )
    assert Fraction(0) < e_r < e_l

    for c_test in (c_min, c_clamp):
        e_cap = e_l - e_r
        sq_vpeak_damped = (v_rail ** 2) + (2 * e_cap) / c_test
        assert sq_vpeak_damped < v_max ** 2
        assert math.sqrt(float(sq_vpeak_damped)) < float(v_max)


# =============================================================================
# Part H (`T186.36–T186.40`): Fault-Survivable Stock Arrays & Ripple Cancellation
# =============================================================================


def test_t186_36_moore_shannon_quad_stock_exact_value_4x_power_derating_and_open_short_survival() -> None:
    """T186.36: `2×2` Moore-Shannon quad-stock bridge of 4 identical `R_s` parts realizes exact
    nominal `R_eq = R_s`, `1/4` per-part power dissipation, `0 A` cross-tie bridge current,
    `R_s / 2 > 0` under any single short fault, and `(3/2)*R_s > 0` under any single open fault."""
    r_s = Fraction(100, 1)
    v_bus = Fraction(20, 1)

    r_sp = (r_s / 2) + (r_s / 2)
    r_ps = ((2 * r_s) * (2 * r_s)) / ((2 * r_s) + (2 * r_s))
    g_eq = Fraction(1) / (r_s / 2 + r_s / 2)
    assert r_sp == r_ps == Fraction(1) / g_eq == r_s

    v_a = v_bus / 2
    v_b = v_bus / 2
    for g_bridge in (Fraction(0), Fraction(1, 10), Fraction(1000)):
        i_bridge = g_bridge * (v_a - v_b)
        assert i_bridge == Fraction(0)

    p_tot = (v_bus ** 2) / r_s
    p_each = ((v_bus / 2) ** 2) / r_s
    assert p_each == p_tot / 4 and 4 * p_each == p_tot

    def solve_h_bridge_req(
        g_ul: Fraction, g_ur: Fraction, g_ll: Fraction, g_lr: Fraction, g_tie: Fraction
    ) -> Fraction:
        mat = [
            [g_ul + g_ll + g_tie, -g_tie],
            [-g_tie, g_ur + g_lr + g_tie],
        ]
        rhs = [g_ul * v_bus, g_ur * v_bus]
        va_sol, vb_sol = _p2_solve_exact_linear(mat, rhs, Fraction(0))
        i_in = g_ul * (v_bus - va_sol) + g_ur * (v_bus - vb_sol)
        return v_bus / i_in

    g_s = Fraction(1) / r_s

    r_parallel_pair = Fraction(1) / (g_s + g_s)
    for short_pos in ("UL", "UR", "LL", "LR"):
        if short_pos in ("UL", "UR"):
            r_fault = Fraction(0) + r_parallel_pair
        else:
            r_fault = r_parallel_pair + Fraction(0)
        assert r_fault == r_s / 2 > 0

    for open_pos in ("UL", "UR", "LL", "LR"):
        g_ul = Fraction(0) if open_pos == "UL" else g_s
        g_ur = Fraction(0) if open_pos == "UR" else g_s
        g_ll = Fraction(0) if open_pos == "LL" else g_s
        g_lr = Fraction(0) if open_pos == "LR" else g_s
        g_top = g_ul + g_ur
        g_bot = g_ll + g_lr
        r_open_tied = Fraction(1) / g_top + Fraction(1) / g_bot
        assert r_open_tied == Fraction(3, 2) * r_s > 0
        assert solve_h_bridge_req(g_ul, g_ur, g_ll, g_lr, Fraction(0)) == 2 * r_s > 0


def test_t186_37_boucherot_lc_stock_tank_voltage_to_current_conversion_and_short_firewall() -> None:
    """T186.37: Resonant Boucherot stock LC tank (`Z_L = j*X0`, `Z_C = -j*X0`) converts constant
    voltage `V_in` into load-independent current `I_load = -j*(V_in / X0)` across arbitrary
    `Z_load`, and the symmetric `L-C-L` T-tank reflects an open circuit (`I_in = 0`) to the
    source under a dead output short `Z_load = 0`."""
    x0 = Fraction(50, 1)
    z_l = _p2_ComplexExt(Fraction(0), x0)
    z_c = _p2_ComplexExt(Fraction(0), -x0)
    assert z_l + z_c == _p2_ZERO_C

    v_in = _p2_c_rat(120, -40)
    expected_i_load = -_p2_I_C * (v_in / _p2_c_rat(x0))
    assert expected_i_load == v_in / z_l

    test_loads = [
        _p2_c_rat(0, 0),
        _p2_c_rat(1, 0),
        _p2_c_rat(50, 0),
        _p2_c_rat(370, -190),
    ]

    y_c = _p2_ONE_C / z_c

    for z_load in test_loads:
        mat = [
            [_p2_ONE_C, _p2_ZERO_C, z_l, _p2_ZERO_C],
            [-y_c, _p2_ZERO_C, _p2_ONE_C, -_p2_ONE_C],
            [_p2_ONE_C, -_p2_ONE_C, _p2_ZERO_C, -z_l],
            [_p2_ZERO_C, _p2_ONE_C, _p2_ZERO_C, -z_load],
        ]
        rhs = [v_in, _p2_ZERO_C, _p2_ZERO_C, _p2_ZERO_C]
        _v_mid, _v_out, i_in, i_load = _p2_solve_exact_linear(mat, rhs, _p2_ZERO_C)

        assert i_load == expected_i_load

        if z_load == _p2_ZERO_C:
            assert i_in == _p2_ZERO_C

        a_np = np.array(
            [[complex(float(cell.re), float(cell.im)) for cell in row] for row in mat],
            dtype=np.complex128,
        )
        b_np = np.array([complex(float(r.re), float(r.im)) for r in rhs], dtype=np.complex128)
        sol_np = sla.solve(a_np, b_np)
        assert abs(sol_np[3] - complex(float(expected_i_load.re), float(expected_i_load.im))) < 1e-11
        if z_load == _p2_ZERO_C:
            assert abs(sol_np[2]) < 1e-12


def test_t186_38_four_phase_quadrature_and_gf5_ntt_instantaneous_power_ripple_extinction() -> None:
    """T186.38: 4-phase quadrature interleaving `(c, s, -c, -s)` on `c² + s² = V_pk²` achieves
    exact time-invariant instantaneous power `∑ v_k² = 2*V_pk²` (`0` `2ω` ripple) and `0`
    neutral current, isomorphic to the `GF5` 4-point NTT harmonic annihilator `∑ (2^m)^k = 0`."""
    v_pk = Fraction(25, 1)
    pythagorean_samples = [
        (Fraction(25), Fraction(0)),
        (Fraction(24), Fraction(7)),
        (Fraction(20), Fraction(15)),
        (Fraction(-7), Fraction(24)),
        (Fraction(-15), Fraction(-20)),
    ]
    for c_val, s_val in pythagorean_samples:
        assert c_val * c_val + s_val * s_val == v_pk * v_pk
        phases = (c_val, s_val, -c_val, -s_val)
        assert sum(phases, Fraction(0)) == Fraction(0)
        assert sum((v * v for v in phases), Fraction(0)) == 2 * (v_pk * v_pk)
        assert (c_val * c_val - s_val * s_val) + (s_val * s_val - c_val * c_val) == Fraction(0)

    omega_gf5 = _p2_GF5(2)
    assert [omega_gf5 ** k for k in range(4)] == [_p2_GF5(1), _p2_GF5(2), _p2_GF5(4), _p2_GF5(3)]
    assert omega_gf5 ** 4 == _p2_GF5(1)

    for m in range(4):
        w_m = omega_gf5 ** m
        harmonic_sum = sum((w_m ** k for k in range(4)), _p2_GF5(0))
        if m == 0:
            assert harmonic_sum == _p2_GF5(4)
        else:
            assert harmonic_sum == _p2_GF5(0)

    for w_c in (_p2_I_C, -_p2_ONE_C, -_p2_I_C):
        assert w_c != _p2_ONE_C
        assert w_c * w_c * w_c * w_c == _p2_ONE_C
        assert _p2_ONE_C + w_c + (w_c * w_c) + (w_c * w_c * w_c) == _p2_ZERO_C

    for w_f in (_p2_GF5(2), _p2_GF5(4), _p2_GF5(3)):
        assert w_f != _p2_GF5(1) and w_f ** 4 == _p2_GF5(1)
        assert _p2_GF5(1) + w_f + (w_f ** 2) + (w_f ** 3) == _p2_GF5(0)


def test_t186_39_coupled_inductor_integrated_ripple_steering_exact_zero_ripple_condition() -> None:
    """T186.39: Coupled-inductor Faraday system `L1*di1 + M*di2 = v_sw`, `M*di1 + L2*di2 = v_sw`
    (`L1*L2 - M² > 0`) steers 100% of switching ripple away from Winding 2 (`di2 == 0`
    identically for all `v_sw`, `di1 == v_sw / L1`) under the exact condition `L1 == M`."""
    l1 = Fraction(15, 1_000_000)
    l2 = Fraction(25, 1_000_000)

    for m_val in (Fraction(10, 1_000_000), l1):
        det = l1 * l2 - m_val * m_val
        assert det > 0
        for v_sw in (Fraction(-12), Fraction(0), Fraction(5), Fraction(24), Fraction(48)):
            mat = [[l1, m_val], [m_val, l2]]
            di1, di2 = _p2_solve_exact_linear(mat, [v_sw, v_sw], Fraction(0))
            assert di1 == ((l2 - m_val) / det) * v_sw
            assert di2 == ((l1 - m_val) / det) * v_sw
            if m_val == l1:
                assert di2 == Fraction(0)
                assert di1 == v_sw / l1


def test_t186_40_triple_modular_analog_voting_bridge_outlier_fault_attenuation() -> None:
    """T186.40: Equal-stock `R_v` resistive analog voting bus attenuates any single-channel
    catastrophic rail/sensor excursion `dV_fault` by `1/(N + 1)` in voltage and `1/(N + 1)²`
    in squared error energy (`9×` for 3-branch TMR, `100×` for 10-branch stock bus)."""
    r_v = Fraction(1_000, 1)
    g_v = Fraction(1) / r_v
    v_nom = Fraction(5, 2)
    dv_fault = Fraction(12, 5)

    for n_extra in (2, 3, 4, 9):
        m_branches = n_extra + 1
        for k_fault in range(m_branches):
            v_channels = [
                v_nom + (dv_fault if idx == k_fault else Fraction(0))
                for idx in range(m_branches)
            ]
            v_vote = _p2_solve_exact_linear(
                [[m_branches * g_v]],
                [sum((g_v * v_i for v_i in v_channels), Fraction(0))],
                Fraction(0),
            )[0]

            err_v = v_vote - v_nom
            assert err_v == dv_fault / m_branches
            assert err_v * err_v == (dv_fault * dv_fault) / (m_branches * m_branches)

            if m_branches == 3:
                assert err_v == dv_fault / 3
                assert err_v * err_v == (dv_fault * dv_fault) / 9
            if m_branches == 10:
                assert err_v * err_v == (dv_fault * dv_fault) / 100


# =============================================================================
# Part I (`T186.41–T186.45`): Ratio-Matched Analog, Twin-T, In-Amp & Bridges
# =============================================================================


def test_t186_41_charge_redistribution_unit_capacitor_array_exact_dac_and_parasitic_insensitivity() -> None:
    """T186.41: Unit-capacitor stock array `w_k * C_u` achieves exact batch-sheet-capacitance
    cancellation `V_out = (W_code / W_tot)*V_ref` at `C_par = 0`, and virtual-ground charge
    integration (`V_top = 0`) onto `w_fb * C_u` achieves `V_amp = (-W_code / w_fb)*V_ref`
    completely immune to both `C_u` drift and arbitrary nonlinear top-plate `C_par(V_top)`."""
    weights = [1, 1, 2, 4, 8, 16]
    bits = [0, 1, 0, 1, 1, 1]
    w_tot = sum(weights)
    w_code = sum(w * b for w, b in zip(weights, bits))
    assert (w_code, w_tot) == (29, 32)
    v_ref = Fraction(5, 2)

    for c_u in (Fraction(1, 1_000_000_000_000), Fraction(137, 100_000_000_000_000)):
        for c_par in (Fraction(0), Fraction(1, 5_000_000_000_000)):
            c_sum = sum((Fraction(w) * c_u for w in weights), Fraction(0)) + c_par
            q_in = sum((Fraction(w * b) * c_u * v_ref for w, b in zip(weights, bits)), Fraction(0))
            v_out = q_in / c_sum
            assert v_out == ((Fraction(w_code) * c_u) / (Fraction(w_tot) * c_u + c_par)) * v_ref
            if c_par == 0:
                assert v_out == Fraction(w_code, w_tot) * v_ref

    w_fb = 16
    for c_u in (Fraction(8, 10), Fraction(1), Fraction(13, 10)):
        for c_par_nl_at_zero in (Fraction(0), Fraction(7, 10), Fraction(25)):
            v_top = Fraction(0)
            lhs_known = (
                sum((Fraction(w) * c_u * (v_top - Fraction(b) * v_ref) for w, b in zip(weights, bits)), Fraction(0))
                + c_par_nl_at_zero * v_top
            )
            v_amp = (Fraction(w_fb) * c_u * v_top + lhs_known) / (Fraction(w_fb) * c_u)
            assert v_amp == Fraction(-w_code, w_fb) * v_ref


def test_t186_42_twin_t_single_sku_rc_notch_exact_zero_transmission_synthesis() -> None:
    """T186.42: Single-SKU Twin-T notch (`3 × R_s`, `3 × C_s`: low-pass `(R_s, R_s, 2*C_s)` ||
    high-pass `(C_s, C_s, R_s/2)`) satisfies `Y21_low(ω0) + Y21_high(ω0) == 0` at
    `ω0 = 1/(R_s*C_s)` and forces exact `V_out(ω0) == 0` in full 3-node complex MNA."""
    r_s = Fraction(10_000, 1)
    c_s = Fraction(1, 100_000_000)
    omega_0 = Fraction(1) / (r_s * c_s)
    assert omega_0 == Fraction(10_000, 1)

    one_plus_j = _p2_ONE_C + _p2_I_C
    denom_low = _p2_c_rat(2 * r_s) * one_plus_j
    y21_low = _p2_ONE_C / denom_low
    y21_high = (_p2_I_C * _p2_I_C) / denom_low
    assert y21_high == -y21_low
    assert y21_low + y21_high == _p2_ZERO_C

    def solve_twin_t_mna(
        omega: Fraction, v_in_c: _p2_ComplexExt[Fraction], y_load_c: _p2_ComplexExt[Fraction]
    ) -> _p2_ComplexExt[Fraction]:
        g_s = _p2_c_rat(Fraction(1) / r_s)
        y_c = _p2_ComplexExt(Fraction(0), omega * c_s)
        two_c = _p2_c_rat(2)

        mat = [
            [two_c * g_s + two_c * y_c, _p2_ZERO_C, -g_s],
            [_p2_ZERO_C, two_c * y_c + two_c * g_s, -y_c],
            [-g_s, -y_c, g_s + y_c + y_load_c],
        ]
        rhs = [g_s * v_in_c, y_c * v_in_c, _p2_ZERO_C]
        _v_ml, _v_mh, v_out_sol = _p2_solve_exact_linear(mat, rhs, _p2_ZERO_C)
        return v_out_sol

    v_in = _p2_c_rat(5, -3)
    for y_load in (_p2_ZERO_C, _p2_c_rat(Fraction(1, 50_000), Fraction(1, 100_000))):
        assert solve_twin_t_mna(omega_0, v_in, y_load) == _p2_ZERO_C

    h_dc_near = solve_twin_t_mna(omega_0 / 100, _p2_ONE_C, _p2_ZERO_C)
    h_hf_near = solve_twin_t_mna(omega_0 * 100, _p2_ONE_C, _p2_ZERO_C)
    assert h_dc_near.norm_sq() > Fraction(95, 100)
    assert h_hf_near.norm_sq() > Fraction(95, 100)


def test_t186_43_three_opamp_instrumentation_bridge_cmrr_invariance_to_gain_resistor_tolerance() -> None:
    """T186.43: 3-op-amp instrumentation amplifier achieves differential gain
    `1 + 2*R_f / R_g` while Stage 1 passes pure common-mode `V_p = V_n = V_cm` at exact
    `1.000000` unity (`I_Rg = 0`) regardless of arbitrary `R_g` tolerance AND mismatched
    `R_f1 != R_f2`, yielding `V_diff == 0` through a ratio-matched unit-stock Stage 2."""
    r_g = Fraction(1_000, 1)
    r_f = Fraction(24_500, 1)
    r_u = Fraction(10_000, 1)

    def solve_3opamp_inamp(
        v_p: Fraction,
        v_n: Fraction,
        rg_actual: Fraction,
        rf1_actual: Fraction,
        rf2_actual: Fraction,
    ) -> tuple[Fraction, Fraction, Fraction]:
        z = Fraction(0)
        mat = [
            [rg_actual, z, z, z, z],
            [-rf1_actual, Fraction(1), z, z, z],
            [rf2_actual, z, Fraction(1), z, z],
            [z, Fraction(-1), z, Fraction(2), z],
            [z, z, Fraction(1), Fraction(-2), Fraction(1)],
        ]
        rhs = [v_p - v_n, v_p, v_n, z, z]
        i_rg, v_out1, v_out2, _v_sub, v_diff = _p2_solve_exact_linear(mat, rhs, z)
        return i_rg, v_out1, v_out2 + (v_diff - v_out2)

    for vp, vn in [(Fraction(3, 100), Fraction(-1, 100)), (Fraction(125, 100), Fraction(121, 100))]:
        _irg, _vo1, v_diff = solve_3opamp_inamp(vp, vn, r_g, r_f, r_f)
        assert v_diff == (Fraction(1) + (2 * r_f) / r_g) * (vp - vn) == Fraction(50) * (vp - vn)

    for v_cm in (Fraction(-10), Fraction(0), Fraction(5, 2), Fraction(12)):
        for delta_rg in (Fraction(-250), Fraction(0), Fraction(333)):
            for rf1_mis, rf2_mis in [(Fraction(24_500), Fraction(24_500)), (Fraction(19_700), Fraction(31_200))]:
                i_rg, v_out1, v_diff = solve_3opamp_inamp(
                    v_cm, v_cm, r_g + delta_rg, rf1_mis, rf2_mis
                )
                assert i_rg == Fraction(0)
                assert v_out1 == v_cm
                assert v_diff == Fraction(0)
                assert r_u > 0


def test_t186_44_equal_component_sallen_key_single_sku_butterworth_oneshot_synthesis() -> None:
    """T186.44: Equal-R, equal-C single-SKU Sallen-Key low-pass (`R1=R2=R_s`, `C1=C2=C_s`,
    gain `K = 1 + R_b/R_a`) orthogonally decouples `ω0 = 1/(R_s*C_s)` from `Q = 1/(3 - K)`,
    achieves exact rational `Q = 2/3` from `1:2` unit stock, is strictly Hurwitz iff `K < 3`,
    and satisfies `|H(j*ω0)|² = Q²`."""
    r_s = Fraction(10_000, 1)
    c_s = Fraction(1, 100_000_000)
    tau = r_s * c_s
    omega_0 = Fraction(1) / tau

    r_u = Fraction(10_000, 1)
    k_1to2 = Fraction(1) + r_u / (2 * r_u)
    q_1to2 = Fraction(1) / (Fraction(3) - k_1to2)
    assert k_1to2 == Fraction(3, 2) and q_1to2 == Fraction(2, 3)

    k_bw = Fraction(1) + Fraction(586, 1000)
    q_bw = Fraction(1) / (Fraction(3) - k_bw)
    assert k_bw < 3 and abs(float(q_bw) - (1.0 / math.sqrt(2.0))) < 2e-4

    for k_gain in (Fraction(1), k_1to2, k_bw, Fraction(5, 2)):
        q_val = Fraction(1) / (Fraction(3) - k_gain)
        for s_val in (Fraction(-5000), Fraction(0), Fraction(2500)):
            d_tau = (tau * s_val) ** 2 + (Fraction(3) - k_gain) * (tau * s_val) + Fraction(1)
            d_std = (s_val / omega_0) ** 2 + (Fraction(1) / q_val) * (s_val / omega_0) + Fraction(1)
            assert d_tau == d_std

        for re_s in (Fraction(0), Fraction(100), Fraction(10_000)):
            for im_s in (Fraction(-15_000), Fraction(0), Fraction(10_000)):
                z = _p2_ComplexExt(re_s, im_s)
                tz = _p2_c_rat(tau) * z
                d_c = tz * tz + _p2_c_rat(Fraction(3) - k_gain) * tz + _p2_ONE_C
                assert d_c != _p2_ZERO_C

        roots_sk = np.roots([float(tau * tau), float((3 - k_gain) * tau), 1.0])
        assert np.max(roots_sk.real) < 0.0

        z_corner = _p2_ComplexExt(Fraction(0), omega_0)
        tz_c = _p2_c_rat(tau) * z_corner
        d_corner = tz_c * tz_c + _p2_c_rat(Fraction(3) - k_gain) * tz_c + _p2_ONE_C
        assert d_corner == _p2_ComplexExt(Fraction(0), Fraction(3) - k_gain)
        h_corner = _p2_ONE_C / d_corner
        assert h_corner.norm_sq() == q_val * q_val


def test_t186_45_maxwell_wien_bridge_inductance_from_capacitive_stock_frequency_independence() -> None:
    """T186.45: Maxwell-Wien 4-arm AC bridge (`Z_1 = r_x + j*ω*L_x`, `Z_2 = R_2`, `Z_3 = R_3`,
    `Y_4 = 1/R_4 + j*ω*C_4`) balances (`V_A == V_B`) iff `r_x = R_2*R_3/R_4` and
    `L_x = R_2*R_3*C_4`, holding simultaneously across ALL frequencies `ω`, with `Q_L = Q_C`
    and exact unit-modulus gyrator-capacitor all-pass bridge response."""
    r2 = Fraction(1_000, 1)
    r3 = Fraction(1_000, 1)
    r4 = Fraction(20_000, 1)
    c4 = Fraction(1, 10_000_000)

    rx_bal = (r2 * r3) / r4
    lx_bal = r2 * r3 * c4
    assert (rx_bal, lx_bal) == (Fraction(50), Fraction(1, 10))

    v_exc = _p2_c_rat(10, -4)

    def bridge_nodes(
        rx: Fraction, lx: Fraction, omega: Fraction
    ) -> tuple[_p2_ComplexExt[Fraction], _p2_ComplexExt[Fraction]]:
        z1 = _p2_ComplexExt(rx, omega * lx)
        z2 = _p2_c_rat(r2)
        z3 = _p2_c_rat(r3)
        y4 = _p2_ComplexExt(Fraction(1) / r4, omega * c4)
        v_a = (z3 / (z1 + z3)) * v_exc
        v_b = (_p2_ONE_C / (_p2_ONE_C + z2 * y4)) * v_exc
        return v_a, v_b

    for omega in (Fraction(1), Fraction(377), Fraction(6283), Fraction(1_000_000)):
        va, vb = bridge_nodes(rx_bal, lx_bal, omega)
        assert va == vb
        q_l = (omega * lx_bal) / rx_bal
        q_c = omega * r4 * c4
        assert q_l == q_c

        assert bridge_nodes(rx_bal + Fraction(1), lx_bal, omega)[0] != vb
        assert bridge_nodes(rx_bal, lx_bal + Fraction(1, 1000), omega)[0] != vb

        r0 = Fraction(1_000)
        rg = Fraction(1_000)
        z_gyr_l = _p2_ComplexExt(Fraction(0), omega * (rg * rg * c4))
        h_allpass = (_p2_c_rat(r0) - z_gyr_l) / (_p2_c_rat(r0) + z_gyr_l)
        assert h_allpass.norm_sq() == Fraction(1)


# =============================================================================
# Part J (`T186.46–T186.50`): One-Shot Stock Compiler Functor, Base Change & Capstone
# =============================================================================


def test_t186_46_declarative_circuit_spec_ecategory_and_oneshot_stock_compiler_efunctor() -> None:
    """T186.46: Declarative specification category `SpecECat` (`gain` multiplies, `bom_budget`
    adds) and compiled matched stock 2-port category `StockNetECat` (Redheffer star) form
    exact categories, and `CompileStock` satisfies `map_id`, `map_comp`, constant-resistance
    `z_bridge * z_shunt == R0²`, and isomorphism preservation."""
    r0 = Fraction(50, 1)
    id_spec = _p2_SpecHom(Fraction(1), Fraction(0))
    f1 = _p2_SpecHom(Fraction(1, 2), Fraction(12, 100))
    f2 = _p2_SpecHom(Fraction(2, 3), Fraction(18, 100))
    f3 = _p2_SpecHom(Fraction(3, 5), Fraction(25, 100))

    assert _p2_spec_comp(id_spec, f1) == f1
    assert _p2_spec_comp(f1, id_spec) == f1
    assert _p2_spec_comp(_p2_spec_comp(f1, f2), f3) == _p2_spec_comp(f1, _p2_spec_comp(f2, f3))

    comp_id = _p2_compile_stock_map(r0, id_spec)
    assert comp_id.s_mat == _p2_scatter_id(Fraction(0), Fraction(1))
    assert comp_id.z_bridge == Fraction(0) and comp_id.bom_cost == Fraction(0)

    c_f1 = _p2_compile_stock_map(r0, f1)
    c_f2 = _p2_compile_stock_map(r0, f2)
    c_f3 = _p2_compile_stock_map(r0, f3)
    c_12_direct = _p2_compile_stock_map(r0, _p2_spec_comp(f1, f2))
    c_12_star = _p2_stock_net_comp(c_f1, c_f2)

    assert c_12_direct.s_mat == c_12_star.s_mat
    assert c_12_direct.bom_cost == c_12_star.bom_cost == Fraction(30, 100)
    assert c_12_direct.s_mat.s11 == Fraction(0) and c_12_direct.s_mat.s22 == Fraction(0)
    assert c_12_direct.s_mat.s21 == f2.gain * f1.gain == Fraction(1, 3)

    lhs_3 = _p2_stock_net_comp(_p2_stock_net_comp(c_f1, c_f2), c_f3)
    rhs_3 = _p2_stock_net_comp(c_f1, _p2_stock_net_comp(c_f2, c_f3))
    assert lhs_3 == rhs_3

    for c_stage in (c_f1, c_f2, c_f3, c_12_direct):
        assert c_stage.z_bridge * c_stage.z_shunt == r0 * r0

    iso_fwd = _p2_SpecHom(Fraction(1, 2), Fraction(0))
    iso_inv = _p2_SpecHom(Fraction(2, 1), Fraction(0))
    net_fwd = _p2_compile_stock_map(r0, iso_fwd)
    net_inv = _p2_compile_stock_map(r0, iso_inv)
    assert _p2_redheffer_star(net_fwd.s_mat, net_inv.s_mat, Fraction(1)) == _p2_scatter_id(
        Fraction(0), Fraction(1)
    )
    assert _p2_redheffer_star(net_inv.s_mat, net_fwd.s_mat, Fraction(1)) == _p2_scatter_id(
        Fraction(0), Fraction(1)
    )


def test_t186_47_oneshot_compiler_soundness_zero_iteration_exact_realization_theorem() -> None:
    """T186.47: Pass-1 zero-iteration Bridged-T stock compiler realizes arbitrary rational
    attenuation `g_spec ∈ (0, 1)` from single-SKU stock `R_stock` (`Z1 = (p/q)*R_stock`,
    `Z2 = (q/p)*(R0²/R_stock)`), satisfying all 5 Ohm laws and 3 nodal KCL equations with
    `Z_in == R0` (`Γ_in == 0`) and `V_out / V_in == g_spec` on the first pass."""
    r0 = Fraction(50, 1)
    r_stock = Fraction(100, 1)

    for g_spec in (Fraction(1, 2), Fraction(2, 5), Fraction(3, 8), Fraction(5, 6)):
        ratio = ((r0 * (Fraction(1) - g_spec)) / g_spec) / r_stock
        p_int, q_int = ratio.numerator, ratio.denominator
        assert p_int >= 1 and q_int >= 1

        z1 = Fraction(p_int, q_int) * r_stock
        z2 = Fraction(q_int, p_int) * ((r0 * r0) / r_stock)
        assert z1 > 0 and z2 > 0
        assert z1 * z2 == r0 * r0
        assert _p2_nof_bridged_t_zin(r0, z1, z2) == r0
        assert r0 / (r0 + z1) == g_spec

        i_in = Fraction(7, 5)
        g0 = Fraction(1) / r0
        g1 = Fraction(1) / z1
        g2 = Fraction(1) / z2

        mna_bt = [
            [g0 + g1, -g0, -g1],
            [-g0, 2 * g0 + g2, -g0],
            [-g1, -g0, g0 + g1 + g0],
        ]
        v_in, v_mid, v_out = _p2_solve_exact_linear(
            mna_bt, [i_in, Fraction(0), Fraction(0)], Fraction(0)
        )

        i_left = g0 * (v_in - v_mid)
        i_right = g0 * (v_mid - v_out)
        i_bridge = g1 * (v_in - v_out)
        i_shunt = g2 * v_mid
        i_load = g0 * v_out

        assert i_in == i_left + i_bridge
        assert i_left == i_shunt + i_right
        assert i_bridge + i_right == i_load
        assert v_mid == v_out and i_right == Fraction(0)
        assert v_in / i_in == r0
        assert v_out / v_in == g_spec


def test_t186_48_certified_out_of_the_box_benchtop_error_budget_composition_theorem() -> None:
    """T186.48: Out-of-the-box Pass-1 benchtop error budget composes `e_esr = 0` (via
    `R_pad = R0 - r_raw > 0`), `e_quant = 0` (exact rational unit-stock synthesis), and
    stationary-point quadratic tolerance shielding `1 - 4*(1 + δ_s)/(2 + δ_s)² = δ_s²/(2 + δ_s)² <= δ²`."""
    r0 = Fraction(50, 1)
    r_raw = Fraction(7, 4)
    r_pad = r0 - r_raw
    assert r_pad > 0 and r_raw + r_pad == r0
    e_esr = abs((r_raw + r_pad) - r0)
    e_quant = Fraction(0)
    assert e_esr == Fraction(0)

    for delta in (Fraction(1, 100), Fraction(1, 20)):
        c_coeffs = [Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
        eps_spec = Fraction(12, 1000)
        assert sum(c_coeffs, Fraction(0)) * (delta * delta) <= eps_spec

        stage_samples = [-delta, -delta / 2, Fraction(0), delta * Fraction(3, 4), delta]
        for ds in stage_samples:
            assert abs(ds) <= delta
            err_power = Fraction(1) - (4 * (Fraction(1) + ds)) / ((Fraction(2) + ds) ** 2)
            assert err_power == (ds * ds) / ((Fraction(2) + ds) ** 2)
            assert Fraction(0) <= err_power <= delta * delta

        chosen_deltas = [-delta, delta / 3, -delta * Fraction(4, 5), delta]
        stage_errs = [
            Fraction(1) - (4 * (Fraction(1) + ds)) / ((Fraction(2) + ds) ** 2)
            for ds in chosen_deltas
        ]
        e_total = e_esr + e_quant + sum(stage_errs, Fraction(0))
        assert Fraction(0) <= e_total <= sum(c_coeffs, Fraction(0)) * (delta * delta) <= eps_spec


def test_t186_49_base_change_universal_synthesis_across_ordered_complex_and_gf5_fields() -> None:
    """T186.49: Universal `FieldHom` base-change functoriality preserves constant-resistance
    Bridged-T duality `Z1*Z2 = R0²`, `nofBridgedTZin == φ(R0)`, full 5-branch/3-node
    `BridgedTState` solutions, Wheatstone bridge balance, and Redheffer `s21` across
    `Fraction -> Fraction`, `Fraction -> ComplexExt(Fraction)`, and `ℚ_(5) -> GF5`."""
    r0_q = Fraction(6, 1)
    z1_q = Fraction(12, 1)
    z2_q = Fraction(3, 1)
    assert z1_q * z2_q == r0_q * r0_q

    i_in_q = Fraction(2, 1)
    v_in_q = r0_q * i_in_q
    v_out_q = (r0_q / (r0_q + z1_q)) * v_in_q
    v_mid_q = v_out_q
    i_left_q = (v_in_q - v_mid_q) / r0_q
    i_right_q = Fraction(0)
    i_bridge_q = (v_in_q - v_out_q) / z1_q
    i_shunt_q = v_mid_q / z2_q
    i_load_q = v_out_q / r0_q

    w1_q, w2_q, w3_q, w4_q = Fraction(4), Fraction(6), Fraction(6), Fraction(9)
    assert w1_q * w4_q == w2_q * w3_q

    s_a_q = _p2_Scatter2Port(Fraction(1, 3), Fraction(2, 3), Fraction(3, 4), Fraction(1, 2))
    s_b_q = _p2_Scatter2Port(Fraction(1, 2), Fraction(4, 3), Fraction(2, 3), Fraction(1, 4))
    star_q = _p2_redheffer_star(s_a_q, s_b_q, Fraction(1))

    def verify_field_hom(
        phi: Callable[[Fraction], _p2_T], zero: _p2_T, one: _p2_T
    ) -> None:
        r0_k, z1_k, z2_k = phi(r0_q), phi(z1_q), phi(z2_q)
        assert z1_k * z2_k == r0_k * r0_k  # type: ignore[operator]
        node_k = _p2_bridged_t_node_expr(r0_k, z1_k, z2_k)
        assert node_k == phi(_p2_bridged_t_node_expr(r0_q, z1_q, z2_q))
        assert node_k != zero
        assert _p2_nof_bridged_t_zin(r0_k, z1_k, z2_k) == r0_k

        vin_k, vmid_k, vout_k = phi(v_in_q), phi(v_mid_q), phi(v_out_q)
        iin_k, il_k, ir_k = phi(i_in_q), phi(i_left_q), phi(i_right_q)
        ib_k, ish_k, ild_k = phi(i_bridge_q), phi(i_shunt_q), phi(i_load_q)
        assert vin_k - vmid_k == r0_k * il_k  # type: ignore[operator]
        assert vmid_k - vout_k == r0_k * ir_k  # type: ignore[operator]
        assert vin_k - vout_k == z1_k * ib_k  # type: ignore[operator]
        assert vmid_k == z2_k * ish_k  # type: ignore[operator]
        assert vout_k == r0_k * ild_k  # type: ignore[operator]
        assert iin_k == il_k + ib_k  # type: ignore[operator]
        assert il_k == ish_k + ir_k  # type: ignore[operator]
        assert ib_k + ir_k == ild_k  # type: ignore[operator]
        assert vin_k == r0_k * iin_k  # type: ignore[operator]

        assert phi(w1_q) * phi(w4_q) == phi(w2_q) * phi(w3_q)  # type: ignore[operator]

        sa_k = _p2_Scatter2Port(phi(s_a_q.s11), phi(s_a_q.s12), phi(s_a_q.s21), phi(s_a_q.s22))
        sb_k = _p2_Scatter2Port(phi(s_b_q.s11), phi(s_b_q.s12), phi(s_b_q.s21), phi(s_b_q.s22))
        star_k = _p2_redheffer_star(sa_k, sb_k, one)
        assert phi(star_q.s21) == star_k.s21

    verify_field_hom(lambda x: x, Fraction(0), Fraction(1))
    verify_field_hom(lambda x: _p2_c_rat(x), _p2_ZERO_C, _p2_ONE_C)
    verify_field_hom(_p2_GF5.coerce, _p2_GF5(0), _p2_GF5(1))

    assert _p2_GF5(2) * _p2_GF5(3) == _p2_GF5(1) * _p2_GF5(1)
    assert _p2_bridged_t_node_expr(_p2_GF5(1), _p2_GF5(2), _p2_GF5(3)) == _p2_GF5(4) != _p2_GF5(0)
    assert _p2_nof_bridged_t_zin(_p2_GF5(1), _p2_GF5(2), _p2_GF5(3)) == _p2_GF5(1)


def test_t186_50_fifty_theorem_categorical_stock_oneshot_synthesis_grand_capstone() -> None:
    """T186.50: Eight-pillar Module 186 grand capstone unifying matched Redheffer cascades,
    single-SKU Euclidean Cauer synthesis, all-frequency lossy-LC ESR pre-absorption, `> 84×`
    stationary-point `±5%` tolerance shielding (`1/1681`), Kron `N`-terminal star-to-clique
    `O(N)` compression, active gyrators + `> 100×` Wilson mirrors, Brune-Cayley passivity +
    critical damping, and Moore-Shannon + Boucherot + `GF5` 4-phase NTT synthesis."""
    r0 = Fraction(50, 1)
    r_s = Fraction(100, 1)

    g1, h1 = Fraction(1, 2), Fraction(1, 2)
    g2, h2 = Fraction(3, 5), Fraction(3, 5)
    s_12 = _p2_redheffer_star(
        _p2_Scatter2Port(Fraction(0), h1, g1, Fraction(0)),
        _p2_Scatter2Port(Fraction(0), h2, g2, Fraction(0)),
        Fraction(1),
    )
    assert s_12 == _p2_Scatter2Port(Fraction(0), h1 * h2, g1 * g2, Fraction(0))

    for q_int, d_int in [(2, 3), (5, 7), (11, 4)]:
        q_f, d_f = Fraction(q_int), Fraction(d_int)
        assert (q_f * r_s) + (r_s / d_f) == ((q_f * d_f + 1) / d_f) * r_s

    r0_c = _p2_c_rat(r0)
    for x_val in (Fraction(-250), Fraction(-1), Fraction(7), Fraction(50), Fraction(12_000)):
        jx = _p2_ComplexExt(Fraction(0), x_val)
        z_l = r0_c + jx
        z_c = r0_c + (r0_c * r0_c) / jx
        assert z_l + z_c != _p2_ZERO_C
        assert (z_l * z_c) / (z_l + z_c) == r0_c

    err_5pct = Fraction(1) - (4 * (Fraction(1) + Fraction(1, 20))) / (
        (Fraction(2) + Fraction(1, 20)) ** 2
    )
    assert err_5pct == Fraction(1, 1681)
    assert Fraction(84) * err_5pct == Fraction(84, 1681) < Fraction(1, 20)

    g_star_unit = Fraction(3, 10)
    for n_terms in range(4, 10):
        assert n_terms < (n_terms * (n_terms - 1)) // 2
        v_pins = [Fraction((3 * k * k - 5 * k + 1), 4) for k in range(n_terms)]
        v_center = sum(v_pins, Fraction(0)) / n_terms
        e_star = sum((g_star_unit * ((v_k - v_center) ** 2) for v_k in v_pins), Fraction(0))
        g_edge = g_star_unit / n_terms
        e_clique = sum(
            (
                g_edge * ((v_pins[i] - v_pins[j]) ** 2)
                for i in range(n_terms)
                for j in range(i + 1, n_terms)
            ),
            Fraction(0),
        )
        assert e_star == e_clique

    l_gyr = Fraction(1_000) * Fraction(1_000) * Fraction(1, 10_000_000)
    assert l_gyr == Fraction(1, 10) > 0
    for beta_val in (Fraction(100), Fraction(150), Fraction(250)):
        err_w = Fraction(2) / (beta_val * beta_val + 2 * beta_val + 2)
        err_n = Fraction(2) / (beta_val + 2)
        assert Fraction(100) * err_w < err_n

    z_passive = _p2_c_rat(35, -90)
    gamma_p = (z_passive - r0_c) / (z_passive + r0_c)
    assert gamma_p.norm_sq() <= Fraction(1)
    c_damp = Fraction(1, 100_000)
    assert (2 * r0) ** 2 - 4 * (((r0 * r0) * c_damp) / c_damp) == Fraction(0)

    assert (r_s / 2) + (r_s / 2) == r_s
    x0_c = _p2_ComplexExt(Fraction(0), Fraction(50))
    yc_b = _p2_ONE_C / (-x0_c)
    bouch_mat = [
        [_p2_ONE_C, _p2_ZERO_C, x0_c, _p2_ZERO_C],
        [-yc_b, _p2_ZERO_C, _p2_ONE_C, -_p2_ONE_C],
        [_p2_ONE_C, -_p2_ONE_C, _p2_ZERO_C, -x0_c],
        [_p2_ZERO_C, _p2_ONE_C, _p2_ZERO_C, _p2_ZERO_C],
    ]
    _, _, i_in_short, i_load_short = _p2_solve_exact_linear(
        bouch_mat, [_p2_c_rat(100), _p2_ZERO_C, _p2_ZERO_C, _p2_ZERO_C], _p2_ZERO_C
    )
    assert i_in_short == _p2_ZERO_C
    assert i_load_short == -_p2_I_C * (_p2_c_rat(100) / _p2_c_rat(50))

    assert _p2_GF5(1) + _p2_GF5(2) + _p2_GF5(4) + _p2_GF5(3) == _p2_GF5(0)
    assert _p2_GF5(2) ** 4 == _p2_GF5(1)
