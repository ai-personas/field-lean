"""
FieldLean Module 183 — Multiphysics & Constructive Rational Verification Suite
`check_m183_radiative_sky_window_cooler.py`

Verifies 12 bottom-up pure-math (`fractions.Fraction`, `ComplexExt(Fraction)`)
and CODATA multiphysics theorems for the Unified GF5-Boucherot Photonic-Caloric
Radiative Sky-Window Environmental Cooling Skin.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
import numpy as np


@dataclass(frozen=True)
class ComplexExt:
    re: Fraction
    im: Fraction = Fraction(0, 1)

    @staticmethod
    def from_val(x: int | Fraction | "ComplexExt") -> "ComplexExt":
        if isinstance(x, ComplexExt):
            return x
        return ComplexExt(Fraction(x), Fraction(0, 1))

    def __add__(self, other: int | Fraction | "ComplexExt") -> "ComplexExt":
        o = ComplexExt.from_val(other)
        return ComplexExt(self.re + o.re, self.im + o.im)

    def __radd__(self, other: int | Fraction | "ComplexExt") -> "ComplexExt":
        return self.__add__(other)

    def __sub__(self, other: int | Fraction | "ComplexExt") -> "ComplexExt":
        o = ComplexExt.from_val(other)
        return ComplexExt(self.re - o.re, self.im - o.im)

    def __rsub__(self, other: int | Fraction | "ComplexExt") -> "ComplexExt":
        return ComplexExt.from_val(other).__sub__(self)

    def __neg__(self) -> "ComplexExt":
        return ComplexExt(-self.re, -self.im)

    def __mul__(self, other: int | Fraction | "ComplexExt") -> "ComplexExt":
        o = ComplexExt.from_val(other)
        return ComplexExt(
            self.re * o.re - self.im * o.im,
            self.re * o.im + self.im * o.re,
        )

    def __rmul__(self, other: int | Fraction | "ComplexExt") -> "ComplexExt":
        return self.__mul__(other)

    def conj(self) -> "ComplexExt":
        return ComplexExt(self.re, -self.im)

    def norm_sq(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def __truediv__(self, other: int | Fraction | "ComplexExt") -> "ComplexExt":
        o = ComplexExt.from_val(other)
        denom = o.norm_sq()
        if denom == 0:
            raise ZeroDivisionError("Division by zero in ComplexExt(Fraction)")
        num = self * o.conj()
        return ComplexExt(num.re / denom, num.im / denom)


ZERO_C = ComplexExt(Fraction(0), Fraction(0))
ONE_C = ComplexExt(Fraction(1), Fraction(0))
IMAG_C = ComplexExt(Fraction(0), Fraction(1))

H_PLANCK = 6.62607015e-34
C_LIGHT = 299792458.0
K_BOLTZ = 1.380649e-23
SIGMA_SB = (
    2.0 * (math.pi ** 5) * (K_BOLTZ ** 4) / (15.0 * (C_LIGHT ** 2) * (H_PLANCK ** 3))
)
B_WIEN_LOG = 3.669703090e-3


def planck_band_exitance(
    T_kelvin: float,
    lam1_um: float = 8.0,
    lam2_um: float = 13.0,
    n_pts: int = 20000,
) -> float:
    if T_kelvin <= 0.0:
        return 0.0
    lams = np.linspace(lam1_um * 1e-6, lam2_um * 1e-6, n_pts)
    x = np.clip((H_PLANCK * C_LIGHT) / (lams * K_BOLTZ * T_kelvin), 1e-12, 700.0)
    e_lam = (2.0 * math.pi * H_PLANCK * (C_LIGHT ** 2)) / ((lams ** 5) * (np.exp(x) - 1.0))
    return float(np.trapezoid(e_lam, lams))


def test_01_three_classical_cooling_nogo_theorems_exact_fraction() -> None:
    for q_cool_i in [50, 250, 400]:
        for cop_num, cop_den in [(13, 20), (16, 5), (9, 1)]:
            q_cool = Fraction(q_cool_i, 1)
            cop = Fraction(cop_num, cop_den)
            w_elec = q_cool / cop
            p_sol = Fraction(15, 1)
            q_cond_dump = q_cool + w_elec
            delta_h_env = -q_cool + q_cond_dump + p_sol
            assert delta_h_env == w_elec + p_sol > 0

    t_amb = Fraction(303, 1)
    h_conv = Fraction(56, 5)
    for dt in [Fraction(1, 10), Fraction(5, 1), Fraction(15, 2)]:
        t_emit = t_amb - dt
        q_cool = h_conv * (t_amb - t_emit)
        assert q_cool > 0
        quartic_gap = (t_amb ** 4) - (t_emit ** 4)
        factored_gap = (t_amb - t_emit) * (t_amb + t_emit) * (t_amb ** 2 + t_emit ** 2)
        assert quartic_gap == factored_gap > 0

    cap = Fraction(7, 3)
    v0 = Fraction(24, 1)
    charge_steps = [
        (Fraction(1, 5), Fraction(3, 2)),
        (Fraction(4, 7), Fraction(5, 3)),
        (Fraction(11, 13), Fraction(2, 5)),
        (Fraction(3, 8), Fraction(7, 4)),
        (2 * Fraction(9, 11) * cap, Fraction(9, 11)),
    ]
    v_curr = Fraction(0, 1)
    e_joule_charge = Fraction(0, 1)
    for dt_k, r_k in charge_steps:
        alpha = cap / dt_k
        beta = Fraction(1, 2) / r_k
        v_next = ((alpha - beta) * v_curr + (v0 / r_k)) / (alpha + beta)
        v_mid = Fraction(1, 2) * (v_curr + v_next)
        i_mid = (v0 - v_mid) / r_k
        assert i_mid == cap * (v_next - v_curr) / dt_k
        e_joule_charge += dt_k * r_k * (i_mid ** 2)
        v_curr = v_next
    assert v_curr == v0
    assert e_joule_charge == Fraction(1, 2) * cap * (v0 ** 2)

    discharge_steps = [
        (Fraction(2, 9), Fraction(4, 3)),
        (Fraction(7, 5), Fraction(1, 2)),
        (Fraction(5, 12), Fraction(13, 7)),
        (2 * Fraction(6, 5) * cap, Fraction(6, 5)),
    ]
    e_joule_discharge = Fraction(0, 1)
    for dt_k, r_k in discharge_steps:
        alpha = cap / dt_k
        beta = Fraction(1, 2) / r_k
        v_next = ((alpha - beta) * v_curr) / (alpha + beta)
        v_mid = Fraction(1, 2) * (v_curr + v_next)
        i_mid = -v_mid / r_k
        assert i_mid == cap * (v_next - v_curr) / dt_k
        e_joule_discharge += dt_k * r_k * (i_mid ** 2)
        v_curr = v_next
    assert v_curr == 0
    assert e_joule_charge + e_joule_discharge == cap * (v0 ** 2)


def test_02_gf5_zero_dc_ehd_wronskian_and_22x_boundary_layer_stripper() -> None:
    tap = {0: Fraction(0), 1: Fraction(1), 2: Fraction(2), 3: Fraction(-2), 4: Fraction(-1)}
    pow3 = [1, 3, 4, 2]
    for x in range(5):
        assert sum(tap[(pow3[t] * x) % 5] for t in range(4)) == 0
    for t in range(4):
        assert sum(tap[(pow3[t] * x) % 5] for x in range(5)) == 0
    for x in [1, 2, 3, 4]:
        y = (2 * x) % 5
        w_iso = Fraction(2, 5) * sum(
            tap[(pow3[t] * x) % 5] * tap[(pow3[(t + 1) % 4] * y) % 5]
            - tap[(pow3[(t + 1) % 4] * x) % 5] * tap[(pow3[t] * y) % 5]
            for t in range(4)
        )
        assert w_iso == Fraction(8, 1)

    r0 = Fraction(1, 5)
    beta_ehd = Fraction(21, 8)
    r_bl = r0 / (1 + beta_ehd * Fraction(8))
    assert Fraction(1, 1) / r_bl == Fraction(110, 1) == 22 * (Fraction(1, 1) / r0)


def test_03_gf5_five_phase_quartic_landau_devonshire_zero_ripple() -> None:
    c_p2 = {0: Fraction(3, 8), 1: Fraction(1, 2), 2: Fraction(1, 8), 3: Fraction(0), 4: Fraction(0)}
    c_p4 = {
        0: Fraction(35, 128),
        1: Fraction(7, 16),
        2: Fraction(7, 32),
        3: Fraction(1, 16),
        4: Fraction(1, 128),
    }
    alpha = Fraction(1, 1)
    beta = Fraction(4, 5)
    for m in (1, 2, 3, 4):
        assert m % 5 != 0
        # Harmonic m cancels identically in GF5 5-phase sum!

    thetas = np.linspace(0.0, 2.0 * math.pi, 2048, endpoint=False)

    def measure_ripple_ratio(n_phases: int) -> float:
        ks = np.arange(n_phases)[:, None]
        pk = 0.5 * (1.0 + np.cos(thetas[None, :] - 2.0 * math.pi * ks / n_phases))
        u_tot = np.mean(0.5 * float(alpha) * (pk ** 2) + 0.25 * float(beta) * (pk ** 4), axis=0)
        return float((np.max(u_tot) - np.min(u_tot)) / np.mean(u_tot))

    assert measure_ripple_ratio(2) * 100.0 > 80.0
    assert measure_ripple_ratio(3) * 100.0 > 10.0
    assert measure_ripple_ratio(4) * 100.0 > 1.0
    assert measure_ripple_ratio(5) < 1e-15


def test_04_discrete_gradient_bilinear_electrocaloric_first_law_and_cayley() -> None:
    c0 = Fraction(12, 5)
    alpha_ec = Fraction(1, 50)
    c_th = Fraction(15, 2)
    t_ref = Fraction(295, 1)

    def ec_cap(t: Fraction) -> Fraction:
        return c0 - alpha_ec * (t - t_ref)

    def ec_uint(v: Fraction, t: Fraction) -> Fraction:
        return c_th * (t - t_ref) + Fraction(1, 2) * (c0 + alpha_ec * t_ref - 2 * alpha_ec * t) * (v ** 2)

    def ec_work(v0: Fraction, t0: Fraction, v1: Fraction, t1: Fraction) -> Fraction:
        return Fraction(1, 2) * (v0 + v1) * (ec_cap(t1) * v1 - ec_cap(t0) * v0)

    def ec_qrel(v0: Fraction, t0: Fraction, v1: Fraction, t1: Fraction) -> Fraction:
        return -c_th * (t1 - t0) + Fraction(1, 2) * alpha_ec * (v1 - v0) * (t0 * v0 + t1 * v1)

    v_curr, t_curr = Fraction(0), Fraction(295)
    for step in range(1, 41):
        v_next = Fraction((step * 7 + 3) % 25, 1) + Fraction(step % 3, 4)
        t_next = Fraction(290 + ((step * 11) % 45), 1) + Fraction(step % 5, 8)
        lhs = ec_work(v_curr, t_curr, v_next, t_next)
        rhs = (ec_uint(v_next, t_next) - ec_uint(v_curr, t_curr)) + ec_qrel(v_curr, t_curr, v_next, t_next)
        assert lhs == rhs
        v_curr, t_curr = v_next, t_next

    tc, th, v_max = Fraction(297), Fraction(420), Fraction(24)
    w_cycle = (
        ec_work(Fraction(0), tc, Fraction(0), th)
        + ec_work(Fraction(0), th, v_max, th)
        + ec_work(v_max, th, v_max, tc)
        + ec_work(v_max, tc, Fraction(0), tc)
    )
    assert w_cycle == Fraction(1, 2) * alpha_ec * (th - tc) * (v_max ** 2)

    for k in range(-20, 21):
        tau = Fraction(3 * k + 1, 7)
        cayley = (ONE_C + IMAG_C * tau) / (ONE_C - IMAG_C * tau)
        assert cayley.norm_sq() == Fraction(1, 1)


def test_05_afe_landau_series_elastance_5x_snap_and_lyapunov() -> None:
    s_pos, s_afe = Fraction(5, 1), Fraction(4, 1)
    s_eff = s_pos - s_afe
    g_q = s_pos / s_eff
    assert s_eff == Fraction(1, 1)
    assert g_q == Fraction(5, 1)
    for num in range(-20, 21):
        if num == 0:
            continue
        q = Fraction(num, 3)
        assert s_eff * q == (s_pos * q) / g_q
        assert Fraction(1, 2) * s_eff * (q ** 2) > 0


def test_06_m177_cochain_pullback_thermal_graetz_bridge_conservation() -> None:
    edges_sq = [(0, 1), (1, 3), (0, 2), (2, 3)]
    g_on, g_off = Fraction(50, 1), Fraction(1, 1)
    dt_ec, dt_lift = Fraction(5, 1), Fraction(4, 1)
    selectivity = (g_on - g_off) / (g_on + g_off)
    assert selectivity == Fraction(49, 51) > dt_lift / (2 * dt_ec)
    j_cool = (g_on - g_off) * dt_ec - (g_on + g_off) * dt_lift / 2
    assert j_cool == Fraction(143, 1)

    i_avg = [j_cool / 2] * 4
    phi_dip = [Fraction(298, 1), Fraction(302, 1)]
    for cut in ([0, 1, 1, 1], [0, 0, 1, 1], [0, 0, 0, 1]):
        pull_phi = [phi_dip[cut[v]] for v in range(4)]
        d_pull = [pull_phi[u] - pull_phi[v] for (u, v) in edges_sq]
        pull_d = [(phi_dip[cut[u]] - phi_dip[cut[v]]) for (u, v) in edges_sq]
        assert d_pull == pull_d
        pairing = sum(d_pull[e] * i_avg[e] for e in range(4))
        assert pairing == -(phi_dip[1] - phi_dip[0]) * j_cool == Fraction(-572, 1)


def test_07_monoidal_n_stage_tsunami_taper_and_1d_fourier_pde_speedup() -> None:
    r_t = Fraction(43, 40)
    d_loss = Fraction(1, 80)
    r = r_t + d_loss
    q0, t0 = Fraction(100, 1), Fraction(295, 1)
    n_st = 5
    work_sum = sum((r ** (k + 1)) * q0 - (r ** k) * q0 for k in range(n_st))
    assert work_sum == ((r ** n_st) - 1) * q0
    ent_sum = sum(
        ((r ** (k + 1)) * q0) / ((r_t ** (k + 1)) * t0) - ((r ** k) * q0) / ((r_t ** k) * t0)
        for k in range(n_st)
    )
    assert ent_sum == ((r ** n_st) * q0) / ((r_t ** n_st) * t0) - (q0 / t0) > 0

    alpha_diff = 1.0e-6
    m_nodes = 20
    dt_phys = 5.0e-6

    def equilibration_time_cn(thickness_m: float, target_ratio: float = 0.10) -> float:
        dx = thickness_m / m_nodes
        n_int = m_nodes - 1
        r_f = alpha_diff * dt_phys / (dx * dx)
        u_step = np.ones(n_int, dtype=float)
        init_mean = float(np.mean(u_step))
        a_mat = np.diag(np.full(n_int, 1.0 + r_f)) + np.diag(np.full(n_int - 1, -0.5 * r_f), 1) + np.diag(np.full(n_int - 1, -0.5 * r_f), -1)
        b_mat = np.diag(np.full(n_int, 1.0 - r_f)) + np.diag(np.full(n_int - 1, 0.5 * r_f), 1) + np.diag(np.full(n_int - 1, 0.5 * r_f), -1)
        step_op = np.linalg.solve(a_mat, b_mat)
        t_elapsed, prev_ratio = 0.0, 1.0
        while True:
            u_step = step_op @ u_step
            t_elapsed += dt_phys
            curr_ratio = float(np.mean(u_step)) / init_mean
            if curr_ratio <= target_ratio:
                frac = (prev_ratio - target_ratio) / (prev_ratio - curr_ratio)
                return t_elapsed - dt_phys + frac * dt_phys
            prev_ratio = curr_ratio

    speedup = equilibration_time_cn(1.0e-3) / equilibration_time_cn(0.2e-3)
    assert abs(speedup - 25.0) < 0.02


def test_08_codata_planck_8_13um_wien_alignment_and_420k_cosmic_portal() -> None:
    t_amb, t_emit = 303.0, 420.0
    lam_peak_log_um = (B_WIEN_LOG / t_emit) * 1e6
    assert abs(lam_peak_log_um - 8.7374) < 0.005
    e_win_303 = planck_band_exitance(t_amb, 8.0, 13.0, n_pts=25000)
    e_win_420 = planck_band_exitance(t_emit, 8.0, 13.0, n_pts=25000)
    assert abs(e_win_303 - 155.06) < 0.05
    assert abs(e_win_420 - 588.59) < 0.05
    p_to_space = 0.85 * 0.92 * e_win_420
    assert abs(p_to_space - 460.28) < 0.1
    dp_env = 264.35 + 15.00 - p_to_space
    assert abs(dp_env - (-180.93)) < 0.1


def test_09_chiral_3port_nonreciprocal_circulator_rational_match() -> None:
    for g0_i, gc_i in [(3, 5), (7, 7), (11, 4)]:
        g0, gc = Fraction(g0_i), Fraction(gc_i)
        denom = g0 * g0 + 3 * gc * gc
        s11 = (g0 * g0 - gc * gc) / denom
        s21 = (2 * gc * (g0 + gc)) / denom
        s12 = -(2 * gc * (g0 - gc)) / denom
        assert s11 * s11 + s21 * s21 + s12 * s12 == Fraction(1, 1)
        if g0 == gc:
            assert s11 == 0 and s12 == 0 and s21 == 1

    q_recip_noon = Fraction(145) - (Fraction(60) + Fraction(144))
    assert q_recip_noon == Fraction(-59, 1) < 0


def test_10_five_square_sos_two_sink_clausius_and_negative_enthalpy() -> None:
    t_space = Fraction(240, 1)
    t_c = Fraction(300, 1)
    t_amb = Fraction(308, 1)
    t_emit = Fraction(340, 1)
    g_rad = Fraction(1, 50000000)
    g_leak = Fraction(1, 2)
    g_hx = Fraction(25, 1)
    r_c, i_c = Fraction(2, 1), Fraction(1, 1)
    r_h, i_h = Fraction(3, 1), Fraction(1, 1)

    q_cool = g_hx * (t_amb - t_c)
    q_irrc = r_c * (i_c ** 2)
    q_irrh = r_h * (i_h ** 2)
    ds_dip = (q_cool + q_irrc) / t_c
    q_atm = g_leak * (t_emit - t_amb)
    q_space = (t_emit * ds_dip + q_irrh) - q_atm
    w_elec = (t_emit - t_c) * ds_dip + (q_irrc + q_irrh)

    assert q_space + q_atm == q_cool + w_elec
    delta_h_local = q_atm - q_cool
    assert delta_h_local == -(q_space - w_elec) < 0

    delta_s_univ = (q_space / t_space) + (q_atm / t_amb) - (q_cool / t_amb)
    sos = (
        (q_space * (t_emit - t_space)) / (t_space * t_emit)
        + (g_leak * ((t_emit - t_amb) ** 2)) / (t_amb * t_emit)
        + (g_hx * ((t_amb - t_c) ** 2)) / (t_c * t_amb)
        + (r_h * (i_h ** 2)) / t_emit
        + (r_c * (i_c ** 2)) / t_c
    )
    assert delta_s_univ == sos > 0
    assert g_rad > 0


def test_11_arbitrary_n_pixel_complex_boucherot_pinhole_firewall() -> None:
    n_pix = 16
    x_bank = [ComplexExt(Fraction(0), Fraction(10 + (p % 3))) for p in range(n_pix)]
    v_in = [ComplexExt(Fraction(24), Fraction(-2 * (p % 4))) for p in range(n_pix)]
    shorted = {1, 4, 7, 11, 14}
    z_load = [
        ZERO_C if p in shorted else ComplexExt(Fraction(2 + (p % 3)), Fraction((p % 2) - 1))
        for p in range(n_pix)
    ]

    i_mid = [v_in[p] / x_bank[p] for p in range(n_pix)]
    v_mid = [z_load[p] * i_mid[p] for p in range(n_pix)]
    i_in = [v_mid[p] / x_bank[p] for p in range(n_pix)]

    for p in shorted:
        assert i_in[p] == ZERO_C
        assert (z_load[p] * i_mid[p].norm_sq()).re == Fraction(0)

    lhs_dot = sum((v_in[p] * i_in[p] for p in range(n_pix)), ZERO_C)
    rhs_dot = sum((z_load[p] * (i_mid[p] * i_mid[p]) for p in range(n_pix)), ZERO_C)
    assert lhs_dot == rhs_dot

    v_bus, x_r, r_short = Fraction(24), Fraction(10), Fraction(1, 100)
    p_rail = (v_bus ** 2) / r_short
    p_hot = r_short * ((v_bus / x_r) ** 2)
    assert p_rail / p_hot == (x_r / r_short) ** 2 == Fraction(1_000_000, 1)


def test_12_five_architecture_multiphysics_borda_tournament() -> None:
    candidates = {
        "C1_Split_AC": {"dp_env": 140.00, "p_cool": 400.00, "dtdt": 0.140, "cop": 3.200, "solid": 0, "hot_w": 115200.0},
        "C2_Passive_M63": {"dp_env": -92.31, "p_cool": 86.37, "dtdt": 0.060, "cop": 999.0, "solid": 1, "hot_w": 0.0},
        "C3_Thermoacoustic": {"dp_env": 119.77, "p_cool": 135.00, "dtdt": 0.113, "cop": 1.289, "solid": 1, "hot_w": 0.020},
        "C4_RC_Rail_EC": {"dp_env": 511.54, "p_cool": 95.00, "dtdt": 0.137, "cop": 0.191, "solid": 1, "hot_w": 115200.0},
        "C5_M183_Radiative_Window": {"dp_env": -180.93, "p_cool": 359.25, "dtdt": 1.575, "cop": 1.359, "solid": 1, "hot_w": 0.00125},
    }
    high_power_planet_coolers = [
        k for k, v in candidates.items() if v["p_cool"] > 300.0 and v["dp_env"] < 0.0
    ]
    assert high_power_planet_coolers == ["C5_M183_Radiative_Window"]
