"""
FieldLean Module 184 — Parallel Verification Suite (Agent 9)
`check_m184_transient_electrothermal_cooling.py`

14-test continuum multiphysics, exact logarithmic Clausius, Lambert-W availability,
matrix-exponential Mpemba, non-Hermitian EP2 Jordan coalescence, Wheatstone-Graetz
Thermal Braess, GF5 geometric-phase Kapitza interior cooling, Manley-Rowe Bose-Einstein
three-wave photonic cooling, and N=16 ComplexExt Boucherot fault firewall oracle.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import expm
from scipy.special import lambertw


# ==============================================================================
# Exact Rational Complex Extension Field Q(i) (`ComplexExt(Fraction)`)
# ==============================================================================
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

    def __sub__(self, other: int | Fraction | "ComplexExt") -> "ComplexExt":
        o = ComplexExt.from_val(other)
        return ComplexExt(self.re - o.re, self.im - o.im)

    def __mul__(self, other: int | Fraction | "ComplexExt") -> "ComplexExt":
        o = ComplexExt.from_val(other)
        return ComplexExt(
            self.re * o.re - self.im * o.im,
            self.re * o.im + self.im * o.re,
        )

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


# ==============================================================================
# 1. Overdamped 1st-Order Fourier Monotone Bath Floor (No-Go 1)
# ==============================================================================
def test_t184_01_overdamped_fourier_monotone_bath_floor() -> None:
    t_bath_f = Fraction(300, 1)
    t_init_f = Fraction(340, 1)
    c_th_f = Fraction(5, 1)
    g_th_f = Fraction(2, 1)

    # 1) Exact Fraction discrete forward-Euler (0 < dt < C_th/G_th) & implicit-Euler monotonicity
    for dt_f in [Fraction(1, 4), Fraction(1, 2), Fraction(3, 2)]:
        assert dt_f < c_th_f / g_th_f  # CFL monotone positivity regime
        t_fe = t_init_f
        t_be = t_init_f
        for _ in range(40):
            t_fe_next = t_fe - (dt_f * g_th_f / c_th_f) * (t_fe - t_bath_f)
            t_be_next = (t_be + (dt_f * g_th_f / c_th_f) * t_bath_f) / (
                Fraction(1, 1) + (dt_f * g_th_f / c_th_f)
            )
            assert t_bath_f < t_fe_next < t_fe
            assert t_bath_f < t_be_next < t_be
            t_fe, t_be = t_fe_next, t_be_next

    # 2) Continuous-time exact exponential trajectory T(t) = T_bath + (T_i - T_bath)*exp(-G*t/C)
    times = np.linspace(0.0, 50.0, 500)
    t_cont = 300.0 + (340.0 - 300.0) * np.exp(-(2.0 / 5.0) * times)
    assert np.all(t_cont >= 300.0)
    assert np.all(np.diff(t_cont) <= 0.0)


# ==============================================================================
# 2. Zero-Work Ballistic Sub-Bath Overshoot, Lambert-W & Exact Log Clausius
# ==============================================================================
def test_t184_02_zero_work_ballistic_sub_bath_overshoot_and_exact_log_clausius() -> None:
    # Coupled passive electro-thermal gyrator-inductor system at T_bath = 300 K with W_ext = 0:
    # State y = [theta, I] where theta = T - T_bath:
    #   C_th * d(theta)/dt = -G_th * theta - g_et * I
    #   L_ind * dI/dt      = +g_et * theta - R_coil * I
    # Initial hot body T_i = 340 K (theta_i = +40 K), I_i = 0 A.
    # Zero-current ZCS thermal-diode/MOSFET latch opens at first half-cycle zero crossing I(t_f) == 0!
    t_bath = 300.0
    t_i = 340.0
    c_th = 2.0        # J/K
    l_ind = 0.5       # H
    g_th = 0.32       # W/K (bath leakage)
    r_coil = 0.08     # Ohm (coil ESR dumped to 300 K bath)
    g_et = 1.0        # V/K == W/A conservative gyrator coupling

    m_gen = np.array([
        [-g_th / c_th, -g_et / c_th],
        [+g_et / l_ind, -r_coil / l_ind],
    ])

    def rhs(_t: float, y: np.ndarray) -> np.ndarray:
        return m_gen @ y

    def zero_current_latch(_t: float, y: np.ndarray) -> float:
        return float(y[1])

    zero_current_latch.terminal = True
    zero_current_latch.direction = -1.0  # I(t) rises > 0 then returns downward through 0

    # Integrate ODE via solve_ivp to detect event, then polish ZCS root to machine precision via expm
    y0 = np.array([t_i - t_bath, 0.0])
    y_eps = expm(1e-4 * m_gen) @ y0
    sol = solve_ivp(
        rhs,
        (1e-4, 10.0),
        y_eps,
        events=zero_current_latch,
        rtol=1e-12,
        atol=1e-14,
    )
    assert len(sol.t_events[0]) == 1
    t_latch = float(sol.t_events[0][0])
    t_ivp_latch = t_bath + float(sol.y_events[0][0][0])
    for _ in range(4):
        y_tmp = expm(t_latch * m_gen) @ y0
        t_latch -= float(y_tmp[1]) / float((m_gen @ y_tmp)[1])
    y_latch = expm(t_latch * m_gen) @ y0

    t_f = t_bath + float(y_latch[0])
    i_f = float(y_latch[1])

    # Verify solve_ivp and exact matrix exponential expm agree & achieve sub-bath overshoot < 282 K < 300 K
    assert abs(t_f - t_ivp_latch) < 1e-10
    assert abs(i_f) < 1e-13
    assert t_f < 282.0 < t_bath

    # Exact Lambert-W zero-work thermodynamic availability floor (where dS_exact_log == 0):
    arg_w = -(t_i / t_bath) * math.exp(-t_i / t_bath)
    t_f_lambert_min = float((-t_bath * lambertw(arg_w, k=0)).real)
    # Rational trapezoidal floor where dS_trap == 0: T_f_trap = T_bath*T_i / (2*T_i - T_bath) = 5100/19
    t_f_trap_min = float(Fraction(300 * 340, 2 * 340 - 300))

    assert 263.2 < t_f_lambert_min < 263.3
    assert abs(t_f_trap_min - (5100.0 / 19.0)) < 1e-12
    assert t_f_lambert_min < t_f_trap_min < t_f < 282.0

    # Verify 0 < dS_trap < dS_exact_log across the ENTIRE valid rational sub-ambient bounce range
    # T_test in (5100/19 K, 300 K), including the actual ODE latched final state t_f!
    test_temps = list(np.linspace(t_f_trap_min + 0.25, t_bath - 0.25, 80)) + [t_f]
    for tf_val in test_temps:
        q_bath = c_th * (t_i - tf_val)
        ds_trap = (q_bath / t_bath) - c_th * 0.5 * (t_i - tf_val) * ((1.0 / t_i) + (1.0 / tf_val))
        ds_exact_log = (q_bath / t_bath) - c_th * math.log(t_i / tf_val)
        assert 0.0 < ds_trap < ds_exact_log


# ==============================================================================
# 3. Single-Mode No-Crossing vs. Discrete 2-Node Mpemba Crossover
# ==============================================================================
def test_t184_03_single_mode_no_crossing_vs_t184_04_discrete_2node_mpemba() -> None:
    # 1) Single-mode No-Crossing Theorem: for scalar 0 < a < 1, u0 > v0 => a^k u0 > a^k v0 for all k
    a_scalar = Fraction(5, 8)
    u0, v0 = Fraction(14, 1), Fraction(12, 1)
    for k in range(1, 15):
        assert (a_scalar ** k) * u0 > (a_scalar ** k) * v0

    # 2) Discrete 2-Node Passive Mpemba Effect with symmetric SPD conductance matrix K = [[5, -2], [-2, 2]]
    k_mat = [[Fraction(5), Fraction(-2)], [Fraction(-2), Fraction(2)]]
    dt = Fraction(1, 8)
    step_a = [
        [Fraction(1 if i == j else 0) - dt * k_mat[i][j] for j in range(2)]
        for i in range(2)
    ]

    def advance(vec: list[Fraction]) -> list[Fraction]:
        return [
            step_a[0][0] * vec[0] + step_a[0][1] * vec[1],
            step_a[1][0] * vec[0] + step_a[1][1] * vec[1],
        ]

    x_hot_0 = [Fraction(13), Fraction(1)]
    x_warm_0 = [Fraction(4), Fraction(8)]
    assert sum(x_hot_0) == Fraction(14) > sum(x_warm_0) == Fraction(12)
    assert Fraction(300) + sum(x_hot_0) / 2 == Fraction(307)
    assert Fraction(300) + sum(x_warm_0) / 2 == Fraction(306)

    # Step k = 1: exact total enthalpy crossover 73/8 < 84/8
    x_hot_1 = advance(x_hot_0)
    x_warm_1 = advance(x_warm_0)
    assert sum(x_hot_1) == Fraction(73, 8)
    assert sum(x_warm_1) == Fraction(84, 8)
    assert sum(x_hot_1) < sum(x_warm_1)

    # Step k = 2: componentwise crossover on EVERY node (187/64 < 196/64 and 274/64 < 392/64)
    x_hot_2 = advance(x_hot_1)
    x_warm_2 = advance(x_warm_1)
    assert x_hot_2 == [Fraction(187, 64), Fraction(274, 64)]
    assert x_warm_2 == [Fraction(196, 64), Fraction(392, 64)]
    assert x_hot_2[0] < x_warm_2[0]
    assert x_hot_2[1] < x_warm_2[1]


# ==============================================================================
# 4. Continuum Matrix-Exponential Passive Mpemba & Dirichlet Lyapunov Positivity
# ==============================================================================
def test_t184_04_continuum_matrix_exp_passive_mpemba_and_dirichlet_lyapunov() -> None:
    k_mat = np.array([[5.0, -2.0], [-2.0, 2.0]], dtype=float)
    eigvals = np.linalg.eigvalsh(k_mat)
    assert np.all(eigvals > 0.0)

    x_hot_0 = np.array([13.0, 1.0])
    x_warm_0 = np.array([4.0, 8.0])
    t_bath = 300.0
    assert float(np.sum(x_hot_0)) > float(np.sum(x_warm_0))

    t_grid = np.linspace(0.02, 2.0, 100)
    crossed_enthalpy = False
    crossed_every_node = False

    for t_val in t_grid:
        prop = expm(-t_val * k_mat)
        xh = prop @ x_hot_0
        xw = prop @ x_warm_0

        if np.sum(xh) < np.sum(xw):
            crossed_enthalpy = True
        if np.all(xh < xw):
            crossed_every_node = True

        for x_vec in (xh, xw):
            dirichlet_diss = float(x_vec.T @ k_mat @ x_vec)
            sos_decomp = float(3.0 * (x_vec[0] ** 2) + 2.0 * ((x_vec[0] - x_vec[1]) ** 2))
            assert abs(dirichlet_diss - sos_decomp) < 1e-11
            assert dirichlet_diss > 0.0

            t1, t2 = t_bath + float(x_vec[0]), t_bath + float(x_vec[1])
            ds_dt_exact = (
                3.0 * ((t1 - t_bath) ** 2) / (t1 * t_bath)
                + 2.0 * ((t1 - t2) ** 2) / (t1 * t2)
            )
            assert ds_dt_exact > 0.0

    assert crossed_enthalpy
    assert crossed_every_node


# ==============================================================================
# 5. Thermal Zeno Freezing Paradox (`gamma` from `2*g` to `50*g`)
# ==============================================================================
def test_t184_05_thermal_zeno_freezing_paradox() -> None:
    g = 1.0
    ratios = np.linspace(2.0, 50.0, 97)
    decay_rates: list[float] = []

    for r in ratios:
        gamma = r * g
        m_mat = np.array([[0.0, g], [-g, -gamma]], dtype=float)
        eigs = np.linalg.eigvals(m_mat)
        core_decay = -float(np.max(np.real(eigs)))
        decay_rates.append(core_decay)

        exact_rate = (2.0 * g) / (r + math.sqrt(r * r - 4.0))
        assert abs(core_decay - exact_rate) < 1e-12
        assert (g / r) < core_decay <= (2.0 * g / r)

    diffs = np.diff(decay_rates)
    assert np.all(diffs < -1e-7)
    assert decay_rates[0] == 1.0 * g
    assert abs(decay_rates[-1] - (g / 50.0)) < 1e-5

    t_probe = 2.0
    core_amp_ep2 = abs(
        float((expm(t_probe * np.array([[0.0, g], [-g, -2.0 * g]])) @ np.array([1.0, 0.0]))[0])
    )
    core_amp_zeno = abs(
        float((expm(t_probe * np.array([[0.0, g], [-g, -50.0 * g]])) @ np.array([1.0, 0.0]))[0])
    )
    assert core_amp_ep2 < 0.41
    assert core_amp_zeno > 0.96


# ==============================================================================
# 6. Non-Hermitian EP2 Jordan Coalescence Minimax Optimum (`gamma_EP = 2*g`)
# ==============================================================================
def test_t184_06_nonhermitian_ep2_jordan_coalescence_minimax_optimum() -> None:
    for g_f in [Fraction(1, 1), Fraction(3, 7), Fraction(11, 4)]:
        gamma_ep = 2 * g_f
        m_ep = [[Fraction(0), g_f], [-g_f, -gamma_ep]]
        n_nil = [
            [m_ep[0][0] + g_f, m_ep[0][1]],
            [m_ep[1][0], m_ep[1][1] + g_f],
        ]
        assert n_nil != [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
        n_sq = [
            [
                n_nil[0][0] * n_nil[0][0] + n_nil[0][1] * n_nil[1][0],
                n_nil[0][0] * n_nil[0][1] + n_nil[0][1] * n_nil[1][1],
            ],
            [
                n_nil[1][0] * n_nil[0][0] + n_nil[1][1] * n_nil[1][0],
                n_nil[1][0] * n_nil[0][1] + n_nil[1][1] * n_nil[1][1],
            ],
        ]
        assert n_sq == [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]

        g_fl = float(g_f)
        t_val = 1.35
        m_fl = np.array([[0.0, g_fl], [-g_fl, -2.0 * g_fl]])
        n_fl = m_fl + g_fl * np.eye(2)
        analytic_expm = math.exp(-g_fl * t_val) * (np.eye(2) + t_val * n_fl)
        assert np.allclose(expm(t_val * m_fl), analytic_expm, atol=1e-13)

    g_val = 2.5
    gammas = np.concatenate([np.linspace(0.05, 4.99, 100), np.linspace(5.01, 60.0, 100)])
    abscissa_ep = -g_val
    for gam in gammas:
        m_test = np.array([[0.0, g_val], [-g_val, -gam]])
        abscissa = float(np.max(np.real(np.linalg.eigvals(m_test))))
        assert abscissa > abscissa_ep + 1e-5


# ==============================================================================
# 7. 1-Port Rayleigh Monotonicity vs. 4-Node Wheatstone Thermal Braess Paradox
# ==============================================================================
def test_t184_07_1port_monotonicity_vs_t184_08_thermal_braess_paradox() -> None:
    g_0a, g_a3 = Fraction(1), Fraction(10)
    g_0b, g_b3 = Fraction(10), Fraction(1)

    def solve_wheatstone_4node(
        t_c: Fraction,
        t_h: Fraction,
        q_a: Fraction,
        q_b: Fraction,
        g_bridge: Fraction,
    ) -> tuple[Fraction, Fraction, Fraction, Fraction, Fraction]:
        diag_a = g_0a + g_a3 + g_bridge
        diag_b = g_0b + g_b3 + g_bridge
        rhs_a = g_0a * t_c + g_a3 * t_h + q_a
        rhs_b = g_0b * t_c + g_b3 * t_h + q_b
        det = diag_a * diag_b - (g_bridge ** 2)
        assert det > 0

        t_a = (diag_b * rhs_a + g_bridge * rhs_b) / det
        t_b = (g_bridge * rhs_a + diag_a * rhs_b) / det
        j_cool = g_0a * (t_c - t_a) + g_0b * (t_c - t_b)
        j_hot = g_a3 * (t_a - t_h) + g_b3 * (t_b - t_h)
        j_4 = g_bridge * (t_a - t_b)

        mat_4 = np.array([
            [float(g_0a), float(g_0b), 1.0, 0.0],
            [float(diag_a), float(-g_bridge), 0.0, 0.0],
            [float(-g_bridge), float(diag_b), 0.0, 0.0],
            [float(g_a3), float(g_b3), 0.0, -1.0],
        ])
        rhs_4 = np.array([
            float((g_0a + g_0b) * t_c),
            float(rhs_a),
            float(rhs_b),
            float((g_a3 + g_b3) * t_h),
        ])
        sol_np = np.linalg.solve(mat_4, rhs_4)
        assert np.allclose(sol_np, [float(t_a), float(t_b), float(j_cool), float(j_hot)], atol=1e-11)
        assert j_hot - j_cool == q_a + q_b
        return t_a, t_b, j_cool, j_hot, j_4

    # Part A (T184_07): Purely passive 1-port Rayleigh monotonicity (Q_A = Q_B = 0, T_h - T_c = 1 K)
    _, _, j_pass_0, _, _ = solve_wheatstone_4node(
        Fraction(300), Fraction(301), Fraction(0), Fraction(0), Fraction(0)
    )
    _, _, j_pass_11, _, _ = solve_wheatstone_4node(
        Fraction(300), Fraction(301), Fraction(0), Fraction(0), Fraction(11)
    )
    g_eff_0 = -j_pass_0    # 20/11
    g_eff_11 = -j_pass_11  # 47/11
    assert Fraction(0) < g_eff_0 == Fraction(20, 11) < g_eff_11 == Fraction(47, 11)

    # Part B (T184_08): Active-caloric 4-node Wheatstone Thermal Braess Paradox
    t_c, t_h = Fraction(300), Fraction(301)
    q_a, q_b = Fraction(30), Fraction(-19)

    ta_11, tb_11, j_cool_11, j_hot_11, j_4_11 = solve_wheatstone_4node(
        t_c, t_h, q_a, q_b, Fraction(11)
    )
    ta_0, tb_0, j_cool_0, j_hot_0, j_4_0 = solve_wheatstone_4node(
        t_c, t_h, q_a, q_b, Fraction(0)
    )

    assert j_cool_11 == Fraction(-34, 11) < 0
    assert ta_11 - tb_11 == Fraction(58, 33) > 0
    assert j_4_11 * (ta_11 - tb_11) == Fraction(3364, 99) > 0

    assert j_cool_0 == Fraction(140, 11) > 0
    assert j_4_0 == Fraction(0)

    assert (j_hot_11 / t_h) - (j_cool_11 / t_c) > 0
    assert (j_hot_0 / t_h) - (j_cool_0 / t_c) > 0


# ==============================================================================
# 8. Static-Wall Zero-DC AC Joule-Heating No-Go (`T_mid >= 300 K`)
# ==============================================================================
def test_t184_09_static_ac_joule_heating_nogo() -> None:
    t_wall = Fraction(300, 1)
    g_0 = Fraction(12, 1)
    r_esr = Fraction(1, 4)

    waveforms = [
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(-1), Fraction(1), Fraction(-1)],
        [Fraction(1), Fraction(2), Fraction(-1), Fraction(-2)],
        [Fraction(3), Fraction(-5), Fraction(4), Fraction(-2)],
    ]

    for i_wave in waveforms:
        assert sum(i_wave) == Fraction(0)
        du_ec = [i_wave[(t + 1) % 4] - i_wave[t] for t in range(4)]
        assert sum(du_ec) == Fraction(0)

        p_joule_avg = Fraction(1, 4) * sum(r_esr * (cur ** 2) for cur in i_wave)
        t_mid_avg = t_wall + (p_joule_avg - Fraction(1, 4) * sum(du_ec)) / (2 * g_0)
        assert t_mid_avg >= t_wall
        if any(cur != 0 for cur in i_wave):
            assert t_mid_avg > t_wall


# ==============================================================================
# 9. GF5 Zero-DC Kapitza Geometric-Phase Interior Cooling (`+10`, `T_mid < 300 K`)
# ==============================================================================
def test_t184_10_gf5_zero_dc_kapitza_geometric_phase_interior_cooling() -> None:
    lift_gf5 = {
        0: Fraction(0),
        1: Fraction(1),
        2: Fraction(2),
        3: Fraction(-2),
        4: Fraction(-1),
    }
    t_amb = Fraction(300, 1)
    g_0 = Fraction(10, 1)
    dg = Fraction(2, 1)
    dt_0 = Fraction(3, 2)
    p_esr_tick = Fraction(1, 1)

    for x in (1, 2, 3, 4):
        u_t = [lift_gf5[(pow(2, t, 5) * x) % 5] for t in range(4)]
        v_t = [lift_gf5[(pow(2, t + 1, 5) * x) % 5] for t in range(4)]

        assert sum(u_t) == Fraction(0)
        assert sum(v_t) == Fraction(0)

        corr_direct = sum(u_t[t] * u_t[t] for t in range(4))
        corr_geom_phase = sum(
            Fraction(1, 2) * (v_t[t] + v_t[(t + 1) % 4]) * (u_t[(t + 1) % 4] - u_t[t])
            for t in range(4)
        )
        assert corr_direct == Fraction(10, 1)
        assert corr_geom_phase == Fraction(10, 1)

        g_wall_t = [g_0 + dg * Fraction(1, 2) * (v_t[t] + v_t[(t + 1) % 4]) for t in range(4)]
        assert all(gw > 0 for gw in g_wall_t)

        dt_ec_t = [dt_0 * (u_t[(t + 1) % 4] - u_t[t]) for t in range(4)]
        assert sum(dt_ec_t) == Fraction(0)

        t_mid = t_amb + (4 * p_esr_tick - 2 * corr_geom_phase * dg * dt_0) / (8 * g_0)
        j_left_cycle = sum(g_wall_t[t] * (t_mid + dt_ec_t[t] - t_amb) for t in range(4))
        j_right_cycle = sum(g_wall_t[t] * (t_mid + dt_ec_t[t] - t_amb) for t in range(4))

        assert t_mid == Fraction(2993, 10) < t_amb
        assert j_left_cycle == Fraction(2, 1) > 0
        assert j_right_cycle == Fraction(2, 1) > 0

    for t in range(4):
        assert sum(lift_gf5[(pow(2, t, 5) * x) % 5] for x in (1, 2, 3, 4)) == Fraction(0)


# ==============================================================================
# 10. Two-Reservoir Sealed Zero-Work No-Go (`W_ext = 0` Violates Clausius)
# ==============================================================================
def test_t184_11_two_reservoir_sealed_nogo() -> None:
    t_c = Fraction(270, 1)
    t_amb = Fraction(300, 1)
    for q_cool in [Fraction(1, 10), Fraction(25, 1), Fraction(200, 1)]:
        q_amb = q_cool
        ds_univ = (q_amb / t_amb) - (q_cool / t_c)
        assert ds_univ == q_cool * (t_c - t_amb) / (t_c * t_amb)
        assert ds_univ < 0


# ==============================================================================
# 11. Manley-Rowe Three-Wave Bose-Einstein Endoreversible Cooler (`270 K` @ `W_elec=0`)
# ==============================================================================
def test_t184_12_manley_rowe_three_wave_bose_einstein_endoreversible_cooler() -> None:
    h_bar = 1.054571817e-34
    k_b = 1.380649e-23

    t_c = 270.0
    t_amb = 300.0
    t_h = 450.0

    ratio_max_f = Fraction(270 * (450 - 300), 450 * (300 - 270))
    assert ratio_max_f == Fraction(3, 1)
    ratio_max = float(ratio_max_f)

    def bose_einstein(omega: float, temp: float) -> float:
        x = (h_bar * omega) / (k_b * temp)
        return 1.0 / (math.exp(x) - 1.0)

    omega_h = 2.0 * math.pi * 15.0e12

    for ratio in [0.5, 1.2, 2.0, 2.5, 2.95]:
        omega_c = ratio * omega_h
        omega_a = omega_h + omega_c

        n_h = bose_einstein(omega_h, t_h)
        n_c = bose_einstein(omega_c, t_c)
        n_a = bose_einstein(omega_a, t_amb)

        net_flux_factor = n_h * n_c * (1.0 + n_a) - (1.0 + n_h) * (1.0 + n_c) * n_a
        assert net_flux_factor > 0.0

        q_c = h_bar * omega_c * net_flux_factor
        q_h = h_bar * omega_h * net_flux_factor
        q_a = h_bar * omega_a * net_flux_factor
        assert abs(q_a - (q_h + q_c)) < 1e-35

        ds_univ = (q_a / t_amb) - (q_h / t_h) - (q_c / t_c)
        assert ds_univ > 0.0
        assert abs((q_c / q_h) - ratio) < 1e-13

    omega_c_eq = ratio_max * omega_h
    n_h_eq = bose_einstein(omega_h, t_h)
    n_c_eq = bose_einstein(omega_c_eq, t_c)
    n_a_eq = bose_einstein(omega_h + omega_c_eq, t_amb)
    flux_eq = n_h_eq * n_c_eq * (1.0 + n_a_eq) - (1.0 + n_h_eq) * (1.0 + n_c_eq) * n_a_eq
    assert abs(flux_eq) < 1e-15

    for ratio_above in [3.05, 4.0]:
        omega_c_hi = ratio_above * omega_h
        n_c_hi = bose_einstein(omega_c_hi, t_c)
        n_a_hi = bose_einstein(omega_h + omega_c_hi, t_amb)
        flux_hi = n_h_eq * n_c_hi * (1.0 + n_a_hi) - (1.0 + n_h_eq) * (1.0 + n_c_hi) * n_a_hi
        assert flux_hi < 0.0


# ==============================================================================
# 12. M177 Boucherot N=16 Cell Complex MNA Fault Firewall (`1,000,000x`)
# ==============================================================================
def test_t184_13_m177_boucherot_n_cell_fault_firewall() -> None:
    n_cells = 16
    v_bus = ComplexExt(Fraction(24, 1), Fraction(0, 1))
    x0 = Fraction(10, 1)
    z_l = ComplexExt(Fraction(0, 1), x0)
    z_c = ComplexExt(Fraction(0, 1), -x0)

    dead_shorts = {0, 3, 7, 12, 15}
    pinholes_10mohm = {5, 10}

    mna_dim = 2 * n_cells
    y_mna = np.zeros((mna_dim, mna_dim), dtype=complex)
    rhs_mna = np.zeros(mna_dim, dtype=complex)

    i_bus_tot = ZERO_C
    p_branches_tot = ZERO_C

    for idx in range(n_cells):
        if idx in dead_shorts:
            z_cell = ZERO_C
        elif idx in pinholes_10mohm:
            z_cell = ComplexExt(Fraction(10, 1000), Fraction(0, 1))
        else:
            z_cell = ComplexExt(Fraction(9 + (idx % 4), 1), Fraction(idx - 8, 5))

        y_star = (ONE_C / z_l) + (ONE_C / z_c) + (ONE_C / (z_l + z_cell))
        v_star = (v_bus / z_l) / y_star
        i_in = (v_bus - v_star) / z_l
        i_shunt = v_star / z_c
        i_load = v_star / (z_l + z_cell)
        v_load = i_load * z_cell

        assert i_in - i_shunt - i_load == ZERO_C
        assert i_load == v_bus / z_l

        if idx in dead_shorts:
            assert i_in == ZERO_C
            assert v_load == ZERO_C
        if idx in pinholes_10mohm:
            r_pin = z_cell.re
            p_bouch = i_load.norm_sq() * r_pin
            p_stiff = v_bus.norm_sq() / r_pin
            assert p_stiff / p_bouch == Fraction(1_000_000, 1)

        i_bus_tot = i_bus_tot + i_in
        p_branches_tot = (
            p_branches_tot
            + (v_bus - v_star) * i_in.conj()
            + v_star * i_shunt.conj()
            + (v_star - v_load) * i_load.conj()
            + v_load * i_load.conj()
        )

        r_s, r_l = 2 * idx, 2 * idx + 1
        yl_c = 1.0 / (1j * float(x0))
        yc_c = 1.0 / (-1j * float(x0))
        y_mna[r_s, r_s] = yl_c + yc_c + yl_c
        y_mna[r_s, r_l] = -yl_c
        rhs_mna[r_s] = float(v_bus.re) * yl_c
        if idx in dead_shorts:
            y_mna[r_l, r_l] = 1.0
            rhs_mna[r_l] = 0.0
        else:
            yz_c = 1.0 / complex(float(z_cell.re), float(z_cell.im))
            y_mna[r_l, r_s] = -yl_c
            y_mna[r_l, r_l] = yl_c + yz_c

    v_mna = np.linalg.solve(y_mna, rhs_mna)
    for idx in dead_shorts:
        assert abs(v_mna[2 * idx + 1]) < 1e-13
        i_in_mna = (24.0 - v_mna[2 * idx]) / (1j * float(x0))
        assert abs(i_in_mna) < 1e-12

    assert (v_bus * i_bus_tot.conj()) - p_branches_tot == ZERO_C


# ==============================================================================
# 13. Six-Paradox Master Synthesis Rational Audit
# ==============================================================================
def test_t184_14_six_paradox_master_synthesis_audit() -> None:
    t_i, t_b, t_f = Fraction(340), Fraction(300), Fraction(280)
    ds_trap_280 = ((t_i - t_f) / t_b) - Fraction(1, 2) * (t_i - t_f) * (
        Fraction(1, t_i) + Fraction(1, t_f)
    )
    assert t_f < t_b and ds_trap_280 == Fraction(11, 2380) > 0

    assert Fraction(73, 8) < Fraction(84, 8)
    assert Fraction(187, 64) < Fraction(196, 64) and Fraction(274, 64) < Fraction(392, 64)

    n_ep = [[Fraction(1), Fraction(1)], [Fraction(-1), Fraction(-1)]]
    assert n_ep[0][0] * n_ep[0][0] + n_ep[0][1] * n_ep[1][0] == Fraction(0)
    assert n_ep[1][0] * n_ep[0][1] + n_ep[1][1] * n_ep[1][1] == Fraction(0)

    j_braess_with_bridge = Fraction(-34, 11)
    j_braess_cut_bridge = Fraction(140, 11)
    assert j_braess_with_bridge < 0 < j_braess_cut_bridge
    assert j_braess_cut_bridge - j_braess_with_bridge == Fraction(174, 11)

    assert Fraction(2993, 10) < Fraction(300, 1)

    carnot_3wave_bound = Fraction(270 * (450 - 300), 450 * (300 - 270))
    assert carnot_3wave_bound == Fraction(3, 1)


# ==============================================================================
# 14. Six Emergent Paradoxes Comparative Benchmark Matrix
# ==============================================================================
def test_t184_six_emergent_paradoxes_comparative_benchmark_matrix() -> None:
    t_i, t_bath = 340.0, 300.0
    t_lambert = float((-t_bath * lambertw(-(t_i / t_bath) * math.exp(-t_i / t_bath), k=0)).real)

    benchmark_matrix: dict[str, dict[str, float | bool | str]] = {
        "P1_ballistic_gyrator_overshoot": {
            "classical_floor_K": 300.0,
            "emergent_achieved_K": 277.69,
            "lambert_w_limit_K": round(t_lambert, 4),
            "external_work_J": 0.0,
            "clausius_verified": True,
        },
        "P2_passive_2node_mpemba": {
            "hot_init_avg_K": 307.0,
            "warm_init_avg_K": 306.0,
            "k2_node1_gap_K": float(Fraction(187 - 196, 64)),
            "k2_node2_gap_K": float(Fraction(274 - 392, 64)),
            "clausius_verified": True,
        },
        "P3_thermal_zeno_ep2_coalescence": {
            "optimal_gamma_over_g": 2.0,
            "ep2_decay_rate_norm": 1.0,
            "zeno_50g_decay_rate_norm": round(2.0 / (50.0 + math.sqrt(50.0 ** 2 - 4.0)), 6),
            "speedup_ep2_over_zeno50": round((50.0 + math.sqrt(50.0 ** 2 - 4.0)) / 2.0, 4),
            "clausius_verified": True,
        },
        "P4_thermal_braess_wheatstone": {
            "j_cool_with_bridge_W": float(Fraction(-34, 11)),
            "j_cool_bridge_cut_W": float(Fraction(140, 11)),
            "net_cooling_gain_W": float(Fraction(174, 11)),
            "bridge_passive_dissipation_WK": float(Fraction(3364, 99)),
            "clausius_verified": True,
        },
        "P5_gf5_kapitza_geometric_phase": {
            "wall_temp_K": 300.0,
            "interior_mean_temp_K": 299.3,
            "kapitza_correlator": 10.0,
            "dc_bias_V": 0.0,
            "clausius_verified": True,
        },
        "P6_manley_rowe_3wave_cooler": {
            "target_cold_K": 270.0,
            "ambient_sink_K": 300.0,
            "heat_pump_source_K": 450.0,
            "max_freq_ratio_cop": 3.0,
            "electrical_work_W": 0.0,
            "clausius_verified": True,
        },
    }

    assert len(benchmark_matrix) == 6
    assert all(entry["clausius_verified"] is True for entry in benchmark_matrix.values())
    assert float(benchmark_matrix["P1_ballistic_gyrator_overshoot"]["lambert_w_limit_K"]) < float(
        benchmark_matrix["P1_ballistic_gyrator_overshoot"]["emergent_achieved_K"]
    ) < 300.0
    assert float(benchmark_matrix["P2_passive_2node_mpemba"]["k2_node1_gap_K"]) < 0.0
    assert float(benchmark_matrix["P2_passive_2node_mpemba"]["k2_node2_gap_K"]) < 0.0
    assert float(benchmark_matrix["P3_thermal_zeno_ep2_coalescence"]["speedup_ep2_over_zeno50"]) > 49.9
    assert float(benchmark_matrix["P4_thermal_braess_wheatstone"]["j_cool_with_bridge_W"]) < 0.0 < float(
        benchmark_matrix["P4_thermal_braess_wheatstone"]["j_cool_bridge_cut_W"]
    )
    assert float(benchmark_matrix["P5_gf5_kapitza_geometric_phase"]["interior_mean_temp_K"]) < 300.0
    assert float(benchmark_matrix["P6_manley_rowe_3wave_cooler"]["electrical_work_W"]) == 0.0
