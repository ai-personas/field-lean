"""
check_yee2d_math.py

Verification Script:
2D Maxwell Yee-Grid Parallel-Plate Waveguide, Silver-Muller Edge Radiation,
Dual-Plane Finite-Inductance Return-Path Ground Bounce, & Implicit Midpoint Poynting Conservation.

Cross-validates 2D Maxwell Yee-grid parallel-plate physics against field_lean_circuit_simulator.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import math
import sys
from typing import Dict, List, Sequence, Tuple
import numpy as np
from scipy.linalg import lu_factor, lu_solve
from scipy.signal import find_peaks

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import field_lean_circuit_simulator as acs

C_0: float = acs.C_LIGHT
MU_0: float = acs.MU_0
EPS_0: float = acs.EPS_0


@dataclass(frozen=True)
class Yee2DCellParameters:
    """Exact SI physical and staggered-cell parameters of an Nx x Ny 2D Maxwell parallel-plate grid."""
    lx_m: float
    ly_m: float
    nx: int
    ny: int
    gap_d_m: float
    eps_r: float
    r_sheet_ohm_sq: float
    alpha_return: float
    absorb_boundary: bool

    @property
    def eps(self) -> float:
        return EPS_0 * self.eps_r

    @property
    def dx(self) -> float:
        return self.lx_m / float(self.nx)

    @property
    def dy(self) -> float:
        return self.ly_m / float(self.ny)

    @property
    def l_sq(self) -> float:
        """Per-square loop sheet inductance L_sq = mu_0 * d [H]."""
        return MU_0 * self.gap_d_m

    @property
    def l_top_sq(self) -> float:
        return (1.0 - self.alpha_return) * self.l_sq

    @property
    def l_ret_sq(self) -> float:
        """Finite return/ground-plane sheet inductance L_ret,sq = alpha_ret * mu_0 * d [H]."""
        return self.alpha_return * self.l_sq

    @property
    def c_sq(self) -> float:
        """Per-unit-area capacitance C_sq = eps / d [F / m^2]."""
        return self.eps / self.gap_d_m

    @property
    def v_p(self) -> float:
        """2D parallel-plate wave velocity v_p = 1 / sqrt(mu_0 * eps) = c_0 / sqrt(eps_r) [m/s]."""
        return 1.0 / math.sqrt(MU_0 * self.eps)

    @property
    def eta(self) -> float:
        """Dielectric intrinsic wave impedance eta = sqrt(mu_0 / eps) [Ohm]."""
        return math.sqrt(MU_0 / self.eps)

    @property
    def l_x(self) -> float:
        """Staggered x-branch loop inductance L_x = mu_0 * d * (dx / dy) [H]."""
        return MU_0 * self.gap_d_m * (self.dx / self.dy)

    @property
    def l_y(self) -> float:
        """Staggered y-branch loop inductance L_y = mu_0 * d * (dy / dx) [H]."""
        return MU_0 * self.gap_d_m * (self.dy / self.dx)

    @property
    def r_x(self) -> float:
        """Staggered x-branch loop series sheet resistance R_x = R_s * (dx / dy) [Ohm]."""
        return self.r_sheet_ohm_sq * (self.dx / self.dy)

    @property
    def r_y(self) -> float:
        """Staggered y-branch loop series sheet resistance R_y = R_s * (dy / dx) [Ohm]."""
        return self.r_sheet_ohm_sq * (self.dy / self.dx)

    @property
    def c_cell(self) -> float:
        """Cell transverse dielectric capacitance C_cell = eps * dx * dy / d [F]."""
        return self.eps * self.dx * self.dy / self.gap_d_m

    @property
    def g_rad_x(self) -> float:
        """East/West edge Silver-Muller radiation conductance G_rad,x = (dy / d) * sqrt(eps / mu_0) [S]."""
        if not self.absorb_boundary:
            return 0.0
        return (self.dy / self.gap_d_m) * math.sqrt(self.eps / MU_0)

    @property
    def g_rad_y(self) -> float:
        """North/South edge Silver-Muller radiation conductance G_rad,y = (dx / d) * sqrt(eps / mu_0) [S]."""
        if not self.absorb_boundary:
            return 0.0
        return (self.dx / self.gap_d_m) * math.sqrt(self.eps / MU_0)

    def cell_g_rad(self, r: int, c: int) -> float:
        if not self.absorb_boundary:
            return 0.0
        gx = ((1 if c == 0 else 0) + (1 if c == self.nx - 1 else 0)) * self.g_rad_x
        gy = ((1 if r == 0 else 0) + (1 if r == self.ny - 1 else 0)) * self.g_rad_y
        return gx + gy

    def discrete_cavity_freq_hz(self, m: int, n: int) -> float:
        """Exact staggered Nx x Ny Neumann (PMC open-edge) Yee-grid cavity eigenfrequency [Hz]."""
        kx_eff = math.sin(m * math.pi / (2.0 * self.nx)) / self.dx
        ky_eff = math.sin(n * math.pi / (2.0 * self.ny)) / self.dy
        return (self.v_p / math.pi) * math.hypot(kx_eff, ky_eff)

    def continuum_cavity_freq_hz(self, m: int, n: int) -> float:
        """Continuum rectangular parallel-plate PMC cavity eigenfrequency [Hz]."""
        return 0.5 * self.v_p * math.hypot(m / self.lx_m, n / self.ly_m)


@dataclass
class Yee2DNetworkHandles:
    params: Yee2DCellParameters
    top_nodes: List[List[int]]
    bot_nodes: List[List[int]]
    cell_cap_indices: List[List[int]]
    rad_res_indices: List[int]
    sheet_res_indices: List[int]
    top_x_ind_indices: List[int]
    bot_x_ind_indices: List[int]
    top_y_ind_indices: List[int]
    bot_y_ind_indices: List[int]
    via_ind_indices: List[int]


def compile_yee2d_into_circuit(
    ckt: acs.AxiomaticCircuit,
    params: Yee2DCellParameters,
    ref_ground_cell: Tuple[int, int] = (0, 0),
) -> Yee2DNetworkHandles:
    """
    Compiles a dual-plane (phi_top, phi_bot) staggered 2D Maxwell Yee parallel-plate waveguide
    into standard passive Inductor, Capacitor, and Resistor branches inside AxiomaticCircuit.
    """
    nx, ny = params.nx, params.ny
    alpha = params.alpha_return
    split_return = alpha > 0.0
    r_ref, c_ref = ref_ground_cell

    top_nodes = [[ckt.allocate_node() for _ in range(nx)] for _ in range(ny)]
    if split_return:
        bot_nodes = [
            [0 if (r == r_ref and c == c_ref) else ckt.allocate_node() for c in range(nx)]
            for r in range(ny)
        ]
    else:
        bot_nodes = [[0 for _ in range(nx)] for _ in range(ny)]

    cell_cap_indices: List[List[int]] = [[0] * nx for _ in range(ny)]
    rad_res_indices: List[int] = []
    sheet_res_indices: List[int] = []
    top_x_ind: List[int] = []
    bot_x_ind: List[int] = []
    top_y_ind: List[int] = []
    bot_y_ind: List[int] = []

    # 1. Transverse dielectric shunt capacitors C_cell and perimeter Silver-Muller G_rad
    for r in range(ny):
        for c in range(nx):
            cell_cap_indices[r][c] = len(ckt.capacitors)
            ckt.add_capacitor(f"Cyee_{r}_{c}", top_nodes[r][c], bot_nodes[r][c], params.c_cell, v0=0.0)
            g_rad = params.cell_g_rad(r, c)
            if g_rad > 0.0:
                rad_res_indices.append(len(ckt.resistors))
                ckt.add_resistor(f"Rrad_{r}_{c}", top_nodes[r][c], bot_nodes[r][c], 1.0 / g_rad)

    def _add_sheet_branch(
        tag: str, n_a: int, n_b: int, l_val: float, r_val: float, ind_list: List[int]
    ) -> None:
        if r_val > 0.0:
            n_mid = ckt.allocate_node()
            sheet_res_indices.append(len(ckt.resistors))
            ckt.add_resistor(f"{tag}_R", n_a, n_mid, r_val)
            ind_list.append(len(ckt.inductors))
            ckt.add_inductor(f"{tag}_L", n_mid, n_b, l_val, i0=0.0)
        else:
            ind_list.append(len(ckt.inductors))
            ckt.add_inductor(f"{tag}_L", n_a, n_b, l_val, i0=0.0)

    top_scale = (1.0 - alpha) if split_return else 1.0

    # 2. Horizontal staggered x-edges: r in [0..Ny-1], c in [0..Nx-2]
    for r in range(ny):
        for c in range(nx - 1):
            _add_sheet_branch(
                f"Xtop_{r}_{c}",
                top_nodes[r][c],
                top_nodes[r][c + 1],
                top_scale * params.l_x,
                top_scale * params.r_x,
                top_x_ind,
            )
            if split_return:
                _add_sheet_branch(
                    f"Xbot_{r}_{c}",
                    bot_nodes[r][c],
                    bot_nodes[r][c + 1],
                    alpha * params.l_x,
                    alpha * params.r_x,
                    bot_x_ind,
                )

    # 3. Vertical staggered y-edges: r in [0..Ny-2], c in [0..Nx-1]
    for r in range(ny - 1):
        for c in range(nx):
            _add_sheet_branch(
                f"Ytop_{r}_{c}",
                top_nodes[r][c],
                top_nodes[r + 1][c],
                top_scale * params.l_y,
                top_scale * params.r_y,
                top_y_ind,
            )
            if split_return:
                _add_sheet_branch(
                    f"Ybot_{r}_{c}",
                    bot_nodes[r][c],
                    bot_nodes[r + 1][c],
                    alpha * params.l_y,
                    alpha * params.r_y,
                    bot_y_ind,
                )

    return Yee2DNetworkHandles(
        params=params,
        top_nodes=top_nodes,
        bot_nodes=bot_nodes,
        cell_cap_indices=cell_cap_indices,
        rad_res_indices=rad_res_indices,
        sheet_res_indices=sheet_res_indices,
        top_x_ind_indices=top_x_ind,
        bot_x_ind_indices=bot_x_ind,
        top_y_ind_indices=top_y_ind,
        bot_y_ind_indices=bot_y_ind,
        via_ind_indices=[],
    )


def fast_linear_midpoint_simulate(
    ckt: acs.AxiomaticCircuit,
    t_end: float,
    num_steps: int,
) -> acs.SimulationTrajectory:
    """
    Exact power-of-two equilibrated pre-factorized constant-dt Implicit Midpoint linear MNA solver
    matching ImplicitMidpointMNASolver to machine precision (~1e-14) for rapid high-step spectral runs.
    """
    acs.AxiomaticLoopValidator.validate(ckt)
    dt = float(t_end) / float(num_steps)
    nmap = ckt.node_index_map()
    n = ckt.num_nodes
    n_c = len(ckt.capacitors)
    n_l = len(ckt.inductors)
    n_v = len(ckt.voltage_sources)
    assert len(ckt.nonlinear_capacitors) == 0 and len(ckt.nonlinear_inductors) == 0
    assert len(ckt.diodes) == 0 and len(ckt.mosfets) == 0 and len(ckt.memristors) == 0

    B_C = acs.build_incidence_matrix(ckt.capacitors, n, nmap)
    B_G = acs.build_incidence_matrix(ckt.resistors, n, nmap)
    B_L = acs.build_incidence_matrix(ckt.inductors, n, nmap)
    B_V = acs.build_incidence_matrix(ckt.voltage_sources, n, nmap)
    B_I = acs.build_incidence_matrix(ckt.current_sources, n, nmap)

    c_vec = np.array([c.capacitance for c in ckt.capacitors], dtype=np.float64)
    l_vec = np.array([ind.inductance for ind in ckt.inductors], dtype=np.float64)
    g_vec = np.array([1.0 / r.resistance for r in ckt.resistors], dtype=np.float64)

    dim = n + n_l + n_v
    M = np.zeros((dim, dim), dtype=np.float64)
    G_nodal = np.zeros((n, n), dtype=np.float64)
    if len(g_vec) > 0:
        G_nodal += (B_G * g_vec) @ B_G.T
    if n_c > 0:
        G_nodal += (B_C * (2.0 * c_vec / dt)) @ B_C.T
    M[:n, :n] = G_nodal
    if n_l > 0:
        M[:n, n : n + n_l] = B_L
        M[n : n + n_l, :n] = -B_L.T
        M[n : n + n_l, n : n + n_l] = np.diag(2.0 * l_vec / dt)
    if n_v > 0:
        M[:n, n + n_l :] = B_V
        M[n + n_l :, :n] = B_V.T

    # Exact power-of-two row/col equilibration (zero IEEE-754 mantissa rounding)
    row_max = np.max(np.abs(M), axis=1)
    r_exp = np.where(row_max > 0.0, -np.frexp(row_max)[1], 0)
    M_r = np.ldexp(M, r_exp[:, None])
    col_max = np.max(np.abs(M_r), axis=0)
    c_exp = np.where(col_max > 0.0, -np.frexp(col_max)[1], 0)
    M_rc = np.ldexp(M_r, c_exp[None, :])
    lu_piv = lu_factor(M_rc)

    v_c0 = np.array([c.v0 for c in ckt.capacitors], dtype=np.float64)
    i_l0 = np.array([ind.i0 for ind in ckt.inductors], dtype=np.float64)

    t_arr = np.linspace(0.0, float(t_end), num_steps + 1, dtype=np.float64)
    e_hist = np.zeros((num_steps + 1, n), dtype=np.float64)
    e_mid_hist = np.zeros((num_steps, n), dtype=np.float64)
    i_l_hist = np.zeros((num_steps + 1, n_l), dtype=np.float64)
    v_c_hist = np.zeros((num_steps + 1, n_c), dtype=np.float64)
    i_v_hist = np.zeros((num_steps + 1, n_v), dtype=np.float64)
    i_v_mid_hist = np.zeros((num_steps, n_v), dtype=np.float64)

    A0 = (B_C @ B_C.T) + 1e-12 * (G_nodal + np.eye(n))
    b0 = B_C @ v_c0
    e_curr = np.linalg.solve(A0, b0) if n > 0 else np.zeros(0)
    e_hist[0] = e_curr
    v_c_curr = v_c0.copy()
    i_l_curr = i_l0.copy()
    v_c_hist[0] = v_c_curr
    i_l_hist[0] = i_l_curr

    two_c_dt = 2.0 * c_vec / dt
    two_l_dt = 2.0 * l_vec / dt

    for k in range(num_steps):
        t_m = 0.5 * (t_arr[k] + t_arr[k + 1])
        rhs = np.zeros(dim, dtype=np.float64)
        if n_c > 0:
            rhs[:n] += B_C @ (two_c_dt * v_c_curr)
        if len(ckt.current_sources) > 0:
            i_s = np.array([cs.waveform(float(t_m)) for cs in ckt.current_sources], dtype=np.float64)
            rhs[:n] -= B_I @ i_s
        if n_l > 0:
            rhs[n : n + n_l] = two_l_dt * i_l_curr
        if n_v > 0:
            rhs[n + n_l :] = np.array([vs.waveform(float(t_m)) for vs in ckt.voltage_sources], dtype=np.float64)

        y_sol = lu_solve(lu_piv, np.ldexp(rhs, r_exp))
        sol = np.ldexp(y_sol, c_exp)
        e_m = sol[:n]
        i_l_m = sol[n : n + n_l]
        i_v_m = sol[n + n_l :]

        e_mid_hist[k] = e_m
        i_v_mid_hist[k] = i_v_m
        v_c_next = 2.0 * (B_C.T @ e_m) - v_c_curr if n_c > 0 else v_c_curr
        i_l_next = 2.0 * i_l_m - i_l_curr
        e_next = 2.0 * e_m - e_curr

        v_c_curr = v_c_next
        i_l_curr = i_l_next
        e_curr = e_next

        e_hist[k + 1] = e_curr
        v_c_hist[k + 1] = v_c_curr
        i_l_hist[k + 1] = i_l_curr

    zeros_0 = np.zeros((num_steps + 1, 0), dtype=np.float64)
    zeros_m0 = np.zeros((num_steps, 0), dtype=np.float64)
    return acs.SimulationTrajectory(
        t=t_arr,
        e=e_hist,
        e_mid=e_mid_hist,
        i_L=i_l_hist,
        phi_L=i_l_hist * l_vec[None, :] if n_l > 0 else zeros_0,
        i_L_nl=zeros_0,
        phi_L_nl=zeros_0,
        i_L_nl_bar=zeros_m0,
        i_V=i_v_hist,
        i_V_mid=i_v_mid_hist,
        v_C=v_c_hist,
        q_C=v_c_hist * c_vec[None, :] if n_c > 0 else zeros_0,
        v_C_nl=zeros_0,
        q_C_nl=zeros_0,
        v_D_mid=zeros_m0,
        i_D_mid=zeros_m0,
        newton_iters=np.ones(num_steps, dtype=np.int64),
        max_newton_residual=0.0,
    )


def audit_yee2d_poynting_theorem(
    ckt: acs.AxiomaticCircuit,
    handles: Yee2DNetworkHandles,
    traj: acs.SimulationTrajectory,
    ports: Sequence[Tuple[int, int, np.ndarray]],
) -> Dict[str, float]:
    """
    Directly verifies the Discrete 2D Yee-Grid Implicit Midpoint Poynting Theorem at every step k:
        dE_2D[k] + dQ_sheet[k] + dQ_rad[k] == dt[k] * sum_{p in ports} v_bar_p[k] * i_bar_p[k]
    where ports is a list of (u_p_node, v_p_node, i_bar_p_array_entering_u_p).
    """
    dt_vec = np.diff(traj.t)
    nmap = ckt.node_index_map()

    cap_ids = [handles.cell_cap_indices[r][c] for r in range(handles.params.ny) for c in range(handles.params.nx)]
    ind_ids = (
        handles.top_x_ind_indices
        + handles.bot_x_ind_indices
        + handles.top_y_ind_indices
        + handles.bot_y_ind_indices
        + handles.via_ind_indices
    )

    c_sub = np.array([ckt.capacitors[idx].capacitance for idx in cap_ids], dtype=np.float64)
    l_sub = np.array([ckt.inductors[idx].inductance for idx in ind_ids], dtype=np.float64)

    e_elec = 0.5 * np.sum((traj.v_C[:, cap_ids] ** 2) * c_sub[None, :], axis=1)
    e_mag = 0.5 * np.sum((traj.i_L[:, ind_ids] ** 2) * l_sub[None, :], axis=1)
    e_2d = e_elec + e_mag
    de_2d = np.diff(e_2d)

    def _branch_v_mid(res_indices: List[int]) -> Tuple[np.ndarray, np.ndarray]:
        if not res_indices:
            return np.zeros((len(dt_vec), 0)), np.zeros(0)
        B_sub = acs.build_incidence_matrix([ckt.resistors[i] for i in res_indices], ckt.num_nodes, nmap)
        g_sub = np.array([1.0 / ckt.resistors[i].resistance for i in res_indices], dtype=np.float64)
        return traj.e_mid @ B_sub, g_sub

    v_sheet_m, g_sheet = _branch_v_mid(handles.sheet_res_indices)
    dq_sheet = dt_vec * np.sum((v_sheet_m ** 2) * g_sheet[None, :], axis=1) if len(g_sheet) > 0 else np.zeros_like(dt_vec)

    v_rad_m, g_rad = _branch_v_mid(handles.rad_res_indices)
    dq_rad = dt_vec * np.sum((v_rad_m ** 2) * g_rad[None, :], axis=1) if len(g_rad) > 0 else np.zeros_like(dt_vec)

    dw_ports = np.zeros_like(dt_vec)
    for u_node, v_node, i_bar_p in ports:
        phi_u = traj.e_mid[:, nmap[u_node]] if u_node != 0 else np.zeros_like(dt_vec)
        phi_v = traj.e_mid[:, nmap[v_node]] if v_node != 0 else np.zeros_like(dt_vec)
        dw_ports += dt_vec * (phi_u - phi_v) * i_bar_p

    step_res = (de_2d + dq_sheet + dq_rad) - dw_ports
    cum_res = (e_2d - e_2d[0]) + np.concatenate([[0.0], np.cumsum(dq_sheet + dq_rad - dw_ports)])

    return {
        "E_2D_init_J": float(e_2d[0]),
        "E_2D_peak_J": float(np.max(e_2d)),
        "E_2D_final_J": float(e_2d[-1]),
        "Q_sheet_total_J": float(np.sum(dq_sheet)),
        "Q_rad_total_J": float(np.sum(dq_rad)),
        "W_ports_total_J": float(np.sum(dw_ports)),
        "max_step_poynting_residual_J": float(np.max(np.abs(step_res))),
        "max_cum_poynting_residual_J": float(np.max(np.abs(cum_res))),
    }


def run_parameter_and_weber_kohlrausch_audit() -> None:
    print("=" * 92)
    print("SECTION 1: 2D MAXWELL PARALLEL-PLATE WEBER-KOHLRAUSCH INVARIANCE & CELL PARAMETER AUDIT")
    print("=" * 92)
    eps_r = 4.0
    eps = EPS_0 * eps_r
    v_p_exact = C_0 / math.sqrt(eps_r)
    for d_mm in (0.15, 0.50, 1.60):
        p = Yee2DCellParameters(
            lx_m=0.12,
            ly_m=0.09,
            nx=10,
            ny=10,
            gap_d_m=d_mm * 1e-3,
            eps_r=eps_r,
            r_sheet_ohm_sq=5.0e-3,
            alpha_return=0.5,
            absorb_boundary=True,
        )
        wk_ref = MU_0 * eps
        wk_rel = abs(p.l_sq * p.c_sq - wk_ref) / wk_ref
        cell_wk_rel = abs(p.l_x * p.c_cell - wk_ref * (p.dx ** 2)) / (wk_ref * (p.dx ** 2))
        cell_wy_rel = abs(p.l_y * p.c_cell - wk_ref * (p.dy ** 2)) / (wk_ref * (p.dy ** 2))
        vp_rel = abs(p.v_p - v_p_exact) / v_p_exact
        assert wk_rel < 1e-15 and cell_wk_rel < 1e-15 and cell_wy_rel < 1e-15 and vp_rel < 1e-15
        print(
            f"  d = {d_mm:4.2f} mm | L_sq = {p.l_sq*1e9:8.5f} nH | C_sq = {p.c_sq*1e9:9.5f} nF/m^2 | "
            f"L_sq*C_sq = {p.l_sq*p.c_sq:.6e} s^2/m^2 (rel_err={wk_rel:.2e}) | v_p = {p.v_p:.8e} m/s"
        )
    print("  [PASS] 2D Weber-Kohlrausch invariance L_sq * C_sq = mu_0 * eps verified independent of d!\n")


def run_benchmark_3a_lossless_two_capacitor_radiation() -> None:
    print("=" * 92)
    print("SECTION 2 (TASK 3a): LOSSLESS (R_s = 0) TWO-CAPACITOR 2D RADIAL WAVE LAUNCH & EDGE RADIATION")
    print("=" * 92)

    params = Yee2DCellParameters(
        lx_m=0.10,
        ly_m=0.10,
        nx=10,
        ny=10,
        gap_d_m=0.50e-3,
        eps_r=4.0,
        r_sheet_ohm_sq=0.0,     # STRICTLY ZERO OHMIC METAL RESISTANCE EVERYWHERE!
        alpha_return=0.5,       # Symmetric dual-plane top + finite-inductance bottom return grid
        absorb_boundary=True,   # First-order Silver-Muller matched perimeter G_rad > 0
    )

    print(
        f"  Grid: {params.nx}x{params.ny}, lx=ly={params.lx_m*100:.1f} cm (dx=dy={params.dx*100:.2f} cm), "
        f"d={params.gap_d_m*1e3:.2f} mm, eps_r={params.eps_r:.2f}, R_s={params.r_sheet_ohm_sq:.1f} Ohm/sq"
    )
    print(
        f"  Cell params: L_sq={params.l_sq*1e9:.6f} nH (L_top={params.l_top_sq*1e9:.6f} nH, L_ret={params.l_ret_sq*1e9:.6f} nH), "
        f"C_cell={params.c_cell*1e12:.6f} pF, G_rad,x=G_rad,y={params.g_rad_x:.6f} S (Z_edge={1.0/params.g_rad_x:.4f} Ohm)"
    )

    # --- Case 3a-1: Charge-Conserving Differential Two-Capacitor Equalization across 10x10 Plane ---
    ckt_eq = acs.AxiomaticCircuit()
    h_eq = compile_yee2d_into_circuit(ckt_eq, params, ref_ground_cell=(0, 0))

    r1, c1 = 2, 2
    r2, c2 = 7, 7
    dist_12 = math.hypot((c2 - c1) * params.dx, (r2 - r1) * params.dy)
    tau_d_12 = dist_12 / params.v_p

    # Physical Biot-Savart PCB vertical via barrel inductance: L_via = (mu_0 * d / 2pi) * ln(0.56*dx / a_via)
    a_via = 0.165e-3
    l_via = (MU_0 * params.gap_d_m / (2.0 * math.pi)) * math.log(0.56 * params.dx / a_via)  # ~0.3525 nH

    u_p1 = ckt_eq.allocate_node()
    u_p2 = ckt_eq.allocate_node()
    idx_via1 = len(ckt_eq.inductors)
    ckt_eq.add_inductor("L_via_p1", u_p1, h_eq.top_nodes[r1][c1], l_via, i0=0.0)
    idx_via2 = len(ckt_eq.inductors)
    ckt_eq.add_inductor("L_via_p2", u_p2, h_eq.top_nodes[r2][c2], l_via, i0=0.0)
    h_eq.via_ind_indices.extend([idx_via1, idx_via2])

    # C1(10 V) and C2(0 V) share isolated return rail n_bus, discharging strictly across the 10x10 2D Yee plane
    c_cap = 40.0e-12   # 40 pF GHz RF SMD capacitors -> E_0 = 0.5 * 40 pF * 10^2 = 2.000000 nJ
    v0_c1 = 10.0
    n_bus = ckt_eq.allocate_node()
    idx_c1 = len(ckt_eq.capacitors)
    ckt_eq.add_capacitor("C1_launch", u_p1, n_bus, c_cap, v0=v0_c1)
    idx_c2 = len(ckt_eq.capacitors)
    ckt_eq.add_capacitor("C2_victim", u_p2, n_bus, c_cap, v0=0.0)

    # 1) Cross-validate first 400 steps directly against ImplicitMidpointMNASolver in field_lean_circuit_simulator
    val_rep = acs.AxiomaticLoopValidator.validate(ckt_eq)
    assert val_rep.nullity_cv == 0
    traj_ref = acs.ImplicitMidpointMNASolver(ckt_eq).simulate(t_end=8.0e-9, num_steps=400)
    obs_ref = acs.EmergentConservationObserver.observe(ckt_eq, traj_ref)
    traj_fast_check = fast_linear_midpoint_simulate(ckt_eq, t_end=8.0e-9, num_steps=400)
    solver_match_err = float(np.max(np.abs(traj_ref.v_C - traj_fast_check.v_C)))
    assert solver_match_err < 1e-11 and obs_ref.max_abs_energy_error < 1e-18

    # 2) Full settling run (t_end = 45 ns, 3000 steps) to complete asymptotic radiative equilibrium
    traj_eq = fast_linear_midpoint_simulate(ckt_eq, t_end=90.0e-9, num_steps=4500)
    obs_eq = acs.EmergentConservationObserver.observe(ckt_eq, traj_eq)

    i_via1_mid = 0.5 * (traj_eq.i_L[:-1, idx_via1] + traj_eq.i_L[1:, idx_via1])
    i_via2_mid = 0.5 * (traj_eq.i_L[:-1, idx_via2] + traj_eq.i_L[1:, idx_via2])
    poynt_eq = audit_yee2d_poynting_theorem(
        ckt_eq,
        h_eq,
        traj_eq,
        ports=[(u_p1, 0, i_via1_mid), (u_p2, 0, i_via2_mid)],
    )

    vc1 = traj_eq.v_C[:, idx_c1]
    vc2 = traj_eq.v_C[:, idx_c2]
    q_cutset = c_cap * (vc1 + vc2)
    q_drift = float(np.max(np.abs(q_cutset - q_cutset[0])))
    e0_eq = 0.5 * c_cap * (v0_c1 ** 2)
    ec_final = 0.5 * c_cap * (vc1[-1] ** 2 + vc2[-1] ** 2)
    delta_ec = e0_eq - ec_final

    assert abs(vc1[-1] - 5.0) < 1e-4 and abs(vc2[-1] - 5.0) < 1e-4
    assert poynt_eq["Q_sheet_total_J"] == 0.0
    assert abs(poynt_eq["Q_rad_total_J"] - 0.5 * e0_eq) / (0.5 * e0_eq) < 1e-5
    assert obs_eq.max_abs_energy_error < 1e-18
    assert poynt_eq["max_cum_poynting_residual_J"] < 1e-18

    print(f"\n  [Case 3a-1: Charge-Conserving Differential Two-Capacitor Equalization (C1=C2=40 pF, V0=10 V)]")
    print(f"    AxiomaticLoopValidator: num_nodes={val_rep.num_nodes}, cv_rank={val_rep.cv_rank}, nullity_cv={val_rep.nullity_cv}")
    print(f"    Cross-check vs ImplicitMidpointMNASolver (400 steps): max|dv_C|={solver_match_err:.3e} V, solver max|dE|={obs_ref.max_abs_energy_error:.3e} J")
    print(f"    Port distance = {dist_12*100:.4f} cm, theoretical radial transit delay tau_d = {tau_d_12*1e12:.2f} ps, L_via = {l_via*1e9:.4f} nH")
    print(f"    Initial: V_C1(0) = {vc1[0]:.6f} V, V_C2(0) = {vc2[0]:.6f} V, E_C(0) = {e0_eq*1e9:.6f} nJ")
    print(f"    Peak radial wave swing at C2: V_C2_peak = {np.max(vc2):.6f} V, E_2D_peak = {poynt_eq['E_2D_peak_J']*1e9:.6f} nJ")
    print(f"    Final (t=90 ns): V_C1(end) = {vc1[-1]:.6f} V, V_C2(end) = {vc2[-1]:.6f} V, cutset |dQ| = {q_drift:.3e} C")
    print(f"    Energy Audit: E_C(end) = {ec_final*1e9:.6f} nJ, missing dE_C = {delta_ec*1e9:.6f} nJ, "
          f"Q_rad(end) = {poynt_eq['Q_rad_total_J']*1e9:.6f} nJ, Q_sheet = {poynt_eq['Q_sheet_total_J']:.1f} J")
    print(f"    Conservation Residuals: Global max|dE| = {obs_eq.max_abs_energy_error:.3e} J (< 1e-18 J), "
          f"2D Poynting step max|res| = {poynt_eq['max_step_poynting_residual_J']:.3e} J, "
          f"cum max|res| = {poynt_eq['max_cum_poynting_residual_J']:.3e} J")

    # --- Case 3a-2: Shunt Plate-to-Plate Monopolar Radial Wave Launch & Full Perimeter Radiation ---
    ckt_sh = acs.AxiomaticCircuit()
    h_sh = compile_yee2d_into_circuit(ckt_sh, params, ref_ground_cell=(0, 0))
    u1_s, v1_s = ckt_sh.allocate_node(), ckt_sh.allocate_node()
    u2_s, v2_s = ckt_sh.allocate_node(), ckt_sh.allocate_node()
    vias_sh = [
        len(ckt_sh.inductors),
        len(ckt_sh.inductors) + 1,
        len(ckt_sh.inductors) + 2,
        len(ckt_sh.inductors) + 3,
    ]
    ckt_sh.add_inductor("L_via1_top", u1_s, h_sh.top_nodes[r1][c1], 0.5 * l_via)
    ckt_sh.add_inductor("L_via1_bot", v1_s, h_sh.bot_nodes[r1][c1], 0.5 * l_via)
    ckt_sh.add_inductor("L_via2_top", u2_s, h_sh.top_nodes[r2][c2], 0.5 * l_via)
    ckt_sh.add_inductor("L_via2_bot", v2_s, h_sh.bot_nodes[r2][c2], 0.5 * l_via)
    h_sh.via_ind_indices.extend(vias_sh)

    idx_c1_s = len(ckt_sh.capacitors)
    ckt_sh.add_capacitor("C1_shunt", u1_s, v1_s, c_cap, v0=v0_c1)
    idx_c2_s = len(ckt_sh.capacitors)
    ckt_sh.add_capacitor("C2_shunt", u2_s, v2_s, c_cap, v0=0.0)

    traj_sh = fast_linear_midpoint_simulate(ckt_sh, t_end=90.0e-9, num_steps=4500)
    obs_sh = acs.EmergentConservationObserver.observe(ckt_sh, traj_sh)

    i_p1_sh = 0.5 * (traj_sh.i_L[:-1, vias_sh[0]] + traj_sh.i_L[1:, vias_sh[0]])
    i_p2_sh = 0.5 * (traj_sh.i_L[:-1, vias_sh[2]] + traj_sh.i_L[1:, vias_sh[2]])
    poynt_sh = audit_yee2d_poynting_theorem(
        ckt_sh,
        h_sh,
        traj_sh,
        ports=[(u1_s, v1_s, i_p1_sh), (u2_s, v2_s, i_p2_sh)],
    )

    vc1_s = traj_sh.v_C[:, idx_c1_s]
    vc2_s = traj_sh.v_C[:, idx_c2_s]
    pre_mask_sh = traj_sh.t <= 0.60 * tau_d_12
    vc2_pre = float(np.max(np.abs(vc2_s[pre_mask_sh])))
    vc2_pk = float(np.max(vc2_s))

    assert vc2_pre < 2e-3 * vc2_pk
    assert abs(vc1_s[-1]) < 5e-3 and abs(vc2_s[-1]) < 5e-3
    assert poynt_sh["Q_sheet_total_J"] == 0.0
    assert obs_sh.max_abs_energy_error < 1e-18
    assert poynt_sh["max_cum_poynting_residual_J"] < 1e-18

    print(f"\n  [Case 3a-2: Shunt Plate-to-Plate Monopolar Radial Wave Launch & Aperture Decay]")
    print(f"    Pre-arrival causal silence (t <= 0.60*tau_d): max|V_C2| = {vc2_pre*1e3:.4f} mV vs peak V_C2 = {vc2_pk:.6f} V")
    print(f"    Final (t=90 ns): V_C1(end) = {vc1_s[-1]*1e3:.4f} mV, V_C2(end) = {vc2_s[-1]*1e3:.4f} mV, "
          f"Q_rad(end) = {poynt_sh['Q_rad_total_J']*1e9:.6f} nJ / {e0_eq*1e9:.6f} nJ, Q_sheet = 0.0 J")
    print(f"    Conservation Residuals: Global max|dE| = {obs_sh.max_abs_energy_error:.3e} J (< 1e-18 J), "
          f"2D Poynting cum max|res| = {poynt_sh['max_cum_poynting_residual_J']:.3e} J\n")


def _parabolic_peak_freq(freqs: np.ndarray, mag: np.ndarray, idx: int) -> float:
    if idx <= 0 or idx >= len(mag) - 1:
        return float(freqs[idx])
    y0, y1, y2 = math.log(max(mag[idx - 1], 1e-30)), math.log(max(mag[idx], 1e-30)), math.log(max(mag[idx + 1], 1e-30))
    denom = 2.0 * (2.0 * y1 - y0 - y2)
    delta = (y0 - y2) / denom if abs(denom) > 1e-30 else 0.0
    df = float(freqs[1] - freqs[0])
    return float(freqs[idx]) + delta * df


def run_benchmark_3b_cavity_standing_wave_and_ground_bounce() -> None:
    print("=" * 92)
    print("SECTION 3 (TASK 3b): 2D CAVITY STANDING-WAVE MODES, DELAYED RADIAL ARRIVAL & GROUND BOUNCE")
    print("=" * 92)

    params_cav = Yee2DCellParameters(
        lx_m=0.12,
        ly_m=0.09,
        nx=10,
        ny=10,
        gap_d_m=0.50e-3,
        eps_r=4.0,
        r_sheet_ohm_sq=5.0e-3,   # 5.0 mOhm/sq copper sheet resistance (high-Q PCB cavity)
        alpha_return=0.5,        # Dual-plane: 50% top plane, 50% finite-inductance bottom return plane
        absorb_boundary=False,   # Open-circuit magnetic-wall (PMC) PCB edges -> standing-wave cavity!
    )

    r1, c1 = 1, 1
    r2, c2 = 8, 8
    dist_12 = math.hypot((c2 - c1) * params_cav.dx, (r2 - r1) * params_cav.dy)  # Exact 0.105000 m!
    tau_d = dist_12 / params_cav.v_p  # Exact 700.4846 ps!

    print(
        f"  PCB Cavity: {params_cav.lx_m*100:.1f} cm x {params_cav.ly_m*100:.1f} cm ({params_cav.nx}x{params_cav.ny}), "
        f"dx={params_cav.dx*100:.2f} cm, dy={params_cav.dy*100:.2f} cm, d={params_cav.gap_d_m*1e3:.2f} mm, "
        f"eps_r={params_cav.eps_r:.2f}, R_s={params_cav.r_sheet_ohm_sq*1e3:.2f} mOhm/sq"
    )
    print(
        f"  Anisotropic Cell Params: L_x={params_cav.l_x*1e9:.6f} nH, L_y={params_cav.l_y*1e9:.6f} nH, "
        f"R_x={params_cav.r_x*1e3:.4f} mOhm, R_y={params_cav.r_y*1e3:.4f} mOhm, C_cell={params_cav.c_cell*1e12:.6f} pF"
    )
    print(
        f"  Port 1=(1,1) -> Port 2=(8,8): Euclidean dist={dist_12*100:.4f} cm, "
        f"v_p={params_cav.v_p:.6e} m/s, theoretical tau_d={tau_d*1e12:.3f} ps"
    )

    t0_sw = 0.22e-9
    sigma_sw = 0.045e-9
    i_pk = 0.30  # 300 mA fast CMOS switching transient

    def i_fast_switch(t: float) -> float:
        z = (t - t0_sw) / sigma_sw
        return -i_pk * z * math.exp(0.5 - 0.5 * z * z)

    # --- Case 3b-1: On-Board Differential Port Switching (pure radial wave + causal return-plane bounce) ---
    ckt_dm = acs.AxiomaticCircuit()
    h_dm = compile_yee2d_into_circuit(ckt_dm, params_cav, ref_ground_cell=(0, 0))
    ckt_dm.add_current_source("I_sw_diff", h_dm.bot_nodes[r1][c1], h_dm.top_nodes[r1][c1], i_fast_switch)

    # Cross-check first 300 steps directly with unmodified ImplicitMidpointMNASolver
    traj_dm_ref = acs.ImplicitMidpointMNASolver(ckt_dm).simulate(t_end=3.0e-9, num_steps=300)
    obs_dm_ref = acs.EmergentConservationObserver.observe(ckt_dm, traj_dm_ref)
    traj_dm_chk = fast_linear_midpoint_simulate(ckt_dm, t_end=3.0e-9, num_steps=300)
    dm_solver_diff = float(np.max(np.abs(traj_dm_ref.v_C - traj_dm_chk.v_C)))
    assert dm_solver_diff < 1e-11 and obs_dm_ref.max_abs_energy_error < 1e-18

    # High-resolution 32 ns (6400 steps, dt = 5 ps) trajectory for precision delay + cavity FFT spectrum
    traj_dm = fast_linear_midpoint_simulate(ckt_dm, t_end=32.0e-9, num_steps=6400)
    obs_dm = acs.EmergentConservationObserver.observe(ckt_dm, traj_dm)
    t_mid_dm = 0.5 * (traj_dm.t[:-1] + traj_dm.t[1:])
    i_sw_mid_dm = np.array([i_fast_switch(float(tm)) for tm in t_mid_dm], dtype=np.float64)
    poynt_dm = audit_yee2d_poynting_theorem(
        ckt_dm,
        h_dm,
        traj_dm,
        ports=[(h_dm.top_nodes[r1][c1], h_dm.bot_nodes[r1][c1], i_sw_mid_dm)],
    )

    nmap_dm = ckt_dm.node_index_map()
    v_dm_p1 = traj_dm.v_C[:, h_dm.cell_cap_indices[r1][c1]]
    v_dm_p2 = traj_dm.v_C[:, h_dm.cell_cap_indices[r2][c2]]
    phi_bot_p1_dm = traj_dm.e[:, nmap_dm[h_dm.bot_nodes[r1][c1]]]
    phi_bot_p2_dm = traj_dm.e[:, nmap_dm[h_dm.bot_nodes[r2][c2]]]
    v_ref_00 = traj_dm.v_C[:, h_dm.cell_cap_indices[0][0]]

    # Exact dual-plane stage-midpoint modal identity check: phi_bot_bar(r,c) == -alpha_ret * (v_bar(r,c) - v_bar(0,0))
    phi_bot_p2_mid = traj_dm.e_mid[:, nmap_dm[h_dm.bot_nodes[r2][c2]]]
    v_p2_mid = 0.5 * (v_dm_p2[:-1] + v_dm_p2[1:])
    v_00_mid = 0.5 * (v_ref_00[:-1] + v_ref_00[1:])
    modal_bounce_err = float(np.max(np.abs(phi_bot_p2_mid - (-params_cav.alpha_return * (v_p2_mid - v_00_mid)))))
    assert modal_bounce_err < 1e-7

    t_first_lobe = t0_sw - sigma_sw
    pre_arrival_mask = traj_dm.t <= (t_first_lobe + 0.55 * tau_d)
    v2_pre_max = float(np.max(np.abs(v_dm_p2[pre_arrival_mask])))
    v2_full_max = float(np.max(np.abs(v_dm_p2)))

    win_arr = (traj_dm.t >= t_first_lobe + 0.70 * tau_d) & (traj_dm.t <= t_first_lobe + 1.45 * tau_d)
    arr_indices = np.where(win_arr)[0]
    idx_first_pk = arr_indices[int(np.argmax(np.abs(v_dm_p2[win_arr])))]
    # First positive launch lobe of i_fast_switch peaks at t_first_lobe = t0_sw - sigma_sw (175.0 ps)
    tau_d_measured = float(traj_dm.t[idx_first_pk] - t0_sw)

    ring_mask = traj_dm.t >= 1.2e-9
    sig = v_dm_p2[ring_mask] - np.mean(v_dm_p2[ring_mask])
    dt_step = float(traj_dm.t[1] - traj_dm.t[0])
    n_fft = 65536
    win = np.hanning(len(sig))
    spec = np.abs(np.fft.rfft(sig * win, n=n_fft))
    freqs = np.fft.rfftfreq(n_fft, d=dt_step)
    pks, _ = find_peaks(spec, height=0.02 * np.max(spec), distance=int(0.06e9 / (freqs[1] - freqs[0])))
    meas_peaks_hz = [_parabolic_peak_freq(freqs, spec, int(p)) for p in pks]

    target_modes = [(1, 0), (0, 1), (1, 1), (2, 0), (2, 1), (0, 2), (1, 2)]
    print(f"\n  [Case 3b-1: On-Board Differential Fast Switching & 2D Rectangular Cavity Eigenmode Audit]")
    print(f"    Cross-check vs ImplicitMidpointMNASolver (300 steps): max|dv_C|={dm_solver_diff:.3e} V, solver max|dE|={obs_dm_ref.max_abs_energy_error:.3e} J")
    print(f"    Relativistic Causality: pre-arrival max|v_2| = {v2_pre_max*1e6:.3f} uV vs peak |v_2| = {v2_full_max*1e3:.3f} mV "
          f"(isolation = {v2_pre_max/v2_full_max:.3e})")
    print(f"    Radial Wave Delay: measured peak-to-peak arrival tau_meas = {tau_d_measured*1e12:.2f} ps "
          f"vs theoretical tau_d = {tau_d*1e12:.2f} ps (rel diff = {abs(tau_d_measured - tau_d)/tau_d*100:.2f}%)")
    print(f"    Dual-Plane Return Bounce Identity |phi_bot(P2) + alpha*(v_P2 - v_00)|_max = {modal_bounce_err:.3e} V")
    print(f"    Return-Plane Ground Bounce: peak |phi_bot(P2)| = {np.max(np.abs(phi_bot_p2_dm))*1e3:.3f} mV, "
          f"peak |phi_bot(P1) - phi_bot(P2)| = {np.max(np.abs(phi_bot_p1_dm - phi_bot_p2_dm))*1e3:.3f} mV")
    print(f"    Energy Conservation: W_source = {obs_dm.W_source[-1]*1e12:.5f} pJ, Q_sheet = {poynt_dm['Q_sheet_total_J']*1e12:.5f} pJ, "
          f"Global max|dE| = {obs_dm.max_abs_energy_error:.3e} J, Poynting max|res| = {poynt_dm['max_cum_poynting_residual_J']:.3e} J")

    print("\n    2D Cavity Standing-Wave Eigenfrequency Table (Port 2 Spectrum vs Exact Yee & Continuum Theory):")
    print("    Mode (m,n) | f_continuum [GHz] | f_Yee_exact [GHz] | f_MNA_FFT [GHz] | |f_FFT - f_Yee|/f_Yee")
    print("    " + "-" * 82)
    for m, n in target_modes:
        f_yee = params_cav.discrete_cavity_freq_hz(m, n)
        f_cnt = params_cav.continuum_cavity_freq_hz(m, n)
        f_match = min(meas_peaks_hz, key=lambda fm: abs(fm - f_yee))
        rel_err = abs(f_match - f_yee) / f_yee
        assert rel_err < 0.005, f"Mode ({m},{n}) mismatch: {f_match} vs {f_yee}"
        print(
            f"      ({m},{n})    |      {f_cnt/1e9:8.5f}     |      {f_yee/1e9:8.5f}     |     {f_match/1e9:8.5f}    |      {rel_err*100:6.3f}%"
        )

    assert v2_pre_max < 2e-4 * v2_full_max
    assert abs(tau_d_measured - tau_d) / tau_d < 0.06
    assert obs_dm.max_abs_energy_error < 1e-18
    assert poynt_dm["max_cum_poynting_residual_J"] < 1e-18

    # --- Case 3b-2: Chassis-Referenced Return-Path Diversion (Common-Mode + Cavity Wave Ground Bounce) ---
    print("\n  [Case 3b-2: Chassis-Referenced Return-Path Ground Bounce Scaling vs Return Inductance Fraction alpha_ret]")
    print("    alpha_ret | L_ret,sq [nH] | Peak |phi_bot(P1)| [mV] | Peak |phi_bot(P2)| [mV] | Peak |v_DM(P2)| [mV] | max|dE| [J]")
    print("    " + "-" * 88)
    bounce_peaks = []
    for alpha_val in (0.0, 0.25, 0.50, 0.75):
        p_a = Yee2DCellParameters(
            lx_m=0.12,
            ly_m=0.09,
            nx=10,
            ny=10,
            gap_d_m=0.50e-3,
            eps_r=4.0,
            r_sheet_ohm_sq=5.0e-3,
            alpha_return=alpha_val,
            absorb_boundary=False,
        )
        ckt_cm = acs.AxiomaticCircuit()
        h_cm = compile_yee2d_into_circuit(ckt_cm, p_a, ref_ground_cell=(0, 0))
        ckt_cm.add_current_source("I_sw_chassis", 0, h_cm.top_nodes[r1][c1], i_fast_switch)
        tr_cm = fast_linear_midpoint_simulate(ckt_cm, t_end=6.0e-9, num_steps=1200)
        ob_cm = acs.EmergentConservationObserver.observe(ckt_cm, tr_cm)
        t_mid_cm = 0.5 * (tr_cm.t[:-1] + tr_cm.t[1:])
        i_sw_mid_cm = np.array([i_fast_switch(float(tm)) for tm in t_mid_cm], dtype=np.float64)
        py_cm = audit_yee2d_poynting_theorem(
            ckt_cm,
            h_cm,
            tr_cm,
            ports=[(h_cm.top_nodes[r1][c1], 0, i_sw_mid_cm)],
        )
        nm_cm = ckt_cm.node_index_map()
        pb1 = np.max(np.abs(tr_cm.e[:, nm_cm[h_cm.bot_nodes[r1][c1]]])) if h_cm.bot_nodes[r1][c1] != 0 else 0.0
        pb2 = np.max(np.abs(tr_cm.e[:, nm_cm[h_cm.bot_nodes[r2][c2]]])) if h_cm.bot_nodes[r2][c2] != 0 else 0.0
        vdm2 = float(np.max(np.abs(tr_cm.v_C[:, h_cm.cell_cap_indices[r2][c2]])))
        assert ob_cm.max_abs_energy_error < 1e-18 and py_cm["max_cum_poynting_residual_J"] < 1e-18
        bounce_peaks.append(pb2)
        print(
            f"      {alpha_val:5.2f}   |    {p_a.l_ret_sq*1e9:8.5f}   |       {pb1*1e3:10.3f}        |       {pb2*1e3:10.3f}        |      {vdm2*1e3:9.3f}       |  {ob_cm.max_abs_energy_error:.3e}"
        )
    assert bounce_peaks[0] == 0.0 and all(bp > 1.0 for bp in bounce_peaks[1:]) and bounce_peaks[1] < bounce_peaks[2]
    print("\n  [ALL 2D MAXWELL YEE-GRID, RADIATION, CAVITY & GROUND-BOUNCE CHECKS PASSED WITH max|dE| << 1e-18 J!]")


if __name__ == "__main__":
    run_parameter_and_weber_kohlrausch_audit()
    run_benchmark_3a_lossless_two_capacitor_radiation()
    run_benchmark_3b_cavity_standing_wave_and_ground_bounce()
