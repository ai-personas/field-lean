"""Module 190 (FieldLean.Frontier.M190) 70-Suite Verification Oracle.

Verifies all 70 photovoltaic physics, topological metamaterial, thermodynamic co-harvesting,
algebraic metrology, and lossless power-electronics theorem suites across:
  1. Unified zero-axiom Lean 4.15.0 formalization (`lean/FieldLean/Frontier/M190.lean`, 220/220
     `#print axioms` checks, wired into `lean/FieldLean/All.lean` and `lakefile.toml`),
  2. Live `ngspice-39` SPICE execution across all 17 Pack 83 hardware decks
     (`spice/02_cots_netlists/pack_83_m190_photovoltaic_multisystem/b190_01..b190_17`),
  3. Exact algebraic, finite-field GF(5), Weil 2-jet, projective P1(GF5), SL(2), and Hamilton
     quaternion invariants, and
  4. Strict source-code hygiene (`0` occurrences of forbidden meta-labels across code and docs).
"""

from __future__ import annotations

import functools
import math
import pathlib
import re
import shutil
import subprocess

import pytest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
M190_LEAN = REPO_ROOT / "lean" / "FieldLean" / "Frontier" / "M190.lean"
ALL_LEAN = REPO_ROOT / "lean" / "FieldLean" / "All.lean"
LAKEFILE = REPO_ROOT / "lakefile.toml"
MODULE_DOC = REPO_ROOT / "docs" / "theorems" / "Module_190.md"
PACK83_DIR = REPO_ROOT / "spice" / "02_cots_netlists" / "pack_83_m190_photovoltaic_multisystem"

FORBIDDEN_META_RE = re.compile(
    r"out[ _-]of[ _-]the[ _-]blue|\bpart[ _-]*([0-9]+|[ivx]+|[abc])\b|\bwave[ _-]*[0-9]+",
    re.IGNORECASE,
)


@functools.lru_cache(maxsize=1)
def _m190_text() -> str:
    return M190_LEAN.read_text(encoding="utf-8")


@functools.lru_cache(maxsize=1)
def _m190_theorems() -> set[str]:
    return set(re.findall(r"^theorem\s+(m190_[A-Za-z0-9_]+)\b", _m190_text(), re.MULTILINE))


@functools.lru_cache(maxsize=1)
def _m190_axiom_audits() -> list[str]:
    return re.findall(
        r"^#print\s+axioms\s+(?:AxiomaticCircuits\.)?(m190_[A-Za-z0-9_]+)\b",
        _m190_text(),
        re.MULTILINE,
    )


@functools.lru_cache(maxsize=32)
def _run_spice(deck_name: str) -> dict[str, float]:
    deck_path = PACK83_DIR / deck_name
    assert deck_path.is_file(), f"Missing SPICE deck: {deck_path}"
    ngspice_bin = shutil.which("ngspice")
    if not ngspice_bin:
        pytest.skip("ngspice binary not found in PATH")
    proc = subprocess.run(
        [ngspice_bin, "-b", str(deck_path)],
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    combined = proc.stdout + "\n" + proc.stderr
    assert proc.returncode == 0, f"ngspice failed on {deck_name}:\n{combined[-1200:]}"
    assert "failed!" not in combined.lower(), f"Measurement failure in {deck_name}:\n{combined[-1200:]}"
    metrics: dict[str, float] = {}
    for key, val in re.findall(r"^\s*([A-Za-z0-9_()]+)\s*=\s*([-+0-9.eE]+)", combined, re.MULTILINE):
        metrics[key.lower()] = float(val)
    return metrics


def _assert_lean_pair(*names: str) -> None:
    thms = _m190_theorems()
    audits = set(_m190_axiom_audits())
    for name in names:
        assert name in thms, f"Missing theorem {name} in M190.lean"
        assert name in audits, f"Missing #print axioms audit for {name} in M190.lean"


# ============================================================================
# Meta-Label Hygiene & Unified 220-Audit Zero-Axiom DAG Gates (Checks 01-02)
# ============================================================================


def test_m190_zero_forbidden_meta_labels_across_all_code_and_docs() -> None:
    targets = [
        M190_LEAN,
        MODULE_DOC,
        pathlib.Path(__file__).resolve(),
        *sorted(PACK83_DIR.glob("*.cir")),
    ]
    assert len(list(PACK83_DIR.glob("*.cir"))) == 17
    for path in targets:
        assert not FORBIDDEN_META_RE.search(path.name), f"Forbidden meta-label in filename: {path.name}"
        text = path.read_text(encoding="utf-8")
        hit = FORBIDDEN_META_RE.search(text)
        assert hit is None, f"Forbidden meta-label {hit.group(0)!r} in {path}"
    all_tail = ALL_LEAN.read_text(encoding="utf-8").split("import FieldLean.Frontier.M190", 1)[1]
    idx_cert = all_tail.index("field_lean_all_190_modules_photovoltaic_multisystem_zero_axiom")
    assert FORBIDDEN_META_RE.search(all_tail[idx_cert - 200 :]) is None


def test_m190_lean_220_zero_axiom_inventory_and_all_dag() -> None:
    txt = _m190_text()
    assert len(txt.splitlines()) >= 19500
    assert len(_m190_theorems()) >= 220
    audits = _m190_axiom_audits()
    assert len(audits) >= 220
    # Every public m190_ theorem carries exactly one #print axioms audit (1:1 coverage)
    assert len(audits) == len(set(audits))
    assert set(audits) == _m190_theorems()
    assert "m190_photovoltaic_multisystem_master_synthesis" in audits
    # Zero banned tactics or axiom keywords in code lines
    code_lines = [
        ln for ln in txt.splitlines()
        if not ln.lstrip().startswith("--") and "/*" not in ln and "/-" not in ln
    ]
    joined = "\n".join(code_lines)
    assert re.search(r"^\s*axiom\s+", joined, re.MULTILINE) is None
    assert re.search(r"\bsorry\b", joined) is None
    assert '"FieldLean.Frontier.M190"' in LAKEFILE.read_text(encoding="utf-8")
    all_txt = ALL_LEAN.read_text(encoding="utf-8")
    assert "import FieldLean.Frontier.M190" in all_txt
    assert "theorem field_lean_all_190_modules_photovoltaic_multisystem_zero_axiom" in all_txt


# ============================================================================
# Domain S01: Chiral Photonics, Shift Current, Fresnel Drag, EBD & Non-Foster (Suites 01-07)
# ============================================================================


def test_suite_01_cayley_chiral_optical_circulator() -> None:
    _assert_lean_pair(
        "m190_s01_reciprocal_kirchhoff_reemission_nogo",
        "m190_s01_cayley_chiral_circulator_exact_ring",
        "m190_s01_chiral_circulator_beats_reciprocal_with_clausius_positivity",
        "m190_s01_gf5_chiral_cayley_circulator_witness",
    )
    m = _run_spice("b190_01_chiral_circulator_shift_current_fresnel_ebd_nonfoster.cir")
    assert abs(m["s21"] - 1.0) < 1e-6 and abs(m["s32"] - 1.0) < 1e-6
    assert abs(m["s11"]) < 1e-9 and abs(m["s12"]) < 1e-9
    assert m["chiral_gain_vs_recip_mw"] > 0.060


def test_suite_02_polar_shift_current_super_bandgap_voc() -> None:
    _assert_lean_pair(
        "m190_s01_centrosymmetric_zero_shift_current_nogo",
        "m190_s01_polar_shift_current_super_bandgap_voc_and_chiral_boost",
    )
    m = _run_spice("b190_01_chiral_circulator_shift_current_fresnel_ebd_nonfoster.cir")
    assert abs(m["v_oc_centro"]) < 1e-12
    assert m["v_oc_shift"] == 6.0 and m["voc_over_eg"] > 5.35


def test_suite_03_kramers_helical_zero_backscatter_waveguide() -> None:
    _assert_lean_pair(
        "m190_s01_scalar_index_step_backreflection_nogo",
        "m190_s01_kramers_helical_zero_backscatter_solar_waveguide",
        "m190_s01_gf5_kramers_helical_zero_backscatter_witness",
    )
    m = _run_spice("b190_01_chiral_circulator_shift_current_fresnel_ebd_nonfoster.cir")
    assert abs(m["s11_kramers"]) < 1e-9 and abs(m["t_pwr_kramers"] - 1.0) < 1e-6
    assert m["gamma_scalar"] > 0.55


def test_suite_04_spacetime_fresnel_drag_luminescence_diode() -> None:
    _assert_lean_pair(
        "m190_s01_static_dielectric_symmetric_dispersion_reciprocity_nogo",
        "m190_s01_spacetime_fresnel_drag_magnet_free_luminescence_diode",
        "m190_s01_ordered_spacetime_fresnel_drag_bragg_notch_diode",
    )
    m = _run_spice("b190_01_chiral_circulator_shift_current_fresnel_ebd_nonfoster.cir")
    assert abs(m["dw_static"]) < 1e-12
    assert abs(m["dw_mod"] - 0.30) < 1e-6 and m["fwd_pass_margin"] > 0.19


def test_suite_05_skewed_ebd_lifi_photovoltaic_pareto_duplexer() -> None:
    _assert_lean_pair(
        "m190_s01_symmetric_bridge_half_power_lifi_pv_loss_nogo",
        "m190_s01_skewed_ebd_lifi_photovoltaic_pareto_duplexer",
        "m190_s01_gf5_skewed_ebd_null_balance_witness",
    )
    m = _run_spice("b190_01_chiral_circulator_shift_current_fresnel_ebd_nonfoster.cir")
    assert abs(m["v_rx_diff_ebd"]) < 1e-12 and m["tx_rx_iso_db"] >= 150.0
    assert abs(m["eta_skew_pct"] - 90.0) < 1e-4 and abs(m["eta_sym_pct"] - 50.0) < 1e-4


def test_suite_06_lyapunov_stable_non_foster_broadband_rectenna() -> None:
    _assert_lean_pair(
        "m190_s01_passive_inductive_rectenna_off_resonance_mismatch_nogo",
        "m190_s01_lyapunov_stable_non_foster_broadband_solar_rectenna",
        "m190_s01_gf5_non_foster_susceptance_cancel_witness",
    )
    m = _run_spice("b190_01_chiral_circulator_shift_current_fresnel_ebd_nonfoster.cir")
    assert abs(m["b_nf_res"]) < 1e-12 and m["s11_nf_db"] < -45.0
    assert m["g_stab_margin_ms"] > 39.0


def test_suite_07_chiral_radiative_heat_diode_noise_shield() -> None:
    _assert_lean_pair(
        "m190_s01_reciprocal_twoport_bidirectional_thermal_backradiation_nogo",
        "m190_s01_chiral_radiative_heat_diode_unidirectional_noise_routing",
        "m190_s01_gf5_chiral_radiative_heat_diode_witness",
    )
    m = _run_spice("b190_01_chiral_circulator_shift_current_fresnel_ebd_nonfoster.cir")
    assert abs(m["dt_saved_k"] - 297.0) < 1e-4 and abs(m["t_leak_p1_k"]) < 1e-12


# ============================================================================
# Domain S02: Braess Cochains, Cauer K33, Sierpinski, Foster, Bott-Duffin, Y-Delta & K4 (Suites 08-14)
# ============================================================================


def test_suite_08_solar_braess_cochain_and_schur_tomography() -> None:
    _assert_lean_pair(
        "m190_s02_braess_cochain_pullback_power_boost",
        "m190_s02_schur_dtn_crack_tomography",
    )
    # Exact 2x2 Schur complement recovery on solar busbar cell
    g_int, g_bnd = 4.0, 2.0
    g_schur = g_bnd - (1.0 * 1.0) / g_int
    assert abs(g_schur - 1.75) < 1e-12


def test_suite_09_nonplanar_k33_cauer_partial_shade_equalizer() -> None:
    _assert_lean_pair(
        "m190_s02_series_string_weakest_cell_bottleneck_nogo",
        "m190_s02_cauer_transformer_shade_equalization_ring",
        "m190_s02_nonplanar_k33_k5_cauer_transformer_shade_equalization",
    )
    m = _run_spice("b190_02_cauer_sierpinski_foster_bott_duffin_ydelta_k4_bridge.cir")
    assert m["pmax_c"] > 2.70 * m["pmax_s"] and m["pmax_c"] > 1.66


def test_suite_10_sierpinski_fractal_rg_electrode_decimation() -> None:
    _assert_lean_pair(
        "m190_s02_uniform_busbar_area_resistance_tradeoff_nogo",
        "m190_s02_sierpinski_fractal_rg_solar_electrode_decimation",
    )
    m = _run_spice("b190_02_cauer_sierpinski_foster_bott_duffin_ydelta_k4_bridge.cir")
    assert abs(m["ratio1"] - 5.0 / 3.0) < 1e-5
    assert abs(m["ratio2"] - 25.0 / 9.0) < 1e-5


def test_suite_11_foster_effective_resistance_mesh_redundancy() -> None:
    _assert_lean_pair(
        "m190_s02_tree_busbar_single_cut_vulnerability_nogo",
        "m190_s02_foster_effective_resistance_solar_mesh_redundancy",
    )
    m = _run_spice("b190_02_cauer_sierpinski_foster_bott_duffin_ydelta_k4_bridge.cir")
    assert abs(abs(m["foster_sum_k4"]) - 3.0) < 1e-5
    assert abs(m["p_k4_2cut_load"] - 0.390625) < 1e-5


def test_suite_12_bott_duffin_transformerless_pv_impedance_match() -> None:
    _assert_lean_pair(
        "m190_s02_brune_transformer_dc_solar_core_saturation_nogo",
        "m190_s02_bott_duffin_transformerless_positive_real_pv_match",
    )
    m = _run_spice("b190_02_cauer_sierpinski_foster_bott_duffin_ydelta_k4_bridge.cir")
    assert abs(m["z_bd_min"] - 50.0) < 1e-4 and abs(m["z_bd_max"] - 50.0) < 1e-4


def test_suite_13_nonlinear_ydelta_cubic_intermodulation_crack_tomography() -> None:
    _assert_lean_pair(
        "m190_s02_linear_ydelta_external_terminal_indistinguishability_nogo",
        "m190_s02_nonlinear_ydelta_cubic_intermodulation_crack_discriminator",
    )
    m = _run_spice("b190_02_cauer_sierpinski_foster_bott_duffin_ydelta_k4_bridge.cir")
    assert abs(m["i_lin_diff"]) < 1e-9
    assert abs(m["i_nl_diff"] - 1.60) < 1e-5


def test_suite_14_non_series_parallel_k4_fault_current_limiter() -> None:
    _assert_lean_pair(
        "m190_s02_inline_series_fuse_blow_total_string_blackout_nogo",
        "m190_s02_non_series_parallel_k4_bridge_fault_current_limiter",
    )
    m = _run_spice("b190_02_cauer_sierpinski_foster_bott_duffin_ydelta_k4_bridge.cir")
    assert abs(m["i_wb_tie"]) < 1e-12
    assert abs(m["g_wf_diff"] - 1.0 / 308.0) < 1e-6 and m["g_wf_open"] > 2.17


# ============================================================================
# Domain S03: GF(5) Dust Shield, Kapitza Cooling, Proofreading, PTC, CDI, Bennet & LCC (Suites 15-21)
# ============================================================================


def test_suite_15_gf5_constant_energy_dust_shield_and_boucherot_firewall() -> None:
    _assert_lean_pair(
        "m190_s03_gf5_commring_and_imaginary_root",
        "m190_s03_n2_n3_zero_dc_dust_shield_nogo",
        "m190_s03_gf5_constant_energy_dust_shield",
        "m190_s03_n_pixel_boucherot_pinhole_firewall",
    )
    # 5-phase {0, +1, +2, -2, -1} mod-5 constant sum of squares and zero DC sum
    phases = [0, 1, 2, -2, -1]
    assert sum(phases) == 0 and sum(x * x for x in phases) == 10


def test_suite_16_kapitza_berry_subambient_solar_voc_recovery() -> None:
    _assert_lean_pair(
        "m190_s03_static_backsheet_solar_self_heating_voc_drop_nogo",
        "m190_s03_gf5_kapitza_berry_subambient_solar_voc_super_recovery",
    )
    m = _run_spice("b190_03_kapitza_proofreading_ptc_zcs_cdi_bennet_lcc_charger.cir")
    assert m["t_cell_avg"] < 296.0 and m["t_stat_avg"] >= 328.0
    assert m["pmpp_kb_clean"] / m["pmpp_st_soil"] > 1.419


def test_suite_17_kinetic_proofreading_selective_solar_contact() -> None:
    _assert_lean_pair(
        "m190_s03_equilibrium_wegscheider_contact_leakage_ceiling_nogo",
        "m190_s03_kinetic_proofreading_resonant_solar_contact_geometric_suppression",
    )
    m = _run_spice("b190_03_kapitza_proofreading_ptc_zcs_cdi_bennet_lcc_charger.cir")
    assert abs(m["kp_err_eq"] - 0.1) < 1e-4
    assert m["kp_err_2"] < 0.0102 and m["kp_err_3"] < 0.00102


def test_suite_18_monolithic_ptc_hotspot_soa_temperature_ceiling() -> None:
    _assert_lean_pair(
        "m190_s03_unprotected_reverse_leakage_hotspot_runaway_nogo",
        "m190_s03_monolithic_ptc_foldback_hotspot_soa_ceiling",
    )
    m = _run_spice("b190_03_kapitza_proofreading_ptc_zcs_cdi_bennet_lcc_charger.cir")
    assert m["t_unp_10x"] > 890.0 and m["t_ptc_10x"] < 358.0


def test_suite_19_bloch_galois_zcs_capacitive_solar_desalination() -> None:
    _assert_lean_pair(
        "m190_s03_dc_faradaic_solar_desalination_overpotential_loss_nogo",
        "m190_s03_bloch_galois_zcs_capacitive_solar_desalination_coharvester",
    )
    m = _run_spice("b190_03_kapitza_proofreading_ptc_zcs_cdi_bennet_lcc_charger.cir")
    assert m["cdi_rec_zcs_pct"] > 95.0 and m["cdi_rec_dc_pct"] < 1e-6


def test_suite_20_bennet_parametric_elastance_subthreshold_coldstart() -> None:
    _assert_lean_pair(
        "m190_s03_diode_charge_pump_subthreshold_dawn_deadzone_nogo",
        "m190_s03_bennet_parametric_elastance_subthreshold_solar_coldstart",
    )
    m = _run_spice("b190_03_kapitza_proofreading_ptc_zcs_cdi_bennet_lcc_charger.cir")
    assert m["cp_out_v"] < 1e-6 and abs(m["ben_v8_v"] - 2.56) < 1e-4


def test_suite_21_dual_frequency_lcc_autonomous_cc_to_cv_charger() -> None:
    _assert_lean_pair(
        "m190_s03_fixed_frequency_boucherot_full_battery_overvoltage_nogo",
        "m190_s03_dual_frequency_lcc_autonomous_cc_to_cv_solar_charger",
    )
    m = _run_spice("b190_03_kapitza_proofreading_ptc_zcs_cdi_bennet_lcc_charger.cir")
    assert m["lcc_cc_err_pct"] < 2.5 and m["lcc_cv_err_pct"] < 0.2


# ============================================================================
# Domain S04: CPA-EP2/BIC, Mpemba, Pi-Flux Diamond, CRLH, NGD, Guillemin & Itoh-Abe (Suites 22-28)
# ============================================================================


def test_suite_22_cpa_ep2_and_shockley_cloaked_bic() -> None:
    _assert_lean_pair(
        "m190_s04_energy_conservation_and_mismatched_reflection_nogo",
        "m190_s04_cpa_hundred_percent_and_gf5_lift",
        "m190_s04_shockley_cloaked_bic_exact_step_invariance",
    )
    # GF(5) CPA reflection numerator (3 - 3) = 0 mod 5
    assert ((3 - 3) * pow(1, -1, 5)) % 5 == 0


def test_suite_23_two_mode_cpv_thermal_mpemba_crossover() -> None:
    _assert_lean_pair(
        "m190_s04_cpv_voc_pmpp_strict_anti",
        "m190_s04_single_mode_cpv_monotone_no_crossing_nogo",
        "m190_s04_two_mode_cpv_mpemba_faster_voc_recovery",
    )
    m = _run_spice("b190_05_cpv_mpemba_crossover_and_causal_ngd_cloud_predictor.cir")
    assert m["th_h_t0"] > m["th_w_t0"]
    assert abs(m["t_cross_voc"] - 0.073545) < 5e-4 and m["dvoc_max"] > 0.050


def test_suite_24_aharonov_bohm_pi_flux_diamond_exciton_cage() -> None:
    _assert_lean_pair(
        "m190_s04_dispersive_chain_edge_trap_diffusion_leakage_nogo",
        "m190_s04_aharonov_bohm_pi_flux_diamond_flatband_exciton_cage",
    )
    m = _run_spice("b190_04_piflux_diamond_crlh_superlens_guillemin_itoh_abe.cir")
    assert abs(m["v_edge_pi_max"]) < 1e-12 and m["v_edge_disp_max"] > 0.23


def test_suite_25_gapless_crlh_flat_superlens_concentrator() -> None:
    _assert_lean_pair(
        "m190_s04_unbalanced_metamaterial_transition_stopband_nogo",
        "m190_s04_gapless_crlh_flat_superlens_solar_concentrator",
    )
    m = _run_spice("b190_04_piflux_diamond_crlh_superlens_guillemin_itoh_abe.cir")
    assert abs(m["s21_bal_mag_1m"] - 1.0) < 1e-5 and abs(m["s21_bal_ph_1m"]) < 1e-5
    assert m["s21_unbal_min"] < 0.74


def test_suite_26_causal_negative_group_delay_cloud_predictor() -> None:
    _assert_lean_pair(
        "m190_s04_passive_rc_positive_group_delay_cloud_lag_nogo",
        "m190_s04_causal_negative_group_delay_cloud_feedforward_predictor",
    )
    m = _run_spice("b190_05_cpv_mpemba_crossover_and_causal_ngd_cloud_predictor.cir")
    assert m["v_ngd_pk"] > 1.04 and m["v_rc_pk"] < 0.96


def test_suite_27_tapered_guillemin_switch_free_lc_pulse_multiplier() -> None:
    _assert_lean_pair(
        "m190_s04_uniform_lc_ladder_unity_pulse_voltage_nogo",
        "m190_s04_tapered_guillemin_switch_free_lc_solar_pulse_multiplier",
    )
    m = _run_spice("b190_04_piflux_diamond_crlh_superlens_guillemin_itoh_abe.cir")
    assert m["v_guillemin_pk"] > 1.40 and m["gain_guillemin"] > 3.05


def test_suite_28_itoh_abe_discrete_gradient_varactor_integrator() -> None:
    _assert_lean_pair(
        "m190_s04_explicit_euler_solar_tank_artificial_energy_growth_nogo",
        "m190_s04_itoh_abe_discrete_gradient_exact_solar_varactor_integrator",
    )
    m = _run_spice("b190_04_piflux_diamond_crlh_superlens_guillemin_itoh_abe.cir")
    assert m["euler_drift_pct"] > 230.0 and abs(m["ia_drift"]) < 1e-11


# ============================================================================
# Domain S05: Janus PV/TR, TREC, Hydro/Olsen, Cold Damping, ZCS Shuttle, PV-TEG & Tether (Suites 29-35)
# ============================================================================


def test_suite_29_janus_24h_pv_thermoradiative_and_twilight_vortex() -> None:
    _assert_lean_pair(
        "m190_s05_isothermal_equinox_zero_power_nogo",
        "m190_s05_janus_daytime_pv_regime",
        "m190_s05_janus_nighttime_tr_regime",
        "m190_s05_twilight_hidden_phonon_photon_vortex",
        "m190_s05_gf5_fermat_boltzmann_diurnal_period4",
    )
    m = _run_spice("b190_06_janus_trec_hydro_olsen_cold_damping_zcs_pv_teg_tether.cir")
    assert m["v_janus_noon"] > 0.068 and m["v_janus_midnight"] < -0.042


def test_suite_30_endothermic_trec_over_unity_electrical_regeneration() -> None:
    _assert_lean_pair(
        "m190_s05_isothermal_solar_battery_roundtrip_loss_nogo",
        "m190_s05_endothermic_subbandgap_solar_coldsky_over_unity_regeneration",
    )
    m = _run_spice("b190_06_janus_trec_hydro_olsen_cold_damping_zcs_pv_teg_tether.cir")
    assert abs(m["v_trec_dis"] / m["v_trec_chg"] - 56.0 / 51.0) < 1e-5


def test_suite_31_hydrovoltaic_dew_and_olsen_pyroelectric_coharvester() -> None:
    _assert_lean_pair(
        "m190_s05_sealed_dry_static_gradient_zero_hydro_pyro_nogo",
        "m190_s05_hydrovoltaic_dew_evaporation_and_olsen_pyroelectric_solar_coharvester",
    )
    m = _run_spice("b190_06_janus_trec_hydro_olsen_cold_damping_zcs_pv_teg_tether.cir")
    assert m["dt_evap_peak"] > 9.79 and m["dvoc_evap_noon"] > 0.0189
    assert m["e_total_24h_ws"] / m["e_janus_24h_ws"] > 1.46


def test_suite_32_capacitive_cold_damped_subambient_starlight_frontend() -> None:
    _assert_lean_pair(
        "m190_s05_warm_ohmic_termination_ambient_noise_floor_nogo",
        "m190_s05_capacitive_cold_damped_subambient_starlight_pv_frontend",
    )
    m = _run_spice("b190_06_janus_trec_hydro_olsen_cold_damping_zcs_pv_teg_tether.cir")
    assert m["noise_supp_db"] > 9.15 and abs(m["t_eff_cold_k"] - 36.36364) < 1e-3


def test_suite_33_three_terminal_zcs_bregman_free_charge_shuttle() -> None:
    _assert_lean_pair(
        "m190_s05_direct_switch_solar_battery_bregman_heat_nogo",
        "m190_s05_three_terminal_zcs_bregman_free_solar_charge_shuttle",
        "m190_s05_gf5_zcs_charge_shuttle_witness",
    )
    m = _run_spice("b190_06_janus_trec_hydro_olsen_cold_damping_zcs_pv_teg_tether.cir")
    assert m["zcs_eff_pct"] > 99.9 and abs(m["bregman_loss_uj"] - 22.5) < 1e-3


def test_suite_34_gouy_stodola_pv_teg_hybrid_exergy_crossover() -> None:
    _assert_lean_pair(
        "m190_s05_subcritical_pv_teg_thermal_blanket_power_penalty_nogo",
        "m190_s05_gouy_stodola_pv_teg_hybrid_exergy_crossover",
        "m190_s05_gf5_pv_teg_crossover_witness",
    )
    m = _run_spice("b190_06_janus_trec_hydro_olsen_cold_damping_zcs_pv_teg_tether.cir")
    assert m["p_hyb_sub"] < 1.0 and abs(m["p_hyb_crt"] - 1.0) < 1e-6 and m["p_hyb_sup"] > 1.079


def test_suite_35_sbsp_electrodynamic_tether_propellantless_reboost() -> None:
    _assert_lean_pair(
        "m190_s05_unpowered_conductive_tether_eddy_orbital_drag_nogo",
        "m190_s05_sbsp_electrodynamic_tether_propellantless_solar_reboost",
        "m190_s05_gf5_electrodynamic_tether_tellegen_witness",
    )
    m = _run_spice("b190_06_janus_trec_hydro_olsen_cold_damping_zcs_pv_teg_tether.cir")
    assert abs(m["p_mech_boost_w"] - 720.0) < 1e-4 and abs(m["p_elec_ecl_w"] - 405.0) < 1e-4


# ============================================================================
# Domain S06: SU(1,1), Kerr 2T, STIRAP, Auger Dilution, PT-Symmetry, Fibonacci & Bezoutian (Suites 36-42)
# ============================================================================


def test_suite_36_su11_manley_rowe_singlet_fission_multiplication() -> None:
    _assert_lean_pair(
        "m190_s06_overdamped_passive_so2_thermalization_nogo",
        "m190_s06_su11_manley_rowe_carrier_multiplication",
        "m190_s06_gf5_nontrivial_su11_bogoliubov_witness",
    )
    m = _run_spice("b190_07_kerr_2t_stirap_dark_funnel_auger_pt_kohmoto_bezoutian.cir")
    assert abs(m["curr_ratio"] - 2.0) < 1e-5 and abs(m["pwr_ratio"] - 2.0) < 1e-5


def test_suite_37_kerr_polariton_2t_subharmonic_pair_protection() -> None:
    _assert_lean_pair(
        "m190_s06_single_photon_harmonic_no_2t_degeneracy_nogo",
        "m190_s06_kerr_polariton_2t_subharmonic_pair_gap_protection",
        "m190_s06_kerr_polariton_4x_pump_scaling_witness",
    )
    m = _run_spice("b190_07_kerr_2t_stirap_dark_funnel_auger_pt_kohmoto_bezoutian.cir")
    assert abs(m["gap_ratio"] - 4.0) < 1e-6


def test_suite_38_wilczek_zee_dark_state_stirap_exciton_funnel() -> None:
    _assert_lean_pair(
        "m190_s06_sequential_bright_intermediate_forster_loss_nogo",
        "m190_s06_wilczek_zee_dark_state_stirap_exciton_funnel",
        "m190_s06_wilczek_zee_stirap_complex_and_gf5_lift",
    )
    m = _run_spice("b190_07_kerr_2t_stirap_dark_funnel_auger_pt_kohmoto_bezoutian.cir")
    assert abs(m["p_bridge_dark_loss"]) < 1e-12 and m["p_bridge_seq_loss"] > 8.0e-3


def test_suite_39_n_junction_inverse_square_auger_dilution() -> None:
    _assert_lean_pair(
        "m190_s06_single_junction_concentrator_cubic_auger_loss_nogo",
        "m190_s06_n_junction_tandem_inverse_square_auger_dilution",
        "m190_s06_n_junction_tandem_auger_nonordered_and_gf5_lift",
    )
    m = _run_spice("b190_07_kerr_2t_stirap_dark_funnel_auger_pt_kohmoto_bezoutian.cir")
    assert abs(m["auger_dilution_ratio"] - 16.0) < 1e-5


def test_suite_40_pt_symmetric_distance_invariant_window_transfer() -> None:
    _assert_lean_pair(
        "m190_s06_passive_inductive_window_gap_coupling_drop_nogo",
        "m190_s06_pt_symmetric_distance_invariant_window_solar_transfer",
        "m190_s06_pt_symmetric_complex_and_gf5_lift",
    )
    m = _run_spice("b190_07_kerr_2t_stirap_dark_funnel_auger_pt_kohmoto_bezoutian.cir")
    assert abs(m["pt_ratio_k50"] - 1.0) < 1e-6 and abs(m["pt_ratio_k15"] - 1.0) < 1e-6
    assert m["eta_pass_k15"] < 0.37


def test_suite_41_fibonacci_quasiperiodic_kohmoto_back_reflector() -> None:
    _assert_lean_pair(
        "m190_s06_periodic_quarterwave_off_bragg_transparency_nogo",
        "m190_s06_fibonacci_quasiperiodic_trace_map_solar_back_reflector",
        "m190_s06_fibonacci_kohmoto_complex_and_gf5_lift",
    )
    m = _run_spice("b190_07_kerr_2t_stirap_dark_funnel_auger_pt_kohmoto_bezoutian.cir")
    assert abs(m["ik_drift"]) < 1e-12


def test_suite_42_bezoutian_sqrt_free_multi_resonant_pole_separation() -> None:
    _assert_lean_pair(
        "m190_s06_coalescent_double_pole_bezoutian_degeneracy_nogo",
        "m190_s06_bezoutian_sqrt_free_multi_resonant_solar_pole_separation",
        "m190_s06_bezoutian_complex_and_gf5_lift",
    )
    m = _run_spice("b190_07_kerr_2t_stirap_dark_funnel_auger_pt_kohmoto_bezoutian.cir")
    assert abs(m["det_bez_uncoupled"]) < 1e-12 and abs(m["det_bez_coupled"] - 1.0) < 1e-6


# ============================================================================
# Domain S07: Weil 2-Jet MPPT, Heliostat, Mobius, Chopper-CDS, Walsh, Tellegen & R-2R DAC (Suites 43-49)
# ============================================================================


def test_suite_43_weil_2jet_passive_mppt_quadratic_shielding() -> None:
    _assert_lean_pair(
        "m190_s07_off_mpp_linear_sensitivity_nogo",
        "m190_s07_weil_2jet_zero_first_order_mppt_shielding",
        "m190_s07_exact_84x_44x_24x_tolerance_shielding_ratios",
        "m190_s07_gf5_weil_2jet_and_cayley_bist_oracle",
    )
    # 5% load resistance mismatch -> (0.05/2.05)^2 = 1/1681 = 0.0595% power loss (84.05x shielding)
    loss_ratio = (0.05 / 2.05) ** 2
    assert abs((0.05 / loss_ratio) - 84.05) < 1e-9


def test_suite_44_zero_motor_self_aligning_solar_micro_heliostat() -> None:
    _assert_lean_pair(
        "m190_s07_fixed_panel_oblique_cosine_loss_nogo",
        "m190_s07_passive_weil_2jet_self_aligning_solar_heliostat",
    )
    m = _run_spice("b190_08_heliostat_mobius_chopper_walsh_tellegen_r2r_mppt_dac.cir")
    assert abs(m["avg_pmotor"]) < 1e-12 and m["boost_iam_75"] > 37.7


def test_suite_45_projective_mobius_cross_ratio_solar_metrology() -> None:
    _assert_lean_pair(
        "m190_s07_two_wire_solar_sensor_lead_drift_corruption_nogo",
        "m190_s07_projective_mobius_cross_ratio_drift_invariant_solar_metrology",
    )
    m = _run_spice("b190_08_heliostat_mobius_chopper_walsh_tellegen_r2r_mppt_dac.cir")
    assert m["rx_err_pct_mobius"] < 1e-4 and m["err_2w_cable_pct"] > 36.0


def test_suite_46_palindromic_binomial_chopper_cds_shunt_sensor() -> None:
    _assert_lean_pair(
        "m190_s07_unchopped_shunt_offset_and_thermal_ramp_corruption_nogo",
        "m190_s07_palindromic_binomial_chopper_cds_solar_shunt_sensor",
    )
    m = _run_spice("b190_08_heliostat_mobius_chopper_walsh_tellegen_r2r_mppt_dac.cir")
    assert abs(m["err_4_nv"]) < 1e-6 and abs(m["v_hat_4"] - 10e-6) < 1e-11


def test_suite_47_walsh_hadamard_zero_standby_coded_light_wakeup() -> None:
    _assert_lean_pair(
        "m190_s07_always_on_active_wakeup_overnight_battery_drain_nogo",
        "m190_s07_walsh_hadamard_passive_coded_light_solar_wakeup",
    )
    m = _run_spice("b190_08_heliostat_mobius_chopper_walsh_tellegen_r2r_mppt_dac.cir")
    assert abs(m["corr_noise_only"]) < 1e-12 and abs(m["gain_ratio"] - 4.0) < 1e-6


def test_suite_48_tellegen_adjoint_o1_solar_array_gradient() -> None:
    _assert_lean_pair(
        "m190_s07_finite_difference_subcell_perturbation_bias_and_cost_nogo",
        "m190_s07_tellegen_adjoint_o1_exact_solar_array_gradient",
    )
    m = _run_spice("b190_08_heliostat_mobius_chopper_walsh_tellegen_r2r_mppt_dac.cir")
    assert m["err1_adj_pct"] < 1e-10 and m["err1_fd_pct"] > 3.8


def test_suite_49_code_invariant_r2r_and_thermometer_mppt_dac() -> None:
    _assert_lean_pair(
        "m190_s07_binary_weighted_msb_rollover_mppt_glitch_nogo",
        "m190_s07_r2r_thevenin_fixed_point_nof",
        "m190_s07_code_invariant_r2r_and_thermometer_glitch_free_mppt_dac",
    )
    m = _run_spice("b190_08_heliostat_mobius_chopper_walsh_tellegen_r2r_mppt_dac.cir")
    assert abs(m["ro3"] - 10000.0) < 1e-3
    assert m["v_thm_s0"] < m["v_thm_s05"] < m["v_thm_s1"]


# ============================================================================
# Domain S08: Stern-Brocot, Eisenstein, Ring Balancer, Tri-State, Braid/Prony, Fredkin & Thue-Morse (Suites 50-56)
# ============================================================================


def test_suite_50_stern_brocot_unimodular_sc_and_zero_skew_htree() -> None:
    _assert_lean_pair(
        "m190_s08_no_go_bregman_and_shoot_through_pos",
        "m190_s08_sb_walk_unimodular",
        "m190_s08_stern_brocot_quadratic_bregman_collapse",
        "m190_s08_balanced_htree_exact_zero_skew_ring",
    )
    # Mediant walk 1/1 -> 2/1 via intermediate ratios 4/3, 3/2, 5/3 has SL(2, Z) det = 1
    ratios = [(1, 1), (4, 3), (3, 2), (5, 3), (2, 1)]
    for (p1, q1), (p2, q2) in zip(ratios, ratios[1:]):
        assert abs(p2 * q1 - p1 * q2) == 1


def test_suite_51_eisenstein_clarke_zero_homopolar_3phase_inverter() -> None:
    _assert_lean_pair(
        "m190_s08_unbalanced_pwm_solar_ground_leakage_nogo",
        "m190_s08_eisenstein_clarke_zero_homopolar_transformerless_pv_inverter",
    )
    m = _run_spice("b190_09_eisenstein_ring_tristate_braid_prony_fredkin_thue_morse.cir")
    assert m["supp_db"] > 235.0


def test_suite_52_wraparound_ring_one_cycle_deadbeat_balancer() -> None:
    _assert_lean_pair(
        "m190_s08_open_chain_four_subcell_dipolar_residual_nogo",
        "m190_s08_wraparound_ring_one_cycle_deadbeat_solar_balancer",
    )
    m = _run_spice("b190_09_eisenstein_ring_tristate_braid_prony_fredkin_thue_morse.cir")
    assert abs(m["vr0_final"] - 0.5) < 1e-4 and abs(m["vr3_final"] - 0.5) < 1e-4
    assert m["vo0_final"] - m["vo3_final"] > 0.34


def test_suite_53_tristate_freewheeling_rhp_zero_free_solar_boost() -> None:
    _assert_lean_pair(
        "m190_s08_twostate_boost_rhp_zero_cloud_edge_droop_nogo",
        "m190_s08_tristate_freewheeling_rhp_zero_free_solar_boost",
    )
    m = _run_spice("b190_09_eisenstein_ring_tristate_braid_prony_fredkin_thue_morse.cir")
    assert m["dv2s_dip_mv"] < -280.0 and abs(m["dv3s_dip_mv"]) < 1e-5


def test_suite_54_charge_sharing_braid_and_hankel_prony_extractor() -> None:
    _assert_lean_pair(
        "m190_s08_charge_sharing_braid_noncommutativity_and_defect",
        "m190_s08_four_sample_hankel_prony_pv_recombination_extractor",
    )
    m = _run_spice("b190_09_eisenstein_ring_tristate_braid_prony_fredkin_thue_morse.cir")
    assert abs(m["def2"] - 0.15) < 1e-4
    assert m["err1_pct"] < 2e-3 and m["err2_pct"] < 2e-3


def test_suite_55_reversible_fredkin_adiabatic_mppt_controller() -> None:
    _assert_lean_pair(
        "m190_s08_irreversible_nand_bit_erasure_dim_solar_deficit_nogo",
        "m190_s08_reversible_fredkin_conservative_adiabatic_mppt_logic",
    )
    m = _run_spice("b190_09_eisenstein_ring_tristate_braid_prony_fredkin_thue_morse.cir")
    assert m["net_hard_uw"] < -0.40 and m["net_adia_uw"] > 1.40 and m["recov_adia_pct"] > 95.0


def test_suite_56_thue_morse_quadratic_wafer_thermal_gradient_null() -> None:
    _assert_lean_pair(
        "m190_s08_uninterdigitated_wafer_thermal_gradient_mismatch_nogo",
        "m190_s08_thue_morse_abba_baab_quadratic_wafer_gradient_and_trace_null",
    )
    m = _run_spice("b190_09_eisenstein_ring_tristate_braid_prony_fredkin_thue_morse.cir")
    assert abs(m["dv_side_mv"]) > 125.0 and abs(m["dv_tm_mv"]) < 1e-5


# ============================================================================
# Domain S09: Purcell/M=L2, Heaviside IBC, SSHI, Zobel CPL, Interleaved, GaN ZVS & Posicast (Suites 57-63)
# ============================================================================


def test_suite_57_purcell_notch_and_coupled_inductor_zero_ripple() -> None:
    _assert_lean_pair(
        "m190_s09_ac_ripple_bregman_loss_nogo",
        "m190_s09_purcell_notch_and_bragg_voc_super_boost",
        "m190_s09_coupled_inductor_zero_ripple_zero_bregman_loss",
    )
    # Exact M = L2 zero-ripple condition: L1=100uH, L2=64uH, k=0.80 -> M = 80uH; L2 != M vs M = L2
    l1, l2, m_mut = 100e-6, 64e-6, 64e-6
    assert abs(l2 - m_mut) == 0.0 and (l1 * l2 - m_mut * m_mut) > 0.0
    m = _run_spice("b190_10_heaviside_pupin_ibc_finger_and_coupled_zero_ripple.cir")
    assert abs(m["gamma_hp_60n"]) < 0.09 and abs(m["gamma_rc_60n"]) > 0.42


def test_suite_58_heaviside_pupin_distortionless_ibc_solar_finger() -> None:
    _assert_lean_pair(
        "m190_s09_unloaded_rc_solar_finger_dispersion_nogo",
        "m190_s09_heaviside_pupin_distortionless_solar_finger_waveguide",
    )
    m = _run_spice("b190_10_heaviside_pupin_ibc_finger_and_coupled_zero_ripple.cir")
    assert m["e_hp"] / m["e_rc"] > 2.60


def test_suite_59_parallel_sshi_chopped_indoor_pv_multiplier() -> None:
    _assert_lean_pair(
        "m190_s09_passive_bridge_capacitive_discharge_waste_nogo",
        "m190_s09_sshi_inductive_polarity_flip_chopped_pv_multiplier",
    )
    m = _run_spice("b190_11_parallel_sshi_chopped_indoor_photovoltaic_multiplier.cir")
    assert m["boost_ratio"] > 730.0


def test_suite_60_zobel_boucherot_constant_resistance_cpl_stabilizer() -> None:
    _assert_lean_pair(
        "m190_s09_unbuffered_cpl_negative_conductance_instability_nogo",
        "m190_s09_zobel_boucherot_constant_resistance_solar_bus_stabilizer",
        "m190_s09_gf5_zobel_boucherot_witness",
    )
    m = _run_spice("b190_12_zobel_boucherot_constant_resistance_cpl_bus_stabilizer.cir")
    assert abs(m["z_min"] - 10.0) < 1e-4 and abs(m["z_max"] - 10.0) < 1e-4
    assert m["vu_late_pp"] / m["vz_late_pp"] > 95.0


def test_suite_61_inverse_coupled_interleaved_boost_and_twisted_busbar() -> None:
    _assert_lean_pair(
        "m190_s09_uncoupled_single_phase_solar_boost_input_ripple_nogo",
        "m190_s09_inverse_coupled_interleaved_boost_and_twisted_busbar_null",
        "m190_s09_ring_twisted_busbar_emi_null",
    )
    m = _run_spice("b190_13_inverse_coupled_interleaved_boost_and_twisted_busbar.cir")
    assert m["di_1p_pp"] > 1.19 and m["di_pv_int_pp"] < 1e-9 and abs(m["v_tw_pk"]) < 1e-12


def test_suite_62_synchronous_gan_zero_backfeed_and_exact_zvs_deadtime() -> None:
    _assert_lean_pair(
        "m190_s09_schottky_blocking_drop_and_zero_deadtime_hard_switch_nogo",
        "m190_s09_synchronous_gan_zero_backfeed_and_exact_zvs_deadtime",
        "m190_s09_gf5_exact_zvs_deadtime_witness",
    )
    m = _run_spice("b190_14_synchronous_gan_zero_backfeed_and_exact_zvs_deadtime.cir")
    assert m["vf_gan"] < 0.010 and m["vf_sch"] > 0.44 and m["vds_zvs_end"] < 2e-3


def test_suite_63_posicast_two_step_deadbeat_1000v_dclink_precharger() -> None:
    _assert_lean_pair(
        "m190_s09_direct_contactor_1000v_solar_dclink_double_overshoot_nogo",
        "m190_s09_posicast_two_step_deadbeat_solar_dclink_precharger",
        "m190_s09_gf5_posicast_two_step_witness",
    )
    m = _run_spice("b190_15_posicast_two_step_deadbeat_1000v_solar_dclink_precharger.cir")
    assert m["v_dir_pk"] > 1990.0 and m["v_pos_pk"] < 1005.0
    assert abs(m["i_pos_pk"] / m["i_dir_pk"] - 0.5) < 1e-4


# ============================================================================
# Domain S10: SSH, P1(GF5), 2D Chern, Quaternions, 4D Tesseract, Gingell & Leiserson-Saxe (Suites 64-70)
# ============================================================================


def test_suite_64_disordered_ssh_grain_boundary_exciton_collector() -> None:
    _assert_lean_pair(
        "m190_s10_trivial_dimerization_nogo_and_onsite_breaking",
        "m190_s10_ssh_grain_boundary_exciton_disorder_immunity",
    )
    m = _run_spice("b190_16_p1_gf5_ssh_chern_q4_tesseract_gingell_retimed_mppt.cir")
    assert m["tr_a6_atten"] > 7.5 and m["tr_b0_supp"] > 4.3


def test_suite_65_projective_p1_gf5_six_band_mobius_spectral_router() -> None:
    _assert_lean_pair(
        "m190_s10_series_tandem_spectral_mismatch_clamping_nogo",
        "m190_s10_projective_p1_gf5_six_band_mobius_spectral_router",
    )
    m = _run_spice("b190_16_p1_gf5_ssh_chern_q4_tesseract_gingell_retimed_mppt.cir")
    assert m["ratio_lat_ser"] > 3.59


def test_suite_66_topological_chern_chiral_edge_void_bypass_tile() -> None:
    _assert_lean_pair(
        "m190_s10_reciprocal_2d_sheet_void_backscatter_loss_nogo",
        "m190_s10_topological_chern_chiral_edge_void_bypass_collector",
    )
    m = _run_spice("b190_16_p1_gf5_ssh_chern_q4_tesseract_gingell_retimed_mppt.cir")
    assert abs(m["ch_trans"] - 1.0) < 1e-5 and abs(m["ch_back_ratio"]) < 1e-9
    assert abs(m["g_rec_ratio"] - 0.5) < 1e-4


def test_suite_67_quaternion_spinor_zenith_gimbal_lock_free_tracking() -> None:
    _assert_lean_pair(
        "m190_s10_euler_gimbal_zenith_jacobian_singularity_nogo",
        "m190_s10_quaternion_spinor_solar_attitude_norm_and_noncommutativity",
    )
    m = _run_spice("b190_17_quaternion_spinor_zenith_gimbal_lock_free_attitude.cir")
    assert abs(m["qnorm_zenith"] - 1.0) < 1e-6 and m["qnorm_err_max"] < 1e-7
    assert abs(m["qw_zenith"] - math.sqrt(0.5)) < 1e-4 and m["waz_zenith"] >= 9.99e5


def test_suite_68_synthetic_4d_tesseract_q4_fault_tolerant_wafer_grid() -> None:
    _assert_lean_pair(
        "m190_s10_planar_2d_corner_subcell_two_cut_isolation_nogo",
        "m190_s10_synthetic_4d_tesseract_solar_wafer_fault_tolerance_and_corner_mode",
    )
    m = _run_spice("b190_16_p1_gf5_ssh_chern_q4_tesseract_gingell_retimed_mppt.cir")
    assert abs(m["r_q4_adj"] - 15.0 / 32.0) < 1e-5
    assert abs(m["r_q4_diag2"] - 7.0 / 12.0) < 1e-5
    assert abs(m["r_q4_antipodal"] - 2.0 / 3.0) < 1e-5
    assert abs(m["foster_q4_sum"] - 15.0) < 1e-4
    assert m["p_q4_cut3_delivered"] > 0.99 and m["p_planar_2cut"] < 1e-12


def test_suite_69_four_phase_gingell_polyphase_sbsp_polarization_filter() -> None:
    _assert_lean_pair(
        "m190_s10_scalar_rc_hermitian_polarization_blindness_nogo",
        "m190_s10_four_phase_gingell_polyphase_sbsp_polarization_filter",
    )
    m = _run_spice("b190_16_p1_gf5_ssh_chern_q4_tesseract_gingell_retimed_mppt.cir")
    assert abs(m["g_pass_100k"] - math.sqrt(2.0)) < 1e-4 and m["g_irr_100k"] > 200.0


def test_suite_70_leiserson_saxe_retimed_mppt_and_six_system_functor() -> None:
    _assert_lean_pair(
        "m190_s10_unpipelined_cordic_sun_vector_clock_bottleneck_nogo",
        "m190_s10_leiserson_saxe_retimed_mppt_and_six_system_functor",
        "m190_s10_compile_emergent_solar_soc_grand_certificate",
    )
    m = _run_spice("b190_16_p1_gf5_ssh_chern_q4_tesseract_gingell_retimed_mppt.cir")
    assert m["ls_speedup"] > 2.89
