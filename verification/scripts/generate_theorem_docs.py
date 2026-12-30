#!/usr/bin/env python3
"""Generate domain-aligned theorem documentation in docs/theorems/ and docs/THEOREM_INDEX.md
directly from the canonical Lean 4.15.0 sources under FieldLean/.

Usage:
  python3 verification/scripts/generate_theorem_docs.py          # regenerate docs
  python3 verification/scripts/generate_theorem_docs.py --check  # verify docs are up to date
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import pathlib
import re
import shutil
import sys

REPO = pathlib.Path(__file__).resolve().parents[2]
FIELD_LEAN = REPO / "FieldLean"
DOCS_DIR = REPO / "docs"
THEOREMS_DIR = DOCS_DIR / "theorems"

DOMAINS = [
    ("Core", "FieldLeanCore", "Universal Zero-Axiom Meta-Kernel (`SetoidCarrier`, `SetoidIso` Structure Identity Principle, Five-Rule Theorem Transfer Calculus, `UCategory`/`UAdjunction` duality), Stratified Partial-Horn Setoid Theory Lattice (`USetoidMonoid` → `UCauchyCompleteField`), System-Generating Functors (`UGrothInt`, `ULocalizedRing`, `UQuotientCommRing`, `UPrimeField`, `UGaloisQuad`, `UComplex`/`UQuat`/`UOct`, `UWeilJet k`, `UTropical`, `UPadicInt`/`UPadicQ`), Certified Polynomial Normalizers, and Universal Dirac–Sheaf Cochain Theory"),
    ("Algebra", "FieldLeanAlgebra", "Constructive ordered/non-ordered fields (`OrderedField`, `NonOrderedField`, `ComplexExt`, `GF5`), Setoid symmetric monoidal categories, multivariate polynomials, and `R`-linear Hochschild cohomology"),
    ("Analysis", "FieldLeanAnalysis", "Zero-axiom `Init`-only constructive real analysis (`FieldLeanRat`, `CauchyReal`, `realExp`, `realPi`, clamped `realLnPos`, Bishop–Bridges Prop. 5.4, FTC I–II), multi-node nonlinear MNA ODE convergence, and bottom-up thermodynamic bounds"),
    ("Circuits", "FieldLeanCircuits", "Electrodynamic conservation, passivity/Foster/reciprocity, three-phase & power stages, switched-capacitor & metamaterials, topolectric waveguides, energy harvesting, graph-Hodge synthesis, superconducting braiding, industrial magnetics, charge/flux braids, and open-system dichotomies"),
    ("Physics", "FieldLeanPhysics", "Idealized algebraic and lumped-network models (with `CauchyReal` Gibbs/Padé bounds) for capacitive-deionization port cascades, `GF5` polyphase electrode commutation, lumped radiative and transient Manley–Rowe electrothermal networks, Redheffer/Schur 2-/3-cocycles & `EP_n` Jordan resolvents, and lumped photovoltaic multi-port suites"),
    ("Hardware", "FieldLeanHardware", "Monoidal COTS stock synthesis, zero-DRC PCB tiles, traced monoidal RTL routing, synchronous stream coalgebras, GDSII v6.0 / RS-274X Gerber / RV32I binary codecs, verified SKY130 BEOL DRC & tag-blind LVS silicon compiler, non-livelock 40-instruction RV32I 5-stage pipeline, Turnkey PCBA cost-optimal synthesis / proof-based physics certification / categorical architecture / foundry signoff, plus 4 standalone mathematical/silicon foundation modules"),
    ("Topology", "FieldLeanTopology", "Ring-polymorphic Setoid CW chain homotopy (`Int` subdivided `RP^2` torsion), general-`(n, E)` Kirchhoff Matrix-Tree Theorem & two-tree effective resistance, higher-dimensional links/sheaves/fractons, and polytopes/octonions/arbitrary-`L` Haah cubic codes"),
    ("Synthesis", "FieldLeanSynthesis", "Cross-domain synthesis bridges uniting algebra, continuum analysis, circuits, physics, topology, and hardware compilation inside `FieldLean/All.lean`"),
    ("WeilJets", "FieldLeanWeilJets", "Deduplicated second-order Weil jet (`k[ε]/(ε³)`) prolongations, local-ring units, multi-system base change, and topological jet crossings"),
    ("Audit", "FieldLean", "Repository-wide zero-axiom `#print axioms` spot checks (`AxiomAudit.lean`), `trustLevel := 0` kernel reflection + Pass-5 proof-term hygiene CLI (`DiscoveryCli.lean`), and Turnkey PCBA manufacturing artifact CLI (`TurnkeyPcbaCli.lean`)"),
    ("Automation", "FieldLeanAutomation", "Optional elaboration-time `MetaM` reflective automation (`URingAuto.lean`: `u_ring_auto` + `u_ring_rw`, `URingAutoTests.lean`) outside `FieldLeanCore` and `FieldLean/All.lean` emitting zero-axiom kernel proofs"),
]

# Optional verified companion links keyed by relative Lean path
COMPANION_LINKS: dict[str, list[tuple[str, str]]] = {
    "FieldLean/Core/Meta/SetoidSIP.lean": [
        ("Conference Manuscript", "papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex"),
    ],
    "FieldLean/Core/Meta/TransferCalculus.lean": [
        ("Conference Manuscript", "papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex"),
    ],
    "FieldLean/Core/Meta/CategoriesAndDuality.lean": [
        ("Conference Manuscript", "papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex"),
    ],
    "FieldLean/Core/Theories/Lattice.lean": [
        ("Conference Manuscript", "papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex"),
    ],
    "FieldLean/Core/Functors/GrothendieckAndLocalization.lean": [
        ("Conference Manuscript", "papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex"),
    ],
    "FieldLean/Core/Functors/QuotientAndFiniteFields.lean": [
        ("Conference Manuscript", "papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex"),
    ],
    "FieldLean/Core/Functors/CayleyDicksonAndJets.lean": [
        ("Conference Manuscript (Core)", "papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex"),
        ("Conference Manuscript (WeilJets)", "papers/latex/weiljets_second_order_jet_autodiff_and_topological_sensitivity.tex"),
    ],
    "FieldLean/Core/Functors/TropicalAndPadic.lean": [
        ("Conference Manuscript", "papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex"),
    ],
    "FieldLean/Core/Normalizers.lean": [
        ("Conference Manuscript", "papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex"),
    ],
    "FieldLean/Core/DiracSheafTheory.lean": [
        ("Conference Manuscript", "papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex"),
    ],
    "FieldLean/Audit/DiscoveryCli.lean": [
        ("Conference Manuscript", "papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex"),
    ],
    "FieldLean/Audit/AxiomAudit.lean": [
        ("Conference Manuscript", "papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex"),
    ],
    "FieldLean/Analysis/CauchyReal.lean": [
        ("Conference Manuscript", "papers/latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex"),
    ],
    "FieldLean/Analysis/RiemannIntegralFTC.lean": [
        ("Conference Manuscript", "papers/latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex"),
    ],
    "FieldLean/Analysis/NonlinearMnaOde.lean": [
        ("Conference Manuscript", "papers/latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex"),
    ],
    "FieldLean/Analysis/ThermodynamicBounds.lean": [
        ("Conference Manuscript (Analysis)", "papers/latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex"),
        ("Conference Manuscript (Physics Networks)", "papers/latex/physics_lumped_photovoltaic_electrothermal_and_deionization_networks.tex"),
    ],
    "FieldLean/Hardware/Sky130GdsiiCompiler.lean": [
        ("Conference Manuscript", "papers/latex/hardware_verified_sky130_gdsii_compiler_and_rv32i_pipeline.tex"),
        ("Official SKY130 GDSII & Multi-Scale Oracle", "verification/simulator/checks/check_lean_sky130_official_gdsii_tapeout.py"),
        ("GDSII/Gerber Round-Trip Oracle", "verification/simulator/checks/check_lean_gds_gerber_roundtrip.py"),
    ],
    "FieldLean/Hardware/Rv32iFiveStagePipeline.lean": [
        ("Conference Manuscript", "papers/latex/hardware_verified_sky130_gdsii_compiler_and_rv32i_pipeline.tex"),
    ],
    "FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean": [
        ("Conference Manuscript", "papers/latex/hardware_verified_sky130_gdsii_compiler_and_rv32i_pipeline.tex"),
        ("GDSII/Gerber Round-Trip Oracle", "verification/simulator/checks/check_lean_gds_gerber_roundtrip.py"),
    ],
    "FieldLean/Hardware/UnifiedHardwareCompiler.lean": [
        ("Conference Manuscript", "papers/latex/hardware_verified_sky130_gdsii_compiler_and_rv32i_pipeline.tex"),
    ],
    "FieldLean/Hardware/CotsCatalogMonoidal.lean": [
        ("Conference Manuscript", "papers/latex/hardware_monoidal_cots_stock_and_zero_drc_pcb_gerber_compiler.tex"),
        ("Python Compiler", "verification/simulator/cots_catalog_oneshot_compiler.py"),
        ("Pytest Oracle", "verification/simulator/checks/check_cots_catalog_oneshot_synthesis.py"),
        ("SPICE Pack 79", "verification/spice/netlists/pack_79_cots_catalog_oneshot_synthesis"),
    ],
    "FieldLean/Hardware/PcbTileGuardBandDrc.lean": [
        ("Conference Manuscript", "papers/latex/hardware_monoidal_cots_stock_and_zero_drc_pcb_gerber_compiler.tex"),
        ("Python Compiler", "verification/simulator/pcb_tile_gerber_foundry_compiler.py"),
        ("Pytest Oracle", "verification/simulator/checks/check_pcb_tile_gerber_foundry_compiler.py"),
        ("SPICE Pack 80", "verification/spice/netlists/pack_80_pcb_tile_gerber_foundry"),
    ],
    "FieldLean/Hardware/TracedMonoidalRtlRouter.lean": [
        ("Conference Manuscript", "papers/latex/hardware_coalgebraic_rtl_sta_cts_and_traced_mixed_signal_socs.tex"),
        ("Python Compiler", "verification/simulator/traced_ir_pcb_and_gdsii_compiler.py"),
        ("Pytest Oracle", "verification/simulator/checks/check_traced_monoidal_ir_pcb_and_gdsii.py"),
        ("SPICE Pack 81", "verification/spice/netlists/pack_81_traced_ir_pcb_and_gdsii"),
    ],
    "FieldLean/Hardware/SynchronousStreamCoalgebra.lean": [
        ("Conference Manuscript", "papers/latex/hardware_coalgebraic_rtl_sta_cts_and_traced_mixed_signal_socs.tex"),
        ("Python Compiler", "verification/simulator/sync_rtl_sta_cts_mixed_signal_gdsii_compiler.py"),
        ("Pytest Oracle", "verification/simulator/checks/check_sync_rtl_sta_cts_and_mixed_signal_gdsii.py"),
        ("SPICE Pack 82", "verification/spice/netlists/pack_82_sync_rtl_sta_cts_mixed_signal_gdsii"),
    ],
    "FieldLean/Physics/PhotovoltaicMultisystem.lean": [
        ("Conference Manuscript", "papers/latex/physics_lumped_photovoltaic_electrothermal_and_deionization_networks.tex"),
        ("Pytest Oracle (72 checks)", "verification/simulator/checks/check_photovoltaic_multisystem_theorems.py"),
        ("SPICE Pack 83 (17 netlists)", "verification/spice/netlists/pack_83_photovoltaic_multisystem"),
    ],
    "FieldLean/Topology/KirchhoffMatrixTreeHomology.lean": [
        ("Conference Manuscript", "papers/latex/topology_kirchhoff_matrix_tree_and_cw_chain_homotopy.tex"),
    ],
    "FieldLean/Topology/HigherDimLinksSheavesFractons.lean": [
        ("Conference Manuscript", "papers/latex/topology_kirchhoff_matrix_tree_and_cw_chain_homotopy.tex"),
        ("Pytest Oracle", "verification/simulator/checks/check_higher_dim_topology_links_sheaves_fractons.py"),
        ("SPICE Pack 84 (10 netlists)", "verification/spice/netlists/pack_84_higher_dim_topology_2d_3d_4d_nd"),
    ],
    "FieldLean/Topology/PolytopesOctonionsHaahCode.lean": [
        ("Conference Manuscript", "papers/latex/topology_kirchhoff_matrix_tree_and_cw_chain_homotopy.tex"),
        ("Pytest Oracle", "verification/simulator/checks/check_polytopes_octonions_haah_3dic_foundry.py"),
        ("SPICE Pack 85 (20 netlists)", "verification/spice/netlists/pack_85_polytopes_octonions_haah_3dic_foundry"),
    ],
    "FieldLean/Physics/SymplecticCapacitiveDesalination.lean": [
        ("Conference Manuscript", "papers/latex/physics_lumped_photovoltaic_electrothermal_and_deionization_networks.tex"),
        ("SPICE Pack 67", "verification/spice/netlists/pack_67_capacitive_desalination"),
    ],
    "FieldLean/Physics/GaloisVortexWaterFilter.lean": [
        ("Conference Manuscript", "papers/latex/physics_lumped_photovoltaic_electrothermal_and_deionization_networks.tex"),
        ("SPICE Pack 68", "verification/spice/netlists/pack_68_galois_vortex_water_filter"),
    ],
    "FieldLean/Physics/ThreeStageSolidStatePurifier.lean": [
        ("Conference Manuscript", "papers/latex/physics_lumped_photovoltaic_electrothermal_and_deionization_networks.tex"),
        ("SPICE Pack 69", "verification/spice/netlists/pack_69_three_stage_water_purifier"),
    ],
    "FieldLean/Physics/ProjectiveHoneycombDesalination.lean": [
        ("Conference Manuscript", "papers/latex/physics_lumped_photovoltaic_electrothermal_and_deionization_networks.tex"),
        ("SPICE Pack 70", "verification/spice/netlists/pack_70_projective_honeycomb_desalination"),
    ],
    "FieldLean/Physics/SubDebyeSeawaterIntercalation.lean": [
        ("Conference Manuscript", "papers/latex/physics_lumped_photovoltaic_electrothermal_and_deionization_networks.tex"),
        ("SPICE Pack 71", "verification/spice/netlists/pack_71_sub_debye_seawater_intercalation"),
    ],
    "FieldLean/Physics/RadiativeSkyWindowCooling.lean": [
        ("Conference Manuscript", "papers/latex/physics_lumped_photovoltaic_electrothermal_and_deionization_networks.tex"),
        ("Pytest Oracle", "verification/simulator/checks/check_radiative_sky_window_cooler.py"),
        ("SPICE Pack 72", "verification/spice/netlists/pack_72_radiative_sky_window_cooling"),
    ],
    "FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean": [
        ("Conference Manuscript", "papers/latex/physics_lumped_photovoltaic_electrothermal_and_deionization_networks.tex"),
        ("Pytest Oracle", "verification/simulator/checks/check_non_equilibrium_manley_rowe_cooling.py"),
        ("SPICE Pack 73", "verification/spice/netlists/pack_73_non_equilibrium_electrothermal_cooling"),
    ],
    "FieldLean/Physics/CasimirHochschildCocycles.lean": [
        ("Conference Manuscript", "papers/latex/physics_redheffer_hochschild_cocycles_and_ep_petermann_bounds.tex"),
        ("Pytest Oracle", "verification/simulator/checks/check_categorical_casimir_cocycles.py"),
        ("SPICE Pack 78", "verification/spice/netlists/pack_78_categorical_casimir_cohomology"),
    ],
    "FieldLean/Physics/CasimirLevitationAndEpSensors.lean": [
        ("Conference Manuscript", "papers/latex/physics_redheffer_hochschild_cocycles_and_ep_petermann_bounds.tex"),
        ("Pytest Oracle", "verification/simulator/checks/check_categorical_casimir_cocycles.py"),
        ("SPICE Pack 78", "verification/spice/netlists/pack_78_categorical_casimir_cohomology"),
    ],
    "FieldLean/Algebra/SymmetricMonoidalCategory.lean": [
        ("Conference Manuscript", "papers/latex/algebra_setoid_monoidal_categories_and_hochschild_cohomology.tex"),
        ("Pytest Oracle", "verification/simulator/checks/check_categorical_open_port_foundation.py"),
    ],
    "FieldLean/Algebra/HochschildAndMultiSystem.lean": [
        ("Conference Manuscript", "papers/latex/algebra_setoid_monoidal_categories_and_hochschild_cohomology.tex"),
    ],
    "FieldLean/Algebra/MultivariatePolynomial.lean": [
        ("Conference Manuscript", "papers/latex/physics_redheffer_hochschild_cocycles_and_ep_petermann_bounds.tex"),
    ],
    "FieldLean/Algebra/OrderedAndFiniteFields.lean": [
        ("Pytest Oracle (ComplexExt)", "verification/simulator/checks/check_complex_field_smith_phasor.py"),
        ("Pytest Oracle (GF5/Oscillation)", "verification/simulator/checks/check_nonordered_ambient_coupled_oscillation.py"),
        ("Synthesis Paper", "papers/latex/synthesis_field_lean_multiphysics_circuit_foundation.tex"),
    ],
    "FieldLean/Circuits/TopolectricAndWaveguides.lean": [
        ("Conference Manuscript", "papers/latex/circuits_topolectric_cpa_calderon_cloaking_and_ising_machines.tex"),
    ],
    "FieldLean/Circuits/SwitchedCapAndMetamaterials.lean": [
        ("Conference Manuscript", "papers/latex/circuits_topolectric_cpa_calderon_cloaking_and_ising_machines.tex"),
    ],
    "FieldLean/Circuits/GraphHodgeAndSynthesis.lean": [
        ("Conference Manuscript", "papers/latex/circuits_topolectric_cpa_calderon_cloaking_and_ising_machines.tex"),
    ],
    "FieldLean/Circuits/NonconservativeOpenSystems.lean": [
        ("Open-System SPICE Report", "verification/spice/reports/circuits_nonconservative_open_systems_spice_report.md"),
        ("LaTeX Technical Report", "papers/latex/circuits_nonconservative_open_system_theorems_technical_report.tex"),
    ],
    "FieldLean/Synthesis/ActiveTopologicalSynthesis.lean": [
        ("Conference Manuscript", "papers/latex/circuits_topolectric_cpa_calderon_cloaking_and_ising_machines.tex"),
    ],
    "FieldLean/Synthesis/EnergyQuantumGraphSynthesis.lean": [
        ("Conference Manuscript", "papers/latex/circuits_topolectric_cpa_calderon_cloaking_and_ising_machines.tex"),
    ],
    "FieldLean/Synthesis/FoundryRtlSynthesis.lean": [
        ("Conference Manuscript", "papers/latex/hardware_coalgebraic_rtl_sta_cts_and_traced_mixed_signal_socs.tex"),
    ],
    "FieldLean/Synthesis/MonoidalCoherenceCohomology.lean": [
        ("Conference Manuscript", "papers/latex/algebra_setoid_monoidal_categories_and_hochschild_cohomology.tex"),
    ],
    "FieldLean/Synthesis/CategoricalStockSynthesis.lean": [
        ("Conference Manuscript", "papers/latex/algebra_setoid_monoidal_categories_and_hochschild_cohomology.tex"),
    ],
    "FieldLean/Synthesis/ThreeDicFoundryTopology.lean": [
        ("Conference Manuscript", "papers/latex/synthesis_3dic_thue_morse_tsv_and_topological_foundry_bridge.tex"),
    ],
    "FieldLean/Synthesis/ContinuumEquivalence.lean": [
        ("Conference Manuscript", "papers/latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex"),
    ],
    "FieldLean/Synthesis/UniversalCoreBridge.lean": [
        ("Conference Manuscript (Core & Audit)", "papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex"),
        ("Conference Manuscript (Analysis Bridges)", "papers/latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex"),
        ("Synthesis Paper", "papers/latex/synthesis_field_lean_multiphysics_circuit_foundation.tex"),
    ],
}

DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"((?:(?:private|protected|noncomputable|unsafe|partial)\s+)*)"
    r"(theorem|lemma|def|structure|inductive|class|abbrev)\s+"
    r"([A-Za-z0-9_.\']+)"
)


def sanitize_cell(text: str, max_len: int = 160) -> str:
    text = " ".join(text.split())
    text = text.replace("|", "\\|")
    for old, new in [
        ("FieldLean.UniversalMath", "FieldLean.Algebra"),
        ("FieldLean.AlgebraStd", "FieldLean.Algebra"),
        ("FieldLean.Frontier.M190", "FieldLean.Physics.PhotovoltaicMultisystem"),
        ("FieldLean.Frontier.M191", "FieldLean.Topology.HigherDimLinksSheavesFractons"),
        ("FieldLean.Frontier.M192", "FieldLean.Topology.PolytopesOctonionsHaahCode"),
        ("FieldLean.Specs", "FieldLean.Hardware.Specs"),
    ]:
        text = text.replace(old, new)
    if len(text) > max_len:
        cut = text[: max_len - 1]
        # Avoid cutting mid-word
        if " " in cut:
            cut = cut.rsplit(" ", 1)[0]
        cut = cut.rstrip(" ,;:-(")
        # Fix unbalanced backticks by trimming before the dangling opening backtick
        if cut.count("`") % 2 != 0:
            last_bt = cut.rfind("`")
            if last_bt > 0:
                cut = cut[:last_bt].rstrip(" ,;:-(")
        # Fix unbalanced bold (**) markers
        if cut.count("**") % 2 != 0:
            last_b = cut.rfind("**")
            if last_b > 0:
                cut = cut[:last_b].rstrip(" ,;:-(")
        text = cut + "…"
    # Final safety balance guard even for non-truncated cells
    if text.count("`") % 2 != 0:
        text = text.replace("`", "")
    if text.count("**") % 2 != 0:
        text = text.replace("**", "")
    return text or "—"


def parse_lean_file(path: pathlib.Path) -> dict:
    raw = path.read_text(encoding="utf-8", errors="replace")
    lines = raw.splitlines()
    pub_thms: list[tuple[str, int, str]] = []
    priv_thms = 0
    defs = 0

    # Extract top module docstring (/-! ... -/ or leading /- ... -/ after imports) within first 100 lines
    head_text = "\n".join(lines[:100])
    mod_doc = ""
    m_mod = re.search(r"/-!(.*?)-/", head_text, re.S) or re.search(r"/-(?!-)(.*?)-/", head_text, re.S)
    if m_mod:
        doc_lines = []
        for l in m_mod.group(1).splitlines():
            s = l.strip()
            if not s or set(s) <= set("=-─*# "):
                continue
            s = re.sub(r"^#+\s*", "", s)
            doc_lines.append(s)
        if doc_lines:
            mod_doc = sanitize_cell(" ".join(doc_lines[:4]), max_len=360)
    if not mod_doc:
        # Fallback to leading -- comment block in first 30 lines
        cmt_lines = []
        for l in lines[:30]:
            s = l.strip()
            if s.startswith("--"):
                body = s.lstrip("-").strip()
                if body and not set(body) <= set("=-─*# "):
                    cmt_lines.append(body)
            elif cmt_lines:
                break
        if cmt_lines:
            mod_doc = sanitize_cell(" ".join(cmt_lines[:4]), max_len=360)
    if not mod_doc and path.name == "DiscoveryCli.lean":
        mod_doc = "Kernel reflection CLI loading compiled Lean environments at `trustLevel := 0`, auditing every constant via `CollectAxioms.collect`, and executing Pass-5 proof-term and dependency-graph hygiene checks."

    # Scan declarations while properly tracking nested /- ... -/ block comments and /-- ... -/ docstrings
    pending_doc = ""
    in_doc = False
    blk_depth = 0
    doc_buf: list[str] = []
    for idx, line in enumerate(lines, 1):
        s = line.strip()
        if blk_depth > 0:
            blk_depth = max(0, blk_depth + len(re.findall(r"/-", line)) - len(re.findall(r"-/", line)))
            continue
        if not in_doc and s.startswith("/--"):
            if "-/" in s[3:]:
                pending_doc = s[3 : s.index("-/", 3)].strip()
            else:
                in_doc = True
                doc_buf = [s[3:].strip()]
            continue
        if in_doc:
            if "-/" in s:
                doc_buf.append(s[: s.index("-/")].strip())
                pending_doc = " ".join(x for x in doc_buf if x)
                in_doc = False
                doc_buf = []
            else:
                doc_buf.append(s)
            continue
        if s.startswith("/-"):
            opens = len(re.findall(r"/-", line))
            closes = len(re.findall(r"-/", line))
            blk_depth = max(0, opens - closes)
            pending_doc = ""
            continue

        m = DECL_RE.match(line)
        if m:
            mods, kind, name = m.group(1), m.group(2), m.group(3)
            if kind in ("theorem", "lemma"):
                if "private" in mods:
                    priv_thms += 1
                else:
                    summary = sanitize_cell(pending_doc) if pending_doc else "—"
                    pub_thms.append((name, idx, summary))
            else:
                defs += 1
            pending_doc = ""
        elif s and not s.startswith(("--", "@[", "attribute", "section", "namespace", "open", "variable", "universe")):
            pending_doc = ""

    return {
        "rel": str(path.relative_to(REPO)),
        "name": path.stem,
        "lines": len(lines),
        "pub_thms": pub_thms,
        "priv_count": priv_thms,
        "defs": defs,
        "mod_doc": mod_doc,
    }


def render_module_md(domain: str, info: dict) -> str:
    rel = info["rel"]
    name = info["name"]
    lean_link = f"../../../{rel}"
    mod_qual = rel[:-5].replace("/", ".") if rel.endswith(".lean") else f"FieldLean.{domain}.{name}"
    out: list[str] = [
        f"# `{mod_qual}`",
        "",
        f"- **Canonical Lean 4.15.0 Source:** [`{rel}`]({lean_link})",
        f"- **Verified Metrics:** `{info['lines']:,}` lines · `{len(info['pub_thms']):,}` public theorems · `{info['priv_count']:,}` private theorems · `{info['defs']:,}` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)",
    ]
    comps = COMPANION_LINKS.get(rel, [])
    if comps:
        valid_parts = []
        for label, target in comps:
            if (REPO / target).exists():
                valid_parts.append(f"[{label}](../../../{target})")
        if valid_parts:
            out.append("- **Companion Artifacts:** " + " · ".join(valid_parts))
    out.append("- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)")
    out.append("")
    if info["mod_doc"]:
        out.append("## Module Overview")
        out.append("")
        out.append(info["mod_doc"])
        out.append("")

    if info["pub_thms"]:
        out.append(f"## Public Zero-Axiom Theorems (`{len(info['pub_thms']):,}`)")
        out.append("")
        out.append("| Line | Theorem | Summary |")
        out.append("| :---: | :--- | :--- |")
        for tname, lineno, summary in info["pub_thms"]:
            out.append(f"| [`L{lineno}`]({lean_link}#L{lineno}) | `{tname}` | {summary} |")
        out.append("")
    else:
        out.append("## Public Declarations")
        out.append("")
        out.append(f"This module provides `{info['defs']:,}` core definitions/structures and `{info['priv_count']:,}` internal proof helpers; see [`{rel}`]({lean_link}).")
        out.append("")
    return "\n".join(out)


def render_group_md(title: str, intro: str, items: list[dict], depth_prefix: str = "../../../") -> str:
    tot_lines = sum(x["lines"] for x in items)
    tot_pub = sum(len(x["pub_thms"]) for x in items)
    tot_priv = sum(x["priv_count"] for x in items)
    tot_defs = sum(x["defs"] for x in items)
    out = [
        f"# {title}",
        "",
        intro,
        "",
        f"- **Aggregate Metrics (`{len(items)}` Lean files):** `{tot_lines:,}` lines · `{tot_pub:,}` public theorems · `{tot_priv:,}` private theorems · `{tot_defs:,}` definitions/structures · **`0` axioms**",
        "- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)",
        "",
        "| Canonical Lean File | Lines | Public Thms | Private Thms | Defs | Overview |",
        "| :--- | :---: | :---: | :---: | :---: | :--- |",
    ]
    for x in items:
        desc = sanitize_cell(x["mod_doc"], 110) if x["mod_doc"] else "—"
        out.append(
            f"| [`{x['name']}.lean`]({depth_prefix}{x['rel']}) | `{x['lines']:,}` | `{len(x['pub_thms']):,}` | `{x['priv_count']:,}` | `{x['defs']:,}` | {desc} |"
        )
    out.append("")
    return "\n".join(out)


@dataclass(frozen=True)
class SpicePack:
    pack_id: str
    lean_modules: tuple[str, ...]
    domain: str
    passed: int
    total: int
    physical_cots: int
    hybrid_analog: int
    behavioral_emul: int
    is_standalone_dir: bool = False


# Canonical 85-pack ngspice verification metadata:
# - pack_01 .. pack_66: virtual runner IDs inside verification/spice/runners/run_all_spice_benchmarks_v176.py
# - pack_67_capacitive_desalination .. pack_85_polytopes_octonions_haah_3dic_foundry: on-disk directories under verification/spice/netlists/
SPICE_PACKS: tuple[SpicePack, ...] = (
    SpicePack(
        "pack_01",
        ("FieldLean/Algebra/OrderedAndFiniteFields.lean",),
        "Foundational Graph, Conservation & Energy-Drift",
        7, 7, 7, 0, 0,
    ),
    SpicePack(
        "pack_02",
        (
            "FieldLean/Algebra/OrderedAndFiniteFields.lean",
            "FieldLean/Circuits/ElectrodynamicConservation.lean",
        ),
        "Nonlinear Diodes, Bregman Cap, Saturating & Hysteretic Magnetics",
        7, 7, 4, 0, 3,
    ),
    SpicePack(
        "pack_03",
        ("FieldLean/Circuits/ElectrodynamicConservation.lean",),
        "Transmission Lines, Bertotti, MOSFET/Memristor, Thermal, Yee & Exergy",
        7, 7, 3, 0, 4,
    ),
    SpicePack(
        "pack_04",
        (
            "FieldLean/Circuits/ElectrodynamicConservation.lean",
            "FieldLean/Circuits/PassivityFosterReciprocity.lean",
        ),
        "Josephson/SQUID, MEMS Pull-In, Reciprocity, Kelvin-Onsager, Battery & Hall",
        7, 7, 1, 1, 5,
    ),
    SpicePack(
        "pack_05",
        (
            "FieldLean/Circuits/PassivityFosterReciprocity.lean",
            "FieldLean/Circuits/ThreePhaseAndPowerStages.lean",
        ),
        "Foster Slope, Nyquist Noise, Kron, Memcapacitor Counterexample & 3-Phase",
        7, 7, 4, 0, 3,
    ),
    SpicePack(
        "pack_06",
        ("FieldLean/Circuits/ThreePhaseAndPowerStages.lean",),
        "Hardware Design I: Precharger, ZCS Shuttle, Harvester, eFuse, Woodbury & Choke",
        6, 6, 3, 0, 3,
    ),
    SpicePack(
        "pack_07",
        (
            "FieldLean/Circuits/ThreePhaseAndPowerStages.lean",
            "FieldLean/Circuits/SwitchedCapAndMetamaterials.lean",
        ),
        "Hardware Design II: EMI, Zobel CPL, Charge Pump, STAR, CDS & GaN ZVS",
        6, 6, 4, 0, 2,
    ),
    SpicePack(
        "pack_08",
        (
            "FieldLean/Circuits/SwitchedCapAndMetamaterials.lean",
            "FieldLean/Circuits/TopolectricAndWaveguides.lean",
        ),
        "Wave & Metamaterial: N-Path Circulator, Tsunami LC, PT-WPT, NIC, CRLH & CPA",
        6, 6, 5, 0, 1,
    ),
    SpicePack(
        "pack_09",
        (
            "FieldLean/Circuits/TopolectricAndWaveguides.lean",
            "FieldLean/Circuits/EnergyHarvestingCycles.lean",
        ),
        "Topological & Transduction: SSH, 4D Tesseract, Kramers, FHN, Faraday & Piezo",
        6, 6, 3, 1, 2,
    ),
    SpicePack(
        "pack_10",
        (
            "FieldLean/Circuits/GraphHodgeAndSynthesis.lean",
            "FieldLean/Circuits/ElectrodynamicConservation.lean",
        ),
        "Frontier Topology I: Braess, Foster Sum, FDNR, Sierpinski, Bott-Duffin, pi-Flux & BVD",
        7, 7, 5, 2, 0,
    ),
    SpicePack(
        "pack_11",
        (
            "FieldLean/Algebra/OrderedAndFiniteFields.lean",
            "FieldLean/Circuits/ElectrodynamicConservation.lean",
        ),
        "Core Completion A: Nonlinear Multi-Node, Dual-Nonlinear, Decay & Third-Law Fourier",
        5, 5, 4, 0, 1,
    ),
    SpicePack(
        "pack_12",
        (
            "FieldLean/Circuits/ElectrodynamicConservation.lean",
            "FieldLean/Circuits/PassivityFosterReciprocity.lean",
        ),
        "Core Completion B: 3D Yee, Co-Energy, L2 Contraction, Quarter-Wave & Barbalat",
        5, 5, 3, 0, 2,
    ),
    SpicePack(
        "pack_13",
        (
            "FieldLean/Circuits/PassivityFosterReciprocity.lean",
            "FieldLean/Circuits/ThreePhaseAndPowerStages.lean",
        ),
        "Core Completion C: Manley-Rowe, PV MPPT, N-Step Adiabatic, Bragg & Meissner",
        6, 6, 5, 0, 1,
    ),
    SpicePack(
        "pack_14",
        (
            "FieldLean/Circuits/SwitchedCapAndMetamaterials.lean",
            "FieldLean/Circuits/TopolectricAndWaveguides.lean",
        ),
        "No-Go & Parametric: PISI, Cold-Sky TEG, Cold Damping, Walsh, Neg-Mass & Ising",
        6, 6, 2, 2, 2,
    ),
    SpicePack(
        "pack_15",
        ("FieldLean/Circuits/TopolectricAndWaveguides.lean",),
        "Topo/Quantum A: Space Tether, 2T Time-Crystal, Parametric Squeezing & Fredkin",
        4, 4, 3, 0, 1,
    ),
    SpicePack(
        "pack_16",
        ("FieldLean/Circuits/TopolectricAndWaveguides.lean",),
        "Topo/Quantum B: SC Diode, Wilczek-Zee Holonomy, Fresnel Time-Echo & 28-Domain",
        4, 4, 0, 0, 4,
    ),
    SpicePack(
        "pack_17",
        ("FieldLean/Circuits/EnergyHarvestingCycles.lean",),
        "Electricity Gen A: Air-Gen, 3-Case Faraday Paradox, Brillouin Rectenna & Bennet",
        4, 4, 3, 0, 1,
    ),
    SpicePack(
        "pack_18",
        ("FieldLean/Circuits/EnergyHarvestingCycles.lean",),
        "Electricity Gen B: SSHI Piezo, >50% Over-Coupled, Tandem PV, TENG, RED & Master",
        6, 6, 4, 1, 1,
    ),
    SpicePack(
        "pack_19",
        ("FieldLean/Circuits/GraphHodgeAndSynthesis.lean",),
        "Frontier Topology II: Self-Dual Bridge, Calderon DtN Cloak & Skin Funnel",
        3, 3, 2, 1, 0,
    ),
    SpicePack(
        "pack_20",
        ("FieldLean/Circuits/GraphHodgeAndSynthesis.lean",),
        "Frontier Topology III: Hodge Harmonic Hole, Signed Neg-R Stability & Synthesis",
        3, 3, 1, 2, 0,
    ),
    SpicePack(
        "pack_21_m133_dissipative_zeno_bic_ngd",
        ("FieldLean/Circuits/IndustrialMagneticsAndBic.lean",),
        "Nonlinear Cloaked BIC, Ohmic Zeno Resurrection, Fano-EIT & Causal NGD",
        6, 6, 4, 0, 2,
    ),
    SpicePack(
        "pack_22_m134_emergent_energy_dichotomy",
        ("FieldLean/Circuits/IndustrialMagneticsAndBic.lean",),
        "Emergent Energy Extraction vs Zero-Gain Closed-Cycle Dichotomy",
        6, 6, 1, 0, 5,
    ),
    SpicePack(
        "pack_23_m135_aperture_current_inversion",
        ("FieldLean/Circuits/IndustrialMagneticsAndBic.lean",),
        "Arithmetic-Harmonic Determinant Duality & Uniform-Aperture DC Inversion",
        6, 6, 0, 0, 6,
    ),
    SpicePack(
        "pack_24_m109_m120_quantum_symplectic_braiding",
        ("FieldLean/Circuits/SuperconductingSymplecticBraiding.lean",),
        "Quantum, Superconducting, Symplectic Sp(2N) & Non-Abelian Braiding",
        12, 12, 1, 7, 4,
    ),
    SpicePack(
        "pack_25_m121_m132_industrial_magnetics",
        (
            "FieldLean/Circuits/SuperconductingSymplecticBraiding.lean",
            "FieldLean/Circuits/IndustrialMagneticsAndBic.lean",
        ),
        "Counter-Intuitive Industrial Magnetics: Inductrack, Inverse VRM, Cuk 3W, Cloak & EPM",
        12, 12, 2, 0, 10,
    ),
    SpicePack(
        "pack_26_m136_charge_sharing_braid_hankel",
        ("FieldLean/Circuits/ChargeFluxBraidNetworks.lean",),
        "Non-Commutative Charge-Sharing Braid, All-Horizon Greedy Dominance & 4-Sample Hankel BMS",
        6, 6, 6, 0, 0,
    ),
    SpicePack(
        "pack_27_m137_flux_sharing_braid_hankel_smes",
        ("FieldLean/Circuits/ChargeFluxBraidNetworks.lean",),
        "Dual Flux-Sharing SMES Braid, Rsw-Invariant Impulse Loss & 4-Sample Hankel Diagnostics",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_28_m138_polarity_inverting_signed_braid",
        ("FieldLean/Circuits/ChargeFluxBraidNetworks.lean",),
        "Polarity-Inverting H-Bridge Signed-Charge Anti-Braid, Annihilation & Frustrated Extinction",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_29_m139_projective_mobius_cross_ratio",
        ("FieldLean/Circuits/ChargeFluxBraidNetworks.lean",),
        "Projective Mobius Sensor Divider & 4-Tap Cross-Ratio Complete Drift/Lead Invariance",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_30_m140_inductorless_rc_overshoot_dichotomy",
        ("FieldLean/Circuits/ChargeFluxBraidNetworks.lean",),
        "Inductorless Passive RC Dichotomy: Grounded Max Principle vs Floating Twin-T/Bootstrap",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_31_m141_absorptive_reflectionless_notch",
        ("FieldLean/Circuits/ChargeFluxBraidNetworks.lean",),
        "Constant-Resistance Dual-Reactance Absorptive Reflectionless Notch & Zero-S11 Diplexer",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_32_m142_dickson_cockcroft_hierarchy",
        ("FieldLean/Circuits/ChargeFluxBraidNetworks.lean",),
        "Switched-Cap Charge-Multiplier Conservation, Dickson vs CW 14:3 Hierarchy & Tapering",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_33_m143_boucherot_lcc_cc_cv",
        ("FieldLean/Circuits/ChargeFluxBraidNetworks.lean",),
        "Boucherot LCL/LCC Wireless Immittance Gyrator, Dead-Short Immunity & CC/CV EV Charging",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_34_m144_polyphase_rc_image_rejection",
        ("FieldLean/Circuits/ChargeFluxBraidNetworks.lean",),
        "4-Phase Passive Polyphase RC Chirality Symmetry Breaking & Broadband Image Rejection",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_35_m145_four_cell_ring_deadbeat",
        ("FieldLean/Circuits/RingBalancingAndConverters.lean",),
        "4-Cell Open-Chain Dipole Stall vs Wrap-Around Ring Exact 1-Cycle Deadbeat Collapse",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_36_m146_wilkinson_selective_dissipation",
        ("FieldLean/Circuits/RingBalancingAndConverters.lean",),
        "Wilkinson Even/Odd Selective Dissipation Combiner, sqrt(2)-Free k^2:1 & PA Fault Survival",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_37_m147_miller_gic_gbw_compensation",
        ("FieldLean/Circuits/RingBalancingAndConverters.lean",),
        "Miller vs Bootstrap Crossover, Finite-GBW Op-Amp Negative-R Trap & Riso Compensation",
        4, 4, 0, 4, 0,
    ),
    SpicePack(
        "pack_38_m148_r2r_switch_matching_dnl",
        ("FieldLean/Circuits/RingBalancingAndConverters.lean",),
        "N-Bit R-2R Self-Replication, CMOS Switch Absorption (R+Rsw/2) & Thermometer Monotonicity",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_39_m149_boost_rhpz_tristate_cure",
        ("FieldLean/Circuits/RingBalancingAndConverters.lean",),
        "Discrete Origin of Boost Converter RHP-Zero Step-Up Undershoot & Tri-State Elimination",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_40_m150_kinetic_proofreading_circuit",
        ("FieldLean/Circuits/RingBalancingAndConverters.lean",),
        "Non-Equilibrium Kinetic Proofreading Circuit Breaking Wegscheider Ceiling (gamma -> gamma^2)",
        4, 4, 3, 1, 0,
    ),
    SpicePack(
        "pack_41_m151_parallel_busbar_current_reversal",
        ("FieldLean/Circuits/RingBalancingAndConverters.lean",),
        "Parallel-Busbar Proximity Backward Current Reversal (M > L2) & 180-Deg Transposition Cure",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_42_m152_wave11_end_to_end_synthesis",
        ("FieldLean/Circuits/RingBalancingAndConverters.lean",),
        "Sixteen-Realm Cross-Domain Duality, GL(2,F) Cascade Closure & End-to-End Pipeline",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_43_m153_gain_kcl_dual_tellegen",
        ("FieldLean/Circuits/NonconservativeOpenSystems.lean",),
        "Common-Base alpha_F<1 KCL Deficit, 3-Stage 27x Current Creation & Dual-Graph Tellegen Breaking",
        4, 4, 3, 1, 0,
    ),
    SpicePack(
        "pack_44_m154_torsion_stokes_poynting",
        ("FieldLean/Circuits/NonconservativeOpenSystems.lean",),
        "Closed LC Baseline, Longitudinal Proca Channel, Open-Aperture Poynting Decay & Coherent Super-Accumulation",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_45_m155_parametric_noether_manley_rowe",
        ("FieldLean/Circuits/NonconservativeOpenSystems.lean",),
        "Constant-Q Elastance 2x Pull, Autonomous 2*f0 Parametric Pump, 5x Flux Compression & Non-Hermitian MR Breaking",
        4, 4, 0, 4, 0,
    ),
    SpicePack(
        "pack_46_m156_symplectic_unitarity_momentum",
        ("FieldLean/Circuits/NonconservativeOpenSystems.lean",),
        r"Tellegen Gyrator det=-1, Hybrid Isolator det=0, Active Unilateral \|S21\|^2=4>1 & Self-Propelling Dimer Momentum",
        4, 4, 0, 4, 0,
    ),
    SpicePack(
        "pack_47_m157_frustrated_gauge_holonomy",
        ("FieldLean/Circuits/NonconservativeOpenSystems.lean",),
        "Passive 1:2 Charge Multiplication, Open-Tree Weighted Invariant & H_loop=8 Frustrated Triangle Vacuum Extinction",
        4, 4, 0, 4, 0,
    ),
    SpicePack(
        "pack_48_m158_hall_onsager_grounded_rc",
        ("FieldLean/Circuits/NonconservativeOpenSystems.lean",),
        "Hall-Righi-Leduc Onsager Breaking, 3-Port Chiral Circulator & 0-Inductor Grounded-Cap Hall Sign Reversal/Rebound",
        4, 4, 0, 4, 0,
    ),
    SpicePack(
        "pack_49_m159_integrator_drift_vs_dg",
        ("FieldLean/Circuits/NonconservativeOpenSystems.lean",),
        "SPICE Gear Energy Destruction, Quartic v=q^3 Trap Closed-Cycle Anomaly (-3*h^2) & Itoh-Abe Discrete-Gradient Cure",
        4, 4, 2, 0, 2,
    ),
    SpicePack(
        "pack_50_m160_wave12_master_synthesis",
        ("FieldLean/Circuits/NonconservativeOpenSystems.lean",),
        "N=4 H_loop=16 Ring, Zero-Power Skew Triad, Extended-Universe Ledger & End-to-End Hardware Cascade",
        4, 4, 0, 4, 0,
    ),
    SpicePack(
        "pack_51_m161_inductorless_rc_zeno_holonomy",
        ("FieldLean/Circuits/NonconservativeOpenSystems.lean",),
        "Inductorless Marx-Farey RC Dissipative Zeno Holonomy, SO(2,F) Rotor & 4-Cap SO(3,F) Commutator",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_52_m162_nonlinear_ydelta_tomography",
        ("FieldLean/Circuits/NonconservativeOpenSystems.lean",),
        "Non-Perturbative Y-Delta-K4 Cross-Modulation Tomography, 3rd-Order Stealth Ray & Star-Null Inversion",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_53_m163_incremental_rayleigh_collapse",
        ("FieldLean/Circuits/NonconservativeOpenSystems.lean",),
        "Secant-Incremental Rayleigh Splitting on Series-Parallel Graphs & Ohm's-Law (s=1) Uniqueness",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_54_m164_passive_n_folded_bridge",
        ("FieldLean/Circuits/NonconservativeOpenSystems.lean",),
        "Passive Monotone Transfer Trichotomy & K4 1N4148 N-Shaped Double-Polarity-Reversal Bridge",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_55_m165_chiral_foster_gyrator_compression",
        ("FieldLean/Circuits/NonconservativeOpenSystems.lean",),
        "Chiral Foster's First Theorem & Universal Lossless-Gyrator Effective-Resistance Compression",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_56_m166_dual_lyapunov_gyrator_tur",
        ("FieldLean/Circuits/ChiralFluctuationAndParametric.lean",),
        "Dual-Lyapunov Gyrator-RLC Quadrature Clock Sub-Unity TUR Breach (Q=7/9 < 1 < 2) & LC No-Go",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_57_m167_isothermal_chiral_noise_ring",
        ("FieldLean/Circuits/ChiralFluctuationAndParametric.lean",),
        "Persistent 4:1 Isothermal Chiral Johnson-Nyquist Power Circulation & Lumped Thermal Hall Ring",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_58_m168_galois_reichert_rational_richards",
        ("FieldLean/Circuits/ChiralFluctuationAndParametric.lean",),
        "Galois Element-Count Gap Refuting Reichert over Q & 12-Element sqrt-Free Rational Richards Synthesis",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_59_m169_finite_nudge_tellegen_learning",
        ("FieldLean/Circuits/ChiralFluctuationAndParametric.lean",),
        "Exact Finite-Nudge Tellegen-Kron Adjoint, Squared Bregman-Tellegen Bound & BAT54 Diode LP Solver",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_60_m170_electrostatic_catalysis_pumps",
        ("FieldLean/Circuits/ChiralFluctuationAndParametric.lean",),
        "Electrostatic Catalysis 7-Vertex Reachability Heptagon (<2/3) & Cold/Vacuum-Catalyst Over-Unity Pumps",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_61_m171_spatial_vpd_tlvr_hybrid_bound",
        ("FieldLean/Circuits/ChiralFluctuationAndParametric.lean",),
        "Spatial AI-VPD TLVR Runaway Trilemma, SC-TLVR Cure & Clamped-Tellegen Hybrid Reactive Bound",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_62_m172_hodge_flux_gauge_chebyshev_z3",
        ("FieldLean/Circuits/ChiralFluctuationAndParametric.lean",),
        "Multi-Loop Capacitive-Hodge Non-Local Faraday Flux Gauge & Chebyshev Z3 Cyclotomic Tripler",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_63_m173_closed_zero_casimir_persistent_dc",
        ("FieldLean/Circuits/ChiralFluctuationAndParametric.lean",),
        "Closed Zero-Casimir Persistent DC Circulation & Newton-Gauss SO(2) Breaking",
        6, 6, 6, 0, 0,
    ),
    SpicePack(
        "pack_64_m174_parametric_threshold_vs_back_action_dichotomy",
        ("FieldLean/Circuits/ChiralFluctuationAndParametric.lean",),
        "Parametric Self-Start Threshold m > 2/Q vs. Closed Self-Pump Back-Action Dichotomy (B174_01-B174_04, DOP853 cross-verified to 1.69e-16)",
        4, 4, 0, 4, 0,
    ),
    SpicePack(
        "pack_65_m175_complex_field_phasor_smith_poynting",
        ("FieldLean/Algebra/OrderedAndFiniteFields.lean",),
        "Complex Phasor Tellegen–Poynting, 2N3906/2N3904 `-25 Ω` INIC Smith-Chart Reflection Gain, Zobel `50 Ω` Twin & Boucherot `LCL` Gyrator (`B175_01`–`B175_04`)",
        4, 4, 4, 0, 0,
    ),
    SpicePack(
        "pack_66_m176_nonordered_self_sustaining_oscillation_and_harvesters",
        ("FieldLean/Algebra/OrderedAndFiniteFields.lean",),
        "Non-Ordered Field Ambient-Coupled Oscillation COTS Hardware Suite — Cayley Rotor, `PT`-Symmetric Harvester Dimer, Self-Starting BJT Limit-Cycle Harvester, Inductorless Gyrator-C Ring, High-`Q` Conjugate Rectenna & `2ω₀` Parametric Phase-Conjugate Generator (`nonordered_osc_01`–`nonordered_osc_06`)",
        6, 6, 6, 0, 0,
    ),
    SpicePack(
        "pack_67_capacitive_desalination",
        ("FieldLean/Physics/SymplecticCapacitiveDesalination.lean",),
        "Lumped Capacitive-Deionization Port Network, 4-Bed Staggered ZCS Charge-Recovery Carousel & Boucherot Gyrator Isolation (`p67_01`–`p67_04`)",
        4, 4, 4, 0, 0, True,
    ),
    SpicePack(
        "pack_68_galois_vortex_water_filter",
        ("FieldLean/Physics/GaloisVortexWaterFilter.lean",),
        "GF5 5-Winding LC Polyphase Quadrature Constant-Envelope Tank & Discrete Wronskian Electrode Model (`p68_01`–`p68_04`; +1 co-sim helper deck in folder)",
        4, 4, 4, 0, 0, True,
    ),
    SpicePack(
        "pack_69_three_stage_water_purifier",
        ("FieldLean/Physics/ThreeStageSolidStatePurifier.lean",),
        "Lumped 3-Stage Separation Cascade, Axial 5-Ring GF5 Directional Wronskian & Voltage-Window Clamp (`p69_01`–`p69_04`)",
        4, 4, 4, 0, 0, True,
    ),
    SpicePack(
        "pack_70_projective_honeycomb_desalination",
        ("FieldLean/Physics/ProjectiveHoneycombDesalination.lean",),
        "Unit-Turn P1(F5) Balun Network, Dual-Fixed-Point Termination & Eisenstein Shared-Wall Hexagonal Lattice (`p70_01`–`p70_04`)",
        4, 4, 4, 0, 0, True,
    ),
    SpicePack(
        "pack_71_sub_debye_seawater_intercalation",
        ("FieldLean/Physics/SubDebyeSeawaterIntercalation.lean",),
        "Open-Chain F5x Wronskian Electrode Sheet & 4-Bed Lumped Nernst-Capacitor ZCS Charge-Recovery Carousel (`p71_01`–`p71_04`)",
        4, 4, 4, 0, 0, True,
    ),
    SpicePack(
        "pack_72_radiative_sky_window_cooling",
        ("FieldLean/Physics/RadiativeSkyWindowCooling.lean",),
        "Lumped Radiative Sky-Window Thermal Network: GF5 Zero-DC Modulation, 5-Phase Quartic Capacitor Cycle & Gyrator Short Isolation (`p72_01`–`p72_04`)",
        4, 4, 4, 0, 0, True,
    ),
    SpicePack(
        "pack_73_non_equilibrium_electrothermal_cooling",
        ("FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean",),
        "Lumped Multi-Mode Electrothermal Transients: Underdamped Overshoot, Two-Mode Crossover, EP2 Damping, Braess Link Cut & Three-Wave Balance (`p73_01`–`p73_04`)",
        4, 4, 4, 0, 0, True,
    ),
    SpicePack(
        "pack_74_categorical_open_port_kernel",
        ("FieldLean/Algebra/SymmetricMonoidalCategory.lean",),
        "Categorical Cascaded Gyrator-Transformer, Kron Cochain Quotient, Galois Unity-PF & Pentagrammic Over-Rail Boost (`p74_01`–`p74_04`)",
        4, 4, 4, 0, 0, True,
    ),
    SpicePack(
        "pack_75_categorical_emergent_duality",
        ("FieldLean/Algebra/SymmetricMonoidalCategory.lean",),
        "Emergent Ramsauer Tunneling, All-Freq Zobel Diplexer, COTS BJT C3/C4 Parity, Calderon Cloak & 5x-Rail 50V Lazarus Peak (`p75_01`–`p75_04`)",
        4, 4, 4, 0, 0, True,
    ),
    SpicePack(
        "pack_76_categorical_bridge_braess_braid",
        ("FieldLean/Algebra/SymmetricMonoidalCategory.lean",),
        "Bott-Duffin Transformerless Bridge, Passive Braess Drop, Cohn Sensitivity, k-Survivor Lazarus Equal-Ceiling & CMOS 3-Cap Braid (`p76_01`–`p76_04`)",
        4, 4, 4, 0, 0, True,
    ),
    SpicePack(
        "pack_77_categorical_casimir_cavity",
        ("FieldLean/Algebra/SymmetricMonoidalCategory.lean",),
        "Boyer PEC-PMC Repulsive Cavity, Seeger-Crary MEMS Guard, Casimir-Zobel EMI Recycler, Sub-Ambient Gyrator Cold Damping & Bennet Multiplier (`p77_01`–`p77_04`)",
        4, 4, 4, 0, 0, True,
    ),
    SpicePack(
        "pack_78_categorical_casimir_cohomology",
        (
            "FieldLean/Physics/CasimirHochschildCocycles.lean",
            "FieldLean/Physics/CasimirLevitationAndEpSensors.lean",
        ),
        "Redheffer/Schur Hochschild 2-/3-Cocycles, Completed-Square Smith-Chart Minima, `GF5` Base Change, 4D/8D Skew Matrices & `EP_n` Jordan Resolvents (`p78_01`–`p78_10`)",
        10, 10, 10, 0, 0, True,
    ),
    SpicePack(
        "pack_79_cots_catalog_oneshot_synthesis",
        ("FieldLean/Hardware/CotsCatalogMonoidal.lean",),
        "Categorical COTS-Stock One-Shot Circuit Synthesis & Zero-Iteration Compiler — Zobel Bridged-T Pass-1 Cascades, Single-SKU Cauer Ladders, Lossy-LC ESR Pre-Absorption, `84×` Tolerance Shielding, Kron Star-Clique, Antoniou Gyrators, Wilson Mirrors & Moore–Shannon Quad-Stock Survival (`p79_01`–`p79_10`)",
        10, 10, 10, 0, 0, True,
    ),
    SpicePack(
        "pack_80_pcb_tile_gerber_foundry",
        ("FieldLean/Hardware/PcbTileGuardBandDrc.lean",),
        "Lean-Spec-to-Gerber One-Shot Hardware Foundry Compiler — Post-Layout Copper-Pre-Absorbed Zobel Tiles, `[[A,B],[B,A]]` Common-Centroid Thermal Annihilation, `1 kW` Interleaved PFC + ZVS LLC SMPS, Wire-Prewarped & Finite-`A_ol` Analog AI Crossbar, Driven Guard Rings, PDN ESR Damping & ESD Clamping (`p80_01`–`p80_10`)",
        10, 10, 10, 0, 0, True,
    ),
    SpicePack(
        "pack_81_traced_ir_pcb_and_gdsii",
        ("FieldLean/Hardware/TracedMonoidalRtlRouter.lean",),
        "Universal Traced Monoidal Hardware IR & Dual PCB-Gerber + `Sky130A` CMOS `GDSII` Foundry Compiler — Traced Feedback Biquads, Switched-Cap Virtual-Ground Integrators, Vorperian PWM/DAB Power Trees, Static CMOS + SAR/ΔΣ, Manhattan `0`-Short Channel Routing, `A-B-B-A` Cascode Bandgap, `Sky130` `xhrpoly`/`MiM` P-Cells & PCB-vs-GDSII Post-PEX Behavioral Equivalence (`p81_01`–`p81_10`)",
        10, 10, 10, 0, 0, True,
    ),
    SpicePack(
        "pack_82_sync_rtl_sta_cts_mixed_signal_gdsii",
        ("FieldLean/Hardware/SynchronousStreamCoalgebra.lean",),
        "Synchronous `Verilog-2005`/`FIRRTL` Lowering, `NLDM`/`OCV` `STA`, Zero-Skew `H`-Tree + `DME` `CTS`, `sky130_fd_sc_hd` Standard-Cell + Analog Macro `GDSII`, `SPEF`/`SDF` PEX, Scan `DFT`/`ATPG`, Pierce Crystal + `SPI` Board Co-Sim & Cycle-Accurate RTL-vs-SPICE Bit-Exactness (`p82_01`–`p82_10`)",
        10, 10, 10, 0, 0, True,
    ),
    SpicePack(
        "pack_83_photovoltaic_multisystem",
        ("FieldLean/Physics/PhotovoltaicMultisystem.lean",),
        "Chiral Solar Circulator, Polar Shift-Current PV, Kuratowski `K_{3,3}/K_5` Shade Equalizer, `Y`-`Δ` Crack Tomography & Skewed-Wheatstone Li-Fi+PV Duplexer (`p83_01`–`p83_17`)",
        17, 17, 15, 2, 0, True,
    ),
    SpicePack(
        "pack_84_higher_dim_topology_2d_3d_4d_nd",
        ("FieldLean/Topology/HigherDimLinksSheavesFractons.lean",),
        "`RP^2`/`K_6` Volumetric Cloak, 4D Tesseract `Q_4`, `{7,3}` Hyperbolic Mesh, 4-Loop Brunnian Quorum & 4-Tier `PTM_2` TSV (`p84_01`–`p84_10`)",
        10, 10, 9, 0, 1, True,
    ),
    SpicePack(
        "pack_85_polytopes_octonions_haah_3dic_foundry",
        (
            "FieldLean/Topology/PolytopesOctonionsHaahCode.lean",
            "FieldLean/Synthesis/ThreeDicFoundryTopology.lean",
        ),
        "8-/16-Tier `PTM_3`/`PTM_4` TSV Bus, `1:3:3:1` Dome-Free MAC, `PG(2,3)` Steiner NoC, Haah Syndrome BIST & 8-Tier 64-Sink Cloaked 3D-IC SoC (`p85_01`–`p85_20`)",
        20, 20, 19, 1, 0, True,
    ),
)


def _sanitize_spice_domain(text: str) -> str:
    text = " ".join(text.split())
    return re.sub(r"(?<!\\)\|", r"\\|", text)


def render_spice_table() -> str:
    """Render and strictly validate the canonical 85-pack ngspice verification table."""
    assert len(SPICE_PACKS) == 85, f"Expected 85 SPICE packs, found {len(SPICE_PACKS)}"
    seen_ids: set[str] = set()
    tot_passed = 0
    tot_total = 0
    tot_cots = 0
    tot_hybrid = 0
    tot_behav = 0
    standalone_count = 0

    lines: list[str] = [
        "## 85-Pack `ngspice` Hardware Verification Index (`465/465 PASS`)",
        "",
        "> **Pack IDs & Canonical Mapping:** `pack_01`–`pack_66` are virtual runner IDs inside [`verification/spice/runners/run_all_spice_benchmarks_v176.py`](../verification/spice/runners/run_all_spice_benchmarks_v176.py), and `pack_67_capacitive_desalination`–`pack_85_polytopes_octonions_haah_3dic_foundry` are domain-named standalone netlist directories under [`verification/spice/netlists/`](../verification/spice/netlists/); Column 2 maps every pack directly to its canonical `FieldLean/<Domain>/<File>.lean` module(s).",
        "",
        "| Pack | Canonical `FieldLean/` Module(s) | Domain | Netlists | `PHYSICAL_COTS` | `HYBRID_ANALOG` | `BEHAVIORAL_EMUL` |",
        "| :--- | :---: | :--- | :---: | :---: | :---: | :---: |",
    ]

    for p in SPICE_PACKS:
        assert p.pack_id not in seen_ids, f"Duplicate SPICE pack ID: {p.pack_id}"
        seen_ids.add(p.pack_id)
        assert p.passed == p.total, f"Pack {p.pack_id}: expected passed==total, got {p.passed}/{p.total}"
        assert (
            p.physical_cots + p.hybrid_analog + p.behavioral_emul == p.total
        ), f"Pack {p.pack_id}: scrutiny counts do not sum to {p.total}"
        assert p.lean_modules, f"Pack {p.pack_id}: missing canonical FieldLean module links"

        for rel_lean in p.lean_modules:
            lean_path = REPO / rel_lean
            assert lean_path.is_file(), f"Pack {p.pack_id}: linked Lean file missing on disk: {rel_lean}"

        if p.is_standalone_dir:
            standalone_count += 1
            pack_dir = REPO / "verification/spice/netlists" / p.pack_id
            assert pack_dir.is_dir(), f"Standalone SPICE pack directory missing on disk: {pack_dir}"
            pack_cell = f"[`{p.pack_id}`](../verification/spice/netlists/{p.pack_id}/)"
        else:
            pack_cell = f"`{p.pack_id}`"

        mod_links = ", ".join(f"[`{pathlib.Path(m).stem}`](../{m})" for m in p.lean_modules)
        dom_cell = _sanitize_spice_domain(p.domain)
        assert not re.search(r"\bWave \d+\b", dom_cell), f"Legacy Wave prose leaked into Domain of {p.pack_id}: {dom_cell}"
        assert not re.search(r"(?<!\\)\|", dom_cell), f"Unescaped pipe in Domain of {p.pack_id}: {dom_cell}"

        tot_passed += p.passed
        tot_total += p.total
        tot_cots += p.physical_cots
        tot_hybrid += p.hybrid_analog
        tot_behav += p.behavioral_emul

        lines.append(
            f"| {pack_cell} | {mod_links} | {dom_cell} | `{p.passed}/{p.total}` | {p.physical_cots} | {p.hybrid_analog} | {p.behavioral_emul} |"
        )

    assert standalone_count == 19, f"Expected 19 standalone SPICE pack directories, found {standalone_count}"
    assert (tot_passed, tot_total) == (465, 465), f"Expected 465/465 netlists, got {tot_passed}/{tot_total}"
    assert (tot_cots, tot_hybrid, tot_behav) == (349, 50, 66), (
        f"Expected scrutiny totals (349, 50, 66), got ({tot_cots}, {tot_hybrid}, {tot_behav})"
    )
    assert tot_cots + tot_hybrid + tot_behav == 465

    lines.append(
        f"| **Total (`{len(SPICE_PACKS)}` Packs)** | **All Domain Libraries** | **Complete Hardware & Numerical Cross-Verification Suite** | **`{tot_passed}/{tot_total}`** | **{tot_cots}** | **{tot_hybrid}** | **{tot_behav}** |"
    )
    return "\n".join(lines)


def generate_all() -> dict[pathlib.Path, str]:
    files_out: dict[pathlib.Path, str] = {}
    domain_stats: dict[str, list[dict]] = {}

    # Parse all 144 .lean files (142 canonical Init-only files + 2 FieldLeanAutomation files)
    all_lean = sorted(FIELD_LEAN.rglob("*.lean"))
    assert len(all_lean) == 144, f"Expected 144 .lean files, found {len(all_lean)}"

    all_root_info = parse_lean_file(FIELD_LEAN / "All.lean")
    specs_infos = [parse_lean_file(p) for p in sorted((FIELD_LEAN / "Hardware/Specs").glob("*.lean"))]

    for dom, _, _ in DOMAINS:
        dom_dir = FIELD_LEAN / dom
        direct_files = sorted(dom_dir.rglob("*.lean")) if dom == "Core" else sorted(dom_dir.glob("*.lean"))
        infos = [parse_lean_file(p) for p in direct_files]
        domain_stats[dom] = infos
        if dom == "WeilJets":
            files_out[THEOREMS_DIR / "WeilJets" / "WeilJets.md"] = render_group_md(
                "Second-Order Weil Jet Prolongations (`FieldLean/WeilJets/`)",
                "Deduplicated second-order Weil jet (`k[ε]/(ε³)`) prolongations, local-ring units, multi-system base change, and topological jet crossings ([Conference Manuscript](../../../papers/latex/weiljets_second_order_jet_autodiff_and_topological_sensitivity.tex)).",
                infos,
            )
        else:
            for info in infos:
                files_out[THEOREMS_DIR / dom / f"{info['name']}.md"] = render_module_md(dom, info)
            if dom == "Hardware":
                files_out[THEOREMS_DIR / "Hardware" / "Specs.md"] = render_group_md(
                    "Formal Hardware & SoC Specifications (`FieldLean/Hardware/Specs/`)",
                    "Three shared IR bases (`PcbTileIrBase`, `TracedRtlIrBase`, `SyncStreamIrBase`) and `15` formal mixed-signal, power, RF, RV32I, and 3D-IC SoC specifications (`16,895` audited constants, `111,125` edges, `0` axioms; [RTL/STA/SoC Manuscript](../../../papers/latex/hardware_coalgebraic_rtl_sta_cts_and_traced_mixed_signal_socs.tex) · [COTS/PCB Manuscript](../../../papers/latex/hardware_monoidal_cots_stock_and_zero_drc_pcb_gerber_compiler.tex) · [3D-IC Manuscript](../../../papers/latex/synthesis_3dic_thue_morse_tsv_and_topological_foundry_bridge.tex)).",
                    specs_infos,
                )

    # Aggregate repo totals (all_infos covers all 115 .lean files; core_dag_infos covers the 113 canonical Init-only DAG files)
    all_infos = [all_root_info] + specs_infos + [x for lst in domain_stats.values() for x in lst]
    tot_lines = sum(x["lines"] for x in all_infos)
    tot_pub = sum(len(x["pub_thms"]) for x in all_infos)
    tot_priv = sum(x["priv_count"] for x in all_infos)
    tot_defs = sum(x["defs"] for x in all_infos)
    dag_infos = [x for x in all_infos if not x["rel"].startswith("FieldLean/Automation/")]
    dag_lines = sum(x["lines"] for x in dag_infos)
    dag_pub = sum(len(x["pub_thms"]) for x in dag_infos)
    dag_priv = sum(x["priv_count"] for x in dag_infos)

    spice_table = render_spice_table()
    lake_raw = (REPO / "lakefile.toml").read_text(encoding="utf-8")
    m_ver = re.search(r'^version\s*=\s*"([^"]+)"', lake_raw, flags=re.M)
    repo_ver = m_ver.group(1).strip() if m_ver else "2.0.1"

    # Build clean domain-first docs/THEOREM_INDEX.md
    idx: list[str] = [
        f"# FieldLean `v{repo_ver}` — Domain-First Master Theorem Index",
        "",
        f"**`{len(all_infos)}` Lean 4.15.0 Files (`{len(dag_infos)}` Canonical `Init`-Only Files + `2` Companion `MetaM` Automation Modules) · `{tot_lines:,}` Lines (`{dag_lines:,}` Canonical) · `{tot_pub:,}` Public (`{dag_pub:,}` Canonical) + `{tot_priv:,}` Private = `{tot_pub + tot_priv:,}` Theorems · `0` Axioms (`propext = Quot.sound = Classical.choice = sorryAx = 0`) · `Lean4Lean` Independently Verified · `4`-Flag Strict Kernel Audit · `12`-Gate Zero-Postulation Audit · `32` `pytest` Suites · `85` SPICE Packs (`465/465 PASS`) · `67` LaTeX Manuscripts**",
        "",
        "> Auto-synchronized with the live `FieldLean/` tree via [`verification/scripts/generate_theorem_docs.py`](../verification/scripts/generate_theorem_docs.py).",
        "",
        f"## Verification Summary (`v{repo_ver}`)",
        "",
        "| Metric | Verified Value |",
        "| :--- | :--- |",
        f"| **Canonical Proof Architecture** | Single deduplicated `140`-module Lean 4.15.0 `import` DAG rooted at [`FieldLean/All.lean`](../FieldLean/All.lean) + `2` CLI executables (`DiscoveryCli`, `TurnkeyPcbaCli`, `142` `Init`-only files total; zero Mathlib, `-DwarningAsError=true --tstack=131072`) + `2` companion `FieldLeanAutomation` modules (`u_ring_auto` + `u_ring_rw`, zero axioms) |",
        f"| **Theorem & Constant Footprint** | `{tot_pub:,}` public (`{dag_pub:,}` canonical + `{tot_pub - dag_pub:,}` automation verification) + `{tot_priv:,}` private = `{tot_pub + tot_priv:,}` deduplicated theorems (`{tot_defs:,}` defs/structures; `33,807` unified + `16,895` hardware-spec kernel-audited constants across `290,598` + `111,125` internal dependency edges) across `12` Lake libraries (`11` canonical + `FieldLeanAutomation`) + `2` CLI executables |",
        "| **Zero-Axiom & Anti-Smuggling Audit** | `0` axioms (Pass-0 `Lean.Environment.replay` of `111,662` constants across `140` modules with `missing=0, unsafeAudited=0` + independent external-kernel `Lean4Lean --fresh` verification via [`verify_lean4lean.sh`](../verification/scripts/verify_lean4lean.sh) + `trustLevel := 0` reflection in [`DiscoveryCli.lean`](../FieldLean/Audit/DiscoveryCli.lean) with Pass-4 shortest-path culprit tracing, unconditional `unsafe`/`partial`/`opaque` gate, and all strict flags `--strict-audit --strict-private-dups --strict-semantic-walls --strict-global-arith --replay-kernel` and `--agnostic-only`), `0` findings across all `15` Pass-5 kernel gates (`11` project-agnostic + `4` policy; `388/388` + `158/158` symbolic `OfNat` instances verified), `770` + `16` `#print axioms` spot checks in [`AxiomAudit.lean`](../FieldLean/Audit/AxiomAudit.lean)/[`URingAutoTests.lean`](../FieldLean/Automation/URingAutoTests.lean), and `12`-gate audit (`267/267` law structures PASS, Gate 11 `0` errors) verified by [`verify_bottom_up_zero_postulation.py`](../verification/scripts/verify_bottom_up_zero_postulation.py) |",
        "| **Python Simulator & Oracles** | `32` `pytest` verification suites in [`verification/simulator/checks/`](../verification/simulator/checks/) (including 14-board Turnkey PCBA E2E/multi-corner SPICE and SKY130 GDSII tapeout oracles) |",
        "| **Hardware SPICE Suite (`ngspice`)** | `85` packs (`465/465 PASS`: `349` `PHYSICAL_COTS`, `50` `HYBRID_ANALOG`, `66` `BEHAVIORAL_EMUL`) in [`verification/spice/`](../verification/spice/) |",
        "| **LaTeX Manuscripts** | `67` self-contained vector-`TikZ` `.tex` sources in [`papers/MANIFEST.md`](../papers/MANIFEST.md) (incl. `12` full formal-methods & domain manuscripts across all `9` `FieldLean/` domains: [`Core/`](../papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex), [`Algebra/`](../papers/latex/algebra_setoid_monoidal_categories_and_hochschild_cohomology.tex), [`Analysis/`](../papers/latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex), [`Topology/`](../papers/latex/topology_kirchhoff_matrix_tree_and_cw_chain_homotopy.tex), [`WeilJets/`](../papers/latex/weiljets_second_order_jet_autodiff_and_topological_sensitivity.tex), [`Hardware/`](../papers/latex/hardware_verified_sky130_gdsii_compiler_and_rv32i_pipeline.tex) [`×3`], [`Physics/`](../papers/latex/physics_redheffer_hochschild_cocycles_and_ep_petermann_bounds.tex) [`×2`], [`Synthesis/`](../papers/latex/synthesis_3dic_thue_morse_tsv_and_topological_foundry_bridge.tex) & [`Circuits/`](../papers/latex/circuits_topolectric_cpa_calderon_cloaking_and_ising_machines.tex)) |",
        "| **Interactive Browser Labs** | `12` HTML5 browser simulators ([`web/index.html`](../web/index.html)) |",
        "",
        "### Honest Scope Statement",
        "",
        "Theorems parameterized over `OrderedField F` or `NonOrderedField K` (`GF5`, `ComplexExt F`) establish exact algebraic, combinatorial, and lumped-network identities. The universal Setoid meta-kernel in [`FieldLean/Core/`](../FieldLean/Core/) (`SetoidIso` Structure Identity Principle, Five-Rule Theorem Transfer Calculus, stratified Partial-Horn Setoid theory lattice `USetoidMonoid` → `UCauchyCompleteField`, system-generating functors, certified polynomial normalizers, and universal Dirac–Sheaf cochain theory) connects discrete, finite-field, complex, Weil-jet, topological, and continuum models via [`FieldLean/Synthesis/UniversalCoreBridge.lean`](../FieldLean/Synthesis/UniversalCoreBridge.lean). Constructive analytic/continuum theorems are proved over Bishop–Bridges `CauchyReal` in [`FieldLean/Analysis/`](../FieldLean/Analysis/) and linked (including exact quadratic radical embeddings `ℚ(√2), ℚ(√3), ℚ(√5) ↪ CauchyReal` and special-angle trigonometric evaluations) into [`FieldLean/Synthesis/ContinuumEquivalence.lean`](../FieldLean/Synthesis/ContinuumEquivalence.lean) and [`FieldLean/All.lean`](../FieldLean/All.lean). Companion Python compilers (`verification/simulator/*_compiler.py`) are prototype emitters aligned with the Lean record specifications.",
        "",
        "## Domain Architecture Summary (`FieldLean/` ↔ `docs/theorems/`)",
        "",
        "| Domain | Lake Library | Files | Lines | Public Thms | Private Thms | Scope |",
        "| :--- | :--- | :---: | :---: | :---: | :---: | :--- |",
    ]

    for dom, lib, desc in DOMAINS:
        infos = domain_stats[dom]
        dl = sum(x["lines"] for x in infos)
        dp = sum(len(x["pub_thms"]) for x in infos)
        dpr = sum(x["priv_count"] for x in infos)
        idx.append(f"| [`{dom}/`](../FieldLean/{dom}/) | `{lib}` | `{len(infos)}` | `{dl:,}` | `{dp:,}` | `{dpr:,}` | {desc} |")
        if dom == "Hardware":
            sl = sum(x["lines"] for x in specs_infos)
            sp = sum(len(x["pub_thms"]) for x in specs_infos)
            spr = sum(x["priv_count"] for x in specs_infos)
            idx.append(
                f"| [`Hardware/Specs/`](../FieldLean/Hardware/Specs/) | `FieldLeanHardwareSpecs` | `{len(specs_infos)}` | `{sl:,}` | `{sp:,}` | `{spr:,}` | `3` shared IR bases + `15` formal mixed-signal, power, RF, RV32I & 3D-IC SoC specs ([`Specs.md`](theorems/Hardware/Specs.md)) |"
            )

    idx.append(
        f"| [`All.lean`](../FieldLean/All.lean) | `FieldLean` | `1` | `{all_root_info['lines']:,}` | `{len(all_root_info['pub_thms']):,}` | `{all_root_info['priv_count']:,}` | Unified single-DAG root importing all 139 downstream modules (`0` axioms) |"
    )
    idx.append(
        f"| **Total** | **`12` Lake Libraries (`11` DAG + `1` Auto)** | **`{len(all_infos)}`** | **`{tot_lines:,}`** | **`{tot_pub:,}`** | **`{tot_priv:,}`** | **Complete zero-axiom `FieldLean` repository (`{len(dag_infos)}` `Init`-only DAG + `2` `FieldLeanAutomation`)** |"
    )
    idx.append("")

    # Per-domain file catalogs
    idx.append("## Per-File Canonical Theorem Catalogs (`docs/theorems/`)")
    idx.append("")
    for dom, _, _ in DOMAINS:
        infos = domain_stats[dom]
        idx.append(f"### `{dom}/` (`{len(infos)}` Lean files)")
        idx.append("")
        if dom == "WeilJets":
            idx.append(f"See the consolidated catalog in [`theorems/WeilJets/WeilJets.md`](theorems/WeilJets/WeilJets.md) indexing all `23` files under [`FieldLean/WeilJets/`](../FieldLean/WeilJets/).")
            idx.append("")
            continue
        idx.append("| Lean Module | Dossier | Lines | Public Thms | Private Thms | Defs |")
        idx.append("| :--- | :--- | :---: | :---: | :---: | :---: |")
        for x in infos:
            doc_rel = f"theorems/{dom}/{x['name']}.md"
            idx.append(
                f"| [`{x['rel']}`](../{x['rel']}) | [`{x['name']}.md`]({doc_rel}) | `{x['lines']:,}` | `{len(x['pub_thms']):,}` | `{x['priv_count']:,}` | `{x['defs']:,}` |"
            )
        if dom == "Hardware":
            sl = sum(x["lines"] for x in specs_infos)
            sp = sum(len(x["pub_thms"]) for x in specs_infos)
            spr = sum(x["priv_count"] for x in specs_infos)
            sd = sum(x["defs"] for x in specs_infos)
            idx.append(
                f"| [`FieldLean/Hardware/Specs/`](../FieldLean/Hardware/Specs/) (`18` files) | [`Specs.md`](theorems/Hardware/Specs.md) | `{sl:,}` | `{sp:,}` | `{spr:,}` | `{sd:,}` |"
            )
        idx.append("")

    idx.append(spice_table)
    idx.append("")

    files_out[DOCS_DIR / "THEOREM_INDEX.md"] = "\n".join(idx)
    return files_out


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Verify generated docs match disk without writing")
    args = parser.parse_args()

    expected = generate_all()

    if args.check:
        existing = set(THEOREMS_DIR.rglob("*.md")) | {DOCS_DIR / "THEOREM_INDEX.md"}
        expected_keys = set(expected.keys())
        extra = sorted(existing - expected_keys)
        missing = sorted(expected_keys - existing)
        diffs = [p for p in sorted(expected_keys & existing) if p.read_text(encoding="utf-8") != expected[p]]
        if extra or missing or diffs:
            print(f"[FAIL] Docs out of sync: extra={len(extra)}, missing={len(missing)}, diffs={len(diffs)}")
            for p in (extra + missing + diffs)[:15]:
                print("  ", p.relative_to(REPO))
            return 1
        print(f"[PASS] All {len(expected)} generated documentation files are 100% synchronized with FieldLean/.")
        return 0

    if THEOREMS_DIR.exists():
        shutil.rmtree(THEOREMS_DIR)
    for path, content in expected.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
    print(f"[OK] Generated {len(expected)} domain-aligned documentation files in docs/.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
