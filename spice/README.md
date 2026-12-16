# Axiomatic Circuit Theory — SPICE Verification Suite (v1.76.0)

This directory contains the complete SPICE verification reports, physical COTS netlists, automated benchmark runners, and zipped netlist bundles for **Axiomatic Circuit Theory** (**v1.76.0** / `v176`, covering Modules M01–M176 + S27 across **66 SPICE packs / 324/324 PASS**).

## Verification Summary (`v1.76.0`)

- **Coverage:** **324 / 324 PASS (100.0%)** across **66 parallel packs** covering **176 / 176 `M`-modules** (`M01–M176` + `S27`).
- **Element-Card Scrutiny Audit (`324` netlists):**
  - `PHYSICAL_COTS`: **212** (65.4%) — pure passive `R/L/C/K`, diodes, BJTs, MOSFETs, switches, and native nonlinear elements (zero `B`/`E`/`G`/`H`/`F` cards).
  - `HYBRID_ANALOG`: **47** (14.5%) — COTS + linear `E/G/H/F` controlled blocks (zero `B`-sources).
  - `BEHAVIORAL_EMULATION`: **65** (20.1%) — `B`-source behavioral ODE emulations.
  - **Non-Behavioral Hardware (`PHYSICAL_COTS` + `HYBRID_ANALOG`):** **259 / 324 (79.9%)**.
- **Bench Measurability Tiers:** **253** Tier-1 Direct COTS Benchtop | **55** Tier-2 RF / Active / Precision Bench | **16** Tier-3 Cryogenic / Idealized or Behavioral Emulation.
- **Latest Additions (`v1.75`–`v1.76.0`):**
  - **Pack 65 (`M175` — `4/4 PASS`, 100% `PHYSICAL_COTS`):** Constructive `NonOrderedField` & `ComplexExt` AC phasor Tellegen-Poynting cohomology, Zobel/Boucherot immittance, and 50-Ohm Cayley Smith-chart scattering (`B175_01`–`B175_04`), cross-verified against exact `scipy.linalg.solve` complex MNA.
  - **Pack 66 (`M176` — `6/6 PASS`, 100% `PHYSICAL_COTS`):** Emergent non-ordered field self-sustaining oscillation, PT-symmetric wireless dimer, open-vs-closed self-starting BJT harvester, inductorless chiral BJT gyrator-C quadrature ring, high-Q conjugate rectenna (`26x` boost), and balanced dual-varactor `2*f0` parametric harvester (`B176_01`–`B176_06`), cross-verified against `scipy` DOP853 & exact complex MNA.

## Directory Layout

- `01_reports/` — Markdown verification and bench-reality audit reports (`M133`, `M173`, `M174`, `M175`, `M176`, `WAVE12`, `WAVE13`, `SPICE_BENCHMARK_REPORT`, `SPICE_BENCH_REALITY_REPORT`, `SPICE_SCRUTINY_AND_ROBUSTNESS_AUDIT`).
- `02_cots_netlists/` — Standalone physical COTS `.cir` netlists (`b176_01`–`b176_06`, `b173_01`–`b173_06`, `m134`, `m135`) using passive R/L/C, varactor/switching diodes, BJTs, MOSFETs, and transistor-level op-amp macros.
- `03_runners_and_results/` — Python verification runners (`run_all_spice_benchmarks_v176.py`, `verify_m176_spice_suite.py`, `verify_m175_spice_suite.py`, `verify_m174_spice_suite.py`, and module-specific verifiers) and JSON benchmark result ledgers (`spice_results_v176_324netlists.json`, `m176_spice_results.json`, `m175_spice_results.json`, `m174_spice_results.json`, etc.).
- `04_netlist_bundles/` — Zipped `.cir` benchmark bundles (`m176_pack66_cots_netlists.zip`, `pack_64_m174_spice_suite.zip`, `m173_closed_conservation_breaking_complete_suite.zip`, `spice_benchmarks_v173_310netlists.zip`, `m134_m135_spice_and_bench_suite.zip`, `m133_spice_and_bench_suite.zip`).

## Prerequisites

- **ngspice** (batch mode: `ngspice -b <netlist.cir>`)
- **Python 3.10+** with packages listed in `requirements.txt` (`numpy`, `scipy`):

```bash
pip install -r requirements.txt
```

## Quick Start

### 1. Run the Full 66-Pack / 324-Netlist Suite (`v1.76.0`)

Extract the netlist bundles from `04_netlist_bundles/` into a working directory (or pass `--root` pointing to your extracted benchmark root) and invoke the unified v176 runner:

```bash
python3 03_runners_and_results/run_all_spice_benchmarks_v176.py --root /path/to/extracted_bundles
```

Useful flags:
- `--jobs N` — Parallel worker count (defaults to `os.cpu_count()`).
- `--no-write` — Run verification without writing `spice_results_v176_324netlists.json`, Markdown reports, or ZIP bundles.
- Non-zero exit code (`1`) is returned automatically if any netlist fails (`n_pass < n_total`).

### 2. Run the Pack 65 (`M175`) Standalone COTS Suite (4 Netlists)

```bash
python3 03_runners_and_results/verify_m175_spice_suite.py
# Optionally emit standalone b175_01.cir .. b175_04.cir netlists:
python3 03_runners_and_results/verify_m175_spice_suite.py --emit-cir-dir /path/to/pack_65_m175
```

### 3. Run the Pack 66 (`M176`) Standalone COTS Suite (6 Netlists)

```bash
python3 03_runners_and_results/verify_m176_spice_suite.py
# Or specify an explicit directory containing b176_01..b176_06 .cir files:
python3 03_runners_and_results/verify_m176_spice_suite.py --cir-dir 02_cots_netlists
```

### 4. Run Individual COTS Netlists

```bash
ngspice -b 02_cots_netlists/b176_04_inductorless_bjt_gyrator_quadrature_ring.cir
ngspice -b 02_cots_netlists/b173_03_cots_d4_varactor_persistent_dc_chiral_plus.cir
```
