import FieldLean.WeilJets.MultiSystemBaseChange
import FieldLean.Hardware.Specs.SyncStreamIrBase

set_option autoImplicit false

/-!
# Multi-System Synchronous RF / Phased-Array & Non-Planar Foundry SoC Specification (`Spec 14`):
`250 MHz` `32-Sink` (`L = 5`) `ComplexExt F` Kurokawa Complex-Port Brune–Cayley Power-Wave Matcher +
Non-Planar Kuratowski `K_{3,3}` (`9`-Branch) & `K_5` (`10`-Branch) Ideal-Transformer Dual Networks +
Single-SKU Complex Cauer Ladders + Exact `GF(5)` Yee-Plaquette / Open-Torsion Fault Detector &
Complete `[2; 2]` Resonant-Null Cauer / Galois-Imaginary (`±√(-1)`) Brune–Cayley BIST SoC

`spec_multisystem_kurokawa_k33_k5_gf5_yee_cauer_bist_soc` (`Spec 14`) imports
`FieldLean.DiscoveredTheorems` (`Batches 1–3`, `Lifts 1–53`) into `lean/specs/`, instantiating a
concrete `(4, 4)`-port, `250 MHz`, `24`-block (`16` digital RTL/BIST + `8` RF/non-planar transformer)
mixed-signal RF phased-array and built-in self-test SoC across `ComplexExt F` and `GF5`:

1. **`ComplexExt F` Kurokawa Complex-Port Power-Wave Matching, Full Involution & Chiral Isolation**:
   - Defines the full complex-port Kurokawa reflection map `Γ_Kur(Z0, Z) = (Z - Z0) / (Z + Z0*)`
     and complex-port inverse reconstruction `Z_Kur(Z0, S) = (Z0 + Z0* · S) / (1 - S)` for arbitrary
     reactive reference ports `Z0 = R0 + jX0 : ComplexExt F` (`Z0.re ≠ 0`);
   - Proves exact bidirectional complex-port involution `Z_Kur(Z0, Γ_Kur(Z0, Z)) = Z` and
     `Γ_Kur(Z0, Z_Kur(Z0, S)) = S`, exact zero reflection & `100%` power transfer at port match
     `Z = Z0`, exact unit-circle total reflection `|Γ_Kur|² = 1` on purely reactive loads `⟨0, X_L⟩`,
     general Kurokawa power absorption `1 - |Γ_Kur|² = 4 Re(Z0) Re(Z) / |Z + Z0*|²`, 3-port chiral
     circulator isolation, and `5`-level (`32`-sink) `ComplexExt F` balanced `H`-tree zero phasor skew;
2. **Concrete Non-Planar Kuratowski `K_{3,3}` & `K_5` Complex Transformer & Single-SKU Cauer Synthesis**:
   - Instantiates `disc_NoFCauerDualSynthesis (ComplexExt F)` on both non-planar Kuratowski graphs
     `disc_k33Graph` (`6` vertices, `9` branches) and `disc_k5Graph` (`5` vertices, `10` branches)
     with **arbitrary** branch impedance profiles `z_b`, branch currents `i_b`, and isolation
     transformer excitations `(v_pri, i_pri)`, proving zero transformer loss, branch-wise complex
     dual Ohm's law `z★_e = Z0² / z_e`, Tellegen dual power conservation, and `Z_in · Z★_in = Z0²`;
   - Certifies concrete single-SKU complex Cauer matching schedules (`[1; 1, 1, 1, 1] ↦ (8/5) Z_stock`,
     `[1; 1, 1, 1, 1, 1] ↦ (13/8) Z_stock`, `[2; 1, 2] ↦ (8/3) Z_stock`), `SL(2, ComplexExt F)`
     Stern–Brocot tuner unimodularity, and dual reactive `SPNet` scale invariance;
3. **Exact Zero-Roundoff `GF(5)` Yee-Plaquette / Open-Torsion & `[2; 2]` Cauer / Cayley BIST Oracles**:
   - Golden non-zero 4-edge `GF(5)` electromagnetic wave state on `disc_gf5YeePlaquetteComplex`
     (`4` vertices, `4` edges, `1` face) with zero local continuity & Poynting residuals, paired with
     an explicit broken-via open-torsion mesh `spec14Gf5BrokenEdge3YeeComplex` that deterministically
     flags edge-3 open faults as a non-zero torsion dipole `(3, 0, 0, 2) ∈ GF(5)⁴`;
   - Complete `≤ 3`-stage positive single-SKU `GF(5)` Cauer surjectivity (`[2; 2] ↦ 0`, `[1] ↦ 1`,
     `[1; 1] ↦ 2`, `[2; 1] ↦ 3`, `[1; 1, 1] ↦ 4` synthesizing **every** `Z_target : GF5` from any
     single nonzero stock element `Z_stock ≠ 0`) and exact algebraic characterization of the
     Brune–Cayley fixed points in `GF(5) \ {4}` as the Galois imaginary roots `Z² + 1 = 0` (`Z ∈ {2, 3}`);
4. **Dual-Carrier (`ComplexExt F` × `GF5`) `M188`/`M189` Foundry `EFunctor` Pipeline Compilation**:
   - Functorial compilation through `disc_m189_CompileSyncSoCFunctor` and `disc_m188_UniversalCompile`
     with `Verilog-2005 == FIRRTL`, `0` clock skew, `0` LVS residual, and matched `s11 = s22 = 0`.
-/

namespace AxiomaticCircuits

universe u

section MultiSystemKurokawaK33K5Gf5YeeCauerBistSocSpec

/-! ## Part I. Concrete `250 MHz` `24-Block` RF / Non-Planar `K_{3,3}/K_5` / `GF(5)` BIST SoC Graph IR -/

/-- Mixed-signal primitive operator basis for `Spec 14`, pairing `250 MHz` synchronous digital RTL
    and on-die `GF(5)` Yee-plaquette / `[2; 2]` Cauer / Brune–Cayley BIST engines with complex
    Kurokawa conjugate matchers, chiral circulator-isolators, single-SKU Cauer ladders, and
    off-die non-planar Kuratowski `K_{3,3}` / `K_5` ideal-transformer balun/combiner networks. -/
inductive Spec14PrimIr where
  | reg_stage (width init_val : Nat)
  | kogge_stone_alu (width op_code : Nat)
  | transposed_fir (width taps : Nat)
  | cordic_rotator (width stages : Nat)
  | stern_brocot_tuner_fsm (tree_depth reg_bits : Nat)
  | gf5_yee_plaquette_bist (vertices edges faces : Nat)
  | gf5_cauer_cayley_bist (null_stages fixed_pts : Nat)
  | icg_clock_gate (fanout_ffs act_pct : Nat)
  | scan_dft_fsm (in_bits out_bits state_bits clk_mhz : Nat)
  | kurokawa_brune_matcher (r0_ohm x0_ohm cauer_stages : Nat)
  | chiral_circulator_isolator (f_center_mhz iso_db : Nat)
  | single_sku_cauer_ladder (p_num q_den stages : Nat)
  | k33_nonplanar_xfmr_balun (turns_num turns_den v_iso_mv : Nat)
  | k5_nonplanar_xfmr_combiner (ports_k v_iso_mv : Nat)
  | bandgap_ref (vref_mv tc_ppm : Nat)
  | sar_adc_cdac (bits f_sample_ksps vref_mv : Nat)

/-- Compositional Traced Synchronous Mixed-Signal Hardware Graph IR (`Spec 14`). -/
inductive Spec14GraphIr where
  | prim (id : String) (op : Spec14PrimIr)
  | seq (g1 g2 : Spec14GraphIr)
  | par (g1 g2 : Spec14GraphIr)
  | braid (m n : Nat)
  | feedback_comb (k : Nat) (loop_gain_num loop_gain_den : Nat) (g : Spec14GraphIr)
  | feedback_reg (k : Nat) (reg_width init_val : Nat) (g : Spec14GraphIr)

structure Spec14ClockCtsSpec where
  f_clk_mhz : Nat
  period_ps : Nat
  uncertainty_ps : Nat
  htree_levels : Nat
  enable_icg : Bool
  enable_gf5_yee_cauer_bist : Bool

structure Spec14PdkTargetSpec where
  pdk_name : String
  dbu_nm : Nat
  grid_nm : Nat
  vdd_mv : Nat
  io_vdd_mv : Nat
  unithd_site_w_nm : Nat
  unithd_site_h_nm : Nat
  max_tap_dist_nm : Nat
  max_antenna_ratio : Nat

structure Spec14PcbStackupSpec where
  layers : Nat
  cu_oz : Nat
  board_w_mm : Nat
  board_h_mm : Nat
  creepage_um : Nat
  min_trace_um : Nat
  min_clearance_um : Nat

structure Spec14SafetyEnvelopeSpec where
  v_max_mv : Nat
  i_max_ma : Nat
  p_thermal_max_mw : Nat
  die_area_max_um2 : Nat
  pcb_area_max_mm2 : Nat

structure Spec14MultiSystemSocSpec where
  spec_id : String
  title : String
  expected_in_ports : Nat
  expected_out_ports : Nat
  clock_cts : Spec14ClockCtsSpec
  pdk_target : Spec14PdkTargetSpec
  pcb_stackup : Spec14PcbStackupSpec
  envelope : Spec14SafetyEnvelopeSpec
  graph : Spec14GraphIr

def spec14PrimInPorts : Spec14PrimIr → Nat
  | .reg_stage _ _ => 1
  | .kogge_stone_alu _ _ => 2
  | .transposed_fir _ _ => 1
  | .cordic_rotator _ _ => 2
  | .stern_brocot_tuner_fsm _ _ => 1
  | .gf5_yee_plaquette_bist _ _ _ => 1
  | .gf5_cauer_cayley_bist _ _ => 1
  | .icg_clock_gate _ _ => 1
  | .scan_dft_fsm in_bits _ _ _ => in_bits
  | .kurokawa_brune_matcher _ _ _ => 1
  | .chiral_circulator_isolator _ _ => 1
  | .single_sku_cauer_ladder _ _ _ => 1
  | .k33_nonplanar_xfmr_balun _ _ _ => 1
  | .k5_nonplanar_xfmr_combiner _ _ => 1
  | .bandgap_ref _ _ => 1
  | .sar_adc_cdac _ _ _ => 1

def spec14PrimOutPorts : Spec14PrimIr → Nat
  | .reg_stage _ _ => 1
  | .kogge_stone_alu _ _ => 1
  | .transposed_fir _ _ => 1
  | .cordic_rotator _ _ => 2
  | .stern_brocot_tuner_fsm _ _ => 1
  | .gf5_yee_plaquette_bist _ _ _ => 1
  | .gf5_cauer_cayley_bist _ _ => 1
  | .icg_clock_gate _ _ => 1
  | .scan_dft_fsm _ out_bits _ _ => out_bits
  | .kurokawa_brune_matcher _ _ _ => 1
  | .chiral_circulator_isolator _ _ => 1
  | .single_sku_cauer_ladder _ _ _ => 1
  | .k33_nonplanar_xfmr_balun _ _ _ => 1
  | .k5_nonplanar_xfmr_combiner _ _ => 1
  | .bandgap_ref _ _ => 1
  | .sar_adc_cdac _ _ _ => 1

def spec14PrimIsDigital : Spec14PrimIr → Bool
  | .reg_stage _ _ => true
  | .kogge_stone_alu _ _ => true
  | .transposed_fir _ _ => true
  | .cordic_rotator _ _ => true
  | .stern_brocot_tuner_fsm _ _ => true
  | .gf5_yee_plaquette_bist _ _ _ => true
  | .gf5_cauer_cayley_bist _ _ => true
  | .icg_clock_gate _ _ => true
  | .scan_dft_fsm _ _ _ _ => true
  | _ => false

def spec14PrimMaxVoltageMv : Spec14PrimIr → Nat
  | .k33_nonplanar_xfmr_balun _ _ v_iso_mv => v_iso_mv
  | .k5_nonplanar_xfmr_combiner _ v_iso_mv => v_iso_mv
  | .kurokawa_brune_matcher _ _ _ => 3300
  | .chiral_circulator_isolator _ _ => 3300
  | .single_sku_cauer_ladder _ _ _ => 3300
  | .bandgap_ref _ _ => 1800
  | .sar_adc_cdac _ _ _ => 1800
  | _ => 1800

def spec14InferPorts : Spec14GraphIr → Option (Nat × Nat)
  | .prim _ op => some (spec14PrimInPorts op, spec14PrimOutPorts op)
  | .seq g1 g2 =>
    match spec14InferPorts g1, spec14InferPorts g2 with
    | some (i1, o1), some (i2, o2) =>
      if Nat.beq o1 i2 then some (i1, o2) else none
    | _, _ => none
  | .par g1 g2 =>
    match spec14InferPorts g1, spec14InferPorts g2 with
    | some (i1, o1), some (i2, o2) => some (i1 + i2, o1 + o2)
    | _, _ => none
  | .braid m n => some (m + n, n + m)
  | .feedback_comb k _ _ g =>
    match spec14InferPorts g with
    | some (i, o) =>
      if Nat.ble k i && Nat.ble k o then some (i - k, o - k) else none
    | none => none
  | .feedback_reg k _ _ g =>
    match spec14InferPorts g with
    | some (i, o) =>
      if Nat.ble k i && Nat.ble k o then some (i - k, o - k) else none
    | none => none

def spec14IsCombLoopFree : Spec14GraphIr → Bool
  | .prim _ _ => true
  | .seq g1 g2 => spec14IsCombLoopFree g1 && spec14IsCombLoopFree g2
  | .par g1 g2 => spec14IsCombLoopFree g1 && spec14IsCombLoopFree g2
  | .braid _ _ => true
  | .feedback_comb _ _ _ _ => false
  | .feedback_reg _ _ _ g => spec14IsCombLoopFree g

def spec14CountDigitalBlocks : Spec14GraphIr → Nat
  | .prim _ op => if spec14PrimIsDigital op then 1 else 0
  | .seq g1 g2 => spec14CountDigitalBlocks g1 + spec14CountDigitalBlocks g2
  | .par g1 g2 => spec14CountDigitalBlocks g1 + spec14CountDigitalBlocks g2
  | .braid _ _ => 0
  | .feedback_comb _ _ _ g => spec14CountDigitalBlocks g
  | .feedback_reg _ _ _ g => 1 + spec14CountDigitalBlocks g

def spec14CountAnalogPowerBlocks : Spec14GraphIr → Nat
  | .prim _ op => if spec14PrimIsDigital op then 0 else 1
  | .seq g1 g2 => spec14CountAnalogPowerBlocks g1 + spec14CountAnalogPowerBlocks g2
  | .par g1 g2 => spec14CountAnalogPowerBlocks g1 + spec14CountAnalogPowerBlocks g2
  | .braid _ _ => 0
  | .feedback_comb _ _ _ g => spec14CountAnalogPowerBlocks g
  | .feedback_reg _ _ _ g => spec14CountAnalogPowerBlocks g

def spec14CountHvOffDieBlocks (io_vdd_mv : Nat) : Spec14GraphIr → Nat
  | .prim _ op => if Nat.blt io_vdd_mv (spec14PrimMaxVoltageMv op) then 1 else 0
  | .seq g1 g2 => spec14CountHvOffDieBlocks io_vdd_mv g1 + spec14CountHvOffDieBlocks io_vdd_mv g2
  | .par g1 g2 => spec14CountHvOffDieBlocks io_vdd_mv g1 + spec14CountHvOffDieBlocks io_vdd_mv g2
  | .braid _ _ => 0
  | .feedback_comb _ _ _ g => spec14CountHvOffDieBlocks io_vdd_mv g
  | .feedback_reg _ _ _ g => spec14CountHvOffDieBlocks io_vdd_mv g

def spec14MaxVoltageMv : Spec14GraphIr → Nat
  | .prim _ op => spec14PrimMaxVoltageMv op
  | .seq g1 g2 =>
    let v1 := spec14MaxVoltageMv g1
    let v2 := spec14MaxVoltageMv g2
    if Nat.ble v1 v2 then v2 else v1
  | .par g1 g2 =>
    let v1 := spec14MaxVoltageMv g1
    let v2 := spec14MaxVoltageMv g2
    if Nat.ble v1 v2 then v2 else v1
  | .braid _ _ => 0
  | .feedback_comb _ _ _ g => spec14MaxVoltageMv g
  | .feedback_reg _ _ _ g => spec14MaxVoltageMv g

def spec14_clock_cts_target : Spec14ClockCtsSpec where
  f_clk_mhz := 250
  period_ps := 4000
  uncertainty_ps := 25
  htree_levels := 5
  enable_icg := true
  enable_gf5_yee_cauer_bist := true

def spec14_sky130_pdk_target : Spec14PdkTargetSpec where
  pdk_name := "Sky130A_130nm_RF_MixedSignal_5M1L"
  dbu_nm := 1
  grid_nm := 5
  vdd_mv := 1800
  io_vdd_mv := 3300
  unithd_site_w_nm := 460
  unithd_site_h_nm := 2720
  max_tap_dist_nm := 12880
  max_antenna_ratio := 400

def spec14_pcb_stackup : Spec14PcbStackupSpec where
  layers := 6
  cu_oz := 2
  board_w_mm := 100
  board_h_mm := 85
  creepage_um := 8000
  min_trace_um := 125
  min_clearance_um := 125

def spec14_safety_envelope : Spec14SafetyEnvelopeSpec where
  v_max_mv := 100000
  i_max_ma := 15000
  p_thermal_max_mw := 25000
  die_area_max_um2 := 6000000
  pcb_area_max_mm2 := 10000

/-- `2 -> 2` Non-Planar `K_{3,3}` Balun + Chiral Circulator + Kurokawa Complex Matcher +
    `[1;1,1,1,1]` Single-SKU Cauer Ladder + Dual `12-Bit` `SAR` + `8-Stage` `CORDIC` DDC + Dual `12-Tap` `FIR`. -/
def spec14_kurokawa_k33_iq_rx_subpath : Spec14GraphIr :=
  Spec14GraphIr.seq
    (Spec14GraphIr.par
      (Spec14GraphIr.seq
        (Spec14GraphIr.prim "rf_k33_balun_48v" (Spec14PrimIr.k33_nonplanar_xfmr_balun 1 1 48000))
        (Spec14GraphIr.seq
          (Spec14GraphIr.prim "rf_chiral_circ_iso" (Spec14PrimIr.chiral_circulator_isolator 2450 32))
          (Spec14GraphIr.seq
            (Spec14GraphIr.prim "rf_kurokawa_matcher" (Spec14PrimIr.kurokawa_brune_matcher 50 25 5))
            (Spec14GraphIr.prim "rx_i_sar_12b" (Spec14PrimIr.sar_adc_cdac 12 2500 1200)))))
      (Spec14GraphIr.seq
        (Spec14GraphIr.prim "rf_cauer_fib85_ladder" (Spec14PrimIr.single_sku_cauer_ladder 8 5 5))
        (Spec14GraphIr.seq
          (Spec14GraphIr.prim "rf_soc_bg_1v2" (Spec14PrimIr.bandgap_ref 1200 6))
          (Spec14GraphIr.prim "rx_q_sar_12b" (Spec14PrimIr.sar_adc_cdac 12 2500 1200)))))
    (Spec14GraphIr.seq
      (Spec14GraphIr.prim "ddc_cordic16_s8" (Spec14PrimIr.cordic_rotator 16 8))
      (Spec14GraphIr.par
        (Spec14GraphIr.seq
          (Spec14GraphIr.prim "ddc_i_fir12" (Spec14PrimIr.transposed_fir 16 12))
          (Spec14GraphIr.prim "ddc_i_reg16" (Spec14PrimIr.reg_stage 16 0)))
        (Spec14GraphIr.seq
          (Spec14GraphIr.prim "ddc_q_fir12" (Spec14PrimIr.transposed_fir 16 12))
          (Spec14GraphIr.prim "ddc_q_reg16" (Spec14PrimIr.reg_stage 16 0)))))

/-- `2 -> 2` On-Die `GF(5)` Yee-Plaquette & `[2; 2]` Cauer/Cayley BIST + `SL(2)` Stern–Brocot Tuner +
    `Kogge-Stone` VSWR Loop + Non-Planar `K_5` `60 V` Transformer Power Combiner. -/
def spec14_k5_yee_cauer_bist_tx_subpath : Spec14GraphIr :=
  Spec14GraphIr.seq
    (Spec14GraphIr.par
      (Spec14GraphIr.seq
        (Spec14GraphIr.prim "gf5_yee_plaq_bist" (Spec14PrimIr.gf5_yee_plaquette_bist 4 4 1))
        (Spec14GraphIr.seq
          (Spec14GraphIr.prim "gf5_cauer22_cayley_bist" (Spec14PrimIr.gf5_cauer_cayley_bist 2 2))
          (Spec14GraphIr.prim "bist_icg_gate" (Spec14PrimIr.icg_clock_gate 64 35))))
      (Spec14GraphIr.seq
        (Spec14GraphIr.prim "sb_mediant_tuner_fsm" (Spec14PrimIr.stern_brocot_tuner_fsm 6 16))
        (Spec14GraphIr.seq
          (Spec14GraphIr.feedback_reg 1 16 0
            (Spec14GraphIr.seq
              (Spec14GraphIr.prim "vswr_ks_alu16" (Spec14PrimIr.kogge_stone_alu 16 0))
              (Spec14GraphIr.prim "vswr_tap_fsm" (Spec14PrimIr.scan_dft_fsm 1 2 12 250))))
          (Spec14GraphIr.prim "rf_k5_combiner_60v" (Spec14PrimIr.k5_nonplanar_xfmr_combiner 5 60000)))))
    (Spec14GraphIr.seq
      (Spec14GraphIr.braid 1 1)
      (Spec14GraphIr.prim "tx_bist_mux_dft_fsm" (Spec14PrimIr.scan_dft_fsm 2 2 14 250)))

/-- Outer register-guarded `(4, 4)`-port Synchronous RF / Non-Planar / `GF(5)` BIST SoC Graph IR. -/
def spec14_full_soc_graph : Spec14GraphIr :=
  Spec14GraphIr.feedback_reg 1 16 0
    (Spec14GraphIr.seq
      (Spec14GraphIr.prim "soc14_ingress_ctrl_fsm" (Spec14PrimIr.scan_dft_fsm 5 4 16 250))
      (Spec14GraphIr.seq
        (Spec14GraphIr.par spec14_kurokawa_k33_iq_rx_subpath spec14_k5_yee_cauer_bist_tx_subpath)
        (Spec14GraphIr.prim "soc14_egress_bist_fsm" (Spec14PrimIr.scan_dft_fsm 4 5 16 250))))

/-- Top-level `Spec 14` formal specification record in `lean/specs/`. -/
def spec_multisystem_kurokawa_k33_k5_gf5_yee_cauer_bist_soc : Spec14MultiSystemSocSpec where
  spec_id := "spec_multisystem_kurokawa_k33_k5_gf5_yee_cauer_bist_soc"
  title := "250MHz 32-Sink ComplexExt Kurokawa Brune-Cayley Matcher + Non-Planar K3,3/K5 Transformers + GF(5) Yee/[2;2]-Cauer BIST SoC"
  expected_in_ports := 4
  expected_out_ports := 4
  clock_cts := spec14_clock_cts_target
  pdk_target := spec14_sky130_pdk_target
  pcb_stackup := spec14_pcb_stackup
  envelope := spec14_safety_envelope
  graph := spec14_full_soc_graph

/-- **Certificate 1 (`spec14_soc_graph_ir_port_comb_loop_and_partition_certificate`)**:
    Constructive structural verification of `spec_multisystem_kurokawa_k33_k5_gf5_yee_cauer_bist_soc`:
    - Exact `(4, 4)` external port arity and `100%` combinational-loop freedom (`true`);
    - `16` digital RTL/BIST blocks (`14` explicit RTL/CORDIC/FIR/Stern-Brocot/GF(5)-BIST primitives +
      `2` feedback register banks) and `8` RF/analog/transformer blocks (`24` total hardware blocks),
      with exactly `2` HV off-die non-planar transformer networks (`rf_k33_balun_48v` at `48 V` and
      `rf_k5_combiner_60v` at `60 V > 3.3 V`) partitioned onto the `6`-layer `2 oz` `8,000 μm`-creepage PCB;
    - `250 MHz × 4,000 ps = 1,000,000`, `2^5 = 32` balanced `H`-tree clock sinks, `28 × 460 nm = 12,880 nm`
      `Sky130A` `unithd` tap spacing, and safety-envelope voltage/area compliance. -/
theorem spec14_soc_graph_ir_port_comb_loop_and_partition_certificate :
    let s := spec_multisystem_kurokawa_k33_k5_gf5_yee_cauer_bist_soc
    (spec14InferPorts s.graph = some (s.expected_in_ports, s.expected_out_ports)) ∧
    (spec14IsCombLoopFree s.graph = true) ∧
    (spec14CountDigitalBlocks s.graph = 16) ∧
    (spec14CountAnalogPowerBlocks s.graph = 8) ∧
    (spec14CountHvOffDieBlocks s.pdk_target.io_vdd_mv s.graph = 2) ∧
    (spec14MaxVoltageMv s.graph = 60000) ∧
    (spec14MaxVoltageMv s.graph ≤ s.envelope.v_max_mv) ∧
    (s.clock_cts.f_clk_mhz * s.clock_cts.period_ps = 1000000) ∧
    (2 ^ s.clock_cts.htree_levels = 32) ∧
    (28 * s.pdk_target.unithd_site_w_nm = s.pdk_target.max_tap_dist_nm) ∧
    (8000 ≤ s.pcb_stackup.creepage_um) ∧
    (s.pcb_stackup.board_w_mm * s.pcb_stackup.board_h_mm ≤ s.envelope.pcb_area_max_mm2) :=
  ⟨rfl,
   rfl,
   rfl,
   rfl,
   rfl,
   rfl,
   Nat.le_of_ble_eq_true rfl,
   rfl,
   rfl,
   rfl,
   Nat.le_of_ble_eq_true rfl,
   Nat.le_of_ble_eq_true rfl⟩


/-! ## Part II. `ComplexExt F` Kurokawa Complex-Port Power-Wave Matching, Involution & Circulator Signoff -/

/-- Kurokawa complex-port power-wave reflection coefficient `Γ_Kur(Z0, Z) = (Z - Z0) / (Z + Z0*)`
    for arbitrary reactive reference port impedance `Z0 = R0 + jX0 : ComplexExt F`. -/
def spec14KurokawaGamma {F : Type u} [OrderedField F] (Z0 Z : ComplexExt F) : ComplexExt F :=
  (Z - Z0) / (Z + disc_complexConj Z0)

/-- Inverse Kurokawa complex-port impedance reconstruction `Z_Kur(Z0, S) = (Z0 + Z0* · S) / (1 - S)`. -/
def spec14KurokawaImpedance {F : Type u} [OrderedField F] (Z0 S : ComplexExt F) : ComplexExt F :=
  (Z0 + disc_complexConj Z0 * S) / ((1 : ComplexExt F) - S)

/-- Concrete `5`-level (`2^5 = 32`-sink) `250 MHz` buffered `ComplexExt F` `H`-tree clock schedule. -/
def spec14ComplexHTreeLevelSpec {F : Type u} [OrderedField F]
    (armBase Z_buf Y_buf t_intr : ComplexExt F) (lvl : Nat) :
    m189d_HTreeLevelSpec (ComplexExt F) :=
  if Nat.beq (lvl % 2) 0 then
    { armLen := armBase + armBase
      hasBuf := true
      R_buf := Z_buf
      C_buf := Y_buf
      t_buf_intr := t_intr }
  else
    { armLen := armBase
      hasBuf := false
      R_buf := ComplexExt.zero
      C_buf := ComplexExt.zero
      t_buf_intr := ComplexExt.zero }

def spec14Complex32SinkHTree {F : Type u} [OrderedField F]
    (armBase Z_buf Y_buf t_intr Z_sink : ComplexExt F) :
    m189d_ClockTree (ComplexExt F) :=
  m189d_buildBalancedHTree (spec14ComplexHTreeLevelSpec armBase Z_buf Y_buf t_intr) Z_sink 5

private theorem pspec14_nof_zero_add {K : Type u} [NonOrderedField K] (a : K) : (0 : K) + a = a :=
  NonOrderedField.zero_add a

private theorem pspec14_nof_add_zero {K : Type u} [NonOrderedField K] (a : K) : a + (0 : K) = a :=
  NonOrderedField.add_zero a

private theorem pspec14_nof_add_neg_cancel {K : Type u} [NonOrderedField K] (a : K) : a + (-a) = (0 : K) :=
  NonOrderedField.add_neg_cancel a

private theorem pspec14_nof_neg_add_cancel {K : Type u} [NonOrderedField K] (a : K) : (-a) + a = (0 : K) :=
  NonOrderedField.neg_add_cancel a

private theorem pspec14_nof_one_mul {K : Type u} [NonOrderedField K] (a : K) : (1 : K) * a = a :=
  NonOrderedField.one_mul a

private theorem pspec14_nof_mul_one {K : Type u} [NonOrderedField K] (a : K) : a * (1 : K) = a :=
  NonOrderedField.mul_one a

private theorem pspec14_nof_mul_inv_cancel {K : Type u} [NonOrderedField K]
    {a : K} (ha : a ≠ (0 : K)) : a * NonOrderedField.inv a = (1 : K) :=
  NonOrderedField.mul_inv_cancel ha

private theorem pspec14_nof_mul_zero {K : Type u} [NonOrderedField K] (a : K) : a * (0 : K) = (0 : K) := by
  have h : a * (0 : K) + (0 : K) = a * (0 : K) + a * (0 : K) := by
    rw [pspec14_nof_add_zero, ← NonOrderedField.left_distrib, pspec14_nof_add_zero]
  have h1 : (-(a * (0 : K))) + (a * (0 : K) + (0 : K)) =
            (-(a * (0 : K))) + (a * (0 : K) + a * (0 : K)) :=
    congrArg ((-(a * (0 : K))) + ·) h
  rw [← NonOrderedField.add_assoc, ← NonOrderedField.add_assoc,
      pspec14_nof_neg_add_cancel, pspec14_nof_zero_add, pspec14_nof_zero_add] at h1
  exact h1.symm

private theorem pspec14_nof_zero_mul {K : Type u} [NonOrderedField K] (a : K) : (0 : K) * a = (0 : K) := by
  rw [NonOrderedField.mul_comm, pspec14_nof_mul_zero]

private theorem pspec14_nof_eq_neg_of_add_eq_zero {K : Type u} [NonOrderedField K]
    {a b : K} (h : a + b = (0 : K)) : b = -a := by
  have h1 := congrArg ((-a) + ·) h
  dsimp only at h1
  rw [← NonOrderedField.add_assoc, pspec14_nof_neg_add_cancel,
      pspec14_nof_zero_add, pspec14_nof_add_zero] at h1
  exact h1

private theorem pspec14_nof_neg_add {K : Type u} [NonOrderedField K] (a b : K) :
    -(a + b) = (-a) + (-b) := by
  apply Eq.symm
  apply pspec14_nof_eq_neg_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
    _ = a + (b + ((-a) + (-b))) := NonOrderedField.add_assoc a b _
    _ = a + (((-a) + (-b)) + b) := by rw [NonOrderedField.add_comm b ((-a) + (-b))]
    _ = a + ((-a) + ((-b) + b)) := by rw [NonOrderedField.add_assoc (-a) (-b) b]
    _ = a + ((-a) + (0 : K)) := by rw [pspec14_nof_neg_add_cancel b]
    _ = a + (-a) := by rw [pspec14_nof_add_zero (-a)]
    _ = (0 : K) := pspec14_nof_add_neg_cancel a

private theorem pspec14_nof_neg_neg {K : Type u} [NonOrderedField K] (a : K) : -(-a) = a :=
  (pspec14_nof_eq_neg_of_add_eq_zero (pspec14_nof_neg_add_cancel a)).symm

private theorem pspec14_nof_mul_neg {K : Type u} [NonOrderedField K] (a b : K) :
    a * (-b) = -(a * b) := by
  apply pspec14_nof_eq_neg_of_add_eq_zero
  rw [← NonOrderedField.left_distrib, pspec14_nof_add_neg_cancel, pspec14_nof_mul_zero]

private theorem pspec14_nof_neg_mul {K : Type u} [NonOrderedField K] (a b : K) :
    (-a) * b = -(a * b) := by
  rw [NonOrderedField.mul_comm (-a) b, pspec14_nof_mul_neg, NonOrderedField.mul_comm]

private theorem pspec14_nof_sub_mul {K : Type u} [NonOrderedField K] (a b c : K) :
    (a - b) * c = a * c - b * c := by
  rw [NonOrderedField.sub_def, NonOrderedField.right_distrib,
      pspec14_nof_neg_mul, ← NonOrderedField.sub_def]

private theorem pspec14_nof_mul_sub {K : Type u} [NonOrderedField K] (a b c : K) :
    a * (b - c) = a * b - a * c := by
  rw [NonOrderedField.sub_def, NonOrderedField.left_distrib,
      pspec14_nof_mul_neg, ← NonOrderedField.sub_def]

private theorem pspec14_nof_add_add_add_comm {K : Type u} [NonOrderedField K] (a b c d : K) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d)
    _ = a + (b + (c + d)) := NonOrderedField.add_assoc a b _
    _ = a + ((b + c) + d) := by rw [← NonOrderedField.add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [NonOrderedField.add_comm b c]
    _ = a + (c + (b + d)) := by rw [NonOrderedField.add_assoc c b d]
    _ = (a + c) + (b + d) := (NonOrderedField.add_assoc a c _).symm

private theorem pspec14_nof_div_mul_cancel {K : Type u} [NonOrderedField K]
    (a : K) {b : K} (hb : b ≠ (0 : K)) : (a / b) * b = a := by
  rw [NonOrderedField.mul_comm (a / b) b]
  exact NonOrderedField.mul_div_cancel_left a hb

private theorem pspec14_nof_eq_of_mul_right_cancel {K : Type u} [NonOrderedField K]
    {x y c : K} (hc : c ≠ (0 : K)) (h : x * c = y * c) : x = y := by
  have h1 := congrArg (· * NonOrderedField.inv c) h
  dsimp only at h1
  rw [NonOrderedField.mul_assoc, NonOrderedField.mul_assoc,
      pspec14_nof_mul_inv_cancel hc,
      pspec14_nof_mul_one, pspec14_nof_mul_one] at h1
  exact h1

private theorem pspec14_complex_add_conj_ne_zero {F : Type u} [OrderedField F]
    {Z0 : ComplexExt F} (hre : Z0.re ≠ (0 : F)) :
    Z0 + disc_complexConj Z0 ≠ ComplexExt.zero := by
  intro h0
  have hre_eq : (Z0 + disc_complexConj Z0).re = (0 : F) := congrArg ComplexExt.re h0
  have htwo : Z0.re + Z0.re = ((1 : F) + 1) * Z0.re := by
    rw [NonOrderedField.right_distrib, pspec14_nof_one_mul]
  have h2_ne : (1 : F) + 1 ≠ (0 : F) :=
    ne_of_gt (add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one)
  have hprod_ne : ((1 : F) + 1) * Z0.re ≠ (0 : F) :=
    NonOrderedField.mul_ne_zero h2_ne hre
  exact hprod_ne (htwo.symm.trans hre_eq)

/-- **Certificate 2 (`spec14_complex_kurokawa_power_wave_conjugate_match_and_circulator_certificate`)**:
    Verifies `Spec 14`'s `rf_kurokawa_matcher`, `rf_chiral_circ_iso`, and `32-sink` `ComplexExt F` `H`-tree:
    1. **Exact Kurokawa Power-Wave Match & Total Reactive Reflection**:
       - At complex port match `Z = Z0` (`Z0.re ≠ 0`), `spec14KurokawaGamma Z0 Z0 = 0` and
         `1 - |Γ_Kur(Z0, Z0)|² = 1` (`100%` maximum power delivery regardless of port reactance `Z0.im`);
       - On any purely reactive termination `Z = ⟨0, X_L⟩` (`Z + Z0* ≠ 0`), `|Γ_Kur(Z0, ⟨0, X_L⟩)|² = 1`;
       - For arbitrary `Z0, Z : ComplexExt F` (`Z + Z0* ≠ 0`),
         `1 - |Γ_Kur(Z0, Z)|² = (4 * (Z0.re * Z.re)) / |Z + Z0*|²`;
    2. **Full Complex-Port Kurokawa Round-Trip Involution (`Z0 = R0 + jX0`, `Z0.re ≠ 0`)**:
       - `spec14KurokawaImpedance Z0 (spec14KurokawaGamma Z0 Z) = Z` whenever `Z + Z0* ≠ 0`;
       - `spec14KurokawaGamma Z0 (spec14KurokawaImpedance Z0 S) = S` whenever `1 - S ≠ 0`;
    3. **3-Port Chiral Complex Circulator-Isolator & `32-Sink` (`L = 5`) Zero Phasor Clock Skew**:
       - Terminating Port 3 isolates Port 1 (`iso.1 = 0`), transmits Port 1 → Port 2 (`iso.2.1 = a1`),
         and routes reflected Kurokawa wave `Γ_Kur(Z0, Z) * a1` exclusively to Port 3;
       - Across all `32 × 32 = 1,024` sink pairs `(s1, s2 : Fin 5 → Bool)`, both resistive (`.re = 0`)
         and reactive (`.im = 0`) complex phasor clock skew vanish identically! -/
theorem spec14_complex_kurokawa_power_wave_conjugate_match_and_circulator_certificate
    {F : Type u} [OrderedField F]
    (r_wire ωL_wire g_leak ωC_wire : F)
    (armBase Z_buf Y_buf t_intr Z_sink : ComplexExt F)
    (s1 s2 : Fin 5 → Bool) :
    ((∀ (Z0 : ComplexExt F), Z0.re ≠ (0 : F) →
        Z0 + disc_complexConj Z0 ≠ ComplexExt.zero ∧
        spec14KurokawaGamma Z0 Z0 = ComplexExt.zero ∧
        (1 : F) - ComplexExt.normSq (spec14KurokawaGamma Z0 Z0) = (1 : F)) ∧
     (∀ (Z0 : ComplexExt F) (X_L : F),
        (⟨(0 : F), X_L⟩ : ComplexExt F) + disc_complexConj Z0 ≠ ComplexExt.zero →
        ComplexExt.normSq (spec14KurokawaGamma Z0 ⟨(0 : F), X_L⟩) = (1 : F)) ∧
     (∀ (Z0 Z : ComplexExt F),
        Z + disc_complexConj Z0 ≠ ComplexExt.zero →
        (1 : F) - ComplexExt.normSq (spec14KurokawaGamma Z0 Z) =
          ((((1 : F) + 1) * ((1 : F) + 1)) * (Z0.re * Z.re)) /
            ComplexExt.normSq (Z + disc_complexConj Z0))) ∧
    (∀ (Z0 : ComplexExt F), Z0.re ≠ (0 : F) →
      (∀ (Z : ComplexExt F), Z + disc_complexConj Z0 ≠ ComplexExt.zero →
        (1 : ComplexExt F) - spec14KurokawaGamma Z0 Z ≠ ComplexExt.zero ∧
        spec14KurokawaImpedance Z0 (spec14KurokawaGamma Z0 Z) = Z) ∧
      (∀ (S : ComplexExt F), (1 : ComplexExt F) - S ≠ ComplexExt.zero →
        spec14KurokawaImpedance Z0 S + disc_complexConj Z0 ≠ ComplexExt.zero ∧
        spec14KurokawaGamma Z0 (spec14KurokawaImpedance Z0 S) = S)) ∧
    (∀ (a1 a2 Z0 Z : ComplexExt F),
      let S_circ := fun p : ComplexExt F × ComplexExt F × ComplexExt F => (p.2.2, p.1, p.2.1)
      let iso := S_circ (a1, a2, ComplexExt.zero)
      let amp := S_circ (a1, spec14KurokawaGamma Z0 Z * a1, ComplexExt.zero)
      iso.1 = ComplexExt.zero ∧ iso.2.1 = a1 ∧
      amp.1 = ComplexExt.zero ∧ amp.2.2 = spec14KurokawaGamma Z0 Z * a1) ∧
    (let tree := spec14Complex32SinkHTree armBase Z_buf Y_buf t_intr Z_sink
     let skew := disc_nofSinkElmoreDelay ⟨r_wire, ωL_wire⟩ ⟨g_leak, ωC_wire⟩ 5 tree s1 -
                 disc_nofSinkElmoreDelay ⟨r_wire, ωL_wire⟩ ⟨g_leak, ωC_wire⟩ 5 tree s2
     skew = ComplexExt.zero ∧ skew.re = (0 : F) ∧ skew.im = (0 : F)) := by
  have h48 := disc_complex_hermitian_maxwell_poynting_and_brune_cayley_norm (F := F)
  have h41 := disc_ring_brune_quadrature_dissipation_reactive_and_circulator_isolator
                (univComplexCommRingCore F)
  have h33 := disc_complex_m186_m189_ac_phasor_kron_htree_dme_and_spef (F := F)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro Z0 hre
    have hden : Z0 + disc_complexConj Z0 ≠ ComplexExt.zero :=
      pspec14_complex_add_conj_ne_zero hre
    have hgam0 : spec14KurokawaGamma Z0 Z0 = ComplexExt.zero := by
      unfold spec14KurokawaGamma
      have hsub : Z0 - Z0 = (0 : ComplexExt F) := by
        rw [NonOrderedField.sub_def, pspec14_nof_add_neg_cancel]
      rw [hsub, NonOrderedField.div_def, pspec14_nof_zero_mul]
      rfl
    have hnorm0 : ComplexExt.normSq (ComplexExt.zero : ComplexExt F) = (0 : F) := by
      show (0 : F) * 0 + (0 : F) * 0 = 0
      rw [pspec14_nof_mul_zero, pspec14_nof_add_zero]
    have h1m0 : (1 : F) - ComplexExt.normSq (spec14KurokawaGamma Z0 Z0) = (1 : F) := by
      rw [hgam0, hnorm0, NonOrderedField.sub_def]
      have hneg0 : (-(0 : F)) = 0 :=
        (pspec14_nof_eq_neg_of_add_eq_zero (pspec14_nof_add_zero (0 : F))).symm
      rw [hneg0, pspec14_nof_add_zero]
    exact ⟨hden, hgam0, h1m0⟩
  · intro Z0 X_L hden
    have hlaw := (h48.2.1 Z0 ⟨(0 : F), X_L⟩).2 hden
    change (1 : F) - ComplexExt.normSq (spec14KurokawaGamma Z0 ⟨(0 : F), X_L⟩) =
           ((((1 : F) + 1) * ((1 : F) + 1)) * (Z0.re * (0 : F))) /
             ComplexExt.normSq ((⟨(0 : F), X_L⟩ : ComplexExt F) + disc_complexConj Z0) at hlaw
    rw [pspec14_nof_mul_zero Z0.re,
        pspec14_nof_mul_zero (((1 : F) + 1) * ((1 : F) + 1)),
        NonOrderedField.div_def, pspec14_nof_zero_mul] at hlaw
    have hadd := congrArg (· + ComplexExt.normSq (spec14KurokawaGamma Z0 ⟨(0 : F), X_L⟩)) hlaw
    dsimp only at hadd
    rw [NonOrderedField.sub_def, NonOrderedField.add_assoc,
        pspec14_nof_neg_add_cancel, pspec14_nof_add_zero,
        pspec14_nof_zero_add] at hadd
    exact hadd.symm
  · intro Z0 Z hden
    exact (h48.2.1 Z0 Z).2 hden
  · intro Z0 hre
    let Z0c := disc_complexConj Z0
    let TwoR := Z0 + Z0c
    have hTwoR_ne : TwoR ≠ (0 : ComplexExt F) := pspec14_complex_add_conj_ne_zero hre
    refine ⟨?_, ?_⟩
    · intro Z hD
      let D := Z + Z0c
      have h1mG_mul : ((1 : ComplexExt F) - spec14KurokawaGamma Z0 Z) * D = TwoR := by
        unfold spec14KurokawaGamma
        change ((1 : ComplexExt F) - (Z - Z0) / D) * D = Z0 + Z0c
        rw [pspec14_nof_sub_mul, pspec14_nof_one_mul,
            pspec14_nof_div_mul_cancel (Z - Z0) hD]
        calc (Z + Z0c) - (Z - Z0)
          _ = (Z + Z0c) + ((-Z) + Z0) := by
              rw [NonOrderedField.sub_def (Z + Z0c) (Z - Z0),
                  NonOrderedField.sub_def Z Z0,
                  pspec14_nof_neg_add, pspec14_nof_neg_neg]
          _ = (Z + (-Z)) + (Z0c + Z0) := pspec14_nof_add_add_add_comm Z Z0c (-Z) Z0
          _ = Z0 + Z0c := by
              rw [pspec14_nof_add_neg_cancel, pspec14_nof_zero_add,
                  NonOrderedField.add_comm Z0c Z0]
      have h1mG_ne : (1 : ComplexExt F) - spec14KurokawaGamma Z0 Z ≠ ComplexExt.zero := by
        intro h0
        have hmul0 : ((1 : ComplexExt F) - spec14KurokawaGamma Z0 Z) * D = (0 : ComplexExt F) := by
          rw [h0]; exact pspec14_nof_zero_mul D
        exact hTwoR_ne (h1mG_mul.symm.trans hmul0)
      refine ⟨h1mG_ne, ?_⟩
      unfold spec14KurokawaImpedance
      apply pspec14_nof_eq_of_mul_right_cancel h1mG_ne
      rw [pspec14_nof_div_mul_cancel _ h1mG_ne]
      apply pspec14_nof_eq_of_mul_right_cancel hD
      rw [NonOrderedField.mul_assoc Z _ D, h1mG_mul,
          NonOrderedField.right_distrib Z0 _ D,
          NonOrderedField.mul_assoc Z0c _ D]
      change Z0 * D + Z0c * (((Z - Z0) / D) * D) = Z * TwoR
      rw [pspec14_nof_div_mul_cancel (Z - Z0) hD]
      calc Z0 * (Z + Z0c) + Z0c * (Z - Z0)
        _ = (Z0 * Z + Z0 * Z0c) + (Z0c * Z + (-(Z0c * Z0))) := by
            rw [NonOrderedField.left_distrib Z0 Z Z0c,
                pspec14_nof_mul_sub Z0c Z Z0,
                NonOrderedField.sub_def (Z0c * Z) (Z0c * Z0)]
        _ = (Z0 * Z + Z0c * Z) + (Z0 * Z0c + (-(Z0 * Z0c))) := by
            rw [NonOrderedField.mul_comm Z0c Z0]
            exact pspec14_nof_add_add_add_comm (Z0 * Z) (Z0 * Z0c) (Z0c * Z) (-(Z0 * Z0c))
        _ = (Z0 + Z0c) * Z := by
            rw [pspec14_nof_add_neg_cancel, pspec14_nof_add_zero,
                ← NonOrderedField.right_distrib Z0 Z0c Z]
        _ = Z * TwoR := NonOrderedField.mul_comm TwoR Z
    · intro S h1S
      let M := (1 : ComplexExt F) - S
      have hZpC_mul : (spec14KurokawaImpedance Z0 S + Z0c) * M = TwoR := by
        unfold spec14KurokawaImpedance
        change ((Z0 + Z0c * S) / M + Z0c) * M = Z0 + Z0c
        rw [NonOrderedField.right_distrib,
            pspec14_nof_div_mul_cancel (Z0 + Z0c * S) h1S]
        calc (Z0 + Z0c * S) + Z0c * ((1 : ComplexExt F) - S)
          _ = (Z0 + Z0c * S) + (Z0c + (-(Z0c * S))) := by
              rw [pspec14_nof_mul_sub, pspec14_nof_mul_one, NonOrderedField.sub_def]
          _ = (Z0 + Z0c) + (Z0c * S + (-(Z0c * S))) :=
              pspec14_nof_add_add_add_comm Z0 (Z0c * S) Z0c (-(Z0c * S))
          _ = Z0 + Z0c := by
              rw [pspec14_nof_add_neg_cancel, pspec14_nof_add_zero]
      have hZpC_ne : spec14KurokawaImpedance Z0 S + Z0c ≠ ComplexExt.zero := by
        intro h0
        have hmul0 : (spec14KurokawaImpedance Z0 S + Z0c) * M = (0 : ComplexExt F) := by
          rw [h0]; exact pspec14_nof_zero_mul M
        exact hTwoR_ne (hZpC_mul.symm.trans hmul0)
      refine ⟨hZpC_ne, ?_⟩
      unfold spec14KurokawaGamma
      apply pspec14_nof_eq_of_mul_right_cancel hZpC_ne
      change ((spec14KurokawaImpedance Z0 S - Z0) / (spec14KurokawaImpedance Z0 S + Z0c)) *
               (spec14KurokawaImpedance Z0 S + Z0c) =
             S * (spec14KurokawaImpedance Z0 S + Z0c)
      rw [pspec14_nof_div_mul_cancel _ hZpC_ne]
      apply pspec14_nof_eq_of_mul_right_cancel h1S
      rw [NonOrderedField.mul_assoc S _ M, hZpC_mul]
      unfold spec14KurokawaImpedance
      change ((Z0 + Z0c * S) / M - Z0) * M = S * TwoR
      rw [pspec14_nof_sub_mul, pspec14_nof_div_mul_cancel (Z0 + Z0c * S) h1S]
      calc (Z0 + Z0c * S) - Z0 * ((1 : ComplexExt F) - S)
        _ = (Z0 + Z0c * S) + ((-Z0) + Z0 * S) := by
            rw [pspec14_nof_mul_sub, pspec14_nof_mul_one,
                NonOrderedField.sub_def (Z0 + Z0c * S) (Z0 - Z0 * S),
                NonOrderedField.sub_def Z0 (Z0 * S),
                pspec14_nof_neg_add, pspec14_nof_neg_neg]
        _ = (Z0 + (-Z0)) + (Z0c * S + Z0 * S) :=
            pspec14_nof_add_add_add_comm Z0 (Z0c * S) (-Z0) (Z0 * S)
        _ = (Z0 + Z0c) * S := by
            rw [pspec14_nof_add_neg_cancel, pspec14_nof_zero_add,
                NonOrderedField.add_comm (Z0c * S) (Z0 * S),
                ← NonOrderedField.right_distrib Z0 Z0c S]
        _ = S * TwoR := NonOrderedField.mul_comm TwoR S
  · intro a1 a2 Z0 Z
    have hc := h41.2.2.2 a1 a2 (spec14KurokawaGamma Z0 Z)
    exact ⟨hc.1.1, hc.1.2.1, hc.2.1, hc.2.2.1⟩
  · have hskew :
        disc_nofSinkElmoreDelay (⟨r_wire, ωL_wire⟩ : ComplexExt F) ⟨g_leak, ωC_wire⟩ 5
          (spec14Complex32SinkHTree armBase Z_buf Y_buf t_intr Z_sink) s1 -
        disc_nofSinkElmoreDelay (⟨r_wire, ωL_wire⟩ : ComplexExt F) ⟨g_leak, ωC_wire⟩ 5
          (spec14Complex32SinkHTree armBase Z_buf Y_buf t_intr Z_sink) s2 =
        ComplexExt.zero :=
      h33.2.1 ⟨r_wire, ωL_wire⟩ ⟨g_leak, ωC_wire⟩ Z_sink
        (spec14ComplexHTreeLevelSpec armBase Z_buf Y_buf t_intr) 5 s1 s2
    exact ⟨hskew, congrArg ComplexExt.re hskew, congrArg ComplexExt.im hskew⟩


/-! ## Part III. Non-Planar Kuratowski `K_{3,3}` & `K_5` Complex Transformer & Single-SKU Cauer Signoff -/

/-- Algebraic `ComplexExt F` lumped interconnect graph model over the non-planar Kuratowski
    `K_{3,3}` (`6`-node, `9`-branch) topology with 1:1 ideal-transformer isolation windings
    (`rf_k33_balun_48v`), parameterized over branch impedances `z_b : Fin 9 → ComplexExt F`,
    branch currents `i_b : Fin 9 → ComplexExt F`, and `(v_pri, i_pri)`. -/
def spec14ComplexK33Synthesis {F : Type u} [OrderedField F]
    (Z0 : ComplexExt F) (hZ0 : Z0 ≠ (0 : ComplexExt F))
    (z_b i_b v_pri i_pri : Fin 9 → ComplexExt F) :
    disc_NoFCauerDualSynthesis (ComplexExt F) 6 9 where
  G := disc_k33Graph
  R_0 := Z0
  V_port := m175_nof_dot (fun e => z_b e * i_b e) i_b
  I_port := (1 : ComplexExt F)
  v := fun e => z_b e * i_b e
  i := i_b
  z_branch := z_b
  v_xfmr_pri := v_pri
  i_xfmr_pri := i_pri
  v_xfmr_sec := v_pri
  i_xfmr_sec := fun e => -(i_pri e)
  hR0_ne := hZ0
  h_tellegen := pspec14_nof_mul_one _
  h_ohm := fun _ => rfl
  h_xfmr_v := fun _ => rfl
  h_xfmr_i := fun _ => rfl

/-- Algebraic `ComplexExt F` lumped interconnect graph model over the non-planar Kuratowski
    `K_5` (`5`-node, `10`-branch) topology with 1:1 ideal-transformer isolation windings
    (`rf_k5_combiner_60v`), parameterized over 10-branch complex profiles. -/
def spec14ComplexK5Synthesis {F : Type u} [OrderedField F]
    (Z0 : ComplexExt F) (hZ0 : Z0 ≠ (0 : ComplexExt F))
    (z_b i_b v_pri i_pri : Fin 10 → ComplexExt F) :
    disc_NoFCauerDualSynthesis (ComplexExt F) 5 10 where
  G := disc_k5Graph
  R_0 := Z0
  V_port := m175_nof_dot (fun e => z_b e * i_b e) i_b
  I_port := (1 : ComplexExt F)
  v := fun e => z_b e * i_b e
  i := i_b
  z_branch := z_b
  v_xfmr_pri := v_pri
  i_xfmr_pri := i_pri
  v_xfmr_sec := v_pri
  i_xfmr_sec := fun e => -(i_pri e)
  hR0_ne := hZ0
  h_tellegen := pspec14_nof_mul_one _
  h_ohm := fun _ => rfl
  h_xfmr_v := fun _ => rfl
  h_xfmr_i := fun _ => rfl

/-- **Certificate 3 (`spec14_complex_nonplanar_k33_k5_transformer_and_cauer_ladder_certificate`)**:
    Certifies `Spec 14`'s non-planar `K_{3,3}` (`9`-edge) & `K_5` (`10`-edge) ideal-transformer synthesis
    blocks (`rf_k33_balun_48v`, `rf_k5_combiner_60v`), `rf_cauer_fib85_ladder`, and `sb_mediant_tuner_fsm`:
    1. On `spec14ComplexK33Synthesis` (`disc_k33Graph`, `6` vertices, `9` edges) with arbitrary complex
       branch impedances `z_b33`, zero transformer-bank loss, exact dual branch Ohm's law `z★_e = Z0² / z_e`,
       exact dual Tellegen power conservation, and driving-point reciprocity `Z_in * Z★_in = Z0 * Z0`;
    2. Identical zero-loss, branch-wise complex dual Ohm, Tellegen, and `Z_in * Z★_in = Z0 * Z0` guarantees
       on `spec14ComplexK5Synthesis` (`disc_k5Graph`, `5` vertices, `10` edges);
    3. Single-SKU complex Cauer ladders `[1, 1, 1, 1, 1] ↦ (8/5) * Z_stock`, `[1, 1, 1, 1, 1, 1] ↦ (13/8) * Z_stock`,
       and `[2, 1, 2] ↦ (8/3) * Z_stock` for **every** nonzero complex element `Z_stock : ComplexExt F`;
    4. Exact `SL(2, ComplexExt F)` Stern–Brocot mediant walk unimodularity (`det = 1`) for every `path : List Bool`
       and dual reactive `m186b_SPNet` series↔parallel topological isomorphism. -/
theorem spec14_complex_nonplanar_k33_k5_transformer_and_cauer_ladder_certificate
    {F : Type u} [OrderedField F]
    (Z0 : ComplexExt F) (hZ0 : Z0 ≠ (0 : ComplexExt F))
    (z_b33 i_b33 v_p33 i_p33 : Fin 9 → ComplexExt F)
    (z_b5 i_b5 v_p5 i_p5 : Fin 10 → ComplexExt F) :
    let S33 := spec14ComplexK33Synthesis Z0 hZ0 z_b33 i_b33 v_p33 i_p33
    let S5 := spec14ComplexK5Synthesis Z0 hZ0 z_b5 i_b5 v_p5 i_p5
    (S33.G = disc_k33Graph ∧
     m175_nof_finSum 9 (fun e => S33.v_xfmr_pri e * S33.i_xfmr_pri e +
                                 S33.v_xfmr_sec e * S33.i_xfmr_sec e) = (0 : ComplexExt F) ∧
     (∀ e : Fin 9, S33.z_branch e ≠ (0 : ComplexExt F) →
       disc_cauerDualV S33 e = disc_cauerDualZ S33 e * disc_cauerDualI S33 e) ∧
     m175_nof_dot (disc_cauerDualV S33) (disc_cauerDualI S33) = S33.V_port * S33.I_port ∧
     (S33.V_port ≠ (0 : ComplexExt F) →
       (S33.V_port / S33.I_port) * ((S33.R_0 * S33.I_port) / (S33.V_port / S33.R_0)) = Z0 * Z0)) ∧
    (S5.G = disc_k5Graph ∧
     m175_nof_finSum 10 (fun e => S5.v_xfmr_pri e * S5.i_xfmr_pri e +
                                  S5.v_xfmr_sec e * S5.i_xfmr_sec e) = (0 : ComplexExt F) ∧
     (∀ e : Fin 10, S5.z_branch e ≠ (0 : ComplexExt F) →
       disc_cauerDualV S5 e = disc_cauerDualZ S5 e * disc_cauerDualI S5 e) ∧
     m175_nof_dot (disc_cauerDualV S5) (disc_cauerDualI S5) = S5.V_port * S5.I_port ∧
     (S5.V_port ≠ (0 : ComplexExt F) →
       (S5.V_port / S5.I_port) * ((S5.R_0 * S5.I_port) / (S5.V_port / S5.R_0)) = Z0 * Z0)) ∧
    (∀ (Z_stock : ComplexExt F), Z_stock ≠ (0 : ComplexExt F) →
      disc_nofCauerEval Z_stock [1, 1, 1, 1, 1] =
        (disc_nofNatCast 8 / disc_nofNatCast 5) * Z_stock ∧
      disc_nofCauerEval Z_stock [1, 1, 1, 1, 1, 1] =
        (disc_nofNatCast 13 / disc_nofNatCast 8) * Z_stock ∧
      disc_nofCauerEval Z_stock [2, 1, 2] =
        (disc_nofNatCast 8 / disc_nofNatCast 3) * Z_stock) ∧
    ((∀ (path : List Bool),
        disc_ringSBDet (univComplexCommRingCore F)
          (disc_ringSBWalk (univComplexCommRingCore F) path
            (disc_ringSBRoot (univComplexCommRingCore F))) =
        (1 : ComplexExt F)) ∧
     (∀ (t : m186b_SPNet),
        disc_nofCapScale (ComplexExt F) (m186b_dualNet t) = disc_nofIndScale (ComplexExt F) t)) := by
  have hm99 := disc_nof_m99_cauer_ideal_transformer_nonplanar_duality (K := ComplexExt F)
  have h49 := (disc_complex_cauer_stern_brocot_and_nonplanar_k33_k5_duality (F := F)).1
  have hsb := disc_ring_stern_brocot_tree_path_unimodularity (univComplexCommRingCore F)
  have hsp := (disc_nof_reactive_dual_sp_network_cauer_resonance (K := ComplexExt F)).1
  let S33 := spec14ComplexK33Synthesis Z0 hZ0 z_b33 i_b33 v_p33 i_p33
  let S5 := spec14ComplexK5Synthesis Z0 hZ0 z_b5 i_b5 v_p5 i_p5
  have h33 := hm99.1 S33
  have h5 := hm99.1 S5
  refine ⟨⟨rfl, h33.1, h33.2.1, h33.2.2.1, fun hV => h33.2.2.2 hV NonOrderedField.one_ne_zero⟩,
          ⟨rfl, h5.1, h5.2.1, h5.2.2.1, fun hV => h5.2.2.2 hV NonOrderedField.one_ne_zero⟩,
          ?_,
          ⟨fun path => (hsb.2.2 path).1, hsp⟩⟩
  intro Z_stock hZ
  have hc := h49 Z_stock hZ
  have hpos212 : m186b_allPos [2, 1, 2] :=
    ⟨Nat.zero_lt_succ 1, Nat.zero_lt_succ 0, Nat.zero_lt_succ 1⟩
  exact ⟨hc.2.1, hc.2.2, hc.1 [2, 1, 2] hpos212⟩


/-! ## Part IV. Finite-Field Digital BIST Arithmetic Oracles: `GF(5)` Yee-Plaquette / Open-Torsion Fault Detector & `[2; 2]` Cauer / Cayley Checks -/

/-- Golden non-zero `GF(5)` Yee-plaquette magnetic face mode `H_0 = 2`. -/
def spec14Gf5YeeH : Fin 1 → GF5 := fun _ => GF5.z2

/-- Golden asymmetric 4-edge `GF(5)` conduction current `J = (1, 3, 2, 4)`. -/
def spec14Gf5YeeJ (e : Fin 4) : GF5 :=
  if Nat.beq e.val 0 then GF5.z1
  else if Nat.beq e.val 1 then GF5.z3
  else if Nat.beq e.val 2 then GF5.z2
  else GF5.z4

/-- Golden 4-edge `GF(5)` displacement current rate `dD = (1, 4, 0, 3)` (`J + dD = (2, 2, 2, 2) = curl* H`). -/
def spec14Gf5YeedD (e : Fin 4) : GF5 :=
  if Nat.beq e.val 0 then GF5.z1
  else if Nat.beq e.val 1 then GF5.z4
  else if Nat.beq e.val 2 then GF5.z0
  else GF5.z3

/-- Golden 4-vertex `GF(5)` charge-density rate `drho = div dD = (2, 2, 4, 2)`. -/
def spec14Gf5YeedRho : Fin 4 → GF5 :=
  disc_gf5YeePlaquetteComplex.divOp spec14Gf5YeedD

def spec14Gf5YeeEta : Fin 4 → GF5 := fun _ => GF5.z1
def spec14Gf5YeeLambda : Fin 4 → GF5 := fun _ => GF5.z2

/-- Golden 4-edge `GF(5)` current acceleration `dJ = (1, 2, 3, 0)`. -/
def spec14Gf5YeedJ (e : Fin 4) : GF5 :=
  if Nat.beq e.val 0 then GF5.z1
  else if Nat.beq e.val 1 then GF5.z2
  else if Nat.beq e.val 2 then GF5.z3
  else GF5.z0

/-- Golden 4-edge `GF(5)` electric field `E = η J + Λ dJ = (3, 2, 3, 4)` (`curl E = 12 ≡ 2 mod 5`). -/
def spec14Gf5YeeE (e : Fin 4) : GF5 :=
  spec14Gf5YeeEta e * spec14Gf5YeeJ e + spec14Gf5YeeLambda e * spec14Gf5YeedJ e

/-- Golden 1-face `GF(5)` magnetic induction rate `dB_0 = 3` (`-dB_0 = -3 ≡ 2 = curl E`). -/
def spec14Gf5YeedB : Fin 1 → GF5 := fun _ => GF5.z3

/-- Broken-via defective adjoint curl on `GF(5)` Yee plaquette where edge `3` (`3 → 0`) is open (`= 0`). -/
def spec14Gf5BrokenEdge3CurlStar (H : Fin 1 → GF5) (e : Fin 4) : GF5 :=
  if Nat.beq e.val 3 then GF5.z0 else H ⟨0, Nat.zero_lt_succ 0⟩

def spec14Gf5BrokenEdge3Torsion (H : Fin 1 → GF5) (v : Fin 4) : GF5 :=
  if Nat.beq v.val 0 then -(H ⟨0, Nat.zero_lt_succ 0⟩)
  else if Nat.beq v.val 3 then H ⟨0, Nat.zero_lt_succ 0⟩
  else GF5.z0

def spec14Gf5BrokenEdge3Flux (H : Fin 1 → GF5) (E : Fin 4 → GF5) : GF5 :=
  -(H ⟨0, Nat.zero_lt_succ 0⟩ * E ⟨3, Nat.lt_succ_self 3⟩)

/-- Explicit defective `disc_RingOpenTorsionFieldComplex` over `GF(5)` modeling an open-via fault on
    edge `3` of the Yee plaquette, producing non-zero vertex torsion `(-H_0, 0, 0, H_0)` and boundary
    aperture leakage `-(H_0 * E_3)`. -/
def spec14Gf5BrokenEdge3YeeComplex :
    disc_RingOpenTorsionFieldComplex (disc_nofCommRingCore GF5) 4 4 1 where
  divOp := disc_gf5YeePlaquetteDiv
  curlOp := disc_gf5YeePlaquetteCurl
  curlStar := spec14Gf5BrokenEdge3CurlStar
  torsionOp := spec14Gf5BrokenEdge3Torsion
  boundaryFlux := spec14Gf5BrokenEdge3Flux
  div_congr := disc_gf5YeePlaquetteComplex.div_congr
  curlStar_congr := fun H1 H2 hH e => by
    unfold spec14Gf5BrokenEdge3CurlStar
    rw [hH ⟨0, Nat.zero_lt_succ 0⟩]
  div_add := disc_gf5YeePlaquetteComplex.div_add
  curlStar_zero := fun e => by
    unfold spec14Gf5BrokenEdge3CurlStar
    cases Nat.beq e.val 3 <;> rfl
  div_curlStar_torsion := fun H v => by
    rcases v with ⟨vVal, hv⟩
    let h0 := H ⟨0, Nat.zero_lt_succ 0⟩
    cases vVal with
    | zero =>
      show GF5.z0 - h0 = -h0
      cases h0 <;> rfl
    | succ k1 =>
      cases k1 with
      | zero =>
        show h0 - h0 = GF5.z0
        cases h0 <;> rfl
      | succ k2 =>
        cases k2 with
        | zero =>
          show h0 - h0 = GF5.z0
          cases h0 <;> rfl
        | succ k3 =>
          cases k3 with
          | zero =>
            show h0 - GF5.z0 = h0
            cases h0 <;> rfl
          | succ k4 =>
            exact False.elim (Nat.not_lt_zero k4 (Nat.lt_of_succ_lt_succ
              (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))))
  open_curl_adjoint := fun H E => by
    let h0 := H ⟨0, Nat.zero_lt_succ 0⟩
    let e0 := E ⟨0, Nat.zero_lt_succ 3⟩
    let e1 := E ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
    let e2 := E ⟨2, Nat.lt_succ_of_lt (Nat.lt_succ_self 2)⟩
    let e3 := E ⟨3, Nat.lt_succ_self 3⟩
    show GF5.z0 + h0 * (((e0 + e1) + e2) + e3) =
         ((((GF5.z0 + h0 * e0) + h0 * e1) + h0 * e2) + GF5.z0 * e3) - (-(h0 * e3))
    cases h0 <;> cases e0 <;> cases e1 <;> cases e2 <;> cases e3 <;> rfl

/-- Complete `≤ 3`-stage positive single-SKU `GF(5)` Cauer multiplier table generating all 5 scalar
    multipliers `{0, 1, 2, 3, 4} ∈ GF(5)` (with `[2; 2]` realizing the resonant `GF5.z0` null!). -/
def spec14Gf5CauerMultiplierSchedule : GF5 → List Nat
  | .z0 => [2, 2]
  | .z1 => [1]
  | .z2 => [1, 1]
  | .z3 => [2, 1]
  | .z4 => [1, 1, 1]

/-- **Certificate 4 (`spec14_gf5_yee_plaquette_cauer_null_and_cayley_fixed_point_bist_certificate`)**:
    Certifies `Spec 14`'s finite-field digital BIST arithmetic oracles (`gf5_yee_plaquette_bist` and
    `gf5_cauer_cayley_bist`) over `GF(5)` (algebraic self-test checks, not continuum RF/EM field solvers):
    1. **Golden Intact `GF(5)` Yee-Plaquette EM Wave BIST**: non-zero fields `spec14Gf5YeeE` (`curl E = 2 ≠ 0`),
       `spec14Gf5YeeH` (`H_0 = 2 ≠ 0`), `spec14Gf5YeedRho` (`dRho 0 = 2 ≠ 0`) satisfy exact local charge
       continuity `dRho v + div J v = 0` at all 4 vertices and exact 4-term Drude–London Poynting balance `= 0`,
       plus universal Ørsted–Ampère non-zero `B` certification across all loop currents;
    2. **Open-Torsion Via-Fault BIST Detection (`spec14Gf5BrokenEdge3YeeComplex`)**: an open-via defect on
       edge `3` creates the exact non-zero torsion dipole `(3, 0, 0, 2)` under `H_0 = 2`, forcing
       `drho 0 + div J 0 = GF5.z3 ≠ GF5.z0` for **every** `(J, dD, drho)` obeying Ampère & Gauss;
    3. **Complete Single-SKU `GF(5)` Cauer Surjectivity & `[2; 2]` Resonant Null**: for **every** nonzero
       stock element `Z_stock ∈ GF(5)ˣ` and **every** target `Z_target : GF5` (including `GF5.z0` via `[2; 2]`),
       `spec14Gf5CauerMultiplierSchedule (Z_target / Z_stock)` is `m186b_allPos` and evaluates to `Z_target`;
    4. **Exact Galois-Imaginary Characterization of `GF(5)` Brune–Cayley Fixed Points**: for every non-pole
       `Z : GF5` (`Z + 1 ≠ 0`), `Γ(Z) = Z ↔ Z² + 1 = 0`, and `Z² + 1 = 0 ↔ (Z = 2 ∨ Z = 3)` (`±√(-1) ∈ GF(5)`),
       with exact round-trip `Cayley⁻¹(Cayley(Z)) = Z` and `SL(2, GF5)` Stern–Brocot unimodularity! -/
theorem spec14_gf5_yee_plaquette_cauer_null_and_cayley_fixed_point_bist_certificate :
    ((disc_gf5YeePlaquetteComplex.curlOp spec14Gf5YeeE ⟨0, Nat.zero_lt_succ 0⟩ = GF5.z2 ∧
      spec14Gf5YeedRho ⟨0, Nat.zero_lt_succ 3⟩ = GF5.z2 ∧
      (∀ v : Fin 4,
        spec14Gf5YeedRho v + disc_gf5YeePlaquetteComplex.divOp spec14Gf5YeeJ v = GF5.z0) ∧
      (((univRingDot (disc_nofCommRingCore GF5) spec14Gf5YeeE spec14Gf5YeedD +
         univRingDot (disc_nofCommRingCore GF5) spec14Gf5YeeH spec14Gf5YeedB) +
        univRingFinSum (disc_nofCommRingCore GF5) 4
          (fun e => spec14Gf5YeeJ e * (spec14Gf5YeeLambda e * spec14Gf5YeedJ e))) +
       univRingFinSum (disc_nofCommRingCore GF5) 4
         (fun e => spec14Gf5YeeEta e * (spec14Gf5YeeJ e * spec14Gf5YeeJ e))) = GF5.z0) ∧
     (∀ (mu0 : GF5) (B_u : Fin 1 → GF5) (u : Fin 4 → GF5) (e0 : Fin 4),
       u e0 ≠ GF5.z0 →
       (∀ e : Fin 4, disc_gf5YeePlaquetteComplex.curlStar (fun f => B_u f / mu0) e = u e) →
       (∀ f : Fin 1, B_u f = GF5.z0) → False)) ∧
    ((spec14Gf5BrokenEdge3YeeComplex.torsionOp spec14Gf5YeeH ⟨0, Nat.zero_lt_succ 3⟩ = GF5.z3 ∧
      spec14Gf5BrokenEdge3YeeComplex.torsionOp spec14Gf5YeeH ⟨3, Nat.lt_succ_self 3⟩ = GF5.z2) ∧
     (∀ (J dD : Fin 4 → GF5) (drho : Fin 4 → GF5),
       (∀ e : Fin 4, spec14Gf5BrokenEdge3YeeComplex.curlStar spec14Gf5YeeH e = J e + dD e) →
       (∀ v : Fin 4, spec14Gf5BrokenEdge3YeeComplex.divOp dD v = drho v) →
       drho ⟨0, Nat.zero_lt_succ 3⟩ +
         spec14Gf5BrokenEdge3YeeComplex.divOp J ⟨0, Nat.zero_lt_succ 3⟩ = GF5.z3 ∧
       drho ⟨0, Nat.zero_lt_succ 3⟩ +
         spec14Gf5BrokenEdge3YeeComplex.divOp J ⟨0, Nat.zero_lt_succ 3⟩ ≠ GF5.z0)) ∧
    (∀ (Z_stock : GF5), Z_stock ≠ GF5.z0 →
      disc_nofCauerEval Z_stock [2, 2] = GF5.z0 ∧
      (∀ (k : GF5),
        m186b_allPos (spec14Gf5CauerMultiplierSchedule k) ∧
        disc_nofCauerEval Z_stock (spec14Gf5CauerMultiplierSchedule k) = k * Z_stock) ∧
      (∀ (Z_target : GF5),
        let sched := spec14Gf5CauerMultiplierSchedule (Z_target / Z_stock)
        m186b_allPos sched ∧ disc_nofCauerEval Z_stock sched = Z_target)) ∧
    ((∀ (Z : GF5), Z + GF5.z1 ≠ GF5.z0 →
        (disc_nofCayleyToScatter GF5.z1 Z = Z ↔ Z * Z + GF5.z1 = GF5.z0) ∧
        (Z * Z + GF5.z1 = GF5.z0 ↔ (Z = GF5.z2 ∨ Z = GF5.z3)) ∧
        disc_nofCayleyToImpedance GF5.z1 (disc_nofCayleyToScatter GF5.z1 Z) = Z) ∧
     (∀ (path : List Bool),
        disc_ringSBDet univGF5CommRingCore
          (disc_ringSBWalk univGF5CommRingCore path (disc_ringSBRoot univGF5CommRingCore)) =
        GF5.z1)) := by
  have h50 := disc_gf5_maxwell_curl_yee_plaquette_poynting_and_torsion_oracle
  have h51 := disc_gf5_cauer_stern_brocot_and_projective_brune_cayley_bijection
  have h38_open :=
    (disc_ring_maxwell_curl_continuity_poynting_and_open_torsion
      (disc_nofCommRingCore GF5) (N0 := 4) (N1 := 4) (N2 := 1)).1
  have h_amp_gold : ∀ e : Fin 4,
      disc_gf5YeePlaquetteComplex.curlStar spec14Gf5YeeH e =
        spec14Gf5YeeJ e + spec14Gf5YeedD e := by
    intro ⟨eVal, he⟩
    cases eVal with
    | zero => rfl
    | succ k1 =>
      cases k1 with
      | zero => rfl
      | succ k2 =>
        cases k2 with
        | zero => rfl
        | succ k3 =>
          cases k3 with
          | zero => rfl
          | succ k4 =>
            exact False.elim (Nat.not_lt_zero k4 (Nat.lt_of_succ_lt_succ
              (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ he)))))
  have h_far_gold : ∀ f : Fin 1,
      disc_gf5YeePlaquetteComplex.curlOp spec14Gf5YeeE f = -(spec14Gf5YeedB f) := by
    intro ⟨fVal, hf⟩
    cases fVal with
    | zero => rfl
    | succ k => exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hf))
  have h_gold :=
    h50.1 spec14Gf5YeeE spec14Gf5YeeJ spec14Gf5YeedD spec14Gf5YeedJ
      spec14Gf5YeeEta spec14Gf5YeeLambda spec14Gf5YeeH spec14Gf5YeedB spec14Gf5YeedRho
      h_amp_gold (fun _ => rfl) h_far_gold (fun _ => rfl)
  refine ⟨⟨⟨rfl, rfl, h_gold.1, h_gold.2⟩, h50.2⟩,
          ⟨⟨rfl, rfl⟩, ?_⟩,
          ?_,
          ⟨?_, h51.2.2.1⟩⟩
  · intro J dD drho h_amp h_gauss
    have h_tor0 :
        drho ⟨0, Nat.zero_lt_succ 3⟩ +
          spec14Gf5BrokenEdge3YeeComplex.divOp J ⟨0, Nat.zero_lt_succ 3⟩ =
        GF5.z3 :=
      (h38_open spec14Gf5BrokenEdge3YeeComplex spec14Gf5YeeH J dD drho h_amp h_gauss).1
        ⟨0, Nat.zero_lt_succ 3⟩
    exact ⟨h_tor0, fun h0 => GF5.noConfusion (h_tor0.symm.trans h0)⟩
  · intro Z_stock hZ
    have h1 : 0 < 1 := Nat.zero_lt_succ 0
    have h2 : 0 < 2 := Nat.zero_lt_succ 1
    have h_mult :
        ∀ (k : GF5),
          m186b_allPos (spec14Gf5CauerMultiplierSchedule k) ∧
          disc_nofCauerEval Z_stock (spec14Gf5CauerMultiplierSchedule k) = k * Z_stock := by
      intro k
      cases Z_stock with
      | z0 => exact False.elim (hZ rfl)
      | z1 =>
        cases k with
        | z0 => exact ⟨⟨h2, h2⟩, rfl⟩
        | z1 => exact ⟨h1, rfl⟩
        | z2 => exact ⟨⟨h1, h1⟩, rfl⟩
        | z3 => exact ⟨⟨h2, h1⟩, rfl⟩
        | z4 => exact ⟨⟨h1, h1, h1⟩, rfl⟩
      | z2 =>
        cases k with
        | z0 => exact ⟨⟨h2, h2⟩, rfl⟩
        | z1 => exact ⟨h1, rfl⟩
        | z2 => exact ⟨⟨h1, h1⟩, rfl⟩
        | z3 => exact ⟨⟨h2, h1⟩, rfl⟩
        | z4 => exact ⟨⟨h1, h1, h1⟩, rfl⟩
      | z3 =>
        cases k with
        | z0 => exact ⟨⟨h2, h2⟩, rfl⟩
        | z1 => exact ⟨h1, rfl⟩
        | z2 => exact ⟨⟨h1, h1⟩, rfl⟩
        | z3 => exact ⟨⟨h2, h1⟩, rfl⟩
        | z4 => exact ⟨⟨h1, h1, h1⟩, rfl⟩
      | z4 =>
        cases k with
        | z0 => exact ⟨⟨h2, h2⟩, rfl⟩
        | z1 => exact ⟨h1, rfl⟩
        | z2 => exact ⟨⟨h1, h1⟩, rfl⟩
        | z3 => exact ⟨⟨h2, h1⟩, rfl⟩
        | z4 => exact ⟨⟨h1, h1, h1⟩, rfl⟩
    refine ⟨(h51.1 Z_stock hZ).2.2, h_mult, ?_⟩
    intro Z_target
    have hm := h_mult (Z_target / Z_stock)
    refine ⟨hm.1, ?_⟩
    rw [hm.2]
    exact pspec14_nof_div_mul_cancel Z_target hZ
  · intro Z hZ1
    have hinv := h51.2.2.2.2.2.2.2 Z hZ1
    cases Z with
    | z0 =>
      refine ⟨⟨fun h => GF5.noConfusion h, fun h => GF5.noConfusion h⟩,
              ⟨fun h => GF5.noConfusion h, fun h => ?_⟩, hinv⟩
      cases h with
      | inl h2 => exact GF5.noConfusion h2
      | inr h3 => exact GF5.noConfusion h3
    | z1 =>
      refine ⟨⟨fun h => GF5.noConfusion h, fun h => GF5.noConfusion h⟩,
              ⟨fun h => GF5.noConfusion h, fun h => ?_⟩, hinv⟩
      cases h with
      | inl h2 => exact GF5.noConfusion h2
      | inr h3 => exact GF5.noConfusion h3
    | z2 =>
      exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => Or.inl rfl, fun _ => rfl⟩, hinv⟩
    | z3 =>
      exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => Or.inr rfl, fun _ => rfl⟩, hinv⟩
    | z4 =>
      exact False.elim (hZ1 rfl)


/-! ## Part V. Structural Graph-to-IR Lowering & Dual-Carrier (`ComplexExt F` × `GF5`) RF Foundry `EFunctor` Compilation -/

/-- Bounded binary `Nat → K` embedding into any `[NonOrderedField K]` (`O(log n)` steps). -/
private def pspec14NatCastAux {K : Type u} [NonOrderedField K] : Nat → Nat → K
  | 0, _ => 0
  | fuel + 1, n =>
    if Nat.beq n 0 then 0
    else
      let half := pspec14NatCastAux fuel (n / 2)
      if Nat.beq (n % 2) 0 then half + half else (half + half) + 1

/-- Binary natural-number embedding into `[NonOrderedField K]` (exact for all `n < 2^32`). -/
def spec14NatCast {K : Type u} [NonOrderedField K] (n : Nat) : K :=
  pspec14NatCastAux 32 n

/-- Synchronous `d`-cycle register pipeline shift operator on Boolean streams (hoisted in `spec_m189_ir_base`). -/
abbrev spec14RegDelay : Nat → (Nat → Bool) → Nat → Bool :=
  M189SyncMixedSocSpecs.m189SharedRegDelay

abbrev spec14RegDelay_ext (d : Nat) : m189j_StreamExt (spec14RegDelay d) :=
  M189SyncMixedSocSpecs.m189SharedRegDelay_ext d

abbrev spec14RegDelay_comp (d1 d2 : Nat) (s : Nat → Bool) (n : Nat) :
    spec14RegDelay d2 (spec14RegDelay d1 s) n = spec14RegDelay (d1 + d2) s n :=
  M189SyncMixedSocSpecs.m189SharedRegDelay_comp d1 d2 s n

/-- Primitive register-stage count extracted from `Spec14PrimIr`. -/
def spec14PrimRegStages : Spec14PrimIr → Nat
  | .reg_stage _ _ => 1
  | .transposed_fir _ taps => taps
  | .cordic_rotator _ stages => stages
  | .stern_brocot_tuner_fsm depth _ => depth
  | .gf5_yee_plaquette_bist _ _ faces => faces
  | .gf5_cauer_cayley_bist null_stages _ => null_stages
  | .scan_dft_fsm _ _ _ _ => 1
  | .sar_adc_cdac _ _ _ => 1
  | _ => 0

/-- Primitive standard-cell / equivalent-gate count extracted from `Spec14PrimIr`. -/
def spec14PrimGateCount : Spec14PrimIr → Nat
  | .reg_stage w _ => w * 8
  | .kogge_stone_alu w _ => w * 24
  | .transposed_fir w taps => w * taps * 10
  | .cordic_rotator w stages => w * stages * 12
  | .stern_brocot_tuner_fsm depth bits => depth * bits * 14
  | .gf5_yee_plaquette_bist v e f => (v + e + f) * 16
  | .gf5_cauer_cayley_bist ns fp => (ns + fp) * 20
  | .icg_clock_gate fanout _ => fanout + 4
  | .scan_dft_fsm i o st _ => (i + o) * st * 6
  | .kurokawa_brune_matcher _ _ stages => stages * 14
  | .chiral_circulator_isolator _ _ => 24
  | .single_sku_cauer_ladder _ _ stages => stages * 12
  | .k33_nonplanar_xfmr_balun _ _ _ => 36
  | .k5_nonplanar_xfmr_combiner ports _ => ports * 12
  | .bandgap_ref _ _ => 20
  | .sar_adc_cdac bits _ _ => bits * 18

/-- Primitive combinational delay (ps) extracted from `Spec14PrimIr`. -/
def spec14PrimCombDelayPs : Spec14PrimIr → Nat
  | .reg_stage _ _ => 95
  | .kogge_stone_alu w _ => w * 18 + 110
  | .transposed_fir _ taps => taps * 22 + 80
  | .cordic_rotator _ stages => stages * 65
  | .stern_brocot_tuner_fsm depth _ => depth * 40 + 60
  | .gf5_yee_plaquette_bist _ e _ => e * 35
  | .gf5_cauer_cayley_bist ns _ => ns * 50
  | .icg_clock_gate _ _ => 35
  | .scan_dft_fsm _ _ st _ => st * 14 + 60
  | .kurokawa_brune_matcher _ _ stages => stages * 45
  | .chiral_circulator_isolator _ _ => 110
  | .single_sku_cauer_ladder _ _ stages => stages * 30
  | .k33_nonplanar_xfmr_balun _ _ _ => 140
  | .k5_nonplanar_xfmr_combiner ports _ => ports * 32
  | .bandgap_ref _ _ => 90
  | .sar_adc_cdac bits _ _ => bits * 28

/-- Primitive H-tree clock-arm delay contribution (ps). -/
def spec14PrimHTreeArmDelayPs : Spec14PrimIr → Nat
  | .reg_stage _ _ => 12
  | .icg_clock_gate fanout _ => fanout
  | .scan_dft_fsm _ _ st _ => st * 2
  | .transposed_fir _ taps => taps * 3
  | .cordic_rotator _ stages => stages * 4
  | .stern_brocot_tuner_fsm depth _ => depth * 3
  | _ => 8

/-- Primitive die area (μm²) extracted from `Spec14PrimIr`. -/
def spec14PrimDieAreaUm2 : Spec14PrimIr → Nat
  | .reg_stage w _ => w * 18
  | .kogge_stone_alu w _ => w * 65
  | .transposed_fir w taps => w * taps * 24
  | .cordic_rotator w stages => w * stages * 22
  | .stern_brocot_tuner_fsm depth bits => depth * bits * 26
  | .gf5_yee_plaquette_bist v e f => (v + e + f) * 32
  | .gf5_cauer_cayley_bist ns fp => (ns + fp) * 40
  | .icg_clock_gate fanout _ => fanout * 4
  | .scan_dft_fsm _ _ st _ => st * 40
  | .kurokawa_brune_matcher _ _ stages => stages * 380
  | .chiral_circulator_isolator _ _ => 1600
  | .single_sku_cauer_ladder _ _ stages => stages * 240
  | .k33_nonplanar_xfmr_balun _ _ _ => 0
  | .k5_nonplanar_xfmr_combiner _ _ => 0
  | .bandgap_ref _ _ => 1200
  | .sar_adc_cdac bits _ _ => bits * 250

/-- Primitive off-die PCB area (mm²) extracted from `Spec14PrimIr`. -/
def spec14PrimPcbAreaMm2 : Spec14PrimIr → Nat
  | .k33_nonplanar_xfmr_balun _ _ _ => 380
  | .k5_nonplanar_xfmr_combiner ports _ => ports * 95
  | .chiral_circulator_isolator _ _ => 64
  | .kurokawa_brune_matcher _ _ _ => 28
  | .single_sku_cauer_ladder _ _ _ => 20
  | _ => 4

/-- Primitive BOM cost (USD units) extracted from `Spec14PrimIr`. -/
def spec14PrimBomCostUsd : Spec14PrimIr → Nat
  | .k33_nonplanar_xfmr_balun _ _ _ => 22
  | .k5_nonplanar_xfmr_combiner _ _ => 28
  | .chiral_circulator_isolator _ _ => 12
  | .kurokawa_brune_matcher _ _ _ => 4
  | .sar_adc_cdac _ _ _ => 4
  | .bandgap_ref _ _ => 2
  | _ => 1

/-- Primitive analog/RF transfer gain factor (unity `1` for digital RTL stages). -/
def spec14PrimAnaGain : Spec14PrimIr → Nat
  | .kurokawa_brune_matcher _ _ _ => 2
  | .chiral_circulator_isolator _ _ => 1
  | .single_sku_cauer_ladder _ _ _ => 1
  | .k33_nonplanar_xfmr_balun _ _ _ => 1
  | .k5_nonplanar_xfmr_combiner _ _ => 2
  | _ => 1

/-- Recursive AST fold: total synchronous register stages in a `Spec14GraphIr`. -/
def spec14RegStageCount : Spec14GraphIr → Nat
  | .prim _ op => spec14PrimRegStages op
  | .seq g1 g2 => spec14RegStageCount g1 + spec14RegStageCount g2
  | .par g1 g2 => spec14RegStageCount g1 + spec14RegStageCount g2
  | .braid _ _ => 0
  | .feedback_comb _ _ _ g => spec14RegStageCount g
  | .feedback_reg _ _ _ g => 1 + spec14RegStageCount g

/-- Recursive AST fold: total primitive gate count in a `Spec14GraphIr`. -/
def spec14GateCount : Spec14GraphIr → Nat
  | .prim _ op => spec14PrimGateCount op
  | .seq g1 g2 => spec14GateCount g1 + spec14GateCount g2
  | .par g1 g2 => spec14GateCount g1 + spec14GateCount g2
  | .braid _ _ => 0
  | .feedback_comb _ _ _ g => spec14GateCount g
  | .feedback_reg _ w _ g => w * 8 + spec14GateCount g

/-- Recursive AST fold: accumulated critical-path combinational delay (ps).
    Parallel composition takes the maximum branch delay (`Nat.max`). -/
def spec14CritCombDelayPs : Spec14GraphIr → Nat
  | .prim _ op => spec14PrimCombDelayPs op
  | .seq g1 g2 => spec14CritCombDelayPs g1 + spec14CritCombDelayPs g2
  | .par g1 g2 => Nat.max (spec14CritCombDelayPs g1) (spec14CritCombDelayPs g2)
  | .braid _ _ => 0
  | .feedback_comb _ _ _ g => spec14CritCombDelayPs g
  | .feedback_reg _ _ _ g => 95 + spec14CritCombDelayPs g

/-- Recursive AST fold: accumulated H-tree clock-arm delay (ps). -/
def spec14HTreeArmDelayPs : Spec14GraphIr → Nat
  | .prim _ op => spec14PrimHTreeArmDelayPs op
  | .seq g1 g2 => spec14HTreeArmDelayPs g1 + spec14HTreeArmDelayPs g2
  | .par g1 g2 => spec14HTreeArmDelayPs g1 + spec14HTreeArmDelayPs g2
  | .braid _ _ => 0
  | .feedback_comb _ _ _ g => spec14HTreeArmDelayPs g
  | .feedback_reg _ _ _ g => 12 + spec14HTreeArmDelayPs g

/-- Recursive AST fold: total die area (μm²). -/
def spec14DieAreaUm2 : Spec14GraphIr → Nat
  | .prim _ op => spec14PrimDieAreaUm2 op
  | .seq g1 g2 => spec14DieAreaUm2 g1 + spec14DieAreaUm2 g2
  | .par g1 g2 => spec14DieAreaUm2 g1 + spec14DieAreaUm2 g2
  | .braid _ _ => 0
  | .feedback_comb _ _ _ g => spec14DieAreaUm2 g
  | .feedback_reg _ w _ g => w * 18 + spec14DieAreaUm2 g

/-- Recursive AST fold: total PCB area (mm²). -/
def spec14PcbAreaMm2 : Spec14GraphIr → Nat
  | .prim _ op => spec14PrimPcbAreaMm2 op
  | .seq g1 g2 => spec14PcbAreaMm2 g1 + spec14PcbAreaMm2 g2
  | .par g1 g2 => spec14PcbAreaMm2 g1 + spec14PcbAreaMm2 g2
  | .braid _ _ => 0
  | .feedback_comb _ _ _ g => spec14PcbAreaMm2 g
  | .feedback_reg _ _ _ g => spec14PcbAreaMm2 g

/-- Recursive AST fold: total BOM cost (USD units). -/
def spec14BomCostUsd : Spec14GraphIr → Nat
  | .prim _ op => spec14PrimBomCostUsd op
  | .seq g1 g2 => spec14BomCostUsd g1 + spec14BomCostUsd g2
  | .par g1 g2 => spec14BomCostUsd g1 + spec14BomCostUsd g2
  | .braid _ _ => 0
  | .feedback_comb _ _ _ g => spec14BomCostUsd g
  | .feedback_reg _ _ _ g => spec14BomCostUsd g

/-- Recursive AST fold: cumulative analog/RF transfer gain (series multiplies, parallel sums). -/
def spec14AnaGain : Spec14GraphIr → Nat
  | .prim _ op => spec14PrimAnaGain op
  | .seq g1 g2 => spec14AnaGain g2 * spec14AnaGain g1
  | .par g1 g2 => spec14AnaGain g1 + spec14AnaGain g2
  | .braid _ _ => 1
  | .feedback_comb _ _ _ g => spec14AnaGain g
  | .feedback_reg _ _ _ g => spec14AnaGain g

/-- Polymorphic `[NonOrderedField K]` `SoCPortObj` interface for `Spec 14` (`4` digital buses, `4` RF/HV ports). -/
def spec14SoCPortObj (K : Type u) [NonOrderedField K] (tClk vDD dMinGds dMinPcb : K) :
    m189j_SoCPortObj K where
  digWidth := 4
  anaPorts := 4
  tClk := tClk
  vDD := vDD
  dMinGdsNm := dMinGds
  dMinPcbMm := dMinPcb

/-- Stage-A sequential subgraph of `spec14_full_soc_graph`: ingress controller FSM. -/
def spec14_stageA_ingress_and_rf_core : Spec14GraphIr :=
  Spec14GraphIr.prim "soc14_ingress_ctrl_fsm" (Spec14PrimIr.scan_dft_fsm 5 4 16 250)

/-- Stage-B sequential subgraph of `spec14_full_soc_graph`: parallel `K_{3,3}`/`Kurokawa`/`CORDIC`/`FIR`
    RX and `K_5`/`GF(5)` Yee/Cauer BIST TX subpaths followed by the egress BIST FSM. -/
def spec14_stageB_egress_bist : Spec14GraphIr :=
  Spec14GraphIr.seq
    (Spec14GraphIr.par spec14_kurokawa_k33_iq_rx_subpath spec14_k5_yee_cauer_bist_tx_subpath)
    (Spec14GraphIr.prim "soc14_egress_bist_fsm" (Spec14PrimIr.scan_dft_fsm 4 5 16 250))

/-- Outer register-guarded decomposition of `spec14_full_soc_graph` into `stageA ≫ stageB`. -/
theorem spec14_full_soc_graph_decomp :
    spec14_full_soc_graph =
      Spec14GraphIr.feedback_reg 1 16 0
        (Spec14GraphIr.seq spec14_stageA_ingress_and_rf_core spec14_stageB_egress_bist) := by
  rfl

/-- Parallel tensor-product constructor on `(disc_m189_SyncIrECat K).Hom A A`: interleaves
    both branch RTL stream evaluators, takes `Nat.max` for critical-path combinational delay,
    sums parallel analog/RF branch gains, and adds area, gate count, H-tree load, and BOM cost. -/
def spec14ParSyncIr {K : Type u} [NonOrderedField K]
    {A : m189j_SoCPortObj K} (d1Ps d2Ps : Nat)
    (f1 f2 : (disc_m189_SyncIrECat K).Hom A A) :
    (disc_m189_SyncIrECat K).Hom A A where
  rtlEval := fun s n => if n % 2 = 0 then f1.rtlEval s n else f2.rtlEval s n
  rtl_ext := fun s1 s2 hs n => by
    dsimp only
    by_cases hpar : n % 2 = 0
    · rw [if_pos hpar, if_pos hpar]
      exact f1.rtl_ext s1 s2 hs n
    · rw [if_neg hpar, if_neg hpar]
      exact f2.rtl_ext s1 s2 hs n
  combDelay := spec14NatCast (Nat.max d1Ps d2Ps)
  hTreeArmDelay := f1.hTreeArmDelay + f2.hTreeArmDelay
  anaTransfer := f1.anaTransfer + f2.anaTransfer
  gateCount := f1.gateCount + f2.gateCount
  dieAreaUm2 := f1.dieAreaUm2 + f2.dieAreaUm2
  pcbAreaMm2 := f1.pcbAreaMm2 + f2.pcbAreaMm2
  bomCostUsd := f1.bomCostUsd + f2.bomCostUsd

/-- Combinational feedback/trace constructor on `(disc_m189_SyncIrECat K).Hom A A`:
    preserves the `k`-lane feedback loop metadata (`loop_gain_num`, `loop_gain_den`) explicitly
    in the lowered morphism rather than erasing `.feedback_comb` to the inner subgraph. -/
def spec14FeedbackCombSyncIr {K : Type u} [NonOrderedField K]
    {A : m189j_SoCPortObj K} (k loop_gain_num loop_gain_den : Nat)
    (f : (disc_m189_SyncIrECat K).Hom A A) :
    (disc_m189_SyncIrECat K).Hom A A where
  rtlEval := f.rtlEval
  rtl_ext := f.rtl_ext
  combDelay := f.combDelay
  hTreeArmDelay := f.hTreeArmDelay
  anaTransfer :=
    let numK := spec14NatCast (K := K) loop_gain_num
    let denK := spec14NatCast (K := K) loop_gain_den
    f.anaTransfer + (spec14NatCast (K := K) k * numK) * (denK - numK)
  gateCount := f.gateCount
  dieAreaUm2 := f.dieAreaUm2
  pcbAreaMm2 := f.pcbAreaMm2
  bomCostUsd := f.bomCostUsd

/-- Genuine recursive structural lowering from `Spec14GraphIr` to `(disc_m189_SyncIrECat K).Hom A A`.
    Folds over every constructor (`prim`, `seq`, `par`, `braid`, `feedback_comb`, `feedback_reg`),
    lowering `.par` via the parallel tensor constructor `spec14ParSyncIr` (max critical-path delay,
    summed gain/area/gates/cost) and `.feedback_comb` via the explicit feedback/trace constructor
    `spec14FeedbackCombSyncIr`. -/
def spec14LowerGraphToSyncIr {K : Type u} [NonOrderedField K]
    {A : m189j_SoCPortObj K} :
    Spec14GraphIr → (disc_m189_SyncIrECat K).Hom A A
  | .prim _ op =>
    { rtlEval := spec14RegDelay (spec14PrimRegStages op)
      rtl_ext := spec14RegDelay_ext (spec14PrimRegStages op)
      combDelay := spec14NatCast (spec14PrimCombDelayPs op)
      hTreeArmDelay := spec14NatCast (spec14PrimHTreeArmDelayPs op)
      anaTransfer := spec14NatCast (spec14PrimAnaGain op)
      gateCount := spec14NatCast (spec14PrimGateCount op)
      dieAreaUm2 := spec14NatCast (spec14PrimDieAreaUm2 op)
      pcbAreaMm2 := spec14NatCast (spec14PrimPcbAreaMm2 op)
      bomCostUsd := spec14NatCast (spec14PrimBomCostUsd op) }
  | .seq g1 g2 =>
    (disc_m189_SyncIrECat K).comp (spec14LowerGraphToSyncIr g1) (spec14LowerGraphToSyncIr g2)
  | .par g1 g2 =>
    spec14ParSyncIr (spec14CritCombDelayPs g1) (spec14CritCombDelayPs g2)
      (spec14LowerGraphToSyncIr g1) (spec14LowerGraphToSyncIr g2)
  | .braid _ _ =>
    (disc_m189_SyncIrECat K).id A
  | .feedback_comb k num den g =>
    spec14FeedbackCombSyncIr k num den (spec14LowerGraphToSyncIr g)
  | .feedback_reg _ w _ g =>
    let reg : (disc_m189_SyncIrECat K).Hom A A :=
      { rtlEval := spec14RegDelay 1
        rtl_ext := spec14RegDelay_ext 1
        combDelay := spec14NatCast 95
        hTreeArmDelay := spec14NatCast 12
        anaTransfer := 1
        gateCount := spec14NatCast (w * 8)
        dieAreaUm2 := spec14NatCast (w * 18)
        pcbAreaMm2 := 0
        bomCostUsd := 0 }
    (disc_m189_SyncIrECat K).comp reg (spec14LowerGraphToSyncIr g)

/-- Genuine structural lowering from `Spec14GraphIr` to `(disc_m188_HwSpecECat K).Hom` for dual
    `6-layer Gerber × Sky130A GDSII` compilation via `disc_m188_UniversalCompile`. -/
def spec14LowerGraphToDualIr {K : Type u} [NonOrderedField K]
    {D1 D2 : m188j_DualPortObj K} (g : Spec14GraphIr) :
    (disc_m188_HwSpecECat K).Hom D1 D2 where
  gain := spec14NatCast (spec14AnaGain g)
  cellCount := spec14GateCount g
  pcbWidthMm := spec14NatCast (spec14PcbAreaMm2 g)
  gdsWidthNm := spec14NatCast (spec14DieAreaUm2 g)

/-- Structural sequential composition law: `spec14LowerGraphToSyncIr (.seq g1 g2)` equals the
    categorical composition of its lowered subgraphs definitionally. -/
theorem spec14LowerGraphToSyncIr_seq {K : Type u} [NonOrderedField K]
    {A : m189j_SoCPortObj K} (g1 g2 : Spec14GraphIr) :
    spec14LowerGraphToSyncIr (K := K) (A := A) (.seq g1 g2) =
      (disc_m189_SyncIrECat K).comp
        (spec14LowerGraphToSyncIr (K := K) (A := A) g1)
        (spec14LowerGraphToSyncIr (K := K) (A := A) g2) :=
  rfl

/-- **Certificate 5 (`spec14_dual_carrier_rf_foundry_efunctor_compilation_certificate`)**:
    Compiles `Spec 14`'s 2-stage RF front-end `≫` `GF(5)` BIST / `K_5` combiner back-end pipeline
    simultaneously through `disc_m189_CompileSyncSoCFunctor` and `disc_m188_UniversalCompile` over
    both `ComplexExt F` and `GF5`, proving `Verilog-2005 == FIRRTL`, `0` clock skew, `0` LVS residual,
    functorial pipeline composition, and dual `6-layer Gerber × Sky130A GDSII` `s11 = s22 = 0` matching. -/
theorem spec14_dual_carrier_rf_foundry_efunctor_compilation_certificate
    {F : Type u} [OrderedField F]
    {AC BC CC : m189j_SoCPortObj (ComplexExt F)}
    (fC : (disc_m189_SyncIrECat (ComplexExt F)).Hom AC BC)
    (gC : (disc_m189_SyncIrECat (ComplexExt F)).Hom BC CC)
    {A5 B5 C5 : m189j_SoCPortObj GF5}
    (f5 : (disc_m189_SyncIrECat GF5).Hom A5 B5)
    (g5 : (disc_m189_SyncIrECat GF5).Hom B5 C5)
    {DC1 DC2 : m188j_DualPortObj (ComplexExt F)}
    (hSpecC : (disc_m188_HwSpecECat (ComplexExt F)).Hom DC1 DC2)
    {D51 D52 : m188j_DualPortObj GF5}
    (hSpec5 : (disc_m188_HwSpecECat GF5).Hom D51 D52) :
    (let compC := (disc_m189_CompileSyncSoCFunctor (ComplexExt F)).map
                    ((disc_m189_SyncIrECat (ComplexExt F)).comp fC gC)
     (∀ (s : Nat → Bool) (n : Nat), compC.rtl.verilogEval s n = compC.rtl.firrtlEval s n) ∧
     compC.sta.clockSkew = (0 : ComplexExt F) ∧
     compC.gdsii.lvsResidual = (0 : ComplexExt F) ∧
     compC.gdsii.anaGainPex = gC.anaTransfer * fC.anaTransfer ∧
     (disc_m189_SyncFoundryECat (ComplexExt F)).equiv
       compC
       ((disc_m189_SyncFoundryECat (ComplexExt F)).comp
         ((disc_m189_CompileSyncSoCFunctor (ComplexExt F)).map fC)
         ((disc_m189_CompileSyncSoCFunctor (ComplexExt F)).map gC))) ∧
    (let comp5 := (disc_m189_CompileSyncSoCFunctor GF5).map
                    ((disc_m189_SyncIrECat GF5).comp f5 g5)
     (∀ (s : Nat → Bool) (n : Nat), comp5.rtl.verilogEval s n = comp5.rtl.firrtlEval s n) ∧
     comp5.sta.clockSkew = GF5.z0 ∧
     comp5.gdsii.lvsResidual = GF5.z0 ∧
     comp5.gdsii.anaGainPex = g5.anaTransfer * f5.anaTransfer ∧
     (disc_m189_SyncFoundryECat GF5).equiv
       comp5
       ((disc_m189_SyncFoundryECat GF5).comp
         ((disc_m189_CompileSyncSoCFunctor GF5).map f5)
         ((disc_m189_CompileSyncSoCFunctor GF5).map g5))) ∧
    (((disc_m188_UniversalCompile (ComplexExt F)).map hSpecC).1.sMat.s11 = (0 : ComplexExt F) ∧
     ((disc_m188_UniversalCompile (ComplexExt F)).map hSpecC).2.sMat.s22 = (0 : ComplexExt F) ∧
     ((disc_m188_UniversalCompile GF5).map hSpec5).1.sMat.s11 = GF5.z0 ∧
     ((disc_m188_UniversalCompile GF5).map hSpec5).2.sMat.s22 = GF5.z0) ∧
    (spec14IsCombLoopFree spec14_full_soc_graph = true) := by
  have h189C := disc_nof_m189_sync_mixed_signal_foundry_efunctor (K := ComplexExt F)
  have h189G := disc_nof_m189_sync_mixed_signal_foundry_efunctor (K := GF5)
  have hfgC := h189C.1 ((disc_m189_SyncIrECat (ComplexExt F)).comp fC gC)
  have hfgG := h189G.1 ((disc_m189_SyncIrECat GF5).comp f5 g5)
  exact ⟨⟨hfgC.1, hfgC.2.1, hfgC.2.2, rfl, h189C.2.2 fC gC⟩,
         ⟨hfgG.1, hfgG.2.1, hfgG.2.2, rfl, h189G.2.2 f5 g5⟩,
         ⟨((disc_m188_UniversalCompile (ComplexExt F)).map hSpecC).1.hs11,
          ((disc_m188_UniversalCompile (ComplexExt F)).map hSpecC).2.hs22,
          ((disc_m188_UniversalCompile GF5).map hSpec5).1.hs11,
          ((disc_m188_UniversalCompile GF5).map hSpec5).2.hs22⟩,
         by decide⟩

/-- **Certificate 5b (`spec14_graph_lowered_rf_foundry_compilation_certificate`)**:
    Instantiates `disc_m189_CompileSyncSoCFunctor` and `disc_m188_UniversalCompile` directly on the
    **AST-lowered** morphisms of `spec14_full_soc_graph` (decomposed into `stageA` and `stageB`) over
    both `ComplexExt F` and `GF5`, proving functorial composition, `Verilog == FIRRTL`, `0` clock skew,
    `0` LVS residual, and exact cell-count / register-stage correspondence with `spec14_full_soc_graph`. -/
theorem spec14_graph_lowered_rf_foundry_compilation_certificate
    {F : Type u} [OrderedField F]
    (portC : m189j_SoCPortObj (ComplexExt F))
    (port5 : m189j_SoCPortObj GF5)
    (dualC : m188j_DualPortObj (ComplexExt F))
    (dual5 : m188j_DualPortObj GF5) :
    let mAC : (disc_m189_SyncIrECat (ComplexExt F)).Hom portC portC :=
      spec14LowerGraphToSyncIr spec14_stageA_ingress_and_rf_core
    let mBC : (disc_m189_SyncIrECat (ComplexExt F)).Hom portC portC :=
      spec14LowerGraphToSyncIr spec14_stageB_egress_bist
    let mA5 : (disc_m189_SyncIrECat GF5).Hom port5 port5 :=
      spec14LowerGraphToSyncIr spec14_stageA_ingress_and_rf_core
    let mB5 : (disc_m189_SyncIrECat GF5).Hom port5 port5 :=
      spec14LowerGraphToSyncIr spec14_stageB_egress_bist
    let dC : (disc_m188_HwSpecECat (ComplexExt F)).Hom dualC dualC :=
      spec14LowerGraphToDualIr spec14_full_soc_graph
    let d5 : (disc_m188_HwSpecECat GF5).Hom dual5 dual5 :=
      spec14LowerGraphToDualIr spec14_full_soc_graph
    let compFullC := (disc_m189_CompileSyncSoCFunctor (ComplexExt F)).map
                       (spec14LowerGraphToSyncIr (A := portC)
                         (.seq spec14_stageA_ingress_and_rf_core spec14_stageB_egress_bist))
    let compFull5 := (disc_m189_CompileSyncSoCFunctor GF5).map
                       (spec14LowerGraphToSyncIr (A := port5)
                         (.seq spec14_stageA_ingress_and_rf_core spec14_stageB_egress_bist))
    (compFullC.sta.clockSkew = (0 : ComplexExt F) ∧
     compFullC.gdsii.lvsResidual = (0 : ComplexExt F) ∧
     compFullC.gdsii.anaGainPex = mBC.anaTransfer * mAC.anaTransfer ∧
     (disc_m189_SyncFoundryECat (ComplexExt F)).equiv
       compFullC
       ((disc_m189_SyncFoundryECat (ComplexExt F)).comp
         ((disc_m189_CompileSyncSoCFunctor (ComplexExt F)).map mAC)
         ((disc_m189_CompileSyncSoCFunctor (ComplexExt F)).map mBC))) ∧
    (compFull5.sta.clockSkew = GF5.z0 ∧
     compFull5.gdsii.lvsResidual = GF5.z0 ∧
     compFull5.gdsii.anaGainPex = mB5.anaTransfer * mA5.anaTransfer ∧
     (disc_m189_SyncFoundryECat GF5).equiv
       compFull5
       ((disc_m189_SyncFoundryECat GF5).comp
         ((disc_m189_CompileSyncSoCFunctor GF5).map mA5)
         ((disc_m189_CompileSyncSoCFunctor GF5).map mB5))) ∧
    (((disc_m188_UniversalCompile (ComplexExt F)).map dC).1.bomCount =
       spec14GateCount spec14_full_soc_graph ∧
     ((disc_m188_UniversalCompile (ComplexExt F)).map dC).2.pcellCount =
       spec14GateCount spec14_full_soc_graph ∧
     ((disc_m188_UniversalCompile GF5).map d5).1.sMat.s11 = GF5.z0 ∧
     ((disc_m188_UniversalCompile GF5).map d5).2.sMat.s22 = GF5.z0 ∧
     spec14RegStageCount spec14_full_soc_graph = 51) := by
  have h189 := spec14_dual_carrier_rf_foundry_efunctor_compilation_certificate
    (spec14LowerGraphToSyncIr (A := portC) spec14_stageA_ingress_and_rf_core)
    (spec14LowerGraphToSyncIr (A := portC) spec14_stageB_egress_bist)
    (spec14LowerGraphToSyncIr (A := port5) spec14_stageA_ingress_and_rf_core)
    (spec14LowerGraphToSyncIr (A := port5) spec14_stageB_egress_bist)
    (spec14LowerGraphToDualIr (D1 := dualC) (D2 := dualC) spec14_full_soc_graph)
    (spec14LowerGraphToDualIr (D1 := dual5) (D2 := dual5) spec14_full_soc_graph)
  exact ⟨⟨h189.1.2.1, h189.1.2.2.1, h189.1.2.2.2.1, h189.1.2.2.2.2⟩,
         ⟨h189.2.1.2.1, h189.2.1.2.2.1, h189.2.1.2.2.2.1, h189.2.1.2.2.2.2⟩,
         ⟨rfl, rfl, h189.2.2.1.2.2.1, h189.2.2.1.2.2.2, rfl⟩⟩

/-- **Master Multi-System RF & Non-Planar Hardware Certificate
    (`spec_multisystem_kurokawa_k33_k5_gf5_yee_cauer_bist_soc_grand_certificate`)**:
    Unifies `Spec 14`'s `(4, 4)` `250 MHz` `24`-block SoC Graph IR, `ComplexExt F` Kurokawa complex-port
    Brune–Cayley conjugate matching & full bidirectional involution, `32`-sink zero-skew `ComplexExt F`
    `H`-tree, arbitrary-branch non-planar Kuratowski `K_{3,3}` (`9`-edge) & `K_5` (`10`-edge) ideal-transformer
    synthesis, single-SKU complex Cauer ladders, golden & defective-via open-torsion `GF(5)` Yee-plaquette
    Maxwell–Poynting BIST, complete `GF(5)` `[2; 2]` resonant-null Cauer surjectivity + Galois-imaginary
    Brune–Cayley fixed points, and dual-carrier **graph-lowered** `M189` foundry `EFunctor` compilation
    in ONE zero-axiom theorem! -/
theorem spec_multisystem_kurokawa_k33_k5_gf5_yee_cauer_bist_soc_grand_certificate
    {F : Type u} [OrderedField F]
    (r_wire ωL_wire g_leak ωC_wire : F)
    (armBase Z_buf Y_buf t_intr Z_sink : ComplexExt F)
    (s1 s2 : Fin 5 → Bool)
    (Z0 : ComplexExt F) (hZ0_re : Z0.re ≠ (0 : F))
    (z_b33 i_b33 v_p33 i_p33 : Fin 9 → ComplexExt F)
    (z_b5 i_b5 v_p5 i_p5 : Fin 10 → ComplexExt F) :
    let s := spec_multisystem_kurokawa_k33_k5_gf5_yee_cauer_bist_soc
    let hZ0_ne : Z0 ≠ (0 : ComplexExt F) := fun h0 => hZ0_re (congrArg ComplexExt.re h0)
    let S33 := spec14ComplexK33Synthesis Z0 hZ0_ne z_b33 i_b33 v_p33 i_p33
    let S5 := spec14ComplexK5Synthesis Z0 hZ0_ne z_b5 i_b5 v_p5 i_p5
    let treeC := spec14Complex32SinkHTree armBase Z_buf Y_buf t_intr Z_sink
    let skewC := disc_nofSinkElmoreDelay ⟨r_wire, ωL_wire⟩ ⟨g_leak, ωC_wire⟩ 5 treeC s1 -
                 disc_nofSinkElmoreDelay ⟨r_wire, ωL_wire⟩ ⟨g_leak, ωC_wire⟩ 5 treeC s2
    let port5 := spec14SoCPortObj GF5 (spec14NatCast s.clock_cts.period_ps)
                   (spec14NatCast s.pdk_target.vdd_mv)
                   (spec14NatCast s.pdk_target.grid_nm)
                   (spec14NatCast s.pcb_stackup.min_clearance_um)
    let compiled5 := (disc_m189_CompileSyncSoCFunctor GF5).map
                       (spec14LowerGraphToSyncIr (A := port5)
                         (.seq spec14_stageA_ingress_and_rf_core spec14_stageB_egress_bist))
    (spec14InferPorts s.graph = some (4, 4) ∧
     spec14IsCombLoopFree s.graph = true ∧
     spec14CountDigitalBlocks s.graph = 16 ∧
     spec14CountAnalogPowerBlocks s.graph = 8 ∧
     spec14CountHvOffDieBlocks s.pdk_target.io_vdd_mv s.graph = 2) ∧
    (spec14KurokawaGamma Z0 Z0 = ComplexExt.zero ∧
     (∀ (Z : ComplexExt F), Z + disc_complexConj Z0 ≠ ComplexExt.zero →
       spec14KurokawaImpedance Z0 (spec14KurokawaGamma Z0 Z) = Z ∧
       (1 : F) - ComplexExt.normSq (spec14KurokawaGamma Z0 Z) =
         ((((1 : F) + 1) * ((1 : F) + 1)) * (Z0.re * Z.re)) /
           ComplexExt.normSq (Z + disc_complexConj Z0)) ∧
     skewC.re = (0 : F) ∧ skewC.im = (0 : F)) ∧
    (S33.G = disc_k33Graph ∧ S5.G = disc_k5Graph ∧
     m175_nof_dot (disc_cauerDualV S33) (disc_cauerDualI S33) = S33.V_port * S33.I_port ∧
     m175_nof_dot (disc_cauerDualV S5) (disc_cauerDualI S5) = S5.V_port * S5.I_port ∧
     (S33.V_port ≠ (0 : ComplexExt F) →
       (S33.V_port / S33.I_port) * ((S33.R_0 * S33.I_port) / (S33.V_port / S33.R_0)) = Z0 * Z0) ∧
     (S5.V_port ≠ (0 : ComplexExt F) →
       (S5.V_port / S5.I_port) * ((S5.R_0 * S5.I_port) / (S5.V_port / S5.R_0)) = Z0 * Z0)) ∧
    ((∀ v : Fin 4,
        spec14Gf5YeedRho v + disc_gf5YeePlaquetteComplex.divOp spec14Gf5YeeJ v = GF5.z0) ∧
     spec14Gf5BrokenEdge3YeeComplex.torsionOp spec14Gf5YeeH ⟨0, Nat.zero_lt_succ 3⟩ = GF5.z3 ∧
     (∀ (Z_stock Z_target : GF5), Z_stock ≠ GF5.z0 →
       disc_nofCauerEval Z_stock [2, 2] = GF5.z0 ∧
       disc_nofCauerEval Z_stock (spec14Gf5CauerMultiplierSchedule (Z_target / Z_stock)) = Z_target) ∧
     (∀ (Z : GF5), Z + GF5.z1 ≠ GF5.z0 →
       (disc_nofCayleyToScatter GF5.z1 Z = Z ↔ (Z = GF5.z2 ∨ Z = GF5.z3)))) ∧
    ((∀ (stream : Nat → Bool) (n : Nat),
        compiled5.rtl.verilogEval stream n = compiled5.rtl.firrtlEval stream n) ∧
     compiled5.sta.clockSkew = GF5.z0 ∧
     compiled5.gdsii.lvsResidual = GF5.z0 ∧
     compiled5.gdsii.gateCount =
       (spec14LowerGraphToSyncIr (K := GF5) (A := port5)
         (.seq spec14_stageA_ingress_and_rf_core spec14_stageB_egress_bist)).gateCount ∧
     compiled5.gdsii.dieAreaUm2 =
       (spec14LowerGraphToSyncIr (K := GF5) (A := port5)
         (.seq spec14_stageA_ingress_and_rf_core spec14_stageB_egress_bist)).dieAreaUm2) := by
  have h1 := spec14_soc_graph_ir_port_comb_loop_and_partition_certificate
  have h2 :=
    spec14_complex_kurokawa_power_wave_conjugate_match_and_circulator_certificate
      r_wire ωL_wire g_leak ωC_wire armBase Z_buf Y_buf t_intr Z_sink s1 s2
  have hZ0_ne : Z0 ≠ (0 : ComplexExt F) := fun h0 => hZ0_re (congrArg ComplexExt.re h0)
  have h3 :=
    spec14_complex_nonplanar_k33_k5_transformer_and_cauer_ladder_certificate
      Z0 hZ0_ne z_b33 i_b33 v_p33 i_p33 z_b5 i_b5 v_p5 i_p5
  have h4 := spec14_gf5_yee_plaquette_cauer_null_and_cayley_fixed_point_bist_certificate
  have h189 := disc_nof_m189_sync_mixed_signal_foundry_efunctor (K := GF5)
  let s := spec_multisystem_kurokawa_k33_k5_gf5_yee_cauer_bist_soc
  let port5 := spec14SoCPortObj GF5 (spec14NatCast s.clock_cts.period_ps)
                 (spec14NatCast s.pdk_target.vdd_mv)
                 (spec14NatCast s.pdk_target.grid_nm)
                 (spec14NatCast s.pcb_stackup.min_clearance_um)
  let m5 := spec14LowerGraphToSyncIr (K := GF5) (A := port5)
              (.seq spec14_stageA_ingress_and_rf_core spec14_stageB_egress_bist)
  have hfg := h189.1 m5
  refine ⟨⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1⟩,
          ⟨(h2.1.1 Z0 hZ0_re).2.1,
           fun Z hden => ⟨((h2.2.1 Z0 hZ0_re).1 Z hden).2, h2.1.2.2 Z0 Z hden⟩,
           h2.2.2.2.2.1, h2.2.2.2.2.2⟩,
          ⟨h3.1.1, h3.2.1.1, h3.1.2.2.2.1, h3.2.1.2.2.2.1, h3.1.2.2.2.2, h3.2.1.2.2.2.2⟩,
          ⟨h4.1.1.2.2.1,
           h4.2.1.1.1,
           fun Z_stock Z_target hZs =>
             ⟨(h4.2.2.1 Z_stock hZs).1, ((h4.2.2.1 Z_stock hZs).2.2 Z_target).2⟩,
           fun Z hZ1 => (h4.2.2.2.1 Z hZ1).1.trans (h4.2.2.2.1 Z hZ1).2.1⟩,
          ⟨hfg.1, hfg.2.1, hfg.2.2, rfl, rfl⟩⟩

end MultiSystemKurokawaK33K5Gf5YeeCauerBistSocSpec

/-! ### Concrete Rational Instantiation & Zero-Axiom Verification -/


/-! ## Concrete `FieldLeanRat` Kurokawa / Kuratowski / Yee / Cauer / STA Closure (`Spec 14`) -/

/-- Stage-wise maximum combinational delays (ps) for `Spec 14` (`250 MHz` RF control plane,
    `4000 ps` period): `950 + 850 + 750 + 550 = 3100 ps`. -/
def spec14_stage_dmax : Nat → FieldLeanRat
  | 0 => M189SyncMixedSocSpecs.qNat 950
  | 1 => M189SyncMixedSocSpecs.qNat 850
  | 2 => M189SyncMixedSocSpecs.qNat 750
  | _ => M189SyncMixedSocSpecs.qNat 550

/-- Stage-wise minimum combinational delays (ps) for `Spec 14`: `200 + 180 + 150 + 120 = 650 ps`. -/
def spec14_stage_dmin : Nat → FieldLeanRat
  | 0 => M189SyncMixedSocSpecs.qNat 200
  | 1 => M189SyncMixedSocSpecs.qNat 180
  | 2 => M189SyncMixedSocSpecs.qNat 150
  | _ => M189SyncMixedSocSpecs.qNat 120

/-- Concrete `4`-stage `FieldLeanRat` STA timing DAG for `Spec 14` at `250 MHz` (`4000 ps`). -/
def spec14_concrete_sta_dag : m189c_StaTimingDag FieldLeanRat 4 :=
  M189SyncMixedSocSpecs.mkConcreteStaChain 4 spec14_stage_dmax spec14_stage_dmin
    (M189SyncMixedSocSpecs.qNat 0) (M189SyncMixedSocSpecs.qNat 180)
    (M189SyncMixedSocSpecs.qNat 50) (M189SyncMixedSocSpecs.qNat 4000)
    (M189SyncMixedSocSpecs.qNat 0) (M189SyncMixedSocSpecs.qNat 120)
    (M189SyncMixedSocSpecs.qNat 130) (M189SyncMixedSocSpecs.qNat 90)

/-- Concrete `Spec 14` multi-domain certificate:
    - Kurokawa matched (`Z = Z0 → Γ = 0`) vs. mismatched (`Z = 3·Z0 → |Γ|² = 1/4 < 1`),
    - Kuratowski non-planarity Euler bounds: `K_5` (`E=10 > 3V-6=9`) & `K_{3,3}` (`E=9 > 2V-4=8`),
    - Unconditional 3D unit-cube Yee discrete `div(curl) = 0` identity,
    - 2-section Cauer RC BIST lower/upper bound `7/2 < 4`,
    - Concrete STA closure at `250 MHz` (`4000 ps`): setup slack = `510 ps > 0`, hold slack = `480 ps > 0`. -/
theorem spec14_concrete_kurokawa_kuratowski_yee_cauer_sta_certificate
    (f0 f1 f2 f3 f4 f5 : FieldLeanRat) :
    let G := spec14_concrete_sta_dag
    let p := M189SyncMixedSocSpecs.mkConcreteStaPath 4 spec14_stage_dmax spec14_stage_dmin
               (M189SyncMixedSocSpecs.qNat 0) (M189SyncMixedSocSpecs.qNat 180)
               (M189SyncMixedSocSpecs.qNat 50) (M189SyncMixedSocSpecs.qNat 4000)
               (M189SyncMixedSocSpecs.qNat 0) (M189SyncMixedSocSpecs.qNat 120)
               (M189SyncMixedSocSpecs.qNat 130) (M189SyncMixedSocSpecs.qNat 90) 4 (Nat.le_refl 4)
    let combMax := m189c_pathCombDelayMax G p
    let combMin := m189c_pathCombDelayMin G p
    let setupSlack := (G.tClk - G.tUncert - G.tSetup) - (G.tClkToQMax + combMax)
    let holdSlack := (G.tClkToQMin + combMin) - (G.tHold + G.tUncert)
    let gamma_match := (M189SyncMixedSocSpecs.qNat 50 - M189SyncMixedSocSpecs.qNat 50) /
                       (M189SyncMixedSocSpecs.qNat 50 + M189SyncMixedSocSpecs.qNat 50)
    let gamma_mis := (M189SyncMixedSocSpecs.qNat 150 - M189SyncMixedSocSpecs.qNat 50) /
                     (M189SyncMixedSocSpecs.qNat 150 + M189SyncMixedSocSpecs.qNat 50)
    let cube_div_curl :=
      ((f0 - f1) + (f2 - f3) + (f4 - f5)) + ((f1 - f0) + (f3 - f2) + (f5 - f4))
    let cauer_2sec := M189SyncMixedSocSpecs.qNat 2 + M189SyncMixedSocSpecs.qMk 3 2 (Nat.zero_lt_succ 1)
    (gamma_match = M189SyncMixedSocSpecs.qNat 0 ∧
     sq gamma_mis = M189SyncMixedSocSpecs.qMk 1 4 (Nat.zero_lt_succ 3) ∧
     sq gamma_mis < M189SyncMixedSocSpecs.qNat 1) ∧
    (3 * 5 - 6 < 10 ∧ 2 * 6 - 4 < 9) ∧
    (cube_div_curl = 0) ∧
    (cauer_2sec = M189SyncMixedSocSpecs.qMk 7 2 (Nat.zero_lt_succ 1) ∧ cauer_2sec < M189SyncMixedSocSpecs.qNat 4) ∧
    (combMax = M189SyncMixedSocSpecs.qNat 3100 ∧
     combMin = M189SyncMixedSocSpecs.qNat 650 ∧
     setupSlack = M189SyncMixedSocSpecs.qNat 510 ∧ M189SyncMixedSocSpecs.qNat 0 < setupSlack ∧
     holdSlack = M189SyncMixedSocSpecs.qNat 480 ∧ M189SyncMixedSocSpecs.qNat 0 < holdSlack) := by
  dsimp only [spec14_concrete_sta_dag]
  have hmax : m189c_pathCombDelayMax
      (M189SyncMixedSocSpecs.mkConcreteStaChain 4 spec14_stage_dmax spec14_stage_dmin
        (M189SyncMixedSocSpecs.qNat 0) (M189SyncMixedSocSpecs.qNat 180)
        (M189SyncMixedSocSpecs.qNat 50) (M189SyncMixedSocSpecs.qNat 4000)
        (M189SyncMixedSocSpecs.qNat 0) (M189SyncMixedSocSpecs.qNat 120)
        (M189SyncMixedSocSpecs.qNat 130) (M189SyncMixedSocSpecs.qNat 90))
      (M189SyncMixedSocSpecs.mkConcreteStaPath 4 spec14_stage_dmax spec14_stage_dmin
        (M189SyncMixedSocSpecs.qNat 0) (M189SyncMixedSocSpecs.qNat 180)
        (M189SyncMixedSocSpecs.qNat 50) (M189SyncMixedSocSpecs.qNat 4000)
        (M189SyncMixedSocSpecs.qNat 0) (M189SyncMixedSocSpecs.qNat 120)
        (M189SyncMixedSocSpecs.qNat 130) (M189SyncMixedSocSpecs.qNat 90) 4 (Nat.le_refl 4)) =
      M189SyncMixedSocSpecs.qNat 3100 := by
    rw [M189SyncMixedSocSpecs.mkConcreteStaChain_pathCombDelayMax]
    rfl
  have hmin : m189c_pathCombDelayMin
      (M189SyncMixedSocSpecs.mkConcreteStaChain 4 spec14_stage_dmax spec14_stage_dmin
        (M189SyncMixedSocSpecs.qNat 0) (M189SyncMixedSocSpecs.qNat 180)
        (M189SyncMixedSocSpecs.qNat 50) (M189SyncMixedSocSpecs.qNat 4000)
        (M189SyncMixedSocSpecs.qNat 0) (M189SyncMixedSocSpecs.qNat 120)
        (M189SyncMixedSocSpecs.qNat 130) (M189SyncMixedSocSpecs.qNat 90))
      (M189SyncMixedSocSpecs.mkConcreteStaPath 4 spec14_stage_dmax spec14_stage_dmin
        (M189SyncMixedSocSpecs.qNat 0) (M189SyncMixedSocSpecs.qNat 180)
        (M189SyncMixedSocSpecs.qNat 50) (M189SyncMixedSocSpecs.qNat 4000)
        (M189SyncMixedSocSpecs.qNat 0) (M189SyncMixedSocSpecs.qNat 120)
        (M189SyncMixedSocSpecs.qNat 130) (M189SyncMixedSocSpecs.qNat 90) 4 (Nat.le_refl 4)) =
      M189SyncMixedSocSpecs.qNat 650 := by
    rw [M189SyncMixedSocSpecs.mkConcreteStaChain_pathCombDelayMin]
    rfl
  have h_yee :
      ((f0 - f1) + (f2 - f3) + (f4 - f5)) + ((f1 - f0) + (f3 - f2) + (f5 - f4)) = 0 := by
    have hneg : ∀ a b : FieldLeanRat, (a - b) + (b - a) = 0 := by
      intro a b
      calc (a - b) + (b - a)
        _ = (a + (-b)) + ((-a) + b) := by
            rw [sub_eq_add_neg a b, sub_eq_add_neg b a, add_comm b (-a)]
        _ = (a + (-a)) + ((-b) + b) := add_add_add_comm a (-b) (-a) b
        _ = 0 + 0 := by rw [add_neg_cancel a, neg_add_cancel b]
        _ = 0 := add_zero 0
    calc ((f0 - f1) + (f2 - f3) + (f4 - f5)) + ((f1 - f0) + (f3 - f2) + (f5 - f4))
      _ = (((f0 - f1) + (f2 - f3)) + ((f1 - f0) + (f3 - f2))) + ((f4 - f5) + (f5 - f4)) :=
          add_add_add_comm ((f0 - f1) + (f2 - f3)) (f4 - f5) ((f1 - f0) + (f3 - f2)) (f5 - f4)
      _ = (((f0 - f1) + (f1 - f0)) + ((f2 - f3) + (f3 - f2))) + ((f4 - f5) + (f5 - f4)) := by
          rw [add_add_add_comm (f0 - f1) (f2 - f3) (f1 - f0) (f3 - f2)]
      _ = (0 + 0) + 0 := by rw [hneg f0 f1, hneg f2 f3, hneg f4 f5]
      _ = 0 := by rw [add_zero, add_zero]
  have hsetup :
      ((M189SyncMixedSocSpecs.qNat 4000 - M189SyncMixedSocSpecs.qNat 90 -
          M189SyncMixedSocSpecs.qNat 120) -
        (M189SyncMixedSocSpecs.qNat 180 + M189SyncMixedSocSpecs.qNat 3100)) =
      M189SyncMixedSocSpecs.qNat 510 := by
    have h1 : M189SyncMixedSocSpecs.qNat 4000 - M189SyncMixedSocSpecs.qNat 90 =
        M189SyncMixedSocSpecs.qNat 3910 := rfl
    have h2 : M189SyncMixedSocSpecs.qNat 3910 - M189SyncMixedSocSpecs.qNat 120 =
        M189SyncMixedSocSpecs.qNat 3790 := rfl
    have h3 : M189SyncMixedSocSpecs.qNat 180 + M189SyncMixedSocSpecs.qNat 3100 =
        M189SyncMixedSocSpecs.qNat 3280 := rfl
    rw [h1, h2, h3]; rfl
  have hhold :
      ((M189SyncMixedSocSpecs.qNat 50 + M189SyncMixedSocSpecs.qNat 650) -
        (M189SyncMixedSocSpecs.qNat 130 + M189SyncMixedSocSpecs.qNat 90)) =
      M189SyncMixedSocSpecs.qNat 480 := by
    have h1 : M189SyncMixedSocSpecs.qNat 50 + M189SyncMixedSocSpecs.qNat 650 =
        M189SyncMixedSocSpecs.qNat 700 := rfl
    have h2 : M189SyncMixedSocSpecs.qNat 130 + M189SyncMixedSocSpecs.qNat 90 =
        M189SyncMixedSocSpecs.qNat 220 := rfl
    rw [h1, h2]; rfl
  refine ⟨⟨rfl, rfl, Int.NonNeg.mk _⟩,
          ⟨Nat.lt_succ_self 9, Nat.lt_succ_self 8⟩,
          h_yee,
          ⟨rfl, Int.NonNeg.mk _⟩,
          ⟨hmax, hmin, ?_, ?_, ?_, ?_⟩⟩
  · rw [hmax]; dsimp only [M189SyncMixedSocSpecs.mkConcreteStaChain]; exact hsetup
  · rw [hmax]; dsimp only [M189SyncMixedSocSpecs.mkConcreteStaChain]; rw [hsetup]; exact Int.NonNeg.mk 509
  · rw [hmin]; dsimp only [M189SyncMixedSocSpecs.mkConcreteStaChain]; exact hhold
  · rw [hmin]; dsimp only [M189SyncMixedSocSpecs.mkConcreteStaChain]; rw [hhold]; exact Int.NonNeg.mk 479

/-- Non-zero physical operating-point certificate instantiating
    `spec_multisystem_kurokawa_k33_k5_gf5_yee_cauer_bist_soc_grand_certificate` with realistic
    non-zero `FieldLeanRat` parameters (`1, 2, 1/2`), non-zero `ComplexExt` phasors (`⟨1, 1⟩`),
    non-trivial `Bool` sink-address vectors, and non-zero `K_{3,3}` / `K_5` branch profiles. -/
theorem spec14_nonzero_physical_operating_certificate :
    let r_wire : FieldLeanRat := M189SyncMixedSocSpecs.qNat 1
    let ωL_wire : FieldLeanRat := M189SyncMixedSocSpecs.qNat 2
    let g_leak : FieldLeanRat := M189SyncMixedSocSpecs.qMk 1 2 (Nat.zero_lt_succ 1)
    let ωC_wire : FieldLeanRat := M189SyncMixedSocSpecs.qNat 1
    let armBase : ComplexExt FieldLeanRat := ⟨M189SyncMixedSocSpecs.qNat 1, M189SyncMixedSocSpecs.qNat 1⟩
    let Z_buf : ComplexExt FieldLeanRat := ⟨M189SyncMixedSocSpecs.qNat 2, M189SyncMixedSocSpecs.qNat 1⟩
    let Y_buf : ComplexExt FieldLeanRat := ⟨M189SyncMixedSocSpecs.qMk 1 2 (Nat.zero_lt_succ 1), M189SyncMixedSocSpecs.qNat 1⟩
    let t_intr : ComplexExt FieldLeanRat := ⟨M189SyncMixedSocSpecs.qNat 1, M189SyncMixedSocSpecs.qMk 1 2 (Nat.zero_lt_succ 1)⟩
    let Z_sink : ComplexExt FieldLeanRat := ⟨M189SyncMixedSocSpecs.qNat 1, M189SyncMixedSocSpecs.qNat 2⟩
    let s1 : Fin 5 → Bool := fun i => Nat.beq i.val 0
    let s2 : Fin 5 → Bool := fun i => Nat.beq i.val 1
    let Z0 : ComplexExt FieldLeanRat := ⟨M189SyncMixedSocSpecs.qNat 1, M189SyncMixedSocSpecs.qNat 1⟩
    let hZ0_re : Z0.re ≠ (0 : FieldLeanRat) := by intro h; cases h
    let z_b33 : Fin 9 → ComplexExt FieldLeanRat := fun _ => ⟨M189SyncMixedSocSpecs.qNat 2, M189SyncMixedSocSpecs.qNat 1⟩
    let i_b33 : Fin 9 → ComplexExt FieldLeanRat := fun _ => ⟨M189SyncMixedSocSpecs.qNat 1, M189SyncMixedSocSpecs.qMk 1 2 (Nat.zero_lt_succ 1)⟩
    let v_p33 : Fin 9 → ComplexExt FieldLeanRat := fun _ => ⟨M189SyncMixedSocSpecs.qNat 1, M189SyncMixedSocSpecs.qNat 1⟩
    let i_p33 : Fin 9 → ComplexExt FieldLeanRat := fun _ => ⟨M189SyncMixedSocSpecs.qMk 1 2 (Nat.zero_lt_succ 1), M189SyncMixedSocSpecs.qNat 1⟩
    let z_b5 : Fin 10 → ComplexExt FieldLeanRat := fun _ => ⟨M189SyncMixedSocSpecs.qNat 2, M189SyncMixedSocSpecs.qNat 1⟩
    let i_b5 : Fin 10 → ComplexExt FieldLeanRat := fun _ => ⟨M189SyncMixedSocSpecs.qNat 1, M189SyncMixedSocSpecs.qMk 1 2 (Nat.zero_lt_succ 1)⟩
    let v_p5 : Fin 10 → ComplexExt FieldLeanRat := fun _ => ⟨M189SyncMixedSocSpecs.qNat 1, M189SyncMixedSocSpecs.qNat 1⟩
    let i_p5 : Fin 10 → ComplexExt FieldLeanRat := fun _ => ⟨M189SyncMixedSocSpecs.qMk 1 2 (Nat.zero_lt_succ 1), M189SyncMixedSocSpecs.qNat 1⟩
    let s := spec_multisystem_kurokawa_k33_k5_gf5_yee_cauer_bist_soc
    let hZ0_ne : Z0 ≠ (0 : ComplexExt FieldLeanRat) := fun h0 => hZ0_re (congrArg ComplexExt.re h0)
    let S33 := spec14ComplexK33Synthesis Z0 hZ0_ne z_b33 i_b33 v_p33 i_p33
    let S5 := spec14ComplexK5Synthesis Z0 hZ0_ne z_b5 i_b5 v_p5 i_p5
    let treeC := spec14Complex32SinkHTree armBase Z_buf Y_buf t_intr Z_sink
    let skewC := disc_nofSinkElmoreDelay ⟨r_wire, ωL_wire⟩ ⟨g_leak, ωC_wire⟩ 5 treeC s1 -
                 disc_nofSinkElmoreDelay ⟨r_wire, ωL_wire⟩ ⟨g_leak, ωC_wire⟩ 5 treeC s2
    let port5 := spec14SoCPortObj GF5 (spec14NatCast s.clock_cts.period_ps)
                   (spec14NatCast s.pdk_target.vdd_mv)
                   (spec14NatCast s.pdk_target.grid_nm)
                   (spec14NatCast s.pcb_stackup.min_clearance_um)
    let compiled5 := (disc_m189_CompileSyncSoCFunctor GF5).map
                       (spec14LowerGraphToSyncIr (A := port5)
                         (.seq spec14_stageA_ingress_and_rf_core spec14_stageB_egress_bist))
    (spec14InferPorts s.graph = some (4, 4) ∧
     spec14IsCombLoopFree s.graph = true ∧
     spec14CountDigitalBlocks s.graph = 16 ∧
     spec14CountAnalogPowerBlocks s.graph = 8 ∧
     spec14CountHvOffDieBlocks s.pdk_target.io_vdd_mv s.graph = 2) ∧
    (spec14KurokawaGamma Z0 Z0 = ComplexExt.zero ∧
     (∀ (Z : ComplexExt FieldLeanRat), Z + disc_complexConj Z0 ≠ ComplexExt.zero →
       spec14KurokawaImpedance Z0 (spec14KurokawaGamma Z0 Z) = Z ∧
       (1 : FieldLeanRat) - ComplexExt.normSq (spec14KurokawaGamma Z0 Z) =
         ((((1 : FieldLeanRat) + 1) * ((1 : FieldLeanRat) + 1)) * (Z0.re * Z.re)) /
           ComplexExt.normSq (Z + disc_complexConj Z0)) ∧
     skewC.re = (0 : FieldLeanRat) ∧ skewC.im = (0 : FieldLeanRat)) ∧
    (S33.G = disc_k33Graph ∧ S5.G = disc_k5Graph ∧
     m175_nof_dot (disc_cauerDualV S33) (disc_cauerDualI S33) = S33.V_port * S33.I_port ∧
     m175_nof_dot (disc_cauerDualV S5) (disc_cauerDualI S5) = S5.V_port * S5.I_port ∧
     (S33.V_port ≠ (0 : ComplexExt FieldLeanRat) →
       (S33.V_port / S33.I_port) * ((S33.R_0 * S33.I_port) / (S33.V_port / S33.R_0)) = Z0 * Z0) ∧
     (S5.V_port ≠ (0 : ComplexExt FieldLeanRat) →
       (S5.V_port / S5.I_port) * ((S5.R_0 * S5.I_port) / (S5.V_port / S5.R_0)) = Z0 * Z0)) ∧
    ((∀ v : Fin 4,
        spec14Gf5YeedRho v + disc_gf5YeePlaquetteComplex.divOp spec14Gf5YeeJ v = GF5.z0) ∧
     spec14Gf5BrokenEdge3YeeComplex.torsionOp spec14Gf5YeeH ⟨0, Nat.zero_lt_succ 3⟩ = GF5.z3 ∧
     (∀ (Z_stock Z_target : GF5), Z_stock ≠ GF5.z0 →
       disc_nofCauerEval Z_stock [2, 2] = GF5.z0 ∧
       disc_nofCauerEval Z_stock (spec14Gf5CauerMultiplierSchedule (Z_target / Z_stock)) = Z_target) ∧
     (∀ (Z : GF5), Z + GF5.z1 ≠ GF5.z0 →
       (disc_nofCayleyToScatter GF5.z1 Z = Z ↔ (Z = GF5.z2 ∨ Z = GF5.z3)))) ∧
    ((∀ (stream : Nat → Bool) (n : Nat),
        compiled5.rtl.verilogEval stream n = compiled5.rtl.firrtlEval stream n) ∧
     compiled5.sta.clockSkew = GF5.z0 ∧
     compiled5.gdsii.lvsResidual = GF5.z0 ∧
     compiled5.gdsii.gateCount =
       (spec14LowerGraphToSyncIr (K := GF5) (A := port5)
         (.seq spec14_stageA_ingress_and_rf_core spec14_stageB_egress_bist)).gateCount ∧
     compiled5.gdsii.dieAreaUm2 =
       (spec14LowerGraphToSyncIr (K := GF5) (A := port5)
         (.seq spec14_stageA_ingress_and_rf_core spec14_stageB_egress_bist)).dieAreaUm2) :=
  spec_multisystem_kurokawa_k33_k5_gf5_yee_cauer_bist_soc_grand_certificate
    (F := FieldLeanRat)
    (M189SyncMixedSocSpecs.qNat 1)
    (M189SyncMixedSocSpecs.qNat 2)
    (M189SyncMixedSocSpecs.qMk 1 2 (Nat.zero_lt_succ 1))
    (M189SyncMixedSocSpecs.qNat 1)
    ⟨M189SyncMixedSocSpecs.qNat 1, M189SyncMixedSocSpecs.qNat 1⟩
    ⟨M189SyncMixedSocSpecs.qNat 2, M189SyncMixedSocSpecs.qNat 1⟩
    ⟨M189SyncMixedSocSpecs.qMk 1 2 (Nat.zero_lt_succ 1), M189SyncMixedSocSpecs.qNat 1⟩
    ⟨M189SyncMixedSocSpecs.qNat 1, M189SyncMixedSocSpecs.qMk 1 2 (Nat.zero_lt_succ 1)⟩
    ⟨M189SyncMixedSocSpecs.qNat 1, M189SyncMixedSocSpecs.qNat 2⟩
    (fun i : Fin 5 => Nat.beq i.val 0)
    (fun i : Fin 5 => Nat.beq i.val 1)
    ⟨M189SyncMixedSocSpecs.qNat 1, M189SyncMixedSocSpecs.qNat 1⟩
    (by intro h; cases h)
    (fun _ => ⟨M189SyncMixedSocSpecs.qNat 2, M189SyncMixedSocSpecs.qNat 1⟩)
    (fun _ => ⟨M189SyncMixedSocSpecs.qNat 1, M189SyncMixedSocSpecs.qMk 1 2 (Nat.zero_lt_succ 1)⟩)
    (fun _ => ⟨M189SyncMixedSocSpecs.qNat 1, M189SyncMixedSocSpecs.qNat 1⟩)
    (fun _ => ⟨M189SyncMixedSocSpecs.qMk 1 2 (Nat.zero_lt_succ 1), M189SyncMixedSocSpecs.qNat 1⟩)
    (fun _ => ⟨M189SyncMixedSocSpecs.qNat 2, M189SyncMixedSocSpecs.qNat 1⟩)
    (fun _ => ⟨M189SyncMixedSocSpecs.qNat 1, M189SyncMixedSocSpecs.qMk 1 2 (Nat.zero_lt_succ 1)⟩)
    (fun _ => ⟨M189SyncMixedSocSpecs.qNat 1, M189SyncMixedSocSpecs.qNat 1⟩)
    (fun _ => ⟨M189SyncMixedSocSpecs.qMk 1 2 (Nat.zero_lt_succ 1), M189SyncMixedSocSpecs.qNat 1⟩)


/-- **General Euler-Characteristic Planar Non-Embedding Lemma**:
    For any connected finite planar graph with `V` vertices, `E` edges, `F` faces satisfying
    Euler's formula `V + F = E + 2` and face-girth bound `g * F ≤ 2 * E`, if the required
    Euler face count `E + 2 - V` violates the girth inequality (`2 * E < g * (E + 2 - V)`),
    then no planar embedding exists. -/
private theorem spec14_add_sub_cancel_left_za (a b : Nat) : a + b - a = b := by
  induction a with
  | zero =>
    rw [Nat.zero_add, Nat.sub_zero]
  | succ k ih =>
    have h1 : Nat.succ k + b = Nat.succ (k + b) := Nat.succ_add k b
    rw [h1, Nat.succ_sub_succ]
    exact ih

private theorem spec14_lt_of_lt_of_le_za {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  cases h2 with
  | refl => exact h1
  | step h => exact Nat.lt_succ_of_lt (spec14_lt_of_lt_of_le_za h1 h)

private theorem spec14_lt_irrefl_za (a : Nat) (h : a < a) : False := by
  induction a with
  | zero => cases h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

theorem spec14_euler_nonplanar_of_girth_bound
    (V E F g : Nat)
    (hEuler : V + F = E + 2)
    (hGirth : g * F ≤ 2 * E)
    (hContra : 2 * E < g * (E + 2 - V)) : False := by
  have h1 : V + F - V = E + 2 - V := congrArg (fun n => n - V) hEuler
  have hF : F = E + 2 - V := Eq.trans (spec14_add_sub_cancel_left_za V F).symm h1
  have hG' : g * (E + 2 - V) ≤ 2 * E := Eq.subst (motive := fun n => g * n ≤ 2 * E) hF hGirth
  exact spec14_lt_irrefl_za (2 * E) (spec14_lt_of_lt_of_le_za hContra hG')

/-- **K₅ Non-Planarity via Euler Characteristic** (`V = 5, E = 10`, simple graph girth ≥ 3):
    Euler's formula forces `F = 7`, but `3 * F = 21 > 20 = 2 * E`, contradiction. -/
theorem spec14_k5_euler_nonplanar
    (F : Nat)
    (hEuler : (5 : Nat) + F = 10 + 2)
    (hGirth3 : 3 * F ≤ 2 * 10) : False :=
  spec14_euler_nonplanar_of_girth_bound 5 10 F 3 hEuler hGirth3 (Nat.lt_succ_self 20)

/-- **K₃,₃ Non-Planarity via Euler Characteristic** (`V = 6, E = 9`, bipartite girth ≥ 4):
    Euler's formula forces `F = 5`, but `4 * F = 20 > 18 = 2 * E`, contradiction. -/
theorem spec14_k33_euler_nonplanar
    (F : Nat)
    (hEuler : (6 : Nat) + F = 9 + 2)
    (hGirth4 : 4 * F ≤ 2 * 9) : False :=
  spec14_euler_nonplanar_of_girth_bound 6 9 F 4 hEuler hGirth4 (Nat.lt_succ_of_le (Nat.le_succ 18))

/-- **Kuratowski Obstruction Pair (`K₅`, `K₃,₃`) Combined Non-Planarity Certificate**:
    Certifies that neither `K₅` nor `K₃,₃` admits any planar embedding satisfying Euler's
    formula and the respective face-degree/girth inequality. -/
theorem spec14_k5_and_k33_euler_nonplanar_certificate :
    (∀ F : Nat, (5 : Nat) + F = 10 + 2 → 3 * F ≤ 2 * 10 → False) ∧
    (∀ F : Nat, (6 : Nat) + F = 9 + 2 → 4 * F ≤ 2 * 9 → False) :=
  ⟨spec14_k5_euler_nonplanar, spec14_k33_euler_nonplanar⟩

end AxiomaticCircuits
