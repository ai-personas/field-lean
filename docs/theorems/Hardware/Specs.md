# Formal Hardware & SoC Specifications (`FieldLean/Hardware/Specs/`)

Three shared IR bases (`PcbTileIrBase`, `TracedRtlIrBase`, `SyncStreamIrBase`) and `15` formal mixed-signal, power, RF, RV32I, and 3D-IC SoC specifications (`18,134` audited constants, `114,402` edges, `0` axioms; [RTL/STA/SoC Manuscript](../../../papers/latex/hardware_coalgebraic_rtl_sta_cts_and_traced_mixed_signal_socs.tex) · [COTS/PCB Manuscript](../../../papers/latex/hardware_monoidal_cots_stock_and_zero_drc_pcb_gerber_compiler.tex) · [3D-IC Manuscript](../../../papers/latex/synthesis_3dic_thue_morse_tsv_and_topological_foundry_bridge.tex)).

- **Aggregate Metrics (`18` Lean files):** `16,480` lines · `260` public theorems · `111` private theorems · `586` definitions/structures · **`0` axioms**
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

| Canonical Lean File | Lines | Public Thms | Private Thms | Defs | Overview |
| :--- | :---: | :---: | :---: | :---: | :--- |
| [`AnalogAiAccelerator1M.lean`](../../../FieldLean/Hardware/Specs/AnalogAiAccelerator1M.lean) | `342` | `8` | `0` | `6` | Formal Lean 4 Hardware Requirement Specification: 1,048,576-Parameter (1M-Param) Analog AI Accelerator… |
| [`BiomedicalEcgAiSoc.lean`](../../../FieldLean/Hardware/Specs/BiomedicalEcgAiSoc.lean) | `407` | `7` | `0` | `11` | Open Compositional Hardware Graph IR Specification 1: Wearable Biomedical ECG Sensor + `60 Hz` Tow-Thomas… |
| [`ComplexSpefGf5FoundrySoc.lean`](../../../FieldLean/Hardware/Specs/ComplexSpefGf5FoundrySoc.lean) | `1,364` | `11` | `1` | `59` | Multi-System Synchronous RTL + Mixed-Signal Foundry SoC Specification (`Spec 13`): `125 MHz` `16-Sink`… |
| [`CordicSvpwmFocSoc.lean`](../../../FieldLean/Hardware/Specs/CordicSvpwmFocSoc.lean) | `616` | `10` | `0` | `19` | Synchronous RTL + Mixed-Signal SoC Graph IR Specification 2: `100 MHz` `8-Stage` Unrolled `CORDIC` +… |
| [`DdcSdrRadarBasebandSoc.lean`](../../../FieldLean/Hardware/Specs/DdcSdrRadarBasebandSoc.lean) | `314` | `6` | `1` | `15` | Synchronous RTL + Mixed-Signal SoC Graph IR Specification 3: `125 MHz` Quadrature Digital Down-Converter… |
| [`DigitalPidDabMicrogridSoc.lean`](../../../FieldLean/Hardware/Specs/DigitalPidDabMicrogridSoc.lean) | `427` | `8` | `0` | `14` | Synchronous RTL + Mixed-Signal SoC Graph IR Specification 4: `80 MHz` Retimed Digital `PID` (`Kogge-Stone` +… |
| [`EvZvsLlc3Kw2.lean`](../../../FieldLean/Hardware/Specs/EvZvsLlc3Kw2.lean) | `337` | `6` | `0` | `5` | Formal Lean 4 Hardware Requirement Specification: 3,200 W (3.2 kW) 800V EV Zonal Converter `800 V_DC` EV… |
| [`FocMotorDriveBms.lean`](../../../FieldLean/Hardware/Specs/FocMotorDriveBms.lean) | `292` | `4` | `0` | `7` | Open Compositional Hardware Graph IR Specification 2: `48 V` `3-Phase` Clarke-Park FOC BLDC Motor Drive +… |
| [`KurokawaYeeCauerBistSoc.lean`](../../../FieldLean/Hardware/Specs/KurokawaYeeCauerBistSoc.lean) | `1,906` | `15` | `3` | `74` | Multi-System Synchronous RF / Phased-Array & Non-Planar Foundry SoC Specification (`Spec 14`): `250 MHz`… |
| [`PcbTileIrBase.lean`](../../../FieldLean/Hardware/Specs/PcbTileIrBase.lean) | `367` | `5` | `0` | `19` | Shared Formal Hardware Specification IR Base for Module 187 (`spec_m187_ir_base.lean`) Provides the single… |
| [`Rv32iEdgeAiBiomedicalSoc.lean`](../../../FieldLean/Hardware/Specs/Rv32iEdgeAiBiomedicalSoc.lean) | `1,135` | `8` | `24` | `27` | Synchronous RTL + Mixed-Signal SoC Graph IR Specification 1: `50 MHz` Forwarding `RV32I` Controller +… |
| [`SdrRfTransceiver.lean`](../../../FieldLean/Hardware/Specs/SdrRfTransceiver.lean) | `405` | `4` | `1` | `11` | Open Compositional Hardware Graph IR Specification 3: Quadrature Software-Defined Radio (`I/Q` Parallel… |
| [`Smps1Kw400vTo48v.lean`](../../../FieldLean/Hardware/Specs/Smps1Kw400vTo48v.lean) | `310` | `5` | `0` | `4` | Formal Lean 4 Hardware Requirement Specification: 1,000 W (1 kW) Isolated SMPS `230 V_AC` -> `400 V_DC`… |
| [`SolarMpptDabMicrogrid.lean`](../../../FieldLean/Hardware/Specs/SolarMpptDabMicrogrid.lean) | `340` | `4` | `0` | `9` | Open Compositional Hardware Graph IR Specification 4: Bidirectional Solar MPPT Boost + `d = 1/4`… |
| [`SyncStreamIrBase.lean`](../../../FieldLean/Hardware/Specs/SyncStreamIrBase.lean) | `839` | `13` | `3` | `43` | Shared M189 Synchronous RTL + Mixed-Signal SoC Graph IR Base Factors out the 18 shared M189 SoC… |
| [`ThreeDicThueMorseCloakedSoc.lean`](../../../FieldLean/Hardware/Specs/ThreeDicThueMorseCloakedSoc.lean) | `5,260` | `129` | `61` | `227` | Shared Private `m177_CommRingCore` Ring Helpers (Deduplicated Across `S42`–`S50`) |
| [`TracedRtlIrBase.lean`](../../../FieldLean/Hardware/Specs/TracedRtlIrBase.lean) | `1,577` | `12` | `16` | `33` | Shared Base for M188 Universal Compositional Hardware Graph IR Specifications Factors out the 13 shared IR… |
| [`ZobelRfAfe.lean`](../../../FieldLean/Hardware/Specs/ZobelRfAfe.lean) | `242` | `5` | `1` | `3` | Formal Lean 4 Hardware Requirement Specification: 100 Ohm Precision Zobel Sensor & RF AFE… |
