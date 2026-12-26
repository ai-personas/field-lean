# Formal Hardware & SoC Specifications (`FieldLean/Hardware/Specs/`)

Three shared IR bases (`PcbTileIrBase`, `TracedRtlIrBase`, `SyncStreamIrBase`) and `15` formal mixed-signal, power, RF, RV32I, and 3D-IC SoC specifications (`21,379` audited constants, `98,501` edges, `0` axioms).

- **Aggregate Metrics (`18` Lean files):** `17,492` lines · `260` public theorems · `271` private theorems · `589` definitions/structures · **`0` axioms**
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

| Canonical Lean File | Lines | Public Thms | Private Thms | Defs | Overview |
| :--- | :---: | :---: | :---: | :---: | :--- |
| [`AnalogAiAccelerator1M.lean`](../../../FieldLean/Hardware/Specs/AnalogAiAccelerator1M.lean) | `386` | `8` | `4` | `6` | Formal Lean 4 Hardware Requirement Specification: 1,048,576-Parameter (1M-Param) Analog AI Accelerator… |
| [`BiomedicalEcgAiSoc.lean`](../../../FieldLean/Hardware/Specs/BiomedicalEcgAiSoc.lean) | `469` | `7` | `6` | `11` | Open Compositional Hardware Graph IR Specification 1: Wearable Biomedical ECG Sensor + `60 Hz` Tow-Thomas… |
| [`ComplexSpefGf5FoundrySoc.lean`](../../../FieldLean/Hardware/Specs/ComplexSpefGf5FoundrySoc.lean) | `1,336` | `11` | `1` | `61` | Multi-System Synchronous RTL + Mixed-Signal Foundry SoC Specification (`Spec 13`): `125 MHz` `16-Sink`… |
| [`CordicSvpwmFocSoc.lean`](../../../FieldLean/Hardware/Specs/CordicSvpwmFocSoc.lean) | `616` | `10` | `0` | `19` | Synchronous RTL + Mixed-Signal SoC Graph IR Specification 2: `100 MHz` `8-Stage` Unrolled `CORDIC` +… |
| [`DdcSdrRadarBasebandSoc.lean`](../../../FieldLean/Hardware/Specs/DdcSdrRadarBasebandSoc.lean) | `314` | `6` | `1` | `15` | Synchronous RTL + Mixed-Signal SoC Graph IR Specification 3: `125 MHz` Quadrature Digital Down-Converter… |
| [`DigitalPidDabMicrogridSoc.lean`](../../../FieldLean/Hardware/Specs/DigitalPidDabMicrogridSoc.lean) | `427` | `8` | `0` | `14` | Synchronous RTL + Mixed-Signal SoC Graph IR Specification 4: `80 MHz` Retimed Digital `PID` (`Kogge-Stone` +… |
| [`EvZvsLlc3Kw2.lean`](../../../FieldLean/Hardware/Specs/EvZvsLlc3Kw2.lean) | `367` | `6` | `2` | `5` | Formal Lean 4 Hardware Requirement Specification: 3,200 W (3.2 kW) 800V EV Zonal Converter `800 V_DC` EV… |
| [`FocMotorDriveBms.lean`](../../../FieldLean/Hardware/Specs/FocMotorDriveBms.lean) | `347` | `4` | `7` | `7` | Open Compositional Hardware Graph IR Specification 2: `48 V` `3-Phase` Clarke-Park FOC BLDC Motor Drive +… |
| [`KurokawaYeeCauerBistSoc.lean`](../../../FieldLean/Hardware/Specs/KurokawaYeeCauerBistSoc.lean) | `2,002` | `15` | `23` | `76` | Multi-System Synchronous RF / Phased-Array & Non-Planar Foundry SoC Specification (`Spec 14`): `250 MHz`… |
| [`PcbTileIrBase.lean`](../../../FieldLean/Hardware/Specs/PcbTileIrBase.lean) | `367` | `4` | `2` | `19` | Shared Formal Hardware Specification IR Base for Module 187 (`spec_m187_ir_base.lean`) Provides the single… |
| [`Rv32iEdgeAiBiomedicalSoc.lean`](../../../FieldLean/Hardware/Specs/Rv32iEdgeAiBiomedicalSoc.lean) | `1,138` | `8` | `25` | `27` | Synchronous RTL + Mixed-Signal SoC Graph IR Specification 1: `50 MHz` Forwarding `RV32I` Controller +… |
| [`SdrRfTransceiver.lean`](../../../FieldLean/Hardware/Specs/SdrRfTransceiver.lean) | `446` | `4` | `8` | `11` | Open Compositional Hardware Graph IR Specification 3: Quadrature Software-Defined Radio (`I/Q` Parallel… |
| [`Smps1Kw400vTo48v.lean`](../../../FieldLean/Hardware/Specs/Smps1Kw400vTo48v.lean) | `335` | `5` | `4` | `4` | Formal Lean 4 Hardware Requirement Specification: 1,000 W (1 kW) Isolated SMPS `230 V_AC` -> `400 V_DC`… |
| [`SolarMpptDabMicrogrid.lean`](../../../FieldLean/Hardware/Specs/SolarMpptDabMicrogrid.lean) | `415` | `4` | `10` | `9` | Open Compositional Hardware Graph IR Specification 4: Bidirectional Solar MPPT Boost + `d = 1/4`… |
| [`SyncStreamIrBase.lean`](../../../FieldLean/Hardware/Specs/SyncStreamIrBase.lean) | `821` | `12` | `4` | `43` | Shared M189 Synchronous RTL + Mixed-Signal SoC Graph IR Base Factors out the 18 shared M189 SoC… |
| [`ThreeDicThueMorseCloakedSoc.lean`](../../../FieldLean/Hardware/Specs/ThreeDicThueMorseCloakedSoc.lean) | `5,812` | `132` | `146` | `226` | Shared Private `m177_CommRingCore` Ring Helpers (Deduplicated Across `S42`–`S50`) |
| [`TracedRtlIrBase.lean`](../../../FieldLean/Hardware/Specs/TracedRtlIrBase.lean) | `1,630` | `11` | `22` | `33` | Shared Base for M188 Universal Compositional Hardware Graph IR Specifications Factors out the 13 shared IR… |
| [`ZobelRfAfe.lean`](../../../FieldLean/Hardware/Specs/ZobelRfAfe.lean) | `264` | `5` | `6` | `3` | Formal Lean 4 Hardware Requirement Specification: 100 Ohm Precision Zobel Sensor & RF AFE… |
