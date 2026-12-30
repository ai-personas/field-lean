import FieldLean.Hardware.TurnkeyPcbaBuildAccelerationDrc

set_option autoImplicit false

/-!
# Turnkey 41-Component Dual-Rail Mixed-Signal Sensor DAQ Kernel Signoff

Zero-axiom single-routing `O(M log M)` certified kernel signoff (`0` axioms, `0` `maxHeartbeats`
overrides) for `sysDualRailMixedSignalDaq` (`41` COTS components across 4 power, low-noise
ESR-damped LDO, analog AFE, and LinCMOS PWM stages, retaining full Buck `C_OUT1 + C_OUT2` bulk bank).
-/

namespace AxiomaticCircuits.TurnkeyPcba

section DaqSystemSignoff
set_option maxRecDepth 65536

private def optDaqSchem : SynthesizedSchematic :=
  let s0 := tkpUnwrapSchemOpt (buildDynSyncBuckCandidate
    { vInMinMv := 9000, vInMaxMv := 13200, vOutTargetMv := 5000
      vOutTolPermille := 35, iLoadMaxMa := 600, vRippleMaxMv := 45, tAmbMaxC := 45 }
    (tkpSku 33) (tkpSku 27) (tkpSku 28) (tkpSku 29) (tkpSku 22) (tkpSku 21) (tkpSku 24)
    (tkpSku 10) (tkpSku 5) (tkpSku 22) (tkpSku 4) (tkpSku 36) (tkpSku 37))
  let sub1 := tkpUnwrapSchemOpt (buildDynSubLdoPostCandidate
    { vInMinMv := 4800, vInMaxMv := 5200, vOutTargetMv := 3300
      vOutTolPermille := 25, iLoadMaxMa := 150, vRippleMaxMv := 15, tAmbMaxC := 45 }
    (tkpSku 31) (tkpSku 21) (tkpSku 39) (tkpSku 22) (tkpSku 37))
  let s1 := glueStageMultiNetOntoSchematic "S1"
    "Turnkey Dual-Rail Cascaded Buck + Low-Noise LDO Power System" s0 ["J_OUT"] sub1 [] [(1, 7)]
  let s2 := glueStageMultiNetOntoSchematic "S2"
    "Turnkey Dual-Rail Regulated Power + Precision Analog Sensor AFE System" s1 ["S1_J_OUT"] tkpSkAfe1k6 ["J_PWR", "C_DEC2"] [(1, 20)]
  glueStageMultiNetOntoSchematic "S3"
    "Turnkey Dual-Rail Mixed-Signal Sensor DAQ & LinCMOS PWM Controller"
    s2 [] (tkpTmr1kCore 5121) ["J_PWR", "C_UDEC"] [(1, 7)]

private theorem daq_synth :
    synthesizeComplexSystemWithCatalog verifiedJlcpcbCatalog sysDualRailMixedSignalDaq = some optDaqSchem := rfl
private theorem daq_drc :
    checkSplitDrcOnlyBool optDaqSchem = true := (@Eq.refl Bool true)
private theorem daq_lvs_col :
    checkSplitLvsColoringBool optDaqSchem = true := (@Eq.refl Bool true)
private theorem daq_lvs_span :
    checkSplitLvsSpanningBool optDaqSchem = true := (@Eq.refl Bool true)
private theorem daq_tail :
    checkSplitTailGatesBool verifiedJlcpcbCatalog sysDualRailMixedSignalDaq 41 optDaqSchem = true := (@Eq.refl Bool true)

/-- Zero-axiom end-to-end compilation and 41-component signoff certificate for `sysDualRailMixedSignalDaq`. -/
theorem dualRailMixedSignalDaq_industry_signoff_verified :
    (compileComplexSystemWithCatalog verifiedJlcpcbCatalog sysDualRailMixedSignalDaq).isSome = true ∧
    bundleHasMinPlacedCompsBool 41 (compileComplexSystemWithCatalog verifiedJlcpcbCatalog sysDualRailMixedSignalDaq) = true :=
  let h := unified_fast_all_gates_certifies_compile_fourWay verifiedJlcpcbCatalog sysDualRailMixedSignalDaq
    optDaqSchem 41 daq_synth daq_drc daq_lvs_col daq_lvs_span daq_tail
  ⟨h.1, h.2.1⟩

end DaqSystemSignoff

end AxiomaticCircuits.TurnkeyPcba
