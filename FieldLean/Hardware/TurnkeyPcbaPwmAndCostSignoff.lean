import FieldLean.Hardware.TurnkeyPcbaBuildAccelerationDrc

set_option autoImplicit false

/-!
# Turnkey 31-Component Dual-Channel PWM Controller & Dynamic Cost-Table Signoff

Zero-axiom single-routing `O(M log M)` certified kernel signoff (`0` axioms, `0` `maxHeartbeats`
overrides) for `sysDualChannelMultiFreqPwm` (`31` COTS components), shared Extended SMT feeder
consolidation savings, and dynamic input catalog cost-table adaptation.
-/

namespace AxiomaticCircuits.TurnkeyPcba

section PwmAndCostSignoff
set_option maxRecDepth 65536

private def optDualPwmSchem : SynthesizedSchematic :=
  let s0 := tkpUnwrapSchemOpt (buildDynSyncBuckCandidate
    { vInMinMv := 9000, vInMaxMv := 13200, vOutTargetMv := 5000
      vOutTolPermille := 35, iLoadMaxMa := 500, vRippleMaxMv := 45, tAmbMaxC := 45 }
    (tkpSku 33) (tkpSku 27) (tkpSku 28) (tkpSku 29) (tkpSku 22) (tkpSku 21) (tkpSku 25)
    (tkpSku 10) (tkpSku 5) (tkpSku 22) (tkpSku 4) (tkpSku 36) (tkpSku 37))
  let s1 := glueStageMultiNetOntoSchematic "S1"
    "Turnkey Multi-Channel Mixed-Signal & LinCMOS PWM Industrial Controller"
    s0 ["J_OUT"] (tkpTmr1kCore 5121) ["J_PWR", "C_UDEC"] [(1, 7)]
  let ch2 := tkpUnwrapSchemOpt (buildDynTimerChannelCoreCandidate 5121
    { vInMinMv := 4800, vInMaxMv := 5200, vLogicMv := 5000
      fClockHz := 4480, freqTolPermille := 120, iGpioMaxMa := 25, tAmbMaxC := 45 }
    (tkpSku 35) (tkpSku 4) (tkpSku 3) (tkpSku 6) (tkpSku 19) (tkpSku 19)
    (tkpSku 21) (tkpSku 30) (tkpSku 37) (tkpSku 38))
  glueStageMultiNetOntoSchematic "S2"
    "Turnkey Dual-Channel Multi-Frequency LinCMOS PWM Industrial Controller"
    s1 [] ch2 ["J_PWR", "C_UDEC"] [(1, 7)]

private theorem pwm_synth :
    synthesizeComplexSystemWithCatalog verifiedJlcpcbCatalog sysDualChannelMultiFreqPwm = some optDualPwmSchem := rfl
private theorem pwm_drc :
    checkSplitDrcOnlyBool optDualPwmSchem = true := (@Eq.refl Bool true)
private theorem pwm_lvs_col :
    checkSplitLvsColoringBool optDualPwmSchem = true := (@Eq.refl Bool true)
private theorem pwm_lvs_span :
    checkSplitLvsSpanningBool optDualPwmSchem = true := (@Eq.refl Bool true)
private theorem pwm_tail :
    checkSplitTailGatesBool verifiedJlcpcbCatalog sysDualChannelMultiFreqPwm 31 optDualPwmSchem = true := (@Eq.refl Bool true)

private theorem dual_pwm_feeder_consolidation_cert :
    let ch1Parts := verifiedJlcpcbCatalog.filter (fun p => p.lcscPart == "C395572" || p.lcscPart == "C57112")
    let ch2Parts := verifiedJlcpcbCatalog.filter (fun p => p.lcscPart == "C395572" || p.lcscPart == "C22809")
    cumulativeSharedFeederSavings catalogFeederFeeTable
      [partsListTurnkeyCost ch1Parts, partsListTurnkeyCost ch2Parts] = 3000000 ∧
    dynamicCatalogTurnkeyCostMicroUsd (ch1Parts ++ ch2Parts) + 3000000 =
      dynamicCatalogTurnkeyCostMicroUsd ch1Parts + dynamicCatalogTurnkeyCostMicroUsd ch2Parts :=
  ⟨(@Eq.refl Nat 3000000), rfl⟩

/-- Boolean witness checking dynamic input-catalog BOM & turnkey-cost adaptation on `1.59 kHz` Sallen-Key AFE. -/
def checkDynamicInputCostAdaptationBool : Bool :=
  let afeSys : SystemGraphSpec :=
    .baseBoard (.analogAfeBoard
      { afeKind := .sallenKeyLowPass2ndOrder, fCharHz := 1592, z0Ohm := 10000
        attenPermille := 1000, tolPermille := 120, vSupplyMv := 3300 })
  match synthesizeComplexSystemWithCatalog verifiedJlcpcbCatalog afeSys,
        synthesizeComplexSystemWithCatalog repricedPrecisionTestCatalog afeSys with
  | some sStd, some sRepriced =>
    !(sStd.components.any (fun c => c.part.lcscPart == "C107381")) &&
    sRepriced.components.any (fun c => c.part.lcscPart == "C107381") &&
    decide (schemDynamicTurnkeyCostMicroUsd sRepriced < schemDynamicTurnkeyCostMicroUsd sStd)
  | _, _ => false

private theorem dynamic_input_cost_adaptation_cert :
    checkDynamicInputCostAdaptationBool = true := (@Eq.refl Bool true)

/-- **Theorem TKP-X7 (`complexDualChannelPwm_industry_verified_and_feeder_savings`)**:
    Kernel-verified (`0` axioms, `0` `maxHeartbeats`) proof that `sysDualChannelMultiFreqPwm`
    (`31` COTS components) compiles end-to-end, saves `$3.00` in shared Extended feeder setup,
    and adapts BOM selection under repriced input catalogs. -/
theorem complexDualChannelPwm_industry_verified_and_feeder_savings :
    (compileComplexSystemWithCatalog verifiedJlcpcbCatalog sysDualChannelMultiFreqPwm).isSome = true ∧
    bundleHasMinPlacedCompsBool 31 (compileComplexSystemWithCatalog verifiedJlcpcbCatalog sysDualChannelMultiFreqPwm) = true ∧
    (let ch1Parts := verifiedJlcpcbCatalog.filter (fun p => p.lcscPart == "C395572" || p.lcscPart == "C57112")
     let ch2Parts := verifiedJlcpcbCatalog.filter (fun p => p.lcscPart == "C395572" || p.lcscPart == "C22809")
     cumulativeSharedFeederSavings catalogFeederFeeTable
       [partsListTurnkeyCost ch1Parts, partsListTurnkeyCost ch2Parts] = 3000000 ∧
     dynamicCatalogTurnkeyCostMicroUsd (ch1Parts ++ ch2Parts) + 3000000 =
       dynamicCatalogTurnkeyCostMicroUsd ch1Parts + dynamicCatalogTurnkeyCostMicroUsd ch2Parts) ∧
    checkDynamicInputCostAdaptationBool = true :=
  let hPwm := unified_fast_all_gates_certifies_compile_fourWay verifiedJlcpcbCatalog
    sysDualChannelMultiFreqPwm optDualPwmSchem 31 pwm_synth pwm_drc pwm_lvs_col pwm_lvs_span pwm_tail
  ⟨hPwm.1, hPwm.2.1, dual_pwm_feeder_consolidation_cert, dynamic_input_cost_adaptation_cert⟩

end PwmAndCostSignoff

end AxiomaticCircuits.TurnkeyPcba
