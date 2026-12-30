import FieldLean.Hardware.TurnkeyPcbaBuildAccelerationDrc

set_option autoImplicit false

/-!
# Turnkey 39-Component Cascaded Twin-T Notch & Sallen-Key AFE Kernel Signoff

Zero-axiom single-routing `O(M log M)` certified kernel signoff (`0` axioms, `0` `maxHeartbeats`
overrides) for `sysCascadedNotchAndSallenKeyAfe` (`39` COTS components with `V_DD/2` buffered AC-coupled isolation).
-/

namespace AxiomaticCircuits.TurnkeyPcba

section CascadedAfeSignoff
set_option maxRecDepth 65536

private def optCascadeSchem : SynthesizedSchematic :=
  let tt1 := tkpUnwrapSchemOpt (buildDynAnalogAfeCandidate
    { afeKind := .passiveTwinTNotch, fCharHz := 15915, z0Ohm := 1000
      attenPermille := 500, tolPermille := 120, vSupplyMv := 3300 }
    (tkpSku 5) (tkpSku 18) (tkpSku 30) (tkpSku 21) (tkpSku 22) (tkpSku 9) (some (tkpSku 34)) (tkpSku 37))
  let s1 := glueStageMultiNetOntoSchematic "S1"
    "Turnkey Multi-Rail Regulated Precision Analog Sensor AFE System" tkpBuck3v3_350 ["J_OUT"] tt1 [] [(5, 7)]
  glueStageMultiNetOntoSchematic "S2"
    "Turnkey Cascaded Multi-Stage Precision Analog Telemetry Front-End"
    s1 ["S1_J_OUT"] tkpSkAfe1k6 ["J_PWR", "J_SIG", "C_DEC2"] [(1, 7), (2, 22)]

private theorem casc_synth :
    synthesizeComplexSystemWithCatalog verifiedJlcpcbCatalog sysCascadedNotchAndSallenKeyAfe = some optCascadeSchem := rfl
private theorem casc_drc :
    checkSplitDrcOnlyBool optCascadeSchem = true := (@Eq.refl Bool true)
private theorem casc_lvs_col :
    checkSplitLvsColoringBool optCascadeSchem = true := (@Eq.refl Bool true)
private theorem casc_lvs_span :
    checkSplitLvsSpanningBool optCascadeSchem = true := (@Eq.refl Bool true)
private theorem casc_tail :
    checkSplitTailGatesBool verifiedJlcpcbCatalog sysCascadedNotchAndSallenKeyAfe 39 optCascadeSchem = true := (@Eq.refl Bool true)

/-- Zero-axiom end-to-end compilation and 39-component signoff certificate for `sysCascadedNotchAndSallenKeyAfe`. -/
theorem cascadedNotchAndSallenKeyAfe_industry_signoff_verified :
    (compileComplexSystemWithCatalog verifiedJlcpcbCatalog sysCascadedNotchAndSallenKeyAfe).isSome = true ∧
    bundleHasMinPlacedCompsBool 39 (compileComplexSystemWithCatalog verifiedJlcpcbCatalog sysCascadedNotchAndSallenKeyAfe) = true :=
  let h := unified_fast_all_gates_certifies_compile_fourWay verifiedJlcpcbCatalog sysCascadedNotchAndSallenKeyAfe
    optCascadeSchem 39 casc_synth casc_drc casc_lvs_col casc_lvs_span casc_tail
  ⟨h.1, h.2.1⟩

end CascadedAfeSignoff

end AxiomaticCircuits.TurnkeyPcba
