import FieldLean.Hardware.TurnkeyPcbaBuildAccelerationDrc

set_option autoImplicit false

/-!
# Turnkey Canonical Base `SystemGraphSpec` 7-Gate Industry Signoff Certificates

Zero-axiom single-routing `O(M log M)` certified kernel signoff (`0` axioms, `0` `maxHeartbeats`
overrides) verifying all 7 canonical base `SystemGraphSpec` configurations (`TKP-X5`) against
`verifiedJlcpcbCatalog`, and exporting dual compile + `synthesizeAndRouteTurnkeyBoard` certificates
for the 3 shared power boards so `TurnkeyPcbaSystemSignoff` performs zero duplicate reductions!
-/

namespace AxiomaticCircuits.TurnkeyPcba

section BaseSystemSignoffCertificates
set_option maxRecDepth 65536

private def checkSmallBaseUnifiedDualBool (cat : List OrderableCotsPart) (spec : BoardRequirementSpec) : Bool :=
  match synthesizeComplexSystemWithCatalog cat (.baseBoard spec) with
  | none => false
  | some schem =>
    decide (synthesizeBoardSchematic spec = some schem) &&
    checkSingleRoutingUnifiedSignoffBool cat (.baseBoard spec) 1 schem

private theorem dual_isSome_of_smallBaseUnified (cat : List OrderableCotsPart) (spec : BoardRequirementSpec)
    (hOk : checkSmallBaseUnifiedDualBool cat spec = true) :
    (compileComplexSystemWithCatalog cat (.baseBoard spec)).isSome = true ∧
    (synthesizeAndRouteTurnkeyBoard spec).isSome = true := by
  unfold checkSmallBaseUnifiedDualBool at hOk
  cases hs : synthesizeComplexSystemWithCatalog cat (.baseBoard spec) with
  | none => rw [hs] at hOk; exact nomatch hOk
  | some schem =>
    rw [hs] at hOk; dsimp only at hOk
    have ⟨hEqBase, hUni⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hOk
    have hComp := unified_fast_all_gates_certifies_compile cat (.baseBoard spec) schem 1 hs hUni
    have hBaseSynth : synthesizeBoardSchematic spec = some schem := of_decide_eq_true hEqBase
    exact ⟨hComp.1, synthesizeAndRoute_isSome_of_industry_signoff spec schem hBaseSynth hComp.2.2.1⟩

private def checkSmallBaseUnifiedBool (cat : List OrderableCotsPart) (spec : BoardRequirementSpec) : Bool :=
  match synthesizeComplexSystemWithCatalog cat (.baseBoard spec) with
  | none => false
  | some schem => checkSingleRoutingUnifiedSignoffBool cat (.baseBoard spec) 1 schem

private theorem compile_isSome_of_smallBaseUnified (cat : List OrderableCotsPart) (spec : BoardRequirementSpec)
    (hOk : checkSmallBaseUnifiedBool cat spec = true) :
    (compileComplexSystemWithCatalog cat (.baseBoard spec)).isSome = true := by
  unfold checkSmallBaseUnifiedBool at hOk
  cases hs : synthesizeComplexSystemWithCatalog cat (.baseBoard spec) with
  | none => rw [hs] at hOk; exact nomatch hOk
  | some schem =>
    rw [hs] at hOk; dsimp only at hOk
    exact (unified_fast_all_gates_certifies_compile cat (.baseBoard spec) schem 1 hs hOk).1

/-- Canonical 30-component Powered Sallen-Key schematic witness (`verifiedJlcpcbCatalog`). -/
def optBasePskSchem : SynthesizedSchematic :=
  composePoweredSchematics
    "Turnkey Integrated Regulated-Power + Precision Analog Sensor AFE System"
    .archPoweredSallenKeySystem tkpBuck3v3_350 7 tkpSkAfe1k6 1

private theorem base_psk_synth :
    synthesizeComplexSystemWithCatalog verifiedJlcpcbCatalog (.baseBoard specPoweredSallenKey1k6Hz) = some optBasePskSchem := rfl
private theorem base_psk_drc :
    checkSplitDrcOnlyBool optBasePskSchem = true := (@Eq.refl Bool true)
private theorem base_psk_lvs :
    checkSplitCertLvsOnlyBool optBasePskSchem = true := (@Eq.refl Bool true)
private theorem base_psk_tail :
    checkSplitTailGatesBool verifiedJlcpcbCatalog (.baseBoard specPoweredSallenKey1k6Hz) 30 optBasePskSchem = true := (@Eq.refl Bool true)

/-- Reusable 7-gate + proof-based physics signoff certificate for `optBasePskSchem`. -/
theorem base_powered_sk_compile_and_signoff :
    (compileComplexSystemWithCatalog verifiedJlcpcbCatalog (.baseBoard specPoweredSallenKey1k6Hz)).isSome = true ∧
    checkIndustryAboveAndBeyondSignoffBool (placeAndRoutePcbaBoard optBasePskSchem) = true :=
  let h := unified_fast_all_gates_certifies_compile_split verifiedJlcpcbCatalog
    (.baseBoard specPoweredSallenKey1k6Hz) optBasePskSchem 30 base_psk_synth base_psk_drc base_psk_lvs base_psk_tail
  ⟨h.1, h.2.2.1⟩

/-- Canonical 24-component Regulated CMOS 1 kHz Timer schematic witness (`verifiedJlcpcbCatalog`). -/
def optBaseTmrSchem : SynthesizedSchematic :=
  let ps := tkpUnwrapSchemOpt (buildDynSyncBuckCandidate
    { vInMinMv := 9000, vInMaxMv := 13200, vOutTargetMv := 5000
      vOutTolPermille := 35, iLoadMaxMa := 55, vRippleMaxMv := 45, tAmbMaxC := 45 }
    (tkpSku 33) (tkpSku 27) (tkpSku 28) (tkpSku 29) (tkpSku 22) (tkpSku 21) (tkpSku 25)
    (tkpSku 10) (tkpSku 5) (tkpSku 22) (tkpSku 4) (tkpSku 36) (tkpSku 37))
  let tc := tkpUnwrapSchemOpt (buildDynTimerChannelCoreCandidate 5121
    { vInMinMv := 9000, vInMaxMv := 13200, vLogicMv := 5000
      fClockHz := 1000, freqTolPermille := 120, iGpioMaxMa := 25, tAmbMaxC := 45 }
    (tkpSku 35) (tkpSku 4) (tkpSku 5) (tkpSku 11) (tkpSku 19) (tkpSku 19)
    (tkpSku 21) (tkpSku 30) (tkpSku 37) (tkpSku 38))
  composePoweredSchematics
    "Turnkey Regulated CMOS Precision Clock/PWM & Protected GPIO Logic Board"
    .archRegulatedCmosTimerIo ps 7 tc 1

private theorem base_tmr_synth :
    synthesizeComplexSystemWithCatalog verifiedJlcpcbCatalog (.baseBoard specDigitalTimer1kHzIo) = some optBaseTmrSchem := rfl
private theorem base_tmr_drc :
    checkSplitDrcOnlyBool optBaseTmrSchem = true := (@Eq.refl Bool true)
private theorem base_tmr_lvs :
    checkSplitCertLvsOnlyBool optBaseTmrSchem = true := (@Eq.refl Bool true)
private theorem base_tmr_tail :
    checkSplitTailGatesBool verifiedJlcpcbCatalog (.baseBoard specDigitalTimer1kHzIo) 24 optBaseTmrSchem = true := (@Eq.refl Bool true)

/-- Reusable 7-gate + proof-based physics signoff certificate for `optBaseTmrSchem`. -/
theorem base_digital_tmr_compile_and_signoff :
    (compileComplexSystemWithCatalog verifiedJlcpcbCatalog (.baseBoard specDigitalTimer1kHzIo)).isSome = true ∧
    checkIndustryAboveAndBeyondSignoffBool (placeAndRoutePcbaBoard optBaseTmrSchem) = true :=
  let h := unified_fast_all_gates_certifies_compile_split verifiedJlcpcbCatalog
    (.baseBoard specDigitalTimer1kHzIo) optBaseTmrSchem 24 base_tmr_synth base_tmr_drc base_tmr_lvs base_tmr_tail
  ⟨h.1, h.2.2.1⟩

private theorem base_sm1 : checkSmallBaseUnifiedDualBool verifiedJlcpcbCatalog specLdo5vTo3v3_250ma = true := (@Eq.refl Bool true)
private theorem base_sm2 : checkSmallBaseUnifiedDualBool verifiedJlcpcbCatalog specBuck12vTo5v1a0 = true := (@Eq.refl Bool true)
private theorem base_sm3 : checkSmallBaseUnifiedDualBool verifiedJlcpcbCatalog specBuck12vTo5v1a0Tight = true := (@Eq.refl Bool true)
private theorem base_sm4 : checkSmallBaseUnifiedBool verifiedJlcpcbCatalog specTwinTNotch15k9Hz = true := (@Eq.refl Bool true)
private theorem base_sm5 : checkSmallBaseUnifiedBool verifiedJlcpcbCatalog specBridgedT100Ohm6dB = true := (@Eq.refl Bool true)

/-- Exported dual compile + `synthesizeAndRouteTurnkeyBoard` certificate for the 3.3V LDO board (`0` duplication). -/
theorem base_ldo_dual_verified :
    (compileComplexSystemWithCatalog verifiedJlcpcbCatalog (.baseBoard specLdo5vTo3v3_250ma)).isSome = true ∧
    (synthesizeAndRouteTurnkeyBoard specLdo5vTo3v3_250ma).isSome = true :=
  dual_isSome_of_smallBaseUnified verifiedJlcpcbCatalog specLdo5vTo3v3_250ma base_sm1

/-- Exported dual compile + `synthesizeAndRouteTurnkeyBoard` certificate for the 5.0V Basic-1% Buck board (`0` duplication). -/
theorem base_buck_dual_verified :
    (compileComplexSystemWithCatalog verifiedJlcpcbCatalog (.baseBoard specBuck12vTo5v1a0)).isSome = true ∧
    (synthesizeAndRouteTurnkeyBoard specBuck12vTo5v1a0).isSome = true :=
  dual_isSome_of_smallBaseUnified verifiedJlcpcbCatalog specBuck12vTo5v1a0 base_sm2

/-- Exported dual compile + `synthesizeAndRouteTurnkeyBoard` certificate for the 5.0V Tight-0.1% Buck board (`0` duplication). -/
theorem base_buckT_dual_verified :
    (compileComplexSystemWithCatalog verifiedJlcpcbCatalog (.baseBoard specBuck12vTo5v1a0Tight)).isSome = true ∧
    (synthesizeAndRouteTurnkeyBoard specBuck12vTo5v1a0Tight).isSome = true :=
  dual_isSome_of_smallBaseUnified verifiedJlcpcbCatalog specBuck12vTo5v1a0Tight base_sm3

/-- All 7 canonical base `SystemGraphSpec` configurations verified against `verifiedJlcpcbCatalog`. -/
def allBaseCanonicalBoardSystems : List SystemGraphSpec :=
  [ .baseBoard specLdo5vTo3v3_250ma
  , .baseBoard specBuck12vTo5v1a0
  , .baseBoard specBuck12vTo5v1a0Tight
  , .baseBoard specTwinTNotch15k9Hz
  , .baseBoard specBridgedT100Ohm6dB
  , .baseBoard specPoweredSallenKey1k6Hz
  , .baseBoard specDigitalTimer1kHzIo ]

/-- **Theorem TKP-X5 (`allBaseCanonicalBoards_pass_industry_above_and_beyond_signoff`)**:
    Pulling `verifiedJlcpcbCatalog` as test component & cost input, every canonical base board
    `sys ∈ allBaseCanonicalBoardSystems` synthesizes dynamically and passes all 7
    industry-above-and-beyond signoff gates (`0` axioms). -/
theorem allBaseCanonicalBoards_pass_industry_above_and_beyond_signoff :
    ∀ sys, sys ∈ allBaseCanonicalBoardSystems →
      (compileComplexSystemWithCatalog verifiedJlcpcbCatalog sys).isSome = true := by
  intro sys hMem
  cases hMem with
  | head => exact base_ldo_dual_verified.1
  | tail _ h1 =>
    cases h1 with
    | head => exact base_buck_dual_verified.1
    | tail _ h2 =>
      cases h2 with
      | head => exact base_buckT_dual_verified.1
      | tail _ h3 =>
        cases h3 with
        | head => exact compile_isSome_of_smallBaseUnified verifiedJlcpcbCatalog specTwinTNotch15k9Hz base_sm4
        | tail _ h4 =>
          cases h4 with
          | head => exact compile_isSome_of_smallBaseUnified verifiedJlcpcbCatalog specBridgedT100Ohm6dB base_sm5
          | tail _ h5 =>
            cases h5 with
            | head => exact base_powered_sk_compile_and_signoff.1
            | tail _ h6 =>
              cases h6 with
              | head => exact base_digital_tmr_compile_and_signoff.1
              | tail _ h7 => exact nomatch h7

end BaseSystemSignoffCertificates

end AxiomaticCircuits.TurnkeyPcba
