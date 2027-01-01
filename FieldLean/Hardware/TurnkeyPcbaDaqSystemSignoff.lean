import FieldLean.Hardware.TurnkeyPcbaBuildAccelerationDrc

set_option autoImplicit false

/-!
# Turnkey 41-Component Dual-Rail Mixed-Signal Sensor DAQ Kernel Signoff

Zero-axiom single-routing `O(M log M)` certified kernel signoff (`0` axioms, `0` `maxHeartbeats`
overrides) for `sysDualRailMixedSignalDaq` (`41` COTS components across 4 power, low-noise
ESR-damped LDO, analog AFE, and LinCMOS PWM stages, retaining full Buck `C_OUT1 + C_OUT2` bulk bank),
together with oracle-independent check-only certification of an externally Simulated-Annealing +
2-layer Manhattan Hanan-grid A* routed compact 41-component board (`saCompactDualDaqBoard`:
`48.50 × 55.00 mm = 26.68 cm²`, `-68.3%` area, `-81.6%` wirelength, `1` `B_Cu` jumper, `4.04 mΩ` GND).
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

/-! ## Oracle-Independent Check-Only Certification of Externally SA-Optimized 41-Component `dual_daq` -/

private def zipPlacedComps : List SynthesizedCompInst → List (Int × Int × Rot90) → List PlacedPcbaComp
  | c :: cs, (x, y, r) :: ps => { compInst := c, cxUm := x, cyUm := y, rot := r } :: zipPlacedComps cs ps
  | _, _ => []

/-- Externally Simulated-Annealing 2D compact placement of all 41 `sysDualRailMixedSignalDaq` components
    (`48.50 × 55.00 mm = 26.68 cm²`, produced externally by
    `verification/benchmarks/sa_checkonly_router.py --board dual_daq`, Seed 214). -/
private def saCompactDualDaqPlacedComps : List PlacedPcbaComp :=
  zipPlacedComps optDaqSchem.components
    [
      (35684, 48430, .r90),
      (36013, 38259, .r270),
      (32401, 25779, .r180),
      (39609, 25487, .r180),
      (46000, 26610, .r0),
      (44877, 22988, .r270),
      (40727, 31105, .r0),
      (39830, 35708, .r90),
      (43202, 37069, .r0),
      (35486, 32051, .r270),
      (28118, 32683, .r270),
      (44321, 31955, .r270),
      (46500, 30634, .r270),
      (19557, 44472, .r180),
      (15446, 44361, .r0),
      (31440, 34005, .r270),
      (15339, 29904, .r90),
      (6689, 29706, .r180),
      (2500, 29706, .r180),
      (28365, 16430, .r270),
      (18049, 18614, .r270),
      (11525, 20514, .r0),
      (12173, 14162, .r270),
      (8757, 8246, .r270),
      (8008, 12997, .r180),
      (21985, 16550, .r270),
      (18172, 13737, .r180),
      (15227, 8292, .r0),
      (21981, 12046, .r270),
      (21481, 7046, .r270),
      (23604, 8169, .r270),
      (17422, 3248, .r180),
      (30904, 5969, .r0),
      (20312, 48227, .r90),
      (32087, 41539, .r180),
      (29869, 38821, .r270),
      (29649, 47564, .r90),
      (19755, 41707, .r180),
      (25557, 44972, .r270),
      (24052, 33617, .r0),
      (22596, 38048, .r0)
    ]

/-- Externally SA-placed and 2-layer Manhattan A*-routed 41-component `sysDualRailMixedSignalDaq` board
    (`48.50 × 55.00 mm = 26.68 cm²`, `334.52 mm` total WL,
    `131` `F_Cu` / `1` `B_Cu` traces, `2` signal + `20` GND vias,
    `4.04 mΩ` certified `105°C` parallel GND contact-to-spine resistance,
    `14.07 mΩ` pairwise, `0` calls to `placeAndRoutePcbaBoard`). -/
def saCompactDualDaqBoard : RoutedPcbaBoard :=
  { schem         := optDaqSchem
    boardWUm      := 48500
    boardHUm      := 55000
    placedComps   := saCompactDualDaqPlacedComps
    mountingHoles :=
      [
      { x1 := 1000, y1 := 1000, x2 := 7000, y2 := 7000 },
      { x1 := 41500, y1 := 1000, x2 := 47500, y2 := 7000 },
      { x1 := 41500, y1 := 48000, x2 := 47500, y2 := 54000 },
      { x1 := 1000, y1 := 48000, x2 := 7000, y2 := 54000 }
      ]
    worldPads     :=
      [
      { compIdx := 0, refDes := "J_IN", pinNumber := 1, netId := 1, cxUm := 35684, cyUm := 45890, padWUm := 2400, padHUm := 2400, drillUm := 1300, layerKind := .thtPlated },
      { compIdx := 0, refDes := "J_IN", pinNumber := 2, netId := 0, cxUm := 35684, cyUm := 50970, padWUm := 2400, padHUm := 2400, drillUm := 1300, layerKind := .thtPlated },
      { compIdx := 1, refDes := "F1", pinNumber := 1, netId := 1, cxUm := 36013, cyUm := 39759, padWUm := 1700, padHUm := 1000, drillUm := 0, layerKind := .topSmd },
      { compIdx := 1, refDes := "F1", pinNumber := 2, netId := 2, cxUm := 36013, cyUm := 36759, padWUm := 1700, padHUm := 1000, drillUm := 0, layerKind := .topSmd },
      { compIdx := 2, refDes := "D_TVS", pinNumber := 1, netId := 2, cxUm := 34451, cyUm := 25779, padWUm := 1500, padHUm := 2200, drillUm := 0, layerKind := .topSmd },
      { compIdx := 2, refDes := "D_TVS", pinNumber := 2, netId := 0, cxUm := 30351, cyUm := 25779, padWUm := 1500, padHUm := 2200, drillUm := 0, layerKind := .topSmd },
      { compIdx := 3, refDes := "D_REV", pinNumber := 1, netId := 3, cxUm := 41659, cyUm := 25487, padWUm := 1500, padHUm := 2200, drillUm := 0, layerKind := .topSmd },
      { compIdx := 3, refDes := "D_REV", pinNumber := 2, netId := 2, cxUm := 37559, cyUm := 25487, padWUm := 1500, padHUm := 2200, drillUm := 0, layerKind := .topSmd },
      { compIdx := 4, refDes := "C_IN1", pinNumber := 1, netId := 3, cxUm := 45050, cyUm := 26610, padWUm := 900, padHUm := 1350, drillUm := 0, layerKind := .topSmd },
      { compIdx := 4, refDes := "C_IN1", pinNumber := 2, netId := 0, cxUm := 46950, cyUm := 26610, padWUm := 900, padHUm := 1350, drillUm := 0, layerKind := .topSmd },
      { compIdx := 5, refDes := "C_IN2", pinNumber := 1, netId := 3, cxUm := 44877, cyUm := 23788, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 5, refDes := "C_IN2", pinNumber := 2, netId := 0, cxUm := 44877, cyUm := 22188, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 6, refDes := "U1", pinNumber := 1, netId := 0, cxUm := 39777, cyUm := 29855, padWUm := 600, padHUm := 1000, drillUm := 0, layerKind := .topSmd },
      { compIdx := 6, refDes := "U1", pinNumber := 2, netId := 4, cxUm := 40727, cyUm := 29855, padWUm := 600, padHUm := 1000, drillUm := 0, layerKind := .topSmd },
      { compIdx := 6, refDes := "U1", pinNumber := 3, netId := 3, cxUm := 41677, cyUm := 29855, padWUm := 600, padHUm := 1000, drillUm := 0, layerKind := .topSmd },
      { compIdx := 6, refDes := "U1", pinNumber := 4, netId := 6, cxUm := 41677, cyUm := 32355, padWUm := 600, padHUm := 1000, drillUm := 0, layerKind := .topSmd },
      { compIdx := 6, refDes := "U1", pinNumber := 5, netId := 3, cxUm := 40727, cyUm := 32355, padWUm := 600, padHUm := 1000, drillUm := 0, layerKind := .topSmd },
      { compIdx := 6, refDes := "U1", pinNumber := 6, netId := 5, cxUm := 39777, cyUm := 32355, padWUm := 600, padHUm := 1000, drillUm := 0, layerKind := .topSmd },
      { compIdx := 7, refDes := "C_BST", pinNumber := 1, netId := 5, cxUm := 39830, cyUm := 34908, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 7, refDes := "C_BST", pinNumber := 2, netId := 4, cxUm := 39830, cyUm := 36508, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 8, refDes := "L1", pinNumber := 1, netId := 4, cxUm := 41752, cyUm := 37069, padWUm := 1300, padHUm := 3400, drillUm := 0, layerKind := .topSmd },
      { compIdx := 8, refDes := "L1", pinNumber := 2, netId := 7, cxUm := 44652, cyUm := 37069, padWUm := 1300, padHUm := 3400, drillUm := 0, layerKind := .topSmd },
      { compIdx := 9, refDes := "C_OUT1", pinNumber := 1, netId := 7, cxUm := 35486, cyUm := 33001, padWUm := 1350, padHUm := 900, drillUm := 0, layerKind := .topSmd },
      { compIdx := 9, refDes := "C_OUT1", pinNumber := 2, netId := 0, cxUm := 35486, cyUm := 31101, padWUm := 1350, padHUm := 900, drillUm := 0, layerKind := .topSmd },
      { compIdx := 10, refDes := "C_OUT2", pinNumber := 1, netId := 7, cxUm := 28118, cyUm := 33633, padWUm := 1350, padHUm := 900, drillUm := 0, layerKind := .topSmd },
      { compIdx := 10, refDes := "C_OUT2", pinNumber := 2, netId := 0, cxUm := 28118, cyUm := 31733, padWUm := 1350, padHUm := 900, drillUm := 0, layerKind := .topSmd },
      { compIdx := 11, refDes := "R_FBT", pinNumber := 1, netId := 7, cxUm := 44321, cyUm := 32755, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 11, refDes := "R_FBT", pinNumber := 2, netId := 6, cxUm := 44321, cyUm := 31155, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 12, refDes := "R_FBB", pinNumber := 1, netId := 6, cxUm := 46500, cyUm := 31434, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 12, refDes := "R_FBB", pinNumber := 2, netId := 0, cxUm := 46500, cyUm := 29834, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 13, refDes := "R_LED", pinNumber := 1, netId := 7, cxUm := 20357, cyUm := 44472, padWUm := 800, padHUm := 950, drillUm := 0, layerKind := .topSmd },
      { compIdx := 13, refDes := "R_LED", pinNumber := 2, netId := 8, cxUm := 18757, cyUm := 44472, padWUm := 800, padHUm := 950, drillUm := 0, layerKind := .topSmd },
      { compIdx := 14, refDes := "D_LED", pinNumber := 1, netId := 0, cxUm := 14646, cyUm := 44361, padWUm := 800, padHUm := 950, drillUm := 0, layerKind := .topSmd },
      { compIdx := 14, refDes := "D_LED", pinNumber := 2, netId := 8, cxUm := 16246, cyUm := 44361, padWUm := 800, padHUm := 950, drillUm := 0, layerKind := .topSmd },
      { compIdx := 15, refDes := "S1_C_IN", pinNumber := 1, netId := 7, cxUm := 31440, cyUm := 34805, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 15, refDes := "S1_C_IN", pinNumber := 2, netId := 0, cxUm := 31440, cyUm := 33205, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 16, refDes := "S1_U_LDO", pinNumber := 1, netId := 0, cxUm := 18439, cyUm := 27604, padWUm := 1800, padHUm := 1200, drillUm := 0, layerKind := .topSmd },
      { compIdx := 16, refDes := "S1_U_LDO", pinNumber := 2, netId := 20, cxUm := 18439, cyUm := 29904, padWUm := 1800, padHUm := 1200, drillUm := 0, layerKind := .topSmd },
      { compIdx := 16, refDes := "S1_U_LDO", pinNumber := 3, netId := 7, cxUm := 18439, cyUm := 32204, padWUm := 1800, padHUm := 1200, drillUm := 0, layerKind := .topSmd },
      { compIdx := 16, refDes := "S1_U_LDO", pinNumber := 4, netId := 20, cxUm := 12239, cyUm := 29904, padWUm := 1800, padHUm := 3200, drillUm := 0, layerKind := .topSmd },
      { compIdx := 17, refDes := "S1_R_DAMP", pinNumber := 1, netId := 20, cxUm := 7489, cyUm := 29706, padWUm := 800, padHUm := 950, drillUm := 0, layerKind := .topSmd },
      { compIdx := 17, refDes := "S1_R_DAMP", pinNumber := 2, netId := 21, cxUm := 5889, cyUm := 29706, padWUm := 800, padHUm := 950, drillUm := 0, layerKind := .topSmd },
      { compIdx := 18, refDes := "S1_C_OUT1", pinNumber := 1, netId := 21, cxUm := 3450, cyUm := 29706, padWUm := 900, padHUm := 1350, drillUm := 0, layerKind := .topSmd },
      { compIdx := 18, refDes := "S1_C_OUT1", pinNumber := 2, netId := 0, cxUm := 1550, cyUm := 29706, padWUm := 900, padHUm := 1350, drillUm := 0, layerKind := .topSmd },
      { compIdx := 19, refDes := "S2_J_SIG", pinNumber := 1, netId := 33, cxUm := 28365, cyUm := 18970, padWUm := 2400, padHUm := 2400, drillUm := 1300, layerKind := .thtPlated },
      { compIdx := 19, refDes := "S2_J_SIG", pinNumber := 2, netId := 0, cxUm := 28365, cyUm := 13890, padWUm := 2400, padHUm := 2400, drillUm := 1300, layerKind := .thtPlated },
      { compIdx := 20, refDes := "S2_D_ESD", pinNumber := 1, netId := 0, cxUm := 16999, cyUm := 19564, padWUm := 900, padHUm := 650, drillUm := 0, layerKind := .topSmd },
      { compIdx := 20, refDes := "S2_D_ESD", pinNumber := 2, netId := 20, cxUm := 16999, cyUm := 17664, padWUm := 900, padHUm := 650, drillUm := 0, layerKind := .topSmd },
      { compIdx := 20, refDes := "S2_D_ESD", pinNumber := 3, netId := 33, cxUm := 19099, cyUm := 18614, padWUm := 900, padHUm := 650, drillUm := 0, layerKind := .topSmd },
      { compIdx := 21, refDes := "S2_C_DEC1", pinNumber := 1, netId := 20, cxUm := 10725, cyUm := 20514, padWUm := 800, padHUm := 950, drillUm := 0, layerKind := .topSmd },
      { compIdx := 21, refDes := "S2_C_DEC1", pinNumber := 2, netId := 0, cxUm := 12325, cyUm := 20514, padWUm := 800, padHUm := 950, drillUm := 0, layerKind := .topSmd },
      { compIdx := 22, refDes := "S2_R_VB1", pinNumber := 1, netId := 20, cxUm := 12173, cyUm := 14962, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 22, refDes := "S2_R_VB1", pinNumber := 2, netId := 34, cxUm := 12173, cyUm := 13362, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 23, refDes := "S2_R_VB2", pinNumber := 1, netId := 34, cxUm := 8757, cyUm := 9046, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 23, refDes := "S2_R_VB2", pinNumber := 2, netId := 0, cxUm := 8757, cyUm := 7446, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 24, refDes := "S2_C_VB", pinNumber := 1, netId := 34, cxUm := 8808, cyUm := 12997, padWUm := 800, padHUm := 950, drillUm := 0, layerKind := .topSmd },
      { compIdx := 24, refDes := "S2_C_VB", pinNumber := 2, netId := 0, cxUm := 7208, cyUm := 12997, padWUm := 800, padHUm := 950, drillUm := 0, layerKind := .topSmd },
      { compIdx := 25, refDes := "S2_C_CIN", pinNumber := 1, netId := 33, cxUm := 21985, cyUm := 17500, padWUm := 1350, padHUm := 900, drillUm := 0, layerKind := .topSmd },
      { compIdx := 25, refDes := "S2_C_CIN", pinNumber := 2, netId := 36, cxUm := 21985, cyUm := 15600, padWUm := 1350, padHUm := 900, drillUm := 0, layerKind := .topSmd },
      { compIdx := 26, refDes := "S2_R_BIN", pinNumber := 1, netId := 36, cxUm := 18972, cyUm := 13737, padWUm := 800, padHUm := 950, drillUm := 0, layerKind := .topSmd },
      { compIdx := 26, refDes := "S2_R_BIN", pinNumber := 2, netId := 35, cxUm := 17372, cyUm := 13737, padWUm := 800, padHUm := 950, drillUm := 0, layerKind := .topSmd },
      { compIdx := 27, refDes := "S2_U_AFE", pinNumber := 1, netId := 35, cxUm := 12527, cyUm := 10197, padWUm := 1550, padHUm := 650, drillUm := 0, layerKind := .topSmd },
      { compIdx := 27, refDes := "S2_U_AFE", pinNumber := 2, netId := 35, cxUm := 12527, cyUm := 8927, padWUm := 1550, padHUm := 650, drillUm := 0, layerKind := .topSmd },
      { compIdx := 27, refDes := "S2_U_AFE", pinNumber := 3, netId := 34, cxUm := 12527, cyUm := 7657, padWUm := 1550, padHUm := 650, drillUm := 0, layerKind := .topSmd },
      { compIdx := 27, refDes := "S2_U_AFE", pinNumber := 4, netId := 0, cxUm := 12527, cyUm := 6387, padWUm := 1550, padHUm := 650, drillUm := 0, layerKind := .topSmd },
      { compIdx := 27, refDes := "S2_U_AFE", pinNumber := 5, netId := 38, cxUm := 17927, cyUm := 6387, padWUm := 1550, padHUm := 650, drillUm := 0, layerKind := .topSmd },
      { compIdx := 27, refDes := "S2_U_AFE", pinNumber := 6, netId := 39, cxUm := 17927, cyUm := 7657, padWUm := 1550, padHUm := 650, drillUm := 0, layerKind := .topSmd },
      { compIdx := 27, refDes := "S2_U_AFE", pinNumber := 7, netId := 39, cxUm := 17927, cyUm := 8927, padWUm := 1550, padHUm := 650, drillUm := 0, layerKind := .topSmd },
      { compIdx := 27, refDes := "S2_U_AFE", pinNumber := 8, netId := 20, cxUm := 17927, cyUm := 10197, padWUm := 1550, padHUm := 650, drillUm := 0, layerKind := .topSmd },
      { compIdx := 28, refDes := "S2_R_SK1", pinNumber := 1, netId := 36, cxUm := 21981, cyUm := 12846, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 28, refDes := "S2_R_SK1", pinNumber := 2, netId := 37, cxUm := 21981, cyUm := 11246, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 29, refDes := "S2_R_SK2", pinNumber := 1, netId := 37, cxUm := 21481, cyUm := 7846, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 29, refDes := "S2_R_SK2", pinNumber := 2, netId := 38, cxUm := 21481, cyUm := 6246, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 30, refDes := "S2_C_SK1", pinNumber := 1, netId := 37, cxUm := 23604, cyUm := 8969, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 30, refDes := "S2_C_SK1", pinNumber := 2, netId := 39, cxUm := 23604, cyUm := 7369, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 31, refDes := "S2_C_SK2", pinNumber := 1, netId := 38, cxUm := 18222, cyUm := 3248, padWUm := 800, padHUm := 950, drillUm := 0, layerKind := .topSmd },
      { compIdx := 31, refDes := "S2_C_SK2", pinNumber := 2, netId := 35, cxUm := 16622, cyUm := 3248, padWUm := 800, padHUm := 950, drillUm := 0, layerKind := .topSmd },
      { compIdx := 32, refDes := "S2_J_OUT", pinNumber := 1, netId := 39, cxUm := 28364, cyUm := 5969, padWUm := 2400, padHUm := 2400, drillUm := 1300, layerKind := .thtPlated },
      { compIdx := 32, refDes := "S2_J_OUT", pinNumber := 2, netId := 0, cxUm := 33444, cyUm := 5969, padWUm := 2400, padHUm := 2400, drillUm := 1300, layerKind := .thtPlated },
      { compIdx := 33, refDes := "S3_R_POR", pinNumber := 1, netId := 7, cxUm := 20312, cyUm := 47427, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 33, refDes := "S3_R_POR", pinNumber := 2, netId := 51, cxUm := 20312, cyUm := 49027, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 34, refDes := "S3_R_TMRA", pinNumber := 1, netId := 7, cxUm := 32887, cyUm := 41539, padWUm := 800, padHUm := 950, drillUm := 0, layerKind := .topSmd },
      { compIdx := 34, refDes := "S3_R_TMRA", pinNumber := 2, netId := 52, cxUm := 31287, cyUm := 41539, padWUm := 800, padHUm := 950, drillUm := 0, layerKind := .topSmd },
      { compIdx := 35, refDes := "S3_R_TMRB", pinNumber := 1, netId := 52, cxUm := 29869, cyUm := 39621, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 35, refDes := "S3_R_TMRB", pinNumber := 2, netId := 53, cxUm := 29869, cyUm := 38021, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 36, refDes := "S3_C_TMRC", pinNumber := 1, netId := 53, cxUm := 29649, cyUm := 46764, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 36, refDes := "S3_C_TMRC", pinNumber := 2, netId := 0, cxUm := 29649, cyUm := 48364, padWUm := 950, padHUm := 800, drillUm := 0, layerKind := .topSmd },
      { compIdx := 37, refDes := "S3_C_CONT", pinNumber := 1, netId := 54, cxUm := 20555, cyUm := 41707, padWUm := 800, padHUm := 950, drillUm := 0, layerKind := .topSmd },
      { compIdx := 37, refDes := "S3_C_CONT", pinNumber := 2, netId := 0, cxUm := 18955, cyUm := 41707, padWUm := 800, padHUm := 950, drillUm := 0, layerKind := .topSmd },
      { compIdx := 38, refDes := "S3_U_TMR", pinNumber := 1, netId := 0, cxUm := 27462, cyUm := 47672, padWUm := 650, padHUm := 1550, drillUm := 0, layerKind := .topSmd },
      { compIdx := 38, refDes := "S3_U_TMR", pinNumber := 2, netId := 53, cxUm := 26192, cyUm := 47672, padWUm := 650, padHUm := 1550, drillUm := 0, layerKind := .topSmd },
      { compIdx := 38, refDes := "S3_U_TMR", pinNumber := 3, netId := 55, cxUm := 24922, cyUm := 47672, padWUm := 650, padHUm := 1550, drillUm := 0, layerKind := .topSmd },
      { compIdx := 38, refDes := "S3_U_TMR", pinNumber := 4, netId := 51, cxUm := 23652, cyUm := 47672, padWUm := 650, padHUm := 1550, drillUm := 0, layerKind := .topSmd },
      { compIdx := 38, refDes := "S3_U_TMR", pinNumber := 5, netId := 54, cxUm := 23652, cyUm := 42272, padWUm := 650, padHUm := 1550, drillUm := 0, layerKind := .topSmd },
      { compIdx := 38, refDes := "S3_U_TMR", pinNumber := 6, netId := 53, cxUm := 24922, cyUm := 42272, padWUm := 650, padHUm := 1550, drillUm := 0, layerKind := .topSmd },
      { compIdx := 38, refDes := "S3_U_TMR", pinNumber := 7, netId := 52, cxUm := 26192, cyUm := 42272, padWUm := 650, padHUm := 1550, drillUm := 0, layerKind := .topSmd },
      { compIdx := 38, refDes := "S3_U_TMR", pinNumber := 8, netId := 7, cxUm := 27462, cyUm := 42272, padWUm := 650, padHUm := 1550, drillUm := 0, layerKind := .topSmd },
      { compIdx := 39, refDes := "S3_D_ESD", pinNumber := 1, netId := 0, cxUm := 23102, cyUm := 32567, padWUm := 650, padHUm := 900, drillUm := 0, layerKind := .topSmd },
      { compIdx := 39, refDes := "S3_D_ESD", pinNumber := 2, netId := 7, cxUm := 25002, cyUm := 32567, padWUm := 650, padHUm := 900, drillUm := 0, layerKind := .topSmd },
      { compIdx := 39, refDes := "S3_D_ESD", pinNumber := 3, netId := 55, cxUm := 24052, cyUm := 34667, padWUm := 650, padHUm := 900, drillUm := 0, layerKind := .topSmd },
      { compIdx := 40, refDes := "S3_J_GPIO", pinNumber := 1, netId := 7, cxUm := 18786, cyUm := 38048, padWUm := 1750, padHUm := 1750, drillUm := 1000, layerKind := .thtPlated },
      { compIdx := 40, refDes := "S3_J_GPIO", pinNumber := 2, netId := 55, cxUm := 21326, cyUm := 38048, padWUm := 1750, padHUm := 1750, drillUm := 1000, layerKind := .thtPlated },
      { compIdx := 40, refDes := "S3_J_GPIO", pinNumber := 3, netId := 53, cxUm := 23866, cyUm := 38048, padWUm := 1750, padHUm := 1750, drillUm := 1000, layerKind := .thtPlated },
      { compIdx := 40, refDes := "S3_J_GPIO", pinNumber := 4, netId := 0, cxUm := 26406, cyUm := 38048, padWUm := 1750, padHUm := 1750, drillUm := 1000, layerKind := .thtPlated }
      ]
    traces        :=
      [
      { netId := 6, layer := .topCu, x1Um := 46500, y1Um := 31155, x2Um := 46500, y2Um := 31434, widthUm := 250 },
      { netId := 6, layer := .topCu, x1Um := 41677, y1Um := 31155, x2Um := 41677, y2Um := 32355, widthUm := 250 },
      { netId := 6, layer := .topCu, x1Um := 41677, y1Um := 31155, x2Um := 46500, y2Um := 31155, widthUm := 250 },
      { netId := 5, layer := .topCu, x1Um := 39830, y1Um := 32355, x2Um := 39830, y2Um := 34908, widthUm := 250 },
      { netId := 5, layer := .topCu, x1Um := 39777, y1Um := 32355, x2Um := 39830, y2Um := 32355, widthUm := 250 },
      { netId := 4, layer := .topCu, x1Um := 41752, y1Um := 36508, x2Um := 41752, y2Um := 37069, widthUm := 500 },
      { netId := 4, layer := .topCu, x1Um := 38750, y1Um := 36508, x2Um := 41752, y2Um := 36508, widthUm := 500 },
      { netId := 4, layer := .topCu, x1Um := 40727, y1Um := 29855, x2Um := 40727, y2Um := 31250, widthUm := 500 },
      { netId := 4, layer := .topCu, x1Um := 38750, y1Um := 31250, x2Um := 38750, y2Um := 36508, widthUm := 500 },
      { netId := 4, layer := .topCu, x1Um := 38750, y1Um := 31250, x2Um := 40727, y2Um := 31250, widthUm := 500 },
      { netId := 21, layer := .topCu, x1Um := 3450, y1Um := 29706, x2Um := 5889, y2Um := 29706, widthUm := 250 },
      { netId := 54, layer := .topCu, x1Um := 23652, y1Um := 41707, x2Um := 23652, y2Um := 42272, widthUm := 250 },
      { netId := 54, layer := .topCu, x1Um := 20555, y1Um := 41707, x2Um := 23652, y2Um := 41707, widthUm := 250 },
      { netId := 37, layer := .topCu, x1Um := 21481, y1Um := 7846, x2Um := 21481, y2Um := 8969, widthUm := 250 },
      { netId := 37, layer := .topCu, x1Um := 21981, y1Um := 8969, x2Um := 21981, y2Um := 11246, widthUm := 250 },
      { netId := 37, layer := .topCu, x1Um := 21481, y1Um := 8969, x2Um := 23604, y2Um := 8969, widthUm := 250 },
      { netId := 38, layer := .topCu, x1Um := 17927, y1Um := 6387, x2Um := 18222, y2Um := 6387, widthUm := 250 },
      { netId := 38, layer := .topCu, x1Um := 18222, y1Um := 6246, x2Um := 21481, y2Um := 6246, widthUm := 250 },
      { netId := 38, layer := .topCu, x1Um := 18222, y1Um := 3248, x2Um := 18222, y2Um := 6387, widthUm := 250 },
      { netId := 34, layer := .topCu, x1Um := 12173, y1Um := 12997, x2Um := 12173, y2Um := 13362, widthUm := 250 },
      { netId := 34, layer := .topCu, x1Um := 8757, y1Um := 12997, x2Um := 12173, y2Um := 12997, widthUm := 250 },
      { netId := 34, layer := .topCu, x1Um := 8757, y1Um := 9046, x2Um := 8757, y2Um := 12997, widthUm := 250 },
      { netId := 34, layer := .topCu, x1Um := 9750, y1Um := 7657, x2Um := 12527, y2Um := 7657, widthUm := 250 },
      { netId := 34, layer := .topCu, x1Um := 9750, y1Um := 7657, x2Um := 9750, y2Um := 9046, widthUm := 250 },
      { netId := 34, layer := .topCu, x1Um := 8757, y1Um := 9046, x2Um := 9750, y2Um := 9046, widthUm := 250 },
      { netId := 52, layer := .topCu, x1Um := 29869, y1Um := 41539, x2Um := 31287, y2Um := 41539, widthUm := 250 },
      { netId := 52, layer := .topCu, x1Um := 26192, y1Um := 41000, x2Um := 26192, y2Um := 42272, widthUm := 250 },
      { netId := 52, layer := .topCu, x1Um := 26192, y1Um := 41000, x2Um := 29869, y2Um := 41000, widthUm := 250 },
      { netId := 52, layer := .topCu, x1Um := 29869, y1Um := 39621, x2Um := 29869, y2Um := 41539, widthUm := 250 },
      { netId := 53, layer := .topCu, x1Um := 23866, y1Um := 38048, x2Um := 24922, y2Um := 38048, widthUm := 250 },
      { netId := 53, layer := .topCu, x1Um := 27750, y1Um := 38021, x2Um := 29869, y2Um := 38021, widthUm := 250 },
      { netId := 53, layer := .topCu, x1Um := 27750, y1Um := 38021, x2Um := 27750, y2Um := 39250, widthUm := 250 },
      { netId := 53, layer := .topCu, x1Um := 24922, y1Um := 39250, x2Um := 27750, y2Um := 39250, widthUm := 250 },
      { netId := 53, layer := .topCu, x1Um := 26192, y1Um := 43500, x2Um := 26192, y2Um := 47672, widthUm := 250 },
      { netId := 53, layer := .topCu, x1Um := 24922, y1Um := 43500, x2Um := 26192, y2Um := 43500, widthUm := 250 },
      { netId := 53, layer := .topCu, x1Um := 29649, y1Um := 46500, x2Um := 29649, y2Um := 46764, widthUm := 250 },
      { netId := 53, layer := .topCu, x1Um := 26192, y1Um := 46500, x2Um := 29649, y2Um := 46500, widthUm := 250 },
      { netId := 53, layer := .topCu, x1Um := 24922, y1Um := 38048, x2Um := 24922, y2Um := 43500, widthUm := 250 },
      { netId := 35, layer := .topCu, x1Um := 13000, y1Um := 13737, x2Um := 17372, y2Um := 13737, widthUm := 250 },
      { netId := 35, layer := .topCu, x1Um := 13000, y1Um := 10197, x2Um := 13000, y2Um := 13737, widthUm := 250 },
      { netId := 35, layer := .topCu, x1Um := 12527, y1Um := 10197, x2Um := 13000, y2Um := 10197, widthUm := 250 },
      { netId := 35, layer := .topCu, x1Um := 16622, y1Um := 3248, x2Um := 16622, y2Um := 8927, widthUm := 250 },
      { netId := 35, layer := .topCu, x1Um := 12527, y1Um := 8927, x2Um := 16622, y2Um := 8927, widthUm := 250 },
      { netId := 35, layer := .topCu, x1Um := 12527, y1Um := 8927, x2Um := 12527, y2Um := 10197, widthUm := 250 },
      { netId := 36, layer := .topCu, x1Um := 21981, y1Um := 12846, x2Um := 21985, y2Um := 12846, widthUm := 250 },
      { netId := 36, layer := .topCu, x1Um := 18972, y1Um := 13737, x2Um := 21985, y2Um := 13737, widthUm := 250 },
      { netId := 36, layer := .topCu, x1Um := 21985, y1Um := 12846, x2Um := 21985, y2Um := 15600, widthUm := 250 },
      { netId := 39, layer := .topCu, x1Um := 17927, y1Um := 7657, x2Um := 17927, y2Um := 8927, widthUm := 250 },
      { netId := 39, layer := .topCu, x1Um := 23604, y1Um := 7000, x2Um := 23604, y2Um := 7369, widthUm := 250 },
      { netId := 39, layer := .topCu, x1Um := 19099, y1Um := 7000, x2Um := 28364, y2Um := 7000, widthUm := 250 },
      { netId := 39, layer := .topCu, x1Um := 17927, y1Um := 7657, x2Um := 19099, y2Um := 7657, widthUm := 250 },
      { netId := 39, layer := .topCu, x1Um := 28364, y1Um := 5969, x2Um := 28364, y2Um := 7000, widthUm := 250 },
      { netId := 39, layer := .topCu, x1Um := 19099, y1Um := 7000, x2Um := 19099, y2Um := 7657, widthUm := 250 },
      { netId := 51, layer := .topCu, x1Um := 23652, y1Um := 47672, x2Um := 23652, y2Um := 49027, widthUm := 250 },
      { netId := 51, layer := .topCu, x1Um := 20312, y1Um := 49027, x2Um := 23652, y2Um := 49027, widthUm := 250 },
      { netId := 55, layer := .topCu, x1Um := 21326, y1Um := 34667, x2Um := 24052, y2Um := 34667, widthUm := 250 },
      { netId := 55, layer := .topCu, x1Um := 21326, y1Um := 34667, x2Um := 21326, y2Um := 39250, widthUm := 250 },
      { netId := 55, layer := .topCu, x1Um := 24922, y1Um := 44000, x2Um := 24922, y2Um := 47672, widthUm := 250 },
      { netId := 55, layer := .topCu, x1Um := 21250, y1Um := 44000, x2Um := 24922, y2Um := 44000, widthUm := 250 },
      { netId := 55, layer := .topCu, x1Um := 21250, y1Um := 42500, x2Um := 21250, y2Um := 44000, widthUm := 250 },
      { netId := 55, layer := .topCu, x1Um := 19750, y1Um := 39250, x2Um := 19750, y2Um := 42500, widthUm := 250 },
      { netId := 55, layer := .topCu, x1Um := 19750, y1Um := 39250, x2Um := 21326, y2Um := 39250, widthUm := 250 },
      { netId := 55, layer := .topCu, x1Um := 19750, y1Um := 42500, x2Um := 21250, y2Um := 42500, widthUm := 250 },
      { netId := 33, layer := .topCu, x1Um := 19099, y1Um := 17500, x2Um := 19099, y2Um := 18614, widthUm := 250 },
      { netId := 33, layer := .topCu, x1Um := 28365, y1Um := 17500, x2Um := 28365, y2Um := 18970, widthUm := 250 },
      { netId := 33, layer := .topCu, x1Um := 19099, y1Um := 17500, x2Um := 28365, y2Um := 17500, widthUm := 250 },
      { netId := 1, layer := .topCu, x1Um := 36013, y1Um := 39759, x2Um := 36013, y2Um := 45890, widthUm := 400 },
      { netId := 1, layer := .topCu, x1Um := 35684, y1Um := 45890, x2Um := 36013, y2Um := 45890, widthUm := 400 },
      { netId := 2, layer := .topCu, x1Um := 37559, y1Um := 25487, x2Um := 37559, y2Um := 25779, widthUm := 400 },
      { netId := 2, layer := .topCu, x1Um := 36013, y1Um := 36759, x2Um := 36750, y2Um := 36759, widthUm := 400 },
      { netId := 2, layer := .topCu, x1Um := 36750, y1Um := 25779, x2Um := 36750, y2Um := 36759, widthUm := 400 },
      { netId := 2, layer := .topCu, x1Um := 34451, y1Um := 25779, x2Um := 37559, y2Um := 25779, widthUm := 400 },
      { netId := 3, layer := .topCu, x1Um := 41677, y1Um := 25487, x2Um := 41677, y2Um := 29855, widthUm := 500 },
      { netId := 3, layer := .topCu, x1Um := 41659, y1Um := 25487, x2Um := 41677, y2Um := 25487, widthUm := 500 },
      { netId := 3, layer := .topCu, x1Um := 40727, y1Um := 32355, x2Um := 40727, y2Um := 33750, widthUm := 500 },
      { netId := 3, layer := .topCu, x1Um := 40727, y1Um := 33750, x2Um := 43500, y2Um := 33750, widthUm := 500 },
      { netId := 3, layer := .topCu, x1Um := 41677, y1Um := 29855, x2Um := 43500, y2Um := 29855, widthUm := 500 },
      { netId := 3, layer := .topCu, x1Um := 41677, y1Um := 26610, x2Um := 45050, y2Um := 26610, widthUm := 500 },
      { netId := 3, layer := .topCu, x1Um := 44877, y1Um := 23788, x2Um := 44877, y2Um := 26610, widthUm := 500 },
      { netId := 3, layer := .botCu, x1Um := 43500, y1Um := 29855, x2Um := 43500, y2Um := 33750, widthUm := 500 },
      { netId := 8, layer := .topCu, x1Um := 16246, y1Um := 44361, x2Um := 16246, y2Um := 44472, widthUm := 250 },
      { netId := 8, layer := .topCu, x1Um := 16246, y1Um := 44472, x2Um := 18757, y2Um := 44472, widthUm := 250 },
      { netId := 20, layer := .topCu, x1Um := 10725, y1Um := 14962, x2Um := 12173, y2Um := 14962, widthUm := 250 },
      { netId := 20, layer := .topCu, x1Um := 10725, y1Um := 17664, x2Um := 18222, y2Um := 17664, widthUm := 250 },
      { netId := 20, layer := .topCu, x1Um := 17927, y1Um := 10197, x2Um := 18222, y2Um := 10197, widthUm := 250 },
      { netId := 20, layer := .topCu, x1Um := 18222, y1Um := 10197, x2Um := 18222, y2Um := 17664, widthUm := 250 },
      { netId := 20, layer := .topCu, x1Um := 10725, y1Um := 29904, x2Um := 18439, y2Um := 29904, widthUm := 250 },
      { netId := 20, layer := .topCu, x1Um := 7489, y1Um := 29706, x2Um := 10725, y2Um := 29706, widthUm := 250 },
      { netId := 20, layer := .topCu, x1Um := 10725, y1Um := 14962, x2Um := 10725, y2Um := 29904, widthUm := 250 },
      { netId := 7, layer := .topCu, x1Um := 25002, y1Um := 33633, x2Um := 28118, y2Um := 33633, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 28118, y1Um := 34805, x2Um := 35486, y2Um := 34805, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 28118, y1Um := 33633, x2Um := 28118, y2Um := 34805, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 35486, y1Um := 33001, x2Um := 35486, y2Um := 34805, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 18439, y1Um := 32204, x2Um := 18439, y2Um := 33500, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 18439, y1Um := 33500, x2Um := 25002, y2Um := 33500, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 18786, y1Um := 33500, x2Um := 18786, y2Um := 38048, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 20357, y1Um := 43250, x2Um := 20357, y2Um := 44472, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 18000, y1Um := 43250, x2Um := 20357, y2Um := 43250, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 18000, y1Um := 38048, x2Um := 18000, y2Um := 43250, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 18000, y1Um := 38048, x2Um := 18786, y2Um := 38048, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 20312, y1Um := 44472, x2Um := 20312, y2Um := 47427, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 20312, y1Um := 44472, x2Um := 20357, y2Um := 44472, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 32887, y1Um := 34805, x2Um := 32887, y2Um := 42500, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 27462, y1Um := 42272, x2Um := 27462, y2Um := 42500, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 27462, y1Um := 42500, x2Um := 32887, y2Um := 42500, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 44321, y1Um := 32755, x2Um := 44321, y2Um := 39250, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 37500, y1Um := 39250, x2Um := 44321, y2Um := 39250, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 37500, y1Um := 38750, x2Um := 37500, y2Um := 39250, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 32887, y1Um := 38750, x2Um := 37500, y2Um := 38750, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 44321, y1Um := 37069, x2Um := 44652, y2Um := 37069, widthUm := 500 },
      { netId := 7, layer := .topCu, x1Um := 25002, y1Um := 32567, x2Um := 25002, y2Um := 33633, widthUm := 500 },
      { netId := 0, layer := .topCu, x1Um := 30351, y1Um := 25779, x2Um := 31440, y2Um := 25779, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 46250, y1Um := 26610, x2Um := 46950, y2Um := 26610, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 44877, y1Um := 22188, x2Um := 45750, y2Um := 22188, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 38500, y1Um := 29855, x2Um := 39777, y2Um := 29855, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 35486, y1Um := 30250, x2Um := 35486, y2Um := 31101, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 28118, y1Um := 31000, x2Um := 28118, y2Um := 31733, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 46500, y1Um := 29834, x2Um := 46500, y2Um := 30500, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 14646, y1Um := 44361, x2Um := 15250, y2Um := 44361, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 31440, y1Um := 32567, x2Um := 31440, y2Um := 33205, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 18439, y1Um := 26750, x2Um := 18439, y2Um := 27604, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 1550, y1Um := 29706, x2Um := 2250, y2Um := 29706, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 16999, y1Um := 19000, x2Um := 16999, y2Um := 19564, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 12325, y1Um := 20514, x2Um := 13000, y2Um := 20514, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 8757, y1Um := 7446, x2Um := 8757, y2Um := 7500, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 8000, y1Um := 7500, x2Um := 8757, y2Um := 7500, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 7208, y1Um := 12250, x2Um := 7208, y2Um := 12997, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 11500, y1Um := 6387, x2Um := 12527, y2Um := 6387, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 29649, y1Um := 47750, x2Um := 29649, y2Um := 48364, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 18955, y1Um := 41000, x2Um := 18955, y2Um := 41707, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 27462, y1Um := 47672, x2Um := 28000, y2Um := 47672, widthUm := 400 },
      { netId := 0, layer := .topCu, x1Um := 23102, y1Um := 32567, x2Um := 23652, y2Um := 32567, widthUm := 400 }
      ]
    vias          :=
      [
      { netId := 3, cxUm := 43500, cyUm := 33750, padDiaUm := 600, drillUm := 300 },
      { netId := 3, cxUm := 43500, cyUm := 29855, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 31440, cyUm := 25779, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 46250, cyUm := 26610, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 45750, cyUm := 22188, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 38500, cyUm := 29855, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 35486, cyUm := 30250, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 28118, cyUm := 31000, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 46500, cyUm := 30500, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 15250, cyUm := 44361, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 31440, cyUm := 32567, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 18439, cyUm := 26750, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 2250, cyUm := 29706, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 16999, cyUm := 19000, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 13000, cyUm := 20514, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 8000, cyUm := 7500, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 7208, cyUm := 12250, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 11500, cyUm := 6387, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 29649, cyUm := 47750, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 18955, cyUm := 41000, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 28000, cyUm := 47672, padDiaUm := 600, drillUm := 300 },
      { netId := 0, cxUm := 23652, cyUm := 32567, padDiaUm := 600, drillUm := 300 }
      ]
    gndPour       :=
      { netId        := 0
        pourBox      := { x1 := 1500, y1 := 1500, x2 := 47000, y2 := 53500 }
        antipadBoxes :=
          [
        { x1 := 42900, y1 := 33150, x2 := 44100, y2 := 34350 },
        { x1 := 42900, y1 := 29255, x2 := 44100, y2 := 30455 },
        { x1 := 42950, y1 := 29305, x2 := 44050, y2 := 34300 },
        { x1 := 34184, y1 := 44390, x2 := 37184, y2 := 47390 },
        { x1 := 26865, y1 := 17470, x2 := 29865, y2 := 20470 },
        { x1 := 26864, y1 := 4469, x2 := 29864, y2 := 7469 },
        { x1 := 17611, y1 := 36873, x2 := 19961, y2 := 39223 },
        { x1 := 20151, y1 := 36873, x2 := 22501, y2 := 39223 },
        { x1 := 22691, y1 := 36873, x2 := 25041, y2 := 39223 },
        { x1 := 35934, y1 := 51220, x2 := 37184, y2 := 52470 },
        { x1 := 34184, y1 := 51220, x2 := 35434, y2 := 52470 },
        { x1 := 35934, y1 := 49470, x2 := 37184, y2 := 50720 },
        { x1 := 34184, y1 := 49470, x2 := 35434, y2 := 50720 },
        { x1 := 28615, y1 := 14140, x2 := 29865, y2 := 15390 },
        { x1 := 26865, y1 := 14140, x2 := 28115, y2 := 15390 },
        { x1 := 28615, y1 := 12390, x2 := 29865, y2 := 13640 },
        { x1 := 26865, y1 := 12390, x2 := 28115, y2 := 13640 },
        { x1 := 33694, y1 := 6219, x2 := 34944, y2 := 7469 },
        { x1 := 31944, y1 := 6219, x2 := 33194, y2 := 7469 },
        { x1 := 33694, y1 := 4469, x2 := 34944, y2 := 5719 },
        { x1 := 31944, y1 := 4469, x2 := 33194, y2 := 5719 },
        { x1 := 26656, y1 := 38298, x2 := 27581, y2 := 39223 },
        { x1 := 25231, y1 := 38298, x2 := 26156, y2 := 39223 },
        { x1 := 26656, y1 := 36873, x2 := 27581, y2 := 37798 },
        { x1 := 25231, y1 := 36873, x2 := 26156, y2 := 37798 }
          ] }
    drills        :=
      [
      { cxUm := 35684, cyUm := 45890, drillUm := 1300, isPlated := true },
      { cxUm := 35684, cyUm := 50970, drillUm := 1300, isPlated := true },
      { cxUm := 28365, cyUm := 18970, drillUm := 1300, isPlated := true },
      { cxUm := 28365, cyUm := 13890, drillUm := 1300, isPlated := true },
      { cxUm := 28364, cyUm := 5969, drillUm := 1300, isPlated := true },
      { cxUm := 33444, cyUm := 5969, drillUm := 1300, isPlated := true },
      { cxUm := 18786, cyUm := 38048, drillUm := 1000, isPlated := true },
      { cxUm := 21326, cyUm := 38048, drillUm := 1000, isPlated := true },
      { cxUm := 23866, cyUm := 38048, drillUm := 1000, isPlated := true },
      { cxUm := 26406, cyUm := 38048, drillUm := 1000, isPlated := true },
      { cxUm := 43500, cyUm := 33750, drillUm := 300, isPlated := true },
      { cxUm := 43500, cyUm := 29855, drillUm := 300, isPlated := true },
      { cxUm := 31440, cyUm := 25779, drillUm := 300, isPlated := true },
      { cxUm := 46250, cyUm := 26610, drillUm := 300, isPlated := true },
      { cxUm := 45750, cyUm := 22188, drillUm := 300, isPlated := true },
      { cxUm := 38500, cyUm := 29855, drillUm := 300, isPlated := true },
      { cxUm := 35486, cyUm := 30250, drillUm := 300, isPlated := true },
      { cxUm := 28118, cyUm := 31000, drillUm := 300, isPlated := true },
      { cxUm := 46500, cyUm := 30500, drillUm := 300, isPlated := true },
      { cxUm := 15250, cyUm := 44361, drillUm := 300, isPlated := true },
      { cxUm := 31440, cyUm := 32567, drillUm := 300, isPlated := true },
      { cxUm := 18439, cyUm := 26750, drillUm := 300, isPlated := true },
      { cxUm := 2250, cyUm := 29706, drillUm := 300, isPlated := true },
      { cxUm := 16999, cyUm := 19000, drillUm := 300, isPlated := true },
      { cxUm := 13000, cyUm := 20514, drillUm := 300, isPlated := true },
      { cxUm := 8000, cyUm := 7500, drillUm := 300, isPlated := true },
      { cxUm := 7208, cyUm := 12250, drillUm := 300, isPlated := true },
      { cxUm := 11500, cyUm := 6387, drillUm := 300, isPlated := true },
      { cxUm := 29649, cyUm := 47750, drillUm := 300, isPlated := true },
      { cxUm := 18955, cyUm := 41000, drillUm := 300, isPlated := true },
      { cxUm := 28000, cyUm := 47672, drillUm := 300, isPlated := true },
      { cxUm := 23652, cyUm := 32567, drillUm := 300, isPlated := true },
      { cxUm := 4000, cyUm := 4000, drillUm := 3200, isPlated := false },
      { cxUm := 44500, cyUm := 4000, drillUm := 3200, isPlated := false },
      { cxUm := 44500, cyUm := 51000, drillUm := 3200, isPlated := false },
      { cxUm := 4000, cyUm := 51000, drillUm := 3200, isPlated := false }
      ]
    silkTopSegs   :=
      [
      { x1 := 31884, y1 := 43530, x2 := 31884, y2 := 53330, widthUm := 150 },
      { x1 := 39484, y1 := 43530, x2 := 39484, y2 := 53330, widthUm := 150 },
      { x1 := 39484, y1 := 43530, x2 := 31884, y2 := 43530, widthUm := 150 },
      { x1 := 39484, y1 := 53330, x2 := 31884, y2 := 53330, widthUm := 150 },
      { x1 := 37093, y1 := 38909, x2 := 37093, y2 := 37609, widthUm := 150 },
      { x1 := 34933, y1 := 38909, x2 := 34933, y2 := 37609, widthUm := 150 },
      { x1 := 33351, y1 := 26879, x2 := 33351, y2 := 24679, widthUm := 160 },
      { x1 := 33351, y1 := 24329, x2 := 31451, y2 := 24329, widthUm := 150 },
      { x1 := 33351, y1 := 27229, x2 := 31451, y2 := 27229, widthUm := 150 },
      { x1 := 40559, y1 := 26587, x2 := 40559, y2 := 24387, widthUm := 160 },
      { x1 := 40559, y1 := 24037, x2 := 38659, y2 := 24037, widthUm := 150 },
      { x1 := 40559, y1 := 26937, x2 := 38659, y2 := 26937, widthUm := 150 },
      { x1 := 45720, y1 := 27530, x2 := 46280, y2 := 27530, widthUm := 150 },
      { x1 := 45720, y1 := 25690, x2 := 46280, y2 := 25690, widthUm := 150 },
      { x1 := 45597, y1 := 23188, x2 := 45597, y2 := 22788, widthUm := 150 },
      { x1 := 44157, y1 := 23188, x2 := 44157, y2 := 22788, widthUm := 150 },
      { x1 := 39177, y1 := 30655, x2 := 39177, y2 := 31555, widthUm := 150 },
      { x1 := 42277, y1 := 30655, x2 := 42277, y2 := 31555, widthUm := 150 },
      { x1 := 39110, y1 := 35508, x2 := 39110, y2 := 35908, widthUm := 150 },
      { x1 := 40550, y1 := 35508, x2 := 40550, y2 := 35908, widthUm := 150 },
      { x1 := 42702, y1 := 39119, x2 := 43702, y2 := 39119, widthUm := 150 },
      { x1 := 42702, y1 := 35019, x2 := 43702, y2 := 35019, widthUm := 150 },
      { x1 := 36406, y1 := 32331, x2 := 36406, y2 := 31771, widthUm := 150 },
      { x1 := 34566, y1 := 32331, x2 := 34566, y2 := 31771, widthUm := 150 },
      { x1 := 29038, y1 := 32963, x2 := 29038, y2 := 32403, widthUm := 150 },
      { x1 := 27198, y1 := 32963, x2 := 27198, y2 := 32403, widthUm := 150 },
      { x1 := 45041, y1 := 32155, x2 := 45041, y2 := 31755, widthUm := 150 },
      { x1 := 43601, y1 := 32155, x2 := 43601, y2 := 31755, widthUm := 150 },
      { x1 := 47220, y1 := 30834, x2 := 47220, y2 := 30434, widthUm := 150 },
      { x1 := 45780, y1 := 30834, x2 := 45780, y2 := 30434, widthUm := 150 },
      { x1 := 19757, y1 := 43752, x2 := 19357, y2 := 43752, widthUm := 150 },
      { x1 := 19757, y1 := 45192, x2 := 19357, y2 := 45192, widthUm := 150 },
      { x1 := 15246, y1 := 45081, x2 := 15646, y2 := 45081, widthUm := 150 },
      { x1 := 15246, y1 := 43641, x2 := 15646, y2 := 43641, widthUm := 150 },
      { x1 := 32160, y1 := 34205, x2 := 32160, y2 := 33805, widthUm := 150 },
      { x1 := 30720, y1 := 34205, x2 := 30720, y2 := 33805, widthUm := 150 },
      { x1 := 16839, y1 := 26604, x2 := 13839, y2 := 26604, widthUm := 150 },
      { x1 := 16839, y1 := 33204, x2 := 13839, y2 := 33204, widthUm := 150 },
      { x1 := 6889, y1 := 28986, x2 := 6489, y2 := 28986, widthUm := 150 },
      { x1 := 6889, y1 := 30426, x2 := 6489, y2 := 30426, widthUm := 150 },
      { x1 := 2780, y1 := 28786, x2 := 2220, y2 := 28786, widthUm := 150 },
      { x1 := 2780, y1 := 30626, x2 := 2220, y2 := 30626, widthUm := 150 },
      { x1 := 32165, y1 := 21330, x2 := 32165, y2 := 11530, widthUm := 150 },
      { x1 := 24565, y1 := 21330, x2 := 24565, y2 := 11530, widthUm := 150 },
      { x1 := 24565, y1 := 21330, x2 := 32165, y2 := 21330, widthUm := 150 },
      { x1 := 24565, y1 := 11530, x2 := 32165, y2 := 11530, widthUm := 150 },
      { x1 := 17749, y1 := 20064, x2 := 18349, y2 := 20064, widthUm := 150 },
      { x1 := 17749, y1 := 17164, x2 := 18349, y2 := 17164, widthUm := 150 },
      { x1 := 11325, y1 := 21234, x2 := 11725, y2 := 21234, widthUm := 150 },
      { x1 := 11325, y1 := 19794, x2 := 11725, y2 := 19794, widthUm := 150 },
      { x1 := 12893, y1 := 14362, x2 := 12893, y2 := 13962, widthUm := 150 },
      { x1 := 11453, y1 := 14362, x2 := 11453, y2 := 13962, widthUm := 150 },
      { x1 := 9477, y1 := 8446, x2 := 9477, y2 := 8046, widthUm := 150 },
      { x1 := 8037, y1 := 8446, x2 := 8037, y2 := 8046, widthUm := 150 },
      { x1 := 8208, y1 := 12277, x2 := 7808, y2 := 12277, widthUm := 150 },
      { x1 := 8208, y1 := 13717, x2 := 7808, y2 := 13717, widthUm := 150 },
      { x1 := 22905, y1 := 16830, x2 := 22905, y2 := 16270, widthUm := 150 },
      { x1 := 21065, y1 := 16830, x2 := 21065, y2 := 16270, widthUm := 150 },
      { x1 := 18372, y1 := 13017, x2 := 17972, y2 := 13017, widthUm := 150 },
      { x1 := 18372, y1 := 14457, x2 := 17972, y2 := 14457, widthUm := 150 },
      { x1 := 13727, y1 := 10792, x2 := 16727, y2 := 10792, widthUm := 150 },
      { x1 := 13727, y1 := 5792, x2 := 16727, y2 := 5792, widthUm := 150 },
      { x1 := 22701, y1 := 12246, x2 := 22701, y2 := 11846, widthUm := 150 },
      { x1 := 21261, y1 := 12246, x2 := 21261, y2 := 11846, widthUm := 150 },
      { x1 := 22201, y1 := 7246, x2 := 22201, y2 := 6846, widthUm := 150 },
      { x1 := 20761, y1 := 7246, x2 := 20761, y2 := 6846, widthUm := 150 },
      { x1 := 24324, y1 := 8369, x2 := 24324, y2 := 7969, widthUm := 150 },
      { x1 := 22884, y1 := 8369, x2 := 22884, y2 := 7969, widthUm := 150 },
      { x1 := 17622, y1 := 2528, x2 := 17222, y2 := 2528, widthUm := 150 },
      { x1 := 17622, y1 := 3968, x2 := 17222, y2 := 3968, widthUm := 150 },
      { x1 := 26004, y1 := 9769, x2 := 35804, y2 := 9769, widthUm := 150 },
      { x1 := 26004, y1 := 2169, x2 := 35804, y2 := 2169, widthUm := 150 },
      { x1 := 26004, y1 := 2169, x2 := 26004, y2 := 9769, widthUm := 150 },
      { x1 := 35804, y1 := 2169, x2 := 35804, y2 := 9769, widthUm := 150 },
      { x1 := 19592, y1 := 48027, x2 := 19592, y2 := 48427, widthUm := 150 },
      { x1 := 21032, y1 := 48027, x2 := 21032, y2 := 48427, widthUm := 150 },
      { x1 := 32287, y1 := 40819, x2 := 31887, y2 := 40819, widthUm := 150 },
      { x1 := 32287, y1 := 42259, x2 := 31887, y2 := 42259, widthUm := 150 },
      { x1 := 30589, y1 := 39021, x2 := 30589, y2 := 38621, widthUm := 150 },
      { x1 := 29149, y1 := 39021, x2 := 29149, y2 := 38621, widthUm := 150 },
      { x1 := 28929, y1 := 47364, x2 := 28929, y2 := 47764, widthUm := 150 },
      { x1 := 30369, y1 := 47364, x2 := 30369, y2 := 47764, widthUm := 150 },
      { x1 := 19955, y1 := 40987, x2 := 19555, y2 := 40987, widthUm := 150 },
      { x1 := 19955, y1 := 42427, x2 := 19555, y2 := 42427, widthUm := 150 },
      { x1 := 28057, y1 := 46472, x2 := 28057, y2 := 43472, widthUm := 150 },
      { x1 := 23057, y1 := 46472, x2 := 23057, y2 := 43472, widthUm := 150 },
      { x1 := 22602, y1 := 33317, x2 := 22602, y2 := 33917, widthUm := 150 },
      { x1 := 25502, y1 := 33317, x2 := 25502, y2 := 33917, widthUm := 150 },
      { x1 := 17496, y1 := 39398, x2 := 27696, y2 := 39398, widthUm := 150 },
      { x1 := 17496, y1 := 36698, x2 := 27696, y2 := 36698, widthUm := 150 }
      ] }

/-- Geometric faithfulness: materialized `worldPads` and `silkTopSegs` of `saCompactDualDaqBoard`
    exactly match IPC-7351B expansion of `saCompactDualDaqBoard.placedComps` (`0` axioms). -/
theorem saCompactDualDaq_pads_and_silkscreen_faithful :
    saCompactDualDaqBoard.worldPads = expandPlacedWorldPadsAux 0 saCompactDualDaqBoard.placedComps ∧
    saCompactDualDaqBoard.silkTopSegs = expandBodyTopSilkscreen saCompactDualDaqBoard.placedComps :=
  ⟨rfl, rfl⟩

private theorem saCompactDualDaq_drc_ok :
    checkBoardOnlyDrcBool saCompactDualDaqBoard = true := (@Eq.refl Bool true)

private theorem saCompactDualDaq_lvs_coloring_ok :
    checkBoardOnlyLvsColoringBool saCompactDualDaqBoard = true := (@Eq.refl Bool true)

private theorem saCompactDualDaq_lvs_spanning_ok :
    checkBoardOnlyLvsSpanningBool saCompactDualDaqBoard = true := (@Eq.refl Bool true)

private theorem saCompactDualDaq_tail_gates_ok :
    checkBoardOnlyTailGatesBool verifiedJlcpcbCatalog sysDualRailMixedSignalDaq 41 saCompactDualDaqBoard = true :=
  (@Eq.refl Bool true)

/-- **Oracle-Independent Zero-Axiom Check-Only Certification of Externally SA-Optimized 41-Component `dual_daq`**:
    Certifies the externally SA-placed, 2-layer Manhattan A*-routed `48.50 × 55.00 mm`
    (`26.68 cm²`, `334.52 mm` total WL, `4.04 mΩ` parallel GND) board directly
    through `checkOnly_board_fourWay_certifies_all_gates_and_physics` (`0` axioms, `0 maxHeartbeats`
    overrides, all 4 check-only gates strictly `< 200,000` default Lean heartbeats). -/
theorem saCompactDualDaq_external_layout_checkOnly_certified :
    checkIndustryAboveAndBeyondSignoffBool saCompactDualDaqBoard = true ∧
    checkBoardProofBasedPhysicsBool sysDualRailMixedSignalDaq saCompactDualDaqBoard = true ∧
    checkExcisedGndPourConnectivityBool saCompactDualDaqBoard = true ∧
    checkBoardPlacedBySkuKeyBool verifiedJlcpcbCatalog saCompactDualDaqBoard = true ∧
    41 ≤ saCompactDualDaqBoard.placedComps.length :=
  checkOnly_board_fourWay_certifies_all_gates_and_physics
    verifiedJlcpcbCatalog sysDualRailMixedSignalDaq 41 saCompactDualDaqBoard
    saCompactDualDaq_drc_ok saCompactDualDaq_lvs_coloring_ok
    saCompactDualDaq_lvs_spanning_ok saCompactDualDaq_tail_gates_ok

end DaqSystemSignoff

end AxiomaticCircuits.TurnkeyPcba
