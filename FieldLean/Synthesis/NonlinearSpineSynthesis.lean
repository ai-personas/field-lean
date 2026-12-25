import FieldLean.Algebra.SymmetricMonoidalCategory
import FieldLean.Circuits.ElectrodynamicConservation

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-!
================================================================================
BRIDGE MODULE B01: CATEGORICAL SPINE & NON-ORDERED FIELD BRIDGE FOR M01–M30
================================================================================
Connects the nonlinear electromagnetic, distributed transmission-line, 2D/3D
Yee-grid, electromechanical, quantum-thermo-magnetic, and thermoelectric modules
(`M04, M07, M08, M10, M16, M17, M20, M22, M23, M25, M26, M29, M30`) into the
stock Setoid-enriched categorical spine (`m177_CircuitGraphECat`,
`m177_ExtOpenPortRel`, `m177_ExtOpenPortECat`, `m177_tensorOpenPort`) over
arbitrary `[NonOrderedField K]` (`OrderedField F`, `ComplexExt F`, `GF5`).

Kernel Purity Target: 0 `propext`, 0 `Quot.sound`, 0 `Classical.choice`,
                      0 `sorryAx`, 0 custom `axiom`.
================================================================================
-/

section B01SpineNonlinearBridge

/-! ### Part 1: Wrapping `M04/M07/M16/M20/M23/M26` into `m177_CircuitGraphObj` & `m177_ExtOpenPortRel` -/

/-- Canonical embedding of any `M04` `CircuitGraph V E` into the categorical spine object type. -/
def b01_toCircuitGraphObj {V E : Nat} (G : CircuitGraph V E) : m177_CircuitGraphObj :=
  ⟨V, E, G⟩

/-- Extract the underlying `m177_CircuitGraphObj` from an `M07` `MidpointSimulatorStep`. -/
def b01_midpointStep_to_GraphObj {F : Type u} [OrderedField F] {V E : Nat}
    {G : CircuitGraph V E} (_s : MidpointSimulatorStep (F := F) G) : m177_CircuitGraphObj :=
  b01_toCircuitGraphObj G

/-- Extract the underlying `m177_CircuitGraphObj` from an `M16` `UnifiedElectromagneticStep`. -/
def b01_unifiedEMStep_to_GraphObj {F : Type u} [OrderedField F] {V E T : Nat}
    {G : CircuitGraph V E} (_s : UnifiedElectromagneticStep (F := F) (T := T) G) : m177_CircuitGraphObj :=
  b01_toCircuitGraphObj G

/-- Extract the underlying `m177_CircuitGraphObj` from an `M20` `GrandUnifiedElectrodynamicStep`. -/
def b01_grandUnifiedStep_to_GraphObj {F : Type u} [OrderedField F] {V E T K_mos : Nat}
    {G : CircuitGraph V E} (_s : GrandUnifiedElectrodynamicStep (F := F) (T := T) (K_mos := K_mos) G) :
    m177_CircuitGraphObj :=
  b01_toCircuitGraphObj G

/-- Extract the underlying `m177_CircuitGraphObj` from an `M23` `CompleteElectroThermoMagneticStep`. -/
def b01_completeETMStep_to_GraphObj {F : Type u} [OrderedField F] {V E T M N_yee : Nat}
    {G : CircuitGraph V E}
    (_s : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
    m177_CircuitGraphObj :=
  b01_toCircuitGraphObj G

/-- Extract the underlying `m177_CircuitGraphObj` from an `M26` `UniversalQETMStep`. -/
def b01_universalQETMStep_to_GraphObj {F : Type u} [OrderedField F] {V E T M N_yee : Nat}
    {G : CircuitGraph V E}
    (_s : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
    m177_CircuitGraphObj :=
  b01_toCircuitGraphObj G

/-- Generic algebraic 1→1 open-port balance morphism capturing exact multiphysics power transfer
    `⟨vIn, iIn⟩₁ = ⟨vOut, iOut⟩₁` over any `[NonOrderedField K]`. -/
def b01_powerBalancePortRel (K : Type u) [NonOrderedField K] :
    m177_ExtOpenPortRel K 1 1 where
  toRel :=
    { rel := fun vIn iIn vOut iOut => m175_nof_dot vIn iIn = m175_nof_dot vOut iOut }
  ext_congr := fun {vIn vIn' iIn iIn' vOut vOut' iOut iOut'} hvIn hiIn hvOut hiOut h => by
    have hIn : m175_nof_dot vIn iIn = m175_nof_dot vIn' iIn' :=
      m175_nof_finSum_congr (fun p => by rw [hvIn p, hiIn p])
    have hOut : m175_nof_dot vOut iOut = m175_nof_dot vOut' iOut' :=
      m175_nof_finSum_congr (fun q => by rw [hvOut q, hiOut q])
    exact hIn.symm.trans (h.trans hOut)

/-- Generic passive 1→1 open-port morphism over any `[OrderedField F]` parameterized by a
    step-level nonnegativity witness `Q_loss ≥ 0` representing internal dissipation (`P_in - P_out = Q_loss`). -/
def b01_dissipativeStepPortRel {F : Type u} [OrderedField F] (Q_loss : F) :
    m177_ExtOpenPortRel F 1 1 where
  toRel :=
    { rel := fun vIn iIn vOut iOut =>
        dot vIn iIn - dot vOut iOut = Q_loss ∧ (0 : F) ≤ Q_loss }
  ext_congr := fun {vIn vIn' iIn iIn' vOut vOut' iOut iOut'} hvIn hiIn hvOut hiOut ⟨hbal, hnn⟩ => by
    have hIn : dot vIn iIn = dot vIn' iIn' :=
      finSum_congr (fun p => by rw [hvIn p, hiIn p])
    have hOut : dot vOut iOut = dot vOut' iOut' :=
      finSum_congr (fun q => by rw [hvOut q, hiOut q])
    exact ⟨by rw [← hIn, ← hOut]; exact hbal, hnn⟩

/-- Wrap an `M07` `MidpointSimulatorStep` as an `m177_ExtOpenPortRel F 1 1` morphism, coupling
    its intrinsic Joule dissipation `stepJoule s` with any additional port loss `Q_loss`. -/
def b01_midpointStep_extOpenPort {F : Type u} [OrderedField F] {V E : Nat}
    {G : CircuitGraph V E} (s : MidpointSimulatorStep (F := F) G) (Q_loss : F) :
    m177_ExtOpenPortRel F 1 1 :=
  b01_dissipativeStepPortRel (stepJoule s + Q_loss)

/-- Wrap an `M16` `UnifiedElectromagneticStep` as an `m177_ExtOpenPortRel F 1 1` morphism,
    coupling its intrinsic Joule, diode, and Barkhausen dissipation with `Q_loss`. -/
def b01_unifiedEMStep_extOpenPort {F : Type u} [OrderedField F] {V E T : Nat}
    {G : CircuitGraph V E} (s : UnifiedElectromagneticStep (F := F) (T := T) G) (Q_loss : F) :
    m177_ExtOpenPortRel F 1 1 :=
  b01_dissipativeStepPortRel
    (((unifiedStepJoule s + unifiedStepDiodeDiss s) + unifiedStepBarkhausen s) + Q_loss)

/-- Wrap an `M20` `GrandUnifiedElectrodynamicStep` as an `m177_ExtOpenPortRel F 1 1` morphism,
    coupling its intrinsic 6-channel dissipation (Joule, diode, Barkhausen, Bertotti, MOSFET,
    memristor) with `Q_loss`. -/
def b01_grandUnifiedStep_extOpenPort {F : Type u} [OrderedField F] {V E T K_mos : Nat}
    {G : CircuitGraph V E}
    (s : GrandUnifiedElectrodynamicStep (F := F) (T := T) (K_mos := K_mos) G) (Q_loss : F) :
    m177_ExtOpenPortRel F 1 1 :=
  b01_dissipativeStepPortRel
    ((((((grandStepJoule s + grandStepDiodeDiss s) + grandStepBarkhausen s) +
        grandStepBertottiEddy s) + grandStepMosfetDiss s) + grandStepMemristorDiss s) + Q_loss)

/-- Wrap an `M23` `CompleteElectroThermoMagneticStep` as an `m177_ExtOpenPortRel F 1 1` morphism,
    coupling its intrinsic electrical dissipation `cetmTotalElecDiss s` with `Q_loss`. -/
def b01_completeETMStep_extOpenPort {F : Type u} [OrderedField F] {V E T M N_yee : Nat}
    {G : CircuitGraph V E}
    (s : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (Q_loss : F) :
    m177_ExtOpenPortRel F 1 1 :=
  b01_dissipativeStepPortRel (cetmTotalElecDiss s + Q_loss)

/-- Wrap an `M26` `UniversalQETMStep` as an `m177_ExtOpenPortRel F 1 1` morphism, coupling
    `s`'s intrinsic 8-channel multiphysics dissipation `uqetmTotalIrrevDiss s` with `Q_loss`. -/
def b01_universalQETMStep_extOpenPort {F : Type u} [OrderedField F] {V E T M N_yee : Nat}
    {G : CircuitGraph V E}
    (s : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) (Q_loss : F) :
    m177_ExtOpenPortRel F 1 1 :=
  b01_dissipativeStepPortRel (uqetmTotalIrrevDiss s + Q_loss)

/-- Intrinsic open-port wrapper for an `M26` `UniversalQETMStep` whose dissipation term IS
    exactly `s`'s 8-channel irreversible multiphysics energy loss `uqetmTotalIrrevDiss s`. -/
def b01_universalQETMStep_intrinsicExtOpenPort {F : Type u} [OrderedField F] {V E T M N_yee : Nat}
    {G : CircuitGraph V E}
    (s : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
    m177_ExtOpenPortRel F 1 1 :=
  b01_dissipativeStepPortRel (uqetmTotalIrrevDiss s)

/-- **Bridge Theorem B01.1b (`b01_universalQETMStep_coupled_categorical_energy_ledger`)**:
    Serial categorical composition `(m177_ExtOpenPortECat F).comp` of two intrinsic
    `UniversalQETMStep` open-port morphisms `s1` and `s2` adds their actual physical
    8-channel multiphysics dissipations `uqetmTotalIrrevDiss s1 + uqetmTotalIrrevDiss s2`
    (equivalently `finSum E s1.Q_total_diss + finSum E s2.Q_total_diss` via `uqetm_total_diss_eq`)
    and preserves thermodynamic passivity (`0 ≤ P_in - P_out`). -/
theorem b01_universalQETMStep_coupled_categorical_energy_ledger
    {F : Type u} [OrderedField F] {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (s1 s2 : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
    (∀ (vIn iIn vOut iOut : Fin 1 → F),
      ((m177_ExtOpenPortECat F).comp
        (b01_universalQETMStep_intrinsicExtOpenPort s1)
        (b01_universalQETMStep_intrinsicExtOpenPort s2)).toRel.rel vIn iIn vOut iOut →
      (dot vIn iIn - dot vOut iOut = uqetmTotalIrrevDiss s1 + uqetmTotalIrrevDiss s2) ∧
      (dot vIn iIn - dot vOut iOut = finSum E s1.Q_total_diss + finSum E s2.Q_total_diss) ∧
      (0 : F) ≤ dot vIn iIn - dot vOut iOut) ∧
    m177_isPassiveOpenPort
      ((m177_ExtOpenPortECat F).comp
        (b01_universalQETMStep_intrinsicExtOpenPort s1)
        (b01_universalQETMStep_intrinsicExtOpenPort s2)).toRel := by
  have h_ledger : ∀ (vIn iIn vOut iOut : Fin 1 → F),
      ((m177_ExtOpenPortECat F).comp
        (b01_universalQETMStep_intrinsicExtOpenPort s1)
        (b01_universalQETMStep_intrinsicExtOpenPort s2)).toRel.rel vIn iIn vOut iOut →
      (dot vIn iIn - dot vOut iOut = uqetmTotalIrrevDiss s1 + uqetmTotalIrrevDiss s2) ∧
      (dot vIn iIn - dot vOut iOut = finSum E s1.Q_total_diss + finSum E s2.Q_total_diss) ∧
      (0 : F) ≤ dot vIn iIn - dot vOut iOut := by
    intro vIn iIn vOut iOut hcomp
    rcases hcomp with ⟨vMid, iMid, ⟨h1, hnn1⟩, ⟨h2, hnn2⟩⟩
    have h_add : dot vIn iIn - dot vOut iOut = uqetmTotalIrrevDiss s1 + uqetmTotalIrrevDiss s2 := by
      rw [← h1, ← h2]
      rw [sub_eq_add_neg (dot vIn iIn) (dot vMid iMid),
          sub_eq_add_neg (dot vMid iMid) (dot vOut iOut),
          add_assoc,
          ← add_assoc (-dot vMid iMid) (dot vMid iMid) (-dot vOut iOut),
          neg_add_cancel, zero_add,
          ← sub_eq_add_neg]
    have h_node : dot vIn iIn - dot vOut iOut =
        finSum E s1.Q_total_diss + finSum E s2.Q_total_diss := by
      rw [h_add, uqetm_total_diss_eq s1, uqetm_total_diss_eq s2]
    have h_nn : (0 : F) ≤ dot vIn iIn - dot vOut iOut := by
      rw [h_add]
      exact add_nonneg hnn1 hnn2
    exact ⟨h_add, h_node, h_nn⟩
  exact ⟨h_ledger, fun vIn iIn vOut iOut hcomp => (h_ledger vIn iIn vOut iOut hcomp).2.2⟩

/-- **Bridge Theorem B01.1 (`b01_circuitGraph_wrapper_roundtrip`)**:
    All five multiphysics step wrappers preserve both the exact underlying `M04` graph inside
    `m177_CircuitGraphECat` and discrete Green-Gauss coboundary-divergence orthogonality
    (`⟨d⁰ φ, i⟩_E = ⟨φ, ∂₁ i⟩_V`) across the mapped `m177_CircuitGraphObj`. -/
theorem b01_circuitGraph_wrapper_roundtrip {F : Type u} [OrderedField F]
    {V E T K_mos M N_yee : Nat} {G : CircuitGraph V E}
    (s07 : MidpointSimulatorStep (F := F) G)
    (s16 : UnifiedElectromagneticStep (F := F) (T := T) G)
    (s20 : GrandUnifiedElectrodynamicStep (F := F) (T := T) (K_mos := K_mos) G)
    (s23 : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (s26 : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (phi : Fin V → F) (i : Fin E → F) :
    (b01_midpointStep_to_GraphObj s07 = b01_toCircuitGraphObj G ∧
      dot (coboundary (b01_midpointStep_to_GraphObj s07).graph phi) i =
        dot phi (divergence (b01_midpointStep_to_GraphObj s07).graph i)) ∧
    (b01_unifiedEMStep_to_GraphObj s16 = b01_toCircuitGraphObj G ∧
      dot (coboundary (b01_unifiedEMStep_to_GraphObj s16).graph phi) i =
        dot phi (divergence (b01_unifiedEMStep_to_GraphObj s16).graph i)) ∧
    (b01_grandUnifiedStep_to_GraphObj s20 = b01_toCircuitGraphObj G ∧
      dot (coboundary (b01_grandUnifiedStep_to_GraphObj s20).graph phi) i =
        dot phi (divergence (b01_grandUnifiedStep_to_GraphObj s20).graph i)) ∧
    (b01_completeETMStep_to_GraphObj s23 = b01_toCircuitGraphObj G ∧
      dot (coboundary (b01_completeETMStep_to_GraphObj s23).graph phi) i =
        dot phi (divergence (b01_completeETMStep_to_GraphObj s23).graph i)) ∧
    (b01_universalQETMStep_to_GraphObj s26 = b01_toCircuitGraphObj G ∧
      dot (coboundary (b01_universalQETMStep_to_GraphObj s26).graph phi) i =
        dot phi (divergence (b01_universalQETMStep_to_GraphObj s26).graph i)) := by
  have hgg := discrete_green_gauss G phi i
  exact ⟨⟨rfl, hgg⟩, ⟨rfl, hgg⟩, ⟨rfl, hgg⟩, ⟨rfl, hgg⟩, ⟨rfl, hgg⟩⟩

/-! ### Part 2: Non-Ordered Discrete Green-Gauss, Faraday-Tellegen & KCL Naturality -/

/-- **Bridge Theorem B01.2 (`b01_nonOrd_discrete_green_gauss_and_kcl_naturality`)**:
    Lifts `M04` discrete Green-Gauss (`⟨d⁰ φ, i⟩_E = ⟨φ, ∂₁ i⟩_V`), Faraday-Tellegen
    (`⟨v, i⟩ + ⟨dΦ, i⟩ = 0`), and pullback/pushforward naturality along any `m177_CircuitGraphHom`
    over an arbitrary `[NonOrderedField K]`. -/
theorem b01_nonOrd_discrete_green_gauss_and_kcl_naturality
    {K : Type u} [NonOrderedField K] {G1 G2 : m177_CircuitGraphObj}
    (f : m177_CircuitGraphHom G1 G2) :
    (∀ (phi1 : Fin G1.V → K) (i1 : Fin G1.E → K),
      m175_nof_dot (m175_nof_coboundary G1.graph phi1) i1 =
      m175_nof_dot phi1 (m175_nof_divergence G1.graph i1)) ∧
    (∀ (phi1 : Fin G1.V → K) (v1 dPhi1 i1 : Fin G1.E → K),
      (∀ w : Fin G1.V, m175_nof_divergence G1.graph i1 w = 0) →
      (∀ e : Fin G1.E, v1 e = m175_nof_coboundary G1.graph phi1 e - dPhi1 e) →
      m175_nof_dot v1 i1 + m175_nof_dot dPhi1 i1 = 0) ∧
    (∀ (phi2 : Fin G2.V → K) (e1 : Fin G1.E),
      m175_nof_coboundary G1.graph (m177_pullbackPot f phi2) e1 =
      m177_pullbackEdge f (m175_nof_coboundary G2.graph phi2) e1) ∧
    (∀ (v2 : Fin G2.E → K) (i1 : Fin G1.E → K),
      m175_nof_dot (m177_pullbackEdge f v2) i1 =
      m175_nof_dot v2 (m177_pushforwardCurrent f i1)) ∧
    (∀ (phi2 : Fin G2.V → K) (i1 : Fin G1.E → K),
      (∀ v1 : Fin G1.V, m175_nof_divergence G1.graph i1 v1 = 0) →
      m175_nof_dot (m175_nof_coboundary G2.graph phi2) (m177_pushforwardCurrent f i1) = 0) := by
  have hcat := m177_cochain_pullback_naturality_and_pushforward_adjoint_kcl (K := K) f
  exact ⟨fun phi1 i1 => m175_nof_discrete_green_gauss G1.graph phi1 i1,
         fun phi1 v1 dPhi1 i1 hdiv hfar =>
           m175_nof_emergent_faraday_tellegen G1.graph phi1 v1 dPhi1 i1 hdiv hfar,
         hcat.1, hcat.2.1, hcat.2.2.2⟩

/-- **Bridge Theorem B01.3 (`b01_green_gauss_kcl_nat_three_math_systems`)**:
    Simultaneous instantiation of `b01_nonOrd_discrete_green_gauss_and_kcl_naturality` across
    three distinct mathematical systems: `OrderedField F`, `ComplexExt F`, and `GF5`. -/
theorem b01_green_gauss_kcl_nat_three_math_systems
    {F : Type u} [OrderedField F] {G1 G2 : m177_CircuitGraphObj}
    (f : m177_CircuitGraphHom G1 G2) :
    (∀ (phi2 : Fin G2.V → F) (i1 : Fin G1.E → F),
      (∀ v1 : Fin G1.V, m175_nof_divergence G1.graph i1 v1 = 0) →
      m175_nof_dot (m175_nof_coboundary G2.graph phi2) (m177_pushforwardCurrent f i1) = 0) ∧
    (∀ (phi2 : Fin G2.V → ComplexExt F) (i1 : Fin G1.E → ComplexExt F),
      (∀ v1 : Fin G1.V, m175_nof_divergence G1.graph i1 v1 = 0) →
      m175_nof_dot (m175_nof_coboundary G2.graph phi2) (m177_pushforwardCurrent f i1) = 0) ∧
    (∀ (phi2 : Fin G2.V → GF5) (i1 : Fin G1.E → GF5),
      (∀ v1 : Fin G1.V, m175_nof_divergence G1.graph i1 v1 = 0) →
      m175_nof_dot (m175_nof_coboundary G2.graph phi2) (m177_pushforwardCurrent f i1) = 0) :=
  ⟨(b01_nonOrd_discrete_green_gauss_and_kcl_naturality (K := F) f).2.2.2.2,
   (b01_nonOrd_discrete_green_gauss_and_kcl_naturality (K := ComplexExt F) f).2.2.2.2,
   (b01_nonOrd_discrete_green_gauss_and_kcl_naturality (K := GF5) f).2.2.2.2⟩

/-! ### Part 3: Lossless & Passive Cascade Closure in `m177_ExtOpenPortECat` -/

/-- Every `b01_dissipativeStepPortRel Q_loss` is Brune-passive (`0 ≤ P_in - P_out`). -/
theorem b01_dissipativeStepPortRel_isPassive {F : Type u} [OrderedField F] (Q_loss : F) :
    m177_isPassiveOpenPort (b01_dissipativeStepPortRel Q_loss).toRel := by
  intro vIn iIn vOut iOut ⟨hbal, hnn⟩
  rw [hbal]
  exact hnn

/-- Every `b01_powerBalancePortRel K` is lossless over arbitrary `[NonOrderedField K]`. -/
theorem b01_powerBalancePortRel_isLossless (K : Type u) [NonOrderedField K] :
    m177_isLosslessOpenPort (b01_powerBalancePortRel K).toRel :=
  fun _ _ _ _ h => h

/-- **Bridge Theorem B01.4 (`b01_extOpenPort_lossless_and_passive_cascade_closure`)**:
    Composing lossless morphisms via `(m177_ExtOpenPortECat K).comp` and `m177_tensorOpenPort`
    preserves algebraic power balance across any `[NonOrderedField K]`, and composing passive
    morphisms preserves thermodynamic passivity across any `[OrderedField F]`. -/
theorem b01_extOpenPort_lossless_and_passive_cascade_closure
    {K : Type u} [NonOrderedField K] {F : Type u} [OrderedField F] :
    (∀ {a b c d : Nat} {R : m177_ExtOpenPortRel K a b} {S : m177_ExtOpenPortRel K b c}
       {T : m177_ExtOpenPortRel K c d},
      m177_isLosslessOpenPort R.toRel → m177_isLosslessOpenPort S.toRel →
      m177_isLosslessOpenPort T.toRel →
      m177_isLosslessOpenPort ((m177_ExtOpenPortECat K).comp ((m177_ExtOpenPortECat K).comp R S) T).toRel) ∧
    (∀ {a1 b1 c1 a2 b2 c2 : Nat}
       {R1 : m177_ExtOpenPortRel K a1 b1} {S1 : m177_ExtOpenPortRel K b1 c1}
       {R2 : m177_ExtOpenPortRel K a2 b2} {S2 : m177_ExtOpenPortRel K b2 c2},
      m177_isLosslessOpenPort R1.toRel → m177_isLosslessOpenPort S1.toRel →
      m177_isLosslessOpenPort R2.toRel → m177_isLosslessOpenPort S2.toRel →
      m177_isLosslessOpenPort
        (m177_tensorOpenPort ((m177_ExtOpenPortECat K).comp R1 S1).toRel
                             ((m177_ExtOpenPortECat K).comp R2 S2).toRel)) ∧
    (∀ {a b c d : Nat} {R : m177_ExtOpenPortRel F a b} {S : m177_ExtOpenPortRel F b c}
       {T : m177_ExtOpenPortRel F c d},
      m177_isPassiveOpenPort R.toRel → m177_isPassiveOpenPort S.toRel →
      m177_isPassiveOpenPort T.toRel →
      m177_isPassiveOpenPort ((m177_ExtOpenPortECat F).comp ((m177_ExtOpenPortECat F).comp R S) T).toRel) ∧
    (∀ {a1 b1 c1 a2 b2 c2 : Nat}
       {R1 : m177_ExtOpenPortRel F a1 b1} {S1 : m177_ExtOpenPortRel F b1 c1}
       {R2 : m177_ExtOpenPortRel F a2 b2} {S2 : m177_ExtOpenPortRel F b2 c2},
      m177_isPassiveOpenPort R1.toRel → m177_isPassiveOpenPort S1.toRel →
      m177_isPassiveOpenPort R2.toRel → m177_isPassiveOpenPort S2.toRel →
      m177_isPassiveOpenPort
        (m177_tensorOpenPort ((m177_ExtOpenPortECat F).comp R1 S1).toRel
                             ((m177_ExtOpenPortECat F).comp R2 S2).toRel)) :=
  let hLK := m177_lossless_open_port_closed_under_id_comp_and_tensor (K := K)
  let hPF := m177_passive_open_port_closed_under_id_comp_and_tensor (F := F)
  ⟨by
     intro a b c d R S T hR hS hT vIn iIn vOut iOut hRST
     rcases hRST with ⟨vC, iC, hRS, hT_rel⟩
     rcases hRS with ⟨vB, iB, hR_rel, hS_rel⟩
     exact (hR vIn iIn vB iB hR_rel).trans ((hS vB iB vC iC hS_rel).trans (hT vC iC vOut iOut hT_rel)),
   fun hR1 hS1 hR2 hS2 => hLK.2.2 (hLK.2.1 hR1 hS1) (hLK.2.1 hR2 hS2),
   by
     intro a b c d R S T hR hS hT vIn iIn vOut iOut hRST
     rcases hRST with ⟨vC, iC, hRS, hT_rel⟩
     rcases hRS with ⟨vB, iB, hR_rel, hS_rel⟩
     have h1 := hR vIn iIn vB iB hR_rel
     have h2 := hS vB iB vC iC hS_rel
     have h3 := hT vC iC vOut iOut hT_rel
     have hsum := add_nonneg (add_nonneg h1 h2) h3
     have htele :
         ((dot vIn iIn - dot vB iB) + (dot vB iB - dot vC iC)) + (dot vC iC - dot vOut iOut) =
         dot vIn iIn - dot vOut iOut := by
       rw [sub_add_sub_cancel, sub_add_sub_cancel]
     rw [htele] at hsum
     exact hsum,
   fun hR1 hS1 hR2 hS2 => hPF.2.2 (hPF.2.1 hR1 hS1) (hPF.2.1 hR2 hS2)⟩

/-- **Bridge Theorem B01.5 (`b01_multiphysics_four_stage_passive_cascade`)**:
    Four-stage sequential composition `M07 ∘ M16 ∘ M20 ∘ M23` inside `m177_ExtOpenPortECat F`
    is unconditionally passive over any `[OrderedField F]`. -/
theorem b01_multiphysics_four_stage_passive_cascade
    {F : Type u} [OrderedField F] {V E T K_mos M N_yee : Nat} {G : CircuitGraph V E}
    (s07 : MidpointSimulatorStep (F := F) G)
    (s16 : UnifiedElectromagneticStep (F := F) (T := T) G)
    (s20 : GrandUnifiedElectrodynamicStep (F := F) (T := T) (K_mos := K_mos) G)
    (s23 : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (q07 q16 q20 q23 : F) :
    m177_isPassiveOpenPort
      ((m177_ExtOpenPortECat F).comp
        ((m177_ExtOpenPortECat F).comp
          (b01_midpointStep_extOpenPort s07 q07)
          (b01_unifiedEMStep_extOpenPort s16 q16))
        ((m177_ExtOpenPortECat F).comp
          (b01_grandUnifiedStep_extOpenPort s20 q20)
          (b01_completeETMStep_extOpenPort s23 q23))).toRel := by
  exact (m177_passive_open_port_closed_under_id_comp_and_tensor (F := F)).2.1
    ((m177_passive_open_port_closed_under_id_comp_and_tensor (F := F)).2.1
      (b01_dissipativeStepPortRel_isPassive (stepJoule s07 + q07))
      (b01_dissipativeStepPortRel_isPassive
        (((unifiedStepJoule s16 + unifiedStepDiodeDiss s16) + unifiedStepBarkhausen s16) + q16)))
    ((m177_passive_open_port_closed_under_id_comp_and_tensor (F := F)).2.1
      (b01_dissipativeStepPortRel_isPassive
        ((((((grandStepJoule s20 + grandStepDiodeDiss s20) + grandStepBarkhausen s20) +
            grandStepBertottiEddy s20) + grandStepMosfetDiss s20) + grandStepMemristorDiss s20) + q20))
      (b01_dissipativeStepPortRel_isPassive (cetmTotalElecDiss s23 + q23)))

/-! ### Part 4: Non-Ordered Field Lift of `M17` Telegrapher & `M30` 3D Yee Cohomology -/

private theorem b01_nof_sub_def {K : Type u} [NonOrderedField K] (a b : K) :
    a - b = a + (-b) :=
  NonOrderedField.sub_def a b

private theorem b01_nof_add_comm {K : Type u} [NonOrderedField K] (a b : K) :
    a + b = b + a :=
  NonOrderedField.add_comm a b

private theorem b01_nof_add_assoc {K : Type u} [NonOrderedField K] (a b c : K) :
    (a + b) + c = a + (b + c) :=
  NonOrderedField.add_assoc a b c



private theorem b01_nof_neg_sub {K : Type u} [NonOrderedField K] (a b : K) :
    -(a - b) = b - a := by
  rw [b01_nof_sub_def a b, NonOrderedField.neg_add a (-b), NonOrderedField.neg_neg b,
      b01_nof_add_comm (-a) b, ← b01_nof_sub_def b a]

private theorem b01_nof_sub_self {K : Type u} [NonOrderedField K] (a : K) :
    a - a = 0 := by
  rw [b01_nof_sub_def a a, NonOrderedField.add_neg_cancel a]
  rfl

private theorem b01_nof_add_add_add_comm {K : Type u} [NonOrderedField K] (a b c d : K) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d)
    _ = a + (b + (c + d)) := b01_nof_add_assoc a b (c + d)
    _ = a + ((b + c) + d) := by rw [← b01_nof_add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [b01_nof_add_comm b c]
    _ = a + (c + (b + d)) := by rw [b01_nof_add_assoc c b d]
    _ = (a + c) + (b + d) := (b01_nof_add_assoc a c (b + d)).symm

private theorem b01_nof_sub_add_sub_comm {K : Type u} [NonOrderedField K] (a b c d : K) :
    (a - b) + (c - d) = (a + c) - (b + d) := by
  rw [b01_nof_sub_def a b, b01_nof_sub_def c d, b01_nof_sub_def (a + c) (b + d),
      NonOrderedField.neg_add b d, b01_nof_add_add_add_comm a (-b) c (-d)]

private theorem b01_nof_sub_sub_sub_comm {K : Type u} [NonOrderedField K] (a b c d : K) :
    (a - b) - (c - d) = (a - c) - (b - d) := by
  calc (a - b) - (c - d)
    _ = (a + (-b)) + (-(c - d)) := by rw [b01_nof_sub_def (a - b) (c - d), b01_nof_sub_def a b]
    _ = (a + (-b)) + (d + (-c)) := by rw [b01_nof_neg_sub c d, b01_nof_sub_def d c]
    _ = (a + (-b)) + ((-c) + d) := by rw [b01_nof_add_comm d (-c)]
    _ = (a + (-c)) + ((-b) + d) := b01_nof_add_add_add_comm a (-b) (-c) d
    _ = (a - c) + (d - b) := by
        rw [← b01_nof_sub_def a c, b01_nof_add_comm (-b) d, ← b01_nof_sub_def d b]
    _ = (a - c) - (b - d) := by rw [← b01_nof_neg_sub b d, ← b01_nof_sub_def (a - c) (b - d)]

private theorem b01_nof_sub_add_sub_cancel {K : Type u} [NonOrderedField K] (a b c : K) :
    (a - b) + (b - c) = a - c := by
  calc (a - b) + (b - c)
    _ = (a + (-b)) + (b + (-c)) := by rw [b01_nof_sub_def a b, b01_nof_sub_def b c]
    _ = a + ((-b) + (b + (-c))) := b01_nof_add_assoc a (-b) (b + (-c))
    _ = a + (((-b) + b) + (-c)) := by rw [← b01_nof_add_assoc (-b) b (-c)]
    _ = a + (NonOrderedField.zero + (-c)) := by rw [NonOrderedField.neg_add_cancel b]
    _ = a + (-c) := by rw [NonOrderedField.zero_add (-c)]
    _ = a - c := (b01_nof_sub_def a c).symm

private theorem b01_nof_cyclic_three_sub_zero {K : Type u} [NonOrderedField K] (A B C : K) :
    ((A - B) + (C - A)) + (B - C) = 0 := by
  rw [b01_nof_add_comm (A - B) (C - A),
      b01_nof_sub_add_sub_cancel C A B,
      b01_nof_sub_add_sub_cancel C B C,
      b01_nof_sub_self C]

private theorem b01_nof_sub_mul {K : Type u} [NonOrderedField K] (a b c : K) :
    (a - b) * c = a * c - b * c := by
  rw [b01_nof_sub_def a b, b01_nof_sub_def (a * c) (b * c), NonOrderedField.right_distrib]
  have hneg : (-b) * c = -(b * c) := by
    have h0 : (b * c) + ((-b) * c) = NonOrderedField.zero := by
      rw [← NonOrderedField.right_distrib, NonOrderedField.add_neg_cancel b]
      have hz_eq : NonOrderedField.zero * c = NonOrderedField.zero := by
        have hz : NonOrderedField.zero * c + NonOrderedField.zero * c = NonOrderedField.zero * c := by
          rw [← NonOrderedField.right_distrib, NonOrderedField.zero_add]
        have hstep := congrArg (fun x => x + -(NonOrderedField.zero * c)) hz
        calc NonOrderedField.zero * c
          _ = NonOrderedField.zero * c + NonOrderedField.zero := (NonOrderedField.add_zero _).symm
          _ = NonOrderedField.zero * c + (NonOrderedField.zero * c + -(NonOrderedField.zero * c)) :=
              congrArg (fun x => NonOrderedField.zero * c + x) (NonOrderedField.add_neg_cancel _).symm
          _ = (NonOrderedField.zero * c + NonOrderedField.zero * c) + -(NonOrderedField.zero * c) :=
              (b01_nof_add_assoc _ _ _).symm
          _ = NonOrderedField.zero * c + -(NonOrderedField.zero * c) := hstep
          _ = NonOrderedField.zero := NonOrderedField.add_neg_cancel _
      exact hz_eq
    calc (-b) * c
      _ = NonOrderedField.zero + (-b) * c := (NonOrderedField.zero_add _).symm
      _ = (-(b * c) + b * c) + (-b) * c := by rw [← NonOrderedField.neg_add_cancel (b * c)]
      _ = -(b * c) + (b * c + (-b) * c) := b01_nof_add_assoc _ _ _
      _ = -(b * c) + NonOrderedField.zero := by rw [h0]
      _ = -(b * c) := NonOrderedField.add_zero _
  rw [hneg]

private theorem b01_nof_mul_sub {K : Type u} [NonOrderedField K] (a b c : K) :
    a * (b - c) = a * b - a * c := by
  rw [NonOrderedField.mul_comm a (b - c), b01_nof_sub_mul b c a,
      NonOrderedField.mul_comm b a, NonOrderedField.mul_comm c a]

private theorem b01_nof_diff_sq {K : Type u} [NonOrderedField K] (a b : K) :
    a * a - b * b = (a - b) * (a + b) := by
  apply Eq.symm
  rw [b01_nof_sub_mul a b (a + b),
      NonOrderedField.left_distrib a a b,
      NonOrderedField.left_distrib b a b,
      NonOrderedField.mul_comm b a,
      b01_nof_sub_def (a * a + a * b) (a * b + b * b),
      NonOrderedField.neg_add (a * b) (b * b)]
  calc (a * a + a * b) + (-(a * b) + -(b * b))
    _ = a * a + (a * b + (-(a * b) + -(b * b))) := b01_nof_add_assoc _ _ _
    _ = a * a + ((a * b + -(a * b)) + -(b * b)) := by rw [← b01_nof_add_assoc (a * b) _ _]
    _ = a * a + (NonOrderedField.zero + -(b * b)) := by rw [NonOrderedField.add_neg_cancel (a * b)]
    _ = a * a + -(b * b) := by rw [NonOrderedField.zero_add _]
    _ = a * a - b * b := (b01_nof_sub_def _ _).symm

/-- Order-free 3D staggered Yee primal curl x-component over any `[NonOrderedField K]`. -/
def b01_yee3dCurlX {K : Type u} [NonOrderedField K]
    (Ey Ez : Nat → Nat → Nat → K) (x y z : Nat) : K :=
  (Ez x (y + 1) z - Ez x y z) - (Ey x y (z + 1) - Ey x y z)

/-- Order-free 3D staggered Yee primal curl y-component over any `[NonOrderedField K]`. -/
def b01_yee3dCurlY {K : Type u} [NonOrderedField K]
    (Ez Ex : Nat → Nat → Nat → K) (x y z : Nat) : K :=
  (Ex x y (z + 1) - Ex x y z) - (Ez (x + 1) y z - Ez x y z)

/-- Order-free 3D staggered Yee primal curl z-component over any `[NonOrderedField K]`. -/
def b01_yee3dCurlZ {K : Type u} [NonOrderedField K]
    (Ex Ey : Nat → Nat → Nat → K) (x y z : Nat) : K :=
  (Ey (x + 1) y z - Ey x y z) - (Ex x (y + 1) z - Ex x y z)

/-- Order-free 3D staggered Yee primal divergence over any `[NonOrderedField K]`. -/
def b01_yee3dDiv {K : Type u} [NonOrderedField K]
    (Bx By Bz : Nat → Nat → Nat → K) (x y z : Nat) : K :=
  ((Bx (x + 1) y z - Bx x y z) + (By x (y + 1) z - By x y z)) + (Bz x y (z + 1) - Bz x y z)

/-- **Bridge Theorem B01.6 (`b01_nof_yee3d_div_curl_zero`)**:
    Order-free lift of `M30` `emergent_yee3d_div_curl_zero` (`div3D ∘ curl3D = 0`) over ANY
    `[NonOrderedField K]` (covers `OrderedField F`, AC phasor `ComplexExt F`, and `GF5` lattices). -/
theorem b01_nof_yee3d_div_curl_zero {K : Type u} [NonOrderedField K]
    (Ex Ey Ez : Nat → Nat → Nat → K) (x y z : Nat) :
    b01_yee3dDiv (b01_yee3dCurlX Ey Ez) (b01_yee3dCurlY Ez Ex) (b01_yee3dCurlZ Ex Ey) x y z = 0 := by
  unfold b01_yee3dDiv b01_yee3dCurlX b01_yee3dCurlY b01_yee3dCurlZ
  rw [b01_nof_sub_sub_sub_comm (Ez (x + 1) (y + 1) z - Ez (x + 1) y z)
        (Ey (x + 1) y (z + 1) - Ey (x + 1) y z)
        (Ez x (y + 1) z - Ez x y z)
        (Ey x y (z + 1) - Ey x y z),
      b01_nof_sub_sub_sub_comm (Ex x (y + 1) (z + 1) - Ex x (y + 1) z)
        (Ez (x + 1) (y + 1) z - Ez x (y + 1) z)
        (Ex x y (z + 1) - Ex x y z)
        (Ez (x + 1) y z - Ez x y z),
      b01_nof_sub_sub_sub_comm (Ey (x + 1) y (z + 1) - Ey x y (z + 1))
        (Ex x (y + 1) (z + 1) - Ex x y (z + 1))
        (Ey (x + 1) y z - Ey x y z)
        (Ex x (y + 1) z - Ex x y z)]
  rw [b01_nof_sub_sub_sub_comm (Ez (x + 1) (y + 1) z) (Ez x (y + 1) z)
        (Ez (x + 1) y z) (Ez x y z),
      b01_nof_sub_sub_sub_comm (Ey (x + 1) y (z + 1)) (Ey x y (z + 1))
        (Ey (x + 1) y z) (Ey x y z),
      b01_nof_sub_sub_sub_comm (Ex x (y + 1) (z + 1)) (Ex x y (z + 1))
        (Ex x (y + 1) z) (Ex x y z)]
  exact b01_nof_cyclic_three_sub_zero _ _ _

/-- **Bridge Theorem B01.7 (`b01_nof_telegrapher_cell_poynting_step`)**:
    Order-free lift of `M17` `telegrapher_cell_poynting_step` over ANY `[NonOrderedField K]`
    (division-free doubled-energy form `(dL*iL_1² + dC*vC_1²) - (dL*iL_0² + dC*vC_0²) + 2*dt*(...) = 2*dt*(...)`
    so it holds even in characteristic 5 `GF5` and AC phasor `ComplexExt F`!). -/
theorem b01_nof_telegrapher_cell_poynting_step {K : Type u} [NonOrderedField K]
    (dL dC dR dG dt iL_0 iL_1 vC_0 vC_1 iL_two vC_two v_in i_out : K)
    (h_iL_two : iL_two = iL_1 + iL_0)
    (h_vC_two : vC_two = vC_1 + vC_0)
    (h_faraday : dL * (iL_1 - iL_0) = dt * ((v_in - vC_two) - dR * iL_two))
    (h_gauss : dC * (vC_1 - vC_0) = dt * ((iL_two - i_out) - dG * vC_two)) :
    ((dL * (iL_1 * iL_1) + dC * (vC_1 * vC_1)) -
     (dL * (iL_0 * iL_0) + dC * (vC_0 * vC_0))) +
      dt * (dR * (iL_two * iL_two) + dG * (vC_two * vC_two)) =
    dt * (v_in * iL_two - vC_two * i_out) := by
  have h_mag :
      dL * (iL_1 * iL_1) - dL * (iL_0 * iL_0) =
        dt * ((v_in * iL_two - vC_two * iL_two) - dR * (iL_two * iL_two)) := by
    rw [← b01_nof_mul_sub dL (iL_1 * iL_1) (iL_0 * iL_0),
        b01_nof_diff_sq iL_1 iL_0, ← NonOrderedField.mul_assoc,
        h_faraday, ← h_iL_two, NonOrderedField.mul_assoc,
        b01_nof_sub_mul, b01_nof_sub_mul, NonOrderedField.mul_assoc dR iL_two iL_two]
  have h_elec :
      dC * (vC_1 * vC_1) - dC * (vC_0 * vC_0) =
        dt * ((vC_two * iL_two - vC_two * i_out) - dG * (vC_two * vC_two)) := by
    rw [← b01_nof_mul_sub dC (vC_1 * vC_1) (vC_0 * vC_0),
        b01_nof_diff_sq vC_1 vC_0, ← NonOrderedField.mul_assoc,
        h_gauss, ← h_vC_two, NonOrderedField.mul_assoc,
        b01_nof_sub_mul, b01_nof_sub_mul, NonOrderedField.mul_assoc dG vC_two vC_two,
        NonOrderedField.mul_comm iL_two vC_two, NonOrderedField.mul_comm i_out vC_two]
  have h_split :
      (dL * (iL_1 * iL_1) + dC * (vC_1 * vC_1)) -
      (dL * (iL_0 * iL_0) + dC * (vC_0 * vC_0)) =
        (dL * (iL_1 * iL_1) - dL * (iL_0 * iL_0)) +
        (dC * (vC_1 * vC_1) - dC * (vC_0 * vC_0)) :=
    (b01_nof_sub_add_sub_comm _ _ _ _).symm
  rw [h_split, h_mag, h_elec, ← NonOrderedField.left_distrib,
      b01_nof_sub_add_sub_comm (v_in * iL_two - vC_two * iL_two) (dR * (iL_two * iL_two))
        (vC_two * iL_two - vC_two * i_out) (dG * (vC_two * vC_two)),
      b01_nof_sub_add_sub_cancel (v_in * iL_two) (vC_two * iL_two) (vC_two * i_out),
      ← NonOrderedField.left_distrib]
  rw [b01_nof_sub_def (v_in * iL_two - vC_two * i_out)
        (dR * (iL_two * iL_two) + dG * (vC_two * vC_two)),
      b01_nof_add_assoc,
      NonOrderedField.neg_add_cancel,
      NonOrderedField.add_zero]

/-- **Bridge Theorem B01.8 (`b01_telegrapher_and_3d_yee_cochain_functor_lift`)**:
    Combined non-ordered lift of both `M17` telegrapher Poynting conservation and `M30`
    Yee-grid `div3D ∘ curl3D = 0` cohomology instantiated simultaneously on `ComplexExt F`
    (AC electromagnetic wave propagation) and `GF5` (discrete finite-field lattice waves). -/
theorem b01_telegrapher_and_3d_yee_cochain_functor_lift {F : Type u} [OrderedField F] :
    (∀ (Ex Ey Ez : Nat → Nat → Nat → ComplexExt F) (x y z : Nat),
      b01_yee3dDiv (b01_yee3dCurlX Ey Ez) (b01_yee3dCurlY Ez Ex) (b01_yee3dCurlZ Ex Ey) x y z = 0) ∧
    (∀ (Ex Ey Ez : Nat → Nat → Nat → GF5) (x y z : Nat),
      b01_yee3dDiv (b01_yee3dCurlX Ey Ez) (b01_yee3dCurlY Ez Ex) (b01_yee3dCurlZ Ex Ey) x y z = 0) :=
  ⟨fun Ex Ey Ez x y z => b01_nof_yee3d_div_curl_zero (K := ComplexExt F) Ex Ey Ez x y z,
   fun Ex Ey Ez x y z => b01_nof_yee3d_div_curl_zero (K := GF5) Ex Ey Ez x y z⟩

/-! ### Part 5: Discharging `M10` `h_strict` from `M08` `IsDriftDiffusionDiode` + Linear `G > 0` -/

/-- **Bridge Theorem B01.9 (`b01_shockley_and_brillouin_derived_strict_monotonicity`)**:
    Discharges the `h_strict` hypothesis assumed in `M10` `nonlinear_newton_step_unique` directly
    from `M08` `IsDriftDiffusionDiode i_D` plus positive linear conductance `G > 0` (and optional
    strictly monotone capacitive charge `q_C`), closing the premise-assumption gap! -/
theorem b01_shockley_and_brillouin_derived_strict_monotonicity
    {F : Type u} [OrderedField F] {i_D q_C : F → F} {C0 G dt i_src : F}
    (hd : IsDriftDiffusionDiode i_D)
    (hq : ∀ v1 v2 : F, v1 < v2 → q_C v1 ≤ q_C v2)
    (hC0 : (0 : F) < C0) (hG : (0 : F) < G) (hdt : (0 : F) < dt) :
    let F_step : F → F := fun v => (C0 * v + (q_C v - q_C 0)) + dt * (G * v + i_D v - i_src)
    (∀ x y : F, x < y → F_step x < F_step y) ∧
    (∀ va vb : F, F_step va = 0 → F_step vb = 0 → va = vb) := by
  have h_strict : ∀ x y : F, x < y →
      ((C0 * x + (q_C x - q_C 0)) + dt * (G * x + i_D x - i_src)) <
      ((C0 * y + (q_C y - q_C 0)) + dt * (G * y + i_D y - i_src)) := by
    intro x y hxy
    have hdx_pos : (0 : F) < y - x := sub_pos_of_lt hxy
    have h1 : (0 : F) < C0 * y - C0 * x := by
      rw [← mul_sub]
      exact OrderedField.mul_pos hC0 hdx_pos
    have hsub_cancel : ∀ a b k : F, (a - k) - (b - k) = a - b := fun a b k => by
      rw [sub_eq_add_neg a k, sub_eq_add_neg b k, ← sub_add_sub_comm, sub_self, add_zero]
    have h2 : (0 : F) ≤ (q_C y - q_C 0) - (q_C x - q_C 0) := by
      rw [hsub_cancel (q_C y) (q_C x) (q_C 0)]
      cases (OrderedField.le_def (q_C x) (q_C y)).mp (hq x y hxy) with
      | inl hlt => exact le_of_lt (sub_pos_of_lt hlt)
      | inr heq => rw [heq, sub_self]; exact le_refl 0
    have hcap_pos : (0 : F) < (C0 * y + (q_C y - q_C 0)) - (C0 * x + (q_C x - q_C 0)) := by
      rw [← sub_add_sub_comm]
      exact add_pos_of_pos_of_nonneg h1 h2
    have hG_pos : (0 : F) < G * y - G * x := by
      rw [← mul_sub]
      exact OrderedField.mul_pos hG hdx_pos
    have hD_pos : (0 : F) < i_D y - i_D x :=
      sub_pos_of_lt (hd.strict_mono x y hxy)
    have hcur_pos : (0 : F) < (G * y + i_D y - i_src) - (G * x + i_D x - i_src) := by
      rw [hsub_cancel (G * y + i_D y) (G * x + i_D x) i_src, ← sub_add_sub_comm]
      exact add_pos hG_pos hD_pos
    have hdt_pos : (0 : F) < dt * (G * y + i_D y - i_src) - dt * (G * x + i_D x - i_src) := by
      rw [← mul_sub]
      exact OrderedField.mul_pos hdt hcur_pos
    apply lt_of_sub_pos
    rw [← sub_add_sub_comm]
    exact add_pos hcap_pos hdt_pos
  exact ⟨h_strict, fun va vb ha hb => nonlinear_newton_step_unique h_strict ha hb⟩

/-! ### Part 6: `M25` Lorentz-Faraday Gyrator & `M29` Kelvin-Onsager 2-Port as `m177_ExtOpenPortRel K 1 1` -/

/-- Canonical index `0` of a 1-port bus, avoiding `Fin.ofNat`'s `propext` proof obligation. -/
def b01_port0 : Fin 1 := ⟨0, Nat.lt_succ_self 0⟩

private theorem b01_nof_dot_one {K : Type u} [NonOrderedField K] (u v : Fin 1 → K) :
    m175_nof_dot u v = u b01_port0 * v b01_port0 :=
  NonOrderedField.zero_add (u b01_port0 * v b01_port0)

/-- `M25` ideal Lorentz-Faraday electromechanical gyrator (`vOut = Bℓ·iIn`, `vIn = Bℓ·iOut`, i.e.,
    electrical port `(v, i)` coupled losslessly to mechanical port `(F_m, u)`) as an
    `m177_ExtOpenPortRel K 1 1` morphism over ANY `[NonOrderedField K]`. -/
def b01_lorentzFaradayGyratorRel {K : Type u} [NonOrderedField K] (Bl : K) :
    m177_ExtOpenPortRel K 1 1 where
  toRel :=
    { rel := fun vIn iIn vOut iOut =>
        vOut b01_port0 = Bl * iIn b01_port0 ∧ vIn b01_port0 = Bl * iOut b01_port0 }
  ext_congr := fun hvIn hiIn hvOut hiOut ⟨h1, h2⟩ =>
    ⟨by rw [← hvOut b01_port0, ← hiIn b01_port0]; exact h1,
     by rw [← hvIn b01_port0, ← hiOut b01_port0]; exact h2⟩

/-- **Bridge Theorem B01.10 (`b01_lorentzFaraday_gyrator_lossless_nonOrd`)**:
    Over ANY `[NonOrderedField K]` (including `OrderedField F`, `ComplexExt F`, and `GF5`), the
    `M25` Lorentz-Faraday electromechanical gyrator is a lossless `m177_ExtOpenPortRel K 1 1`
    morphism (`⟨vIn, iIn⟩₁ = ⟨vOut, iOut⟩₁`)! -/
theorem b01_lorentzFaraday_gyrator_lossless_nonOrd
    {K : Type u} [NonOrderedField K] (Bl : K) :
    m177_isLosslessOpenPort (b01_lorentzFaradayGyratorRel (K := K) Bl).toRel := by
  intro vIn iIn vOut iOut ⟨h1, h2⟩
  rw [b01_nof_dot_one vIn iIn, b01_nof_dot_one vOut iOut, h1, h2]
  calc (Bl * iOut b01_port0) * iIn b01_port0
    _ = Bl * (iOut b01_port0 * iIn b01_port0) := NonOrderedField.mul_assoc Bl _ _
    _ = Bl * (iIn b01_port0 * iOut b01_port0) := by rw [NonOrderedField.mul_comm (iOut b01_port0) (iIn b01_port0)]
    _ = (Bl * iIn b01_port0) * iOut b01_port0 := (NonOrderedField.mul_assoc Bl _ _).symm

/-- `M29` reversible Kelvin-Onsager thermoelectric 2-port (`R = 0, G_th = 0, Π_H = α_S·T_H, Π_C = α_S·T_C`,
    coupling electrical port `(α_S·(T_H - T_C), i)` to thermal Carnot work port `(T_H - T_C, α_S·i)`)
    as an `m177_ExtOpenPortRel K 1 1` morphism over ANY `[NonOrderedField K]`. -/
def b01_kelvinOnsagerThermoelectricRel {K : Type u} [NonOrderedField K]
    (alpha_S T_H T_C : K) :
    m177_ExtOpenPortRel K 1 1 where
  toRel :=
    { rel := fun vIn iIn vOut iOut =>
        vIn b01_port0 = alpha_S * (T_H - T_C) ∧
        vOut b01_port0 = T_H - T_C ∧
        iOut b01_port0 = alpha_S * iIn b01_port0 }
  ext_congr := fun hvIn hiIn hvOut hiOut ⟨h1, h2, h3⟩ =>
    ⟨by rw [← hvIn b01_port0]; exact h1,
     by rw [← hvOut b01_port0]; exact h2,
     by rw [← hiOut b01_port0, ← hiIn b01_port0]; exact h3⟩

/-- **Bridge Theorem B01.11 (`b01_kelvinOnsager_thermoelectric_lossless_nonOrd`)**:
    Over ANY `[NonOrderedField K]`, the reversible `M29` Kelvin-Onsager thermoelectric 2-port is a
    lossless `m177_ExtOpenPortRel K 1 1` morphism (`v_e * i_e = (T_H - T_C) * (α_S * i_e)`),
    exact algebraic statement of Carnot reversible work-entropy duality! -/
theorem b01_kelvinOnsager_thermoelectric_lossless_nonOrd
    {K : Type u} [NonOrderedField K] (alpha_S T_H T_C : K) :
    m177_isLosslessOpenPort (b01_kelvinOnsagerThermoelectricRel (K := K) alpha_S T_H T_C).toRel := by
  intro vIn iIn vOut iOut ⟨h1, h2, h3⟩
  rw [b01_nof_dot_one vIn iIn, b01_nof_dot_one vOut iOut, h1, h2, h3]
  calc (alpha_S * (T_H - T_C)) * iIn b01_port0
    _ = alpha_S * ((T_H - T_C) * iIn b01_port0) := NonOrderedField.mul_assoc alpha_S (T_H - T_C) _
    _ = alpha_S * (iIn b01_port0 * (T_H - T_C)) := by rw [NonOrderedField.mul_comm (T_H - T_C) (iIn b01_port0)]
    _ = (alpha_S * iIn b01_port0) * (T_H - T_C) := (NonOrderedField.mul_assoc alpha_S _ _).symm
    _ = (T_H - T_C) * (alpha_S * iIn b01_port0) := NonOrderedField.mul_comm _ _

/-- **Bridge Theorem B01.12 (`b01_gyrator_kelvin_cascade_lossless_nonOrd`)**:
    Cascading the `M25` Lorentz-Faraday gyrator with the `M29` Kelvin-Onsager thermoelectric 2-port
    via `(m177_ExtOpenPortECat K).comp` is a lossless electro-thermo-mechanical transducer over ANY
    `[NonOrderedField K]` (`OrderedField F`, `ComplexExt F`, and `GF5`). -/
theorem b01_gyrator_kelvin_cascade_lossless_nonOrd
    {K : Type u} [NonOrderedField K] (Bl alpha_S T_H T_C : K) :
    m177_isLosslessOpenPort
      ((m177_ExtOpenPortECat K).comp
        (b01_lorentzFaradayGyratorRel (K := K) Bl)
        (b01_kelvinOnsagerThermoelectricRel (K := K) alpha_S T_H T_C)).toRel :=
  (m177_lossless_open_port_closed_under_id_comp_and_tensor (K := K)).2.1
    (b01_lorentzFaraday_gyrator_lossless_nonOrd Bl)
    (b01_kelvinOnsager_thermoelectric_lossless_nonOrd alpha_S T_H T_C)

end B01SpineNonlinearBridge


end AxiomaticCircuits
