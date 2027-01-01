import FieldLean.Core.Meta.CategoriesAndDuality
import FieldLean.Hardware.TurnkeyPcbaUniversalCircuitTheory
import FieldLean.Hardware.TurnkeyPcbaSweepLineDrc

set_option autoImplicit false

/-!
# Categorical Scaling, Open-World Physics Plugins & Linear Witness-Reflection (`TKP-SCAL34`–`TKP-SCAL36`)

Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`,
`0 warnings`, `0 maxHeartbeats` overrides, `0` degenerate thin `equiv`) Setoid-enriched categorical
scaling and witness-reflection foundations for universal PCBA / EDA synthesis and signoff:

1. **TKP-SCAL34 — Open-World Lax-Monoidal Physics Plugin Product & Schur-Complement Passivity**:
   - Extensible `OpenPhysicsPlugin Block combine` interface, genuinely non-thin
     `OpenPhysicsPluginUCat` (`openPhysicsPluginUCat_non_thin`), monoidal product soundness
     (`openPhysics_plugin_list_product_sound`), and three concrete zero-axiom physics plugins over
     `UniversalCircuitBlock` (`iec62368HvCreepagePlugin`, `diffPairSkewImpedancePlugin`,
     `thermalSoaPlugin`).
   - Exact algebraic Schur-complement / Kron-reduction black-box passivity compression over
     arbitrary `[OrderedField F]` (`schur_complement_macromodel_preserves_passivity`): scalar 1-port +
     1-internal node, general `n`-port + 1-internal node completing-the-square variational KCL
     minimization identity, and arbitrary `k`-internal-node inductive compression.
2. **TKP-SCAL35 — Witness-Certificate Adjunction: Strictly Linear `O(M)` Zero-Sort Hyperplane-Tree
   DRC, Arbitrary-Degree `n` `L D Lᵀ` Hermite Stability & Nonzero-Gap Farkas MILP Proof Tree**:
   - Genuinely non-thin `WitnessCertificateUCat` (`witnessCertificateUCat_non_thin`).
   - Part A: `KdDrcWitness` single-pass zero-sort `O(M)` hyperplane-tree DRC verifier
     (`kdTree_witness_drc_linear_sound`), exact linear operation bound
     (`kdTree_witness_step_count_linear`), and executable builder `buildKdDrcWitness`.
   - Part B: Arbitrary-degree `n` algebraic `IsLDLT` quadratic-form factorization and strict
     positive-definiteness theorem (`ldlt_factorization_implies_strict_pos_def`), instantiated with a
     concrete 5th-degree Hurwitz polynomial `5 × 5` Hermite matrix witness
     (`hermite_ldlt_witness_implies_positive_definite`) over ANY `[OrderedField F]`.
   - Part C: Residual-dual Farkas branch-and-bound proof tree `MilpProofTree` and universal global
     optimality certification (`farkas_bnb_tree_certifies_global_opt`), plus an `rfl`-verified
     2-branch proof tree certifying `$6.00` global optimality on the 25%-gap `triangleCoverStages`.
3. **TKP-SCAL36 — Buckingham-Π Multi-Dimensional Scaling Groupoid & `O(1)` Design Transport**:
   - Constructive 3-parameter positive scaling groupoid `BuckinghamPiGroupoidUCat F`
     (`buckinghamPiGroupoidUCat_non_thin`, every morphism a constructive `UIso`), functorial action
     `scaleRlcStage` on `RlcStageParams F`, exact dimensionless transport invariance of resonance
     `ω² L C`, damping `R² C / L`, series critical damping `R² C ≥ 4 L`, normalized complex
     impedance `Z(jω)/R`, and energy-dissipation ratio (`buckingham_pi_rlc_transport_invariance`),
     plus concrete `(1 kHz, 5 V, 1 kΩ) ↦ (10 MHz, 48 V, 50 Ω)` `O(1)` design transport.
-/

namespace AxiomaticCircuits

namespace TurnkeyPcba

open FieldLean.Core

universe u

/-! ## Part 1 (TKP-SCAL34): Open-World Lax-Monoidal Physics Plugin Product & Schur-Complement Passivity -/

/-- Open-world extensible physics plugin over an arbitrary circuit block carrier `Block` and
    shared block composition operator `combine`: bundles a semantic invariant `Inv`, an executable
    `Bool` gate `check`, soundness `check → Inv`, and compositional closure `glue`. -/
structure OpenPhysicsPlugin (Block : Type u) (combine : Block → Block → Block) : Type (u + 1) where
  Inv   : Block → Prop
  check : Block → Bool
  sound : ∀ b : Block, check b = true → Inv b
  glue  : ∀ b1 b2 : Block, Inv b1 → Inv b2 → Inv (combine b1 b2)

/-- Executable conjunction of an arbitrary user-supplied list of open-world physics plugins. -/
def checkAllPlugins {Block : Type u} {combine : Block → Block → Block}
    (plugins : List (OpenPhysicsPlugin Block combine)) (b : Block) : Bool :=
  match plugins with
  | [] => true
  | p :: ps => p.check b && checkAllPlugins ps b

/-- Semantic conjunction of every physics invariant in an arbitrary plugin list. -/
def AllPluginsInv {Block : Type u} {combine : Block → Block → Block}
    (plugins : List (OpenPhysicsPlugin Block combine)) (b : Block) : Prop :=
  ∀ p, p ∈ plugins → p.Inv b

/-- Executable plugin-list checker distributes monoidally over list concatenation (`0` axioms). -/
theorem checkAllPlugins_append {Block : Type u} {combine : Block → Block → Block}
    (ps1 ps2 : List (OpenPhysicsPlugin Block combine)) (b : Block) :
    checkAllPlugins (ps1 ++ ps2) b = (checkAllPlugins ps1 b && checkAllPlugins ps2 b) := by
  induction ps1 with
  | nil => rfl
  | cons p ps ih =>
    change (p.check b && checkAllPlugins (ps ++ ps2) b) =
      ((p.check b && checkAllPlugins ps b) && checkAllPlugins ps2 b)
    rw [ih]
    cases p.check b <;> cases checkAllPlugins ps b <;> cases checkAllPlugins ps2 b <;> rfl

/-- Collapse any finite list of user-supplied physics plugins into a single composite
    `OpenPhysicsPlugin Block combine` (monoidal product closure with zero core edits). -/
def collapsePluginList {Block : Type u} {combine : Block → Block → Block}
    (plugins : List (OpenPhysicsPlugin Block combine)) :
    OpenPhysicsPlugin Block combine where
  Inv   := AllPluginsInv plugins
  check := checkAllPlugins plugins
  sound := fun b hChk => by
    induction plugins with
    | nil => intro _ hp; exact nomatch hp
    | cons p ps ih =>
      have hPair := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hChk
      intro q hq
      cases hq with
      | head => exact p.sound b hPair.1
      | tail _ htl => exact ih hPair.2 q htl
  glue  := fun b1 b2 h1 h2 p hp => p.glue b1 b2 (h1 p hp) (h2 p hp)

/-- **Genuinely Non-Thin Open-World Physics Plugin Category (`OpenPhysicsPluginUCat`)**:
    One-object Setoid-enriched monoidal category whose morphisms are open-world plugin bundles
    composed by list concatenation and equated by arity plus pointwise executable check behavior
    across all circuit blocks (`0` axioms, `0 funext`, `0` thin `equiv`). -/
def OpenPhysicsPluginUCat (Block : Type u) (combine : Block → Block → Block) :
    UCategory.{0, u + 1} Unit where
  Hom         := fun _ _ => List (OpenPhysicsPlugin Block combine)
  equiv       := fun ps1 ps2 =>
    ps1.length = ps2.length ∧ ∀ b : Block, checkAllPlugins ps1 b = checkAllPlugins ps2 b
  id          := fun _ => []
  comp        := fun ps1 ps2 => ps1 ++ ps2
  equiv_refl  := fun _ => ⟨rfl, fun _ => rfl⟩
  equiv_symm  := fun ⟨hL, hC⟩ => ⟨hL.symm, fun b => (hC b).symm⟩
  equiv_trans := fun ⟨hL1, hC1⟩ ⟨hL2, hC2⟩ => ⟨hL1.trans hL2, fun b => (hC1 b).trans (hC2 b)⟩
  comp_congr  := fun { _ _ _ ps1 ps2 qs1 qs2 } ⟨hLp, hCp⟩ ⟨hLq, hCq⟩ =>
    let hLenApp : ∀ xs ys : List (OpenPhysicsPlugin Block combine), (xs ++ ys).length = xs.length + ys.length := by
      intro xs; induction xs with
      | nil => intro ys; exact (Nat.zero_add ys.length).symm
      | cons _ tl ih =>
        intro ys
        change (tl ++ ys).length + 1 = (tl.length + 1) + ys.length
        rw [ih ys, Nat.succ_add]
    ⟨by dsimp only; rw [hLenApp, hLenApp, hLp, hLq],
     fun b => by dsimp only; rw [checkAllPlugins_append, checkAllPlugins_append, hCp b, hCq b]⟩
  id_comp     := fun _ => ⟨rfl, fun _ => rfl⟩
  comp_id     := fun ps =>
    let hAppNil : ∀ xs : List (OpenPhysicsPlugin Block combine), xs ++ [] = xs := by
      intro xs; induction xs with | nil => rfl | cons a _ ih => exact congrArg (List.cons a) ih
    ⟨by dsimp only; rw [hAppNil], fun b => by dsimp only; rw [hAppNil]⟩
  assoc       := fun ps1 ps2 ps3 =>
    let hAppAssoc : ∀ xs ys zs : List (OpenPhysicsPlugin Block combine), (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
      intro xs; induction xs with | nil => intro _ _; rfl | cons a _ ih => intro ys zs; exact congrArg (List.cons a) (ih ys zs)
    ⟨by dsimp only; rw [hAppAssoc], fun b => by dsimp only; rw [hAppAssoc]⟩

/-- Constructive non-thinness of `OpenPhysicsPluginUCat`: empty plugin bundle vs. singleton
    rejecting gate (`0` axioms). -/
theorem openPhysicsPluginUCat_non_thin (Block : Type u) (combine : Block → Block → Block) :
    ∃ (f g : (OpenPhysicsPluginUCat Block combine).Hom () ()),
      ¬ ((OpenPhysicsPluginUCat Block combine).homSetoid () ()).equiv f g :=
  ⟨[],
   [{ Inv   := fun _ => False
      check := fun _ => false
      sound := fun _ h => nomatch h
      glue  := fun _ _ h _ => nomatch h }],
   fun ⟨hLen, _⟩ => nomatch hLen⟩

/-- **Theorem TKP-SCAL34A (`openPhysics_plugin_list_product_sound`)**:
    Open-world lax-monoidal physics plugin product soundness (`0` axioms):
    For ANY user-supplied list `plugins : List (OpenPhysicsPlugin Block combine)`:
    1. Executable acceptance `checkAllPlugins plugins b = true` certifies `∀ p ∈ plugins, p.Inv b`.
    2. Composing ANY two checked blocks `b1, b2` preserves ALL plugins simultaneously
       (`∀ p ∈ plugins, p.Inv (combine b1 b2)`) with zero edits to the core kernel.
    3. Appending plugin lists corresponds directly to Boolean conjunction of executable checks. -/
theorem openPhysics_plugin_list_product_sound
    {Block : Type u} {combine : Block → Block → Block}
    (plugins : List (OpenPhysicsPlugin Block combine)) :
    (∀ b : Block, checkAllPlugins plugins b = true → AllPluginsInv plugins b) ∧
    (∀ b1 b2 : Block,
      checkAllPlugins plugins b1 = true → checkAllPlugins plugins b2 = true →
      AllPluginsInv plugins (combine b1 b2)) ∧
    (∀ (extra : List (OpenPhysicsPlugin Block combine)) (b : Block),
      checkAllPlugins (plugins ++ extra) b = (checkAllPlugins plugins b && checkAllPlugins extra b)) := by
  let merged := collapsePluginList plugins
  exact ⟨fun b h => merged.sound b h,
         fun b1 b2 h1 h2 => merged.glue b1 b2 (merged.sound b1 h1) (merged.sound b2 h2),
         fun extra b => checkAllPlugins_append plugins extra b⟩

/-- High-voltage creepage/clearance domain specification (peak working voltage in mV and copper
    clearance/creepage in µm). -/
structure HvCreepageDomain where
  vPeakMv     : Nat
  clearanceUm : Nat
deriving DecidableEq

/-- Differential-pair intra-pair skew and controlled impedance band specification (lengths in µm,
    impedances in mΩ). -/
structure DiffPairDomain where
  lenPUm     : Nat
  lenNUm     : Nat
  maxSkewUm  : Nat
  z0Mohm     : Nat
  zMinMohm   : Nat
  zMaxMohm   : Nat
deriving DecidableEq

/-- Thermal Safe Operating Area (SOA) zone specification (`T_amb` and `T_j,max` in °C,
    `R_θJA` in °C/W, power dissipation in mW). -/
structure ThermalSoaZone where
  tAmbC         : Nat
  rThetaJaCPerW : Nat
  powerMw       : Nat
  tJMaxC        : Nat
deriving DecidableEq

/-- Extensible multi-domain circuit block carrier aggregating HV creepage domains, differential
    pairs, thermal SOA zones, and additive turnkey BOM cost. -/
structure UniversalCircuitBlock where
  costVal      : TurnkeyCostVal
  hvDomains    : List HvCreepageDomain
  diffPairs    : List DiffPairDomain
  thermalZones : List ThermalSoaZone
deriving DecidableEq

/-- Shared associative block composition operator on `UniversalCircuitBlock`. -/
def UniversalCircuitBlock.combine (b1 b2 : UniversalCircuitBlock) : UniversalCircuitBlock where
  costVal      := TurnkeyCostVal.combine b1.costVal b2.costVal
  hvDomains    := b1.hvDomains ++ b2.hvDomains
  diffPairs    := b1.diffPairs ++ b2.diffPairs
  thermalZones := b1.thermalZones ++ b2.thermalZones

/-- IEC 62368-1 pollution-degree-2 minimum creepage/clearance envelope (µm) from peak working
    voltage (mV): `200 µm + vPeakMv / 100` (e.g., `4200 µm = 4.2 mm` at `400 V`). -/
def iec62368MinCreepageUm (vPeakMv : Nat) : Nat :=
  200 + vPeakMv / 100

/-- Absolute difference `|a - b|` on `Nat` (`0` axioms). -/
def natAbsDiff (a b : Nat) : Nat :=
  if Nat.ble a b then b - a else a - b

/-- Concrete Plugin 1 (`iec62368HvCreepagePlugin`): IEC 62368-1 high-voltage creepage/clearance
    plugin (`clearanceUm ≥ minCreepage(vPeakMv)` for every HV domain in the block, `0` axioms). -/
def iec62368HvCreepagePlugin :
    OpenPhysicsPlugin UniversalCircuitBlock UniversalCircuitBlock.combine where
  Inv   := fun b => ∀ d, d ∈ b.hvDomains → iec62368MinCreepageUm d.vPeakMv ≤ d.clearanceUm
  check := fun b => b.hvDomains.all (fun d => Nat.ble (iec62368MinCreepageUm d.vPeakMv) d.clearanceUm)
  sound := fun b hChk => by
    have hBle : ∀ a c : Nat, Nat.ble a c = true → a ≤ c := by
      intro a; induction a with
      | zero => intro c _; exact Nat.zero_le c
      | succ a0 ih =>
        intro c h; cases c with | zero => exact nomatch h | succ c0 => exact Nat.succ_le_succ (ih c0 h)
    have hAll : ∀ (ds : List HvCreepageDomain),
        ds.all (fun d => Nat.ble (iec62368MinCreepageUm d.vPeakMv) d.clearanceUm) = true →
        ∀ d, d ∈ ds → iec62368MinCreepageUm d.vPeakMv ≤ d.clearanceUm := by
      intro ds; induction ds with
      | nil => intro _ _ hd; exact nomatch hd
      | cons x xs ih =>
        intro h d hd
        have hP := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
        cases hd with
        | head => exact hBle _ _ hP.1
        | tail _ htl => exact ih hP.2 d htl
    exact hAll b.hvDomains hChk
  glue  := fun b1 b2 h1 h2 d hd => by
    have hMemApp : ∀ (xs ys : List HvCreepageDomain) (x : HvCreepageDomain),
        x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys := by
      intro xs; induction xs with
      | nil => intro _ _ hx; exact Or.inr hx
      | cons a tl ih =>
        intro ys x hx
        cases hx with
        | head => exact Or.inl (.head tl)
        | tail _ htl =>
          cases ih ys x htl with
          | inl hL => exact Or.inl (.tail a hL)
          | inr hR => exact Or.inr hR
    cases hMemApp b1.hvDomains b2.hvDomains d hd with
    | inl hL => exact h1 d hL
    | inr hR => exact h2 d hR

/-- Concrete Plugin 2 (`diffPairSkewImpedancePlugin`): Differential-pair intra-pair length skew
    `|lenP - lenN| ≤ maxSkewUm` and controlled impedance band `zMinMohm ≤ z0Mohm ≤ zMaxMohm`
    (`0` axioms). -/
def diffPairSkewImpedancePlugin :
    OpenPhysicsPlugin UniversalCircuitBlock UniversalCircuitBlock.combine where
  Inv   := fun b => ∀ dp, dp ∈ b.diffPairs →
    natAbsDiff dp.lenPUm dp.lenNUm ≤ dp.maxSkewUm ∧
    dp.zMinMohm ≤ dp.z0Mohm ∧ dp.z0Mohm ≤ dp.zMaxMohm
  check := fun b => b.diffPairs.all (fun dp =>
    Nat.ble (natAbsDiff dp.lenPUm dp.lenNUm) dp.maxSkewUm &&
    Nat.ble dp.zMinMohm dp.z0Mohm &&
    Nat.ble dp.z0Mohm dp.zMaxMohm)
  sound := fun b hChk => by
    have hBle : ∀ a c : Nat, Nat.ble a c = true → a ≤ c := by
      intro a; induction a with
      | zero => intro c _; exact Nat.zero_le c
      | succ a0 ih =>
        intro c h; cases c with | zero => exact nomatch h | succ c0 => exact Nat.succ_le_succ (ih c0 h)
    have hAll : ∀ (ds : List DiffPairDomain),
        ds.all (fun dp =>
          Nat.ble (natAbsDiff dp.lenPUm dp.lenNUm) dp.maxSkewUm &&
          Nat.ble dp.zMinMohm dp.z0Mohm &&
          Nat.ble dp.z0Mohm dp.zMaxMohm) = true →
        ∀ dp, dp ∈ ds →
          natAbsDiff dp.lenPUm dp.lenNUm ≤ dp.maxSkewUm ∧
          dp.zMinMohm ≤ dp.z0Mohm ∧ dp.z0Mohm ≤ dp.zMaxMohm := by
      intro ds; induction ds with
      | nil => intro _ _ hd; exact nomatch hd
      | cons x xs ih =>
        intro h dp hdp
        have hP := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
        cases hdp with
        | head =>
          have h12 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hP.1
          have h11 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h12.1
          exact ⟨hBle _ _ h11.1, hBle _ _ h11.2, hBle _ _ h12.2⟩
        | tail _ htl => exact ih hP.2 dp htl
    exact hAll b.diffPairs hChk
  glue  := fun b1 b2 h1 h2 dp hdp => by
    have hMemApp : ∀ (xs ys : List DiffPairDomain) (x : DiffPairDomain),
        x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys := by
      intro xs; induction xs with
      | nil => intro _ _ hx; exact Or.inr hx
      | cons a tl ih =>
        intro ys x hx
        cases hx with
        | head => exact Or.inl (.head tl)
        | tail _ htl =>
          cases ih ys x htl with
          | inl hL => exact Or.inl (.tail a hL)
          | inr hR => exact Or.inr hR
    cases hMemApp b1.diffPairs b2.diffPairs dp hdp with
    | inl hL => exact h1 dp hL
    | inr hR => exact h2 dp hR

/-- Concrete Plugin 3 (`thermalSoaPlugin`): Junction-temperature thermal Safe Operating Area
    `tAmbC * 1000 + rThetaJaCPerW * powerMw < tJMaxC * 1000` (`0` axioms). -/
def thermalSoaPlugin :
    OpenPhysicsPlugin UniversalCircuitBlock UniversalCircuitBlock.combine where
  Inv   := fun b => ∀ tz, tz ∈ b.thermalZones →
    tz.tAmbC * 1000 + tz.rThetaJaCPerW * tz.powerMw < tz.tJMaxC * 1000
  check := fun b => b.thermalZones.all (fun tz =>
    Nat.ble (tz.tAmbC * 1000 + tz.rThetaJaCPerW * tz.powerMw + 1) (tz.tJMaxC * 1000))
  sound := fun b hChk => by
    have hBle : ∀ a c : Nat, Nat.ble a c = true → a ≤ c := by
      intro a; induction a with
      | zero => intro c _; exact Nat.zero_le c
      | succ a0 ih =>
        intro c h; cases c with | zero => exact nomatch h | succ c0 => exact Nat.succ_le_succ (ih c0 h)
    have hAll : ∀ (ts : List ThermalSoaZone),
        ts.all (fun tz =>
          Nat.ble (tz.tAmbC * 1000 + tz.rThetaJaCPerW * tz.powerMw + 1) (tz.tJMaxC * 1000)) = true →
        ∀ tz, tz ∈ ts → tz.tAmbC * 1000 + tz.rThetaJaCPerW * tz.powerMw < tz.tJMaxC * 1000 := by
      intro ts; induction ts with
      | nil => intro _ _ ht; exact nomatch ht
      | cons x xs ih =>
        intro h tz htz
        have hP := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
        cases htz with
        | head => exact hBle _ _ hP.1
        | tail _ htl => exact ih hP.2 tz htl
    exact hAll b.thermalZones hChk
  glue  := fun b1 b2 h1 h2 tz htz => by
    have hMemApp : ∀ (xs ys : List ThermalSoaZone) (x : ThermalSoaZone),
        x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys := by
      intro xs; induction xs with
      | nil => intro _ _ hx; exact Or.inr hx
      | cons a tl ih =>
        intro ys x hx
        cases hx with
        | head => exact Or.inl (.head tl)
        | tail _ htl =>
          cases ih ys x htl with
          | inl hL => exact Or.inl (.tail a hL)
          | inr hR => exact Or.inr hR
    cases hMemApp b1.thermalZones b2.thermalZones tz htz with
    | inl hL => exact h1 tz hL
    | inr hR => exact h2 tz hR

/-- Standard 3-plugin industrial physics suite (`IEC 62368-1 HV + Diff-Pair Skew/Z₀ + Thermal SOA`). -/
def standardTriPhysicsPlugins :
    List (OpenPhysicsPlugin UniversalCircuitBlock UniversalCircuitBlock.combine) :=
  [iec62368HvCreepagePlugin, diffPairSkewImpedancePlugin, thermalSoaPlugin]

/-- Concrete 400 V power-stage + 90 Ω USB-HS differential-pair composite block certified by
    `standardTriPhysicsPlugins` via `openPhysics_plugin_list_product_sound` (`0` axioms). -/
theorem standardTriPhysicsPlugins_certifies_composite_power_hsio :
    let powerBlock : UniversalCircuitBlock :=
      { costVal      := { unitMicroUsd := 450000, activeSkus := [true, false] }
        hvDomains    := [{ vPeakMv := 400000, clearanceUm := 4500 }]
        diffPairs    := []
        thermalZones := [{ tAmbC := 55, rThetaJaCPerW := 32, powerMw := 1500, tJMaxC := 125 }] }
    let hsioBlock : UniversalCircuitBlock :=
      { costVal      := { unitMicroUsd := 210000, activeSkus := [false, true] }
        hvDomains    := [{ vPeakMv := 5000, clearanceUm := 300 }]
        diffPairs    := [{ lenPUm := 24150, lenNUm := 24080, maxSkewUm := 100,
                           z0Mohm := 90500, zMinMohm := 81000, zMaxMohm := 99000 }]
        thermalZones := [{ tAmbC := 55, rThetaJaCPerW := 40, powerMw := 450, tJMaxC := 105 }] }
    AllPluginsInv standardTriPhysicsPlugins (UniversalCircuitBlock.combine powerBlock hsioBlock) := by
  intro powerBlock hsioBlock
  exact (openPhysics_plugin_list_product_sound standardTriPhysicsPlugins).2.1
    powerBlock hsioBlock rfl rfl

/-! ### Schur-Complement / Kron-Reduction Black-Box Passivity Compression (`[OrderedField F]`) -/

/-- Matrix quadratic form `xᵀ A x = ∑_i ∑_j x_i (A_{ij} x_j)` over any `[NonOrderedField F]`. -/
def quadForm {F : Type u} [NonOrderedField F] (n : Nat)
    (A : Fin n → Fin n → F) (x : Fin n → F) : F :=
  finSum n (fun i => finSum n (fun j => x i * (A i j * x j)))

/-- Symmetry predicate on an `n × n` matrix `A : Fin n → Fin n → F`. -/
def IsSymmetricMat {F : Type u} (n : Nat) (A : Fin n → Fin n → F) : Prop :=
  ∀ i j : Fin n, A i j = A j i

/-- Passive (positive semidefinite) conductance matrix predicate: `∀ x, 0 ≤ xᵀ A x`. -/
def IsPassiveMat {F : Type u} [OrderedField F] (n : Nat) (A : Fin n → Fin n → F) : Prop :=
  ∀ x : Fin n → F, (0 : F) ≤ quadForm n A x

/-- Extend an `n`-port voltage vector `v : Fin n → F` by appending internal node voltage `vInt`. -/
def extendPortVec {F : Type u} {n : Nat} (v : Fin n → F) (vInt : F) : Fin (n + 1) → F :=
  fun idx => if h : idx.val < n then v ⟨idx.val, h⟩ else vInt

/-- One Gaussian / Kron Schur-complement elimination step removing internal node `lastFin n`
    from an `(n + 1) × (n + 1)` admittance matrix `Y`:
    `Y_eff(i, j) = Y(i, j) - Y(i, k) * Y(k, j) / Y(k, k)`. -/
def schurStep {F : Type u} [NonOrderedField F] (n : Nat)
    (Y : Fin (n + 1) → Fin (n + 1) → F) : Fin n → Fin n → F :=
  fun i j =>
    Y (castSuccFin i) (castSuccFin j) -
      (Y (castSuccFin i) (lastFin n) * Y (lastFin n) (castSuccFin j)) /
        Y (lastFin n) (lastFin n)

/-- Inductive `k`-internal-node Schur-complement black-box compression reducing an `(n + k)`-node
    network directly to an `n`-port effective admittance matrix (`0` axioms). -/
def schurCompress {F : Type u} [NonOrderedField F] (n : Nat) :
    (k : Nat) → (Fin (n + k) → Fin (n + k) → F) → (Fin n → Fin n → F)
  | 0, Y => Y
  | k + 1, Y => schurCompress n k (schurStep (n + k) Y)

/-- Predicate asserting every successive internal pivot eliminated by `schurCompress n k Y` is
    strictly positive (`0 < Y_kk`). -/
def SchurPivotsPos {F : Type u} [OrderedField F] (n : Nat) :
    (k : Nat) → (Fin (n + k) → Fin (n + k) → F) → Prop
  | 0, _ => True
  | k + 1, Y =>
    (0 : F) < Y (lastFin (n + k)) (lastFin (n + k)) ∧
    SchurPivotsPos n k (schurStep (n + k) Y)

/-- **Theorem TKP-SCAL34B (`schur_complement_macromodel_preserves_passivity`)**:
    General `n`-port + 1-internal-node Gaussian / Kron Schur-complement passivity preservation over
    ANY `[OrderedField F]` (`0` axioms):
    For ANY symmetric `(n + 1) × (n + 1)` admittance matrix `Y` with `0 < Y(k, k)` (`k = lastFin n`):
    1. `schurStep n Y` is symmetric,
    2. Exact Schur-complement quadratic-form identity:
       `quadForm n (schurStep n Y) v = quadForm n Ypp v - sq (∑_i Y_{i,k} v_i) / Y_{k,k}`,
    3. Exact KCL equilibrium evaluation:
       `quadForm (n + 1) Y (extendPortVec v (-(s / Y_{k,k}))) = quadForm n (schurStep n Y) v`,
    4. Exact completing-the-square variational minimization identity:
       `quadForm (n + 1) Y (extendPortVec v vInt) = quadForm n (schurStep n Y) v + Y_{k,k} * sq (vInt + s / Y_{k,k})`,
    5. Passivity preservation: `IsPassiveMat (n + 1) Y → IsPassiveMat n (schurStep n Y)`. -/
theorem schur_complement_macromodel_preserves_passivity {F : Type u} [OrderedField F]
    (n : Nat) (Y : Fin (n + 1) → Fin (n + 1) → F)
    (hSym : IsSymmetricMat (n + 1) Y)
    (hYiiPos : (0 : F) < Y (lastFin n) (lastFin n)) :
    let Yeff := schurStep n Y
    let Ypp := fun i j : Fin n => Y (castSuccFin i) (castSuccFin j)
    let yii := Y (lastFin n) (lastFin n)
    IsSymmetricMat n Yeff ∧
    (∀ v : Fin n → F,
      let s := finSum n (fun i => Y (castSuccFin i) (lastFin n) * v i)
      quadForm n Yeff v = quadForm n Ypp v - sq s / yii ∧
      quadForm (n + 1) Y (extendPortVec v (-(s / yii))) = quadForm n Yeff v ∧
      (∀ vInt : F,
        quadForm (n + 1) Y (extendPortVec v vInt) =
          quadForm n Yeff v + yii * sq (vInt + s / yii))) ∧
    (IsPassiveMat (n + 1) Y → IsPassiveMat n Yeff) := by
  have hCompleteSq : ∀ (Q s d u : F), d ≠ 0 →
      Q + (s * u + s * u) + d * (u * u) = (Q - sq s / d) + d * sq (u + s / d) := by
    intro Q s d u hd
    unfold sq
    have hExp : (u + s / d) * (u + s / d) = u * u + ((s / d) * u + (s / d) * u) + (s / d) * (s / d) := by
      rw [add_mul, mul_add, mul_add, mul_comm u (s / d),
          ← add_assoc (u * u + (s / d) * u) ((s / d) * u) ((s / d) * (s / d)),
          add_assoc (u * u) ((s / d) * u) ((s / d) * u)]
    have hMid : d * ((s / d) * u + (s / d) * u) = s * u + s * u := by
      rw [mul_add, ← mul_assoc d (s / d) u, mul_div_cancel_left s hd]
    have hTail : d * ((s / d) * (s / d)) = (s * s) / d := by
      rw [← mul_assoc d (s / d) (s / d), mul_div_cancel_left s hd, div_eq_mul_inv, div_eq_mul_inv,
          ← mul_assoc s s (inv d)]
    rw [hExp, mul_add, mul_add, hMid, hTail, sub_eq_add_neg,
        ← add_assoc (Q + -((s * s) / d)) (d * (u * u) + (s * u + s * u)) ((s * s) / d),
        add_assoc (Q + -((s * s) / d)) (d * (u * u) + (s * u + s * u)) ((s * s) / d),
        add_comm (d * (u * u) + (s * u + s * u)) ((s * s) / d),
        ← add_assoc (Q + -((s * s) / d)) ((s * s) / d) (d * (u * u) + (s * u + s * u)),
        add_assoc Q (-((s * s) / d)) ((s * s) / d), neg_add_cancel, add_zero,
        add_comm (d * (u * u)) (s * u + s * u), add_assoc Q (s * u + s * u) (d * (u * u))]
  let Yeff := schurStep n Y
  let Ypp := fun i j : Fin n => Y (castSuccFin i) (castSuccFin j)
  let yii := Y (lastFin n) (lastFin n)
  have hYiiNe : yii ≠ 0 := ne_of_gt hYiiPos
  have hEffSym : IsSymmetricMat n Yeff := fun i j => by
    dsimp only [Yeff, schurStep]
    rw [hSym (castSuccFin i) (castSuccFin j),
        hSym (castSuccFin i) (lastFin n), hSym (lastFin n) (castSuccFin j),
        mul_comm (Y (lastFin n) (castSuccFin i)) (Y (castSuccFin j) (lastFin n))]
  have hExtCast : ∀ (v : Fin n → F) (vInt : F) (i : Fin n),
      extendPortVec v vInt (castSuccFin i) = v i := by
    intro v vInt i; unfold extendPortVec
    change (if h : i.val < n then v ⟨i.val, h⟩ else vInt) = v i
    rw [dif_pos i.isLt]
  have hExtLast : ∀ (v : Fin n → F) (vInt : F),
      extendPortVec v vInt (lastFin n) = vInt := by
    intro v vInt; unfold extendPortVec
    change (if h : n < n then v ⟨n, h⟩ else vInt) = vInt
    rw [dif_neg (Nat.lt_irrefl n)]
  have hQuadIdent : ∀ v : Fin n → F,
      let s := finSum n (fun i => Y (castSuccFin i) (lastFin n) * v i)
      quadForm n Yeff v = quadForm n Ypp v - sq s / yii ∧
      quadForm (n + 1) Y (extendPortVec v (-(s / yii))) = quadForm n Yeff v ∧
      (∀ vInt : F,
        quadForm (n + 1) Y (extendPortVec v vInt) =
          quadForm n Yeff v + yii * sq (vInt + s / yii)) := by
    intro v
    let s := finSum n (fun i => Y (castSuccFin i) (lastFin n) * v i)
    have hQuadEff : quadForm n Yeff v = quadForm n Ypp v - sq s / yii := by
      unfold quadForm
      have hTerm : ∀ i j : Fin n,
          v i * (Yeff i j * v j) =
            v i * (Ypp i j * v j) -
              ((Y (castSuccFin i) (lastFin n) * v i) * (Y (castSuccFin j) (lastFin n) * v j)) * inv yii := by
        intro i j
        dsimp only [Yeff, Ypp, schurStep, yii]
        rw [sub_mul, mul_sub, div_eq_mul_inv, hSym (lastFin n) (castSuccFin j)]
        apply congrArg (fun t => v i * (Y (castSuccFin i) (castSuccFin j) * v j) - t)
        calc v i * (Y (castSuccFin i) (lastFin n) * Y (castSuccFin j) (lastFin n) * inv yii * v j)
          _ = (v i * Y (castSuccFin i) (lastFin n)) * (Y (castSuccFin j) (lastFin n) * inv yii * v j) := by
              rw [mul_assoc (Y (castSuccFin i) (lastFin n)) (Y (castSuccFin j) (lastFin n)) (inv yii),
                  mul_assoc (Y (castSuccFin i) (lastFin n)) (Y (castSuccFin j) (lastFin n) * inv yii) (v j),
                  ← mul_assoc (v i) (Y (castSuccFin i) (lastFin n))]
          _ = (Y (castSuccFin i) (lastFin n) * v i) * ((Y (castSuccFin j) (lastFin n) * v j) * inv yii) := by
              rw [mul_comm (v i) (Y (castSuccFin i) (lastFin n)),
                  mul_assoc (Y (castSuccFin j) (lastFin n)) (inv yii) (v j),
                  mul_comm (inv yii) (v j), ← mul_assoc (Y (castSuccFin j) (lastFin n)) (v j) (inv yii)]
          _ = (Y (castSuccFin i) (lastFin n) * v i) * (Y (castSuccFin j) (lastFin n) * v j) * inv yii :=
              (mul_assoc _ _ _).symm
      have hInner : ∀ i : Fin n,
          finSum n (fun j => v i * (Yeff i j * v j)) =
            finSum n (fun j => v i * (Ypp i j * v j)) -
              ((Y (castSuccFin i) (lastFin n) * v i) * s) * inv yii := by
        intro i
        rw [finSum_congr (fun j => hTerm i j), finSum_sub]
        apply congrArg (fun t => finSum n (fun j => v i * (Ypp i j * v j)) - t)
        rw [← finSum_mul_right (inv yii) n, ← finSum_mul_left (Y (castSuccFin i) (lastFin n) * v i) n]
      rw [finSum_congr hInner, finSum_sub]
      apply congrArg (fun t => finSum n (fun i => finSum n (fun j => v i * (Ypp i j * v j))) - t)
      rw [← finSum_mul_right (inv yii) n, ← finSum_mul_right s n, ← div_eq_mul_inv]
      rfl
    have hExpand : ∀ vInt : F,
        quadForm (n + 1) Y (extendPortVec v vInt) =
          quadForm n Yeff v + yii * sq (vInt + s / yii) := by
      intro vInt
      let w := extendPortVec v vInt
      have hFullSplit :
          quadForm (n + 1) Y w =
            quadForm n Ypp v + (s * vInt + s * vInt) + yii * (vInt * vInt) := by
        unfold quadForm
        change finSum n (fun i =>
            finSum n (fun j => w (castSuccFin i) * (Y (castSuccFin i) (castSuccFin j) * w (castSuccFin j))) +
            w (castSuccFin i) * (Y (castSuccFin i) (lastFin n) * w (lastFin n))) +
          (finSum n (fun j => w (lastFin n) * (Y (lastFin n) (castSuccFin j) * w (castSuccFin j))) +
           w (lastFin n) * (Y (lastFin n) (lastFin n) * w (lastFin n))) = _
        rw [finSum_add n]
        have hP1 : finSum n (fun i => finSum n (fun j =>
              w (castSuccFin i) * (Y (castSuccFin i) (castSuccFin j) * w (castSuccFin j)))) =
            finSum n (fun i => finSum n (fun j => v i * (Ypp i j * v j))) :=
          finSum_congr (fun i => finSum_congr (fun j => by dsimp only [w]; rw [hExtCast v vInt i, hExtCast v vInt j]))
        have hP2 : finSum n (fun i => w (castSuccFin i) * (Y (castSuccFin i) (lastFin n) * w (lastFin n))) =
            s * vInt :=
          (finSum_congr (fun i => by
            dsimp only [w]; rw [hExtCast v vInt i, hExtLast v vInt, ← mul_assoc (v i), mul_comm (v i)])).trans
            (finSum_mul_right vInt n (fun i => Y (castSuccFin i) (lastFin n) * v i)).symm
        have hP3 : finSum n (fun j => w (lastFin n) * (Y (lastFin n) (castSuccFin j) * w (castSuccFin j))) =
            s * vInt :=
          (finSum_congr (fun j => by
            dsimp only [w]; rw [hExtLast v vInt, hExtCast v vInt j, hSym (lastFin n) (castSuccFin j),
                mul_comm vInt (Y (castSuccFin j) (lastFin n) * v j)])).trans
            (finSum_mul_right vInt n (fun j => Y (castSuccFin j) (lastFin n) * v j)).symm
        have hP4 : w (lastFin n) * (Y (lastFin n) (lastFin n) * w (lastFin n)) = yii * (vInt * vInt) := by
          dsimp only [w]; rw [hExtLast v vInt, ← mul_assoc vInt yii vInt, mul_comm vInt yii, mul_assoc yii vInt vInt]
        rw [hP1, hP2, hP3, hP4, ← add_assoc, add_assoc (finSum n (fun i => finSum n (fun j => v i * (Ypp i j * v j)))) (s * vInt) (s * vInt)]
      rw [hFullSplit, hCompleteSq (quadForm n Ypp v) s yii vInt hYiiNe, hQuadEff]
    have hKcl : quadForm (n + 1) Y (extendPortVec v (-(s / yii))) = quadForm n Yeff v := by
      rw [hExpand (-(s / yii)), neg_add_cancel]
      unfold sq; rw [mul_zero, mul_zero, add_zero]
    exact ⟨hQuadEff, hKcl, hExpand⟩
  refine ⟨hEffSym, hQuadIdent, fun hPass v => ?_⟩
  let s := finSum n (fun i => Y (castSuccFin i) (lastFin n) * v i)
  rw [← (hQuadIdent v).2.1]
  exact hPass (extendPortVec v (-(s / yii)))

/-- **Theorem TKP-SCAL34C (`schur_complement_multi_node_compress_preserves_passivity`)**:
    Inductive `k`-internal-node black-box Kron compression over ANY `[OrderedField F]` (`0` axioms):
    eliminating ANY `k : Nat` internal nodes with positive successive pivots (`SchurPivotsPos n k Y`)
    preserves both symmetry and exact `n`-port passivity (`IsPassiveMat n (schurCompress n k Y)`). -/
theorem schur_complement_multi_node_compress_preserves_passivity {F : Type u} [OrderedField F]
    (n k : Nat) (Y : Fin (n + k) → Fin (n + k) → F)
    (hSym : IsSymmetricMat (n + k) Y)
    (hPass : IsPassiveMat (n + k) Y)
    (hPiv : SchurPivotsPos n k Y) :
    IsSymmetricMat n (schurCompress n k Y) ∧ IsPassiveMat n (schurCompress n k Y) := by
  induction k with
  | zero => exact ⟨hSym, hPass⟩
  | succ k0 ih =>
    have hOne := schur_complement_macromodel_preserves_passivity (n + k0) Y hSym hPiv.1
    exact ih (schurStep (n + k0) Y) hOne.1 (hOne.2.2 hPass) hPiv.2

/-- **Theorem TKP-SCAL34D (`schur_complement_scalar_preserves_passivity`)**:
    Scalar 1-port + 1-internal-node specialization of `schur_complement_macromodel_preserves_passivity`
    over ANY `[OrderedField F]` (`0` axioms): for any symmetric passive 2×2 conductance block
    `(Ypp, Ypi, Yii)` with `0 < Yii`, the effective 1-port conductance `Yeff := Ypp - sq Ypi / Yii`
    is passive (`0 ≤ Yeff`), satisfies `sq Ypi ≤ Ypp * Yii`, and realizes the exact KCL
    completing-the-square identity. -/
theorem schur_complement_scalar_preserves_passivity {F : Type u} [OrderedField F]
    (Ypp Ypi Yii : F) (hYiiPos : (0 : F) < Yii)
    (hPass2 : ∀ vp vi : F,
      (0 : F) ≤ vp * (Ypp * vp) + (vp * (Ypi * vi) + vi * (Ypi * vp)) + vi * (Yii * vi)) :
    let Yeff := Ypp - sq Ypi / Yii
    (0 : F) ≤ Yeff ∧ sq Ypi ≤ Ypp * Yii ∧
    (∀ vp vi : F,
      vp * (Ypp * vp) + (vp * (Ypi * vi) + vi * (Ypi * vp)) + vi * (Yii * vi) =
        vp * (Yeff * vp) + Yii * sq (vi + (Ypi * vp) / Yii)) := by
  let Y2 : Fin 2 → Fin 2 → F := fun i j =>
    match i.val, j.val with
    | 0, 0 => Ypp
    | 0, 1 => Ypi
    | 1, 0 => Ypi
    | _, _ => Yii
  have hFin2 : ∀ (P : Fin 2 → Prop),
      P ⟨0, Nat.zero_lt_succ 1⟩ → P ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ → ∀ i : Fin 2, P i := by
    intro P h0 h1 ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | _ + 2, h => exact False.elim (not_lt_zero (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))
  have hSym2 : IsSymmetricMat 2 Y2 :=
    hFin2 _ (hFin2 _ rfl rfl) (hFin2 _ rfl rfl)
  have hStep := schur_complement_macromodel_preserves_passivity 1 Y2 hSym2 hYiiPos
  have hQuad2 : ∀ w : Fin 2 → F,
      quadForm 2 Y2 w =
        w ⟨0, Nat.zero_lt_succ 1⟩ * (Ypp * w ⟨0, Nat.zero_lt_succ 1⟩) +
        (w ⟨0, Nat.zero_lt_succ 1⟩ * (Ypi * w ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) +
         w ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ * (Ypi * w ⟨0, Nat.zero_lt_succ 1⟩)) +
        w ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ * (Yii * w ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) := by
    intro w
    unfold quadForm
    change (0 + (0 + w ⟨0, _⟩ * (Ypp * w ⟨0, _⟩) + w ⟨0, _⟩ * (Ypi * w ⟨1, _⟩))) +
      (0 + w ⟨1, _⟩ * (Ypi * w ⟨0, _⟩) + w ⟨1, _⟩ * (Yii * w ⟨1, _⟩)) = _
    rw [zero_add, zero_add, zero_add, add_assoc, ← add_assoc (w ⟨0, _⟩ * (Ypi * w ⟨1, _⟩)), ← add_assoc]
  have hPassMat2 : IsPassiveMat 2 Y2 := fun w => by rw [hQuad2 w]; exact hPass2 _ _
  have hPassEff := hStep.2.2 hPassMat2
  have hEffEq : schurStep 1 Y2 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩ = Ypp - sq Ypi / Yii := rfl
  have hEffNonneg : (0 : F) ≤ Ypp - sq Ypi / Yii := by
    have h1 := hPassEff (fun _ => 1)
    unfold quadForm at h1
    change (0 : F) ≤ 0 + (0 + 1 * (schurStep 1 Y2 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩ * 1)) at h1
    rw [zero_add, zero_add, one_mul, mul_one, hEffEq] at h1
    exact h1
  have hDet : sq Ypi ≤ Ypp * Yii := by
    have hScaled := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hEffNonneg (le_of_lt hYiiPos)
    rw [zero_mul, sub_mul, div_mul_cancel (sq Ypi) (ne_of_gt hYiiPos)] at hScaled
    exact _root_.AxiomaticCircuits.efuse_le_of_sub_nonneg hScaled
  refine ⟨hEffNonneg, hDet, fun vp vi => ?_⟩
  have hId := (hStep.2.1 (fun _ => vp)).2.2 vi
  rw [hQuad2 (extendPortVec (fun _ => vp) vi)] at hId
  have hExt0 : extendPortVec (fun _ => vp) vi ⟨0, Nat.zero_lt_succ 1⟩ = vp := rfl
  have hExt1 : extendPortVec (fun _ => vp) vi ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = vi := rfl
  rw [hExt0, hExt1] at hId
  have hQuad1 : quadForm 1 (schurStep 1 Y2) (fun _ => vp) = vp * ((Ypp - sq Ypi / Yii) * vp) := by
    unfold quadForm
    change 0 + (0 + vp * (schurStep 1 Y2 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩ * vp)) = _
    rw [zero_add, zero_add, hEffEq]
  have hSum1 : finSum 1 (fun i => Y2 (castSuccFin i) (lastFin 1) * vp) = Ypi * vp := by
    change 0 + Ypi * vp = Ypi * vp; rw [zero_add]
  rw [hQuad1, hSum1] at hId
  exact hId


/-! ## Part 2 (TKP-SCAL35): Witness-Certificate Adjunction — Linear `O(M)` Hyperplane-Tree DRC,
    Arbitrary-Degree `n` `L D Lᵀ` Hermite Stability, & Nonzero-Gap Farkas MILP Proof Tree -/

/-- Verified witness-certificate morphism payload tracking linear checker work (`witnessNodes`),
    certified numeric bound/size (`certifiedBound`), and certificate acceptance (`passed`). -/
structure WitnessCertificateHom where
  witnessNodes   : Nat
  certifiedBound : Nat
  passed         : Bool
deriving DecidableEq

/-- **Genuinely Non-Thin Witness-Certificate Category (`WitnessCertificateUCat`)**:
    One-object Setoid-enriched monoidal category composing verified proof-tree / spatial-tree /
    stability-factorization witness certificates by additive work & bound plus Boolean conjunction
    (`0` axioms, `0` thin `equiv`). -/
def WitnessCertificateUCat : UCategory.{0, 0} Unit where
  Hom         := fun _ _ => WitnessCertificateHom
  equiv       := fun c1 c2 =>
    c1.witnessNodes = c2.witnessNodes ∧
    c1.certifiedBound = c2.certifiedBound ∧
    c1.passed = c2.passed
  id          := fun _ => ⟨0, 0, true⟩
  comp        := fun c1 c2 =>
    ⟨c1.witnessNodes + c2.witnessNodes,
     c1.certifiedBound + c2.certifiedBound,
     c1.passed && c2.passed⟩
  equiv_refl  := fun _ => ⟨rfl, rfl, rfl⟩
  equiv_symm  := fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3.symm⟩
  equiv_trans := fun ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩ => ⟨h1.trans k1, h2.trans k2, h3.trans k3⟩
  comp_congr  := fun ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩ =>
    ⟨by dsimp only; rw [h1, k1], by dsimp only; rw [h2, k2], by dsimp only; rw [h3, k3]⟩
  id_comp     := fun c =>
    ⟨Nat.zero_add c.witnessNodes, Nat.zero_add c.certifiedBound, by dsimp only; cases c.passed <;> rfl⟩
  comp_id     := fun c =>
    ⟨Nat.add_zero c.witnessNodes, Nat.add_zero c.certifiedBound, by dsimp only; cases c.passed <;> rfl⟩
  assoc       := fun c1 c2 c3 =>
    ⟨Nat.add_assoc c1.witnessNodes c2.witnessNodes c3.witnessNodes,
     Nat.add_assoc c1.certifiedBound c2.certifiedBound c3.certifiedBound,
     by dsimp only; cases c1.passed <;> cases c2.passed <;> cases c3.passed <;> rfl⟩

/-- Constructive non-thinness of `WitnessCertificateUCat`: empty identity certificate vs.
    verified 2-branch `$6.00` MILP certificate (`0` axioms). -/
theorem witnessCertificateUCat_non_thin :
    ∃ (c0 c1 : WitnessCertificateUCat.Hom () ()),
      ¬ (WitnessCertificateUCat.homSetoid () ()).equiv c0 c1 :=
  ⟨WitnessCertificateUCat.id (), ⟨3, 6000000, true⟩, fun ⟨hN, _, _⟩ => nomatch hN⟩

/-! ### Part 2A: Strictly Linear `O(M)` Zero-Sort Hyperplane-Tree DRC (`KdDrcWitness`) -/

/-- Untrusted hyperplane-partitioning spatial witness tree for zero-sort `O(M)` multi-net DRC. -/
inductive KdDrcWitness where
  | empty
  | single (item : Nat × Box2DUm)
  | sameNet (netId : Nat) (items : List Box2DUm)
  | splitX (cutX : Int) (left right : KdDrcWitness)
  | splitY (cutY : Int) (left right : KdDrcWitness)
deriving DecidableEq

/-- Flatten a `KdDrcWitness` spatial partition tree into its list of `(netId, Box2DUm)` items. -/
def KdDrcWitness.flatten : KdDrcWitness → List (Nat × Box2DUm)
  | .empty => []
  | .single item => [item]
  | .sameNet netId items => items.map (fun b => (netId, b))
  | .splitX _ left right => left.flatten ++ right.flatten
  | .splitY _ left right => left.flatten ++ right.flatten

/-- Check that `b` lies strictly above optional lower bounds (`xLo < b.x1`, `yLo < b.y1`) and at or
    below optional upper bounds (`b.x2 ≤ xHi`, `b.y2 ≤ yHi`), matching `boxDisjointBool`'s strict
    separation across every integer hyperplane cut (`bL.x2 ≤ cut < bR.x1`). -/
def boxInOptBounds (xLo xHi yLo yHi : Option Int) (b : Box2DUm) : Bool :=
  (match xLo with | none => true | some lo => intLtBool lo b.x1) &&
  (match xHi with | none => true | some hi => intLeBool b.x2 hi) &&
  (match yLo with | none => true | some lo => intLtBool lo b.y1) &&
  (match yHi with | none => true | some hi => intLeBool b.y2 hi)

/-- Tighten optional lower bound to `max(cur, cut)`. -/
def tightenOptLo (cur : Option Int) (cut : Int) : Option Int :=
  match cur with
  | none => some cut
  | some c => some (if intLeBool c cut then cut else c)

/-- Tighten optional upper bound to `min(cur, cut)`. -/
def tightenOptHi (cur : Option Int) (cut : Int) : Option Int :=
  match cur with
  | none => some cut
  | some c => some (if intLeBool cut c then cut else c)

/-- Single-pass zero-sort `O(M)` hyperplane-tree DRC verifier: checks every leaf box once against
    its accumulated axis-aligned slab `(xLo, xHi, yLo, yHi)` (ZERO sorting, ZERO pairwise checks!). -/
def verifyKdDrcWitnessInBounds (xLo xHi yLo yHi : Option Int) : KdDrcWitness → Bool
  | .empty => true
  | .single item => boxInOptBounds xLo xHi yLo yHi item.2
  | .sameNet _ items => items.all (boxInOptBounds xLo xHi yLo yHi)
  | .splitX cutX left right =>
    verifyKdDrcWitnessInBounds xLo (tightenOptHi xHi cutX) yLo yHi left &&
    verifyKdDrcWitnessInBounds (tightenOptLo xLo cutX) xHi yLo yHi right
  | .splitY cutY left right =>
    verifyKdDrcWitnessInBounds xLo xHi yLo (tightenOptHi yHi cutY) left &&
    verifyKdDrcWitnessInBounds xLo xHi (tightenOptLo yLo cutY) yHi right

/-- Top-level `O(M)` hyperplane-tree DRC verifier starting from unbounded plane `(-∞, +∞)²`. -/
def verifyKdDrcWitnessBool (w : KdDrcWitness) : Bool :=
  verifyKdDrcWitnessInBounds none none none none w

/-- Exact node/box verification operation counter matching one visit per tree node and leaf box. -/
def kdWitnessStepCount : KdDrcWitness → Nat
  | .empty => 1
  | .single _ => 1
  | .sameNet _ items => items.length
  | .splitX _ left right => 1 + kdWitnessStepCount left + kdWitnessStepCount right
  | .splitY _ left right => 1 + kdWitnessStepCount left + kdWitnessStepCount right

/-- Proper non-empty KD-tree invariant: every internal split partitions into two non-empty subtrees
    and every `sameNet` leaf carries at least one box. -/
def IsNonEmptyProperKd : KdDrcWitness → Prop
  | .empty => False
  | .single _ => True
  | .sameNet _ items => 1 ≤ items.length
  | .splitX _ left right => IsNonEmptyProperKd left ∧ IsNonEmptyProperKd right
  | .splitY _ left right => IsNonEmptyProperKd left ∧ IsNonEmptyProperKd right

/-- Proper KD-tree invariant allowing an empty root tree. -/
def IsProperKd : KdDrcWitness → Prop
  | .empty => True
  | w => IsNonEmptyProperKd w

/-- **Theorem TKP-SCAL35A1 (`kdTree_witness_step_count_linear`)**:
    Strictly linear `O(M)` verification cost bound (`0` axioms): for EVERY proper hyperplane-tree
    witness `w`, `verifyKdDrcWitnessBool w` visits each node and box at most once, with total steps
    strictly bounded by `2 * M + 1` (where `M = w.flatten.length`, and `≤ 2 * M - 1` whenever `M ≥ 1`). -/
theorem kdTree_witness_step_count_linear (w : KdDrcWitness) (hProp : IsProperKd w) :
    kdWitnessStepCount w ≤ 2 * w.flatten.length + 1 := by
  have hNonEmpty : ∀ t : KdDrcWitness, IsNonEmptyProperKd t →
      kdWitnessStepCount t + 1 ≤ 2 * t.flatten.length := by
    intro t; induction t with
    | empty => intro h; exact nomatch h
    | single _ => intro _; exact Nat.le_refl 2
    | sameNet netId items =>
      intro hGe1
      have hMapLen : ∀ bs : List Box2DUm, (bs.map (fun b => (netId, b))).length = bs.length := by
        intro bs; induction bs with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
      change items.length + 1 ≤ 2 * (items.map (fun b => (netId, b))).length
      rw [hMapLen items, Nat.two_mul]
      exact Nat.add_le_add_left hGe1 items.length
    | splitX _ l r ihl ihr =>
      intro hLR
      have hLenApp : ∀ xs ys : List (Nat × Box2DUm), (xs ++ ys).length = xs.length + ys.length := by
        intro xs; induction xs with
        | nil => intro ys; exact (Nat.zero_add ys.length).symm
        | cons _ tl ih =>
          intro ys
          change (tl ++ ys).length + 1 = (tl.length + 1) + ys.length
          rw [ih ys, Nat.succ_add]
      have hL := ihl hLR.1
      have hR := ihr hLR.2
      change (1 + kdWitnessStepCount l + kdWitnessStepCount r) + 1 ≤ 2 * (l.flatten ++ r.flatten).length
      rw [hLenApp, Nat.mul_add]
      have hRearr : (1 + kdWitnessStepCount l + kdWitnessStepCount r) + 1 =
          (kdWitnessStepCount l + 1) + (kdWitnessStepCount r + 1) := by
        rw [Nat.add_comm 1 (kdWitnessStepCount l), Nat.add_assoc (kdWitnessStepCount l + 1)]
      rw [hRearr]
      exact Nat.add_le_add hL hR
    | splitY _ l r ihl ihr =>
      intro hLR
      have hLenApp : ∀ xs ys : List (Nat × Box2DUm), (xs ++ ys).length = xs.length + ys.length := by
        intro xs; induction xs with
        | nil => intro ys; exact (Nat.zero_add ys.length).symm
        | cons _ tl ih =>
          intro ys
          change (tl ++ ys).length + 1 = (tl.length + 1) + ys.length
          rw [ih ys, Nat.succ_add]
      have hL := ihl hLR.1
      have hR := ihr hLR.2
      change (1 + kdWitnessStepCount l + kdWitnessStepCount r) + 1 ≤ 2 * (l.flatten ++ r.flatten).length
      rw [hLenApp, Nat.mul_add]
      have hRearr : (1 + kdWitnessStepCount l + kdWitnessStepCount r) + 1 =
          (kdWitnessStepCount l + 1) + (kdWitnessStepCount r + 1) := by
        rw [Nat.add_comm 1 (kdWitnessStepCount l), Nat.add_assoc (kdWitnessStepCount l + 1)]
      rw [hRearr]
      exact Nat.add_le_add hL hR
  cases w with
  | empty => exact Nat.le_refl 1
  | single item => exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (hNonEmpty (.single item) hProp) (Nat.le_succ _))
  | sameNet netId items =>
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (hNonEmpty (.sameNet netId items) hProp) (Nat.le_succ _))
  | splitX cx l r =>
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (hNonEmpty (.splitX cx l r) hProp) (Nat.le_succ _))
  | splitY cy l r =>
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (hNonEmpty (.splitY cy l r) hProp) (Nat.le_succ _))

/-- **Theorem TKP-SCAL35A2 (`kdTree_witness_drc_linear_sound`)**:
    Zero-sort strictly linear `O(M)` hyperplane-tree DRC soundness (`0` axioms):
    Whenever `verifyKdDrcWitnessBool w = true`, the flattened multi-net layout `w.flatten`
    unconditionally satisfies the full quadratic reference specification
    `checkPairwiseDiffNetDisjoint (w.flatten) = true`! -/
theorem kdTree_witness_drc_linear_sound (w : KdDrcWitness)
    (hOk : verifyKdDrcWitnessBool w = true) :
    checkPairwiseDiffNetDisjoint (w.flatten) = true := by
  have hLeTotal := indexedBlindPrim_envelope_and_coord_laws.2.2.2.1
  have hLeTrans := indexedBlindPrim_envelope_and_coord_laws.2.2.2.2
  have hNatBleTrans : ∀ a b c : Nat, Nat.ble a b = true → Nat.ble b c = true → Nat.ble a c = true := by
    intro a; induction a with
    | zero => intro _ c _ _; cases c <;> rfl
    | succ _ ih =>
      intro b c hab hbc; cases b with | zero => exact nomatch hab | succ b0 =>
        cases c with | zero => exact nomatch hbc | succ c0 => exact ih b0 c0 hab hbc
  have hLeLtTrans : ∀ a b c : Int, intLeBool a b = true → intLtBool b c = true → intLtBool a c = true
    | .ofNat m, .ofNat n, .ofNat k, h1, h2 => hNatBleTrans (m + 1) (n + 1) k h1 h2
    | .ofNat _, .ofNat _, .negSucc _, _, h2 => nomatch h2
    | .ofNat _, .negSucc _, _, h1, _ => nomatch h1
    | .negSucc _, _, .ofNat _, _, _ => rfl
    | .negSucc _, .ofNat _, .negSucc _, _, h2 => nomatch h2
    | .negSucc m, .negSucc n, .negSucc k, h1, h2 => hNatBleTrans (k + 1) n m h2 h1
  have hTightLo : ∀ (cur : Option Int) (cut x : Int),
      (match tightenOptLo cur cut with | none => true | some lo => intLtBool lo x) = true →
      intLtBool cut x = true ∧ (match cur with | none => true | some lo => intLtBool lo x) = true := by
    intro cur cut x h
    cases cur with
    | none => exact ⟨h, rfl⟩
    | some c =>
      dsimp only [tightenOptLo] at h
      cases hCmp : intLeBool c cut with
      | true => rw [hCmp] at h; exact ⟨h, hLeLtTrans c cut x hCmp h⟩
      | false => rw [hCmp] at h; exact ⟨hLeLtTrans cut c x (hLeTotal c cut hCmp) h, h⟩
  have hTightHi : ∀ (cur : Option Int) (cut x : Int),
      (match tightenOptHi cur cut with | none => true | some hi => intLeBool x hi) = true →
      intLeBool x cut = true ∧ (match cur with | none => true | some hi => intLeBool x hi) = true := by
    intro cur cut x h
    cases cur with
    | none => exact ⟨h, rfl⟩
    | some c =>
      dsimp only [tightenOptHi] at h
      cases hCmp : intLeBool cut c with
      | true => rw [hCmp] at h; exact ⟨h, hLeTrans x cut c h hCmp⟩
      | false => rw [hCmp] at h; exact ⟨hLeTrans x c cut h (hLeTotal cut c hCmp), h⟩
  have hAllAppend : ∀ (p1 : Nat × Box2DUm) (xs ys : List (Nat × Box2DUm)),
      xs.all (fun p2 => (p1.1 == p2.1) || boxDisjointBool p1.2 p2.2) = true →
      ys.all (fun p2 => (p1.1 == p2.1) || boxDisjointBool p1.2 p2.2) = true →
      (xs ++ ys).all (fun p2 => (p1.1 == p2.1) || boxDisjointBool p1.2 p2.2) = true := by
    intro p1 xs; induction xs with
    | nil => intro _ _ hy; exact hy
    | cons a tl ih =>
      intro ys hxs hys
      have hP := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hxs
      dsimp only at hP
      change (((p1.1 == a.1) || boxDisjointBool p1.2 a.2) &&
              (tl ++ ys).all (fun p2 => (p1.1 == p2.1) || boxDisjointBool p1.2 p2.2)) = true
      rw [hP.1, ih ys hP.2 hys]; rfl
  have hAllOfForall : ∀ (p1 : Nat × Box2DUm) (ys : List (Nat × Box2DUm)),
      (∀ p2, p2 ∈ ys → ((p1.1 == p2.1) || boxDisjointBool p1.2 p2.2) = true) →
      ys.all (fun p2 => (p1.1 == p2.1) || boxDisjointBool p1.2 p2.2) = true := by
    intro p1 ys; induction ys with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro hAll
      change (((p1.1 == a.1) || boxDisjointBool p1.2 a.2) &&
              tl.all (fun p2 => (p1.1 == p2.1) || boxDisjointBool p1.2 p2.2)) = true
      rw [hAll a (.head tl), ih (fun p2 hp => hAll p2 (.tail a hp))]; rfl
  have hPairAppend : ∀ (xs ys : List (Nat × Box2DUm)),
      checkPairwiseDiffNetDisjoint xs = true →
      checkPairwiseDiffNetDisjoint ys = true →
      (∀ p1, p1 ∈ xs → ∀ p2, p2 ∈ ys → ((p1.1 == p2.1) || boxDisjointBool p1.2 p2.2) = true) →
      checkPairwiseDiffNetDisjoint (xs ++ ys) = true := by
    intro xs; induction xs with
    | nil => intro _ _ hy _; exact hy
    | cons a tl ih =>
      intro ys hxs hys hCross
      have hP := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hxs
      change ((tl ++ ys).all (fun p2 => (a.1 == p2.1) || boxDisjointBool a.2 p2.2) &&
              checkPairwiseDiffNetDisjoint (tl ++ ys)) = true
      rw [hAllAppend a tl ys hP.1 (hAllOfForall a ys (hCross a (.head tl))),
          ih ys hP.2 hys (fun p1 hp1 p2 hp2 => hCross p1 (.tail a hp1) p2 hp2)]
      rfl
  have hSameNetPw : ∀ (netId : Nat) (bs : List Box2DUm),
      checkPairwiseDiffNetDisjoint (bs.map (fun b => (netId, b))) = true := by
    intro netId bs
    have hBeqSelf : ∀ n : Nat, (n == n) = true := fun n => by
      change decide (n = n) = true
      unfold decide
      cases instDecidableEqNat n n with
      | isTrue _ => rfl
      | isFalse h => exact absurd rfl h
    induction bs with
    | nil => rfl
    | cons b tl ih =>
      change ((tl.map (fun x => (netId, x))).all (fun p2 => (netId == p2.1) || boxDisjointBool b p2.2) &&
              checkPairwiseDiffNetDisjoint (tl.map (fun x => (netId, x)))) = true
      have hRow : ∀ us : List Box2DUm,
          (us.map (fun x => (netId, x))).all (fun p2 => (netId == p2.1) || boxDisjointBool b p2.2) = true := by
        intro us; induction us with
        | nil => rfl
        | cons u us' ihu =>
          change (((netId == netId) || boxDisjointBool b u) &&
                  (us'.map (fun x => (netId, x))).all (fun p2 => (netId == p2.1) || boxDisjointBool b p2.2)) = true
          rw [hBeqSelf netId, ihu]; rfl
      rw [hRow tl, ih]; rfl
  have hMemApp : ∀ (xs ys : List (Nat × Box2DUm)) (p : Nat × Box2DUm),
      p ∈ xs ++ ys → p ∈ xs ∨ p ∈ ys := by
    intro xs; induction xs with
    | nil => intro _ _ hp; exact Or.inr hp
    | cons a tl ih =>
      intro ys p hp
      cases hp with
      | head => exact Or.inl (.head tl)
      | tail _ htl =>
        cases ih ys p htl with
        | inl hL => exact Or.inl (.tail a hL)
        | inr hR => exact Or.inr hR
  have hMain : ∀ (t : KdDrcWitness) (xLo xHi yLo yHi : Option Int),
      verifyKdDrcWitnessInBounds xLo xHi yLo yHi t = true →
      (∀ p, p ∈ t.flatten → boxInOptBounds xLo xHi yLo yHi p.2 = true) ∧
      checkPairwiseDiffNetDisjoint t.flatten = true := by
    intro t; induction t with
    | empty => intro _ _ _ _ _; exact ⟨(fun _ hp => nomatch hp), rfl⟩
    | single item =>
      intro xLo xHi yLo yHi h
      refine ⟨fun p hp => ?_, rfl⟩
      cases hp with | head => exact h | tail _ htl => exact nomatch htl
    | sameNet netId items =>
      intro xLo xHi yLo yHi h
      refine ⟨?_, hSameNetPw netId items⟩
      have hMapAll : ∀ (bs : List Box2DUm),
          bs.all (boxInOptBounds xLo xHi yLo yHi) = true →
          ∀ p, p ∈ bs.map (fun b => (netId, b)) → boxInOptBounds xLo xHi yLo yHi p.2 = true := by
        intro bs; induction bs with
        | nil => intro _ _ hp; exact nomatch hp
        | cons b tl ihb =>
          intro hAll p hp
          have hP := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hAll
          cases hp with | head => exact hP.1 | tail _ htl => exact ihb hP.2 p htl
      exact hMapAll items h
    | splitX cutX l r ihl ihr =>
      intro xLo xHi yLo yHi h
      have hP := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
      have hL := ihl xLo (tightenOptHi xHi cutX) yLo yHi hP.1
      have hR := ihr (tightenOptLo xLo cutX) xHi yLo yHi hP.2
      have hBnd : ∀ p, p ∈ l.flatten ++ r.flatten → boxInOptBounds xLo xHi yLo yHi p.2 = true := by
        intro p hp
        cases hMemApp l.flatten r.flatten p hp with
        | inl hpL =>
          have hB := hL.1 p hpL
          unfold boxInOptBounds at hB ⊢
          have h123 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hB
          have h12 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h123.1
          have h1 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h12.1
          rw [h1.1, (hTightHi xHi cutX p.2.x2 h1.2).2, h12.2, h123.2]; rfl
        | inr hpR =>
          have hB := hR.1 p hpR
          unfold boxInOptBounds at hB ⊢
          have h123 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hB
          have h12 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h123.1
          have h1 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h12.1
          rw [(hTightLo xLo cutX p.2.x1 h1.1).2, h1.2, h12.2, h123.2]; rfl
      refine ⟨hBnd, hPairAppend l.flatten r.flatten hL.2 hR.2 (fun p1 hp1 p2 hp2 => ?_)⟩
      have hB1 := hL.1 p1 hp1
      have hB2 := hR.1 p2 hp2
      unfold boxInOptBounds at hB1 hB2
      have h1_hi := (_root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim
        (_root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim
          (_root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hB1).1).1).2
      have h2_lo := (_root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim
        (_root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim
          (_root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hB2).1).1).1
      have hSep : intLtBool p1.2.x2 p2.2.x1 = true :=
        hLeLtTrans p1.2.x2 cutX p2.2.x1 (hTightHi xHi cutX p1.2.x2 h1_hi).1 (hTightLo xLo cutX p2.2.x1 h2_lo).1
      unfold boxDisjointBool; rw [hSep]
      cases (p1.1 == p2.1) <;> rfl
    | splitY cutY l r ihl ihr =>
      intro xLo xHi yLo yHi h
      have hP := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
      have hL := ihl xLo xHi yLo (tightenOptHi yHi cutY) hP.1
      have hR := ihr xLo xHi (tightenOptLo yLo cutY) yHi hP.2
      have hBnd : ∀ p, p ∈ l.flatten ++ r.flatten → boxInOptBounds xLo xHi yLo yHi p.2 = true := by
        intro p hp
        cases hMemApp l.flatten r.flatten p hp with
        | inl hpL =>
          have hB := hL.1 p hpL
          unfold boxInOptBounds at hB ⊢
          have h123 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hB
          have h12 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h123.1
          have h1 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h12.1
          rw [h1.1, h1.2, h12.2, (hTightHi yHi cutY p.2.y2 h123.2).2]; rfl
        | inr hpR =>
          have hB := hR.1 p hpR
          unfold boxInOptBounds at hB ⊢
          have h123 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hB
          have h12 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h123.1
          have h1 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h12.1
          rw [h1.1, h1.2, (hTightLo yLo cutY p.2.y1 h12.2).2, h123.2]; rfl
      refine ⟨hBnd, hPairAppend l.flatten r.flatten hL.2 hR.2 (fun p1 hp1 p2 hp2 => ?_)⟩
      have hB1 := hL.1 p1 hp1
      have hB2 := hR.1 p2 hp2
      unfold boxInOptBounds at hB1 hB2
      have h1_hi := (_root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hB1).2
      have h2_lo := (_root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim
        (_root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hB2).1).2
      have hSep : intLtBool p1.2.y2 p2.2.y1 = true :=
        hLeLtTrans p1.2.y2 cutY p2.2.y1 (hTightHi yHi cutY p1.2.y2 h1_hi).1 (hTightLo yLo cutY p2.2.y1 h2_lo).1
      unfold boxDisjointBool; rw [hSep]
      cases (p1.1 == p2.1) <;> cases intLtBool p1.2.x2 p2.2.x1 <;>
        cases intLtBool p2.2.x2 p1.2.x1 <;> cases intLtBool p2.2.y2 p1.2.y1 <;> rfl
  exact (hMain w none none none none hOk).2

/-- Untrusted partition search helper for a candidate X-hyperplane cut `cutX`. -/
def partitionItemsByCutX (cutX : Int) :
    List (Nat × Box2DUm) → Option (List (Nat × Box2DUm) × List (Nat × Box2DUm))
  | [] => some ([], [])
  | p :: ps =>
    match partitionItemsByCutX cutX ps with
    | none => none
    | some (ls, rs) =>
      if intLeBool p.2.x2 cutX then some (p :: ls, rs)
      else if intLtBool cutX p.2.x1 then some (ls, p :: rs)
      else none

/-- Untrusted partition search helper for a candidate Y-hyperplane cut `cutY`. -/
def partitionItemsByCutY (cutY : Int) :
    List (Nat × Box2DUm) → Option (List (Nat × Box2DUm) × List (Nat × Box2DUm))
  | [] => some ([], [])
  | p :: ps =>
    match partitionItemsByCutY cutY ps with
    | none => none
    | some (ls, rs) =>
      if intLeBool p.2.y2 cutY then some (p :: ls, rs)
      else if intLtBool cutY p.2.y1 then some (ls, p :: rs)
      else none

/-- Search for a nontrivial X-separating hyperplane among candidate `x2` coordinates. -/
def findSplitX (allItems : List (Nat × Box2DUm)) :
    List (Nat × Box2DUm) → Option (Int × List (Nat × Box2DUm) × List (Nat × Box2DUm))
  | [] => none
  | p :: rest =>
    match partitionItemsByCutX p.2.x2 allItems with
    | some (ls, rs) =>
      match ls, rs with
      | _ :: _, _ :: _ => some (p.2.x2, ls, rs)
      | _, _ => findSplitX allItems rest
    | none => findSplitX allItems rest

/-- Search for a nontrivial Y-separating hyperplane among candidate `y2` coordinates. -/
def findSplitY (allItems : List (Nat × Box2DUm)) :
    List (Nat × Box2DUm) → Option (Int × List (Nat × Box2DUm) × List (Nat × Box2DUm))
  | [] => none
  | p :: rest =>
    match partitionItemsByCutY p.2.y2 allItems with
    | some (ls, rs) =>
      match ls, rs with
      | _ :: _, _ :: _ => some (p.2.y2, ls, rs)
      | _, _ => findSplitY allItems rest
    | none => findSplitY allItems rest

/-- Fuel-bounded structural recursive untrusted builder for `KdDrcWitness` (`0` axioms). -/
def buildKdDrcWitnessAux : Nat → List (Nat × Box2DUm) → Option KdDrcWitness
  | _, [] => some .empty
  | _, [p] => some (.single p)
  | 0, _ => none
  | fuel + 1, p :: rest =>
    let items := p :: rest
    if items.all (fun q => q.1 == p.1) then
      some (.sameNet p.1 (items.map Prod.snd))
    else
      match findSplitX items items with
      | some (cutX, ls, rs) =>
        match buildKdDrcWitnessAux fuel ls, buildKdDrcWitnessAux fuel rs with
        | some wl, some wr => some (.splitX cutX wl wr)
        | _, _ => none
      | none =>
        match findSplitY items items with
        | some (cutY, ls, rs) =>
          match buildKdDrcWitnessAux fuel ls, buildKdDrcWitnessAux fuel rs with
          | some wl, some wr => some (.splitY cutY wl wr)
          | _, _ => none
        | none => none

/-- Executable untrusted `KdDrcWitness` builder (`0` axioms, total structural recursion). -/
def buildKdDrcWitness (items : List (Nat × Box2DUm)) : Option KdDrcWitness :=
  buildKdDrcWitnessAux (items.length + 1) items

/-- Concrete 4-box, 3-net PCBA layout witnessing zero-sort `O(M)` `KdDrcWitness` building and
    reflection into exact `checkPairwiseDiffNetDisjoint = true` (`0` axioms). -/
theorem kdTree_witness_four_box_drc_certified :
    let layout : List (Nat × Box2DUm) :=
      [(1, { x1 := 0, y1 := 0, x2 := 500, y2 := 500 }),
       (1, { x1 := 200, y1 := 100, x2 := 600, y2 := 400 }),
       (2, { x1 := 800, y1 := 0, x2 := 1200, y2 := 300 }),
       (3, { x1 := 850, y1 := 500, x2 := 1300, y2 := 900 })]
    ∃ w : KdDrcWitness,
      buildKdDrcWitness layout = some w ∧
      verifyKdDrcWitnessBool w = true ∧
      checkPairwiseDiffNetDisjoint w.flatten = true := by
  intro layout
  let w : KdDrcWitness :=
    .splitX 600
      (.sameNet 1 [{ x1 := 0, y1 := 0, x2 := 500, y2 := 500 },
                   { x1 := 200, y1 := 100, x2 := 600, y2 := 400 }])
      (.splitY 300
        (.single (2, { x1 := 800, y1 := 0, x2 := 1200, y2 := 300 }))
        (.single (3, { x1 := 850, y1 := 500, x2 := 1300, y2 := 900 })))
  exact ⟨w, rfl, rfl, kdTree_witness_drc_linear_sound w rfl⟩

/-! ### Part 2B: Arbitrary-Degree `n` Algebraic `L D Lᵀ` Hermite Stability Witness -/

/-- Unit lower-triangular `L D Lᵀ` factorization witness for an `n × n` matrix `H` over ANY
    `[OrderedField F]`: `H_{ij} = ∑_k L_{ik} D_k L_{jk}` with strictly positive diagonal `D_k > 0`,
    unit diagonal `L_{ii} = 1`, and strict upper-triangular zeros `i < j → L_{ij} = 0`. -/
def IsLDLT {F : Type u} [OrderedField F] (n : Nat)
    (H L : Fin n → Fin n → F) (D : Fin n → F) : Prop :=
  (∀ i j : Fin n, H i j = finSum n (fun k => L i k * D k * L j k)) ∧
  (∀ k : Fin n, (0 : F) < D k) ∧
  (∀ i : Fin n, L i i = 1) ∧
  (∀ i j : Fin n, i.val < j.val → L i j = 0)

/-- **Theorem TKP-SCAL35B1 (`ldlt_factorization_implies_strict_pos_def`)**:
    Arbitrary-degree `n` algebraic `L D Lᵀ` positive-definiteness theorem over ANY
    `[OrderedField F]` (`0` axioms, `0 Classical.choice`, `0 DecidableEq F`):
    For ANY `n : Nat` and ANY `H, L : Fin n → Fin n → F`, `D : Fin n → F` with `IsLDLT n H L D`:
    1. Exact diagonalization: `quadForm n H x = ∑_k D_k * (y_k)²` where `y_k = ∑_j L_{jk} x_j`,
    2. Global nonnegativity: `∀ x, 0 ≤ quadForm n H x`, and
    3. Strict positive definiteness via constructive largest-nonzero-index back-substitution:
       `∀ x, (∃ i : Fin n, x i ≠ 0) → 0 < quadForm n H x`! -/
theorem ldlt_factorization_implies_strict_pos_def {F : Type u} [OrderedField F]
    (n : Nat) (H L : Fin n → Fin n → F) (D : Fin n → F)
    (hLdlt : IsLDLT n H L D) :
    (∀ x : Fin n → F,
      quadForm n H x = finSum n (fun k => D k * sq (finSum n (fun j => L j k * x j)))) ∧
    (∀ x : Fin n → F, (0 : F) ≤ quadForm n H x) ∧
    (∀ x : Fin n → F, (∃ i : Fin n, x i ≠ 0) → (0 : F) < quadForm n H x) := by
  rcases hLdlt with ⟨hFactor, hDpos, hDiag, hLower⟩
  have hQuadEq : ∀ x : Fin n → F,
      quadForm n H x = finSum n (fun k => D k * sq (finSum n (fun j => L j k * x j))) := by
    intro x
    let y : Fin n → F := fun k => finSum n (fun j => L j k * x j)
    unfold quadForm
    have hSub : finSum n (fun i => finSum n (fun j => x i * (H i j * x j))) =
        finSum n (fun i => finSum n (fun j => finSum n (fun k => x i * (L i k * D k * L j k * x j)))) := by
      refine finSum_congr (fun i => finSum_congr (fun j => ?_))
      rw [hFactor i j, finSum_mul_right (x j) n, finSum_mul_left (x i) n]
    have hSwap1 :
        finSum n (fun i => finSum n (fun j => finSum n (fun k => x i * (L i k * D k * L j k * x j)))) =
        finSum n (fun i => finSum n (fun k => finSum n (fun j => x i * (L i k * D k * L j k * x j)))) :=
      finSum_congr (fun i => finSum_comm n n (fun j k => x i * (L i k * D k * L j k * x j)))
    have hSwap2 := finSum_comm n n (fun i k => finSum n (fun j => x i * (L i k * D k * L j k * x j)))
    rw [hSub, hSwap1, hSwap2]
    refine finSum_congr (fun k => ?_)
    have hInner : ∀ i : Fin n,
        finSum n (fun j => x i * (L i k * D k * L j k * x j)) =
          (L i k * x i) * (D k * y k) := by
      intro i
      have hTerm : ∀ j : Fin n,
          x i * (L i k * D k * L j k * x j) = (D k * (L i k * x i)) * (L j k * x j) := by
        intro j
        calc x i * (L i k * D k * L j k * x j)
          _ = x i * ((L i k * D k) * (L j k * x j)) := by rw [mul_assoc (L i k * D k) (L j k) (x j)]
          _ = (x i * (L i k * D k)) * (L j k * x j) := (mul_assoc (x i) (L i k * D k) (L j k * x j)).symm
          _ = (D k * (L i k * x i)) * (L j k * x j) := by
              rw [mul_comm (L i k) (D k), ← mul_assoc (x i) (D k) (L i k),
                  mul_comm (x i) (D k), mul_assoc (D k) (x i) (L i k), mul_comm (x i) (L i k)]
      rw [finSum_congr hTerm, ← finSum_mul_left (D k * (L i k * x i)) n]
      calc (D k * (L i k * x i)) * y k
        _ = (L i k * x i) * D k * y k := by rw [mul_comm (D k) (L i k * x i)]
        _ = (L i k * x i) * (D k * y k) := mul_assoc (L i k * x i) (D k) (y k)
    rw [finSum_congr hInner, ← finSum_mul_right (D k * y k) n]
    unfold sq
    rw [← mul_assoc (y k) (D k) (y k), mul_comm (y k) (D k), mul_assoc (D k) (y k) (y k)]
  have hTermNonneg : ∀ (x : Fin n → F) (k : Fin n),
      (0 : F) ≤ D k * sq (finSum n (fun j => L j k * x j)) := fun x k =>
    mul_nonneg (le_of_lt (hDpos k)) (sq_nonneg _)
  have hZeroOrNe : ∀ a : F, a = 0 ∨ a ≠ 0 := fun a =>
    match OrderedField.lt_trichotomy a 0 with
    | .inl hlt => .inr (fun h => OrderedField.lt_irrefl (0 : F) (h ▸ hlt))
    | .inr (.inl heq) => .inl heq
    | .inr (.inr hgt) => .inr (ne_of_gt hgt)
  have hMaxNonzero : ∀ (x : Fin n → F) (m : Nat) (hm : m ≤ n),
      (∃ i : Fin n, i.val < m ∧ x i ≠ 0) →
      ∃ k : Fin n, k.val < m ∧ x k ≠ 0 ∧ ∀ j : Fin n, k.val < j.val → j.val < m → x j = 0 := by
    intro x m; induction m with
    | zero => intro _ ⟨i, hi, _⟩; exact False.elim (not_lt_zero hi)
    | succ m0 ih =>
      intro hm ⟨i, hi, hxi⟩
      have hm0Lt : m0 < n := hm
      let topIdx : Fin n := ⟨m0, hm0Lt⟩
      cases hZeroOrNe (x topIdx) with
      | inr hTopNe =>
        refine ⟨topIdx, Nat.lt_succ_self m0, hTopNe, fun j hgt hlt => ?_⟩
        exact False.elim (Nat.lt_irrefl m0 (Nat.lt_of_lt_of_le hgt (Nat.le_of_lt_succ hlt)))
      | inl hTopZero =>
        have hiLt : i.val < m0 := by
          cases lt_or_eq_of_lt_succ hi with
          | inl hlt => exact hlt
          | inr heq =>
            have hEqFin : i = topIdx := fin_eq_of_val_eq heq
            rw [hEqFin] at hxi
            exact False.elim (hxi hTopZero)
        have ⟨k, hkLt, hxk, hAbove⟩ := ih (Nat.le_of_succ_le hm) ⟨i, hiLt, hxi⟩
        refine ⟨k, Nat.le.step hkLt, hxk, fun j hkj hjm => ?_⟩
        cases lt_or_eq_of_lt_succ hjm with
        | inl hlt => exact hAbove j hkj hlt
        | inr heq => rw [fin_eq_of_val_eq (i := j) (j := topIdx) heq]; exact hTopZero
  refine ⟨hQuadEq, fun x => by rw [hQuadEq x]; exact finSum_nonneg n _ (hTermNonneg x), fun x hEx => ?_⟩
  rcases hEx with ⟨i0, hi0⟩
  have ⟨k0, _, hxk0, hMax⟩ := hMaxNonzero x n (Nat.le_refl n) ⟨i0, i0.isLt, hi0⟩
  have hYAtK0 : finSum n (fun j => L j k0 * x j) = x k0 := by
    have hPoint : ∀ j : Fin n, L j k0 * x j = if k0 = j then x j else 0 := by
      intro j
      cases Nat.lt_trichotomy j.val k0.val with
      | inl hlt =>
        have hne : k0 ≠ j := fun h => Nat.lt_irrefl j.val (h ▸ hlt)
        rw [if_neg hne, hLower j k0 hlt, zero_mul]
      | inr hrest =>
        cases hrest with
        | inl heq =>
          have hEq : k0 = j := fin_eq_of_val_eq heq.symm
          rw [if_pos hEq, ← hEq, hDiag k0, one_mul]
        | inr hgt =>
          have hne : k0 ≠ j := fun h => Nat.lt_irrefl k0.val (h ▸ hgt)
          rw [if_neg hne, hMax j hgt j.isLt, mul_zero]
    rw [finSum_congr hPoint, finSum_ite_eq n k0 x]
  rw [hQuadEq x]
  refine finSum_pos_of_pos_at n _ (hTermNonneg x) k0 ?_
  rw [hYAtK0]
  exact OrderedField.mul_pos (hDpos k0) (sq_pos_of_ne_zero hxk0)

/-- General `5 × 5` Hermite-Biehler stability matrix `H(p)` for ANY 5th-degree real polynomial
    `p(s) = a₅ s⁵ + a₄ s⁴ + a₃ s³ + a₂ s² + a₁ s + a₀` over ANY `[OrderedField F]` (`0` axioms). -/
def hermiteMatrix5 {F : Type u} [OrderedField F]
    (a0 a1 a2 a3 a4 a5 : F) (i j : Fin 5) : F :=
  match i.val, j.val with
  | 0, 0 => a0 * a1
  | 0, 2 => -(a0 * a3)
  | 0, 4 => a0 * a5
  | 1, 1 => a1 * a2 - a0 * a3
  | 1, 3 => a0 * a5 - a1 * a4
  | 2, 0 => -(a0 * a3)
  | 2, 2 => a2 * a3 - a1 * a4 + a0 * a5
  | 2, 4 => -(a2 * a5)
  | 3, 1 => a0 * a5 - a1 * a4
  | 3, 3 => a3 * a4 - a2 * a5
  | 4, 0 => a0 * a5
  | 4, 2 => -(a2 * a5)
  | 4, 4 => a4 * a5
  | _, _ => 0

/-- Exact unit lower-triangular `L` factor for the 5th-degree Hurwitz polynomial
    `p(s) = s⁵ + 3 s⁴ + 3 s³ + 4 s² + s + 1` over ANY `[OrderedField F]`. -/
def hurwitzDeg5L {F : Type u} [OrderedField F] (i j : Fin 5) : F :=
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 0 => -(3 : F)
  | 2, 2 => 1
  | 3, 1 => -(2 : F)
  | 3, 3 => 1
  | 4, 0 => 1
  | 4, 2 => -(1 : F)
  | 4, 4 => 1
  | _, _ => 0

/-- Exact diagonal `D = (1, 1, 1, 1, 1)` factor for `hermiteMatrix5 1 1 4 3 3 1`. -/
def hurwitzDeg5D {F : Type u} [OrderedField F] (_ : Fin 5) : F := 1

/-- **Theorem TKP-SCAL35B2 (`hermite_ldlt_witness_implies_positive_definite`)**:
    Concrete 5th-degree Hurwitz polynomial `p(s) = s⁵ + 3 s⁴ + 3 s³ + 4 s² + s + 1` (past degree 4
    where 2-Kharitonov stops!) over ANY `[OrderedField F]` (`0` axioms):
    `hermiteMatrix5 1 1 4 3 3 1` admits exact unit lower-triangular factorization
    `IsLDLT 5 (hermiteMatrix5 1 1 4 3 3 1) hurwitzDeg5L hurwitzDeg5D` and is therefore strictly
    positive definite (`∀ x ≠ 0, 0 < xᵀ H x`)! -/
theorem hermite_ldlt_witness_implies_positive_definite {F : Type u} [OrderedField F] :
    IsLDLT 5 (hermiteMatrix5 (F := F) 1 1 4 3 3 1) hurwitzDeg5L hurwitzDeg5D ∧
    (∀ x : Fin 5 → F, (∃ i : Fin 5, x i ≠ 0) →
      (0 : F) < quadForm 5 (hermiteMatrix5 (F := F) 1 1 4 3 3 1) x) := by
  have hFin5 : ∀ (P : Fin 5 → Prop),
      P ⟨0, Nat.zero_lt_succ 4⟩ →
      P ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩ →
      P ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))⟩ →
      P ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))⟩ →
      P ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))))⟩ →
      ∀ i : Fin 5, P i := by
    intro P h0 h1 h2 h3 h4 ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
    | 4, _ => exact h4
    | _ + 5, h =>
      exact False.elim (not_lt_zero (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
        (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))))
  have h3Add1 : (3 : F) + 1 = 4 := by
    change (((1 : F) + 1) + 1) + 1 = ((1 : F) + 1) + ((1 : F) + 1)
    rw [add_assoc ((1 : F) + 1) 1 1]
  have h4Sub3 : (4 : F) - 3 = 1 := by
    rw [← h3Add1, add_comm (3 : F) 1, add_sub_cancel]
  have h1Sub3 : (1 : F) - 3 = -(2 : F) := by
    change (1 : F) - (((1 : F) + 1) + 1) = -((1 : F) + 1)
    rw [sub_eq_add_neg, add_comm ((1 : F) + 1) 1, neg_add, ← add_assoc, add_neg_cancel, zero_add]
  have h33Sub4 : (3 : F) * 3 - 4 = (2 : F) * 2 + 1 := by
    have h2Mul2 : (2 : F) * 2 = 4 := by
      change ((1 : F) + 1) * ((1 : F) + 1) = ((1 : F) + 1) + ((1 : F) + 1)
      rw [mul_add, mul_one]
    have h3Mul3 : (3 : F) * 3 = 4 + 4 + 1 := by
      change (((1 : F) + 1) + 1) * (((1 : F) + 1) + 1) = 4 + 4 + 1
      have hTwo : (2 : F) = 1 + 1 := rfl
      rw [← hTwo, add_mul, mul_add, mul_add, h2Mul2, mul_one, one_mul, one_mul,
          add_assoc (4 : F) 2 (2 + 1), ← add_assoc (2 : F) 2 1]
      have h22 : (2 : F) + 2 = 4 := rfl
      rw [h22, add_assoc]
    rw [h3Mul3, h2Mul2, add_assoc (4 : F) 4 1, add_comm (4 : F) (4 + 1), add_sub_cancel (4 + 1) 4]
  have hSum5 : ∀ f : Fin 5 → F,
      finSum 5 f =
        (((f ⟨0, Nat.zero_lt_succ 4⟩ +
           f ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩) +
          f ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))⟩) +
         f ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))⟩) +
        f ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))))⟩ := by
    intro f; change ((((0 : F) + _) + _) + _) + _ + _ = _; rw [zero_add]; rfl
  have hZeroSum : ∀ a b c d e : F, a = 0 → b = 0 → c = 0 → d = 0 → e = 0 →
      (((a + b) + c) + d) + e = 0 := by
    intro a b c d e ha hb hc hd he; rw [ha, hb, hc, hd, he, add_zero, add_zero, add_zero, add_zero]
  have hPick0 : ∀ a b c d e : F, b = 0 → c = 0 → d = 0 → e = 0 → (((a + b) + c) + d) + e = a := by
    intro a b c d e hb hc hd he; rw [hb, hc, hd, he, add_zero, add_zero, add_zero, add_zero]
  have hPick1 : ∀ a b c d e : F, a = 0 → c = 0 → d = 0 → e = 0 → (((a + b) + c) + d) + e = b := by
    intro a b c d e ha hc hd he; rw [ha, hc, hd, he, zero_add, add_zero, add_zero, add_zero]
  have hPick02 : ∀ a b c d e : F, b = 0 → d = 0 → e = 0 → (((a + b) + c) + d) + e = a + c := by
    intro a b c d e hb hd he; rw [hb, hd, he, add_zero, add_zero, add_zero]
  have hPick13 : ∀ a b c d e : F, a = 0 → c = 0 → e = 0 → (((a + b) + c) + d) + e = b + d := by
    intro a b c d e ha hc he; rw [ha, hc, he, zero_add, add_zero, add_zero]
  have hPick024 : ∀ a b c d e : F, b = 0 → d = 0 → (((a + b) + c) + d) + e = a + c + e := by
    intro a b c d e hb hd; rw [hb, hd, add_zero, add_zero]
  have hZ0 : ∀ x : F, x * 1 * 0 = 0 := fun x => mul_zero _
  have h0Z : ∀ x : F, (0 : F) * 1 * x = 0 := fun x => by rw [zero_mul, zero_mul]
  have hFactor : ∀ i j : Fin 5,
      hermiteMatrix5 (F := F) 1 1 4 3 3 1 i j =
        finSum 5 (fun k => hurwitzDeg5L i k * hurwitzDeg5D k * hurwitzDeg5L j k) := by
    refine hFin5 _ ?_ ?_ ?_ ?_ ?_
    · refine hFin5 _ ?_ ?_ ?_ ?_ ?_
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        rw [hPick0 _ _ _ _ _ (h0Z _) (h0Z _) (h0Z _) (h0Z _), one_mul, mul_one]
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        exact (hZeroSum _ _ _ _ _ (hZ0 _) (h0Z _) (h0Z _) (h0Z _) (h0Z _)).symm
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        rw [hPick0 _ _ _ _ _ (h0Z _) (h0Z _) (h0Z _) (h0Z _), one_mul, one_mul, one_mul]
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        exact (hZeroSum _ _ _ _ _ (hZ0 _) (h0Z _) (h0Z _) (h0Z _) (h0Z _)).symm
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        rw [hPick0 _ _ _ _ _ (h0Z _) (h0Z _) (h0Z _) (h0Z _), one_mul, mul_one]
    · refine hFin5 _ ?_ ?_ ?_ ?_ ?_
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        exact (hZeroSum _ _ _ _ _ (h0Z _) (hZ0 _) (h0Z _) (h0Z _) (h0Z _)).symm
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        rw [hPick1 _ _ _ _ _ (h0Z _) (h0Z _) (h0Z _) (h0Z _), one_mul, one_mul, one_mul, one_mul, h4Sub3]
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        exact (hZeroSum _ _ _ _ _ (h0Z _) (hZ0 _) (h0Z _) (h0Z _) (h0Z _)).symm
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        rw [hPick1 _ _ _ _ _ (h0Z _) (h0Z _) (h0Z _) (h0Z _), one_mul, one_mul, one_mul, h1Sub3]
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        exact (hZeroSum _ _ _ _ _ (h0Z _) (hZ0 _) (h0Z _) (h0Z _) (h0Z _)).symm
    · refine hFin5 _ ?_ ?_ ?_ ?_ ?_
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        rw [hPick0 _ _ _ _ _ (h0Z _) (hZ0 _) (h0Z _) (h0Z _), one_mul, mul_one, mul_one]
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        exact (hZeroSum _ _ _ _ _ (hZ0 _) (h0Z _) (hZ0 _) (h0Z _) (h0Z _)).symm
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        rw [hPick02 _ _ _ _ _ (h0Z _) (h0Z _) (h0Z _), mul_one (-3 : F), neg_mul_neg,
            ← sub_mul (4 : F) 1 3, one_mul, one_mul]
        have h4Sub1 : (4 : F) - 1 = 3 := by rw [← h3Add1, add_sub_cancel]
        rw [h4Sub1]
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        exact (hZeroSum _ _ _ _ _ (hZ0 _) (h0Z _) (hZ0 _) (h0Z _) (h0Z _)).symm
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        rw [hPick02 _ _ _ _ _ (h0Z _) (h0Z _) (h0Z _), mul_one, mul_one, mul_one, one_mul, one_mul, ← neg_add (3 : F) 1, h3Add1]
    · refine hFin5 _ ?_ ?_ ?_ ?_ ?_
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        exact (hZeroSum _ _ _ _ _ (h0Z _) (hZ0 _) (h0Z _) (hZ0 _) (h0Z _)).symm
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        rw [hPick1 _ _ _ _ _ (h0Z _) (h0Z _) (hZ0 _) (h0Z _), one_mul, one_mul, mul_one, mul_one, h1Sub3]
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        exact (hZeroSum _ _ _ _ _ (h0Z _) (hZ0 _) (h0Z _) (hZ0 _) (h0Z _)).symm
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        rw [hPick13 _ _ _ _ _ (h0Z _) (h0Z _) (h0Z _), mul_one (-2 : F), neg_mul_neg, one_mul, mul_one, mul_one, h33Sub4]
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        exact (hZeroSum _ _ _ _ _ (h0Z _) (hZ0 _) (h0Z _) (hZ0 _) (h0Z _)).symm
    · refine hFin5 _ ?_ ?_ ?_ ?_ ?_
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        rw [hPick0 _ _ _ _ _ (h0Z _) (hZ0 _) (h0Z _) (hZ0 _), one_mul, mul_one]
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        exact (hZeroSum _ _ _ _ _ (hZ0 _) (h0Z _) (hZ0 _) (h0Z _) (hZ0 _)).symm
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        rw [hPick02 _ _ _ _ _ (h0Z _) (h0Z _) (hZ0 _), mul_one, one_mul, mul_one, mul_one, one_mul, ← neg_add (3 : F) 1, h3Add1]
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        exact (hZeroSum _ _ _ _ _ (hZ0 _) (h0Z _) (hZ0 _) (h0Z _) (hZ0 _)).symm
      · rw [hSum5]; dsimp only [hermiteMatrix5, hurwitzDeg5L, hurwitzDeg5D]
        rw [hPick024 _ _ _ _ _ (h0Z _) (h0Z _), mul_one (-1 : F), neg_mul_neg, one_mul, mul_one, mul_one]; rfl
  have hLdlt : IsLDLT 5 (hermiteMatrix5 (F := F) 1 1 4 3 3 1) hurwitzDeg5L hurwitzDeg5D := by
    refine ⟨hFactor, fun _ => OrderedField.zero_lt_one,
            hFin5 _ rfl rfl rfl rfl rfl, ?_⟩
    refine hFin5 _ ?_ ?_ ?_ ?_ ?_
    · refine hFin5 _ (fun h => nomatch h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    · refine hFin5 _ (fun h => nomatch h) (fun h => nomatch h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    · refine hFin5 _ (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (fun _ => rfl) (fun _ => rfl)
    · refine hFin5 _ (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (fun _ => rfl)
    · refine hFin5 _ (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)
  exact ⟨hLdlt, (ldlt_factorization_implies_strict_pos_def 5 _ _ _ hLdlt).2.2⟩

/-! ### Part 2C: Farkas / Residual-Dual B&B Proof-Tree Certification for Nonzero-Gap MILP -/

/-- Untrusted branch-and-bound + Farkas residual-dual optimality proof tree. -/
inductive MilpProofTree where
  | prunedByDual (dualWeights : List (List Nat))
  | branch (children : List MilpProofTree)
  | leaf (solCost : TurnkeyCostVal)

/-- Executable `Bool` verifier for pointwise dual-weight feasibility `listNatPointwiseLe`. -/
def listNatPointwiseLeBool : List Nat → List Nat → Bool
  | [], _ => true
  | x :: xs, [] => (x == 0) && listNatPointwiseLeBool xs []
  | x :: xs, y :: ys => Nat.ble x y && listNatPointwiseLeBool xs ys

mutual
  /-- Executable single-pass verifier for a Farkas / residual-dual B&B proof tree (`0` axioms):
      certifies `incumbent ≤ turnkeyTotalMicroUsd fees (combineCostList (pref :: ts))` for EVERY
      suffix tuple `ts` in `remStages`. -/
  def checkMilpProofTreeBool (fees : List Nat) (incumbent : Nat)
      (pref : TurnkeyCostVal) (remStages : List (List TurnkeyCostVal)) :
      MilpProofTree → Bool
    | .prunedByDual dualWeights =>
      (dualWeights.length == remStages.length) &&
      listNatPointwiseLeBool (sumWeightVecs dualWeights) (residualFees fees pref.activeSkus) &&
      Nat.ble incumbent
        (turnkeyTotalMicroUsd fees pref + decoupledLagrangianLB dualWeights remStages)
    | .branch children =>
      match remStages with
      | [] => false
      | stage :: rest =>
        checkMilpBranchChildrenBool fees incumbent pref rest stage children
    | .leaf solCost =>
      match remStages with
      | [] => (solCost == pref) && Nat.ble incumbent (turnkeyTotalMicroUsd fees pref)
      | _ :: _ => false

  /-- Lockstep branch verifier zipping stage candidates with child proof trees. -/
  def checkMilpBranchChildrenBool (fees : List Nat) (incumbent : Nat)
      (pref : TurnkeyCostVal) (rest : List (List TurnkeyCostVal)) :
      List TurnkeyCostVal → List MilpProofTree → Bool
    | [], [] => true
    | c :: cs, t :: ts =>
      checkMilpProofTreeBool fees incumbent (TurnkeyCostVal.combine pref c) rest t &&
      checkMilpBranchChildrenBool fees incumbent pref rest cs ts
    | _, _ => false
end

/-- **Theorem TKP-SCAL35C1 (`farkas_bnb_tree_certifies_global_opt`)**:
    Universal soundness of residual-dual Farkas B&B proof trees (`0` axioms):
    Whenever `checkMilpProofTreeBool fees incumbent pref remStages tree = true`, EVERY completion
    `ts` in `remStages` (`TupleInStageCands ts remStages`) has turnkey cost at least `incumbent`:
    `incumbent ≤ turnkeyTotalMicroUsd fees (combineCostList (pref :: ts))`! -/
theorem farkas_bnb_tree_certifies_global_opt
    (fees : List Nat) (incumbent : Nat)
    (pref : TurnkeyCostVal) (remStages : List (List TurnkeyCostVal))
    (tree : MilpProofTree)
    (hCert : checkMilpProofTreeBool fees incumbent pref remStages tree = true) :
    ∀ ts : List TurnkeyCostVal, TupleInStageCands ts remStages →
      incumbent ≤ turnkeyTotalMicroUsd fees (combineCostList (pref :: ts)) := by
  have hBle : ∀ a b : Nat, Nat.ble a b = true → a ≤ b := by
    intro a; induction a with
    | zero => intro b _; exact Nat.zero_le b
    | succ a0 ih =>
      intro b h; cases b with | zero => exact nomatch h | succ b0 => exact Nat.succ_le_succ (ih b0 h)
  have hBeqEq : ∀ a b : Nat, (a == b) = true → a = b := fun a b h => by
    change decide (a = b) = true at h
    unfold decide at h
    cases hDec : instDecidableEqNat a b with
    | isTrue heq => exact heq
    | isFalse _ => rw [hDec] at h; exact nomatch h
  have hPtLe : ∀ a b : List Nat, listNatPointwiseLeBool a b = true → listNatPointwiseLe a b := by
    intro a; induction a with
    | nil => intro _ _; exact trivial
    | cons x xs ih =>
      intro b h
      cases b with
      | nil =>
        have hP := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
        exact ⟨hBeqEq x 0 hP.1, ih [] hP.2⟩
      | cons y ys =>
        have hP := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
        exact ⟨hBle x y hP.1, ih ys hP.2⟩
  have hStageMinLe : ∀ (w : List Nat) (C : List TurnkeyCostVal) (c : TurnkeyCostVal),
      c ∈ C → stageDualMin w C ≤ turnkeyTotalMicroUsd w c := by
    intro w C; induction C with
    | nil => intro _ hc; exact nomatch hc
    | cons a as ih =>
      intro c hc
      cases as with
      | nil =>
        cases hc with | head => exact Nat.le_refl _ | tail _ h => exact nomatch h
      | cons b bs =>
        change (if turnkeyTotalMicroUsd w a ≤ stageDualMin w (b :: bs)
                then turnkeyTotalMicroUsd w a else stageDualMin w (b :: bs)) ≤ turnkeyTotalMicroUsd w c
        cases Nat.decLe (turnkeyTotalMicroUsd w a) (stageDualMin w (b :: bs)) with
        | isTrue hle =>
          rw [if_pos hle]
          cases hc with
          | head => exact Nat.le_refl _
          | tail _ htl => exact Nat.le_trans hle (ih c htl)
        | isFalse hgt =>
          rw [if_neg hgt]
          cases hc with
          | head => exact Nat.le_of_lt (Nat.lt_of_not_ge hgt)
          | tail _ htl => exact ih c htl
  have hLbLeDual : ∀ (ws : List (List Nat)) (cs : List TurnkeyCostVal) (Cs : List (List TurnkeyCostVal)),
      ws.length = Cs.length → TupleInStageCands cs Cs →
      decoupledLagrangianLB ws Cs ≤ dualStageCostSum ws cs := by
    intro ws; induction ws with
    | nil =>
      intro cs Cs hLen hIn
      cases Cs with | cons _ _ => exact nomatch hLen | nil =>
        cases cs with | cons _ _ => exact nomatch hIn | nil => exact Nat.le_refl 0
    | cons w ws' ih =>
      intro cs Cs hLen hIn
      cases Cs with | nil => exact nomatch hLen | cons C Cs' =>
        cases cs with | nil => exact nomatch hIn | cons c cs' =>
          exact Nat.add_le_add (hStageMinLe w C c hIn.1) (ih cs' Cs' (Nat.succ.inj hLen) hIn.2)
  have hTupleLen : ∀ (cs : List TurnkeyCostVal) (Cs : List (List TurnkeyCostVal)),
      TupleInStageCands cs Cs → cs.length = Cs.length := by
    intro cs; induction cs with
    | nil => intro Cs hIn; cases Cs with | nil => rfl | cons _ _ => exact nomatch hIn
    | cons _ _ ih =>
      intro Cs hIn; cases Cs with | nil => exact nomatch hIn | cons _ Cs' => exact congrArg Nat.succ (ih Cs' hIn.2)
  have hResidualSplit : ∀ (fs : List Nat) (a b : SkuMask),
      skuFeederFee fs (skuMaskUnion a b) =
        skuFeederFee fs a + skuFeederFee (residualFees fs a) b := by
    intro fs; induction fs with
    | nil =>
      intro a b
      rw [skuFeederFee_nil_left, skuFeederFee_nil_left]
      change 0 = 0 + skuFeederFee [] b; rw [skuFeederFee_nil_left]
    | cons f rest ih =>
      intro a b
      cases a with
      | nil => exact (Nat.zero_add _).symm
      | cons x xs =>
        cases b with
        | nil => rw [skuMaskUnion_right_nil]; exact (Nat.add_zero _).symm
        | cons y ys =>
          change (if x || y then f else 0) + skuFeederFee rest (skuMaskUnion xs ys) =
            ((if x then f else 0) + skuFeederFee rest xs) +
            ((if y then (if x then 0 else f) else 0) + skuFeederFee (residualFees rest xs) ys)
          rw [ih xs ys, _root_.AxiomaticCircuits.shared_248_n_swap_inner_b]
          cases x with
          | true => cases y with | true => change f + _ = (f + 0) + _; rw [Nat.add_zero] | false => change f + _ = (f + 0) + _; rw [Nat.add_zero]
          | false => cases y with | true => change f + _ = (0 + f) + _; rw [Nat.zero_add] | false => rfl
  have hPruneStep : ∀ (p : TurnkeyCostVal) (stages : List (List TurnkeyCostVal))
      (dualWeights : List (List Nat)) (ts : List TurnkeyCostVal),
      checkMilpProofTreeBool fees incumbent p stages (.prunedByDual dualWeights) = true →
      TupleInStageCands ts stages →
      incumbent ≤ turnkeyTotalMicroUsd fees (combineCostList (p :: ts)) := by
    intro p stages dualWeights ts hPrune hTs
    dsimp only [checkMilpProofTreeBool] at hPrune
    have h12 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hPrune
    have h11 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h12.1
    have hLen : dualWeights.length = stages.length := hBeqEq _ _ h11.1
    have hFeas : listNatPointwiseLe (sumWeightVecs dualWeights) (residualFees fees p.activeSkus) :=
      hPtLe _ _ h11.2
    have hIncLe : incumbent ≤ turnkeyTotalMicroUsd fees p + decoupledLagrangianLB dualWeights stages :=
      hBle _ _ h12.2
    have hLbLe := hLbLeDual dualWeights ts stages hLen hTs
    have hWeak := ((submodular_feeder_primal_dual_gap_and_lagrangian_certificate
      (residualFees fees p.activeSkus) dualWeights hFeas).1 ts (hLen.trans (hTupleLen ts stages hTs).symm)).2
    have hComb : turnkeyTotalMicroUsd fees p +
        turnkeyTotalMicroUsd (residualFees fees p.activeSkus) (combineCostList ts) =
        turnkeyTotalMicroUsd fees (combineCostList (p :: ts)) := by
      change (p.unitMicroUsd + skuFeederFee fees p.activeSkus) +
        ((combineCostList ts).unitMicroUsd + skuFeederFee (residualFees fees p.activeSkus) (combineCostList ts).activeSkus) =
        (p.unitMicroUsd + (combineCostList ts).unitMicroUsd) +
        skuFeederFee fees (skuMaskUnion p.activeSkus (combineCostList ts).activeSkus)
      rw [hResidualSplit fees p.activeSkus (combineCostList ts).activeSkus,
          _root_.AxiomaticCircuits.shared_248_n_swap_inner_b]
    exact Nat.le_trans hIncLe (by rw [← hComb]; exact Nat.add_le_add_left (Nat.le_trans hLbLe hWeak) _)
  have hMain : ∀ (stages : List (List TurnkeyCostVal)) (p : TurnkeyCostVal) (t : MilpProofTree),
      checkMilpProofTreeBool fees incumbent p stages t = true →
      ∀ ts : List TurnkeyCostVal, TupleInStageCands ts stages →
        incumbent ≤ turnkeyTotalMicroUsd fees (combineCostList (p :: ts)) := by
    intro stages; induction stages with
    | nil =>
      intro p t hOk ts hTs
      cases ts with
      | cons _ _ => exact nomatch hTs
      | nil =>
        cases t with
        | prunedByDual dw => exact hPruneStep p [] dw [] hOk trivial
        | branch _ => exact nomatch hOk
        | leaf solCost =>
          dsimp only [checkMilpProofTreeBool] at hOk
          have hP := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hOk
          have hLe := hBle _ _ hP.2
          change incumbent ≤ (p.unitMicroUsd + 0) + skuFeederFee fees (skuMaskUnion p.activeSkus [])
          rw [Nat.add_zero, skuMaskUnion_right_nil]
          exact hLe
    | cons stage rest ih =>
      intro p t hOk ts hTs
      cases t with
      | prunedByDual dw => exact hPruneStep p (stage :: rest) dw ts hOk hTs
      | leaf _ => exact nomatch hOk
      | branch children =>
        cases ts with
        | nil => exact nomatch hTs
        | cons c restTs =>
          dsimp only [checkMilpProofTreeBool] at hOk
          have hFindChild : ∀ (cs : List TurnkeyCostVal) (ch : List MilpProofTree),
              checkMilpBranchChildrenBool fees incumbent p rest cs ch = true →
              c ∈ cs →
              ∃ child : MilpProofTree,
                checkMilpProofTreeBool fees incumbent (TurnkeyCostVal.combine p c) rest child = true := by
            intro cs; induction cs with
            | nil => intro _ _ hc; exact nomatch hc
            | cons a as iha =>
              intro ch hCh hc
              cases ch with
              | nil => exact nomatch hCh
              | cons k ks =>
                dsimp only [checkMilpBranchChildrenBool] at hCh
                have hP := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hCh
                cases hc with
                | head => exact ⟨k, hP.1⟩
                | tail _ htl => exact iha ks hP.2 htl
          have ⟨child, hChildOk⟩ := hFindChild stage children hOk hTs.1
          have hRec := ih (TurnkeyCostVal.combine p c) child hChildOk restTs hTs.2
          have hAssocEq :
              turnkeyTotalMicroUsd fees (combineCostList (TurnkeyCostVal.combine p c :: restTs)) =
              turnkeyTotalMicroUsd fees (combineCostList (p :: c :: restTs)) := by
            change ((p.unitMicroUsd + c.unitMicroUsd) + (combineCostList restTs).unitMicroUsd) +
              skuFeederFee fees (skuMaskUnion (skuMaskUnion p.activeSkus c.activeSkus) (combineCostList restTs).activeSkus) =
              (p.unitMicroUsd + (c.unitMicroUsd + (combineCostList restTs).unitMicroUsd)) +
              skuFeederFee fees (skuMaskUnion p.activeSkus (skuMaskUnion c.activeSkus (combineCostList restTs).activeSkus))
            rw [Nat.add_assoc p.unitMicroUsd c.unitMicroUsd (combineCostList restTs).unitMicroUsd,
                skuFeederFee_congr_of_equiv fees
                  (skuMaskUnion_assoc_equiv p.activeSkus c.activeSkus (combineCostList restTs).activeSkus)]
          rw [← hAssocEq]; exact hRec
  exact hMain remStages pref tree hCert

/-- Concrete 2-branch Farkas residual-dual proof tree certifying `incumbent = 6000000` (`$6.00`)
    globally optimal on the 25%-gap (`$1.50` unclosable Lagrangian gap) `triangleCoverStages`. -/
def triangleCoverProofTree : MilpProofTree :=
  .branch
    [.prunedByDual [[0, 3000000, 3000000], [0, 0, 0]],
     .prunedByDual [[0, 0, 0], [3000000, 0, 3000000]]]

/-- **Theorem TKP-SCAL35C2 (`triangleCover_farkas_bnb_tree_certifies_optimum`)**:
    `rfl`-verified 2-branch Farkas B&B proof tree certifying `$6.00` (`6000000 µUSD`) global
    optimality on the nonzero-gap `triangleCoverStages` (`0` axioms). -/
theorem triangleCover_farkas_bnb_tree_certifies_optimum :
    checkMilpProofTreeBool triangleCoverFeederFees 6000000 TurnkeyCostVal.zero
      triangleCoverStages triangleCoverProofTree = true ∧
    (∀ ts : List TurnkeyCostVal, TupleInStageCands ts triangleCoverStages →
      6000000 ≤ turnkeyTotalMicroUsd triangleCoverFeederFees (combineCostList ts)) := by
  refine ⟨rfl, fun ts hTs => ?_⟩
  have hBound := farkas_bnb_tree_certifies_global_opt triangleCoverFeederFees 6000000
    TurnkeyCostVal.zero triangleCoverStages triangleCoverProofTree rfl ts hTs
  have hZeroPref :
      turnkeyTotalMicroUsd triangleCoverFeederFees (combineCostList (TurnkeyCostVal.zero :: ts)) =
      turnkeyTotalMicroUsd triangleCoverFeederFees (combineCostList ts) := by
    change (0 + (combineCostList ts).unitMicroUsd) +
      skuFeederFee triangleCoverFeederFees (skuMaskUnion [] (combineCostList ts).activeSkus) = _
    rw [Nat.zero_add]; rfl
  rw [← hZeroPref]; exact hBound


/-! ## Part 3 (TKP-SCAL36): Buckingham-Π Multi-Dimensional Scaling Groupoid & `O(1)` Design Transport -/

/-- Three-parameter positive Buckingham-Π electromagnetic scaling morphism `(kZ, kW, kV) ∈ F_{>0}³`
    scaling impedance by `kZ`, angular frequency by `kW`, and voltage amplitude by `kV`. -/
structure BuckinghamScale (F : Type u) [OrderedField F] where
  kZ  : F
  kW  : F
  kV  : F
  hkZ : (0 : F) < kZ
  hkW : (0 : F) < kW
  hkV : (0 : F) < kV

/-- Identity scaling `(1, 1, 1)`. -/
def BuckinghamScale.id {F : Type u} [OrderedField F] : BuckinghamScale F where
  kZ  := 1
  kW  := 1
  kV  := 1
  hkZ := OrderedField.zero_lt_one
  hkW := OrderedField.zero_lt_one
  hkV := OrderedField.zero_lt_one

/-- Componentwise multiplicative composition of two Buckingham-Π scalings. -/
def BuckinghamScale.comp {F : Type u} [OrderedField F]
    (s2 s1 : BuckinghamScale F) : BuckinghamScale F where
  kZ  := s2.kZ * s1.kZ
  kW  := s2.kW * s1.kW
  kV  := s2.kV * s1.kV
  hkZ := OrderedField.mul_pos s2.hkZ s1.hkZ
  hkW := OrderedField.mul_pos s2.hkW s1.hkW
  hkV := OrderedField.mul_pos s2.hkV s1.hkV

/-- Constructive multiplicative inverse `(kZ⁻¹, kW⁻¹, kV⁻¹)` making Buckingham-Π scaling a groupoid. -/
def BuckinghamScale.inv {F : Type u} [OrderedField F]
    (s : BuckinghamScale F) : BuckinghamScale F where
  kZ  := AxiomaticCircuits.inv s.kZ
  kW  := AxiomaticCircuits.inv s.kW
  kV  := AxiomaticCircuits.inv s.kV
  hkZ := inv_pos s.hkZ
  hkW := inv_pos s.hkW
  hkV := inv_pos s.hkV

/-- **Genuinely Non-Thin Buckingham-Π Scaling Groupoid (`BuckinghamPiGroupoidUCat F`)**:
    Delooping groupoid of `(F_{>0}³, ·)` over arbitrary `[OrderedField F]` (`0` axioms,
    `0` thin `equiv`, every morphism constructively invertible as a `UIso`). -/
def BuckinghamPiGroupoidUCat (F : Type u) [OrderedField F] : UCategory.{0, u} Unit where
  Hom         := fun _ _ => BuckinghamScale F
  equiv       := fun s1 s2 => s1.kZ = s2.kZ ∧ s1.kW = s2.kW ∧ s1.kV = s2.kV
  id          := fun _ => BuckinghamScale.id
  comp        := fun s1 s2 => BuckinghamScale.comp s2 s1
  equiv_refl  := fun _ => ⟨rfl, rfl, rfl⟩
  equiv_symm  := fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3.symm⟩
  equiv_trans := fun ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩ => ⟨h1.trans k1, h2.trans k2, h3.trans k3⟩
  comp_congr  := fun ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩ =>
    ⟨by dsimp only [BuckinghamScale.comp]; rw [h1, k1],
     by dsimp only [BuckinghamScale.comp]; rw [h2, k2],
     by dsimp only [BuckinghamScale.comp]; rw [h3, k3]⟩
  id_comp     := fun s => ⟨mul_one s.kZ, mul_one s.kW, mul_one s.kV⟩
  comp_id     := fun s => ⟨one_mul s.kZ, one_mul s.kW, one_mul s.kV⟩
  assoc       := fun s1 s2 s3 =>
    ⟨(mul_assoc s3.kZ s2.kZ s1.kZ).symm,
     (mul_assoc s3.kW s2.kW s1.kW).symm,
     (mul_assoc s3.kV s2.kV s1.kV).symm⟩

/-- Every morphism in `BuckinghamPiGroupoidUCat F` is a constructive isomorphism `UIso` (`0` axioms). -/
def buckinghamScaleUIso {F : Type u} [OrderedField F] (s : BuckinghamScale F) :
    UIso (BuckinghamPiGroupoidUCat F) () () where
  hom        := s
  inv        := s.inv
  hom_inv_id := ⟨inv_mul_cancel (ne_of_gt s.hkZ), inv_mul_cancel (ne_of_gt s.hkW), inv_mul_cancel (ne_of_gt s.hkV)⟩
  inv_hom_id := ⟨mul_inv_cancel (ne_of_gt s.hkZ), mul_inv_cancel (ne_of_gt s.hkW), mul_inv_cancel (ne_of_gt s.hkV)⟩

/-- Constructive non-thinness of `BuckinghamPiGroupoidUCat F`: unity scaling `(1, 1, 1)` vs.
    `2×` impedance scaling `(2, 1, 1)` (`0` axioms). -/
theorem buckinghamPiGroupoidUCat_non_thin {F : Type u} [OrderedField F] :
    ∃ (s1 s2 : (BuckinghamPiGroupoidUCat F).Hom () ()),
      ¬ ((BuckinghamPiGroupoidUCat F).homSetoid () ()).equiv s1 s2 := by
  refine ⟨BuckinghamScale.id,
          ⟨2, 1, 1, two_pos, OrderedField.zero_lt_one, OrderedField.zero_lt_one⟩,
          fun ⟨hZ, _, _⟩ => ?_⟩
  change (1 : F) = (1 : F) + 1 at hZ
  have h01 : (0 : F) = 1 :=
    add_left_cancel (a := (1 : F)) (b := 0) (c := 1) (by rw [add_zero]; exact hZ)
  have h1lt1 : (1 : F) < 1 := by
    have h01' : OrderedField.zero (F := F) < OrderedField.one := OrderedField.zero_lt_one
    change (0 : F) < 1 at h01'
    rw [h01] at h01'
    exact h01'
  exact OrderedField.lt_irrefl (1 : F) h1lt1

/-- Positive physical RLC stage operating parameters `(R, L, C, ω, V)` over `[OrderedField F]`. -/
structure RlcStageParams (F : Type u) [OrderedField F] where
  R     : F
  L     : F
  C     : F
  omega : F
  V     : F
  hR    : (0 : F) < R
  hL    : (0 : F) < L
  hC    : (0 : F) < C
  hW    : (0 : F) < omega
  hV    : (0 : F) < V

/-- Extensionality for `RlcStageParams F` from equality of the 5 physical fields (`0` axioms). -/
theorem RlcStageParams.ext {F : Type u} [OrderedField F] {p1 p2 : RlcStageParams F}
    (h1 : p1.R = p2.R) (h2 : p1.L = p2.L) (h3 : p1.C = p2.C)
    (h4 : p1.omega = p2.omega) (h5 : p1.V = p2.V) : p1 = p2 := by
  cases p1; cases p2; dsimp only at h1 h2 h3 h4 h5
  cases h1; cases h2; cases h3; cases h4; cases h5; rfl

/-- Buckingham-Π groupoid action on `RlcStageParams F`:
    `(R, L, C, ω, V) ↦ (kZ * R, (kZ / kW) * L, C / (kZ * kW), kW * ω, kV * V)`. -/
def scaleRlcStage {F : Type u} [OrderedField F]
    (s : BuckinghamScale F) (p : RlcStageParams F) : RlcStageParams F where
  R     := s.kZ * p.R
  L     := (s.kZ / s.kW) * p.L
  C     := p.C / (s.kZ * s.kW)
  omega := s.kW * p.omega
  V     := s.kV * p.V
  hR    := OrderedField.mul_pos s.hkZ p.hR
  hL    := OrderedField.mul_pos (div_pos s.hkZ s.hkW) p.hL
  hC    := div_pos p.hC (OrderedField.mul_pos s.hkZ s.hkW)
  hW    := OrderedField.mul_pos s.hkW p.hW
  hV    := OrderedField.mul_pos s.hkV p.hV

/-- Dimensionless resonance parameter `Π₁ = ω² L C`. -/
def rlcResonancePi {F : Type u} [OrderedField F] (p : RlcStageParams F) : F :=
  sq p.omega * p.L * p.C

/-- Dimensionless damping parameter `Π₂ = R² C / L = 4 ζ² = 1 / Q²`. -/
def rlcDampingPi {F : Type u} [OrderedField F] (p : RlcStageParams F) : F :=
  (sq p.R * p.C) / p.L

/-- Series RLC critical/over-damping predicate `R² C ≥ 4 L` (`ζ ≥ 1`). -/
def IsCriticallyDampedRlc {F : Type u} [OrderedField F] (p : RlcStageParams F) : Prop :=
  (4 : F) * p.L ≤ sq p.R * p.C

/-- Complex series RLC impedance `Z(jω) = R + j (ω L - 1 / (ω C)) ∈ ComplexExt F`. -/
def rlcSeriesImpedance {F : Type u} [OrderedField F] (p : RlcStageParams F) : ComplexExt F :=
  ⟨p.R, p.omega * p.L - 1 / (p.omega * p.C)⟩

/-- Dimensionless normalized complex impedance `Z(jω) / R = 1 + j (ω L - 1 / (ω C)) / R`. -/
def rlcNormalizedImpedance {F : Type u} [OrderedField F] (p : RlcStageParams F) : ComplexExt F :=
  ⟨1, (p.omega * p.L - 1 / (p.omega * p.C)) / p.R⟩

/-- Resistive reference power `P_R = V² / R` and capacitive doubled stored energy `2 E_C = C V²`. -/
def rlcRefPower {F : Type u} [OrderedField F] (p : RlcStageParams F) : F := sq p.V / p.R
def rlcTwiceCapEnergy {F : Type u} [OrderedField F] (p : RlcStageParams F) : F := p.C * sq p.V

/-- Dimensionless stored-energy-to-dissipation-per-radian ratio `Π₃ = ω (2 E_C) / P_R = ω R C`. -/
def rlcEnergyDissipationPi {F : Type u} [OrderedField F] (p : RlcStageParams F) : F :=
  (p.omega * rlcTwiceCapEnergy p) / rlcRefPower p

/-- **Theorem TKP-SCAL36A (`buckingham_pi_rlc_transport_invariance`)**:
    Exact Buckingham-Π groupoid action & dimensionless design-transport invariance over ANY
    `[OrderedField F]` (`0` axioms):
    1. **Functorial Groupoid Action**: `scaleRlcStage (comp s2 s1) p = scaleRlcStage s2 (scaleRlcStage s1 p)`,
       `scaleRlcStage id p = p`, and exact invertibility `scaleRlcStage s.inv (scaleRlcStage s p) = p`.
    2. **Exact Dimensionless Resonance Invariance**: `rlcResonancePi (scaleRlcStage s p) = rlcResonancePi p`.
    3. **Exact Dimensionless Damping Invariance**: `rlcDampingPi (scaleRlcStage s p) = rlcDampingPi p`.
    4. **Critical-Damping Equivalence**: `IsCriticallyDampedRlc (scaleRlcStage s p) ↔ IsCriticallyDampedRlc p`.
    5. **Exact Complex Impedance Covariant Scaling & Normalized Impedance Invariance**:
       `rlcSeriesImpedance (scaleRlcStage s p) = ComplexExt.smul s.kZ (rlcSeriesImpedance p)` and
       `rlcNormalizedImpedance (scaleRlcStage s p) = rlcNormalizedImpedance p`.
    6. **Exact Power / Stored-Energy Scaling & Energy-Dissipation Ratio Invariance**:
       `rlcRefPower (scaleRlcStage s p) = (sq s.kV / s.kZ) * rlcRefPower p`,
       `rlcTwiceCapEnergy (scaleRlcStage s p) = (sq s.kV / (s.kZ * s.kW)) * rlcTwiceCapEnergy p`, and
       `rlcEnergyDissipationPi (scaleRlcStage s p) = rlcEnergyDissipationPi p`! -/
theorem buckingham_pi_rlc_transport_invariance {F : Type u} [OrderedField F]
    (s s2 : BuckinghamScale F) (p : RlcStageParams F) :
    (scaleRlcStage (BuckinghamScale.comp s2 s) p = scaleRlcStage s2 (scaleRlcStage s p) ∧
     scaleRlcStage BuckinghamScale.id p = p ∧
     scaleRlcStage s.inv (scaleRlcStage s p) = p) ∧
    (rlcResonancePi (scaleRlcStage s p) = rlcResonancePi p) ∧
    (rlcDampingPi (scaleRlcStage s p) = rlcDampingPi p) ∧
    (IsCriticallyDampedRlc (scaleRlcStage s p) ↔ IsCriticallyDampedRlc p) ∧
    (rlcSeriesImpedance (scaleRlcStage s p) = ComplexExt.smul s.kZ (rlcSeriesImpedance p) ∧
     rlcNormalizedImpedance (scaleRlcStage s p) = rlcNormalizedImpedance p) ∧
    (rlcRefPower (scaleRlcStage s p) = (sq s.kV / s.kZ) * rlcRefPower p ∧
     rlcTwiceCapEnergy (scaleRlcStage s p) = (sq s.kV / (s.kZ * s.kW)) * rlcTwiceCapEnergy p ∧
     rlcEnergyDissipationPi (scaleRlcStage s p) = rlcEnergyDissipationPi p) := by
  have hkZ : s.kZ ≠ 0 := ne_of_gt s.hkZ
  have hkW : s.kW ≠ 0 := ne_of_gt s.hkW
  have hkV : s.kV ≠ 0 := ne_of_gt s.hkV
  have hRne : p.R ≠ 0 := ne_of_gt p.hR
  have hLne : p.L ≠ 0 := ne_of_gt p.hL
  have hCne : p.C ≠ 0 := ne_of_gt p.hC
  have hWne : p.omega ≠ 0 := ne_of_gt p.hW
  have hInvOne : AxiomaticCircuits.inv (1 : F) = 1 := by
    have h := mul_inv_cancel (a := (1 : F)) (ne_of_gt OrderedField.zero_lt_one)
    rw [one_mul] at h; exact h
  have hInvMul : ∀ {a b : F}, a ≠ 0 → b ≠ 0 →
      AxiomaticCircuits.inv (a * b) = AxiomaticCircuits.inv a * AxiomaticCircuits.inv b :=
    fun ha hb => NonOrderedField.inv_mul_distrib ha hb
  have hInvInv : ∀ {a : F}, a ≠ 0 → AxiomaticCircuits.inv (AxiomaticCircuits.inv a) = a :=
    fun ha => NonOrderedField.inv_inv ha
  have hFuncCompAll : ∀ a b : BuckinghamScale F,
      scaleRlcStage (BuckinghamScale.comp a b) p = scaleRlcStage a (scaleRlcStage b p) := by
    intro a b
    have haZ : a.kZ ≠ 0 := ne_of_gt a.hkZ
    have haW : a.kW ≠ 0 := ne_of_gt a.hkW
    have hbZ : b.kZ ≠ 0 := ne_of_gt b.hkZ
    have hbW : b.kW ≠ 0 := ne_of_gt b.hkW
    apply RlcStageParams.ext
    · dsimp only [scaleRlcStage, BuckinghamScale.comp]; rw [mul_assoc]
    · dsimp only [scaleRlcStage, BuckinghamScale.comp]
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
          hInvMul haW hbW,
          mul_mul_mul_comm a.kZ b.kZ (AxiomaticCircuits.inv a.kW) (AxiomaticCircuits.inv b.kW),
          mul_assoc]
    · dsimp only [scaleRlcStage, BuckinghamScale.comp]
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
          mul_mul_mul_comm a.kZ b.kZ a.kW b.kW,
          hInvMul (mul_ne_zero haZ haW) (mul_ne_zero hbZ hbW),
          mul_comm (AxiomaticCircuits.inv (a.kZ * a.kW)), ← mul_assoc]
    · dsimp only [scaleRlcStage, BuckinghamScale.comp]; rw [mul_assoc]
    · dsimp only [scaleRlcStage, BuckinghamScale.comp]; rw [mul_assoc]
  have hFuncComp := hFuncCompAll s2 s
  have hFuncId : scaleRlcStage BuckinghamScale.id p = p := by
    apply RlcStageParams.ext
    · exact one_mul p.R
    · dsimp only [scaleRlcStage, BuckinghamScale.id]
      rw [div_eq_mul_inv, hInvOne, mul_one, one_mul]
    · dsimp only [scaleRlcStage, BuckinghamScale.id]
      rw [div_eq_mul_inv, mul_one, hInvOne, mul_one]
    · exact one_mul p.omega
    · exact one_mul p.V
  have hFuncInv : scaleRlcStage s.inv (scaleRlcStage s p) = p := by
    rw [← hFuncCompAll s.inv s]
    have hScaleExt : ∀ {a b : BuckinghamScale F}, a.kZ = b.kZ → a.kW = b.kW → a.kV = b.kV → a = b := by
      intro a b h1 h2 h3; cases a; cases b; dsimp only at h1 h2 h3; cases h1; cases h2; cases h3; rfl
    have hCompId : BuckinghamScale.comp s.inv s = BuckinghamScale.id :=
      hScaleExt (inv_mul_cancel hkZ) (inv_mul_cancel hkW) (inv_mul_cancel hkV)
    rw [hCompId]; exact hFuncId
  have hRes : rlcResonancePi (scaleRlcStage s p) = rlcResonancePi p := by
    unfold rlcResonancePi scaleRlcStage sq; dsimp only
    rw [div_eq_mul_inv s.kZ s.kW, div_eq_mul_inv p.C (s.kZ * s.kW), hInvMul hkZ hkW]
    calc (s.kW * p.omega) * (s.kW * p.omega) * ((s.kZ * AxiomaticCircuits.inv s.kW) * p.L) *
          (p.C * (AxiomaticCircuits.inv s.kZ * AxiomaticCircuits.inv s.kW))
      _ = ((s.kW * s.kW) * (p.omega * p.omega)) * ((s.kZ * AxiomaticCircuits.inv s.kW) * p.L) *
          (p.C * (AxiomaticCircuits.inv s.kZ * AxiomaticCircuits.inv s.kW)) := by
          rw [mul_mul_mul_comm s.kW p.omega s.kW p.omega]
      _ = ((s.kW * s.kW) * (s.kZ * AxiomaticCircuits.inv s.kW)) * ((p.omega * p.omega) * p.L) *
          ((AxiomaticCircuits.inv s.kZ * AxiomaticCircuits.inv s.kW) * p.C) := by
          rw [mul_mul_mul_comm (s.kW * s.kW) (p.omega * p.omega) (s.kZ * AxiomaticCircuits.inv s.kW) p.L,
              mul_comm p.C (AxiomaticCircuits.inv s.kZ * AxiomaticCircuits.inv s.kW)]
      _ = (((s.kW * s.kW) * (s.kZ * AxiomaticCircuits.inv s.kW)) *
           (AxiomaticCircuits.inv s.kZ * AxiomaticCircuits.inv s.kW)) *
          ((p.omega * p.omega) * p.L * p.C) := by
          rw [mul_mul_mul_comm _ ((p.omega * p.omega) * p.L) (AxiomaticCircuits.inv s.kZ * AxiomaticCircuits.inv s.kW) p.C]
      _ = 1 * ((p.omega * p.omega) * p.L * p.C) := by
          have hCancel :
              ((s.kW * s.kW) * (s.kZ * AxiomaticCircuits.inv s.kW)) *
                (AxiomaticCircuits.inv s.kZ * AxiomaticCircuits.inv s.kW) = 1 := by
            calc ((s.kW * s.kW) * (s.kZ * AxiomaticCircuits.inv s.kW)) *
                  (AxiomaticCircuits.inv s.kZ * AxiomaticCircuits.inv s.kW)
              _ = ((s.kW * s.kW) * (AxiomaticCircuits.inv s.kW * AxiomaticCircuits.inv s.kW)) *
                  (s.kZ * AxiomaticCircuits.inv s.kZ) := by
                  rw [mul_comm s.kZ (AxiomaticCircuits.inv s.kW),
                      ← mul_assoc (s.kW * s.kW) (AxiomaticCircuits.inv s.kW) s.kZ,
                      mul_comm (AxiomaticCircuits.inv s.kZ) (AxiomaticCircuits.inv s.kW),
                      mul_mul_mul_comm ((s.kW * s.kW) * AxiomaticCircuits.inv s.kW) s.kZ
                        (AxiomaticCircuits.inv s.kW) (AxiomaticCircuits.inv s.kZ),
                      mul_assoc (s.kW * s.kW) (AxiomaticCircuits.inv s.kW) (AxiomaticCircuits.inv s.kW)]
              _ = 1 * 1 := by
                  rw [mul_inv_cancel hkZ,
                      mul_mul_mul_comm s.kW s.kW (AxiomaticCircuits.inv s.kW) (AxiomaticCircuits.inv s.kW),
                      mul_inv_cancel hkW, mul_one]
              _ = 1 := mul_one 1
          rw [hCancel]
      _ = p.omega * p.omega * p.L * p.C := one_mul _
  have hNumDamp : sq (scaleRlcStage s p).R * (scaleRlcStage s p).C = (s.kZ / s.kW) * (sq p.R * p.C) := by
    unfold scaleRlcStage sq; dsimp only
    rw [div_eq_mul_inv p.C (s.kZ * s.kW), div_eq_mul_inv s.kZ s.kW,
        hInvMul hkZ hkW,
        mul_mul_mul_comm s.kZ p.R s.kZ p.R,
        mul_comm p.C (AxiomaticCircuits.inv s.kZ * AxiomaticCircuits.inv s.kW),
        mul_mul_mul_comm (s.kZ * s.kZ) (p.R * p.R) (AxiomaticCircuits.inv s.kZ * AxiomaticCircuits.inv s.kW) p.C,
        mul_mul_mul_comm s.kZ s.kZ (AxiomaticCircuits.inv s.kZ) (AxiomaticCircuits.inv s.kW),
        mul_inv_cancel hkZ, one_mul]
  have hDamp : rlcDampingPi (scaleRlcStage s p) = rlcDampingPi p := by
    unfold rlcDampingPi
    rw [hNumDamp]
    dsimp only [scaleRlcStage]
    have hZWNz : s.kZ / s.kW ≠ 0 := ne_of_gt (div_pos s.hkZ s.hkW)
    rw [div_eq_mul_inv, div_eq_mul_inv (sq p.R * p.C) p.L,
        hInvMul hZWNz hLne,
        mul_mul_mul_comm (s.kZ / s.kW) (sq p.R * p.C) (AxiomaticCircuits.inv (s.kZ / s.kW)) (AxiomaticCircuits.inv p.L),
        mul_inv_cancel hZWNz, one_mul]
  have hCrit : IsCriticallyDampedRlc (scaleRlcStage s p) ↔ IsCriticallyDampedRlc p := by
    unfold IsCriticallyDampedRlc
    rw [hNumDamp]
    dsimp only [scaleRlcStage]
    have hScalePos : (0 : F) < s.kZ / s.kW := div_pos s.hkZ s.hkW
    have hScaleNe : s.kZ / s.kW ≠ 0 := ne_of_gt hScalePos
    have h4L : (4 : F) * ((s.kZ / s.kW) * p.L) = (s.kZ / s.kW) * ((4 : F) * p.L) := by
      rw [← mul_assoc 4 (s.kZ / s.kW) p.L, mul_comm 4 (s.kZ / s.kW), mul_assoc (s.kZ / s.kW) 4 p.L]
    rw [h4L]
    constructor
    · intro h
      have hMul := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos hScalePos))
      rw [← mul_assoc (AxiomaticCircuits.inv (s.kZ / s.kW)) (s.kZ / s.kW) ((4 : F) * p.L),
          ← mul_assoc (AxiomaticCircuits.inv (s.kZ / s.kW)) (s.kZ / s.kW) (sq p.R * p.C),
          inv_mul_cancel hScaleNe, one_mul, one_mul] at hMul
      exact hMul
    · intro h
      exact _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left h (le_of_lt hScalePos)
  have hZCov : rlcSeriesImpedance (scaleRlcStage s p) = ComplexExt.smul s.kZ (rlcSeriesImpedance p) := by
    apply ComplexExt.ext
    · rfl
    · dsimp only [rlcSeriesImpedance, scaleRlcStage, ComplexExt.smul]
      have hWL : (s.kW * p.omega) * ((s.kZ / s.kW) * p.L) = s.kZ * (p.omega * p.L) := by
        rw [div_eq_mul_inv, mul_mul_mul_comm s.kW p.omega (s.kZ * AxiomaticCircuits.inv s.kW) p.L,
            mul_comm s.kZ (AxiomaticCircuits.inv s.kW), ← mul_assoc s.kW (AxiomaticCircuits.inv s.kW) s.kZ,
            mul_inv_cancel hkW, one_mul]
      have hWC : 1 / ((s.kW * p.omega) * (p.C / (s.kZ * s.kW))) = s.kZ * (1 / (p.omega * p.C)) := by
        have hDen : (s.kW * p.omega) * (p.C / (s.kZ * s.kW)) = (p.omega * p.C) * AxiomaticCircuits.inv s.kZ := by
          rw [div_eq_mul_inv p.C (s.kZ * s.kW), hInvMul hkZ hkW,
              mul_comm p.C (AxiomaticCircuits.inv s.kZ * AxiomaticCircuits.inv s.kW),
              mul_mul_mul_comm s.kW p.omega (AxiomaticCircuits.inv s.kZ * AxiomaticCircuits.inv s.kW) p.C,
              mul_comm (AxiomaticCircuits.inv s.kZ) (AxiomaticCircuits.inv s.kW),
              ← mul_assoc s.kW (AxiomaticCircuits.inv s.kW) (AxiomaticCircuits.inv s.kZ),
              mul_inv_cancel hkW, one_mul, mul_comm (AxiomaticCircuits.inv s.kZ) (p.omega * p.C)]
        rw [hDen, div_eq_mul_inv, div_eq_mul_inv, one_mul, one_mul,
            hInvMul (mul_ne_zero hWne hCne) (ne_of_gt (inv_pos s.hkZ)),
            hInvInv hkZ, mul_comm (AxiomaticCircuits.inv (p.omega * p.C)) s.kZ]
      rw [hWL, hWC, ← mul_sub]
  have hZNorm : rlcNormalizedImpedance (scaleRlcStage s p) = rlcNormalizedImpedance p := by
    apply ComplexExt.ext
    · rfl
    · have hIm : (rlcSeriesImpedance (scaleRlcStage s p)).im = s.kZ * (rlcSeriesImpedance p).im :=
        congrArg ComplexExt.im hZCov
      dsimp only [rlcNormalizedImpedance]
      change (rlcSeriesImpedance (scaleRlcStage s p)).im / (s.kZ * p.R) = (rlcSeriesImpedance p).im / p.R
      rw [hIm, div_eq_mul_inv, div_eq_mul_inv, hInvMul hkZ hRne,
          mul_mul_mul_comm s.kZ (rlcSeriesImpedance p).im (AxiomaticCircuits.inv s.kZ) (AxiomaticCircuits.inv p.R),
          mul_inv_cancel hkZ, one_mul]
  have hPowScale : rlcRefPower (scaleRlcStage s p) = (sq s.kV / s.kZ) * rlcRefPower p := by
    unfold rlcRefPower scaleRlcStage sq; dsimp only
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
        hInvMul hkZ hRne,
        mul_mul_mul_comm s.kV p.V s.kV p.V,
        mul_mul_mul_comm (s.kV * s.kV) (p.V * p.V) (AxiomaticCircuits.inv s.kZ) (AxiomaticCircuits.inv p.R)]
  have hCapScale : rlcTwiceCapEnergy (scaleRlcStage s p) =
      (sq s.kV / (s.kZ * s.kW)) * rlcTwiceCapEnergy p := by
    unfold rlcTwiceCapEnergy scaleRlcStage sq; dsimp only
    rw [div_eq_mul_inv p.C (s.kZ * s.kW), div_eq_mul_inv (s.kV * s.kV) (s.kZ * s.kW),
        mul_mul_mul_comm s.kV p.V s.kV p.V,
        mul_mul_mul_comm p.C (AxiomaticCircuits.inv (s.kZ * s.kW)) (s.kV * s.kV) (p.V * p.V),
        mul_comm p.C (s.kV * s.kV),
        mul_mul_mul_comm (s.kV * s.kV) p.C (AxiomaticCircuits.inv (s.kZ * s.kW)) (p.V * p.V)]
  have hEnergyPi : rlcEnergyDissipationPi (scaleRlcStage s p) = rlcEnergyDissipationPi p := by
    unfold rlcEnergyDissipationPi
    have hSimp : ∀ q : RlcStageParams F,
        (q.omega * rlcTwiceCapEnergy q) / rlcRefPower q = q.omega * q.R * q.C := by
      intro q
      unfold rlcTwiceCapEnergy rlcRefPower
      have hSqVNe : sq q.V ≠ 0 := ne_of_gt (sq_pos_of_ne_zero (ne_of_gt q.hV))
      have hQRNe : q.R ≠ 0 := ne_of_gt q.hR
      rw [div_eq_mul_inv (sq q.V) q.R, div_eq_mul_inv,
          hInvMul hSqVNe (ne_of_gt (inv_pos q.hR)),
          hInvInv hQRNe,
          ← mul_assoc q.omega q.C (sq q.V),
          mul_assoc (q.omega * q.C) (sq q.V) (AxiomaticCircuits.inv (sq q.V) * q.R),
          ← mul_assoc (sq q.V) (AxiomaticCircuits.inv (sq q.V)) q.R,
          mul_inv_cancel hSqVNe, one_mul,
          mul_assoc q.omega q.C q.R, mul_comm q.C q.R, ← mul_assoc q.omega q.R q.C]
    rw [hSimp (scaleRlcStage s p), hSimp p]
    dsimp only [scaleRlcStage]
    rw [div_eq_mul_inv p.C (s.kZ * s.kW),
        mul_mul_mul_comm s.kW p.omega s.kZ p.R,
        mul_comm p.C (AxiomaticCircuits.inv (s.kZ * s.kW)),
        mul_mul_mul_comm (s.kW * s.kZ) (p.omega * p.R) (AxiomaticCircuits.inv (s.kZ * s.kW)) p.C,
        mul_comm s.kW s.kZ, mul_inv_cancel (mul_ne_zero hkZ hkW), one_mul]
  exact ⟨⟨hFuncComp, hFuncId, hFuncInv⟩, hRes, hDamp, hCrit, ⟨hZCov, hZNorm⟩,
         ⟨hPowScale, hCapScale, hEnergyPi⟩⟩

/-- **Theorem TKP-SCAL36B (`buckingham_pi_1kHz_to_10MHz_transport_exact`)**:
    Concrete `O(1)` Buckingham-Π transport from a verified `(1 kHz, 5 V, 1 kΩ)` RLC prototype to a
    `(10 MHz, 48 V, 50 Ω)` RF/power operating point (`kW = 10000`, `kV = 48 / 5`, `kZ = 50 / 1000`)
    over ANY `[OrderedField F]` (`0` axioms): zero re-proof required! -/
theorem buckingham_pi_1kHz_to_10MHz_transport_exact {F : Type u} [OrderedField F]
    (p : RlcStageParams F) (hCrit : IsCriticallyDampedRlc p) :
    let cast := fun n : Nat => _root_.AxiomaticCircuits.smc_natCastField (F := F) n
    ∃ s : BuckinghamScale F,
      s.kZ = cast 50 / cast 1000 ∧
      s.kW = cast 10000 ∧
      s.kV = cast 48 / cast 5 ∧
      rlcResonancePi (scaleRlcStage s p) = rlcResonancePi p ∧
      rlcDampingPi (scaleRlcStage s p) = rlcDampingPi p ∧
      IsCriticallyDampedRlc (scaleRlcStage s p) ∧
      rlcNormalizedImpedance (scaleRlcStage s p) = rlcNormalizedImpedance p := by
  intro cast
  have hCastSuccPos : ∀ n : Nat, (0 : F) < cast (n + 1) := by
    intro n; induction n with
    | zero =>
      change (0 : F) < (0 : F) + 1
      rw [zero_add]
      exact OrderedField.zero_lt_one
    | succ m ih =>
      change (0 : F) < cast (m + 1) + 1
      exact add_pos ih OrderedField.zero_lt_one
  let s : BuckinghamScale F :=
    { kZ  := cast 50 / cast 1000
      kW  := cast 10000
      kV  := cast 48 / cast 5
      hkZ := div_pos (hCastSuccPos 49) (hCastSuccPos 999)
      hkW := hCastSuccPos 9999
      hkV := div_pos (hCastSuccPos 47) (hCastSuccPos 4) }
  have hT := buckingham_pi_rlc_transport_invariance s s p
  exact ⟨s, rfl, rfl, rfl, hT.2.1, hT.2.2.1, hT.2.2.2.1.2 hCrit, hT.2.2.2.2.1.2⟩

end TurnkeyPcba

end AxiomaticCircuits
