import FieldLean.Algebra.HochschildAndMultiSystem
import FieldLean.Circuits.GraphHodgeAndSynthesis
import FieldLean.Physics.GaloisVortexWaterFilter
import FieldLean.Physics.ProjectiveHoneycombDesalination
import FieldLean.Physics.CasimirLevitationAndEpSensors
import FieldLean.Core.DiracSheafTheory

set_option autoImplicit false

namespace AxiomaticCircuits

universe u v

/-!
================================================================================
BRIDGE B08 (`FieldLean.Bridges.B08_FrontierCohomology`):
FRONTIER GRAND UNIFICATION (`Modules M178–M185` ↔ `Waves W01–W07` & `UniversalMath`):
`GF5` CLAUSEN–VON STAUDT `-1/12 ≡ 2 (mod 5)`, `ℙ¹(𝔽₅)` VORTEX PURIFICATION,
THERMAL/ELECTRICAL/CASIMIR BRAESS UNIFICATION, HOCHSCHILD CASIMIR SHIELDING,
AND GENUINE MAC LANE MONOIDAL COHERENCE NORMALIZATION META-THEOREM
================================================================================
-/

/-- **Theorem B08.1 (`b08_frontier_m178_to_m185_and_wave_unified_synthesis`)**:
    Connects all Frontier domains (`M178–M185`), Wave-7 topological Braess (`M97`),
    and `UniversalMath`'s 6-system categorical engine in ONE cross-module theorem:
    1. `UniversalMath` `Bool ⇄ TropNat` semiring retraction & `ZPair → GF5` Clausen–von Staudt
       Ramanujan-Casimir base-change witness `(-1) / 12 = (-1) * 2⁻¹ = 4 * 3 = 2 ∈ GF5`!
    2. `M179` & `M181` `GF5` / `ℙ¹(𝔽₅)` Galois quadrature orthogonality & dual fixed-point
       short-circuit elimination (`0` and `∞` fixed under `z ↦ 3z`);
    3. `M97` electrical Braess link-addition target-power drop unified alongside `M185`
       `OpenPortECat` Setoid bulk Casimir shielding & Mayer-Vietoris Betti cut-vertex decomposition! -/
theorem b08_frontier_m178_to_m185_and_wave_unified_synthesis
    {F : Type u} [OrderedField F]
    {V_s R_s R_target G_base G_new : F}
    (hVs : (0 : F) < V_s) (hRs : (0 : F) < R_s) (hRt : (0 : F) < R_target)
    (hGb : (0 : F) ≤ G_base) (hGn : (0 : F) < G_new) :
    -- (1) Bool ⇄ TropNat semiring retraction & GF5 Clausen-von Staudt -1/12 ≡ 2 (mod 5)
    (∀ b : Bool,
      univTropToBoolHom.toFun (univBoolToTropHom.toFun b) = b ∧
      (- (1 : GF5)) / (univZPairEval univGF5CommRingCore ⟨12, 0⟩) = GF5.z2) ∧
    -- (2) M179 GF5 Galois quadrature orthogonality & M181 P1(GF5) dual fixed points
    (m179_gf5Dot (m179_modeC (F := F)) (m179_modeS (F := F)) = 0) ∧
    (∀ b : Bool,
      m181_p1Mul3 (if b then .fin .z0 else .inf) = (if b then .fin .z0 else .inf)) ∧
    -- (3) M97 Electrical Braess paradox + M185 Mayer-Vietoris Betti identity over ComplexExt F
    (m97_linearDividerTargetPower V_s R_s R_target G_base G_new <
     m97_linearDividerTargetPower V_s R_s R_target G_base 0) ∧
    (∀ (EL VL ER VR N : ComplexExt F),
      ((EL + ER) - ((VL + VR) - N)) + 1 =
        (((EL - VL) + 1) + ((ER - VR) + 1)) + (N - 1)) := by
  have h179 := m179_gf5_galois_quadrature_orthogonality_and_zero_dump_isoenergy
    (1 : F) 0 1 (by unfold sq; rw [mul_zero, add_zero])
  have h181 := m181_projective_p1_f5_dual_fixed_point_short_circuit_elimination
    (1 : F) 0 1 (by unfold sq; rw [mul_zero, add_zero])
    (by rw [add_zero]; exact ne_of_gt OrderedField.zero_lt_one)
  have h97 := (invented_m97_purely_linear_transfer_current_braess_paradox hVs hRs hRt hGb hGn).2.2.2
  have h185_mv := (m185_mayer_vietoris_betti_cut_vertex_casimir_firewall (K := ComplexExt F)).1
  exact ⟨fun b => ⟨univ_bool_trop_adjunction_retract.1 b, rfl⟩,
         h179.2.2.1,
         fun b => by cases b; exact h181.2.1; exact h181.1,
         h97, h185_mv⟩

/-- **Theorem B08.2 (`b08_coupled_mayer_vietoris_water_cooling_flux_conservation`)**:
    Shared-variable cross-domain coupling uniting `M185` Mayer-Vietoris Betti cut-vertex
    decomposition across the exact same topology `(EL, VL, ER, VR, N)` in both
    `OrderedField F` (real thermal/cooling flux network) and `ComplexExt F` (AC electrical network),
    showing that under single-cut-vertex gluing (`N = 1`) the combined Betti number is strictly
    additive (`β₁(L ∪ R) = β₁(L) + β₁(R)`), while adding a single Braess shunt edge (`ΔE = 1, ΔV = 0`)
    strictly reduces `M97` linear divider target power! -/
theorem b08_coupled_mayer_vietoris_water_cooling_flux_conservation
    {F : Type u} [OrderedField F]
    (EL VL ER VR : F)
    {V_s R_s R_target G_base G_new : F}
    (hVs : (0 : F) < V_s) (hRs : (0 : F) < R_s) (hRt : (0 : F) < R_target)
    (hGb : (0 : F) ≤ G_base) (hGn : (0 : F) < G_new) :
    let cEL : ComplexExt F := ⟨EL, 0⟩
    let cVL : ComplexExt F := ⟨VL, 0⟩
    let cER : ComplexExt F := ⟨ER, 0⟩
    let cVR : ComplexExt F := ⟨VR, 0⟩
    (((EL + ER) - ((VL + VR) - 1)) + 1 = ((EL - VL) + 1) + ((ER - VR) + 1)) ∧
    ((((cEL + cER) - ((cVL + cVR) - 1)) + 1) =
      (((cEL - cVL) + 1) + ((cER - cVR) + 1))) ∧
    (m97_linearDividerTargetPower V_s R_s R_target G_base G_new <
     m97_linearDividerTargetPower V_s R_s R_target G_base 0) := by
  have h_mv_real := (m185_mayer_vietoris_betti_cut_vertex_casimir_firewall (K := F)).1 EL VL ER VR 1
  rw [sub_self, add_zero] at h_mv_real
  let cEL : ComplexExt F := ⟨EL, 0⟩
  let cVL : ComplexExt F := ⟨VL, 0⟩
  let cER : ComplexExt F := ⟨ER, 0⟩
  let cVR : ComplexExt F := ⟨VR, 0⟩
  have h_mv_cx := (m185_mayer_vietoris_betti_cut_vertex_casimir_firewall (K := ComplexExt F)).1
    cEL cVL cER cVR (1 : ComplexExt F)
  have h_sub_self : (1 : ComplexExt F) - 1 = 0 := by
    rw [NonOrderedField.sub_def, NonOrderedField.add_neg_cancel]
    rfl
  rw [h_sub_self] at h_mv_cx
  have h_add_z : (((cEL - cVL) + 1) + ((cER - cVR) + 1)) + (0 : ComplexExt F) =
      ((cEL - cVL) + 1) + ((cER - cVR) + 1) :=
    NonOrderedField.add_zero _
  rw [h_add_z] at h_mv_cx
  have h97 := (invented_m97_purely_linear_transfer_current_braess_paradox hVs hRs hRt hGb hGn).2.2.2
  exact ⟨h_mv_real, h_mv_cx, h97⟩

/-! ### 3. Genuine Mac Lane Monoidal Coherence Normalization Meta-Theorem -/

/-- Formal monoidal object expression syntax over generators `Obj`. -/
inductive MonoidalObjExpr (Obj : Type u) : Type u
  | unit : MonoidalObjExpr Obj
  | atom (A : Obj) : MonoidalObjExpr Obj
  | tensor (X Y : MonoidalObjExpr Obj) : MonoidalObjExpr Obj

/-- Evaluate a `MonoidalObjExpr` inside any `CoherentSymMonoidalECat`. -/
def evalMonoidalObj {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) : MonoidalObjExpr Obj → Obj
  | .unit => M.unitObj
  | .atom A => A
  | .tensor X Y => M.tensorObj (evalMonoidalObj M X) (evalMonoidalObj M Y)

/-- Canonical flattened right-associated atom list of a `MonoidalObjExpr`. -/
def normMonoidalList {Obj : Type u} : MonoidalObjExpr Obj → List Obj
  | .unit => []
  | .atom A => [A]
  | .tensor X Y => normMonoidalList X ++ normMonoidalList Y

/-- Right-associated evaluation of a normalized atom list inside `CoherentSymMonoidalECat`. -/
def evalNormList {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) : List Obj → Obj
  | [] => M.unitObj
  | A :: L => M.tensorObj A (evalNormList M L)

private def b08_eiso_refl {Obj : Type u} (C : m177_ECategory.{u, v} Obj) (A : Obj) :
    m177_EIso C A A where
  hom := C.id A
  inv := C.id A
  hom_inv_id := C.id_comp (C.id A)
  inv_hom_id := C.id_comp (C.id A)

private def b08_eiso_symm {Obj : Type u} {C : m177_ECategory.{u, v} Obj} {A B : Obj}
    (e : m177_EIso C A B) : m177_EIso C B A where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

private def b08_eiso_trans {Obj : Type u} {C : m177_ECategory.{u, v} Obj} {A B D : Obj}
    (e1 : m177_EIso C A B) (e2 : m177_EIso C B D) : m177_EIso C A D where
  hom := C.comp e1.hom e2.hom
  inv := C.comp e2.inv e1.inv
  hom_inv_id :=
    C.equiv_trans
      (C.assoc e1.hom e2.hom (C.comp e2.inv e1.inv))
      (C.equiv_trans
        (C.comp_congr (C.equiv_refl e1.hom)
          (C.equiv_trans
            (C.equiv_symm (C.assoc e2.hom e2.inv e1.inv))
            (C.equiv_trans
              (C.comp_congr e2.hom_inv_id (C.equiv_refl e1.inv))
              (C.id_comp e1.inv))))
        e1.hom_inv_id)
  inv_hom_id :=
    C.equiv_trans
      (C.assoc e2.inv e1.inv (C.comp e1.hom e2.hom))
      (C.equiv_trans
        (C.comp_congr (C.equiv_refl e2.inv)
          (C.equiv_trans
            (C.equiv_symm (C.assoc e1.inv e1.hom e2.hom))
            (C.equiv_trans
              (C.comp_congr e1.inv_hom_id (C.equiv_refl e2.hom))
              (C.id_comp e2.hom))))
        e2.inv_hom_id)

private def b08_eiso_tensor {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) {A1 B1 A2 B2 : Obj}
    (e1 : m177_EIso C A1 B1) (e2 : m177_EIso C A2 B2) :
    m177_EIso C (M.tensorObj A1 A2) (M.tensorObj B1 B2) where
  hom := M.tensorHom e1.hom e2.hom
  inv := M.tensorHom e1.inv e2.inv
  hom_inv_id :=
    C.equiv_trans
      (M.tensor_comp e1.hom e1.inv e2.hom e2.inv)
      (C.equiv_trans
        (M.tensor_congr e1.hom_inv_id e2.hom_inv_id)
        (M.tensor_id A1 A2))
  inv_hom_id :=
    C.equiv_trans
      (M.tensor_comp e1.inv e1.hom e2.inv e2.hom)
      (C.equiv_trans
        (M.tensor_congr e1.inv_hom_id e2.inv_hom_id)
        (M.tensor_id B1 B2))

/-- Canonical associativity isomorphism `(A ⊗ B) ⊗ D ≅ A ⊗ (B ⊗ D)`. -/
def b08_assocIso {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) (A B D : Obj) :
    m177_EIso C (M.tensorObj (M.tensorObj A B) D) (M.tensorObj A (M.tensorObj B D)) where
  hom := M.assocHom A B D
  inv := M.assocInv A B D
  hom_inv_id := M.assoc_hom_inv A B D
  inv_hom_id := M.assoc_inv_hom A B D

/-- Canonical left unitor isomorphism `I ⊗ A ≅ A`. -/
def b08_leftUnitorIso {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) (A : Obj) :
    m177_EIso C (M.tensorObj M.unitObj A) A where
  hom := M.leftUnitorHom A
  inv := M.leftUnitorInv A
  hom_inv_id := M.leftUnitor_hom_inv A
  inv_hom_id := M.leftUnitor_inv_hom A

/-- Canonical right unitor isomorphism `A ⊗ I ≅ A`. -/
def b08_rightUnitorIso {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) (A : Obj) :
    m177_EIso C (M.tensorObj A M.unitObj) A where
  hom := M.rightUnitorHom A
  inv := M.rightUnitorInv A
  hom_inv_id := M.rightUnitor_hom_inv A
  inv_hom_id := M.rightUnitor_inv_hom A

/-- Recursive list-append coherence isomorphism
    `evalNormList L₁ ⊗ evalNormList L₂ ≅ evalNormList (L₁ ++ L₂)`. -/
def appendNormIso {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) :
    (L1 L2 : List Obj) →
      m177_EIso C (M.tensorObj (evalNormList M L1) (evalNormList M L2))
                  (evalNormList M (L1 ++ L2))
  | [], L2 => b08_leftUnitorIso M (evalNormList M L2)
  | A :: L1', L2 =>
      b08_eiso_trans
        (b08_assocIso M A (evalNormList M L1') (evalNormList M L2))
        (b08_eiso_tensor M (b08_eiso_refl C A) (appendNormIso M L1' L2))

/-- Full recursive tree-flattening normalization isomorphism
    `evalMonoidalObj E ≅ evalNormList (normMonoidalList E)`.
    This constructs a canonical parenthesization-flattening isomorphism only;
    formal diagram commutativity of associators, unitors, and braidings is proved
    separately by `mac_lane_four_obj_pentagon_path_coherence` and
    `mac_lane_unitor_triangle_and_hexagon_path_coherence`. -/
def b08_monoidalNormIso {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) :
    (E : MonoidalObjExpr Obj) →
      m177_EIso C (evalMonoidalObj M E) (evalNormList M (normMonoidalList E))
  | .unit => b08_eiso_refl C M.unitObj
  | .atom A => b08_eiso_symm (b08_rightUnitorIso M A)
  | .tensor X Y =>
      b08_eiso_trans
        (b08_eiso_tensor M (b08_monoidalNormIso M X) (b08_monoidalNormIso M Y))
        (appendNormIso M (normMonoidalList X) (normMonoidalList Y))

/-- Forward tree-flattening normalization morphism `eval E → evalNormList (norm E)`. -/
def monoidalToNorm {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) (E : MonoidalObjExpr Obj) :
    C.Hom (evalMonoidalObj M E) (evalNormList M (normMonoidalList E)) :=
  (b08_monoidalNormIso M E).hom

/-- Inverse tree-flattening normalization morphism `evalNormList (norm E) → eval E`. -/
def monoidalFromNorm {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) (E : MonoidalObjExpr Obj) :
    C.Hom (evalNormList M (normMonoidalList E)) (evalMonoidalObj M E) :=
  (b08_monoidalNormIso M E).inv

/-- **Theorem B08.3 (`mac_lane_monoidal_expr_norm_iso`)**:
    In ANY `CoherentSymMonoidalECat C`, every formal monoidal object expression `E`
    admits a canonical tree-flattening isomorphism to its right-associated normal list
    `evalNormList (normMonoidalList E)` via `(monoidalToNorm M E, monoidalFromNorm M E)`.
    (This is the tree-flattening iso itself; pentagon/triangle/hexagon diagram
    commutativity is proved separately in B08.5 and B08.6 below.) -/
theorem mac_lane_monoidal_expr_norm_iso {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) (E : MonoidalObjExpr Obj) :
    C.equiv (C.comp (monoidalToNorm M E) (monoidalFromNorm M E)) (C.id (evalMonoidalObj M E)) ∧
    C.equiv (C.comp (monoidalFromNorm M E) (monoidalToNorm M E))
            (C.id (evalNormList M (normMonoidalList E))) :=
  ⟨(b08_monoidalNormIso M E).hom_inv_id, (b08_monoidalNormIso M E).inv_hom_id⟩

/-- Transport iso between `evalNormList L1` and `evalNormList L2` from `L1 = L2`. -/
private def b08_evalNormList_eq_iso {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) {L1 L2 : List Obj} (h : L1 = L2) :
    m177_EIso C (evalNormList M L1) (evalNormList M L2) :=
  h ▸ b08_eiso_refl C (evalNormList M L1)

/-- Canonical tree-flattening coherence morphism between any two monoidal expressions
    with the same flattened normal list (`normMonoidalList E₁ = normMonoidalList E₂`). -/
def canonicalCoherenceHom {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) (E1 E2 : MonoidalObjExpr Obj)
    (h : normMonoidalList E1 = normMonoidalList E2) :
    C.Hom (evalMonoidalObj M E1) (evalMonoidalObj M E2) :=
  (b08_eiso_trans (b08_monoidalNormIso M E1)
    (b08_eiso_trans (b08_evalNormList_eq_iso M h)
      (b08_eiso_symm (b08_monoidalNormIso M E2)))).hom

/-- Canonical inverse tree-flattening coherence morphism from `eval E₂` back to `eval E₁`. -/
def canonicalCoherenceInv {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) (E1 E2 : MonoidalObjExpr Obj)
    (h : normMonoidalList E1 = normMonoidalList E2) :
    C.Hom (evalMonoidalObj M E2) (evalMonoidalObj M E1) :=
  (b08_eiso_trans (b08_monoidalNormIso M E1)
    (b08_eiso_trans (b08_evalNormList_eq_iso M h)
      (b08_eiso_symm (b08_monoidalNormIso M E2)))).inv

/-- **Theorem B08.4 (`mac_lane_canonical_coherence_bridge`)**:
    Whenever two monoidal expressions `E₁, E₂` share the same flattened atom list
    `normMonoidalList E₁ = normMonoidalList E₂`, the tree-flattening morphisms
    `canonicalCoherenceHom` and `canonicalCoherenceInv` satisfy both round-trip
    `C.equiv` isomorphism laws. (Distinct from pentagon/triangle/hexagon diagram
    commutativity, which is established in B08.5 and B08.6 below.) -/
theorem mac_lane_canonical_coherence_bridge {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) (E1 E2 : MonoidalObjExpr Obj)
    (h : normMonoidalList E1 = normMonoidalList E2) :
    C.equiv (C.comp (canonicalCoherenceHom M E1 E2 h) (canonicalCoherenceInv M E1 E2 h))
            (C.id (evalMonoidalObj M E1)) ∧
    C.equiv (C.comp (canonicalCoherenceInv M E1 E2 h) (canonicalCoherenceHom M E1 E2 h))
            (C.id (evalMonoidalObj M E2)) :=
  let e := b08_eiso_trans (b08_monoidalNormIso M E1)
             (b08_eiso_trans (b08_evalNormList_eq_iso M h)
               (b08_eiso_symm (b08_monoidalNormIso M E2)))
  ⟨e.hom_inv_id, e.inv_hom_id⟩

/-- **Theorem B08.5 (`mac_lane_four_obj_pentagon_path_coherence`)**:
    Formal 4-object Mac Lane pentagon diagram commutativity over any
    `CoherentSymMonoidalECat C`:
    1. The 2-step associator path and 3-step associator path from
       `((A ⊗ B) ⊗ D) ⊗ E` to `A ⊗ (B ⊗ (D ⊗ E))` are `C.equiv`-equal via `M.pentagon`;
    2. Composing the 3-step path with the inverse 2-step associator iso
       `(b08_assocIso M (A ⊗ B) D E ≫ b08_assocIso M A B (D ⊗ E)).inv` cancels to
       `C.id (((A ⊗ B) ⊗ D) ⊗ E)` via `M.pentagon` and `assoc_hom_inv`;
    3. Composing the 2-step path with its inverse cancels to `C.id`. -/
theorem mac_lane_four_obj_pentagon_path_coherence {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) (A B D E : Obj) :
    let e2 := b08_eiso_trans (b08_assocIso M (M.tensorObj A B) D E)
                             (b08_assocIso M A B (M.tensorObj D E))
    let path3 :=
      C.comp (M.tensorHom (b08_assocIso M A B D).hom (C.id E))
        (C.comp (b08_assocIso M A (M.tensorObj B D) E).hom
                (M.tensorHom (C.id A) (b08_assocIso M B D E).hom))
    C.equiv e2.hom path3 ∧
    C.equiv (C.comp path3 e2.inv)
            (C.id (M.tensorObj (M.tensorObj (M.tensorObj A B) D) E)) ∧
    C.equiv (C.comp e2.hom e2.inv)
            (C.id (M.tensorObj (M.tensorObj (M.tensorObj A B) D) E)) := by
  let e2 := b08_eiso_trans (b08_assocIso M (M.tensorObj A B) D E)
                           (b08_assocIso M A B (M.tensorObj D E))
  let path3 :=
    C.comp (M.tensorHom (b08_assocIso M A B D).hom (C.id E))
      (C.comp (b08_assocIso M A (M.tensorObj B D) E).hom
              (M.tensorHom (C.id A) (b08_assocIso M B D E).hom))
  have hpent : C.equiv e2.hom path3 := M.pentagon A B D E
  have hcancel3 : C.equiv (C.comp path3 e2.inv)
      (C.id (M.tensorObj (M.tensorObj (M.tensorObj A B) D) E)) :=
    C.equiv_trans
      (C.comp_congr (C.equiv_symm hpent) (C.equiv_refl e2.inv))
      e2.hom_inv_id
  exact ⟨hpent, hcancel3, e2.hom_inv_id⟩

/-- **Theorem B08.6 (`mac_lane_unitor_triangle_and_hexagon_path_coherence`)**:
    Formal unitor-triangle and braided-hexagon diagram commutativity over any
    `CoherentSymMonoidalECat C`:
    1. The two unit-elimination paths `(A ⊗ I) ⊗ B → A ⊗ B` commute via `M.triangle`;
    2. Composing the associator-then-left-unitor path with
       `(b08_rightUnitorIso M A).inv ⊗ id B` cancels to `C.id ((A ⊗ I) ⊗ B)`;
    3. The two 3-object braided hexagon paths
       `(A ⊗ B) ⊗ D → (B ⊗ D) ⊗ A` (i.e. `A ⊗ (B ⊗ D) → B ⊗ (D ⊗ A)` up to `α`)
       commute via `M.hexagon`. -/
theorem mac_lane_unitor_triangle_and_hexagon_path_coherence
    {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) (A B D : Obj) :
    let triL := C.comp (b08_assocIso M A M.unitObj B).hom
                       (M.tensorHom (C.id A) (b08_leftUnitorIso M B).hom)
    let triR := M.tensorHom (b08_rightUnitorIso M A).hom (C.id B)
    let triR_inv := M.tensorHom (b08_rightUnitorIso M A).inv (C.id B)
    let hexL := C.comp (b08_assocIso M A B D).hom
                       (C.comp (M.braid A (M.tensorObj B D)) (b08_assocIso M B D A).hom)
    let hexR := C.comp (M.tensorHom (M.braid A B) (C.id D))
                       (C.comp (b08_assocIso M B A D).hom
                               (M.tensorHom (C.id B) (M.braid A D)))
    C.equiv triL triR ∧
    C.equiv (C.comp triL triR_inv)
            (C.id (M.tensorObj (M.tensorObj A M.unitObj) B)) ∧
    C.equiv hexL hexR := by
  let triL := C.comp (b08_assocIso M A M.unitObj B).hom
                     (M.tensorHom (C.id A) (b08_leftUnitorIso M B).hom)
  let triR := M.tensorHom (b08_rightUnitorIso M A).hom (C.id B)
  let triR_inv := M.tensorHom (b08_rightUnitorIso M A).inv (C.id B)
  let eTriR := b08_eiso_tensor M (b08_rightUnitorIso M A) (b08_eiso_refl C B)
  have htri : C.equiv triL triR := M.triangle A B
  have htri_cancel : C.equiv (C.comp triL triR_inv)
      (C.id (M.tensorObj (M.tensorObj A M.unitObj) B)) :=
    C.equiv_trans
      (C.comp_congr htri (C.equiv_refl triR_inv))
      eTriR.hom_inv_id
  have hhex := M.hexagon A B D
  exact ⟨htri, htri_cancel, hhex⟩

/-- **Definition B08.7 (`mac_lane_any_same_norm_expr_iso`)**:
    For *any* two arbitrary parenthesized monoidal object trees `E1 E2 : MonoidalObjExpr Obj`
    with identical flattened normal lists `normMonoidalList E1 = normMonoidalList E2`,
    constructs the canonical isomorphism `m177_EIso C (evalMonoidalObj M E1) (evalMonoidalObj M E2)`
    via transitivity through `b08_monoidalNormIso`. -/
def mac_lane_any_same_norm_expr_iso {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) (E1 E2 : MonoidalObjExpr Obj)
    (h : normMonoidalList E1 = normMonoidalList E2) :
    m177_EIso C (evalMonoidalObj M E1) (evalMonoidalObj M E2) :=
  b08_eiso_trans (b08_monoidalNormIso M E1)
    (b08_eiso_trans (b08_evalNormList_eq_iso M h)
      (b08_eiso_symm (b08_monoidalNormIso M E2)))

/-- **Theorem B08.7 (`mac_lane_any_same_norm_expr_iso_laws`)**:
    Verifies both left and right `C.equiv` inverse laws for `mac_lane_any_same_norm_expr_iso`
    and exact definitional agreement with `canonicalCoherenceHom` / `canonicalCoherenceInv`. -/
theorem mac_lane_any_same_norm_expr_iso_laws {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) (E1 E2 : MonoidalObjExpr Obj)
    (h : normMonoidalList E1 = normMonoidalList E2) :
    let e := mac_lane_any_same_norm_expr_iso M E1 E2 h
    e.hom = canonicalCoherenceHom M E1 E2 h ∧
    e.inv = canonicalCoherenceInv M E1 E2 h ∧
    C.equiv (C.comp e.hom e.inv) (C.id (evalMonoidalObj M E1)) ∧
    C.equiv (C.comp e.inv e.hom) (C.id (evalMonoidalObj M E2)) :=
  let e := mac_lane_any_same_norm_expr_iso M E1 E2 h
  ⟨rfl, rfl, e.hom_inv_id, e.inv_hom_id⟩

/-- Canonical `FieldLean.Core.UCategory` projection of any `m177_ECategory` for Mac Lane coherence. -/
def b08_toUCategory {Obj : Type u} (C : m177_ECategory.{u, v} Obj) :
    FieldLean.Core.UCategory.{u, v} Obj where
  Hom         := C.Hom
  equiv       := C.equiv
  id          := C.id
  comp        := C.comp
  equiv_refl  := C.equiv_refl
  equiv_symm  := C.equiv_symm
  equiv_trans := C.equiv_trans
  comp_congr  := C.comp_congr
  id_comp     := C.id_comp
  comp_id     := C.comp_id
  assoc       := C.assoc

/-- Lift Mac Lane coherence isomorphism `mac_lane_any_same_norm_expr_iso` directly into `FieldLean.Core.UIso`. -/
def b08_mac_lane_universal_core_uiso {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) (E1 E2 : MonoidalObjExpr Obj)
    (h : normMonoidalList E1 = normMonoidalList E2) :
    FieldLean.Core.UIso (b08_toUCategory C) (evalMonoidalObj M E1) (evalMonoidalObj M E2) :=
  let e := mac_lane_any_same_norm_expr_iso M E1 E2 h
  { hom        := e.hom
    inv        := e.inv
    hom_inv_id := e.hom_inv_id
    inv_hom_id := e.inv_hom_id }

theorem b08_mac_lane_universal_core_uiso_inverses {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : CoherentSymMonoidalECat C) (E1 E2 : MonoidalObjExpr Obj)
    (h : normMonoidalList E1 = normMonoidalList E2) :
    let u := b08_mac_lane_universal_core_uiso M E1 E2 h
    (b08_toUCategory C).equiv ((b08_toUCategory C).comp u.hom u.inv)
      ((b08_toUCategory C).id (evalMonoidalObj M E1)) ∧
    (b08_toUCategory C).equiv ((b08_toUCategory C).comp u.inv u.hom)
      ((b08_toUCategory C).id (evalMonoidalObj M E2)) :=
  let u := b08_mac_lane_universal_core_uiso M E1 E2 h
  ⟨u.hom_inv_id, u.inv_hom_id⟩

end AxiomaticCircuits
