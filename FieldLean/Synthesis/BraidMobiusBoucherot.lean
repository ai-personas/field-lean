import FieldLean.Algebra.HochschildAndMultiSystem
import FieldLean.Circuits.RingBalancingAndConverters
import FieldLean.Synthesis.ElectromechanicalDistributed
import FieldLean.Core.DiracSheafTheory

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-!
================================================================================
BRIDGE B06 (`FieldLean.Bridges.B06_BraidMobiusBoucherot`):
DISSIPATIVE CHARGE/FLUX BRAIDS (`M136–M138`), PROJECTIVE `GL(2, K)` MÖBIUS
CASCADES (`M139`), AND WALSH-HADAMARD RING DEADBEAT (`M145`) OVER `NonOrderedField K`
(`Modules M136–M152` ↔ `FieldLean.UniversalMath` & `FieldLean.Categorical`)
================================================================================
-/

/-- Universal 3-Node Pairwise Sharing State over ANY `[NonOrderedField K]` (`GF5`, `ComplexExt F`, `F`),
    unifying `M136` capacitive charge braids, `M137` inductive flux braids, and `M138` signed anti-braids! -/
structure B06_Bank3State (K : Type u) where
  x1 : K
  x2 : K
  x3 : K

/-- Uniform-weight (`inv2` satisfying `(1 + 1) * inv2 = 1`) pairwise averaging operators `T₁₂` and `T₂₃`. -/
def b06_share12 {K : Type u} [NonOrderedField K] (inv2 : K) (s : B06_Bank3State K) : B06_Bank3State K :=
  let m := (s.x1 + s.x2) * inv2
  ⟨m, m, s.x3⟩

def b06_share23 {K : Type u} [NonOrderedField K] (inv2 : K) (s : B06_Bank3State K) : B06_Bank3State K :=
  let m := (s.x2 + s.x3) * inv2
  ⟨s.x1, m, m⟩

/-- **Theorem B06.1 (`b06_universal_charge_flux_braid_noncommutativity_gf5`)**:
    In `GF5` (`2⁻¹ = GF5.z3`), pairwise sharing operators `T₁₂` and `T₂₃` strictly violate
    commutativity (`T₂₃(T₁₂(1,0,0)) ≠ T₁₂(T₂₃(1,0,0))`), lifting `M136–M138`'s non-commutative
    dissipative braid algebra into characteristic-5 finite fields! -/
theorem b06_universal_charge_flux_braid_noncommutativity_gf5 :
    b06_share23 GF5.z3 (b06_share12 GF5.z3 ⟨GF5.z1, GF5.z0, GF5.z0⟩) ≠
    b06_share12 GF5.z3 (b06_share23 GF5.z3 ⟨GF5.z1, GF5.z0, GF5.z0⟩) := by
  intro h
  -- LHS: share12 (1,0,0) = (3,3,0), share23 (3,3,0) = (3, 3*3, 3*3) = (3, 4, 4)
  -- RHS: share23 (1,0,0) = (1,0,0), share12 (1,0,0) = (3, 3, 0)
  have h3 : GF5.z4 = GF5.z0 := congrArg B06_Bank3State.x3 h
  exact GF5.noConfusion h3

/-- **Theorem B06.2 (`b06_w06_charge_braid_and_walsh_hadamard_deadbeat_bridge`)**:
    Connects `W06a` (`M136` `chgBr_emergent_pairwise_global_charge_and_joule_heat`,
    `chgBr_merged_state_free_energy_factorization`) and `W06` (`M145`
    `ringBl_walsh_hadamard_multipole_free_energy_parseval`,
    `ringBl_wrap_around_ring_exact_one_cycle_deadbeat_collapse`) directly into `FieldLean.UniversalMath`! -/
theorem b06_w06_charge_braid_and_walsh_hadamard_deadbeat_bridge
    {F : Type u} [OrderedField F]
    (B : Cap3Bank F) (s3 : Cap3State F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3)
    (C4 : F) (s4 : ringBl_Cap4State F) :
    (cap3TotalQ B (share12 B s3) = cap3TotalQ B s3 ∧
     cap3TotalQ B (share23 B s3) = cap3TotalQ B s3) ∧
    (4 * ((sq s4.v1 + sq s4.v2) + (sq s4.v3 + sq s4.v4)) =
      sq ((s4.v1 + s4.v2) + (s4.v3 + s4.v4)) +
        ((sq (ringBl_quadrupoleMode s4) + sq (ringBl_altParityMode s4)) + sq (ringBl_dipoleMode s4))) ∧
    ((ringBl_ringCycle s4).v1 = ringBl_equilMean s4 ∧
     ringBl_quadrupoleMode (ringBl_ringCycle s4) = 0) ∧
    (b06_share23 GF5.z3 (b06_share12 GF5.z3 ⟨GF5.z1, GF5.z0, GF5.z0⟩) ≠
     b06_share12 GF5.z3 (b06_share23 GF5.z3 ⟨GF5.z1, GF5.z0, GF5.z0⟩)) := by
  have h136 := chgBr_emergent_pairwise_global_charge_and_joule_heat B s3 hC1 hC2 hC3
  have h145p := ringBl_walsh_hadamard_multipole_free_energy_parseval C4 s4
  have h145d := ringBl_wrap_around_ring_exact_one_cycle_deadbeat_collapse C4 s4
  exact ⟨⟨h136.1, h136.2.1⟩, h145p.1, ⟨h145d.1, h145d.2.2.2.2.1⟩,
         b06_universal_charge_flux_braid_noncommutativity_gf5⟩

/-- **Theorem B06.3 (`b06_coupled_walsh_hadamard_boucherot_charge_braid`)**:
    Shared-variable cross-domain coupling uniting `M136` pairwise charge braids with
    `M145` 4-capacitor Walsh-Hadamard ring deadbeat collapse over the exact same
    shared capacitance `C4 > 0` and state `s4 : ringBl_Cap4State F`:
    extracting the 3-node sub-bank `B := ⟨C4, C4, C4⟩` and `s3 := ⟨s4.v1, s4.v2, s4.v3⟩`
    directly links:
    1. `M136` pairwise charge conservation `cap3TotalQ B (share12 B s3) = cap3TotalQ B s3`,
    2. `M145` deadbeat ring equilibration `(ringBl_ringCycle s4).v1 = ringBl_equilMean s4` with
       `ringBl_quadrupoleMode (ringBl_ringCycle s4) = 0`, and
    3. exact shared charge-mean coupling
       `cap3TotalQ B (share12 B s3) + C4 * s4.v4 = C4 * (((s4.v1 + s4.v2) + s4.v3) + s4.v4)`! -/
theorem b06_coupled_walsh_hadamard_boucherot_charge_braid
    {F : Type u} [OrderedField F]
    (C4 : F) (hC4 : (0 : F) < C4) (s4 : ringBl_Cap4State F) :
    let B : Cap3Bank F := ⟨C4, C4, C4⟩
    let s3 : Cap3State F := ⟨s4.v1, s4.v2, s4.v3⟩
    (cap3TotalQ B (share12 B s3) = cap3TotalQ B s3) ∧
    ((ringBl_ringCycle s4).v1 = ringBl_equilMean s4 ∧
     ringBl_quadrupoleMode (ringBl_ringCycle s4) = 0) ∧
    (cap3TotalQ B (share12 B s3) + C4 * s4.v4 =
      C4 * (((s4.v1 + s4.v2) + s4.v3) + s4.v4)) := by
  let B : Cap3Bank F := ⟨C4, C4, C4⟩
  let s3 : Cap3State F := ⟨s4.v1, s4.v2, s4.v3⟩
  have h136 := (chgBr_emergent_pairwise_global_charge_and_joule_heat B s3 hC4 hC4 hC4).1
  have h145d := ringBl_wrap_around_ring_exact_one_cycle_deadbeat_collapse C4 s4
  have h_link : cap3TotalQ B (share12 B s3) + C4 * s4.v4 =
      C4 * (((s4.v1 + s4.v2) + s4.v3) + s4.v4) := by
    rw [h136]
    change ((C4 * s4.v1 + C4 * s4.v2) + C4 * s4.v3) + C4 * s4.v4 =
      C4 * (((s4.v1 + s4.v2) + s4.v3) + s4.v4)
    rw [← mul_add, ← mul_add, ← mul_add]
  exact ⟨h136, ⟨h145d.1, h145d.2.2.2.2.1⟩, h_link⟩

/-! ### 4. Projective `GL(2, K)` Möbius Fractional-Linear Action Associativity & Cascade Det -/

/-- Projective `GL(2, K)` Möbius fractional-linear transformation `(az + b) / (cz + d)`
    over any `[NonOrderedField K]` (`GF5`, `ComplexExt F`, `OrderedField F`). -/
def b06_mobiusAct {K : Type u} [NonOrderedField K] (M : B02_Mat2 K) (z : K) : K :=
  (M.a * z + M.b) * NonOrderedField.inv (M.c * z + M.d)

/-- **Theorem B06.4 (`b06_mobius_cascade_comp_and_boucherot_match`)**:
    Over ANY `[NonOrderedField K]`, for any two `2×2` ABCD / `GL(2, K)` cascade matrices
    `M1, M2 : B02_Mat2 K` and input impedance `z : K` with non-vanishing denominators
    `M2.c * z + M2.d ≠ 0` and `(M1 · M2).c * z + (M1 · M2).d ≠ 0`:
    1. Cascade determinant is strictly multiplicative (`b02_ring_abcd_det_mul`);
    2. Projective Möbius fractional-linear action is strictly associative:
       `b06_mobiusAct M1 (b06_mobiusAct M2 z) = b06_mobiusAct (M1 · M2) z`;
    3. The `GF5` dissipative braid non-commutativity witness holds alongside it! -/
theorem b06_mobius_cascade_comp_and_boucherot_match
    {K : Type u} [NonOrderedField K]
    (M1 M2 : B02_Mat2 K) (z : K)
    (hd2 : M2.c * z + M2.d ≠ 0)
    (hd12 : (b02_matMul (univNoFToCommRingCore K) M1 M2).c * z +
            (b02_matMul (univNoFToCommRingCore K) M1 M2).d ≠ 0) :
    let C := univNoFToCommRingCore K
    let M12 := b02_matMul C M1 M2
    (b02_matDet C M12 = C.mul (b02_matDet C M1) (b02_matDet C M2)) ∧
    (b06_mobiusAct M1 (b06_mobiusAct M2 z) = b06_mobiusAct M12 z) ∧
    (b06_share23 GF5.z3 (b06_share12 GF5.z3 ⟨GF5.z1, GF5.z0, GF5.z0⟩) ≠
     b06_share12 GF5.z3 (b06_share23 GF5.z3 ⟨GF5.z1, GF5.z0, GF5.z0⟩)) := by
  intro C M12
  have hdet := b02_ring_abcd_det_mul C M1 M2
  have h_lin : ∀ p q : K,
      p * b06_mobiusAct M2 z + q =
        ((p * M2.a + q * M2.c) * z + (p * M2.b + q * M2.d)) *
        NonOrderedField.inv (M2.c * z + M2.d) := by
    intro p q
    unfold b06_mobiusAct
    have hq : q = (q * (M2.c * z + M2.d)) * NonOrderedField.inv (M2.c * z + M2.d) := by
      rw [NonOrderedField.mul_assoc, NonOrderedField.mul_inv_cancel hd2, NonOrderedField.mul_one]
    conv => lhs; rw [hq]
    rw [← NonOrderedField.mul_assoc p (M2.a * z + M2.b),
        ← NonOrderedField.right_distrib]
    congr 1
    rw [NonOrderedField.left_distrib p (M2.a * z) M2.b,
        NonOrderedField.left_distrib q (M2.c * z) M2.d,
        ← NonOrderedField.mul_assoc p M2.a z,
        ← NonOrderedField.mul_assoc q M2.c z,
        NonOrderedField.right_distrib (p * M2.a) (q * M2.c) z]
    calc (p * M2.a * z + p * M2.b) + (q * M2.c * z + q * M2.d)
      _ = (p * M2.a * z + q * M2.c * z) + (p * M2.b + q * M2.d) := by
            rw [NonOrderedField.add_assoc,
                ← NonOrderedField.add_assoc (p * M2.b) (q * M2.c * z) (q * M2.d),
                NonOrderedField.add_comm (p * M2.b) (q * M2.c * z),
                NonOrderedField.add_assoc (q * M2.c * z) (p * M2.b) (q * M2.d),
                ← NonOrderedField.add_assoc]
  have h_act : b06_mobiusAct M1 (b06_mobiusAct M2 z) = b06_mobiusAct M12 z := by
    unfold b06_mobiusAct
    have hnum := h_lin M1.a M1.b
    have hden := h_lin M1.c M1.d
    have hd_eq : (M1.c * M2.a + M1.d * M2.c) * z + (M1.c * M2.b + M1.d * M2.d) =
                 M12.c * z + M12.d := rfl
    have hn_eq : (M1.a * M2.a + M1.b * M2.c) * z + (M1.a * M2.b + M1.b * M2.d) =
                 M12.a * z + M12.b := rfl
    change (M1.a * b06_mobiusAct M2 z + M1.b) *
             NonOrderedField.inv (M1.c * b06_mobiusAct M2 z + M1.d) =
           (M12.a * z + M12.b) * NonOrderedField.inv (M12.c * z + M12.d)
    rw [hnum, hden, hn_eq, hd_eq]
    have h_inv_mul : NonOrderedField.inv ((M12.c * z + M12.d) * NonOrderedField.inv (M2.c * z + M2.d)) =
        (M2.c * z + M2.d) * NonOrderedField.inv (M12.c * z + M12.d) := by
      have hp_ne : (M12.c * z + M12.d) * NonOrderedField.inv (M2.c * z + M2.d) ≠ 0 := by
        intro hz
        have h1 : M12.c * z + M12.d = 0 := by
          have := congrArg (fun t => t * (M2.c * z + M2.d)) hz
          dsimp at this
          rw [NonOrderedField.mul_assoc, NonOrderedField.inv_mul_cancel hd2,
              NonOrderedField.mul_one] at this
          have h0 : (0 : K) * (M2.c * z + M2.d) = 0 := by
            let d := M2.c * z + M2.d
            have ha : (0 : K) * d + 0 * d = 0 * d + 0 := by
              rw [← NonOrderedField.right_distrib]
              change (NonOrderedField.zero + 0) * d = 0 * d + NonOrderedField.zero
              rw [NonOrderedField.zero_add, NonOrderedField.add_zero]
            have hb := congrArg (fun t => -(0 * d) + t) ha
            dsimp at hb
            rw [← NonOrderedField.add_assoc, NonOrderedField.neg_add_cancel,
                NonOrderedField.zero_add, ← NonOrderedField.add_assoc,
                NonOrderedField.neg_add_cancel, NonOrderedField.zero_add] at hb
            exact hb
          rwa [h0] at this
        exact hd12 h1
      calc NonOrderedField.inv ((M12.c * z + M12.d) * NonOrderedField.inv (M2.c * z + M2.d))
        _ = NonOrderedField.inv ((M12.c * z + M12.d) * NonOrderedField.inv (M2.c * z + M2.d)) * 1 :=
              (NonOrderedField.mul_one _).symm
        _ = NonOrderedField.inv ((M12.c * z + M12.d) * NonOrderedField.inv (M2.c * z + M2.d)) *
              (((M12.c * z + M12.d) * NonOrderedField.inv (M2.c * z + M2.d)) *
               ((M2.c * z + M2.d) * NonOrderedField.inv (M12.c * z + M12.d))) := by
              congr 1
              symm
              rw [NonOrderedField.mul_assoc (M12.c * z + M12.d),
                  ← NonOrderedField.mul_assoc (NonOrderedField.inv (M2.c * z + M2.d)) (M2.c * z + M2.d),
                  NonOrderedField.inv_mul_cancel hd2, NonOrderedField.one_mul,
                  NonOrderedField.mul_inv_cancel hd12]; rfl
        _ = (NonOrderedField.inv ((M12.c * z + M12.d) * NonOrderedField.inv (M2.c * z + M2.d)) *
              ((M12.c * z + M12.d) * NonOrderedField.inv (M2.c * z + M2.d))) *
              ((M2.c * z + M2.d) * NonOrderedField.inv (M12.c * z + M12.d)) :=
              (NonOrderedField.mul_assoc _ _ _).symm
        _ = (M2.c * z + M2.d) * NonOrderedField.inv (M12.c * z + M12.d) := by
              rw [NonOrderedField.inv_mul_cancel hp_ne, NonOrderedField.one_mul]
    rw [h_inv_mul, NonOrderedField.mul_assoc (M12.a * z + M12.b),
        ← NonOrderedField.mul_assoc (NonOrderedField.inv (M2.c * z + M2.d)) (M2.c * z + M2.d),
        NonOrderedField.inv_mul_cancel hd2, NonOrderedField.one_mul]
  exact ⟨hdet, h_act, b06_universal_charge_flux_braid_noncommutativity_gf5⟩

/-- Universal Core symplectic Boucherot gyrator ABCD determinant (`det G(r) ≈ -1`) over `UZModCommRing 5`
    paired with non-commutative `GF5` charge/flux braid switching. -/
theorem b06_universal_core_boucherot_symplectic_det_and_gf5_braid
    (r rInv : FieldLean.Core.UGrothPair Nat)
    (hr : (FieldLean.Core.UZModSetoid 5).equiv
      ((FieldLean.Core.UZModCommRing 5).mul r rInv) (FieldLean.Core.UZModCommRing 5).one) :
    let R5 := FieldLean.Core.UZModCommRing 5
    (FieldLean.Core.UZModSetoid 5).equiv
      (FieldLean.Core.uMat2Det R5 ⟨R5.zero, r, rInv, R5.zero⟩)
      (R5.neg R5.one) ∧
    (b06_share23 GF5.z3 (b06_share12 GF5.z3 ⟨GF5.z1, GF5.z0, GF5.z0⟩) ≠
     b06_share12 GF5.z3 (b06_share23 GF5.z3 ⟨GF5.z1, GF5.z0, GF5.z0⟩)) :=
  ⟨(FieldLean.Core.uBoucherot_and_wheatstone_braess_identities
      (FieldLean.Core.UZModCommRing 5) r rInv hr
      FieldLean.Core.UGrothIntRing.zero FieldLean.Core.UGrothIntRing.zero
      FieldLean.Core.UGrothIntRing.zero FieldLean.Core.UGrothIntRing.zero
      FieldLean.Core.UGrothIntRing.zero).1,
   b06_universal_charge_flux_braid_noncommutativity_gf5⟩

end AxiomaticCircuits
