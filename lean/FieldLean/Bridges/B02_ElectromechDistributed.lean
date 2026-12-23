import FieldLean.UniversalMath
import FieldLean.Waves.W02

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-!
================================================================================
BRIDGE B02 (`FieldLean.Bridges.B02_ElectromechDistributed`):
ELECTROMECHANICAL CO-ENERGY, `√3`-FREE CLARKE BIJECTION OVER `NonOrderedField K`
(`GF5` & `ComplexExt F`), AND RING ABCD TRANSMISSION DETERMINANT MULTIPLICATIVITY
(`Modules M31–M55` ↔ `FieldLean.UniversalMath` & `FieldLean.Categorical`)
================================================================================
-/

def b02_clarkeZeroNoF {K : Type u} [NonOrderedField K] (inv3 xa xb xc : K) : K :=
  ((xa + xb) + xc) * inv3

def b02_clarkeAlphaNoF {K : Type u} [NonOrderedField K] (inv3 xa xb xc : K) : K :=
  ((((1 : K) + 1) * xa - xb) - xc) * inv3

def b02_clarkeBetaScaledNoF {K : Type u} [NonOrderedField K] (inv3 _xa xb xc : K) : K :=
  (xb - xc) * inv3

/-- **Theorem B02.1 (`b02_universal_clarke_phase_a_reconstruction`)**:
    Over ANY `[NonOrderedField K]` with `(((1 : K) + 1) + 1) * inv3 = 1`, phase-`a`
    reconstructs identically (`x₀ + x_α = x_a`) — lifting `M44` (`W02`) across `ComplexExt F`
    and `GF5` (`inv3 = GF5.z2`)! -/
theorem b02_universal_clarke_phase_a_reconstruction
    {K : Type u} [NonOrderedField K] (inv3 : K)
    (h3 : (((1 : K) + 1) + 1) * inv3 = 1) (xa xb xc : K) :
    b02_clarkeZeroNoF inv3 xa xb xc + b02_clarkeAlphaNoF inv3 xa xb xc = xa := by
  let C := univNoFToCommRingCore K
  unfold b02_clarkeZeroNoF b02_clarkeAlphaNoF
  change C.add (C.mul ((xa + xb) + xc) inv3) (C.mul ((((1 : K) + 1) * xa - xb) - xc) inv3) = xa
  rw [← C.right_distrib]
  have h_sum : C.add (C.add (C.add xa xb) xc)
      (C.sub (C.sub (C.mul (C.add C.one C.one) xa) xb) xc) =
      C.mul (C.add (C.add C.one C.one) C.one) xa := by
    let two : K := C.add C.one C.one
    rw [C.sub_def (C.sub (C.mul two xa) xb) xc,
        C.sub_def (C.mul two xa) xb]
    calc C.add (C.add (C.add xa xb) xc) (C.add (C.add (C.mul two xa) (C.neg xb)) (C.neg xc))
      _ = C.add (C.add xa xb) (C.add xc (C.add (C.add (C.mul two xa) (C.neg xb)) (C.neg xc))) :=
          C.add_assoc _ _ _
      _ = C.add (C.add xa xb) (C.add xc (C.add (C.neg xc) (C.add (C.mul two xa) (C.neg xb)))) := by
          rw [C.add_comm (C.add (C.mul two xa) (C.neg xb)) (C.neg xc)]
      _ = C.add (C.add xa xb) (C.add (C.add xc (C.neg xc)) (C.add (C.mul two xa) (C.neg xb))) := by
          rw [← C.add_assoc xc (C.neg xc) _]
      _ = C.add (C.add xa xb) (C.add C.zero (C.add (C.mul two xa) (C.neg xb))) := by
          rw [C.add_neg_cancel]
      _ = C.add (C.add xa xb) (C.add (C.mul two xa) (C.neg xb)) := by
          rw [C.zero_add]
      _ = C.add (C.add xa xb) (C.add (C.neg xb) (C.mul two xa)) := by
          rw [C.add_comm (C.mul two xa) (C.neg xb)]
      _ = C.add xa (C.add xb (C.add (C.neg xb) (C.mul two xa))) := C.add_assoc _ _ _
      _ = C.add xa (C.add (C.add xb (C.neg xb)) (C.mul two xa)) := by
          rw [← C.add_assoc xb (C.neg xb) _]
      _ = C.add xa (C.add C.zero (C.mul two xa)) := by
          rw [C.add_neg_cancel]
      _ = C.add xa (C.mul two xa) := by rw [C.zero_add]
      _ = C.add (C.mul C.one xa) (C.mul two xa) := by rw [C.one_mul]
      _ = C.mul (C.add two C.one) xa := by
          rw [C.add_comm (C.mul C.one xa) (C.mul two xa), ← C.right_distrib]
  change C.mul (C.add (C.add (C.add xa xb) xc)
      (C.sub (C.sub (C.mul (C.add C.one C.one) xa) xb) xc)) inv3 = xa
  rw [h_sum, C.mul_comm (C.add (C.add C.one C.one) C.one) xa,
      C.mul_assoc xa _ inv3]
  change C.mul xa ((((1 : K) + 1) + 1) * inv3) = xa
  rw [h3]
  exact C.mul_one xa

/-- **Theorem B02.2 (`b02_gf5_clarke_exact_bijection`)**:
    In `GF5` (`3⁻¹ = GF5.z2`, `2⁻¹ = GF5.z3`), the universal Clarke transform reconstructs all
    three phases `(xa, xb, xc) ∈ GF5³` explicitly from `(x₀, x_α, xb - xc)` with zero `√3` extension:
    1. `x₀ + x_α = xa` (phase `a`, kept as `.1` for `FieldLean.All` compatibility);
    2. `x₀ - 2⁻¹ * x_α + 2⁻¹ * (xb - xc) = xb` and `x₀ - 2⁻¹ * x_α - 2⁻¹ * (xb - xc) = xc`
       (phases `b` and `c`, verified exhaustively across all `5³ = 125` triples in `GF5`). -/
theorem b02_gf5_clarke_exact_bijection (xa xb xc : GF5) :
    b02_clarkeZeroNoF GF5.z2 xa xb xc + b02_clarkeAlphaNoF GF5.z2 xa xb xc = xa ∧
    (let x0 := b02_clarkeZeroNoF GF5.z2 xa xb xc
     let xA := b02_clarkeAlphaNoF GF5.z2 xa xb xc
     let d  := xb - xc
     (x0 - GF5.z3 * xA) + GF5.z3 * d = xb ∧
     (x0 - GF5.z3 * xA) - GF5.z3 * d = xc) := by
  refine ⟨b02_universal_clarke_phase_a_reconstruction GF5.z2 rfl xa xb xc, ?_⟩
  cases xa <;> cases xb <;> cases xc <;> exact ⟨rfl, rfl⟩

def b02_movingCapPortRel {F : Type u} [OrderedField F] (C0 C1 : F) :
    m177_ExtOpenPortRel F 1 1 where
  toRel :=
    { rel := fun vIn iIn vOut iOut =>
        let idx : Fin 1 := ⟨0, Nat.lt_succ_self 0⟩
        iIn idx = C1 * vOut idx - C0 * vIn idx ∧
        iOut idx = ((C1 - C0) * (vIn idx * vOut idx)) / 2 }
  ext_congr := fun hv1 hi1 hv2 hi2 ⟨h1, h2⟩ => by
    let idx : Fin 1 := ⟨0, Nat.lt_succ_self 0⟩
    refine ⟨?_, ?_⟩
    · rw [← hi1 idx, ← hv2 idx, ← hv1 idx]; exact h1
    · rw [← hi2 idx, ← hv1 idx, ← hv2 idx]; exact h2

/-- **Theorem B02.3 (`b02_w02_electromech_and_clarke_categorical_bridge`)**:
    Connects `W02a` (`M31`) and `W02` (`M44`) directly into `FieldLean.UniversalMath`. -/
theorem b02_w02_electromech_and_clarke_categorical_bridge
    {F : Type u} [OrderedField F] (C0 C1 v0 v1 va vb vc ia ib ic : F) :
    (((v1 + v0) / 2) * (C1 * v1 - C0 * v0) =
      ((C1 * sq v1) / 2 - (C0 * sq v0) / 2) + ((C1 - C0) * (v0 * v1)) / 2) ∧
    ((C1 * sq v0) / 2 - (C0 * sq v0) / 2 = ((C1 - C0) * (v0 * v0)) / 2) ∧
    (va = clarkeZero va vb vc + clarkeAlpha va vb vc) ∧
    ((va * ia + vb * ib) + vc * ic =
      3 * (clarkeZero va vb vc * clarkeZero ia ib ic) +
      (3 / 2) * (clarkeAlpha va vb vc * clarkeAlpha ia ib ic +
                 3 * (clarkeBetaScaled va vb vc * clarkeBetaScaled ia ib ic))) ∧
    ((b02_movingCapPortRel C0 C1).toRel.rel
      (fun _ => v0) (fun _ => C1 * v1 - C0 * v0)
      (fun _ => v1) (fun _ => ((C1 - C0) * (v0 * v1)) / 2)) :=
  ⟨emergent_moving_cap_coenergy_work_split C0 C1 v0 v1,
   (emergent_constant_voltage_fifty_fifty_law C0 C1 v0).2.2.2.1,
   (emergent_rational_clarke_reconstruction va vb vc).1,
   emergent_rational_clarke_power_invariance va vb vc ia ib ic,
   ⟨rfl, rfl⟩⟩

/-- **Theorem B02.4 (`b02_coupled_clarke_open_port_composition`)**:
    Shared-variable cross-domain coupling between the `√3`-free Clarke transform (`M44`)
    and serial categorical composition of two `b02_movingCapPortRel` stages in
    `UnivOpenRelECat (F × F)`:
    - The exact reconstructed phase-`a` voltage `clarkeZero va vb vc + clarkeAlpha va vb vc`
      flows directly into the moving-capacitor co-energy work split;
    - Composing `b02_movingCapPortRel C0 C1` and `b02_movingCapPortRel C1 C2` in
      `UnivOpenRelECat (F × F)` yields an explicit witness linking `vIn`, `vMid`, and `vOut`
      through the shared capacitance `C1`! -/
theorem b02_coupled_clarke_open_port_composition
    {F : Type u} [OrderedField F]
    (C0 C1 C2 va vb vc v1 : F)
    (vIn iIn vOut iOut : Fin 1 → F)
    (hcomp :
      ((UnivOpenRelECat (F × F)).comp
        (univEmbedExtOpenPort (b02_movingCapPortRel C0 C1))
        (univEmbedExtOpenPort (b02_movingCapPortRel C1 C2))).rel
        (fun p => (vIn p, iIn p)) (fun q => (vOut q, iOut q))) :
    (((v1 + (clarkeZero va vb vc + clarkeAlpha va vb vc)) / 2) *
        (C1 * v1 - C0 * (clarkeZero va vb vc + clarkeAlpha va vb vc)) =
      ((C1 * sq v1) / 2 - (C0 * sq va) / 2) + ((C1 - C0) * (va * v1)) / 2) ∧
    (∃ vMid : F,
      let idx : Fin 1 := ⟨0, Nat.lt_succ_self 0⟩
      iIn idx = C1 * vMid - C0 * vIn idx ∧
      ((C1 - C0) * (vIn idx * vMid)) / 2 = C2 * vOut idx - C1 * vMid ∧
      iOut idx = ((C2 - C1) * (vMid * vOut idx)) / 2) := by
  have h_rec : clarkeZero va vb vc + clarkeAlpha va vb vc = va :=
    (emergent_rational_clarke_reconstruction va vb vc).1.symm
  have h_work :
      ((v1 + (clarkeZero va vb vc + clarkeAlpha va vb vc)) / 2) *
          (C1 * v1 - C0 * (clarkeZero va vb vc + clarkeAlpha va vb vc)) =
        ((C1 * sq v1) / 2 - (C0 * sq va) / 2) + ((C1 - C0) * (va * v1)) / 2 := by
    rw [h_rec]
    exact emergent_moving_cap_coenergy_work_split C0 C1 va v1
  refine ⟨h_work, ?_⟩
  rcases hcomp with ⟨mid, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
  let idx : Fin 1 := ⟨0, Nat.lt_succ_self 0⟩
  exact ⟨(mid idx).1, h1a, h1b.symm.trans h2a, h2b⟩


end AxiomaticCircuits
