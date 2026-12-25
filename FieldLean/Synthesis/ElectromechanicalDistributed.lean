import FieldLean.Algebra.HochschildAndMultiSystem
import FieldLean.Circuits.ThreePhaseAndPowerStages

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

/-! ### 5. Ring `2×2` ABCD Cascade Determinant Multiplicativity & Full `3`-Phase Clarke Bijection -/

/-- Universal `2×2` matrix over any commutative ring core `m177_CommRingCore R`. -/
structure B02_Mat2 (R : Type u) where
  a : R
  b : R
  c : R
  d : R

/-- Universal `2×2` matrix multiplication over `m177_CommRingCore R`. -/
def b02_matMul {R : Type u} (C : m177_CommRingCore R) (M1 M2 : B02_Mat2 R) : B02_Mat2 R where
  a := C.add (C.mul M1.a M2.a) (C.mul M1.b M2.c)
  b := C.add (C.mul M1.a M2.b) (C.mul M1.b M2.d)
  c := C.add (C.mul M1.c M2.a) (C.mul M1.d M2.c)
  d := C.add (C.mul M1.c M2.b) (C.mul M1.d M2.d)

/-- Universal `2×2` determinant `ad - bc` over `m177_CommRingCore R`. -/
def b02_matDet {R : Type u} (C : m177_CommRingCore R) (M : B02_Mat2 R) : R :=
  C.sub (C.mul M.a M.d) (C.mul M.b M.c)

private theorem b02_cr_neg_add {R : Type u} (C : m177_CommRingCore R) (x y : R) :
    C.neg (C.add x y) = C.add (C.neg x) (C.neg y) := by
  have h_sum : C.add (C.add x y) (C.add (C.neg x) (C.neg y)) = C.zero := by
    calc C.add (C.add x y) (C.add (C.neg x) (C.neg y))
      _ = C.add x (C.add y (C.add (C.neg x) (C.neg y))) := C.add_assoc _ _ _
      _ = C.add x (C.add (C.neg x) (C.add y (C.neg y))) := by
            rw [← C.add_assoc y (C.neg x) (C.neg y), C.add_comm y (C.neg x),
                C.add_assoc (C.neg x) y (C.neg y)]
      _ = C.add (C.add x (C.neg x)) (C.add y (C.neg y)) := (C.add_assoc _ _ _).symm
      _ = C.add C.zero C.zero := by rw [C.add_neg_cancel, C.add_neg_cancel]
      _ = C.zero := C.zero_add _
  calc C.neg (C.add x y)
    _ = C.add (C.neg (C.add x y)) C.zero := (C.add_zero _).symm
    _ = C.add (C.neg (C.add x y)) (C.add (C.add x y) (C.add (C.neg x) (C.neg y))) := by rw [h_sum]
    _ = C.add (C.add (C.neg (C.add x y)) (C.add x y)) (C.add (C.neg x) (C.neg y)) :=
          (C.add_assoc _ _ _).symm
    _ = C.add C.zero (C.add (C.neg x) (C.neg y)) := by rw [C.neg_add_cancel]
    _ = C.add (C.neg x) (C.neg y) := C.zero_add _

private theorem b02_cr_opp_lhs {R : Type u} (C : m177_CommRingCore R) (x y : R) :
    C.mul (C.neg x) y = C.neg (C.mul x y) := by
  have h0 : C.mul C.zero y = C.zero := by
    have h1 : C.add (C.mul C.zero y) (C.mul C.zero y) = C.add (C.mul C.zero y) C.zero := by
      rw [← C.right_distrib, C.zero_add, C.add_zero]
    have h2 := congrArg (fun t => C.add (C.neg (C.mul C.zero y)) t) h1
    dsimp at h2
    rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, ← C.add_assoc, C.neg_add_cancel, C.zero_add] at h2
    exact h2
  have h_sum : C.add (C.mul x y) (C.mul (C.neg x) y) = C.zero := by
    rw [← C.right_distrib, C.add_neg_cancel, h0]
  calc C.mul (C.neg x) y
    _ = C.add C.zero (C.mul (C.neg x) y) := (C.zero_add _).symm
    _ = C.add (C.add (C.neg (C.mul x y)) (C.mul x y)) (C.mul (C.neg x) y) := by rw [C.neg_add_cancel]
    _ = C.add (C.neg (C.mul x y)) (C.add (C.mul x y) (C.mul (C.neg x) y)) := C.add_assoc _ _ _
    _ = C.add (C.neg (C.mul x y)) C.zero := by rw [h_sum]
    _ = C.neg (C.mul x y) := C.add_zero _

private theorem b02_cr_mul_neg {R : Type u} (C : m177_CommRingCore R) (x y : R) :
    C.mul x (C.neg y) = C.neg (C.mul x y) := by
  rw [C.mul_comm x (C.neg y), b02_cr_opp_lhs C y x, C.mul_comm y x]

private theorem b02_cr_neg_neg {R : Type u} (C : m177_CommRingCore R) (x : R) :
    C.neg (C.neg x) = x := by
  calc C.neg (C.neg x)
    _ = C.add (C.neg (C.neg x)) C.zero := (C.add_zero _).symm
    _ = C.add (C.neg (C.neg x)) (C.add (C.neg x) x) := by rw [C.neg_add_cancel]
    _ = C.add (C.add (C.neg (C.neg x)) (C.neg x)) x := (C.add_assoc _ _ _).symm
    _ = C.add C.zero x := by rw [C.neg_add_cancel]
    _ = x := C.zero_add _

/-- **Theorem B02.5 (`b02_ring_abcd_det_mul`)**:
    Over ANY commutative ring core `m177_CommRingCore R`, the `2×2` ABCD transmission
    matrix determinant is strictly multiplicative: `det(M₁ M₂) = det(M₁) · det(M₂)`. -/
theorem b02_ring_abcd_det_mul {R : Type u} (C : m177_CommRingCore R)
    (M1 M2 : B02_Mat2 R) :
    b02_matDet C (b02_matMul C M1 M2) = C.mul (b02_matDet C M1) (b02_matDet C M2) := by
  unfold b02_matDet b02_matMul
  -- Helper: (p + q) + -(r + s) with middle rearrangement
  let t1 := C.mul (C.mul M1.a M2.a) (C.mul M1.c M2.b)
  let t2 := C.mul (C.mul M1.a M2.a) (C.mul M1.d M2.d)
  let t3 := C.mul (C.mul M1.b M2.c) (C.mul M1.c M2.b)
  let t4 := C.mul (C.mul M1.b M2.c) (C.mul M1.d M2.d)
  let u1 := C.mul (C.mul M1.a M2.b) (C.mul M1.c M2.a)
  let u2 := C.mul (C.mul M1.a M2.b) (C.mul M1.d M2.c)
  let u3 := C.mul (C.mul M1.b M2.d) (C.mul M1.c M2.a)
  let u4 := C.mul (C.mul M1.b M2.d) (C.mul M1.d M2.c)
  have hswap : ∀ x y z w : R,
      C.mul (C.mul x y) (C.mul z w) = C.mul (C.mul x w) (C.mul z y) := fun x y z w => by
    calc C.mul (C.mul x y) (C.mul z w)
      _ = C.mul x (C.mul y (C.mul z w)) := C.mul_assoc _ _ _
      _ = C.mul x (C.mul z (C.mul y w)) := by
            rw [← C.mul_assoc y z w, C.mul_comm y z, C.mul_assoc z y w]
      _ = C.mul x (C.mul z (C.mul w y)) := by rw [C.mul_comm y w]
      _ = C.mul x (C.mul w (C.mul z y)) := by
            rw [← C.mul_assoc z w y, C.mul_comm z w, C.mul_assoc w z y]
      _ = C.mul (C.mul x w) (C.mul z y) := (C.mul_assoc _ _ _).symm
  have h_eq1 : t1 = u1 := hswap M1.a M2.a M1.c M2.b
  have h_eq4 : t4 = u4 := hswap M1.b M2.c M1.d M2.d
  have h_lhs :
      C.sub
        (C.mul (C.add (C.mul M1.a M2.a) (C.mul M1.b M2.c))
               (C.add (C.mul M1.c M2.b) (C.mul M1.d M2.d)))
        (C.mul (C.add (C.mul M1.a M2.b) (C.mul M1.b M2.d))
               (C.add (C.mul M1.c M2.a) (C.mul M1.d M2.c))) =
      C.add (C.add t2 (C.neg u2)) (C.add (C.neg u3) t3) := by
    rw [C.right_distrib, C.left_distrib, C.left_distrib,
        C.right_distrib, C.left_distrib, C.left_distrib, C.sub_def]
    change C.add (C.add (C.add t1 t2) (C.add t3 t4)) (C.neg (C.add (C.add u1 u2) (C.add u3 u4))) =
           C.add (C.add t2 (C.neg u2)) (C.add (C.neg u3) t3)
    rw [b02_cr_neg_add C, b02_cr_neg_add C, b02_cr_neg_add C, h_eq1, h_eq4]
    -- Cancel u1 with -u1, u4 with -u4, leaving t2 + -u2 + -u3 + t3
    calc C.add (C.add (C.add u1 t2) (C.add t3 u4)) (C.add (C.add (C.neg u1) (C.neg u2)) (C.add (C.neg u3) (C.neg u4)))
      _ = C.add (C.add (C.add u1 (C.neg u1)) (C.add t2 (C.neg u2)))
                (C.add (C.add (C.neg u3) t3) (C.add u4 (C.neg u4))) := by
            -- Group left pair (u1+t2) with (-u1+-u2)
            have hA : ∀ p q r s : R, C.add (C.add p q) (C.add r s) = C.add (C.add p r) (C.add q s) :=
              fun p q r s => by
                calc C.add (C.add p q) (C.add r s)
                  _ = C.add p (C.add q (C.add r s)) := C.add_assoc _ _ _
                  _ = C.add p (C.add (C.add q r) s) := by rw [← C.add_assoc q r s]
                  _ = C.add p (C.add (C.add r q) s) := by rw [C.add_comm q r]
                  _ = C.add p (C.add r (C.add q s)) := by rw [C.add_assoc r q s]
                  _ = C.add (C.add p r) (C.add q s) := (C.add_assoc _ _ _).symm
            rw [hA (C.add u1 t2) (C.add t3 u4) (C.add (C.neg u1) (C.neg u2)) (C.add (C.neg u3) (C.neg u4)),
                hA u1 t2 (C.neg u1) (C.neg u2),
                C.add_comm t3 u4,
                hA u4 t3 (C.neg u3) (C.neg u4),
                C.add_comm (C.add u4 (C.neg u3)) (C.add t3 (C.neg u4))]
            apply congrArg (C.add (C.add (C.add u1 (C.neg u1)) (C.add t2 (C.neg u2))))
            rw [C.add_comm u4 (C.neg u3),
                hA t3 (C.neg u4) (C.neg u3) u4,
                C.add_comm t3 (C.neg u3),
                C.add_comm (C.neg u4) u4]
      _ = C.add (C.add t2 (C.neg u2)) (C.add (C.neg u3) t3) := by
            rw [C.add_neg_cancel, C.add_neg_cancel, C.zero_add, C.add_zero]
  have h_rhs :
      C.mul (C.sub (C.mul M1.a M1.d) (C.mul M1.b M1.c))
            (C.sub (C.mul M2.a M2.d) (C.mul M2.b M2.c)) =
      C.add (C.add t2 (C.neg u2)) (C.add (C.neg u3) t3) := by
    rw [C.sub_def, C.sub_def, C.right_distrib, C.left_distrib, C.left_distrib,
        b02_cr_opp_lhs C, b02_cr_mul_neg C, b02_cr_mul_neg C, b02_cr_opp_lhs C,
        b02_cr_neg_neg C]
    have h1 : C.mul (C.mul M1.a M1.d) (C.mul M2.a M2.d) = t2 := by
      calc C.mul (C.mul M1.a M1.d) (C.mul M2.a M2.d)
        _ = C.mul (C.mul M1.a M2.a) (C.mul M1.d M2.d) := by
              rw [C.mul_assoc, ← C.mul_assoc M1.d M2.a M2.d, C.mul_comm M1.d M2.a,
                  C.mul_assoc M2.a M1.d M2.d, ← C.mul_assoc M1.a M2.a _]
    have h2 : C.mul (C.mul M1.a M1.d) (C.mul M2.b M2.c) = u2 := by
      calc C.mul (C.mul M1.a M1.d) (C.mul M2.b M2.c)
        _ = C.mul (C.mul M1.a M2.b) (C.mul M1.d M2.c) := by
              rw [C.mul_assoc, ← C.mul_assoc M1.d M2.b M2.c, C.mul_comm M1.d M2.b,
                  C.mul_assoc M2.b M1.d M2.c, ← C.mul_assoc M1.a M2.b _]
    have h3 : C.mul (C.mul M1.b M1.c) (C.mul M2.a M2.d) = u3 := by
      calc C.mul (C.mul M1.b M1.c) (C.mul M2.a M2.d)
        _ = C.mul (C.mul M1.b M2.d) (C.mul M1.c M2.a) := by
              rw [C.mul_comm M2.a M2.d, C.mul_assoc, ← C.mul_assoc M1.c M2.d M2.a,
                  C.mul_comm M1.c M2.d, C.mul_assoc M2.d M1.c M2.a, ← C.mul_assoc M1.b M2.d _]
    have h4 : C.mul (C.mul M1.b M1.c) (C.mul M2.b M2.c) = t3 := by
      calc C.mul (C.mul M1.b M1.c) (C.mul M2.b M2.c)
        _ = C.mul (C.mul M1.b M2.c) (C.mul M1.c M2.b) := by
              rw [C.mul_comm M2.b M2.c, C.mul_assoc, ← C.mul_assoc M1.c M2.c M2.b,
                  C.mul_comm M1.c M2.c, C.mul_assoc M2.c M1.c M2.b, ← C.mul_assoc M1.b M2.c _]
    rw [h1, h2, h3, h4]
  exact h_lhs.trans h_rhs.symm

/-- Inverse Clarke transform reconstructing `(a, b, c)` from `(x₀, x_α, x_β)` over any
    `[NonOrderedField K]` with `2⁻¹ = inv2` and `3 = (1+1)+1`. -/
def b02_clarkeInvNoF {K : Type u} [NonOrderedField K] (inv2 x0 xA xB : K) : K × K × K :=
  let three : K := ((1 : K) + 1) + 1
  let mid : K := x0 - inv2 * xA
  let halfDiff : K := (three * inv2) * xB
  (x0 + xA, mid + halfDiff, mid - halfDiff)

/-- **Theorem B02.6 (`b02_universal_clarke_exact_bijection`)**:
    Complete two-sided 3-phase Clarke bijection `(a, b, c) ↔ (x₀, x_α, x_β)` over ANY
    `[NonOrderedField K]` with `6 ≠ 0` (via `2 * inv2 = 1` and `3 * inv3 = 1`),
    directly wiring `b02_clarkeBetaScaledNoF` with zero `√3` extension and zero dead code! -/
theorem b02_universal_clarke_exact_bijection
    {K : Type u} [NonOrderedField K] (inv2 inv3 : K)
    (h2 : ((1 : K) + 1) * inv2 = 1)
    (h3 : (((1 : K) + 1) + 1) * inv3 = 1) :
    (∀ xa xb xc : K,
      b02_clarkeInvNoF inv2
        (b02_clarkeZeroNoF inv3 xa xb xc)
        (b02_clarkeAlphaNoF inv3 xa xb xc)
        (b02_clarkeBetaScaledNoF inv3 xa xb xc) = (xa, xb, xc)) ∧
    (∀ x0 xA xB : K,
      let (xa, xb, xc) := b02_clarkeInvNoF inv2 x0 xA xB
      (b02_clarkeZeroNoF inv3 xa xb xc,
       b02_clarkeAlphaNoF inv3 xa xb xc,
       b02_clarkeBetaScaledNoF inv3 xa xb xc) = (x0, xA, xB)) := by
  let C := univNoFToCommRingCore K
  let two : K := (1 : K) + 1
  let three : K := ((1 : K) + 1) + 1
  have h2_c : C.mul two inv2 = C.one := h2
  have h3_c : C.mul three inv3 = C.one := h3
  have h_inv2_left : ∀ x : K, C.mul inv2 (C.mul two x) = x := fun x => by
    rw [← C.mul_assoc, C.mul_comm inv2 two, h2_c, C.one_mul]
  have h_two_inv2 : ∀ x : K, C.mul two (C.mul inv2 x) = x := fun x => by
    rw [← C.mul_assoc, h2_c, C.one_mul]
  have h_three_inv3 : ∀ x : K, C.mul three (C.mul inv3 x) = x := fun x => by
    rw [← C.mul_assoc, h3_c, C.one_mul]
  have h_inv3_three : ∀ x : K, C.mul inv3 (C.mul three x) = x := fun x => by
    rw [← C.mul_assoc, C.mul_comm inv3 three, h3_c, C.one_mul]
  have h_mul_add_two : ∀ x : K, C.mul two x = C.add x x := fun x => by
    change C.mul (C.add C.one C.one) x = C.add x x
    rw [C.right_distrib, C.one_mul]
  have h_mul_add_three : ∀ x : K, C.mul three x = C.add (C.add x x) x := fun x => by
    change C.mul (C.add (C.add C.one C.one) C.one) x = C.add (C.add x x) x
    rw [C.right_distrib, C.right_distrib, C.one_mul]
  have h_cancel_2 : ∀ x y : K, C.mul two x = C.mul two y → x = y := fun x y h => by
    have h' := congrArg (fun t => C.mul inv2 t) h
    dsimp at h'
    rwa [h_inv2_left, h_inv2_left] at h'
  have h_cancel_3 : ∀ x y : K, C.mul three x = C.mul three y → x = y := fun x y h => by
    have h' := congrArg (fun t => C.mul inv3 t) h
    dsimp at h'
    rwa [h_inv3_three, h_inv3_three] at h'
  constructor
  · intro xa xb xc
    let x0 := b02_clarkeZeroNoF inv3 xa xb xc
    let xA := b02_clarkeAlphaNoF inv3 xa xb xc
    let xB := b02_clarkeBetaScaledNoF inv3 xa xb xc
    have h_a : x0 + xA = xa := b02_universal_clarke_phase_a_reconstruction inv3 h3 xa xb xc
    have h_sum_bc : C.mul two (C.sub x0 (C.mul inv2 xA)) = C.add xb xc := by
      -- 3 * (2 * (x0 - inv2*xA)) = 2 * (3*x0) - 3*xA = 2*(xa+xb+xc) - (2xa-xb-xc) = 3*(xb+xc)
      apply h_cancel_3
      have h3x0 : C.mul three x0 = C.add (C.add xa xb) xc := by
        change C.mul three (C.mul (C.add (C.add xa xb) xc) inv3) = C.add (C.add xa xb) xc
        rw [C.mul_comm (C.add (C.add xa xb) xc) inv3, h_three_inv3]
      have h3xA : C.mul three xA = C.sub (C.sub (C.mul two xa) xb) xc := by
        change C.mul three (C.mul (C.sub (C.sub (C.mul two xa) xb) xc) inv3) =
               C.sub (C.sub (C.mul two xa) xb) xc
        rw [C.mul_comm (C.sub (C.sub (C.mul two xa) xb) xc) inv3, h_three_inv3]
      calc C.mul three (C.mul two (C.sub x0 (C.mul inv2 xA)))
        _ = C.mul three (C.sub (C.mul two x0) (C.mul two (C.mul inv2 xA))) := by
              rw [C.sub_def, C.left_distrib, b02_cr_mul_neg C, ← C.sub_def]
        _ = C.mul three (C.sub (C.mul two x0) xA) := by rw [h_two_inv2]
        _ = C.sub (C.mul two (C.mul three x0)) (C.mul three xA) := by
              rw [C.sub_def, C.left_distrib, b02_cr_mul_neg C, ← C.sub_def,
                  ← C.mul_assoc, C.mul_comm three two, C.mul_assoc]
        _ = C.sub (C.mul two (C.add (C.add xa xb) xc)) (C.sub (C.sub (C.mul two xa) xb) xc) := by
              rw [h3x0, h3xA]
        _ = C.mul three (C.add xb xc) := by
              rw [h_mul_add_two (C.add (C.add xa xb) xc), C.sub_def, C.sub_def, C.sub_def,
                  b02_cr_neg_add C, b02_cr_neg_add C, b02_cr_neg_neg C, b02_cr_neg_neg C,
                  h_mul_add_three (C.add xb xc)]
              let bc : K := C.add xb xc
              have h_2xa : C.mul two xa = C.add xa xa := h_mul_add_two xa
              have hA : ∀ p q r s : K, C.add (C.add p q) (C.add r s) = C.add (C.add p r) (C.add q s) :=
                fun p q r s => by
                  calc C.add (C.add p q) (C.add r s)
                    _ = C.add p (C.add q (C.add r s)) := C.add_assoc _ _ _
                    _ = C.add p (C.add (C.add q r) s) := by rw [← C.add_assoc q r s]
                    _ = C.add p (C.add (C.add r q) s) := by rw [C.add_comm q r]
                    _ = C.add p (C.add r (C.add q s)) := by rw [C.add_assoc r q s]
                    _ = C.add (C.add p r) (C.add q s) := (C.add_assoc _ _ _).symm
              rw [h_2xa, C.add_assoc xa xb xc, C.add_assoc (C.neg (C.add xa xa)) xb xc]
              change C.add (C.add (C.add xa bc) (C.add xa bc)) (C.add (C.neg (C.add xa xa)) bc) =
                     C.add (C.add bc bc) bc
              rw [hA xa bc xa bc, C.add_assoc (C.add xa xa) (C.add bc bc),
                  C.add_comm (C.add bc bc) (C.add (C.neg (C.add xa xa)) bc),
                  ← C.add_assoc (C.add xa xa) (C.add (C.neg (C.add xa xa)) bc),
                  ← C.add_assoc (C.add xa xa) (C.neg (C.add xa xa)) bc,
                  C.add_neg_cancel, C.zero_add, C.add_comm bc (C.add bc bc)]
    have h_diff_bc : C.mul two (C.mul (C.mul three inv2) xB) = C.sub xb xc := by
      calc C.mul two (C.mul (C.mul three inv2) xB)
        _ = C.mul (C.mul two (C.mul inv2 three)) xB := by
              rw [← C.mul_assoc, C.mul_comm three inv2]
        _ = C.mul three xB := by rw [h_two_inv2]
        _ = C.mul three (C.mul (C.sub xb xc) inv3) := rfl
        _ = C.mul (C.sub xb xc) (C.mul three inv3) := by
              rw [C.mul_comm three, C.mul_assoc, C.mul_comm inv3 three]
        _ = C.sub xb xc := by rw [h3_c, C.mul_one]
    have h_b : (x0 - inv2 * xA) + (three * inv2) * xB = xb := by
      apply h_cancel_2
      change C.mul two (C.add (C.sub x0 (C.mul inv2 xA)) (C.mul (C.mul three inv2) xB)) = C.mul two xb
      rw [C.left_distrib, h_sum_bc, h_diff_bc, C.sub_def, C.add_assoc xb xc,
          C.add_comm xc (C.add xb (C.neg xc)), C.add_assoc xb (C.neg xc) xc,
          C.neg_add_cancel, C.add_zero, h_mul_add_two]
    have h_c : (x0 - inv2 * xA) - (three * inv2) * xB = xc := by
      apply h_cancel_2
      change C.mul two (C.sub (C.sub x0 (C.mul inv2 xA)) (C.mul (C.mul three inv2) xB)) = C.mul two xc
      rw [C.sub_def, C.left_distrib, b02_cr_mul_neg C, h_sum_bc, h_diff_bc,
          C.sub_def, b02_cr_neg_add C, b02_cr_neg_neg C]
      calc C.add (C.add xb xc) (C.add (C.neg xb) xc)
        _ = C.add (C.add xb (C.neg xb)) (C.add xc xc) := by
              rw [C.add_assoc, ← C.add_assoc xc (C.neg xb) xc, C.add_comm xc (C.neg xb),
                  C.add_assoc (C.neg xb) xc xc, ← C.add_assoc]
        _ = C.mul two xc := by rw [C.add_neg_cancel, C.zero_add, h_mul_add_two]
    exact Prod.ext h_a (Prod.ext h_b h_c)
  · intro x0 xA xB
    let mid : K := x0 - inv2 * xA
    let hd : K := (three * inv2) * xB
    let xa : K := x0 + xA
    let xb : K := mid + hd
    let xc : K := mid - hd
    have h_bc_sum : C.add xb xc = C.mul two mid := by
      change C.add (C.add mid hd) (C.sub mid hd) = C.mul two mid
      rw [C.sub_def, C.add_assoc, ← C.add_assoc hd mid (C.neg hd),
          C.add_comm hd mid, C.add_assoc mid hd (C.neg hd),
          C.add_neg_cancel, C.add_zero, h_mul_add_two]
    have h_bc_diff : C.sub xb xc = C.mul two hd := by
      change C.sub (C.add mid hd) (C.sub mid hd) = C.mul two hd
      rw [C.sub_def, C.sub_def, b02_cr_neg_add C, b02_cr_neg_neg C,
          C.add_assoc mid hd, ← C.add_assoc hd (C.neg mid) hd,
          C.add_comm hd (C.neg mid), C.add_assoc (C.neg mid) hd hd,
          ← C.add_assoc mid (C.neg mid), C.add_neg_cancel, C.zero_add, h_mul_add_two]
    have h_2mid : C.mul two mid = C.sub (C.mul two x0) xA := by
      change C.mul two (C.sub x0 (C.mul inv2 xA)) = C.sub (C.mul two x0) xA
      rw [C.sub_def, C.left_distrib, b02_cr_mul_neg C, h_two_inv2, ← C.sub_def]
    have h_2hd : C.mul two hd = C.mul three xB := by
      change C.mul two (C.mul (C.mul three inv2) xB) = C.mul three xB
      rw [← C.mul_assoc, C.mul_comm three inv2, h_two_inv2]
    have hz0 : b02_clarkeZeroNoF inv3 xa xb xc = x0 := by
      change C.mul (C.add (C.add xa xb) xc) inv3 = x0
      rw [C.add_assoc xa xb xc, h_bc_sum, h_2mid]
      change C.mul (C.add (C.add x0 xA) (C.sub (C.mul two x0) xA)) inv3 = x0
      rw [C.sub_def, C.add_assoc x0 xA, C.add_comm (C.mul two x0) (C.neg xA),
          ← C.add_assoc xA (C.neg xA) (C.mul two x0), C.add_neg_cancel, C.zero_add]
      have h_3x0 : C.add x0 (C.mul two x0) = C.mul three x0 := by
        rw [h_mul_add_two, h_mul_add_three, C.add_comm x0 (C.add x0 x0)]
      rw [h_3x0, C.mul_comm (C.mul three x0) inv3, h_inv3_three]
    have hzA : b02_clarkeAlphaNoF inv3 xa xb xc = xA := by
      change C.mul (C.sub (C.sub (C.mul two xa) xb) xc) inv3 = xA
      rw [C.sub_def (C.sub (C.mul two xa) xb) xc, C.sub_def (C.mul two xa) xb,
          C.add_assoc (C.mul two xa), ← b02_cr_neg_add C xb xc, ← C.sub_def,
          h_bc_sum, h_2mid]
      change C.mul (C.sub (C.mul two (C.add x0 xA)) (C.sub (C.mul two x0) xA)) inv3 = xA
      rw [C.left_distrib, C.sub_def, C.sub_def, b02_cr_neg_add C, b02_cr_neg_neg C,
          C.add_assoc (C.mul two x0) (C.mul two xA),
          C.add_comm (C.neg (C.mul two x0)) xA,
          ← C.add_assoc (C.mul two xA) xA,
          C.add_comm (C.add (C.mul two xA) xA) (C.neg (C.mul two x0)),
          ← C.add_assoc (C.mul two x0) (C.neg (C.mul two x0)),
          C.add_neg_cancel, C.zero_add]
      have h_3xA : C.add (C.mul two xA) xA = C.mul three xA := by
        rw [h_mul_add_two, h_mul_add_three]
      rw [h_3xA, C.mul_comm (C.mul three xA) inv3, h_inv3_three]
    have hzB : b02_clarkeBetaScaledNoF inv3 xa xb xc = xB := by
      change C.mul (C.sub xb xc) inv3 = xB
      rw [h_bc_diff, h_2hd, C.mul_comm (C.mul three xB) inv3, h_inv3_three]
    exact Prod.ext hz0 (Prod.ext hzA hzB)

end AxiomaticCircuits
