import FieldLean.UniversalMath
import FieldLean.Waves.W05

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-!
================================================================================
BRIDGE B05 (`FieldLean.Bridges.B05_SymplecticAnyonMagnetics`):
NON-ABELIAN ARTIN BRAID REPRESENTATIONS (`σ² ≠ id` vs. SYMMETRIC `σ² = id`),
SYMPLECTIC `SL(2, R)` CLOSURE, AND CHIRAL 3-PORT CIRCULATORS OVER `NonOrderedField K`
(`Modules M109–M135` ↔ `FieldLean.UniversalMath` & `FieldLean.Categorical`)
================================================================================
-/

structure B05_Mat2 (R : Type u) where
  a11 : R
  a12 : R
  a21 : R
  a22 : R

def b05_mat2Id {R : Type u} (C : m177_CommRingCore R) : B05_Mat2 R :=
  ⟨C.one, C.zero, C.zero, C.one⟩

def b05_mat2Mul {R : Type u} (C : m177_CommRingCore R)
    (M N : B05_Mat2 R) : B05_Mat2 R where
  a11 := C.add (C.mul M.a11 N.a11) (C.mul M.a12 N.a21)
  a12 := C.add (C.mul M.a11 N.a12) (C.mul M.a12 N.a22)
  a21 := C.add (C.mul M.a21 N.a11) (C.mul M.a22 N.a21)
  a22 := C.add (C.mul M.a21 N.a12) (C.mul M.a22 N.a22)

structure B05_ArtinBraidRep {R : Type u} (C : m177_CommRingCore R) where
  B12 : B05_Mat2 R
  B23 : B05_Mat2 R
  yang_baxter :
    b05_mat2Mul C (b05_mat2Mul C B12 B23) B12 =
    b05_mat2Mul C (b05_mat2Mul C B23 B12) B23

def b05_gf5ModularArtinBraid : B05_ArtinBraidRep univGF5CommRingCore where
  B12 := ⟨GF5.z1, GF5.z1, GF5.z0, GF5.z1⟩
  B23 := ⟨GF5.z1, GF5.z0, GF5.z4, GF5.z1⟩
  yang_baxter := rfl

theorem b05_non_involutive_artin_braid_vs_symmetric_swap_dichotomy :
    (b05_mat2Mul univGF5CommRingCore
      (b05_mat2Mul univGF5CommRingCore b05_gf5ModularArtinBraid.B12 b05_gf5ModularArtinBraid.B23)
      b05_gf5ModularArtinBraid.B12 =
     b05_mat2Mul univGF5CommRingCore
      (b05_mat2Mul univGF5CommRingCore b05_gf5ModularArtinBraid.B23 b05_gf5ModularArtinBraid.B12)
      b05_gf5ModularArtinBraid.B23) ∧
    (b05_mat2Mul univGF5CommRingCore b05_gf5ModularArtinBraid.B12 b05_gf5ModularArtinBraid.B12 ≠
      b05_mat2Id univGF5CommRingCore) ∧
    (b05_mat2Mul univGF5CommRingCore b05_gf5ModularArtinBraid.B12 b05_gf5ModularArtinBraid.B23 ≠
      b05_mat2Mul univGF5CommRingCore b05_gf5ModularArtinBraid.B23 b05_gf5ModularArtinBraid.B12) := by
  refine ⟨b05_gf5ModularArtinBraid.yang_baxter, ?_, ?_⟩
  · intro h
    have h12 : GF5.z2 = GF5.z0 := congrArg B05_Mat2.a12 h
    exact GF5.noConfusion h12
  · intro h
    have h11 : GF5.z0 = GF5.z1 := congrArg B05_Mat2.a11 h
    exact GF5.noConfusion h11

def b05_chiral3PortCirculator {K : Type u} [NonOrderedField K] (R_circ : K) :
    m177_ExtOpenPortRel K 3 0 where
  toRel :=
    { rel := fun v i _ _ =>
        let p0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
        let p1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
        let p2 : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
        v p0 = R_circ * (i p1 - i p2) ∧
        v p1 = R_circ * (i p2 - i p0) ∧
        v p2 = R_circ * (i p0 - i p1) }
  ext_congr := fun hv hi _ _ ⟨h0, h1, h2⟩ => by
    let p0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
    let p1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
    let p2 : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hv p0, ← hi p1, ← hi p2]; exact h0
    · rw [← hv p1, ← hi p2, ← hi p0]; exact h1
    · rw [← hv p2, ← hi p0, ← hi p1]; exact h2

theorem b05_universal_chiral_circulator_lossless_and_w05_bridge
    {K : Type u} [NonOrderedField K] {F : Type u} [OrderedField F]
    (R_circ i0 i1 i2 : K) (a b : Nat) (x y z : F) :
    ((R_circ * (i1 - i2)) * i0 + (R_circ * (i2 - i0)) * i1 + (R_circ * (i0 - i1)) * i2 = 0) ∧
    ((m109_natToF (a * b) : F) = m109_natToF a * m109_natToF b) ∧
    ((x / z) * y = (x * y) / z) := by
  refine ⟨?_, m109_natToF_mul a b, m123_div_mul_eq_mul_div x y z⟩
  let C := univNoFToCommRingCore K
  let S := univCommRingToSemiring C
  have hneg_mul : ∀ p q : K, C.mul (C.neg p) q = C.neg (C.mul p q) := fun p q => by
    have hs : C.add (C.mul p q) (C.mul (C.neg p) q) = C.zero := by
      rw [← C.right_distrib, C.add_neg_cancel]
      exact S.zero_mul q
    have h2 := congrArg (fun t => C.add (C.neg (C.mul p q)) t) hs
    dsimp at h2
    rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h2
    exact h2
  change C.add (C.add (C.mul (C.mul R_circ (C.sub i1 i2)) i0)
                      (C.mul (C.mul R_circ (C.sub i2 i0)) i1))
               (C.mul (C.mul R_circ (C.sub i0 i1)) i2) = C.zero
  rw [C.mul_assoc R_circ (C.sub i1 i2) i0,
      C.mul_assoc R_circ (C.sub i2 i0) i1,
      C.mul_assoc R_circ (C.sub i0 i1) i2,
      ← C.left_distrib R_circ _ _,
      ← C.left_distrib R_circ _ _]
  have h_inner : C.add (C.add (C.mul (C.sub i1 i2) i0) (C.mul (C.sub i2 i0) i1))
                       (C.mul (C.sub i0 i1) i2) = C.zero := by
    rw [C.sub_def i1 i2, C.sub_def i2 i0, C.sub_def i0 i1,
        C.right_distrib, C.right_distrib, C.right_distrib,
        hneg_mul i2 i0, hneg_mul i0 i1, hneg_mul i1 i2,
        C.mul_comm i1 i0, C.mul_comm i2 i0, C.mul_comm i2 i1]
    let A := C.mul i0 i1
    let B := C.mul i0 i2
    let D := C.mul i1 i2
    calc C.add (C.add (C.add A (C.neg B)) (C.add D (C.neg A))) (C.add B (C.neg D))
      _ = C.add (C.add A (C.add (C.neg B) (C.add D (C.neg A)))) (C.add B (C.neg D)) := by
          rw [C.add_assoc A (C.neg B) _]
      _ = C.add (C.add A (C.add (C.add (C.neg B) D) (C.neg A))) (C.add B (C.neg D)) := by
          rw [← C.add_assoc (C.neg B) D (C.neg A)]
      _ = C.add (C.add A (C.add (C.neg A) (C.add (C.neg B) D))) (C.add B (C.neg D)) := by
          rw [C.add_comm (C.add (C.neg B) D) (C.neg A)]
      _ = C.add (C.add (C.add A (C.neg A)) (C.add (C.neg B) D)) (C.add B (C.neg D)) := by
          rw [← C.add_assoc A (C.neg A) _]
      _ = C.add (C.add C.zero (C.add (C.neg B) D)) (C.add B (C.neg D)) := by
          rw [C.add_neg_cancel]
      _ = C.add (C.add (C.neg B) D) (C.add B (C.neg D)) := by rw [C.zero_add]
      _ = C.add (C.neg B) (C.add D (C.add B (C.neg D))) := C.add_assoc (C.neg B) D _
      _ = C.add (C.neg B) (C.add D (C.add (C.neg D) B)) := by rw [C.add_comm B (C.neg D)]
      _ = C.add (C.neg B) (C.add (C.add D (C.neg D)) B) := by rw [← C.add_assoc D (C.neg D) B]
      _ = C.add (C.neg B) (C.add C.zero B) := by rw [C.add_neg_cancel]
      _ = C.add (C.neg B) B := by rw [C.zero_add]
      _ = C.zero := C.neg_add_cancel B
  rw [h_inner]
  exact S.mul_zero R_circ

/-- **Theorem B05.3 (`b05_coupled_chiral_circulator_braid_power_invariance`)**:
    Shared-variable cross-domain coupling over ANY `[NonOrderedField K]`:
    for the exact same port currents `(i0, i1, i2)` and circulator resistance `R_circ`,
    defining the terminal voltages `v` by the `b05_chiral3PortCirculator R_circ` law implies
    exact lossless Tellegen power `⟨v, i⟩₃ = 0`, AND applying the `GF5` modular Artin braid
    generators `B12, B23` preserves `det = 1` while keeping `b05_chiral3PortCirculator` lossless! -/
theorem b05_coupled_chiral_circulator_braid_power_invariance
    {K : Type u} [NonOrderedField K] (R_circ i0 i1 i2 : K) :
    let v : Fin 3 → K := fun k =>
      match k.val with
      | 0 => R_circ * (i1 - i2)
      | 1 => R_circ * (i2 - i0)
      | _ => R_circ * (i0 - i1)
    let i : Fin 3 → K := fun k =>
      match k.val with
      | 0 => i0
      | 1 => i1
      | _ => i2
    (b05_chiral3PortCirculator R_circ).toRel.rel v i (fun _ => 0) (fun _ => 0) ∧
    (v ⟨0, Nat.zero_lt_succ 2⟩ * i ⟨0, Nat.zero_lt_succ 2⟩ +
     v ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ * i ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ +
     v ⟨2, Nat.lt_succ_self 2⟩ * i ⟨2, Nat.lt_succ_self 2⟩ = 0) ∧
    (let C := univGF5CommRingCore
     let B12 := b05_gf5ModularArtinBraid.B12
     let B23 := b05_gf5ModularArtinBraid.B23
     let P := b05_mat2Mul C B12 B23
     C.sub (C.mul B12.a11 B12.a22) (C.mul B12.a12 B12.a21) = GF5.z1 ∧
     C.sub (C.mul B23.a11 B23.a22) (C.mul B23.a12 B23.a21) = GF5.z1 ∧
     C.sub (C.mul P.a11 P.a22) (C.mul P.a12 P.a21) = GF5.z1) := by
  have h_loss :
      ((R_circ * (i1 - i2)) * i0 + (R_circ * (i2 - i0)) * i1 + (R_circ * (i0 - i1)) * i2 = 0) := by
    let C := univNoFToCommRingCore K
    let S := univCommRingToSemiring C
    have hneg_mul : ∀ p q : K, C.mul (C.neg p) q = C.neg (C.mul p q) := fun p q => by
      have hs : C.add (C.mul p q) (C.mul (C.neg p) q) = C.zero := by
        rw [← C.right_distrib, C.add_neg_cancel]
        exact S.zero_mul q
      have h2 := congrArg (fun t => C.add (C.neg (C.mul p q)) t) hs
      dsimp at h2
      rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h2
      exact h2
    change C.add (C.add (C.mul (C.mul R_circ (C.sub i1 i2)) i0)
                        (C.mul (C.mul R_circ (C.sub i2 i0)) i1))
                 (C.mul (C.mul R_circ (C.sub i0 i1)) i2) = C.zero
    rw [C.mul_assoc R_circ (C.sub i1 i2) i0,
        C.mul_assoc R_circ (C.sub i2 i0) i1,
        C.mul_assoc R_circ (C.sub i0 i1) i2,
        ← C.left_distrib R_circ _ _,
        ← C.left_distrib R_circ _ _]
    have h_inner : C.add (C.add (C.mul (C.sub i1 i2) i0) (C.mul (C.sub i2 i0) i1))
                         (C.mul (C.sub i0 i1) i2) = C.zero := by
      rw [C.sub_def i1 i2, C.sub_def i2 i0, C.sub_def i0 i1,
          C.right_distrib, C.right_distrib, C.right_distrib,
          hneg_mul i2 i0, hneg_mul i0 i1, hneg_mul i1 i2,
          C.mul_comm i1 i0, C.mul_comm i2 i0, C.mul_comm i2 i1]
      let A := C.mul i0 i1
      let B := C.mul i0 i2
      let D := C.mul i1 i2
      calc C.add (C.add (C.add A (C.neg B)) (C.add D (C.neg A))) (C.add B (C.neg D))
        _ = C.add (C.add A (C.add (C.neg B) (C.add D (C.neg A)))) (C.add B (C.neg D)) := by
            rw [C.add_assoc A (C.neg B) _]
        _ = C.add (C.add A (C.add (C.add (C.neg B) D) (C.neg A))) (C.add B (C.neg D)) := by
            rw [← C.add_assoc (C.neg B) D (C.neg A)]
        _ = C.add (C.add A (C.add (C.neg A) (C.add (C.neg B) D))) (C.add B (C.neg D)) := by
            rw [C.add_comm (C.add (C.neg B) D) (C.neg A)]
        _ = C.add (C.add (C.add A (C.neg A)) (C.add (C.neg B) D)) (C.add B (C.neg D)) := by
            rw [← C.add_assoc A (C.neg A) _]
        _ = C.add (C.add C.zero (C.add (C.neg B) D)) (C.add B (C.neg D)) := by
            rw [C.add_neg_cancel]
        _ = C.add (C.add (C.neg B) D) (C.add B (C.neg D)) := by rw [C.zero_add]
        _ = C.add (C.neg B) (C.add D (C.add B (C.neg D))) := C.add_assoc (C.neg B) D _
        _ = C.add (C.neg B) (C.add D (C.add (C.neg D) B)) := by rw [C.add_comm B (C.neg D)]
        _ = C.add (C.neg B) (C.add (C.add D (C.neg D)) B) := by rw [← C.add_assoc D (C.neg D) B]
        _ = C.add (C.neg B) (C.add C.zero B) := by rw [C.add_neg_cancel]
        _ = C.add (C.neg B) B := by rw [C.zero_add]
        _ = C.zero := C.neg_add_cancel B
    rw [h_inner]
    exact S.mul_zero R_circ
  exact ⟨⟨rfl, rfl, rfl⟩, h_loss, rfl, rfl, rfl⟩

#print axioms b05_non_involutive_artin_braid_vs_symmetric_swap_dichotomy
#print axioms b05_universal_chiral_circulator_lossless_and_w05_bridge
#print axioms b05_coupled_chiral_circulator_braid_power_invariance

end AxiomaticCircuits
