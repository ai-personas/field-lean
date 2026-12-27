import FieldLean.WeilJets.LocalRingUnits
import FieldLean.WeilJets.EnsembleZeroDriftJet
import FieldLean.Physics.PhotovoltaicMultisystem
import FieldLean.Topology.HigherDimLinksSheavesFractons

set_option autoImplicit false

namespace AxiomaticCircuits
universe u

/-!
  Cross01 — Chiral Cayley Circulator PV × Weil 2-Jet Isolator Mismatch Leakage
            × 3D Non-Bloch NHSE Skin Gauge
  Composes:
    - `Lift01` (`lift01_jet2_isUnit_iff_val_ne_zero`, `lift01_jet2_mul_inv_cancel`,
                `lift01_gf5_jet2_isUnit_iff`)
    - `Lift09` (`lift09_jtwpa_circulator_isolator_and_jet2_mismatch_leakage`,
                `lift09_ensemble_jet2_zero_sum_sensitivities`)
    - `M190.S01` (`pv_s01_Port3`, `pv_s01_cayleyIPlusA`, `pv_s01_cayleyIMinusA`,
                  `pv_s01_chiralCirculatorS`, `pv_s01_mat3Mul`,
                  `pv_s01_cayley_chiral_circulator_exact_ring`,
                  `pv_s01_gf5_chiral_cayley_circulator_witness`)
    - `M191.T08` & `M191.T18` (`t08_gauge3D`, `t08_applyGauge3D`,
                                `t08_3d_nonbloch_gauge_similarity`,
                                `t08_oblique_facet_skin_switching`,
                                `t08_oblique_facet_gf5_witness`,
                                `t18_hoste_corner_funneling`)
  across `[NonOrderedField K]`, `GF5`, `cotsJet_Jet2 K`, and `cotsJet_Jet2 GF5`.
-/

-- ============================================================================
-- Section 1: Weil 2-Jet Chiral Cayley Circulator & Cold-Sky Mismatch Leakage
-- ============================================================================

/-- Over any commutative ring core `C`, lifting `pv_s01_chiralCirculatorS` to the
    Weil 2-jet ring `JR := disc_ringJet2CommRingCore C` preserves the exact 3-port
    Cayley equation `(I + A) S = I - A`, cyclic transmission, and quadratic norm
    conservation, while coupling port-3 cold-sky reflection perturbation
    `Γ_sky = ⟨0, δ1, δ2⟩` directly through `lift09_jtwpa_circulator_isolator_and_jet2_mismatch_leakage`
    to yield the exact photovoltaic back-reemission leakage jet on port 1. -/
theorem cross01_jet2_chiral_cayley_circulator_and_leakage {R : Type u}
    (C : smc_CommRingCore R) (h10 : C.one ≠ C.zero)
    (a1 a2 δ1 δ2 : R) (a2_j : cotsJet_Jet2 R) :
    let JR := disc_ringJet2CommRingCore C
    let S := pv_s01_chiralCirculatorS JR
    let Γ_sky : cotsJet_Jet2 R := cotsJet_Jet2.mk C.zero δ1 δ2
    let b1_leak := JR.mul (S pv_s01_Port3.p1 pv_s01_Port3.p3) (JR.mul Γ_sky a2_j)
    (∀ i j : pv_s01_Port3,
      pv_s01_mat3Mul JR (pv_s01_cayleyIPlusA JR) S i j = pv_s01_cayleyIMinusA JR i j) ∧
    S pv_s01_Port3.p2 pv_s01_Port3.p1 = JR.one ∧
    S pv_s01_Port3.p1 pv_s01_Port3.p2 = JR.zero ∧
    S pv_s01_Port3.p2 pv_s01_Port3.p1 ≠ S pv_s01_Port3.p1 pv_s01_Port3.p2 ∧
    (∀ u1 u2 u3 : cotsJet_Jet2 R,
      JR.add (JR.add (JR.mul u3 u3) (JR.mul u1 u1)) (JR.mul u2 u2) =
        JR.add (JR.add (JR.mul u1 u1) (JR.mul u2 u2)) (JR.mul u3 u3)) ∧
    ((JR.mul Γ_sky Γ_sky).val = C.zero ∧
     (JR.mul Γ_sky Γ_sky).d1 = C.zero ∧
     (JR.mul Γ_sky Γ_sky).d2 = C.mul δ1 δ1 ∧
     JR.mul (JR.mul Γ_sky Γ_sky) Γ_sky = JR.zero) ∧
    b1_leak.val = C.zero ∧
    b1_leak.d1 = C.mul δ1 a2_j.val ∧
    b1_leak.d2 = C.add (C.mul δ1 a2_j.d1) (C.mul δ2 a2_j.val) := by
  let JR := disc_ringJet2CommRingCore C
  let Γ_sky : cotsJet_Jet2 R := cotsJet_Jet2.mk C.zero δ1 δ2
  have hS := pv_s01_cayley_chiral_circulator_exact_ring JR
  have hL := lift09_jtwpa_circulator_isolator_and_jet2_mismatch_leakage C a1 a2 δ1 δ2 a2_j
  have hne : pv_s01_chiralCirculatorS JR pv_s01_Port3.p2 pv_s01_Port3.p1 ≠
      pv_s01_chiralCirculatorS JR pv_s01_Port3.p1 pv_s01_Port3.p2 := by
    intro h
    have hv : (pv_s01_chiralCirculatorS JR pv_s01_Port3.p2 pv_s01_Port3.p1).val =
        (pv_s01_chiralCirculatorS JR pv_s01_Port3.p1 pv_s01_Port3.p2).val :=
      congrArg FieldLean.Core.UJet2.val h
    exact h10 hv
  have hmz : ∀ x : R, C.mul x C.zero = C.zero := (univCommRingToSemiring C).mul_zero
  have hzm : ∀ x : R, C.mul C.zero x = C.zero := (univCommRingToSemiring C).zero_mul
  have hΓ2_val : (JR.mul Γ_sky Γ_sky).val = C.zero := by
    change C.mul C.zero C.zero = C.zero
    exact hzm C.zero
  have hΓ2_d1 : (JR.mul Γ_sky Γ_sky).d1 = C.zero := by
    change C.add (C.mul C.zero δ1) (C.mul δ1 C.zero) = C.zero
    rw [hzm δ1, hmz δ1, C.add_zero]
  have hΓ2_d2 : (JR.mul Γ_sky Γ_sky).d2 = C.mul δ1 δ1 := by
    change C.add (C.add (C.mul C.zero δ2) (C.mul δ1 δ1)) (C.mul δ2 C.zero) = C.mul δ1 δ1
    rw [hzm δ2, hmz δ2, C.zero_add, C.add_zero]
  have hΓ3_zero : JR.mul (JR.mul Γ_sky Γ_sky) Γ_sky = JR.zero := by
    change cotsJet_Jet2.mk
      (C.mul (JR.mul Γ_sky Γ_sky).val C.zero)
      (C.add (C.mul (JR.mul Γ_sky Γ_sky).val δ1) (C.mul (JR.mul Γ_sky Γ_sky).d1 C.zero))
      (C.add (C.add (C.mul (JR.mul Γ_sky Γ_sky).val δ2) (C.mul (JR.mul Γ_sky Γ_sky).d1 δ1))
             (C.mul (JR.mul Γ_sky Γ_sky).d2 C.zero)) =
      cotsJet_Jet2.mk C.zero C.zero C.zero
    rw [hΓ2_val, hΓ2_d1, hΓ2_d2, hzm C.zero, hzm δ1, hzm δ2, hmz (C.mul δ1 δ1), C.add_zero, C.add_zero]
  have hleak_eq :
      JR.mul (pv_s01_chiralCirculatorS JR pv_s01_Port3.p1 pv_s01_Port3.p3)
        (JR.mul (cotsJet_Jet2.mk C.zero δ1 δ2) a2_j) =
      JR.mul (cotsJet_Jet2.mk C.zero δ1 δ2) a2_j := by
    change JR.mul JR.one (JR.mul (cotsJet_Jet2.mk C.zero δ1 δ2) a2_j) =
      JR.mul (cotsJet_Jet2.mk C.zero δ1 δ2) a2_j
    exact JR.one_mul _
  refine ⟨hS.1, hS.2.1, hS.2.2.1, hne, hS.2.2.2.2.2,
          ⟨hΓ2_val, hΓ2_d1, hΓ2_d2, hΓ3_zero⟩, ?_, ?_, ?_⟩
  · rw [hleak_eq]; exact hL.2.1
  · rw [hleak_eq]; exact hL.2.2.1
  · rw [hleak_eq]; exact hL.2.2.2

/-- Concrete `cotsJet_Jet2 GF5` specialization linking `pv_s01_gf5_chiral_cayley_circulator_witness`,
    `lift01_gf5_jet2_isUnit_iff`, and `cross01_jet2_chiral_cayley_circulator_and_leakage`:
    forward transmission `S p2 p1` is an invertible 2-jet unit, reverse isolation `S p1 p2` is
    non-invertible, and cold-sky mismatch `Γ_sky = ⟨0, 2, 3⟩` into `a2_j = ⟨4, 1, 2⟩` leaks
    `⟨0, 3, 4⟩` onto port 1. -/
theorem cross01_gf5_jet2_chiral_cayley_nonreciprocal_leakage :
    let JR := disc_ringJet2CommRingCore univGF5CommRingCore
    let S := pv_s01_chiralCirculatorS JR
    let Γ_sky : cotsJet_Jet2 GF5 := cotsJet_Jet2.mk GF5.z0 GF5.z2 GF5.z3
    let a2_j : cotsJet_Jet2 GF5 := cotsJet_Jet2.mk GF5.z4 GF5.z1 GF5.z2
    let b1_leak := JR.mul (S pv_s01_Port3.p1 pv_s01_Port3.p3) (JR.mul Γ_sky a2_j)
    (∀ i j : pv_s01_Port3,
      pv_s01_mat3Mul JR (pv_s01_cayleyIPlusA JR) S i j = pv_s01_cayleyIMinusA JR i j) ∧
    (∃ v : cotsJet_Jet2 GF5,
      cotsJet_mulJet2 (S pv_s01_Port3.p2 pv_s01_Port3.p1) v = cotsJet_oneJet2 ∧
      cotsJet_mulJet2 v (S pv_s01_Port3.p2 pv_s01_Port3.p1) = cotsJet_oneJet2) ∧
    ¬(∃ v : cotsJet_Jet2 GF5,
      cotsJet_mulJet2 (S pv_s01_Port3.p1 pv_s01_Port3.p2) v = cotsJet_oneJet2 ∧
      cotsJet_mulJet2 v (S pv_s01_Port3.p1 pv_s01_Port3.p2) = cotsJet_oneJet2) ∧
    S pv_s01_Port3.p2 pv_s01_Port3.p1 ≠ S pv_s01_Port3.p1 pv_s01_Port3.p2 ∧
    b1_leak = cotsJet_Jet2.mk GF5.z0 GF5.z3 GF5.z4 := by
  let JR := disc_ringJet2CommRingCore univGF5CommRingCore
  have h10 : GF5.z1 ≠ GF5.z0 := by intro h; cases h
  have hbase := cross01_jet2_chiral_cayley_circulator_and_leakage
    univGF5CommRingCore h10 GF5.z1 GF5.z4 GF5.z2 GF5.z3
    (cotsJet_Jet2.mk GF5.z4 GF5.z1 GF5.z2)
  have hunit_fwd :
      ∃ v : cotsJet_Jet2 GF5,
        cotsJet_mulJet2 (pv_s01_chiralCirculatorS JR pv_s01_Port3.p2 pv_s01_Port3.p1) v =
          cotsJet_oneJet2 ∧
        cotsJet_mulJet2 v (pv_s01_chiralCirculatorS JR pv_s01_Port3.p2 pv_s01_Port3.p1) =
          cotsJet_oneJet2 := by
    apply (lift01_gf5_jet2_isUnit_iff _).mpr
    exact h10
  have hnonunit_rev :
      ¬(∃ v : cotsJet_Jet2 GF5,
        cotsJet_mulJet2 (pv_s01_chiralCirculatorS JR pv_s01_Port3.p1 pv_s01_Port3.p2) v =
          cotsJet_oneJet2 ∧
        cotsJet_mulJet2 v (pv_s01_chiralCirculatorS JR pv_s01_Port3.p1 pv_s01_Port3.p2) =
          cotsJet_oneJet2) := by
    intro h
    exact (lift01_gf5_jet2_isUnit_iff _).mp h rfl
  refine ⟨hbase.1, hunit_fwd, hnonunit_rev, hbase.2.2.2.1, rfl⟩

-- ============================================================================
-- Section 2: 3D Non-Bloch NHSE Oblique (1,1,1) Gauge First-Order Skin Drift
-- ============================================================================

private theorem cross01_pow_val_one {R : Type u} (C : smc_CommRingCore R)
    (u : cotsJet_Jet2 R) (hv : u.val = C.one) :
    ∀ m : Nat, (t08_pow (disc_ringJet2CommRingCore C) u m).val = C.one
  | 0 => rfl
  | m + 1 => by
    change C.mul (t08_pow (disc_ringJet2CommRingCore C) u m).val u.val = C.one
    rw [hv, cross01_pow_val_one C u hv m, C.mul_one]

private theorem cross01_pow_d1_zero {R : Type u} (C : smc_CommRingCore R)
    (u : cotsJet_Jet2 R) (hv : u.val = C.one) (hd1 : u.d1 = C.zero) :
    ∀ m : Nat, (t08_pow (disc_ringJet2CommRingCore C) u m).d1 = C.zero
  | 0 => rfl
  | m + 1 => by
    have ih := cross01_pow_d1_zero C u hv hd1 m
    change C.add (C.mul (t08_pow (disc_ringJet2CommRingCore C) u m).val u.d1)
                 (C.mul (t08_pow (disc_ringJet2CommRingCore C) u m).d1 u.val) = C.zero
    rw [hv, hd1, ih, cross01_pow_val_one C u hv m, C.one_mul, C.zero_add, C.mul_one]

private theorem cross01_pow_mul_distrib {R : Type u} (C : smc_CommRingCore R) (a b : R) :
    ∀ m : Nat, C.mul (t08_pow C a m) (t08_pow C b m) = t08_pow C (C.mul a b) m
  | 0 => C.one_mul C.one
  | m + 1 => by
    change C.mul (C.mul (t08_pow C a m) a) (C.mul (t08_pow C b m) b) =
           C.mul (t08_pow C (C.mul a b) m) (C.mul a b)
    rw [← cross01_pow_mul_distrib C a b m]
    calc
      C.mul (C.mul (t08_pow C a m) a) (C.mul (t08_pow C b m) b)
        = C.mul (t08_pow C a m) (C.mul a (C.mul (t08_pow C b m) b)) := C.mul_assoc _ _ _
      _ = C.mul (t08_pow C a m) (C.mul (C.mul a (t08_pow C b m)) b) := by
            rw [← C.mul_assoc a (t08_pow C b m) b]
      _ = C.mul (t08_pow C a m) (C.mul (C.mul (t08_pow C b m) a) b) := by
            rw [C.mul_comm a (t08_pow C b m)]
      _ = C.mul (t08_pow C a m) (C.mul (t08_pow C b m) (C.mul a b)) := by rw [C.mul_assoc]
      _ = C.mul (C.mul (t08_pow C a m) (t08_pow C b m)) (C.mul a b) := (C.mul_assoc _ _ _).symm

/-- Over any `[NonOrderedField K]` with 2-jet ring `JR := disc_ringJet2CommRingCore (univNoFToCommRingCore K)`,
    trace-balanced 3D skin factors `rx = ⟨1, αx, βx⟩`, `ry = ⟨1, αy, βy⟩`, `rz = ⟨1, αz, βz⟩`
    satisfying `αx + αy + αz = 0` are all invertible 2-jet units (`lift01_jet2_isUnit_iff_val_ne_zero`),
    satisfy exact 3D Non-Bloch gauge similarity (`t08_3d_nonbloch_gauge_similarity`), annihilate
    first-order skin drift along the entire `(1,1,1)` oblique diagonal (`val = 1 ∧ d1 = 0` for all `m`),
    and leave corner `(1,0,0)` carrying uncancelled first-order funneling `d1 = αx`. -/
theorem cross01_nhse_jet2_oblique_first_order_shielding (K : Type u) [NonOrderedField K]
    (αx αy αz βx βy βz : K) (hbal : αx + αy + αz = 0) :
    let C := univNoFToCommRingCore K
    let JR := disc_ringJet2CommRingCore C
    let rx : cotsJet_Jet2 K := cotsJet_Jet2.mk 1 αx βx
    let ry : cotsJet_Jet2 K := cotsJet_Jet2.mk 1 αy βy
    let rz : cotsJet_Jet2 K := cotsJet_Jet2.mk 1 αz βz
    let p := JR.mul (JR.mul rx ry) rz
    (cotsJet_mulJet2 rx (cotsJet_invJet2 rx) = cotsJet_oneJet2 ∧
     cotsJet_mulJet2 ry (cotsJet_invJet2 ry) = cotsJet_oneJet2 ∧
     cotsJet_mulJet2 rz (cotsJet_invJet2 rz) = cotsJet_oneJet2) ∧
    (∀ (v : Nat → Nat → Nat → cotsJet_Jet2 K) (sx sy sz : cotsJet_Jet2 K)
       (Nx Ny Nz : Nat) (ψ : Nat → Nat → Nat → cotsJet_Jet2 K) (i j k : Nat),
      t08_stencil3D JR v
        (JR.mul sx rx) (JR.mul sx (cotsJet_invJet2 rx))
        (JR.mul sy ry) (JR.mul sy (cotsJet_invJet2 ry))
        (JR.mul sz rz) (JR.mul sz (cotsJet_invJet2 rz))
        Nx Ny Nz (t08_applyGauge3D JR rx ry rz ψ) i j k =
      JR.mul (t08_gauge3D JR rx ry rz i j k)
        (t08_stencil3D JR v sx sx sy sy sz sz Nx Ny Nz ψ i j k)) ∧
    p.val = 1 ∧
    p.d1 = 0 ∧
    (∀ m : Nat, (t08_gauge3D JR rx ry rz m m m).val = 1 ∧
                (t08_gauge3D JR rx ry rz m m m).d1 = 0) ∧
    (t08_gauge3D JR rx ry rz 1 0 0).d1 = αx := by
  let C := univNoFToCommRingCore K
  let JR := disc_ringJet2CommRingCore C
  let rx : cotsJet_Jet2 K := cotsJet_Jet2.mk 1 αx βx
  let ry : cotsJet_Jet2 K := cotsJet_Jet2.mk 1 αy βy
  let rz : cotsJet_Jet2 K := cotsJet_Jet2.mk 1 αz βz
  have h10 : (1 : K) ≠ 0 := fun h => NonOrderedField.zero_ne_one h.symm
  have hix : cotsJet_mulJet2 rx (cotsJet_invJet2 rx) = cotsJet_oneJet2 :=
    lift01_jet2_mul_inv_cancel h10
  have hiy : cotsJet_mulJet2 ry (cotsJet_invJet2 ry) = cotsJet_oneJet2 :=
    lift01_jet2_mul_inv_cancel h10
  have hiz : cotsJet_mulJet2 rz (cotsJet_invJet2 rz) = cotsJet_oneJet2 :=
    lift01_jet2_mul_inv_cancel h10
  have hsim : ∀ (v : Nat → Nat → Nat → cotsJet_Jet2 K) (sx sy sz : cotsJet_Jet2 K)
      (Nx Ny Nz : Nat) (ψ : Nat → Nat → Nat → cotsJet_Jet2 K) (i j k : Nat),
      t08_stencil3D JR v
        (JR.mul sx rx) (JR.mul sx (cotsJet_invJet2 rx))
        (JR.mul sy ry) (JR.mul sy (cotsJet_invJet2 ry))
        (JR.mul sz rz) (JR.mul sz (cotsJet_invJet2 rz))
        Nx Ny Nz (t08_applyGauge3D JR rx ry rz ψ) i j k =
      JR.mul (t08_gauge3D JR rx ry rz i j k)
        (t08_stencil3D JR v sx sx sy sy sz sz Nx Ny Nz ψ i j k) :=
    fun v sx sy sz Nx Ny Nz ψ i j k =>
      t08_3d_nonbloch_gauge_similarity JR v sx sy sz rx (cotsJet_invJet2 rx)
        ry (cotsJet_invJet2 ry) rz (cotsJet_invJet2 rz) hix hiy hiz Nx Ny Nz ψ i j k
  have hp_val : (JR.mul (JR.mul rx ry) rz).val = 1 := by
    change C.mul (C.mul C.one C.one) C.one = C.one
    rw [C.mul_one, C.mul_one]
  have hp_d1 : (JR.mul (JR.mul rx ry) rz).d1 = 0 := by
    change C.add (C.mul (C.mul C.one C.one) αz)
                 (C.mul (C.add (C.mul C.one αy) (C.mul αx C.one)) C.one) = C.zero
    rw [C.one_mul, C.one_mul, C.one_mul, C.mul_one, C.mul_one]
    rw [C.add_comm αz (C.add αy αx)]
    rw [C.add_comm αy αx]
    exact hbal
  have hdiag : ∀ m : Nat,
      (t08_gauge3D JR rx ry rz m m m).val = 1 ∧
      (t08_gauge3D JR rx ry rz m m m).d1 = 0 := by
    intro m
    have hpow_eq : t08_gauge3D JR rx ry rz m m m = t08_pow JR (JR.mul (JR.mul rx ry) rz) m := by
      change JR.mul (JR.mul (t08_pow JR rx m) (t08_pow JR ry m)) (t08_pow JR rz m) =
             t08_pow JR (JR.mul (JR.mul rx ry) rz) m
      rw [cross01_pow_mul_distrib JR rx ry m, cross01_pow_mul_distrib JR (JR.mul rx ry) rz m]
    rw [hpow_eq]
    exact ⟨cross01_pow_val_one C _ hp_val m, cross01_pow_d1_zero C _ hp_val hp_d1 m⟩
  have hcorner : (t08_gauge3D JR rx ry rz 1 0 0).d1 = αx := by
    have h100 : t08_gauge3D JR rx ry rz 1 0 0 = rx := by
      change JR.mul (JR.mul (JR.mul JR.one rx) JR.one) JR.one = rx
      rw [JR.one_mul, JR.mul_one, JR.mul_one]
    rw [h100]
  exact ⟨⟨hix, hiy, hiz⟩, hsim, hp_val, hp_d1, hdiag, hcorner⟩

/-- Concrete `cotsJet_Jet2 GF5` oblique `(1,1,1)` skin gauge witness with trace-balanced
    factors `rx = ⟨1, 1, 0⟩`, `ry = ⟨1, 2, 0⟩`, `rz = ⟨1, 2, 0⟩` (`1 + 2 + 2 = 0 mod 5`):
    the diagonal product collapses to `⟨1, 0, 3⟩` (first-order drift annihilated, second-order
    curvature preserved), corner `(1, 0, 0)` carries `.d1 = 1 ≠ 0`, and `t08_oblique_facet_gf5_witness`
    + `t18_hoste_corner_funneling` ground the exact finite-field corner funneling. -/
theorem cross01_gf5_jet2_oblique_skin_vs_hoste_corner_witness :
    let JR := disc_ringJet2CommRingCore univGF5CommRingCore
    let rx : cotsJet_Jet2 GF5 := cotsJet_Jet2.mk GF5.z1 GF5.z1 GF5.z0
    let ry : cotsJet_Jet2 GF5 := cotsJet_Jet2.mk GF5.z1 GF5.z2 GF5.z0
    let rz : cotsJet_Jet2 GF5 := cotsJet_Jet2.mk GF5.z1 GF5.z2 GF5.z0
    let p := JR.mul (JR.mul rx ry) rz
    p = cotsJet_Jet2.mk GF5.z1 GF5.z0 GF5.z3 ∧
    p.d2 ≠ GF5.z0 ∧
    (∀ m : Nat, (t08_gauge3D JR rx ry rz m m m).val = GF5.z1 ∧
                (t08_gauge3D JR rx ry rz m m m).d1 = GF5.z0) ∧
    (t08_gauge3D JR rx ry rz 1 0 0).d1 = GF5.z1 ∧
    (∀ i j k : Nat,
      (GF5.z2 * GF5.z2 * GF5.z4 = GF5.z1 ∧ GF5.z2 ≠ GF5.z1) ∧
      t18_hoste_psiA GF5.z1 GF5.z1 GF5.z1 GF5.z1 GF5.z2 i j (k + 1) =
        GF5.z2 * t18_hoste_psiA GF5.z1 GF5.z1 GF5.z1 GF5.z1 GF5.z2 i j k) := by
  have hbal : (GF5.z1 : GF5) + GF5.z2 + GF5.z2 = GF5.z0 := rfl
  have hsh := cross01_nhse_jet2_oblique_first_order_shielding
    GF5 GF5.z1 GF5.z2 GF5.z2 GF5.z0 GF5.z0 GF5.z0 hbal
  let JG := disc_ringJet2CommRingCore univGF5CommRingCore
  have hp : JG.mul (JG.mul (cotsJet_Jet2.mk GF5.z1 GF5.z1 GF5.z0)
                          (cotsJet_Jet2.mk GF5.z1 GF5.z2 GF5.z0))
                   (cotsJet_Jet2.mk GF5.z1 GF5.z2 GF5.z0) =
      cotsJet_Jet2.mk GF5.z1 GF5.z0 GF5.z3 := rfl
  have hpd2 : (cotsJet_Jet2.mk GF5.z1 GF5.z0 GF5.z3).d2 ≠ GF5.z0 := by
    intro h; cases h
  have hhoste : ∀ i j k : Nat,
      t18_hoste_psiA GF5.z1 GF5.z1 GF5.z1 GF5.z1 GF5.z2 i j (k + 1) =
        GF5.z2 * t18_hoste_psiA GF5.z1 GF5.z1 GF5.z1 GF5.z1 GF5.z2 i j k := by
    intro i j k
    have h10 : (GF5.z1 : GF5) ≠ NonOrderedField.zero := by intro h; cases h
    have h23 : (GF5.z2 : GF5) * GF5.z3 = NonOrderedField.one := rfl
    exact (t18_hoste_corner_funneling GF5.z1 GF5.z1 GF5.z1 GF5.z1 GF5.z2 GF5.z3
      h10 h10 h23 i j k).2.2.2.1
  refine ⟨hp, hpd2, hsh.2.2.2.2.1, hsh.2.2.2.2.2,
          fun i j k => ⟨⟨rfl, fun h => GF5.noConfusion h⟩, hhoste i j k⟩⟩

-- ============================================================================
-- Section 3: Master Cross-Domain Synthesis Theorem
-- ============================================================================

/-- Master synthesis uniting `[NonOrderedField K]`, `GF5`, `cotsJet_Jet2 K`, and
    `cotsJet_Jet2 GF5` across `Lift01`, `Lift09`, `M190.S01`, `M191.T08`, and `M191.T18`. -/
theorem cross01_master_synthesis (K : Type u) [NonOrderedField K]
    (a1 a2 δ1 δ2 : K) (a2_j : cotsJet_Jet2 K)
    (αx αy αz βx βy βz : K) (hbal : αx + αy + αz = 0) :
    let CK := univNoFToCommRingCore K
    let JK := disc_ringJet2CommRingCore CK
    let SK := pv_s01_chiralCirculatorS JK
    let b1K := JK.mul (SK pv_s01_Port3.p1 pv_s01_Port3.p3)
                      (JK.mul (cotsJet_Jet2.mk CK.zero δ1 δ2) a2_j)
    let JG := disc_ringJet2CommRingCore univGF5CommRingCore
    let rxK : cotsJet_Jet2 K := cotsJet_Jet2.mk 1 αx βx
    let ryK : cotsJet_Jet2 K := cotsJet_Jet2.mk 1 αy βy
    let rzK : cotsJet_Jet2 K := cotsJet_Jet2.mk 1 αz βz
    -- (1) Generic 2-jet Cayley circulator + cold-sky mismatch leakage
    (SK pv_s01_Port3.p2 pv_s01_Port3.p1 ≠ SK pv_s01_Port3.p1 pv_s01_Port3.p2 ∧
     b1K.val = CK.zero ∧
     b1K.d1 = CK.mul δ1 a2_j.val ∧
     b1K.d2 = CK.add (CK.mul δ1 a2_j.d1) (CK.mul δ2 a2_j.val)) ∧
    -- (2) Concrete GF5 2-jet Cayley non-reciprocity + unit dichotomy + leakage
    (pv_s01_chiralCirculatorS JG pv_s01_Port3.p2 pv_s01_Port3.p1 ≠
       pv_s01_chiralCirculatorS JG pv_s01_Port3.p1 pv_s01_Port3.p2 ∧
     JG.mul (pv_s01_chiralCirculatorS JG pv_s01_Port3.p1 pv_s01_Port3.p3)
            (JG.mul (cotsJet_Jet2.mk GF5.z0 GF5.z2 GF5.z3)
                    (cotsJet_Jet2.mk GF5.z4 GF5.z1 GF5.z2)) =
       cotsJet_Jet2.mk GF5.z0 GF5.z3 GF5.z4) ∧
    -- (3) Generic 3D NHSE oblique (1,1,1) first-order drift annihilation vs corner funneling
    ((∀ m : Nat, (t08_gauge3D JK rxK ryK rzK m m m).val = 1 ∧
                 (t08_gauge3D JK rxK ryK rzK m m m).d1 = 0) ∧
     (t08_gauge3D JK rxK ryK rzK 1 0 0).d1 = αx) ∧
    -- (4) Concrete GF5 2-jet oblique witness + Hoste corner funneling
    (JG.mul (JG.mul (cotsJet_Jet2.mk GF5.z1 GF5.z1 GF5.z0)
                    (cotsJet_Jet2.mk GF5.z1 GF5.z2 GF5.z0))
            (cotsJet_Jet2.mk GF5.z1 GF5.z2 GF5.z0) = cotsJet_Jet2.mk GF5.z1 GF5.z0 GF5.z3 ∧
     (∀ i j k : Nat,
       t18_hoste_psiA GF5.z1 GF5.z1 GF5.z1 GF5.z1 GF5.z2 i j (k + 1) =
         GF5.z2 * t18_hoste_psiA GF5.z1 GF5.z1 GF5.z1 GF5.z1 GF5.z2 i j k)) := by
  have h10 : (univNoFToCommRingCore K).one ≠ (univNoFToCommRingCore K).zero :=
    fun h => NonOrderedField.zero_ne_one h.symm
  have h1 := cross01_jet2_chiral_cayley_circulator_and_leakage
    (univNoFToCommRingCore K) h10 a1 a2 δ1 δ2 a2_j
  have h2 := cross01_gf5_jet2_chiral_cayley_nonreciprocal_leakage
  have h3 := cross01_nhse_jet2_oblique_first_order_shielding K αx αy αz βx βy βz hbal
  have h4 := cross01_gf5_jet2_oblique_skin_vs_hoste_corner_witness
  rcases h1 with ⟨_, _, _, h1_4, _, _, h1_7, h1_8, h1_9⟩
  exact ⟨⟨h1_4, h1_7, h1_8, h1_9⟩,
         ⟨h2.2.2.2.1, h2.2.2.2.2⟩,
         ⟨h3.2.2.2.2.1, h3.2.2.2.2.2⟩,
         ⟨h4.1, fun i j k => (h4.2.2.2.2 i j k).2⟩⟩

-- ============================================================================
-- Zero-Axiom Audit on Every Public Theorem
-- ============================================================================


end AxiomaticCircuits
