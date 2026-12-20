import FieldLean.Emergent.Lift01
import FieldLean.Emergent.Lift09
import FieldLean.Frontier.M190
import FieldLean.Frontier.M191

set_option autoImplicit false

namespace AxiomaticCircuits
universe u

/-!
  Cross01 — Chiral Cayley Circulator PV × Weil 2-Jet Isolator Mismatch Leakage
            × 3D Non-Bloch NHSE Skin Gauge
  Composes:
    - `Lift01` (`lift01_jet2_isUnit_iff_val_ne_zero`, `lift01_jet2_mul_inv_cancel`,
                `lift01_gf5_jet2_isUnit_iff`)
    - `Lift09` (`lift09_m116_circulator_isolator_and_jet2_mismatch_leakage`,
                `lift09_ensemble_jet2_zero_sum_sensitivities`)
    - `M190.S01` (`m190_s01_Port3`, `m190_s01_cayleyIPlusA`, `m190_s01_cayleyIMinusA`,
                  `m190_s01_chiralCirculatorS`, `m190_s01_mat3Mul`,
                  `m190_s01_cayley_chiral_circulator_exact_ring`,
                  `m190_s01_gf5_chiral_cayley_circulator_witness`)
    - `M191.T08` & `M191.T18` (`t08_gauge3D`, `t08_applyGauge3D`,
                                `t08_3d_nonbloch_gauge_similarity`,
                                `t08_oblique_facet_skin_switching`,
                                `t08_oblique_facet_gf5_witness`,
                                `t18_hoste_corner_funneling`)
  across `[NonOrderedField K]`, `GF5`, `m186d_Jet2 K`, and `m186d_Jet2 GF5`.
-/

-- ============================================================================
-- Section 1: Weil 2-Jet Chiral Cayley Circulator & Cold-Sky Mismatch Leakage
-- ============================================================================

/-- Over any commutative ring core `C`, lifting `m190_s01_chiralCirculatorS` to the
    Weil 2-jet ring `JR := disc_ringJet2CommRingCore C` preserves the exact 3-port
    Cayley equation `(I + A) S = I - A`, cyclic transmission, and quadratic norm
    conservation, while coupling port-3 cold-sky reflection perturbation
    `Γ_sky = ⟨0, δ1, δ2⟩` directly through `lift09_m116_circulator_isolator_and_jet2_mismatch_leakage`
    to yield the exact photovoltaic back-reemission leakage jet on port 1. -/
theorem cross01_jet2_chiral_cayley_circulator_and_leakage {R : Type u}
    (C : m177_CommRingCore R) (h10 : C.one ≠ C.zero)
    (a1 a2 δ1 δ2 : R) (a2_j : m186d_Jet2 R) :
    let JR := disc_ringJet2CommRingCore C
    let S := m190_s01_chiralCirculatorS JR
    let Γ_sky : m186d_Jet2 R := m186d_Jet2.mk C.zero δ1 δ2
    let b1_leak := JR.mul (S m190_s01_Port3.p1 m190_s01_Port3.p3) (JR.mul Γ_sky a2_j)
    (∀ i j : m190_s01_Port3,
      m190_s01_mat3Mul JR (m190_s01_cayleyIPlusA JR) S i j = m190_s01_cayleyIMinusA JR i j) ∧
    S m190_s01_Port3.p2 m190_s01_Port3.p1 = JR.one ∧
    S m190_s01_Port3.p1 m190_s01_Port3.p2 = JR.zero ∧
    S m190_s01_Port3.p2 m190_s01_Port3.p1 ≠ S m190_s01_Port3.p1 m190_s01_Port3.p2 ∧
    (∀ u1 u2 u3 : m186d_Jet2 R,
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
  let Γ_sky : m186d_Jet2 R := m186d_Jet2.mk C.zero δ1 δ2
  have hS := m190_s01_cayley_chiral_circulator_exact_ring JR
  have hL := lift09_m116_circulator_isolator_and_jet2_mismatch_leakage C a1 a2 δ1 δ2 a2_j
  have hne : m190_s01_chiralCirculatorS JR m190_s01_Port3.p2 m190_s01_Port3.p1 ≠
      m190_s01_chiralCirculatorS JR m190_s01_Port3.p1 m190_s01_Port3.p2 := by
    intro h
    have hv : (m190_s01_chiralCirculatorS JR m190_s01_Port3.p2 m190_s01_Port3.p1).val =
        (m190_s01_chiralCirculatorS JR m190_s01_Port3.p1 m190_s01_Port3.p2).val :=
      congrArg m186d_Jet2.val h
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
    change m186d_Jet2.mk
      (C.mul (JR.mul Γ_sky Γ_sky).val C.zero)
      (C.add (C.mul (JR.mul Γ_sky Γ_sky).val δ1) (C.mul (JR.mul Γ_sky Γ_sky).d1 C.zero))
      (C.add (C.add (C.mul (JR.mul Γ_sky Γ_sky).val δ2) (C.mul (JR.mul Γ_sky Γ_sky).d1 δ1))
             (C.mul (JR.mul Γ_sky Γ_sky).d2 C.zero)) =
      m186d_Jet2.mk C.zero C.zero C.zero
    rw [hΓ2_val, hΓ2_d1, hΓ2_d2, hzm C.zero, hzm δ1, hzm δ2, hmz (C.mul δ1 δ1), C.add_zero, C.add_zero]
  have hleak_eq :
      JR.mul (m190_s01_chiralCirculatorS JR m190_s01_Port3.p1 m190_s01_Port3.p3)
        (JR.mul (m186d_Jet2.mk C.zero δ1 δ2) a2_j) =
      JR.mul (m186d_Jet2.mk C.zero δ1 δ2) a2_j := by
    change JR.mul JR.one (JR.mul (m186d_Jet2.mk C.zero δ1 δ2) a2_j) =
      JR.mul (m186d_Jet2.mk C.zero δ1 δ2) a2_j
    exact JR.one_mul _
  refine ⟨hS.1, hS.2.1, hS.2.2.1, hne, hS.2.2.2.2.2,
          ⟨hΓ2_val, hΓ2_d1, hΓ2_d2, hΓ3_zero⟩, ?_, ?_, ?_⟩
  · rw [hleak_eq]; exact hL.2.1
  · rw [hleak_eq]; exact hL.2.2.1
  · rw [hleak_eq]; exact hL.2.2.2

/-- Concrete `m186d_Jet2 GF5` specialization linking `m190_s01_gf5_chiral_cayley_circulator_witness`,
    `lift01_gf5_jet2_isUnit_iff`, and `cross01_jet2_chiral_cayley_circulator_and_leakage`:
    forward transmission `S p2 p1` is an invertible 2-jet unit, reverse isolation `S p1 p2` is
    non-invertible, and cold-sky mismatch `Γ_sky = ⟨0, 2, 3⟩` into `a2_j = ⟨4, 1, 2⟩` leaks
    `⟨0, 3, 4⟩` onto port 1. -/
theorem cross01_gf5_jet2_chiral_cayley_nonreciprocal_leakage :
    let JR := disc_ringJet2CommRingCore univGF5CommRingCore
    let S := m190_s01_chiralCirculatorS JR
    let Γ_sky : m186d_Jet2 GF5 := m186d_Jet2.mk GF5.z0 GF5.z2 GF5.z3
    let a2_j : m186d_Jet2 GF5 := m186d_Jet2.mk GF5.z4 GF5.z1 GF5.z2
    let b1_leak := JR.mul (S m190_s01_Port3.p1 m190_s01_Port3.p3) (JR.mul Γ_sky a2_j)
    (∀ i j : m190_s01_Port3,
      m190_s01_mat3Mul JR (m190_s01_cayleyIPlusA JR) S i j = m190_s01_cayleyIMinusA JR i j) ∧
    (∃ v : m186d_Jet2 GF5,
      m186d_mulJet2 (S m190_s01_Port3.p2 m190_s01_Port3.p1) v = m186d_oneJet2 ∧
      m186d_mulJet2 v (S m190_s01_Port3.p2 m190_s01_Port3.p1) = m186d_oneJet2) ∧
    ¬(∃ v : m186d_Jet2 GF5,
      m186d_mulJet2 (S m190_s01_Port3.p1 m190_s01_Port3.p2) v = m186d_oneJet2 ∧
      m186d_mulJet2 v (S m190_s01_Port3.p1 m190_s01_Port3.p2) = m186d_oneJet2) ∧
    S m190_s01_Port3.p2 m190_s01_Port3.p1 ≠ S m190_s01_Port3.p1 m190_s01_Port3.p2 ∧
    b1_leak = m186d_Jet2.mk GF5.z0 GF5.z3 GF5.z4 := by
  let JR := disc_ringJet2CommRingCore univGF5CommRingCore
  have h10 : GF5.z1 ≠ GF5.z0 := by intro h; cases h
  have hbase := cross01_jet2_chiral_cayley_circulator_and_leakage
    univGF5CommRingCore h10 GF5.z1 GF5.z4 GF5.z2 GF5.z3
    (m186d_Jet2.mk GF5.z4 GF5.z1 GF5.z2)
  have hunit_fwd :
      ∃ v : m186d_Jet2 GF5,
        m186d_mulJet2 (m190_s01_chiralCirculatorS JR m190_s01_Port3.p2 m190_s01_Port3.p1) v =
          m186d_oneJet2 ∧
        m186d_mulJet2 v (m190_s01_chiralCirculatorS JR m190_s01_Port3.p2 m190_s01_Port3.p1) =
          m186d_oneJet2 := by
    apply (lift01_gf5_jet2_isUnit_iff _).mpr
    exact h10
  have hnonunit_rev :
      ¬(∃ v : m186d_Jet2 GF5,
        m186d_mulJet2 (m190_s01_chiralCirculatorS JR m190_s01_Port3.p1 m190_s01_Port3.p2) v =
          m186d_oneJet2 ∧
        m186d_mulJet2 v (m190_s01_chiralCirculatorS JR m190_s01_Port3.p1 m190_s01_Port3.p2) =
          m186d_oneJet2) := by
    intro h
    exact (lift01_gf5_jet2_isUnit_iff _).mp h rfl
  refine ⟨hbase.1, hunit_fwd, hnonunit_rev, hbase.2.2.2.1, rfl⟩

-- ============================================================================
-- Section 2: 3D Non-Bloch NHSE Oblique (1,1,1) Gauge First-Order Skin Drift
-- ============================================================================

private theorem cross01_pow_val_one {R : Type u} (C : m177_CommRingCore R)
    (u : m186d_Jet2 R) (hv : u.val = C.one) :
    ∀ m : Nat, (t08_pow (disc_ringJet2CommRingCore C) u m).val = C.one
  | 0 => rfl
  | m + 1 => by
    change C.mul (t08_pow (disc_ringJet2CommRingCore C) u m).val u.val = C.one
    rw [hv, cross01_pow_val_one C u hv m, C.mul_one]

private theorem cross01_pow_d1_zero {R : Type u} (C : m177_CommRingCore R)
    (u : m186d_Jet2 R) (hv : u.val = C.one) (hd1 : u.d1 = C.zero) :
    ∀ m : Nat, (t08_pow (disc_ringJet2CommRingCore C) u m).d1 = C.zero
  | 0 => rfl
  | m + 1 => by
    have ih := cross01_pow_d1_zero C u hv hd1 m
    change C.add (C.mul (t08_pow (disc_ringJet2CommRingCore C) u m).val u.d1)
                 (C.mul (t08_pow (disc_ringJet2CommRingCore C) u m).d1 u.val) = C.zero
    rw [hv, hd1, ih, cross01_pow_val_one C u hv m, C.one_mul, C.zero_add, C.mul_one]

private theorem cross01_pow_mul_distrib {R : Type u} (C : m177_CommRingCore R) (a b : R) :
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
    let rx : m186d_Jet2 K := m186d_Jet2.mk 1 αx βx
    let ry : m186d_Jet2 K := m186d_Jet2.mk 1 αy βy
    let rz : m186d_Jet2 K := m186d_Jet2.mk 1 αz βz
    let p := JR.mul (JR.mul rx ry) rz
    (m186d_mulJet2 rx (m186d_invJet2 rx) = m186d_oneJet2 ∧
     m186d_mulJet2 ry (m186d_invJet2 ry) = m186d_oneJet2 ∧
     m186d_mulJet2 rz (m186d_invJet2 rz) = m186d_oneJet2) ∧
    (∀ (v : Nat → Nat → Nat → m186d_Jet2 K) (sx sy sz : m186d_Jet2 K)
       (Nx Ny Nz : Nat) (ψ : Nat → Nat → Nat → m186d_Jet2 K) (i j k : Nat),
      t08_stencil3D JR v
        (JR.mul sx rx) (JR.mul sx (m186d_invJet2 rx))
        (JR.mul sy ry) (JR.mul sy (m186d_invJet2 ry))
        (JR.mul sz rz) (JR.mul sz (m186d_invJet2 rz))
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
  let rx : m186d_Jet2 K := m186d_Jet2.mk 1 αx βx
  let ry : m186d_Jet2 K := m186d_Jet2.mk 1 αy βy
  let rz : m186d_Jet2 K := m186d_Jet2.mk 1 αz βz
  have h10 : (1 : K) ≠ 0 := fun h => NonOrderedField.zero_ne_one h.symm
  have hix : m186d_mulJet2 rx (m186d_invJet2 rx) = m186d_oneJet2 :=
    lift01_jet2_mul_inv_cancel h10
  have hiy : m186d_mulJet2 ry (m186d_invJet2 ry) = m186d_oneJet2 :=
    lift01_jet2_mul_inv_cancel h10
  have hiz : m186d_mulJet2 rz (m186d_invJet2 rz) = m186d_oneJet2 :=
    lift01_jet2_mul_inv_cancel h10
  have hsim : ∀ (v : Nat → Nat → Nat → m186d_Jet2 K) (sx sy sz : m186d_Jet2 K)
      (Nx Ny Nz : Nat) (ψ : Nat → Nat → Nat → m186d_Jet2 K) (i j k : Nat),
      t08_stencil3D JR v
        (JR.mul sx rx) (JR.mul sx (m186d_invJet2 rx))
        (JR.mul sy ry) (JR.mul sy (m186d_invJet2 ry))
        (JR.mul sz rz) (JR.mul sz (m186d_invJet2 rz))
        Nx Ny Nz (t08_applyGauge3D JR rx ry rz ψ) i j k =
      JR.mul (t08_gauge3D JR rx ry rz i j k)
        (t08_stencil3D JR v sx sx sy sy sz sz Nx Ny Nz ψ i j k) :=
    fun v sx sy sz Nx Ny Nz ψ i j k =>
      t08_3d_nonbloch_gauge_similarity JR v sx sy sz rx (m186d_invJet2 rx)
        ry (m186d_invJet2 ry) rz (m186d_invJet2 rz) hix hiy hiz Nx Ny Nz ψ i j k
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

/-- Concrete `m186d_Jet2 GF5` oblique `(1,1,1)` skin gauge witness with trace-balanced
    factors `rx = ⟨1, 1, 0⟩`, `ry = ⟨1, 2, 0⟩`, `rz = ⟨1, 2, 0⟩` (`1 + 2 + 2 = 0 mod 5`):
    the diagonal product collapses to `⟨1, 0, 3⟩` (first-order drift annihilated, second-order
    curvature preserved), corner `(1, 0, 0)` carries `.d1 = 1 ≠ 0`, and `t08_oblique_facet_gf5_witness`
    + `t18_hoste_corner_funneling` ground the exact finite-field corner funneling. -/
theorem cross01_gf5_jet2_oblique_skin_vs_hoste_corner_witness :
    let JR := disc_ringJet2CommRingCore univGF5CommRingCore
    let rx : m186d_Jet2 GF5 := m186d_Jet2.mk GF5.z1 GF5.z1 GF5.z0
    let ry : m186d_Jet2 GF5 := m186d_Jet2.mk GF5.z1 GF5.z2 GF5.z0
    let rz : m186d_Jet2 GF5 := m186d_Jet2.mk GF5.z1 GF5.z2 GF5.z0
    let p := JR.mul (JR.mul rx ry) rz
    p = m186d_Jet2.mk GF5.z1 GF5.z0 GF5.z3 ∧
    p.d2 ≠ GF5.z0 ∧
    (∀ m : Nat, (t08_gauge3D JR rx ry rz m m m).val = GF5.z1 ∧
                (t08_gauge3D JR rx ry rz m m m).d1 = GF5.z0) ∧
    (t08_gauge3D JR rx ry rz 1 0 0).d1 = GF5.z1 ∧
    (2 * 2 * 4 = 3 * 5 + 1 ∧ 2 ≠ 1) ∧
    (∀ i j k : Nat,
      t18_hoste_psiA GF5.z1 GF5.z1 GF5.z1 GF5.z1 GF5.z2 i j (k + 1) =
        GF5.z2 * t18_hoste_psiA GF5.z1 GF5.z1 GF5.z1 GF5.z1 GF5.z2 i j k) := by
  have hbal : (GF5.z1 : GF5) + GF5.z2 + GF5.z2 = GF5.z0 := rfl
  have hsh := cross01_nhse_jet2_oblique_first_order_shielding
    GF5 GF5.z1 GF5.z2 GF5.z2 GF5.z0 GF5.z0 GF5.z0 hbal
  let JG := disc_ringJet2CommRingCore univGF5CommRingCore
  have hp : JG.mul (JG.mul (m186d_Jet2.mk GF5.z1 GF5.z1 GF5.z0)
                          (m186d_Jet2.mk GF5.z1 GF5.z2 GF5.z0))
                   (m186d_Jet2.mk GF5.z1 GF5.z2 GF5.z0) =
      m186d_Jet2.mk GF5.z1 GF5.z0 GF5.z3 := rfl
  have hpd2 : (m186d_Jet2.mk GF5.z1 GF5.z0 GF5.z3).d2 ≠ GF5.z0 := by
    intro h; cases h
  have hhoste : ∀ i j k : Nat,
      t18_hoste_psiA GF5.z1 GF5.z1 GF5.z1 GF5.z1 GF5.z2 i j (k + 1) =
        GF5.z2 * t18_hoste_psiA GF5.z1 GF5.z1 GF5.z1 GF5.z1 GF5.z2 i j k := by
    intro i j k
    have h10 : (GF5.z1 : GF5) ≠ NonOrderedField.zero := by intro h; cases h
    have h23 : (GF5.z2 : GF5) * GF5.z3 = NonOrderedField.one := rfl
    exact (t18_hoste_corner_funneling GF5.z1 GF5.z1 GF5.z1 GF5.z1 GF5.z2 GF5.z3
      h10 h10 h23 i j k).2.2.2.1
  refine ⟨hp, hpd2, hsh.2.2.2.2.1, hsh.2.2.2.2.2, t08_oblique_facet_gf5_witness, hhoste⟩

-- ============================================================================
-- Section 3: Master Cross-Domain Synthesis Theorem
-- ============================================================================

/-- Master synthesis uniting `[NonOrderedField K]`, `GF5`, `m186d_Jet2 K`, and
    `m186d_Jet2 GF5` across `Lift01`, `Lift09`, `M190.S01`, `M191.T08`, and `M191.T18`. -/
theorem cross01_master_synthesis (K : Type u) [NonOrderedField K]
    (a1 a2 δ1 δ2 : K) (a2_j : m186d_Jet2 K)
    (αx αy αz βx βy βz : K) (hbal : αx + αy + αz = 0) :
    let CK := univNoFToCommRingCore K
    let JK := disc_ringJet2CommRingCore CK
    let SK := m190_s01_chiralCirculatorS JK
    let b1K := JK.mul (SK m190_s01_Port3.p1 m190_s01_Port3.p3)
                      (JK.mul (m186d_Jet2.mk CK.zero δ1 δ2) a2_j)
    let JG := disc_ringJet2CommRingCore univGF5CommRingCore
    let SG := m190_s01_chiralCirculatorS JG
    let b1G := JG.mul (SG m190_s01_Port3.p1 m190_s01_Port3.p3)
                      (JG.mul (m186d_Jet2.mk GF5.z0 GF5.z2 GF5.z3)
                              (m186d_Jet2.mk GF5.z4 GF5.z1 GF5.z2))
    let rxK : m186d_Jet2 K := m186d_Jet2.mk 1 αx βx
    let ryK : m186d_Jet2 K := m186d_Jet2.mk 1 αy βy
    let rzK : m186d_Jet2 K := m186d_Jet2.mk 1 αz βz
    -- (1) Generic 2-jet Cayley circulator + cold-sky mismatch leakage
    (SK m190_s01_Port3.p2 m190_s01_Port3.p1 ≠ SK m190_s01_Port3.p1 m190_s01_Port3.p2 ∧
     b1K.val = CK.zero ∧
     b1K.d1 = CK.mul δ1 a2_j.val ∧
     b1K.d2 = CK.add (CK.mul δ1 a2_j.d1) (CK.mul δ2 a2_j.val)) ∧
    -- (2) Concrete GF5 2-jet Cayley non-reciprocity + unit dichotomy + leakage
    (SG m190_s01_Port3.p2 m190_s01_Port3.p1 ≠ SG m190_s01_Port3.p1 m190_s01_Port3.p2 ∧
     b1G = m186d_Jet2.mk GF5.z0 GF5.z3 GF5.z4) ∧
    -- (3) Generic 3D NHSE oblique (1,1,1) first-order drift annihilation vs corner funneling
    ((∀ m : Nat, (t08_gauge3D JK rxK ryK rzK m m m).val = 1 ∧
                 (t08_gauge3D JK rxK ryK rzK m m m).d1 = 0) ∧
     (t08_gauge3D JK rxK ryK rzK 1 0 0).d1 = αx) ∧
    -- (4) Concrete GF5 2-jet oblique witness + Hoste corner funneling
    (JG.mul (JG.mul (m186d_Jet2.mk GF5.z1 GF5.z1 GF5.z0)
                    (m186d_Jet2.mk GF5.z1 GF5.z2 GF5.z0))
            (m186d_Jet2.mk GF5.z1 GF5.z2 GF5.z0) = m186d_Jet2.mk GF5.z1 GF5.z0 GF5.z3 ∧
     (2 * 2 * 4 = 3 * 5 + 1 ∧ 2 ≠ 1)) := by
  have h10 : (univNoFToCommRingCore K).one ≠ (univNoFToCommRingCore K).zero :=
    fun h => NonOrderedField.zero_ne_one h.symm
  have h1 := cross01_jet2_chiral_cayley_circulator_and_leakage
    (univNoFToCommRingCore K) h10 a1 a2 δ1 δ2 a2_j
  have h2 := cross01_gf5_jet2_chiral_cayley_nonreciprocal_leakage
  have h3 := cross01_nhse_jet2_oblique_first_order_shielding K αx αy αz βx βy βz hbal
  have h4 := cross01_gf5_jet2_oblique_skin_vs_hoste_corner_witness
  exact ⟨⟨h1.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2⟩,
         ⟨h2.2.2.2.1, h2.2.2.2.2⟩,
         ⟨h3.2.2.2.2.1, h3.2.2.2.2.2⟩,
         ⟨h4.1, h4.2.2.2.2.1⟩⟩

-- ============================================================================
-- Zero-Axiom Audit on Every Public Theorem
-- ============================================================================

#print axioms AxiomaticCircuits.cross01_jet2_chiral_cayley_circulator_and_leakage
#print axioms AxiomaticCircuits.cross01_gf5_jet2_chiral_cayley_nonreciprocal_leakage
#print axioms AxiomaticCircuits.cross01_nhse_jet2_oblique_first_order_shielding
#print axioms AxiomaticCircuits.cross01_gf5_jet2_oblique_skin_vs_hoste_corner_witness
#print axioms AxiomaticCircuits.cross01_master_synthesis

end AxiomaticCircuits
