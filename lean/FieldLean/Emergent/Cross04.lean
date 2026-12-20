import FieldLean.Emergent.Lift02
import FieldLean.Emergent.Lift08
import FieldLean.Frontier.M190
import FieldLean.Frontier.M191

set_option autoImplicit false

namespace AxiomaticCircuits
universe u

/-!
# FieldLean.Emergent.Cross04

Track 4 of 10: 3D Octupole & 4D Tesseract Clifford Corner States × `Lift08` Universal
QETM 3-Pin MOSFET-Quantum Step × `M190.S10` Quaternion Attitude & SSH Grain-Boundary
Excitons across `NonOrderedField K`, `GF5`, `m186d_Jet2 R`, `m186d_Jet2 K`, and
`m186d_Jet2 GF5`.
-/

/-! ## Section 1: Minimal Ring & Weil 2-Jet Helpers -/

private theorem cross04_mul_zero {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul a C.zero = C.zero :=
  (univCommRingToSemiring C).mul_zero a

private theorem cross04_zero_mul {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul C.zero a = C.zero :=
  (univCommRingToSemiring C).zero_mul a

private theorem cross04_sub_zero {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.sub a C.zero = a := by
  rw [C.sub_def]
  have hneg0 : C.neg C.zero = C.zero := by
    have h := C.add_neg_cancel C.zero
    rw [C.zero_add] at h
    exact h
  rw [hneg0, C.add_zero]

private theorem cross04_jet2_cube_zero_of_val_zero {R : Type u} (C : m177_CommRingCore R)
    (x : m186d_Jet2 R) (hv : x.val = C.zero) :
    let JR := disc_ringJet2CommRingCore C
    JR.mul (JR.mul x x) x = JR.zero := by
  intro JR
  have hx2_val : (JR.mul x x).val = C.zero := by
    change C.mul x.val x.val = C.zero
    rw [hv, cross04_zero_mul C]
  have hx2_d1 : (JR.mul x x).d1 = C.zero := by
    change C.add (C.mul x.val x.d1) (C.mul x.d1 x.val) = C.zero
    rw [hv, cross04_zero_mul C, cross04_mul_zero C, C.add_zero]
  change (⟨C.mul (JR.mul x x).val x.val,
           C.add (C.mul (JR.mul x x).val x.d1) (C.mul (JR.mul x x).d1 x.val),
           C.add (C.add (C.mul (JR.mul x x).val x.d2) (C.mul (JR.mul x x).d1 x.d1))
                 (C.mul (JR.mul x x).d2 x.val)⟩ : m186d_Jet2 R) =
         ⟨C.zero, C.zero, C.zero⟩
  rw [hx2_val, hx2_d1, hv,
      cross04_zero_mul C, cross04_zero_mul C, cross04_zero_mul C,
      cross04_mul_zero C,
      C.add_zero, C.add_zero]

private theorem cross04_quatNormSq_reassoc {R : Type u} (C : m177_CommRingCore R)
    (q : m190_s10_Quat R) :
    C.add (C.mul q.w q.w) (C.add (C.add (C.mul q.x q.x) (C.mul q.y q.y)) (C.mul q.z q.z)) =
    m190_s10_quatNormSq C q := by
  unfold m190_s10_quatNormSq
  let W := C.mul q.w q.w
  let X := C.mul q.x q.x
  let Y := C.mul q.y q.y
  let Z := C.mul q.z q.z
  calc C.add W (C.add (C.add X Y) Z)
    _ = C.add (C.add W (C.add X Y)) Z := (C.add_assoc W (C.add X Y) Z).symm
    _ = C.add (C.add (C.add W X) Y) Z := by rw [← C.add_assoc W X Y]

/-! ## Section 2: Lifted SSH Grain-Boundary Equations over `m177_CommRingCore R` -/

/-- Ring-generic SSH zero-energy (`E = 0`) step residual `t1 * psiA_curr + t2 * psiA_next`,
    lifting `m190_s10_sshZeroEnergyStep` to any `C : m177_CommRingCore R`. -/
def cross04_sshZeroEnergyStep {R : Type u} (C : m177_CommRingCore R)
    (t1 t2 psiA_curr psiA_next : R) : R :=
  C.add (C.mul t1 psiA_curr) (C.mul t2 psiA_next)

/-- Ring-generic boundary sublattice-`A_0` KCL/tight-binding residual with onsite defect `epsA0`,
    lifting `m190_s10_sshBoundaryDefectKCL_A0` to any `C : m177_CommRingCore R`. -/
def cross04_sshBoundaryDefectKCL_A0 {R : Type u} (C : m177_CommRingCore R)
    (epsA0 t1_0 psiA0 psiB0 : R) : R :=
  C.add (C.mul epsA0 psiA0) (C.mul t1_0 psiB0)

/-! ## Section 3: Theorem 1 — Weil 2-Jet Quaternion-to-4D-Clifford Isomorphism -/

/-- **Theorem 1 (`cross04_jet2_quat_to_4d_clifford_and_chiral_protection`)**:
    Over the Weil 2-jet ring `JR := disc_ringJet2CommRingCore C` (`R[ε]/(ε³)`),
    `M190.S10`'s Hamilton quaternion attitude `q : m190_s10_Quat (m186d_Jet2 R)` embeds
    into `M191.T12`'s 16×16 4D tesseract Dirac operator `t12_H4D JR q.w q.x q.y q.z` with:
    (A) Exact Clifford square equal to `m190_s10_quatNormSq JR q` (identity on all 3 jet orders),
    (B) Exact multiplicative norm scaling under quaternion composition `p * q`,
    (C) Exact 4D chiral anticommutation `{t12_Gch4 JR, t12_H4D JR} = 0` under arbitrary hopping tolerances,
    (D) Exact reduction (`q.w = 0`) to `M191.T02`'s 8×8 3D octupole Clifford square `t02_oct_H`. -/
theorem cross04_jet2_quat_to_4d_clifford_and_chiral_protection
    {R : Type u} (C : m177_CommRingCore R)
    (p q : m190_s10_Quat (m186d_Jet2 R))
    (v16 : t12_Vec16 (m186d_Jet2 R))
    (v8 : t02_Vec8 (m186d_Jet2 R)) :
    let JR := disc_ringJet2CommRingCore C
    let pq := m190_s10_quatMul JR p q
    let q3 : m190_s10_Quat (m186d_Jet2 R) := ⟨JR.zero, q.x, q.y, q.z⟩
    -- (A) Exact 4D Clifford square = quaternion norm squared
    (t12_H4D JR q.w q.x q.y q.z (t12_H4D JR q.w q.x q.y q.z v16) =
      t12_v16_smul JR (m190_s10_quatNormSq JR q) v16) ∧
    -- (B) Multiplicative norm scaling for composed quaternion attitudes p * q
    (t12_H4D JR pq.w pq.x pq.y pq.z (t12_H4D JR pq.w pq.x pq.y pq.z v16) =
      t12_v16_smul JR (JR.mul (m190_s10_quatNormSq JR p) (m190_s10_quatNormSq JR q)) v16) ∧
    -- (C) Exact 4D chiral anticommutation {Γ_ch4, H_4D} = 0
    (t12_v16_add JR (t12_Gch4 JR (t12_H4D JR q.w q.x q.y q.z v16))
                    (t12_H4D JR q.w q.x q.y q.z (t12_Gch4 JR v16)) =
      t12_v16_zero JR) ∧
    -- (D) Pure imaginary quaternion (q.w = 0) reduces to 3D octupole Clifford square
    (t02_oct_H JR q.x q.y q.z (t02_oct_H JR q.x q.y q.z v8) =
      t02_v8_smul JR (m190_s10_quatNormSq JR q3) v8) := by
  intro JR pq q3
  have hA : t12_H4D JR q.w q.x q.y q.z (t12_H4D JR q.w q.x q.y q.z v16) =
      t12_v16_smul JR (m190_s10_quatNormSq JR q) v16 := by
    rw [t12_H4D_clifford_sq JR q.w q.x q.y q.z v16, cross04_quatNormSq_reassoc JR q]
  have hB : t12_H4D JR pq.w pq.x pq.y pq.z (t12_H4D JR pq.w pq.x pq.y pq.z v16) =
      t12_v16_smul JR (JR.mul (m190_s10_quatNormSq JR p) (m190_s10_quatNormSq JR q)) v16 := by
    rw [t12_H4D_clifford_sq JR pq.w pq.x pq.y pq.z v16, cross04_quatNormSq_reassoc JR pq]
    have hnorm : m190_s10_quatNormSq JR pq =
        JR.mul (m190_s10_quatNormSq JR p) (m190_s10_quatNormSq JR q) :=
      (m190_s10_quaternion_spinor_solar_attitude_norm_and_noncommutativity JR p q q).2.2.2.2
    rw [hnorm]
  have hC := t12_chiral_anticomm_H4D JR q.w q.x q.y q.z v16
  have hD : t02_oct_H JR q.x q.y q.z (t02_oct_H JR q.x q.y q.z v8) =
      t02_v8_smul JR (m190_s10_quatNormSq JR q3) v8 := by
    rw [t02_oct_clifford_sq JR q.x q.y q.z v8]
    have hq3 : JR.add (JR.add (JR.mul q.x q.x) (JR.mul q.y q.y)) (JR.mul q.z q.z) =
        m190_s10_quatNormSq JR q3 := by
      unfold m190_s10_quatNormSq
      dsimp only [q3]
      rw [cross04_zero_mul JR, JR.zero_add]
    rw [hq3]
  exact ⟨hA, hB, hC, hD⟩

/-! ## Section 4: Theorem 2 — Perturbed `m186d_Jet2 GF5` Hypercone Nilpotent Splitting -/

/-- **Theorem 2 (`cross04_gf5_jet2_hypercone_nilpotent_splitting`)**:
    Perturbing `M191.T12`'s `GF5` hypercone null mode `(1, 1, 2, 2)` by `ε • δq` in the
    125-element Galois Weil 2-jet ring `m186d_Jet2 GF5`:
    (1) Preserves `gap.val = .z0` (nominal Dirac square vanishes identically),
    (2) Opens a nilpotent mass gap satisfying `gap³ = 0`,
    (3) Concrete perturbation `δq = (1, 0, 0, 0)` produces a non-zero nilpotent mass gap
        `gap = ⟨.z0, .z2, .z1⟩` (`gap ≠ 0 ∧ gap³ = 0`) — contrasting sharply with the
        reduced field `GF5` (`lift02_integral_domain_vs_jet2_nilpotent_dichotomy`),
    (4) Anchors directly to `t12_gf5_null_mode_1122_annihilated` and `t02_gf5_null_mode_annihilated`. -/
theorem cross04_gf5_jet2_hypercone_nilpotent_splitting (dw dx dy dz : GF5) :
    let JG5 := disc_ringJet2CommRingCore univGF5CommRingCore
    let q_eps : m190_s10_Quat (m186d_Jet2 GF5) :=
      { w := ⟨.z1, dw, .z0⟩
        x := ⟨.z1, dx, .z0⟩
        y := ⟨.z2, dy, .z0⟩
        z := ⟨.z2, dz, .z0⟩ }
    let gap := m190_s10_quatNormSq JG5 q_eps
    let q_wit : m190_s10_Quat (m186d_Jet2 GF5) :=
      { w := ⟨.z1, .z1, .z0⟩
        x := ⟨.z1, .z0, .z0⟩
        y := ⟨.z2, .z0, .z0⟩
        z := ⟨.z2, .z0, .z0⟩ }
    let gap_wit := m190_s10_quatNormSq JG5 q_wit
    -- (1) Nominal Dirac square stays zero for ANY ε-perturbation
    (gap.val = .z0) ∧
    -- (2) Perturbed mass gap is cube-zero nilpotent in m186d_Jet2 GF5
    (JG5.mul (JG5.mul gap gap) gap = JG5.zero) ∧
    -- (3) Concrete non-zero nilpotent mass gap witness ⟨0, 2, 1⟩
    (gap_wit = ⟨.z0, .z2, .z1⟩ ∧ gap_wit ≠ JG5.zero ∧
     JG5.mul (JG5.mul gap_wit gap_wit) gap_wit = JG5.zero) ∧
    -- (4) Nominal GF5 4D & 3D null-mode annihilations
    (t12_H4D t12_gf5_cr .z1 .z1 .z2 .z2 t12_gf5_null_mode_1122 = t12_v16_zero t12_gf5_cr) ∧
    (t02_oct_H t02_gf5_commRingCore .z1 .z2 .z0 t02_gf5_null_mode = t02_v8_zero t02_gf5_commRingCore) := by
  intro JG5 q_eps gap q_wit gap_wit
  have hval : gap.val = .z0 := rfl
  have hcube : JG5.mul (JG5.mul gap gap) gap = JG5.zero :=
    cross04_jet2_cube_zero_of_val_zero univGF5CommRingCore gap hval
  have hwit_eq : gap_wit = ⟨.z0, .z2, .z1⟩ := rfl
  have hwit_nz : gap_wit ≠ JG5.zero := by
    intro h
    have hd1 := congrArg m186d_Jet2.d1 h
    cases hd1
  have hwit_cube : JG5.mul (JG5.mul gap_wit gap_wit) gap_wit = JG5.zero := rfl
  exact ⟨hval, hcube, ⟨hwit_eq, hwit_nz, hwit_cube⟩,
         t12_gf5_null_mode_1122_annihilated, t02_gf5_null_mode_annihilated⟩

/-! ## Section 5: Theorem 3 — SSH Grain-Boundary Exciton Disorder Immunity over `m186d_Jet2 R` -/

/-- **Theorem 3 (`cross04_ssh_grain_boundary_jet2_disorder_immunity`)**:
    Over the Weil 2-jet ring `JR := disc_ringJet2CommRingCore C`:
    (1) Exact zero-energy sublattice-`B` pinning (`psiB0 = JR.zero`) satisfies the
        boundary KCL equation across all 3 jet orders `(val, d1, d2)` under ANY
        bond-hopping tolerance `t1_0 : m186d_Jet2 R` when onsite defect `epsA0 = JR.zero`,
    (2) Any non-zero onsite defect `epsA0` with unit boundary amplitude (`psiA0 = JR.one`)
        breaks exact zero-energy pinning (`residual ≠ JR.zero`),
    (3) Any exact SSH chain step `t1 * psiA_curr + t2 * psiA_next = JR.zero` holds
        simultaneously at nominal (`val`), first-order (`d1`), and second-order (`d2`). -/
theorem cross04_ssh_grain_boundary_jet2_disorder_immunity
    {R : Type u} (C : m177_CommRingCore R)
    (t1_0 t1 t2 psiA_curr psiA_next epsA0 : m186d_Jet2 R)
    (hstep : cross04_sshZeroEnergyStep (disc_ringJet2CommRingCore C) t1 t2 psiA_curr psiA_next =
      (disc_ringJet2CommRingCore C).zero) :
    let JR := disc_ringJet2CommRingCore C
    let bnd_clean := cross04_sshBoundaryDefectKCL_A0 JR JR.zero t1_0 psiA_curr JR.zero
    let bnd_def := cross04_sshBoundaryDefectKCL_A0 JR epsA0 t1_0 JR.one JR.zero
    let s := cross04_sshZeroEnergyStep JR t1 t2 psiA_curr psiA_next
    (bnd_clean.val = C.zero ∧ bnd_clean.d1 = C.zero ∧ bnd_clean.d2 = C.zero) ∧
    (epsA0 ≠ JR.zero → bnd_def ≠ JR.zero) ∧
    (s.val = C.zero ∧ s.d1 = C.zero ∧ s.d2 = C.zero) := by
  intro JR bnd_clean bnd_def s
  have hclean : bnd_clean = JR.zero := by
    change JR.add (JR.mul JR.zero psiA_curr) (JR.mul t1_0 JR.zero) = JR.zero
    rw [cross04_zero_mul JR, cross04_mul_zero JR, JR.add_zero]
  have hdef : bnd_def = epsA0 := by
    change JR.add (JR.mul epsA0 JR.one) (JR.mul t1_0 JR.zero) = epsA0
    rw [JR.mul_one, cross04_mul_zero JR, JR.add_zero]
  refine ⟨⟨congrArg m186d_Jet2.val hclean, congrArg m186d_Jet2.d1 hclean, congrArg m186d_Jet2.d2 hclean⟩,
          fun hne => by rw [hdef]; exact hne,
          ⟨congrArg m186d_Jet2.val hstep, congrArg m186d_Jet2.d1 hstep, congrArg m186d_Jet2.d2 hstep⟩⟩

/-! ## Section 6: Theorem 4 — SSH Exciton × `Lift08` 3-Pin MOSFET & UQETM Weil 2-Jet Balance -/

/-- **Theorem 4 (`cross04_ssh_exciton_coupled_lift08_mosfet_uqetm_jet2_balance`)**:
    Couples `M190.S10`'s disorder-immune SSH grain-boundary zero mode (`psiB = 0`)
    directly into `Lift08`'s 3-terminal (`vG, vD, vS`) MOSFET power decomposition and
    `lift08_OmniPhysicalMasterStep` over `JR := disc_ringJet2CommRingCore C`.
    Proves exact 3-component `(val, d1, d2)` conservation for:
    (1) Clean SSH sublattice-`B` boundary pinning,
    (2) 3-terminal MOSFET gate-drain / gate-source power decomposition,
    (3) OmniPhysical KCL-Tellegen vanishing,
    (4) Electrical source work partition (Hall skew channel drops out identically). -/
theorem cross04_ssh_exciton_coupled_lift08_mosfet_uqetm_jet2_balance
    {R : Type u} (C : m177_CommRingCore R)
    (t1_0 psiA0 vG vD vS iDS : m186d_Jet2 R)
    {V E E_th : Nat} {G_elec : CircuitGraph V E} {G_th : CircuitGraph E E_th}
    (S : lift08_OmniPhysicalMasterStep (disc_ringJet2CommRingCore C) G_elec G_th) :
    let JR := disc_ringJet2CommRingCore C
    let bnd := cross04_sshBoundaryDefectKCL_A0 JR JR.zero t1_0 psiA0 JR.zero
    let lhsM := JR.mul (JR.sub vD vS) iDS
    let rhsM := JR.mul (JR.add (JR.sub vD vG) (JR.sub vG vS)) iDS
    let tel := univRingDot JR (univRingCoboundary JR G_elec S.phi_bar) S.iTot_bar
    let pMain := JR.mul S.dt (univRingFinSum JR E (fun e => JR.mul (univRingCoboundary JR G_elec S.phi_bar e) (S.iMain_bar e)))
    let pTE := JR.mul S.dt (univRingFinSum JR E (fun e => JR.mul (univRingCoboundary JR G_elec S.phi_bar e) (S.iTE_bar e)))
    let pSrc := JR.mul S.dt (univRingFinSum JR E (fun e => JR.mul (univRingCoboundary JR G_elec S.phi_bar e) (S.iSrc_bar e)))
    (bnd.val = C.zero ∧ bnd.d1 = C.zero ∧ bnd.d2 = C.zero) ∧
    (lhsM.val = rhsM.val ∧ lhsM.d1 = rhsM.d1 ∧ lhsM.d2 = rhsM.d2) ∧
    (tel.val = C.zero ∧ tel.d1 = C.zero ∧ tel.d2 = C.zero) ∧
    ((JR.add pMain pTE).val = pSrc.val ∧ (JR.add pMain pTE).d1 = pSrc.d1 ∧ (JR.add pMain pTE).d2 = pSrc.d2) := by
  intro JR bnd lhsM rhsM tel pMain pTE pSrc
  have hBnd : bnd = JR.zero := by
    change JR.add (JR.mul JR.zero psiA0) (JR.mul t1_0 JR.zero) = JR.zero
    rw [cross04_zero_mul JR, cross04_mul_zero JR, JR.add_zero]
  have hSens := lift08_weil_2jet_mosfet_and_qetm_sensitivity C vG vD vS iDS S
  have hPart : JR.add pMain pTE = pSrc :=
    (lift08_omni_master_kcl_and_tellegen_balance_ring JR S).2
  exact ⟨⟨congrArg m186d_Jet2.val hBnd, congrArg m186d_Jet2.d1 hBnd, congrArg m186d_Jet2.d2 hBnd⟩,
         hSens.1,
         hSens.2,
         ⟨congrArg m186d_Jet2.val hPart, congrArg m186d_Jet2.d1 hPart, congrArg m186d_Jet2.d2 hPart⟩⟩

/-! ## Section 7: Theorem 5 — Unified `Cross04` Master Synthesis -/

/-- **Theorem 5 (`cross04_master_synthesis`)**:
    Master cross-domain synthesis uniting `[NonOrderedField K]`, `GF5`, `m186d_Jet2 K`,
    and `m186d_Jet2 GF5` across:
    1. `M190.S10` quaternion attitude → `M191.T12` 4D tesseract Clifford square & chiral protection,
    2. `M191.T12`/`T02` `GF5` null-mode annihilation & perturbed `m186d_Jet2 GF5` nilpotent mass gap,
    3. `Lift02` integral-domain vs `m186d_Jet2` nilpotent dichotomy,
    4. `M190.S10` SSH grain-boundary zero-mode pinning coupled to `Lift08` 3-terminal MOSFET
       & `OmniPhysicalMasterStep` 3-jet electro-quantum-thermal Tellegen conservation. -/
theorem cross04_master_synthesis
    {K : Type u} [NonOrderedField K] [DecidableEq K]
    (qK : m190_s10_Quat (m186d_Jet2 K))
    (v16K : t12_Vec16 (m186d_Jet2 K))
    (t1_0K psiA0K vGK vDK vSK iDSK : m186d_Jet2 K)
    {V E E_th : Nat} {G_elec : CircuitGraph V E} {G_th : CircuitGraph E E_th}
    (SK : lift08_OmniPhysicalMasterStep (disc_ringJet2CommRingCore (univNoFToCommRingCore K)) G_elec G_th) :
    let JK := disc_ringJet2CommRingCore (univNoFToCommRingCore K)
    let JG5 := disc_ringJet2CommRingCore univGF5CommRingCore
    let q_wit : m190_s10_Quat (m186d_Jet2 GF5) :=
      { w := ⟨.z1, .z1, .z0⟩, x := ⟨.z1, .z0, .z0⟩, y := ⟨.z2, .z0, .z0⟩, z := ⟨.z2, .z0, .z0⟩ }
    let gap_wit := m190_s10_quatNormSq JG5 q_wit
    -- (1) Quaternion-to-4D-Clifford square over m186d_Jet2 K
    (t12_H4D JK qK.w qK.x qK.y qK.z (t12_H4D JK qK.w qK.x qK.y qK.z v16K) =
      t12_v16_smul JK (m190_s10_quatNormSq JK qK) v16K) ∧
    -- (2) Perturbed GF5 hypercone nilpotent mass gap vs reduced GF5 field
    (gap_wit = ⟨.z0, .z2, .z1⟩ ∧ gap_wit ≠ JG5.zero ∧
     JG5.mul (JG5.mul gap_wit gap_wit) gap_wit = JG5.zero) ∧
    -- (3) Lift02 reduced-field vs Weil 2-jet nilpotent dichotomy
    ((∀ a : GF5, NonOrderedField.sq a = GF5.z0 ↔ a = GF5.z0) ∧
     ((⟨GF5.z0, GF5.z0, GF5.z1⟩ : m186d_Jet2 GF5) ≠ m186d_zeroJet2 ∧
      m186d_sqJet2 (⟨GF5.z0, GF5.z0, GF5.z1⟩ : m186d_Jet2 GF5) = m186d_zeroJet2)) ∧
    -- (4) SSH pinning + Lift08 3-pin MOSFET & QETM Tellegen vanishing over m186d_Jet2 K
    ((cross04_sshBoundaryDefectKCL_A0 JK JK.zero t1_0K psiA0K JK.zero).val = NonOrderedField.zero ∧
     (JK.mul (JK.sub vDK vSK) iDSK = JK.mul (JK.add (JK.sub vDK vGK) (JK.sub vGK vSK)) iDSK) ∧
     (univRingDot JK (univRingCoboundary JK G_elec SK.phi_bar) SK.iTot_bar = JK.zero)) := by
  intro JK JG5 q_wit gap_wit
  have h1 := (cross04_jet2_quat_to_4d_clifford_and_chiral_protection
    (univNoFToCommRingCore K) qK qK v16K
    ⟨JK.zero, JK.zero, JK.zero, JK.zero, JK.zero, JK.zero, JK.zero, JK.zero⟩).1
  have h2 := (cross04_gf5_jet2_hypercone_nilpotent_splitting .z1 .z0 .z0 .z0).2.2.1
  have hD := lift02_integral_domain_vs_jet2_nilpotent_dichotomy (K := K)
  have h4 := cross04_ssh_exciton_coupled_lift08_mosfet_uqetm_jet2_balance
    (univNoFToCommRingCore K) t1_0K psiA0K vGK vDK vSK iDSK SK
  have hM : JK.mul (JK.sub vDK vSK) iDSK =
      JK.mul (JK.add (JK.sub vDK vGK) (JK.sub vGK vSK)) iDSK :=
    lift08_mosfet_gate_pin_power_decomp JK vGK vDK vSK iDSK
  have hT : univRingDot JK (univRingCoboundary JK G_elec SK.phi_bar) SK.iTot_bar = JK.zero :=
    (lift08_omni_master_kcl_and_tellegen_balance_ring JK SK).1
  exact ⟨h1, h2, ⟨hD.2.2.1, hD.2.2.2.2.2.2⟩, ⟨h4.1.1, hM, hT⟩⟩

#print axioms AxiomaticCircuits.cross04_jet2_quat_to_4d_clifford_and_chiral_protection
#print axioms AxiomaticCircuits.cross04_gf5_jet2_hypercone_nilpotent_splitting
#print axioms AxiomaticCircuits.cross04_ssh_grain_boundary_jet2_disorder_immunity
#print axioms AxiomaticCircuits.cross04_ssh_exciton_coupled_lift08_mosfet_uqetm_jet2_balance
#print axioms AxiomaticCircuits.cross04_master_synthesis

end AxiomaticCircuits
