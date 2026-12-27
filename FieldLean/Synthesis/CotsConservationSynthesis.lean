import FieldLean.Algebra.HochschildAndMultiSystem
import FieldLean.Circuits.ChiralFluctuationAndParametric
import FieldLean.Core.DiracSheafTheory

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-!
================================================================================
BRIDGE B07 (`FieldLean.Bridges.B07_ConservationCOTS`):
WAVE-12 NON-CONSERVATIVE OPEN-SYSTEM & WEIGHTED-GRAPH DICHOTOMY (`M153–M160`) ↔ UNIVERSAL RING ADJOINT
DEFECT & TELLEGEN COHOMOLOGY, PLUS WAVE-13 COTS GYRATOR CLOCKS (`M161–M174`)
(`Modules M153–M174` ↔ `FieldLean.UniversalMath` & `FieldLean.Categorical`)
================================================================================
-/

/-- **Theorem B07.1 (`b07_conservation_breaking_adjoint_defect_unification`)**:
    Unifies Wave-12's non-unit branch-gain KCL anomaly (`M153` `gainKcl_global_gain_kcl_anomaly_identity`
    and `gainKcl_single_branch_kcl_conservation_iff_unit_gain`) directly with `UniversalMath`'s
    system-agnostic `univ_ring_green_gauss_tellegen` and bilinear adjoint-defect residual
    decomposition `univ_ring_adjoint_defect_dichotomy` (`⟨L J, φ⟩ = ⟨J, L* φ⟩ + (⟨L J, φ⟩ - ⟨J, L* φ⟩)`)
    across `GF5`, `ComplexExt F`, and `OrderedField F`, and connects `M166`'s lossless
    gyrator-clock zero-power theorem (`gyrClk_tellegen_gyrator_zero_power_and_quadrature_work_bilinear`)
    directly to `smc_nPortGyratorBank`! -/
theorem b07_conservation_breaking_adjoint_defect_unification
    {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E) (alpha : Fin E → F) (i : Fin E → F)
    (e0 : Fin E) {I0 : F} (hI0 : I0 ≠ 0)
    (P : gyrClk_GyratorRLCClock F) (hL : (0 : F) < P.L) (hC : (0 : F) < P.C)
    (φ5 : Fin V → GF5) (J5 : Fin E → GF5) :
    -- (1) M153 global non-unit gain KCL anomaly & iff-unit-gain dichotomy
    (finSum V (gainKcl_gainDivergence G alpha i) = finSum E (fun e => (1 - alpha e) * i e)) ∧
    (finSum V (gainKcl_gainDivergence G alpha (gainKcl_kroneckerEdge e0 I0)) = 0 ↔ alpha e0 = 1) ∧
    -- (2) Universal Ring Green-Gauss / Tellegen conservation over GF5 when alpha = 1
    (univGF5CommRingCore.add
      (univRingDot univGF5CommRingCore (univRingCoboundary univGF5CommRingCore G φ5) J5)
      (univRingDot univGF5CommRingCore φ5 (univRingDivergence univGF5CommRingCore G J5)) = GF5.z0) ∧
    -- (3) Universal Ring Adjoint-Defect exact vanishing criterion over GF5
    (let L : (Fin E → GF5) → (Fin V → GF5) := univRingDivergence univGF5CommRingCore G
     let L_adj : (Fin V → GF5) → (Fin E → GF5) :=
       fun φ e => univGF5CommRingCore.neg (univRingCoboundary univGF5CommRingCore G φ e)
     univRingDot univGF5CommRingCore (L J5) φ5 =
       univGF5CommRingCore.add (univRingDot univGF5CommRingCore J5 (L_adj φ5))
         (univGF5CommRingCore.sub (univRingDot univGF5CommRingCore (L J5) φ5)
                                  (univRingDot univGF5CommRingCore J5 (L_adj φ5)))) ∧
    -- (4) Wave-13 M166 Gyrator-RLC Clock lossless zero-power Tellegen law & M177 N-Port Gyrator Bank
    (∀ i1 i2 : F, gyrClk_gyratorV1 P i2 * i1 + gyrClk_gyratorV2 P i1 * i2 = 0) ∧
    smc_isLosslessOpenPort (smc_nPortGyratorBank (K := ComplexExt F) 1 (fun _ => ComplexExt.one)) := by
  have h153_glob := (gainKcl_global_gain_kcl_anomaly_identity G alpha i).1
  have h153_iff := (gainKcl_single_branch_kcl_conservation_iff_unit_gain G alpha e0 hI0).2
  have h_gf5 := univ_ring_green_gauss_tellegen univGF5CommRingCore G φ5 J5
  have h_def := (univ_ring_adjoint_defect_dichotomy univGF5CommRingCore
    (univRingDivergence univGF5CommRingCore G)
    (fun φ e => univGF5CommRingCore.neg (univRingCoboundary univGF5CommRingCore G φ e))
    J5 φ5).1
  have h166 := (gyrClk_tellegen_gyrator_zero_power_and_quadrature_work_bilinear P hL hC).1
  have h_one_ne : (ComplexExt.one : ComplexExt F) ≠ ComplexExt.zero := by
    intro h
    have h10 : (1 : F) = 0 := congrArg ComplexExt.re h
    exact (ne_of_gt OrderedField.zero_lt_one) h10
  have h177 := (smc_arbitrary_n_port_boucherot_fault_firewall_synthesis
    (K := ComplexExt F) 1 (fun _ => ComplexExt.one) (fun _ => ComplexExt.zero)
    (fun _ => h_one_ne)).1
  exact ⟨h153_glob, h153_iff, h_gf5, h_def, h166, h177⟩

/-- **Theorem B07.2 (`b07_coupled_tellegen_adjoint_defect_cots_ledger`)**:
    Shared-variable cross-domain coupling uniting `M153` non-unit gain KCL anomaly,
    `UniversalMath` ring adjoint-defect / Green-Gauss Tellegen conservation, and
    `M166` lossless gyrator-RLC clock over the exact same graph `G`, branch gain `alpha`,
    current `i`, and edge `e0`!
    1. When `alpha e0 = 1`, the `M153` Kronecker KCL anomaly vanishes identically;
    2. For ANY `alpha` and `i`, `finSum V (gainKcl_gainDivergence G alpha i) = finSum E (fun e => (1 - alpha e) * i e)`,
       coupled directly to the `UniversalMath` adjoint-defect identity over `univOrderedCommRingCore F`
       on the exact same `G, i, phi`;
    3. Driving the `M166` gyrator clock with the exact same edge current `i e0` yields zero instantaneous
       gyrator power `gyrClk_gyratorV1 P (i e0) * i e0 + gyrClk_gyratorV2 P (i e0) * i e0 = 0`! -/
theorem b07_coupled_tellegen_adjoint_defect_cots_ledger
    {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E) (alpha : Fin E → F)
    (phi : Fin V → F) (i : Fin E → F)
    (e0 : Fin E) {I0 : F} (hI0 : I0 ≠ 0)
    (P : gyrClk_GyratorRLCClock F) (hL : (0 : F) < P.L) (hC : (0 : F) < P.C) :
    (finSum V (gainKcl_gainDivergence G alpha i) = finSum E (fun e => (1 - alpha e) * i e)) ∧
    (finSum V (gainKcl_gainDivergence G alpha (gainKcl_kroneckerEdge e0 I0)) = 0 ↔ alpha e0 = 1) ∧
    (let C := univOrderedCommRingCore F
     let L : (Fin E → F) → (Fin V → F) := univRingDivergence C G
     let L_adj : (Fin V → F) → (Fin E → F) := fun ψ e => C.neg (univRingCoboundary C G ψ e)
     univRingDot C (L i) phi =
       C.add (univRingDot C i (L_adj phi))
         (C.sub (univRingDot C (L i) phi) (univRingDot C i (L_adj phi)))) ∧
    (finSum V (gainKcl_gainDivergence G (fun _ => 1) i) +
      (gyrClk_gyratorV1 P (i e0) * i e0 + gyrClk_gyratorV2 P (i e0) * i e0) = 0) := by
  refine ⟨(gainKcl_global_gain_kcl_anomaly_identity G alpha i).1,
          (gainKcl_single_branch_kcl_conservation_iff_unit_gain G alpha e0 hI0).2,
          (univ_ring_adjoint_defect_dichotomy (univOrderedCommRingCore F)
            (univRingDivergence (univOrderedCommRingCore F) G)
            (fun ψ e => (univOrderedCommRingCore F).neg
              (univRingCoboundary (univOrderedCommRingCore F) G ψ e))
            i phi).1,
          ?_⟩
  rw [(gainKcl_global_gain_kcl_anomaly_identity G (fun _ => 1) i).1,
      (gyrClk_tellegen_gyrator_zero_power_and_quadrature_work_bilinear P hL hC).1 (i e0) (i e0),
      add_zero]
  rw [finSum_congr (fun e => by rw [sub_self, zero_mul])]
  exact finSum_zero E

/-! ### 3. Multi-Node `CircuitGraph` Interior-to-Boundary Discrete Poynting/Tellegen Flux Conservation -/


private theorem b07_ringFinSum_zero {R : Type u} (C : smc_CommRingCore R)
    (n : Nat) (f : Fin n → R) (hf : ∀ i, f i = C.zero) : univRingFinSum C n f = C.zero := by
  rw [(fun {_dx0} _dx1 _dx2 _dx3 _dx4 _dx5 => @_root_.AxiomaticCircuits.lift_finSum_congr _dx0 _dx1 _dx2 _dx3 _dx4 _dx5) C n f (fun _ => C.zero) hf]
  exact univ_semiring_fin_sum_const_zero (univCommRingToSemiring C) n


private theorem b07_ringDot_add_left {R : Type u} (C : smc_CommRingCore R) {n : Nat}
    (u v w : Fin n → R) :
    univRingDot C (fun i => C.add (u i) (v i)) w =
      C.add (univRingDot C u w) (univRingDot C v w) := by
  unfold univRingDot
  have hpt : ∀ i : Fin n, C.mul (C.add (u i) (v i)) (w i) =
      C.add (C.mul (u i) (w i)) (C.mul (v i) (w i)) :=
    fun i => C.right_distrib (u i) (v i) (w i)
  rw [(fun {_dx0} _dx1 _dx2 _dx3 _dx4 _dx5 => @_root_.AxiomaticCircuits.lift_finSum_congr _dx0 _dx1 _dx2 _dx3 _dx4 _dx5) C n _ _ hpt, _root_.AxiomaticCircuits.lift_finSum_add]

/-- **Theorem B07.3 (`b07_multi_node_circuit_graph_interior_boundary_tellegen_flux`)**:
    For ANY finite multi-node `CircuitGraph V E`, ANY vertex partition `isInterior : Fin V → Bool`,
    ANY node potential `phi : Fin V → F`, and ANY branch current `i : Fin E → F`:
    1. Splitting `phi = phi_int + phi_bdry` yields the exact discrete Green–Gauss / Poynting
       decomposition `⟨∇φ, i⟩ = -⟨φ_int, div i⟩ - ⟨φ_bdry, div i⟩`;
    2. Whenever KCL holds at every interior vertex (`∀ v, isInterior v = true → div i v = 0`),
       the interior volume term vanishes identically and total branch power equals pure boundary
       Poynting flux: `⟨∇φ, i⟩ = -⟨φ_bdry, div i⟩`. -/
theorem b07_multi_node_circuit_graph_interior_boundary_tellegen_flux
    {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E)
    (isInterior : Fin V → Bool)
    (phi : Fin V → F) (i : Fin E → F)
    (h_kcl_int : ∀ v : Fin V, isInterior v = true →
      univRingDivergence (univOrderedCommRingCore F) G i v = 0) :
    let C := univOrderedCommRingCore F
    let phi_int : Fin V → F := fun v => if isInterior v then phi v else C.zero
    let phi_bdry : Fin V → F := fun v => if isInterior v then C.zero else phi v
    (∀ v : Fin V, phi v = C.add (phi_int v) (phi_bdry v)) ∧
    (univRingDot C (univRingCoboundary C G phi) i =
      C.neg (C.add (univRingDot C phi_int (univRingDivergence C G i))
                   (univRingDot C phi_bdry (univRingDivergence C G i)))) ∧
    (univRingDot C (univRingCoboundary C G phi) i =
      C.neg (univRingDot C phi_bdry (univRingDivergence C G i))) := by
  intro C phi_int phi_bdry
  have h_split : ∀ v : Fin V, phi v = C.add (phi_int v) (phi_bdry v) := by
    intro v
    dsimp [phi_int, phi_bdry]
    cases isInterior v
    · exact (C.zero_add (phi v)).symm
    · exact (C.add_zero (phi v)).symm
  have h_tellegen := univ_ring_green_gauss_tellegen C G phi i
  have h_bulk :
      univRingDot C (univRingCoboundary C G phi) i =
      C.neg (univRingDot C phi (univRingDivergence C G i)) := by
    have h1 := congrArg (fun x => C.add x (C.neg (univRingDot C phi (univRingDivergence C G i)))) h_tellegen
    dsimp at h1
    rw [C.add_assoc, C.add_neg_cancel, C.add_zero, C.zero_add] at h1
    exact h1
  have h_dot_congr :
      univRingDot C phi (univRingDivergence C G i) =
      univRingDot C (fun v => C.add (phi_int v) (phi_bdry v)) (univRingDivergence C G i) := by
    unfold univRingDot
    exact (fun {_dx0} _dx1 _dx2 _dx3 _dx4 _dx5 => @_root_.AxiomaticCircuits.lift_finSum_congr _dx0 _dx1 _dx2 _dx3 _dx4 _dx5) C V _ _
      (fun v => congrArg (fun t => C.mul t (univRingDivergence C G i v)) (h_split v))
  have h_decomp :
      univRingDot C (univRingCoboundary C G phi) i =
      C.neg (C.add (univRingDot C phi_int (univRingDivergence C G i))
                   (univRingDot C phi_bdry (univRingDivergence C G i))) := by
    rw [h_bulk, h_dot_congr, b07_ringDot_add_left]
  have h_int_zero : univRingDot C phi_int (univRingDivergence C G i) = C.zero := by
    unfold univRingDot
    apply b07_ringFinSum_zero C V
    intro v
    dsimp [phi_int]
    cases hb : isInterior v
    · exact zero_mul _
    · rw [h_kcl_int v hb]
      exact mul_zero _
  have h_bdry :
      univRingDot C (univRingCoboundary C G phi) i =
      C.neg (univRingDot C phi_bdry (univRingDivergence C G i)) := by
    rw [h_decomp, h_int_zero, C.zero_add]
  exact ⟨h_split, h_decomp, h_bdry⟩

/-- Universal Core `UDiracCochainNetwork` Green–Gauss & Tellegen orthogonality over `UGrothIntRing`
    paired with `univ_ring_green_gauss_tellegen`. -/
theorem b07_universal_core_dirac_cochain_tellegen_orthogonality
    {V E : Nat} (N : FieldLean.Core.UDiracCochainNetwork FieldLean.Core.UGrothIntRing V E)
    (pot : Fin V → FieldLean.Core.UGrothPair Nat) (flow : Fin E → FieldLean.Core.UGrothPair Nat)
    (hkcl : ∀ v : Fin V,
      FieldLean.Core.UGrothIntSetoid.equiv
        (FieldLean.Core.uDivergence N flow v) FieldLean.Core.UGrothIntRing.zero) :
    FieldLean.Core.UGrothIntSetoid.equiv
      (FieldLean.Core.udot FieldLean.Core.UGrothIntRing (FieldLean.Core.uCoboundary N pot) flow)
      (FieldLean.Core.udot FieldLean.Core.UGrothIntRing pot (FieldLean.Core.uDivergence N flow)) ∧
    FieldLean.Core.UGrothIntSetoid.equiv
      (FieldLean.Core.udot FieldLean.Core.UGrothIntRing (FieldLean.Core.uCoboundary N pot) flow)
      FieldLean.Core.UGrothIntRing.zero :=
  let h := FieldLean.Core.uDirac_green_gauss_and_tellegen FieldLean.Core.UGrothIntRing N pot flow
  ⟨h.1, h.2 hkcl⟩

end AxiomaticCircuits
