/-! ## Module 53: Boundary-Only Non-Linearized Rank-1 Ratio Fault Tomography & Closed-Form Component-Aging Estimator -/

section BoundaryOnlySingleFrequencyFaultTomographyModule

variable {F : Type u} [OrderedField F]

/-! ### Section 53.1: Constructive Algebraic & Finite-Sum Helpers (`Init`-Only, Zero `Classical.choice`) -/

private theorem m53_one_ne_zero : (1 : F) ≠ 0 :=
  ne_of_gt OrderedField.zero_lt_one

private theorem m53_three_ne_zero : (3 : F) ≠ 0 :=
  ne_of_gt three_pos

private theorem m53_inv_ne_zero {a : F} (ha : a ≠ 0) : inv a ≠ 0 := by
  intro h0
  have h1 : (1 : F) = 0 := by
    rw [← mul_inv_cancel ha, h0, mul_zero]
  exact m53_one_ne_zero h1

private theorem m53_div_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  rw [div_eq_mul_inv]
  exact mul_ne_zero ha (m53_inv_ne_zero hb)

private theorem m53_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem m53_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem m53_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private theorem m53_div_div_cancel_denom {a b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / c) / (b / c) = a / b := by
  have hbc : b / c ≠ 0 := m53_div_ne_zero hb hc
  apply Eq.symm
  apply (eq_div_iff_mul_eq hbc).mpr
  apply eq_of_mul_right_cancel hc
  calc ((b / c) * (a / b)) * c
    _ = ((b / c) * c) * (a / b) := by
        rw [mul_assoc (b / c) (a / b) c, mul_comm (a / b) c, ← mul_assoc (b / c) c (a / b)]
    _ = b * (a / b) := by rw [div_mul_cancel b hc]
    _ = a := mul_div_cancel_left a hb
    _ = (a / c) * c := (div_mul_cancel a hc).symm

private theorem m53_sub_sub_sub_comm (a1 a2 b1 b2 : F) :
    (a1 - a2) - (b1 - b2) = (a1 - b1) - (a2 - b2) := by
  rw [sub_eq_add_neg (a1 - a2) (b1 - b2), neg_sub b1 b2,
      sub_add_sub_comm a1 a2 b2 b1,
      add_comm a2 b1,
      ← sub_add_sub_comm a1 b1 b2 a2,
      ← neg_sub a2 b2,
      ← sub_eq_add_neg (a1 - b1) (a2 - b2)]

theorem m53_finSum_ite_eq_right {n : Nat} (e0 : Fin n) (f : Fin n → F) :
    finSum n (fun e => if e = e0 then f e else 0) = f e0 := by
  have hcongr :
      finSum n (fun e => if e = e0 then f e else 0) =
      finSum n (fun e => if e0 = e then f e else 0) := by
    apply finSum_congr
    intro e
    cases (inferInstance : Decidable (e0 = e)) with
    | isTrue h => rw [if_pos h.symm, if_pos h]
    | isFalse h =>
      have hne : e ≠ e0 := fun he => h he.symm
      rw [if_neg hne, if_neg h]
  rw [hcongr, finSum_ite_eq]

private theorem m53_coboundary_sub {V E : Nat} (G : CircuitGraph V E)
    (phi1 phi2 : Fin V → F) (e : Fin E) :
    coboundary G (fun n => phi1 n - phi2 n) e =
      coboundary G phi1 e - coboundary G phi2 e := by
  unfold coboundary
  exact m53_sub_sub_sub_comm _ _ _ _

private theorem m53_divergence_sub {V E : Nat} (G : CircuitGraph V E)
    (i1 i2 : Fin E → F) (v : Fin V) :
    divergence G (fun e => i1 e - i2 e) v =
      divergence G i1 v - divergence G i2 v := by
  unfold divergence
  rw [← finSum_sub]
  apply finSum_congr
  intro e
  have hsrc :
      (if G.src e = v then i1 e - i2 e else (0 : F)) =
        (if G.src e = v then i1 e else 0) - (if G.src e = v then i2 e else 0) := by
    cases (inferInstance : Decidable (G.src e = v)) with
    | isTrue h => rw [if_pos h, if_pos h, if_pos h]
    | isFalse h => rw [if_neg h, if_neg h, if_neg h, sub_zero]
  have hdst :
      (if G.dst e = v then i1 e - i2 e else (0 : F)) =
        (if G.dst e = v then i1 e else 0) - (if G.dst e = v then i2 e else 0) := by
    cases (inferInstance : Decidable (G.dst e = v)) with
    | isTrue h => rw [if_pos h, if_pos h, if_pos h]
    | isFalse h => rw [if_neg h, if_neg h, if_neg h, sub_zero]
  rw [hsrc, hdst]
  exact m53_sub_sub_sub_comm _ _ _ _

/-! ### Section 53.2: Single-Branch Fault Model, Boundary Observables & Closed-Form Estimators -/

/-- Perturbed branch conductance profile when buried internal branch `e_fault` suffers
    an arbitrary large-signal conductance shift `dg` (from open-circuit crack `dg = -g e_fault`
    to near-dead-short `dg ≫ g e_fault`). -/
def m53_faultedConductance {E : Nat}
    (g : Fin E → F) (e_fault : Fin E) (dg : F) (e : Fin E) : F :=
  if e = e_fault then g e + dg else g e

/-- Operational resistive / single-frequency network equilibrium state `(phi, i, I_ext)`
    satisfying branch Ohm's law `i e = g e * coboundary G phi e` and nodal KCL
    `divergence G i v = I_ext v` on `G : CircuitGraph V E`. -/
structure m53_IsOhmKCLState {V E : Nat}
    (G : CircuitGraph V E) (g : Fin E → F)
    (phi : Fin V → F) (i : Fin E → F) (I_ext : Fin V → F) : Prop where
  ohm_law : ∀ e : Fin E, i e = g e * coboundary G phi e
  kcl_law : ∀ v : Fin V, divergence G i v = I_ext v

/-- Cross-port voltage-shift inner product `∑_n I_ext_B(n) * (phi_A_fault(n) - phi_A_healthy(n))`. -/
def m53_crossPortShift {V : Nat}
    (I_ext_B phi_A_fault phi_A_healthy : Fin V → F) : F :=
  finSum V (fun n => I_ext_B n * (phi_A_fault n - phi_A_healthy n))

/-- Strictly boundary-pad-only inner product accumulated exclusively over accessible external
    test pads (`isPad n = true`), completely ignoring all buried internal nodes (`isPad n = false`). -/
def m53_boundaryOnlyCrossShift {V : Nat}
    (isPad : Fin V → Bool) (I_ext_B phi_probe_fault phi_probe_healthy : Fin V → F) : F :=
  finSum V (fun n =>
    if isPad n = true then I_ext_B n * (phi_probe_fault n - phi_probe_healthy n) else 0)

/-- Unit current dipole across branch `e0 : Fin E` (`+1` injected at `G.src e0`, `-1` at `G.dst e0`),
    used to define the pre-calibrated healthy Thévenin driving-point transfer resistance `Z_th`. -/
def m53_edgeDipole {V E : Nat}
    (G : CircuitGraph V E) (e0 : Fin E) (v : Fin V) : F :=
  (if G.src e0 = v then (1 : F) else 0) - (if G.dst e0 = v then (1 : F) else 0)

/-- Exact closed-form rational Woodbury conductance-drift estimator from self-port boundary
    observable `obs_AA`, healthy branch voltage drop `dphi_A_h`, and healthy driving-point
    Thévenin transfer resistance `Z_th` across the localized fault branch. -/
def m53_woodburyConductanceEstimator (obs_AA dphi_A_h Z_th : F) : F :=
  (-obs_AA) / (sq dphi_A_h + Z_th * obs_AA)

/-- Generalized 4-wire Kelvin cross-port rational Woodbury conductance-drift estimator using
    distinct drive pattern `A` and high-impedance Kelvin voltage-sense weight pattern `B`. -/
def m53_generalCrossWoodburyEstimator (obs_AB dphi_A_h dphi_B_h Z_th : F) : F :=
  (-obs_AB) / (dphi_A_h * dphi_B_h + Z_th * obs_AB)

/-- Conventional first-order Taylor / linearized adjoint sensitivity estimator (which ignores
    nonlinear internal voltage self-screening `dphi_A_fault ≠ dphi_A_healthy`). -/
def m53_naiveLinearizedConductanceEstimator (obs_AA dphi_A_h : F) : F :=
  (-obs_AA) / sq dphi_A_h

/-- Exact branch resistance drift `ΔR = R_fault - R_healthy` from healthy conductance `g_e`
    and conductance shift `dg`. -/
def m53_resistanceDriftFromConductance (g_e dg : F) : F :=
  (-dg) / (g_e * (g_e + dg))

/-- Direct single-fraction boundary estimator for large-signal buried resistance drift `ΔR`
    from boundary measurement `obs_AA`, healthy conductance `g_e`, healthy drop `dphi_A_h`,
    and healthy Thévenin driving-point resistance `Z_th`. -/
def m53_directBoundaryResistanceDriftEstimator (obs_AA g_e dphi_A_h Z_th : F) : F :=
  obs_AA / (sq (g_e * dphi_A_h) + g_e * (g_e * Z_th - 1) * obs_AA)

/-- Multi-pattern `K × K` Cauchy-Binet / Gramian collinearity discrepancy functional for single-shot
    firmware fault localization against a pre-stored bank of `K` golden reference experiments. -/
def m53_gramianCollinearityResidual {E K : Nat}
    (obs : Fin K → F) (sig : Fin E → Fin K → F) (e_cand : Fin E) : F :=
  finSum K (fun k1 => finSum K (fun k2 =>
    sq (obs k1 * sig e_cand k2 - obs k2 * sig e_cand k1)))

/-! ### Section 53.3: Exact Fault Current Decomposition & Dipole Pairing Lemmas -/

theorem m53_fault_current_diff_decomp {V E : Nat}
    (G : CircuitGraph V E) (g : Fin E → F) (e_fault : Fin E) (dg : F)
    (phi_f phi_h : Fin V → F) (i_f i_h : Fin E → F)
    (hf : ∀ e : Fin E, i_f e = m53_faultedConductance g e_fault dg e * coboundary G phi_f e)
    (hh : ∀ e : Fin E, i_h e = g e * coboundary G phi_h e) (e : Fin E) :
    i_f e - i_h e =
      g e * (coboundary G phi_f e - coboundary G phi_h e) +
        (if e = e_fault then dg * coboundary G phi_f e else 0) := by
  rw [hf e, hh e]
  unfold m53_faultedConductance
  cases (inferInstance : Decidable (e = e_fault)) with
  | isTrue h =>
    rw [if_pos h, if_pos h, add_mul, mul_sub]
    calc (g e * coboundary G phi_f e + dg * coboundary G phi_f e) - g e * coboundary G phi_h e
      _ = (g e * coboundary G phi_f e + (-(g e * coboundary G phi_h e))) +
            dg * coboundary G phi_f e := by
          rw [sub_eq_add_neg, add_assoc (g e * coboundary G phi_f e),
              add_comm (dg * coboundary G phi_f e), ← add_assoc]
      _ = (g e * coboundary G phi_f e - g e * coboundary G phi_h e) +
            dg * coboundary G phi_f e := by
          rw [← sub_eq_add_neg]
  | isFalse h =>
    rw [if_neg h, if_neg h, add_zero, mul_sub]

theorem m53_edgeDipole_pairing {V E : Nat}
    (G : CircuitGraph V E) (e0 : Fin E) (psi : Fin V → F) :
    finSum V (fun v => m53_edgeDipole G e0 v * psi v) = coboundary G psi e0 := by
  unfold m53_edgeDipole coboundary
  have hcongr :
      finSum V (fun v =>
        ((if G.src e0 = v then (1 : F) else 0) - (if G.dst e0 = v then (1 : F) else 0)) * psi v) =
      finSum V (fun v =>
        (if G.src e0 = v then psi v else 0) - (if G.dst e0 = v then psi v else 0)) := by
    apply finSum_congr
    intro v
    rw [sub_mul]
    have hs : (if G.src e0 = v then (1 : F) else 0) * psi v =
        (if G.src e0 = v then psi v else 0) := by
      cases (inferInstance : Decidable (G.src e0 = v)) with
      | isTrue h => rw [if_pos h, if_pos h, one_mul]
      | isFalse h => rw [if_neg h, if_neg h, zero_mul]
    have hd : (if G.dst e0 = v then (1 : F) else 0) * psi v =
        (if G.dst e0 = v then psi v else 0) := by
      cases (inferInstance : Decidable (G.dst e0 = v)) with
      | isTrue h => rw [if_pos h, if_pos h, one_mul]
      | isFalse h => rw [if_neg h, if_neg h, zero_mul]
    rw [hs, hd]
  rw [hcongr, finSum_sub, finSum_ite_eq V (G.src e0), finSum_ite_eq V (G.dst e0)]

/-! ### Section 53.4: Flagship Theorems (`invented_...`) -/

/-- **Theorem 53.1 (`invented_boundary_fault_exact_cross_tellegen_identity`)**:
    **Exact Large-Signal Cross-Tellegen Single-Branch Fault Bilinear Identity**.
    For ANY `V`-node, `E`-branch passive network on `G : CircuitGraph V E` whose branch `e_fault`
    changes conductance by ANY arbitrarily large `dg`, if `(phi_A_fault, I_ext_A)` is a test
    experiment on the faulted board, `(phi_A_healthy, I_ext_A)` is the same current-injection
    experiment on the healthy golden board, and `(phi_B_healthy, I_ext_B)` is ANY pre-calibrated
    reference experiment on the healthy golden board, then the cross-port voltage shift satisfies
    `∑_n I_ext_B(n) * (phi_A_fault(n) - phi_A_healthy(n)) = -dg * dphi_A_fault(e_fault) * dphi_B_healthy(e_fault)`
    **identically** — with ZERO small-`dg` Taylor linearization error! -/
theorem invented_boundary_fault_exact_cross_tellegen_identity
    {V E : Nat} (G : CircuitGraph V E) (g : Fin E → F)
    (e_fault : Fin E) (dg : F)
    (phi_A_fault phi_A_healthy phi_B_healthy : Fin V → F)
    (i_A_fault i_A_healthy i_B_healthy : Fin E → F)
    (I_ext_A I_ext_B : Fin V → F)
    (hA_fault : m53_IsOhmKCLState G (m53_faultedConductance g e_fault dg)
      phi_A_fault i_A_fault I_ext_A)
    (hA_healthy : m53_IsOhmKCLState G g phi_A_healthy i_A_healthy I_ext_A)
    (hB_healthy : m53_IsOhmKCLState G g phi_B_healthy i_B_healthy I_ext_B) :
    finSum V (fun n => I_ext_B n * (phi_A_fault n - phi_A_healthy n)) =
      -dg * coboundary G phi_A_fault e_fault * coboundary G phi_B_healthy e_fault := by
  have h_lhs_dgg :
      finSum V (fun n => I_ext_B n * (phi_A_fault n - phi_A_healthy n)) =
        finSum E (fun e =>
          coboundary G phi_B_healthy e *
            (g e * (coboundary G phi_A_fault e - coboundary G phi_A_healthy e))) := by
    calc finSum V (fun n => I_ext_B n * (phi_A_fault n - phi_A_healthy n))
      _ = dot (fun n => phi_A_fault n - phi_A_healthy n) (divergence G i_B_healthy) := by
          unfold dot
          apply finSum_congr
          intro n
          rw [hB_healthy.kcl_law n, mul_comm]
      _ = dot (coboundary G (fun n => phi_A_fault n - phi_A_healthy n)) i_B_healthy :=
          (discrete_green_gauss G (fun n => phi_A_fault n - phi_A_healthy n) i_B_healthy).symm
      _ = finSum E (fun e =>
            coboundary G phi_B_healthy e *
              (g e * (coboundary G phi_A_fault e - coboundary G phi_A_healthy e))) := by
          unfold dot
          apply finSum_congr
          intro e
          rw [m53_coboundary_sub, hB_healthy.ohm_law e]
          let dA : F := coboundary G phi_A_fault e - coboundary G phi_A_healthy e
          let dB : F := coboundary G phi_B_healthy e
          calc dA * (g e * dB)
            _ = (g e * dB) * dA := mul_comm dA (g e * dB)
            _ = (dB * g e) * dA := by rw [mul_comm (g e) dB]
            _ = dB * (g e * dA) := mul_assoc dB (g e) dA
  have h_div_diff_zero :
      ∀ v : Fin V, divergence G (fun e => i_A_fault e - i_A_healthy e) v = 0 := by
    intro v
    rw [m53_divergence_sub, hA_fault.kcl_law v, hA_healthy.kcl_law v, sub_self]
  have h_orth :
      dot (coboundary G phi_B_healthy) (fun e => i_A_fault e - i_A_healthy e) = 0 := by
    rw [discrete_green_gauss]
    exact dot_zero_right phi_B_healthy _ h_div_diff_zero
  have h_expand :
      dot (coboundary G phi_B_healthy) (fun e => i_A_fault e - i_A_healthy e) =
        finSum E (fun e =>
          coboundary G phi_B_healthy e *
            (g e * (coboundary G phi_A_fault e - coboundary G phi_A_healthy e))) +
        (dg * coboundary G phi_A_fault e_fault) * coboundary G phi_B_healthy e_fault := by
    unfold dot
    have h1 :
        finSum E (fun e => coboundary G phi_B_healthy e * (i_A_fault e - i_A_healthy e)) =
        finSum E (fun e =>
          coboundary G phi_B_healthy e *
            (g e * (coboundary G phi_A_fault e - coboundary G phi_A_healthy e)) +
          (if e = e_fault then
            coboundary G phi_B_healthy e * (dg * coboundary G phi_A_fault e) else 0)) := by
      apply finSum_congr
      intro e
      rw [m53_fault_current_diff_decomp G g e_fault dg phi_A_fault phi_A_healthy
            i_A_fault i_A_healthy hA_fault.ohm_law hA_healthy.ohm_law e,
          mul_add, mul_ite_zero]
    rw [h1, finSum_add,
        m53_finSum_ite_eq_right e_fault
          (fun e => coboundary G phi_B_healthy e * (dg * coboundary G phi_A_fault e)),
        mul_comm (coboundary G phi_B_healthy e_fault) (dg * coboundary G phi_A_fault e_fault)]
  have h_sum_zero :
      finSum V (fun n => I_ext_B n * (phi_A_fault n - phi_A_healthy n)) +
        (dg * coboundary G phi_A_fault e_fault) * coboundary G phi_B_healthy e_fault = 0 := by
    rw [h_lhs_dgg, ← h_expand, h_orth]
  rw [add_comm] at h_sum_zero
  have h_neg := eq_neg_of_add_eq_zero h_sum_zero
  calc finSum V (fun n => I_ext_B n * (phi_A_fault n - phi_A_healthy n))
    _ = -((dg * coboundary G phi_A_fault e_fault) * coboundary G phi_B_healthy e_fault) := h_neg
    _ = (-(dg * coboundary G phi_A_fault e_fault)) * coboundary G phi_B_healthy e_fault :=
        (neg_mul _ _).symm
    _ = (-dg * coboundary G phi_A_fault e_fault) * coboundary G phi_B_healthy e_fault := by
        rw [neg_mul dg (coboundary G phi_A_fault e_fault)]

/-- **Theorem 53.2 (`invented_boundary_pad_only_zero_internal_probe_observability`)**:
    **Zero-Internal-Probe Boundary-Pad Reduction Theorem**.
    When reference experiment `B` injects/extracts current exclusively through accessible boundary
    test pads (`∀ n, isPad n = false → I_ext_B n = 0`), ANY firmware readout vectors
    `phi_probe_fault, phi_probe_healthy` that agree with the true board potentials ONLY on the
    accessible boundary pads (and may be `0` or completely unmeasured on every buried internal node)
    evaluate strictly from boundary pads to the exact Cross-Tellegen bilinear fault signature! -/
theorem invented_boundary_pad_only_zero_internal_probe_observability
    {V E : Nat} (G : CircuitGraph V E) (g : Fin E → F)
    (isPad : Fin V → Bool) (e_fault : Fin E) (dg : F)
    (phi_A_fault phi_A_healthy phi_B_healthy : Fin V → F)
    (phi_probe_fault phi_probe_healthy : Fin V → F)
    (i_A_fault i_A_healthy i_B_healthy : Fin E → F)
    (I_ext_A I_ext_B : Fin V → F)
    (hA_fault : m53_IsOhmKCLState G (m53_faultedConductance g e_fault dg)
      phi_A_fault i_A_fault I_ext_A)
    (hA_healthy : m53_IsOhmKCLState G g phi_A_healthy i_A_healthy I_ext_A)
    (hB_healthy : m53_IsOhmKCLState G g phi_B_healthy i_B_healthy I_ext_B)
    (hB_boundary_only : ∀ n : Fin V, isPad n = false → I_ext_B n = 0)
    (h_probe_fault : ∀ n : Fin V, isPad n = true → phi_probe_fault n = phi_A_fault n)
    (h_probe_healthy : ∀ n : Fin V, isPad n = true → phi_probe_healthy n = phi_A_healthy n) :
    m53_boundaryOnlyCrossShift isPad I_ext_B phi_probe_fault phi_probe_healthy =
      -dg * coboundary G phi_A_fault e_fault * coboundary G phi_B_healthy e_fault := by
  have h_eq_full :
      m53_boundaryOnlyCrossShift isPad I_ext_B phi_probe_fault phi_probe_healthy =
        finSum V (fun n => I_ext_B n * (phi_A_fault n - phi_A_healthy n)) := by
    unfold m53_boundaryOnlyCrossShift
    apply finSum_congr
    intro n
    cases hpad : isPad n with
    | true =>
      rw [if_pos rfl, h_probe_fault n hpad, h_probe_healthy n hpad]
    | false =>
      have hne : (false = true) → False := fun hc => by cases hc
      rw [if_neg hne, hB_boundary_only n hpad, zero_mul]
  rw [h_eq_full]
  exact invented_boundary_fault_exact_cross_tellegen_identity G g e_fault dg
    phi_A_fault phi_A_healthy phi_B_healthy i_A_fault i_A_healthy i_B_healthy
    I_ext_A I_ext_B hA_fault hA_healthy hB_healthy

/-- **Theorem 53.3 (`invented_boundary_self_screening_cancellation_cross_ratio`)**:
    **Exact Nonlinear Self-Screening & Fault-Magnitude Cancellation Identity**.
    Projecting a SINGLE live boundary voltage-shift measurement `Δphi_A` from the faulted board
    against TWO pre-stored healthy golden boundary patterns `B` and `C` causes BOTH unknown
    fault magnitude `dg` AND unknown nonlinearly self-screened internal voltage drop
    `coboundary G phi_A_fault e_fault` to cancel out identically! -/
theorem invented_boundary_self_screening_cancellation_cross_ratio
    {V E : Nat} (G : CircuitGraph V E) (g : Fin E → F)
    (e_fault : Fin E) (dg : F)
    (phi_A_fault phi_A_healthy phi_B_healthy phi_C_healthy : Fin V → F)
    (i_A_fault i_A_healthy i_B_healthy i_C_healthy : Fin E → F)
    (I_ext_A I_ext_B I_ext_C : Fin V → F)
    (hA_fault : m53_IsOhmKCLState G (m53_faultedConductance g e_fault dg)
      phi_A_fault i_A_fault I_ext_A)
    (hA_healthy : m53_IsOhmKCLState G g phi_A_healthy i_A_healthy I_ext_A)
    (hB_healthy : m53_IsOhmKCLState G g phi_B_healthy i_B_healthy I_ext_B)
    (hC_healthy : m53_IsOhmKCLState G g phi_C_healthy i_C_healthy I_ext_C) :
    m53_crossPortShift I_ext_B phi_A_fault phi_A_healthy * coboundary G phi_C_healthy e_fault =
      m53_crossPortShift I_ext_C phi_A_fault phi_A_healthy * coboundary G phi_B_healthy e_fault := by
  unfold m53_crossPortShift
  rw [invented_boundary_fault_exact_cross_tellegen_identity G g e_fault dg
        phi_A_fault phi_A_healthy phi_B_healthy i_A_fault i_A_healthy i_B_healthy
        I_ext_A I_ext_B hA_fault hA_healthy hB_healthy,
      invented_boundary_fault_exact_cross_tellegen_identity G g e_fault dg
        phi_A_fault phi_A_healthy phi_C_healthy i_A_fault i_A_healthy i_C_healthy
        I_ext_A I_ext_C hA_fault hA_healthy hC_healthy]
  let α : F := -dg * coboundary G phi_A_fault e_fault
  show (α * coboundary G phi_B_healthy e_fault) * coboundary G phi_C_healthy e_fault =
       (α * coboundary G phi_C_healthy e_fault) * coboundary G phi_B_healthy e_fault
  rw [mul_assoc α (coboundary G phi_B_healthy e_fault) (coboundary G phi_C_healthy e_fault),
      mul_comm (coboundary G phi_B_healthy e_fault) (coboundary G phi_C_healthy e_fault),
      ← mul_assoc α (coboundary G phi_C_healthy e_fault) (coboundary G phi_B_healthy e_fault)]

/-- **Theorem 53.4 (`invented_boundary_ratio_fault_localization_uniqueness`)**:
    **Boundary-Only Scale-Invariant Ratio Fault Localization & Uniqueness Theorem**.
    For any active non-trivial fault (`dg ≠ 0` and `coboundary G phi_A_fault e_fault ≠ 0`):
    1. Any candidate branch `e_cand` whose pre-calibrated healthy sensitivity vector
       `(dphi_B(e_cand), dphi_C(e_cand))` is linearly independent of `e_fault`'s vector is
       provably excluded by the single-shot boundary cross-ratio test; and
    2. Whenever `(B, C)` distinguishes `e_fault` from every other branch `e ≠ e_fault`,
       the boundary cross-ratio equation holds if and only if `e_cand = e_fault`! -/
theorem invented_boundary_ratio_fault_localization_uniqueness
    {V E : Nat} (G : CircuitGraph V E) (g : Fin E → F)
    (e_fault : Fin E) (dg : F)
    (phi_A_fault phi_A_healthy phi_B_healthy phi_C_healthy : Fin V → F)
    (i_A_fault i_A_healthy i_B_healthy i_C_healthy : Fin E → F)
    (I_ext_A I_ext_B I_ext_C : Fin V → F)
    (hA_fault : m53_IsOhmKCLState G (m53_faultedConductance g e_fault dg)
      phi_A_fault i_A_fault I_ext_A)
    (hA_healthy : m53_IsOhmKCLState G g phi_A_healthy i_A_healthy I_ext_A)
    (hB_healthy : m53_IsOhmKCLState G g phi_B_healthy i_B_healthy I_ext_B)
    (hC_healthy : m53_IsOhmKCLState G g phi_C_healthy i_C_healthy I_ext_C)
    (hdg : dg ≠ 0)
    (hdphi_fault : coboundary G phi_A_fault e_fault ≠ 0) :
    (∀ e_cand : Fin E,
      coboundary G phi_B_healthy e_fault * coboundary G phi_C_healthy e_cand ≠
        coboundary G phi_C_healthy e_fault * coboundary G phi_B_healthy e_cand →
      m53_crossPortShift I_ext_B phi_A_fault phi_A_healthy * coboundary G phi_C_healthy e_cand ≠
        m53_crossPortShift I_ext_C phi_A_fault phi_A_healthy * coboundary G phi_B_healthy e_cand) ∧
    ((∀ e_cand : Fin E, e_cand ≠ e_fault →
        coboundary G phi_B_healthy e_fault * coboundary G phi_C_healthy e_cand ≠
          coboundary G phi_C_healthy e_fault * coboundary G phi_B_healthy e_cand) →
      ∀ e_cand : Fin E,
        (m53_crossPortShift I_ext_B phi_A_fault phi_A_healthy * coboundary G phi_C_healthy e_cand =
          m53_crossPortShift I_ext_C phi_A_fault phi_A_healthy * coboundary G phi_B_healthy e_cand) ↔
        e_cand = e_fault) := by
  have hneg_dg : -dg ≠ 0 := fun h0 => hdg (eq_zero_of_neg_eq_zero h0)
  have hα_ne : -dg * coboundary G phi_A_fault e_fault ≠ 0 :=
    mul_ne_zero hneg_dg hdphi_fault
  have hObsB :
      m53_crossPortShift I_ext_B phi_A_fault phi_A_healthy =
        (-dg * coboundary G phi_A_fault e_fault) * coboundary G phi_B_healthy e_fault :=
    invented_boundary_fault_exact_cross_tellegen_identity G g e_fault dg
      phi_A_fault phi_A_healthy phi_B_healthy i_A_fault i_A_healthy i_B_healthy
      I_ext_A I_ext_B hA_fault hA_healthy hB_healthy
  have hObsC :
      m53_crossPortShift I_ext_C phi_A_fault phi_A_healthy =
        (-dg * coboundary G phi_A_fault e_fault) * coboundary G phi_C_healthy e_fault :=
    invented_boundary_fault_exact_cross_tellegen_identity G g e_fault dg
      phi_A_fault phi_A_healthy phi_C_healthy i_A_fault i_A_healthy i_C_healthy
      I_ext_A I_ext_C hA_fault hA_healthy hC_healthy
  have h_excl :
      ∀ e_cand : Fin E,
        coboundary G phi_B_healthy e_fault * coboundary G phi_C_healthy e_cand ≠
          coboundary G phi_C_healthy e_fault * coboundary G phi_B_healthy e_cand →
        m53_crossPortShift I_ext_B phi_A_fault phi_A_healthy * coboundary G phi_C_healthy e_cand ≠
          m53_crossPortShift I_ext_C phi_A_fault phi_A_healthy * coboundary G phi_B_healthy e_cand := by
    intro e_cand h_indep h_eq
    rw [hObsB, hObsC,
        mul_assoc (-dg * coboundary G phi_A_fault e_fault),
        mul_assoc (-dg * coboundary G phi_A_fault e_fault)] at h_eq
    have h_cancel :
        coboundary G phi_B_healthy e_fault * coboundary G phi_C_healthy e_cand =
          coboundary G phi_C_healthy e_fault * coboundary G phi_B_healthy e_cand := by
      apply eq_of_mul_right_cancel hα_ne
      rw [mul_comm _ (-dg * coboundary G phi_A_fault e_fault),
          h_eq,
          mul_comm (-dg * coboundary G phi_A_fault e_fault) _]
    exact h_indep h_cancel
  refine ⟨h_excl, ?_⟩
  intro h_sep e_cand
  constructor
  · intro h_match
    cases (inferInstance : Decidable (e_cand = e_fault)) with
    | isTrue heq => exact heq
    | isFalse hne => exact False.elim (h_excl e_cand (h_sep e_cand hne) h_match)
  · intro heq
    rw [heq]
    exact invented_boundary_self_screening_cancellation_cross_ratio G g e_fault dg
      phi_A_fault phi_A_healthy phi_B_healthy phi_C_healthy
      i_A_fault i_A_healthy i_B_healthy i_C_healthy
      I_ext_A I_ext_B I_ext_C hA_fault hA_healthy hB_healthy hC_healthy

/-- **Theorem 53.5 (`invented_multi_pattern_gramian_fault_uniqueness`)**:
    **`K`-Pattern Cauchy-Binet / Gramian Collinearity Localization Metric**.
    Against an arbitrary firmware bank of `K` pre-stored healthy golden boundary patterns,
    the quadratic Gramian collinearity residual `m53_gramianCollinearityResidual obs sig e_cand`
    vanishes identically at the true fault branch `e_fault` (for ANY `dg`), is non-negative for
    every branch, and is **strictly positive (`> 0`)** for every false candidate `e_cand`
    distinguished from `e_fault` by at least one pattern pair `(k1, k2)`! -/
theorem invented_multi_pattern_gramian_fault_uniqueness
    {V E K : Nat} (G : CircuitGraph V E) (g : Fin E → F)
    (e_fault : Fin E) (dg : F)
    (phi_A_fault phi_A_healthy : Fin V → F)
    (i_A_fault i_A_healthy : Fin E → F)
    (I_ext_A : Fin V → F)
    (phi_bank : Fin K → Fin V → F)
    (i_bank : Fin K → Fin E → F)
    (I_bank : Fin K → Fin V → F)
    (hA_fault : m53_IsOhmKCLState G (m53_faultedConductance g e_fault dg)
      phi_A_fault i_A_fault I_ext_A)
    (hA_healthy : m53_IsOhmKCLState G g phi_A_healthy i_A_healthy I_ext_A)
    (h_bank : ∀ k : Fin K, m53_IsOhmKCLState G g (phi_bank k) (i_bank k) (I_bank k)) :
    let obs : Fin K → F := fun k => m53_crossPortShift (I_bank k) phi_A_fault phi_A_healthy
    let sig : Fin E → Fin K → F := fun e k => coboundary G (phi_bank k) e
    m53_gramianCollinearityResidual obs sig e_fault = 0 ∧
    (∀ e_cand : Fin E, (0 : F) ≤ m53_gramianCollinearityResidual obs sig e_cand) ∧
    (dg ≠ 0 → coboundary G phi_A_fault e_fault ≠ 0 →
      ∀ (e_cand : Fin E) (k1 k2 : Fin K),
        sig e_fault k1 * sig e_cand k2 ≠ sig e_fault k2 * sig e_cand k1 →
        (0 : F) < m53_gramianCollinearityResidual obs sig e_cand) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold m53_gramianCollinearityResidual
    calc finSum K (fun k1 => finSum K (fun k2 =>
            sq (m53_crossPortShift (I_bank k1) phi_A_fault phi_A_healthy *
                  coboundary G (phi_bank k2) e_fault -
                m53_crossPortShift (I_bank k2) phi_A_fault phi_A_healthy *
                  coboundary G (phi_bank k1) e_fault)))
      _ = finSum K (fun _ => (0 : F)) := by
          apply finSum_congr
          intro k1
          calc finSum K (fun k2 =>
                  sq (m53_crossPortShift (I_bank k1) phi_A_fault phi_A_healthy *
                        coboundary G (phi_bank k2) e_fault -
                      m53_crossPortShift (I_bank k2) phi_A_fault phi_A_healthy *
                        coboundary G (phi_bank k1) e_fault))
            _ = finSum K (fun _ => (0 : F)) := by
                apply finSum_congr
                intro k2
                have h_eq :=
                  invented_boundary_self_screening_cancellation_cross_ratio G g e_fault dg
                    phi_A_fault phi_A_healthy (phi_bank k1) (phi_bank k2)
                    i_A_fault i_A_healthy (i_bank k1) (i_bank k2)
                    I_ext_A (I_bank k1) (I_bank k2)
                    hA_fault hA_healthy (h_bank k1) (h_bank k2)
                rw [h_eq, sub_self]
                unfold sq
                exact mul_zero 0
            _ = 0 := finSum_zero K
      _ = 0 := finSum_zero K
  · intro e_cand
    unfold m53_gramianCollinearityResidual
    apply finSum_nonneg
    intro k1
    apply finSum_nonneg
    intro k2
    exact sq_nonneg _
  · intro hdg hdphi e_cand k1 k2 h_sep
    unfold m53_gramianCollinearityResidual
    have h_pair :=
      (invented_boundary_ratio_fault_localization_uniqueness G g e_fault dg
        phi_A_fault phi_A_healthy (phi_bank k1) (phi_bank k2)
        i_A_fault i_A_healthy (i_bank k1) (i_bank k2)
        I_ext_A (I_bank k1) (I_bank k2)
        hA_fault hA_healthy (h_bank k1) (h_bank k2) hdg hdphi).1 e_cand h_sep
    have h_diff_ne :
        m53_crossPortShift (I_bank k1) phi_A_fault phi_A_healthy *
            coboundary G (phi_bank k2) e_cand -
          m53_crossPortShift (I_bank k2) phi_A_fault phi_A_healthy *
            coboundary G (phi_bank k1) e_cand ≠ 0 :=
      fun h0 => h_pair (sub_eq_zero_iff.mp h0)
    have h_inner_pos :
        (0 : F) < finSum K (fun j =>
          sq (m53_crossPortShift (I_bank k1) phi_A_fault phi_A_healthy *
                coboundary G (phi_bank j) e_cand -
              m53_crossPortShift (I_bank j) phi_A_fault phi_A_healthy *
                coboundary G (phi_bank k1) e_cand)) :=
      finSum_pos_of_pos_at K _ (fun _ => sq_nonneg _) k2 (sq_pos_of_ne_zero h_diff_ne)
    exact finSum_pos_of_pos_at K _
      (fun _ => finSum_nonneg K _ (fun _ => sq_nonneg _)) k1 h_inner_pos

/-- **Theorem 53.6 (`invented_exact_woodbury_internal_drop_self_screening_law`)**:
    **Exact Graph-Theoretic Woodbury Internal Self-Screening Law (Zero Matrix-Inverse Library)**.
    Let `(phi_th, i_th)` be ANY healthy equilibrium response to a unit current dipole
    `m53_edgeDipole G e_fault` across `e_fault`, with driving-point Thévenin transfer resistance
    `Z_th := coboundary G phi_th e_fault`. Applying Cross-Tellegen against `phi_th` yields:
    1. `(1 + dg * Z_th) * dphi_A_fault(e_fault) = dphi_A_healthy(e_fault)` identically;
    2. Whenever `1 + dg * Z_th ≠ 0`, `dphi_A_fault(e_fault) = dphi_A_healthy(e_fault) / (1 + dg * Z_th)`;
    3. Every cross-port shift `Obs(A, B)` and self-port shift `Obs(A, A)` reduces explicitly to
       rational closed form in known healthy quantities and `dg`! -/
theorem invented_exact_woodbury_internal_drop_self_screening_law
    {V E : Nat} (G : CircuitGraph V E) (g : Fin E → F)
    (e_fault : Fin E) (dg : F)
    (phi_A_fault phi_A_healthy phi_B_healthy phi_th : Fin V → F)
    (i_A_fault i_A_healthy i_B_healthy i_th : Fin E → F)
    (I_ext_A I_ext_B : Fin V → F)
    (hA_fault : m53_IsOhmKCLState G (m53_faultedConductance g e_fault dg)
      phi_A_fault i_A_fault I_ext_A)
    (hA_healthy : m53_IsOhmKCLState G g phi_A_healthy i_A_healthy I_ext_A)
    (hB_healthy : m53_IsOhmKCLState G g phi_B_healthy i_B_healthy I_ext_B)
    (hth_healthy : m53_IsOhmKCLState G g phi_th i_th (m53_edgeDipole G e_fault)) :
    let Z_th : F := coboundary G phi_th e_fault
    (1 + dg * Z_th) * coboundary G phi_A_fault e_fault = coboundary G phi_A_healthy e_fault ∧
    (1 + dg * Z_th ≠ 0 →
      coboundary G phi_A_fault e_fault =
        coboundary G phi_A_healthy e_fault / (1 + dg * Z_th) ∧
      m53_crossPortShift I_ext_B phi_A_fault phi_A_healthy =
        (-dg * coboundary G phi_A_healthy e_fault * coboundary G phi_B_healthy e_fault) /
          (1 + dg * Z_th) ∧
      m53_crossPortShift I_ext_A phi_A_fault phi_A_healthy =
        (-dg * sq (coboundary G phi_A_healthy e_fault)) / (1 + dg * Z_th)) := by
  dsimp only
  have h_tellegen_th :=
    invented_boundary_fault_exact_cross_tellegen_identity G g e_fault dg
      phi_A_fault phi_A_healthy phi_th i_A_fault i_A_healthy i_th
      I_ext_A (m53_edgeDipole G e_fault) hA_fault hA_healthy hth_healthy
  rw [m53_edgeDipole_pairing G e_fault (fun n => phi_A_fault n - phi_A_healthy n),
      m53_coboundary_sub] at h_tellegen_th
  have h_screen :
      (1 + dg * coboundary G phi_th e_fault) * coboundary G phi_A_fault e_fault =
        coboundary G phi_A_healthy e_fault := by
    let df : F := coboundary G phi_A_fault e_fault
    let dh : F := coboundary G phi_A_healthy e_fault
    let Z : F := coboundary G phi_th e_fault
    have h1 : df - dh = -(dg * Z * df) := by
      calc df - dh
        _ = (-dg * df) * Z := h_tellegen_th
        _ = (-(dg * df)) * Z := by rw [neg_mul dg df]
        _ = -((dg * df) * Z) := neg_mul (dg * df) Z
        _ = -(dg * Z * df) := by
            rw [mul_assoc dg df Z, mul_comm df Z, ← mul_assoc dg Z df]
    calc (1 + dg * Z) * df
      _ = df + dg * Z * df := by rw [add_mul, one_mul]
      _ = dh := by
          apply add_right_cancel (c := -dh)
          rw [← sub_eq_add_neg dh dh, sub_self]
          calc (df + dg * Z * df) + (-dh)
            _ = (df - dh) + dg * Z * df := by
                rw [add_assoc df (dg * Z * df) (-dh),
                    add_comm (dg * Z * df) (-dh),
                    ← add_assoc df (-dh) (dg * Z * df),
                    ← sub_eq_add_neg]
            _ = -(dg * Z * df) + dg * Z * df := by rw [h1]
            _ = 0 := neg_add_cancel _
  refine ⟨h_screen, ?_⟩
  intro hD_ne
  have h_df_div :
      coboundary G phi_A_fault e_fault =
        coboundary G phi_A_healthy e_fault / (1 + dg * coboundary G phi_th e_fault) :=
    (eq_div_iff_mul_eq hD_ne).mpr h_screen
  have h_obs_AB :
      m53_crossPortShift I_ext_B phi_A_fault phi_A_healthy =
        (-dg * coboundary G phi_A_healthy e_fault * coboundary G phi_B_healthy e_fault) /
          (1 + dg * coboundary G phi_th e_fault) := by
    unfold m53_crossPortShift
    rw [invented_boundary_fault_exact_cross_tellegen_identity G g e_fault dg
          phi_A_fault phi_A_healthy phi_B_healthy i_A_fault i_A_healthy i_B_healthy
          I_ext_A I_ext_B hA_fault hA_healthy hB_healthy,
        h_df_div]
    let dhA : F := coboundary G phi_A_healthy e_fault
    let dhB : F := coboundary G phi_B_healthy e_fault
    let D : F := 1 + dg * coboundary G phi_th e_fault
    show (-dg * (dhA / D)) * dhB = (-dg * dhA * dhB) / D
    rw [div_eq_mul_inv dhA D, div_eq_mul_inv (-dg * dhA * dhB) D,
        ← mul_assoc (-dg) dhA (inv D),
        mul_assoc (-dg * dhA) (inv D) dhB,
        mul_comm (inv D) dhB,
        ← mul_assoc (-dg * dhA) dhB (inv D)]
  have h_obs_AA :
      m53_crossPortShift I_ext_A phi_A_fault phi_A_healthy =
        (-dg * sq (coboundary G phi_A_healthy e_fault)) /
          (1 + dg * coboundary G phi_th e_fault) := by
    unfold m53_crossPortShift
    rw [invented_boundary_fault_exact_cross_tellegen_identity G g e_fault dg
          phi_A_fault phi_A_healthy phi_A_healthy i_A_fault i_A_healthy i_A_healthy
          I_ext_A I_ext_A hA_fault hA_healthy hA_healthy,
        h_df_div]
    unfold sq
    let dhA : F := coboundary G phi_A_healthy e_fault
    let D : F := 1 + dg * coboundary G phi_th e_fault
    show (-dg * (dhA / D)) * dhA = (-dg * (dhA * dhA)) / D
    rw [div_eq_mul_inv dhA D, div_eq_mul_inv (-dg * (dhA * dhA)) D,
        ← mul_assoc (-dg) dhA (inv D),
        mul_assoc (-dg * dhA) (inv D) dhA,
        mul_comm (inv D) dhA,
        ← mul_assoc (-dg * dhA) dhA (inv D),
        mul_assoc (-dg) dhA dhA]
  exact ⟨h_df_div, h_obs_AB, h_obs_AA⟩

/-- **Theorem 53.7 (`invented_passive_thevenin_woodbury_positivity_guarantee`)**:
    **Universal Passive Woodbury Non-Degeneracy & Positivity Theorem**.
    On ANY passive healthy network (`∀ e, 0 ≤ g e`), `discrete_green_gauss` alone implies:
    1. `0 ≤ Z_th` and `g e_fault * sq Z_th ≤ Z_th` (`Z_th ≤ 1 / g e_fault`);
    2. For ANY fault preserving positive branch conductance (`0 < g e_fault + dg` — from `-99.999%`
       hairline crack to `+100000%` short, or parasitic solder bridging across an open gap),
       `0 < 1 + dg * Z_th` holds unconditionally;
    3. Even for a `100%` complete open-circuit fracture (`g e_fault + dg = 0`), whenever at least
       one parallel branch `e_alt ≠ e_fault` carries nonzero dipole drop with `0 < g e_alt`,
       `0 < 1 + dg * Z_th` STILL holds strictly! -/
theorem invented_passive_thevenin_woodbury_positivity_guarantee
    {V E : Nat} (G : CircuitGraph V E) (g : Fin E → F)
    (e_fault : Fin E) (dg : F)
    (phi_th : Fin V → F) (i_th : Fin E → F)
    (hg_nonneg : ∀ e : Fin E, (0 : F) ≤ g e)
    (hth_healthy : m53_IsOhmKCLState G g phi_th i_th (m53_edgeDipole G e_fault)) :
    let Z_th : F := coboundary G phi_th e_fault
    (0 : F) ≤ Z_th ∧
    g e_fault * sq Z_th ≤ Z_th ∧
    ((0 : F) < g e_fault + dg → (0 : F) < 1 + dg * Z_th) ∧
    (g e_fault + dg = 0 →
      (∃ e_alt : Fin E, e_alt ≠ e_fault ∧ (0 : F) < g e_alt ∧ coboundary G phi_th e_alt ≠ 0) →
      (0 : F) < 1 + dg * Z_th) := by
  dsimp only
  let Z_th : F := coboundary G phi_th e_fault
  let restTerm : Fin E → F :=
    fun e => if e = e_fault then 0 else g e * sq (coboundary G phi_th e)
  have h_Z_energy :
      Z_th = finSum E (fun e => g e * sq (coboundary G phi_th e)) := by
    calc Z_th
      _ = finSum V (fun v => m53_edgeDipole G e_fault v * phi_th v) :=
          (m53_edgeDipole_pairing G e_fault phi_th).symm
      _ = dot phi_th (divergence G i_th) := by
          unfold dot
          apply finSum_congr
          intro v
          rw [hth_healthy.kcl_law v, mul_comm]
      _ = dot (coboundary G phi_th) i_th :=
          (discrete_green_gauss G phi_th i_th).symm
      _ = finSum E (fun e => g e * sq (coboundary G phi_th e)) := by
          unfold dot sq
          apply finSum_congr
          intro e
          rw [hth_healthy.ohm_law e,
              mul_comm (coboundary G phi_th e) (g e * coboundary G phi_th e),
              mul_assoc (g e)]
  have h_split :
      Z_th = g e_fault * sq Z_th + finSum E restTerm := by
    calc Z_th
      _ = finSum E (fun e => g e * sq (coboundary G phi_th e)) := h_Z_energy
      _ = finSum E (fun e =>
            (if e = e_fault then g e * sq (coboundary G phi_th e) else 0) + restTerm e) := by
          apply finSum_congr
          intro e
          unfold restTerm
          cases (inferInstance : Decidable (e = e_fault)) with
          | isTrue h => rw [if_pos h, if_pos h, add_zero]
          | isFalse h => rw [if_neg h, if_neg h, zero_add]
      _ = finSum E (fun e => if e = e_fault then g e * sq (coboundary G phi_th e) else 0) +
            finSum E restTerm := finSum_add E _ _
      _ = g e_fault * sq Z_th + finSum E restTerm := by
          rw [m53_finSum_ite_eq_right e_fault (fun e => g e * sq (coboundary G phi_th e))]
  have h_rest_term_nn : ∀ e : Fin E, (0 : F) ≤ restTerm e := by
    intro e
    unfold restTerm
    cases (inferInstance : Decidable (e = e_fault)) with
    | isTrue h =>
      rw [if_pos h]
      exact le_refl 0
    | isFalse h =>
      rw [if_neg h]
      exact mul_nonneg (hg_nonneg e) (sq_nonneg _)
  have h_rest_nn : (0 : F) ≤ finSum E restTerm :=
    finSum_nonneg E restTerm h_rest_term_nn
  have h_Z_nn : (0 : F) ≤ Z_th := by
    rw [h_Z_energy]
    exact finSum_nonneg E _ (fun e => mul_nonneg (hg_nonneg e) (sq_nonneg _))
  have h_Z_bound : g e_fault * sq Z_th ≤ Z_th := by
    apply hyst_sub_nonneg_iff.mp
    have hdiff : Z_th - g e_fault * sq Z_th = finSum E restTerm := by
      calc Z_th - g e_fault * sq Z_th
        _ = (g e_fault * sq Z_th + finSum E restTerm) - g e_fault * sq Z_th :=
            congrArg (fun x => x - g e_fault * sq Z_th) h_split
        _ = (finSum E restTerm + g e_fault * sq Z_th) - g e_fault * sq Z_th := by
            rw [add_comm (g e_fault * sq Z_th) (finSum E restTerm)]
        _ = finSum E restTerm := add_sub_cancel _ _
    rw [hdiff]
    exact h_rest_nn
  have h_key_id :
      (1 + dg * Z_th) * Z_th = (g e_fault + dg) * sq Z_th + finSum E restTerm := by
    calc (1 + dg * Z_th) * Z_th
      _ = Z_th + dg * sq Z_th := by
          unfold sq
          rw [add_mul, one_mul, mul_assoc dg Z_th Z_th]
      _ = (g e_fault * sq Z_th + finSum E restTerm) + dg * sq Z_th :=
          congrArg (fun x => x + dg * sq Z_th) h_split
      _ = (g e_fault * sq Z_th + dg * sq Z_th) + finSum E restTerm := by
          rw [add_assoc (g e_fault * sq Z_th) (finSum E restTerm) (dg * sq Z_th),
              add_comm (finSum E restTerm) (dg * sq Z_th),
              ← add_assoc]
      _ = (g e_fault + dg) * sq Z_th + finSum E restTerm := by
          rw [← add_mul]
  refine ⟨h_Z_nn, h_Z_bound, ?_, ?_⟩
  · intro hg_fault_pos
    change (0 : F) < 1 + dg * Z_th
    cases (le_iff_lt_or_eq 0 Z_th).mp h_Z_nn with
    | inr hZ0 =>
      rw [← hZ0, mul_zero, add_zero]
      exact OrderedField.zero_lt_one
    | inl hZ_pos =>
      have hZ_ne : Z_th ≠ 0 := ne_of_gt hZ_pos
      have h_prod_pos : (0 : F) < (1 + dg * Z_th) * Z_th := by
        rw [h_key_id]
        exact add_pos_of_pos_of_nonneg
          (OrderedField.mul_pos hg_fault_pos (sq_pos_of_ne_zero hZ_ne))
          h_rest_nn
      have h_inv_pos : (0 : F) < inv Z_th := inv_pos hZ_pos
      have hm := OrderedField.mul_pos h_prod_pos h_inv_pos
      rw [mul_assoc, mul_inv_cancel hZ_ne, mul_one] at hm
      exact hm
  · intro hg_open h_alt
    change (0 : F) < 1 + dg * Z_th
    cases h_alt with
    | intro e_alt he_alt =>
      have h_alt_pos : (0 : F) < restTerm e_alt := by
        unfold restTerm
        rw [if_neg he_alt.1]
        exact OrderedField.mul_pos he_alt.2.1 (sq_pos_of_ne_zero he_alt.2.2)
      have h_rest_pos : (0 : F) < finSum E restTerm :=
        finSum_pos_of_pos_at E restTerm h_rest_term_nn e_alt h_alt_pos
      have hZ_pos' : (0 : F) < g e_fault * sq Z_th + finSum E restTerm :=
        add_pos_of_nonneg_of_pos
          (mul_nonneg (hg_nonneg e_fault) (sq_nonneg Z_th)) h_rest_pos
      rw [← h_split] at hZ_pos'
      have hZ_ne : Z_th ≠ 0 := ne_of_gt hZ_pos'
      have h_prod_pos : (0 : F) < (1 + dg * Z_th) * Z_th := by
        rw [h_key_id, hg_open, zero_mul, zero_add]
        exact h_rest_pos
      have hm := OrderedField.mul_pos h_prod_pos (inv_pos hZ_pos')
      rw [mul_assoc, mul_inv_cancel hZ_ne, mul_one] at hm
      exact hm

/-- **Theorem 53.8 (`invented_boundary_exact_woodbury_conductance_drift_recovery`)**:
    **Exact Non-Iterative Closed-Form Conductance Drift (`ΔG`) Recovery Formula**.
    Once `e_fault` is pinpointed, let `obs_AA := m53_crossPortShift I_ext_A phi_A_fault phi_A_healthy`,
    `dphi_A_h := coboundary G phi_A_healthy e_fault`, and `Z_th := coboundary G phi_th e_fault`.
    For ANY large-signal conductance shift `dg` with `1 + dg * Z_th ≠ 0` and `dphi_A_h ≠ 0`:
    1. The Woodbury denominator collapses to `sq dphi_A_h + Z_th * obs_AA = sq dphi_A_h / (1 + dg * Z_th) ≠ 0`;
    2. The closed-form rational estimator recovers `dg` **with ZERO approximation error**:
       `(-obs_AA) / (sq dphi_A_h + Z_th * obs_AA) = dg`! -/
theorem invented_boundary_exact_woodbury_conductance_drift_recovery
    {V E : Nat} (G : CircuitGraph V E) (g : Fin E → F)
    (e_fault : Fin E) (dg : F)
    (phi_A_fault phi_A_healthy phi_th : Fin V → F)
    (i_A_fault i_A_healthy i_th : Fin E → F)
    (I_ext_A : Fin V → F)
    (hA_fault : m53_IsOhmKCLState G (m53_faultedConductance g e_fault dg)
      phi_A_fault i_A_fault I_ext_A)
    (hA_healthy : m53_IsOhmKCLState G g phi_A_healthy i_A_healthy I_ext_A)
    (hth_healthy : m53_IsOhmKCLState G g phi_th i_th (m53_edgeDipole G e_fault))
    (h_woodbury_ne : 1 + dg * coboundary G phi_th e_fault ≠ 0)
    (hdphi_A_ne : coboundary G phi_A_healthy e_fault ≠ 0) :
    let obs_AA : F := m53_crossPortShift I_ext_A phi_A_fault phi_A_healthy
    let dphi_A_h : F := coboundary G phi_A_healthy e_fault
    let Z_th : F := coboundary G phi_th e_fault
    sq dphi_A_h + Z_th * obs_AA = sq dphi_A_h / (1 + dg * Z_th) ∧
    sq dphi_A_h + Z_th * obs_AA ≠ 0 ∧
    m53_woodburyConductanceEstimator obs_AA dphi_A_h Z_th = dg := by
  dsimp only
  let obs_AA : F := m53_crossPortShift I_ext_A phi_A_fault phi_A_healthy
  let dphi_A_h : F := coboundary G phi_A_healthy e_fault
  let Z_th : F := coboundary G phi_th e_fault
  let D : F := 1 + dg * Z_th
  have h_obs_AA : obs_AA = (-dg * sq dphi_A_h) / D :=
    ((invented_exact_woodbury_internal_drop_self_screening_law G g e_fault dg
      phi_A_fault phi_A_healthy phi_A_healthy phi_th
      i_A_fault i_A_healthy i_A_healthy i_th
      I_ext_A I_ext_A hA_fault hA_healthy hA_healthy hth_healthy).2 h_woodbury_ne).2.2
  have hS_ne : sq dphi_A_h ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hdphi_A_ne)
  have h_denom : sq dphi_A_h + Z_th * obs_AA = sq dphi_A_h / D := by
    apply (eq_div_iff_mul_eq h_woodbury_ne).mpr
    calc D * (sq dphi_A_h + Z_th * obs_AA)
      _ = D * sq dphi_A_h + Z_th * (D * obs_AA) := by
          rw [mul_add, ← mul_assoc D Z_th obs_AA, mul_comm D Z_th, mul_assoc Z_th D obs_AA]
      _ = (1 + dg * Z_th) * sq dphi_A_h + Z_th * (-dg * sq dphi_A_h) := by
          rw [h_obs_AA, mul_div_cancel_left _ h_woodbury_ne]
      _ = (sq dphi_A_h + (dg * Z_th) * sq dphi_A_h) + (-((dg * Z_th) * sq dphi_A_h)) := by
          rw [add_mul, one_mul]
          have hz : Z_th * (-dg * sq dphi_A_h) = -((dg * Z_th) * sq dphi_A_h) := by
            rw [neg_mul dg (sq dphi_A_h), mul_neg, ← mul_assoc Z_th dg (sq dphi_A_h),
                mul_comm Z_th dg]
          rw [hz]
      _ = sq dphi_A_h := by
          rw [add_assoc (sq dphi_A_h), add_neg_cancel, add_zero]
  have h_denom_ne : sq dphi_A_h + Z_th * obs_AA ≠ 0 := by
    rw [h_denom]
    exact m53_div_ne_zero hS_ne h_woodbury_ne
  have h_rec : m53_woodburyConductanceEstimator obs_AA dphi_A_h Z_th = dg := by
    unfold m53_woodburyConductanceEstimator
    rw [h_denom, h_obs_AA]
    have h_num : -((-dg * sq dphi_A_h) / D) = (dg * sq dphi_A_h) / D := by
      rw [← m53_neg_div, neg_mul dg (sq dphi_A_h), neg_neg]
    rw [h_num, m53_div_div_cancel_denom hS_ne h_woodbury_ne,
        mul_div_cancel_right dg hS_ne]
  exact ⟨h_denom, h_denom_ne, h_rec⟩

/-- **Theorem 53.9 (`invented_boundary_cross_port_woodbury_conductance_recovery`)**:
    **4-Wire Kelvin Cross-Port Closed-Form Conductance Drift Recovery (`A ≠ B`)**.
    Injecting current via drive pads `A` while sensing voltage shifts exclusively via distinct
    high-impedance Kelvin sense pattern `B` eliminates drive-pad probe contact resistance
    and still recovers `dg` in closed rational form with ZERO approximation error! -/
theorem invented_boundary_cross_port_woodbury_conductance_recovery
    {V E : Nat} (G : CircuitGraph V E) (g : Fin E → F)
    (e_fault : Fin E) (dg : F)
    (phi_A_fault phi_A_healthy phi_B_healthy phi_th : Fin V → F)
    (i_A_fault i_A_healthy i_B_healthy i_th : Fin E → F)
    (I_ext_A I_ext_B : Fin V → F)
    (hA_fault : m53_IsOhmKCLState G (m53_faultedConductance g e_fault dg)
      phi_A_fault i_A_fault I_ext_A)
    (hA_healthy : m53_IsOhmKCLState G g phi_A_healthy i_A_healthy I_ext_A)
    (hB_healthy : m53_IsOhmKCLState G g phi_B_healthy i_B_healthy I_ext_B)
    (hth_healthy : m53_IsOhmKCLState G g phi_th i_th (m53_edgeDipole G e_fault))
    (h_woodbury_ne : 1 + dg * coboundary G phi_th e_fault ≠ 0)
    (hdphi_AB_ne : coboundary G phi_A_healthy e_fault * coboundary G phi_B_healthy e_fault ≠ 0) :
    m53_generalCrossWoodburyEstimator
      (m53_crossPortShift I_ext_B phi_A_fault phi_A_healthy)
      (coboundary G phi_A_healthy e_fault)
      (coboundary G phi_B_healthy e_fault)
      (coboundary G phi_th e_fault) = dg := by
  let obs_AB : F := m53_crossPortShift I_ext_B phi_A_fault phi_A_healthy
  let P : F := coboundary G phi_A_healthy e_fault * coboundary G phi_B_healthy e_fault
  let Z_th : F := coboundary G phi_th e_fault
  let D : F := 1 + dg * Z_th
  have h_obs_AB : obs_AB = (-dg * P) / D := by
    have hraw :=
      ((invented_exact_woodbury_internal_drop_self_screening_law G g e_fault dg
        phi_A_fault phi_A_healthy phi_B_healthy phi_th
        i_A_fault i_A_healthy i_B_healthy i_th
        I_ext_A I_ext_B hA_fault hA_healthy hB_healthy hth_healthy).2 h_woodbury_ne).2.1
    rw [mul_assoc (-dg) (coboundary G phi_A_healthy e_fault)
          (coboundary G phi_B_healthy e_fault)] at hraw
    exact hraw
  have h_denom : P + Z_th * obs_AB = P / D := by
    apply (eq_div_iff_mul_eq h_woodbury_ne).mpr
    calc D * (P + Z_th * obs_AB)
      _ = D * P + Z_th * (D * obs_AB) := by
          rw [mul_add, ← mul_assoc D Z_th obs_AB, mul_comm D Z_th, mul_assoc Z_th D obs_AB]
      _ = (1 + dg * Z_th) * P + Z_th * (-dg * P) := by
          rw [h_obs_AB, mul_div_cancel_left _ h_woodbury_ne]
      _ = (P + (dg * Z_th) * P) + (-((dg * Z_th) * P)) := by
          rw [add_mul, one_mul]
          have hz : Z_th * (-dg * P) = -((dg * Z_th) * P) := by
            rw [neg_mul dg P, mul_neg, ← mul_assoc Z_th dg P, mul_comm Z_th dg]
          rw [hz]
      _ = P := by rw [add_assoc P, add_neg_cancel, add_zero]
  unfold m53_generalCrossWoodburyEstimator
  change (-obs_AB) / (P + Z_th * obs_AB) = dg
  rw [h_denom, h_obs_AB]
  have h_num : -((-dg * P) / D) = (dg * P) / D := by
    rw [← m53_neg_div, neg_mul dg P, neg_neg]
  rw [h_num, m53_div_div_cancel_denom hdphi_AB_ne h_woodbury_ne,
      mul_div_cancel_right dg hdphi_AB_ne]

/-- **Theorem 53.10 (`invented_woodbury_vs_naive_taylor_linearization_exact_error`)**:
    **Exact Large-Signal Breakdown of Conventional First-Order Taylor Tomography**.
    Conventional linearized sensitivity tomography `dg_lin = -obs_AA / (dphi_A_h)^2` yields
    `dg / (1 + dg * Z_th)`, incurring an exact bias `dg - dg_lin = (dg^2 * Z_th) / (1 + dg * Z_th)`
    that is **strictly positive (`> 0`)** for EVERY nonzero fault `dg ≠ 0` whenever `0 < Z_th`
    and `0 < 1 + dg * Z_th` — whereas `m53_woodburyConductanceEstimator` has zero bias! -/
theorem invented_woodbury_vs_naive_taylor_linearization_exact_error
    {V E : Nat} (G : CircuitGraph V E) (g : Fin E → F)
    (e_fault : Fin E) (dg : F)
    (phi_A_fault phi_A_healthy phi_th : Fin V → F)
    (i_A_fault i_A_healthy i_th : Fin E → F)
    (I_ext_A : Fin V → F)
    (hA_fault : m53_IsOhmKCLState G (m53_faultedConductance g e_fault dg)
      phi_A_fault i_A_fault I_ext_A)
    (hA_healthy : m53_IsOhmKCLState G g phi_A_healthy i_A_healthy I_ext_A)
    (hth_healthy : m53_IsOhmKCLState G g phi_th i_th (m53_edgeDipole G e_fault))
    (h_woodbury_pos : (0 : F) < 1 + dg * coboundary G phi_th e_fault)
    (hdphi_A_ne : coboundary G phi_A_healthy e_fault ≠ 0) :
    let obs_AA : F := m53_crossPortShift I_ext_A phi_A_fault phi_A_healthy
    let dphi_A_h : F := coboundary G phi_A_healthy e_fault
    let Z_th : F := coboundary G phi_th e_fault
    let dg_lin : F := m53_naiveLinearizedConductanceEstimator obs_AA dphi_A_h
    dg_lin = dg / (1 + dg * Z_th) ∧
    dg - dg_lin = (sq dg * Z_th) / (1 + dg * Z_th) ∧
    (dg ≠ 0 → (0 : F) < Z_th → (0 : F) < dg - dg_lin) := by
  dsimp only
  let obs_AA : F := m53_crossPortShift I_ext_A phi_A_fault phi_A_healthy
  let dphi_A_h : F := coboundary G phi_A_healthy e_fault
  let Z_th : F := coboundary G phi_th e_fault
  let D : F := 1 + dg * Z_th
  have hD_ne : D ≠ 0 := ne_of_gt h_woodbury_pos
  have hS_ne : sq dphi_A_h ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hdphi_A_ne)
  have h_obs_AA : obs_AA = (-dg * sq dphi_A_h) / D :=
    ((invented_exact_woodbury_internal_drop_self_screening_law G g e_fault dg
      phi_A_fault phi_A_healthy phi_A_healthy phi_th
      i_A_fault i_A_healthy i_A_healthy i_th
      I_ext_A I_ext_A hA_fault hA_healthy hA_healthy hth_healthy).2 hD_ne).2.2
  have h_lin : m53_naiveLinearizedConductanceEstimator obs_AA dphi_A_h = dg / D := by
    unfold m53_naiveLinearizedConductanceEstimator
    rw [h_obs_AA]
    have h_num : -((-dg * sq dphi_A_h) / D) = (dg * sq dphi_A_h) / D := by
      rw [← m53_neg_div, neg_mul dg (sq dphi_A_h), neg_neg]
    rw [h_num]
    apply Eq.symm
    apply (eq_div_iff_mul_eq hS_ne).mpr
    calc sq dphi_A_h * (dg / D)
      _ = (dg * sq dphi_A_h) / D := by
          rw [div_eq_mul_inv dg D, div_eq_mul_inv (dg * sq dphi_A_h) D,
              mul_comm (sq dphi_A_h) (dg * inv D),
              mul_assoc dg (inv D) (sq dphi_A_h),
              mul_comm (inv D) (sq dphi_A_h),
              ← mul_assoc dg (sq dphi_A_h) (inv D)]
  have h_err :
      dg - m53_naiveLinearizedConductanceEstimator obs_AA dphi_A_h =
        (sq dg * Z_th) / D := by
    rw [h_lin]
    apply (eq_div_iff_mul_eq hD_ne).mpr
    unfold sq
    calc D * (dg - dg / D)
      _ = D * dg - D * (dg / D) := mul_sub D dg (dg / D)
      _ = (1 + dg * Z_th) * dg - dg := by rw [mul_div_cancel_left dg hD_ne]
      _ = (dg + (dg * Z_th) * dg) - dg := by rw [add_mul, one_mul]
      _ = (dg * Z_th) * dg := by
          rw [add_comm dg ((dg * Z_th) * dg), add_sub_cancel]
      _ = (dg * dg) * Z_th := by
          rw [mul_assoc dg Z_th dg, mul_comm Z_th dg, ← mul_assoc dg dg Z_th]
  refine ⟨h_lin, h_err, ?_⟩
  intro hdg_ne hZ_pos
  rw [h_err]
  exact div_pos (OrderedField.mul_pos (sq_pos_of_ne_zero hdg_ne) hZ_pos) h_woodbury_pos

/-- **Theorem 53.11 (`invented_boundary_exact_large_signal_resistance_drift_recovery`)**:
    **Exact Closed-Form Buried Resistance Aging (`ΔR = R_fault - R_healthy`) Recovery Formula**.
    Recovers the exact large-signal resistance change `inv (g e_fault + dg) - inv (g e_fault)` of
    a degraded buried resistor directly from boundary observations `obs_AA` both via the two-stage
    Woodbury conductance estimator and via the direct single-fraction rational formula
    `obs_AA / (sq (g_e * dphi_A_h) + g_e * (g_e * Z_th - 1) * obs_AA)`. -/
theorem invented_boundary_exact_large_signal_resistance_drift_recovery
    {V E : Nat} (G : CircuitGraph V E) (g : Fin E → F)
    (e_fault : Fin E) (dg : F)
    (phi_A_fault phi_A_healthy phi_th : Fin V → F)
    (i_A_fault i_A_healthy i_th : Fin E → F)
    (I_ext_A : Fin V → F)
    (hA_fault : m53_IsOhmKCLState G (m53_faultedConductance g e_fault dg)
      phi_A_fault i_A_fault I_ext_A)
    (hA_healthy : m53_IsOhmKCLState G g phi_A_healthy i_A_healthy I_ext_A)
    (hth_healthy : m53_IsOhmKCLState G g phi_th i_th (m53_edgeDipole G e_fault))
    (hg_ne : g e_fault ≠ 0)
    (hg_fault_ne : g e_fault + dg ≠ 0)
    (h_woodbury_ne : 1 + dg * coboundary G phi_th e_fault ≠ 0)
    (hdphi_A_ne : coboundary G phi_A_healthy e_fault ≠ 0) :
    let obs_AA : F := m53_crossPortShift I_ext_A phi_A_fault phi_A_healthy
    let dphi_A_h : F := coboundary G phi_A_healthy e_fault
    let Z_th : F := coboundary G phi_th e_fault
    let g_e : F := g e_fault
    m53_resistanceDriftFromConductance g_e
        (m53_woodburyConductanceEstimator obs_AA dphi_A_h Z_th) =
      inv (g_e + dg) - inv g_e ∧
    m53_directBoundaryResistanceDriftEstimator obs_AA g_e dphi_A_h Z_th =
      inv (g_e + dg) - inv g_e := by
  dsimp only
  let obs_AA : F := m53_crossPortShift I_ext_A phi_A_fault phi_A_healthy
  let dphi_A_h : F := coboundary G phi_A_healthy e_fault
  let Z_th : F := coboundary G phi_th e_fault
  let g_e : F := g e_fault
  let D : F := 1 + dg * Z_th
  let S : F := sq dphi_A_h
  have hS_ne : S ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hdphi_A_ne)
  have hprod_g_ne : g_e * (g_e + dg) ≠ 0 := mul_ne_zero hg_ne hg_fault_ne
  have h_inv_diff : inv (g_e + dg) - inv g_e = (-dg) / (g_e * (g_e + dg)) := by
    apply (eq_div_iff_mul_eq hprod_g_ne).mpr
    calc (g_e * (g_e + dg)) * (inv (g_e + dg) - inv g_e)
      _ = (g_e * ((g_e + dg) * inv (g_e + dg))) -
            ((g_e * inv g_e) * (g_e + dg)) := by
          rw [mul_sub,
              mul_assoc g_e (g_e + dg) (inv (g_e + dg)),
              mul_comm g_e (g_e + dg),
              mul_assoc (g_e + dg) g_e (inv g_e),
              mul_comm (g_e + dg) (g_e * inv g_e)]
      _ = g_e - (g_e + dg) := by
          rw [mul_inv_cancel hg_fault_ne, mul_one,
              mul_inv_cancel hg_ne, one_mul]
      _ = -dg := by
          rw [sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]
  have h_dg_rec :=
    (invented_boundary_exact_woodbury_conductance_drift_recovery G g e_fault dg
      phi_A_fault phi_A_healthy phi_th i_A_fault i_A_healthy i_th
      I_ext_A hA_fault hA_healthy hth_healthy h_woodbury_ne hdphi_A_ne).2.2
  have h_stage1 :
      m53_resistanceDriftFromConductance g_e
          (m53_woodburyConductanceEstimator obs_AA dphi_A_h Z_th) =
        inv (g_e + dg) - inv g_e := by
    rw [h_dg_rec, h_inv_diff]
    rfl
  have h_obs_AA : obs_AA = (-dg * S) / D :=
    ((invented_exact_woodbury_internal_drop_self_screening_law G g e_fault dg
      phi_A_fault phi_A_healthy phi_A_healthy phi_th
      i_A_fault i_A_healthy i_A_healthy i_th
      I_ext_A I_ext_A hA_fault hA_healthy hA_healthy hth_healthy).2 h_woodbury_ne).2.2
  have h_sq_prod : sq (g_e * dphi_A_h) = (g_e * g_e) * S := by
    unfold sq S
    show (g_e * dphi_A_h) * (g_e * dphi_A_h) = (g_e * g_e) * (dphi_A_h * dphi_A_h)
    exact mul_mul_mul_comm g_e dphi_A_h g_e dphi_A_h
  have h_direct_denom :
      sq (g_e * dphi_A_h) + g_e * (g_e * Z_th - 1) * obs_AA =
        ((g_e * (g_e + dg)) * S) / D := by
    apply (eq_div_iff_mul_eq h_woodbury_ne).mpr
    calc D * (sq (g_e * dphi_A_h) + g_e * (g_e * Z_th - 1) * obs_AA)
      _ = D * ((g_e * g_e) * S) + (g_e * (g_e * Z_th - 1)) * (D * obs_AA) := by
          rw [h_sq_prod, mul_add,
              ← mul_assoc D (g_e * (g_e * Z_th - 1)) obs_AA,
              mul_comm D (g_e * (g_e * Z_th - 1)),
              mul_assoc (g_e * (g_e * Z_th - 1)) D obs_AA]
      _ = (1 + dg * Z_th) * ((g_e * g_e) * S) +
            (g_e * (g_e * Z_th - 1)) * (-dg * S) := by
          rw [h_obs_AA, mul_div_cancel_left _ h_woodbury_ne]
      _ = ((g_e * (g_e + dg)) * S) := by
          have h_left :
              (1 + dg * Z_th) * ((g_e * g_e) * S) =
                (g_e * (g_e + g_e * (dg * Z_th))) * S := by
            calc (1 + dg * Z_th) * ((g_e * g_e) * S)
              _ = ((1 + dg * Z_th) * (g_e * g_e)) * S :=
                  (mul_assoc (1 + dg * Z_th) (g_e * g_e) S).symm
              _ = ((g_e * g_e) + (dg * Z_th) * (g_e * g_e)) * S := by
                  rw [add_mul, one_mul]
              _ = (g_e * g_e + g_e * (g_e * (dg * Z_th))) * S := by
                  rw [mul_comm (dg * Z_th) (g_e * g_e), mul_assoc g_e g_e (dg * Z_th)]
              _ = (g_e * (g_e + g_e * (dg * Z_th))) * S := by
                  rw [← mul_add g_e g_e (g_e * (dg * Z_th))]
          have h_right :
              (g_e * (g_e * Z_th - 1)) * (-dg * S) =
                (g_e * (dg - g_e * (dg * Z_th))) * S := by
            calc (g_e * (g_e * Z_th - 1)) * (-dg * S)
              _ = ((g_e * (g_e * Z_th - 1)) * (-dg)) * S :=
                  (mul_assoc (g_e * (g_e * Z_th - 1)) (-dg) S).symm
              _ = (g_e * ((g_e * Z_th - 1) * (-dg))) * S := by
                  rw [mul_assoc g_e (g_e * Z_th - 1) (-dg)]
              _ = (g_e * (dg - g_e * (dg * Z_th))) * S := by
                  have h_inner : (g_e * Z_th - 1) * (-dg) = dg - g_e * (dg * Z_th) := by
                    rw [mul_neg, sub_mul, one_mul, neg_sub,
                        mul_assoc g_e Z_th dg, mul_comm Z_th dg]
                  rw [h_inner]
          rw [h_left, h_right, ← add_mul, ← mul_add]
          have h_cancel :
              (g_e + g_e * (dg * Z_th)) + (dg - g_e * (dg * Z_th)) = g_e + dg := by
            calc (g_e + g_e * (dg * Z_th)) + (dg - g_e * (dg * Z_th))
              _ = g_e + (g_e * (dg * Z_th) + (dg - g_e * (dg * Z_th))) :=
                  add_assoc g_e (g_e * (dg * Z_th)) (dg - g_e * (dg * Z_th))
              _ = g_e + ((dg - g_e * (dg * Z_th)) + g_e * (dg * Z_th)) := by
                  rw [add_comm (g_e * (dg * Z_th)) (dg - g_e * (dg * Z_th))]
              _ = g_e + dg := by rw [sub_add_cancel]
          rw [h_cancel]
  have h_direct :
      m53_directBoundaryResistanceDriftEstimator obs_AA g_e dphi_A_h Z_th =
        inv (g_e + dg) - inv g_e := by
    unfold m53_directBoundaryResistanceDriftEstimator
    rw [h_direct_denom, h_obs_AA, h_inv_diff]
    have h_gS_ne : (g_e * (g_e + dg)) * S ≠ 0 := mul_ne_zero hprod_g_ne hS_ne
    rw [m53_div_div_cancel_denom h_gS_ne h_woodbury_ne]
    apply (eq_div_iff_mul_eq hprod_g_ne).mpr
    apply eq_of_mul_right_cancel hS_ne
    calc ((g_e * (g_e + dg)) * ((-dg * S) / ((g_e * (g_e + dg)) * S))) * S
      _ = ((g_e * (g_e + dg)) * S) * ((-dg * S) / ((g_e * (g_e + dg)) * S)) := by
          rw [mul_assoc (g_e * (g_e + dg)) _ S,
              mul_comm _ S,
              ← mul_assoc (g_e * (g_e + dg)) S _]
      _ = -dg * S := mul_div_cancel_left (-dg * S) h_gS_ne
  exact ⟨h_stage1, h_direct⟩

/-! ### Section 53.5: Concrete 4-Node, 5-Branch Buried Kelvin / Via PCB Mesh Witness -/

def m53_fin4_0 : Fin 4 := ⟨0, Nat.zero_lt_succ 3⟩
def m53_fin4_1 : Fin 4 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
def m53_fin4_2 : Fin 4 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
def m53_fin4_3 : Fin 4 := ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))⟩

def m53_fin5_0 : Fin 5 := ⟨0, Nat.zero_lt_succ 4⟩
def m53_fin5_1 : Fin 5 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩
def m53_fin5_2 : Fin 5 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))⟩
def m53_fin5_3 : Fin 5 := ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))⟩
def m53_fin5_4 : Fin 5 := ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))))⟩

/-- 4-node, 5-branch multilayer PCB / EV-battery interconnect mesh:
    - Nodes `0, 1, 2` are accessible external boundary test pads (`m53_kelvinIsPad n = true`);
    - Node `3` is a **100% buried internal via hub** (`m53_kelvinIsPad 3 = false`, zero probe access!);
    - Branches `0, 1, 2` are the three buried internal via legs `(0→3), (1→3), (2→3)`;
    - Branches `3, 4` are the two outer perimeter shunts `(0→1), (0→2)`. -/
def m53_kelvinMeshGraph : CircuitGraph 4 5 where
  src e :=
    match e.val with
    | 0 => m53_fin4_0
    | 1 => m53_fin4_1
    | 2 => m53_fin4_2
    | _ => m53_fin4_0
  dst e :=
    match e.val with
    | 0 => m53_fin4_3
    | 1 => m53_fin4_3
    | 2 => m53_fin4_3
    | 3 => m53_fin4_1
    | _ => m53_fin4_2

def m53_kelvinIsPad (v : Fin 4) : Bool :=
  match v.val with
  | 3 => false
  | _ => true

def m53_kelvinHealthyG (_ : Fin 5) : F := 1

def m53_kelvinExtB (v : Fin 4) : F :=
  match v.val with
  | 0 => -(4 : F)
  | 1 => 1
  | 2 => 3
  | _ => 0

def m53_kelvinExtC (v : Fin 4) : F :=
  match v.val with
  | 0 => -(4 : F)
  | 1 => 3
  | 2 => 1
  | _ => 0

def m53_kelvinPhiHealthyB (v : Fin 4) : F :=
  match v.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 1

def m53_kelvinPhiHealthyC (v : Fin 4) : F :=
  match v.val with
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | _ => 1

/-- Healthy unit-dipole Thévenin potential across buried via `e_fault = 0` (`0 → 3`):
    `phi_th = (1/2, 1/4, 1/4, 0)`, yielding driving-point transfer resistance `Z_th = 1/2`. -/
def m53_kelvinPhiTh0 (v : Fin 4) : F :=
  match v.val with
  | 0 => (1 : F) / 2
  | 1 => (1 : F) / 4
  | 2 => (1 : F) / 4
  | _ => 0

/-- Exact faulted node potentials under test `A = B` when buried core via `e_fault = 0`
    suffers a **100% open-circuit fracture** (`dg = -1`, `g' 0 = 0`):
    `phi_A_open = (0, 1 + 1/2, 2 + 1/2, 2)`. -/
def m53_kelvinPhiFaultOpen (v : Fin 4) : F :=
  match v.val with
  | 0 => 0
  | 1 => 1 + (1 : F) / 2
  | 2 => 2 + (1 : F) / 2
  | _ => 2

/-- Boundary-only firmware probe readout for the open-circuit via fracture:
    matches `m53_kelvinPhiFaultOpen` on pads `0, 1, 2`, and puts `0` on unprobed buried node `3`! -/
def m53_kelvinProbeFaultOpen (v : Fin 4) : F :=
  match v.val with
  | 0 => 0
  | 1 => 1 + (1 : F) / 2
  | 2 => 2 + (1 : F) / 2
  | _ => 0

def m53_kelvinProbeHealthyB (v : Fin 4) : F :=
  match v.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 0

theorem m53_fin4_cases (P : Fin 4 → Prop)
    (h0 : P m53_fin4_0) (h1 : P m53_fin4_1) (h2 : P m53_fin4_2) (h3 : P m53_fin4_3) :
    ∀ v : Fin 4, P v := by
  intro v
  cases lt_or_eq_of_lt_succ v.isLt with
  | inr he3 =>
    have hv : v = m53_fin4_3 := fin_eq_of_val_eq he3
    rw [hv]; exact h3
  | inl hlt3 =>
    cases lt_or_eq_of_lt_succ hlt3 with
    | inr he2 =>
      have hv : v = m53_fin4_2 := fin_eq_of_val_eq he2
      rw [hv]; exact h2
    | inl hlt2 =>
      cases lt_or_eq_of_lt_succ hlt2 with
      | inr he1 =>
        have hv : v = m53_fin4_1 := fin_eq_of_val_eq he1
        rw [hv]; exact h1
      | inl hlt1 =>
        cases lt_or_eq_of_lt_succ hlt1 with
        | inr he0 =>
          have hv : v = m53_fin4_0 := fin_eq_of_val_eq he0
          rw [hv]; exact h0
        | inl hlt0 =>
          cases hlt0

theorem m53_kelvin_div_node0 (i : Fin 5 → F) :
    divergence m53_kelvinMeshGraph i m53_fin4_0 =
      (i m53_fin5_0 + i m53_fin5_3) + i m53_fin5_4 := by
  show (((((0 : F) + (i m53_fin5_0 - 0)) + (0 - 0)) + (0 - 0)) + (i m53_fin5_3 - 0)) +
        (i m53_fin5_4 - 0) =
      (i m53_fin5_0 + i m53_fin5_3) + i m53_fin5_4
  rw [sub_zero (i m53_fin5_0), sub_zero (0 : F), sub_zero (i m53_fin5_3),
      sub_zero (i m53_fin5_4), zero_add (i m53_fin5_0), add_zero (i m53_fin5_0),
      add_zero (i m53_fin5_0)]

theorem m53_kelvin_div_node1 (i : Fin 5 → F) :
    divergence m53_kelvinMeshGraph i m53_fin4_1 =
      i m53_fin5_1 - i m53_fin5_3 := by
  show (((((0 : F) + (0 - 0)) + (i m53_fin5_1 - 0)) + (0 - 0)) + (0 - i m53_fin5_3)) +
        (0 - 0) =
      i m53_fin5_1 - i m53_fin5_3
  rw [sub_zero (0 : F), sub_zero (i m53_fin5_1), zero_add (0 : F), zero_add (i m53_fin5_1),
      add_zero (i m53_fin5_1), add_zero (i m53_fin5_1 + (0 - i m53_fin5_3)),
      sub_eq_add_neg (0 : F) (i m53_fin5_3), zero_add, ← sub_eq_add_neg]

theorem m53_kelvin_div_node2 (i : Fin 5 → F) :
    divergence m53_kelvinMeshGraph i m53_fin4_2 =
      i m53_fin5_2 - i m53_fin5_4 := by
  show (((((0 : F) + (0 - 0)) + (0 - 0)) + (i m53_fin5_2 - 0)) + (0 - 0)) +
        (0 - i m53_fin5_4) =
      i m53_fin5_2 - i m53_fin5_4
  rw [sub_zero (0 : F), sub_zero (i m53_fin5_2), zero_add (0 : F), zero_add (0 : F),
      zero_add (i m53_fin5_2), add_zero (i m53_fin5_2),
      sub_eq_add_neg (0 : F) (i m53_fin5_4), zero_add, ← sub_eq_add_neg]

theorem m53_kelvin_div_node3 (i : Fin 5 → F) :
    divergence m53_kelvinMeshGraph i m53_fin4_3 =
      ((-(i m53_fin5_0)) + (-(i m53_fin5_1))) + (-(i m53_fin5_2)) := by
  show (((((0 : F) + (0 - i m53_fin5_0)) + (0 - i m53_fin5_1)) + (0 - i m53_fin5_2)) +
        (0 - 0)) + (0 - 0) =
      ((-(i m53_fin5_0)) + (-(i m53_fin5_1))) + (-(i m53_fin5_2))
  rw [sub_zero (0 : F), add_zero, add_zero,
      sub_eq_add_neg (0 : F) (i m53_fin5_0), zero_add, zero_add,
      sub_eq_add_neg (0 : F) (i m53_fin5_1), zero_add,
      sub_eq_add_neg (0 : F) (i m53_fin5_2), zero_add]

theorem m53_quarter_add_quarter : ((1 : F) / 4) + ((1 : F) / 4) = (1 : F) / 2 := by
  apply eq_of_mul_right_cancel four_ne_zero
  rw [add_mul, div_mul_cancel 1 four_ne_zero]
  show (1 : F) + 1 = ((1 : F) / 2) * (2 + 2)
  rw [mul_add, div_mul_cancel 1 two_ne_zero]

theorem m53_half_sub_quarter : ((1 : F) / 2) - ((1 : F) / 4) = (1 : F) / 4 := by
  rw [← m53_quarter_add_quarter, add_sub_cancel]

private theorem m53_half_add_half : ((1 : F) / 2) + ((1 : F) / 2) = 1 := by
  apply eq_of_mul_right_cancel two_ne_zero
  rw [add_mul, div_mul_cancel 1 two_ne_zero, one_mul]
  rfl

theorem m53_kelvin_healthy_B_state :
    m53_IsOhmKCLState m53_kelvinMeshGraph (m53_kelvinHealthyG (F := F))
      m53_kelvinPhiHealthyB
      (fun e => m53_kelvinHealthyG e * coboundary m53_kelvinMeshGraph m53_kelvinPhiHealthyB e)
      m53_kelvinExtB := by
  refine ⟨fun _ => rfl, ?_⟩
  have h21 : (2 : F) - 1 = 1 := add_sub_cancel (1 : F) 1
  apply m53_fin4_cases
  · rw [m53_kelvin_div_node0]
    show (1 * ((0 : F) - 1) + 1 * ((0 : F) - 1)) + 1 * ((0 : F) - 2) = -(4 : F)
    rw [one_mul, one_mul, sub_eq_add_neg (0 : F) 1, zero_add,
        sub_eq_add_neg (0 : F) 2, zero_add, ← neg_add, ← neg_add]
    rfl
  · rw [m53_kelvin_div_node1]
    show 1 * ((1 : F) - 1) - 1 * ((0 : F) - 1) = 1
    rw [sub_self (1 : F), mul_zero, one_mul,
        sub_eq_add_neg (0 : F) 1, zero_add,
        sub_eq_add_neg (0 : F) (-1), neg_neg, zero_add]
  · rw [m53_kelvin_div_node2]
    show 1 * ((2 : F) - 1) - 1 * ((0 : F) - 2) = 3
    rw [h21, one_mul, one_mul,
        sub_eq_add_neg (0 : F) 2, zero_add,
        sub_eq_add_neg (1 : F) (-2), neg_neg]
    exact add_comm (1 : F) 2
  · rw [m53_kelvin_div_node3]
    show ((-(1 * ((0 : F) - 1))) + (-(1 * ((1 : F) - 1)))) + (-(1 * ((2 : F) - 1))) = 0
    rw [one_mul, sub_self (1 : F), mul_zero, neg_zero, add_zero,
        h21, one_mul, sub_eq_add_neg (0 : F) 1, zero_add, neg_neg, add_neg_cancel]

theorem m53_kelvin_healthy_C_state :
    m53_IsOhmKCLState m53_kelvinMeshGraph (m53_kelvinHealthyG (F := F))
      m53_kelvinPhiHealthyC
      (fun e => m53_kelvinHealthyG e * coboundary m53_kelvinMeshGraph m53_kelvinPhiHealthyC e)
      m53_kelvinExtC := by
  refine ⟨fun _ => rfl, ?_⟩
  have h21 : (2 : F) - 1 = 1 := add_sub_cancel (1 : F) 1
  apply m53_fin4_cases
  · rw [m53_kelvin_div_node0]
    show (1 * ((0 : F) - 1) + 1 * ((0 : F) - 2)) + 1 * ((0 : F) - 1) = -(4 : F)
    rw [one_mul, one_mul, sub_eq_add_neg (0 : F) 1, zero_add,
        sub_eq_add_neg (0 : F) 2, zero_add, ← neg_add, ← neg_add,
        add_assoc (1 : F) 2 1, add_comm (2 : F) 1, ← add_assoc (1 : F) 1 2]
    rfl
  · rw [m53_kelvin_div_node1]
    show 1 * ((2 : F) - 1) - 1 * ((0 : F) - 2) = 3
    rw [h21, one_mul, one_mul,
        sub_eq_add_neg (0 : F) 2, zero_add,
        sub_eq_add_neg (1 : F) (-2), neg_neg]
    exact add_comm (1 : F) 2
  · rw [m53_kelvin_div_node2]
    show 1 * ((1 : F) - 1) - 1 * ((0 : F) - 1) = 1
    rw [sub_self (1 : F), mul_zero, one_mul,
        sub_eq_add_neg (0 : F) 1, zero_add,
        sub_eq_add_neg (0 : F) (-1), neg_neg, zero_add]
  · rw [m53_kelvin_div_node3]
    show ((-(1 * ((0 : F) - 1))) + (-(1 * ((2 : F) - 1)))) + (-(1 * ((1 : F) - 1))) = 0
    rw [one_mul, h21, one_mul, sub_self (1 : F), mul_zero, neg_zero, add_zero,
        sub_eq_add_neg (0 : F) 1, zero_add, neg_neg, add_neg_cancel]

theorem m53_kelvin_dipole_th0_state :
    m53_IsOhmKCLState m53_kelvinMeshGraph (m53_kelvinHealthyG (F := F))
      m53_kelvinPhiTh0
      (fun e => m53_kelvinHealthyG e * coboundary m53_kelvinMeshGraph m53_kelvinPhiTh0 e)
      (m53_edgeDipole m53_kelvinMeshGraph m53_fin5_0) := by
  refine ⟨fun _ => rfl, ?_⟩
  apply m53_fin4_cases
  · rw [m53_kelvin_div_node0]
    show (1 * ((1 : F) / 2 - 0) + 1 * ((1 : F) / 2 - (1 : F) / 4)) +
          1 * ((1 : F) / 2 - (1 : F) / 4) = (1 : F) - 0
    rw [sub_zero ((1 : F) / 2), m53_half_sub_quarter, one_mul, one_mul, sub_zero (1 : F),
        add_assoc ((1 : F) / 2) ((1 : F) / 4) ((1 : F) / 4),
        m53_quarter_add_quarter, m53_half_add_half]
  · rw [m53_kelvin_div_node1]
    show 1 * ((1 : F) / 4 - 0) - 1 * ((1 : F) / 2 - (1 : F) / 4) = (0 : F) - 0
    rw [sub_zero ((1 : F) / 4), m53_half_sub_quarter, one_mul, sub_self ((1 : F) / 4), sub_zero (0 : F)]
  · rw [m53_kelvin_div_node2]
    show 1 * ((1 : F) / 4 - 0) - 1 * ((1 : F) / 2 - (1 : F) / 4) = (0 : F) - 0
    rw [sub_zero ((1 : F) / 4), m53_half_sub_quarter, one_mul, sub_self ((1 : F) / 4), sub_zero (0 : F)]
  · rw [m53_kelvin_div_node3]
    show ((-(1 * ((1 : F) / 2 - 0))) + (-(1 * ((1 : F) / 4 - 0)))) +
          (-(1 * ((1 : F) / 4 - 0))) = (0 : F) - 1
    rw [sub_zero ((1 : F) / 2), sub_zero ((1 : F) / 4), one_mul, one_mul,
        sub_eq_add_neg (0 : F) 1, zero_add,
        add_assoc (-((1 : F) / 2)) (-((1 : F) / 4)) (-((1 : F) / 4)),
        ← neg_add ((1 : F) / 4) ((1 : F) / 4), m53_quarter_add_quarter,
        ← neg_add ((1 : F) / 2) ((1 : F) / 2), m53_half_add_half]

theorem m53_kelvin_fault_open_state :
    let g_open := m53_faultedConductance m53_kelvinHealthyG m53_fin5_0 (-(1 : F))
    m53_IsOhmKCLState m53_kelvinMeshGraph g_open
      m53_kelvinPhiFaultOpen
      (fun e => g_open e * coboundary m53_kelvinMeshGraph m53_kelvinPhiFaultOpen e)
      m53_kelvinExtB := by
  dsimp only
  refine ⟨fun _ => rfl, ?_⟩
  have h_15_sub_2 : (1 + (1 : F) / 2) - 2 = -((1 : F) / 2) := by
    have h2 : (2 : F) = 1 + ((1 : F) / 2 + (1 : F) / 2) := by
      rw [m53_half_add_half]; rfl
    calc (1 + (1 : F) / 2) - 2
      _ = (1 + (1 : F) / 2) + (-(1 + ((1 : F) / 2 + (1 : F) / 2))) := by
          rw [sub_eq_add_neg, ← h2]
      _ = ((1 + (1 : F) / 2) + (-(1 + (1 : F) / 2))) + (-((1 : F) / 2)) := by
          rw [neg_add 1 ((1 : F) / 2 + (1 : F) / 2),
              neg_add ((1 : F) / 2) ((1 : F) / 2),
              ← add_assoc (-1) (-((1 : F) / 2)) (-((1 : F) / 2)),
              ← neg_add 1 ((1 : F) / 2),
              ← add_assoc (1 + (1 : F) / 2) (-(1 + (1 : F) / 2)) (-((1 : F) / 2))]
      _ = -((1 : F) / 2) := by rw [add_neg_cancel, zero_add]
  have h_25_sub_2 : (2 + (1 : F) / 2) - 2 = (1 : F) / 2 := by
    rw [add_comm 2 ((1 : F) / 2), add_sub_cancel]
  apply m53_fin4_cases
  · rw [m53_kelvin_div_node0]
    show (((1 : F) + (-1)) * ((0 : F) - 2) + 1 * ((0 : F) - (1 + (1 : F) / 2))) +
          1 * ((0 : F) - (2 + (1 : F) / 2)) = -(4 : F)
    rw [add_neg_cancel, zero_mul, zero_add, one_mul, one_mul,
        sub_eq_add_neg (0 : F) (1 + (1 : F) / 2), zero_add,
        sub_eq_add_neg (0 : F) (2 + (1 : F) / 2), zero_add,
        ← neg_add, add_add_add_comm 1 ((1 : F) / 2) 2 ((1 : F) / 2),
        m53_half_add_half,
        add_assoc (1 : F) 2 1, add_comm (2 : F) 1, ← add_assoc (1 : F) 1 2]
    rfl
  · rw [m53_kelvin_div_node1]
    show 1 * ((1 + (1 : F) / 2) - 2) - 1 * ((0 : F) - (1 + (1 : F) / 2)) = 1
    rw [one_mul, one_mul, h_15_sub_2,
        sub_eq_add_neg (0 : F) (1 + (1 : F) / 2), zero_add,
        sub_eq_add_neg (-((1 : F) / 2)) (-(1 + (1 : F) / 2)), neg_neg,
        add_comm (-((1 : F) / 2)) (1 + (1 : F) / 2),
        add_assoc 1 ((1 : F) / 2) (-((1 : F) / 2)), add_neg_cancel, add_zero]
  · rw [m53_kelvin_div_node2]
    show 1 * ((2 + (1 : F) / 2) - 2) - 1 * ((0 : F) - (2 + (1 : F) / 2)) = 3
    rw [one_mul, one_mul, h_25_sub_2,
        sub_eq_add_neg (0 : F) (2 + (1 : F) / 2), zero_add,
        sub_eq_add_neg ((1 : F) / 2) (-(2 + (1 : F) / 2)), neg_neg,
        add_comm ((1 : F) / 2) (2 + (1 : F) / 2),
        add_assoc 2 ((1 : F) / 2) ((1 : F) / 2), m53_half_add_half]
    rfl
  · rw [m53_kelvin_div_node3]
    show ((-(((1 : F) + (-1)) * ((0 : F) - 2))) + (-(1 * ((1 + (1 : F) / 2) - 2)))) +
          (-(1 * ((2 + (1 : F) / 2) - 2))) = 0
    rw [add_neg_cancel, zero_mul, neg_zero, zero_add,
        one_mul, one_mul, h_15_sub_2, h_25_sub_2, neg_neg, add_neg_cancel]

/-- **Theorem 53.12 (`invented_four_port_kelvin_mesh_tomography_witness`)**:
    **Concrete 4-Node, 5-Branch Buried Multilayer-PCB / Battery-Interconnect Mesh Witness**.
    Demonstrates end-to-end single-shot fault localization and exact closed-form Woodbury
    recovery of a **100% open-circuit buried via fracture** (`dg = -1`, `e_fault = 0`) using ONLY
    external boundary pads `{0, 1, 2}` (with `0` readout on unprobed buried hub `3`):
    1. Boundary-pad-only inner product equals `2` identically without probing buried node `3`;
    2. Single-shot ratio localization uniquely accepts `e_fault = 0` and provably rules out ALL
       four remaining branches `e ∈ {1, 2, 3, 4}`;
    3. Exact Woodbury formula recovers `dg = -1` with zero error, whereas naive first-order Taylor
       linearization predicts `-2 ≠ -1` (an unphysical negative conductance `g' = -1 < 0`)! -/
theorem invented_four_port_kelvin_mesh_tomography_witness :
    let G := m53_kelvinMeshGraph
    let obs_BB := m53_boundaryOnlyCrossShift m53_kelvinIsPad
      (m53_kelvinExtB (F := F)) m53_kelvinProbeFaultOpen m53_kelvinProbeHealthyB
    let obs_BC := m53_crossPortShift (m53_kelvinExtC (F := F))
      m53_kelvinPhiFaultOpen m53_kelvinPhiHealthyB
    let dphi_B := coboundary G (m53_kelvinPhiHealthyB (F := F))
    let dphi_C := coboundary G (m53_kelvinPhiHealthyC (F := F))
    let Z_th := coboundary G (m53_kelvinPhiTh0 (F := F)) m53_fin5_0
    Z_th = (1 : F) / 2 ∧
    obs_BB = 2 ∧
    obs_BC = 2 ∧
    obs_BB * dphi_C m53_fin5_0 = obs_BC * dphi_B m53_fin5_0 ∧
    obs_BB * dphi_C m53_fin5_1 ≠ obs_BC * dphi_B m53_fin5_1 ∧
    obs_BB * dphi_C m53_fin5_2 ≠ obs_BC * dphi_B m53_fin5_2 ∧
    obs_BB * dphi_C m53_fin5_3 ≠ obs_BC * dphi_B m53_fin5_3 ∧
    obs_BB * dphi_C m53_fin5_4 ≠ obs_BC * dphi_B m53_fin5_4 ∧
    m53_woodburyConductanceEstimator obs_BB (dphi_B m53_fin5_0) Z_th = -(1 : F) ∧
    m53_naiveLinearizedConductanceEstimator obs_BB (dphi_B m53_fin5_0) = -(2 : F) ∧
    m53_naiveLinearizedConductanceEstimator obs_BB (dphi_B m53_fin5_0) ≠ -(1 : F) := by
  dsimp only
  have hZ : coboundary m53_kelvinMeshGraph (m53_kelvinPhiTh0 (F := F)) m53_fin5_0 =
      (1 : F) / 2 := by
    show (1 : F) / 2 - 0 = (1 : F) / 2
    exact sub_zero ((1 : F) / 2)
  have h_dphi_fault0 :
      coboundary m53_kelvinMeshGraph (m53_kelvinPhiFaultOpen (F := F)) m53_fin5_0 = -(2 : F) := by
    show (0 : F) - 2 = -(2 : F)
    rw [sub_eq_add_neg, zero_add]
  have h_dphi_B0 :
      coboundary m53_kelvinMeshGraph (m53_kelvinPhiHealthyB (F := F)) m53_fin5_0 = -(1 : F) := by
    show (0 : F) - 1 = -(1 : F)
    rw [sub_eq_add_neg, zero_add]
  have h_dphi_C0 :
      coboundary m53_kelvinMeshGraph (m53_kelvinPhiHealthyC (F := F)) m53_fin5_0 = -(1 : F) := by
    show (0 : F) - 1 = -(1 : F)
    rw [sub_eq_add_neg, zero_add]
  have h_pad_only_B : ∀ n : Fin 4, m53_kelvinIsPad n = false → m53_kelvinExtB (F := F) n = 0 := by
    apply m53_fin4_cases
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro _; rfl
  have h_probe_f : ∀ n : Fin 4, m53_kelvinIsPad n = true →
      m53_kelvinProbeFaultOpen (F := F) n = m53_kelvinPhiFaultOpen n := by
    apply m53_fin4_cases
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro h; cases h
  have h_probe_h : ∀ n : Fin 4, m53_kelvinIsPad n = true →
      m53_kelvinProbeHealthyB (F := F) n = m53_kelvinPhiHealthyB n := by
    apply m53_fin4_cases
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro h; cases h
  have h_obs_BB :
      m53_boundaryOnlyCrossShift m53_kelvinIsPad
        (m53_kelvinExtB (F := F)) m53_kelvinProbeFaultOpen m53_kelvinProbeHealthyB = (2 : F) := by
    rw [invented_boundary_pad_only_zero_internal_probe_observability
          m53_kelvinMeshGraph m53_kelvinHealthyG m53_kelvinIsPad m53_fin5_0 (-(1 : F))
          m53_kelvinPhiFaultOpen m53_kelvinPhiHealthyB m53_kelvinPhiHealthyB
          m53_kelvinProbeFaultOpen m53_kelvinProbeHealthyB
          _ _ _ m53_kelvinExtB m53_kelvinExtB
          m53_kelvin_fault_open_state m53_kelvin_healthy_B_state m53_kelvin_healthy_B_state
          h_pad_only_B h_probe_f h_probe_h,
        h_dphi_fault0, h_dphi_B0, neg_neg, one_mul, neg_mul_neg, mul_one]
  have h_obs_BC :
      m53_crossPortShift (m53_kelvinExtC (F := F))
        m53_kelvinPhiFaultOpen m53_kelvinPhiHealthyB = (2 : F) := by
    unfold m53_crossPortShift
    rw [invented_boundary_fault_exact_cross_tellegen_identity
          m53_kelvinMeshGraph m53_kelvinHealthyG m53_fin5_0 (-(1 : F))
          m53_kelvinPhiFaultOpen m53_kelvinPhiHealthyB m53_kelvinPhiHealthyC
          _ _ _ m53_kelvinExtB m53_kelvinExtC
          m53_kelvin_fault_open_state m53_kelvin_healthy_B_state m53_kelvin_healthy_C_state,
        h_dphi_fault0, h_dphi_C0, neg_neg, one_mul, neg_mul_neg, mul_one]
  have h_match0 :
      m53_boundaryOnlyCrossShift m53_kelvinIsPad
          (m53_kelvinExtB (F := F)) m53_kelvinProbeFaultOpen m53_kelvinProbeHealthyB *
        coboundary m53_kelvinMeshGraph m53_kelvinPhiHealthyC m53_fin5_0 =
      m53_crossPortShift (m53_kelvinExtC (F := F)) m53_kelvinPhiFaultOpen m53_kelvinPhiHealthyB *
        coboundary m53_kelvinMeshGraph m53_kelvinPhiHealthyB m53_fin5_0 := by
    rw [h_obs_BB, h_obs_BC, h_dphi_B0, h_dphi_C0]
  have h21 : (2 : F) - 1 = 1 := add_sub_cancel (1 : F) 1
  have h_excl1 :
      m53_boundaryOnlyCrossShift m53_kelvinIsPad
          (m53_kelvinExtB (F := F)) m53_kelvinProbeFaultOpen m53_kelvinProbeHealthyB *
        coboundary m53_kelvinMeshGraph m53_kelvinPhiHealthyC m53_fin5_1 ≠
      m53_crossPortShift (m53_kelvinExtC (F := F)) m53_kelvinPhiFaultOpen m53_kelvinPhiHealthyB *
        coboundary m53_kelvinMeshGraph m53_kelvinPhiHealthyB m53_fin5_1 := by
    rw [h_obs_BB, h_obs_BC]
    show (2 : F) * ((2 : F) - 1) ≠ (2 : F) * ((1 : F) - 1)
    rw [h21, sub_self, mul_one, mul_zero]
    exact two_ne_zero
  have h_excl2 :
      m53_boundaryOnlyCrossShift m53_kelvinIsPad
          (m53_kelvinExtB (F := F)) m53_kelvinProbeFaultOpen m53_kelvinProbeHealthyB *
        coboundary m53_kelvinMeshGraph m53_kelvinPhiHealthyC m53_fin5_2 ≠
      m53_crossPortShift (m53_kelvinExtC (F := F)) m53_kelvinPhiFaultOpen m53_kelvinPhiHealthyB *
        coboundary m53_kelvinMeshGraph m53_kelvinPhiHealthyB m53_fin5_2 := by
    rw [h_obs_BB, h_obs_BC]
    show (2 : F) * ((1 : F) - 1) ≠ (2 : F) * ((2 : F) - 1)
    rw [h21, sub_self, mul_zero, mul_one]
    exact fun h02 => two_ne_zero h02.symm
  have h_excl3 :
      m53_boundaryOnlyCrossShift m53_kelvinIsPad
          (m53_kelvinExtB (F := F)) m53_kelvinProbeFaultOpen m53_kelvinProbeHealthyB *
        coboundary m53_kelvinMeshGraph m53_kelvinPhiHealthyC m53_fin5_3 ≠
      m53_crossPortShift (m53_kelvinExtC (F := F)) m53_kelvinPhiFaultOpen m53_kelvinPhiHealthyB *
        coboundary m53_kelvinMeshGraph m53_kelvinPhiHealthyB m53_fin5_3 := by
    rw [h_obs_BB, h_obs_BC]
    show (2 : F) * ((0 : F) - 2) ≠ (2 : F) * ((0 : F) - 1)
    rw [sub_eq_add_neg (0 : F) 2, zero_add, sub_eq_add_neg (0 : F) 1, zero_add,
        mul_neg, mul_neg]
    intro heq
    have h42 : (2 : F) * 2 = 2 * 1 := by
      have hn := congrArg (fun x : F => -x) heq
      dsimp only at hn
      rw [neg_neg, neg_neg] at hn
      exact hn
    have h21_eq : (2 : F) = 1 := eq_of_mul_right_cancel two_ne_zero
      (by rw [mul_comm (2 : F) 1] at h42; exact h42)
    have h10 : (1 : F) = 0 := by
      apply add_left_cancel (a := (1 : F))
      rw [add_zero]
      exact h21_eq
    exact m53_one_ne_zero h10
  have h_excl4 :
      m53_boundaryOnlyCrossShift m53_kelvinIsPad
          (m53_kelvinExtB (F := F)) m53_kelvinProbeFaultOpen m53_kelvinProbeHealthyB *
        coboundary m53_kelvinMeshGraph m53_kelvinPhiHealthyC m53_fin5_4 ≠
      m53_crossPortShift (m53_kelvinExtC (F := F)) m53_kelvinPhiFaultOpen m53_kelvinPhiHealthyB *
        coboundary m53_kelvinMeshGraph m53_kelvinPhiHealthyB m53_fin5_4 := by
    rw [h_obs_BB, h_obs_BC]
    show (2 : F) * ((0 : F) - 1) ≠ (2 : F) * ((0 : F) - 2)
    rw [sub_eq_add_neg (0 : F) 1, zero_add, sub_eq_add_neg (0 : F) 2, zero_add,
        mul_neg, mul_neg]
    intro heq
    have h24 : (2 : F) * 1 = 2 * 2 := by
      have hn := congrArg (fun x : F => -x) heq
      dsimp only at hn
      rw [neg_neg, neg_neg] at hn
      exact hn
    have h12_eq : (1 : F) = 2 := eq_of_mul_right_cancel two_ne_zero
      (by rw [mul_comm (2 : F) 1] at h24; exact h24)
    have h01 : (0 : F) = 1 := by
      apply add_left_cancel (a := (1 : F))
      rw [add_zero]
      exact h12_eq
    exact m53_one_ne_zero h01.symm
  have h_woodbury_open :
      m53_woodburyConductanceEstimator
        (m53_boundaryOnlyCrossShift m53_kelvinIsPad
          (m53_kelvinExtB (F := F)) m53_kelvinProbeFaultOpen m53_kelvinProbeHealthyB)
        (coboundary m53_kelvinMeshGraph m53_kelvinPhiHealthyB m53_fin5_0)
        (coboundary m53_kelvinMeshGraph (m53_kelvinPhiTh0 (F := F)) m53_fin5_0) = -(1 : F) := by
    have h_eq_obs :
        m53_boundaryOnlyCrossShift m53_kelvinIsPad
          (m53_kelvinExtB (F := F)) m53_kelvinProbeFaultOpen m53_kelvinProbeHealthyB =
        m53_crossPortShift (m53_kelvinExtB (F := F)) m53_kelvinPhiFaultOpen m53_kelvinPhiHealthyB := by
      rw [h_obs_BB]
      unfold m53_crossPortShift
      rw [invented_boundary_fault_exact_cross_tellegen_identity
            m53_kelvinMeshGraph m53_kelvinHealthyG m53_fin5_0 (-(1 : F))
            m53_kelvinPhiFaultOpen m53_kelvinPhiHealthyB m53_kelvinPhiHealthyB
            _ _ _ m53_kelvinExtB m53_kelvinExtB
            m53_kelvin_fault_open_state m53_kelvin_healthy_B_state m53_kelvin_healthy_B_state,
          h_dphi_fault0, h_dphi_B0, neg_neg, one_mul, neg_mul_neg, mul_one]
    rw [h_eq_obs]
    have h_w_pos :
        (0 : F) < 1 + (-(1 : F)) *
          coboundary m53_kelvinMeshGraph (m53_kelvinPhiTh0 (F := F)) m53_fin5_0 := by
      apply (invented_passive_thevenin_woodbury_positivity_guarantee
        m53_kelvinMeshGraph m53_kelvinHealthyG m53_fin5_0 (-(1 : F))
        m53_kelvinPhiTh0 _
        (fun _ => le_of_lt OrderedField.zero_lt_one)
        m53_kelvin_dipole_th0_state).2.2.2 (add_neg_cancel 1)
      refine ⟨m53_fin5_1, ?_, OrderedField.zero_lt_one, ?_⟩
      · intro hc
        have hval : (1 : Nat) = 0 := congrArg Fin.val hc
        cases hval
      · show (1 : F) / 4 - 0 ≠ 0
        rw [sub_zero]
        exact m53_div_ne_zero m53_one_ne_zero four_ne_zero
    have h_dphi_ne :
        coboundary m53_kelvinMeshGraph (m53_kelvinPhiHealthyB (F := F)) m53_fin5_0 ≠ 0 := by
      rw [h_dphi_B0]
      exact fun h0 => m53_one_ne_zero (eq_zero_of_neg_eq_zero h0)
    exact (invented_boundary_exact_woodbury_conductance_drift_recovery
      m53_kelvinMeshGraph m53_kelvinHealthyG m53_fin5_0 (-(1 : F))
      m53_kelvinPhiFaultOpen m53_kelvinPhiHealthyB m53_kelvinPhiTh0
      _ _ _ m53_kelvinExtB
      m53_kelvin_fault_open_state m53_kelvin_healthy_B_state m53_kelvin_dipole_th0_state
      (ne_of_gt h_w_pos) h_dphi_ne).2.2
  have h_naive_val :
      m53_naiveLinearizedConductanceEstimator
        (m53_boundaryOnlyCrossShift m53_kelvinIsPad
          (m53_kelvinExtB (F := F)) m53_kelvinProbeFaultOpen m53_kelvinProbeHealthyB)
        (coboundary m53_kelvinMeshGraph m53_kelvinPhiHealthyB m53_fin5_0) = -(2 : F) := by
    unfold m53_naiveLinearizedConductanceEstimator sq
    rw [h_obs_BB, h_dphi_B0, neg_mul_neg, mul_one, div_eq_mul_inv,
        ← one_mul (inv 1), mul_inv_cancel m53_one_ne_zero, mul_one]
  have h_naive_err :
      m53_naiveLinearizedConductanceEstimator
        (m53_boundaryOnlyCrossShift m53_kelvinIsPad
          (m53_kelvinExtB (F := F)) m53_kelvinProbeFaultOpen m53_kelvinProbeHealthyB)
        (coboundary m53_kelvinMeshGraph m53_kelvinPhiHealthyB m53_fin5_0) ≠ -(1 : F) := by
    rw [h_naive_val]
    intro heq
    have h21_eq : (2 : F) = 1 := by
      have hn := congrArg (fun x : F => -x) heq
      dsimp only at hn
      rw [neg_neg, neg_neg] at hn
      exact hn
    have h10 : (1 : F) = 0 := by
      apply add_left_cancel (a := (1 : F))
      rw [add_zero]
      exact h21_eq
    exact m53_one_ne_zero h10
  exact ⟨hZ, h_obs_BB, h_obs_BC, h_match0, h_excl1, h_excl2, h_excl3, h_excl4,
    h_woodbury_open, h_naive_val, h_naive_err⟩

end BoundaryOnlySingleFrequencyFaultTomographyModule
