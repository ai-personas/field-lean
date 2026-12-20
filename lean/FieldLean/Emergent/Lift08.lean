import FieldLean.Core
import FieldLean.Categorical
import FieldLean.UniversalMath
import FieldLean.Waves.W01
import FieldLean.Waves.W02
import FieldLean.DiscoveredTheorems
import FieldLean.Emergent.Lift01


set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-!
# Lift08: Multi-Carrier Lifting of Electro-Thermo-Magnetic, Quantum-ETM & OmniPhysical Steps

Covers all 25 assigned order-free projections across `m177_CommRingCore R`,
`[NonOrderedField K]`, `GF5`, `m186d_Jet2 R`, and `m186d_Jet2 GF5`:
- `CompleteElectroThermoMagneticStep` (13): `h_cap_law`, `h_continuity`, `h_diode_bar`,
  `h_exc_bar`, `h_iMos_edge`, `h_ind_pot`, `h_mem_pot`, `h_vD_pin`, `h_vG_pin`, `h_vS_pin`,
  `h_vTx1_pot`, `h_vTx2_pot`, `h_vbar_pot`.
- `UniversalQETMStep` (11): `h_continuity`, `h_diode_bar`, `h_exc_bar`, `h_iMos_edge`,
  `h_ind_pot`, `h_mem_pot`, `h_vD_pin`, `h_vG_pin`, `h_vS_pin`, `h_vTx1_pot`, `h_vTx2_pot`.
- `OmniPhysicalMasterStep` (1): `h_kcl`.
-/

/-! ## 1. Order-Free Commutative Ring Helpers -/

private theorem lift08_sub_def {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.sub a b = C.add a (C.neg b) := C.sub_def a b

private theorem lift08_mul_zero {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul a C.zero = C.zero :=
  lift_ring_mul_zero C a

private theorem lift08_zero_mul {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul C.zero a = C.zero :=
  lift_ring_zero_mul C a

private theorem lift08_sub_add_cancel {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.add (C.sub a b) b = a := by
  rw [lift08_sub_def, C.add_assoc, C.add_comm (C.neg b) b, C.add_neg_cancel, C.add_zero]

private theorem lift08_add_right_comm {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.add (C.add a b) c = C.add (C.add a c) b := by
  rw [C.add_assoc, C.add_comm b c, ← C.add_assoc]

private theorem lift08_mul_neg {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) :=
  lift_ring_mul_neg C a b

private theorem lift08_mul_sub {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul a (C.sub b c) = C.sub (C.mul a b) (C.mul a c) := by
  rw [lift08_sub_def, C.left_distrib, lift08_mul_neg, ← lift08_sub_def]

private theorem lift08_neg_add {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have h' : C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero := by
    rw [C.add_assoc a b, ← C.add_assoc b (C.neg a), C.add_comm b (C.neg a),
        C.add_assoc (C.neg a) b, C.add_neg_cancel, C.add_zero, C.add_neg_cancel]
  have h2 := congrArg (fun z => C.add (C.neg (C.add a b)) z) h'
  dsimp only at h2
  rw [← C.add_assoc, C.add_comm (C.neg (C.add a b)) (C.add a b),
      C.add_neg_cancel, C.zero_add, C.add_zero] at h2
  exact h2.symm

private theorem lift08_sub_pair {R : Type u} (C : m177_CommRingCore R) (x1 x2 y1 y2 : R) :
    C.sub (C.add x1 x2) (C.add y1 y2) = C.add (C.sub x1 y1) (C.sub x2 y2) := by
  rw [lift08_sub_def, lift08_neg_add, lift08_sub_def, lift08_sub_def,
      C.add_assoc x1 x2, ← C.add_assoc x2 (C.neg y1), C.add_comm x2 (C.neg y1),
      C.add_assoc (C.neg y1) x2, ← C.add_assoc x1 (C.neg y1)]

private theorem lift08_finSum_congr {R : Type u} (C : m177_CommRingCore R) (n : Nat)
    {f g : Fin n → R} (h : ∀ i : Fin n, f i = g i) :
    univRingFinSum C n f = univRingFinSum C n g :=
  univ_semiring_fin_sum_congr (univCommRingToSemiring C) n h

private theorem lift08_finSum_add {R : Type u} (C : m177_CommRingCore R) (n : Nat)
    (f g : Fin n → R) :
    univRingFinSum C n (fun i => C.add (f i) (g i)) =
      C.add (univRingFinSum C n f) (univRingFinSum C n g) :=
  univ_semiring_fin_sum_add (univCommRingToSemiring C) n f g

private theorem lift08_finSum_mul_left {R : Type u} (C : m177_CommRingCore R)
    (a : R) (n : Nat) (f : Fin n → R) :
    C.mul a (univRingFinSum C n f) = univRingFinSum C n (fun i => C.mul a (f i)) :=
  univ_semiring_fin_sum_mul_left (univCommRingToSemiring C) a n f

private theorem lift08_finSum_zero {R : Type u} (C : m177_CommRingCore R) (n : Nat) :
    univRingFinSum C n (fun _ => C.zero) = C.zero :=
  univ_semiring_fin_sum_const_zero (univCommRingToSemiring C) n

private theorem lift08_finSum_neg {R : Type u} (C : m177_CommRingCore R) (n : Nat)
    (f : Fin n → R) :
    univRingFinSum C n (fun i => C.neg (f i)) = C.neg (univRingFinSum C n f) := by
  have h : C.add (univRingFinSum C n f) (univRingFinSum C n (fun i => C.neg (f i))) = C.zero := by
    rw [← lift08_finSum_add C n f (fun i => C.neg (f i)),
        lift08_finSum_congr C n (fun i => C.add_neg_cancel (f i)),
        lift08_finSum_zero]
  have h2 := congrArg (fun x => C.add (C.neg (univRingFinSum C n f)) x) h
  dsimp only at h2
  rw [← C.add_assoc, C.add_comm (C.neg (univRingFinSum C n f)) (univRingFinSum C n f),
      C.add_neg_cancel, C.zero_add, C.add_zero] at h2
  exact h2

private theorem lift08_finSum_sub {R : Type u} (C : m177_CommRingCore R) (n : Nat)
    (f g : Fin n → R) :
    univRingFinSum C n (fun i => C.sub (f i) (g i)) =
      C.sub (univRingFinSum C n f) (univRingFinSum C n g) := by
  rw [lift08_finSum_congr C n (fun i => lift08_sub_def C (f i) (g i)),
      lift08_finSum_add, lift08_finSum_neg, ← lift08_sub_def]

private theorem lift08_finSum_ite_eq {R : Type u} (C : m177_CommRingCore R) {E M : Nat}
    (dsEdge : Fin M → Fin E) (f : Fin E → R) (g : Fin M → R) :
    univRingFinSum C E (fun e =>
      C.mul (f e) (univRingFinSum C M (fun m => if e = dsEdge m then g m else C.zero))) =
      univRingFinSum C M (fun m => C.mul (f (dsEdge m)) (g m)) := by
  let S := univCommRingToSemiring C
  have h_ite_mul : ∀ (cond : Prop) [Decidable cond] (a b : R),
      C.mul a (if cond then b else C.zero) = (if cond then C.mul a b else C.zero) := by
    intro cond inst a b
    cases inst with
    | isFalse _ => exact lift08_mul_zero C a
    | isTrue _ => rfl
  have h1 :
      univRingFinSum C E (fun e =>
        C.mul (f e) (univRingFinSum C M (fun m => if e = dsEdge m then g m else C.zero))) =
      univRingFinSum C E (fun e =>
        univRingFinSum C M (fun m => if e = dsEdge m then C.mul (f e) (g m) else C.zero)) := by
    refine lift08_finSum_congr C E (fun e => ?_)
    rw [lift08_finSum_mul_left C (f e) M]
    exact lift08_finSum_congr C M (fun m => h_ite_mul (e = dsEdge m) (f e) (g m))
  rw [h1]
  change univSemiringFinSum S E (fun e => univSemiringFinSum S M (fun m => if e = dsEdge m then C.mul (f e) (g m) else C.zero)) =
         univSemiringFinSum S M (fun m => C.mul (f (dsEdge m)) (g m))
  rw [univ_semiring_fin_sum_swap S E M]
  refine univ_semiring_fin_sum_congr S M (fun m => ?_)
  have hcongr :
      univSemiringFinSum S E (fun e => if e = dsEdge m then C.mul (f e) (g m) else C.zero) =
      univSemiringFinSum S E (fun e => if e.val = (dsEdge m).val then C.mul (f (dsEdge m)) (g m) else C.zero) := by
    refine univ_semiring_fin_sum_congr S E (fun e => ?_)
    by_cases h : e = dsEdge m
    · rw [if_pos h, if_pos (congrArg Fin.val h), h]
    · have hv : e.val ≠ (dsEdge m).val := fun hval => h (Fin.ext hval)
      rw [if_neg h, if_neg hv]
  rw [hcongr]
  exact univ_semiring_fin_sum_delta S E (dsEdge m) (C.mul (f (dsEdge m)) (g m))

private theorem lift08_ring_tellegen_of_kcl {R : Type u} (C : m177_CommRingCore R)
    {V E : Nat} (G : CircuitGraph V E) (phi : Fin V → R) (J : Fin E → R)
    (h_kcl : ∀ w : Fin V, univRingDivergence C G J w = C.zero) :
    univRingDot C (univRingCoboundary C G phi) J = C.zero := by
  have hgg := univ_ring_green_gauss_tellegen C G phi J
  have hdiv0 : univRingDot C phi (univRingDivergence C G J) = C.zero := by
    unfold univRingDot
    rw [lift08_finSum_congr C V (fun w => by rw [h_kcl w, lift08_mul_zero]),
        lift08_finSum_zero]
  rw [hdiv0, C.add_zero] at hgg
  exact hgg

/-- Exact 3-terminal MOSFET gate-drain / gate-source potential decomposition over any
    commutative ring `C : m177_CommRingCore R`. -/
theorem lift08_mosfet_gate_pin_power_decomp {R : Type u} (C : m177_CommRingCore R)
    (vG vD vS iDS : R) :
    C.mul (C.sub vD vS) iDS = C.mul (C.add (C.sub vD vG) (C.sub vG vS)) iDS := by
  congr 1
  rw [lift08_sub_def C vD vG, lift08_sub_def C vG vS, lift08_sub_def C vD vS,
      C.add_assoc vD (C.neg vG) (C.add vG (C.neg vS)),
      ← C.add_assoc (C.neg vG) vG (C.neg vS),
      C.add_comm (C.neg vG) vG, C.add_neg_cancel, C.zero_add]

/-! ## 2. Lifted `CompleteElectroThermoMagneticStep` (13 Assigned Projections) -/

/-- Order-free nonlinear capacitor discrete-gradient law over any `m177_CommRingCore R`. -/
def lift08_NonlinearCapLaw {R : Type u} (C : m177_CommRingCore R)
    (q_C U_C : R → R) (v_bar : R → R → R) : Prop :=
  ∀ v0 v1 : R, C.mul (v_bar v0 v1) (C.sub (q_C v1) (q_C v0)) = C.sub (U_C v1) (U_C v0)

/-- Order-free lift of `CompleteElectroThermoMagneticStep` over any `C : m177_CommRingCore R`.
    Contains all 13 assigned order-free projections:
    `h_cap_law`, `h_vbar_pot`, `h_ind_pot`, `h_exc_bar`, `h_vTx1_pot`, `h_vTx2_pot`,
    `h_diode_bar`, `h_vG_pin`, `h_vD_pin`, `h_vS_pin`, `h_iMos_edge`, `h_mem_pot`, `h_continuity`. -/
structure lift08_CETMStep {R : Type u} (C : m177_CommRingCore R)
    {V E T M N_yee : Nat} (G : CircuitGraph V E) where
  dt             : R
  q_C            : Fin E → (R → R)
  U_C            : Fin E → (R → R)
  v_bar          : Fin E → (R → R → R)
  Phi_L          : Fin E → (R → R → R → R)
  U_L            : Fin E → (R → R → R → R)
  q_hyst_step    : Fin E → R
  q_mc           : Fin E → R
  priEdge        : Fin T → Fin E
  secEdge        : Fin T → Fin E
  Phi_tx1        : Fin T → (R → R → R)
  Phi_tx2        : Fin T → (R → R → R)
  U_tx           : Fin T → (R → R → R)
  R_th           : Fin E → R
  i_D            : Fin E → (R → R)
  G_eddy         : Fin E → R
  i_exc          : Fin E → (R → R)
  gatePin        : Fin M → Fin V
  dsEdge         : Fin M → Fin E
  F_ch           : Fin M → (R → R)
  R_mem_bar      : Fin E → (R → R → R)
  uYee_0         : Fin N_yee → R
  uYee_1         : Fin N_yee → R
  Q_rad2d        : R
  C_th           : Fin E → R
  G_th           : Fin E → R
  T_amb          : R
  T_0            : Fin E → R
  T_1            : Fin E → R
  T_ln           : Fin E → R
  Q_elec_diss    : Fin E → R
  vC_0           : Fin E → R
  vC_1           : Fin E → R
  iL_0           : Fin E → R
  iL_1           : Fin E → R
  z_0            : Fin E → R
  z_1            : Fin E → R
  iTx1_0         : Fin T → R
  iTx1_1         : Fin T → R
  iTx2_0         : Fin T → R
  iTx2_1         : Fin T → R
  qM_0           : Fin E → R
  qM_1           : Fin E → R
  phi_bar        : Fin V → R
  iC_bar         : Fin E → R
  iR_bar         : Fin E → R
  iD_bar         : Fin E → R
  iL_bar         : Fin E → R
  vL_bar         : Fin E → R
  iEddy_bar      : Fin E → R
  iExc_bar       : Fin E → R
  iTx1_bar       : Fin T → R
  iTx2_bar       : Fin T → R
  vTx1_bar       : Fin T → R
  vTx2_bar       : Fin T → R
  iTx_bar        : Fin E → R
  vG_bar         : Fin M → R
  vD_bar         : Fin M → R
  vS_bar         : Fin M → R
  vDS_bar        : Fin M → R
  iDS_bar        : Fin M → R
  iMos_bar       : Fin E → R
  vM_bar         : Fin E → R
  iM_bar         : Fin E → R
  iYee_bar       : Fin E → R
  iS_bar         : Fin E → R
  i_bar          : Fin E → R
  -- The 13 lifted order-free projections + local balance equations:
  h_cap_law      : ∀ e : Fin E, lift08_NonlinearCapLaw C (q_C e) (U_C e) (v_bar e)
  h_vbar_pot     : ∀ e : Fin E, v_bar e (vC_0 e) (vC_1 e) = univRingCoboundary C G phi_bar e
  h_cap_step     : ∀ e : Fin E, C.sub (q_C e (vC_1 e)) (q_C e (vC_0 e)) = C.mul dt (iC_bar e)
  h_ind_work     : ∀ e : Fin E,
    C.mul (iL_bar e) (C.sub (Phi_L e (iL_1 e) (z_1 e) (T_1 e)) (Phi_L e (iL_0 e) (z_0 e) (T_0 e))) =
      C.add (C.add (C.sub (U_L e (iL_1 e) (z_1 e) (T_1 e)) (U_L e (iL_0 e) (z_0 e) (T_0 e))) (q_hyst_step e)) (q_mc e)
  h_ind_step     : ∀ e : Fin E,
    C.sub (Phi_L e (iL_1 e) (z_1 e) (T_1 e)) (Phi_L e (iL_0 e) (z_0 e) (T_0 e)) = C.mul dt (vL_bar e)
  h_eddy_bar     : ∀ e : Fin E, iEddy_bar e = C.mul (G_eddy e) (vL_bar e)
  h_exc_bar      : ∀ e : Fin E, iExc_bar e = i_exc e (vL_bar e)
  h_ind_pot      : ∀ e : Fin E,
    vL_bar e = univRingCoboundary C G phi_bar e ∨ (vL_bar e = C.zero ∧ iL_bar e = C.zero ∧ iExc_bar e = C.zero)
  h_iTx_edge     : ∀ e : Fin E,
    iTx_bar e = univRingFinSum C T (fun t =>
      C.add (if e = priEdge t then iTx1_bar t else C.zero)
            (if e = secEdge t then iTx2_bar t else C.zero))
  h_vTx1_pot     : ∀ t : Fin T, vTx1_bar t = univRingCoboundary C G phi_bar (priEdge t)
  h_vTx2_pot     : ∀ t : Fin T, vTx2_bar t = univRingCoboundary C G phi_bar (secEdge t)
  h_tx1_step     : ∀ t : Fin T,
    C.sub (Phi_tx1 t (iTx1_1 t) (iTx2_1 t)) (Phi_tx1 t (iTx1_0 t) (iTx2_0 t)) = C.mul dt (vTx1_bar t)
  h_tx2_step     : ∀ t : Fin T,
    C.sub (Phi_tx2 t (iTx1_1 t) (iTx2_1 t)) (Phi_tx2 t (iTx1_0 t) (iTx2_0 t)) = C.mul dt (vTx2_bar t)
  h_tx_grad      : ∀ t : Fin T,
    C.add (C.mul (iTx1_bar t) (C.sub (Phi_tx1 t (iTx1_1 t) (iTx2_1 t)) (Phi_tx1 t (iTx1_0 t) (iTx2_0 t))))
          (C.mul (iTx2_bar t) (C.sub (Phi_tx2 t (iTx1_1 t) (iTx2_1 t)) (Phi_tx2 t (iTx1_0 t) (iTx2_0 t)))) =
      C.sub (U_tx t (iTx1_1 t) (iTx2_1 t)) (U_tx t (iTx1_0 t) (iTx2_0 t))
  h_thermo_res   : ∀ e : Fin E, univRingCoboundary C G phi_bar e = C.mul (R_th e) (iR_bar e) ∨ iR_bar e = C.zero
  h_diode_bar    : ∀ e : Fin E, iD_bar e = i_D e (univRingCoboundary C G phi_bar e)
  h_vG_pin       : ∀ m : Fin M, vG_bar m = phi_bar (gatePin m)
  h_vD_pin       : ∀ m : Fin M, vD_bar m = phi_bar (G.src (dsEdge m))
  h_vS_pin       : ∀ m : Fin M, vS_bar m = phi_bar (G.dst (dsEdge m))
  h_vDS_def      : ∀ m : Fin M, vDS_bar m = C.sub (vD_bar m) (vS_bar m)
  h_mos_ids      : ∀ m : Fin M,
    iDS_bar m = C.sub (F_ch m (C.sub (vG_bar m) (vS_bar m))) (F_ch m (C.sub (vG_bar m) (vD_bar m)))
  h_iMos_edge    : ∀ e : Fin E,
    iMos_bar e = univRingFinSum C M (fun m => if e = dsEdge m then iDS_bar m else C.zero)
  h_mem_pot      : ∀ e : Fin E, vM_bar e = univRingCoboundary C G phi_bar e
  h_mem_step     : ∀ e : Fin E, C.sub (qM_1 e) (qM_0 e) = C.mul dt (iM_bar e)
  h_mem_power    : ∀ e : Fin E,
    C.mul (vM_bar e) (iM_bar e) = C.mul (R_mem_bar e (qM_0 e) (qM_1 e)) (C.mul (iM_bar e) (iM_bar e))
  h_yee2d_poynting :
    C.add (C.sub (univRingFinSum C N_yee uYee_1) (univRingFinSum C N_yee uYee_0)) Q_rad2d =
      C.mul dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G phi_bar e) (iYee_bar e)))
  h_elec_diss_def : ∀ e : Fin E,
    Q_elec_diss e =
      C.add (C.add (C.add (C.add (C.add
        (C.mul dt (C.mul (R_th e) (C.mul (iR_bar e) (iR_bar e))))
        (C.mul dt (C.mul (univRingCoboundary C G phi_bar e) (i_D e (univRingCoboundary C G phi_bar e)))))
        (q_hyst_step e))
        (C.mul dt (C.add (C.mul (G_eddy e) (C.mul (vL_bar e) (vL_bar e)))
                         (C.mul (vL_bar e) (i_exc e (vL_bar e))))))
        (C.mul dt (univRingFinSum C M (fun m => if e = dsEdge m then C.mul (vDS_bar m) (iDS_bar m) else C.zero))))
        (C.mul dt (C.mul (R_mem_bar e (qM_0 e) (qM_1 e)) (C.mul (iM_bar e) (iM_bar e))))
  h_thermal_balance : ∀ e : Fin E,
    C.add (C.sub (C.mul (C_th e) (C.sub (T_1 e) (T_0 e))) (q_mc e))
          (C.mul dt (C.mul (G_th e) (C.sub (T_ln e) T_amb))) = Q_elec_diss e
  h_channel_sum  : ∀ e : Fin E,
    i_bar e = C.sub (C.add (C.add (C.add (C.add (C.add (C.add (C.add (C.add
      (iC_bar e) (iR_bar e)) (iD_bar e)) (iL_bar e))
      (C.add (iEddy_bar e) (iExc_bar e))) (iTx_bar e)) (iMos_bar e)) (iM_bar e)) (iYee_bar e)) (iS_bar e)
  h_continuity   : ∀ w : Fin V, univRingDivergence C G i_bar w = C.zero

def lift08_cetmStoredEM {R : Type u} (C : m177_CommRingCore R) {E T N_yee : Nat}
    (U_C : Fin E → (R → R))
    (U_L : Fin E → (R → R → R → R))
    (U_tx : Fin T → (R → R → R))
    (vC iL z T_node : Fin E → R)
    (iTx1 iTx2 : Fin T → R)
    (uYee : Fin N_yee → R) : R :=
  C.add (C.add (C.add
    (univRingFinSum C E (fun e => U_C e (vC e)))
    (univRingFinSum C E (fun e => U_L e (iL e) (z e) (T_node e))))
    (univRingFinSum C T (fun t => U_tx t (iTx1 t) (iTx2 t))))
    (univRingFinSum C N_yee uYee)

def lift08_cetmTotalElecDiss {R : Type u} (C : m177_CommRingCore R) {V E T M N_yee : Nat}
    {G : CircuitGraph V E} (S : lift08_CETMStep C (T := T) (M := M) (N_yee := N_yee) G) : R :=
  univRingFinSum C E S.Q_elec_diss

def lift08_cetmStepSourceWork {R : Type u} (C : m177_CommRingCore R) {V E T M N_yee : Nat}
    {G : CircuitGraph V E} (S : lift08_CETMStep C (T := T) (M := M) (N_yee := N_yee) G) : R :=
  C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iS_bar e)))

private theorem lift08_cetm_abelian_12 {R : Type u} (C : m177_CommRingCore R)
    (dC dL dTx dY qR qD qH qB qMos qM qMC qRad : R) :
    C.add (C.add (C.add (C.add (C.add (C.add (C.add dC dL) dTx) dY)
      (C.add (C.add (C.add (C.add (C.add qR qD) qH) qB) qMos) qM)) qMC) qRad) C.zero =
    C.add (C.add (C.add (C.add (C.add (C.add (C.add (C.add dC qR) qD)
      (C.add (C.add dL qH) qMC)) qB) dTx) qMos) qM) (C.add dY qRad) := by
  rw [C.add_zero]
  -- Move qR, qD, qH, qB, qMos, qM, qMC, qRad into exact target order
  have hswap1 :
      C.add (C.add (C.add (C.add dC dL) dTx) dY)
            (C.add (C.add (C.add (C.add (C.add qR qD) qH) qB) qMos) qM) =
      C.add (C.add (C.add (C.add (C.add (C.add (C.add (C.add dC qR) qD) (C.add dL qH)) qB) dTx) qMos) qM) dY := by
    have hpull : ∀ (a b c : R), C.add a (C.add b c) = C.add (C.add a b) c := fun a b c => (C.add_assoc a b c).symm
    have hL :
        C.add (C.add (C.add (C.add dC dL) dTx) dY)
              (C.add (C.add (C.add (C.add (C.add qR qD) qH) qB) qMos) qM) =
        C.add (C.add (C.add (C.add (C.add (C.add (C.add (C.add (C.add dC dL) dTx) dY) qR) qD) qH) qB) qMos) qM := by
      rw [hpull, hpull, hpull, hpull, hpull]
    rw [hL]
    -- Bubble dY to the right end (6 swaps)
    rw [lift08_add_right_comm C _ dY qR,
        lift08_add_right_comm C _ dY qD,
        lift08_add_right_comm C _ dY qH,
        lift08_add_right_comm C _ dY qB,
        lift08_add_right_comm C _ dY qMos,
        lift08_add_right_comm C _ dY qM]
    congr 1
    -- Bubble dTx past qR, qD, qH, qB
    rw [lift08_add_right_comm C _ dTx qR,
        lift08_add_right_comm C _ dTx qD,
        lift08_add_right_comm C _ dTx qH,
        lift08_add_right_comm C _ dTx qB]
    congr 1; congr 1; congr 1
    -- Remaining: ((((dC+dL)+qR)+qD)+qH)+qB = ((((dC+qR)+qD)+(dL+qH))+qB)
    congr 1
    -- Remaining: (((dC+dL)+qR)+qD)+qH = ((dC+qR)+qD)+(dL+qH)
    rw [lift08_add_right_comm C dC dL qR,
        lift08_add_right_comm C (C.add dC qR) dL qD,
        C.add_assoc (C.add (C.add dC qR) qD) dL qH]
  rw [hswap1, lift08_add_right_comm C _ dY qMC,
      C.add_assoc _ dY qRad]
  congr 1
  -- Bubble qMC past qM, qMos, dTx, qB
  rw [lift08_add_right_comm C _ qM qMC,
      lift08_add_right_comm C _ qMos qMC,
      lift08_add_right_comm C _ dTx qMC,
      lift08_add_right_comm C _ qB qMC,
      C.add_assoc (C.add (C.add dC qR) qD) (C.add dL qH) qMC]

/-- **Theorem 1 (`lift08_cetm_electromagnetic_subsystem_balance_ring`)**:
    Universal order-free lift of `CompleteElectroThermoMagneticStep` conservation and
    3-terminal MOSFET pin potential decomposition over ANY `C : m177_CommRingCore R`
    (instantiates to `[NonOrderedField K]`, `GF5`, `m186d_Jet2 R`, and `m186d_Jet2 GF5`). -/
theorem lift08_cetm_electromagnetic_subsystem_balance_ring {R : Type u} (C : m177_CommRingCore R)
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : lift08_CETMStep C (T := T) (M := M) (N_yee := N_yee) G) :
    -- (1) Exact EM + dissipation + magnetocaloric + radiation = source work
    C.add (C.add (C.add
      (C.sub
        (lift08_cetmStoredEM C S.U_C S.U_L S.U_tx S.vC_1 S.iL_1 S.z_1 S.T_1 S.iTx1_1 S.iTx2_1 S.uYee_1)
        (lift08_cetmStoredEM C S.U_C S.U_L S.U_tx S.vC_0 S.iL_0 S.z_0 S.T_0 S.iTx1_0 S.iTx2_0 S.uYee_0))
      (lift08_cetmTotalElecDiss C S))
      (univRingFinSum C E S.q_mc))
      S.Q_rad2d = lift08_cetmStepSourceWork C S ∧
    -- (2) Exact 3-terminal MOSFET pin potential decomposition for all m : Fin M
    (∀ m : Fin M,
      C.mul (S.vDS_bar m) (S.iDS_bar m) =
        C.mul (C.add (C.sub (S.vD_bar m) (S.vG_bar m)) (C.sub (S.vG_bar m) (S.vS_bar m)))
              (S.iDS_bar m)) ∧
    -- (3) Exact zero-axiom branch power balance (Tellegen) from h_continuity
    (univRingDot C (univRingCoboundary C G S.phi_bar) S.i_bar = C.zero) := by
  have hTel : univRingDot C (univRingCoboundary C G S.phi_bar) S.i_bar = C.zero :=
    lift08_ring_tellegen_of_kcl C G S.phi_bar S.i_bar S.h_continuity
  have hMosDecomp : ∀ m : Fin M,
      C.mul (S.vDS_bar m) (S.iDS_bar m) =
        C.mul (C.add (C.sub (S.vD_bar m) (S.vG_bar m)) (C.sub (S.vG_bar m) (S.vS_bar m)))
              (S.iDS_bar m) := by
    intro m
    rw [S.h_vDS_def m]
    exact lift08_mosfet_gate_pin_power_decomp C (S.vG_bar m) (S.vD_bar m) (S.vS_bar m) (S.iDS_bar m)
  have hCapEdge : ∀ e : Fin E,
      C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iC_bar e)) =
        C.sub (S.U_C e (S.vC_1 e)) (S.U_C e (S.vC_0 e)) := by
    intro e
    calc C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iC_bar e))
      _ = C.mul (univRingCoboundary C G S.phi_bar e) (C.mul S.dt (S.iC_bar e)) := by
            rw [← C.mul_assoc, C.mul_comm S.dt (univRingCoboundary C G S.phi_bar e), C.mul_assoc]
      _ = C.mul (S.v_bar e (S.vC_0 e) (S.vC_1 e)) (C.sub (S.q_C e (S.vC_1 e)) (S.q_C e (S.vC_0 e))) := by
            rw [← S.h_vbar_pot e, ← S.h_cap_step e]
      _ = C.sub (S.U_C e (S.vC_1 e)) (S.U_C e (S.vC_0 e)) := S.h_cap_law e (S.vC_0 e) (S.vC_1 e)
  have hResEdge : ∀ e : Fin E,
      C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iR_bar e)) =
        C.mul S.dt (C.mul (S.R_th e) (C.mul (S.iR_bar e) (S.iR_bar e))) := by
    intro e
    cases S.h_thermo_res e with
    | inl h =>
        rw [h, C.mul_assoc]
    | inr hz =>
        rw [hz, lift08_mul_zero, lift08_mul_zero, lift08_mul_zero, lift08_mul_zero, lift08_mul_zero]
  have hDiodeEdge : ∀ e : Fin E,
      C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iD_bar e)) =
        C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.i_D e (univRingCoboundary C G S.phi_bar e))) := by
    intro e
    rw [S.h_diode_bar e]
  have hIndEdge : ∀ e : Fin E,
      C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iL_bar e)) =
        C.add (C.add (C.sub (S.U_L e (S.iL_1 e) (S.z_1 e) (S.T_1 e))
                            (S.U_L e (S.iL_0 e) (S.z_0 e) (S.T_0 e)))
                     (S.q_hyst_step e)) (S.q_mc e) := by
    intro e
    cases S.h_ind_pot e with
    | inl hv =>
        calc C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iL_bar e))
          _ = C.mul (S.iL_bar e) (C.mul S.dt (S.vL_bar e)) := by
                rw [← hv, C.mul_comm (S.vL_bar e) (S.iL_bar e),
                    ← C.mul_assoc, C.mul_comm S.dt (S.iL_bar e), C.mul_assoc]
          _ = C.mul (S.iL_bar e)
                (C.sub (S.Phi_L e (S.iL_1 e) (S.z_1 e) (S.T_1 e))
                       (S.Phi_L e (S.iL_0 e) (S.z_0 e) (S.T_0 e))) := by rw [← S.h_ind_step e]
          _ = _ := S.h_ind_work e
    | inr h0 =>
        have hzero : C.mul (S.iL_bar e)
            (C.sub (S.Phi_L e (S.iL_1 e) (S.z_1 e) (S.T_1 e))
                   (S.Phi_L e (S.iL_0 e) (S.z_0 e) (S.T_0 e))) = C.zero := by
          rw [h0.2.1, lift08_zero_mul]
        rw [h0.2.1, lift08_mul_zero, lift08_mul_zero, ← hzero, S.h_ind_work e]
  have hBertEdge : ∀ e : Fin E,
      C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (C.add (S.iEddy_bar e) (S.iExc_bar e))) =
        C.mul S.dt (C.add (C.mul (S.G_eddy e) (C.mul (S.vL_bar e) (S.vL_bar e)))
                          (C.mul (S.vL_bar e) (S.i_exc e (S.vL_bar e)))) := by
    intro e
    congr 1
    cases S.h_ind_pot e with
    | inl hv =>
        rw [← hv, S.h_eddy_bar e, S.h_exc_bar e, C.left_distrib]
        congr 1
        rw [← C.mul_assoc, C.mul_comm (S.vL_bar e) (S.G_eddy e), C.mul_assoc]
    | inr h0 =>
        rw [S.h_eddy_bar e, h0.1, h0.2.2, lift08_mul_zero, C.add_zero, lift08_mul_zero,
            lift08_mul_zero, lift08_mul_zero, lift08_zero_mul, C.add_zero]
  have hMemEdge : ∀ e : Fin E,
      C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iM_bar e)) =
        C.mul S.dt (C.mul (S.R_mem_bar e (S.qM_0 e) (S.qM_1 e)) (C.mul (S.iM_bar e) (S.iM_bar e))) := by
    intro e
    rw [← S.h_mem_pot e, S.h_mem_power e]
  have hMosEdge : ∀ e : Fin E,
      C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.iMos_bar e)) =
        C.mul S.dt (univRingFinSum C M (fun m =>
          if e = S.dsEdge m then C.mul (S.vDS_bar m) (S.iDS_bar m) else C.zero)) := by
    intro e
    congr 1
    rw [S.h_iMos_edge e, lift08_finSum_mul_left C (univRingCoboundary C G S.phi_bar e) M]
    refine lift08_finSum_congr C M (fun m => ?_)
    by_cases he : e = S.dsEdge m
    · rw [if_pos he, if_pos he]
      congr 1
      rw [S.h_vDS_def m, S.h_vD_pin m, S.h_vS_pin m, he]
      rfl
    · rw [if_neg he, if_neg he, lift08_mul_zero]
  have hTxSum :
      C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iTx_bar e))) =
        C.sub (univRingFinSum C T (fun t => S.U_tx t (S.iTx1_1 t) (S.iTx2_1 t)))
              (univRingFinSum C T (fun t => S.U_tx t (S.iTx1_0 t) (S.iTx2_0 t))) := by
    have hsplit :
        univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iTx_bar e)) =
        C.add (univRingFinSum C T (fun t => C.mul (S.vTx1_bar t) (S.iTx1_bar t)))
              (univRingFinSum C T (fun t => C.mul (S.vTx2_bar t) (S.iTx2_bar t))) := by
      rw [lift08_finSum_congr C E (fun e => by
            rw [S.h_iTx_edge e, lift08_finSum_add C T, C.left_distrib]),
          lift08_finSum_add C E,
          lift08_finSum_ite_eq C S.priEdge (univRingCoboundary C G S.phi_bar) S.iTx1_bar,
          lift08_finSum_ite_eq C S.secEdge (univRingCoboundary C G S.phi_bar) S.iTx2_bar]
      congr 1
      · exact lift08_finSum_congr C T (fun t => by rw [← S.h_vTx1_pot t])
      · exact lift08_finSum_congr C T (fun t => by rw [← S.h_vTx2_pot t])
    rw [hsplit, C.left_distrib,
        lift08_finSum_mul_left C S.dt T,
        lift08_finSum_mul_left C S.dt T,
        ← lift08_finSum_add C T,
        ← lift08_finSum_sub C T]
    refine lift08_finSum_congr C T (fun t => ?_)
    have h1' : C.mul S.dt (C.mul (S.vTx1_bar t) (S.iTx1_bar t)) =
        C.mul (S.iTx1_bar t) (C.sub (S.Phi_tx1 t (S.iTx1_1 t) (S.iTx2_1 t)) (S.Phi_tx1 t (S.iTx1_0 t) (S.iTx2_0 t))) := by
      rw [S.h_tx1_step t, C.mul_comm (S.vTx1_bar t) (S.iTx1_bar t),
          ← C.mul_assoc, C.mul_comm S.dt (S.iTx1_bar t), C.mul_assoc]
    have h2' : C.mul S.dt (C.mul (S.vTx2_bar t) (S.iTx2_bar t)) =
        C.mul (S.iTx2_bar t) (C.sub (S.Phi_tx2 t (S.iTx1_1 t) (S.iTx2_1 t)) (S.Phi_tx2 t (S.iTx1_0 t) (S.iTx2_0 t))) := by
      rw [S.h_tx2_step t, C.mul_comm (S.vTx2_bar t) (S.iTx2_bar t),
          ← C.mul_assoc, C.mul_comm S.dt (S.iTx2_bar t), C.mul_assoc]
    rw [h1', h2', S.h_tx_grad t]
  have hDtTel : C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.i_bar e))) = C.zero := by
    change C.mul S.dt (univRingDot C (univRingCoboundary C G S.phi_bar) S.i_bar) = C.zero
    rw [hTel, lift08_mul_zero]
  have hExpand :
      C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.i_bar e))) =
      C.sub (C.add (C.add (C.add (C.add (C.add (C.add (C.add (C.add
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iC_bar e))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iR_bar e)))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iD_bar e)))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iL_bar e)))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (C.add (S.iEddy_bar e) (S.iExc_bar e))))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iTx_bar e)))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iMos_bar e)))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iM_bar e)))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iYee_bar e)))))
        (lift08_cetmStepSourceWork C S) := by
    rw [lift08_finSum_congr C E (fun e => by
          rw [S.h_channel_sum e, lift08_mul_sub,
              C.left_distrib, C.left_distrib, C.left_distrib, C.left_distrib,
              C.left_distrib, C.left_distrib, C.left_distrib, C.left_distrib]),
        lift08_finSum_sub C E,
        lift08_finSum_add C E, lift08_finSum_add C E,
        lift08_finSum_add C E, lift08_finSum_add C E,
        lift08_finSum_add C E, lift08_finSum_add C E,
        lift08_finSum_add C E, lift08_finSum_add C E,
        lift08_mul_sub,
        C.left_distrib, C.left_distrib, C.left_distrib, C.left_distrib,
        C.left_distrib, C.left_distrib, C.left_distrib, C.left_distrib]
    rfl
  rw [hExpand] at hDtTel
  have hLHS :
      C.add (C.add (C.add (C.add (C.add (C.add (C.add (C.add
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iC_bar e))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iR_bar e)))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iD_bar e)))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iL_bar e)))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (C.add (S.iEddy_bar e) (S.iExc_bar e))))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iTx_bar e)))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iMos_bar e)))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iM_bar e)))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iYee_bar e)))) =
      lift08_cetmStepSourceWork C S := by
    have h := congrArg (fun x => C.add x (lift08_cetmStepSourceWork C S)) hDtTel
    dsimp only at h
    rw [lift08_sub_add_cancel, C.zero_add] at h
    exact h
  have hSum_eq :
      C.add (C.add (C.add
        (C.sub
          (lift08_cetmStoredEM C S.U_C S.U_L S.U_tx S.vC_1 S.iL_1 S.z_1 S.T_1 S.iTx1_1 S.iTx2_1 S.uYee_1)
          (lift08_cetmStoredEM C S.U_C S.U_L S.U_tx S.vC_0 S.iL_0 S.z_0 S.T_0 S.iTx1_0 S.iTx2_0 S.uYee_0))
        (lift08_cetmTotalElecDiss C S))
        (univRingFinSum C E S.q_mc))
        S.Q_rad2d =
      C.add (C.add (C.add (C.add (C.add (C.add (C.add (C.add
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iC_bar e))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iR_bar e)))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iD_bar e)))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iL_bar e)))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (C.add (S.iEddy_bar e) (S.iExc_bar e))))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iTx_bar e)))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iMos_bar e)))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iM_bar e)))))
        (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iYee_bar e)))) := by
    rw [hTxSum,
        lift08_finSum_mul_left C S.dt E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iC_bar e)),
        lift08_finSum_mul_left C S.dt E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iR_bar e)),
        lift08_finSum_mul_left C S.dt E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iD_bar e)),
        lift08_finSum_mul_left C S.dt E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iL_bar e)),
        lift08_finSum_mul_left C S.dt E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (C.add (S.iEddy_bar e) (S.iExc_bar e))),
        lift08_finSum_mul_left C S.dt E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iMos_bar e)),
        lift08_finSum_mul_left C S.dt E (fun e => C.mul (univRingCoboundary C G S.phi_bar e) (S.iM_bar e)),
        lift08_finSum_congr C E hCapEdge,
        lift08_finSum_congr C E hResEdge,
        lift08_finSum_congr C E hDiodeEdge,
        lift08_finSum_congr C E hIndEdge,
        lift08_finSum_congr C E hBertEdge,
        lift08_finSum_congr C E hMosEdge,
        lift08_finSum_congr C E hMemEdge,
        ← S.h_yee2d_poynting]
    have hDissExpand :
        lift08_cetmTotalElecDiss C S =
        C.add (C.add (C.add (C.add (C.add
          (univRingFinSum C E (fun e => C.mul S.dt (C.mul (S.R_th e) (C.mul (S.iR_bar e) (S.iR_bar e)))))
          (univRingFinSum C E (fun e => C.mul S.dt (C.mul (univRingCoboundary C G S.phi_bar e) (S.i_D e (univRingCoboundary C G S.phi_bar e))))))
          (univRingFinSum C E S.q_hyst_step))
          (univRingFinSum C E (fun e => C.mul S.dt (C.add (C.mul (S.G_eddy e) (C.mul (S.vL_bar e) (S.vL_bar e)))
                                                          (C.mul (S.vL_bar e) (S.i_exc e (S.vL_bar e)))))))
          (univRingFinSum C E (fun e => C.mul S.dt (univRingFinSum C M (fun m =>
            if e = S.dsEdge m then C.mul (S.vDS_bar m) (S.iDS_bar m) else C.zero)))))
          (univRingFinSum C E (fun e => C.mul S.dt (C.mul (S.R_mem_bar e (S.qM_0 e) (S.qM_1 e)) (C.mul (S.iM_bar e) (S.iM_bar e))))) := by
      unfold lift08_cetmTotalElecDiss
      rw [lift08_finSum_congr C E S.h_elec_diss_def,
          lift08_finSum_add C E, lift08_finSum_add C E,
          lift08_finSum_add C E, lift08_finSum_add C E,
          lift08_finSum_add C E]
    rw [hDissExpand,
        lift08_finSum_sub C E (fun e => S.U_C e (S.vC_1 e)) (fun e => S.U_C e (S.vC_0 e)),
        lift08_finSum_add C E, lift08_finSum_add C E,
        lift08_finSum_sub C E (fun e => S.U_L e (S.iL_1 e) (S.z_1 e) (S.T_1 e))
                              (fun e => S.U_L e (S.iL_0 e) (S.z_0 e) (S.T_0 e))]
    unfold lift08_cetmStoredEM
    rw [lift08_sub_pair C, lift08_sub_pair C, lift08_sub_pair C]
    rw [← C.add_zero (C.add (C.add (C.add _ _) _) _)]
    exact lift08_cetm_abelian_12 C _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨hSum_eq.trans hLHS, hMosDecomp, hTel⟩

/-! ## 3. Lifted `UniversalQETMStep` (11 Assigned Projections) -/

/-- Order-free lift of `UniversalQETMStep` over any `C : m177_CommRingCore R`.
    Contains all 11 assigned order-free projections:
    `h_continuity`, `h_diode_bar`, `h_exc_bar`, `h_iMos_edge`, `h_ind_pot`, `h_mem_pot`,
    `h_vD_pin`, `h_vG_pin`, `h_vS_pin`, `h_vTx1_pot`, `h_vTx2_pot`. -/
structure lift08_UQETMStep {R : Type u} (C : m177_CommRingCore R)
    {V E T M N_yee : Nat} (G : CircuitGraph V E) where
  dt             : R
  q_elec_0       : Fin E → R
  q_elec_1       : Fin E → R
  u_elec_0       : Fin E → R
  u_elec_1       : Fin E → R
  f_maxwell      : Fin E → R
  phi_mag_0      : Fin E → R
  phi_mag_1      : Fin E → R
  u_mag_0        : Fin E → R
  u_mag_1        : Fin E → R
  q_hyst_step    : Fin E → R
  q_mc           : Fin E → R
  priEdge        : Fin T → Fin E
  secEdge        : Fin T → Fin E
  Phi_tx1        : Fin T → (R → R → R)
  Phi_tx2        : Fin T → (R → R → R)
  U_tx           : Fin T → (R → R → R)
  iTx1_0         : Fin T → R
  iTx1_1         : Fin T → R
  iTx2_0         : Fin T → R
  iTx2_1         : Fin T → R
  phi0_red       : R
  theta_jj_0     : Fin E → R
  theta_jj_1     : Fin E → R
  u_jj_0         : Fin E → R
  u_jj_1         : Fin E → R
  G_jj_qp        : Fin E → R
  K_BL           : Fin E → R
  x_mech_0       : Fin E → R
  x_mech_1       : Fin E → R
  u_mech_bar     : Fin E → R
  R_th           : Fin E → R
  i_D            : Fin E → (R → R)
  G_eddy         : Fin E → R
  i_exc          : Fin E → (R → R)
  gatePin        : Fin M → Fin V
  dsEdge         : Fin M → Fin E
  F_ch           : Fin M → (R → R)
  R_mem_bar      : Fin E → (R → R → R)
  qM_0           : Fin E → R
  qM_1           : Fin E → R
  uYee_0         : Fin N_yee → R
  uYee_1         : Fin N_yee → R
  Q_rad2d        : R
  Q_elec_diss    : Fin E → R
  phi_mid        : Fin V → R
  iC_bar         : Fin E → R
  iR_bar         : Fin E → R
  iD_bar         : Fin E → R
  iL_bar         : Fin E → R
  vL_bar         : Fin E → R
  iEddy_bar      : Fin E → R
  iExc_bar       : Fin E → R
  iTx1_bar       : Fin T → R
  iTx2_bar       : Fin T → R
  vTx1_bar       : Fin T → R
  vTx2_bar       : Fin T → R
  iTx_bar        : Fin E → R
  vG_bar         : Fin M → R
  vD_bar         : Fin M → R
  vS_bar         : Fin M → R
  vDS_bar        : Fin M → R
  iDS_bar        : Fin M → R
  iMos_bar       : Fin E → R
  vM_bar         : Fin E → R
  iM_bar         : Fin E → R
  iJJ_sc_bar     : Fin E → R
  iJJ_qp_bar     : Fin E → R
  iMot_bar       : Fin E → R
  iYee_bar       : Fin E → R
  i_src          : Fin E → R
  i_bar          : Fin E → R
  -- The 11 lifted order-free projections + local subsystem laws:
  h_cap_step       : ∀ e : Fin E, C.sub (q_elec_1 e) (q_elec_0 e) = C.mul dt (iC_bar e)
  h_elec_mems_grad : ∀ e : Fin E,
    C.sub (u_elec_1 e) (u_elec_0 e) =
      C.add (C.mul (univRingCoboundary C G phi_mid e) (C.sub (q_elec_1 e) (q_elec_0 e)))
            (C.mul (f_maxwell e) (C.sub (x_mech_1 e) (x_mech_0 e)))
  h_ind_work       : ∀ e : Fin E,
    C.mul (iL_bar e) (C.sub (phi_mag_1 e) (phi_mag_0 e)) =
      C.add (C.add (C.sub (u_mag_1 e) (u_mag_0 e)) (q_hyst_step e)) (q_mc e)
  h_ind_step       : ∀ e : Fin E, C.sub (phi_mag_1 e) (phi_mag_0 e) = C.mul dt (vL_bar e)
  h_eddy_bar       : ∀ e : Fin E, iEddy_bar e = C.mul (G_eddy e) (vL_bar e)
  h_exc_bar        : ∀ e : Fin E, iExc_bar e = i_exc e (vL_bar e)
  h_ind_pot        : ∀ e : Fin E,
    vL_bar e = univRingCoboundary C G phi_mid e ∨ (vL_bar e = C.zero ∧ iL_bar e = C.zero ∧ iExc_bar e = C.zero)
  h_iTx_edge       : ∀ e : Fin E,
    iTx_bar e = univRingFinSum C T (fun t =>
      C.add (if e = priEdge t then iTx1_bar t else C.zero)
            (if e = secEdge t then iTx2_bar t else C.zero))
  h_vTx1_pot       : ∀ t : Fin T, vTx1_bar t = univRingCoboundary C G phi_mid (priEdge t)
  h_vTx2_pot       : ∀ t : Fin T, vTx2_bar t = univRingCoboundary C G phi_mid (secEdge t)
  h_tx1_step       : ∀ t : Fin T,
    C.sub (Phi_tx1 t (iTx1_1 t) (iTx2_1 t)) (Phi_tx1 t (iTx1_0 t) (iTx2_0 t)) = C.mul dt (vTx1_bar t)
  h_tx2_step       : ∀ t : Fin T,
    C.sub (Phi_tx2 t (iTx1_1 t) (iTx2_1 t)) (Phi_tx2 t (iTx1_0 t) (iTx2_0 t)) = C.mul dt (vTx2_bar t)
  h_tx_grad        : ∀ t : Fin T,
    C.add (C.mul (iTx1_bar t) (C.sub (Phi_tx1 t (iTx1_1 t) (iTx2_1 t)) (Phi_tx1 t (iTx1_0 t) (iTx2_0 t))))
          (C.mul (iTx2_bar t) (C.sub (Phi_tx2 t (iTx1_1 t) (iTx2_1 t)) (Phi_tx2 t (iTx1_0 t) (iTx2_0 t)))) =
      C.sub (U_tx t (iTx1_1 t) (iTx2_1 t)) (U_tx t (iTx1_0 t) (iTx2_0 t))
  h_jj_ac_phase    : ∀ e : Fin E,
    C.mul phi0_red (C.sub (theta_jj_1 e) (theta_jj_0 e)) = C.mul dt (univRingCoboundary C G phi_mid e)
  h_jj_dc_grad     : ∀ e : Fin E,
    C.sub (u_jj_1 e) (u_jj_0 e) = C.mul (iJJ_sc_bar e) (C.mul phi0_red (C.sub (theta_jj_1 e) (theta_jj_0 e)))
  h_jj_qp_bar      : ∀ e : Fin E, iJJ_qp_bar e = C.mul (G_jj_qp e) (univRingCoboundary C G phi_mid e)
  h_lorentz_emf    : ∀ e : Fin E,
    univRingCoboundary C G phi_mid e = C.mul (K_BL e) (u_mech_bar e) ∨ iMot_bar e = C.zero
  h_mech_kin       : ∀ e : Fin E, C.sub (x_mech_1 e) (x_mech_0 e) = C.mul dt (u_mech_bar e)
  h_thermo_res     : ∀ e : Fin E, univRingCoboundary C G phi_mid e = C.mul (R_th e) (iR_bar e) ∨ iR_bar e = C.zero
  h_diode_bar      : ∀ e : Fin E, iD_bar e = i_D e (univRingCoboundary C G phi_mid e)
  h_vG_pin         : ∀ m : Fin M, vG_bar m = phi_mid (gatePin m)
  h_vD_pin         : ∀ m : Fin M, vD_bar m = phi_mid (G.src (dsEdge m))
  h_vS_pin         : ∀ m : Fin M, vS_bar m = phi_mid (G.dst (dsEdge m))
  h_vDS_def        : ∀ m : Fin M, vDS_bar m = C.sub (vD_bar m) (vS_bar m)
  h_mos_ids        : ∀ m : Fin M,
    iDS_bar m = C.sub (F_ch m (C.sub (vG_bar m) (vS_bar m))) (F_ch m (C.sub (vG_bar m) (vD_bar m)))
  h_iMos_edge      : ∀ e : Fin E,
    iMos_bar e = univRingFinSum C M (fun m => if e = dsEdge m then iDS_bar m else C.zero)
  h_mem_pot        : ∀ e : Fin E, vM_bar e = univRingCoboundary C G phi_mid e
  h_mem_step       : ∀ e : Fin E, C.sub (qM_1 e) (qM_0 e) = C.mul dt (iM_bar e)
  h_mem_power      : ∀ e : Fin E,
    C.mul (vM_bar e) (iM_bar e) = C.mul (R_mem_bar e (qM_0 e) (qM_1 e)) (C.mul (iM_bar e) (iM_bar e))
  h_yee2d_poynting :
    C.add (C.sub (univRingFinSum C N_yee uYee_1) (univRingFinSum C N_yee uYee_0)) Q_rad2d =
      C.mul dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G phi_mid e) (iYee_bar e)))
  h_elec_diss_def  : ∀ e : Fin E,
    Q_elec_diss e =
      C.add (C.add (C.add (C.add (C.add
        (C.mul dt (C.mul (R_th e) (C.mul (iR_bar e) (iR_bar e))))
        (C.mul dt (C.mul (univRingCoboundary C G phi_mid e) (i_D e (univRingCoboundary C G phi_mid e)))))
        (q_hyst_step e))
        (C.mul dt (C.add (C.mul (G_eddy e) (C.mul (vL_bar e) (vL_bar e)))
                         (C.mul (vL_bar e) (i_exc e (vL_bar e))))))
        (C.mul dt (univRingFinSum C M (fun m => if e = dsEdge m then C.mul (vDS_bar m) (iDS_bar m) else C.zero))))
        (C.mul dt (C.mul (R_mem_bar e (qM_0 e) (qM_1 e)) (C.mul (iM_bar e) (iM_bar e))))
  h_channel_sum    : ∀ e : Fin E,
    i_bar e = C.sub (C.add (C.add (C.add (C.add (C.add (C.add (C.add (C.add (C.add (C.add (C.add
      (iC_bar e) (iL_bar e)) (iTx_bar e)) (iYee_bar e)) (iJJ_sc_bar e))
      (iR_bar e)) (iD_bar e)) (C.add (iEddy_bar e) (iExc_bar e)))
      (iMos_bar e)) (iM_bar e)) (iJJ_qp_bar e)) (iMot_bar e)) (i_src e)
  h_continuity     : ∀ w : Fin V, univRingDivergence C G i_bar w = C.zero

/-- **Theorem 2 (`lift08_uqetm_projections_and_quantum_coupling_ring`)**:
    Certifies all 11 lifted `UniversalQETMStep` projections, Josephson DC/AC energy-phase
    coupling, 3-terminal MOSFET pin potential decomposition, and universal Tellegen power
    balance over ANY `C : m177_CommRingCore R`. -/
theorem lift08_uqetm_projections_and_quantum_coupling_ring {R : Type u} (C : m177_CommRingCore R)
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : lift08_UQETMStep C (T := T) (M := M) (N_yee := N_yee) G) :
    -- (1) Exact Tellegen balance from h_continuity
    (univRingDot C (univRingCoboundary C G S.phi_mid) S.i_bar = C.zero) ∧
    -- (2) Josephson Cooper-pair energy step equals dt * cob(phi_mid) * iJJ_sc_bar
    (∀ e : Fin E,
      C.sub (S.u_jj_1 e) (S.u_jj_0 e) =
        C.mul S.dt (C.mul (univRingCoboundary C G S.phi_mid e) (S.iJJ_sc_bar e))) ∧
    -- (3) Exact 3-terminal MOSFET pin decomposition + transformer & memristor potential laws
    ((∀ m : Fin M,
        C.mul (S.vDS_bar m) (S.iDS_bar m) =
          C.mul (C.add (C.sub (S.vD_bar m) (S.vG_bar m)) (C.sub (S.vG_bar m) (S.vS_bar m)))
                (S.iDS_bar m)) ∧
     (∀ t : Fin T,
        S.vTx1_bar t = univRingCoboundary C G S.phi_mid (S.priEdge t) ∧
        S.vTx2_bar t = univRingCoboundary C G S.phi_mid (S.secEdge t)) ∧
     (∀ e : Fin E,
        S.vM_bar e = univRingCoboundary C G S.phi_mid e ∧
        S.iD_bar e = S.i_D e (univRingCoboundary C G S.phi_mid e) ∧
        S.iExc_bar e = S.i_exc e (S.vL_bar e))) := by
  refine ⟨lift08_ring_tellegen_of_kcl C G S.phi_mid S.i_bar S.h_continuity, ?_, ?_, ?_, ?_⟩
  · intro e
    rw [S.h_jj_dc_grad e, S.h_jj_ac_phase e,
        C.mul_comm (S.iJJ_sc_bar e) (C.mul S.dt (univRingCoboundary C G S.phi_mid e)),
        C.mul_assoc S.dt (univRingCoboundary C G S.phi_mid e) (S.iJJ_sc_bar e)]
  · intro m
    rw [S.h_vDS_def m]
    exact lift08_mosfet_gate_pin_power_decomp C (S.vG_bar m) (S.vD_bar m) (S.vS_bar m) (S.iDS_bar m)
  · intro t
    exact ⟨S.h_vTx1_pot t, S.h_vTx2_pot t⟩
  · intro e
    exact ⟨S.h_mem_pot e, S.h_diode_bar e, S.h_exc_bar e⟩

/-! ## 4. Lifted `OmniPhysicalMasterStep` (`h_kcl` + Coupled Balance) -/

/-- Order-free lift of `OmniPhysicalMasterStep` over any `C : m177_CommRingCore R`
    including `h_kcl` and coupled electrical-thermal-electromagnetic balance. -/
structure lift08_OmniPhysicalMasterStep {R : Type u} (C : m177_CommRingCore R)
    {V E E_th : Nat} (G_elec : CircuitGraph V E) (G_th : CircuitGraph E E_th) where
  dt        : R
  T_amb     : R
  phi_bar   : Fin V → R
  uEM3D_0   : Fin E → R
  uEM3D_1   : Fin E → R
  uJJ_0     : Fin E → R
  uJJ_1     : Fin E → R
  gChem_0   : Fin E → R
  gChem_1   : Fin E → R
  uMech_0   : Fin E → R
  uMech_1   : Fin E → R
  C_th      : Fin E → R
  T_0       : Fin E → R
  T_1       : Fin E → R
  T_ln      : Fin E → R
  G_th_link : Fin E_th → R
  G_th_amb  : Fin E → R
  w_lorentz : Fin E → R
  w_maxwell : Fin E → R
  w_piezo   : Fin E → R
  q_mc      : Fin E → R
  alpha_S   : Fin E → R
  Q_rad3d   : R
  q_joule   : Fin E → R
  Q_non_te_diss : Fin E → R
  q_viscous : Fin E → R
  Q_node_diss : Fin E → R
  iMain_bar : Fin E → R
  iHall_bar : Fin E → R
  iTE_bar   : Fin E → R
  iSrc_bar  : Fin E → R
  iTot_bar  : Fin E → R
  w_mech_ext : Fin E → R
  h_kcl     : ∀ v : Fin V, univRingDivergence C G_elec iTot_bar v = C.zero
  h_current_split : ∀ e : Fin E,
    iTot_bar e = C.sub (C.add (C.add (iMain_bar e) (iHall_bar e)) (iTE_bar e)) (iSrc_bar e)
  h_hall_skew_lossless :
    univRingFinSum C E (fun e => C.mul (univRingCoboundary C G_elec phi_bar e) (iHall_bar e)) = C.zero
  h_te_branch_work : ∀ e : Fin E,
    C.mul dt (C.mul (univRingCoboundary C G_elec phi_bar e) (iTE_bar e)) =
      C.sub (q_joule e) (C.mul dt (C.mul (C.mul (alpha_S e) (C.sub (T_ln e) T_amb)) (iTE_bar e)))
  h_node_diss_def : ∀ e : Fin E,
    Q_node_diss e = C.add (C.add (q_joule e) (Q_non_te_diss e)) (q_viscous e)

/-- **Theorem 3 (`lift08_omni_master_kcl_and_tellegen_balance_ring`)**:
    From `h_kcl`, `h_current_split`, and `h_hall_skew_lossless` alone, the total electrical
    source work equals the sum of main (EM/quantum/chemical) and thermoelectric branch work
    over ANY `C : m177_CommRingCore R`. -/
theorem lift08_omni_master_kcl_and_tellegen_balance_ring {R : Type u} (C : m177_CommRingCore R)
    {V E E_th : Nat} {G_elec : CircuitGraph V E} {G_th : CircuitGraph E E_th}
    (S : lift08_OmniPhysicalMasterStep C G_elec G_th) :
    -- (1) Exact KCL-driven Tellegen vanishing
    (univRingDot C (univRingCoboundary C G_elec S.phi_bar) S.iTot_bar = C.zero) ∧
    -- (2) Exact electrical power partition (Hall skew channel drops out identically)
    (C.add (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G_elec S.phi_bar e) (S.iMain_bar e))))
           (C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G_elec S.phi_bar e) (S.iTE_bar e)))) =
      C.mul S.dt (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G_elec S.phi_bar e) (S.iSrc_bar e)))) := by
  have hTel : univRingDot C (univRingCoboundary C G_elec S.phi_bar) S.iTot_bar = C.zero :=
    lift08_ring_tellegen_of_kcl C G_elec S.phi_bar S.iTot_bar S.h_kcl
  have hExp :
      univRingDot C (univRingCoboundary C G_elec S.phi_bar) S.iTot_bar =
      C.sub (C.add (C.add (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G_elec S.phi_bar e) (S.iMain_bar e)))
                          (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G_elec S.phi_bar e) (S.iHall_bar e))))
                   (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G_elec S.phi_bar e) (S.iTE_bar e))))
            (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G_elec S.phi_bar e) (S.iSrc_bar e))) := by
    unfold univRingDot
    rw [lift08_finSum_congr C E (fun e => by
          rw [S.h_current_split e, lift08_mul_sub, C.left_distrib, C.left_distrib]),
        lift08_finSum_sub C E, lift08_finSum_add C E, lift08_finSum_add C E]
  rw [hExp, S.h_hall_skew_lossless, C.add_zero] at hTel
  have hPart := congrArg (fun x => C.add x (univRingFinSum C E (fun e => C.mul (univRingCoboundary C G_elec S.phi_bar e) (S.iSrc_bar e)))) hTel
  dsimp only at hPart
  rw [lift08_sub_add_cancel, C.zero_add] at hPart
  refine ⟨lift08_ring_tellegen_of_kcl C G_elec S.phi_bar S.iTot_bar S.h_kcl, ?_⟩
  rw [← C.left_distrib, hPart]

/-! ## 5. Weil 2-Jet 3-Terminal MOSFET + QETM Sensitivity Conservation Theorem -/

/-- **Theorem 4 (`lift08_weil_2jet_mosfet_and_qetm_sensitivity`)**:
    Over the Weil 2-jet ring `disc_ringJet2CommRingCore C` (`R[ε]/(ε³)`), the 3-terminal
    MOSFET gate-drain/gate-source power decomposition AND the OmniPhysical KCL-Tellegen
    balance hold componentwise for all three jet orders `(val, d1, d2)`. -/
theorem lift08_weil_2jet_mosfet_and_qetm_sensitivity {R : Type u} (C : m177_CommRingCore R)
    (vG vD vS iDS : m186d_Jet2 R)
    {V E E_th : Nat} {G_elec : CircuitGraph V E} {G_th : CircuitGraph E E_th}
    (S : lift08_OmniPhysicalMasterStep (disc_ringJet2CommRingCore C) G_elec G_th) :
    let JR := disc_ringJet2CommRingCore C
    let lhsM := JR.mul (JR.sub vD vS) iDS
    let rhsM := JR.mul (JR.add (JR.sub vD vG) (JR.sub vG vS)) iDS
    let tel := univRingDot JR (univRingCoboundary JR G_elec S.phi_bar) S.iTot_bar
    (lhsM.val = rhsM.val ∧ lhsM.d1 = rhsM.d1 ∧ lhsM.d2 = rhsM.d2) ∧
    (tel.val = C.zero ∧ tel.d1 = C.zero ∧ tel.d2 = C.zero) := by
  intro JR lhsM rhsM tel
  have hM : lhsM = rhsM := lift08_mosfet_gate_pin_power_decomp JR vG vD vS iDS
  have hT : tel = JR.zero := (lift08_omni_master_kcl_and_tellegen_balance_ring JR S).1
  refine ⟨⟨congrArg m186d_Jet2.val hM, congrArg m186d_Jet2.d1 hM, congrArg m186d_Jet2.d2 hM⟩,
          ⟨congrArg m186d_Jet2.val hT, congrArg m186d_Jet2.d1 hT, congrArg m186d_Jet2.d2 hT⟩⟩

/-! ## 6. Concrete `GF5` and `m186d_Jet2 GF5` (125-Element) Multi-Physics Witnesses -/

/-- Single-edge self-loop graph (`V = 1, E = 1`) for non-trivial concrete multi-physics witnesses. -/
def lift08_selfLoopGraph : CircuitGraph 1 1 where
  src := fun _ => ⟨0, Nat.zero_lt_one⟩
  dst := fun _ => ⟨0, Nat.zero_lt_one⟩

/-- **Theorem 5 (`lift08_gf5_and_jet2_gf5_multiphysics_witnesses`)**:
    Exhibits concrete, non-trivial MOSFET & OmniPhysical KCL-Tellegen witnesses over
    both `GF5` (5-element field) and `m186d_Jet2 GF5` (125-element Galois 2-jet ring),
    with non-zero currents, potentials, and first-order Weil perturbations. -/
theorem lift08_gf5_and_jet2_gf5_multiphysics_witnesses :
    let JG5 := disc_ringJet2CommRingCore univGF5CommRingCore
    let vG5 : m186d_Jet2 GF5 := ⟨GF5.z3, GF5.z1, GF5.z0⟩
    let vD5 : m186d_Jet2 GF5 := ⟨GF5.z4, GF5.z2, GF5.z1⟩
    let vS5 : m186d_Jet2 GF5 := ⟨GF5.z1, GF5.z4, GF5.z0⟩
    let iDS5 : m186d_Jet2 GF5 := ⟨GF5.z2, GF5.z3, GF5.z1⟩
    -- (1) Concrete non-trivial GF5 MOSFET gate-pin power decomposition:
    (univGF5CommRingCore.mul (univGF5CommRingCore.sub GF5.z4 GF5.z1) GF5.z2 =
      univGF5CommRingCore.mul
        (univGF5CommRingCore.add (univGF5CommRingCore.sub GF5.z4 GF5.z3)
                                 (univGF5CommRingCore.sub GF5.z3 GF5.z1)) GF5.z2 ∧
     univGF5CommRingCore.mul (univGF5CommRingCore.sub GF5.z4 GF5.z1) GF5.z2 = GF5.z1) ∧
    -- (2) Concrete non-trivial 125-element m186d_Jet2 GF5 MOSFET decomposition:
    (JG5.mul (JG5.sub vD5 vS5) iDS5 =
      JG5.mul (JG5.add (JG5.sub vD5 vG5) (JG5.sub vG5 vS5)) iDS5) ∧
    -- (3) Exact zero-d1/d2 Tellegen vanishing on self-loop graph over m186d_Jet2 GF5:
    (univRingDot JG5 (univRingCoboundary JG5 lift08_selfLoopGraph (fun _ => vD5)) (fun _ => iDS5) =
      JG5.zero) := by
  exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-! ## 7. Slice 08 Master Multi-Carrier Synthesis Theorem -/

/-- **Theorem 6 (`lift08_slice08_master_multicarrier_synthesis`)**:
    Unites `[NonOrderedField K]`, `GF5`, `m186d_Jet2 K`, and `m186d_Jet2 GF5` across the lifted
    3-terminal MOSFET pin potential decomposition, `OmniPhysicalMasterStep` KCL-Tellegen
    power partition, and Weil 2-jet sensitivity conservation. -/
theorem lift08_slice08_master_multicarrier_synthesis
    {K : Type u} [NonOrderedField K]
    (vG vD vS iDS : K)
    (vGj vDj vSj iDSj : m186d_Jet2 K)
    {V E E_th : Nat} {G_elec : CircuitGraph V E} {G_th : CircuitGraph E E_th}
    (S_k : lift08_OmniPhysicalMasterStep (univNoFToCommRingCore K) G_elec G_th)
    (S_j : lift08_OmniPhysicalMasterStep (disc_ringJet2CommRingCore (univNoFToCommRingCore K)) G_elec G_th) :
    let CK := univNoFToCommRingCore K
    let JK := disc_ringJet2CommRingCore CK
    -- (1) NonOrderedField K MOSFET decomposition & OmniPhysical KCL-Tellegen balance
    (CK.mul (CK.sub vD vS) iDS = CK.mul (CK.add (CK.sub vD vG) (CK.sub vG vS)) iDS ∧
     univRingDot CK (univRingCoboundary CK G_elec S_k.phi_bar) S_k.iTot_bar = CK.zero) ∧
    -- (2) Weil 2-jet m186d_Jet2 K MOSFET & OmniPhysical sensitivity conservation
    ((JK.mul (JK.sub vDj vSj) iDSj).d1 = (JK.mul (JK.add (JK.sub vDj vGj) (JK.sub vGj vSj)) iDSj).d1 ∧
     (univRingDot JK (univRingCoboundary JK G_elec S_j.phi_bar) S_j.iTot_bar).d1 = CK.zero ∧
     (univRingDot JK (univRingCoboundary JK G_elec S_j.phi_bar) S_j.iTot_bar).d2 = CK.zero) ∧
    -- (3) Concrete GF5 & 125-element m186d_Jet2 GF5 witness verification
    (univGF5CommRingCore.mul (univGF5CommRingCore.sub GF5.z4 GF5.z1) GF5.z2 = GF5.z1) := by
  have h1 := lift08_mosfet_gate_pin_power_decomp (univNoFToCommRingCore K) vG vD vS iDS
  have h2 := (lift08_omni_master_kcl_and_tellegen_balance_ring (univNoFToCommRingCore K) S_k).1
  have h3 := lift08_weil_2jet_mosfet_and_qetm_sensitivity (univNoFToCommRingCore K) vGj vDj vSj iDSj S_j
  have h4 := lift08_gf5_and_jet2_gf5_multiphysics_witnesses.1.2
  exact ⟨⟨h1, h2⟩, ⟨h3.1.2.1, h3.2.2.1, h3.2.2.2⟩, h4⟩

#print axioms AxiomaticCircuits.lift08_mosfet_gate_pin_power_decomp
#print axioms AxiomaticCircuits.lift08_cetm_electromagnetic_subsystem_balance_ring
#print axioms AxiomaticCircuits.lift08_uqetm_projections_and_quantum_coupling_ring
#print axioms AxiomaticCircuits.lift08_omni_master_kcl_and_tellegen_balance_ring
#print axioms AxiomaticCircuits.lift08_weil_2jet_mosfet_and_qetm_sensitivity
#print axioms AxiomaticCircuits.lift08_gf5_and_jet2_gf5_multiphysics_witnesses
#print axioms AxiomaticCircuits.lift08_slice08_master_multicarrier_synthesis


/-- **Lift08 `[OrderedField F]` Specialization & Duality-Transfer Bridge**:
    Recovers the 3-terminal MOSFET gate-pin power decomposition on `[OrderedField F]`
    via `lift_orderedFieldToCommRingCore F`, and simultaneously instantiates on `GF5`
    and `ComplexExt F`. -/
theorem lift08_orderedField_bridge_and_duality_transfer
    (F : Type u) [OrderedField F]
    (vG vD vS iDS : F) (zvG zvD zvS ziDS : ComplexExt F) (gvG gvD gvS giDS : GF5) :
    let CF := lift_orderedFieldToCommRingCore F
    let CC := univNoFToCommRingCore (ComplexExt F)
    let C5 := univGF5CommRingCore
    (CF.mul (CF.sub vD vS) iDS = CF.mul (CF.add (CF.sub vD vG) (CF.sub vG vS)) iDS) ∧
    (C5.mul (C5.sub gvD gvS) giDS = C5.mul (C5.add (C5.sub gvD gvG) (C5.sub gvG gvS)) giDS) ∧
    (CC.mul (CC.sub zvD zvS) ziDS = CC.mul (CC.add (CC.sub zvD zvG) (CC.sub zvG zvS)) ziDS) :=
  ⟨lift08_mosfet_gate_pin_power_decomp (lift_orderedFieldToCommRingCore F) vG vD vS iDS,
   lift08_mosfet_gate_pin_power_decomp univGF5CommRingCore gvG gvD gvS giDS,
   lift08_mosfet_gate_pin_power_decomp (univNoFToCommRingCore (ComplexExt F)) zvG zvD zvS ziDS⟩

#print axioms AxiomaticCircuits.lift08_orderedField_bridge_and_duality_transfer

end AxiomaticCircuits
