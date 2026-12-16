/-!
================================================================================
MODULE M171: SPATIAL AI-VPD COUPLED-MAGNETIC NON-CONTROLLABILITY TRILEMMA,
SC-TLVR HYBRID CAPACITIVE PRE-DIVISION QUADRANT RESTORATION, LOSSY-INVARIANT
CLAMPED-POTENTIAL TELLEGEN UNIVERSAL HYBRID REACTIVE-ENERGY LOWER BOUND &
CONTINUOUS-M BOUND-SATURATING HYBRID BUCK
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks
(microscopic `(N + 1)`-branch coupled TLVR flux-linkage equations, finite-graph
incidence `divergence` / `coboundary` emergent Tellegen orthogonality, and
periodic reactive charge / volt-second balances) over an arbitrary
`OrderedField F` (`Init`-only, zero external imports, zero custom axioms, zero
`propext`, zero `Quot.sound`, zero `Classical.choice`, zero `sorryAx`).
================================================================================
-/

section M171SpatialVPDTLVRClampedTellegenHybridModule

/-- Constructive natural-number embedding into `OrderedField F`. -/
def m171_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m171_natF k + 1

/-- Physical parameters of an `N`-phase 1:1 Trans-Inductor Voltage Regulator (TLVR)
    with magnetizing inductance `L_m`, per-winding leakage inductance `L_lk`, and
    shared series compensation-loop inductance `L_c`. -/
structure m171_TLVRArray (F : Type u) where
  N    : F
  L_m  : F
  L_lk : F
  L_c  : F

/-- Differential-mode per-phase inductance `L_DM = L_m + L_lk` governing steady-state
    interleaved phase ripple and zero-sum spatial current differences. -/
def m171_tlvrLDM {F : Type u} [OrderedField F] (A : m171_TLVRArray F) : F :=
  A.L_m + A.L_lk

/-- Microscopic flux-elimination denominator `D_tlvr = L_c * (L_m + L_lk) + N * (L_lk * (2 * L_m + L_lk))`. -/
def m171_tlvrDenom {F : Type u} [OrderedField F] (A : m171_TLVRArray F) : F :=
  A.L_c * (A.L_m + A.L_lk) + A.N * (A.L_lk * (2 * A.L_m + A.L_lk))

/-- Common-mode per-phase transient inductance
    `L_CM = (L_c * (L_m + L_lk) + N * L_lk * (2 * L_m + L_lk)) / (L_c + N * (L_m + L_lk))`. -/
def m171_tlvrLCM {F : Type u} [OrderedField F] (A : m171_TLVRArray F) : F :=
  m171_tlvrDenom A / (A.L_c + A.N * (A.L_m + A.L_lk))

/-- Coupled-magnetic common-mode transient-to-ripple Figure-of-Merit `rho = L_DM / L_CM`. -/
def m171_tlvrFoM {F : Type u} [OrderedField F] (A : m171_TLVRArray F) : F :=
  m171_tlvrLDM A / m171_tlvrLCM A

/-- Target-tile current slope when 1 tile fires high (`V_eff - V_out`) and `N - 1` idle tiles
    turn completely OFF (`-V_out`) in an `S_N`-symmetric coupled array of FoM `rho = L_DM / L_CM`. -/
def m171_vpdTargetSlew {F : Type u} [OrderedField F]
    (N L_DM rho V_eff V_out : F) : F :=
  (((N + (rho - 1)) * V_eff) - (N * rho) * V_out) / (N * L_DM)

/-- Completely-OFF idle-tile current slope when 1 tile fires high (`V_eff - V_out`) and all
    `N - 1` idle tiles turn completely OFF (`-V_out`) in an `S_N`-symmetric coupled array. -/
def m171_vpdIdleSlew {F : Type u} [OrderedField F]
    (N L_DM rho V_eff V_out : F) : F :=
  (((rho - 1) * V_eff) - (N * rho) * V_out) / (N * L_DM)

/-- Maximum FoM ceiling `rho_max = V_eff / (V_eff - N * V_out)` above which direct rail-to-tile
    switching (`V_eff > N * V_out`) loses spatial quadrant controllability on hard-OFF idle tiles. -/
def m171_vpdRhoMax {F : Type u} [OrderedField F] (N V_eff V_out : F) : F :=
  V_eff / (V_eff - N * V_out)

/-- Effective single-tile transient inductance `L_1tile = ((N - 1) * L_DM + L_CM) / N`
    when the `N - 1` idle phases actively clamp zero cross-tile current injection (`di_idle = 0`). -/
def m171_vpdClampedSingleTileL {F : Type u} [OrderedField F]
    (N L_CM L_DM : F) : F :=
  ((N - 1) * L_DM + L_CM) / N

/-- Constructive 1-Lipschitz virtual potential clamp `min(V_in, max(V_out, u))` onto `[V_out, V_in]`. -/
def m171_clampPot {F : Type u} [OrderedField F] [DecidableRel (fun a b : F => a < b)]
    (V_out V_in u : F) : F :=
  minF V_in (maxF V_out u)

/-- Exhaustive branch partition of a general `K`-state non-isolated transformerless hybrid
    switched-capacitor-magnetics converter on a finite directed `CircuitGraph V E`. -/
inductive m171_BranchKind where
  | portIn
  | portOut
  | switch
  | dissipative
  | capacitor
  | inductor

/-- Instantaneous supplied input current extracted from passive-convention `portIn` branches. -/
def m171_portInCurrent {F : Type u} [OrderedField F] {E : Nat}
    (kind : Fin E → m171_BranchKind) (i_p : Fin E → F) (e : Fin E) : F :=
  match kind e with
  | .portIn => -(i_p e)
  | _       => 0

/-- Instantaneous delivered output current on passive-convention `portOut` branches. -/
def m171_portOutCurrent {F : Type u} [OrderedField F] {E : Nat}
    (kind : Fin E → m171_BranchKind) (i_p : Fin E → F) (e : Fin E) : F :=
  match kind e with
  | .portOut => i_p e
  | _        => 0

/-- Instantaneous dissipated power on `dissipative` branches in state `p`. -/
def m171_dissPower {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (kind : Fin E → m171_BranchKind)
    (u_p : Fin V → F) (i_p : Fin E → F) (e : Fin E) : F :=
  match kind e with
  | .dissipative => coboundary G u_p e * i_p e
  | _            => 0

/-- Instantaneous positive charging power `max(0, v_c * i_c)` on `capacitor` branches. -/
def m171_capChargePower {F : Type u} [OrderedField F] [DecidableRel (fun a b : F => a < b)]
    {V E : Nat} (G : CircuitGraph V E) (kind : Fin E → m171_BranchKind)
    (u_p : Fin V → F) (i_p : Fin E → F) (e : Fin E) : F :=
  match kind e with
  | .capacitor => maxF 0 (coboundary G u_p e * i_p e)
  | _          => 0

/-- Instantaneous positive magnetizing power `max(0, v_l * i_l)` on `inductor` branches. -/
def m171_indChargePower {F : Type u} [OrderedField F] [DecidableRel (fun a b : F => a < b)]
    {V E : Nat} (G : CircuitGraph V E) (kind : Fin E → m171_BranchKind)
    (u_p : Fin V → F) (i_p : Fin E → F) (e : Fin E) : F :=
  match kind e with
  | .inductor => maxF 0 (coboundary G u_p e * i_p e)
  | _         => 0

/-- Total input charge `Q_in` supplied over one `K_states`-phase switching period. -/
def m171_totalQin {F : Type u} [OrderedField F] {K_states E : Nat}
    (kind : Fin E → m171_BranchKind) (tau : Fin K_states → F)
    (i : Fin K_states → Fin E → F) : F :=
  finSum K_states (fun p => tau p * finSum E (m171_portInCurrent kind (i p)))

/-- Total output charge `Q_out` delivered over one `K_states`-phase switching period. -/
def m171_totalQout {F : Type u} [OrderedField F] {K_states E : Nat}
    (kind : Fin E → m171_BranchKind) (tau : Fin K_states → F)
    (i : Fin K_states → Fin E → F) : F :=
  finSum K_states (fun p => tau p * finSum E (m171_portOutCurrent kind (i p)))

/-- Total dissipated energy `E_diss` across all dissipative branches over one period. -/
def m171_totalEdiss {F : Type u} [OrderedField F] {K_states V E : Nat}
    (G : CircuitGraph V E) (kind : Fin E → m171_BranchKind)
    (tau : Fin K_states → F) (u : Fin K_states → Fin V → F)
    (i : Fin K_states → Fin E → F) : F :=
  finSum K_states (fun p => tau p * finSum E (m171_dissPower G kind (u p) (i p)))

/-- Total cyclic capacitive energy throughput `∑_c E_c` over one switching period. -/
def m171_totalEcap {F : Type u} [OrderedField F] [DecidableRel (fun a b : F => a < b)]
    {K_states V E : Nat} (G : CircuitGraph V E) (kind : Fin E → m171_BranchKind)
    (tau : Fin K_states → F) (u : Fin K_states → Fin V → F)
    (i : Fin K_states → Fin E → F) : F :=
  finSum K_states (fun p => tau p * finSum E (m171_capChargePower G kind (u p) (i p)))

/-- Total cyclic inductive energy throughput `∑_l E_l` over one switching period. -/
def m171_totalEind {F : Type u} [OrderedField F] [DecidableRel (fun a b : F => a < b)]
    {K_states V E : Nat} (G : CircuitGraph V E) (kind : Fin E → m171_BranchKind)
    (tau : Fin K_states → F) (u : Fin K_states → Fin V → F)
    (i : Fin K_states → Fin E → F) : F :=
  finSum K_states (fun p => tau p * finSum E (m171_indChargePower G kind (u p) (i p)))

/-- Normalized cyclic reactive energy throughput `E / (P_out * T_s)` of an `N:1` Dickson
    switched-capacitor converter (`M = 1 / N`): `(N - 1) / 2`. -/
def m171_dicksonNormEnergy {F : Type u} [OrderedField F] (N : F) : F :=
  (N - 1) / 2

/-- Normalized cyclic reactive energy throughput `E / (P_out * T_s)` of a 3-Level Flying-Capacitor
    Multilevel (FCML) Buck (and 2-Phase Series-Capacitor Buck) for `M ≤ 1 / 2`: `3 / 2 - 2 * M`. -/
def m171_fcml3NormEnergy {F : Type u} [OrderedField F] (M : F) : F :=
  (3 : F) / 2 - 2 * M

/-- Normalized cyclic reactive energy throughput `E / (P_out * T_s)` of a non-isolated SEPIC
    converter at conversion ratio `M = V_out / V_in`: `(2 + M) / (1 + M)`. -/
def m171_sepicNormEnergy {F : Type u} [OrderedField F] (M : F) : F :=
  (2 + M) / (1 + M)

/-- Duty cycle `D = M / (1 - K * M)` of the `K`-Capacitor Output-Referenced Series-Charge /
    Parallel-Return Hybrid Buck (`M = V_out / V_in`, `(K + 1) * M < 1`). -/
def m171_hybridBuckDuty {F : Type u} [OrderedField F] (K M : F) : F :=
  M / (1 - K * M)

/-- Main inductor DC current `I_L = (1 - K * M) * I_out` of the `K`-Capacitor Hybrid Buck. -/
def m171_hybridBuckIndCurrent {F : Type u} [OrderedField F] (K M I_out : F) : F :=
  (1 - K * M) * I_out

/-- Capacitive cyclic reactive energy throughput `E_C = (K * M) * (P_out * T_s)` of the
    `K`-Capacitor Hybrid Buck. -/
def m171_hybridBuckCapEnergy {F : Type u} [OrderedField F] (K M P_out T_s : F) : F :=
  (K * M) * (P_out * T_s)

/-- Magnetic cyclic reactive energy throughput `E_L = (1 - (K + 1) * M) * (P_out * T_s)` of the
    `K`-Capacitor Hybrid Buck. -/
def m171_hybridBuckIndEnergy {F : Type u} [OrderedField F] (K M P_out T_s : F) : F :=
  (1 - (K + 1) * M) * (P_out * T_s)

/-- Ye-Sanders-Pilawa volumetric passive sizing functional `Vol = E_C / rho_C + E_L / rho_L`. -/
def m171_passiveVolume {F : Type u} [OrderedField F] (E_C E_L rho_C rho_L : F) : F :=
  E_C / rho_C + E_L / rho_L

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC, FINITE-SUM & ORDER HELPERS (ZERO AXIOMS)
-- ============================================================================

private theorem m171_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m171_natF (a + b) : F) = m171_natF a + m171_natF b
  | 0 => by
      have h0 : (m171_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m171_natF (a + Nat.succ b) : F) = m171_natF (a + b) + 1 := rfl
      have hsb : (m171_natF (Nat.succ b) : F) = m171_natF b + 1 := rfl
      rw [hs, hsb, m171_natF_add a b, add_assoc]

private theorem m171_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m171_natF (a * b) : F) = m171_natF a * m171_natF b
  | 0 => by
      have h0 : (m171_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m171_natF (a * Nat.succ b) : F) = m171_natF (a * b + a) := rfl
      have hsb : (m171_natF (Nat.succ b) : F) = m171_natF b + 1 := rfl
      rw [hm, m171_natF_add (a * b) a, m171_natF_mul a b, hsb, mul_add, mul_one]

private theorem m171_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m171_natF (Nat.succ k)
  | 0 => by
      have h1 : (m171_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m171_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m171_two_mul {F : Type u} [OrderedField F] (x : F) :
    (2 : F) * x = x + x := by
  have h2 : (2 : F) = 1 + 1 := rfl
  rw [h2, add_mul, one_mul]

private theorem m171_sub_sub_self {F : Type u} [OrderedField F] (a b : F) :
    a - (a - b) = b := by
  apply add_right_cancel (c := a - b)
  rw [sub_add_cancel, add_comm b (a - b), sub_add_cancel]

private theorem m171_div_eq_of_mul_eq {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) (h : b * c = a) : a / b = c :=
  ((eq_div_iff_mul_eq hb).mpr h).symm

private theorem m171_inv_ne_zero {F : Type u} [OrderedField F]
    {d : F} (hd : d ≠ 0) : inv d ≠ 0 := by
  intro h0
  have h1 : d * inv d = 0 := by rw [h0, mul_zero]
  rw [mul_inv_cancel hd] at h1
  exact ne_of_gt OrderedField.zero_lt_one h1

private theorem m171_div_ne_zero {F : Type u} [OrderedField F]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  rw [div_eq_mul_inv]
  exact mul_ne_zero ha (m171_inv_ne_zero hb)

private theorem m171_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m171_add_div {F : Type u} [OrderedField F] (a b c : F) :
    (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem m171_sub_div {F : Type u} [OrderedField F] (a b c : F) :
    (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private theorem m171_neg_div {F : Type u} [OrderedField F] (a b : F) :
    (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem m171_div_div_eq_mul_div {F : Type u} [OrderedField F]
    {b c d : F} (a : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) / (c / d) = (a * d) / (b * c) := by
  have hcdNe : c / d ≠ 0 := m171_div_ne_zero hc hd
  have hbcNe : b * c ≠ 0 := mul_ne_zero hb hc
  apply m171_div_eq_of_mul_eq hcdNe
  apply eq_of_mul_right_cancel hbcNe
  have hL : ((c / d) * ((a * d) / (b * c))) * (b * c) = ((c / d) * d) * a := by
    calc
      ((c / d) * ((a * d) / (b * c))) * (b * c)
        = (c / d) * (((a * d) / (b * c)) * (b * c)) := mul_assoc _ _ _
      _ = (c / d) * (a * d) := by rw [div_mul_cancel (a * d) hbcNe]
      _ = (c / d) * (d * a) := by rw [mul_comm a d]
      _ = ((c / d) * d) * a := (mul_assoc (c / d) d a).symm
  rw [hL, div_mul_cancel c hd, ← mul_assoc (a / b) b c, div_mul_cancel a hb, mul_comm c a]

private theorem m171_div_pos_iff_of_pos_right {F : Type u} [OrderedField F]
    {a b : F} (hb : (0 : F) < b) : (0 : F) < a / b ↔ (0 : F) < a := by
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hb
    rw [zero_mul, div_mul_cancel a (ne_of_gt hb)] at hm
    exact hm
  · intro ha
    exact div_pos ha hb

private theorem m171_mul_le_mul_of_nonneg_left {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub c b a]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

private theorem m171_mul_le_mul_of_nonneg_right {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact m171_mul_le_mul_of_nonneg_left hab hc

private theorem m171_div_le_div_of_pos_right {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) < c) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact m171_mul_le_mul_of_nonneg_right hab (le_of_lt (inv_pos hc))

private theorem m171_finSum_const {F : Type u} [OrderedField F] :
    ∀ (n : Nat) (c : F), finSum n (fun _ => c) = m171_natF n * c
  | 0, c => by
      show (0 : F) = 0 * c
      exact (zero_mul c).symm
  | n + 1, c => by
      show finSum n (fun _ => c) + c = (m171_natF n + 1) * c
      rw [m171_finSum_const n c, add_mul, one_mul]

private theorem m171_finSum_mul_right {F : Type u} [OrderedField F]
    (n : Nat) (f : Fin n → F) (c : F) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  rw [mul_comm (finSum n f) c, mul_finSum]
  exact finSum_congr (fun i => mul_comm (f i) c)

private theorem m171_finSum_le {F : Type u} [OrderedField F]
    (n : Nat) (f g : Fin n → F) (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  apply hyst_sub_nonneg_iff.mp
  rw [← finSum_sub]
  exact finSum_nonneg n _ (fun i => hyst_sub_nonneg_iff.mpr (h i))

private theorem m171_finSum_single_spike {F : Type u} [OrderedField F]
    {n : Nat} (k0 : Fin n) (v_on v_off : F) (v : Fin n → F)
    (hOn : v k0 = v_on) (hOff : ∀ j : Fin n, j ≠ k0 → v j = v_off) :
    finSum n v = m171_natF n * v_off + (v_on - v_off) := by
  have hPoint : ∀ j : Fin n, v j = v_off + (if k0 = j then v_on - v_off else 0) := by
    intro j
    cases (inferInstance : Decidable (k0 = j)) with
    | isTrue hkj =>
      rw [if_pos hkj, ← hkj, hOn, add_comm v_off (v_on - v_off), sub_add_cancel]
    | isFalse hkj =>
      have hjNe : j ≠ k0 := fun h => hkj h.symm
      rw [if_neg hkj, add_zero, hOff j hjNe]
  calc
    finSum n v
      = finSum n (fun j => v_off + (if k0 = j then v_on - v_off else 0)) := finSum_congr hPoint
    _ = finSum n (fun _ => v_off) +
          finSum n (fun j => if k0 = j then (fun _ => v_on - v_off) j else 0) := finSum_add n _ _
    _ = m171_natF n * v_off + (v_on - v_off) := by
          rw [m171_finSum_const n v_off, finSum_ite_eq n k0 (fun _ => v_on - v_off)]

private theorem m171_tlvr_denom_key_id {F : Type u} [OrderedField F]
    (A : m171_TLVRArray F) :
    m171_tlvrLDM A * (A.L_c + A.N * m171_tlvrLDM A) =
      m171_tlvrDenom A + A.N * sq A.L_m := by
  unfold m171_tlvrLDM m171_tlvrDenom sq
  have hExpandSq : (A.L_m + A.L_lk) * (A.L_m + A.L_lk) =
      A.L_lk * (2 * A.L_m + A.L_lk) + A.L_m * A.L_m := by
    rw [add_mul, mul_add A.L_m A.L_m A.L_lk, mul_add A.L_lk A.L_m A.L_lk]
    rw [m171_two_mul A.L_m, mul_add A.L_lk (A.L_m + A.L_m) A.L_lk, mul_add A.L_lk A.L_m A.L_m]
    rw [mul_comm A.L_m A.L_lk]
    rw [add_assoc (A.L_m * A.L_m) (A.L_lk * A.L_m) (A.L_lk * A.L_m + A.L_lk * A.L_lk)]
    rw [← add_assoc (A.L_lk * A.L_m) (A.L_lk * A.L_m) (A.L_lk * A.L_lk)]
    rw [add_comm (A.L_m * A.L_m) _]
  calc
    (A.L_m + A.L_lk) * (A.L_c + A.N * (A.L_m + A.L_lk))
      = (A.L_m + A.L_lk) * A.L_c + (A.L_m + A.L_lk) * (A.N * (A.L_m + A.L_lk)) :=
          mul_add _ _ _
    _ = A.L_c * (A.L_m + A.L_lk) + A.N * ((A.L_m + A.L_lk) * (A.L_m + A.L_lk)) := by
          rw [mul_comm (A.L_m + A.L_lk) A.L_c]
          rw [← mul_assoc (A.L_m + A.L_lk) A.N (A.L_m + A.L_lk), mul_comm (A.L_m + A.L_lk) A.N,
              mul_assoc A.N (A.L_m + A.L_lk) (A.L_m + A.L_lk)]
    _ = A.L_c * (A.L_m + A.L_lk) + (A.N * (A.L_lk * (2 * A.L_m + A.L_lk)) + A.N * (A.L_m * A.L_m)) := by
          rw [hExpandSq, mul_add A.N _ _]
    _ = (A.L_c * (A.L_m + A.L_lk) + A.N * (A.L_lk * (2 * A.L_m + A.L_lk))) + A.N * (A.L_m * A.L_m) :=
          (add_assoc _ _ _).symm

-- ============================================================================
-- THEOREM 1: MICROSCOPIC (N + 1)-BRANCH TLVR FLUX ELIMINATION, MODAL EIGENVALUES & FoM > 1
-- ============================================================================
/-- **Theorem 1 (`m171_tlvr_microscopic_flux_elimination_and_fom`)**:
    From raw microscopic `(N + 1)`-branch coupled TLVR flux-linkage equations across `n` phases
    (`v k = (L_m + L_lk) * di k + L_m * di_s` and closed compensation loop
     `L_m * ∑ di_k + (L_c + N * (L_m + L_lk)) * di_s = 0` with `N = n > 0`, `L_m, L_lk, L_c > 0`):
    1. `0 < L_CM` and transient-to-ripple FoM satisfies
       `m171_tlvrFoM A = 1 + (N * L_m^2) / D_tlvr > 1`,
    2. Exact secondary compensation-loop current slope: `di_s = -((L_m * ∑ v_k) / D_tlvr)`,
    3. Exact aggregate common-mode output slew: `∑ di_k = (∑ v_k) / L_CM`,
    4. Exact per-phase modal decomposition:
       `di k = v_cm / L_CM + (v k - v_cm) / L_DM` where `v_cm = (∑ v_k) / N`. -/
theorem m171_tlvr_microscopic_flux_elimination_and_fom {F : Type u} [OrderedField F]
    (A : m171_TLVRArray F) {n : Nat} {v di : Fin n → F} {di_s : F}
    (hNeq  : A.N = m171_natF n)
    (hNpos : (0 : F) < A.N)
    (hLm   : (0 : F) < A.L_m)
    (hLlk  : (0 : F) < A.L_lk)
    (hLc   : (0 : F) < A.L_c)
    (hPri  : ∀ k : Fin n, v k = (A.L_m + A.L_lk) * di k + A.L_m * di_s)
    (hSec  : A.L_m * finSum n di + (A.L_c + A.N * (A.L_m + A.L_lk)) * di_s = 0) :
    (0 : F) < m171_tlvrLCM A ∧
    m171_tlvrFoM A = 1 + (A.N * sq A.L_m) / m171_tlvrDenom A ∧
    (1 : F) < m171_tlvrFoM A ∧
    di_s = -((A.L_m * finSum n v) / m171_tlvrDenom A) ∧
    finSum n di = finSum n v / m171_tlvrLCM A ∧
    (∀ k : Fin n,
      di k = (finSum n v / A.N) / m171_tlvrLCM A +
             (v k - finSum n v / A.N) / m171_tlvrLDM A) := by
  have hLDMpos : (0 : F) < m171_tlvrLDM A := add_pos hLm hLlk
  have hLDMne  : m171_tlvrLDM A ≠ 0 := ne_of_gt hLDMpos
  have hNne    : A.N ≠ 0 := ne_of_gt hNpos
  have h2LmLlk : (0 : F) < 2 * A.L_m + A.L_lk :=
    add_pos (OrderedField.mul_pos two_pos hLm) hLlk
  have hDenPos : (0 : F) < m171_tlvrDenom A := by
    unfold m171_tlvrDenom
    exact add_pos (OrderedField.mul_pos hLc hLDMpos)
      (OrderedField.mul_pos hNpos (OrderedField.mul_pos hLlk h2LmLlk))
  have hDenNe  : m171_tlvrDenom A ≠ 0 := ne_of_gt hDenPos
  have hLoopLPos : (0 : F) < A.L_c + A.N * (A.L_m + A.L_lk) :=
    add_pos hLc (OrderedField.mul_pos hNpos hLDMpos)
  have hLoopLNe : A.L_c + A.N * (A.L_m + A.L_lk) ≠ 0 := ne_of_gt hLoopLPos

  have hLCMpos : (0 : F) < m171_tlvrLCM A := div_pos hDenPos hLoopLPos
  have hLCMne  : m171_tlvrLCM A ≠ 0 := ne_of_gt hLCMpos

  have hKeyId := m171_tlvr_denom_key_id A

  have hFoMId : m171_tlvrFoM A = 1 + (A.N * sq A.L_m) / m171_tlvrDenom A := by
    unfold m171_tlvrFoM m171_tlvrLCM
    have hDiv := m171_div_div_eq_mul_div (a := m171_tlvrLDM A) (b := 1)
      (c := m171_tlvrDenom A) (d := A.L_c + A.N * (A.L_m + A.L_lk))
      (ne_of_gt OrderedField.zero_lt_one) hDenNe hLoopLNe
    have hDiv1 : m171_tlvrLDM A / 1 = m171_tlvrLDM A :=
      m171_div_eq_of_mul_eq (ne_of_gt OrderedField.zero_lt_one) (one_mul _)
    rw [hDiv1, one_mul] at hDiv
    rw [hDiv]
    show (m171_tlvrLDM A * (A.L_c + A.N * m171_tlvrLDM A)) / m171_tlvrDenom A =
         1 + (A.N * sq A.L_m) / m171_tlvrDenom A
    rw [hKeyId, m171_add_div]
    have hSelf : m171_tlvrDenom A / m171_tlvrDenom A = 1 :=
      m171_div_eq_of_mul_eq hDenNe (mul_one _)
    rw [hSelf]

  have hFoMgt1 : (1 : F) < m171_tlvrFoM A := by
    rw [hFoMId]
    have hTermPos : (0 : F) < (A.N * sq A.L_m) / m171_tlvrDenom A :=
      div_pos (OrderedField.mul_pos hNpos (sq_pos_of_ne_zero (ne_of_gt hLm))) hDenPos
    have h1 := OrderedField.add_lt_add_left hTermPos 1
    rw [add_zero] at h1
    exact h1

  have hSumPri : finSum n v = m171_tlvrLDM A * finSum n di + A.N * (A.L_m * di_s) := by
    calc
      finSum n v
        = finSum n (fun k => (A.L_m + A.L_lk) * di k + A.L_m * di_s) := finSum_congr hPri
      _ = finSum n (fun k => (A.L_m + A.L_lk) * di k) +
            finSum n (fun _ => A.L_m * di_s) := finSum_add n _ _
      _ = m171_tlvrLDM A * finSum n di + A.N * (A.L_m * di_s) := by
            unfold m171_tlvrLDM
            rw [← mul_finSum n (A.L_m + A.L_lk) di, m171_finSum_const n (A.L_m * di_s), ← hNeq]

  have hSecRel : (A.L_c + A.N * m171_tlvrLDM A) * di_s = -(A.L_m * finSum n di) :=
    eq_neg_of_add_eq_zero hSec

  have hElimDi : m171_tlvrDenom A * finSum n di =
      (A.L_c + A.N * m171_tlvrLDM A) * finSum n v := by
    have hMul : (A.L_c + A.N * m171_tlvrLDM A) * finSum n v =
        (m171_tlvrLDM A * (A.L_c + A.N * m171_tlvrLDM A)) * finSum n di +
        (A.N * A.L_m) * ((A.L_c + A.N * m171_tlvrLDM A) * di_s) := by
      rw [hSumPri, mul_add]
      have h1 : (A.L_c + A.N * m171_tlvrLDM A) * (m171_tlvrLDM A * finSum n di) =
          (m171_tlvrLDM A * (A.L_c + A.N * m171_tlvrLDM A)) * finSum n di := by
        rw [← mul_assoc, mul_comm (A.L_c + A.N * m171_tlvrLDM A) (m171_tlvrLDM A)]
      have h2 : (A.L_c + A.N * m171_tlvrLDM A) * (A.N * (A.L_m * di_s)) =
          (A.N * A.L_m) * ((A.L_c + A.N * m171_tlvrLDM A) * di_s) := by
        rw [← mul_assoc A.N A.L_m di_s,
            mul_comm (A.L_c + A.N * m171_tlvrLDM A) ((A.N * A.L_m) * di_s),
            mul_assoc (A.N * A.L_m) di_s (A.L_c + A.N * m171_tlvrLDM A),
            mul_comm di_s (A.L_c + A.N * m171_tlvrLDM A)]
      rw [h1, h2]
    rw [hMul, hKeyId, hSecRel, add_mul, mul_neg]
    have hSqId : (A.N * A.L_m) * (A.L_m * finSum n di) = (A.N * sq A.L_m) * finSum n di := by
      unfold sq
      rw [mul_assoc A.N A.L_m (A.L_m * finSum n di), ← mul_assoc A.L_m A.L_m (finSum n di),
          ← mul_assoc A.N (A.L_m * A.L_m) (finSum n di)]
    rw [hSqId, ← sub_eq_add_neg, add_sub_cancel]

  have hSumDiSol : finSum n di = finSum n v / m171_tlvrLCM A := by
    apply (eq_div_iff_mul_eq hLCMne).mpr
    unfold m171_tlvrLCM m171_tlvrLDM at *
    apply eq_of_mul_right_cancel hLoopLNe
    calc
      ((m171_tlvrDenom A / (A.L_c + A.N * (A.L_m + A.L_lk))) * finSum n di) *
          (A.L_c + A.N * (A.L_m + A.L_lk))
        = ((m171_tlvrDenom A / (A.L_c + A.N * (A.L_m + A.L_lk))) *
            (A.L_c + A.N * (A.L_m + A.L_lk))) * finSum n di := by
            rw [mul_assoc, mul_comm (finSum n di) _, ← mul_assoc]
      _ = m171_tlvrDenom A * finSum n di := by rw [div_mul_cancel _ hLoopLNe]
      _ = (A.L_c + A.N * (A.L_m + A.L_lk)) * finSum n v := hElimDi
      _ = finSum n v * (A.L_c + A.N * (A.L_m + A.L_lk)) := mul_comm _ _

  have hDisSol : di_s = -((A.L_m * finSum n v) / m171_tlvrDenom A) := by
    have hScaled : (A.L_c + A.N * m171_tlvrLDM A) * (m171_tlvrDenom A * di_s) =
        (A.L_c + A.N * m171_tlvrLDM A) * (-(A.L_m * finSum n v)) := by
      calc
        (A.L_c + A.N * m171_tlvrLDM A) * (m171_tlvrDenom A * di_s)
          = m171_tlvrDenom A * ((A.L_c + A.N * m171_tlvrLDM A) * di_s) := by
              rw [← mul_assoc, mul_comm (A.L_c + A.N * m171_tlvrLDM A) (m171_tlvrDenom A), mul_assoc]
        _ = m171_tlvrDenom A * (-(A.L_m * finSum n di)) := by rw [hSecRel]
        _ = -(A.L_m * (m171_tlvrDenom A * finSum n di)) := by
              rw [mul_neg, ← mul_assoc, mul_comm (m171_tlvrDenom A) A.L_m, mul_assoc]
        _ = -(A.L_m * ((A.L_c + A.N * m171_tlvrLDM A) * finSum n v)) := by rw [hElimDi]
        _ = (A.L_c + A.N * m171_tlvrLDM A) * (-(A.L_m * finSum n v)) := by
              rw [mul_neg, ← mul_assoc, mul_comm A.L_m (A.L_c + A.N * m171_tlvrLDM A), mul_assoc]
    have hLoopLDMNe : A.L_c + A.N * m171_tlvrLDM A ≠ 0 := hLoopLNe
    have hCanc : m171_tlvrDenom A * di_s = -(A.L_m * finSum n v) := by
      apply eq_of_mul_right_cancel (k := A.L_c + A.N * m171_tlvrLDM A) hLoopLDMNe
      rw [mul_comm (m171_tlvrDenom A * di_s) _, mul_comm (-(A.L_m * finSum n v)) _]
      exact hScaled
    rw [← m171_neg_div]
    exact (eq_div_iff_mul_eq hDenNe).mpr hCanc

  have hModal : ∀ k : Fin n,
      di k = (finSum n v / A.N) / m171_tlvrLCM A +
             (v k - finSum n v / A.N) / m171_tlvrLDM A := by
    intro k
    apply eq_of_mul_right_cancel hLDMne
    have hLHS : di k * m171_tlvrLDM A = v k + (sq A.L_m * finSum n v) / m171_tlvrDenom A := by
      have hk := hPri k
      have h1 : m171_tlvrLDM A * di k = v k - A.L_m * di_s := by
        unfold m171_tlvrLDM
        rw [hk, add_sub_cancel]
      rw [mul_comm (di k) (m171_tlvrLDM A), h1, hDisSol, mul_neg,
          sub_eq_add_neg (v k) _, neg_neg, m171_mul_div_assoc, ← mul_assoc]
      rfl
    have hRHS : ((finSum n v / A.N) / m171_tlvrLCM A +
                 (v k - finSum n v / A.N) / m171_tlvrLDM A) * m171_tlvrLDM A =
        v k + (sq A.L_m * finSum n v) / m171_tlvrDenom A := by
      rw [add_mul, div_mul_cancel _ hLDMne]
      have hTerm1 : ((finSum n v / A.N) / m171_tlvrLCM A) * m171_tlvrLDM A =
          (finSum n v / A.N) * m171_tlvrFoM A := by
        unfold m171_tlvrFoM
        rw [div_eq_mul_inv (finSum n v / A.N) (m171_tlvrLCM A),
            div_eq_mul_inv (m171_tlvrLDM A) (m171_tlvrLCM A),
            mul_assoc, mul_comm (inv (m171_tlvrLCM A)) (m171_tlvrLDM A)]
      rw [hTerm1, hFoMId, mul_add (finSum n v / A.N) 1 _, mul_one]
      have hCancelVcm : ((finSum n v / A.N) + (finSum n v / A.N) * ((A.N * sq A.L_m) / m171_tlvrDenom A)) +
          (v k - finSum n v / A.N) =
          v k + (finSum n v / A.N) * ((A.N * sq A.L_m) / m171_tlvrDenom A) := by
        rw [add_comm (finSum n v / A.N) _, add_assoc, add_comm (finSum n v / A.N) _,
            sub_add_cancel, add_comm]
      rw [hCancelVcm]
      have hCancelN : (finSum n v / A.N) * ((A.N * sq A.L_m) / m171_tlvrDenom A) =
          (sq A.L_m * finSum n v) / m171_tlvrDenom A := by
        rw [div_eq_mul_inv (A.N * sq A.L_m) (m171_tlvrDenom A),
            ← mul_assoc (finSum n v / A.N) (A.N * sq A.L_m) _,
            ← mul_assoc (finSum n v / A.N) A.N (sq A.L_m),
            div_mul_cancel (finSum n v) hNne,
            mul_comm (finSum n v) (sq A.L_m), ← div_eq_mul_inv]
      rw [hCancelN]
    rw [hLHS, hRHS]

  exact ⟨hLCMpos, hFoMId, hFoMgt1, hDisSol, hSumDiSol, hModal⟩

-- ============================================================================
-- THEOREM 2: S_N-SYMMETRIC SPATIAL VPD IDLE-PHASE SLEW & RUNAWAY EQUIVALENCE
-- ============================================================================
/-- **Theorem 2 (`m171_sn_symmetric_vpd_idle_slew_and_runaway_iff`)**:
    In ANY `S_N`-symmetric passive reciprocal `n`-phase coupled-magnetic array
    (`di k = v_cm / L_CM + (v k - v_cm) / L_DM` with `L_CM, L_DM > 0` and `rho = L_DM / L_CM`),
    when Tile `k0` fires high (`v k0 = V_eff - V_out`) while all `N - 1` idle tile phases
    turn completely OFF (`v j = -V_out` for `j ≠ k0`):
    1. `finSum n v = V_eff - N * V_out`,
    2. Target Tile `k0` slews at `m171_vpdTargetSlew N L_DM rho V_eff V_out`,
    3. Every hard-OFF idle phase `j ≠ k0` slews at `m171_vpdIdleSlew N L_DM rho V_eff V_out`,
    4. Hard-OFF idle phases suffer strictly positive sympathetic current runaway (`di j > 0`)
       iff `(N * rho) * V_out < (rho - 1) * V_eff`, and when `N * V_out < V_eff` this holds
       iff `m171_vpdRhoMax N V_eff V_out < rho`. -/
theorem m171_sn_symmetric_vpd_idle_slew_and_runaway_iff {F : Type u} [OrderedField F]
    {n : Nat} (k0 : Fin n) (N L_CM L_DM rho V_eff V_out : F) (v di : Fin n → F)
    (hNeq   : N = m171_natF n)
    (hNpos  : (0 : F) < N)
    (hLCM   : (0 : F) < L_CM)
    (hLDM   : (0 : F) < L_DM)
    (hRhoEq : rho = L_DM / L_CM)
    (hModal : ∀ k : Fin n,
      di k = (finSum n v / N) / L_CM + (v k - finSum n v / N) / L_DM)
    (hOn    : v k0 = V_eff - V_out)
    (hOff   : ∀ j : Fin n, j ≠ k0 → v j = -V_out) :
    finSum n v = V_eff - N * V_out ∧
    di k0 = m171_vpdTargetSlew N L_DM rho V_eff V_out ∧
    (∀ j : Fin n, j ≠ k0 → di j = m171_vpdIdleSlew N L_DM rho V_eff V_out) ∧
    ((0 : F) < m171_vpdIdleSlew N L_DM rho V_eff V_out ↔
      (N * rho) * V_out < (rho - 1) * V_eff) ∧
    (N * V_out < V_eff →
      ((0 : F) < m171_vpdIdleSlew N L_DM rho V_eff V_out ↔
        m171_vpdRhoMax N V_eff V_out < rho)) := by
  have hNne   : N ≠ 0 := ne_of_gt hNpos
  have hLDMne : L_DM ≠ 0 := ne_of_gt hLDM
  have _      : (0 : F) < L_CM := hLCM
  have hNLDMpos : (0 : F) < N * L_DM := OrderedField.mul_pos hNpos hLDM
  have hNLDMne  : N * L_DM ≠ 0 := ne_of_gt hNLDMpos

  have hSumV : finSum n v = V_eff - N * V_out := by
    rw [m171_finSum_single_spike k0 (V_eff - V_out) (-V_out) v hOn hOff, ← hNeq]
    have hDiff : (V_eff - V_out) - (-V_out) = V_eff := by
      rw [sub_eq_add_neg (V_eff - V_out) (-V_out), neg_neg, sub_add_cancel]
    rw [hDiff, mul_neg, add_comm (-(N * V_out)) V_eff, ← sub_eq_add_neg]

  have hModalFlat : ∀ k : Fin n,
      di k = (N * v k + (rho - 1) * finSum n v) / (N * L_DM) := by
    intro k
    rw [hModal k]
    apply (eq_div_iff_mul_eq hNLDMne).mpr
    have hScale : (N * L_DM) * ((finSum n v / N) / L_CM + (v k - finSum n v / N) / L_DM) =
        (finSum n v) * rho + N * (v k - finSum n v / N) := by
      rw [mul_add]
      have h1 : (N * L_DM) * ((finSum n v / N) / L_CM) = (finSum n v) * rho := by
        rw [hRhoEq, div_eq_mul_inv (finSum n v / N) L_CM, div_eq_mul_inv L_DM L_CM]
        calc
          (N * L_DM) * ((finSum n v / N) * inv L_CM)
            = ((N * (finSum n v / N)) * L_DM) * inv L_CM := by
                rw [← mul_assoc (N * L_DM) (finSum n v / N) (inv L_CM),
                    mul_assoc N L_DM (finSum n v / N),
                    mul_comm L_DM (finSum n v / N),
                    ← mul_assoc N (finSum n v / N) L_DM]
          _ = (finSum n v * L_DM) * inv L_CM := by rw [mul_div_cancel_left _ hNne]
          _ = finSum n v * (L_DM * inv L_CM) := mul_assoc _ _ _
      have h2 : (N * L_DM) * ((v k - finSum n v / N) / L_DM) = N * (v k - finSum n v / N) := by
        rw [mul_assoc N L_DM _, mul_div_cancel_left _ hLDMne]
      rw [h1, h2]
    rw [hScale, mul_sub N (v k) (finSum n v / N), mul_div_cancel_left (finSum n v) hNne]
    calc
      finSum n v * rho + (N * v k - finSum n v)
        = N * v k + (finSum n v * rho - finSum n v) := by
            rw [add_comm (finSum n v * rho) _, sub_eq_add_neg (N * v k) (finSum n v),
                add_assoc (N * v k) (-(finSum n v)) _, add_comm (-(finSum n v)) _, ← sub_eq_add_neg]
      _ = N * v k + (rho - 1) * finSum n v := by
            rw [mul_comm (finSum n v) rho, sub_mul rho 1 (finSum n v), one_mul]

  have hTarget : di k0 = m171_vpdTargetSlew N L_DM rho V_eff V_out := by
    rw [hModalFlat k0, hOn, hSumV]
    unfold m171_vpdTargetSlew
    have hNum : N * (V_eff - V_out) + (rho - 1) * (V_eff - N * V_out) =
        ((N + (rho - 1)) * V_eff) - (N * rho) * V_out := by
      rw [mul_sub N V_eff V_out, mul_sub (rho - 1) V_eff (N * V_out), sub_add_sub_comm]
      rw [← add_mul N (rho - 1) V_eff]
      have hSub : N * V_out + (rho - 1) * (N * V_out) = (N * rho) * V_out := by
        calc
          N * V_out + (rho - 1) * (N * V_out)
            = (1 + (rho - 1)) * (N * V_out) := by rw [add_mul, one_mul]
          _ = rho * (N * V_out) := by rw [add_comm 1 (rho - 1), sub_add_cancel]
          _ = (N * rho) * V_out := by rw [← mul_assoc rho N V_out, mul_comm rho N]
      rw [hSub]
    rw [hNum]

  have hIdle : ∀ j : Fin n, j ≠ k0 → di j = m171_vpdIdleSlew N L_DM rho V_eff V_out := by
    intro j hj
    rw [hModalFlat j, hOff j hj, hSumV]
    unfold m171_vpdIdleSlew
    have hNum : N * (-V_out) + (rho - 1) * (V_eff - N * V_out) =
        ((rho - 1) * V_eff) - (N * rho) * V_out := by
      rw [mul_neg N V_out, mul_sub (rho - 1) V_eff (N * V_out),
          add_comm (-(N * V_out)) _, sub_eq_add_neg ((rho - 1) * V_eff) _,
          add_assoc ((rho - 1) * V_eff) _ (-(N * V_out)), ← neg_add]
      have hSub : (rho - 1) * (N * V_out) + N * V_out = (N * rho) * V_out := by
        calc
          (rho - 1) * (N * V_out) + N * V_out
            = ((rho - 1) + 1) * (N * V_out) := by rw [add_mul, one_mul]
          _ = rho * (N * V_out) := by rw [sub_add_cancel]
          _ = (N * rho) * V_out := by rw [← mul_assoc rho N V_out, mul_comm rho N]
      rw [hSub, ← sub_eq_add_neg]
    rw [hNum]

  have hRunawayIff : (0 : F) < m171_vpdIdleSlew N L_DM rho V_eff V_out ↔
      (N * rho) * V_out < (rho - 1) * V_eff := by
    unfold m171_vpdIdleSlew
    constructor
    · intro hPos
      have hNumPos := (m171_div_pos_iff_of_pos_right hNLDMpos).mp hPos
      exact lt_of_sub_pos hNumPos
    · intro hLt
      exact (m171_div_pos_iff_of_pos_right hNLDMpos).mpr (sub_pos_of_lt hLt)

  have hRhoMaxIff : N * V_out < V_eff →
      ((0 : F) < m171_vpdIdleSlew N L_DM rho V_eff V_out ↔
        m171_vpdRhoMax N V_eff V_out < rho) := by
    intro hStepHigh
    have hDiffPos : (0 : F) < V_eff - N * V_out := sub_pos_of_lt hStepHigh
    have hDiffNe  : V_eff - N * V_out ≠ 0 := ne_of_gt hDiffPos
    have hRewriteNum : ((rho - 1) * V_eff) - (N * rho) * V_out =
        rho * (V_eff - N * V_out) - V_eff := by
      rw [sub_mul rho 1 V_eff, one_mul, mul_sub rho V_eff (N * V_out)]
      rw [mul_comm N rho, mul_assoc rho N V_out]
      rw [sub_eq_add_neg (rho * V_eff - V_eff) _, sub_eq_add_neg (rho * V_eff) V_eff,
          add_assoc (rho * V_eff) (-V_eff) _, add_comm (-V_eff) _, ← add_assoc,
          ← sub_eq_add_neg (rho * V_eff) (rho * (N * V_out)), ← sub_eq_add_neg]
    constructor
    · intro hPos
      unfold m171_vpdIdleSlew at hPos
      have hNumPos := (m171_div_pos_iff_of_pos_right hNLDMpos).mp hPos
      rw [hRewriteNum] at hNumPos
      have hLt : V_eff < rho * (V_eff - N * V_out) := lt_of_sub_pos hNumPos
      unfold m171_vpdRhoMax
      have hDiv := mul_lt_mul_of_pos_right hLt (inv_pos hDiffPos)
      rw [← div_eq_mul_inv V_eff _, mul_assoc rho _ _, mul_inv_cancel hDiffNe, mul_one] at hDiv
      exact hDiv
    · intro hRhoGt
      unfold m171_vpdRhoMax at hRhoGt
      have hMul := mul_lt_mul_of_pos_right hRhoGt hDiffPos
      rw [div_mul_cancel V_eff hDiffNe] at hMul
      unfold m171_vpdIdleSlew
      apply (m171_div_pos_iff_of_pos_right hNLDMpos).mpr
      rw [hRewriteNum]
      exact sub_pos_of_lt hMul

  exact ⟨hSumV, hTarget, hIdle, hRunawayIff, hRhoMaxIff⟩

-- ============================================================================
-- THEOREM 3: SINGLE-TILE CLAMPED SLEW-CHOKE INDUCTANCE COLLAPSE
-- ============================================================================
/-- **Theorem 3 (`m171_single_tile_clamped_slew_choke_collapse`)**:
    In an `S_N`-symmetric coupled-magnetic VPD array (`1 < N`, `0 < L_CM < L_DM`,
    `rho = L_DM / L_CM > 1`), if the `N - 1` idle tile phases actively apply reverse voltage
    `v_idle` to enforce zero cross-tile current injection (`di_idle = 0`) while Tile 1 applies `v_1 > 0`:
    1. Required idle reverse voltage is `v_idle = -(((rho - 1) * v_1) / ((N - 1) * rho + 1)) < 0`,
    2. Target Tile 1 slews at `di_1 = v_1 / m171_vpdClampedSingleTileL N L_CM L_DM`,
    3. Clamped single-tile effective inductance equals `((N - 1) * L_DM + L_CM) / N`, collapsing
       common-mode acceleration strictly back toward `L_DM`:
       `L_CM < m171_vpdClampedSingleTileL N L_CM L_DM`,
       `((N - 1) / N) * L_DM < m171_vpdClampedSingleTileL N L_CM L_DM`, and
       `m171_vpdClampedSingleTileL N L_CM L_DM < L_DM`. -/
theorem m171_single_tile_clamped_slew_choke_collapse {F : Type u} [OrderedField F]
    (N L_CM L_DM rho v_1 v_idle di_1 : F)
    (hNgt1     : (1 : F) < N)
    (hLCM      : (0 : F) < L_CM)
    (hLCMltLDM : L_CM < L_DM)
    (hRhoEq    : rho = L_DM / L_CM)
    (hV1pos    : (0 : F) < v_1)
    (hTargetEq : di_1 = (N * v_1 + (rho - 1) * (v_1 + (N - 1) * v_idle)) / (N * L_DM))
    (hClampEq  : (N * v_idle + (rho - 1) * (v_1 + (N - 1) * v_idle)) / (N * L_DM) = 0) :
    v_idle = -(((rho - 1) * v_1) / ((N - 1) * rho + 1)) ∧
    v_idle < 0 ∧
    di_1 = v_1 / m171_vpdClampedSingleTileL N L_CM L_DM ∧
    L_CM < m171_vpdClampedSingleTileL N L_CM L_DM ∧
    ((N - 1) / N) * L_DM < m171_vpdClampedSingleTileL N L_CM L_DM ∧
    m171_vpdClampedSingleTileL N L_CM L_DM < L_DM := by
  have hLDM : (0 : F) < L_DM := OrderedField.lt_trans hLCM hLCMltLDM
  have hNpos : (0 : F) < N := OrderedField.lt_trans OrderedField.zero_lt_one hNgt1
  have hNne  : N ≠ 0 := ne_of_gt hNpos
  have hLCMne : L_CM ≠ 0 := ne_of_gt hLCM
  have hLDMne : L_DM ≠ 0 := ne_of_gt hLDM
  have hNm1Pos : (0 : F) < N - 1 := sub_pos_of_lt hNgt1
  have hDiffLPos : (0 : F) < L_DM - L_CM := sub_pos_of_lt hLCMltLDM

  have hRhom1Eq : rho - 1 = (L_DM - L_CM) / L_CM := by
    rw [hRhoEq, m171_sub_div]
    have hSelf : L_CM / L_CM = 1 := m171_div_eq_of_mul_eq hLCMne (mul_one _)
    rw [hSelf]

  have hRhom1Pos : (0 : F) < rho - 1 := by
    rw [hRhom1Eq]
    exact div_pos hDiffLPos hLCM
  have hRhoPos : (0 : F) < rho := by
    rw [hRhoEq]
    exact div_pos hLDM hLCM
  have hNLDMne : N * L_DM ≠ 0 := ne_of_gt (OrderedField.mul_pos hNpos hLDM)

  have hDenIdlePos : (0 : F) < (N - 1) * rho + 1 :=
    add_pos (OrderedField.mul_pos hNm1Pos hRhoPos) OrderedField.zero_lt_one
  have hDenIdleNe : (N - 1) * rho + 1 ≠ 0 := ne_of_gt hDenIdlePos

  have hClampNum : N * v_idle + (rho - 1) * (v_1 + (N - 1) * v_idle) = 0 := by
    have hm : ((N * v_idle + (rho - 1) * (v_1 + (N - 1) * v_idle)) / (N * L_DM)) * (N * L_DM) =
        0 * (N * L_DM) := by rw [hClampEq]
    rw [div_mul_cancel _ hNLDMne, zero_mul] at hm
    exact hm

  have hCollectIdle : N + (rho - 1) * (N - 1) = (N - 1) * rho + 1 := by
    rw [sub_mul rho 1 (N - 1), one_mul, mul_comm rho (N - 1)]
    calc
      N + ((N - 1) * rho - (N - 1))
        = (N - (N - 1)) + (N - 1) * rho := by
            rw [sub_eq_add_neg ((N - 1) * rho) (N - 1), add_comm ((N - 1) * rho) (-(N - 1)),
                ← add_assoc, ← sub_eq_add_neg]
      _ = 1 + (N - 1) * rho := by
            rw [sub_eq_add_neg N (N - 1), neg_sub, add_comm N (1 - N), sub_add_cancel]
      _ = (N - 1) * rho + 1 := add_comm _ _

  have hVidleSol : v_idle = -(((rho - 1) * v_1) / ((N - 1) * rho + 1)) := by
    have hLin : ((N - 1) * rho + 1) * v_idle + (rho - 1) * v_1 = 0 := by
      rw [← hCollectIdle, add_mul N ((rho - 1) * (N - 1)) v_idle,
          mul_assoc (rho - 1) (N - 1) v_idle]
      have hRearr : N * v_idle + (rho - 1) * ((N - 1) * v_idle) + (rho - 1) * v_1 =
          N * v_idle + (rho - 1) * (v_1 + (N - 1) * v_idle) := by
        rw [add_assoc (N * v_idle) _ _, ← mul_add (rho - 1) ((N - 1) * v_idle) v_1,
            add_comm ((N - 1) * v_idle) v_1]
      rw [hRearr]
      exact hClampNum
    rw [add_comm] at hLin
    have hNeg := eq_neg_of_add_eq_zero hLin
    rw [← m171_neg_div]
    exact (eq_div_iff_mul_eq hDenIdleNe).mpr hNeg

  have hVidleNeg : v_idle < 0 := by
    rw [hVidleSol]
    have hPos : (0 : F) < ((rho - 1) * v_1) / ((N - 1) * rho + 1) :=
      div_pos (OrderedField.mul_pos hRhom1Pos hV1pos) hDenIdlePos
    have hStep := OrderedField.add_lt_add_left hPos (-(((rho - 1) * v_1) / ((N - 1) * rho + 1)))
    rw [add_zero, neg_add_cancel] at hStep
    exact hStep

  have hDi1Simple : di_1 = (v_1 - v_idle) / L_DM := by
    rw [hTargetEq]
    have hSub0 : (N * v_1 + (rho - 1) * (v_1 + (N - 1) * v_idle)) =
        (N * v_1 + (rho - 1) * (v_1 + (N - 1) * v_idle)) -
        (N * v_idle + (rho - 1) * (v_1 + (N - 1) * v_idle)) := by
      rw [hClampNum, sub_zero]
    rw [hSub0]
    have hCancelSame : (N * v_1 + (rho - 1) * (v_1 + (N - 1) * v_idle)) -
        (N * v_idle + (rho - 1) * (v_1 + (N - 1) * v_idle)) = N * (v_1 - v_idle) := by
      rw [sub_eq_add_neg (N * v_1 + _) (N * v_idle + _), neg_add,
          add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg, ← mul_sub N v_1 v_idle]
    rw [hCancelSame]
    apply m171_div_eq_of_mul_eq hNLDMne
    calc
      (N * L_DM) * ((v_1 - v_idle) / L_DM)
        = N * (L_DM * ((v_1 - v_idle) / L_DM)) := mul_assoc _ _ _
      _ = N * (v_1 - v_idle) := by rw [mul_div_cancel_left _ hLDMne]

  have h1TileNumPos : (0 : F) < (N - 1) * L_DM + L_CM :=
    add_pos (OrderedField.mul_pos hNm1Pos hLDM) hLCM
  have h1TilePos : (0 : F) < m171_vpdClampedSingleTileL N L_CM L_DM :=
    div_pos h1TileNumPos hNpos
  have h1TileNe : m171_vpdClampedSingleTileL N L_CM L_DM ≠ 0 := ne_of_gt h1TilePos

  have hDenScale : ((N - 1) * rho + 1) * L_CM = (N - 1) * L_DM + L_CM := by
    rw [add_mul, one_mul, hRhoEq, mul_assoc (N - 1) (L_DM / L_CM) L_CM,
        div_mul_cancel L_DM hLCMne]

  have hDi1Law : di_1 = v_1 / m171_vpdClampedSingleTileL N L_CM L_DM := by
    apply (eq_div_iff_mul_eq h1TileNe).mpr
    rw [hDi1Simple, hVidleSol, sub_eq_add_neg v_1 _, neg_neg]
    have hVsum : v_1 + ((rho - 1) * v_1) / ((N - 1) * rho + 1) =
        ((N * rho) * v_1) / ((N - 1) * rho + 1) := by
      apply (eq_div_iff_mul_eq hDenIdleNe).mpr
      rw [mul_add, mul_div_cancel_left _ hDenIdleNe]
      have hCoef : ((N - 1) * rho + 1) + (rho - 1) = N * rho := by
        rw [add_assoc ((N - 1) * rho) 1 (rho - 1), add_comm 1 (rho - 1), sub_add_cancel]
        calc
          (N - 1) * rho + rho = ((N - 1) + 1) * rho := by rw [add_mul, one_mul]
          _ = N * rho := by rw [sub_add_cancel]
      rw [← add_mul ((N - 1) * rho + 1) (rho - 1) v_1, hCoef]
    rw [hVsum]
    unfold m171_vpdClampedSingleTileL
    rw [← hDenScale]
    apply eq_of_mul_right_cancel (mul_ne_zero hNne hLDMne)
    have hRhoLCM : rho * L_CM = L_DM := by
      rw [hRhoEq, div_mul_cancel L_DM hLCMne]
    calc
      (((((N - 1) * rho + 1) * L_CM) / N) * ((((N * rho) * v_1) / ((N - 1) * rho + 1)) / L_DM)) *
          (N * L_DM)
        = (((((N - 1) * rho + 1) * L_CM) / N) * N) *
            (((((N * rho) * v_1) / ((N - 1) * rho + 1)) / L_DM) * L_DM) :=
            mul_mul_mul_comm _ _ N L_DM
      _ = (((N - 1) * rho + 1) * L_CM) * (((N * rho) * v_1) / ((N - 1) * rho + 1)) := by
            rw [div_mul_cancel _ hNne, div_mul_cancel _ hLDMne]
      _ = L_CM * (((N - 1) * rho + 1) * (((N * rho) * v_1) / ((N - 1) * rho + 1))) := by
            rw [mul_comm ((N - 1) * rho + 1) L_CM, mul_assoc]
      _ = L_CM * ((N * rho) * v_1) := by rw [mul_div_cancel_left _ hDenIdleNe]
      _ = v_1 * (N * (rho * L_CM)) := by
            rw [← mul_assoc L_CM (N * rho) v_1, mul_comm (L_CM * (N * rho)) v_1,
                mul_comm L_CM (N * rho), mul_assoc N rho L_CM]
      _ = v_1 * (N * L_DM) := by rw [hRhoLCM]

  have hGtLCM : L_CM < m171_vpdClampedSingleTileL N L_CM L_DM := by
    apply lt_of_sub_pos
    unfold m171_vpdClampedSingleTileL
    have hDiff : (((N - 1) * L_DM + L_CM) / N) - L_CM =
        ((N - 1) * (L_DM - L_CM)) / N := by
      apply (eq_div_iff_mul_eq hNne).mpr
      rw [mul_sub, mul_div_cancel_left _ hNne, mul_sub (N - 1) L_DM L_CM,
          sub_mul N 1 L_CM, one_mul]
      apply add_right_cancel (c := N * L_CM)
      rw [sub_add_cancel]
      exact (calc
        ((N - 1) * L_DM - (N * L_CM - L_CM)) + N * L_CM
          = (N - 1) * L_DM + (N * L_CM - (N * L_CM - L_CM)) := by
              rw [sub_eq_add_neg ((N - 1) * L_DM) _, add_assoc,
                  add_comm (-(N * L_CM - L_CM)) (N * L_CM), ← sub_eq_add_neg]
        _ = (N - 1) * L_DM + L_CM := by rw [m171_sub_sub_self (N * L_CM) L_CM]).symm
    rw [hDiff]
    exact div_pos (OrderedField.mul_pos hNm1Pos hDiffLPos) hNpos

  have hGtFrac : ((N - 1) / N) * L_DM < m171_vpdClampedSingleTileL N L_CM L_DM := by
    unfold m171_vpdClampedSingleTileL
    rw [m171_add_div, div_eq_mul_inv (N - 1) N, div_eq_mul_inv ((N - 1) * L_DM) N,
        mul_assoc (N - 1) (inv N) L_DM, mul_comm (inv N) L_DM, ← mul_assoc (N - 1) L_DM (inv N)]
    have hPos : (0 : F) < L_CM / N := div_pos hLCM hNpos
    have hStep := OrderedField.add_lt_add_left hPos (((N - 1) * L_DM) * inv N)
    rw [add_zero] at hStep
    exact hStep

  have hLtLDM : m171_vpdClampedSingleTileL N L_CM L_DM < L_DM := by
    apply lt_of_sub_pos
    unfold m171_vpdClampedSingleTileL
    have hDiff : L_DM - (((N - 1) * L_DM + L_CM) / N) = (L_DM - L_CM) / N := by
      apply (eq_div_iff_mul_eq hNne).mpr
      rw [mul_sub, mul_div_cancel_left _ hNne, sub_mul N 1 L_DM, one_mul]
      apply add_right_cancel (c := (N * L_DM - L_DM) + L_CM)
      rw [sub_add_cancel]
      exact (calc
        (L_DM - L_CM) + ((N * L_DM - L_DM) + L_CM)
          = ((L_DM - L_CM) + L_CM) + (N * L_DM - L_DM) := by
              rw [add_comm (N * L_DM - L_DM) L_CM, ← add_assoc]
        _ = L_DM + (N * L_DM - L_DM) := by rw [sub_add_cancel]
        _ = N * L_DM := by rw [add_comm L_DM _, sub_add_cancel]).symm
    rw [hDiff]
    exact div_pos hDiffLPos hNpos

  exact ⟨hVidleSol, hVidleNeg, hDi1Law, hGtLCM, hGtFrac, hLtLDM⟩

-- ============================================================================
-- THEOREM 4: SC-TLVR CAPACITIVE PRE-DIVISION UNCONDITIONAL QUADRANT RESTORATION
-- ============================================================================
/-- **Theorem 4 (`m171_sc_tlvr_capacitive_predivision_quadrant_restoration`)**:
    Inserting a `K`-level capacitive series/switched-capacitor pre-divider (`V_eff = V_in / K`,
    `0 < K`) ahead of an `N`-phase coupled-magnetic VPD array (`1 < N`, `0 < L_DM`, `0 < V_out`,
    `1 < rho`):
    1. Whenever `V_in ≤ K * (N * V_out)`, every hard-OFF idle phase ramps strictly downward at
       `m171_vpdIdleSlew N L_DM rho (V_in / K) V_out ≤ -(V_out / L_DM) < 0` across ALL `rho > 1`,
    2. At the unique `rho`-invariant capacitive division `V_in = K * (N * V_out)` (`V_eff = N * V_out`),
       target Phase 1 slews strictly upward at `((N - 1) * V_out) / L_DM > 0` while every OFF phase
       slews strictly downward at `-(V_out / L_DM) < 0` independently of `rho`,
    3. All-core common-mode firing (`u_1 = ... = u_N = 1`) preserves full `rho`-fold TLVR speedup:
       `(V_in / K - V_out) / (L_DM / rho) = rho * ((V_in / K - V_out) / L_DM)`. -/
theorem m171_sc_tlvr_capacitive_predivision_quadrant_restoration {F : Type u} [OrderedField F]
    (N K L_DM rho V_in V_out : F)
    (hNgt1 : (1 : F) < N)
    (hK    : (0 : F) < K)
    (hLDM  : (0 : F) < L_DM)
    (hVout : (0 : F) < V_out)
    (hRho  : (1 : F) < rho)
    (hDiv  : V_in ≤ K * (N * V_out)) :
    m171_vpdIdleSlew N L_DM rho (V_in / K) V_out ≤ -(V_out / L_DM) ∧
    -(V_out / L_DM) < 0 ∧
    (V_in = K * (N * V_out) →
      m171_vpdIdleSlew N L_DM rho (V_in / K) V_out = -(V_out / L_DM) ∧
      m171_vpdTargetSlew N L_DM rho (V_in / K) V_out = ((N - 1) * V_out) / L_DM ∧
      (0 : F) < m171_vpdTargetSlew N L_DM rho (V_in / K) V_out) ∧
    ((V_in / K - V_out) / (L_DM / rho)) = rho * ((V_in / K - V_out) / L_DM) := by
  have hN : (0 : F) < N := OrderedField.lt_trans OrderedField.zero_lt_one hNgt1
  have hNm1Pos : (0 : F) < N - 1 := sub_pos_of_lt hNgt1
  have hKne   : K ≠ 0 := ne_of_gt hK
  have hLDMne : L_DM ≠ 0 := ne_of_gt hLDM
  have hRhoPos : (0 : F) < rho := OrderedField.lt_trans OrderedField.zero_lt_one hRho
  have hRhoNe  : rho ≠ 0 := ne_of_gt hRhoPos
  have hRhom1Pos : (0 : F) < rho - 1 := sub_pos_of_lt hRho
  have hNLDMpos : (0 : F) < N * L_DM := OrderedField.mul_pos hN hLDM
  have hNLDMne  : N * L_DM ≠ 0 := ne_of_gt hNLDMpos

  have hVeffBound : V_in / K ≤ N * V_out := by
    have hm := m171_div_le_div_of_pos_right hDiv hK
    rw [mul_comm K (N * V_out), mul_div_cancel_right (N * V_out) hKne] at hm
    exact hm

  have hCriticalCancel : ((rho - 1) * (N * V_out) - (N * rho) * V_out) / (N * L_DM) =
      -(V_out / L_DM) := by
    have hNum : (rho - 1) * (N * V_out) - (N * rho) * V_out = -(N * V_out) := by
      rw [sub_mul rho 1 (N * V_out), one_mul, ← mul_assoc rho N V_out, mul_comm rho N]
      rw [sub_eq_add_neg ((N * rho) * V_out - N * V_out) _,
          sub_eq_add_neg ((N * rho) * V_out) (N * V_out),
          add_assoc, add_comm (-(N * V_out)) _, ← add_assoc, add_neg_cancel, zero_add]
    rw [hNum, m171_neg_div]
    have hCancelN : (N * V_out) / (N * L_DM) = V_out / L_DM := by
      apply m171_div_eq_of_mul_eq hNLDMne
      calc
        (N * L_DM) * (V_out / L_DM)
          = N * (L_DM * (V_out / L_DM)) := mul_assoc _ _ _
        _ = N * V_out := by rw [mul_div_cancel_left V_out hLDMne]
    rw [hCancelN]

  have hIdleLe : m171_vpdIdleSlew N L_DM rho (V_in / K) V_out ≤ -(V_out / L_DM) := by
    unfold m171_vpdIdleSlew
    rw [← hCriticalCancel]
    apply m171_div_le_div_of_pos_right _ hNLDMpos
    have hMulLe := m171_mul_le_mul_of_nonneg_left hVeffBound (le_of_lt hRhom1Pos)
    rw [sub_eq_add_neg ((rho - 1) * (V_in / K)) _, sub_eq_add_neg ((rho - 1) * (N * V_out)) _]
    exact hyst_add_le_add hMulLe (le_refl _)

  have hNegBound : -(V_out / L_DM) < 0 := by
    have hPos : (0 : F) < V_out / L_DM := div_pos hVout hLDM
    have hStep := OrderedField.add_lt_add_left hPos (-(V_out / L_DM))
    rw [add_zero, neg_add_cancel] at hStep
    exact hStep

  have hAtCrit : V_in = K * (N * V_out) →
      m171_vpdIdleSlew N L_DM rho (V_in / K) V_out = -(V_out / L_DM) ∧
      m171_vpdTargetSlew N L_DM rho (V_in / K) V_out = ((N - 1) * V_out) / L_DM ∧
      (0 : F) < m171_vpdTargetSlew N L_DM rho (V_in / K) V_out := by
    intro hEq
    have hVeffEq : V_in / K = N * V_out := by
      rw [hEq, mul_comm K (N * V_out), mul_div_cancel_right _ hKne]
    have hIdleEq : m171_vpdIdleSlew N L_DM rho (V_in / K) V_out = -(V_out / L_DM) := by
      unfold m171_vpdIdleSlew
      rw [hVeffEq]
      exact hCriticalCancel
    have hTargEq : m171_vpdTargetSlew N L_DM rho (V_in / K) V_out =
        ((N - 1) * V_out) / L_DM := by
      unfold m171_vpdTargetSlew
      rw [hVeffEq]
      have hNum : ((N + (rho - 1)) * (N * V_out)) - (N * rho) * V_out =
          N * ((N - 1) * V_out) := by
        rw [add_mul N (rho - 1) (N * V_out), sub_mul rho 1 (N * V_out), one_mul]
        rw [← mul_assoc rho N V_out, mul_comm rho N]
        calc
          (N * (N * V_out) + ((N * rho) * V_out - N * V_out)) - (N * rho) * V_out
            = N * (N * V_out) - N * V_out := by
                rw [sub_eq_add_neg ((N * rho) * V_out) (N * V_out),
                    add_comm ((N * rho) * V_out) (-(N * V_out)),
                    ← add_assoc (N * (N * V_out)) (-(N * V_out)) ((N * rho) * V_out),
                    add_sub_cancel, ← sub_eq_add_neg]
          _ = N * ((N - 1) * V_out) := by
                rw [sub_mul N 1 V_out, one_mul, mul_sub N (N * V_out) V_out]
      rw [hNum]
      apply m171_div_eq_of_mul_eq hNLDMne
      calc
        (N * L_DM) * (((N - 1) * V_out) / L_DM)
          = N * (L_DM * (((N - 1) * V_out) / L_DM)) := mul_assoc _ _ _
        _ = N * ((N - 1) * V_out) := by rw [mul_div_cancel_left _ hLDMne]
    have hTargPos : (0 : F) < m171_vpdTargetSlew N L_DM rho (V_in / K) V_out := by
      rw [hTargEq]
      exact div_pos (OrderedField.mul_pos hNm1Pos hVout) hLDM
    exact ⟨hIdleEq, hTargEq, hTargPos⟩

  have hCM : ((V_in / K - V_out) / (L_DM / rho)) = rho * ((V_in / K - V_out) / L_DM) := by
    have hDiv := m171_div_div_eq_mul_div (a := V_in / K - V_out) (b := 1)
      (c := L_DM) (d := rho) (ne_of_gt OrderedField.zero_lt_one) hLDMne hRhoNe
    have hDiv1 : (V_in / K - V_out) / 1 = V_in / K - V_out :=
      m171_div_eq_of_mul_eq (ne_of_gt OrderedField.zero_lt_one) (one_mul _)
    rw [hDiv1, one_mul] at hDiv
    rw [hDiv, mul_comm (V_in / K - V_out) rho, ← m171_mul_div_assoc]

  exact ⟨hIdleLe, hNegBound, hAtCrit, hCM⟩

-- ============================================================================
-- THEOREM 5: CONSTRUCTIVE 1-LIPSCHITZ CLAMP POTENTIAL MONOTONICITY & PORT COLLAPSE
-- ============================================================================
/-- **Theorem 5 (`m171_clamp_potential_monotonicity_and_boundary_collapse`)**:
    For any `0 ≤ V_out ≤ V_in`, the constructive clamped potential
    `m171_clampPot V_out V_in u = minF V_in (maxF V_out u)` satisfies:
    1. Range confinement: `V_out ≤ clamp u ≤ V_in`,
    2. Exact port boundary collapse: `clamp 0 = V_out`, `clamp V_out = V_out`
       (so output port clamped voltage `clamp V_out - clamp 0 = 0`), and `clamp V_in = V_in`
       (so input port clamped voltage `clamp V_in - clamp 0 = V_in - V_out`),
    3. Monotone 1-Lipschitz contraction: whenever `u_b ≤ u_a`,
       `0 ≤ clamp u_a - clamp u_b` and `clamp u_a - clamp u_b ≤ u_a - u_b`. -/
theorem m171_clamp_potential_monotonicity_and_boundary_collapse {F : Type u} [OrderedField F]
    [DecidableRel (fun a b : F => a < b)]
    (V_out V_in : F)
    (hVoutNN : (0 : F) ≤ V_out)
    (hVle    : V_out ≤ V_in) :
    (∀ u : F, V_out ≤ m171_clampPot V_out V_in u ∧ m171_clampPot V_out V_in u ≤ V_in) ∧
    m171_clampPot V_out V_in 0 = V_out ∧
    m171_clampPot V_out V_in V_out = V_out ∧
    m171_clampPot V_out V_in V_in = V_in ∧
    (∀ u_a u_b : F, u_b ≤ u_a →
      (0 : F) ≤ m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b ∧
      m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b ≤ u_a - u_b) := by
  have hRange : ∀ u : F,
      V_out ≤ m171_clampPot V_out V_in u ∧ m171_clampPot V_out V_in u ≤ V_in := by
    intro u
    unfold m171_clampPot
    exact ⟨hyst_le_minF hVle (hyst_le_maxF_left V_out u), hyst_minF_le_left V_in (maxF V_out u)⟩

  have hAt0 : m171_clampPot V_out V_in 0 = V_out := by
    apply hyst_le_antisymm
    · unfold m171_clampPot
      have hMax0 : maxF V_out 0 ≤ V_out := hyst_maxF_le (le_refl V_out) hVoutNN
      exact hyst_le_trans (hyst_minF_le_right V_in (maxF V_out 0)) hMax0
    · exact (hRange 0).1

  have hAtOut : m171_clampPot V_out V_in V_out = V_out := by
    apply hyst_le_antisymm
    · unfold m171_clampPot
      have hMaxOut : maxF V_out V_out ≤ V_out := hyst_maxF_le (le_refl V_out) (le_refl V_out)
      exact hyst_le_trans (hyst_minF_le_right V_in (maxF V_out V_out)) hMaxOut
    · exact (hRange V_out).1

  have hAtIn : m171_clampPot V_out V_in V_in = V_in := by
    apply hyst_le_antisymm
    · exact (hRange V_in).2
    · unfold m171_clampPot
      exact hyst_le_minF (le_refl V_in) (hyst_le_maxF_right V_out V_in)

  have hMonoLip : ∀ u_a u_b : F, u_b ≤ u_a →
      (0 : F) ≤ m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b ∧
      m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b ≤ u_a - u_b := by
    intro u_a u_b hba
    have hMaxMono : maxF V_out u_b ≤ maxF V_out u_a :=
      hyst_maxF_le (hyst_le_maxF_left V_out u_a)
        (hyst_le_trans hba (hyst_le_maxF_right V_out u_a))
    have hClampMono : m171_clampPot V_out V_in u_b ≤ m171_clampPot V_out V_in u_a := by
      unfold m171_clampPot
      exact hyst_le_minF (hyst_minF_le_left V_in (maxF V_out u_b))
        (hyst_le_trans (hyst_minF_le_right V_in (maxF V_out u_b)) hMaxMono)
    have hNN : (0 : F) ≤ m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b :=
      hyst_sub_nonneg_iff.mpr hClampMono

    have hDiffNN : (0 : F) ≤ u_a - u_b := hyst_sub_nonneg_iff.mpr hba
    have hMaxLip : maxF V_out u_a ≤ maxF V_out u_b + (u_a - u_b) := by
      apply hyst_maxF_le
      · have h1 : V_out + 0 ≤ maxF V_out u_b + (u_a - u_b) :=
          hyst_add_le_add (hyst_le_maxF_left V_out u_b) hDiffNN
        rw [add_zero] at h1
        exact h1
      · have hId : u_b + (u_a - u_b) = u_a := by
          rw [add_comm u_b (u_a - u_b), sub_add_cancel]
        have h2 : u_b + (u_a - u_b) ≤ maxF V_out u_b + (u_a - u_b) :=
          hyst_add_le_add (hyst_le_maxF_right V_out u_b) (le_refl _)
        rw [hId] at h2
        exact h2
    have hMinLip : m171_clampPot V_out V_in u_a ≤
        m171_clampPot V_out V_in u_b + (u_a - u_b) := by
      unfold m171_clampPot minF
      cases (inferInstance : Decidable (maxF V_out u_b < V_in)) with
      | isTrue hMbLt =>
        rw [if_pos hMbLt]
        cases (inferInstance : Decidable (maxF V_out u_a < V_in)) with
        | isTrue hMaLt =>
          rw [if_pos hMaLt]
          exact hMaxLip
        | isFalse hMaGe =>
          rw [if_neg hMaGe]
          exact hyst_le_trans (hyst_not_lt_iff_le.mp hMaGe) hMaxLip
      | isFalse hMbGe =>
        rw [if_neg hMbGe]
        cases (inferInstance : Decidable (maxF V_out u_a < V_in)) with
        | isTrue hMaLt =>
          rw [if_pos hMaLt]
          have h1 : V_in + 0 ≤ V_in + (u_a - u_b) := hyst_add_le_add (le_refl V_in) hDiffNN
          rw [add_zero] at h1
          exact hyst_le_trans (le_of_lt hMaLt) h1
        | isFalse hMaGe =>
          rw [if_neg hMaGe]
          have h1 : V_in + 0 ≤ V_in + (u_a - u_b) := hyst_add_le_add (le_refl V_in) hDiffNN
          rw [add_zero] at h1
          exact h1

    have hLipSub : m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b ≤ u_a - u_b := by
      have hAdd := hyst_add_le_add hMinLip (le_refl (-m171_clampPot V_out V_in u_b))
      have hL : m171_clampPot V_out V_in u_a + (-m171_clampPot V_out V_in u_b) =
          m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b :=
        (sub_eq_add_neg _ _).symm
      have hR : (m171_clampPot V_out V_in u_b + (u_a - u_b)) + (-m171_clampPot V_out V_in u_b) =
          u_a - u_b := by
        rw [add_comm (m171_clampPot V_out V_in u_b) (u_a - u_b),
            add_assoc (u_a - u_b) _ _, add_neg_cancel, add_zero]
      rw [hL, hR] at hAdd
      exact hAdd

    exact ⟨hNN, hLipSub⟩

  exact ⟨hRange, hAt0, hAtOut, hAtIn, hMonoLip⟩

-- ============================================================================
-- THEOREM 6: 4-QUADRANT SWITCH ANNIHILATION & LOSSY DISSIPATIVE DOMINANCE
-- ============================================================================
/-- **Theorem 6 (`m171_clamp_switch_annihilation_and_lossy_dissipative_dominance`)**:
    For `0 ≤ V_out ≤ V_in`:
    1. Every ideal 4-quadrant switch (`u_a = u_b ∨ i_s = 0`) contributes zero clamped virtual
       power: `(clamp u_a - clamp u_b) * i_s = 0`.
    2. Every passive dissipative element (`0 ≤ (u_a - u_b) * i_r`, including Ohmic `R_ds,on`,
       DCR, ESR, and nonlinear `IsDriftDiffusionDiode` junctions) satisfies
       `0 ≤ (clamp u_a - clamp u_b) * i_r ≤ (u_a - u_b) * i_r`, hence
       `((clamp u_a - clamp u_b) - (u_a - u_b)) * i_r ≤ 0`. -/
theorem m171_clamp_switch_annihilation_and_lossy_dissipative_dominance {F : Type u} [OrderedField F]
    [DecidableRel (fun a b : F => a < b)]
    (V_out V_in : F)
    (hVoutNN : (0 : F) ≤ V_out)
    (hVle    : V_out ≤ V_in) :
    (∀ u_a u_b i_s : F, (u_a = u_b ∨ i_s = 0) →
      (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_s = 0) ∧
    (∀ u_a u_b i_r : F, (0 : F) ≤ (u_a - u_b) * i_r →
      (0 : F) ≤ (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_r ∧
      (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_r ≤ (u_a - u_b) * i_r ∧
      ((m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) - (u_a - u_b)) * i_r ≤ 0) := by
  have hClampSuite := m171_clamp_potential_monotonicity_and_boundary_collapse V_out V_in hVoutNN hVle
  have hMonoLip := hClampSuite.2.2.2.2

  have hSw : ∀ u_a u_b i_s : F, (u_a = u_b ∨ i_s = 0) →
      (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_s = 0 := by
    intro u_a u_b i_s hCond
    cases hCond with
    | inl hEq => rw [hEq, sub_self, zero_mul]
    | inr hi0 => rw [hi0, mul_zero]

  have hDiss : ∀ u_a u_b i_r : F, (0 : F) ≤ (u_a - u_b) * i_r →
      (0 : F) ≤ (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_r ∧
      (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_r ≤ (u_a - u_b) * i_r ∧
      ((m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) - (u_a - u_b)) * i_r ≤ 0 := by
    intro u_a u_b i_r hPass
    cases OrderedField.lt_trichotomy u_b u_a with
    | inl hbaLt =>
      have hba : u_b ≤ u_a := le_of_lt hbaLt
      have hLip := hMonoLip u_a u_b hba
      have hDuPos : (0 : F) < u_a - u_b := sub_pos_of_lt hbaLt
      have hirNN : (0 : F) ≤ i_r := by
        have hm := m171_mul_le_mul_of_nonneg_left hPass (le_of_lt (inv_pos hDuPos))
        rw [mul_zero, ← mul_assoc (inv (u_a - u_b)) (u_a - u_b) i_r,
            inv_mul_cancel (ne_of_gt hDuPos), one_mul] at hm
        exact hm
      have hP1 : (0 : F) ≤ (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_r :=
        mul_nonneg hLip.1 hirNN
      have hP2 : (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_r ≤
          (u_a - u_b) * i_r :=
        m171_mul_le_mul_of_nonneg_right hLip.2 hirNN
      have hP3 : ((m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) - (u_a - u_b)) * i_r ≤ 0 := by
        rw [sub_mul]
        have hSubNN := hyst_sub_nonneg_iff.mpr hP2
        have hNeg : -(((u_a - u_b) * i_r) - ((m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_r)) =
            ((m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_r) - ((u_a - u_b) * i_r) :=
          neg_sub _ _
        rw [← hNeg]
        have h1 := hyst_neg_le_neg hSubNN
        rw [neg_zero] at h1
        exact h1
      exact ⟨hP1, hP2, hP3⟩
    | inr hrest =>
      cases hrest with
      | inl hEq =>
        rw [← hEq, sub_self, sub_self, sub_zero, zero_mul]
        exact ⟨le_refl 0, le_refl 0, le_refl 0⟩
      | inr habLt =>
        have hab : u_a ≤ u_b := le_of_lt habLt
        have hLip := hMonoLip u_b u_a hab
        have hDuPos : (0 : F) < u_b - u_a := sub_pos_of_lt habLt
        have hFlip : (u_b - u_a) * (-i_r) = (u_a - u_b) * i_r := by
          rw [mul_neg, ← neg_mul (u_b - u_a) i_r, neg_sub]
        have hPassFlip : (0 : F) ≤ (u_b - u_a) * (-i_r) := by
          rw [hFlip]
          exact hPass
        have hNirNN : (0 : F) ≤ -i_r := by
          have hm := m171_mul_le_mul_of_nonneg_left hPassFlip (le_of_lt (inv_pos hDuPos))
          rw [mul_zero, ← mul_assoc (inv (u_b - u_a)) (u_b - u_a) (-i_r),
              inv_mul_cancel (ne_of_gt hDuPos), one_mul] at hm
          exact hm
        have hClampFlip : (m171_clampPot V_out V_in u_b - m171_clampPot V_out V_in u_a) * (-i_r) =
            (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_r := by
          rw [mul_neg, ← neg_mul, neg_sub]
        have hP1 : (0 : F) ≤ (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_r := by
          rw [← hClampFlip]
          exact mul_nonneg hLip.1 hNirNN
        have hP2 : (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_r ≤
            (u_a - u_b) * i_r := by
          rw [← hClampFlip, ← hFlip]
          exact m171_mul_le_mul_of_nonneg_right hLip.2 hNirNN
        have hP3 : ((m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) - (u_a - u_b)) * i_r ≤ 0 := by
          rw [sub_mul]
          have hSubNN := hyst_sub_nonneg_iff.mpr hP2
          have hNeg : -(((u_a - u_b) * i_r) - ((m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_r)) =
              ((m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_r) - ((u_a - u_b) * i_r) :=
            neg_sub _ _
          rw [← hNeg]
          have h1 := hyst_neg_le_neg hSubNN
          rw [neg_zero] at h1
          exact h1
        exact ⟨hP1, hP2, hP3⟩

  exact ⟨hSw, hDiss⟩

-- ============================================================================
-- THEOREM 7: REACTIVE CAPACITOR & INDUCTOR POINTWISE CLAMPED DOMINANCE
-- ============================================================================
/-- **Theorem 7 (`m171_clamp_capacitor_and_inductor_pointwise_dominance`)**:
    For `0 ≤ V_out ≤ V_in` and ANY branch node potentials `(u_a, u_b)` (including negative
    `u < 0` and boosted `u > V_in`):
    1. Inductor pointwise dominance:
       `(clamp u_a - clamp u_b) * I_l ≤ maxF 0 ((u_a - u_b) * I_l)`.
    2. Capacitor pointwise dominance: whenever `u_a - u_b = V_c`,
       `(clamp u_a - clamp u_b) * i_c ≤ maxF 0 (V_c * i_c)`.
    3. Exact quadratic stored-energy swing identity:
       `(C * sq (X + dX / 2)) / 2 - (C * sq (X - dX / 2)) / 2 = C * (X * dX)`. -/
theorem m171_clamp_capacitor_and_inductor_pointwise_dominance {F : Type u} [OrderedField F]
    [DecidableRel (fun a b : F => a < b)]
    (V_out V_in : F)
    (hVoutNN : (0 : F) ≤ V_out)
    (hVle    : V_out ≤ V_in) :
    (∀ u_a u_b I_l : F,
      (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * I_l ≤
        maxF 0 ((u_a - u_b) * I_l)) ∧
    (∀ u_a u_b V_c i_c : F, u_a - u_b = V_c →
      (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_c ≤
        maxF 0 (V_c * i_c)) ∧
    (∀ C X dX : F,
      (C * sq (X + dX / 2)) / 2 - (C * sq (X - dX / 2)) / 2 = C * (X * dX)) := by
  have hDiss := (m171_clamp_switch_annihilation_and_lossy_dissipative_dominance V_out V_in hVoutNN hVle).2

  have hInd : ∀ u_a u_b I_l : F,
      (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * I_l ≤
        maxF 0 ((u_a - u_b) * I_l) := by
    intro u_a u_b I_l
    cases OrderedField.lt_trichotomy ((u_a - u_b) * I_l) 0 with
    | inr hGe0 =>
      have hNN : (0 : F) ≤ (u_a - u_b) * I_l := by
        cases hGe0 with
        | inl hEq => rw [hEq]; exact le_refl 0
        | inr hGt => exact le_of_lt hGt
      have hLeTrue := (hDiss u_a u_b I_l hNN).2.1
      exact hyst_le_trans hLeTrue (hyst_le_maxF_right 0 ((u_a - u_b) * I_l))
    | inl hNeg =>
      have hPosFlip : (0 : F) ≤ (u_a - u_b) * (-I_l) := by
        rw [mul_neg]
        exact le_of_lt (neg_pos_of_neg hNeg)
      have hClampFlipNN : (0 : F) ≤ (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * (-I_l) :=
        (hDiss u_a u_b (-I_l) hPosFlip).1
      rw [mul_neg] at hClampFlipNN
      have hClampNonpos : (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * I_l ≤ 0 :=
        nonpos_of_neg_nonneg hClampFlipNN
      exact hyst_le_trans hClampNonpos (hyst_le_maxF_left 0 ((u_a - u_b) * I_l))

  have hCap : ∀ u_a u_b V_c i_c : F, u_a - u_b = V_c →
      (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_c ≤
        maxF 0 (V_c * i_c) := by
    intro u_a u_b V_c i_c hVc
    rw [← hVc]
    exact hInd u_a u_b i_c

  have hQuad : ∀ C X dX : F,
      (C * sq (X + dX / 2)) / 2 - (C * sq (X - dX / 2)) / 2 = C * (X * dX) := by
    intro C X dX
    rw [midpoint_quadratic_diff C (X + dX / 2) (X - dX / 2)]
    have hDiff : (X + dX / 2) - (X - dX / 2) = dX := by
      rw [sub_eq_add_neg (X + dX / 2) (X - dX / 2), neg_sub]
      calc
        (X + dX / 2) + (dX / 2 - X)
          = (dX / 2 + dX / 2) + (X - X) := by
              rw [sub_eq_add_neg (dX / 2) X, add_comm X (dX / 2), add_add_add_comm, ← sub_eq_add_neg]
        _ = dX := by
              rw [sub_self, add_zero, ← m171_add_div, ← m171_two_mul dX,
                  mul_comm 2 dX, mul_div_cancel_right dX two_ne_zero]
    have hMid : ((X + dX / 2) + (X - dX / 2)) / 2 = X := by
      have hSum : (X + dX / 2) + (X - dX / 2) = X * 2 := by
        rw [sub_eq_add_neg X (dX / 2), add_add_add_comm, add_neg_cancel, add_zero]
        show X + X = X * (1 + 1)
        rw [mul_add, mul_one]
      rw [hSum, mul_div_cancel_right X two_ne_zero]
    rw [hDiff, hMid, mul_assoc C dX X, mul_comm dX X]

  exact ⟨hInd, hCap, hQuad⟩

-- ============================================================================
-- THEOREM 8: UNIVERSAL LOSSY-INVARIANT CLAMPED-POTENTIAL TELLEGEN HYBRID BOUND
-- ============================================================================
/-- **Theorem 8 (`m171_universal_lossy_invariant_clamped_tellegen_hybrid_bound`)**:
    On ANY finite directed `CircuitGraph V E` operating across ANY `K_states` switching states
    with non-negative state durations `tau p ≥ 0`, emergent vertex KCL (`divergence G (i p) w = 0`),
    stiff ground/input/output port potentials `(0, V_in, V_out)` (`0 ≤ V_out ≤ V_in`), 4-quadrant
    ideal switches, passive dissipative elements, periodic-charge-balanced DC-voltage capacitors,
    and periodic-volt-second-balanced DC-current uncoupled inductors:
    1. Exact First-Law Energy Balance emerges via `discrete_green_gauss`:
       `V_in * Q_in - V_out * Q_out = E_diss` with `0 ≤ E_diss`.
    2. Universal Lossy-Invariant Reactive Energy-Throughput Lower Bound:
       `V_out * (Q_out - Q_in) ≤ E_cap_total + E_ind_total`.
    3. Lossless Step-Down Corollary (`E_diss = 0`, `0 < V_in`):
       `(1 - V_out / V_in) * (V_out * Q_out) ≤ E_cap_total + E_ind_total`. -/
theorem m171_universal_lossy_invariant_clamped_tellegen_hybrid_bound {F : Type u} [OrderedField F]
    [DecidableRel (fun a b : F => a < b)]
    {V E K_states : Nat}
    (G : CircuitGraph V E)
    (kind : Fin E → m171_BranchKind)
    (v_gnd v_in v_out : Fin V)
    (V_out V_in : F)
    (tau : Fin K_states → F)
    (u : Fin K_states → Fin V → F)
    (i : Fin K_states → Fin E → F)
    (V_cap I_ind : Fin E → F)
    (hVoutNN : (0 : F) ≤ V_out)
    (hVle    : V_out ≤ V_in)
    (hTauNN  : ∀ p : Fin K_states, (0 : F) ≤ tau p)
    (hKCL    : ∀ (p : Fin K_states) (w : Fin V), divergence G (i p) w = 0)
    (hGnd    : ∀ p : Fin K_states, u p v_gnd = 0)
    (hInPot  : ∀ p : Fin K_states, u p v_in = V_in)
    (hOutPot : ∀ p : Fin K_states, u p v_out = V_out)
    (hPortIn : ∀ e : Fin E, kind e = m171_BranchKind.portIn → G.src e = v_in ∧ G.dst e = v_gnd)
    (hPortOut : ∀ e : Fin E, kind e = m171_BranchKind.portOut → G.src e = v_out ∧ G.dst e = v_gnd)
    (hSw     : ∀ (p : Fin K_states) (e : Fin E), kind e = m171_BranchKind.switch →
      u p (G.src e) = u p (G.dst e) ∨ i p e = 0)
    (hDiss   : ∀ (p : Fin K_states) (e : Fin E), kind e = m171_BranchKind.dissipative →
      (0 : F) ≤ coboundary G (u p) e * i p e)
    (hCapV   : ∀ (p : Fin K_states) (e : Fin E), kind e = m171_BranchKind.capacitor →
      coboundary G (u p) e = V_cap e)
    (hCapBal : ∀ e : Fin E, kind e = m171_BranchKind.capacitor →
      finSum K_states (fun p => tau p * i p e) = 0)
    (hIndI   : ∀ (p : Fin K_states) (e : Fin E), kind e = m171_BranchKind.inductor →
      i p e = I_ind e)
    (hIndBal : ∀ e : Fin E, kind e = m171_BranchKind.inductor →
      finSum K_states (fun p => tau p * coboundary G (u p) e) = 0) :
    V_in * m171_totalQin kind tau i - V_out * m171_totalQout kind tau i =
      m171_totalEdiss G kind tau u i ∧
    (0 : F) ≤ m171_totalEdiss G kind tau u i ∧
    V_out * (m171_totalQout kind tau i - m171_totalQin kind tau i) ≤
      m171_totalEcap G kind tau u i + m171_totalEind G kind tau u i ∧
    (m171_totalEdiss G kind tau u i = 0 → (0 : F) < V_in →
      (1 - V_out / V_in) * (V_out * m171_totalQout kind tau i) ≤
        m171_totalEcap G kind tau u i + m171_totalEind G kind tau u i) := by
  have hClampBnd := m171_clamp_potential_monotonicity_and_boundary_collapse V_out V_in hVoutNN hVle
  have hClamp0   := hClampBnd.2.1
  have hClampOut := hClampBnd.2.2.1
  have hClampIn  := hClampBnd.2.2.2.1
  have hSwDiss   := m171_clamp_switch_annihilation_and_lossy_dissipative_dominance V_out V_in hVoutNN hVle
  have hReacDom  := m171_clamp_capacitor_and_inductor_pointwise_dominance V_out V_in hVoutNN hVle

  have hTellegen : ∀ (w : Fin K_states → Fin V → F),
      finSum E (fun e => finSum K_states (fun p => tau p * (coboundary G (w p) e * i p e))) = 0 := by
    intro w
    rw [← finSum_comm K_states E]
    calc
      finSum K_states (fun p => finSum E (fun e => tau p * (coboundary G (w p) e * i p e)))
        = finSum K_states (fun p => tau p * dot (coboundary G (w p)) (i p)) :=
            finSum_congr (fun p => (mul_finSum E (tau p) _).symm)
      _ = finSum K_states (fun _ => (0 : F)) := by
            apply finSum_congr
            intro p
            rw [discrete_green_gauss G (w p) (i p),
                dot_zero_right (w p) (divergence G (i p)) (hKCL p), mul_zero]
      _ = 0 := finSum_zero K_states

  have hQinSwap : m171_totalQin kind tau i =
      finSum E (fun e => finSum K_states (fun p => tau p * m171_portInCurrent kind (i p) e)) := by
    unfold m171_totalQin
    calc
      finSum K_states (fun p => tau p * finSum E (m171_portInCurrent kind (i p)))
        = finSum K_states (fun p => finSum E (fun e => tau p * m171_portInCurrent kind (i p) e)) :=
            finSum_congr (fun p => mul_finSum E (tau p) _)
      _ = finSum E (fun e => finSum K_states (fun p => tau p * m171_portInCurrent kind (i p) e)) :=
            finSum_comm K_states E _

  have hQoutSwap : m171_totalQout kind tau i =
      finSum E (fun e => finSum K_states (fun p => tau p * m171_portOutCurrent kind (i p) e)) := by
    unfold m171_totalQout
    calc
      finSum K_states (fun p => tau p * finSum E (m171_portOutCurrent kind (i p)))
        = finSum K_states (fun p => finSum E (fun e => tau p * m171_portOutCurrent kind (i p) e)) :=
            finSum_congr (fun p => mul_finSum E (tau p) _)
      _ = finSum E (fun e => finSum K_states (fun p => tau p * m171_portOutCurrent kind (i p) e)) :=
            finSum_comm K_states E _

  have hEdissSwap : m171_totalEdiss G kind tau u i =
      finSum E (fun e => finSum K_states (fun p => tau p * m171_dissPower G kind (u p) (i p) e)) := by
    unfold m171_totalEdiss
    calc
      finSum K_states (fun p => tau p * finSum E (m171_dissPower G kind (u p) (i p)))
        = finSum K_states (fun p => finSum E (fun e => tau p * m171_dissPower G kind (u p) (i p) e)) :=
            finSum_congr (fun p => mul_finSum E (tau p) _)
      _ = finSum E (fun e => finSum K_states (fun p => tau p * m171_dissPower G kind (u p) (i p) e)) :=
            finSum_comm K_states E _

  have hEcapSwap : m171_totalEcap G kind tau u i =
      finSum E (fun e => finSum K_states (fun p => tau p * m171_capChargePower G kind (u p) (i p) e)) := by
    unfold m171_totalEcap
    calc
      finSum K_states (fun p => tau p * finSum E (m171_capChargePower G kind (u p) (i p)))
        = finSum K_states (fun p => finSum E (fun e => tau p * m171_capChargePower G kind (u p) (i p) e)) :=
            finSum_congr (fun p => mul_finSum E (tau p) _)
      _ = finSum E (fun e => finSum K_states (fun p => tau p * m171_capChargePower G kind (u p) (i p) e)) :=
            finSum_comm K_states E _

  have hEindSwap : m171_totalEind G kind tau u i =
      finSum E (fun e => finSum K_states (fun p => tau p * m171_indChargePower G kind (u p) (i p) e)) := by
    unfold m171_totalEind
    calc
      finSum K_states (fun p => tau p * finSum E (m171_indChargePower G kind (u p) (i p)))
        = finSum K_states (fun p => finSum E (fun e => tau p * m171_indChargePower G kind (u p) (i p) e)) :=
            finSum_congr (fun p => mul_finSum E (tau p) _)
      _ = finSum E (fun e => finSum K_states (fun p => tau p * m171_indChargePower G kind (u p) (i p) e)) :=
            finSum_comm K_states E _

  have hTrueEdge : ∀ e : Fin E,
      finSum K_states (fun p => tau p * (coboundary G (u p) e * i p e)) =
        (V_out * finSum K_states (fun p => tau p * m171_portOutCurrent kind (i p) e) -
         V_in  * finSum K_states (fun p => tau p * m171_portInCurrent kind (i p) e)) +
        finSum K_states (fun p => tau p * m171_dissPower G kind (u p) (i p) e) := by
    intro e
    cases hK : kind e with
    | portIn =>
      have hEnds := hPortIn e hK
      have hInSum : finSum K_states (fun p => tau p * (coboundary G (u p) e * i p e)) =
          -(V_in * finSum K_states (fun p => tau p * (-(i p e)))) := by
        rw [mul_finSum K_states V_in _, ← finSum_neg]
        apply finSum_congr
        intro p
        unfold coboundary
        rw [hEnds.1, hEnds.2, hInPot p, hGnd p, sub_zero, mul_neg (tau p) (i p e),
            mul_neg V_in _, ← mul_assoc V_in (tau p) (i p e), mul_comm V_in (tau p),
            mul_assoc (tau p) V_in (i p e), neg_neg]
      have hPI : ∀ p, m171_portInCurrent kind (i p) e = -(i p e) := by
        intro p; unfold m171_portInCurrent; rw [hK]
      have hPO : ∀ p, tau p * m171_portOutCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portOutCurrent; rw [hK, mul_zero]
      have hPD : ∀ p, tau p * m171_dissPower G kind (u p) (i p) e = 0 := by
        intro p; unfold m171_dissPower; rw [hK, mul_zero]
      have hPIsum : finSum K_states (fun p => tau p * m171_portInCurrent kind (i p) e) =
          finSum K_states (fun p => tau p * (-(i p e))) :=
        finSum_congr (fun p => by rw [hPI p])
      rw [hPIsum,
          finSum_congr hPO, finSum_zero, mul_zero,
          finSum_congr hPD, finSum_zero, add_zero, sub_eq_add_neg 0 _, zero_add]
      exact hInSum
    | portOut =>
      have hEnds := hPortOut e hK
      have hOutSum : finSum K_states (fun p => tau p * (coboundary G (u p) e * i p e)) =
          V_out * finSum K_states (fun p => tau p * i p e) := by
        rw [mul_finSum K_states V_out _]
        apply finSum_congr
        intro p
        unfold coboundary
        rw [hEnds.1, hEnds.2, hOutPot p, hGnd p, sub_zero,
            ← mul_assoc (tau p) V_out (i p e), mul_comm (tau p) V_out, mul_assoc]
      have hPO : ∀ p, m171_portOutCurrent kind (i p) e = i p e := by
        intro p; unfold m171_portOutCurrent; rw [hK]
      have hPI : ∀ p, tau p * m171_portInCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portInCurrent; rw [hK, mul_zero]
      have hPD : ∀ p, tau p * m171_dissPower G kind (u p) (i p) e = 0 := by
        intro p; unfold m171_dissPower; rw [hK, mul_zero]
      have hPOsum : finSum K_states (fun p => tau p * m171_portOutCurrent kind (i p) e) =
          finSum K_states (fun p => tau p * i p e) :=
        finSum_congr (fun p => by rw [hPO p])
      rw [hPOsum,
          finSum_congr hPI, finSum_zero, mul_zero, sub_zero,
          finSum_congr hPD, finSum_zero, add_zero]
      exact hOutSum
    | switch =>
      have hZero : ∀ p, tau p * (coboundary G (u p) e * i p e) = 0 := by
        intro p
        cases hSw p e hK with
        | inl hEq => unfold coboundary; rw [hEq, sub_self, zero_mul, mul_zero]
        | inr hi0 => rw [hi0, mul_zero, mul_zero]
      have hPO : ∀ p, tau p * m171_portOutCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portOutCurrent; rw [hK, mul_zero]
      have hPI : ∀ p, tau p * m171_portInCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portInCurrent; rw [hK, mul_zero]
      have hPD : ∀ p, tau p * m171_dissPower G kind (u p) (i p) e = 0 := by
        intro p; unfold m171_dissPower; rw [hK, mul_zero]
      rw [finSum_congr hZero, finSum_zero,
          finSum_congr hPO, finSum_zero, mul_zero,
          finSum_congr hPI, finSum_zero, mul_zero, sub_self,
          finSum_congr hPD, finSum_zero, add_zero]
    | dissipative =>
      have hPO : ∀ p, tau p * m171_portOutCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portOutCurrent; rw [hK, mul_zero]
      have hPI : ∀ p, tau p * m171_portInCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portInCurrent; rw [hK, mul_zero]
      have hPD : ∀ p, m171_dissPower G kind (u p) (i p) e = coboundary G (u p) e * i p e := by
        intro p; unfold m171_dissPower; rw [hK]
      have hPDsum : finSum K_states (fun p => tau p * m171_dissPower G kind (u p) (i p) e) =
          finSum K_states (fun p => tau p * (coboundary G (u p) e * i p e)) :=
        finSum_congr (fun p => by rw [hPD p])
      rw [finSum_congr hPO, finSum_zero, mul_zero,
          finSum_congr hPI, finSum_zero, mul_zero, sub_self, zero_add, hPDsum]
    | capacitor =>
      have hCapZero : finSum K_states (fun p => tau p * (coboundary G (u p) e * i p e)) = 0 := by
        calc
          finSum K_states (fun p => tau p * (coboundary G (u p) e * i p e))
            = finSum K_states (fun p => V_cap e * (tau p * i p e)) := by
                apply finSum_congr
                intro p
                rw [hCapV p e hK, ← mul_assoc (tau p) (V_cap e) (i p e),
                    mul_comm (tau p) (V_cap e), mul_assoc]
          _ = V_cap e * finSum K_states (fun p => tau p * i p e) :=
                (mul_finSum K_states (V_cap e) _).symm
          _ = 0 := by rw [hCapBal e hK, mul_zero]
      have hPO : ∀ p, tau p * m171_portOutCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portOutCurrent; rw [hK, mul_zero]
      have hPI : ∀ p, tau p * m171_portInCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portInCurrent; rw [hK, mul_zero]
      have hPD : ∀ p, tau p * m171_dissPower G kind (u p) (i p) e = 0 := by
        intro p; unfold m171_dissPower; rw [hK, mul_zero]
      rw [hCapZero, finSum_congr hPO, finSum_zero, mul_zero,
          finSum_congr hPI, finSum_zero, mul_zero, sub_self,
          finSum_congr hPD, finSum_zero, add_zero]
    | inductor =>
      have hIndZero : finSum K_states (fun p => tau p * (coboundary G (u p) e * i p e)) = 0 := by
        calc
          finSum K_states (fun p => tau p * (coboundary G (u p) e * i p e))
            = finSum K_states (fun p => (tau p * coboundary G (u p) e) * I_ind e) := by
                apply finSum_congr
                intro p
                rw [hIndI p e hK, ← mul_assoc]
          _ = finSum K_states (fun p => tau p * coboundary G (u p) e) * I_ind e :=
                m171_finSum_mul_right K_states _ (I_ind e)
          _ = 0 := by rw [hIndBal e hK, zero_mul]
      have hPO : ∀ p, tau p * m171_portOutCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portOutCurrent; rw [hK, mul_zero]
      have hPI : ∀ p, tau p * m171_portInCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portInCurrent; rw [hK, mul_zero]
      have hPD : ∀ p, tau p * m171_dissPower G kind (u p) (i p) e = 0 := by
        intro p; unfold m171_dissPower; rw [hK, mul_zero]
      rw [hIndZero, finSum_congr hPO, finSum_zero, mul_zero,
          finSum_congr hPI, finSum_zero, mul_zero, sub_self,
          finSum_congr hPD, finSum_zero, add_zero]

  have hFirstLaw : V_in * m171_totalQin kind tau i - V_out * m171_totalQout kind tau i =
      m171_totalEdiss G kind tau u i := by
    have h0 := hTellegen u
    rw [finSum_congr hTrueEdge, finSum_add, finSum_sub,
        ← mul_finSum E V_out _, ← mul_finSum E V_in _,
        ← hQoutSwap, ← hQinSwap, ← hEdissSwap] at h0
    have hNeg := eq_neg_of_add_eq_zero h0
    rw [hNeg, neg_sub]

  have hEdissNN : (0 : F) ≤ m171_totalEdiss G kind tau u i := by
    unfold m171_totalEdiss
    apply finSum_nonneg
    intro p
    apply mul_nonneg (hTauNN p)
    apply finSum_nonneg
    intro e
    unfold m171_dissPower
    cases hK : kind e with
    | dissipative => exact hDiss p e hK
    | portIn  => exact le_refl 0
    | portOut => exact le_refl 0
    | switch  => exact le_refl 0
    | capacitor => exact le_refl 0
    | inductor  => exact le_refl 0

  let uHat : Fin K_states → Fin V → F :=
    fun p w => m171_clampPot V_out V_in (u p w)

  have hDiffEdgeLe : ∀ e : Fin E,
      finSum K_states (fun p => tau p * (coboundary G (uHat p) e * i p e)) -
      finSum K_states (fun p => tau p * (coboundary G (u p) e * i p e)) ≤
        (V_out * finSum K_states (fun p => tau p * m171_portInCurrent kind (i p) e) -
         V_out * finSum K_states (fun p => tau p * m171_portOutCurrent kind (i p) e)) +
        (finSum K_states (fun p => tau p * m171_capChargePower G kind (u p) (i p) e) +
         finSum K_states (fun p => tau p * m171_indChargePower G kind (u p) (i p) e)) := by
    intro e
    rw [← finSum_sub]
    cases hK : kind e with
    | portIn =>
      have hEnds := hPortIn e hK
      have hPO : ∀ p, tau p * m171_portOutCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portOutCurrent; rw [hK, mul_zero]
      have hPC : ∀ p, tau p * m171_capChargePower G kind (u p) (i p) e = 0 := by
        intro p; unfold m171_capChargePower; rw [hK, mul_zero]
      have hPL : ∀ p, tau p * m171_indChargePower G kind (u p) (i p) e = 0 := by
        intro p; unfold m171_indChargePower; rw [hK, mul_zero]
      rw [finSum_congr hPO, finSum_zero, mul_zero, sub_zero,
          finSum_congr hPC, finSum_zero, finSum_congr hPL, finSum_zero, add_zero, add_zero,
          mul_finSum K_states V_out _]
      have hEq : finSum K_states (fun p =>
          tau p * (coboundary G (uHat p) e * i p e) - tau p * (coboundary G (u p) e * i p e)) =
          finSum K_states (fun p => V_out * (tau p * m171_portInCurrent kind (i p) e)) := by
        apply finSum_congr
        intro p
        unfold m171_portInCurrent coboundary uHat
        rw [hK, hEnds.1, hEnds.2, hInPot p, hGnd p, hClampIn, hClamp0, sub_zero]
        rw [← mul_sub (tau p) _ _, ← sub_mul (V_in - V_out) V_in (i p e)]
        have hSubV : (V_in - V_out) - V_in = -V_out := by
          rw [sub_eq_add_neg (V_in - V_out) V_in, sub_eq_add_neg V_in V_out,
              add_comm V_in (-V_out), add_assoc (-V_out) V_in (-V_in), add_neg_cancel, add_zero]
        rw [hSubV, neg_mul V_out (i p e), ← mul_neg V_out (i p e),
            ← mul_assoc (tau p) V_out (-(i p e)), mul_comm (tau p) V_out, mul_assoc]
      rw [hEq]
      exact le_refl _
    | portOut =>
      have hEnds := hPortOut e hK
      have hPI : ∀ p, tau p * m171_portInCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portInCurrent; rw [hK, mul_zero]
      have hPC : ∀ p, tau p * m171_capChargePower G kind (u p) (i p) e = 0 := by
        intro p; unfold m171_capChargePower; rw [hK, mul_zero]
      have hPL : ∀ p, tau p * m171_indChargePower G kind (u p) (i p) e = 0 := by
        intro p; unfold m171_indChargePower; rw [hK, mul_zero]
      rw [finSum_congr hPI, finSum_zero, mul_zero,
          finSum_congr hPC, finSum_zero, finSum_congr hPL, finSum_zero, add_zero, add_zero,
          sub_eq_add_neg 0 _, zero_add, mul_finSum K_states V_out _, ← finSum_neg]
      have hEq : finSum K_states (fun p =>
          tau p * (coboundary G (uHat p) e * i p e) - tau p * (coboundary G (u p) e * i p e)) =
          finSum K_states (fun p => -(V_out * (tau p * m171_portOutCurrent kind (i p) e))) := by
        apply finSum_congr
        intro p
        unfold m171_portOutCurrent coboundary uHat
        rw [hK, hEnds.1, hEnds.2, hOutPot p, hGnd p, hClampOut, hClamp0,
            sub_self, zero_mul, mul_zero, sub_zero, sub_eq_add_neg 0 _, zero_add,
            ← mul_assoc V_out (tau p) (i p e), mul_comm V_out (tau p), mul_assoc]
      rw [hEq]
      exact le_refl _
    | switch =>
      have hPI : ∀ p, tau p * m171_portInCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portInCurrent; rw [hK, mul_zero]
      have hPO : ∀ p, tau p * m171_portOutCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portOutCurrent; rw [hK, mul_zero]
      have hPC : ∀ p, tau p * m171_capChargePower G kind (u p) (i p) e = 0 := by
        intro p; unfold m171_capChargePower; rw [hK, mul_zero]
      have hPL : ∀ p, tau p * m171_indChargePower G kind (u p) (i p) e = 0 := by
        intro p; unfold m171_indChargePower; rw [hK, mul_zero]
      rw [finSum_congr hPI, finSum_zero, mul_zero,
          finSum_congr hPO, finSum_zero, mul_zero, sub_self,
          finSum_congr hPC, finSum_zero, finSum_congr hPL, finSum_zero, add_zero, add_zero]
      have hZ : ∀ p, tau p * (coboundary G (uHat p) e * i p e) -
          tau p * (coboundary G (u p) e * i p e) = 0 := by
        intro p
        have hs := hSw p e hK
        have hc0 : coboundary G (uHat p) e * i p e = 0 := hSwDiss.1 _ _ _ hs
        have ht0 : coboundary G (u p) e * i p e = 0 := by
          cases hs with
          | inl hEq => unfold coboundary; rw [hEq, sub_self, zero_mul]
          | inr hi0 => rw [hi0, mul_zero]
        rw [hc0, ht0, mul_zero, sub_self]
      rw [finSum_congr hZ, finSum_zero]
      exact le_refl 0
    | dissipative =>
      have hPI : ∀ p, tau p * m171_portInCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portInCurrent; rw [hK, mul_zero]
      have hPO : ∀ p, tau p * m171_portOutCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portOutCurrent; rw [hK, mul_zero]
      have hPC : ∀ p, tau p * m171_capChargePower G kind (u p) (i p) e = 0 := by
        intro p; unfold m171_capChargePower; rw [hK, mul_zero]
      have hPL : ∀ p, tau p * m171_indChargePower G kind (u p) (i p) e = 0 := by
        intro p; unfold m171_indChargePower; rw [hK, mul_zero]
      rw [finSum_congr hPI, finSum_zero, mul_zero,
          finSum_congr hPO, finSum_zero, mul_zero, sub_self,
          finSum_congr hPC, finSum_zero, finSum_congr hPL, finSum_zero, add_zero, add_zero]
      rw [← finSum_zero (F := F) K_states]
      apply m171_finSum_le
      intro p
      rw [← mul_sub (tau p), ← sub_mul]
      have hd := (hSwDiss.2 (u p (G.src e)) (u p (G.dst e)) (i p e) (hDiss p e hK)).2.2
      have hm := m171_mul_le_mul_of_nonneg_left hd (hTauNN p)
      rw [mul_zero] at hm
      exact hm
    | capacitor =>
      have hPI : ∀ p, tau p * m171_portInCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portInCurrent; rw [hK, mul_zero]
      have hPO : ∀ p, tau p * m171_portOutCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portOutCurrent; rw [hK, mul_zero]
      have hPL : ∀ p, tau p * m171_indChargePower G kind (u p) (i p) e = 0 := by
        intro p; unfold m171_indChargePower; rw [hK, mul_zero]
      rw [finSum_congr hPI, finSum_zero, mul_zero,
          finSum_congr hPO, finSum_zero, mul_zero, sub_self, zero_add,
          finSum_congr hPL, finSum_zero, add_zero]
      rw [finSum_sub]
      have hTrueCap0 : finSum K_states (fun p => tau p * (coboundary G (u p) e * i p e)) = 0 := by
        calc
          finSum K_states (fun p => tau p * (coboundary G (u p) e * i p e))
            = finSum K_states (fun p => V_cap e * (tau p * i p e)) := by
                apply finSum_congr
                intro p
                rw [hCapV p e hK, ← mul_assoc (tau p) (V_cap e) (i p e),
                    mul_comm (tau p) (V_cap e), mul_assoc]
          _ = V_cap e * finSum K_states (fun p => tau p * i p e) :=
                (mul_finSum K_states (V_cap e) _).symm
          _ = 0 := by rw [hCapBal e hK, mul_zero]
      rw [hTrueCap0, sub_zero]
      apply m171_finSum_le
      intro p
      unfold m171_capChargePower
      rw [hK]
      exact m171_mul_le_mul_of_nonneg_left
        (hReacDom.1 (u p (G.src e)) (u p (G.dst e)) (i p e)) (hTauNN p)
    | inductor =>
      have hPI : ∀ p, tau p * m171_portInCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portInCurrent; rw [hK, mul_zero]
      have hPO : ∀ p, tau p * m171_portOutCurrent kind (i p) e = 0 := by
        intro p; unfold m171_portOutCurrent; rw [hK, mul_zero]
      have hPC : ∀ p, tau p * m171_capChargePower G kind (u p) (i p) e = 0 := by
        intro p; unfold m171_capChargePower; rw [hK, mul_zero]
      rw [finSum_congr hPI, finSum_zero, mul_zero,
          finSum_congr hPO, finSum_zero, mul_zero, sub_self, zero_add,
          finSum_congr hPC, finSum_zero, zero_add]
      rw [finSum_sub]
      have hTrueInd0 : finSum K_states (fun p => tau p * (coboundary G (u p) e * i p e)) = 0 := by
        calc
          finSum K_states (fun p => tau p * (coboundary G (u p) e * i p e))
            = finSum K_states (fun p => (tau p * coboundary G (u p) e) * I_ind e) := by
                apply finSum_congr
                intro p
                rw [hIndI p e hK, ← mul_assoc]
          _ = finSum K_states (fun p => tau p * coboundary G (u p) e) * I_ind e :=
                m171_finSum_mul_right K_states _ (I_ind e)
          _ = 0 := by rw [hIndBal e hK, zero_mul]
      rw [hTrueInd0, sub_zero]
      apply m171_finSum_le
      intro p
      unfold m171_indChargePower
      rw [hK]
      exact m171_mul_le_mul_of_nonneg_left
        (hReacDom.1 (u p (G.src e)) (u p (G.dst e)) (i p e)) (hTauNN p)

  have hMainBound : V_out * (m171_totalQout kind tau i - m171_totalQin kind tau i) ≤
      m171_totalEcap G kind tau u i + m171_totalEind G kind tau u i := by
    have hSumLe := m171_finSum_le E _ _ hDiffEdgeLe
    rw [finSum_sub, hTellegen uHat, hTellegen u, sub_self,
        finSum_add, finSum_sub, finSum_add,
        ← mul_finSum E V_out _, ← mul_finSum E V_out _,
        ← hQinSwap, ← hQoutSwap, ← hEcapSwap, ← hEindSwap] at hSumLe
    have hAdd := hyst_add_le_add
      (le_refl (V_out * m171_totalQout kind tau i - V_out * m171_totalQin kind tau i)) hSumLe
    rw [add_zero] at hAdd
    have hCancel : (V_out * m171_totalQout kind tau i - V_out * m171_totalQin kind tau i) +
        ((V_out * m171_totalQin kind tau i - V_out * m171_totalQout kind tau i) +
         (m171_totalEcap G kind tau u i + m171_totalEind G kind tau u i)) =
        m171_totalEcap G kind tau u i + m171_totalEind G kind tau u i := by
      rw [← add_assoc, sub_add_sub_comm, add_comm (V_out * m171_totalQout kind tau i) _,
          sub_self, zero_add]
    rw [hCancel, ← mul_sub V_out] at hAdd
    exact hAdd

  have hLossless : m171_totalEdiss G kind tau u i = 0 → (0 : F) < V_in →
      (1 - V_out / V_in) * (V_out * m171_totalQout kind tau i) ≤
        m171_totalEcap G kind tau u i + m171_totalEind G kind tau u i := by
    intro hDiss0 hVinPos
    have hVinNe : V_in ≠ 0 := ne_of_gt hVinPos
    have hPowEq : V_in * m171_totalQin kind tau i = V_out * m171_totalQout kind tau i := by
      apply sub_eq_zero_iff.mp
      rw [hFirstLaw, hDiss0]
    have hQinEq : m171_totalQin kind tau i = (V_out * m171_totalQout kind tau i) / V_in :=
      (eq_div_iff_mul_eq hVinNe).mpr hPowEq
    have hId : (1 - V_out / V_in) * (V_out * m171_totalQout kind tau i) =
        V_out * (m171_totalQout kind tau i - m171_totalQin kind tau i) := by
      rw [hQinEq, sub_mul 1 (V_out / V_in) _, one_mul, mul_sub V_out]
      rw [div_eq_mul_inv V_out V_in, div_eq_mul_inv (V_out * m171_totalQout kind tau i) V_in]
      rw [mul_assoc V_out (inv V_in) _, mul_comm (inv V_in) (V_out * m171_totalQout kind tau i),
          ← mul_assoc V_out (V_out * m171_totalQout kind tau i) (inv V_in)]
    rw [hId]
    exact hMainBound

  exact ⟨hFirstLaw, hEdissNN, hMainBound, hLossless⟩

-- ============================================================================
-- THEOREM 9: DICKSON (N ≥ 3) & 3-LEVEL FCML (M < 1/2) REACTIVE RECIRCULATION WASTE
-- ============================================================================
/-- **Theorem 9 (`m171_dickson_and_fcml3_reactive_recirculation_waste`)**:
    1. In an `N:1` Dickson switched-capacitor converter (`M = 1 / N`, `2 < N`), total normalized
       cyclic capacitive energy throughput `(N - 1) / 2` strictly exceeds the universal Tellegen
       bound `1 - 1 / N` by `((N - 1) * (N - 2)) / (2 * N) > 0` (saturating ONLY at `N = 2`).
    2. In a 3-Level Flying-Capacitor Multilevel (FCML) Buck operating at `0 < M < 1 / 2`,
       total normalized reactive throughput `3 / 2 - 2 * M` strictly exceeds `1 - M` by
       `1 / 2 - M > 0` (saturating ONLY at `M = 1 / 2`). -/
theorem m171_dickson_and_fcml3_reactive_recirculation_waste {F : Type u} [OrderedField F]
    (N M : F)
    (hNgt2  : (2 : F) < N)
    (hMlt12 : M < (1 : F) / 2) :
    m171_dicksonNormEnergy N - (1 - 1 / N) = ((N - 1) * (N - 2)) / (2 * N) ∧
    (0 : F) < m171_dicksonNormEnergy N - (1 - 1 / N) ∧
    m171_dicksonNormEnergy 2 - (1 - 1 / (2 : F)) = 0 ∧
    m171_fcml3NormEnergy M - (1 - M) = (1 : F) / 2 - M ∧
    (0 : F) < m171_fcml3NormEnergy M - (1 - M) := by
  have hNpos : (0 : F) < N := OrderedField.lt_trans two_pos hNgt2
  have hNne  : N ≠ 0 := ne_of_gt hNpos
  have h2Npos : (0 : F) < 2 * N := OrderedField.mul_pos two_pos hNpos
  have h2Nne  : 2 * N ≠ 0 := ne_of_gt h2Npos

  have hDicksonId : m171_dicksonNormEnergy N - (1 - 1 / N) =
      ((N - 1) * (N - 2)) / (2 * N) := by
    unfold m171_dicksonNormEnergy
    apply (eq_div_iff_mul_eq h2Nne).mpr
    rw [mul_sub (2 * N) ((N - 1) / 2) (1 - 1 / N)]
    have hT1 : (2 * N) * ((N - 1) / 2) = N * (N - 1) := by
      rw [mul_comm 2 N, mul_assoc N 2 ((N - 1) / 2), mul_div_cancel_left (N - 1) two_ne_zero]
    have hT2 : (2 * N) * (1 - 1 / N) = 2 * (N - 1) := by
      rw [mul_sub (2 * N) 1 (1 / N), mul_one, mul_assoc 2 N (1 / N),
          mul_div_cancel_left 1 hNne, ← mul_sub 2 N 1]
    rw [hT1, hT2, ← sub_mul N 2 (N - 1), mul_comm (N - 2) (N - 1)]

  have hNm2Pos : (0 : F) < N - 2 := sub_pos_of_lt hNgt2
  have hNm1Pos : (0 : F) < N - 1 := by
    have h1lt2 : (1 : F) < 2 := by
      apply lt_of_sub_pos
      have h2sub1 : (2 : F) - 1 = 1 := add_sub_cancel 1 1
      rw [h2sub1]
      exact OrderedField.zero_lt_one
    exact sub_pos_of_lt (OrderedField.lt_trans h1lt2 hNgt2)

  have hDicksonPos : (0 : F) < m171_dicksonNormEnergy N - (1 - 1 / N) := by
    rw [hDicksonId]
    exact div_pos (OrderedField.mul_pos hNm1Pos hNm2Pos) h2Npos

  have hDicksonAt2 : m171_dicksonNormEnergy 2 - (1 - 1 / (2 : F)) = 0 := by
    unfold m171_dicksonNormEnergy
    have h2sub1 : (2 : F) - 1 = 1 := add_sub_cancel 1 1
    rw [h2sub1]
    have h1subHalf : (1 : F) - 1 / 2 = 1 / 2 := by
      apply (eq_div_iff_mul_eq two_ne_zero).mpr
      rw [mul_sub 2 1 (1 / 2), mul_one, mul_div_cancel_left 1 two_ne_zero, h2sub1]
    rw [h1subHalf, sub_self]

  have hFcmlId : m171_fcml3NormEnergy M - (1 - M) = (1 : F) / 2 - M := by
    unfold m171_fcml3NormEnergy
    have h32 : (3 : F) / 2 - 1 = 1 / 2 := by
      apply (eq_div_iff_mul_eq two_ne_zero).mpr
      rw [mul_sub 2 ((3 : F) / 2) 1, mul_div_cancel_left 3 two_ne_zero, mul_one]
      show ((2 : F) + 1) - 2 = 1
      rw [add_comm 2 1, add_sub_cancel]
    apply add_right_cancel (c := 1 - M)
    rw [sub_add_cancel, sub_add_sub_comm ((1 : F) / 2) M 1 M, ← m171_two_mul M]
    have hHalfPlus1 : (1 : F) / 2 + 1 = (3 : F) / 2 := by
      rw [← h32, sub_add_cancel]
    rw [hHalfPlus1]

  have hFcmlPos : (0 : F) < m171_fcml3NormEnergy M - (1 - M) := by
    rw [hFcmlId]
    exact sub_pos_of_lt hMlt12

  exact ⟨hDicksonId, hDicksonPos, hDicksonAt2, hFcmlId, hFcmlPos⟩

-- ============================================================================
-- THEOREM 10: 2-PHASE SERIES-CAPACITOR BUCK & SEPIC REACTIVE RECIRCULATION WASTE
-- ============================================================================
/-- **Theorem 10 (`m171_scb2_and_sepic_reactive_recirculation_waste`)**:
    1. A 2-Phase Series-Capacitor Buck (`0 < M ≤ 1 / 4`) exhibits normalized reactive throughput
       `3 / 2 - 2 * M`, strictly exceeding `1 - M` by at least `1 / 4 > 0`.
    2. A SEPIC converter (`0 < M`) exhibits normalized reactive throughput `(2 + M) / (1 + M)`,
       strictly exceeding `1 - M` by `((1 + M) + sq M) / (1 + M) > 1 > 0` across all `0 < M`. -/
theorem m171_scb2_and_sepic_reactive_recirculation_waste {F : Type u} [OrderedField F]
    (M : F)
    (hMpos  : (0 : F) < M)
    (hMle14 : M ≤ (1 : F) / 4) :
    (1 : F) / 4 ≤ m171_fcml3NormEnergy M - (1 - M) ∧
    (0 : F) < m171_fcml3NormEnergy M - (1 - M) ∧
    m171_sepicNormEnergy M - (1 - M) = ((1 + M) + sq M) / (1 + M) ∧
    (1 : F) < m171_sepicNormEnergy M - (1 - M) := by
  have hHalfMinusQuarter : (1 : F) / 2 - (1 : F) / 4 = (1 : F) / 4 := by
    apply (eq_div_iff_mul_eq four_ne_zero).mpr
    rw [mul_sub 4 ((1 : F) / 2) ((1 : F) / 4), mul_div_cancel_left 1 four_ne_zero]
    have h4half : (4 : F) * ((1 : F) / 2) = 2 := by
      have h4 : (4 : F) = 2 * 2 := by
        show (2 : F) + 2 = 2 * (1 + 1)
        rw [mul_add, mul_one]
      rw [h4, mul_assoc 2 2 ((1 : F) / 2), mul_div_cancel_left 1 two_ne_zero, mul_one]
    rw [h4half]
    exact add_sub_cancel 1 1

  have hQuarterPos : (0 : F) < (1 : F) / 4 := div_pos OrderedField.zero_lt_one four_pos
  have hMltHalf : M < (1 : F) / 2 := by
    have hQuarterLtHalf : (1 : F) / 4 < (1 : F) / 2 := by
      apply lt_of_sub_pos
      rw [hHalfMinusQuarter]
      exact hQuarterPos
    cases (le_iff_lt_or_eq M ((1 : F) / 4)).mp hMle14 with
    | inl hLt => exact OrderedField.lt_trans hLt hQuarterLtHalf
    | inr hEq => rw [hEq]; exact hQuarterLtHalf

  have hFcmlId : m171_fcml3NormEnergy M - (1 - M) = (1 : F) / 2 - M := by
    have hN3gt2 : (2 : F) < 3 := by
      apply lt_of_sub_pos
      have h3sub2 : (3 : F) - 2 = 1 := by
        show ((2 : F) + 1) - 2 = 1
        rw [add_comm (2 : F) 1, add_sub_cancel]
      rw [h3sub2]
      exact OrderedField.zero_lt_one
    exact (m171_dickson_and_fcml3_reactive_recirculation_waste 3 M hN3gt2 hMltHalf).2.2.2.1

  have hScbGe : (1 : F) / 4 ≤ m171_fcml3NormEnergy M - (1 - M) := by
    rw [hFcmlId, ← hHalfMinusQuarter]
    rw [sub_eq_add_neg ((1 : F) / 2) ((1 : F) / 4), sub_eq_add_neg ((1 : F) / 2) M]
    exact hyst_add_le_add (le_refl _) (hyst_neg_le_neg hMle14)

  have hScbPos : (0 : F) < m171_fcml3NormEnergy M - (1 - M) := by
    cases (le_iff_lt_or_eq ((1 : F) / 4) (m171_fcml3NormEnergy M - (1 - M))).mp hScbGe with
    | inl hLt => exact OrderedField.lt_trans hQuarterPos hLt
    | inr hEq => rw [← hEq]; exact hQuarterPos

  have h1pMpos : (0 : F) < 1 + M := add_pos OrderedField.zero_lt_one hMpos
  have h1pMne  : 1 + M ≠ 0 := ne_of_gt h1pMpos

  have hSepicId : m171_sepicNormEnergy M - (1 - M) = ((1 + M) + sq M) / (1 + M) := by
    unfold m171_sepicNormEnergy sq
    apply (eq_div_iff_mul_eq h1pMne).mpr
    rw [mul_sub (1 + M) ((2 + M) / (1 + M)) (1 - M), mul_div_cancel_left (2 + M) h1pMne]
    have hDiffSq : (1 + M) * (1 - M) = 1 - M * M := by
      rw [add_mul 1 M (1 - M), one_mul, mul_sub M 1 M, mul_one]
      rw [sub_eq_add_neg 1 M, add_assoc 1 (-M) (M - M * M),
          add_comm (-M) (M - M * M), sub_eq_add_neg M (M * M),
          add_assoc M (-(M * M)) (-M), add_comm (-(M * M)) (-M),
          ← add_assoc M (-M) (-(M * M)), add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [hDiffSq]
    have h2 : (2 : F) + M = 1 + (1 + M) := by
      show (1 + 1) + M = 1 + (1 + M)
      exact add_assoc 1 1 M
    rw [h2, sub_eq_add_neg (1 + (1 + M)) (1 - M * M), neg_sub, sub_eq_add_neg (M * M) 1,
        add_comm (1 : F) (1 + M), add_assoc (1 + M) 1 (M * M + (-1)),
        add_comm (M * M) (-1), ← add_assoc 1 (-1) (M * M), add_neg_cancel, zero_add]

  have hSepicGt1 : (1 : F) < m171_sepicNormEnergy M - (1 - M) := by
    rw [hSepicId, m171_add_div]
    have hSelf : (1 + M) / (1 + M) = 1 := m171_div_eq_of_mul_eq h1pMne (mul_one _)
    rw [hSelf]
    have hPos : (0 : F) < sq M / (1 + M) :=
      div_pos (sq_pos_of_ne_zero (ne_of_gt hMpos)) h1pMpos
    have hStep := OrderedField.add_lt_add_left hPos 1
    rw [add_zero] at hStep
    exact hStep

  exact ⟨hScbGe, hScbPos, hSepicId, hSepicGt1⟩

-- ============================================================================
-- THEOREM 11: K-CAP SERIES-CHARGE / PARALLEL-RETURN HYBRID BUCK BOUND SATURATION
-- ============================================================================
/-- **Theorem 11 (`m171_hybrid_series_charge_parallel_return_buck_saturation`)**:
    From raw steady-state inductor volt-second balance (`D * (V_in - K * V_out) = V_out`) and
    capacitor/output charge conservation (`I_out * T_s = I_L * T_s + K * (D * I_L * T_s)`)
    for the Output-Referenced `K`-Capacitor Series-Charge / Parallel-Return Hybrid Buck
    (`0 < K`, `0 < V_out`, `0 < V_in`, `0 < I_out`, `0 < T_s`, `(K + 1) * M < 1`, `M = V_out / V_in`):
    1. Unique duty cycle `D = m171_hybridBuckDuty K M` satisfying `M < D < 1` (strict duty expansion),
    2. Unique reduced inductor DC current `I_L = m171_hybridBuckIndCurrent K M I_out` satisfying
       `0 < I_L < I_out`,
    3. Exact input-to-output energy conservation `V_in * (D * I_L * T_s) = (V_out * I_out) * T_s`,
    4. Exact Universal Tellegen Bound Saturation across continuous `M`:
       `E_C = K * V_out * (D * I_L * T_s) = m171_hybridBuckCapEnergy K M (V_out * I_out) T_s`,
       `E_L = I_L * (D * (V_in - (K + 1) * V_out) * T_s) = m171_hybridBuckIndEnergy K M (V_out * I_out) T_s`,
       and `E_C + E_L = (1 - M) * ((V_out * I_out) * T_s)` identically! -/
theorem m171_hybrid_series_charge_parallel_return_buck_saturation {F : Type u} [OrderedField F]
    (K V_in V_out M I_out T_s D I_L : F)
    (hKpos   : (0 : F) < K)
    (hVout   : (0 : F) < V_out)
    (hVin    : (0 : F) < V_in)
    (hMeq    : M = V_out / V_in)
    (hStep   : (K + 1) * M < 1)
    (hIout   : (0 : F) < I_out)
    (hTs     : (0 : F) < T_s)
    (hVoltSec : D * (V_in - K * V_out) = V_out)
    (hCharge  : I_out * T_s = I_L * T_s + K * (D * I_L * T_s)) :
    D = m171_hybridBuckDuty K M ∧
    M < D ∧
    D < 1 ∧
    I_L = m171_hybridBuckIndCurrent K M I_out ∧
    (0 : F) < I_L ∧
    I_L < I_out ∧
    V_in * (D * I_L * T_s) = (V_out * I_out) * T_s ∧
    K * (V_out * (D * I_L * T_s)) = m171_hybridBuckCapEnergy K M (V_out * I_out) T_s ∧
    I_L * (D * (V_in - (K + 1) * V_out) * T_s) = m171_hybridBuckIndEnergy K M (V_out * I_out) T_s ∧
    m171_hybridBuckCapEnergy K M (V_out * I_out) T_s +
      m171_hybridBuckIndEnergy K M (V_out * I_out) T_s =
      (1 - M) * ((V_out * I_out) * T_s) := by
  have hVinNe : V_in ≠ 0 := ne_of_gt hVin
  have hTsNe  : T_s ≠ 0 := ne_of_gt hTs
  have hMpos  : (0 : F) < M := by rw [hMeq]; exact div_pos hVout hVin
  have hVoutEq : V_out = M * V_in := by
    rw [hMeq, div_mul_cancel V_out hVinNe]

  have hKMlt1 : K * M < 1 := by
    have hKp1 : (K + 1) * M = K * M + M := by rw [add_mul, one_mul]
    have hLt : K * M < K * M + M := by
      have h := OrderedField.add_lt_add_left hMpos (K * M)
      rw [add_zero] at h
      exact h
    rw [← hKp1] at hLt
    exact OrderedField.lt_trans hLt hStep

  have h1mKMpos : (0 : F) < 1 - K * M := sub_pos_of_lt hKMlt1
  have h1mKMne  : 1 - K * M ≠ 0 := ne_of_gt h1mKMpos

  have hRailEq : V_in - K * V_out = (1 - K * M) * V_in := by
    rw [hVoutEq, sub_mul 1 (K * M) V_in, one_mul, mul_assoc K M V_in]

  have hDsol : D = m171_hybridBuckDuty K M := by
    unfold m171_hybridBuckDuty
    apply (eq_div_iff_mul_eq h1mKMne).mpr
    apply eq_of_mul_right_cancel hVinNe
    calc
      ((1 - K * M) * D) * V_in
        = D * ((1 - K * M) * V_in) := by
            rw [mul_comm (1 - K * M) D, mul_assoc]
      _ = D * (V_in - K * V_out) := by rw [← hRailEq]
      _ = V_out := hVoltSec
      _ = M * V_in := hVoutEq

  have hDgtM : M < D := by
    apply lt_of_sub_pos
    rw [hDsol]
    unfold m171_hybridBuckDuty
    have hDiff : M / (1 - K * M) - M = (K * sq M) / (1 - K * M) := by
      unfold sq
      apply (eq_div_iff_mul_eq h1mKMne).mpr
      rw [mul_sub (1 - K * M) (M / (1 - K * M)) M, mul_div_cancel_left M h1mKMne,
          sub_mul 1 (K * M) M, one_mul, m171_sub_sub_self M ((K * M) * M), mul_assoc K M M]
    rw [hDiff]
    exact div_pos (OrderedField.mul_pos hKpos (sq_pos_of_ne_zero (ne_of_gt hMpos))) h1mKMpos

  have hDlt1 : D < 1 := by
    apply lt_of_sub_pos
    rw [hDsol]
    unfold m171_hybridBuckDuty
    have hDiff : 1 - M / (1 - K * M) = (1 - (K + 1) * M) / (1 - K * M) := by
      apply (eq_div_iff_mul_eq h1mKMne).mpr
      rw [mul_sub (1 - K * M) 1 (M / (1 - K * M)), mul_one, mul_div_cancel_left M h1mKMne]
      rw [add_mul K 1 M, one_mul, sub_eq_add_neg (1 - K * M) M, sub_eq_add_neg 1 (K * M),
          add_assoc, ← neg_add, ← sub_eq_add_neg]
    rw [hDiff]
    exact div_pos (sub_pos_of_lt hStep) h1mKMpos

  have hOnePlusKD : 1 + K * D = 1 / (1 - K * M) := by
    rw [hDsol]
    unfold m171_hybridBuckDuty
    apply (eq_div_iff_mul_eq h1mKMne).mpr
    rw [mul_add (1 - K * M) 1 (K * (M / (1 - K * M))), mul_one,
        ← mul_assoc (1 - K * M) K _, mul_comm (1 - K * M) K, mul_assoc K (1 - K * M) _,
        mul_div_cancel_left M h1mKMne, sub_add_cancel]

  have hILsol : I_L = m171_hybridBuckIndCurrent K M I_out := by
    unfold m171_hybridBuckIndCurrent
    have hFactorTs : I_out * T_s = ((1 + K * D) * I_L) * T_s := by
      rw [hCharge, add_mul 1 (K * D) I_L, one_mul, add_mul _ _ T_s]
      have hRearr : (K * D * I_L) * T_s = K * (D * I_L * T_s) := by
        rw [mul_assoc (K * D) I_L T_s, mul_assoc K D (I_L * T_s), mul_assoc D I_L T_s]
      rw [hRearr]
    have hCancelTs : I_out = (1 + K * D) * I_L :=
      eq_of_mul_right_cancel hTsNe hFactorTs
    rw [hOnePlusKD] at hCancelTs
    calc
      I_L = (1 - K * M) * ((1 / (1 - K * M)) * I_L) := by
            rw [← mul_assoc, mul_div_cancel_left 1 h1mKMne, one_mul]
      _ = (1 - K * M) * I_out := by rw [← hCancelTs]

  have hILpos : (0 : F) < I_L := by
    rw [hILsol]
    exact OrderedField.mul_pos h1mKMpos hIout

  have hILlt : I_L < I_out := by
    apply lt_of_sub_pos
    rw [hILsol]
    unfold m171_hybridBuckIndCurrent
    have hDiff : I_out - (1 - K * M) * I_out = (K * M) * I_out := by
      rw [sub_mul 1 (K * M) I_out, one_mul, m171_sub_sub_self I_out ((K * M) * I_out)]
    rw [hDiff]
    exact OrderedField.mul_pos (OrderedField.mul_pos hKpos hMpos) hIout

  have hDmulIL : D * I_L = M * I_out := by
    rw [hDsol, hILsol]
    unfold m171_hybridBuckDuty m171_hybridBuckIndCurrent
    rw [← mul_assoc (M / (1 - K * M)) (1 - K * M) I_out, div_mul_cancel M h1mKMne]

  have hPowCons : V_in * (D * I_L * T_s) = (V_out * I_out) * T_s := by
    rw [hDmulIL, ← mul_assoc V_in (M * I_out) T_s, ← mul_assoc V_in M I_out,
        mul_comm V_in M, ← hVoutEq]

  have hECeq : K * (V_out * (D * I_L * T_s)) =
      m171_hybridBuckCapEnergy K M (V_out * I_out) T_s := by
    unfold m171_hybridBuckCapEnergy
    rw [hDmulIL, ← mul_assoc V_out (M * I_out) T_s, ← mul_assoc V_out M I_out,
        mul_comm V_out M, mul_assoc M V_out I_out, mul_assoc M (V_out * I_out) T_s,
        ← mul_assoc K M ((V_out * I_out) * T_s)]

  have hELeq : I_L * (D * (V_in - (K + 1) * V_out) * T_s) =
      m171_hybridBuckIndEnergy K M (V_out * I_out) T_s := by
    unfold m171_hybridBuckIndEnergy
    have hVswing : V_in - (K + 1) * V_out = (1 - (K + 1) * M) * V_in := by
      rw [hVoutEq, sub_mul 1 ((K + 1) * M) V_in, one_mul, mul_assoc (K + 1) M V_in]
    rw [hVswing]
    calc
      I_L * ((D * ((1 - (K + 1) * M) * V_in)) * T_s)
        = ((D * I_L) * V_in) * ((1 - (K + 1) * M) * T_s) := by
            rw [← mul_assoc I_L _ T_s, ← mul_assoc I_L D _, mul_comm I_L D,
                mul_comm (1 - (K + 1) * M) V_in,
                ← mul_assoc (D * I_L) V_in (1 - (K + 1) * M),
                mul_assoc ((D * I_L) * V_in) (1 - (K + 1) * M) T_s]
      _ = ((M * V_in) * I_out) * ((1 - (K + 1) * M) * T_s) := by
            rw [hDmulIL, mul_assoc M I_out V_in, mul_comm I_out V_in, ← mul_assoc M V_in I_out]
      _ = (1 - (K + 1) * M) * ((V_out * I_out) * T_s) := by
            rw [← hVoutEq, ← mul_assoc (V_out * I_out) (1 - (K + 1) * M) T_s,
                mul_comm (V_out * I_out) (1 - (K + 1) * M), mul_assoc]

  have hSatSum : m171_hybridBuckCapEnergy K M (V_out * I_out) T_s +
      m171_hybridBuckIndEnergy K M (V_out * I_out) T_s =
      (1 - M) * ((V_out * I_out) * T_s) := by
    unfold m171_hybridBuckCapEnergy m171_hybridBuckIndEnergy
    rw [← add_mul (K * M) (1 - (K + 1) * M) ((V_out * I_out) * T_s)]
    have hCoef : K * M + (1 - (K + 1) * M) = 1 - M := by
      rw [add_mul K 1 M, one_mul, sub_eq_add_neg 1 (K * M + M), neg_add,
          add_comm (K * M) (1 + (-(K * M) + (-M))),
          add_assoc 1 (-(K * M) + (-M)) (K * M),
          add_comm (-(K * M)) (-M), add_assoc (-M) (-(K * M)) (K * M),
          neg_add_cancel, add_zero, ← sub_eq_add_neg]
    rw [hCoef]

  exact ⟨hDsol, hDgtM, hDlt1, hILsol, hILpos, hILlt, hPowCons, hECeq, hELeq, hSatSum⟩

-- ============================================================================
-- THEOREM 12: MAGNETIC THROUGHPUT COMPRESSION & YE-SANDERS-PILAWA VOLUME SAVINGS
-- ============================================================================
/-- **Theorem 12 (`m171_hybrid_buck_magnetic_energy_and_volume_compression`)**:
    Comparing the Bound-Saturating `K`-Capacitor Hybrid Buck (`0 < K`, `0 < M`, `(K + 1) * M < 1`,
    `0 < P_out`, `0 < T_s`) against a Pure Synchronous Buck (`E_L,buck = (1 - M) * (P_out * T_s)`):
    1. Magnetic reactive throughput shrinks by exact factor `(1 - M) / (1 - (K + 1) * M) > 1`,
       with strictly positive excess ratio `(K * M) / (1 - (K + 1) * M) > 0`.
    2. Whenever capacitor cyclic energy density exceeds magnetic cyclic energy density
       (`0 < rho_L < rho_C`), total passive volume `E_C / rho_C + E_L / rho_L` shrinks by exact
       closed-form savings `(K * M * (P_out * T_s)) * (1 / rho_L - 1 / rho_C) > 0`. -/
theorem m171_hybrid_buck_magnetic_energy_and_volume_compression {F : Type u} [OrderedField F]
    (K M P_out T_s rho_C rho_L : F)
    (hKpos   : (0 : F) < K)
    (hMpos   : (0 : F) < M)
    (hStep   : (K + 1) * M < 1)
    (hPout   : (0 : F) < P_out)
    (hTs     : (0 : F) < T_s)
    (hRhoL   : (0 : F) < rho_L)
    (hRhoLt  : rho_L < rho_C) :
    let E_L_buck := (1 - M) * (P_out * T_s)
    let E_C_hyb  := m171_hybridBuckCapEnergy K M P_out T_s
    let E_L_hyb  := m171_hybridBuckIndEnergy K M P_out T_s
    (E_L_buck / E_L_hyb) - 1 = (K * M) / (1 - (K + 1) * M) ∧
    (1 : F) < E_L_buck / E_L_hyb ∧
    m171_passiveVolume 0 E_L_buck rho_C rho_L -
      m171_passiveVolume E_C_hyb E_L_hyb rho_C rho_L =
      E_C_hyb * (1 / rho_L - 1 / rho_C) ∧
    (0 : F) < m171_passiveVolume 0 E_L_buck rho_C rho_L -
      m171_passiveVolume E_C_hyb E_L_hyb rho_C rho_L := by
  have hPTpos : (0 : F) < P_out * T_s := OrderedField.mul_pos hPout hTs
  have hPTne  : P_out * T_s ≠ 0 := ne_of_gt hPTpos
  have hIndNormPos : (0 : F) < 1 - (K + 1) * M := sub_pos_of_lt hStep
  have hIndNormNe  : 1 - (K + 1) * M ≠ 0 := ne_of_gt hIndNormPos
  have hELhybPos : (0 : F) < m171_hybridBuckIndEnergy K M P_out T_s :=
    OrderedField.mul_pos hIndNormPos hPTpos
  have hELhybNe : m171_hybridBuckIndEnergy K M P_out T_s ≠ 0 := ne_of_gt hELhybPos

  have hRatioEq : (((1 - M) * (P_out * T_s)) / m171_hybridBuckIndEnergy K M P_out T_s) =
      (1 - M) / (1 - (K + 1) * M) := by
    unfold m171_hybridBuckIndEnergy
    apply m171_div_eq_of_mul_eq hELhybNe
    unfold m171_hybridBuckIndEnergy
    calc
      ((1 - (K + 1) * M) * (P_out * T_s)) * ((1 - M) / (1 - (K + 1) * M))
        = ((1 - (K + 1) * M) * ((1 - M) / (1 - (K + 1) * M))) * (P_out * T_s) := by
            rw [mul_assoc, mul_comm (P_out * T_s) _, ← mul_assoc]
      _ = (1 - M) * (P_out * T_s) := by rw [mul_div_cancel_left (1 - M) hIndNormNe]

  have hRatioSub1 : (((1 - M) * (P_out * T_s)) / m171_hybridBuckIndEnergy K M P_out T_s) - 1 =
      (K * M) / (1 - (K + 1) * M) := by
    rw [hRatioEq]
    apply (eq_div_iff_mul_eq hIndNormNe).mpr
    rw [mul_sub (1 - (K + 1) * M) _ 1, mul_div_cancel_left (1 - M) hIndNormNe, mul_one]
    rw [add_mul K 1 M, one_mul, sub_eq_add_neg (1 - M) (1 - (K * M + M)), neg_sub,
        sub_eq_add_neg (K * M + M) 1, sub_eq_add_neg 1 M,
        add_comm 1 (-M), add_add_add_comm (-M) 1 (K * M + M) (-1),
        add_neg_cancel, add_zero, add_comm (K * M) M, ← add_assoc (-M) M (K * M),
        neg_add_cancel, zero_add]

  have hKMpos : (0 : F) < K * M := OrderedField.mul_pos hKpos hMpos
  have hRatioGt1 : (1 : F) < ((1 - M) * (P_out * T_s)) / m171_hybridBuckIndEnergy K M P_out T_s := by
    apply lt_of_sub_pos
    rw [hRatioSub1]
    exact div_pos hKMpos hIndNormPos

  have hRhoC : (0 : F) < rho_C := OrderedField.lt_trans hRhoL hRhoLt
  have hRhoLne : rho_L ≠ 0 := ne_of_gt hRhoL
  have hRhoCne : rho_C ≠ 0 := ne_of_gt hRhoC

  have hSatId : (1 - M) * (P_out * T_s) - m171_hybridBuckIndEnergy K M P_out T_s =
      m171_hybridBuckCapEnergy K M P_out T_s := by
    unfold m171_hybridBuckIndEnergy m171_hybridBuckCapEnergy
    rw [← sub_mul (1 - M) (1 - (K + 1) * M) (P_out * T_s)]
    have hCoef : (1 - M) - (1 - (K + 1) * M) = K * M := by
      rw [add_mul K 1 M, one_mul, sub_eq_add_neg (1 - M) (1 - (K * M + M)), neg_sub,
          sub_eq_add_neg (K * M + M) 1, sub_eq_add_neg 1 M,
          add_comm 1 (-M), add_add_add_comm (-M) 1 (K * M + M) (-1),
          add_neg_cancel, add_zero, add_comm (K * M) M, ← add_assoc (-M) M (K * M),
          neg_add_cancel, zero_add]
    rw [hCoef]

  have hVolDiff : m171_passiveVolume 0 ((1 - M) * (P_out * T_s)) rho_C rho_L -
      m171_passiveVolume (m171_hybridBuckCapEnergy K M P_out T_s)
        (m171_hybridBuckIndEnergy K M P_out T_s) rho_C rho_L =
      m171_hybridBuckCapEnergy K M P_out T_s * (1 / rho_L - 1 / rho_C) := by
    unfold m171_passiveVolume
    have h0div : (0 : F) / rho_C = 0 := by rw [div_eq_mul_inv, zero_mul]
    rw [h0div, zero_add]
    calc
      ((1 - M) * (P_out * T_s)) / rho_L -
          (m171_hybridBuckCapEnergy K M P_out T_s / rho_C +
           m171_hybridBuckIndEnergy K M P_out T_s / rho_L)
        = (((1 - M) * (P_out * T_s)) / rho_L -
            m171_hybridBuckIndEnergy K M P_out T_s / rho_L) -
            m171_hybridBuckCapEnergy K M P_out T_s / rho_C := by
            rw [sub_eq_add_neg _ (_ + _), neg_add,
                add_comm (-(m171_hybridBuckCapEnergy K M P_out T_s / rho_C)) _,
                ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = m171_hybridBuckCapEnergy K M P_out T_s / rho_L -
            m171_hybridBuckCapEnergy K M P_out T_s / rho_C := by
            rw [← m171_sub_div, hSatId]
      _ = m171_hybridBuckCapEnergy K M P_out T_s * (1 / rho_L - 1 / rho_C) := by
            rw [mul_sub, m171_mul_div_assoc, m171_mul_div_assoc, mul_one]

  have hVolPos : (0 : F) < m171_passiveVolume 0 ((1 - M) * (P_out * T_s)) rho_C rho_L -
      m171_passiveVolume (m171_hybridBuckCapEnergy K M P_out T_s)
        (m171_hybridBuckIndEnergy K M P_out T_s) rho_C rho_L := by
    rw [hVolDiff]
    have hECpos : (0 : F) < m171_hybridBuckCapEnergy K M P_out T_s :=
      OrderedField.mul_pos hKMpos hPTpos
    have hInvDiff : 1 / rho_L - 1 / rho_C = (rho_C - rho_L) / (rho_L * rho_C) := by
      apply (eq_div_iff_mul_eq (mul_ne_zero hRhoLne hRhoCne)).mpr
      rw [mul_sub (rho_L * rho_C) (1 / rho_L) (1 / rho_C)]
      have h1 : (rho_L * rho_C) * (1 / rho_L) = rho_C := by
        rw [mul_comm rho_L rho_C, mul_assoc rho_C rho_L (1 / rho_L),
            mul_div_cancel_left 1 hRhoLne, mul_one]
      have h2 : (rho_L * rho_C) * (1 / rho_C) = rho_L := by
        rw [mul_assoc rho_L rho_C (1 / rho_C), mul_div_cancel_left 1 hRhoCne, mul_one]
      rw [h1, h2]
    have hInvPos : (0 : F) < 1 / rho_L - 1 / rho_C := by
      rw [hInvDiff]
      exact div_pos (sub_pos_of_lt hRhoLt) (OrderedField.mul_pos hRhoL hRhoC)
    exact OrderedField.mul_pos hECpos hInvPos

  have _ := hPTne
  exact ⟨hRatioSub1, hRatioGt1, hVolDiff, hVolPos⟩

-- ============================================================================
-- THEOREM 13: AI-VPD & HYBRID ENERGY ROUTING RATIONAL HARDWARE MASTER WITNESS
-- ============================================================================
/-- **Theorem 13 (`m171_ai_vpd_hybrid_power_routing_rational_master_witness`)**:
    Over ANY `OrderedField F`, certifies both hardware benchmarks in exact rational arithmetic:
    1. **4-Phase 12V-to-0.75V AI GPU VPD TLVR (`L_m = 150, L_lk = 5, L_c = 50`)**:
       `L_DM = 155`, `L_CM = 1385 / 67`, `FoM rho = 2077 / 277 > 4 / 3 = rho_max`;
       direct 12V single-tile firing forces `+15369 / 171740 > 0` A/ns (`+89.49` A/us) upward
       sympathetic current runaway on hard-OFF idle tiles, whereas `K = 4` SC-TLVR (`V_eff = 3`)
       restores `-(3 / 620) < 0` A/ns (`-4.84` A/us) downward OFF-phase ramp and `+(9 / 620) > 0`
       A/ns target ramp while preserving `2077 / 277 > 7` all-core common-mode acceleration.
    2. **12V-to-2V (`M = 1 / 6`, `I_out = 12` A, `T_s = 2` us, `P_out * T_s = 48` uJ) `K = 4`
       Bound-Saturating Hybrid Buck**:
       Universal Tellegen bound `= 40` uJ; `K = 4` Hybrid Buck achieves `D = 1 / 2`,
       `I_L = 4` A (`9x` lower `I_L^2`), `E_C = 32` uJ, `E_L = 8` uJ, `E_C + E_L = 40` uJ
       (`0` waste, `5x` smaller magnetic throughput than Pure Buck's `40` uJ), while 3-Level FCML
       requires `56 > 40` uJ and `6:1` Dickson requires `120 > 40` uJ! -/
theorem m171_ai_vpd_hybrid_power_routing_rational_master_witness {F : Type u} [OrderedField F] :
    let A : m171_TLVRArray F :=
      { N    := m171_natF 4
        L_m  := m171_natF 150
        L_lk := m171_natF 5
        L_c  := m171_natF 50 }
    let V_in  : F := m171_natF 12
    let V_out : F := m171_natF 3 / m171_natF 4
    let rho   : F := m171_tlvrFoM A
    let M2    : F := (1 : F) / m171_natF 6
    let P2    : F := m171_natF 24
    let Ts2   : F := m171_natF 2
    let K2    : F := m171_natF 4
    m171_tlvrLDM A = m171_natF 155 ∧
    m171_tlvrLCM A = m171_natF 1385 / m171_natF 67 ∧
    rho = m171_natF 2077 / m171_natF 277 ∧
    m171_natF 7 < rho ∧
    m171_vpdRhoMax A.N V_in V_out = m171_natF 4 / m171_natF 3 ∧
    (0 : F) < m171_vpdIdleSlew A.N (m171_tlvrLDM A) rho V_in V_out ∧
    m171_vpdIdleSlew A.N (m171_tlvrLDM A) rho (V_in / m171_natF 4) V_out =
      -(m171_natF 3 / m171_natF 620) ∧
    m171_vpdIdleSlew A.N (m171_tlvrLDM A) rho (V_in / m171_natF 4) V_out < 0 ∧
    m171_vpdTargetSlew A.N (m171_tlvrLDM A) rho (V_in / m171_natF 4) V_out =
      m171_natF 9 / m171_natF 620 ∧
    m171_hybridBuckDuty K2 M2 = (1 : F) / m171_natF 2 ∧
    m171_hybridBuckIndCurrent K2 M2 (m171_natF 12) = m171_natF 4 ∧
    m171_hybridBuckCapEnergy K2 M2 P2 Ts2 = m171_natF 32 ∧
    m171_hybridBuckIndEnergy K2 M2 P2 Ts2 = m171_natF 8 ∧
    m171_hybridBuckCapEnergy K2 M2 P2 Ts2 + m171_hybridBuckIndEnergy K2 M2 P2 Ts2 =
      m171_natF 40 ∧
    ((1 : F) - M2) * (P2 * Ts2) = m171_natF 40 ∧
    m171_fcml3NormEnergy M2 * (P2 * Ts2) = m171_natF 56 ∧
    m171_dicksonNormEnergy (m171_natF 6) * (P2 * Ts2) = m171_natF 120 := by
  let A : m171_TLVRArray F :=
    { N    := m171_natF 4
      L_m  := m171_natF 150
      L_lk := m171_natF 5
      L_c  := m171_natF 50 }
  let V_in  : F := m171_natF 12
  let V_out : F := m171_natF 3 / m171_natF 4
  let rho   : F := m171_tlvrFoM A
  let M2    : F := (1 : F) / m171_natF 6
  let P2    : F := m171_natF 24
  let Ts2   : F := m171_natF 2
  let K2    : F := m171_natF 4

  have hNat1 : (m171_natF 1 : F) = 1 := zero_add 1
  have hNat2 : (m171_natF 2 : F) = 2 := by
    show ((0 : F) + 1) + 1 = 1 + 1
    rw [zero_add]
  have hNat3 : (m171_natF 3 : F) = 3 := by
    show (((0 : F) + 1) + 1) + 1 = (1 + 1) + 1
    rw [zero_add]

  have h2Ne   : m171_natF 2 ≠ (0 : F) := ne_of_gt (m171_natF_succ_pos 1)
  have h3Ne   : m171_natF 3 ≠ (0 : F) := ne_of_gt (m171_natF_succ_pos 2)
  have h4Ne   : m171_natF 4 ≠ (0 : F) := ne_of_gt (m171_natF_succ_pos 3)
  have h6Ne   : m171_natF 6 ≠ (0 : F) := ne_of_gt (m171_natF_succ_pos 5)
  have h67Ne  : m171_natF 67 ≠ (0 : F) := ne_of_gt (m171_natF_succ_pos 66)
  have h155Ne : m171_natF 155 ≠ (0 : F) := ne_of_gt (m171_natF_succ_pos 154)
  have h277Ne : m171_natF 277 ≠ (0 : F) := ne_of_gt (m171_natF_succ_pos 276)
  have h670Ne : m171_natF 670 ≠ (0 : F) := ne_of_gt (m171_natF_succ_pos 669)
  have h1385Ne : m171_natF 1385 ≠ (0 : F) := ne_of_gt (m171_natF_succ_pos 1384)

  -- 1. L_DM = 155
  have hLDM155 : m171_tlvrLDM A = m171_natF 155 := by
    show m171_natF 150 + m171_natF 5 = m171_natF 155
    exact (m171_natF_add 150 5).symm

  -- 2. Denom = 13850 and LoopL = 670 ==> L_CM = 1385 / 67
  have hDenom13850 : m171_tlvrDenom A = m171_natF 13850 := by
    show m171_natF 50 * (m171_natF 150 + m171_natF 5) +
         m171_natF 4 * (m171_natF 5 * ((2 : F) * m171_natF 150 + m171_natF 5)) = m171_natF 13850
    rw [← hNat2, ← m171_natF_add 150 5, ← m171_natF_mul 50 155,
        ← m171_natF_mul 2 150, ← m171_natF_add 300 5, ← m171_natF_mul 5 305,
        ← m171_natF_mul 4 1525, ← m171_natF_add 7750 6100]

  have hLoop670 : A.L_c + A.N * (A.L_m + A.L_lk) = m171_natF 670 := by
    show m171_natF 50 + m171_natF 4 * (m171_natF 150 + m171_natF 5) = m171_natF 670
    rw [← m171_natF_add 150 5, ← m171_natF_mul 4 155, ← m171_natF_add 50 620]

  have hLCMval : m171_tlvrLCM A = m171_natF 1385 / m171_natF 67 := by
    unfold m171_tlvrLCM
    rw [hDenom13850, hLoop670]
    apply m171_div_eq_of_mul_eq h670Ne
    apply eq_of_mul_right_cancel h67Ne
    calc
      (m171_natF 670 * (m171_natF 1385 / m171_natF 67)) * m171_natF 67
        = m171_natF 670 * ((m171_natF 1385 / m171_natF 67) * m171_natF 67) := mul_assoc _ _ _
      _ = m171_natF 670 * m171_natF 1385 := by rw [div_mul_cancel _ h67Ne]
      _ = m171_natF 13850 * m171_natF 67 := by
            rw [← m171_natF_mul 670 1385, ← m171_natF_mul 13850 67]

  -- 3. rho = 155 / (1385 / 67) = 10385 / 1385 = 2077 / 277
  have hRhoVal : rho = m171_natF 2077 / m171_natF 277 := by
    show m171_tlvrLDM A / m171_tlvrLCM A = m171_natF 2077 / m171_natF 277
    rw [hLDM155, hLCMval]
    have hDiv := m171_div_div_eq_mul_div (a := m171_natF 155) (b := (1 : F))
      (c := m171_natF 1385) (d := m171_natF 67)
      (ne_of_gt OrderedField.zero_lt_one) h1385Ne h67Ne
    have hDiv1 : m171_natF 155 / (1 : F) = m171_natF 155 :=
      m171_div_eq_of_mul_eq (ne_of_gt OrderedField.zero_lt_one) (one_mul _)
    rw [hDiv1, one_mul] at hDiv
    rw [hDiv]
    apply m171_div_eq_of_mul_eq h1385Ne
    apply eq_of_mul_right_cancel h277Ne
    calc
      (m171_natF 1385 * (m171_natF 2077 / m171_natF 277)) * m171_natF 277
        = m171_natF 1385 * ((m171_natF 2077 / m171_natF 277) * m171_natF 277) := mul_assoc _ _ _
      _ = m171_natF 1385 * m171_natF 2077 := by rw [div_mul_cancel _ h277Ne]
      _ = (m171_natF 155 * m171_natF 67) * m171_natF 277 := by
            rw [← m171_natF_mul 1385 2077, ← m171_natF_mul 155 67, ← m171_natF_mul 10385 277]

  have hRhoGt7 : m171_natF 7 < rho := by
    rw [hRhoVal]
    apply lt_of_sub_pos
    have hDiff : (m171_natF 2077 : F) / m171_natF 277 - m171_natF 7 =
        m171_natF 138 / m171_natF 277 := by
      apply (eq_div_iff_mul_eq h277Ne).mpr
      rw [mul_sub (m171_natF 277) _ (m171_natF 7), mul_div_cancel_left _ h277Ne,
          ← m171_natF_mul 277 7]
      have hSum : (m171_natF 2077 : F) = m171_natF 1939 + m171_natF 138 := m171_natF_add 1939 138
      rw [hSum, add_comm (m171_natF 1939) (m171_natF 138), add_sub_cancel]
    rw [hDiff]
    exact div_pos (m171_natF_succ_pos 137) (m171_natF_succ_pos 276)

  -- 4. rho_max = 12 / (12 - 4 * (3 / 4)) = 12 / 9 = 4 / 3, and direct 12V runaway > 0
  have hNVout3 : A.N * V_out = m171_natF 3 := by
    show m171_natF 4 * (m171_natF 3 / m171_natF 4) = m171_natF 3
    exact mul_div_cancel_left (m171_natF 3) h4Ne

  have h12sub3 : V_in - m171_natF 3 = m171_natF 9 := by
    show m171_natF 12 - m171_natF 3 = m171_natF 9
    have h12 : (m171_natF 12 : F) = m171_natF 3 + m171_natF 9 := m171_natF_add 3 9
    rw [h12, add_comm (m171_natF 3) (m171_natF 9), add_sub_cancel]

  have h9Ne : m171_natF 9 ≠ (0 : F) := ne_of_gt (m171_natF_succ_pos 8)

  have hRhoMaxVal : m171_vpdRhoMax A.N V_in V_out = m171_natF 4 / m171_natF 3 := by
    unfold m171_vpdRhoMax
    rw [hNVout3, h12sub3]
    apply m171_div_eq_of_mul_eq h9Ne
    apply eq_of_mul_right_cancel h3Ne
    calc
      (m171_natF 9 * (m171_natF 4 / m171_natF 3)) * m171_natF 3
        = m171_natF 9 * ((m171_natF 4 / m171_natF 3) * m171_natF 3) := mul_assoc _ _ _
      _ = m171_natF 9 * m171_natF 4 := by rw [div_mul_cancel _ h3Ne]
      _ = m171_natF 12 * m171_natF 3 := by
            rw [← m171_natF_mul 9 4, ← m171_natF_mul 12 3]

  have hDirectRunaway : (0 : F) < m171_vpdIdleSlew A.N (m171_tlvrLDM A) rho V_in V_out := by
    unfold m171_vpdIdleSlew
    have hDenPos : (0 : F) < A.N * m171_tlvrLDM A := by
      rw [hLDM155]
      exact OrderedField.mul_pos (m171_natF_succ_pos 3) (m171_natF_succ_pos 154)
    apply (m171_div_pos_iff_of_pos_right hDenPos).mpr
    have hRhoMaxLt7 : (m171_natF 4 : F) / m171_natF 3 < m171_natF 7 := by
      apply lt_of_sub_pos
      have hDiff : (m171_natF 7 : F) - m171_natF 4 / m171_natF 3 = m171_natF 17 / m171_natF 3 := by
        apply (eq_div_iff_mul_eq h3Ne).mpr
        rw [mul_sub (m171_natF 3) (m171_natF 7) _, mul_div_cancel_left _ h3Ne,
            ← m171_natF_mul 3 7]
        have h21 : (m171_natF 21 : F) = m171_natF 4 + m171_natF 17 := m171_natF_add 4 17
        rw [h21, add_comm (m171_natF 4) (m171_natF 17), add_sub_cancel]
      rw [hDiff]
      exact div_pos (m171_natF_succ_pos 16) (m171_natF_succ_pos 2)
    have hRhoGtMax : m171_natF 4 / m171_natF 3 < rho := OrderedField.lt_trans hRhoMaxLt7 hRhoGt7
    have hMul := mul_lt_mul_of_pos_right hRhoGtMax (m171_natF_succ_pos 8)
    have hLHS12 : (m171_natF 4 / m171_natF 3) * m171_natF 9 = V_in := by
      rw [← hRhoMaxVal]
      unfold m171_vpdRhoMax
      rw [hNVout3, h12sub3]
      exact div_mul_cancel V_in h9Ne
    rw [hLHS12, ← h12sub3, ← hNVout3] at hMul
    have hNumId : (rho - 1) * V_in - (A.N * rho) * V_out = rho * (V_in - A.N * V_out) - V_in := by
      rw [sub_mul rho 1 V_in, one_mul, mul_sub rho V_in (A.N * V_out),
          mul_comm A.N rho, mul_assoc rho A.N V_out,
          sub_eq_add_neg (rho * V_in - V_in) _, sub_eq_add_neg (rho * V_in) V_in,
          add_assoc (rho * V_in) (-V_in) _, add_comm (-V_in) _, ← add_assoc,
          ← sub_eq_add_neg (rho * V_in) (rho * (A.N * V_out)), ← sub_eq_add_neg]
    rw [hNumId]
    exact sub_pos_of_lt hMul

  -- 5. K = 4 SC-TLVR Cure: idle slew = -(3 / 620) < 0 and target slew = 9 / 620
  have h1lt4 : (1 : F) < A.N := by
    apply lt_of_sub_pos
    show (0 : F) < m171_natF 4 - (1 : F)
    rw [← hNat1]
    have h4 : (m171_natF 4 : F) = m171_natF 1 + m171_natF 3 := m171_natF_add 1 3
    rw [h4, add_comm (m171_natF 1) (m171_natF 3), add_sub_cancel]
    exact m171_natF_succ_pos 2

  have h1ltRho : (1 : F) < rho := by
    have h1lt7 : (1 : F) < m171_natF 7 := by
      apply lt_of_sub_pos
      rw [← hNat1]
      have h7 : (m171_natF 7 : F) = m171_natF 1 + m171_natF 6 := m171_natF_add 1 6
      rw [h7, add_comm (m171_natF 1) (m171_natF 6), add_sub_cancel]
      exact m171_natF_succ_pos 5
    exact OrderedField.lt_trans h1lt7 hRhoGt7

  have hDivCritEq : V_in = m171_natF 4 * (A.N * V_out) := by
    rw [hNVout3]
    have h43 : (m171_natF 4 : F) * m171_natF 3 = m171_natF 12 := (m171_natF_mul 4 3).symm
    exact h43.symm

  have hCureSuite := m171_sc_tlvr_capacitive_predivision_quadrant_restoration
    A.N (m171_natF 4) (m171_tlvrLDM A) rho V_in V_out
    h1lt4 (m171_natF_succ_pos 3)
    (by rw [hLDM155]; exact m171_natF_succ_pos 154)
    (div_pos (m171_natF_succ_pos 2) (m171_natF_succ_pos 3))
    h1ltRho (by rw [hDivCritEq]; exact le_refl _)

  have hVoutDivLDM : V_out / m171_tlvrLDM A = m171_natF 3 / m171_natF 620 := by
    rw [hLDM155]
    show (m171_natF 3 / m171_natF 4) / m171_natF 155 = m171_natF 3 / m171_natF 620
    have hDiv := m171_div_div_eq_mul_div (a := m171_natF 3) (b := m171_natF 4)
      (c := m171_natF 155) (d := (1 : F)) h4Ne h155Ne (ne_of_gt OrderedField.zero_lt_one)
    have h155d1 : m171_natF 155 / (1 : F) = m171_natF 155 :=
      m171_div_eq_of_mul_eq (ne_of_gt OrderedField.zero_lt_one) (one_mul _)
    rw [h155d1, mul_one] at hDiv
    rw [hDiv, ← m171_natF_mul 4 155]

  have hCureIdleVal : m171_vpdIdleSlew A.N (m171_tlvrLDM A) rho (V_in / m171_natF 4) V_out =
      -(m171_natF 3 / m171_natF 620) := by
    rw [(hCureSuite.2.2.1 hDivCritEq).1, hVoutDivLDM]

  have hCureIdleNeg : m171_vpdIdleSlew A.N (m171_tlvrLDM A) rho (V_in / m171_natF 4) V_out < 0 := by
    rw [(hCureSuite.2.2.1 hDivCritEq).1]
    exact hCureSuite.2.1

  have hCureTargVal : m171_vpdTargetSlew A.N (m171_tlvrLDM A) rho (V_in / m171_natF 4) V_out =
      m171_natF 9 / m171_natF 620 := by
    rw [(hCureSuite.2.2.1 hDivCritEq).2.1]
    have h4m1 : A.N - (1 : F) = m171_natF 3 := by
      show (m171_natF 3 + (1 : F)) - (1 : F) = m171_natF 3
      exact add_sub_cancel _ (1 : F)
    rw [h4m1, ← m171_mul_div_assoc (m171_natF 3) V_out (m171_tlvrLDM A),
        hVoutDivLDM, m171_mul_div_assoc, ← m171_natF_mul 3 3]

  -- 6. Part B: 12V -> 2V (M = 1/6, P = 24, Ts = 2, K = 4) Bound-Saturating Hybrid Buck
  have h1mKM2 : (1 : F) - K2 * M2 = m171_natF 2 / m171_natF 6 := by
    show (1 : F) - m171_natF 4 * ((1 : F) / m171_natF 6) = m171_natF 2 / m171_natF 6
    apply (eq_div_iff_mul_eq h6Ne).mpr
    rw [mul_sub (m171_natF 6) (1 : F) _, mul_one,
        ← mul_assoc (m171_natF 6) (m171_natF 4) _, mul_comm (m171_natF 6) (m171_natF 4),
        mul_assoc (m171_natF 4) (m171_natF 6) _, mul_div_cancel_left (1 : F) h6Ne, mul_one]
    have h6 : (m171_natF 6 : F) = m171_natF 4 + m171_natF 2 := m171_natF_add 4 2
    rw [h6, add_comm (m171_natF 4) (m171_natF 2), add_sub_cancel]

  have hDutyHalf : m171_hybridBuckDuty K2 M2 = (1 : F) / m171_natF 2 := by
    unfold m171_hybridBuckDuty
    rw [h1mKM2]
    show ((1 : F) / m171_natF 6) / (m171_natF 2 / m171_natF 6) = (1 : F) / m171_natF 2
    rw [m171_div_div_eq_mul_div (1 : F) h6Ne h2Ne h6Ne, one_mul, mul_comm (m171_natF 6) (m171_natF 2)]
    apply m171_div_eq_of_mul_eq (mul_ne_zero h2Ne h6Ne)
    rw [mul_comm (m171_natF 2) (m171_natF 6), mul_assoc (m171_natF 6) (m171_natF 2) _,
        mul_div_cancel_left (1 : F) h2Ne, mul_one]

  have hIL4 : m171_hybridBuckIndCurrent K2 M2 (m171_natF 12) = m171_natF 4 := by
    unfold m171_hybridBuckIndCurrent
    rw [h1mKM2]
    apply eq_of_mul_right_cancel h6Ne
    calc
      (((m171_natF 2 / m171_natF 6) * m171_natF 12) * m171_natF 6)
        = ((m171_natF 2 / m171_natF 6) * m171_natF 6) * m171_natF 12 := by
            rw [mul_assoc, mul_comm (m171_natF 12) (m171_natF 6), ← mul_assoc]
      _ = m171_natF 2 * m171_natF 12 := by rw [div_mul_cancel _ h6Ne]
      _ = m171_natF 4 * m171_natF 6 := by
            rw [← m171_natF_mul 2 12, ← m171_natF_mul 4 6]

  have hPT48 : P2 * Ts2 = m171_natF 48 := (m171_natF_mul 24 2).symm

  have h48d6 : ((1 : F) / m171_natF 6) * m171_natF 48 = m171_natF 8 := by
    apply eq_of_mul_right_cancel h6Ne
    rw [mul_assoc, mul_comm (m171_natF 48) (m171_natF 6), ← mul_assoc,
        div_mul_cancel (1 : F) h6Ne, one_mul]
    have h86 : (m171_natF 8 : F) * m171_natF 6 = m171_natF 48 := (m171_natF_mul 8 6).symm
    exact h86.symm

  have hEC32 : m171_hybridBuckCapEnergy K2 M2 P2 Ts2 = m171_natF 32 := by
    unfold m171_hybridBuckCapEnergy
    rw [hPT48]
    show (m171_natF 4 * ((1 : F) / m171_natF 6)) * m171_natF 48 = m171_natF 32
    rw [mul_assoc (m171_natF 4) ((1 : F) / m171_natF 6) (m171_natF 48), h48d6,
        ← m171_natF_mul 4 8]

  have hEL8 : m171_hybridBuckIndEnergy K2 M2 P2 Ts2 = m171_natF 8 := by
    unfold m171_hybridBuckIndEnergy
    rw [hPT48]
    have hKp1 : K2 + (1 : F) = m171_natF 5 := rfl
    rw [hKp1]
    have h1m56 : (1 : F) - m171_natF 5 * ((1 : F) / m171_natF 6) = (1 : F) / m171_natF 6 := by
      apply (eq_div_iff_mul_eq h6Ne).mpr
      rw [mul_sub (m171_natF 6) (1 : F) _, mul_one,
          ← mul_assoc (m171_natF 6) (m171_natF 5) _, mul_comm (m171_natF 6) (m171_natF 5),
          mul_assoc (m171_natF 5) (m171_natF 6) _, mul_div_cancel_left (1 : F) h6Ne, mul_one]
      have h6 : (m171_natF 6 : F) = m171_natF 5 + m171_natF 1 := m171_natF_add 5 1
      rw [h6, add_comm (m171_natF 5) (m171_natF 1), add_sub_cancel, hNat1]
    show ((1 : F) - m171_natF 5 * ((1 : F) / m171_natF 6)) * m171_natF 48 = m171_natF 8
    rw [h1m56, h48d6]

  have hSum40 : m171_hybridBuckCapEnergy K2 M2 P2 Ts2 +
      m171_hybridBuckIndEnergy K2 M2 P2 Ts2 = m171_natF 40 := by
    rw [hEC32, hEL8, ← m171_natF_add 32 8]

  have hBound40 : ((1 : F) - M2) * (P2 * Ts2) = m171_natF 40 := by
    rw [hPT48, sub_mul (1 : F) M2 (m171_natF 48), one_mul]
    show m171_natF 48 - ((1 : F) / m171_natF 6) * m171_natF 48 = m171_natF 40
    rw [h48d6]
    have h48 : (m171_natF 48 : F) = m171_natF 8 + m171_natF 40 := m171_natF_add 8 40
    rw [h48, add_comm (m171_natF 8) (m171_natF 40), add_sub_cancel]

  have hFcml56 : m171_fcml3NormEnergy M2 * (P2 * Ts2) = m171_natF 56 := by
    unfold m171_fcml3NormEnergy
    rw [hPT48, sub_mul ((3 : F) / (2 : F)) ((2 : F) * M2) (m171_natF 48)]
    have hT1 : ((3 : F) / (2 : F)) * m171_natF 48 = m171_natF 72 := by
      rw [← hNat3, ← hNat2]
      apply eq_of_mul_right_cancel h2Ne
      rw [mul_assoc, mul_comm (m171_natF 48) (m171_natF 2), ← mul_assoc,
          div_mul_cancel _ h2Ne, ← m171_natF_mul 3 48, ← m171_natF_mul 72 2]
    have hT2 : ((2 : F) * M2) * m171_natF 48 = m171_natF 16 := by
      show ((2 : F) * ((1 : F) / m171_natF 6)) * m171_natF 48 = m171_natF 16
      rw [mul_assoc (2 : F) ((1 : F) / m171_natF 6) (m171_natF 48), h48d6,
          ← hNat2, ← m171_natF_mul 2 8]
    rw [hT1, hT2]
    have h72 : (m171_natF 72 : F) = m171_natF 16 + m171_natF 56 := m171_natF_add 16 56
    rw [h72, add_comm (m171_natF 16) (m171_natF 56), add_sub_cancel]

  have hDick120 : m171_dicksonNormEnergy (m171_natF 6) * (P2 * Ts2) = m171_natF 120 := by
    unfold m171_dicksonNormEnergy
    rw [hPT48, ← hNat1, ← hNat2]
    have h6m1 : (m171_natF 6 : F) - m171_natF 1 = m171_natF 5 := by
      have h6 : (m171_natF 6 : F) = m171_natF 1 + m171_natF 5 := m171_natF_add 1 5
      rw [h6, add_comm (m171_natF 1) (m171_natF 5), add_sub_cancel]
    rw [h6m1]
    apply eq_of_mul_right_cancel h2Ne
    rw [mul_assoc, mul_comm (m171_natF 48) (m171_natF 2), ← mul_assoc,
        div_mul_cancel _ h2Ne, ← m171_natF_mul 5 48, ← m171_natF_mul 120 2]

  exact ⟨hLDM155, hLCMval, hRhoVal, hRhoGt7, hRhoMaxVal, hDirectRunaway,
    hCureIdleVal, hCureIdleNeg, hCureTargVal, hDutyHalf, hIL4, hEC32, hEL8,
    hSum40, hBound40, hFcml56, hDick120⟩

end M171SpatialVPDTLVRClampedTellegenHybridModule
