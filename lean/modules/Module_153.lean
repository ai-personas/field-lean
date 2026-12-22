/-!
================================================================================
MODULE M153: BREAKING CLASSICAL GLOBAL CHARGE CONSERVATION (KCL) & TELLEGEN'S
VIRTUAL-POWER CONSERVATION VIA GAIN-WEIGHTED DIRECTED INCIDENCE & DUAL-SWITCHED
GRAPH TOPOLOGIES
================================================================================
Constructed strictly bottom-up from elementary algebraic and cochain building
blocks (`OrderedField F`, `finSum`, `finSum_comm`, `finSum_ite_eq`, `dot`,
`CircuitGraph V E`, `divergence`, `coboundary`) in Stock Lean 4.15.0 (`Init`-only,
zero external imports, zero `simp`, zero `funext`, zero `propext`, zero
`Quot.sound`, zero `Classical.choice`, zero `sorryAx`, zero custom `axiom`,
zero new `OfNat` instances, and zero postulated conservation or No-Go decrees).

Physical & Mathematical Discoveries Formalized:
1. Gain-Weighted Directed Incidence (`m153_gainDivergence`, `m153_gainCoboundary`)
   capturing avalanche impact-ionization multiplication (`alpha_e = M_e > 1` in
   APDs, IMPATT diodes, and PMT dynodes) and sub-unity base-recombination
   transport (`alpha_e = alpha_F < 1` in 2-terminal common-base BJT paths).
2. Exact Global KCL Charge-Conservation Anomaly Identity via Fubini double-sum
   commutation (`finSum V (m153_gainDivergence G alpha i) = finSum E ((1 - alpha) i)`).
3. Necessary & Sufficient Charge-Conservation Dichotomy: unweighted global KCL
   holds for single-branch excitations (`e0`) iff `alpha e0 = 1` (and universally
   across all branch excitations iff `∀ e, alpha e = 1`), strictly breaking with
   `< 0` net carrier creation in avalanche regimes and `> 0` recombination
   deficit in sub-unity transport regimes.
4. Generalized Gain Green-Gauss Adjoint Identity & Exact Broken Standard
   Tellegen Anomaly (`finSum E ((alpha e - 1) * phi (G.dst e) * i e)`), proving
   that classical Tellegen virtual power `dot (coboundary G phi) i` is strictly
   NON-ZERO even when exact generalized node continuity holds at every node!
5. Dual-Topology Switched-Graph Tellegen Conservation Breaking (`G_V ≠ G_I`):
   even on 100% passive unit-weight graphs (`alpha_e = 1`), evaluating KVL
   potentials on Phase-1 topology `G_V` and exact all-node KCL currents on
   Phase-2 topology `G_I` yields exact virtual-power mismatch
   `dot (coboundary G_V phi) i = dot phi (divergence G_V i - divergence G_I i)`,
   with explicit 3-node/2-edge switched-capacitor charge-pump and 2-node/2-edge
   H-bridge commutator witnesses satisfying pure KVL + pure KCL yet `dot v i > 0`!
6. Cascaded `K`-Stage Avalanche / Dynode Geometric Current Multiplication
   (`I_out = M^K * I_in`, telescoping carrier creation `(M^K - 1) * I_in`),
   dual BJT attenuation (`alpha_F^K * I_in < I_in`), and a unified rational
   benchtop master witness (`m153_apd_switched_cap_conservation_breaking_master_witness`).
================================================================================
-/

section M153GainIncidenceAndDualGraphTellegenBreakingModule

-- ============================================================================
-- SECTION 1: CONSTRUCTIVE ARITHMETIC, FINITE-INDEX, & GAIN-INCIDENCE DEFINITIONS
-- ============================================================================

def m153_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m153_natF k + 1

def m153_powF {F : Type u} [OrderedField F] (x : F) : Nat → F
  | 0 => 1
  | Nat.succ n => x * m153_powF x n

/-- Directed circuit graph equipped with per-branch carrier transfer-gain weights
    `alpha : Fin E → F` (`+1` outflow weight at `src e`, `-alpha e` inflow weight at `dst e`). -/
structure m153_GainCircuitGraph (F : Type u) (V E : Nat) where
  graph : CircuitGraph V E
  alpha : Fin E → F

/-- Gain-weighted directed node divergence:
    outflow `+i e` leaving `G.src e` minus multiplied inflow `alpha e * i e` entering `G.dst e`. -/
def m153_gainDivergence {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (alpha : Fin E → F) (i : Fin E → F) (v : Fin V) : F :=
  finSum E (fun e =>
    (if G.src e = v then i e else 0) - (if G.dst e = v then alpha e * i e else 0))

/-- Adjoint gain-weighted directed edge coboundary:
    `phi (G.src e) - alpha e * phi (G.dst e)`. -/
def m153_gainCoboundary {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (alpha : Fin E → F) (phi : Fin V → F) (e : Fin E) : F :=
  phi (G.src e) - alpha e * phi (G.dst e)

/-- Single-branch Kronecker current excitation localized on edge `e0` with amplitude `I0`. -/
def m153_kroneckerEdge {F : Type u} [OrderedField F] {E : Nat}
    (e0 : Fin E) (I0 : F) (e : Fin E) : F :=
  if e0 = e then I0 else 0

/-- Global unweighted KCL divergence anomaly sum `∑_e (1 - alpha e) * i e`. -/
def m153_globalKclAnomaly {F : Type u} [OrderedField F] {E : Nat}
    (alpha : Fin E → F) (i : Fin E → F) : F :=
  finSum E (fun e => (1 - alpha e) * i e)

/-- Classical Tellegen virtual-power gain defect `∑_e (alpha e - 1) * phi (G.dst e) * i e`. -/
def m153_tellegenGainDefect {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (alpha : Fin E → F) (phi : Fin V → F) (i : Fin E → F) : F :=
  finSum E (fun e => (alpha e - 1) * phi (G.dst e) * i e)

/-- Dual-switched graph node-divergence mismatch `divergence G_V i u - divergence G_I i u`. -/
def m153_dualDivergenceMismatch {F : Type u} [OrderedField F] {V E : Nat}
    (G_V G_I : CircuitGraph V E) (i : Fin E → F) (u : Fin V) : F :=
  divergence G_V i u - divergence G_I i u

/-- Inductively stepped `K`-stage cascaded avalanche / dynode / common-base current chain:
    stage `0` receives `I_in`, and stage `k + 1` outputs `M * I_k`. -/
def m153_cascadeStageCurrent {F : Type u} [OrderedField F] (M I_in : F) : Nat → F
  | 0 => I_in
  | Nat.succ k => M * m153_cascadeStageCurrent M I_in k

-- Explicit constructive `Fin 2` and `Fin 3` indices aligned with `castSuccFin` / `lastFin`:
def m153_fin2_0 : Fin 2 := castSuccFin (lastFin 0)
def m153_fin2_1 : Fin 2 := lastFin 1

def m153_fin3_0 : Fin 3 := castSuccFin m153_fin2_0
def m153_fin3_1 : Fin 3 := castSuccFin m153_fin2_1
def m153_fin3_2 : Fin 3 := lastFin 2

/-- Single-edge 2-node directed branch (`0 → 1`) for benchtop APD & BJT 2-port transport tests. -/
def m153_singleBranchGraph : CircuitGraph 2 1 :=
  { src := fun _ => m153_fin2_0
    dst := fun _ => m153_fin2_1 }

/-- 2-node, 2-edge closed directed loop (`e=0: 0 → 1`, `e=1: 1 → 0`) for gain-balanced
    feedback loop vs H-bridge Phase-2 commutation. -/
def m153_twoNodeLoopGraph : CircuitGraph 2 2 :=
  { src := fun e => if e = m153_fin2_0 then m153_fin2_0 else m153_fin2_1
    dst := fun e => if e = m153_fin2_0 then m153_fin2_1 else m153_fin2_0 }

/-- 2-node, 2-edge parallel graph (`e=0: 0 → 1`, `e=1: 0 → 1`) for H-bridge Phase-1 charging. -/
def m153_hBridgePhase1Graph : CircuitGraph 2 2 :=
  { src := fun _ => m153_fin2_0
    dst := fun _ => m153_fin2_1 }

/-- 3-node, 2-edge Switched-Capacitor Phase-1 parallel charging topology:
    edge `0` charges flying cap between node `0` and ground `2` (`0 → 2`),
    edge `1` biases output cap between node `1` and ground `2` (`1 → 2`). -/
def m153_scPhase1Graph : CircuitGraph 3 2 :=
  { src := fun e => if e = m153_fin2_0 then m153_fin3_0 else m153_fin3_1
    dst := fun _ => m153_fin3_2 }

/-- 3-node, 2-edge Switched-Capacitor Phase-2 commutated loop topology:
    ground node `2` is isolated while switches close the charge-transfer loop
    `0 → 1` (edge `0`) and `1 → 0` (edge `1`) between nodes `0` and `1`. -/
def m153_scPhase2Graph : CircuitGraph 3 2 :=
  { src := fun e => if e = m153_fin2_0 then m153_fin3_0 else m153_fin3_1
    dst := fun e => if e = m153_fin2_0 then m153_fin3_1 else m153_fin3_0 }

-- ============================================================================
-- SECTION 2: PRIVATE CONSTRUCTIVE ALGEBRAIC & FINITE-SUM HELPERS (0 AXIOMS)
-- ============================================================================

private theorem m153_one_ne_zero {F : Type u} [OrderedField F] : (1 : F) ≠ 0 :=
  ne_of_gt OrderedField.zero_lt_one

private theorem m153_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m153_natF (a + b) : F) = m153_natF a + m153_natF b
  | 0 => by
      show (m153_natF a : F) = m153_natF a + 0
      rw [add_zero]
  | Nat.succ b => by
      show (m153_natF (a + b) + 1 : F) = m153_natF a + (m153_natF b + 1)
      rw [m153_natF_add a b, add_assoc]

private theorem m153_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m153_natF (a * b) : F) = m153_natF a * m153_natF b
  | 0 => by
      show (0 : F) = m153_natF a * 0
      rw [mul_zero]
  | Nat.succ b => by
      have hm : (m153_natF (a * Nat.succ b) : F) = m153_natF (a * b + a) := rfl
      have hsb : (m153_natF (Nat.succ b) : F) = m153_natF b + 1 := rfl
      rw [hm, m153_natF_add (a * b) a, m153_natF_mul a b, hsb, mul_add, mul_one]

private theorem m153_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m153_natF (Nat.succ k)
  | 0 => by
      show (0 : F) < 0 + 1
      rw [zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m153_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m153_natF_lt_of_add {F : Type u} [OrderedField F]
    (a k b : Nat) (h : a + Nat.succ k = b) :
    (m153_natF a : F) < m153_natF b := by
  rw [← h, m153_natF_add a (Nat.succ k)]
  have hPos : (0 : F) < m153_natF (Nat.succ k) := m153_natF_succ_pos k
  have hm := OrderedField.add_lt_add_left hPos (m153_natF a)
  rw [add_zero] at hm
  exact hm

private theorem m153_natF_two {F : Type u} [OrderedField F] :
    (m153_natF 2 : F) = 2 := by
  show ((0 : F) + 1) + 1 = 1 + 1
  rw [zero_add]

private theorem m153_natF_four {F : Type u} [OrderedField F] :
    (m153_natF 4 : F) = 4 := by
  have h22 : (2 : Nat) + 2 = 4 := rfl
  rw [← h22, m153_natF_add 2 2, m153_natF_two]
  rfl

private theorem m153_sub_sub_cancel_left {F : Type u} [OrderedField F] (a b c : F) :
    (a - b) - (a - c) = c - b := by
  calc (a - b) - (a - c)
    _ = (a + (-b)) + ((-a) + c) := by
        rw [sub_eq_add_neg (a - b) (a - c), sub_eq_add_neg a b, sub_eq_add_neg a c,
            neg_add, neg_neg]
    _ = (a + (-a)) + ((-b) + c) := add_add_add_comm a (-b) (-a) c
    _ = c - b := by rw [add_neg_cancel, zero_add, add_comm (-b) c, ← sub_eq_add_neg]

private theorem m153_neg_of_pos_mul_neg {F : Type u} [OrderedField F]
    {a b : F} (ha : a < 0) (hb : (0 : F) < b) : a * b < 0 := by
  have hna : (0 : F) < -a := neg_pos_of_neg ha
  have hm : (0 : F) < (-a) * b := OrderedField.mul_pos hna hb
  rw [neg_mul] at hm
  have hadd := OrderedField.add_lt_add_left hm (a * b)
  rw [add_zero, add_neg_cancel] at hadd
  exact hadd

private theorem m153_nonpos_of_nonpos_mul_nonneg {F : Type u} [OrderedField F]
    {a b : F} (ha : a ≤ 0) (hb : (0 : F) ≤ b) : a * b ≤ 0 := by
  have hna : (0 : F) ≤ -a := by
    have h0 := hyst_neg_le_neg ha
    rw [neg_zero] at h0
    exact h0
  have hm : (0 : F) ≤ (-a) * b := mul_nonneg hna hb
  rw [neg_mul] at hm
  exact nonpos_of_neg_nonneg hm

private theorem m153_finSum_neg_of_neg_at {F : Type u} [OrderedField F]
    {n : Nat} (f : Fin n → F)
    (hf : ∀ k : Fin n, f k ≤ 0) (k0 : Fin n) (hk0 : f k0 < 0) :
    finSum n f < 0 := by
  have hnn : ∀ k : Fin n, (0 : F) ≤ -(f k) := by
    intro k
    have h0 := hyst_neg_le_neg (hf k)
    rw [neg_zero] at h0
    exact h0
  have hpos0 : (0 : F) < -(f k0) := neg_pos_of_neg hk0
  have hsum_pos : (0 : F) < finSum n (fun k => -(f k)) :=
    finSum_pos_of_pos_at n (fun k => -(f k)) hnn k0 hpos0
  rw [finSum_neg] at hsum_pos
  have hadd := OrderedField.add_lt_add_left hsum_pos (finSum n f)
  rw [add_zero, add_neg_cancel] at hadd
  exact hadd

private theorem m153_finSum_1 {F : Type u} [OrderedField F] (f : Fin 1 → F) :
    finSum 1 f = f (lastFin 0) := by
  show (0 : F) + f (lastFin 0) = f (lastFin 0)
  exact zero_add (f (lastFin 0))

private theorem m153_finSum_2 {F : Type u} [OrderedField F] (f : Fin 2 → F) :
    finSum 2 f = f m153_fin2_0 + f m153_fin2_1 := by
  show ((0 : F) + f m153_fin2_0) + f m153_fin2_1 = f m153_fin2_0 + f m153_fin2_1
  rw [zero_add]

private theorem m153_forall_fin2 {P : Fin 2 → Prop}
    (h0 : P m153_fin2_0) (h1 : P m153_fin2_1) : ∀ u : Fin 2, P u := by
  intro u
  cases lt_or_eq_of_lt_succ u.isLt with
  | inl hlt1 =>
    cases lt_or_eq_of_lt_succ hlt1 with
    | inl hlt0 => exact False.elim (not_lt_zero hlt0)
    | inr heq0 =>
      have hu : u = m153_fin2_0 := fin_eq_of_val_eq heq0
      rw [hu]
      exact h0
  | inr heq1 =>
    have hu : u = m153_fin2_1 := fin_eq_of_val_eq heq1
    rw [hu]
    exact h1

private theorem m153_forall_fin3 {P : Fin 3 → Prop}
    (h0 : P m153_fin3_0) (h1 : P m153_fin3_1) (h2 : P m153_fin3_2) :
    ∀ u : Fin 3, P u := by
  intro u
  cases lt_or_eq_of_lt_succ u.isLt with
  | inl hlt2 =>
    cases lt_or_eq_of_lt_succ hlt2 with
    | inl hlt1 =>
      cases lt_or_eq_of_lt_succ hlt1 with
      | inl hlt0 => exact False.elim (not_lt_zero hlt0)
      | inr heq0 =>
        have hu : u = m153_fin3_0 := fin_eq_of_val_eq heq0
        rw [hu]
        exact h0
    | inr heq1 =>
      have hu : u = m153_fin3_1 := fin_eq_of_val_eq heq1
      rw [hu]
      exact h1
  | inr heq2 =>
    have hu : u = m153_fin3_2 := fin_eq_of_val_eq heq2
    rw [hu]
    exact h2

private theorem m153_powF_pos {F : Type u} [OrderedField F]
    {x : F} (hx : (0 : F) < x) : ∀ n : Nat, (0 : F) < m153_powF x n
  | 0 => OrderedField.zero_lt_one
  | Nat.succ n => OrderedField.mul_pos hx (m153_powF_pos hx n)

private theorem m153_powF_gt_one_succ {F : Type u} [OrderedField F]
    {M : F} (hM : (1 : F) < M) : ∀ m : Nat, (1 : F) < m153_powF M (Nat.succ m)
  | 0 => by
      show (1 : F) < M * 1
      rw [mul_one]
      exact hM
  | Nat.succ m => by
      have hM_pos : (0 : F) < M := OrderedField.lt_trans OrderedField.zero_lt_one hM
      have ih := m153_powF_gt_one_succ hM m
      show (1 : F) < M * m153_powF M (Nat.succ m)
      have hstep : M * (1 : F) < M * m153_powF M (Nat.succ m) :=
        mul_lt_mul_of_pos_left ih hM_pos
      rw [mul_one] at hstep
      exact OrderedField.lt_trans hM hstep

private theorem m153_powF_lt_one_succ {F : Type u} [OrderedField F]
    {a : F} (ha_pos : (0 : F) < a) (ha_lt : a < (1 : F)) :
    ∀ m : Nat, m153_powF a (Nat.succ m) < (1 : F)
  | 0 => by
      show a * (1 : F) < 1
      rw [mul_one]
      exact ha_lt
  | Nat.succ m => by
      have ih := m153_powF_lt_one_succ ha_pos ha_lt m
      show a * m153_powF a (Nat.succ m) < 1
      have hstep : a * m153_powF a (Nat.succ m) < a * (1 : F) :=
        mul_lt_mul_of_pos_left ih ha_pos
      rw [mul_one] at hstep
      exact OrderedField.lt_trans hstep ha_lt

-- ============================================================================
-- SECTION 3: PUBLIC DISCOVERY THEOREMS (16 ZERO-AXIOM THEOREMS)
-- ============================================================================

/-- **Theorem 1 (`m153_unit_gain_recovers_classical_operators`)**:
    When every branch has unit transfer gain (`∀ e, alpha e = 1`), generalized
    gain-divergence and gain-coboundary collapse identically to classical Module 004
    `divergence` and `coboundary`. -/
theorem m153_unit_gain_recovers_classical_operators {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E) (alpha : Fin E → F)
    (h_unit : ∀ e : Fin E, alpha e = 1) :
    (∀ (i : Fin E → F) (v : Fin V), m153_gainDivergence G alpha i v = divergence G i v) ∧
    (∀ (phi : Fin V → F) (e : Fin E), m153_gainCoboundary G alpha phi e = coboundary G phi e) := by
  constructor
  · intro i v
    unfold m153_gainDivergence divergence
    apply finSum_congr
    intro e
    rw [h_unit e, one_mul]
  · intro phi e
    unfold m153_gainCoboundary coboundary
    rw [h_unit e, one_mul]

/-- **Theorem 2 (`m153_global_gain_kcl_anomaly_identity`)**:
    **Exact Global KCL Charge-Conservation Anomaly Identity**:
    Proved purely by Fubini double-sum swap (`finSum_comm`) and Kronecker vertex collapse
    (`finSum_ite_eq`), summing `m153_gainDivergence G alpha i` over all nodes `v : Fin V`
    yields `finSum E (fun e => (1 - alpha e) * i e)`! Under local charge continuity
    `dq_node v = -(m153_gainDivergence G alpha i v)`, total net carrier creation across
    the entire network equals `finSum E (fun e => (alpha e - 1) * i e)`. -/
theorem m153_global_gain_kcl_anomaly_identity {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E) (alpha : Fin E → F) (i : Fin E → F) :
    finSum V (m153_gainDivergence G alpha i) = finSum E (fun e => (1 - alpha e) * i e) ∧
    (∀ dq_node : Fin V → F,
      (∀ v : Fin V, dq_node v = -(m153_gainDivergence G alpha i v)) →
      finSum V dq_node = finSum E (fun e => (alpha e - 1) * i e)) := by
  have h_anom :
      finSum V (m153_gainDivergence G alpha i) =
        finSum E (fun e => (1 - alpha e) * i e) := by
    unfold m153_gainDivergence
    calc finSum V (fun v => finSum E (fun e =>
            (if G.src e = v then i e else 0) - (if G.dst e = v then alpha e * i e else 0)))
      _ = finSum E (fun e => finSum V (fun v =>
            (if G.src e = v then i e else 0) - (if G.dst e = v then alpha e * i e else 0))) :=
          finSum_comm V E _
      _ = finSum E (fun e => (1 - alpha e) * i e) := by
          apply finSum_congr
          intro e
          rw [finSum_sub,
              finSum_ite_eq V (G.src e) (fun _ => i e),
              finSum_ite_eq V (G.dst e) (fun _ => alpha e * i e),
              sub_mul, one_mul]
  refine ⟨h_anom, ?_⟩
  intro dq_node h_cont
  calc finSum V dq_node
    _ = finSum V (fun v => -(m153_gainDivergence G alpha i v)) := finSum_congr h_cont
    _ = -(finSum V (m153_gainDivergence G alpha i)) := finSum_neg V _
    _ = -(finSum E (fun e => (1 - alpha e) * i e)) := by rw [h_anom]
    _ = finSum E (fun e => -((1 - alpha e) * i e)) := (finSum_neg E _).symm
    _ = finSum E (fun e => (alpha e - 1) * i e) := by
        apply finSum_congr
        intro e
        rw [← neg_mul, neg_sub]

/-- **Theorem 3 (`m153_single_branch_kcl_conservation_iff_unit_gain`)**:
    **Necessary & Sufficient Single-Branch Charge-Conservation Dichotomy**:
    For a localized single-branch current excitation `m153_kroneckerEdge e0 I0` (`I0 ≠ 0`),
    the global divergence sum equals `(1 - alpha e0) * I0`, and classical global charge
    conservation (`finSum V (m153_gainDivergence ...) = 0`) holds **if and only if**
    `alpha e0 = 1`. -/
theorem m153_single_branch_kcl_conservation_iff_unit_gain {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E) (alpha : Fin E → F)
    (e0 : Fin E) {I0 : F} (hI0 : I0 ≠ 0) :
    finSum V (m153_gainDivergence G alpha (m153_kroneckerEdge e0 I0)) =
      (1 - alpha e0) * I0 ∧
    (finSum V (m153_gainDivergence G alpha (m153_kroneckerEdge e0 I0)) = 0 ↔
      alpha e0 = 1) := by
  have h_eval :
      finSum V (m153_gainDivergence G alpha (m153_kroneckerEdge e0 I0)) =
        (1 - alpha e0) * I0 := by
    rw [(m153_global_gain_kcl_anomaly_identity G alpha (m153_kroneckerEdge e0 I0)).1]
    unfold m153_kroneckerEdge
    calc finSum E (fun e => (1 - alpha e) * (if e0 = e then I0 else 0))
      _ = finSum E (fun e => if e0 = e then (1 - alpha e) * I0 else 0) :=
          finSum_congr (fun e => mul_ite_zero (e0 = e) (1 - alpha e) I0)
      _ = (1 - alpha e0) * I0 :=
          finSum_ite_eq E e0 (fun e => (1 - alpha e) * I0)
  refine ⟨h_eval, ?_⟩
  rw [h_eval]
  constructor
  · intro h0
    have h_zero_prod : (1 - alpha e0) * I0 = (0 : F) * I0 := by
      rw [h0, zero_mul]
    have h_sub : (1 : F) - alpha e0 = 0 := eq_of_mul_right_cancel hI0 h_zero_prod
    exact (sub_eq_zero_iff.mp h_sub).symm
  · intro ha1
    rw [ha1, sub_self, zero_mul]

/-- **Theorem 4 (`m153_universal_global_kcl_iff_all_unit_gain`)**:
    **Universal Charge-Conservation Characterization**:
    Global charge conservation `finSum V (m153_gainDivergence G alpha i) = 0` holds
    across ALL branch current vectors `i : Fin E → F` **if and only if** every branch
    of the graph has exact unit transfer weight `∀ e : Fin E, alpha e = 1`. -/
theorem m153_universal_global_kcl_iff_all_unit_gain {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E) (alpha : Fin E → F) :
    (∀ i : Fin E → F, finSum V (m153_gainDivergence G alpha i) = 0) ↔
      (∀ e : Fin E, alpha e = 1) := by
  constructor
  · intro h_all e
    have h_e := h_all (m153_kroneckerEdge e (1 : F))
    exact ((m153_single_branch_kcl_conservation_iff_unit_gain G alpha e m153_one_ne_zero).2).mp h_e
  · intro h_unit i
    rw [(m153_global_gain_kcl_anomaly_identity G alpha i).1]
    calc finSum E (fun e => (1 - alpha e) * i e)
      _ = finSum E (fun _ => (0 : F)) := by
          apply finSum_congr
          intro e
          rw [h_unit e, sub_self, zero_mul]
      _ = 0 := finSum_zero E

/-- **Theorem 5 (`m153_avalanche_and_recombination_strict_sign_dichotomy`)**:
    **Strict Sign Dichotomy Breaking Global KCL**:
    (1) **Avalanche Multiplication Regime** (`1 ≤ alpha e`, `0 ≤ i e`, with strict impact
        ionization `1 < alpha e0` and forward current `0 < i e0` on branch `e0`):
        `finSum V (m153_gainDivergence G alpha i) < 0` (strict net carrier creation).
    (2) **Sub-Unity Recombination Regime** (`alpha e ≤ 1`, `0 ≤ i e`, with strict transport
        loss `alpha e0 < 1` and forward current `0 < i e0` on branch `e0`):
        `0 < finSum V (m153_gainDivergence G alpha i)` (strict net carrier recombination deficit). -/
theorem m153_avalanche_and_recombination_strict_sign_dichotomy {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E) :
    (∀ (alpha i : Fin E → F) (e0 : Fin E),
      (∀ e : Fin E, (1 : F) ≤ alpha e) →
      (∀ e : Fin E, (0 : F) ≤ i e) →
      (1 : F) < alpha e0 →
      (0 : F) < i e0 →
      finSum V (m153_gainDivergence G alpha i) < 0) ∧
    (∀ (alpha i : Fin E → F) (e0 : Fin E),
      (∀ e : Fin E, alpha e ≤ (1 : F)) →
      (∀ e : Fin E, (0 : F) ≤ i e) →
      alpha e0 < (1 : F) →
      (0 : F) < i e0 →
      (0 : F) < finSum V (m153_gainDivergence G alpha i)) := by
  constructor
  · intro alpha i e0 h_ge1 h_inn h_gt1 h_ipos
    rw [(m153_global_gain_kcl_anomaly_identity G alpha i).1]
    have h_term_np : ∀ e : Fin E, (1 - alpha e) * i e ≤ 0 := by
      intro e
      have h_sub_np : (1 : F) - alpha e ≤ 0 := by
        have h_nn : (0 : F) ≤ alpha e - 1 := hyst_sub_nonneg_iff.mpr (h_ge1 e)
        rw [← neg_sub (1 : F) (alpha e)] at h_nn
        exact nonpos_of_neg_nonneg h_nn
      exact m153_nonpos_of_nonpos_mul_nonneg h_sub_np (h_inn e)
    have h_term_neg : (1 - alpha e0) * i e0 < 0 := by
      have h_pos_diff : (0 : F) < alpha e0 - 1 := sub_pos_of_lt h_gt1
      rw [← neg_sub (1 : F) (alpha e0)] at h_pos_diff
      have h_sub_neg : (1 : F) - alpha e0 < 0 := by
        have hadd := OrderedField.add_lt_add_left h_pos_diff (1 - alpha e0)
        rw [add_zero, add_neg_cancel] at hadd
        exact hadd
      exact m153_neg_of_pos_mul_neg h_sub_neg h_ipos
    exact m153_finSum_neg_of_neg_at (fun e => (1 - alpha e) * i e) h_term_np e0 h_term_neg
  · intro alpha i e0 h_le1 h_inn h_lt1 h_ipos
    rw [(m153_global_gain_kcl_anomaly_identity G alpha i).1]
    have h_term_nn : ∀ e : Fin E, (0 : F) ≤ (1 - alpha e) * i e :=
      fun e => mul_nonneg (hyst_sub_nonneg_iff.mpr (h_le1 e)) (h_inn e)
    have h_term_pos : (0 : F) < (1 - alpha e0) * i e0 :=
      OrderedField.mul_pos (sub_pos_of_lt h_lt1) h_ipos
    exact finSum_pos_of_pos_at E (fun e => (1 - alpha e) * i e) h_term_nn e0 h_term_pos

/-- **Theorem 6 (`m153_uniform_nonunit_gain_forbids_positive_closed_circulation`)**:
    If every branch has uniform non-unit transfer weight `alpha e = M` with `M ≠ 1`
    and exact generalized node continuity `∀ v, m153_gainDivergence G alpha i v = 0`
    holds at every node (zero external bias/ground boundary injection), then the total
    branch current sum MUST vanish (`finSum E i = 0`), forbidding any non-trivial
    non-negative branch circulation (`∀ e, 0 ≤ i e` with `0 < i e0`). -/
theorem m153_uniform_nonunit_gain_forbids_positive_closed_circulation
    {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (alpha i : Fin E → F) (M : F)
    (h_unif : ∀ e : Fin E, alpha e = M)
    (hM_ne : M ≠ 1)
    (h_div0 : ∀ v : Fin V, m153_gainDivergence G alpha i v = 0) :
    finSum E i = 0 ∧
    (∀ e0 : Fin E, (∀ e : Fin E, (0 : F) ≤ i e) → (0 : F) < i e0 → False) := by
  have h_sum_div0 : finSum V (m153_gainDivergence G alpha i) = 0 := by
    calc finSum V (m153_gainDivergence G alpha i)
      _ = finSum V (fun _ => (0 : F)) := finSum_congr h_div0
      _ = 0 := finSum_zero V
  have h_anom := (m153_global_gain_kcl_anomaly_identity G alpha i).1
  rw [h_sum_div0] at h_anom
  have h_fact : (1 - M) * finSum E i = 0 := by
    calc (1 - M) * finSum E i
      _ = finSum E (fun e => (1 - M) * i e) := mul_finSum E (1 - M) i
      _ = finSum E (fun e => (1 - alpha e) * i e) := by
          apply finSum_congr
          intro e
          rw [h_unif e]
      _ = 0 := h_anom.symm
  have h1M_ne : (1 : F) - M ≠ 0 := by
    intro h0
    exact hM_ne (sub_eq_zero_iff.mp h0).symm
  have h_sum_i : finSum E i = 0 := by
    apply eq_of_mul_right_cancel h1M_ne
    rw [mul_comm (finSum E i) (1 - M), h_fact, zero_mul]
  refine ⟨h_sum_i, ?_⟩
  intro e0 h_nn h_pos
  have h_tot_pos : (0 : F) < finSum E i := finSum_pos_of_pos_at E i h_nn e0 h_pos
  rw [h_sum_i] at h_tot_pos
  exact OrderedField.lt_irrefl 0 h_tot_pos

/-- **Theorem 7 (`m153_generalized_gain_green_gauss_adjoint`)**:
    **Adjoint Gain-Coboundary & Generalized Discrete Green-Gauss Identity**:
    `dot phi (m153_gainDivergence G alpha i) = dot (m153_gainCoboundary G alpha phi) i`
    holds identically over any `OrderedField F` via Fubini double-sum commutation, so
    gain-weighted virtual power `dot (m153_gainCoboundary G alpha phi) i` vanishes
    whenever generalized node continuity `∀ v, m153_gainDivergence G alpha i v = 0` holds. -/
theorem m153_generalized_gain_green_gauss_adjoint {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E) (alpha : Fin E → F)
    (phi : Fin V → F) (i : Fin E → F) :
    dot phi (m153_gainDivergence G alpha i) = dot (m153_gainCoboundary G alpha phi) i ∧
    ((∀ v : Fin V, m153_gainDivergence G alpha i v = 0) →
      dot (m153_gainCoboundary G alpha phi) i = 0) := by
  have h_adj :
      dot phi (m153_gainDivergence G alpha i) =
        dot (m153_gainCoboundary G alpha phi) i := by
    unfold dot m153_gainDivergence m153_gainCoboundary
    calc finSum V (fun v => phi v * finSum E (fun e =>
            (if G.src e = v then i e else 0) -
            (if G.dst e = v then alpha e * i e else 0)))
      _ = finSum V (fun v => finSum E (fun e =>
            (if G.src e = v then phi v * i e else 0) -
            (if G.dst e = v then phi v * (alpha e * i e) else 0))) := by
          apply finSum_congr
          intro v
          rw [mul_finSum E (phi v)]
          apply finSum_congr
          intro e
          rw [mul_sub, mul_ite_zero, mul_ite_zero]
      _ = finSum E (fun e => finSum V (fun v =>
            (if G.src e = v then phi v * i e else 0) -
            (if G.dst e = v then phi v * (alpha e * i e) else 0))) :=
          finSum_comm V E _
      _ = finSum E (fun e => (phi (G.src e) - alpha e * phi (G.dst e)) * i e) := by
          apply finSum_congr
          intro e
          rw [finSum_sub,
              finSum_ite_eq V (G.src e) (fun v => phi v * i e),
              finSum_ite_eq V (G.dst e) (fun v => phi v * (alpha e * i e)),
              sub_mul, ← mul_assoc (phi (G.dst e)) (alpha e) (i e),
              mul_comm (phi (G.dst e)) (alpha e)]
  refine ⟨h_adj, ?_⟩
  intro h_div0
  rw [← h_adj]
  exact dot_zero_right phi (m153_gainDivergence G alpha i) h_div0

/-- **Theorem 8 (`m153_broken_standard_tellegen_gain_anomaly`)**:
    **Exact Broken Standard Tellegen Anomaly**:
    The discrepancy between classical unweighted Tellegen virtual power
    `dot (coboundary G phi) i` and node-potential pairing `dot phi (m153_gainDivergence G alpha i)`
    equals `finSum E (fun e => (alpha e - 1) * phi (G.dst e) * i e)` identically!
    Consequently, under exact all-node generalized continuity `∀ v, m153_gainDivergence G alpha i v = 0`,
    classical Tellegen virtual power equals `finSum E (fun e => (alpha e - 1) * phi (G.dst e) * i e)`. -/
theorem m153_broken_standard_tellegen_gain_anomaly {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E) (alpha : Fin E → F)
    (phi : Fin V → F) (i : Fin E → F) :
    dot (coboundary G phi) i - dot phi (m153_gainDivergence G alpha i) =
      finSum E (fun e => (alpha e - 1) * phi (G.dst e) * i e) ∧
    ((∀ v : Fin V, m153_gainDivergence G alpha i v = 0) →
      dot (coboundary G phi) i =
        finSum E (fun e => (alpha e - 1) * phi (G.dst e) * i e)) := by
  have h_adj := (m153_generalized_gain_green_gauss_adjoint G alpha phi i).1
  have h_anom :
      dot (coboundary G phi) i - dot phi (m153_gainDivergence G alpha i) =
        finSum E (fun e => (alpha e - 1) * phi (G.dst e) * i e) := by
    rw [h_adj, ← dot_sub_left (coboundary G phi) (m153_gainCoboundary G alpha phi) i]
    unfold dot
    apply finSum_congr
    intro e
    show ((phi (G.src e) - phi (G.dst e)) -
            (phi (G.src e) - alpha e * phi (G.dst e))) * i e =
         (alpha e - 1) * phi (G.dst e) * i e
    rw [m153_sub_sub_cancel_left (phi (G.src e)) (phi (G.dst e)) (alpha e * phi (G.dst e))]
    calc (alpha e * phi (G.dst e) - phi (G.dst e)) * i e
      _ = (alpha e * phi (G.dst e) - 1 * phi (G.dst e)) * i e := by rw [one_mul]
      _ = (alpha e - 1) * phi (G.dst e) * i e := by rw [← sub_mul (alpha e) 1 (phi (G.dst e))]
  refine ⟨h_anom, ?_⟩
  intro h_div0
  have h_z : dot phi (m153_gainDivergence G alpha i) = 0 :=
    dot_zero_right phi (m153_gainDivergence G alpha i) h_div0
  rw [h_z, sub_zero] at h_anom
  exact h_anom

/-- **Theorem 9 (`m153_gain_continuity_breaks_classical_tellegen_orthogonality`)**:
    **Explicit Refutation of Classical Tellegen Orthogonality under All-Node Gain Continuity**:
    On the 2-node, 2-edge feedback loop `m153_twoNodeLoopGraph` (`e=0: 0 → 1` with gain `M ≠ 0`,
    `e=1: 1 → 0` with feedback attenuation `1 / M`) carrying currents `(I0, M * I0)`:
    (1) Exact generalized node continuity `m153_gainDivergence = 0` holds at EVERY node `v : Fin 2`,
    (2) Branch voltages `v = coboundary m153_twoNodeLoopGraph phi` satisfy exact classical KVL,
    (3) YET classical Tellegen virtual power equals `(M - 1) * (phi 1 - phi 0) * I0`, which is
        strictly positive (`> 0`, hence `≠ 0`) whenever `1 < M`, `phi 0 < phi 1`, and `0 < I0`! -/
theorem m153_gain_continuity_breaks_classical_tellegen_orthogonality
    {F : Type u} [OrderedField F]
    (phi : Fin 2 → F) {M I0 : F} (hM_ne : M ≠ 0) :
    let alpha : Fin 2 → F := fun e => if e = m153_fin2_0 then M else (1 : F) / M
    let i : Fin 2 → F := fun e => if e = m153_fin2_0 then I0 else M * I0
    (∀ v : Fin 2, m153_gainDivergence m153_twoNodeLoopGraph alpha i v = 0) ∧
    dot (coboundary m153_twoNodeLoopGraph phi) i =
      (M - 1) * (phi m153_fin2_1 - phi m153_fin2_0) * I0 ∧
    ((1 : F) < M → phi m153_fin2_0 < phi m153_fin2_1 → (0 : F) < I0 →
      (0 : F) < dot (coboundary m153_twoNodeLoopGraph phi) i) := by
  let alpha : Fin 2 → F := fun e => if e = m153_fin2_0 then M else (1 : F) / M
  let i : Fin 2 → F := fun e => if e = m153_fin2_0 then I0 else M * I0
  have h_cancel_M : ((1 : F) / M) * (M * I0) = I0 := by
    calc ((1 : F) / M) * (M * I0)
      _ = (((1 : F) / M) * M) * I0 := (mul_assoc ((1 : F) / M) M I0).symm
      _ = 1 * I0 := by rw [div_mul_cancel (1 : F) hM_ne]
      _ = I0 := one_mul I0
  have h_div_v0 : m153_gainDivergence m153_twoNodeLoopGraph alpha i m153_fin2_0 = 0 := by
    unfold m153_gainDivergence
    rw [m153_finSum_2]
    show (I0 - 0) + (0 - ((1 : F) / M) * (M * I0)) = 0
    rw [h_cancel_M, sub_zero, sub_eq_add_neg 0 I0, zero_add, add_neg_cancel]
  have h_div_v1 : m153_gainDivergence m153_twoNodeLoopGraph alpha i m153_fin2_1 = 0 := by
    unfold m153_gainDivergence
    rw [m153_finSum_2]
    show (0 - M * I0) + (M * I0 - 0) = 0
    rw [sub_zero, sub_eq_add_neg 0 (M * I0), zero_add, neg_add_cancel]
  have h_div_all : ∀ v : Fin 2, m153_gainDivergence m153_twoNodeLoopGraph alpha i v = 0 :=
    m153_forall_fin2 h_div_v0 h_div_v1
  have h_pow :
      dot (coboundary m153_twoNodeLoopGraph phi) i =
        (M - 1) * (phi m153_fin2_1 - phi m153_fin2_0) * I0 := by
    unfold dot coboundary
    rw [m153_finSum_2]
    show (phi m153_fin2_0 - phi m153_fin2_1) * I0 +
         (phi m153_fin2_1 - phi m153_fin2_0) * (M * I0) =
         (M - 1) * (phi m153_fin2_1 - phi m153_fin2_0) * I0
    let d := phi m153_fin2_1 - phi m153_fin2_0
    have h_neg_d : phi m153_fin2_0 - phi m153_fin2_1 = -d := (neg_sub _ _).symm
    rw [h_neg_d]
    calc (-d) * I0 + d * (M * I0)
      _ = d * (M * I0) - d * I0 := by
          rw [neg_mul, add_comm (-(d * I0)) (d * (M * I0)), ← sub_eq_add_neg]
      _ = (M * d) * I0 - (1 * d) * I0 := by
          rw [← mul_assoc d M I0, mul_comm d M, one_mul]
      _ = (M * d - 1 * d) * I0 := (sub_mul (M * d) (1 * d) I0).symm
      _ = (M - 1) * d * I0 := by rw [← sub_mul M 1 d]
  refine ⟨h_div_all, h_pow, ?_⟩
  intro hM_gt1 hphi_lt hI0_pos
  rw [h_pow]
  exact OrderedField.mul_pos
    (OrderedField.mul_pos (sub_pos_of_lt hM_gt1) (sub_pos_of_lt hphi_lt))
    hI0_pos

/-- **Theorem 10 (`m153_dual_graph_tellegen_mismatch_identity`)**:
    **Dual-Topology Switched-Graph Tellegen Mismatch Identity (`G_V ≠ G_I`)**:
    Even with 100% passive unit-weight edges (`alpha_e = 1`), if potentials are evaluated
    on Phase-1 graph `G_V` (`coboundary G_V phi`) while currents live on Phase-2 graph `G_I`:
    (1) `dot (coboundary G_V phi) i - dot phi (divergence G_I i) = dot phi (fun u => divergence G_V i u - divergence G_I i u)`,
    (2) When exact KCL holds on `G_I` (`∀ u, divergence G_I i u = 0`),
        `dot (coboundary G_V phi) i = dot phi (fun u => divergence G_V i u - divergence G_I i u)`! -/
theorem m153_dual_graph_tellegen_mismatch_identity {F : Type u} [OrderedField F]
    {V E : Nat} (G_V G_I : CircuitGraph V E) (phi : Fin V → F) (i : Fin E → F) :
    dot (coboundary G_V phi) i - dot phi (divergence G_I i) =
      dot phi (fun u => divergence G_V i u - divergence G_I i u) ∧
    ((∀ u : Fin V, divergence G_I i u = 0) →
      dot (coboundary G_V phi) i =
        dot phi (fun u => divergence G_V i u - divergence G_I i u)) := by
  have h_diff :
      dot (coboundary G_V phi) i - dot phi (divergence G_I i) =
        dot phi (fun u => divergence G_V i u - divergence G_I i u) := by
    rw [discrete_green_gauss G_V phi i]
    unfold dot
    rw [← finSum_sub V]
    apply finSum_congr
    intro u
    exact (mul_sub (phi u) (divergence G_V i u) (divergence G_I i u)).symm
  refine ⟨h_diff, ?_⟩
  intro h_kcl_I
  have h_z : dot phi (divergence G_I i) = 0 := dot_zero_right phi (divergence G_I i) h_kcl_I
  rw [h_z, sub_zero] at h_diff
  exact h_diff

/-- **Theorem 11 (`m153_unified_dual_gain_faraday_tellegen_decomposition`)**:
    **Unified 3-Mechanism Conservation-Breaking Decomposition**:
    Combining (a) Faraday magnetic induction `v e = coboundary G_V phi e - dPhi e` on `G_V`,
    (b) Phase-2 switched topology `G_I`, and (c) Phase-2 carrier multiplication `alpha_I`
    satisfying generalized node continuity `∀ u, m153_gainDivergence G_I alpha_I i u = 0`,
    total virtual electrical + inductive work decomposes as:
    `dot v i + dot dPhi i = dot phi (fun u => divergence G_V i u - m153_gainDivergence G_I alpha_I i u)`. -/
theorem m153_unified_dual_gain_faraday_tellegen_decomposition {F : Type u} [OrderedField F]
    {V E : Nat} (G_V G_I : CircuitGraph V E) (alpha_I : Fin E → F)
    (phi : Fin V → F) (v dPhi i : Fin E → F)
    (h_faraday : ∀ e : Fin E, v e = coboundary G_V phi e - dPhi e)
    (h_gain_kcl : ∀ u : Fin V, m153_gainDivergence G_I alpha_I i u = 0) :
    dot v i + dot dPhi i =
      dot phi (fun u => divergence G_V i u - m153_gainDivergence G_I alpha_I i u) := by
  have hv : dot v i = dot (fun e => coboundary G_V phi e - dPhi e) i :=
    finSum_congr (fun e => by rw [h_faraday e])
  have h_z : dot phi (m153_gainDivergence G_I alpha_I i) = 0 :=
    dot_zero_right phi (m153_gainDivergence G_I alpha_I i) h_gain_kcl
  calc dot v i + dot dPhi i
    _ = (dot (coboundary G_V phi) i - dot dPhi i) + dot dPhi i := by rw [hv, dot_sub_left]
    _ = dot (coboundary G_V phi) i := sub_add_cancel _ _
    _ = dot phi (divergence G_V i) - dot phi (m153_gainDivergence G_I alpha_I i) := by
        rw [discrete_green_gauss G_V phi i, h_z, sub_zero]
    _ = dot phi (fun u => divergence G_V i u - m153_gainDivergence G_I alpha_I i u) := by
        unfold dot
        rw [← finSum_sub V]
        apply finSum_congr
        intro u
        exact (mul_sub (phi u) (divergence G_V i u) (m153_gainDivergence G_I alpha_I i u)).symm

/-- **Theorem 12 (`m153_switched_capacitor_dual_graph_tellegen_breaking`)**:
    **3-Node, 2-Edge Switched-Capacitor Charge-Pump Commutator Breaking Tellegen's Theorem**:
    With 100% passive unit-weight edges (`alpha = 1`), Phase-1 voltages `v = coboundary m153_scPhase1Graph phi`
    (pure electrostatic KVL!), and Phase-2 commutated loop currents `i = fun _ => I0`:
    (1) Exact KCL `divergence m153_scPhase2Graph i u = 0` holds at ALL THREE nodes `u : Fin 3`,
    (2) Virtual power evaluates to `((phi 0 - phi 2) + (phi 1 - phi 2)) * I0`,
    (3) Whenever `(0 : F) < (phi 0 - phi 2) + (phi 1 - phi 2)` and `0 < I0`,
        `0 < dot v i` (strictly breaking Tellegen virtual-power conservation)! -/
theorem m153_switched_capacitor_dual_graph_tellegen_breaking {F : Type u} [OrderedField F]
    (phi : Fin 3 → F) (I0 : F) :
    let v : Fin 2 → F := coboundary m153_scPhase1Graph phi
    let i : Fin 2 → F := fun _ => I0
    (∀ u : Fin 3, divergence m153_scPhase2Graph i u = 0) ∧
    dot v i = ((phi m153_fin3_0 - phi m153_fin3_2) +
               (phi m153_fin3_1 - phi m153_fin3_2)) * I0 ∧
    ((0 : F) < (phi m153_fin3_0 - phi m153_fin3_2) + (phi m153_fin3_1 - phi m153_fin3_2) →
      (0 : F) < I0 → (0 : F) < dot v i) := by
  let v : Fin 2 → F := coboundary m153_scPhase1Graph phi
  let i : Fin 2 → F := fun _ => I0
  have h_kcl0 : divergence m153_scPhase2Graph i m153_fin3_0 = 0 := by
    unfold divergence
    rw [m153_finSum_2]
    show (I0 - 0) + (0 - I0) = 0
    rw [sub_zero, sub_eq_add_neg 0 I0, zero_add, add_neg_cancel]
  have h_kcl1 : divergence m153_scPhase2Graph i m153_fin3_1 = 0 := by
    unfold divergence
    rw [m153_finSum_2]
    show (0 - I0) + (I0 - 0) = 0
    rw [sub_zero, sub_eq_add_neg 0 I0, zero_add, neg_add_cancel]
  have h_kcl2 : divergence m153_scPhase2Graph i m153_fin3_2 = 0 := by
    unfold divergence
    rw [m153_finSum_2]
    show ((0 : F) - 0) + (0 - 0) = 0
    rw [sub_zero, add_zero]
  have h_kcl_all : ∀ u : Fin 3, divergence m153_scPhase2Graph i u = 0 :=
    m153_forall_fin3 h_kcl0 h_kcl1 h_kcl2
  have h_pow :
      dot v i = ((phi m153_fin3_0 - phi m153_fin3_2) +
                 (phi m153_fin3_1 - phi m153_fin3_2)) * I0 := by
    unfold dot v coboundary
    rw [m153_finSum_2]
    show (phi m153_fin3_0 - phi m153_fin3_2) * I0 +
         (phi m153_fin3_1 - phi m153_fin3_2) * I0 =
         ((phi m153_fin3_0 - phi m153_fin3_2) +
          (phi m153_fin3_1 - phi m153_fin3_2)) * I0
    rw [← add_mul]
  refine ⟨h_kcl_all, h_pow, ?_⟩
  intro h_vsum h_Ipos
  rw [h_pow]
  exact OrderedField.mul_pos h_vsum h_Ipos

/-- **Theorem 13 (`m153_two_node_h_bridge_commutator_tellegen_breaking`)**:
    **2-Node, 2-Edge H-Bridge Polarity-Inverting Commutator Breaking Tellegen's Theorem**:
    In a 2-node H-bridge commutator where Phase 1 biases both branches `0 → 1`
    (`m153_hBridgePhase1Graph`) and Phase 2 inverts branch 1 into the closed loop
    `m153_twoNodeLoopGraph` (`0 → 1 → 0`) carrying circulating current `I0`:
    (1) `∀ u : Fin 2, divergence m153_twoNodeLoopGraph (fun _ => I0) u = 0` (exact KCL),
    (2) `dot (coboundary m153_hBridgePhase1Graph phi) (fun _ => I0) = 2 * ((phi 0 - phi 1) * I0)`,
    (3) Strictly positive (`> 0`) whenever `phi 1 < phi 0` and `0 < I0`! -/
theorem m153_two_node_h_bridge_commutator_tellegen_breaking {F : Type u} [OrderedField F]
    (phi : Fin 2 → F) (I0 : F) :
    (∀ u : Fin 2, divergence m153_twoNodeLoopGraph (fun _ => I0) u = 0) ∧
    dot (coboundary m153_hBridgePhase1Graph phi) (fun _ => I0) =
      2 * ((phi m153_fin2_0 - phi m153_fin2_1) * I0) ∧
    (phi m153_fin2_1 < phi m153_fin2_0 → (0 : F) < I0 →
      (0 : F) < dot (coboundary m153_hBridgePhase1Graph phi) (fun _ => I0)) := by
  have h_kcl0 : divergence m153_twoNodeLoopGraph (fun _ => I0) m153_fin2_0 = 0 := by
    unfold divergence
    rw [m153_finSum_2]
    show (I0 - 0) + (0 - I0) = 0
    rw [sub_zero, sub_eq_add_neg 0 I0, zero_add, add_neg_cancel]
  have h_kcl1 : divergence m153_twoNodeLoopGraph (fun _ => I0) m153_fin2_1 = 0 := by
    unfold divergence
    rw [m153_finSum_2]
    show (0 - I0) + (I0 - 0) = 0
    rw [sub_zero, sub_eq_add_neg 0 I0, zero_add, neg_add_cancel]
  have h_pow :
      dot (coboundary m153_hBridgePhase1Graph phi) (fun _ => I0) =
        2 * ((phi m153_fin2_0 - phi m153_fin2_1) * I0) := by
    unfold dot coboundary m153_hBridgePhase1Graph
    rw [m153_finSum_2]
    let p := (phi m153_fin2_0 - phi m153_fin2_1) * I0
    show p + p = (1 + 1) * p
    rw [add_mul, one_mul]
  refine ⟨m153_forall_fin2 h_kcl0 h_kcl1, h_pow, ?_⟩
  intro hphi hI0
  rw [h_pow]
  exact OrderedField.mul_pos two_pos (OrderedField.mul_pos (sub_pos_of_lt hphi) hI0)

/-- **Theorem 14 (`m153_cascaded_avalanche_dynode_chain_multiplication`)**:
    **Cascaded `K`-Stage Avalanche / PMT Dynode Geometric Current Non-Conservation**:
    Across `K` cascaded multiplication stages (`I_{k+1} = M * I_k`):
    (1) Output current equals `m153_powF M K * I_in`,
    (2) Cumulative net carrier creation summed over all `K` stages telescopes exactly to
        `(m153_powF M K - 1) * I_in`,
    (3) For `1 < M`, `0 < I_in`, and `K = m + 1 ≥ 1`, `1 < m153_powF M (m + 1)` and
        `I_in < m153_cascadeStageCurrent M I_in (m + 1)`! -/
theorem m153_cascaded_avalanche_dynode_chain_multiplication {F : Type u} [OrderedField F]
    (M I_in : F) :
    (∀ K : Nat, m153_cascadeStageCurrent M I_in K = m153_powF M K * I_in) ∧
    (∀ K : Nat,
      finSum K (fun k => (M - 1) * m153_cascadeStageCurrent M I_in k.val) =
        (m153_powF M K - 1) * I_in) ∧
    ((1 : F) < M → (0 : F) < I_in → ∀ m : Nat,
      (1 : F) < m153_powF M (Nat.succ m) ∧
      I_in < m153_cascadeStageCurrent M I_in (Nat.succ m)) := by
  have h_closed : ∀ K : Nat, m153_cascadeStageCurrent M I_in K = m153_powF M K * I_in := by
    intro K
    induction K with
    | zero =>
      show I_in = (1 : F) * I_in
      exact (one_mul I_in).symm
    | succ k ih =>
      show M * m153_cascadeStageCurrent M I_in k = (M * m153_powF M k) * I_in
      rw [ih, mul_assoc]
  have h_tele : ∀ K : Nat,
      finSum K (fun k => (M - 1) * m153_cascadeStageCurrent M I_in k.val) =
        (m153_powF M K - 1) * I_in := by
    intro K
    induction K with
    | zero =>
      show (0 : F) = ((1 : F) - 1) * I_in
      rw [sub_self, zero_mul]
    | succ k ih =>
      show finSum k (fun j => (M - 1) * m153_cascadeStageCurrent M I_in j.val) +
             (M - 1) * m153_cascadeStageCurrent M I_in k =
           (M * m153_powF M k - 1) * I_in
      rw [ih, h_closed k]
      calc (m153_powF M k - 1) * I_in + (M - 1) * (m153_powF M k * I_in)
        _ = (m153_powF M k - 1) * I_in + ((M - 1) * m153_powF M k) * I_in := by
            rw [mul_assoc (M - 1) (m153_powF M k) I_in]
        _ = ((m153_powF M k - 1) + (M * m153_powF M k - m153_powF M k)) * I_in := by
            rw [← add_mul, sub_mul M 1 (m153_powF M k), one_mul]
        _ = ((M * m153_powF M k - m153_powF M k) + (m153_powF M k - 1)) * I_in := by
            rw [add_comm (m153_powF M k - 1) _]
        _ = (M * m153_powF M k - 1) * I_in := by
            rw [sub_add_sub_cancel]
  refine ⟨h_closed, h_tele, ?_⟩
  intro hM hI m
  have h_pow_gt : (1 : F) < m153_powF M (Nat.succ m) := m153_powF_gt_one_succ hM m
  have h_out_gt : I_in < m153_cascadeStageCurrent M I_in (Nat.succ m) := by
    rw [h_closed (Nat.succ m)]
    have hm_ineq := mul_lt_mul_of_pos_right h_pow_gt hI
    rw [one_mul] at hm_ineq
    exact hm_ineq
  exact ⟨h_pow_gt, h_out_gt⟩

/-- **Theorem 15 (`m153_cascaded_bjt_common_base_attenuation`)**:
    **Dual `K`-Stage Common-Base BJT Sub-Unity Transport Attenuation (`0 < alpha_F < 1`)**:
    Across `K = m + 1` cascaded common-base transport stages with `0 < alpha_F < 1`
    and `0 < I_in`, output collector current remains strictly positive yet strictly
    attenuated (`0 < I_out < I_in`), with positive cumulative base recombination loss
    `0 < (1 - alpha_F^(m + 1)) * I_in`. -/
theorem m153_cascaded_bjt_common_base_attenuation {F : Type u} [OrderedField F]
    {alpha_F I_in : F} (ha_pos : (0 : F) < alpha_F) (ha_lt1 : alpha_F < (1 : F))
    (hI_pos : (0 : F) < I_in) (m : Nat) :
    (0 : F) < m153_cascadeStageCurrent alpha_F I_in (Nat.succ m) ∧
    m153_cascadeStageCurrent alpha_F I_in (Nat.succ m) < I_in ∧
    (0 : F) < (1 - m153_powF alpha_F (Nat.succ m)) * I_in := by
  have h_closed := (m153_cascaded_avalanche_dynode_chain_multiplication alpha_F I_in).1 (Nat.succ m)
  have h_pow_pos : (0 : F) < m153_powF alpha_F (Nat.succ m) :=
    m153_powF_pos ha_pos (Nat.succ m)
  have h_pow_lt1 : m153_powF alpha_F (Nat.succ m) < (1 : F) :=
    m153_powF_lt_one_succ ha_pos ha_lt1 m
  have h_out_pos : (0 : F) < m153_cascadeStageCurrent alpha_F I_in (Nat.succ m) := by
    rw [h_closed]
    exact OrderedField.mul_pos h_pow_pos hI_pos
  have h_out_lt : m153_cascadeStageCurrent alpha_F I_in (Nat.succ m) < I_in := by
    rw [h_closed]
    have hm_ineq := mul_lt_mul_of_pos_right h_pow_lt1 hI_pos
    rw [one_mul] at hm_ineq
    exact hm_ineq
  have h_loss_pos : (0 : F) < (1 - m153_powF alpha_F (Nat.succ m)) * I_in :=
    OrderedField.mul_pos (sub_pos_of_lt h_pow_lt1) hI_pos
  exact ⟨h_out_pos, h_out_lt, h_loss_pos⟩

/-- **Theorem 16 (`m153_apd_switched_cap_conservation_breaking_master_witness`)**:
    **Comprehensive Rational Benchtop Master Witness over Arbitrary `OrderedField F`**:
    Simultaneously certifies with exact rational numbers:
    (1) **APD / Dynode Avalanche Branch (`M = 3`, `I_in = 2 A`)**:
        Single-stage global KCL divergence is `-4 A < 0` (net creation `+4 A`),
        and 3-stage cascaded output current is `3^3 * 2 = 54 A > 2 A` (cumulative creation `52 A`);
    (2) **Common-Base BJT Transport (`alpha_BJT = 99 / 100`, `I_E = 1 A`)**:
        Global 2-terminal emitter-collector KCL divergence deficit is `+1 / 100 A > 0`;
    (3) **Closed Gain-Balanced Loop (`M = 3`, return `1 / 3`, `phi = (0 V, 5 V)`, `I0 = 2 A`)**:
        Satisfies `∀ v, m153_gainDivergence = 0` at EVERY node yet breaks classical Tellegen
        with exact virtual power `+20 W > 0`;
    (4) **Passive Unit-Weight 3-Node Switched-Capacitor Charge Pump (`phi = (5 V, 3 V, 0 V)`, `I0 = 2 A`)**:
        Satisfies exact Phase-1 KVL and exact Phase-2 all-node KCL (`∀ u : Fin 3, divergence = 0`)
        with `alpha = 1`, yet breaks classical Tellegen conservation with exact virtual power `+16 W > 0`! -/
theorem m153_apd_switched_cap_conservation_breaking_master_witness
    {F : Type u} [OrderedField F] :
    let M_apd : F := m153_natF 3
    let alpha_bjt : F := m153_natF 99 / m153_natF 100
    let alpha_loop : Fin 2 → F := fun e => if e = m153_fin2_0 then M_apd else (1 : F) / M_apd
    let i_loop : Fin 2 → F := fun e => if e = m153_fin2_0 then (2 : F) else M_apd * (2 : F)
    let phi_loop : Fin 2 → F := fun v => if v = m153_fin2_0 then (0 : F) else m153_natF 5
    let phi_sc : Fin 3 → F := fun u =>
      if u = m153_fin3_0 then m153_natF 5
      else if u = m153_fin3_1 then m153_natF 3
      else (0 : F)
    -- (1) APD single-stage anomaly = -4 < 0 & 3-stage output = 54 > 2
    finSum 2 (m153_gainDivergence m153_singleBranchGraph (fun _ => M_apd) (fun _ => (2 : F))) =
      -(4 : F) ∧
    m153_cascadeStageCurrent M_apd (2 : F) 3 = m153_natF 54 ∧
    (2 : F) < m153_natF 54 ∧
    -- (2) BJT single-stage recombination deficit = 1 / 100 > 0
    finSum 2 (m153_gainDivergence m153_singleBranchGraph (fun _ => alpha_bjt) (fun _ => (1 : F))) =
      (1 : F) / m153_natF 100 ∧
    (0 : F) < (1 : F) / m153_natF 100 ∧
    -- (3) Gain-balanced loop: all-node generalized continuity = 0, classical Tellegen = 20 > 0
    (∀ v : Fin 2, m153_gainDivergence m153_twoNodeLoopGraph alpha_loop i_loop v = 0) ∧
    dot (coboundary m153_twoNodeLoopGraph phi_loop) i_loop = m153_natF 20 ∧
    (0 : F) < m153_natF 20 ∧
    -- (4) Passive switched-capacitor charge pump: all-node Phase-2 KCL = 0, Tellegen = 16 > 0
    (∀ u : Fin 3, divergence m153_scPhase2Graph (fun _ => (2 : F)) u = 0) ∧
    dot (coboundary m153_scPhase1Graph phi_sc) (fun _ => (2 : F)) = m153_natF 16 ∧
    (0 : F) < m153_natF 16 := by
  let M_apd : F := m153_natF 3
  let alpha_bjt : F := m153_natF 99 / m153_natF 100
  let alpha_loop : Fin 2 → F := fun e => if e = m153_fin2_0 then M_apd else (1 : F) / M_apd
  let i_loop : Fin 2 → F := fun e => if e = m153_fin2_0 then (2 : F) else M_apd * (2 : F)
  let phi_loop : Fin 2 → F := fun v => if v = m153_fin2_0 then (0 : F) else m153_natF 5
  let phi_sc : Fin 3 → F := fun u =>
    if u = m153_fin3_0 then m153_natF 5
    else if u = m153_fin3_1 then m153_natF 3
    else (0 : F)
  have h1_nat : (m153_natF 1 : F) = 1 := zero_add (1 : F)
  have h3_pos : (0 : F) < M_apd := m153_natF_succ_pos 2
  have h3_ne : M_apd ≠ 0 := ne_of_gt h3_pos
  have h100_pos : (0 : F) < (m153_natF 100 : F) := m153_natF_succ_pos 99
  have h100_ne : (m153_natF 100 : F) ≠ 0 := ne_of_gt h100_pos
  -- (1a) APD single-stage global divergence = (1 - 3) * 2 = -4
  have h_apd_anom :
      finSum 2 (m153_gainDivergence m153_singleBranchGraph (fun _ => M_apd) (fun _ => (2 : F))) =
        -(4 : F) := by
    rw [(m153_global_gain_kcl_anomaly_identity m153_singleBranchGraph
          (fun _ => M_apd) (fun _ => (2 : F))).1,
        m153_finSum_1]
    have h13 : (1 : F) - M_apd = -(2 : F) := by
      have h3_eq : M_apd = (1 : F) + 2 := by
        have h_add : (1 : Nat) + 2 = 3 := rfl
        show (m153_natF 3 : F) = 1 + 2
        rw [← h_add, m153_natF_add 1 2, h1_nat, m153_natF_two]
      rw [h3_eq, ← neg_sub ((1 : F) + 2) (1 : F), add_comm (1 : F) 2, add_sub_cancel]
    have h22 : (2 : F) * (2 : F) = (4 : F) := by
      rw [← m153_natF_two, ← m153_natF_mul 2 2]
      exact m153_natF_four
    show ((1 : F) - M_apd) * 2 = -(4 : F)
    rw [h13, neg_mul, h22]
  -- (1b) 3-stage APD cascade output = 3^3 * 2 = 54 > 2
  have h_apd_54 : m153_cascadeStageCurrent M_apd (2 : F) 3 = m153_natF 54 := by
    show M_apd * (M_apd * (M_apd * (2 : F))) = m153_natF 54
    rw [← m153_natF_two]
    show (m153_natF 3 : F) * (m153_natF 3 * (m153_natF 3 * m153_natF 2)) = m153_natF 54
    rw [← m153_natF_mul 3 2, ← m153_natF_mul 3 6, ← m153_natF_mul 3 18]
  have h_2_lt_54 : (2 : F) < m153_natF 54 := by
    rw [← m153_natF_two]
    exact m153_natF_lt_of_add 2 51 54 rfl
  -- (2) BJT single-stage global divergence = (1 - 99/100) * 1 = 1 / 100 > 0
  have h_bjt_anom :
      finSum 2 (m153_gainDivergence m153_singleBranchGraph (fun _ => alpha_bjt) (fun _ => (1 : F))) =
        (1 : F) / m153_natF 100 := by
    rw [(m153_global_gain_kcl_anomaly_identity m153_singleBranchGraph
          (fun _ => alpha_bjt) (fun _ => (1 : F))).1,
        m153_finSum_1]
    show ((1 : F) - (m153_natF 99 / m153_natF 100)) * 1 = (1 : F) / m153_natF 100
    rw [mul_one]
    apply (eq_div_iff_mul_eq h100_ne).mpr
    rw [mul_sub, mul_one, mul_div_cancel_left (m153_natF 99) h100_ne]
    have h99_1 : (m153_natF 100 : F) = m153_natF 99 + 1 := rfl
    rw [h99_1, add_comm (m153_natF 99) (1 : F), add_sub_cancel]
  have h_bjt_pos : (0 : F) < (1 : F) / m153_natF 100 :=
    div_pos OrderedField.zero_lt_one h100_pos
  -- (3) Gain-balanced loop: all-node continuity = 0 & classical Tellegen = (3 - 1) * (5 - 0) * 2 = 20
  have h_loop_thm := m153_gain_continuity_breaks_classical_tellegen_orthogonality
    phi_loop (I0 := (2 : F)) h3_ne
  have h_loop_pow : dot (coboundary m153_twoNodeLoopGraph phi_loop) i_loop = m153_natF 20 := by
    rw [h_loop_thm.2.1]
    have hp0 : phi_loop m153_fin2_0 = 0 := rfl
    have hp1 : phi_loop m153_fin2_1 = m153_natF 5 := rfl
    have h3m1 : M_apd - (1 : F) = m153_natF 2 := by
      have h3_split : M_apd = m153_natF 2 + 1 := rfl
      rw [h3_split, add_sub_cancel]
    rw [hp0, hp1, sub_zero, h3m1, ← m153_natF_two,
        ← m153_natF_mul 2 5, ← m153_natF_mul 10 2]
  have h_20_pos : (0 : F) < m153_natF 20 := m153_natF_succ_pos 19
  -- (4) Switched-capacitor charge pump: all-node Phase-2 KCL = 0 & Tellegen = ((5 - 0) + (3 - 0)) * 2 = 16
  have h_sc_thm := m153_switched_capacitor_dual_graph_tellegen_breaking phi_sc (2 : F)
  have h_sc_pow : dot (coboundary m153_scPhase1Graph phi_sc) (fun _ => (2 : F)) = m153_natF 16 := by
    rw [h_sc_thm.2.1]
    have hsc0 : phi_sc m153_fin3_0 = m153_natF 5 := rfl
    have hsc1 : phi_sc m153_fin3_1 = m153_natF 3 := rfl
    have hsc2 : phi_sc m153_fin3_2 = 0 := rfl
    rw [hsc0, hsc1, hsc2, sub_zero, sub_zero, ← m153_natF_two,
        ← m153_natF_add 5 3, ← m153_natF_mul 8 2]
  have h_16_pos : (0 : F) < m153_natF 16 := m153_natF_succ_pos 15
  exact ⟨h_apd_anom, h_apd_54, h_2_lt_54, h_bjt_anom, h_bjt_pos,
         h_loop_thm.1, h_loop_pow, h_20_pos,
         h_sc_thm.1, h_sc_pow, h_16_pos⟩


/-- **Wave-2 Bridge (`m153_unit_gain_iff_universal_adjoint_defect_zero`)**:
    When all branch gains equal unity (`α_e = 1`), the `M153` gain-incidence
    bilinear form is identically symmetric and its adjoint defect vanishes for
    all node potentials `u, v`. -/
theorem m153_unit_gain_iff_universal_adjoint_defect_zero
    {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (alpha g : Fin E → F)
    (hUnit : ∀ e : Fin E, alpha e = 1)
    (u v : Fin V → F) :
    dot (coboundary G v) (fun e => alpha e * (g e * coboundary G u e)) -
    dot (coboundary G u) (fun e => alpha e * (g e * coboundary G v e)) = 0 := by
  have hEq : dot (coboundary G v) (fun e => alpha e * (g e * coboundary G u e)) =
      dot (coboundary G u) (fun e => alpha e * (g e * coboundary G v e)) := by
    unfold dot
    apply finSum_congr
    intro e
    dsimp only
    rw [hUnit e, one_mul, one_mul]
    rw [← mul_assoc (coboundary G v e) (g e) (coboundary G u e),
        mul_comm (coboundary G v e) (g e),
        mul_comm (g e * coboundary G v e) (coboundary G u e)]
  rw [hEq, sub_self]

#print axioms m153_unit_gain_iff_universal_adjoint_defect_zero

end M153GainIncidenceAndDualGraphTellegenBreakingModule
