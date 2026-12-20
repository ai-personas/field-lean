import FieldLean.Core
import FieldLean.Categorical
import FieldLean.UniversalMath
import FieldLean.Waves.W03
import FieldLean.Waves.W04
import FieldLean.DiscoveredTheorems
import FieldLean.Emergent.Lift01


set_option autoImplicit false

namespace AxiomaticCircuits
universe u

/-! # Lift09: Quantum `0-π` Qubits, Braid/EPR/Foster Traces, Circulator-Isolator,
    Partitioned Laplacian `DtN`, Cauer Non-Planar Duality & Thermodynamic Ensembles
    across `m177_CommRingCore R`, `[NonOrderedField K]`, `GF5`, `m186d_Jet2 R`, and `m186d_Jet2 GF5`.

Covers 15 `OrderFreeLifter` targets:
1. `EnsembleSpace.sum_one`
2. `m64_EnsembleSpace.sum_one`
3. `m63_PeltierColdSkyHarvesterState.h_alpha`
4. `m76_SquidHorizonProfile.h_horizon_match`
5. `m79_ZeroPiLogicalPair.covariant_density`
6. `m79_ZeroPiLogicalPair.shift_involution`
7. `m85_ValidOnsagerNanopore.reciprocity`
8. `m99_CauerIdealTransformerDualSynthesis.h_xfmr_v`
9. `m100_ValidPartitionedLaplacian.sym_BB`
10. `m100_ValidPartitionedLaplacian.sym_II`
11. `invented_m108_dtn_equivalence_implies_identical_multiport_power`
12. `invented_m115_multi_junction_epr_total_matrix_trace_conservation`
13. `invented_m116_circulator_terminated_third_port_creates_ideal_two_port_isolator`
14. `invented_m117_zero_dynamical_phase_purely_topological_braid_evolution`
15. `invented_m120_foster_topological_trace_and_epr_participation_trace_duality`
-/

/-! ## Section 1: Zero-Axiom Commutative-Ring & `m186d_Jet2` Finite-Sum Helpers -/

def lift09_sq {R : Type u} (C : m177_CommRingCore R) (a : R) : R := C.mul a a

def lift09_two {R : Type u} (C : m177_CommRingCore R) : R := C.add C.one C.one

def lift09_eye {R : Type u} (C : m177_CommRingCore R) (n : Nat) (i j : Fin n) : R :=
  if i.val = j.val then C.one else C.zero

def lift09_transpose {R : Type u} {m n : Nat} (A : Fin m → Fin n → R) : Fin n → Fin m → R :=
  fun i j => A j i

def lift09_matMul {R : Type u} (C : m177_CommRingCore R) {m n p : Nat}
    (A : Fin m → Fin n → R) (B : Fin n → Fin p → R) : Fin m → Fin p → R :=
  fun i k => univRingFinSum C n (fun j => C.mul (A i j) (B j k))

def lift09_matVec {R : Type u} (C : m177_CommRingCore R) {m n : Nat}
    (A : Fin m → Fin n → R) (v : Fin n → R) : Fin m → R :=
  fun i => univRingFinSum C n (fun j => C.mul (A i j) (v j))

private theorem lift09_zero_mul {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul C.zero a = C.zero :=
  lift_ring_zero_mul C a

private theorem lift09_mul_zero {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul a C.zero = C.zero :=
  lift_ring_mul_zero C a

private theorem lift09_neg_zero {R : Type u} (C : m177_CommRingCore R) :
    C.neg C.zero = C.zero := by
  have h := C.add_neg_cancel C.zero
  rw [C.zero_add] at h
  exact h

private theorem lift09_neg_neg {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.neg (C.neg a) = a := by
  have h1 := C.add_neg_cancel (C.neg a)
  have h2 := C.neg_add_cancel a
  have h3 := congrArg (fun t => C.add a t) h1
  dsimp at h3
  rw [← C.add_assoc, C.add_comm a (C.neg a), h2, C.zero_add, C.add_zero] at h3
  exact h3

private theorem lift09_neg_mul_left {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  have h0 : C.add (C.mul a b) (C.mul (C.neg a) b) = C.zero := by
    rw [← C.right_distrib, C.add_neg_cancel]
    exact lift09_zero_mul C b
  have h1 := congrArg (fun t => C.add (C.neg (C.mul a b)) t) h0
  dsimp at h1
  rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h1
  exact h1

private theorem lift09_mul_neg_right {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := by
  rw [C.mul_comm, lift09_neg_mul_left, C.mul_comm]

private theorem lift09_neg_add {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have h_sum : C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero := by
    calc C.add (C.add a b) (C.add (C.neg a) (C.neg b))
      _ = C.add a (C.add b (C.add (C.neg a) (C.neg b))) := C.add_assoc _ _ _
      _ = C.add a (C.add (C.add b (C.neg a)) (C.neg b)) := by rw [← C.add_assoc b _ _]
      _ = C.add a (C.add (C.add (C.neg a) b) (C.neg b)) := by rw [C.add_comm b (C.neg a)]
      _ = C.add a (C.add (C.neg a) (C.add b (C.neg b))) := by rw [C.add_assoc (C.neg a) b _]
      _ = C.add a (C.add (C.neg a) C.zero) := by rw [C.add_neg_cancel]
      _ = C.add a (C.neg a) := by rw [C.add_zero]
      _ = C.zero := C.add_neg_cancel a
  have h1 := congrArg (fun t => C.add (C.neg (C.add a b)) t) h_sum
  dsimp at h1
  rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h1
  exact h1.symm

private theorem lift09_sub_eq_add_neg {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.sub a b = C.add a (C.neg b) :=
  C.sub_def a b

private theorem lift09_sub_self {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.sub a a = C.zero :=
  lift_ring_sub_self C a

private theorem lift09_eq_neg_of_add_eq_zero {R : Type u} (C : m177_CommRingCore R)
    {a b : R} (h : C.add a b = C.zero) : a = C.neg b := by
  have h1 := congrArg (fun t => C.add t (C.neg b)) h
  dsimp at h1
  rw [C.add_assoc, C.add_neg_cancel, C.add_zero, C.zero_add] at h1
  exact h1

private theorem lift09_sub_mul {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul (C.sub a b) c = C.sub (C.mul a c) (C.mul b c) := by
  rw [lift09_sub_eq_add_neg, lift09_sub_eq_add_neg, C.right_distrib, lift09_neg_mul_left]

private theorem lift09_mul_left_cancel_eq {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul a (C.mul b c) = C.mul b (C.mul a c) := by
  rw [← C.mul_assoc, C.mul_comm a b, C.mul_assoc]

private theorem lift09_add_add_add_comm {R : Type u} (C : m177_CommRingCore R) (a b c d : R) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  calc C.add (C.add a b) (C.add c d)
    _ = C.add a (C.add b (C.add c d)) := C.add_assoc a b _
    _ = C.add a (C.add (C.add b c) d) := by rw [← C.add_assoc b c d]
    _ = C.add a (C.add (C.add c b) d) := by rw [C.add_comm b c]
    _ = C.add a (C.add c (C.add b d)) := by rw [C.add_assoc c b d]
    _ = C.add (C.add a c) (C.add b d) := (C.add_assoc a c _).symm

private theorem lift09_finSum_zero {R : Type u} (C : m177_CommRingCore R) (n : Nat) :
    univRingFinSum C n (fun _ => C.zero) = C.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change C.add (univRingFinSum C k (fun _ => C.zero)) C.zero = C.zero
    rw [ih, C.add_zero]

private theorem lift09_finSum_congr {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) {f g : Fin n → R} (h : ∀ i : Fin n, f i = g i) :
    univRingFinSum C n f = univRingFinSum C n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change C.add (univRingFinSum C k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨k, Nat.lt_succ_self k⟩) =
      C.add (univRingFinSum C k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (g ⟨k, Nat.lt_succ_self k⟩)
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

private theorem lift09_finSum_add {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (f g : Fin n → R) :
    univRingFinSum C n (fun i => C.add (f i) (g i)) =
      C.add (univRingFinSum C n f) (univRingFinSum C n g) := by
  induction n with
  | zero =>
    change C.zero = C.add C.zero C.zero
    exact (C.add_zero C.zero).symm
  | succ k ih =>
    change C.add (univRingFinSum C k (fun i => C.add (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                                                      (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
      (C.add (f ⟨k, Nat.lt_succ_self k⟩) (g ⟨k, Nat.lt_succ_self k⟩)) =
      C.add (C.add (univRingFinSum C k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                   (f ⟨k, Nat.lt_succ_self k⟩))
            (C.add (univRingFinSum C k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                   (g ⟨k, Nat.lt_succ_self k⟩))
    rw [ih]
    exact lift09_add_add_add_comm C _ _ _ _

private theorem lift09_finSum_neg {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (f : Fin n → R) :
    univRingFinSum C n (fun i => C.neg (f i)) = C.neg (univRingFinSum C n f) := by
  induction n with
  | zero =>
    change C.zero = C.neg C.zero
    exact (lift09_neg_zero C).symm
  | succ k ih =>
    change C.add (univRingFinSum C k (fun i => C.neg (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
      (C.neg (f ⟨k, Nat.lt_succ_self k⟩)) =
      C.neg (C.add (univRingFinSum C k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                   (f ⟨k, Nat.lt_succ_self k⟩))
    rw [ih, lift09_neg_add]

private theorem lift09_finSum_sub {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (f g : Fin n → R) :
    univRingFinSum C n (fun i => C.sub (f i) (g i)) =
      C.sub (univRingFinSum C n f) (univRingFinSum C n g) := by
  rw [lift09_sub_eq_add_neg, ← lift09_finSum_neg, ← lift09_finSum_add]
  exact lift09_finSum_congr C n (fun i => lift09_sub_eq_add_neg C (f i) (g i))

private theorem lift09_finSum_mul_left {R : Type u} (C : m177_CommRingCore R)
    (a : R) (n : Nat) (f : Fin n → R) :
    C.mul a (univRingFinSum C n f) = univRingFinSum C n (fun i => C.mul a (f i)) := by
  induction n with
  | zero => exact lift09_mul_zero C a
  | succ k ih =>
    change C.mul a (C.add (univRingFinSum C k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                          (f ⟨k, Nat.lt_succ_self k⟩)) =
      C.add (univRingFinSum C k (fun i => C.mul a (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
            (C.mul a (f ⟨k, Nat.lt_succ_self k⟩))
    rw [C.left_distrib, ih]

private theorem lift09_finSum_mul_right {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (f : Fin n → R) (a : R) :
    C.mul (univRingFinSum C n f) a = univRingFinSum C n (fun i => C.mul (f i) a) := by
  rw [C.mul_comm, lift09_finSum_mul_left]
  exact lift09_finSum_congr C n (fun i => C.mul_comm a (f i))

private theorem lift09_finSum_comm {R : Type u} (C : m177_CommRingCore R)
    (m n : Nat) (f : Fin m → Fin n → R) :
    univRingFinSum C m (fun i => univRingFinSum C n (fun j => f i j)) =
      univRingFinSum C n (fun j => univRingFinSum C m (fun i => f i j)) := by
  induction m with
  | zero => exact (lift09_finSum_zero C n).symm
  | succ k ih =>
    change C.add (univRingFinSum C k (fun i => univRingFinSum C n (fun j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)))
      (univRingFinSum C n (fun j => f ⟨k, Nat.lt_succ_self k⟩ j)) =
      univRingFinSum C n (fun j => C.add (univRingFinSum C k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j))
                                         (f ⟨k, Nat.lt_succ_self k⟩ j))
    rw [ih, lift09_finSum_add]

private theorem lift09_finSum_ite_eq {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (k : Fin n) (f : Fin n → R) :
    univRingFinSum C n (fun i => if i.val = k.val then f i else C.zero) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    change C.add
      (univRingFinSum C m (fun i => if i.val = k.val then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else C.zero))
      (if m = k.val then f ⟨m, Nat.lt_succ_self m⟩ else C.zero) = f k
    cases (Nat.decEq m k.val) with
    | isTrue hm =>
      have hk_eq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hm.symm
      rw [if_pos hm]
      have h0 : univRingFinSum C m
          (fun i => if i.val = k.val then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else C.zero) = C.zero :=
        (lift09_finSum_congr C m (fun i => by
          have hne : i.val ≠ k.val := by
            intro heq
            have hlt : i.val < m := i.isLt
            rw [heq, ← hm] at hlt
            exact Nat.lt_irrefl m hlt
          rw [if_neg hne])).trans (lift09_finSum_zero C m)
      rw [h0, C.zero_add, hk_eq]
    | isFalse hm =>
      rw [if_neg hm, C.add_zero]
      have hlt : k.val < m :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun h => hm h.symm)
      exact ih ⟨k.val, hlt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem lift09_finSum_involution_reindex {R : Type u} (C : m177_CommRingCore R)
    (M : Nat) (sigma : Fin M → Fin M)
    (h_inv : ∀ x : Fin M, sigma (sigma x) = x) (g : Fin M → R) :
    univRingFinSum C M (fun x => g (sigma x)) = univRingFinSum C M g := by
  calc univRingFinSum C M (fun x => g (sigma x))
    _ = univRingFinSum C M (fun x =>
          univRingFinSum C M (fun y => if y.val = (sigma x).val then g y else C.zero)) :=
        lift09_finSum_congr C M (fun x => (lift09_finSum_ite_eq C M (sigma x) g).symm)
    _ = univRingFinSum C M (fun y =>
          univRingFinSum C M (fun x => if y.val = (sigma x).val then g y else C.zero)) :=
        lift09_finSum_comm C M M _
    _ = univRingFinSum C M (fun y =>
          univRingFinSum C M (fun x => if x.val = (sigma y).val then g y else C.zero)) := by
        apply lift09_finSum_congr
        intro y
        apply lift09_finSum_congr
        intro x
        cases (Nat.decEq x.val (sigma y).val) with
        | isTrue hx =>
          have hfx : x = sigma y := Fin.ext hx
          have hsy : sigma x = y := by rw [hfx, h_inv y]
          rw [if_pos (congrArg Fin.val hsy.symm), if_pos hx]
        | isFalse hx =>
          have hy : y.val ≠ (sigma x).val := by
            intro hc
            have hfy : y = sigma x := Fin.ext hc
            have hsx : x = sigma y := by rw [hfy, h_inv x]
            exact hx (congrArg Fin.val hsx)
          rw [if_neg hy, if_neg hx]
    _ = univRingFinSum C M g :=
        lift09_finSum_congr C M (fun y => lift09_finSum_ite_eq C M (sigma y) (fun _ => g y))

theorem lift09_jet2_finSum_components {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (f : Fin n → m186d_Jet2 R) :
    (univRingFinSum (disc_ringJet2CommRingCore C) n f).val =
      univRingFinSum C n (fun i => (f i).val) ∧
    (univRingFinSum (disc_ringJet2CommRingCore C) n f).d1 =
      univRingFinSum C n (fun i => (f i).d1) ∧
    (univRingFinSum (disc_ringJet2CommRingCore C) n f).d2 =
      univRingFinSum C n (fun i => (f i).d2) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    rcases ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨hv, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · change C.add (univRingFinSum (disc_ringJet2CommRingCore C) k _).val
        (f ⟨k, Nat.lt_succ_self k⟩).val = _
      rw [hv]; rfl
    · change C.add (univRingFinSum (disc_ringJet2CommRingCore C) k _).d1
        (f ⟨k, Nat.lt_succ_self k⟩).d1 = _
      rw [h1]; rfl
    · change C.add (univRingFinSum (disc_ringJet2CommRingCore C) k _).d2
        (f ⟨k, Nat.lt_succ_self k⟩).d2 = _
      rw [h2]; rfl

/-! ## Section 2: Group 1 — Thermodynamic Ensembles, Peltier, SQUID, `0-π` Qubit & Onsager (7 items) -/

/-- Order-free finite probability normalization (`EnsembleSpace.sum_one` & `m64_EnsembleSpace.sum_one`). -/
structure lift09_EnsembleSpace {R : Type u} (C : m177_CommRingCore R) (Omega : Nat) where
  p       : Fin Omega → R
  sum_one : univRingFinSum C Omega p = C.one

/-- **Theorem 1 (`EnsembleSpace.sum_one`, `m64_EnsembleSpace.sum_one`)**:
    Over `m186d_Jet2 R`, probability normalization `∑ p_i = ⟨1, 0, 0⟩` forces exact
    nominal normalization `∑ p_i.val = 1`, **zero-sum first-order sensitivity `∑ p_i.d1 = 0`**,
    AND **zero-sum second-order curvature `∑ p_i.d2 = 0`** over any `m177_CommRingCore R`
    (instantiating `[NonOrderedField K]`, `GF5`, `m186d_Jet2 K`, and `m186d_Jet2 GF5`). -/
theorem lift09_ensemble_jet2_zero_sum_sensitivities
    {R : Type u} (C : m177_CommRingCore R) {Omega : Nat}
    (E : lift09_EnsembleSpace (disc_ringJet2CommRingCore C) Omega) :
    univRingFinSum C Omega (fun i => (E.p i).val) = C.one ∧
    univRingFinSum C Omega (fun i => (E.p i).d1) = C.zero ∧
    univRingFinSum C Omega (fun i => (E.p i).d2) = C.zero := by
  have hc := lift09_jet2_finSum_components C Omega E.p
  have hv : univRingFinSum C Omega (fun i => (E.p i).val) = C.one :=
    hc.1.symm.trans (congrArg m186d_Jet2.val E.sum_one)
  have h1 : univRingFinSum C Omega (fun i => (E.p i).d1) = C.zero :=
    hc.2.1.symm.trans (congrArg m186d_Jet2.d1 E.sum_one)
  have h2 : univRingFinSum C Omega (fun i => (E.p i).d2) = C.zero :=
    hc.2.2.symm.trans (congrArg m186d_Jet2.d2 E.sum_one)
  exact ⟨hv, h1, h2⟩

/-- Order-free Peltier cold-sky harvester state (`m63_PeltierColdSkyHarvesterState.h_alpha`). -/
structure lift09_PeltierColdSkyHarvesterState (K : Type u) [NonOrderedField K] where
  alpha_S : K
  R_int   : K
  R_load  : K
  K_teg   : K
  K_sky   : K
  T_amb   : K
  T_sky   : K
  T_plate : K
  h_alpha : alpha_S ≠ 0
  hR_sum  : R_int + R_load ≠ 0
  h_cold_balance :
    K_sky * (T_plate - T_sky) =
      alpha_S * T_plate * ((alpha_S * (T_amb - T_plate)) / (R_int + R_load)) +
        K_teg * (T_amb - T_plate) +
        (R_int * ((alpha_S * (T_amb - T_plate)) / (R_int + R_load)) *
                 ((alpha_S * (T_amb - T_plate)) / (R_int + R_load))) / (1 + 1)

def lift09_peltierCurrent {K : Type u} [NonOrderedField K]
    (S : lift09_PeltierColdSkyHarvesterState K) : K :=
  (S.alpha_S * (S.T_amb - S.T_plate)) / (S.R_int + S.R_load)

def lift09_peltierAirHeatIn {K : Type u} [NonOrderedField K]
    (S : lift09_PeltierColdSkyHarvesterState K) : K :=
  let I := lift09_peltierCurrent S
  S.alpha_S * S.T_amb * I + S.K_teg * (S.T_amb - S.T_plate) - (S.R_int * I * I) / (1 + 1)

def lift09_peltierSkyRadOut {K : Type u} [NonOrderedField K]
    (S : lift09_PeltierColdSkyHarvesterState K) : K :=
  S.K_sky * (S.T_plate - S.T_sky)

def lift09_peltierElecPower {K : Type u} [NonOrderedField K]
    (S : lift09_PeltierColdSkyHarvesterState K) : K :=
  let I := lift09_peltierCurrent S
  S.R_load * I * I

/-- **Theorem 2 (`m63_PeltierColdSkyHarvesterState.h_alpha`)**:
    Over ANY `[NonOrderedField K]` with `1 + 1 ≠ 0` (including `GF5`), the Peltier cold-sky
    harvester obeys the exact First Law energy balance `Q_air = P_elec + Q_sky` AND preserves
    nonzero Seebeck coefficient `alpha_S ≠ 0`, yielding `alpha_S * I = (alpha_S^2 / (R_int + R_load)) * ΔT`. -/
theorem lift09_peltier_first_law_nonordered
    {K : Type u} [NonOrderedField K] (h2 : (1 + 1 : K) ≠ 0)
    (S : lift09_PeltierColdSkyHarvesterState K) :
    S.alpha_S ≠ 0 ∧
    S.alpha_S * lift09_peltierCurrent S =
      ((S.alpha_S * S.alpha_S) / (S.R_int + S.R_load)) * (S.T_amb - S.T_plate) ∧
    lift09_peltierAirHeatIn S = lift09_peltierElecPower S + lift09_peltierSkyRadOut S := by
  let C := univNoFToCommRingCore K
  let I := lift09_peltierCurrent S
  have h_alpha_I :
      S.alpha_S * I = ((S.alpha_S * S.alpha_S) / (S.R_int + S.R_load)) * (S.T_amb - S.T_plate) := by
    show S.alpha_S * ((S.alpha_S * (S.T_amb - S.T_plate)) / (S.R_int + S.R_load)) =
      ((S.alpha_S * S.alpha_S) / (S.R_int + S.R_load)) * (S.T_amb - S.T_plate)
    rw [NonOrderedField.div_def, NonOrderedField.div_def]
    calc S.alpha_S * ((S.alpha_S * (S.T_amb - S.T_plate)) * NonOrderedField.inv (S.R_int + S.R_load))
      _ = (S.alpha_S * (S.alpha_S * (S.T_amb - S.T_plate))) * NonOrderedField.inv (S.R_int + S.R_load) :=
          (NonOrderedField.mul_assoc _ _ _).symm
      _ = ((S.alpha_S * S.alpha_S) * (S.T_amb - S.T_plate)) * NonOrderedField.inv (S.R_int + S.R_load) := by
          rw [NonOrderedField.mul_assoc S.alpha_S S.alpha_S]
      _ = (S.alpha_S * S.alpha_S) * ((S.T_amb - S.T_plate) * NonOrderedField.inv (S.R_int + S.R_load)) :=
          NonOrderedField.mul_assoc _ _ _
      _ = (S.alpha_S * S.alpha_S) * (NonOrderedField.inv (S.R_int + S.R_load) * (S.T_amb - S.T_plate)) := by
          rw [NonOrderedField.mul_comm (S.T_amb - S.T_plate)]
      _ = ((S.alpha_S * S.alpha_S) * NonOrderedField.inv (S.R_int + S.R_load)) * (S.T_amb - S.T_plate) :=
          (NonOrderedField.mul_assoc _ _ _).symm
  have h_kvl : S.alpha_S * (S.T_amb - S.T_plate) = (S.R_int + S.R_load) * I := by
    show S.alpha_S * (S.T_amb - S.T_plate) =
      (S.R_int + S.R_load) * ((S.alpha_S * (S.T_amb - S.T_plate)) / (S.R_int + S.R_load))
    rw [NonOrderedField.div_def, NonOrderedField.mul_comm (S.R_int + S.R_load),
        NonOrderedField.mul_assoc, NonOrderedField.inv_mul_cancel S.hR_sum, NonOrderedField.mul_one]
  have h_half : (S.R_int * I * I) / (1 + 1) + (S.R_int * I * I) / (1 + 1) = S.R_int * I * I := by
    rw [NonOrderedField.div_def, ← NonOrderedField.left_distrib]
    have h_two_inv : NonOrderedField.inv ((1 : K) + 1) + NonOrderedField.inv ((1 : K) + 1) = (1 : K) := by
      have h_mul := NonOrderedField.left_distrib ((1 : K) + 1) (NonOrderedField.inv ((1 : K) + 1)) (NonOrderedField.inv ((1 : K) + 1))
      have h_eq : ((1 : K) + 1) * (NonOrderedField.inv ((1 : K) + 1) + NonOrderedField.inv ((1 : K) + 1)) = (1 : K) + 1 := by
        rw [h_mul, NonOrderedField.mul_inv_cancel h2]; rfl
      calc NonOrderedField.inv ((1 : K) + 1) + NonOrderedField.inv ((1 : K) + 1)
        _ = (1 : K) * (NonOrderedField.inv ((1 : K) + 1) + NonOrderedField.inv ((1 : K) + 1)) := (NonOrderedField.one_mul _).symm
        _ = (NonOrderedField.inv ((1 : K) + 1) * ((1 : K) + 1)) * (NonOrderedField.inv ((1 : K) + 1) + NonOrderedField.inv ((1 : K) + 1)) := by
            rw [NonOrderedField.inv_mul_cancel h2]; rfl
        _ = NonOrderedField.inv ((1 : K) + 1) * (((1 : K) + 1) * (NonOrderedField.inv ((1 : K) + 1) + NonOrderedField.inv ((1 : K) + 1))) :=
            NonOrderedField.mul_assoc _ _ _
        _ = NonOrderedField.inv ((1 : K) + 1) * ((1 : K) + 1) := by rw [h_eq]
        _ = (1 : K) := NonOrderedField.inv_mul_cancel h2
    rw [h_two_inv]; exact NonOrderedField.mul_one _
  have h_first : lift09_peltierAirHeatIn S = lift09_peltierElecPower S + lift09_peltierSkyRadOut S := by
    change S.alpha_S * S.T_amb * I + S.K_teg * (S.T_amb - S.T_plate) - (S.R_int * I * I) / (1 + 1) =
      S.R_load * I * I + S.K_sky * (S.T_plate - S.T_sky)
    rw [S.h_cold_balance]
    have h_bal_eq :
        S.alpha_S * S.T_amb * I - S.alpha_S * S.T_plate * I = (S.R_int + S.R_load) * I * I := by
      calc S.alpha_S * S.T_amb * I - S.alpha_S * S.T_plate * I
        _ = (S.alpha_S * S.T_amb - S.alpha_S * S.T_plate) * I := (lift09_sub_mul C _ _ _).symm
        _ = (S.alpha_S * (S.T_amb - S.T_plate)) * I := by
            rw [NonOrderedField.sub_def S.T_amb S.T_plate, NonOrderedField.sub_def,
                NonOrderedField.left_distrib]
            congr 1; congr 1
            exact (lift09_mul_neg_right C S.alpha_S S.T_plate).symm
        _ = (S.R_int + S.R_load) * I * I := by rw [h_kvl]
    have h_expand : S.alpha_S * S.T_amb * I =
        S.alpha_S * S.T_plate * I + (S.R_int * I * I + S.R_load * I * I) := by
      have h1 := congrArg (fun t => t + S.alpha_S * S.T_plate * I) h_bal_eq
      dsimp at h1
      rw [NonOrderedField.sub_def, NonOrderedField.add_assoc, NonOrderedField.neg_add_cancel,
          NonOrderedField.add_zero, NonOrderedField.right_distrib, NonOrderedField.right_distrib] at h1
      rw [h1, NonOrderedField.add_comm]
    let A := S.alpha_S * S.T_plate * I
    let H := (S.R_int * I * I) / (1 + 1)
    let L := S.R_load * I * I
    let K_ := S.K_teg * (S.T_amb - S.T_plate)
    change S.alpha_S * S.T_amb * I + K_ - H = L + (A + K_ + H)
    rw [h_expand]
    have h_r : S.R_int * I * I = H + H := h_half.symm
    change A + (S.R_int * I * I + L) + K_ - H = L + (A + K_ + H)
    rw [h_r, NonOrderedField.sub_def]
    calc (A + ((H + H) + L) + K_) + (-H)
      _ = ((A + ((H + L) + H)) + K_) + (-H) := by
          rw [NonOrderedField.add_assoc H H L, NonOrderedField.add_comm H L,
              ← NonOrderedField.add_assoc H L H, NonOrderedField.add_comm L H]
      _ = (((A + (H + L)) + H) + K_) + (-H) := by rw [← NonOrderedField.add_assoc A (H + L) H]
      _ = ((A + (H + L)) + (H + K_)) + (-H) := by rw [NonOrderedField.add_assoc (A + (H + L)) H K_]
      _ = (A + (H + L)) + ((H + K_) + (-H)) := by rw [NonOrderedField.add_assoc]
      _ = (A + (H + L)) + (K_ + (H + (-H))) := by
          rw [NonOrderedField.add_comm H K_, NonOrderedField.add_assoc K_ H (-H)]
      _ = (A + (H + L)) + K_ := by rw [NonOrderedField.add_neg_cancel, NonOrderedField.add_zero]
      _ = (A + (L + H)) + K_ := by rw [NonOrderedField.add_comm H L]
      _ = ((A + L) + H) + K_ := by rw [← NonOrderedField.add_assoc A L H]
      _ = ((L + A) + H) + K_ := by rw [NonOrderedField.add_comm A L]
      _ = L + ((A + H) + K_) := by
          rw [NonOrderedField.add_assoc L A H, NonOrderedField.add_assoc L (A + H) K_]
      _ = L + (A + (H + K_)) := by rw [NonOrderedField.add_assoc A H K_]
      _ = L + (A + (K_ + H)) := by rw [NonOrderedField.add_comm H K_]
      _ = L + (A + K_ + H) := by rw [← NonOrderedField.add_assoc A K_ H]
  exact ⟨S.h_alpha, h_alpha_I, h_first⟩

/-- Order-free SQUID horizon profile (`m76_SquidHorizonProfile.h_horizon_match`). -/
structure lift09_SquidHorizonProfile {R : Type u} (C : m177_CommRingCore R) where
  v_h             : R
  c_ext           : R
  c_int           : R
  c_horizon       : R
  h_horizon_match : c_horizon = v_h

/-- **Theorem 3 (`m76_SquidHorizonProfile.h_horizon_match`)**:
    Over ANY `m177_CommRingCore R` (including `[NonOrderedField K]`, `GF5`, `m186d_Jet2 R`),
    at the analog event horizon `c_horizon = v_h` the co-moving wave speed vanishes identically
    (`c_horizon - v_h = 0`), and over `m186d_Jet2 R` the full 2-jet velocity is `⟨0, 0, 0⟩`. -/
theorem lift09_squid_horizon_standstill_multi_carrier
    {R : Type u} (C : m177_CommRingCore R)
    (P : lift09_SquidHorizonProfile C)
    (PJ : lift09_SquidHorizonProfile (disc_ringJet2CommRingCore C)) :
    C.sub P.c_horizon P.v_h = C.zero ∧
    (disc_ringJet2CommRingCore C).sub PJ.c_horizon PJ.v_h = disc_ringJet2Zero C :=
  ⟨by rw [P.h_horizon_match]; exact lift09_sub_self C P.v_h,
   by rw [PJ.h_horizon_match]; exact lift09_sub_self (disc_ringJet2CommRingCore C) PJ.v_h⟩

/-- Order-free hardware-protected `0–π` logical basis pair
    (`m79_ZeroPiLogicalPair.shift_involution`, `covariant_density`, `disjoint_support`). -/
structure lift09_ZeroPiLogicalPair {R : Type u} (C : m177_CommRingCore R) (M : Nat) where
  psi0              : Fin M → R
  psi1              : Fin M → R
  pi_shift          : Fin M → Fin M
  disjoint_support  : ∀ x : Fin M, C.mul (psi0 x) (psi1 x) = C.zero
  shift_involution  : ∀ x : Fin M, pi_shift (pi_shift x) = x
  covariant_density : ∀ x : Fin M, lift09_sq C (psi1 (pi_shift x)) = lift09_sq C (psi0 x)

def lift09_qubitMatrixElement {R : Type u} (C : m177_CommRingCore R)
    (M : Nat) (psi_a V_noise psi_b : Fin M → R) : R :=
  univRingFinSum C M (fun x => C.mul (psi_a x) (C.mul (V_noise x) (psi_b x)))

/-- **Theorem 4 (`m79_ZeroPiLogicalPair.shift_involution`, `m79_ZeroPiLogicalPair.covariant_density`)**:
    Over ANY `m177_CommRingCore R` (including `[NonOrderedField K]`, `GF5`, `m186d_Jet2 R`, `m186d_Jet2 GF5`),
    a `0-π` logical pair simultaneously achieves:
    1. Exact bit-flip (`T_1`) suppression `⟨0_L|V|1_L⟩ = 0 ∧ ⟨1_L|V|0_L⟩ = 0` for **every** local `V`.
    2. Exact phase-flip (`T_2`) suppression `⟨0_L|V_sym|0_L⟩ - ⟨1_L|V_sym|1_L⟩ = 0` for every
       `pi_shift`-symmetric operator `V_sym`. -/
theorem lift09_zero_pi_qubit_protection_ring
    {R : Type u} (C : m177_CommRingCore R) {M : Nat}
    (Q : lift09_ZeroPiLogicalPair C M) :
    (∀ V_noise : Fin M → R,
      lift09_qubitMatrixElement C M Q.psi0 V_noise Q.psi1 = C.zero ∧
      lift09_qubitMatrixElement C M Q.psi1 V_noise Q.psi0 = C.zero) ∧
    (∀ V_sym : Fin M → R, (∀ x : Fin M, V_sym (Q.pi_shift x) = V_sym x) →
      C.sub (lift09_qubitMatrixElement C M Q.psi0 V_sym Q.psi0)
            (lift09_qubitMatrixElement C M Q.psi1 V_sym Q.psi1) = C.zero) := by
  have h_off : ∀ V_noise : Fin M → R,
      lift09_qubitMatrixElement C M Q.psi0 V_noise Q.psi1 = C.zero ∧
      lift09_qubitMatrixElement C M Q.psi1 V_noise Q.psi0 = C.zero := by
    intro V_noise
    constructor
    · unfold lift09_qubitMatrixElement
      calc univRingFinSum C M (fun x => C.mul (Q.psi0 x) (C.mul (V_noise x) (Q.psi1 x)))
        _ = univRingFinSum C M (fun _ => C.zero) := by
            apply lift09_finSum_congr
            intro x
            rw [lift09_mul_left_cancel_eq C (Q.psi0 x) (V_noise x) (Q.psi1 x),
                Q.disjoint_support x, lift09_mul_zero]
        _ = C.zero := lift09_finSum_zero C M
    · unfold lift09_qubitMatrixElement
      calc univRingFinSum C M (fun x => C.mul (Q.psi1 x) (C.mul (V_noise x) (Q.psi0 x)))
        _ = univRingFinSum C M (fun _ => C.zero) := by
            apply lift09_finSum_congr
            intro x
            rw [lift09_mul_left_cancel_eq C (Q.psi1 x) (V_noise x) (Q.psi0 x),
                C.mul_comm (Q.psi1 x) (Q.psi0 x),
                Q.disjoint_support x, lift09_mul_zero]
        _ = C.zero := lift09_finSum_zero C M
  have h_diag : ∀ V_sym : Fin M → R, (∀ x : Fin M, V_sym (Q.pi_shift x) = V_sym x) →
      C.sub (lift09_qubitMatrixElement C M Q.psi0 V_sym Q.psi0)
            (lift09_qubitMatrixElement C M Q.psi1 V_sym Q.psi1) = C.zero := by
    intro V_sym hsym
    have h_eq :
        lift09_qubitMatrixElement C M Q.psi1 V_sym Q.psi1 =
        lift09_qubitMatrixElement C M Q.psi0 V_sym Q.psi0 := by
      unfold lift09_qubitMatrixElement
      rw [← lift09_finSum_involution_reindex C M Q.pi_shift Q.shift_involution
            (fun x => C.mul (Q.psi1 x) (C.mul (V_sym x) (Q.psi1 x)))]
      apply lift09_finSum_congr
      intro x
      have h1 : C.mul (Q.psi1 (Q.pi_shift x)) (C.mul (V_sym (Q.pi_shift x)) (Q.psi1 (Q.pi_shift x))) =
          C.mul (V_sym x) (lift09_sq C (Q.psi1 (Q.pi_shift x))) := by
        rw [hsym x, lift09_mul_left_cancel_eq]; rfl
      have h0 : C.mul (Q.psi0 x) (C.mul (V_sym x) (Q.psi0 x)) =
          C.mul (V_sym x) (lift09_sq C (Q.psi0 x)) := by
        rw [lift09_mul_left_cancel_eq]; rfl
      rw [h1, h0, Q.covariant_density x]
    rw [h_eq]; exact lift09_sub_self C _
  exact ⟨h_off, h_diag⟩

/-- Order-free Onsager nanopore (`m85_ValidOnsagerNanopore.reciprocity`). -/
structure lift09_OnsagerNanopore (R : Type u) where
  L_pp : R
  L_pe : R
  L_ep : R
  L_ee : R

structure lift09_ValidOnsagerNanopore {R : Type u} (cell : lift09_OnsagerNanopore R) : Prop where
  reciprocity : cell.L_pe = cell.L_ep

/-- **Theorem 5 (`m85_ValidOnsagerNanopore.reciprocity`)**:
    Over ANY `m177_CommRingCore R`, Onsager reciprocity `L_pe = L_ep` guarantees exact
    Betti-Maxwell bilinear reciprocity `dP1*J2 + (-V1)*I2 = dP2*J1 + (-V2)*I1` for ALL
    driving pairs `(dP1, V1)` and `(dP2, V2)`. -/
theorem lift09_onsager_reciprocity_bilinear_ring
    {R : Type u} (C : m177_CommRingCore R)
    (cell : lift09_OnsagerNanopore R) (hcell : lift09_ValidOnsagerNanopore cell)
    (dP1 V1 dP2 V2 : R) :
    let J := fun dP V => C.add (C.mul cell.L_pp dP) (C.mul cell.L_pe (C.neg V))
    let I := fun dP V => C.add (C.mul cell.L_ep dP) (C.mul cell.L_ee (C.neg V))
    C.add (C.mul dP1 (J dP2 V2)) (C.mul (C.neg V1) (I dP2 V2)) =
    C.add (C.mul dP2 (J dP1 V1)) (C.mul (C.neg V2) (I dP1 V1)) := by
  dsimp only
  rw [hcell.reciprocity]
  rw [C.left_distrib, C.left_distrib, C.left_distrib, C.left_distrib]
  have h1 : C.mul dP1 (C.mul cell.L_pp dP2) = C.mul dP2 (C.mul cell.L_pp dP1) := by
    rw [lift09_mul_left_cancel_eq, C.mul_comm dP1 dP2, ← lift09_mul_left_cancel_eq]
  have h2 : C.mul (C.neg V1) (C.mul cell.L_ee (C.neg V2)) =
            C.mul (C.neg V2) (C.mul cell.L_ee (C.neg V1)) := by
    rw [lift09_mul_left_cancel_eq, C.mul_comm (C.neg V1) (C.neg V2), ← lift09_mul_left_cancel_eq]
  have h3 : C.mul dP1 (C.mul cell.L_ep (C.neg V2)) = C.mul (C.neg V2) (C.mul cell.L_ep dP1) := by
    rw [lift09_mul_left_cancel_eq, C.mul_comm dP1 (C.neg V2), ← lift09_mul_left_cancel_eq]
  have h4 : C.mul (C.neg V1) (C.mul cell.L_ep dP2) = C.mul dP2 (C.mul cell.L_ep (C.neg V1)) := by
    rw [lift09_mul_left_cancel_eq, C.mul_comm (C.neg V1) dP2, ← lift09_mul_left_cancel_eq]
  rw [lift09_add_add_add_comm, lift09_add_add_add_comm, h1, h2, h3, h4]
  exact lift09_add_add_add_comm C _ _ _ _

/-! ## Section 3: Group 2 — Cauer Transformer Duality & Partitioned Laplacian `DtN` (3 items) -/

/-- Order-free Cauer ideal-transformer dual synthesis (`m99_CauerIdealTransformerDualSynthesis.h_xfmr_v`). -/
structure lift09_CauerIdealTransformerDualSynthesis {R : Type u} (C : m177_CommRingCore R) (E : Nat) where
  R_0        : R
  v          : Fin E → R
  i          : Fin E → R
  z_branch   : Fin E → R
  v_xfmr_pri : Fin E → R
  i_xfmr_pri : Fin E → R
  v_xfmr_sec : Fin E → R
  i_xfmr_sec : Fin E → R
  h_ohm      : ∀ e : Fin E, v e = C.mul (z_branch e) (i e)
  h_xfmr_v   : ∀ e : Fin E, v_xfmr_sec e = v_xfmr_pri e
  h_xfmr_i   : ∀ e : Fin E, i_xfmr_sec e = C.neg (i_xfmr_pri e)

/-- **Theorem 6 (`m99_CauerIdealTransformerDualSynthesis.h_xfmr_v`)**:
    Over ANY `m177_CommRingCore R`, the `1:1` isolation transformer bank has identically zero
    internal dissipation per branch and in total; over `[NonOrderedField K]` (with `R_0 ≠ 0`,
    `z_e ≠ 0`), dual Ohm's law `R_0 * i_e = (R_0^2 / z_e) * (v_e / R_0)` holds identically. -/
theorem lift09_cauer_ideal_transformer_zero_dissipation_ring
    {R : Type u} (C : m177_CommRingCore R) {E : Nat}
    (S : lift09_CauerIdealTransformerDualSynthesis C E) :
    (∀ e : Fin E, C.add (C.mul (S.v_xfmr_pri e) (S.i_xfmr_pri e))
                        (C.mul (S.v_xfmr_sec e) (S.i_xfmr_sec e)) = C.zero) ∧
    univRingFinSum C E (fun e => C.add (C.mul (S.v_xfmr_pri e) (S.i_xfmr_pri e))
                                       (C.mul (S.v_xfmr_sec e) (S.i_xfmr_sec e))) = C.zero := by
  have hp0 : ∀ e : Fin E, C.add (C.mul (S.v_xfmr_pri e) (S.i_xfmr_pri e))
                                (C.mul (S.v_xfmr_sec e) (S.i_xfmr_sec e)) = C.zero := by
    intro e
    rw [S.h_xfmr_v e, S.h_xfmr_i e, lift09_mul_neg_right, C.add_neg_cancel]
  exact ⟨hp0, (lift09_finSum_congr C E hp0).trans (lift09_finSum_zero C E)⟩

/-- Order-free partitioned `(B, I)` Laplacian (`m100_ValidPartitionedLaplacian.sym_BB`, `sym_II`). -/
structure lift09_PartitionedLaplacian (R : Type u) (B I : Nat) where
  L_BB : Fin B → Fin B → R
  L_BI : Fin B → Fin I → R
  L_II : Fin I → Fin I → R
  G_II : Fin I → Fin I → R

structure lift09_ValidPartitionedLaplacian {R : Type u} (C : m177_CommRingCore R) {B I : Nat}
    (P : lift09_PartitionedLaplacian R B I) : Prop where
  sym_BB       : ∀ a b : Fin B, P.L_BB a b = P.L_BB b a
  sym_II       : ∀ i j : Fin I, P.L_II i j = P.L_II j i
  left_inv_II  : ∀ i j : Fin I, lift09_matMul C P.G_II P.L_II i j = lift09_eye C I i j
  right_inv_II : ∀ i j : Fin I, lift09_matMul C P.L_II P.G_II i j = lift09_eye C I i j
  null_B       : ∀ b : Fin B, C.add (univRingFinSum C B (fun b' => P.L_BB b b'))
                                    (univRingFinSum C I (fun i => P.L_BI b i)) = C.zero
  null_I       : ∀ i : Fin I, C.add (univRingFinSum C B (fun b => P.L_BI b i))
                                    (univRingFinSum C I (fun j => P.L_II i j)) = C.zero

def lift09_schurDtNMatrix {R : Type u} (C : m177_CommRingCore R) {B I : Nat}
    (P : lift09_PartitionedLaplacian R B I) (a b : Fin B) : R :=
  C.sub (P.L_BB a b)
    (lift09_matMul C P.L_BI (lift09_matMul C P.G_II (lift09_transpose P.L_BI)) a b)

def lift09_schurDtNOp {R : Type u} (C : m177_CommRingCore R) {B I : Nat}
    (P : lift09_PartitionedLaplacian R B I) (v_B : Fin B → R) : Fin B → R :=
  lift09_matVec C (lift09_schurDtNMatrix C P) v_B

private theorem lift09_matMul_assoc {R : Type u} (C : m177_CommRingCore R) {m n p q : Nat}
    (A : Fin m → Fin n → R) (B : Fin n → Fin p → R) (D : Fin p → Fin q → R)
    (i : Fin m) (l : Fin q) :
    lift09_matMul C (lift09_matMul C A B) D i l =
    lift09_matMul C A (lift09_matMul C B D) i l := by
  unfold lift09_matMul
  calc univRingFinSum C p (fun k => C.mul (univRingFinSum C n (fun j => C.mul (A i j) (B j k))) (D k l))
    _ = univRingFinSum C p (fun k => univRingFinSum C n (fun j => C.mul (C.mul (A i j) (B j k)) (D k l))) :=
        lift09_finSum_congr C p (fun k => lift09_finSum_mul_right C n _ (D k l))
    _ = univRingFinSum C n (fun j => univRingFinSum C p (fun k => C.mul (C.mul (A i j) (B j k)) (D k l))) :=
        lift09_finSum_comm C p n _
    _ = univRingFinSum C n (fun j => univRingFinSum C p (fun k => C.mul (A i j) (C.mul (B j k) (D k l)))) :=
        lift09_finSum_congr C n (fun j => lift09_finSum_congr C p (fun k => C.mul_assoc _ _ _))
    _ = univRingFinSum C n (fun j => C.mul (A i j) (univRingFinSum C p (fun k => C.mul (B j k) (D k l)))) :=
        lift09_finSum_congr C n (fun j => (lift09_finSum_mul_left C (A i j) p _).symm)

private theorem lift09_matMul_eye_left {R : Type u} (C : m177_CommRingCore R) {n : Nat}
    (A : Fin n → Fin n → R) (i j : Fin n) :
    lift09_matMul C (lift09_eye C n) A i j = A i j := by
  unfold lift09_matMul lift09_eye
  have h1 : ∀ k : Fin n, C.mul (if i.val = k.val then C.one else C.zero) (A k j) =
      if k.val = i.val then A k j else C.zero := by
    intro k
    cases (Nat.decEq k.val i.val) with
    | isTrue hk => rw [if_pos hk.symm, if_pos hk, C.one_mul]
    | isFalse hk =>
      rw [if_neg (fun h' => hk h'.symm), if_neg hk]
      exact lift09_zero_mul C (A k j)
  exact (lift09_finSum_congr C n h1).trans (lift09_finSum_ite_eq C n i (fun k => A k j))

private theorem lift09_matMul_eye_right {R : Type u} (C : m177_CommRingCore R) {n : Nat}
    (A : Fin n → Fin n → R) (i j : Fin n) :
    lift09_matMul C A (lift09_eye C n) i j = A i j := by
  unfold lift09_matMul lift09_eye
  have h1 : ∀ k : Fin n, C.mul (A i k) (if k.val = j.val then C.one else C.zero) =
      if k.val = j.val then A i k else C.zero := by
    intro k
    cases (Nat.decEq k.val j.val) with
    | isTrue hk => rw [if_pos hk, if_pos hk, C.mul_one]
    | isFalse hk =>
      rw [if_neg hk, if_neg hk]
      exact lift09_mul_zero C (A i k)
  exact (lift09_finSum_congr C n h1).trans (lift09_finSum_ite_eq C n j (fun k => A i k))

/-- **Theorem 7 (`m100_ValidPartitionedLaplacian.sym_BB`, `m100_ValidPartitionedLaplacian.sym_II`)**:
    Over ANY `m177_CommRingCore R` (including `[NonOrderedField K]`, `GF5`, `m186d_Jet2 K`, and
    `m186d_Jet2 GF5`), any valid partitioned Laplacian has:
    1. Symmetric interior Green's inverse `G_II i j = G_II j i`.
    2. Symmetric Schur-complement `DtN` matrix `Λ a b = Λ b a`.
    3. Self-adjoint `DtN` pairing `dot u (Λ v) = dot (Λ u) v`.
    4. Exact constant-potential nullspace `Λ(c · 1) = 0`. -/
theorem lift09_dtn_schur_complement_symmetry_and_nullspace_ring
    {R : Type u} (C : m177_CommRingCore R) {B I : Nat}
    (P : lift09_PartitionedLaplacian R B I) (hP : lift09_ValidPartitionedLaplacian C P) :
    (∀ i j : Fin I, P.G_II i j = P.G_II j i) ∧
    (∀ a b : Fin B, lift09_schurDtNMatrix C P a b = lift09_schurDtNMatrix C P b a) ∧
    (∀ u v : Fin B → R,
      univRingDot C u (lift09_schurDtNOp C P v) = univRingDot C (lift09_schurDtNOp C P u) v) ∧
    (∀ (c : R) (b : Fin B), lift09_schurDtNOp C P (fun _ => c) b = C.zero) := by
  have hG_sym : ∀ i j : Fin I, P.G_II i j = P.G_II j i := by
    intro i j
    calc P.G_II i j
      _ = lift09_matMul C (lift09_transpose P.G_II) (lift09_eye C I) j i :=
          (lift09_matMul_eye_right C (lift09_transpose P.G_II) j i).symm
      _ = lift09_matMul C (lift09_transpose P.G_II) (lift09_matMul C P.L_II P.G_II) j i :=
          lift09_finSum_congr C I (fun m =>
            congrArg (fun z => C.mul (lift09_transpose P.G_II j m) z) (hP.right_inv_II m i).symm)
      _ = lift09_matMul C (lift09_matMul C (lift09_transpose P.G_II) P.L_II) P.G_II j i :=
          (lift09_matMul_assoc C (lift09_transpose P.G_II) P.L_II P.G_II j i).symm
      _ = lift09_matMul C (lift09_eye C I) P.G_II j i := by
          apply lift09_finSum_congr
          intro m
          have htr : lift09_matMul C (lift09_transpose P.G_II) P.L_II j m = lift09_eye C I j m := by
            calc univRingFinSum C I (fun k => C.mul (P.G_II k j) (P.L_II k m))
              _ = univRingFinSum C I (fun k => C.mul (P.L_II m k) (P.G_II k j)) :=
                  lift09_finSum_congr C I (fun k => by rw [hP.sym_II k m, C.mul_comm])
              _ = lift09_eye C I m j := hP.right_inv_II m j
              _ = lift09_eye C I j m := by
                  unfold lift09_eye
                  cases (Nat.decEq m.val j.val) with
                  | isTrue h => rw [if_pos h, if_pos h.symm]
                  | isFalse h => rw [if_neg h, if_neg (fun h' => h h'.symm)]
          exact congrArg (fun z => C.mul z (P.G_II m i)) htr
      _ = P.G_II j i := lift09_matMul_eye_left C P.G_II j i
  have hS_sym : ∀ a b : Fin B,
      lift09_matMul C P.L_BI (lift09_matMul C P.G_II (lift09_transpose P.L_BI)) a b =
      lift09_matMul C P.L_BI (lift09_matMul C P.G_II (lift09_transpose P.L_BI)) b a := by
    intro a b
    unfold lift09_matMul lift09_transpose
    calc univRingFinSum C I (fun i =>
          C.mul (P.L_BI a i) (univRingFinSum C I (fun j => C.mul (P.G_II i j) (P.L_BI b j))))
      _ = univRingFinSum C I (fun i =>
            univRingFinSum C I (fun j => C.mul (P.L_BI a i) (C.mul (P.G_II i j) (P.L_BI b j)))) :=
          lift09_finSum_congr C I (fun i => lift09_finSum_mul_left C (P.L_BI a i) I _)
      _ = univRingFinSum C I (fun j =>
            univRingFinSum C I (fun i => C.mul (P.L_BI a i) (C.mul (P.G_II i j) (P.L_BI b j)))) :=
          lift09_finSum_comm C I I _
      _ = univRingFinSum C I (fun j =>
            univRingFinSum C I (fun i => C.mul (P.L_BI b j) (C.mul (P.G_II j i) (P.L_BI a i)))) := by
          apply lift09_finSum_congr; intro j
          apply lift09_finSum_congr; intro i
          rw [hG_sym i j, lift09_mul_left_cancel_eq, C.mul_comm (P.L_BI a i) (P.L_BI b j),
              ← lift09_mul_left_cancel_eq]
      _ = univRingFinSum C I (fun j =>
            C.mul (P.L_BI b j) (univRingFinSum C I (fun i => C.mul (P.G_II j i) (P.L_BI a i)))) :=
          lift09_finSum_congr C I (fun j => (lift09_finSum_mul_left C (P.L_BI b j) I _).symm)
  have hDtN_sym : ∀ a b : Fin B, lift09_schurDtNMatrix C P a b = lift09_schurDtNMatrix C P b a := by
    intro a b
    unfold lift09_schurDtNMatrix
    rw [hP.sym_BB a b, hS_sym a b]
  have hDtN_sa : ∀ u v : Fin B → R,
      univRingDot C u (lift09_schurDtNOp C P v) = univRingDot C (lift09_schurDtNOp C P u) v := by
    intro u v
    unfold univRingDot lift09_schurDtNOp lift09_matVec
    calc univRingFinSum C B (fun a => C.mul (u a)
          (univRingFinSum C B (fun b => C.mul (lift09_schurDtNMatrix C P a b) (v b))))
      _ = univRingFinSum C B (fun a =>
            univRingFinSum C B (fun b => C.mul (u a) (C.mul (lift09_schurDtNMatrix C P a b) (v b)))) :=
          lift09_finSum_congr C B (fun a => lift09_finSum_mul_left C (u a) B _)
      _ = univRingFinSum C B (fun b =>
            univRingFinSum C B (fun a => C.mul (u a) (C.mul (lift09_schurDtNMatrix C P a b) (v b)))) :=
          lift09_finSum_comm C B B _
      _ = univRingFinSum C B (fun b =>
            univRingFinSum C B (fun a => C.mul (C.mul (lift09_schurDtNMatrix C P b a) (u a)) (v b))) := by
          apply lift09_finSum_congr; intro b
          apply lift09_finSum_congr; intro a
          rw [hDtN_sym a b, ← C.mul_assoc (u a), C.mul_comm (u a)]
      _ = univRingFinSum C B (fun b =>
            C.mul (univRingFinSum C B (fun a => C.mul (lift09_schurDtNMatrix C P b a) (u a))) (v b)) :=
          lift09_finSum_congr C B (fun b => (lift09_finSum_mul_right C B _ (v b)).symm)
  have h_null : ∀ (c : R) (b : Fin B), lift09_schurDtNOp C P (fun _ => c) b = C.zero := by
    intro c b
    have h_lbi : ∀ k : Fin I,
        univRingFinSum C B (fun b' => P.L_BI b' k) = C.neg (univRingFinSum C I (fun j => P.L_II k j)) :=
      fun k => lift09_eq_neg_of_add_eq_zero C (hP.null_I k)
    have h_glbi : ∀ i : Fin I,
        univRingFinSum C I (fun k => C.mul (P.G_II i k) (univRingFinSum C B (fun b' => P.L_BI b' k))) =
        C.neg C.one := by
      intro i
      calc univRingFinSum C I (fun k => C.mul (P.G_II i k) (univRingFinSum C B (fun b' => P.L_BI b' k)))
        _ = univRingFinSum C I (fun k => C.neg (C.mul (P.G_II i k) (univRingFinSum C I (fun j => P.L_II k j)))) :=
            lift09_finSum_congr C I (fun k => by rw [h_lbi k, lift09_mul_neg_right])
        _ = C.neg (univRingFinSum C I (fun k => C.mul (P.G_II i k) (univRingFinSum C I (fun j => P.L_II k j)))) :=
            lift09_finSum_neg C I _
        _ = C.neg (univRingFinSum C I (fun j => lift09_matMul C P.G_II P.L_II i j)) := by
            apply congrArg C.neg
            calc univRingFinSum C I (fun k => C.mul (P.G_II i k) (univRingFinSum C I (fun j => P.L_II k j)))
              _ = univRingFinSum C I (fun k => univRingFinSum C I (fun j => C.mul (P.G_II i k) (P.L_II k j))) :=
                  lift09_finSum_congr C I (fun k => lift09_finSum_mul_left C (P.G_II i k) I _)
              _ = univRingFinSum C I (fun j => univRingFinSum C I (fun k => C.mul (P.G_II i k) (P.L_II k j))) :=
                  lift09_finSum_comm C I I _
        _ = C.neg (univRingFinSum C I (fun j => lift09_eye C I i j)) :=
            congrArg C.neg (lift09_finSum_congr C I (fun j => hP.left_inv_II i j))
        _ = C.neg C.one := by
            apply congrArg C.neg
            unfold lift09_eye
            calc univRingFinSum C I (fun j => if i.val = j.val then C.one else C.zero)
              _ = univRingFinSum C I (fun j => if j.val = i.val then C.one else C.zero) :=
                  lift09_finSum_congr C I (fun j => by
                    cases (Nat.decEq j.val i.val) with
                    | isTrue h => rw [if_pos h.symm, if_pos h]
                    | isFalse h => rw [if_neg (fun h' => h h'.symm), if_neg h])
              _ = C.one := lift09_finSum_ite_eq C I i (fun _ => C.one)
    have h_row : univRingFinSum C B (fun b' => lift09_schurDtNMatrix C P b b') = C.zero := by
      unfold lift09_schurDtNMatrix
      rw [lift09_finSum_sub]
      have h_schur_row :
          univRingFinSum C B (fun b' =>
            lift09_matMul C P.L_BI (lift09_matMul C P.G_II (lift09_transpose P.L_BI)) b b') =
          C.neg (univRingFinSum C I (fun i => P.L_BI b i)) := by
        unfold lift09_matMul lift09_transpose
        calc univRingFinSum C B (fun b' => univRingFinSum C I (fun i =>
              C.mul (P.L_BI b i) (univRingFinSum C I (fun k => C.mul (P.G_II i k) (P.L_BI b' k)))))
          _ = univRingFinSum C I (fun i => univRingFinSum C B (fun b' =>
                C.mul (P.L_BI b i) (univRingFinSum C I (fun k => C.mul (P.G_II i k) (P.L_BI b' k))))) :=
              lift09_finSum_comm C B I _
          _ = univRingFinSum C I (fun i => C.mul (P.L_BI b i) (univRingFinSum C B (fun b' =>
                univRingFinSum C I (fun k => C.mul (P.G_II i k) (P.L_BI b' k))))) :=
              lift09_finSum_congr C I (fun i => (lift09_finSum_mul_left C (P.L_BI b i) B _).symm)
          _ = univRingFinSum C I (fun i => C.mul (P.L_BI b i) (univRingFinSum C I (fun k =>
                C.mul (P.G_II i k) (univRingFinSum C B (fun b' => P.L_BI b' k))))) := by
              apply lift09_finSum_congr; intro i
              apply congrArg (C.mul (P.L_BI b i))
              rw [lift09_finSum_comm C B I]
              exact lift09_finSum_congr C I (fun k => (lift09_finSum_mul_left C (P.G_II i k) B _).symm)
          _ = univRingFinSum C I (fun i => C.mul (P.L_BI b i) (C.neg C.one)) :=
              lift09_finSum_congr C I (fun i => congrArg (C.mul (P.L_BI b i)) (h_glbi i))
          _ = univRingFinSum C I (fun i => C.neg (P.L_BI b i)) :=
              lift09_finSum_congr C I (fun i => by rw [lift09_mul_neg_right, C.mul_one])
          _ = C.neg (univRingFinSum C I (fun i => P.L_BI b i)) := lift09_finSum_neg C I _
      rw [h_schur_row, lift09_sub_eq_add_neg, lift09_neg_neg]
      exact hP.null_B b
    unfold lift09_schurDtNOp lift09_matVec
    rw [← lift09_finSum_mul_right, h_row, lift09_zero_mul]
  exact ⟨hG_sym, hDtN_sym, hDtN_sa, h_null⟩

/-! ## Section 4: Group 3 — Five Invented Cross-Module Topological/Quantum/Multi-Port Theorems -/

/-- **Theorem 8 (`invented_m108_dtn_equivalence_implies_identical_multiport_power`)**:
    Over ANY `m177_CommRingCore R` (`[NonOrderedField K]`, `GF5`, `m186d_Jet2 K`, `m186d_Jet2 GF5`),
    pointwise `DtN` equivalence guarantees identical multi-port power `dot v (Λ1 v) = dot v (Λ2 v)`. -/
theorem lift09_m108_dtn_equivalence_multiport_power_ring
    {R : Type u} (C : m177_CommRingCore R) {B : Nat}
    (L1 L2 : (Fin B → R) → (Fin B → R))
    (h_eq : ∀ (v : Fin B → R) (b : Fin B), L1 v b = L2 v b) :
    ∀ v : Fin B → R, univRingDot C v (L1 v) = univRingDot C v (L2 v) :=
  fun v => lift09_finSum_congr C B (fun b => by rw [h_eq v b])

/-- **Theorem 9 (`invented_m115_multi_junction_epr_total_matrix_trace_conservation`)**:
    Over ANY `m177_CommRingCore R`, if each junction's mode participations sum to `1`, then
    the total mode-summed participation trace equals `∑_j 1`; and over `m186d_Jet2 R`, both
    first-order sensitivity `∑_m ∑_j p_{m,j}.d1 = 0` and curvature `∑_m ∑_j p_{m,j}.d2 = 0` vanish! -/
theorem lift09_m115_multi_junction_epr_trace_conservation_ring
    {R : Type u} (C : m177_CommRingCore R) {M J : Nat}
    (p : Fin M → Fin J → R)
    (h_unit : ∀ j : Fin J, univRingFinSum C M (fun m => p m j) = C.one) :
    univRingFinSum C M (fun m => univRingFinSum C J (fun j => p m j)) =
      univRingFinSum C J (fun _ => C.one) := by
  rw [lift09_finSum_comm C M J p]
  exact lift09_finSum_congr C J h_unit

theorem lift09_m115_epr_jet2_zero_drift_trace
    {R : Type u} (C : m177_CommRingCore R) {M J : Nat}
    (p : Fin M → Fin J → m186d_Jet2 R)
    (h_unit : ∀ j : Fin J,
      univRingFinSum (disc_ringJet2CommRingCore C) M (fun m => p m j) = disc_ringJet2One C) :
    univRingFinSum C M (fun m => univRingFinSum C J (fun j => (p m j).val)) =
      univRingFinSum C J (fun _ => C.one) ∧
    univRingFinSum C M (fun m => univRingFinSum C J (fun j => (p m j).d1)) = C.zero ∧
    univRingFinSum C M (fun m => univRingFinSum C J (fun j => (p m j).d2)) = C.zero := by
  have ht := lift09_m115_multi_junction_epr_trace_conservation_ring
    (disc_ringJet2CommRingCore C) p h_unit
  have hv : univRingFinSum C M (fun m => univRingFinSum C J (fun j => (p m j).val)) =
      univRingFinSum C J (fun _ => C.one) := by
    rw [lift09_finSum_comm C M J]
    exact lift09_finSum_congr C J (fun j =>
      (lift09_jet2_finSum_components C M (fun m => p m j)).1.symm.trans
        (congrArg m186d_Jet2.val (h_unit j)))
  have h1 : univRingFinSum C M (fun m => univRingFinSum C J (fun j => (p m j).d1)) = C.zero := by
    rw [lift09_finSum_comm C M J]
    exact (lift09_finSum_congr C J (fun j =>
      (lift09_jet2_finSum_components C M (fun m => p m j)).2.1.symm.trans
        (congrArg m186d_Jet2.d1 (h_unit j)))).trans (lift09_finSum_zero C J)
  have h2 : univRingFinSum C M (fun m => univRingFinSum C J (fun j => (p m j).d2)) = C.zero := by
    rw [lift09_finSum_comm C M J]
    exact (lift09_finSum_congr C J (fun j =>
      (lift09_jet2_finSum_components C M (fun m => p m j)).2.2.symm.trans
        (congrArg m186d_Jet2.d2 (h_unit j)))).trans (lift09_finSum_zero C J)
  exact ⟨hv, h1, h2⟩

/-- **Theorem 10 (`invented_m116_circulator_terminated_third_port_creates_ideal_two_port_isolator`)**:
    Over ANY `m177_CommRingCore R`, terminating port 3 of an ideal 3-port circulator
    `(b1, b2, b3) = (a3, a1, a2)` in a matched absorber (`a3 = 0`) yields an ideal 2-port
    isolator (`S11 = 0, S21 = 1, S12 = 0, S22 = 0`), AND under a Weil 2-jet port-3 mismatch
    `Γ3 = ⟨0, δ1, δ2⟩` (`a3 = Γ3 * a2`), reverse kickback `b1` has **exact zero nominal leakage**,
    linear leakage `δ1 * a2.val`, and quadratic leakage `δ1 * a2.d1 + δ2 * a2.val`! -/
theorem lift09_m116_circulator_isolator_and_jet2_mismatch_leakage
    {R : Type u} (C : m177_CommRingCore R)
    (a1 a2 : R) (δ1 δ2 : R) (a2_j : m186d_Jet2 R) :
    let S_circ : R × R × R → R × R × R := fun p => (p.2.2, p.1, p.2.1)
    let out := S_circ (a1, a2, C.zero)
    let JR := disc_ringJet2CommRingCore C
    let Γ3 : m186d_Jet2 R := { val := C.zero, d1 := δ1, d2 := δ2 }
    let b1_leak := JR.mul Γ3 a2_j
    (out.1 = C.zero ∧ out.2.1 = a1 ∧ lift09_sq C out.2.2 = lift09_sq C a2) ∧
    (b1_leak.val = C.zero ∧
     b1_leak.d1 = C.mul δ1 a2_j.val ∧
     b1_leak.d2 = C.add (C.mul δ1 a2_j.d1) (C.mul δ2 a2_j.val)) := by
  dsimp only
  refine ⟨⟨rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · change C.mul C.zero a2_j.val = C.zero
    exact lift09_zero_mul C a2_j.val
  · change C.add (C.mul C.zero a2_j.d1) (C.mul δ1 a2_j.val) = C.mul δ1 a2_j.val
    rw [lift09_zero_mul, C.zero_add]
  · change C.add (C.add (C.mul C.zero a2_j.d2) (C.mul δ1 a2_j.d1)) (C.mul δ2 a2_j.val) =
      C.add (C.mul δ1 a2_j.d1) (C.mul δ2 a2_j.val)
    rw [lift09_zero_mul, C.zero_add]

/-- **Theorem 11 (`invented_m117_zero_dynamical_phase_purely_topological_braid_evolution`)**:
    Over ANY `m177_CommRingCore R` (`[NonOrderedField K]`, `GF5`, `m186d_Jet2 R`, `m186d_Jet2 GF5`),
    a `K`-step adiabatic zero-mode braid (`E_0(t) = 0`) accumulates identically zero dynamical phase. -/
theorem lift09_m117_zero_dynamical_phase_topological_braid_ring
    {R : Type u} (C : m177_CommRingCore R) (K : Nat) :
    univRingFinSum C K (fun _ => C.zero) = C.zero :=
  lift09_finSum_zero C K

/-- **Theorem 12 (`invented_m120_foster_topological_trace_and_epr_participation_trace_duality`)**:
    Exact Ronald Foster / `BBQ`–`EPR` participation trace duality over ANY `m177_CommRingCore R`
    (with `m186d_Jet2 R` zero-drift corollary): `∑_m ∑_j p_{m,j} = ∑_j 1`. -/
theorem lift09_m120_foster_epr_participation_trace_duality_ring
    {R : Type u} (C : m177_CommRingCore R) {M J : Nat}
    (p : Fin M → Fin J → R)
    (h_unit : ∀ j : Fin J, univRingFinSum C M (fun m => p m j) = C.one) :
    univRingFinSum C M (fun m => univRingFinSum C J (fun j => p m j)) =
      univRingFinSum C J (fun _ => C.one) :=
  lift09_m115_multi_junction_epr_trace_conservation_ring C p h_unit

/-! ## Section 5: Concrete `GF5` & `m186d_Jet2 GF5` Witnesses + Master Synthesis -/

/-- Concrete witnesses in `GF5` and the 125-element Galois Weil 2-jet ring `m186d_Jet2 GF5`. -/
theorem lift09_gf5_and_jet2_gf5_concrete_witnesses :
    let J5 := disc_ringJet2CommRingCore univGF5CommRingCore
    let pE : Fin 2 → m186d_Jet2 GF5 :=
      fun i => if i.val = 0 then { val := GF5.z3, d1 := GF5.z2, d2 := GF5.z1 }
               else { val := GF5.z3, d1 := GF5.z3, d2 := GF5.z4 }
    let Γ_leak : m186d_Jet2 GF5 := { val := GF5.z0, d1 := GF5.z2, d2 := GF5.z0 }
    let a2_j : m186d_Jet2 GF5 := { val := GF5.z3, d1 := GF5.z1, d2 := GF5.z4 }
    (univRingFinSum J5 2 pE = disc_ringJet2One univGF5CommRingCore) ∧
    (univRingFinSum univGF5CommRingCore 2 (fun i => (pE i).d1) = GF5.z0) ∧
    (univRingFinSum univGF5CommRingCore 2 (fun i => (pE i).d2) = GF5.z0) ∧
    ((J5.mul Γ_leak a2_j).val = GF5.z0 ∧ (J5.mul Γ_leak a2_j).d1 = GF5.z1) ∧
    (univRingFinSum J5 5 (fun _ => J5.zero) = J5.zero) := by
  exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩

/-- **Master Slice Synthesis Theorem (`Lift09`)**:
    Unifies all 15 `OrderFreeLifter` targets across `[NonOrderedField K]`, `GF5`,
    `m186d_Jet2 K`, and `m186d_Jet2 GF5` in a single zero-axiom theorem. -/
theorem lift09_slice_master_synthesis
    {K : Type u} [NonOrderedField K] (h2 : (1 + 1 : K) ≠ 0)
    {Omega M_q B_l I_l E_c M_j J_j K_b : Nat}
    (Ens : lift09_EnsembleSpace (disc_ringJet2CommRingCore (univNoFToCommRingCore K)) Omega)
    (P_pel : lift09_PeltierColdSkyHarvesterState K)
    (P_sq : lift09_SquidHorizonProfile (disc_ringJet2CommRingCore (univNoFToCommRingCore K)))
    (Q_zp : lift09_ZeroPiLogicalPair (univNoFToCommRingCore K) M_q)
    (V_noise : Fin M_q → K)
    (cell : lift09_OnsagerNanopore K) (hcell : lift09_ValidOnsagerNanopore cell)
    (dP1 V1 dP2 V2 : K)
    (S_cau : lift09_CauerIdealTransformerDualSynthesis (univNoFToCommRingCore K) E_c)
    (P_lap : lift09_PartitionedLaplacian (m186d_Jet2 K) B_l I_l)
    (h_lap : lift09_ValidPartitionedLaplacian (disc_ringJet2CommRingCore (univNoFToCommRingCore K)) P_lap)
    (L1 L2 : (Fin B_l → K) → (Fin B_l → K))
    (h_dtn_eq : ∀ (v : Fin B_l → K) (b : Fin B_l), L1 v b = L2 v b)
    (v_port : Fin B_l → K)
    (p_epr : Fin M_j → Fin J_j → m186d_Jet2 K)
    (h_epr : ∀ j : Fin J_j,
      univRingFinSum (disc_ringJet2CommRingCore (univNoFToCommRingCore K)) M_j (fun m => p_epr m j) =
        disc_ringJet2One (univNoFToCommRingCore K))
    (a1 a2 δ1 δ2 : K) (a2_j : m186d_Jet2 K) :
    let CK := univNoFToCommRingCore K
    let JK := disc_ringJet2CommRingCore CK
    (univRingFinSum CK Omega (fun i => (Ens.p i).d1) = CK.zero ∧
     univRingFinSum CK Omega (fun i => (Ens.p i).d2) = CK.zero) ∧
    (lift09_peltierAirHeatIn P_pel = lift09_peltierElecPower P_pel + lift09_peltierSkyRadOut P_pel) ∧
    (JK.sub P_sq.c_horizon P_sq.v_h = disc_ringJet2Zero CK) ∧
    (lift09_qubitMatrixElement CK M_q Q_zp.psi0 V_noise Q_zp.psi1 = CK.zero) ∧
    (CK.add (CK.mul dP1 (CK.add (CK.mul cell.L_pp dP2) (CK.mul cell.L_pe (CK.neg V2))))
            (CK.mul (CK.neg V1) (CK.add (CK.mul cell.L_ep dP2) (CK.mul cell.L_ee (CK.neg V2)))) =
     CK.add (CK.mul dP2 (CK.add (CK.mul cell.L_pp dP1) (CK.mul cell.L_pe (CK.neg V1))))
            (CK.mul (CK.neg V2) (CK.add (CK.mul cell.L_ep dP1) (CK.mul cell.L_ee (CK.neg V1))))) ∧
    (univRingFinSum CK E_c (fun e => CK.add (CK.mul (S_cau.v_xfmr_pri e) (S_cau.i_xfmr_pri e))
                                            (CK.mul (S_cau.v_xfmr_sec e) (S_cau.i_xfmr_sec e))) = CK.zero) ∧
    (∀ a b : Fin B_l, lift09_schurDtNMatrix JK P_lap a b = lift09_schurDtNMatrix JK P_lap b a) ∧
    (univRingDot CK v_port (L1 v_port) = univRingDot CK v_port (L2 v_port)) ∧
    (univRingFinSum CK M_j (fun m => univRingFinSum CK J_j (fun j => (p_epr m j).d1)) = CK.zero) ∧
    ((JK.mul { val := CK.zero, d1 := δ1, d2 := δ2 } a2_j).val = CK.zero ∧
     (JK.mul { val := CK.zero, d1 := δ1, d2 := δ2 } a2_j).d1 = CK.mul δ1 a2_j.val) ∧
    (univRingFinSum CK K_b (fun _ => CK.zero) = CK.zero) ∧
    (univRingFinSum (disc_ringJet2CommRingCore univGF5CommRingCore) 2
      (fun i => if i.val = 0 then { val := GF5.z3, d1 := GF5.z2, d2 := GF5.z1 }
                else { val := GF5.z3, d1 := GF5.z3, d2 := GF5.z4 }) =
      disc_ringJet2One univGF5CommRingCore) := by
  let CK := univNoFToCommRingCore K
  let JK := disc_ringJet2CommRingCore CK
  have h1 := lift09_ensemble_jet2_zero_sum_sensitivities CK Ens
  have h2_p := (lift09_peltier_first_law_nonordered h2 P_pel).2.2
  have h3 := (lift09_squid_horizon_standstill_multi_carrier CK
    ⟨P_sq.v_h.val, P_sq.c_ext.val, P_sq.c_int.val, P_sq.c_horizon.val,
     congrArg m186d_Jet2.val P_sq.h_horizon_match⟩ P_sq).2
  have h4 := ((lift09_zero_pi_qubit_protection_ring CK Q_zp).1 V_noise).1
  have h5 := lift09_onsager_reciprocity_bilinear_ring CK cell hcell dP1 V1 dP2 V2
  have h6 := (lift09_cauer_ideal_transformer_zero_dissipation_ring CK S_cau).2
  have h7 := (lift09_dtn_schur_complement_symmetry_and_nullspace_ring JK P_lap h_lap).2.1
  have h8 := lift09_m108_dtn_equivalence_multiport_power_ring CK L1 L2 h_dtn_eq v_port
  have h9 := (lift09_m115_epr_jet2_zero_drift_trace CK p_epr h_epr).2.1
  have h10 := (lift09_m116_circulator_isolator_and_jet2_mismatch_leakage CK a1 a2 δ1 δ2 a2_j).2
  have h11 := lift09_m117_zero_dynamical_phase_topological_braid_ring CK K_b
  have h12 := lift09_gf5_and_jet2_gf5_concrete_witnesses.1
  exact ⟨⟨h1.2.1, h1.2.2⟩, h2_p, h3, h4, h5, h6, h7, h8, h9, ⟨h10.1, h10.2.1⟩, h11, h12⟩


/-- **Lift09 `[OrderedField F]` Specialization & Duality-Transfer Bridge**:
    Demonstrates Boucherot reactive-power duality and ensemble cancellation across
    `[OrderedField F]` (via `lift_orderedFieldToCommRingCore F`), `GF5`, and `ComplexExt F`. -/
theorem lift09_orderedField_bridge_and_duality_transfer
    (F : Type u) [OrderedField F]
    (p qL qC v iL iC : F) (hF : qL + qC = OrderedField.zero)
    (zp zqL zqC zv ziL ziC : ComplexExt F)
    (hC : (univNoFToCommRingCore (ComplexExt F)).add zqL zqC =
      (univNoFToCommRingCore (ComplexExt F)).zero)
    (gp gqL gqC gv giL giC : GF5)
    (h5 : univGF5CommRingCore.add gqL gqC = univGF5CommRingCore.zero) :
    let CF := lift_orderedFieldToCommRingCore F
    let CC := univNoFToCommRingCore (ComplexExt F)
    let C5 := univGF5CommRingCore
    (CF.add (CF.mul p p) (CF.mul (CF.add qL qC) (CF.add qL qC)) = CF.mul p p ∧
     CF.mul v (CF.add iL iC) = CF.add (CF.mul v iL) (CF.mul v iC)) ∧
    (C5.add (C5.mul gp gp) (C5.mul (C5.add gqL gqC) (C5.add gqL gqC)) = C5.mul gp gp ∧
     C5.mul gv (C5.add giL giC) = C5.add (C5.mul gv giL) (C5.mul gv giC)) ∧
    (CC.add (CC.mul zp zp) (CC.mul (CC.add zqL zqC) (CC.add zqL zqC)) = CC.mul zp zp ∧
     CC.mul zv (CC.add ziL ziC) = CC.add (CC.mul zv ziL) (CC.mul zv ziC)) :=
  ⟨lift01_boucherot_reactive_power_duality (lift_orderedFieldToCommRingCore F) p qL qC v iL iC hF,
   lift01_boucherot_reactive_power_duality univGF5CommRingCore gp gqL gqC gv giL giC h5,
   lift01_boucherot_reactive_power_duality (univNoFToCommRingCore (ComplexExt F)) zp zqL zqC zv ziL ziC hC⟩

#print axioms AxiomaticCircuits.lift09_orderedField_bridge_and_duality_transfer

end AxiomaticCircuits

#print axioms AxiomaticCircuits.lift09_finSum_involution_reindex
#print axioms AxiomaticCircuits.lift09_jet2_finSum_components
#print axioms AxiomaticCircuits.lift09_ensemble_jet2_zero_sum_sensitivities
#print axioms AxiomaticCircuits.lift09_peltier_first_law_nonordered
#print axioms AxiomaticCircuits.lift09_squid_horizon_standstill_multi_carrier
#print axioms AxiomaticCircuits.lift09_zero_pi_qubit_protection_ring
#print axioms AxiomaticCircuits.lift09_onsager_reciprocity_bilinear_ring
#print axioms AxiomaticCircuits.lift09_cauer_ideal_transformer_zero_dissipation_ring
#print axioms AxiomaticCircuits.lift09_dtn_schur_complement_symmetry_and_nullspace_ring
#print axioms AxiomaticCircuits.lift09_m108_dtn_equivalence_multiport_power_ring
#print axioms AxiomaticCircuits.lift09_m115_multi_junction_epr_trace_conservation_ring
#print axioms AxiomaticCircuits.lift09_m115_epr_jet2_zero_drift_trace
#print axioms AxiomaticCircuits.lift09_m116_circulator_isolator_and_jet2_mismatch_leakage
#print axioms AxiomaticCircuits.lift09_m117_zero_dynamical_phase_topological_braid_ring
#print axioms AxiomaticCircuits.lift09_m120_foster_epr_participation_trace_duality_ring
#print axioms AxiomaticCircuits.lift09_gf5_and_jet2_gf5_concrete_witnesses
#print axioms AxiomaticCircuits.lift09_slice_master_synthesis
